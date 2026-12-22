module

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.PetrovGalerkin
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Preconditioned Minimal Residual Methods, Fortin Quasi-Optimality, and A Posteriori Error Control

Abstract Hilbert-space theory of preconditioned and exact minimal residual finite element
discretizations for coupled operator equations `B_e u = (B u, γ₀ u) = (f, u₀)` and the homogeneous
`γ₀ = 0` specialization: SPD Riesz preconditioners, Schur complement / mixed saddle-point four-way
`List.TFAE` equivalence and Lax–Milgram well-posedness, Kato–Szyld projection bound and Fortin
quasi-best approximation, two-sided a posteriori error control with data oscillation, and concrete
`[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Anton Schiela, Matthias Stöcklein, Martin Weiser, *A primal dual projection algorithm for
  efficient constraint preconditioning*, arXiv:2012.01848 (2020) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section
open scoped InnerProductSpace
namespace ContinuousLinearMap

/-! ### 1. Riesz Isomorphism and SPD Riesz Preconditioners -/

section RieszSeminormed

variable {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- A bounded linear map `M : StrongDual ℝ W →L[ℝ] W` is an SPD Riesz preconditioner with spectral
constants `0 < c₁, c₂` if `φ (M ψ) = ψ (M φ)` and `c₁ * ‖φ‖ ^ 2 ≤ φ (M φ) ≤ c₂ * ‖φ‖ ^ 2`. -/
def IsRieszPreconditioner (M : StrongDual ℝ W →L[ℝ] W) (c₁ c₂ : ℝ) : Prop :=
  0 < c₁ ∧ 0 < c₂ ∧ (∀ φ ψ : StrongDual ℝ W, φ (M ψ) = ψ (M φ)) ∧
    ∀ φ : StrongDual ℝ W, c₁ * ‖φ‖ ^ 2 ≤ φ (M φ) ∧ φ (M φ) ≤ c₂ * ‖φ‖ ^ 2

lemma isRieszPreconditioner_def (M : StrongDual ℝ W →L[ℝ] W) (c₁ c₂ : ℝ) :
    M.IsRieszPreconditioner c₁ c₂ = (0 < c₁ ∧ 0 < c₂ ∧
      (∀ φ ψ : StrongDual ℝ W, φ (M ψ) = ψ (M φ)) ∧
      ∀ φ : StrongDual ℝ W, c₁ * ‖φ‖ ^ 2 ≤ φ (M φ) ∧ φ (M φ) ≤ c₂ * ‖φ‖ ^ 2) := by rfl

@[simp, grind =]
lemma isRieszPreconditioner_iff {M : StrongDual ℝ W →L[ℝ] W} {c₁ c₂ : ℝ} :
    M.IsRieszPreconditioner c₁ c₂ ↔ 0 < c₁ ∧ 0 < c₂ ∧
      (∀ φ ψ : StrongDual ℝ W, φ (M ψ) = ψ (M φ)) ∧
      ∀ φ : StrongDual ℝ W, c₁ * ‖φ‖ ^ 2 ≤ φ (M φ) ∧ φ (M φ) ≤ c₂ * ‖φ‖ ^ 2 := by rfl

variable {M : StrongDual ℝ W →L[ℝ] W} {c₁ c₂ : ℝ}

lemma IsRieszPreconditioner.pos_left (hM : M.IsRieszPreconditioner c₁ c₂) : 0 < c₁ := hM.1

lemma IsRieszPreconditioner.pos_right (hM : M.IsRieszPreconditioner c₁ c₂) : 0 < c₂ := hM.2.1

lemma IsRieszPreconditioner.symm (hM : M.IsRieszPreconditioner c₁ c₂) (φ ψ : StrongDual ℝ W) :
    φ (M ψ) = ψ (M φ) := hM.2.2.1 φ ψ

lemma IsRieszPreconditioner.le_apply_self (hM : M.IsRieszPreconditioner c₁ c₂)
    (φ : StrongDual ℝ W) : c₁ * ‖φ‖ ^ 2 ≤ φ (M φ) := (hM.2.2.2 φ).1

lemma IsRieszPreconditioner.apply_self_le (hM : M.IsRieszPreconditioner c₁ c₂)
    (φ : StrongDual ℝ W) : φ (M φ) ≤ c₂ * ‖φ‖ ^ 2 := (hM.2.2.2 φ).2

lemma IsRieszPreconditioner.apply_self_nonneg (hM : M.IsRieszPreconditioner c₁ c₂)
    (φ : StrongDual ℝ W) : 0 ≤ φ (M φ) :=
  (mul_nonneg hM.pos_left.le (sq_nonneg ‖φ‖)).trans (hM.le_apply_self φ)

/-- Widening spectral constants preserves `IsRieszPreconditioner`. -/
lemma IsRieszPreconditioner.mono {c₁' c₂' : ℝ} (hM : M.IsRieszPreconditioner c₁ c₂)
    (hc₁' : 0 < c₁') (hle₁ : c₁' ≤ c₁) (hle₂ : c₂ ≤ c₂') : M.IsRieszPreconditioner c₁' c₂' :=
  ⟨hc₁', lt_of_lt_of_le hM.pos_right hle₂, hM.symm, fun φ ↦
    ⟨(mul_le_mul_of_nonneg_right hle₁ (sq_nonneg _)).trans (hM.le_apply_self φ),
      (hM.apply_self_le φ).trans (mul_le_mul_of_nonneg_right hle₂ (sq_nonneg _))⟩⟩

/-- Positive scalar multiples preserve `IsRieszPreconditioner`. -/
lemma IsRieszPreconditioner.smul {α : ℝ} (hM : M.IsRieszPreconditioner c₁ c₂) (hα : 0 < α) :
    (α • M).IsRieszPreconditioner (α * c₁) (α * c₂) := by
  refine ⟨mul_pos hα hM.pos_left, mul_pos hα hM.pos_right,
    fun φ ψ ↦ by simp only [smul_apply, map_smul, smul_eq_mul, hM.symm φ ψ], fun φ ↦ ?_⟩
  simp only [smul_apply, map_smul, smul_eq_mul, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (hM.le_apply_self φ) hα.le,
    mul_le_mul_of_nonneg_left (hM.apply_self_le φ) hα.le⟩

/-- Cauchy–Schwarz inequality `(φ (M ψ)) ^ 2 ≤ φ (M φ) * ψ (M ψ)`. -/
theorem IsRieszPreconditioner.cauchy_schwarz_sq (hM : M.IsRieszPreconditioner c₁ c₂)
    (φ ψ : StrongDual ℝ W) : (φ (M ψ)) ^ 2 ≤ φ (M φ) * ψ (M ψ) := by
  have hquad : ∀ t : ℝ, 0 ≤ φ (M φ) + 2 * t * φ (M ψ) + t ^ 2 * ψ (M ψ) := fun t ↦ by
    have hnn := hM.apply_self_nonneg (φ + t • ψ)
    have : (φ + t • ψ) (M (φ + t • ψ)) = φ (M φ) + 2 * t * φ (M ψ) + t ^ 2 * ψ (M ψ) := by
      simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul, hM.symm ψ φ]; ring
    linarith
  by_cases hψ : ψ (M ψ) = 0
  · by_contra hlt; push Not at hlt
    have hne : φ (M ψ) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hlt
      exact absurd hlt (not_lt.mpr (mul_nonneg (hM.apply_self_nonneg φ) (hM.apply_self_nonneg ψ)))
    have hq := hquad (-(φ (M φ) + 1) / (2 * φ (M ψ))); rw [hψ, mul_zero, add_zero] at hq
    have : 2 * (-(φ (M φ) + 1) / (2 * φ (M ψ))) * φ (M ψ) = -(φ (M φ) + 1) := by field_simp
    linarith
  · have hmul := mul_nonneg (hquad (-(φ (M ψ)) / ψ (M ψ))) (hM.apply_self_nonneg ψ)
    have : (φ (M φ) + 2 * (-(φ (M ψ)) / ψ (M ψ)) * φ (M ψ) +
        (-(φ (M ψ)) / ψ (M ψ)) ^ 2 * ψ (M ψ)) * ψ (M ψ) =
        φ (M φ) * ψ (M ψ) - (φ (M ψ)) ^ 2 := by field_simp; ring
    linarith

/-- The `M`-induced dual norm `√(φ (M φ))` on `StrongDual ℝ W`. -/
def rieszDualNorm (M : StrongDual ℝ W →L[ℝ] W) (φ : StrongDual ℝ W) : ℝ := Real.sqrt (φ (M φ))

lemma rieszDualNorm_def (M : StrongDual ℝ W →L[ℝ] W) (φ : StrongDual ℝ W) :
    M.rieszDualNorm φ = Real.sqrt (φ (M φ)) := by rfl

lemma rieszDualNorm_nonneg (M : StrongDual ℝ W →L[ℝ] W) (φ : StrongDual ℝ W) :
    0 ≤ M.rieszDualNorm φ := Real.sqrt_nonneg _

lemma IsRieszPreconditioner.rieszDualNorm_sq (hM : M.IsRieszPreconditioner c₁ c₂)
    (φ : StrongDual ℝ W) : (M.rieszDualNorm φ) ^ 2 = φ (M φ) :=
  Real.sq_sqrt (hM.apply_self_nonneg φ)

/-- Lower spectral equivalence `√c₁ * ‖φ‖ ≤ M.rieszDualNorm φ`. -/
theorem IsRieszPreconditioner.mul_norm_le_rieszDualNorm (hM : M.IsRieszPreconditioner c₁ c₂)
    (φ : StrongDual ℝ W) : Real.sqrt c₁ * ‖φ‖ ≤ M.rieszDualNorm φ := by
  rw [rieszDualNorm_def, ← Real.sqrt_sq (norm_nonneg φ), ← Real.sqrt_mul hM.pos_left.le]
  exact Real.sqrt_le_sqrt (hM.le_apply_self φ)

/-- Upper spectral equivalence `M.rieszDualNorm φ ≤ √c₂ * ‖φ‖`. -/
theorem IsRieszPreconditioner.rieszDualNorm_le_mul_norm (hM : M.IsRieszPreconditioner c₁ c₂)
    (φ : StrongDual ℝ W) : M.rieszDualNorm φ ≤ Real.sqrt c₂ * ‖φ‖ := by
  rw [rieszDualNorm_def, ← Real.sqrt_sq (norm_nonneg φ), ← Real.sqrt_mul hM.pos_right.le]
  exact Real.sqrt_le_sqrt (hM.apply_self_le φ)

/-- Triangle inequality for `rieszDualNorm`. -/
theorem IsRieszPreconditioner.rieszDualNorm_add_le (hM : M.IsRieszPreconditioner c₁ c₂)
    (φ ψ : StrongDual ℝ W) : M.rieszDualNorm (φ + ψ) ≤ M.rieszDualNorm φ + M.rieszDualNorm ψ := by
  have hcs_sq : (φ (M ψ)) ^ 2 ≤ (M.rieszDualNorm φ * M.rieszDualNorm ψ) ^ 2 := by
    rw [mul_pow, hM.rieszDualNorm_sq, hM.rieszDualNorm_sq]; exact hM.cauchy_schwarz_sq φ ψ
  have hcs : φ (M ψ) ≤ M.rieszDualNorm φ * M.rieszDualNorm ψ := (le_abs_self _).trans
    (abs_le_of_sq_le_sq hcs_sq (mul_nonneg (M.rieszDualNorm_nonneg φ) (M.rieszDualNorm_nonneg ψ)))
  refine le_of_sq_le_sq ?_ (add_nonneg (M.rieszDualNorm_nonneg φ) (M.rieszDualNorm_nonneg ψ))
  rw [hM.rieszDualNorm_sq, add_sq, hM.rieszDualNorm_sq, hM.rieszDualNorm_sq]
  have : (φ + ψ) (M (φ + ψ)) = φ (M φ) + 2 * φ (M ψ) + ψ (M ψ) := by
    simp only [add_apply, map_add, hM.symm ψ φ]; ring
  linarith

/-- Transport of `IsRieszPreconditioner` across a linear isometry equivalence `e : W ≃ₗᵢ[ℝ] W'`. -/
theorem IsRieszPreconditioner.congr {W' : Type*} [SeminormedAddCommGroup W'] [NormedSpace ℝ W']
    (hM : M.IsRieszPreconditioner c₁ c₂) (e : W ≃ₗᵢ[ℝ] W') :
    (e.toLinearIsometry.toContinuousLinearMap.comp
      (M.comp ((ContinuousLinearMap.compL ℝ W W' ℝ).flip
        e.toLinearIsometry.toContinuousLinearMap))).IsRieszPreconditioner c₁ c₂ := by
  refine ⟨hM.pos_left, hM.pos_right,
    fun φ ψ ↦ hM.symm (φ.comp e.toLinearIsometry.toContinuousLinearMap)
      (ψ.comp e.toLinearIsometry.toContinuousLinearMap), fun φ ↦ ?_⟩
  have hnorm : ‖φ.comp e.toLinearIsometry.toContinuousLinearMap‖ = ‖φ‖ := le_antisymm
    (opNorm_le_bound _ (norm_nonneg φ) fun w ↦ by simpa [e.norm_map] using φ.le_opNorm (e w))
    (opNorm_le_bound _ (norm_nonneg _) fun w' ↦ by
      simpa [e.apply_symm_apply, e.symm.norm_map] using
        (φ.comp e.toLinearIsometry.toContinuousLinearMap).le_opNorm (e.symm w'))
  change c₁ * ‖φ‖ ^ 2 ≤ (φ.comp _) (M (φ.comp _)) ∧ (φ.comp _) (M (φ.comp _)) ≤ c₂ * ‖φ‖ ^ 2
  rw [← hnorm]; exact ⟨hM.le_apply_self _, hM.apply_self_le _⟩

end RieszSeminormed

/-- The real inner product on `H` as a genuinely `ℝ`-bilinear continuous linear map. -/
def realInnerForm (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    H →L[ℝ] StrongDual ℝ H where
  toFun x := innerSL ℝ x
  map_add' x y := map_add (innerSL ℝ) x y
  map_smul' c x := by ext y; simp
  cont := (innerSL ℝ).continuous

lemma realInnerForm_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : H) :
    realInnerForm H x = innerSL ℝ x := by rfl

@[simp, grind =]
lemma realInnerForm_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y : H) :
    realInnerForm H x y = ⟪x, y⟫_ℝ := by rfl

section RieszHilbert

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
variable {M : StrongDual ℝ W →L[ℝ] W} {c₁ c₂ : ℝ}

/-- On a nontrivial real Hilbert space, `c₁ ≤ c₂` for any `IsRieszPreconditioner M c₁ c₂`. -/
lemma IsRieszPreconditioner.c₁_le_c₂ [Nontrivial W] (hM : M.IsRieszPreconditioner c₁ c₂) :
    c₁ ≤ c₂ := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hφ : 0 < ‖(InnerProductSpace.toDual ℝ W) w‖ ^ 2 := by
    rw [(InnerProductSpace.toDual ℝ W).norm_map w]; exact sq_pos_of_pos (norm_pos_iff.mpr hw)
  exact le_of_mul_le_mul_right ((hM.le_apply_self _).trans (hM.apply_self_le _)) hφ

/-- The exact Riesz isomorphism `(InnerProductSpace.toDual ℝ W).symm` satisfies
`IsRieszPreconditioner` with exact spectral bounds `c₁ = 1` and `c₂ = 1`. -/
theorem isRieszPreconditioner_toDual_symm :
    IsRieszPreconditioner
      (InnerProductSpace.toDual ℝ W).symm.toContinuousLinearEquiv.toContinuousLinearMap 1 1 := by
  refine ⟨zero_lt_one, zero_lt_one, fun φ ψ ↦ ?_, fun φ ↦ ?_⟩
  · change φ ((InnerProductSpace.toDual ℝ W).symm ψ) = ψ ((InnerProductSpace.toDual ℝ W).symm φ)
    rw [← InnerProductSpace.toDual_symm_apply, ← InnerProductSpace.toDual_symm_apply,
      real_inner_comm]
  · change 1 * ‖φ‖ ^ 2 ≤ φ ((InnerProductSpace.toDual ℝ W).symm φ) ∧
      φ ((InnerProductSpace.toDual ℝ W).symm φ) ≤ 1 * ‖φ‖ ^ 2
    rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq,
      LinearIsometryEquiv.norm_map, one_mul]; exact ⟨le_rfl, le_rfl⟩

@[simp, grind =]
theorem rieszDualNorm_toDual_symm (φ : StrongDual ℝ W) :
    rieszDualNorm
      (InnerProductSpace.toDual ℝ W).toContinuousLinearEquiv.symm.toContinuousLinearMap φ =
      ‖φ‖ := by
  change Real.sqrt (φ ((InnerProductSpace.toDual ℝ W).symm φ)) = ‖φ‖
  rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq,
    LinearIsometryEquiv.norm_map, Real.sqrt_sq (norm_nonneg φ)]

/-- Operator-norm bound `‖M φ‖ ≤ c₂ * ‖φ‖` for an SPD Riesz preconditioner. -/
theorem IsRieszPreconditioner.norm_apply_le (hM : M.IsRieszPreconditioner c₁ c₂)
    (φ : StrongDual ℝ W) : ‖M φ‖ ≤ c₂ * ‖φ‖ := by
  let ψ : StrongDual ℝ W := (InnerProductSpace.toDual ℝ W) (M φ)
  have hcs : ‖M φ‖ ^ 4 ≤ (c₂ * ‖M φ‖ ^ 2) * (c₂ * ‖φ‖ ^ 2) := by
    calc ‖M φ‖ ^ 4 = (ψ (M φ)) ^ 2 := by
          rw [show ψ (M φ) = ‖M φ‖ ^ 2 from real_inner_self_eq_norm_sq _]; ring
      _ ≤ ψ (M ψ) * φ (M φ) := hM.cauchy_schwarz_sq ψ φ
      _ ≤ (c₂ * ‖ψ‖ ^ 2) * (c₂ * ‖φ‖ ^ 2) := mul_le_mul (hM.apply_self_le ψ) (hM.apply_self_le φ)
            (hM.apply_self_nonneg φ) (mul_nonneg hM.pos_right.le (sq_nonneg _))
      _ = (c₂ * ‖M φ‖ ^ 2) * (c₂ * ‖φ‖ ^ 2) := by rw [(InnerProductSpace.toDual ℝ W).norm_map]
  by_cases h0 : ‖M φ‖ = 0
  · rw [h0]; exact mul_nonneg hM.pos_right.le (norm_nonneg φ)
  · have hpos : 0 < ‖M φ‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    exact le_of_sq_le_sq (by nlinarith) (mul_nonneg hM.pos_right.le (norm_nonneg φ))

omit [CompleteSpace W] in
private lemma IsRieszPreconditioner.ker_eq_bot (hM : M.IsRieszPreconditioner c₁ c₂) :
    M.ker = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro φ hφ
  have h0 : c₁ * ‖φ‖ ^ 2 ≤ 0 := by have hMφ : M φ = 0 := hφ; simpa [hMφ] using hM.le_apply_self φ
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right h0 hM.pos_left) (sq_nonneg _)))

private lemma IsRieszPreconditioner.range_eq_top (hM : M.IsRieszPreconditioner c₁ c₂) :
    M.range = ⊤ := by
  let A : W →L[ℝ] W →L[ℝ] ℝ :=
    (realInnerForm W).bilinearComp (M.comp (realInnerForm W)) (ContinuousLinearMap.id ℝ W)
  have hA : IsCoercive A := ⟨c₁, hM.pos_left, fun w ↦ by
    have hdiag :
        A w w = ((InnerProductSpace.toDual ℝ W) w) (M ((InnerProductSpace.toDual ℝ W) w)) :=
      real_inner_comm _ _
    rw [hdiag, mul_assoc, ← sq]
    simpa only [LinearIsometryEquiv.norm_map] using
      hM.le_apply_self ((InnerProductSpace.toDual ℝ W) w)⟩
  rw [Submodule.eq_top_iff']; intro w
  refine ⟨realInnerForm W (hA.continuousLinearEquivOfBilin.symm w), ext_inner_right ℝ fun z ↦ ?_⟩
  have hLM := hA.continuousLinearEquivOfBilin_apply (hA.continuousLinearEquivOfBilin.symm w) z
  rw [ContinuousLinearEquiv.apply_symm_apply] at hLM; exact hLM.symm

/-- Every SPD Riesz preconditioner `M : StrongDual ℝ W →L[ℝ] W` on a real Hilbert space upgrades
to a topological linear isomorphism `StrongDual ℝ W ≃L[ℝ] W`. -/
def IsRieszPreconditioner.toEquiv (hM : M.IsRieszPreconditioner c₁ c₂) : StrongDual ℝ W ≃L[ℝ] W :=
  ContinuousLinearEquiv.ofBijective M hM.ker_eq_bot hM.range_eq_top

@[simp, grind =]
theorem IsRieszPreconditioner.toEquiv_apply (hM : M.IsRieszPreconditioner c₁ c₂)
    (φ : StrongDual ℝ W) : hM.toEquiv φ = M φ := by rfl

@[simp, grind =]
theorem IsRieszPreconditioner.apply_toEquiv_symm (hM : M.IsRieszPreconditioner c₁ c₂) (w : W) :
    M (hM.toEquiv.symm w) = w := by rw [← hM.toEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]

@[simp, grind =]
theorem IsRieszPreconditioner.toEquiv_symm_apply_self (hM : M.IsRieszPreconditioner c₁ c₂)
    (φ : StrongDual ℝ W) : hM.toEquiv.symm (M φ) = φ := by
  rw [← hM.toEquiv_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- Symmetry of the inverse preconditioner `M⁻¹ = hM.toEquiv.symm`. -/
theorem IsRieszPreconditioner.toEquiv_symm_symm (hM : M.IsRieszPreconditioner c₁ c₂) (v w : W) :
    hM.toEquiv.symm v w = hM.toEquiv.symm w v := by
  conv_lhs => rw [← hM.apply_toEquiv_symm w]
  conv_rhs => rw [← hM.apply_toEquiv_symm v]
  exact hM.symm (hM.toEquiv.symm v) (hM.toEquiv.symm w)

/-- Operator-norm bound `‖M⁻¹ w‖ ≤ c₁⁻¹ * ‖w‖` for the inverse preconditioner. -/
theorem IsRieszPreconditioner.norm_toEquiv_symm_apply_le (hM : M.IsRieszPreconditioner c₁ c₂)
    (w : W) : ‖hM.toEquiv.symm w‖ ≤ c₁⁻¹ * ‖w‖ := by
  set φ := hM.toEquiv.symm w
  have hbound : c₁ * ‖φ‖ ^ 2 ≤ ‖φ‖ * ‖w‖ := (hM.le_apply_self φ).trans (by
    rw [hM.apply_toEquiv_symm]
    exact ((Real.norm_eq_abs _).symm ▸ le_abs_self _).trans (φ.le_opNorm w))
  rw [inv_mul_eq_div, le_div_iff₀' hM.pos_left]
  by_cases hφ : ‖φ‖ = 0
  · rw [hφ, mul_zero]; exact norm_nonneg w
  · nlinarith [lt_of_le_of_ne (norm_nonneg φ) (Ne.symm hφ)]

/-- Reciprocal SPD spectral bounds: `c₂⁻¹ * ‖w‖ ^ 2 ≤ M⁻¹ w w ≤ c₁⁻¹ * ‖w‖ ^ 2`. -/
theorem IsRieszPreconditioner.toEquiv_symm_apply_self_bounds (hM : M.IsRieszPreconditioner c₁ c₂)
    (w : W) :
    c₂⁻¹ * ‖w‖ ^ 2 ≤ hM.toEquiv.symm w w ∧ hM.toEquiv.symm w w ≤ c₁⁻¹ * ‖w‖ ^ 2 := by
  set φ := hM.toEquiv.symm w; have hMφ : M φ = w := hM.apply_toEquiv_symm w
  refine ⟨?_, ?_⟩
  · by_cases hw : ‖w‖ = 0
    · rw [hw, zero_pow two_ne_zero, mul_zero, ← hMφ]; exact hM.apply_self_nonneg φ
    · have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw))
      let ψ : StrongDual ℝ W := (InnerProductSpace.toDual ℝ W) w
      have hψ : ψ (M φ) = ‖w‖ ^ 2 := by rw [hMφ]; exact real_inner_self_eq_norm_sq w
      have hcs : ‖w‖ ^ 4 ≤ (c₂ * ‖w‖ ^ 2) * φ w := by
        calc ‖w‖ ^ 4 = (ψ (M φ)) ^ 2 := by rw [hψ]; ring
          _ ≤ ψ (M ψ) * φ (M φ) := hM.cauchy_schwarz_sq ψ φ
          _ ≤ (c₂ * ‖ψ‖ ^ 2) * φ w := by
              rw [hMφ]; exact mul_le_mul_of_nonneg_right (hM.apply_self_le ψ)
                (hMφ ▸ hM.apply_self_nonneg φ)
          _ = (c₂ * ‖w‖ ^ 2) * φ w := by rw [(InnerProductSpace.toDual ℝ W).norm_map]
      rw [inv_mul_eq_div, div_le_iff₀' hM.pos_right]; nlinarith
  · calc φ w ≤ ‖φ w‖ := (Real.norm_eq_abs _).symm ▸ le_abs_self _
      _ ≤ (c₁⁻¹ * ‖w‖) * ‖w‖ := (φ.le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (hM.norm_toEquiv_symm_apply_le w) (norm_nonneg w))
      _ = c₁⁻¹ * ‖w‖ ^ 2 := by ring

@[simp]
theorem toEquiv_symm_toDual_symm (w : W) :
    (isRieszPreconditioner_toDual_symm (W := W)).toEquiv.symm w =
      (InnerProductSpace.toDual ℝ W) w := by
  apply (isRieszPreconditioner_toDual_symm (W := W)).toEquiv.injective
  rw [ContinuousLinearEquiv.apply_symm_apply, IsRieszPreconditioner.toEquiv_apply]
  exact ((InnerProductSpace.toDual ℝ W).symm_apply_apply w).symm

end RieszHilbert

/-! ### 2. Preconditioned and Exact Minimal Residual Method (Schur Complement & Saddle Point) -/

section MinimalResidualSystem

variable {X Y H : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Schur complement operator `S_h u w = (B_h u) (M_h (B_h w)) + ⟪γ₀_h u, γ₀_h w⟫_ℝ`. -/
def schurOp (B_h : X →L[ℝ] StrongDual ℝ Y) (γ₀_h : X →L[ℝ] H)
    (M_h : StrongDual ℝ Y →L[ℝ] Y) : X →L[ℝ] StrongDual ℝ X :=
  B_h.bilinearComp (ContinuousLinearMap.id ℝ X) (M_h.comp B_h) +
    (realInnerForm H).bilinearComp γ₀_h γ₀_h

lemma schurOp_def (B_h : X →L[ℝ] StrongDual ℝ Y) (γ₀_h : X →L[ℝ] H)
    (M_h : StrongDual ℝ Y →L[ℝ] Y) :
    schurOp B_h γ₀_h M_h = B_h.bilinearComp (ContinuousLinearMap.id ℝ X) (M_h.comp B_h) +
      (realInnerForm H).bilinearComp γ₀_h γ₀_h := by rfl

@[simp, grind =]
lemma schurOp_apply (B_h : X →L[ℝ] StrongDual ℝ Y) (γ₀_h : X →L[ℝ] H)
    (M_h : StrongDual ℝ Y →L[ℝ] Y) (u w : X) :
    schurOp B_h γ₀_h M_h u w = (B_h u) (M_h (B_h w)) + ⟪γ₀_h u, γ₀_h w⟫_ℝ := by rfl

/-- The Schur complement right-hand side `F_h w = f_h (M_h (B_h w)) + ⟪u₀, γ₀_h w⟫_ℝ`. -/
def schurRhs (B_h : X →L[ℝ] StrongDual ℝ Y) (γ₀_h : X →L[ℝ] H)
    (M_h : StrongDual ℝ Y →L[ℝ] Y) (f_h : StrongDual ℝ Y) (u₀ : H) : StrongDual ℝ X :=
  f_h.comp (M_h.comp B_h) + (realInnerForm H u₀).comp γ₀_h

lemma schurRhs_def (B_h : X →L[ℝ] StrongDual ℝ Y) (γ₀_h : X →L[ℝ] H)
    (M_h : StrongDual ℝ Y →L[ℝ] Y) (f_h : StrongDual ℝ Y) (u₀ : H) :
    schurRhs B_h γ₀_h M_h f_h u₀ =
      f_h.comp (M_h.comp B_h) + (realInnerForm H u₀).comp γ₀_h := by rfl

@[simp, grind =]
lemma schurRhs_apply (B_h : X →L[ℝ] StrongDual ℝ Y) (γ₀_h : X →L[ℝ] H)
    (M_h : StrongDual ℝ Y →L[ℝ] Y) (f_h : StrongDual ℝ Y) (u₀ : H) (w : X) :
    schurRhs B_h γ₀_h M_h f_h u₀ w = f_h (M_h (B_h w)) + ⟪u₀, γ₀_h w⟫_ℝ := by rfl

/-- The squared minimal-residual functional
`J(w) = (f_h - B_h w) (M_h (f_h - B_h w)) + ‖u₀ - γ₀_h w‖ ^ 2`. -/
def minResFunctional (B_h : X →L[ℝ] StrongDual ℝ Y) (γ₀_h : X →L[ℝ] H)
    (M_h : StrongDual ℝ Y →L[ℝ] Y) (f_h : StrongDual ℝ Y) (u₀ : H) (w : X) : ℝ :=
  (f_h - B_h w) (M_h (f_h - B_h w)) + ‖u₀ - γ₀_h w‖ ^ 2

lemma minResFunctional_def (B_h : X →L[ℝ] StrongDual ℝ Y) (γ₀_h : X →L[ℝ] H)
    (M_h : StrongDual ℝ Y →L[ℝ] Y) (f_h : StrongDual ℝ Y) (u₀ : H) (w : X) :
    minResFunctional B_h γ₀_h M_h f_h u₀ w =
      (f_h - B_h w) (M_h (f_h - B_h w)) + ‖u₀ - γ₀_h w‖ ^ 2 := by rfl

variable (B_h : X →L[ℝ] StrongDual ℝ Y) (γ₀_h : X →L[ℝ] H)

/-- Symmetry of `schurOp` under an SPD Riesz preconditioner `M_h`. -/
theorem schurOp_symm {M_h : StrongDual ℝ Y →L[ℝ] Y} {c₁ c₂ : ℝ}
    (hM : M_h.IsRieszPreconditioner c₁ c₂) (u w : X) :
    schurOp B_h γ₀_h M_h u w = schurOp B_h γ₀_h M_h w u := by
  simp only [schurOp_apply, hM.symm (B_h u) (B_h w), real_inner_comm (γ₀_h u) (γ₀_h w)]

lemma schurOp_self_nonneg {M_h : StrongDual ℝ Y →L[ℝ] Y} {c₁ c₂ : ℝ}
    (hM : M_h.IsRieszPreconditioner c₁ c₂) (w : X) : 0 ≤ schurOp B_h γ₀_h M_h w w := by
  rw [schurOp_apply, real_inner_self_eq_norm_sq]
  exact add_nonneg (hM.apply_self_nonneg (B_h w)) (sq_nonneg _)

/-- Coercivity of `schurOp` from `α * ‖w‖ ^ 2 ≤ ‖B_h w‖ ^ 2 + ‖γ₀_h w‖ ^ 2`. -/
theorem isCoercive_schurOp_of_bound {M_h : StrongDual ℝ Y →L[ℝ] Y} {c₁ c₂ α : ℝ}
    (hM : M_h.IsRieszPreconditioner c₁ c₂) (hα : 0 < α)
    (hbound : ∀ w : X, α * ‖w‖ ^ 2 ≤ ‖B_h w‖ ^ 2 + ‖γ₀_h w‖ ^ 2) :
    IsCoercive (schurOp B_h γ₀_h M_h) := by
  refine ⟨min c₁ 1 * α, mul_pos (lt_min hM.pos_left zero_lt_one) hα, fun w ↦ ?_⟩
  rw [schurOp_apply, real_inner_self_eq_norm_sq, mul_assoc, ← sq]
  calc min c₁ 1 * α * ‖w‖ ^ 2 = min c₁ 1 * (α * ‖w‖ ^ 2) := mul_assoc _ _ _
    _ ≤ min c₁ 1 * (‖B_h w‖ ^ 2 + ‖γ₀_h w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hbound w) (le_min hM.pos_left.le zero_le_one)
    _ ≤ (B_h w) (M_h (B_h w)) + ‖γ₀_h w‖ ^ 2 := by
        nlinarith [hM.le_apply_self (B_h w), min_le_left c₁ 1, min_le_right c₁ 1,
          sq_nonneg ‖B_h w‖, sq_nonneg ‖γ₀_h w‖]

lemma minResFunctional_nonneg {M_h : StrongDual ℝ Y →L[ℝ] Y} {c₁ c₂ : ℝ}
    (hM : M_h.IsRieszPreconditioner c₁ c₂) (f_h : StrongDual ℝ Y) (u₀ : H) (w : X) :
    0 ≤ minResFunctional B_h γ₀_h M_h f_h u₀ w := add_nonneg (hM.apply_self_nonneg _) (sq_nonneg _)

/-- For the exact Hilbert Riesz map `(toDual ℝ Y).symm`, the minimal residual functional reduces to
the squared Euclidean residual norm `‖f_h - B_h w‖ ^ 2 + ‖u₀ - γ₀_h w‖ ^ 2`. -/
theorem minResFunctional_toDual_symm [CompleteSpace Y] (f_h : StrongDual ℝ Y) (u₀ : H) (w : X) :
    minResFunctional B_h γ₀_h
        (InnerProductSpace.toDual ℝ Y).symm.toContinuousLinearEquiv.toContinuousLinearMap
        f_h u₀ w =
      ‖f_h - B_h w‖ ^ 2 + ‖u₀ - γ₀_h w‖ ^ 2 := by
  rw [minResFunctional_def]; congr 1
  change (f_h - B_h w) ((InnerProductSpace.toDual ℝ Y).symm (f_h - B_h w)) = ‖f_h - B_h w‖ ^ 2
  rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq,
    LinearIsometryEquiv.norm_map]

/-- Exact quadratic expansion of `minResFunctional` around `u_h : X`. -/
theorem minResFunctional_expand {M_h : StrongDual ℝ Y →L[ℝ] Y} {c₁ c₂ : ℝ}
    (hM : M_h.IsRieszPreconditioner c₁ c₂) (f_h : StrongDual ℝ Y) (u₀ : H) (u_h w : X) :
    minResFunctional B_h γ₀_h M_h f_h u₀ w =
      minResFunctional B_h γ₀_h M_h f_h u₀ u_h +
        2 * (schurOp B_h γ₀_h M_h u_h (w - u_h) - schurRhs B_h γ₀_h M_h f_h u₀ (w - u_h)) +
        schurOp B_h γ₀_h M_h (w - u_h) (w - u_h) := by
  set r := f_h - B_h u_h; set δ := w - u_h
  have h1 : (r - B_h δ) (M_h (r - B_h δ)) =
      r (M_h r) - 2 * r (M_h (B_h δ)) + (B_h δ) (M_h (B_h δ)) := by
    have := hM.symm (B_h δ) r; simp only [map_sub, sub_apply]; linarith
  have h2 := norm_sub_sq_real (u₀ - γ₀_h u_h) (γ₀_h δ)
  rw [minResFunctional_def, minResFunctional_def, show f_h - B_h w = r - B_h δ by simp [r, δ],
    show u₀ - γ₀_h w = (u₀ - γ₀_h u_h) - γ₀_h δ by simp [δ], h1, h2, schurOp_apply,
    schurRhs_apply, schurOp_apply, real_inner_self_eq_norm_sq, inner_sub_left]
  have hr : r (M_h (B_h δ)) = f_h (M_h (B_h δ)) - (B_h u_h) (M_h (B_h δ)) := rfl; linarith

/-- Exact Pythagorean identity for `minResFunctional` around a Schur complement solution `u_h`. -/
theorem minResFunctional_pythagoras {M_h : StrongDual ℝ Y →L[ℝ] Y} {c₁ c₂ : ℝ}
    (hM : M_h.IsRieszPreconditioner c₁ c₂) (f_h : StrongDual ℝ Y) (u₀ : H) {u_h : X}
    (hu : schurOp B_h γ₀_h M_h u_h = schurRhs B_h γ₀_h M_h f_h u₀) (w : X) :
    minResFunctional B_h γ₀_h M_h f_h u₀ w =
      minResFunctional B_h γ₀_h M_h f_h u₀ u_h + schurOp B_h γ₀_h M_h (w - u_h) (w - u_h) := by
  rw [minResFunctional_expand B_h γ₀_h hM f_h u₀ u_h w, hu, sub_self, mul_zero, add_zero]

/-- **Four-Way Variational Equivalence for the Preconditioned Minimal Residual Method:**
(1) minimizing `minResFunctional`, (2) solving `schurOp u_h = schurRhs`,
(3) solving the mixed saddle-point system for some `v_h : Y`, and (4) residual orthogonality. -/
theorem tfae_minRes [CompleteSpace Y] {M_h : StrongDual ℝ Y →L[ℝ] Y} {c₁ c₂ : ℝ}
    (hM : M_h.IsRieszPreconditioner c₁ c₂) (f_h : StrongDual ℝ Y) (u₀ : H) (u_h : X) :
    List.TFAE
      [∀ w : X, minResFunctional B_h γ₀_h M_h f_h u₀ u_h ≤
          minResFunctional B_h γ₀_h M_h f_h u₀ w,
       schurOp B_h γ₀_h M_h u_h = schurRhs B_h γ₀_h M_h f_h u₀,
       ∃ v_h : Y, hM.toEquiv.symm v_h + B_h u_h = f_h ∧
          ∀ w : X, B_h w v_h - ⟪γ₀_h u_h, γ₀_h w⟫_ℝ = -⟪u₀, γ₀_h w⟫_ℝ,
       ∀ w : X, (f_h - B_h u_h) (M_h (B_h w)) + ⟪u₀ - γ₀_h u_h, γ₀_h w⟫_ℝ = 0] := by
  tfae_have 2 ↔ 4 := by
    rw [ContinuousLinearMap.ext_iff]; refine forall_congr' fun w ↦ ?_
    simp only [schurOp_apply, schurRhs_apply, sub_apply, inner_sub_left]
    constructor <;> intro h <;> linarith
  tfae_have 1 ↔ 2 := by
    refine ⟨fun hmin ↦ ?_, fun hS w ↦ ?_⟩
    · ext δ; set a := schurOp B_h γ₀_h M_h u_h δ - schurRhs B_h γ₀_h M_h f_h u₀ δ
      set b := schurOp B_h γ₀_h M_h δ δ
      have hquad : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * b := fun t ↦ by
        have hle := hmin (u_h + t • δ)
        have hexp := minResFunctional_expand B_h γ₀_h hM f_h u₀ u_h (u_h + t • δ)
        rw [show u_h + t • δ - u_h = t • δ by abel] at hexp
        simp only [map_smul, smul_apply, smul_eq_mul] at hexp
        have : t * (t * b) = t ^ 2 * b := by ring
        linarith
      have ha : a = 0 := by
        by_contra hne; have hdenom : 0 < |b| + 1 := by positivity
        have hmul := mul_nonneg (hquad (-a / (|b| + 1))) (sq_nonneg (|b| + 1))
        have : (2 * (-a / (|b| + 1)) * a + (-a / (|b| + 1)) ^ 2 * b) *
            (|b| + 1) ^ 2 = a ^ 2 * (b - 2 * |b| - 2) := by field_simp; ring
        have : b - 2 * |b| - 2 < 0 := by linarith [le_abs_self b, abs_nonneg b]
        nlinarith [sq_pos_of_ne_zero hne]
      linarith
    · rw [minResFunctional_pythagoras B_h γ₀_h hM f_h u₀ hS w]
      linarith [schurOp_self_nonneg B_h γ₀_h hM (w - u_h)]
  tfae_have 3 ↔ 4 := by
    refine ⟨fun ⟨v_h, hv1, hv2⟩ w ↦ ?_, fun horth ↦
      ⟨M_h (f_h - B_h u_h), by rw [hM.toEquiv_symm_apply_self, sub_add_cancel], fun w ↦ ?_⟩⟩
    · have hv_eq : v_h = M_h (f_h - B_h u_h) := by
        rw [← hM.toEquiv_apply]
        exact (ContinuousLinearEquiv.symm_apply_eq hM.toEquiv).mp (eq_sub_of_add_eq hv1)
      have hw := hv2 w; rw [hv_eq, hM.symm (B_h w) _] at hw; rw [inner_sub_left]; linarith
    · have hw := horth w; rw [hM.symm (B_h w) _]; rw [inner_sub_left] at hw; linarith
  tfae_finish

/-- **Four-Way Variational Equivalence for the Exact (Unpreconditioned) Minimal Residual Method.**
-/
theorem tfae_minRes_exact [CompleteSpace Y] (f_h : StrongDual ℝ Y) (u₀ : H) (u_h : X) :
    let R_h : StrongDual ℝ Y →L[ℝ] Y :=
      (InnerProductSpace.toDual ℝ Y).symm.toContinuousLinearEquiv.toContinuousLinearMap
    List.TFAE
      [∀ w : X, ‖f_h - B_h u_h‖ ^ 2 + ‖u₀ - γ₀_h u_h‖ ^ 2 ≤
          ‖f_h - B_h w‖ ^ 2 + ‖u₀ - γ₀_h w‖ ^ 2,
       schurOp B_h γ₀_h R_h u_h = schurRhs B_h γ₀_h R_h f_h u₀,
       ∃ v_h : Y, (∀ μ_h : Y, ⟪v_h, μ_h⟫_ℝ + B_h u_h μ_h = f_h μ_h) ∧
          ∀ w : X, B_h w v_h - ⟪γ₀_h u_h, γ₀_h w⟫_ℝ = -⟪u₀, γ₀_h w⟫_ℝ,
       ∀ w : X, (f_h - B_h u_h) (R_h (B_h w)) + ⟪u₀ - γ₀_h u_h, γ₀_h w⟫_ℝ = 0] := by
  intro R_h
  have htfae := tfae_minRes B_h γ₀_h (isRieszPreconditioner_toDual_symm (W := Y)) f_h u₀ u_h
  have h1 : (∀ w : X, ‖f_h - B_h u_h‖ ^ 2 + ‖u₀ - γ₀_h u_h‖ ^ 2 ≤
        ‖f_h - B_h w‖ ^ 2 + ‖u₀ - γ₀_h w‖ ^ 2) ↔
      (∀ w : X, minResFunctional B_h γ₀_h R_h f_h u₀ u_h ≤
        minResFunctional B_h γ₀_h R_h f_h u₀ w) := by simp_rw [R_h, minResFunctional_toDual_symm]
  have h3 : (∃ v_h : Y, (∀ μ_h : Y, ⟪v_h, μ_h⟫_ℝ + B_h u_h μ_h = f_h μ_h) ∧
        ∀ w : X, B_h w v_h - ⟪γ₀_h u_h, γ₀_h w⟫_ℝ = -⟪u₀, γ₀_h w⟫_ℝ) ↔
      (∃ v_h : Y, (isRieszPreconditioner_toDual_symm (W := Y)).toEquiv.symm v_h + B_h u_h = f_h ∧
        ∀ w : X, B_h w v_h - ⟪γ₀_h u_h, γ₀_h w⟫_ℝ = -⟪u₀, γ₀_h w⟫_ℝ) :=
    exists_congr fun v_h ↦ and_congr_left' (by
      rw [toEquiv_symm_toDual_symm, ContinuousLinearMap.ext_iff]; rfl)
  tfae_have 1 ↔ 2 := h1.trans (htfae.out 1 2)
  tfae_have 3 ↔ 2 := h3.trans (htfae.out 3 2)
  tfae_have 4 ↔ 2 := htfae.out 4 2
  tfae_finish

omit B_h γ₀_h in
/-- **Subspace Galerkin-Orthogonality Four-Way Equivalence** when `f_h = (B u)|_{V_h}` and
`u₀ = γ₀ u`. -/
theorem tfae_minRes_subspace {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (B : U →L[ℝ] StrongDual ℝ V) (γ₀ : U →L[ℝ] H)
    (U_h : Submodule ℝ U) (V_h : Submodule ℝ V) [CompleteSpace V_h]
    {M_h : StrongDual ℝ V_h →L[ℝ] V_h} {c₁ c₂ : ℝ} (hM : M_h.IsRieszPreconditioner c₁ c₂)
    (u : U) (u_h : U_h) :
    let B_h := B.bilinearComp U_h.subtypeL V_h.subtypeL
    let γ₀_h := γ₀.comp U_h.subtypeL
    let f_h := (B u).comp V_h.subtypeL
    List.TFAE
      [∀ w_h : U_h, minResFunctional B_h γ₀_h M_h f_h (γ₀ u) u_h ≤
          minResFunctional B_h γ₀_h M_h f_h (γ₀ u) w_h,
       schurOp B_h γ₀_h M_h u_h = schurRhs B_h γ₀_h M_h f_h (γ₀ u),
       ∃ v_h : V_h, hM.toEquiv.symm v_h + B_h u_h = f_h ∧
          ∀ w_h : U_h, B_h w_h v_h - ⟪γ₀_h u_h, γ₀_h w_h⟫_ℝ = -⟪γ₀ u, γ₀_h w_h⟫_ℝ,
       ∀ w_h : U_h, ((B (u - u_h.val)).comp V_h.subtypeL) (M_h (B_h w_h)) +
          ⟪γ₀ (u - u_h.val), γ₀ w_h.val⟫_ℝ = 0] := by
  intro B_h γ₀_h f_h
  have ht := tfae_minRes B_h γ₀_h hM f_h (γ₀ u) u_h
  rw [show f_h - B_h u_h = (B (u - u_h.val)).comp V_h.subtypeL by ext v_h; simp [f_h, B_h],
    show γ₀ u - γ₀_h u_h = γ₀ (u - u_h.val) from (map_sub γ₀ u u_h.val).symm] at ht
  exact ht

section Existence

variable [CompleteSpace X] (M_h : StrongDual ℝ Y →L[ℝ] Y) (hS : IsCoercive (schurOp B_h γ₀_h M_h))

/-- Canonical Lax–Milgram solution `u_h : X` of the coercive Schur complement equation. -/
def minResSolution (f_h : StrongDual ℝ Y) (u₀ : H) : X :=
  hS.solutionOfFunctional (schurRhs B_h γ₀_h M_h f_h u₀)

lemma minResSolution_def (f_h : StrongDual ℝ Y) (u₀ : H) :
    minResSolution B_h γ₀_h M_h hS f_h u₀ =
      hS.solutionOfFunctional (schurRhs B_h γ₀_h M_h f_h u₀) := by rfl

@[simp]
theorem schurOp_minResSolution (f_h : StrongDual ℝ Y) (u₀ : H) :
    schurOp B_h γ₀_h M_h (minResSolution B_h γ₀_h M_h hS f_h u₀) =
      schurRhs B_h γ₀_h M_h f_h u₀ := by
  ext w; exact hS.apply_solutionOfFunctional_eq (schurRhs B_h γ₀_h M_h f_h u₀) w

/-- Canonical saddle-point multiplier `v_h = M_h (f_h - B_h u_h) : Y`. -/
def minResMultiplier (f_h : StrongDual ℝ Y) (u₀ : H) : Y :=
  M_h (f_h - B_h (minResSolution B_h γ₀_h M_h hS f_h u₀))

lemma minResMultiplier_def (f_h : StrongDual ℝ Y) (u₀ : H) :
    minResMultiplier B_h γ₀_h M_h hS f_h u₀ =
      M_h (f_h - B_h (minResSolution B_h γ₀_h M_h hS f_h u₀)) := by rfl

include hS in
/-- Unique solvability of the coercive Schur complement equation. -/
theorem existsUnique_schurOp_eq (f_h : StrongDual ℝ Y) (u₀ : H) :
    ∃! u_h : X, schurOp B_h γ₀_h M_h u_h = schurRhs B_h γ₀_h M_h f_h u₀ :=
  ⟨minResSolution B_h γ₀_h M_h hS f_h u₀, schurOp_minResSolution B_h γ₀_h M_h hS f_h u₀,
    fun _ hu ↦ hS.eq_solutionOfFunctional fun w ↦ congr($hu w)⟩

include hS in
/-- Existence and uniqueness of the global minimizer of `minResFunctional`. -/
theorem existsUnique_minResFunctional_minimizer [CompleteSpace Y] {c₁ c₂ : ℝ}
    (hM : M_h.IsRieszPreconditioner c₁ c₂) (f_h : StrongDual ℝ Y) (u₀ : H) :
    ∃! u_h : X, ∀ w : X, minResFunctional B_h γ₀_h M_h f_h u₀ u_h ≤
      minResFunctional B_h γ₀_h M_h f_h u₀ w := by
  simp_rw [fun u_h ↦ (tfae_minRes B_h γ₀_h hM f_h u₀ u_h).out 1 2]
  exact existsUnique_schurOp_eq B_h γ₀_h M_h hS f_h u₀

include hS in
/-- Existence and uniqueness of the mixed saddle-point pair `(u_h, v_h) : X × Y`. -/
theorem existsUnique_minResSaddlePoint [CompleteSpace Y] {c₁ c₂ : ℝ}
    (hM : M_h.IsRieszPreconditioner c₁ c₂) (f_h : StrongDual ℝ Y) (u₀ : H) :
    ∃! p : X × Y, hM.toEquiv.symm p.2 + B_h p.1 = f_h ∧
      ∀ w : X, B_h w p.2 - ⟪γ₀_h p.1, γ₀_h w⟫_ℝ = -⟪u₀, γ₀_h w⟫_ℝ := by
  refine ⟨(minResSolution B_h γ₀_h M_h hS f_h u₀, minResMultiplier B_h γ₀_h M_h hS f_h u₀),
    ⟨by rw [minResMultiplier_def, hM.toEquiv_symm_apply_self, sub_add_cancel], fun w ↦ ?_⟩, ?_⟩
  · have horth := ((tfae_minRes B_h γ₀_h hM f_h u₀ _).out 2 4).mp
      (schurOp_minResSolution B_h γ₀_h M_h hS f_h u₀)
    have hw := horth w
    rw [minResMultiplier_def, hM.symm (B_h w) _]; rw [inner_sub_left] at hw; linarith
  · rintro ⟨u, v⟩ ⟨hv1, hv2⟩
    have hex : ∃ v_h : Y, hM.toEquiv.symm v_h + B_h u = f_h ∧
        ∀ w : X, B_h w v_h - ⟪γ₀_h u, γ₀_h w⟫_ℝ = -⟪u₀, γ₀_h w⟫_ℝ := ⟨v, hv1, hv2⟩
    have hu : u = minResSolution B_h γ₀_h M_h hS f_h u₀ :=
      (existsUnique_schurOp_eq B_h γ₀_h M_h hS f_h u₀).unique
        (((tfae_minRes B_h γ₀_h hM f_h u₀ u).out 3 2).mp hex)
        (schurOp_minResSolution B_h γ₀_h M_h hS f_h u₀)
    refine Prod.ext hu ?_
    rw [minResMultiplier_def, ← hu, ← hM.toEquiv_apply]
    exact (ContinuousLinearEquiv.symm_apply_eq hM.toEquiv).mp (eq_sub_of_add_eq hv1)

end Existence

end MinimalResidualSystem

/-! ### 3. Kato Projection Bound and Fortin Quasi-Best Approximation -/

/-- **Kato–Szyld Hilbert-Space Idempotent Norm Bound:** if `P : E →L[ℝ] E` is idempotent with
`‖P x‖ ≤ C * ‖x‖` (`1 ≤ C`), then `‖x - P x‖ ≤ C * ‖x‖` for every `x : E`. -/
theorem norm_sub_apply_le_of_idempotent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : E →L[ℝ] E} {C : ℝ} (hP : ∀ x : E, P (P x) = P x) (hC1 : 1 ≤ C)
    (hC : ∀ x : E, ‖P x‖ ≤ C * ‖x‖) (x : E) : ‖x - P x‖ ≤ C * ‖x‖ := by
  set u := P x; set y := x - P x; have hxy : u + y = x := by simp [u, y]
  by_cases hu : u = 0
  · rw [show y = x by simpa [hu] using hxy]; nlinarith [norm_nonneg x]
  · by_cases hy : y = 0
    · rw [hy, norm_zero]; exact mul_nonneg (by linarith) (norm_nonneg x)
    · have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
      have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
      let w : E := (‖y‖ ^ 2) • u - ⟪u, y⟫_ℝ • y
      have hPw_sq : ‖P w‖ ^ 2 = ‖y‖ ^ 4 * ‖u‖ ^ 2 := by
        rw [show P w = (‖y‖ ^ 2) • u by simp [w, u, y, map_sub, map_smul, hP x], norm_smul,
          Real.norm_of_nonneg (sq_nonneg _), mul_pow]; ring
      have hw_sq : ‖w‖ ^ 2 = ‖y‖ ^ 2 * (‖y‖ ^ 2 * ‖u‖ ^ 2 - ⟪u, y⟫_ℝ ^ 2) := by
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
          Real.norm_eq_abs, inner_smul_left, inner_smul_right]
        simp only [conj_trivial, mul_pow, sq_abs]; ring
      have hbound_sq : ‖y‖ ^ 4 * ‖u‖ ^ 2 ≤ C ^ 2 * (‖y‖ ^ 2 * (‖y‖ ^ 2 * ‖u‖ ^ 2 - ⟪u, y⟫_ℝ ^ 2)) :=
        hPw_sq ▸ hw_sq ▸ by have := mul_self_le_mul_self (norm_nonneg (P w)) (hC w); nlinarith
      have hgram : ‖y‖ ^ 2 * ‖u‖ ^ 2 - ⟪u, y⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
        rw [← hxy, norm_add_sq_real]; nlinarith [sq_nonneg (‖u‖ ^ 2 + ⟪u, y⟫_ℝ)]
      have := hbound_sq.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hgram hy_pos.le) (sq_nonneg C))
      exact le_of_sq_le_sq (by nlinarith [mul_pos hy_pos hu_pos])
        (mul_nonneg (by linarith) (norm_nonneg x))

private lemma norm_sub_le_infDist_of_forall {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (U_h : Submodule ℝ U) {K : ℝ} (hK_nn : 0 ≤ K) {u v : U}
    (h : ∀ w_h : U_h, ‖u - v‖ ≤ K * ‖u - w_h.val‖) :
    ‖u - v‖ ≤ K * Metric.infDist u (U_h : Set U) := by
  by_cases hK : K = 0
  · have h0 := h 0; rw [hK, zero_mul] at h0 ⊢; exact h0
  · have hK_pos : 0 < K := lt_of_le_of_ne hK_nn (Ne.symm hK)
    rw [← div_le_iff₀' hK_pos]
    refine (Metric.le_infDist ⟨0, U_h.zero_mem⟩).mpr fun w hw ↦ ?_
    rw [dist_eq_norm, div_le_iff₀' hK_pos]; exact h ⟨w, hw⟩

private lemma opNorm_comp_subtypeL_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (V_h : Submodule ℝ V) (φ : StrongDual ℝ V) : ‖φ.comp V_h.subtypeL‖ ≤ ‖φ‖ :=
  (φ.comp V_h.subtypeL).opNorm_le_bound (norm_nonneg _) fun v_h ↦ φ.le_opNorm v_h.val

private lemma norm_Be_sq_eq {U V H : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {B : U →L[ℝ] StrongDual ℝ V} {γ₀ : U →L[ℝ] H}
    (Be : U ≃L[ℝ] WithLp 2 (StrongDual ℝ V × H))
    (hB : ∀ u : U, (Be u).ofLp.1 = B u) (hγ : ∀ u : U, (Be u).ofLp.2 = γ₀ u) (u : U) :
    ‖Be u‖ ^ 2 = ‖B u‖ ^ 2 + ‖γ₀ u‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(Be u).ofLp.1‖ ^ 2 + ‖(Be u).ofLp.2‖ ^ 2 = _; rw [hB, hγ]

private lemma norm_le_opNorm_symm {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (e : U ≃L[ℝ] W) (u : U) :
    ‖u‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e u‖ := by
  simpa [e.symm_apply_apply] using e.symm.toContinuousLinearMap.le_opNorm (e u)

section FortinTheory

variable {U V H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Fortin dual-norm control: `‖B z_h‖ ≤ C_F * ‖(B|_{U_h × V_h}) z_h‖` for all `z_h : U_h`. -/
theorem norm_le_mul_bilinearComp_of_fortin {B : U →L[ℝ] StrongDual ℝ V}
    {U_h : Submodule ℝ U} {V_h : Submodule ℝ V} {Q_h : V →L[ℝ] V_h} {C_F : ℝ}
    (hC_F : 0 < C_F) (hQ_orth : ∀ u_h : U_h, ∀ v : V, B u_h.val (Q_h v).val = B u_h.val v)
    (hQ_bound : ‖Q_h‖ ≤ C_F) (z_h : U_h) :
    ‖B z_h.val‖ ≤ C_F * ‖(B.bilinearComp U_h.subtypeL V_h.subtypeL) z_h‖ := by
  refine (B z_h.val).opNorm_le_bound (mul_nonneg hC_F.le (norm_nonneg _)) fun v ↦ ?_
  calc ‖B z_h.val v‖ = ‖(B.bilinearComp U_h.subtypeL V_h.subtypeL) z_h (Q_h v)‖ := by
        rw [← hQ_orth z_h v]; rfl
    _ ≤ ‖(B.bilinearComp U_h.subtypeL V_h.subtypeL) z_h‖ * (C_F * ‖v‖) :=
        (((B.bilinearComp U_h.subtypeL V_h.subtypeL) z_h).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left
            ((Q_h.le_opNorm v).trans (mul_le_mul_of_nonneg_right hQ_bound (norm_nonneg v)))
            (norm_nonneg _))
    _ = C_F * ‖(B.bilinearComp U_h.subtypeL V_h.subtypeL) z_h‖ * ‖v‖ := by ring

/-- Whenever `B` does not vanish identically on `U_h`, any Fortin constant satisfies `1 ≤ C_F`. -/
lemma one_le_of_fortin {B : U →L[ℝ] StrongDual ℝ V}
    {U_h : Submodule ℝ U} {V_h : Submodule ℝ V} {Q_h : V →L[ℝ] V_h} {C_F : ℝ}
    (hC_F : 0 < C_F) (hQ_orth : ∀ u_h : U_h, ∀ v : V, B u_h.val (Q_h v).val = B u_h.val v)
    (hQ_bound : ‖Q_h‖ ≤ C_F) (hne : ∃ w_h : U_h, B w_h.val ≠ 0) : 1 ≤ C_F := by
  obtain ⟨w_h, hw⟩ := hne
  have h1 := norm_le_mul_bilinearComp_of_fortin hC_F hQ_orth hQ_bound w_h
  have h2 : ‖(B.bilinearComp U_h.subtypeL V_h.subtypeL) w_h‖ ≤ ‖B w_h.val‖ :=
    opNorm_comp_subtypeL_le V_h (B w_h.val)
  nlinarith [norm_pos_iff.mpr hw]

private def dualProdIso [CompleteSpace V] :
    WithLp 2 (StrongDual ℝ V × H) ≃ₗᵢ[ℝ] WithLp 2 (V × H) where
  toLinearEquiv :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (StrongDual ℝ V) H).trans <|
      (ContinuousLinearEquiv.prodCongr
        ((InnerProductSpace.toDual ℝ V).symm : StrongDual ℝ V ≃ₗᵢ[ℝ] V).toContinuousLinearEquiv
        (ContinuousLinearEquiv.refl ℝ H)).trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ V H).symm).toLinearEquiv
  norm_map' p := by
    have hsq : ‖((WithLp.prodContinuousLinearEquiv 2 ℝ V H).symm
        ((InnerProductSpace.toDual ℝ V).symm p.ofLp.1, p.ofLp.2))‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      change ‖(InnerProductSpace.toDual ℝ V).symm p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 =
        ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2
      rw [LinearIsometryEquiv.norm_map]
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
      (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

variable {B : U →L[ℝ] StrongDual ℝ V} {γ₀ : U →L[ℝ] H}
  (Be : U ≃L[ℝ] WithLp 2 (StrongDual ℝ V × H))
  (hB : ∀ u : U, (Be u).ofLp.1 = B u) (hγ : ∀ u : U, (Be u).ofLp.2 = γ₀ u)
  (U_h : Submodule ℝ U) (V_h : Submodule ℝ V)
  {Q_h : V →L[ℝ] V_h} {C_F : ℝ}
  (hQ_orth : ∀ u_h : U_h, ∀ v : V, B u_h.val (Q_h v).val = B u_h.val v) (hQ_bound : ‖Q_h‖ ≤ C_F)

include hB hγ hQ_orth hQ_bound

/-- Explicit discrete coercivity lower bound for `schurOp` under a Fortin operator `Q_h`:
`min (c₁ / C_F ^ 2) 1 * ‖Be.symm‖⁻¹ ^ 2 * ‖z_h‖ ^ 2 ≤ schurOp B_h γ₀_h M_h z_h z_h`. -/
theorem schurOp_coercive_bound_of_fortin (hC_F : 0 < C_F)
    {M_h : StrongDual ℝ V_h →L[ℝ] V_h} {c₁ c₂ : ℝ} (hM : M_h.IsRieszPreconditioner c₁ c₂)
    (z_h : U_h) :
    min (c₁ / C_F ^ 2) 1 * ‖Be.symm.toContinuousLinearMap‖⁻¹ ^ 2 * ‖z_h‖ ^ 2 ≤
      schurOp (B.bilinearComp U_h.subtypeL V_h.subtypeL) (γ₀.comp U_h.subtypeL) M_h z_h z_h := by
  let B_h := B.bilinearComp U_h.subtypeL V_h.subtypeL
  have hF : ‖B z_h.val‖ ^ 2 ≤ C_F ^ 2 * ‖B_h z_h‖ ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg _)
      (norm_le_mul_bilinearComp_of_fortin hC_F hQ_orth hQ_bound z_h); nlinarith
  have hS_step : min (c₁ / C_F ^ 2) 1 * ‖Be z_h.val‖ ^ 2 ≤
      schurOp B_h (γ₀.comp U_h.subtypeL) M_h z_h z_h := by
    rw [norm_Be_sq_eq Be hB hγ, schurOp_apply, real_inner_self_eq_norm_sq]
    have hγeq : ‖(γ₀.comp U_h.subtypeL) z_h‖ = ‖γ₀ z_h.val‖ := rfl; rw [hγeq]
    have hBterm : (c₁ / C_F ^ 2) * ‖B z_h.val‖ ^ 2 ≤ (B_h z_h) (M_h (B_h z_h)) :=
      (by rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hC_F)]; nlinarith [hM.pos_left] :
        (c₁ / C_F ^ 2) * ‖B z_h.val‖ ^ 2 ≤ c₁ * ‖B_h z_h‖ ^ 2).trans (hM.le_apply_self (B_h z_h))
    nlinarith [min_le_left (c₁ / C_F ^ 2) 1, min_le_right (c₁ / C_F ^ 2) 1,
      sq_nonneg ‖B z_h.val‖, sq_nonneg ‖γ₀ z_h.val‖]
  set K := ‖Be.symm.toContinuousLinearMap‖
  have hnorm_Be : K⁻¹ ^ 2 * ‖z_h‖ ^ 2 ≤ ‖Be z_h.val‖ ^ 2 := by
    by_cases hK : K = 0
    · rw [hK, inv_zero, zero_pow two_ne_zero, zero_mul]; exact sq_nonneg _
    · have hsq : ‖z_h‖ ^ 2 ≤ K ^ 2 * ‖Be z_h.val‖ ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg z_h.val) (norm_le_opNorm_symm Be z_h.val)
        change ‖z_h.val‖ ^ 2 ≤ K ^ 2 * ‖Be z_h.val‖ ^ 2; nlinarith
      rw [inv_pow, inv_mul_eq_div,
        div_le_iff₀' (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hK)))]; exact hsq
  calc min (c₁ / C_F ^ 2) 1 * K⁻¹ ^ 2 * ‖z_h‖ ^ 2
      = min (c₁ / C_F ^ 2) 1 * (K⁻¹ ^ 2 * ‖z_h‖ ^ 2) := mul_assoc _ _ _
    _ ≤ min (c₁ / C_F ^ 2) 1 * ‖Be z_h.val‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm_Be
        (le_min (div_nonneg hM.pos_left.le (sq_nonneg C_F)) zero_le_one)
    _ ≤ schurOp B_h (γ₀.comp U_h.subtypeL) M_h z_h z_h := hS_step

/-- Unconditional coercivity (`IsCoercive`) of `schurOp` under a Fortin operator `Q_h`. -/
theorem isCoercive_schurOp_of_fortin (hC_F : 0 < C_F)
    {M_h : StrongDual ℝ V_h →L[ℝ] V_h} {c₁ c₂ : ℝ} (hM : M_h.IsRieszPreconditioner c₁ c₂) :
    IsCoercive (schurOp (B.bilinearComp U_h.subtypeL V_h.subtypeL) (γ₀.comp U_h.subtypeL) M_h) := by
  set K := ‖Be.symm.toContinuousLinearMap‖
  by_cases hK : K = 0
  · refine ⟨1, zero_lt_one, fun z_h ↦ ?_⟩
    have hz : ‖z_h‖ = 0 := le_antisymm (by
      have h1 : ‖z_h.val‖ ≤ K * ‖Be z_h.val‖ := norm_le_opNorm_symm Be z_h.val
      change ‖z_h.val‖ ≤ 0; rw [hK, zero_mul] at h1; exact h1) (norm_nonneg _)
    simpa [hz] using schurOp_self_nonneg (B.bilinearComp U_h.subtypeL V_h.subtypeL)
      (γ₀.comp U_h.subtypeL) hM z_h
  · refine ⟨min (c₁ / C_F ^ 2) 1 * K⁻¹ ^ 2,
      mul_pos (lt_min (div_pos hM.pos_left (sq_pos_of_pos hC_F)) zero_lt_one)
        (sq_pos_of_pos (inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hK)))),
      fun z_h ↦ by
        rw [mul_assoc, ← sq]
        exact schurOp_coercive_bound_of_fortin Be hB hγ U_h V_h hQ_orth hQ_bound hC_F hM z_h⟩

/-- **Preconditioned Fortin Quasi-Best Approximation (General `0 < C_F` Form):**
`‖u - u_h‖ ≤ √(max c₂ 1 / min c₁ 1) * max C_F 1 * ‖Be‖ * ‖Be.symm‖ * ‖u - w_h‖`. -/
theorem norm_sub_le_precond_of_fortin [CompleteSpace V] [CompleteSpace U_h] (hC_F : 0 < C_F)
    {M_h : StrongDual ℝ V_h →L[ℝ] V_h} {c₁ c₂ : ℝ} (hM : M_h.IsRieszPreconditioner c₁ c₂)
    (u : U) {u_h : U_h}
    (hu_h : schurOp (B.bilinearComp U_h.subtypeL V_h.subtypeL) (γ₀.comp U_h.subtypeL) M_h u_h =
      schurRhs (B.bilinearComp U_h.subtypeL V_h.subtypeL) (γ₀.comp U_h.subtypeL) M_h
        ((B u).comp V_h.subtypeL) (γ₀ u))
    (w_h : U_h) :
    ‖u - u_h.val‖ ≤ Real.sqrt (max c₂ 1 / min c₁ 1) * max C_F 1 *
      ‖Be.toContinuousLinearMap‖ * ‖Be.symm.toContinuousLinearMap‖ * ‖u - w_h.val‖ := by
  let B_h := B.bilinearComp U_h.subtypeL V_h.subtypeL; let γ₀_h := γ₀.comp U_h.subtypeL
  have hS := isCoercive_schurOp_of_fortin Be hB hγ U_h V_h hQ_orth hQ_bound hC_F hM
  let rhsMap : U →L[ℝ] StrongDual ℝ U_h :=
    (B.bilinearComp (ContinuousLinearMap.id ℝ U) V_h.subtypeL).bilinearComp
        (ContinuousLinearMap.id ℝ U) (M_h.comp B_h) +
      (realInnerForm H).bilinearComp γ₀ γ₀_h
  have hrhs : ∀ z : U, rhsMap z = schurRhs B_h γ₀_h M_h ((B z).comp V_h.subtypeL) (γ₀ z) :=
    fun _ ↦ by ext _; rfl
  let R_h : U →L[ℝ] U := U_h.subtypeL.comp (hS.solutionOfFunctional.comp rhsMap)
  have hR_self : ∀ z_h : U_h, R_h z_h.val = z_h.val := fun z_h ↦
    congrArg Subtype.val (hS.eq_solutionOfFunctional fun _ ↦ rfl).symm
  have hR_u : R_h u = u_h.val := congrArg Subtype.val (hS.eq_solutionOfFunctional fun x ↦ by
    change schurOp B_h γ₀_h M_h u_h x = rhsMap u x; rw [hrhs]; exact congr($hu_h x)).symm
  let e : WithLp 2 (StrongDual ℝ V × H) ≃ₗᵢ[ℝ] WithLp 2 (V × H) := dualProdIso
  let T : U ≃L[ℝ] WithLp 2 (V × H) := Be.trans e.toContinuousLinearEquiv
  have hT_norm : ∀ z : U, ‖T z‖ = ‖Be z‖ := fun z ↦ e.norm_map (Be z)
  let P : WithLp 2 (V × H) →L[ℝ] WithLp 2 (V × H) :=
    T.toContinuousLinearMap.comp (R_h.comp T.symm.toContinuousLinearMap)
  have hP_idem : ∀ x, P (P x) = P x := fun x ↦ by
    change T (R_h (T.symm (T (R_h (T.symm x))))) = T (R_h (T.symm x))
    rw [T.symm_apply_apply]; exact congrArg T (hR_self _)
  set C := Real.sqrt (max c₂ 1 / min c₁ 1) * max C_F 1
  have hmin_pos : 0 < min c₁ 1 := lt_min hM.pos_left zero_lt_one
  have hC1 : 1 ≤ C := by
    have : (1 : ℝ) ≤ Real.sqrt (max c₂ 1 / min c₁ 1) := by
      simpa [Real.sqrt_one] using Real.sqrt_le_sqrt
        ((one_le_div hmin_pos).mpr ((min_le_right _ _).trans (le_max_right _ _)))
    nlinarith [le_max_right C_F 1]
  have hP_bound : ∀ x, ‖P x‖ ≤ C * ‖x‖ := fun x ↦ by
    set z := T.symm x; set z_h := hS.solutionOfFunctional (rhsMap z)
    have hz_sol : schurOp B_h γ₀_h M_h z_h =
        schurRhs B_h γ₀_h M_h ((B z).comp V_h.subtypeL) (γ₀ z) := by
      ext y; rw [← hrhs z]; exact hS.apply_solutionOfFunctional_eq (rhsMap z) y
    change ‖T z_h.val‖ ≤ C * ‖x‖; rw [← T.apply_symm_apply x, hT_norm, hT_norm]
    have hF_sq : ‖B z_h.val‖ ^ 2 ≤ (max C_F 1) ^ 2 * ‖B_h z_h‖ ^ 2 := by
      have h1 := (norm_le_mul_bilinearComp_of_fortin hC_F hQ_orth hQ_bound z_h).trans
        (mul_le_mul_of_nonneg_right (le_max_left C_F 1) (norm_nonneg _))
      have := mul_self_le_mul_self (norm_nonneg _) h1; nlinarith
    have hS_le : schurOp B_h γ₀_h M_h z_h z_h ≤ max c₂ 1 * ‖Be z‖ ^ 2 := by
      have hpyth :=
        minResFunctional_pythagoras B_h γ₀_h hM ((B z).comp V_h.subtypeL) (γ₀ z) hz_sol 0
      have hnn := minResFunctional_nonneg B_h γ₀_h hM ((B z).comp V_h.subtypeL) (γ₀ z) z_h
      have : schurOp B_h γ₀_h M_h (0 - z_h) (0 - z_h) = schurOp B_h γ₀_h M_h z_h z_h := by
        simp [zero_sub]; ring
      have h0_le : minResFunctional B_h γ₀_h M_h ((B z).comp V_h.subtypeL) (γ₀ z) 0 ≤
          max c₂ 1 * ‖Be z‖ ^ 2 := by
        rw [minResFunctional_def, map_zero, map_zero, sub_zero, sub_zero, norm_Be_sq_eq Be hB hγ]
        have : ‖(B z).comp V_h.subtypeL‖ ^ 2 ≤ ‖B z‖ ^ 2 := by
          nlinarith [opNorm_comp_subtypeL_le V_h (B z), norm_nonneg ((B z).comp V_h.subtypeL),
            norm_nonneg (B z)]
        nlinarith [hM.apply_self_le ((B z).comp V_h.subtypeL), le_max_left c₂ 1, le_max_right c₂ 1,
          hM.pos_right, sq_nonneg ‖B z‖, sq_nonneg ‖γ₀ z‖]
      linarith
    have hBe_le : ‖Be z_h.val‖ ^ 2 ≤
        ((max C_F 1) ^ 2 / min c₁ 1) * schurOp B_h γ₀_h M_h z_h z_h := by
      rw [norm_Be_sq_eq Be hB hγ, schurOp_apply, real_inner_self_eq_norm_sq]
      have hγeq : ‖γ₀_h z_h‖ = ‖γ₀ z_h.val‖ := rfl; rw [hγeq]
      have hB_est : ‖B z_h.val‖ ^ 2 ≤
          ((max C_F 1) ^ 2 / min c₁ 1) * ((B_h z_h) (M_h (B_h z_h))) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hmin_pos]
        nlinarith [hM.le_apply_self (B_h z_h), min_le_left c₁ 1, sq_nonneg ‖B_h z_h‖]
      have : 1 ≤ (max C_F 1) ^ 2 / min c₁ 1 :=
        (one_le_div hmin_pos).mpr (by nlinarith [min_le_right c₁ 1, le_max_right C_F 1])
      nlinarith [sq_nonneg ‖γ₀ z_h.val‖]
    have hsq : ‖Be z_h.val‖ ^ 2 ≤ (C * ‖Be z‖) ^ 2 := by
      rw [mul_pow, mul_pow,
        Real.sq_sqrt (div_nonneg (le_trans zero_le_one (le_max_right _ _)) hmin_pos.le)]
      calc ‖Be z_h.val‖ ^ 2 ≤ ((max C_F 1) ^ 2 / min c₁ 1) * (max c₂ 1 * ‖Be z‖ ^ 2) :=
            hBe_le.trans (mul_le_mul_of_nonneg_left hS_le (div_nonneg (sq_nonneg _) hmin_pos.le))
        _ = max c₂ 1 / min c₁ 1 * (max C_F 1) ^ 2 * ‖Be z‖ ^ 2 := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg (by linarith) (norm_nonneg _))
  have hT_sub : T (u - R_h u) = T (u - w_h.val) - P (T (u - w_h.val)) := by
    rw [show u - R_h u =
        (u - w_h.val) - R_h (u - w_h.val) by rw [map_sub, hR_self w_h]; abel, map_sub]
    congr 1; change T (R_h (u - w_h.val)) = T (R_h (T.symm (T (u - w_h.val))))
    rw [T.symm_apply_apply]
  rw [← hR_u]
  calc ‖u - R_h u‖ ≤ ‖Be.symm.toContinuousLinearMap‖ * ‖T (u - R_h u)‖ := by
        rw [hT_norm]; exact norm_le_opNorm_symm Be _
    _ = ‖Be.symm.toContinuousLinearMap‖ * ‖T (u - w_h.val) - P (T (u - w_h.val))‖ := by rw [hT_sub]
    _ ≤ ‖Be.symm.toContinuousLinearMap‖ * (C * ‖T (u - w_h.val)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_apply_le_of_idempotent hP_idem hC1 hP_bound _)
          (norm_nonneg _)
    _ ≤ ‖Be.symm.toContinuousLinearMap‖ * (C * (‖Be.toContinuousLinearMap‖ * ‖u - w_h.val‖)) := by
        rw [hT_norm]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Be.toContinuousLinearMap.le_opNorm _) (by linarith)) (norm_nonneg _)
    _ = C * ‖Be.toContinuousLinearMap‖ * ‖Be.symm.toContinuousLinearMap‖ * ‖u - w_h.val‖ := by ring

/-- **Preconditioned Fortin Quasi-Best Approximation** under `1 ≤ C_F`:
`‖u - u_h‖ ≤ √(max c₂ 1 / min c₁ 1) * C_F * ‖Be‖ * ‖Be.symm‖ * ‖u - w_h‖`. -/
theorem norm_sub_le_precond_of_fortin_of_one_le [CompleteSpace V] [CompleteSpace U_h]
    (hC_F : 1 ≤ C_F) {M_h : StrongDual ℝ V_h →L[ℝ] V_h} {c₁ c₂ : ℝ}
    (hM : M_h.IsRieszPreconditioner c₁ c₂) (u : U) {u_h : U_h}
    (hu_h : schurOp (B.bilinearComp U_h.subtypeL V_h.subtypeL) (γ₀.comp U_h.subtypeL) M_h u_h =
      schurRhs (B.bilinearComp U_h.subtypeL V_h.subtypeL) (γ₀.comp U_h.subtypeL) M_h
        ((B u).comp V_h.subtypeL) (γ₀ u)) (w_h : U_h) :
    ‖u - u_h.val‖ ≤ Real.sqrt (max c₂ 1 / min c₁ 1) * C_F *
      ‖Be.toContinuousLinearMap‖ * ‖Be.symm.toContinuousLinearMap‖ * ‖u - w_h.val‖ := by
  simpa only [max_eq_left hC_F] using
    norm_sub_le_precond_of_fortin Be hB hγ U_h V_h hQ_orth hQ_bound (by linarith) hM u hu_h w_h

/-- **Preconditioned Fortin Best-Approximation Distance Bound** against `Metric.infDist u U_h`. -/
theorem norm_sub_le_precond_infDist_of_fortin_of_one_le [CompleteSpace V] [CompleteSpace U_h]
    (hC_F : 1 ≤ C_F) {M_h : StrongDual ℝ V_h →L[ℝ] V_h} {c₁ c₂ : ℝ}
    (hM : M_h.IsRieszPreconditioner c₁ c₂) (u : U) {u_h : U_h}
    (hu_h : schurOp (B.bilinearComp U_h.subtypeL V_h.subtypeL) (γ₀.comp U_h.subtypeL) M_h u_h =
      schurRhs (B.bilinearComp U_h.subtypeL V_h.subtypeL) (γ₀.comp U_h.subtypeL) M_h
        ((B u).comp V_h.subtypeL) (γ₀ u)) :
    ‖u - u_h.val‖ ≤ Real.sqrt (max c₂ 1 / min c₁ 1) * C_F *
      ‖Be.toContinuousLinearMap‖ * ‖Be.symm.toContinuousLinearMap‖ *
      Metric.infDist u (U_h : Set U) :=
  norm_sub_le_infDist_of_forall U_h (by positivity)
    (norm_sub_le_precond_of_fortin_of_one_le Be hB hγ U_h V_h hQ_orth hQ_bound hC_F hM u hu_h)

/-- **Exact-Riesz Fortin Quasi-Best Approximation:**
`‖u - u_h‖ ≤ C_F * ‖Be‖ * ‖Be.symm‖ * ‖u - w_h‖`. -/
theorem norm_sub_le_exact_of_fortin_of_one_le [CompleteSpace V] [CompleteSpace U_h]
    [CompleteSpace V_h] (hC_F : 1 ≤ C_F) (u : U) {u_h : U_h}
    (hu_h : ∀ w_h : U_h,
      ‖(B u).comp V_h.subtypeL - (B.bilinearComp U_h.subtypeL V_h.subtypeL) u_h‖ ^ 2 +
          ‖γ₀ u - γ₀ u_h.val‖ ^ 2 ≤
        ‖(B u).comp V_h.subtypeL - (B.bilinearComp U_h.subtypeL V_h.subtypeL) w_h‖ ^ 2 +
          ‖γ₀ u - γ₀ w_h.val‖ ^ 2) (w_h : U_h) :
    ‖u - u_h.val‖ ≤ C_F * ‖Be.toContinuousLinearMap‖ * ‖Be.symm.toContinuousLinearMap‖ *
      ‖u - w_h.val‖ := by
  have hS := ((tfae_minRes_exact (B.bilinearComp U_h.subtypeL V_h.subtypeL)
    (γ₀.comp U_h.subtypeL) ((B u).comp V_h.subtypeL) (γ₀ u) u_h).out 1 2).mp hu_h
  simpa only [max_self, min_self, div_one, Real.sqrt_one, one_mul] using
    norm_sub_le_precond_of_fortin_of_one_le Be hB hγ U_h V_h hQ_orth hQ_bound hC_F
      (isRieszPreconditioner_toDual_symm (W := V_h)) u hS w_h

/-- **Exact-Riesz Fortin Best-Approximation Distance Bound:**
`‖u - u_h‖ ≤ C_F * ‖Be‖ * ‖Be.symm‖ * Metric.infDist u U_h`. -/
theorem norm_sub_le_exact_infDist_of_fortin_of_one_le [CompleteSpace V] [CompleteSpace U_h]
    [CompleteSpace V_h] (hC_F : 1 ≤ C_F) (u : U) {u_h : U_h}
    (hu_h : ∀ w_h : U_h,
      ‖(B u).comp V_h.subtypeL - (B.bilinearComp U_h.subtypeL V_h.subtypeL) u_h‖ ^ 2 +
          ‖γ₀ u - γ₀ u_h.val‖ ^ 2 ≤
        ‖(B u).comp V_h.subtypeL - (B.bilinearComp U_h.subtypeL V_h.subtypeL) w_h‖ ^ 2 +
          ‖γ₀ u - γ₀ w_h.val‖ ^ 2) :
    ‖u - u_h.val‖ ≤ C_F * ‖Be.toContinuousLinearMap‖ * ‖Be.symm.toContinuousLinearMap‖ *
      Metric.infDist u (U_h : Set U) :=
  norm_sub_le_infDist_of_forall U_h (by positivity)
    (norm_sub_le_exact_of_fortin_of_one_le Be hB hγ U_h V_h hQ_orth hQ_bound hC_F u hu_h)

end FortinTheory

section HomogeneousSpecialization

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private abbrev H0 := EuclideanSpace ℝ (Fin 0)

private def prodH0Iso (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    F ≃ₗᵢ[ℝ] WithLp 2 (F × H0) where
  toFun x := WithLp.toLp 2 (x, 0)
  invFun p := p.ofLp.1
  map_add' x y := by apply WithLp.ofLp_injective 2; exact Prod.ext rfl (add_zero 0).symm
  map_smul' c x := by apply WithLp.ofLp_injective 2; exact Prod.ext rfl (smul_zero c).symm
  left_inv _ := rfl
  right_inv p := by apply WithLp.ofLp_injective 2; exact Prod.ext rfl (Subsingleton.elim _ _)
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 (x, (0 : H0))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖x‖ ^ 2 + ‖(0 : H0)‖ ^ 2 = ‖x‖ ^ 2; simp
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
      (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

variable (B : U ≃L[ℝ] StrongDual ℝ V) (U_h : Submodule ℝ U) (V_h : Submodule ℝ V)
  {Q_h : V →L[ℝ] V_h} {C_F : ℝ}
  (hQ_orth : ∀ u_h : U_h, ∀ v : V, B u_h.val (Q_h v).val = B u_h.val v) (hQ_bound : ‖Q_h‖ ≤ C_F)

include hQ_orth hQ_bound

/-- **Homogeneous (`γ₀ = 0`) Discrete Coercivity:** `schurOp B_h 0 M_h` is coercive. -/
theorem isCoercive_schurOp_homog_of_fortin (hC_F : 0 < C_F)
    {M_h : StrongDual ℝ V_h →L[ℝ] V_h} {c₁ c₂ : ℝ} (hM : M_h.IsRieszPreconditioner c₁ c₂) :
    IsCoercive (schurOp (B.toContinuousLinearMap.bilinearComp U_h.subtypeL V_h.subtypeL)
      (0 : U_h →L[ℝ] ℝ) M_h) := by
  let Be := B.trans (prodH0Iso (StrongDual ℝ V)).toContinuousLinearEquiv
  have hS := isCoercive_schurOp_of_fortin (B := B.toContinuousLinearMap) (γ₀ := (0 : U →L[ℝ] H0))
    Be (fun _ ↦ rfl) (fun _ ↦ rfl) U_h V_h hQ_orth hQ_bound hC_F hM
  rw [show schurOp (B.toContinuousLinearMap.bilinearComp U_h.subtypeL V_h.subtypeL)
      (0 : U_h →L[ℝ] ℝ) M_h =
      schurOp (B.toContinuousLinearMap.bilinearComp U_h.subtypeL V_h.subtypeL)
        ((0 : U →L[ℝ] H0).comp U_h.subtypeL) M_h by ext u w; simp [schurOp_apply]]
  exact hS

/-- **Homogeneous (`γ₀ = 0`) Preconditioned Fortin Quasi-Best Approximation** with sharp
condition-number factor `√(c₂ / c₁)` (derived by scaling `M_h ↦ c₁⁻¹ • M_h`). -/
theorem norm_sub_le_homog_precond_of_fortin [CompleteSpace V] [CompleteSpace U_h]
    (hC_F : 1 ≤ C_F) {M_h : StrongDual ℝ V_h →L[ℝ] V_h} {c₁ c₂ : ℝ}
    (hM : M_h.IsRieszPreconditioner c₁ c₂) (hc : c₁ ≤ c₂) (u : U) {u_h : U_h}
    (hu_h : schurOp (B.toContinuousLinearMap.bilinearComp U_h.subtypeL V_h.subtypeL)
        (0 : U_h →L[ℝ] ℝ) M_h u_h =
      schurRhs (B.toContinuousLinearMap.bilinearComp U_h.subtypeL V_h.subtypeL)
        (0 : U_h →L[ℝ] ℝ) M_h ((B u).comp V_h.subtypeL) 0) (w_h : U_h) :
    ‖u - u_h.val‖ ≤ Real.sqrt (c₂ / c₁) * C_F *
      ‖B.toContinuousLinearMap‖ * ‖B.symm.toContinuousLinearMap‖ * ‖u - w_h.val‖ := by
  let e := prodH0Iso (StrongDual ℝ V); let Be := B.trans e.toContinuousLinearEquiv
  have hM' : (c₁⁻¹ • M_h).IsRieszPreconditioner 1 (c₂ / c₁) := by
    simpa [inv_mul_cancel₀ hM.pos_left.ne', inv_mul_eq_div] using hM.smul (inv_pos.mpr hM.pos_left)
  have hu' : schurOp (B.toContinuousLinearMap.bilinearComp U_h.subtypeL V_h.subtypeL)
      ((0 : U →L[ℝ] H0).comp U_h.subtypeL) (c₁⁻¹ • M_h) u_h =
      schurRhs (B.toContinuousLinearMap.bilinearComp U_h.subtypeL V_h.subtypeL)
        ((0 : U →L[ℝ] H0).comp U_h.subtypeL) (c₁⁻¹ • M_h) ((B u).comp V_h.subtypeL)
        ((0 : U →L[ℝ] H0) u) := by
    ext w; have hw := congr($hu_h w)
    simp only [schurOp_apply, schurRhs_apply, comp_apply, zero_apply, inner_zero_left, add_zero,
      smul_apply, map_smul, smul_eq_mul] at hw ⊢; rw [hw]
  have hBe_norm : ‖Be.toContinuousLinearMap‖ = ‖B.toContinuousLinearMap‖ := le_antisymm
    (opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      change ‖e (B x)‖ ≤ _; rw [e.norm_map]; exact B.toContinuousLinearMap.le_opNorm x)
    (opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      change ‖B x‖ ≤ _; rw [← e.norm_map (B x)]; exact Be.toContinuousLinearMap.le_opNorm x)
  have hBes_norm : ‖Be.symm.toContinuousLinearMap‖ = ‖B.symm.toContinuousLinearMap‖ := le_antisymm
    (opNorm_le_bound _ (norm_nonneg _) fun p ↦ by
      change ‖B.symm (e.symm p)‖ ≤ _
      simpa [e.symm.norm_map] using B.symm.toContinuousLinearMap.le_opNorm (e.symm p))
    (opNorm_le_bound _ (norm_nonneg _) fun φ ↦ by
      simpa [Be, e.norm_map] using Be.symm.toContinuousLinearMap.le_opNorm (e φ))
  have hbound := norm_sub_le_precond_of_fortin_of_one_le (B := B.toContinuousLinearMap)
    (γ₀ := (0 : U →L[ℝ] H0)) Be (fun _ ↦ rfl) (fun _ ↦ rfl) U_h V_h hQ_orth hQ_bound
    hC_F hM' u hu' w_h
  rw [hBe_norm, hBes_norm, min_self, div_one,
    max_eq_left ((one_le_div hM.pos_left).mpr hc)] at hbound
  exact hbound

/-- **Homogeneous (`γ₀ = 0`) Exact-Riesz Fortin Quasi-Best Approximation:**
`‖u - u_h‖ ≤ C_F * ‖B‖ * ‖B.symm‖ * ‖u - w_h‖`. -/
theorem norm_sub_le_homog_exact_of_fortin [CompleteSpace V] [CompleteSpace U_h] [CompleteSpace V_h]
    (hC_F : 1 ≤ C_F) (u : U) {u_h : U_h}
    (hu_h : ∀ w_h : U_h,
      ‖(B u).comp V_h.subtypeL -
          (B.toContinuousLinearMap.bilinearComp U_h.subtypeL V_h.subtypeL) u_h‖ ^ 2 ≤
        ‖(B u).comp V_h.subtypeL -
          (B.toContinuousLinearMap.bilinearComp U_h.subtypeL V_h.subtypeL) w_h‖ ^ 2) (w_h : U_h) :
    ‖u - u_h.val‖ ≤ C_F * ‖B.toContinuousLinearMap‖ * ‖B.symm.toContinuousLinearMap‖ *
      ‖u - w_h.val‖ := by
  have hS := ((tfae_minRes_exact (B.toContinuousLinearMap.bilinearComp U_h.subtypeL V_h.subtypeL)
    (0 : U_h →L[ℝ] ℝ) ((B u).comp V_h.subtypeL) 0 u_h).out 1 2).mp
      (fun w ↦ by simpa using hu_h w)
  simpa only [div_one, Real.sqrt_one, one_mul] using
    norm_sub_le_homog_precond_of_fortin B U_h V_h hQ_orth hQ_bound hC_F
      (isRieszPreconditioner_toDual_symm (W := V_h)) le_rfl u hS w_h

end HomogeneousSpecialization

/-! ### 4. Built-in A Posteriori Error Estimator Equivalence -/

section APosteriori

variable {U V H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The squared computable minimal-residual a posteriori error estimator
`η²(u_h) = (f_h - B_h u_h) (M_h (f_h - B_h u_h)) + ‖u₀ - γ₀_h u_h‖ ^ 2`. -/
def minResErrorEstSq (B_h : U →L[ℝ] StrongDual ℝ V) (γ₀_h : U →L[ℝ] H)
    (M_h : StrongDual ℝ V →L[ℝ] V) (f_h : StrongDual ℝ V) (u₀ : H) (u_h : U) : ℝ :=
  minResFunctional B_h γ₀_h M_h f_h u₀ u_h

lemma minResErrorEstSq_def (B_h : U →L[ℝ] StrongDual ℝ V) (γ₀_h : U →L[ℝ] H)
    (M_h : StrongDual ℝ V →L[ℝ] V) (f_h : StrongDual ℝ V) (u₀ : H) (u_h : U) :
    minResErrorEstSq B_h γ₀_h M_h f_h u₀ u_h = minResFunctional B_h γ₀_h M_h f_h u₀ u_h := by rfl

lemma minResErrorEstSq_nonneg (B_h : U →L[ℝ] StrongDual ℝ V) (γ₀_h : U →L[ℝ] H)
    {M_h : StrongDual ℝ V →L[ℝ] V} {c₁ c₂ : ℝ} (hM : M_h.IsRieszPreconditioner c₁ c₂)
    (f_h : StrongDual ℝ V) (u₀ : H) (u_h : U) : 0 ≤ minResErrorEstSq B_h γ₀_h M_h f_h u₀ u_h :=
  minResFunctional_nonneg B_h γ₀_h hM f_h u₀ u_h

private lemma opNorm_sub_fortin_le {V_h : Submodule ℝ V} {Q_h : V →L[ℝ] V_h} {C_F : ℝ}
    (hC_F : 0 < C_F) (hQ_bound : ‖Q_h‖ ≤ C_F) :
    ‖ContinuousLinearMap.id ℝ V - V_h.subtypeL.comp Q_h‖ ≤ 1 + C_F := by
  refine opNorm_le_bound _ (by linarith) fun v ↦ ?_
  simp only [sub_apply, id_apply, comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
  calc ‖v - (Q_h v).val‖ ≤ ‖v‖ + ‖Q_h v‖ := norm_sub_le _ _
    _ ≤ ‖v‖ + C_F * ‖v‖ := by
        gcongr; exact (Q_h.le_opNorm v).trans (mul_le_mul_of_nonneg_right hQ_bound (norm_nonneg v))
    _ = (1 + C_F) * ‖v‖ := by ring

/-- Fortin annihilation shows `(f - B u_h) ∘ (1 - Q_h) = f ∘ (1 - Q_h)`. -/
theorem residual_comp_sub_fortin_eq {B : U →L[ℝ] StrongDual ℝ V}
    {U_h : Submodule ℝ U} {V_h : Submodule ℝ V} {Q_h : V →L[ℝ] V_h}
    (hQ_orth : ∀ u_h : U_h, ∀ v : V, B u_h.val (Q_h v).val = B u_h.val v)
    (f : StrongDual ℝ V) (u_h : U_h) :
    (f - B u_h.val).comp (ContinuousLinearMap.id ℝ V - V_h.subtypeL.comp Q_h) =
      f.comp (ContinuousLinearMap.id ℝ V - V_h.subtypeL.comp Q_h) := by
  ext v; simp only [comp_apply, sub_apply, id_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    map_sub, hQ_orth u_h v]; ring

/-- Perturbation bound for the Fortin data-oscillation term against an approximate `f_tilde`. -/
theorem osc_le_of_approx {V_h : Submodule ℝ V} {Q_h : V →L[ℝ] V_h} {C_F : ℝ}
    (hC_F : 0 < C_F) (hQ_bound : ‖Q_h‖ ≤ C_F) (f f_tilde : StrongDual ℝ V) :
    ‖f.comp (ContinuousLinearMap.id ℝ V - V_h.subtypeL.comp Q_h)‖ ≤
      (1 + C_F) * ‖f - f_tilde‖ +
        ‖f_tilde.comp (ContinuousLinearMap.id ℝ V - V_h.subtypeL.comp Q_h)‖ := by
  set D := ContinuousLinearMap.id ℝ V - V_h.subtypeL.comp Q_h
  rw [show f.comp D = (f - f_tilde).comp D + f_tilde.comp D by ext v; simp]
  have h1 : ‖(f - f_tilde).comp D‖ ≤ (1 + C_F) * ‖f - f_tilde‖ :=
    (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left (opNorm_sub_fortin_le hC_F hQ_bound)
      (norm_nonneg _)).trans_eq (mul_comm _ _))
  linarith [norm_add_le ((f - f_tilde).comp D) (f_tilde.comp D)]

variable {B : U →L[ℝ] StrongDual ℝ V} {γ₀ : U →L[ℝ] H}
  (Be : U ≃L[ℝ] WithLp 2 (StrongDual ℝ V × H))
  (hB : ∀ u : U, (Be u).ofLp.1 = B u) (hγ : ∀ u : U, (Be u).ofLp.2 = γ₀ u)
  (U_h : Submodule ℝ U) (V_h : Submodule ℝ V)

include hB hγ

/-- **Global Efficiency of the Computable Error Estimator (oscillation-free):**
`minResErrorEstSq ≤ max c₂ 1 * ‖Be‖ ^ 2 * ‖u - u_h‖ ^ 2`. -/
theorem minResErrorEstSq_le_norm_sub_sq
    {M_h : StrongDual ℝ V_h →L[ℝ] V_h} {c₁ c₂ : ℝ} (hM : M_h.IsRieszPreconditioner c₁ c₂)
    {f : StrongDual ℝ V} {u₀ : H} {u : U} (huB : B u = f) (hu0 : γ₀ u = u₀) (u_h : U_h) :
    minResErrorEstSq (B.bilinearComp U_h.subtypeL V_h.subtypeL)
        (γ₀.comp U_h.subtypeL) M_h (f.comp V_h.subtypeL) u₀ u_h ≤
      max c₂ 1 * ‖Be.toContinuousLinearMap‖ ^ 2 * ‖u - u_h.val‖ ^ 2 := by
  rw [minResErrorEstSq_def, minResFunctional_def,
    show f.comp V_h.subtypeL - (B.bilinearComp U_h.subtypeL V_h.subtypeL) u_h =
      (B (u - u_h.val)).comp V_h.subtypeL by ext v_h; simp [map_sub, huB],
    show u₀ - (γ₀.comp U_h.subtypeL) u_h = γ₀ (u - u_h.val) by simp [map_sub, hu0]]
  have hres_sq : ‖(B (u - u_h.val)).comp V_h.subtypeL‖ ^ 2 ≤ ‖B (u - u_h.val)‖ ^ 2 := by
    nlinarith [opNorm_comp_subtypeL_le V_h (B (u - u_h.val)),
      norm_nonneg ((B (u - u_h.val)).comp V_h.subtypeL), norm_nonneg (B (u - u_h.val))]
  have hBe_sq : ‖B (u - u_h.val)‖ ^ 2 + ‖γ₀ (u - u_h.val)‖ ^ 2 ≤
      ‖Be.toContinuousLinearMap‖ ^ 2 * ‖u - u_h.val‖ ^ 2 := by
    rw [← norm_Be_sq_eq Be hB hγ]
    have h2 : ‖Be (u - u_h.val)‖ ≤ ‖Be.toContinuousLinearMap‖ * ‖u - u_h.val‖ :=
      Be.toContinuousLinearMap.le_opNorm (u - u_h.val)
    have := mul_self_le_mul_self (norm_nonneg _) h2; nlinarith
  nlinarith [hM.apply_self_le ((B (u - u_h.val)).comp V_h.subtypeL), le_max_left c₂ 1,
    le_max_right c₂ 1, hM.pos_right, sq_nonneg ‖B (u - u_h.val)‖, sq_nonneg ‖γ₀ (u - u_h.val)‖]

variable {Q_h : V →L[ℝ] V_h} {C_F : ℝ} (hC_F : 0 < C_F)
  (hQ_orth : ∀ u_h : U_h, ∀ v : V, B u_h.val (Q_h v).val = B u_h.val v) (hQ_bound : ‖Q_h‖ ≤ C_F)

include hC_F hQ_orth hQ_bound

/-- **A Posteriori Reliability (Non-Squared Form):** valid for any candidate `u_h : U_h`. -/
theorem norm_sub_le_minResErrorEst_add_osc
    {M_h : StrongDual ℝ V_h →L[ℝ] V_h} {c₁ c₂ : ℝ} (hM : M_h.IsRieszPreconditioner c₁ c₂)
    {f : StrongDual ℝ V} {u₀ : H} {u : U} (huB : B u = f) (hu0 : γ₀ u = u₀) (u_h : U_h) :
    ‖u - u_h.val‖ ≤ ‖Be.symm.toContinuousLinearMap‖ *
      (Real.sqrt (max (C_F ^ 2 / c₁) 1) *
          Real.sqrt (minResErrorEstSq (B.bilinearComp U_h.subtypeL V_h.subtypeL)
            (γ₀.comp U_h.subtypeL) M_h (f.comp V_h.subtypeL) u₀ u_h) +
        ‖f.comp (ContinuousLinearMap.id ℝ V - V_h.subtypeL.comp Q_h)‖) := by
  let B_h := B.bilinearComp U_h.subtypeL V_h.subtypeL
  let γ₀_h := γ₀.comp U_h.subtypeL; let f_h := f.comp V_h.subtypeL
  set D := ContinuousLinearMap.id ℝ V - V_h.subtypeL.comp Q_h; set osc := ‖f.comp D‖
  have hres_bound : ‖B (u - u_h.val)‖ ≤ C_F * ‖f_h - B_h u_h‖ + osc := by
    refine (B (u - u_h.val)).opNorm_le_bound (by positivity) fun v ↦ ?_
    rw [show B (u - u_h.val) v = (f_h - B_h u_h) (Q_h v) + (f.comp D) v by
      simp only [map_sub, huB, sub_apply, f_h, B_h, D, comp_apply, bilinearComp_apply,
        Submodule.coe_subtypeL, Submodule.coe_subtype, id_apply, hQ_orth u_h v]; ring]
    calc ‖(f_h - B_h u_h) (Q_h v) + (f.comp D) v‖
        ≤ ‖f_h - B_h u_h‖ * ‖Q_h v‖ + osc * ‖v‖ := (norm_add_le _ _).trans
          (add_le_add ((f_h - B_h u_h).le_opNorm _) ((f.comp D).le_opNorm v))
      _ ≤ ‖f_h - B_h u_h‖ * (C_F * ‖v‖) + osc * ‖v‖ := by
          gcongr
          exact (Q_h.le_opNorm v).trans (mul_le_mul_of_nonneg_right hQ_bound (norm_nonneg v))
      _ = (C_F * ‖f_h - B_h u_h‖ + osc) * ‖v‖ := by ring
  set A := Real.sqrt (max (C_F ^ 2 / c₁) 1) * Real.sqrt (minResErrorEstSq B_h γ₀_h M_h f_h u₀ u_h)
  have hA_sq : C_F ^ 2 * ‖f_h - B_h u_h‖ ^ 2 + ‖u₀ - γ₀_h u_h‖ ^ 2 ≤ A ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_trans zero_le_one (le_max_right _ _)),
      Real.sq_sqrt (minResErrorEstSq_nonneg B_h γ₀_h hM f_h u₀ u_h),
      minResErrorEstSq_def, minResFunctional_def]
    have h1 : C_F ^ 2 * ‖f_h - B_h u_h‖ ^ 2 ≤
        (C_F ^ 2 / c₁) * (f_h - B_h u_h) (M_h (f_h - B_h u_h)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hM.pos_left]
      nlinarith [hM.le_apply_self (f_h - B_h u_h), sq_nonneg C_F]
    nlinarith [le_max_left (C_F ^ 2 / c₁) 1, le_max_right (C_F ^ 2 / c₁) 1,
      hM.apply_self_nonneg (f_h - B_h u_h), sq_nonneg ‖u₀ - γ₀_h u_h‖]
  have hBe_bound : ‖Be (u - u_h.val)‖ ≤ A + osc := by
    have hBe_sq : ‖Be (u - u_h.val)‖ ^ 2 = ‖B (u - u_h.val)‖ ^ 2 + ‖u₀ - γ₀_h u_h‖ ^ 2 := by
      rw [norm_Be_sq_eq Be hB hγ, map_sub (f := γ₀), hu0]; rfl
    have hCF_le : C_F * ‖f_h - B_h u_h‖ ≤ A :=
      le_of_sq_le_sq (by nlinarith [sq_nonneg ‖u₀ - γ₀_h u_h‖]) (by positivity)
    have hBsq : ‖B (u - u_h.val)‖ ^ 2 ≤ (C_F * ‖f_h - B_h u_h‖ + osc) ^ 2 := by
      nlinarith [norm_nonneg (B (u - u_h.val)), mul_nonneg hC_F.le (norm_nonneg (f_h - B_h u_h)),
        norm_nonneg (f.comp D)]
    exact le_of_sq_le_sq (by rw [hBe_sq]; nlinarith [norm_nonneg (f.comp D)]) (by positivity)
  exact (norm_le_opNorm_symm Be _).trans (mul_le_mul_of_nonneg_left hBe_bound (norm_nonneg _))

/-- **A Posteriori Reliability (Squared Form):**
`‖u - u_h‖ ^ 2 ≤ ‖Be.symm‖ ^ 2 * max (max (2 * C_F ^ 2 / c₁) 1) 2 * (η² + ‖f ∘ (1 - Q_h)‖ ^ 2)`. -/
theorem norm_sub_sq_le_minResErrorEstSq_add_osc
    {M_h : StrongDual ℝ V_h →L[ℝ] V_h} {c₁ c₂ : ℝ} (hM : M_h.IsRieszPreconditioner c₁ c₂)
    {f : StrongDual ℝ V} {u₀ : H} {u : U} (huB : B u = f) (hu0 : γ₀ u = u₀) (u_h : U_h) :
    ‖u - u_h.val‖ ^ 2 ≤ ‖Be.symm.toContinuousLinearMap‖ ^ 2 * max (max (2 * C_F ^ 2 / c₁) 1) 2 *
      (minResErrorEstSq (B.bilinearComp U_h.subtypeL V_h.subtypeL)
          (γ₀.comp U_h.subtypeL) M_h (f.comp V_h.subtypeL) u₀ u_h +
        ‖f.comp (ContinuousLinearMap.id ℝ V - V_h.subtypeL.comp Q_h)‖ ^ 2) := by
  have hrel := norm_sub_le_minResErrorEst_add_osc Be hB hγ U_h V_h hC_F hQ_orth hQ_bound
    hM huB hu0 u_h
  set η2 := minResErrorEstSq (B.bilinearComp U_h.subtypeL V_h.subtypeL)
    (γ₀.comp U_h.subtypeL) M_h (f.comp V_h.subtypeL) u₀ u_h
  set osc := ‖f.comp (ContinuousLinearMap.id ℝ V - V_h.subtypeL.comp Q_h)‖
  have hη_nn : 0 ≤ η2 := minResErrorEstSq_nonneg _ _ hM _ _ _
  have hsq : ‖u - u_h.val‖ ^ 2 ≤
      ‖Be.symm.toContinuousLinearMap‖ ^ 2 * (2 * max (C_F ^ 2 / c₁) 1 * η2 + 2 * osc ^ 2) := by
    have hmul := mul_self_le_mul_self (norm_nonneg _) hrel
    have hsq1 : (Real.sqrt (max (C_F ^ 2 / c₁) 1) * Real.sqrt η2) ^ 2 =
        max (C_F ^ 2 / c₁) 1 * η2 := by
      rw [mul_pow, Real.sq_sqrt (le_trans zero_le_one (le_max_right _ _)), Real.sq_sqrt hη_nn]
    nlinarith [sq_nonneg (Real.sqrt (max (C_F ^ 2 / c₁) 1) * Real.sqrt η2 - osc),
      sq_nonneg ‖Be.symm.toContinuousLinearMap‖]
  have hcoeff : 2 * max (C_F ^ 2 / c₁) 1 ≤ max (max (2 * C_F ^ 2 / c₁) 1) 2 := by
    rcases le_total (C_F ^ 2 / c₁) 1 with hle | hle
    · rw [max_eq_right hle, mul_one]; exact le_max_right _ _
    · rw [max_eq_left hle, ← mul_div_assoc]; exact (le_max_left _ _).trans (le_max_left _ _)
  calc ‖u - u_h.val‖ ^ 2
      ≤ ‖Be.symm.toContinuousLinearMap‖ ^ 2 * (2 * max (C_F ^ 2 / c₁) 1 * η2 + 2 * osc ^ 2) := hsq
    _ ≤ ‖Be.symm.toContinuousLinearMap‖ ^ 2 * (max (max (2 * C_F ^ 2 / c₁) 1) 2 * (η2 + osc ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (by nlinarith [le_max_right (max (2 * C_F ^ 2 / c₁) 1) 2, sq_nonneg osc, hη_nn])
          (sq_nonneg _)
    _ = _ := by ring

/-- **Efficiency of the Fortin Data-Oscillation Term:**
`‖f ∘ (1 - Q_h)‖ ≤ (1 + C_F) * ‖Be‖ * ‖u - u_h‖`. -/
theorem osc_le_norm_sub {f : StrongDual ℝ V} {u : U} (huB : B u = f) (u_h : U_h) :
    ‖f.comp (ContinuousLinearMap.id ℝ V - V_h.subtypeL.comp Q_h)‖ ≤
      (1 + C_F) * ‖Be.toContinuousLinearMap‖ * ‖u - u_h.val‖ := by
  rw [← residual_comp_sub_fortin_eq hQ_orth f u_h, ← huB, ← map_sub]
  have hB_le : ‖B (u - u_h.val)‖ ≤ ‖Be (u - u_h.val)‖ :=
    le_of_sq_le_sq (by rw [norm_Be_sq_eq Be hB hγ]; linarith [sq_nonneg ‖γ₀ (u - u_h.val)‖])
      (norm_nonneg _)
  calc ‖(B (u - u_h.val)).comp (ContinuousLinearMap.id ℝ V - V_h.subtypeL.comp Q_h)‖
      ≤ ‖Be (u - u_h.val)‖ * (1 + C_F) := (opNorm_comp_le _ _).trans
          (mul_le_mul hB_le (opNorm_sub_fortin_le hC_F hQ_bound) (norm_nonneg _) (norm_nonneg _))
    _ ≤ (‖Be.toContinuousLinearMap‖ * ‖u - u_h.val‖) * (1 + C_F) :=
        mul_le_mul_of_nonneg_right (Be.toContinuousLinearMap.le_opNorm _) (by linarith)
    _ = (1 + C_F) * ‖Be.toContinuousLinearMap‖ * ‖u - u_h.val‖ := by ring

/-- **Combined A Posteriori Efficiency (Squared Form):**
`η²(u_h) + ‖f ∘ (1 - Q_h)‖ ^ 2 ≤ (max c₂ 1 + (1 + C_F) ^ 2) * ‖Be‖ ^ 2 * ‖u - u_h‖ ^ 2`. -/
theorem minResErrorEstSq_add_osc_le_norm_sub_sq
    {M_h : StrongDual ℝ V_h →L[ℝ] V_h} {c₁ c₂ : ℝ} (hM : M_h.IsRieszPreconditioner c₁ c₂)
    {f : StrongDual ℝ V} {u₀ : H} {u : U} (huB : B u = f) (hu0 : γ₀ u = u₀) (u_h : U_h) :
    minResErrorEstSq (B.bilinearComp U_h.subtypeL V_h.subtypeL)
        (γ₀.comp U_h.subtypeL) M_h (f.comp V_h.subtypeL) u₀ u_h +
      ‖f.comp (ContinuousLinearMap.id ℝ V - V_h.subtypeL.comp Q_h)‖ ^ 2 ≤
      (max c₂ 1 + (1 + C_F) ^ 2) * ‖Be.toContinuousLinearMap‖ ^ 2 * ‖u - u_h.val‖ ^ 2 := by
  have h1 := minResErrorEstSq_le_norm_sub_sq Be hB hγ U_h V_h hM huB hu0 u_h
  have h2 := mul_self_le_mul_self (norm_nonneg _)
    (osc_le_norm_sub Be hB hγ U_h V_h hC_F hQ_orth hQ_bound huB u_h)
  nlinarith

end APosteriori

/-! ### 5. Domain-Authentic `[Nontrivial]` Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma e2_dual_norm_sq (φ : StrongDual ℝ E2) :
    ‖φ‖ ^ 2 = (φ (EuclideanSpace.single 0 1)) ^ 2 + (φ (EuclideanSpace.single 1 1)) ^ 2 := by
  let v : E2 := (InnerProductSpace.toDual ℝ E2).symm φ
  have hv_coord : ∀ i : Fin 2, v i = φ (EuclideanSpace.single i 1) := fun i ↦ by
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E2) (y := φ)
      (x := EuclideanSpace.single i 1)
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h; fin_cases i <;> simpa [v] using h
  rw [← (InnerProductSpace.toDual ℝ E2).symm.norm_map φ, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  change ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = _
  rw [hv_coord 0, hv_coord 1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private lemma e2_toDual_single (i j : Fin 2) :
    (InnerProductSpace.toDual ℝ E2) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      if i = j then 1 else 0 := by
  change ⟪(EuclideanSpace.single i 1 : E2), EuclideanSpace.single j 1⟫_ℝ = _
  rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp

/-- Non-identity diagonal SPD Riesz preconditioner `φ ↦ φ(e₀) e₀ + 4 φ(e₁) e₁`. -/
def diagRieszPrecond : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (apply ℝ ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).smulRight (EuclideanSpace.single 0 1) +
    (4 : ℝ) • ((apply ℝ ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).smulRight
      (EuclideanSpace.single 1 1))

lemma diagRieszPrecond_def :
    diagRieszPrecond =
      (apply ℝ ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).smulRight
          (EuclideanSpace.single 0 1) +
        (4 : ℝ) • ((apply ℝ ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).smulRight
          (EuclideanSpace.single 1 1)) := by rfl

@[simp, grind =]
lemma apply_diagRieszPrecond (φ ψ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :
    φ (diagRieszPrecond ψ) =
      φ (EuclideanSpace.single 0 1) * ψ (EuclideanSpace.single 0 1) +
        4 * (φ (EuclideanSpace.single 1 1) * ψ (EuclideanSpace.single 1 1)) := by
  simp only [diagRieszPrecond_def, add_apply, smul_apply, smulRight_apply, apply_apply,
    map_add, map_smul, smul_eq_mul]; ring

/-- Positive witness: `diagRieszPrecond` satisfies `IsRieszPreconditioner 1 4` (`c₁ ≠ c₂`). -/
theorem diagRieszPrecond_isRieszPreconditioner : diagRieszPrecond.IsRieszPreconditioner 1 4 := by
  refine ⟨by norm_num, by norm_num, fun φ ψ ↦ by simp only [apply_diagRieszPrecond]; ring,
    fun φ ↦ ?_⟩
  rw [apply_diagRieszPrecond, e2_dual_norm_sq]
  constructor <;> nlinarith [sq_nonneg (φ (EuclideanSpace.single 0 1)),
    sq_nonneg (φ (EuclideanSpace.single 1 1))]

/-- Sharp negative witness (symmetry failure): an operator on `EuclideanSpace ℝ (Fin 2)` satisfying
`φ (M φ) = ‖φ‖ ^ 2` identically yet failing `IsRieszPreconditioner c₁ c₂` for all `c₁, c₂`. -/
theorem exists_not_isRieszPreconditioner_of_not_symm :
    ∃ M : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ φ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)), φ (M φ) = ‖φ‖ ^ 2) ∧
        ∀ c₁ c₂ : ℝ, ¬ M.IsRieszPreconditioner c₁ c₂ := by
  let e₀ : E2 := EuclideanSpace.single 0 1; let e₁ : E2 := EuclideanSpace.single 1 1
  let M : StrongDual ℝ E2 →L[ℝ] E2 :=
    (apply ℝ ℝ e₀ + apply ℝ ℝ e₁).smulRight e₀ + (apply ℝ ℝ e₁ - apply ℝ ℝ e₀).smulRight e₁
  have hM : ∀ φ ψ : StrongDual ℝ E2,
      φ (M ψ) = (ψ e₀ + ψ e₁) * φ e₀ + (ψ e₁ - ψ e₀) * φ e₁ := fun φ ψ ↦ by simp [M]
  refine ⟨M, fun φ ↦ by rw [hM, e2_dual_norm_sq]; ring, fun c₁ c₂ h ↦ ?_⟩
  have hsym := h.symm ((InnerProductSpace.toDual ℝ E2) e₀) ((InnerProductSpace.toDual ℝ E2) e₁)
  rw [hM, hM] at hsym; simp only [e₀, e₁, e2_toDual_single] at hsym; norm_num at hsym

/-- Sharp negative witness (positivity failure): a symmetric operator on `EuclideanSpace ℝ (Fin 2)`
failing `IsRieszPreconditioner c₁ c₂` for all `c₁, c₂`. -/
theorem exists_not_isRieszPreconditioner_of_not_nonneg :
    ∃ M : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ φ ψ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)), φ (M ψ) = ψ (M φ)) ∧
        ∀ c₁ c₂ : ℝ, ¬ M.IsRieszPreconditioner c₁ c₂ := by
  let e₀ : E2 := EuclideanSpace.single 0 1; let e₁ : E2 := EuclideanSpace.single 1 1
  let M : StrongDual ℝ E2 →L[ℝ] E2 := (apply ℝ ℝ e₀).smulRight e₀ - (apply ℝ ℝ e₁).smulRight e₁
  have hM : ∀ φ ψ : StrongDual ℝ E2, φ (M ψ) = φ e₀ * ψ e₀ - φ e₁ * ψ e₁ := fun φ ψ ↦ by
    simp [M]; ring
  refine ⟨M, fun φ ψ ↦ by rw [hM, hM]; ring, fun c₁ c₂ h ↦ ?_⟩
  have hnn := h.apply_self_nonneg ((InnerProductSpace.toDual ℝ E2) e₁)
  rw [hM] at hnn; simp only [e₀, e₁, e2_toDual_single] at hnn; norm_num at hnn

/-- **Full Coupled Minimal-Residual Witness** on `WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)` with
proper 1D `U_h`, 2D `V_h = ⊤`, Fortin `Q_h` (`C_F = 1`), non-identity preconditioner `M_h`
(`c₁ = 1 ≠ 4 = c₂`), exact solution `u = (e₀, 0)`, preconditioned discrete minimizer
`u_h = (1 / 5) • (e₀ + e₁, 0)`, exact squared error `17 / 25`, and exact estimator `4 / 5`. -/
theorem exists_minRes_precond_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let U := WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)
    let U_h : Submodule ℝ U := ℝ ∙ WithLp.toLp 2 (e₀ + e₁, (0 : ℝ))
    let V_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊤
    ∃ (B : U →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (γ₀ : U →L[ℝ] ℝ)
      (Be : U ≃L[ℝ] WithLp 2 (StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) × ℝ))
      (Q_h : EuclideanSpace ℝ (Fin 2) →L[ℝ] V_h)
      (M_h : StrongDual ℝ V_h →L[ℝ] V_h),
      (∀ u : U, (Be u).ofLp.1 = B u) ∧ (∀ u : U, (Be u).ofLp.2 = γ₀ u) ∧
      (∀ u_h : U_h, ∀ v : EuclideanSpace ℝ (Fin 2), B u_h.val (Q_h v).val = B u_h.val v) ∧
      ‖Q_h‖ ≤ 1 ∧ M_h.IsRieszPreconditioner 1 4 ∧
      ∃ u_h : U_h,
        let u : U := WithLp.toLp 2 (e₀, (0 : ℝ))
        let B_h := B.bilinearComp U_h.subtypeL V_h.subtypeL
        let γ₀_h := γ₀.comp U_h.subtypeL
        let f_h := (B u).comp V_h.subtypeL
        schurOp B_h γ₀_h M_h u_h = schurRhs B_h γ₀_h M_h f_h (γ₀ u) ∧
        u_h.val = ((1 / 5 : ℝ) • WithLp.toLp 2 (e₀ + e₁, (0 : ℝ))) ∧
        ‖u - u_h.val‖ ^ 2 = 17 / 25 ∧
        minResErrorEstSq B_h γ₀_h M_h f_h (γ₀ u) u_h = 4 / 5 := by
  intro e₀ e₁ U U_h V_h
  let Be : U ≃L[ℝ] WithLp 2 (StrongDual ℝ E2 × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E2 ℝ).trans <|
      (ContinuousLinearEquiv.prodCongr
        ((InnerProductSpace.toDual ℝ E2 : E2 ≃ₗᵢ[ℝ] StrongDual ℝ E2).toContinuousLinearEquiv)
        (ContinuousLinearEquiv.refl ℝ ℝ)).trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ (StrongDual ℝ E2) ℝ).symm
  let B : U →L[ℝ] StrongDual ℝ E2 := (fst ℝ (StrongDual ℝ E2) ℝ).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (StrongDual ℝ E2) ℝ).toContinuousLinearMap.comp
      Be.toContinuousLinearMap)
  let γ₀ : U →L[ℝ] ℝ := (snd ℝ (StrongDual ℝ E2) ℝ).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (StrongDual ℝ E2) ℝ).toContinuousLinearMap.comp
      Be.toContinuousLinearMap)
  let eTop : E2 ≃ₗᵢ[ℝ] V_h := { toLinearEquiv := Submodule.topEquiv.symm, norm_map' := fun _ ↦ rfl }
  let Q_h : E2 →L[ℝ] V_h := eTop.toLinearIsometry.toContinuousLinearMap
  let M_h : StrongDual ℝ V_h →L[ℝ] V_h := eTop.toLinearIsometry.toContinuousLinearMap.comp
    (diagRieszPrecond.comp ((compL ℝ E2 V_h ℝ).flip eTop.toLinearIsometry.toContinuousLinearMap))
  have hQ_norm : ‖Q_h‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v ↦ by
    change ‖eTop v‖ ≤ 1 * ‖v‖; rw [eTop.norm_map, one_mul]
  let w : U := WithLp.toLp 2 (e₀ + e₁, (0 : ℝ)); let u : U := WithLp.toLp 2 (e₀, (0 : ℝ))
  let u_h : U_h := ⟨(1 / 5 : ℝ) • w, Submodule.mem_span_singleton.mpr ⟨1 / 5, rfl⟩⟩
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := by simpa [e₀, e₁] using e2_toDual_single 0 1
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by simpa [e₀, e₁] using e2_toDual_single 1 0
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by simp [e₁]
  have hM_pair : ∀ φ ψ : StrongDual ℝ E2,
      (φ.comp V_h.subtypeL) (M_h (ψ.comp V_h.subtypeL)) = φ e₀ * ψ e₀ + 4 * (φ e₁ * ψ e₁) :=
    fun φ ψ ↦ apply_diagRieszPrecond φ ψ
  have hw_fst : ∀ a : ℝ, (a • w).fst = a • (e₀ + e₁) := fun _ ↦ rfl
  have hw_snd : ∀ a : ℝ, (a • w).snd = 0 := fun a ↦ by change a * 0 = 0; ring
  have hfst : (u - u_h.val).fst = (4 / 5 : ℝ) • e₀ - (1 / 5 : ℝ) • e₁ := by
    ext i
    change e₀ i - (1 / 5 : ℝ) * (e₀ i + e₁ i) = (4 / 5 : ℝ) * e₀ i - (1 / 5 : ℝ) * e₁ i; ring
  have hsnd : (u - u_h.val).snd = 0 := by change (0 : ℝ) - (1 / 5 : ℝ) * 0 = 0; ring
  refine ⟨B, γ₀, Be, Q_h, M_h, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, hQ_norm,
    diagRieszPrecond_isRieszPreconditioner.congr eTop, u_h, ?_, rfl, ?_, ?_⟩
  · ext z_h; rcases Submodule.mem_span_singleton.mp z_h.property with ⟨c, hc⟩
    simp only [schurOp_apply, schurRhs_apply]
    change ((B u_h.val).comp V_h.subtypeL) (M_h ((B z_h.val).comp V_h.subtypeL)) +
        ⟪γ₀ u_h.val, γ₀ z_h.val⟫_ℝ =
      ((B u).comp V_h.subtypeL) (M_h ((B z_h.val).comp V_h.subtypeL)) + ⟪γ₀ u, γ₀ z_h.val⟫_ℝ
    rw [hM_pair, hM_pair, ← hc]
    change (⟪((1 / 5 : ℝ) • w).fst, e₀⟫_ℝ * ⟪(c • w).fst, e₀⟫_ℝ +
        4 * (⟪((1 / 5 : ℝ) • w).fst, e₁⟫_ℝ * ⟪(c • w).fst, e₁⟫_ℝ)) +
        ⟪((1 / 5 : ℝ) • w).snd, (c • w).snd⟫_ℝ =
      (⟪e₀, e₀⟫_ℝ * ⟪(c • w).fst, e₀⟫_ℝ + 4 * (⟪e₀, e₁⟫_ℝ * ⟪(c • w).fst, e₁⟫_ℝ)) +
        ⟪(0 : ℝ), (c • w).snd⟫_ℝ
    rw [hw_fst, hw_fst, hw_snd, hw_snd]
    simp only [inner_smul_left, inner_add_left, conj_trivial, h00, h01, h10, h11, inner_zero_left]
    ring
  · rw [WithLp.prod_norm_sq_eq_of_L2, hfst, hsnd, norm_zero, zero_pow two_ne_zero, add_zero,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    change ‖((4 / 5 : ℝ) • e₀ - (1 / 5 : ℝ) • e₁) 0‖ ^ 2 +
      ‖((4 / 5 : ℝ) • e₀ - (1 / 5 : ℝ) • e₁) 1‖ ^ 2 = 17 / 25
    simp [e₀, e₁]; norm_num
  · rw [minResErrorEstSq_def, minResFunctional_def,
      show (B u).comp V_h.subtypeL - (B.bilinearComp U_h.subtypeL V_h.subtypeL) u_h =
        (B (u - u_h.val)).comp V_h.subtypeL by ext v_h; simp [map_sub],
      hM_pair, show γ₀ u - (γ₀.comp U_h.subtypeL) u_h = 0 from hsnd, norm_zero,
      zero_pow two_ne_zero, add_zero]
    change ⟪(u - u_h.val).fst, e₀⟫_ℝ * ⟪(u - u_h.val).fst, e₀⟫_ℝ +
      4 * (⟪(u - u_h.val).fst, e₁⟫_ℝ * ⟪(u - u_h.val).fst, e₁⟫_ℝ) = 4 / 5
    rw [hfst]
    simp only [inner_sub_left, inner_smul_left, conj_trivial, h00, h01, h10, h11]; norm_num

end Witnesses

end ContinuousLinearMap

end

