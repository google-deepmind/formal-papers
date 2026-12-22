module

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic

/-!
# Optimal Test Norm and Optimal Test Riesz Map

Normed-space and Hilbert-space foundations of the operator-induced optimal test norm and its Riesz
representative for a continuous bilinear form `B : U →L[ℝ] V →L[ℝ] ℝ`:

1. **Optimal test norm (`ContinuousLinearMap.optimalTestNorm`)**:
   `‖v‖_{V,opt} = ‖B.flip v‖ = sup_{‖u‖ ≤ 1} |B u v|`, closed unit-ball and nonzero-ray supremum
   characterizations (`optimalTestNorm_eq_sSup_closedBall`, `optimalTestNorm_eq_sSup_unit`),
   seminorm estimates (`optimalTestNorm_nonneg`, `optimalTestNorm_le`, `optimalTestNorm_add_le`,
   `optimalTestNorm_smul`), and definiteness under `B.IsAdjointNondegenerate`
   (`optimalTestNorm_eq_zero_iff`).
2. **Optimal test Riesz map (`ContinuousLinearMap.optimalTestRiesz`)**:
   bounded linear operator `V →L[ℝ] U` sending `v` to the Fréchet–Riesz representative in `U` of
   `u ↦ B u v`, satisfying `⟪B.optimalTestRiesz v, u⟫_ℝ = B u v` and
   `‖B.optimalTestRiesz v‖ = B.optimalTestNorm v`.

## Main declarations

* `ContinuousLinearMap.optimalTestNorm`, `ContinuousLinearMap.optimalTestNorm_def`,
  `ContinuousLinearMap.optimalTestNorm_apply`, `ContinuousLinearMap.optimalTestNorm_nonneg`,
  `ContinuousLinearMap.optimalTestNorm_le`, `ContinuousLinearMap.optimalTestNorm_add_le`,
  `ContinuousLinearMap.optimalTestNorm_smul`, `ContinuousLinearMap.optimalTestNorm_eq_zero_iff`,
  `ContinuousLinearMap.optimalTestNorm_eq_sSup_closedBall`,
  `ContinuousLinearMap.optimalTestNorm_eq_sSup_unit`.
* `ContinuousLinearMap.optimalTestRiesz`, `ContinuousLinearMap.optimalTestRiesz_def`,
  `ContinuousLinearMap.inner_optimalTestRiesz`, `ContinuousLinearMap.inner_optimalTestRiesz_right`,
  `ContinuousLinearMap.norm_optimalTestRiesz`, `ContinuousLinearMap.norm_optimalTestRiesz_eq`.

## References

* Yu Leng, Xiaochuan Tian, Leszek Demkowicz, Hector Gomez, John T. Foster, *A Petrov-Galerkin
  method for nonlocal convection-dominated diffusion problems*, arXiv:2107.07080 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace ContinuousLinearMap

private lemma opNorm_flip_le {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] F →L[ℝ] ℝ) :
    ‖B.flip‖ ≤ ‖B‖ := by
  refine opNorm_le_bound _ (norm_nonneg B) fun y ↦ ?_
  refine (B.flip y).opNorm_le_bound (mul_nonneg (norm_nonneg B) (norm_nonneg y)) fun x ↦ ?_
  simpa [mul_right_comm] using B.le_opNorm₂ x y

section OptimalTestNorm

section Normed

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- The optimal test norm on `V` induced by a continuous bilinear form `B : U →L[ℝ] V →L[ℝ] ℝ`,
defined as the operator norm `‖B.flip v‖ = sup_{‖u‖ ≤ 1} |B u v|`. -/
def optimalTestNorm (B : U →L[ℝ] V →L[ℝ] ℝ) (v : V) : ℝ := ‖B.flip v‖

/-- Definitional unfolding of `ContinuousLinearMap.optimalTestNorm`. -/
lemma optimalTestNorm_def (B : U →L[ℝ] V →L[ℝ] ℝ) :
    B.optimalTestNorm = fun v ↦ ‖B.flip v‖ := by rfl

/-- Evaluation of `ContinuousLinearMap.optimalTestNorm` as `‖B.flip v‖`. -/
@[grind =]
lemma optimalTestNorm_apply (B : U →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    B.optimalTestNorm v = ‖B.flip v‖ := by rfl

/-- Nonnegativity of `B.optimalTestNorm`. -/
lemma optimalTestNorm_nonneg (B : U →L[ℝ] V →L[ℝ] ℝ) (v : V) : 0 ≤ B.optimalTestNorm v :=
  norm_nonneg _

/-- Continuity upper bound `B.optimalTestNorm v ≤ ‖B‖ * ‖v‖`. -/
theorem optimalTestNorm_le (B : U →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    B.optimalTestNorm v ≤ ‖B‖ * ‖v‖ := by
  rw [optimalTestNorm_apply]
  exact ((B.flip).le_opNorm v).trans (mul_le_mul_of_nonneg_right (opNorm_flip_le B) (norm_nonneg v))

/-- Triangle inequality for `B.optimalTestNorm`. -/
theorem optimalTestNorm_add_le (B : U →L[ℝ] V →L[ℝ] ℝ) (v w : V) :
    B.optimalTestNorm (v + w) ≤ B.optimalTestNorm v + B.optimalTestNorm w := by
  simp only [optimalTestNorm_apply, map_add]
  exact norm_add_le _ _

/-- Absolute homogeneity of `B.optimalTestNorm`. -/
theorem optimalTestNorm_smul (B : U →L[ℝ] V →L[ℝ] ℝ) (c : ℝ) (v : V) :
    B.optimalTestNorm (c • v) = |c| * B.optimalTestNorm v := by
  simp only [optimalTestNorm_apply, map_smul, norm_smul, Real.norm_eq_abs]

/-- Definiteness of `B.optimalTestNorm` under adjoint nondegeneracy `B.IsAdjointNondegenerate`. -/
theorem optimalTestNorm_eq_zero_iff {B : U →L[ℝ] V →L[ℝ] ℝ} (hnd : B.IsAdjointNondegenerate)
    (v : V) : B.optimalTestNorm v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ (isAdjointNondegenerate_iff.mp hnd) v fun u ↦ ?_, fun h ↦ ?_⟩
  · have hle : ‖B u v‖ ≤ 0 := by
      calc ‖B u v‖ = ‖(B.flip v) u‖ := rfl
        _ ≤ ‖B.flip v‖ * ‖u‖ := (B.flip v).le_opNorm u
        _ = B.optimalTestNorm v * ‖u‖ := by rw [optimalTestNorm_apply]
        _ = 0 := by rw [h, zero_mul]
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  · simp [h, optimalTestNorm_apply]

end Normed

section NormedTrial

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Supremum characterization of `B.optimalTestNorm v` over the closed unit ball of `U`. -/
theorem optimalTestNorm_eq_sSup_closedBall (B : U →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    B.optimalTestNorm v = sSup ((fun u : U ↦ |B u v|) '' Metric.closedBall 0 1) := by
  rw [optimalTestNorm_apply]
  simpa only [flip_apply] using B.flip.norm_apply_eq_sSup_closedBall v

/-- Unit-ratio supremum characterization of `B.optimalTestNorm v` on nontrivial `U`. -/
theorem optimalTestNorm_eq_sSup_unit [Nontrivial U] (B : U →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    B.optimalTestNorm v =
        sSup ((fun u : {u : U // u ≠ 0} ↦ |B u.val v| / ‖u.val‖) '' Set.univ) := by
  rw [optimalTestNorm_apply]
  set S : Set ℝ := (fun u : {u : U // u ≠ 0} ↦ |B u.val v| / ‖u.val‖) '' Set.univ
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
  have hne : S.Nonempty := ⟨|B u₀ v| / ‖u₀‖, ⟨u₀, hu₀⟩, Set.mem_univ _, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨‖B.flip v‖, ?_⟩
    rintro _ ⟨u, -, rfl⟩
    rw [div_le_iff₀ (norm_pos_iff.mpr u.property)]
    simpa only [Real.norm_eq_abs, flip_apply] using (B.flip v).le_opNorm u.val
  have hS_nn : 0 ≤ sSup S :=
    le_trans (div_nonneg (abs_nonneg _) (norm_nonneg _))
      (le_csSup hbdd ⟨⟨u₀, hu₀⟩, Set.mem_univ _, rfl⟩)
  refine le_antisymm ?_ (csSup_le hne ?_)
  · refine (B.flip v).opNorm_le_bound hS_nn fun u ↦ ?_
    by_cases hu : u = 0
    · simp [hu]
    · have hle : |B u v| / ‖u‖ ≤ sSup S := le_csSup hbdd ⟨⟨u, hu⟩, Set.mem_univ _, rfl⟩
      rw [div_le_iff₀ (norm_pos_iff.mpr hu)] at hle
      simpa only [Real.norm_eq_abs, flip_apply] using hle
  · rintro _ ⟨u, -, rfl⟩
    rw [div_le_iff₀ (norm_pos_iff.mpr u.property)]
    simpa only [Real.norm_eq_abs, flip_apply] using (B.flip v).le_opNorm u.val

end NormedTrial

section RieszMap

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- The optimal test Riesz map `V →L[ℝ] U` sending `v` to the Riesz representative in `U` of
`u ↦ B u v`. -/
def optimalTestRiesz (B : U →L[ℝ] V →L[ℝ] ℝ) : V →L[ℝ] U :=
  (InnerProductSpace.toDual ℝ U).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp B.flip

/-- Definitional unfolding of `ContinuousLinearMap.optimalTestRiesz`. -/
lemma optimalTestRiesz_def (B : U →L[ℝ] V →L[ℝ] ℝ) :
    B.optimalTestRiesz =
      (InnerProductSpace.toDual ℝ U).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        B.flip := by rfl

/-- Left inner-product characterization of `ContinuousLinearMap.optimalTestRiesz`. -/
@[simp, grind =]
lemma inner_optimalTestRiesz (B : U →L[ℝ] V →L[ℝ] ℝ) (v : V) (u : U) :
    ⟪B.optimalTestRiesz v, u⟫_ℝ = B u v := by
  rw [optimalTestRiesz_def]
  change ⟪(InnerProductSpace.toDual ℝ U).symm (B.flip v), u⟫_ℝ = B u v
  exact InnerProductSpace.toDual_symm_apply

/-- Right inner-product characterization of `ContinuousLinearMap.optimalTestRiesz`. -/
lemma inner_optimalTestRiesz_right (B : U →L[ℝ] V →L[ℝ] ℝ) (u : U) (v : V) :
    ⟪u, B.optimalTestRiesz v⟫_ℝ = B u v := by
  rw [real_inner_comm, inner_optimalTestRiesz]

/-- Norm identity for `ContinuousLinearMap.optimalTestRiesz` in terms of `‖B.flip v‖`. -/
@[simp, grind =]
lemma norm_optimalTestRiesz (B : U →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    ‖B.optimalTestRiesz v‖ = ‖B.flip v‖ := by
  rw [optimalTestRiesz_def]
  exact (InnerProductSpace.toDual ℝ U).symm.norm_map (B.flip v)

/-- Norm identity relating `B.optimalTestRiesz v` and `B.optimalTestNorm v`. -/
lemma norm_optimalTestRiesz_eq (B : U →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    ‖B.optimalTestRiesz v‖ = B.optimalTestNorm v := by
  rw [norm_optimalTestRiesz, optimalTestNorm_apply]

end RieszMap

end OptimalTestNorm

end ContinuousLinearMap

end
