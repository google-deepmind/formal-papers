module

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic

/-!
# Babuška–Aziz Petrov–Galerkin Quasi-Optimality and Fortin's Criterion

This module develops discrete Petrov–Galerkin variational approximations on real normed and
inner-product spaces, building on the continuous and discrete Nečas–Babuška isomorphism theory of
`PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic`:

1. **Babuška–Aziz Petrov–Galerkin projector and quasi-optimality**: existence, uniqueness,
   subspace membership, variational orthogonality, idempotence, `(M / βh)` operator stability, and
   `(1 + M / βh)` quasi-optimal error bounds (both pointwise on `U_h` and against
   `Metric.infDist u U_h`) for `ContinuousLinearMap.petrovGalerkinProjector` onto complete
   subspaces `U_h ≤ U` and `V_h ≤ V`.
2. **Fortin's projector criterion**: transferring continuous trial inf–sup stability with constant
   `β > 0` to discrete subspaces `U_h × V_h` with constant `β / C_F > 0` via a bounded Fortin
   operator `P_F : V → V` preserving `B u_h ·` on `U_h`.

## Main declarations

- `ContinuousLinearMap.petrovGalerkinProjector`,
  `ContinuousLinearMap.petrovGalerkinProjector_mem`,
  `ContinuousLinearMap.apply_petrovGalerkinProjector_eq`,
  `ContinuousLinearMap.eq_petrovGalerkinProjector`,
  `ContinuousLinearMap.existsUnique_petrovGalerkin`,
  `ContinuousLinearMap.petrovGalerkinProjector_eq_self`.
- `ContinuousLinearMap.norm_petrovGalerkinProjector_le_of_bound`,
  `ContinuousLinearMap.norm_sub_petrovGalerkinProjector_le_of_bound`,
  `ContinuousLinearMap.norm_sub_petrovGalerkinProjector_le`,
  `ContinuousLinearMap.norm_sub_petrovGalerkinProjector_le_infDist_of_bound`,
  `ContinuousLinearMap.norm_sub_petrovGalerkinProjector_le_infDist`.
- `ContinuousLinearMap.satisfiesInfSupWith_bilinearComp_of_fortin`.
- `ContinuousLinearMap.exists_petrovGalerkin_fortin_witness`.
-/

public section

noncomputable section

namespace ContinuousLinearMap

/-! ### 1. Babuška–Aziz Petrov–Galerkin Projector and Quasi-Optimality -/

section PetrovGalerkin

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Petrov–Galerkin Discrete Projection Operator.** Given closed subspaces `U_h ≤ U` and
`V_h ≤ V` on which `B` satisfies discrete inf–sup stability with constant `βh > 0` and discrete
adjoint-nondegeneracy, `petrovGalerkinProjector` maps `u : U` to the unique `u_h ∈ U_h` satisfying
`B u_h v_h = B u v_h` for all `v_h ∈ V_h`. -/
def petrovGalerkinProjector (B : U →L[ℝ] V →L[ℝ] ℝ)
    (U_h : Submodule ℝ U) [CompleteSpace U_h]
    (V_h : Submodule ℝ V) [CompleteSpace V_h] {βh : ℝ}
    (hβh : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith βh)
    (hnd_h : (B.bilinearComp U_h.subtypeL V_h.subtypeL).IsAdjointNondegenerate) :
    U →L[ℝ] U :=
  U_h.subtypeL.comp <|
    ((B.bilinearComp U_h.subtypeL V_h.subtypeL).necasBabuskaEquiv
      hβh hnd_h).symm.toContinuousLinearMap.comp
      (B.bilinearComp (ContinuousLinearMap.id ℝ U) V_h.subtypeL)

/-- Definitional unfolding of `ContinuousLinearMap.petrovGalerkinProjector`. -/
lemma petrovGalerkinProjector_def (B : U →L[ℝ] V →L[ℝ] ℝ)
    (U_h : Submodule ℝ U) [CompleteSpace U_h]
    (V_h : Submodule ℝ V) [CompleteSpace V_h] {βh : ℝ}
    (hβh : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith βh)
    (hnd_h : (B.bilinearComp U_h.subtypeL V_h.subtypeL).IsAdjointNondegenerate) :
    B.petrovGalerkinProjector U_h V_h hβh hnd_h =
      U_h.subtypeL.comp
        (((B.bilinearComp U_h.subtypeL V_h.subtypeL).necasBabuskaEquiv
          hβh hnd_h).symm.toContinuousLinearMap.comp
          (B.bilinearComp (ContinuousLinearMap.id ℝ U) V_h.subtypeL)) := by rfl

/-- The Petrov–Galerkin projection lands in the trial subspace `U_h`. -/
@[simp]
lemma petrovGalerkinProjector_mem (B : U →L[ℝ] V →L[ℝ] ℝ)
    (U_h : Submodule ℝ U) [CompleteSpace U_h]
    (V_h : Submodule ℝ V) [CompleteSpace V_h] {βh : ℝ}
    (hβh : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith βh)
    (hnd_h : (B.bilinearComp U_h.subtypeL V_h.subtypeL).IsAdjointNondegenerate) (u : U) :
    B.petrovGalerkinProjector U_h V_h hβh hnd_h u ∈ U_h := by
  rw [petrovGalerkinProjector_def]
  exact Subtype.prop _

/-- Petrov–Galerkin variational identity on `V_h`. -/
@[simp]
theorem apply_petrovGalerkinProjector_eq (B : U →L[ℝ] V →L[ℝ] ℝ)
    (U_h : Submodule ℝ U) [CompleteSpace U_h]
    (V_h : Submodule ℝ V) [CompleteSpace V_h] {βh : ℝ}
    (hβh : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith βh)
    (hnd_h : (B.bilinearComp U_h.subtypeL V_h.subtypeL).IsAdjointNondegenerate)
    (u : U) {v_h : V} (hv_h : v_h ∈ V_h) :
    B (B.petrovGalerkinProjector U_h V_h hβh hnd_h u) v_h = B u v_h := by
  let B_h := B.bilinearComp U_h.subtypeL V_h.subtypeL
  simpa [B_h, petrovGalerkinProjector_def] using
    B_h.apply_necasBabuskaEquiv_symm hβh hnd_h
      (B.bilinearComp (ContinuousLinearMap.id ℝ U) V_h.subtypeL u) ⟨v_h, hv_h⟩

/-- Uniqueness of the discrete Petrov–Galerkin approximation in `U_h`. -/
theorem eq_petrovGalerkinProjector (B : U →L[ℝ] V →L[ℝ] ℝ)
    (U_h : Submodule ℝ U) [CompleteSpace U_h]
    (V_h : Submodule ℝ V) [CompleteSpace V_h] {βh : ℝ}
    (hβh : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith βh)
    (hnd_h : (B.bilinearComp U_h.subtypeL V_h.subtypeL).IsAdjointNondegenerate)
    {u u_h : U} (hu_h : u_h ∈ U_h) (hgal : ∀ v_h ∈ V_h, B u_h v_h = B u v_h) :
    u_h = B.petrovGalerkinProjector U_h V_h hβh hnd_h u := by
  let B_h := B.bilinearComp U_h.subtypeL V_h.subtypeL
  have hsub : (⟨u_h, hu_h⟩ : U_h) = (B_h.necasBabuskaEquiv hβh hnd_h).symm
      (B.bilinearComp (ContinuousLinearMap.id ℝ U) V_h.subtypeL u) :=
    B_h.eq_necasBabuskaEquiv_symm hβh hnd_h fun ⟨v_h, hv_h⟩ ↦ hgal v_h hv_h
  exact congrArg Subtype.val hsub

/-- **Existence and Uniqueness of Discrete Petrov–Galerkin Approximations.** -/
theorem existsUnique_petrovGalerkin (B : U →L[ℝ] V →L[ℝ] ℝ)
    (U_h : Submodule ℝ U) [CompleteSpace U_h]
    (V_h : Submodule ℝ V) [CompleteSpace V_h] {βh : ℝ}
    (hβh : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith βh)
    (hnd_h : (B.bilinearComp U_h.subtypeL V_h.subtypeL).IsAdjointNondegenerate) (u : U) :
    ∃! u_h : U, u_h ∈ U_h ∧ ∀ v_h ∈ V_h, B u_h v_h = B u v_h :=
  ⟨B.petrovGalerkinProjector U_h V_h hβh hnd_h u,
    ⟨B.petrovGalerkinProjector_mem U_h V_h hβh hnd_h u,
      fun _ hv_h ↦ B.apply_petrovGalerkinProjector_eq U_h V_h hβh hnd_h u hv_h⟩,
    fun _ ⟨hu_h, hgal⟩ ↦ B.eq_petrovGalerkinProjector U_h V_h hβh hnd_h hu_h hgal⟩

/-- Idempotence of the Petrov–Galerkin projector on elements of `U_h`. -/
@[simp]
theorem petrovGalerkinProjector_eq_self (B : U →L[ℝ] V →L[ℝ] ℝ)
    (U_h : Submodule ℝ U) [CompleteSpace U_h]
    (V_h : Submodule ℝ V) [CompleteSpace V_h] {βh : ℝ}
    (hβh : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith βh)
    (hnd_h : (B.bilinearComp U_h.subtypeL V_h.subtypeL).IsAdjointNondegenerate)
    {w_h : U} (hw_h : w_h ∈ U_h) :
    B.petrovGalerkinProjector U_h V_h hβh hnd_h w_h = w_h :=
  (B.eq_petrovGalerkinProjector U_h V_h hβh hnd_h hw_h fun _ _ ↦ rfl).symm

/-- Stability bound `‖P_h z‖ ≤ (M / βh) * ‖z‖` for the Petrov–Galerkin projector under
`0 ≤ M` and `|B z v| ≤ M * ‖z‖ * ‖v‖`. -/
theorem norm_petrovGalerkinProjector_le_of_bound (B : U →L[ℝ] V →L[ℝ] ℝ)
    (U_h : Submodule ℝ U) [CompleteSpace U_h]
    (V_h : Submodule ℝ V) [CompleteSpace V_h] {βh M : ℝ}
    (hM : 0 ≤ M) (hM_bound : ∀ u : U, ∀ v : V, |B u v| ≤ M * ‖u‖ * ‖v‖)
    (hβh : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith βh)
    (hnd_h : (B.bilinearComp U_h.subtypeL V_h.subtypeL).IsAdjointNondegenerate) (z : U) :
    ‖B.petrovGalerkinProjector U_h V_h hβh hnd_h z‖ ≤ (M / βh) * ‖z‖ := by
  let B_h := B.bilinearComp U_h.subtypeL V_h.subtypeL
  let ℓz : StrongDual ℝ V_h := B.bilinearComp (ContinuousLinearMap.id ℝ U) V_h.subtypeL z
  have hℓ : ‖ℓz‖ ≤ M * ‖z‖ := by
    refine ℓz.opNorm_le_bound (mul_nonneg hM (norm_nonneg z)) fun v_h ↦ ?_
    change ‖B z v_h.val‖ ≤ M * ‖z‖ * ‖v_h‖
    rw [Real.norm_eq_abs, ← Submodule.norm_coe]
    exact hM_bound z v_h.val
  have hproj : ‖(B_h.necasBabuskaEquiv hβh hnd_h).symm ℓz‖ ≤ ‖ℓz‖ / βh :=
    B_h.norm_necasBabuskaEquiv_symm_apply_le hβh hnd_h ℓz
  calc ‖B.petrovGalerkinProjector U_h V_h hβh hnd_h z‖
      = ‖(B_h.necasBabuskaEquiv hβh hnd_h).symm ℓz‖ := by
          rw [petrovGalerkinProjector_def]
          exact Submodule.norm_coe _
    _ ≤ ‖ℓz‖ / βh := hproj
    _ ≤ (M * ‖z‖) / βh := div_le_div_of_nonneg_right hℓ hβh.pos.le
    _ = (M / βh) * ‖z‖ := (div_mul_eq_mul_div M βh ‖z‖).symm

/-- **Babuška–Aziz Petrov–Galerkin Quasi-Optimality Theorem** (with explicit continuity bound `M`).
For every `u : U` and every `w_h ∈ U_h`, the discrete Petrov–Galerkin approximation `u_h`
satisfies `‖u - u_h‖ ≤ (1 + M / βh) * ‖u - w_h‖`. -/
theorem norm_sub_petrovGalerkinProjector_le_of_bound (B : U →L[ℝ] V →L[ℝ] ℝ)
    (U_h : Submodule ℝ U) [CompleteSpace U_h]
    (V_h : Submodule ℝ V) [CompleteSpace V_h] {βh M : ℝ}
    (hM : 0 ≤ M) (hM_bound : ∀ u : U, ∀ v : V, |B u v| ≤ M * ‖u‖ * ‖v‖)
    (hβh : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith βh)
    (hnd_h : (B.bilinearComp U_h.subtypeL V_h.subtypeL).IsAdjointNondegenerate)
    (u : U) {w_h : U} (hw_h : w_h ∈ U_h) :
    ‖u - B.petrovGalerkinProjector U_h V_h hβh hnd_h u‖ ≤
      (1 + M / βh) * ‖u - w_h‖ := by
  let P_h := B.petrovGalerkinProjector U_h V_h hβh hnd_h
  have hdecomp : u - P_h u = (u - w_h) - P_h (u - w_h) := by
    rw [map_sub, B.petrovGalerkinProjector_eq_self U_h V_h hβh hnd_h hw_h]
    abel
  calc ‖u - P_h u‖ = ‖(u - w_h) - P_h (u - w_h)‖ := by rw [hdecomp]
    _ ≤ ‖u - w_h‖ + ‖P_h (u - w_h)‖ := norm_sub_le _ _
    _ ≤ ‖u - w_h‖ + (M / βh) * ‖u - w_h‖ := by
        gcongr
        exact B.norm_petrovGalerkinProjector_le_of_bound U_h V_h hM hM_bound hβh hnd_h (u - w_h)
    _ = (1 + M / βh) * ‖u - w_h‖ := by ring

/-- **Babuška–Aziz Petrov–Galerkin Quasi-Optimality Theorem** (operator-norm form `M = ‖B‖`). -/
theorem norm_sub_petrovGalerkinProjector_le (B : U →L[ℝ] V →L[ℝ] ℝ)
    (U_h : Submodule ℝ U) [CompleteSpace U_h]
    (V_h : Submodule ℝ V) [CompleteSpace V_h] {βh : ℝ}
    (hβh : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith βh)
    (hnd_h : (B.bilinearComp U_h.subtypeL V_h.subtypeL).IsAdjointNondegenerate)
    (u : U) {w_h : U} (hw_h : w_h ∈ U_h) :
    ‖u - B.petrovGalerkinProjector U_h V_h hβh hnd_h u‖ ≤
      (1 + ‖B‖ / βh) * ‖u - w_h‖ :=
  B.norm_sub_petrovGalerkinProjector_le_of_bound U_h V_h (norm_nonneg B)
    (fun x y ↦ by simpa only [Real.norm_eq_abs] using B.le_opNorm₂ x y) hβh hnd_h u hw_h

/-- **Babuška–Aziz Best-Approximation Distance Bound** (with explicit continuity bound `M`):
`‖u - u_h‖ ≤ (1 + M / βh) * Metric.infDist u U_h`. -/
theorem norm_sub_petrovGalerkinProjector_le_infDist_of_bound (B : U →L[ℝ] V →L[ℝ] ℝ)
    (U_h : Submodule ℝ U) [CompleteSpace U_h]
    (V_h : Submodule ℝ V) [CompleteSpace V_h] {βh M : ℝ}
    (hM : 0 ≤ M) (hM_bound : ∀ u : U, ∀ v : V, |B u v| ≤ M * ‖u‖ * ‖v‖)
    (hβh : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith βh)
    (hnd_h : (B.bilinearComp U_h.subtypeL V_h.subtypeL).IsAdjointNondegenerate) (u : U) :
    ‖u - B.petrovGalerkinProjector U_h V_h hβh hnd_h u‖ ≤
      (1 + M / βh) * Metric.infDist u (U_h : Set U) := by
  have hC : 0 < 1 + M / βh := by
    have hdiv : 0 ≤ M / βh := div_nonneg hM hβh.pos.le
    linarith
  rw [← div_le_iff₀' hC]
  refine (Metric.le_infDist ⟨0, U_h.zero_mem⟩).mpr fun w_h hw_h ↦ ?_
  rw [dist_eq_norm, div_le_iff₀' hC]
  exact B.norm_sub_petrovGalerkinProjector_le_of_bound U_h V_h hM hM_bound hβh hnd_h u hw_h

/-- **Babuška–Aziz Best-Approximation Distance Bound** (`M = ‖B‖`):
`‖u - u_h‖ ≤ (1 + ‖B‖ / βh) * Metric.infDist u U_h`. -/
theorem norm_sub_petrovGalerkinProjector_le_infDist (B : U →L[ℝ] V →L[ℝ] ℝ)
    (U_h : Submodule ℝ U) [CompleteSpace U_h]
    (V_h : Submodule ℝ V) [CompleteSpace V_h] {βh : ℝ}
    (hβh : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith βh)
    (hnd_h : (B.bilinearComp U_h.subtypeL V_h.subtypeL).IsAdjointNondegenerate) (u : U) :
    ‖u - B.petrovGalerkinProjector U_h V_h hβh hnd_h u‖ ≤
      (1 + ‖B‖ / βh) * Metric.infDist u (U_h : Set U) :=
  B.norm_sub_petrovGalerkinProjector_le_infDist_of_bound U_h V_h (norm_nonneg B)
    (fun x y ↦ by simpa only [Real.norm_eq_abs] using B.le_opNorm₂ x y) hβh hnd_h u

end PetrovGalerkin

/-! ### 2. Fortin's Projector Criterion for Discrete Inf–Sup Stability -/

section Fortin

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Fortin's Projector Criterion for Discrete Inf–Sup Stability.** Let `B : U →L[ℝ] V →L[ℝ] ℝ`
satisfy the continuous trial inf–sup condition with constant `β > 0`, and let `U_h ≤ U` and
`V_h ≤ V` be subspaces. If `P_F : V → V` maps into `V_h` with `0 < C_F`, `B u_h (P_F v) = B u_h v`
for all `u_h ∈ U_h` and `v : V`, and `‖P_F v‖ ≤ C_F * ‖v‖` for all `v : V`, then the restricted
bilinear form on `U_h × V_h` satisfies the discrete trial inf–sup condition with constant
`β / C_F > 0`. -/
theorem satisfiesInfSupWith_bilinearComp_of_fortin {B : U →L[ℝ] V →L[ℝ] ℝ} {β C_F : ℝ}
    (hB : B.SatisfiesInfSupWith β) (U_h : Submodule ℝ U) (V_h : Submodule ℝ V)
    (P_F : V → V) (hP_mem : ∀ v : V, P_F v ∈ V_h) (hC_F : 0 < C_F)
    (hP_orth : ∀ u_h ∈ U_h, ∀ v : V, B u_h (P_F v) = B u_h v)
    (hP_bound : ∀ v : V, ‖P_F v‖ ≤ C_F * ‖v‖) :
    (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith (β / C_F) := by
  let B_h := B.bilinearComp U_h.subtypeL V_h.subtypeL
  rw [satisfiesInfSupWith_iff]
  refine ⟨div_pos hB.pos hC_F, fun u_h ↦ ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hC_F]
  have hBu : ‖B u_h.val‖ ≤ ‖B_h u_h‖ * C_F := by
    refine (B u_h.val).opNorm_le_bound (mul_nonneg (norm_nonneg (B_h u_h)) hC_F.le) fun v ↦ ?_
    let v_h : V_h := ⟨P_F v, hP_mem v⟩
    calc ‖B u_h.val v‖ = ‖B u_h.val (P_F v)‖ := by rw [hP_orth u_h.val u_h.property v]
      _ = ‖B_h u_h v_h‖ := rfl
      _ ≤ ‖B_h u_h‖ * ‖v_h‖ := (B_h u_h).le_opNorm v_h
      _ = ‖B_h u_h‖ * ‖P_F v‖ := rfl
      _ ≤ ‖B_h u_h‖ * (C_F * ‖v‖) :=
          mul_le_mul_of_nonneg_left (hP_bound v) (norm_nonneg (B_h u_h))
      _ = (‖B_h u_h‖ * C_F) * ‖v‖ := (mul_assoc _ _ _).symm
  exact (hB.mul_norm_le u_h.val).trans hBu

end Fortin

/-! ### 3. Domain-Authentic Petrov–Galerkin and Fortin Non-Vacuity Witness -/

section Witnesses

/-- Non-degenerate Petrov–Galerkin and Fortin witness on `EuclideanSpace ℝ (Fin 2)` using the
indefinite form `indefiniteInfSupWitness`, distinct trial/test subspaces `U_h = ℝ ∙ e₀` and
`V_h = ℝ ∙ (e₀ + e₁)`, and the Fortin operator `P_F v = v 0 • (e₀ + e₁)` with constant `√2`:
the discrete pair is inf–sup stable with constant `1 / √2` and adjoint-nondegenerate, the
Petrov–Galerkin projector maps `e₁` to `-e₀ ≠ 0`, and the quasi-optimal error is strictly positive.
-/
theorem exists_petrovGalerkin_fortin_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let U_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
    let V_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ (e₀ + e₁)
    U_h ≠ V_h ∧
      ∃ (hβh : (indefiniteInfSupWitness.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith
            (1 / Real.sqrt 2))
        (hnd_h :
          (indefiniteInfSupWitness.bilinearComp U_h.subtypeL V_h.subtypeL).IsAdjointNondegenerate),
        indefiniteInfSupWitness.petrovGalerkinProjector U_h V_h hβh hnd_h e₁ = -e₀ ∧
          0 < ‖e₁ - indefiniteInfSupWitness.petrovGalerkinProjector U_h V_h hβh hnd_h e₁‖ := by
  intro e₀ e₁ U_h V_h
  have hne : U_h ≠ V_h := by
    intro heq
    have hmem : e₀ + e₁ ∈ U_h := heq ▸ Submodule.subset_span rfl
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have h1 := congrFun (congrArg WithLp.ofLp hc) (1 : Fin 2)
    simp [e₀, e₁] at h1
  let P_F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v ↦ v 0 • (e₀ + e₁)
  have hP_mem : ∀ v, P_F v ∈ V_h := fun v ↦ Submodule.mem_span_singleton.mpr ⟨v 0, rfl⟩
  have hP_orth : ∀ u_h ∈ U_h, ∀ v, indefiniteInfSupWitness u_h (P_F v) =
      indefiniteInfSupWitness u_h v := by
    intro u_h hu_h v
    rcases Submodule.mem_span_singleton.mp hu_h with ⟨c, rfl⟩
    simp [P_F, e₀, e₁]
  have hP_bound : ∀ v, ‖P_F v‖ ≤ Real.sqrt 2 * ‖v‖ := by
    intro v
    have hsq_lhs : ‖P_F v‖ ^ 2 = 2 * v 0 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [P_F, e₀, e₁]
      ring
    have hsq_rhs : (Real.sqrt 2 * ‖v‖) ^ 2 = 2 * (v 0 ^ 2 + v 1 ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), PiLp.norm_sq_eq_of_L2,
        Fin.sum_univ_two]
      change 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) = 2 * (v 0 ^ 2 + v 1 ^ 2)
      simp only [Real.norm_eq_abs, sq_abs]
    have hle_sq : ‖P_F v‖ ^ 2 ≤ (Real.sqrt 2 * ‖v‖) ^ 2 := by
      rw [hsq_lhs, hsq_rhs]
      nlinarith [sq_nonneg (v 1)]
    have hrhs_nn : 0 ≤ Real.sqrt 2 * ‖v‖ := by positivity
    nlinarith [norm_nonneg (P_F v), sq_nonneg (‖P_F v‖ - Real.sqrt 2 * ‖v‖)]
  have hβh : (indefiniteInfSupWitness.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith
      (1 / Real.sqrt 2) :=
    satisfiesInfSupWith_bilinearComp_of_fortin indefiniteInfSupWitness_satisfiesInfSupWith
      U_h V_h P_F hP_mem (Real.sqrt_pos.mpr zero_lt_two) hP_orth hP_bound
  have hnd_h :
      (indefiniteInfSupWitness.bilinearComp U_h.subtypeL V_h.subtypeL).IsAdjointNondegenerate := by
    rw [isAdjointNondegenerate_iff]
    intro v_h hv_h
    rcases Submodule.mem_span_singleton.mp v_h.property with ⟨d, hd⟩
    have h0 := hv_h ⟨e₀, Submodule.subset_span rfl⟩
    change indefiniteInfSupWitness e₀ v_h.val = 0 at h0
    rw [← hd] at h0
    have hd0 : d = 0 := by
      simpa [e₀, e₁] using h0
    ext i
    rw [← hd, hd0, zero_smul]
    rfl
  have hproj : indefiniteInfSupWitness.petrovGalerkinProjector U_h V_h hβh hnd_h e₁ = -e₀ := by
    symm
    refine indefiniteInfSupWitness.eq_petrovGalerkinProjector U_h V_h hβh hnd_h
      (U_h.neg_mem (Submodule.subset_span rfl)) fun w hw ↦ ?_
    rcases Submodule.mem_span_singleton.mp hw with ⟨d, rfl⟩
    simp [e₀, e₁]
  refine ⟨hne, hβh, hnd_h, hproj, ?_⟩
  rw [hproj, sub_neg_eq_add, norm_pos_iff]
  intro h0
  have h1 := congrFun (congrArg WithLp.ofLp h0) (1 : Fin 2)
  simp [e₀, e₁] at h1

end Witnesses

end ContinuousLinearMap

end
