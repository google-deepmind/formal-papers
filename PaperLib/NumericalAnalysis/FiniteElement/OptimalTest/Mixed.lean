module

public import PaperLib.NumericalAnalysis.FiniteElement.MinimalResidual
public import PaperLib.NumericalAnalysis.FiniteElement.OptimalTest.Space
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Trial-to-Test Operator, Ideal Petrov–Galerkin, and Discrete Mixed Methods

Hilbert-space theory of the trial-to-test operator, ideal Petrov–Galerkin discretizations, and
discrete mixed / minimal-residual Petrov–Galerkin formulations:

1. **Trial-to-test operator and ideal Petrov–Galerkin**:
   `ContinuousLinearMap.trialToTest`, completeness and discrete Nečas–Babuška well-posedness of
   the ideal test subspace `U_h.map B.trialToTest`, residual optimality and exact `U`-orthogonal
   best approximation under the optimal test norm (`idealPG_orthogonal_optimalTest`,
   `idealPG_best_approx_optimalTest`).
2. **Discrete mixed Petrov–Galerkin formulation (`IsDiscreteMixedSol`)**:
   unique solvability (`existsUnique_discreteMixedSol`), minimal-residual equivalence
   (`isDiscreteMixedSol_iff_minRes`), norm identity (`norm_eq_of_isDiscreteMixedSol`), ideal PG
   equivalence at `V_h = ⊤` (`isDiscreteMixedSol_top_iff_idealPG`), Petrov–Galerkin collapse in
   equal finite dimensions (`isDiscreteMixedSol_iff_discretePG_of_finrank_eq`), and Fortin
   quasi-optimality (`norm_sub_le_of_isDiscreteMixedSol_of_fortin`,
   `norm_sub_le_of_isDiscreteMixedSol_of_fortin_necasBabuska`).
3. **Domain-authentic `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)`**:
   anisotropic bilinear form `diagAnisoWitness` separating the optimal test norm from the
   ambient Euclidean norm, exhibiting dual isometry, and showing both `ψ_h ≠ 0` when
   `finrank ℝ V_h > finrank ℝ U_h` and `ψ_h = 0` when `V_h = U_h.map B.trialToTest`.

## Main declarations

* `ContinuousLinearMap.trialToTest`, `ContinuousLinearMap.completeSpace_map_trialToTest`,
  `ContinuousLinearMap.satisfiesInfSupWith_idealTest`,
  `ContinuousLinearMap.isAdjointNondegenerate_idealTest`,
  `ContinuousLinearMap.idealPG_trialToTest_orthogonal`,
  `ContinuousLinearMap.idealPG_residual_le`,
  `ContinuousLinearMap.idealPG_orthogonal_optimalTest`,
  `ContinuousLinearMap.idealPG_best_approx_optimalTest`.
* `ContinuousLinearMap.IsDiscreteMixedSol`, `ContinuousLinearMap.existsUnique_discreteMixedSol`,
  `ContinuousLinearMap.isDiscreteMixedSol_iff_minRes`,
  `ContinuousLinearMap.norm_eq_of_isDiscreteMixedSol`,
  `ContinuousLinearMap.isDiscreteMixedSol_top_iff_idealPG`,
  `ContinuousLinearMap.isDiscreteMixedSol_iff_discretePG_of_finrank_eq`,
  `ContinuousLinearMap.norm_sub_le_of_isDiscreteMixedSol_of_fortin`,
  `ContinuousLinearMap.norm_sub_le_of_isDiscreteMixedSol_of_fortin_necasBabuska`.
* `ContinuousLinearMap.diagAnisoWitness`,
  `ContinuousLinearMap.exists_optimalTest_and_discreteMixed_witnesses`.

## References

* Yu Leng, Xiaochuan Tian, Leszek Demkowicz, Hector Gomez, John T. Foster, *A Petrov-Galerkin
  method for nonlocal convection-dominated diffusion problems*, arXiv:2107.07080 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Module
open scoped InnerProductSpace

namespace ContinuousLinearMap

section IdealPG

section TrialToTestDef

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The trial-to-test operator `T : U →L[ℝ] V` sending `u` to the Riesz representative in `V` of
`B u : StrongDual ℝ V`. -/
def trialToTest (B : U →L[ℝ] V →L[ℝ] ℝ) : U →L[ℝ] V :=
  (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp B

/-- Definitional unfolding of `ContinuousLinearMap.trialToTest`. -/
lemma trialToTest_def (B : U →L[ℝ] V →L[ℝ] ℝ) :
    B.trialToTest =
      (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp B := by
  rfl

/-- Left inner-product characterization `⟪B.trialToTest u, v⟫_ℝ = B u v`. -/
@[simp, grind =]
lemma inner_trialToTest_left (B : U →L[ℝ] V →L[ℝ] ℝ) (u : U) (v : V) :
    ⟪B.trialToTest u, v⟫_ℝ = B u v := by
  rw [trialToTest_def]
  change ⟪(InnerProductSpace.toDual ℝ V).symm (B u), v⟫_ℝ = B u v
  exact InnerProductSpace.toDual_symm_apply

/-- Right inner-product characterization `⟪v, B.trialToTest u⟫_ℝ = B u v`. -/
lemma inner_trialToTest_right (B : U →L[ℝ] V →L[ℝ] ℝ) (v : V) (u : U) :
    ⟪v, B.trialToTest u⟫_ℝ = B u v := by
  rw [real_inner_comm, inner_trialToTest_left]

/-- Norm identity `‖B.trialToTest u‖ = ‖B u‖`. -/
@[simp, grind =]
lemma norm_trialToTest (B : U →L[ℝ] V →L[ℝ] ℝ) (u : U) :
    ‖B.trialToTest u‖ = ‖B u‖ := by
  rw [trialToTest_def]
  exact (InnerProductSpace.toDual ℝ V).symm.norm_map (B u)

end TrialToTestDef

section IdealTestSubspace

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Completeness of the ideal test subspace `U_h.map B.trialToTest` whenever `U_h` is complete
and `B.SatisfiesInfSupWith β`. -/
theorem completeSpace_map_trialToTest (B : U →L[ℝ] V →L[ℝ] ℝ) (U_h : Submodule ℝ U)
    [CompleteSpace U_h] {β : ℝ} (hβ : B.SatisfiesInfSupWith β) :
    CompleteSpace (U_h.map (B.trialToTest : U →ₗ[ℝ] V)) := by
  let T_h : U_h →L[ℝ] V := B.trialToTest.comp U_h.subtypeL
  have hanti : AntilipschitzWith β⁻¹.toNNReal T_h := by
    refine T_h.antilipschitz_of_bound fun u_h ↦ ?_
    rw [Real.coe_toNNReal', max_eq_left (inv_nonneg.mpr hβ.pos.le),
      le_inv_mul_iff₀ hβ.pos]
    change β * ‖u_h.val‖ ≤ ‖B.trialToTest u_h.val‖
    rw [norm_trialToTest]
    exact hβ.mul_norm_le u_h.val
  have hclosed : IsClosed (T_h.range : Set V) := hanti.isClosed_range T_h.uniformContinuous
  have hrange : T_h.range = U_h.map (B.trialToTest : U →ₗ[ℝ] V) := by
    ext v
    simp [T_h, Submodule.mem_map]
  rw [← hrange]
  exact hclosed.completeSpace_coe

/-- Discrete trial inf–sup stability with constant `β` on `U_h × U_h.map B.trialToTest`. -/
theorem satisfiesInfSupWith_idealTest (B : U →L[ℝ] V →L[ℝ] ℝ) (U_h : Submodule ℝ U) {β : ℝ}
    (hβ : B.SatisfiesInfSupWith β) :
    (B.bilinearComp U_h.subtypeL
      (U_h.map (B.trialToTest : U →ₗ[ℝ] V)).subtypeL).SatisfiesInfSupWith β := by
  let V_h := U_h.map (B.trialToTest : U →ₗ[ℝ] V)
  let B_h := B.bilinearComp U_h.subtypeL V_h.subtypeL
  rw [satisfiesInfSupWith_iff]
  refine ⟨hβ.pos, fun u_h ↦ ?_⟩
  by_cases hBu : B u_h.val = 0
  · have hu0 : u_h = 0 := by
      have hker : u_h.val = 0 := (Submodule.eq_bot_iff _).mp hβ.ker_eq_bot u_h.val hBu
      exact Subtype.ext hker
    simp [hu0]
  · have hnorm_pos : 0 < ‖B u_h.val‖ := norm_pos_iff.mpr hBu
    let v_h : V_h := ⟨B.trialToTest u_h.val, Submodule.mem_map_of_mem u_h.property⟩
    have hv_norm : ‖v_h‖ = ‖B u_h.val‖ := by
      change ‖B.trialToTest u_h.val‖ = ‖B u_h.val‖
      exact norm_trialToTest B u_h.val
    have hsq : ‖B u_h.val‖ ^ 2 ≤ ‖B_h u_h‖ * ‖B u_h.val‖ := by
      calc ‖B u_h.val‖ ^ 2 = ‖B.trialToTest u_h.val‖ ^ 2 := by rw [norm_trialToTest]
        _ = ⟪B.trialToTest u_h.val, B.trialToTest u_h.val⟫_ℝ :=
            (real_inner_self_eq_norm_sq _).symm
        _ = B_h u_h v_h := by rw [inner_trialToTest_left]; rfl
        _ ≤ |B_h u_h v_h| := le_abs_self _
        _ = ‖B_h u_h v_h‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖B_h u_h‖ * ‖v_h‖ := (B_h u_h).le_opNorm v_h
        _ = ‖B_h u_h‖ * ‖B u_h.val‖ := by rw [hv_norm]
    have hle : ‖B u_h.val‖ ≤ ‖B_h u_h‖ := le_of_mul_le_mul_right (by simpa [sq] using hsq) hnorm_pos
    exact (hβ.mul_norm_le u_h.val).trans hle

/-- Discrete adjoint nondegeneracy on `U_h × U_h.map B.trialToTest`. -/
theorem isAdjointNondegenerate_idealTest (B : U →L[ℝ] V →L[ℝ] ℝ) (U_h : Submodule ℝ U) :
    (B.bilinearComp U_h.subtypeL
      (U_h.map (B.trialToTest : U →ₗ[ℝ] V)).subtypeL).IsAdjointNondegenerate := by
  rw [isAdjointNondegenerate_iff]
  intro v_h hv
  rcases Submodule.mem_map.mp v_h.property with ⟨w_h, hw_h, hTw⟩
  have hTw' : B.trialToTest w_h = v_h.val := hTw
  have h0 := hv ⟨w_h, hw_h⟩
  change B w_h v_h.val = 0 at h0
  rw [← hTw', ← inner_trialToTest_left, inner_self_eq_zero] at h0
  exact Subtype.ext (hTw'.symm.trans h0)

/-- Trial-to-test orthogonality for any ideal Petrov–Galerkin solution `u_h ∈ U_h`:
`⟪B.trialToTest (u - u_h), B.trialToTest w_h⟫_ℝ = 0` for all `w_h ∈ U_h`. -/
theorem idealPG_trialToTest_orthogonal_of_mem (B : U →L[ℝ] V →L[ℝ] ℝ) {U_h : Submodule ℝ U}
    {u u_h : U} (hgal : ∀ w_h ∈ U_h, B u_h (B.trialToTest w_h) = B u (B.trialToTest w_h))
    {w_h : U} (hw_h : w_h ∈ U_h) :
    ⟪B.trialToTest (u - u_h), B.trialToTest w_h⟫_ℝ = 0 := by
  rw [inner_trialToTest_left, map_sub, sub_apply, hgal w_h hw_h, sub_self]

/-- Trial-to-test orthogonality for the canonical ideal Petrov–Galerkin projector. -/
theorem idealPG_trialToTest_orthogonal (B : U →L[ℝ] V →L[ℝ] ℝ) (U_h : Submodule ℝ U)
    [CompleteSpace U_h] {β : ℝ} (hβ : B.SatisfiesInfSupWith β) (u : U)
    {w_h : U} (hw_h : w_h ∈ U_h) :
    let V_h := U_h.map (B.trialToTest : U →ₗ[ℝ] V)
    let _hc : CompleteSpace V_h := B.completeSpace_map_trialToTest U_h hβ
    let u_h := B.petrovGalerkinProjector U_h V_h
      (B.satisfiesInfSupWith_idealTest U_h hβ) (B.isAdjointNondegenerate_idealTest U_h) u
    ⟪B.trialToTest (u - u_h), B.trialToTest w_h⟫_ℝ = 0 := by
  intro V_h _ u_h
  refine B.idealPG_trialToTest_orthogonal_of_mem (U_h := U_h) (fun z hz ↦ ?_) hw_h
  exact B.apply_petrovGalerkinProjector_eq U_h V_h
    (B.satisfiesInfSupWith_idealTest U_h hβ) (B.isAdjointNondegenerate_idealTest U_h) u
    (Submodule.mem_map_of_mem hz)

/-- Residual optimality `‖B (u - u_h)‖ ≤ ‖B (u - w_h)‖` for ideal Petrov–Galerkin approximations.
-/
theorem idealPG_residual_le_of_mem (B : U →L[ℝ] V →L[ℝ] ℝ) {U_h : Submodule ℝ U} {u u_h : U}
    (hu_h : u_h ∈ U_h)
    (hgal : ∀ w_h ∈ U_h, B u_h (B.trialToTest w_h) = B u (B.trialToTest w_h))
    {w_h : U} (hw_h : w_h ∈ U_h) : ‖B (u - u_h)‖ ≤ ‖B (u - w_h)‖ := by
  have horth : ⟪B.trialToTest (u - u_h), B.trialToTest (u_h - w_h)⟫_ℝ = 0 :=
    B.idealPG_trialToTest_orthogonal_of_mem hgal (U_h.sub_mem hu_h hw_h)
  have hsplit : B.trialToTest (u - w_h) = B.trialToTest (u - u_h) + B.trialToTest (u_h - w_h) := by
    rw [← map_add, show (u - u_h) + (u_h - w_h) = u - w_h by abel]
  have hsq : ‖B (u - u_h)‖ ^ 2 ≤ ‖B (u - w_h)‖ ^ 2 := by
    rw [← norm_trialToTest B, ← norm_trialToTest B, hsplit, sq, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
    nlinarith [norm_nonneg (B.trialToTest (u_h - w_h))]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Residual optimality `‖B (u - u_h)‖ ≤ ‖B (u - w_h)‖` for the canonical ideal PG projector. -/
theorem idealPG_residual_le (B : U →L[ℝ] V →L[ℝ] ℝ) (U_h : Submodule ℝ U) [CompleteSpace U_h]
    {β : ℝ} (hβ : B.SatisfiesInfSupWith β) (u : U) {w_h : U} (hw_h : w_h ∈ U_h) :
    let V_h := U_h.map (B.trialToTest : U →ₗ[ℝ] V)
    let _hc : CompleteSpace V_h := B.completeSpace_map_trialToTest U_h hβ
    let u_h := B.petrovGalerkinProjector U_h V_h
      (B.satisfiesInfSupWith_idealTest U_h hβ) (B.isAdjointNondegenerate_idealTest U_h) u
    ‖B (u - u_h)‖ ≤ ‖B (u - w_h)‖ := by
  intro V_h _ u_h
  exact B.idealPG_residual_le_of_mem
    (B.petrovGalerkinProjector_mem U_h V_h _ _ u)
    (fun z hz ↦ B.apply_petrovGalerkinProjector_eq U_h V_h _ _ u (Submodule.mem_map_of_mem hz))
    hw_h

end IdealTestSubspace

section IdealOptimalTest

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exact `U`-orthogonality `⟪u - u_h, w_h⟫_ℝ = 0` of ideal Petrov–Galerkin under the optimal test
space `OptimalTestSpace B` when `B.ker = ⊥`. -/
theorem idealPG_orthogonal_optimalTest (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate]
    [CompleteSpace (OptimalTestSpace B)] (hker : B.ker = ⊥)
    (U_h : Submodule ℝ U) [CompleteSpace U_h] (u : U) {w_h : U} (hw_h : w_h ∈ U_h) :
    let Bopt := B.optimalTestBilin
    let V_h := U_h.map (Bopt.trialToTest : U →ₗ[ℝ] OptimalTestSpace B)
    let hβ := B.optimalTestBilin_satisfiesInfSupWith_one hker
    let _hc : CompleteSpace V_h := Bopt.completeSpace_map_trialToTest U_h hβ
    let u_h := Bopt.petrovGalerkinProjector U_h V_h
      (Bopt.satisfiesInfSupWith_idealTest U_h hβ) (Bopt.isAdjointNondegenerate_idealTest U_h) u
    ⟪u - u_h, w_h⟫_ℝ = 0 := by
  intro Bopt V_h hβ _ u_h
  let T : U →ₗᵢ[ℝ] OptimalTestSpace B :=
    { toLinearMap := Bopt.trialToTest.toLinearMap
      norm_map' := fun x ↦ by
        change ‖Bopt.trialToTest x‖ = ‖x‖
        rw [norm_trialToTest, B.norm_optimalTestBilin_eq hker x] }
  rw [← T.inner_map_map (u - u_h) w_h]
  exact Bopt.idealPG_trialToTest_orthogonal U_h hβ u hw_h

/-- Exact best approximation `‖u - u_h‖ ≤ ‖u - w_h‖` (constant `1`) of ideal Petrov–Galerkin
under the optimal test space `OptimalTestSpace B` when `B.ker = ⊥`. -/
theorem idealPG_best_approx_optimalTest (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate]
    [CompleteSpace (OptimalTestSpace B)] (hker : B.ker = ⊥)
    (U_h : Submodule ℝ U) [CompleteSpace U_h] (u : U) {w_h : U} (hw_h : w_h ∈ U_h) :
    let Bopt := B.optimalTestBilin
    let V_h := U_h.map (Bopt.trialToTest : U →ₗ[ℝ] OptimalTestSpace B)
    let hβ := B.optimalTestBilin_satisfiesInfSupWith_one hker
    let _hc : CompleteSpace V_h := Bopt.completeSpace_map_trialToTest U_h hβ
    let u_h := Bopt.petrovGalerkinProjector U_h V_h
      (Bopt.satisfiesInfSupWith_idealTest U_h hβ) (Bopt.isAdjointNondegenerate_idealTest U_h) u
    ‖u - u_h‖ ≤ ‖u - w_h‖ := by
  intro Bopt V_h hβ _ u_h
  have hres := Bopt.idealPG_residual_le U_h hβ u hw_h
  change ‖B.optimalTestBilin (u - u_h)‖ ≤ ‖B.optimalTestBilin (u - w_h)‖ at hres
  rwa [B.norm_optimalTestBilin_eq hker, B.norm_optimalTestBilin_eq hker] at hres

end IdealOptimalTest

section DiscreteMixed

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Predicate characterizing a discrete mixed / minimal-residual Petrov–Galerkin solution pair
`(ψ_h, u_h) ∈ V_h × U_h`: `⟪ψ_h, v_h⟫_ℝ + B u_h v_h = ℓ v_h` for all `v_h : V_h` and
`B w_h ψ_h = 0` for all `w_h : U_h`. -/
def IsDiscreteMixedSol (B : U →L[ℝ] V →L[ℝ] ℝ) (U_h : Submodule ℝ U) (V_h : Submodule ℝ V)
    (ℓ : StrongDual ℝ V) (ψ_h : V_h) (u_h : U_h) : Prop :=
  (∀ v_h : V_h, ⟪ψ_h, v_h⟫_ℝ + B u_h.val v_h.val = ℓ v_h.val) ∧ ∀ w_h : U_h, B w_h.val ψ_h.val = 0

/-- Definitional unfolding of `ContinuousLinearMap.IsDiscreteMixedSol`. -/
lemma isDiscreteMixedSol_def (B : U →L[ℝ] V →L[ℝ] ℝ) (U_h : Submodule ℝ U)
    (V_h : Submodule ℝ V) (ℓ : StrongDual ℝ V) (ψ_h : V_h) (u_h : U_h) :
    IsDiscreteMixedSol B U_h V_h ℓ ψ_h u_h =
      ((∀ v_h : V_h, ⟪ψ_h, v_h⟫_ℝ + B u_h.val v_h.val = ℓ v_h.val) ∧
        ∀ w_h : U_h, B w_h.val ψ_h.val = 0) := by rfl

/-- Equivalence characterization of `ContinuousLinearMap.IsDiscreteMixedSol`. -/
@[simp, grind =]
lemma isDiscreteMixedSol_iff {B : U →L[ℝ] V →L[ℝ] ℝ} {U_h : Submodule ℝ U}
    {V_h : Submodule ℝ V} {ℓ : StrongDual ℝ V} {ψ_h : V_h} {u_h : U_h} :
    IsDiscreteMixedSol B U_h V_h ℓ ψ_h u_h ↔
      (∀ v_h : V_h, ⟪ψ_h, v_h⟫_ℝ + B u_h.val v_h.val = ℓ v_h.val) ∧
        ∀ w_h : U_h, B w_h.val ψ_h.val = 0 := by exact Iff.rfl

/-- Norm identity `‖ψ_h‖ = ‖ℓ|_{V_h} - B_h u_h‖` relating the discrete mixed Riesz residual `ψ_h`
to the dual residual norm on `V_h`. -/
theorem norm_eq_of_isDiscreteMixedSol {B : U →L[ℝ] V →L[ℝ] ℝ} {U_h : Submodule ℝ U}
    {V_h : Submodule ℝ V} {ℓ : StrongDual ℝ V} {ψ_h : V_h} {u_h : U_h}
    (hsol : IsDiscreteMixedSol B U_h V_h ℓ ψ_h u_h) :
    ‖ψ_h‖ = ‖ℓ.comp V_h.subtypeL - (B.bilinearComp U_h.subtypeL V_h.subtypeL) u_h‖ := by
  have heq :
      innerSL ℝ ψ_h = ℓ.comp V_h.subtypeL - (B.bilinearComp U_h.subtypeL V_h.subtypeL) u_h := by
    ext v_h
    have hv := (isDiscreteMixedSol_iff.mp hsol).1 v_h
    change ⟪ψ_h, v_h⟫_ℝ = ℓ v_h.val - B u_h.val v_h.val
    linarith
  rw [← heq]
  refine le_antisymm ?_ ((innerSL ℝ ψ_h).opNorm_le_bound (norm_nonneg _) fun v_h ↦ ?_)
  · by_cases hψ : ψ_h = 0
    · simp [hψ]
    · have hpos : 0 < ‖ψ_h‖ := norm_pos_iff.mpr hψ
      have hsq : ‖ψ_h‖ ^ 2 ≤ ‖innerSL ℝ ψ_h‖ * ‖ψ_h‖ := by
        calc ‖ψ_h‖ ^ 2 = ⟪ψ_h, ψ_h⟫_ℝ := (real_inner_self_eq_norm_sq ψ_h).symm
          _ = |(innerSL ℝ ψ_h) ψ_h| := (abs_of_nonneg real_inner_self_nonneg).symm
          _ = ‖(innerSL ℝ ψ_h) ψ_h‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖innerSL ℝ ψ_h‖ * ‖ψ_h‖ := (innerSL ℝ ψ_h).le_opNorm ψ_h
      rw [sq] at hsq
      exact le_of_mul_le_mul_right hsq hpos
  · change ‖⟪ψ_h, v_h⟫_ℝ‖ ≤ ‖ψ_h‖ * ‖v_h‖
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm ψ_h v_h

/-- Unique solvability of the discrete mixed system `IsDiscreteMixedSol` on complete subspaces
`U_h × V_h` satisfying discrete inf–sup stability. -/
theorem existsUnique_discreteMixedSol (B : U →L[ℝ] V →L[ℝ] ℝ) (U_h : Submodule ℝ U)
    [CompleteSpace U_h] (V_h : Submodule ℝ V) [CompleteSpace V_h] {βh : ℝ}
    (hβh : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith βh)
    (ℓ : StrongDual ℝ V) :
    ∃! p : V_h × U_h, IsDiscreteMixedSol B U_h V_h ℓ p.1 p.2 := by
  let b : V_h →L[ℝ] U_h →L[ℝ] ℝ := (B.bilinearComp U_h.subtypeL V_h.subtypeL).flip
  have ha : ∀ v_h ∈ b.ker, (1 : ℝ) * ‖v_h‖ ^ 2 ≤ realInnerForm V_h v_h v_h := fun v_h _ ↦ by
    rw [one_mul, realInnerForm_apply, real_inner_self_eq_norm_sq]
  have hb : b.flip.SatisfiesInfSupWith βh := by
    change (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith βh
    exact hβh
  obtain ⟨p, ⟨hp1, hp2⟩, huniq⟩ :=
    existsUnique_saddlePoint zero_lt_one ha hb (ℓ.comp V_h.subtypeL) (0 : StrongDual ℝ U_h)
  refine ⟨p, ?_, fun q hq ↦ huniq q ?_⟩
  · dsimp only
    rw [isDiscreteMixedSol_iff]
    refine ⟨fun v_h ↦ ?_, fun w_h ↦ ?_⟩
    · simpa [b, realInnerForm_apply] using hp1 v_h
    · simpa [b] using hp2 w_h
  · dsimp only at hq
    rw [isDiscreteMixedSol_iff] at hq
    refine ⟨fun v_h ↦ ?_, fun w_h ↦ ?_⟩
    · simpa [b, realInnerForm_apply] using hq.1 v_h
    · simpa [b] using hq.2 w_h

/-- Equivalence between discrete mixed solvability `∃ ψ_h, IsDiscreteMixedSol ... ψ_h u_h` and
the exact minimal-residual problem `∀ w_h, ‖ℓ|_{V_h} - B_h u_h‖ ≤ ‖ℓ|_{V_h} - B_h w_h‖`. -/
theorem isDiscreteMixedSol_iff_minRes (B : U →L[ℝ] V →L[ℝ] ℝ) (U_h : Submodule ℝ U)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] (ℓ : StrongDual ℝ V) (u_h : U_h) :
    (∃ ψ_h : V_h, IsDiscreteMixedSol B U_h V_h ℓ ψ_h u_h) ↔
      ∀ w_h : U_h,
        ‖ℓ.comp V_h.subtypeL - (B.bilinearComp U_h.subtypeL V_h.subtypeL) u_h‖ ≤
          ‖ℓ.comp V_h.subtypeL - (B.bilinearComp U_h.subtypeL V_h.subtypeL) w_h‖ := by
  let B_h := B.bilinearComp U_h.subtypeL V_h.subtypeL
  let f_h := ℓ.comp V_h.subtypeL
  have ht := tfae_minRes_exact B_h (0 : U_h →L[ℝ] ℝ) f_h (0 : ℝ) u_h
  have h1 : (∀ w_h : U_h, ‖f_h - B_h u_h‖ ≤ ‖f_h - B_h w_h‖) ↔
      (∀ w_h : U_h, ‖f_h - B_h u_h‖ ^ 2 + ‖(0 : ℝ) - 0‖ ^ 2 ≤
        ‖f_h - B_h w_h‖ ^ 2 + ‖(0 : ℝ) - 0‖ ^ 2) := by
    simp only [sub_zero, norm_zero, zero_pow two_ne_zero, add_zero]
    refine forall_congr' fun w_h ↦ ?_
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
  have h3 : (∃ ψ_h : V_h, IsDiscreteMixedSol B U_h V_h ℓ ψ_h u_h) ↔
      (∃ ψ_h : V_h, (∀ v_h : V_h, ⟪ψ_h, v_h⟫_ℝ + B_h u_h v_h = f_h v_h) ∧
        ∀ w_h : U_h, B_h w_h ψ_h - ⟪(0 : ℝ), 0⟫_ℝ = -⟪(0 : ℝ), 0⟫_ℝ) := by
    simp only [isDiscreteMixedSol_iff, inner_zero_left, sub_zero, neg_zero]
    exact Iff.rfl
  exact h3.trans ((ht.out 3 1).trans h1.symm)

/-- Equivalence at `V_h = ⊤` between the discrete mixed system and the ideal Petrov–Galerkin
projection (`ψ_h = B.trialToTest (u - u_h)` and `u_h` equals the ideal PG projection of `u`). -/
theorem isDiscreteMixedSol_top_iff_idealPG [CompleteSpace V] (B : U →L[ℝ] V →L[ℝ] ℝ)
    (U_h : Submodule ℝ U) [CompleteSpace U_h] {β : ℝ} (hβ : B.SatisfiesInfSupWith β)
    (u : U) (ψ_h : (⊤ : Submodule ℝ V)) (u_h : U_h) :
    let V_ideal := U_h.map (B.trialToTest : U →ₗ[ℝ] V)
    let _hc : CompleteSpace V_ideal := B.completeSpace_map_trialToTest U_h hβ
    IsDiscreteMixedSol B U_h (⊤ : Submodule ℝ V) (B u) ψ_h u_h ↔
      ψ_h.val = B.trialToTest (u - u_h.val) ∧
        u_h.val = B.petrovGalerkinProjector U_h V_ideal
          (B.satisfiesInfSupWith_idealTest U_h hβ) (B.isAdjointNondegenerate_idealTest U_h) u := by
  intro V_ideal _
  rw [isDiscreteMixedSol_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hψ : ψ_h.val = B.trialToTest (u - u_h.val) := by
      refine ext_inner_right ℝ fun v ↦ ?_
      have hv := h1 ⟨v, Submodule.mem_top⟩
      rw [inner_trialToTest_left, map_sub, sub_apply]
      change ⟪ψ_h.val, v⟫_ℝ + B u_h.val v = B u v at hv
      linarith
    refine ⟨hψ, B.eq_petrovGalerkinProjector U_h V_ideal
      (B.satisfiesInfSupWith_idealTest U_h hβ) (B.isAdjointNondegenerate_idealTest U_h) u_h.property
      fun v_h hv_h ↦ ?_⟩
    rcases Submodule.mem_map.mp hv_h with ⟨w_h, hw_h, rfl⟩
    have hw := h2 ⟨w_h, hw_h⟩
    rw [hψ, ← inner_trialToTest_left, inner_trialToTest_right] at hw
    change B (u - u_h.val) (B.trialToTest w_h) = 0 at hw
    rw [map_sub, sub_apply] at hw
    change B u_h.val (B.trialToTest w_h) = B u (B.trialToTest w_h)
    linarith
  · rintro ⟨hψ, hu_eq⟩
    refine ⟨fun v_h ↦ ?_, fun w_h ↦ ?_⟩
    · change ⟪ψ_h.val, v_h.val⟫_ℝ + B u_h.val v_h.val = B u v_h.val
      rw [hψ, inner_trialToTest_left, map_sub, sub_apply]
      ring
    · rw [hψ, ← inner_trialToTest_left, inner_trialToTest_right]
      have hgal := B.apply_petrovGalerkinProjector_eq U_h V_ideal
        (B.satisfiesInfSupWith_idealTest U_h hβ) (B.isAdjointNondegenerate_idealTest U_h) u
        (Submodule.mem_map_of_mem w_h.property)
      rw [← hu_eq] at hgal
      change B u_h.val (B.trialToTest w_h.val) = B u (B.trialToTest w_h.val) at hgal
      change B (u - u_h.val) (B.trialToTest w_h.val) = 0
      rw [map_sub, sub_apply, hgal, sub_self]

/-- In finite dimensions with `finrank ℝ U_h = finrank ℝ V_h` and discrete inf–sup stability,
the discrete mixed system collapses to `ψ_h = 0` and standard Petrov–Galerkin equations. -/
theorem isDiscreteMixedSol_iff_discretePG_of_finrank_eq (B : U →L[ℝ] V →L[ℝ] ℝ)
    (U_h : Submodule ℝ U) [FiniteDimensional ℝ U_h] (V_h : Submodule ℝ V)
    [FiniteDimensional ℝ V_h] (hdim : finrank ℝ U_h = finrank ℝ V_h) {βh : ℝ}
    (hβh : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith βh)
    (ℓ : StrongDual ℝ V) (ψ_h : V_h) (u_h : U_h) :
    IsDiscreteMixedSol B U_h V_h ℓ ψ_h u_h ↔
      ψ_h = 0 ∧ ∀ v_h ∈ V_h, B u_h.val v_h = ℓ v_h := by
  rw [isDiscreteMixedSol_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hnd : (B.bilinearComp U_h.subtypeL V_h.subtypeL).IsAdjointNondegenerate :=
      isAdjointNondegenerate_of_finrank_eq hβh hdim
    have hψ : ψ_h = 0 := (isAdjointNondegenerate_iff.mp hnd) ψ_h h2
    refine ⟨hψ, fun v_h hv_h ↦ ?_⟩
    have hv := h1 ⟨v_h, hv_h⟩
    simpa [hψ] using hv
  · rintro ⟨rfl, hgal⟩
    refine ⟨fun v_h ↦ ?_, fun w_h ↦ by simp⟩
    simpa using hgal v_h.val v_h.property

/-- Fortin quasi-optimality bound `‖u - u_h‖ ≤ C_F * ‖B‖ * ‖B.symm‖ * ‖u - w_h‖` for the trial
component of any discrete mixed solution `(ψ_h, u_h)` of `IsDiscreteMixedSol`. -/
theorem norm_sub_le_of_isDiscreteMixedSol_of_fortin [CompleteSpace V]
    (B : U ≃L[ℝ] StrongDual ℝ V) (U_h : Submodule ℝ U) [CompleteSpace U_h]
    (V_h : Submodule ℝ V) [CompleteSpace V_h] {Q_h : V →L[ℝ] V_h} {C_F : ℝ}
    (hQ_orth : ∀ u_h : U_h, ∀ v : V, B u_h.val (Q_h v).val = B u_h.val v)
    (hQ_bound : ‖Q_h‖ ≤ C_F) (hC_F : 1 ≤ C_F) (u : U) {ψ_h : V_h} {u_h : U_h}
    (hsol : IsDiscreteMixedSol B.toContinuousLinearMap U_h V_h (B u) ψ_h u_h) (w_h : U_h) :
    ‖u - u_h.val‖ ≤
      C_F * ‖B.toContinuousLinearMap‖ * ‖B.symm.toContinuousLinearMap‖ * ‖u - w_h.val‖ := by
  have hmin := (isDiscreteMixedSol_iff_minRes B.toContinuousLinearMap U_h V_h (B u) u_h).mp
    ⟨ψ_h, hsol⟩
  refine norm_sub_le_homog_exact_of_fortin B U_h V_h hQ_orth hQ_bound hC_F u (fun z_h ↦ ?_) w_h
  exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (hmin z_h)

/-- Fortin quasi-optimality bound `‖u - u_h‖ ≤ C_F * ‖B‖ * β⁻¹ * ‖u - w_h‖` formulated directly
for a Nečas–Babuška bilinear form `B : U →L[ℝ] V →L[ℝ] ℝ`. -/
theorem norm_sub_le_of_isDiscreteMixedSol_of_fortin_necasBabuska [CompleteSpace U]
    [CompleteSpace V] {B : U →L[ℝ] V →L[ℝ] ℝ} {β : ℝ} (hβ : B.SatisfiesInfSupWith β)
    (hnd : B.IsAdjointNondegenerate) (U_h : Submodule ℝ U) [CompleteSpace U_h]
    (V_h : Submodule ℝ V) [CompleteSpace V_h] {Q_h : V →L[ℝ] V_h} {C_F : ℝ}
    (hQ_orth : ∀ u_h : U_h, ∀ v : V, B u_h.val (Q_h v).val = B u_h.val v)
    (hQ_bound : ‖Q_h‖ ≤ C_F) (hC_F : 1 ≤ C_F) (u : U) {ψ_h : V_h} {u_h : U_h}
    (hsol : IsDiscreteMixedSol B U_h V_h (B u) ψ_h u_h) (w_h : U_h) :
    ‖u - u_h.val‖ ≤ C_F * ‖B‖ * β⁻¹ * ‖u - w_h.val‖ := by
  let Be := B.necasBabuskaEquiv hβ hnd
  have hBe_sol : IsDiscreteMixedSol Be.toContinuousLinearMap U_h V_h (Be u) ψ_h u_h := by
    rw [isDiscreteMixedSol_iff] at hsol ⊢
    simpa [Be] using hsol
  have hQ_orth' : ∀ u_h : U_h, ∀ v : V, Be u_h.val (Q_h v).val = Be u_h.val v := fun u_h v ↦ by
    simpa [Be] using hQ_orth u_h v
  have hbound := norm_sub_le_of_isDiscreteMixedSol_of_fortin Be U_h V_h hQ_orth' hQ_bound hC_F u
    hBe_sol w_h
  have hBnorm : ‖Be.toContinuousLinearMap‖ = ‖B‖ := by
    congr 1; ext u' v'; simp [Be]
  have hsymm : ‖Be.symm.toContinuousLinearMap‖ ≤ β⁻¹ := B.norm_necasBabuskaEquiv_symm_le hβ hnd
  rw [hBnorm] at hbound
  refine hbound.trans ?_
  have hmul : 0 ≤ C_F * ‖B‖ := mul_nonneg (by linarith) (norm_nonneg B)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsymm hmul) (norm_nonneg _)

end DiscreteMixed

end IdealPG

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma e2_norm_sq (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  change ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = _
  simp only [Real.norm_eq_abs, sq_abs]

private lemma e2_inner_eq (x y : E2) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change y 0 * x 0 + y 1 * x 1 = _
  ring

/-- Anisotropic diagonal bilinear form `(x, y) ↦ x 0 * y 0 + 2 * (x 1 * y 1)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def diagAnisoWitness : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
    (2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))

/-- Definitional unfolding of `ContinuousLinearMap.diagAnisoWitness`. -/
lemma diagAnisoWitness_def :
    diagAnisoWitness =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) := by rfl

/-- Coordinate formula for `ContinuousLinearMap.diagAnisoWitness`. -/
@[simp, grind =]
lemma diagAnisoWitness_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    diagAnisoWitness x y = x 0 * y 0 + 2 * (x 1 * y 1) := by
  simp [diagAnisoWitness_def]

/-- Trial injectivity `diagAnisoWitness.ker = ⊥`. -/
theorem diagAnisoWitness_ker_eq_bot : diagAnisoWitness.ker = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hker : diagAnisoWitness x = 0 := hx
  have h0 : diagAnisoWitness x (EuclideanSpace.single 0 1) = 0 := by rw [hker]; rfl
  have h1 : diagAnisoWitness x (EuclideanSpace.single 1 1) = 0 := by rw [hker]; rfl
  simp only [diagAnisoWitness_apply] at h0 h1
  have hx0 : x 0 = 0 := by simpa using h0
  have hx1 : x 1 = 0 := by
    have h2 : 2 * x 1 = 0 := by simpa using h1
    linarith
  ext i
  fin_cases i <;> simp [hx0, hx1]

/-- Adjoint nondegeneracy of `diagAnisoWitness`. -/
theorem diagAnisoWitness_isAdjointNondegenerate : diagAnisoWitness.IsAdjointNondegenerate := by
  rw [isAdjointNondegenerate_iff]
  intro v hv
  have h0 : v 0 = 0 := by simpa using hv (EuclideanSpace.single 0 1)
  have h1 : v 1 = 0 := by
    have h2 : 2 * v 1 = 0 := by simpa using hv (EuclideanSpace.single 1 1)
    linarith
  ext i
  fin_cases i <;> simp [h0, h1]

/-- Transpose inf–sup stability `diagAnisoWitness.flip.SatisfiesInfSupWith 1`. -/
theorem diagAnisoWitness_flip_satisfiesInfSupWith :
    diagAnisoWitness.flip.SatisfiesInfSupWith 1 := by
  rw [satisfiesInfSupWith_iff]
  refine ⟨zero_lt_one, fun v ↦ ?_⟩
  rw [one_mul]
  by_cases hv : v = 0
  · simp [hv]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hsq : ‖v‖ ^ 2 ≤ ‖diagAnisoWitness.flip v‖ * ‖v‖ := by
      calc ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := e2_norm_sq v
        _ ≤ v 0 * v 0 + 2 * (v 1 * v 1) := by nlinarith [sq_nonneg (v 1)]
        _ = |diagAnisoWitness.flip v v| := by
            rw [flip_apply, diagAnisoWitness_apply]
            exact (abs_of_nonneg (by
              nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)])).symm
        _ = ‖diagAnisoWitness.flip v v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖diagAnisoWitness.flip v‖ * ‖v‖ := (diagAnisoWitness.flip v).le_opNorm v
    exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hv_pos

/-- Exact optimal test norm formula `diagAnisoWitness.optimalTestNorm v = √(v 0 ^ 2 + 4 * v 1 ^ 2)`.
-/
theorem diagAnisoWitness_optimalTestNorm (v : EuclideanSpace ℝ (Fin 2)) :
    diagAnisoWitness.optimalTestNorm v = Real.sqrt (v 0 ^ 2 + 4 * v 1 ^ 2) := by
  let y : E2 := v 0 • EuclideanSpace.single 0 1 + (2 * v 1) • EuclideanSpace.single 1 1
  have hy0 : y 0 = v 0 := by simp [y]
  have hy1 : y 1 = 2 * v 1 := by simp [y]
  have hy_norm : ‖y‖ = Real.sqrt (v 0 ^ 2 + 4 * v 1 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg y), e2_norm_sq, hy0, hy1]
    congr 1; ring
  have hinner : ∀ x : E2, diagAnisoWitness.flip v x = ⟪y, x⟫_ℝ := fun x ↦ by
    rw [flip_apply, diagAnisoWitness_apply, e2_inner_eq, hy0, hy1]; ring
  rw [optimalTestNorm_apply, ← hy_norm]
  refine le_antisymm ((diagAnisoWitness.flip v).opNorm_le_bound (norm_nonneg y) fun x ↦ ?_) ?_
  · rw [hinner x, Real.norm_eq_abs]
    exact abs_real_inner_le_norm y x
  · by_cases hy : y = 0
    · simp [hy]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hsq : ‖y‖ ^ 2 ≤ ‖diagAnisoWitness.flip v‖ * ‖y‖ := by
        calc ‖y‖ ^ 2 = ⟪y, y⟫_ℝ := (real_inner_self_eq_norm_sq y).symm
          _ = |diagAnisoWitness.flip v y| := by
              rw [hinner y, abs_of_nonneg real_inner_self_nonneg]
          _ = ‖diagAnisoWitness.flip v y‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖diagAnisoWitness.flip v‖ * ‖y‖ := (diagAnisoWitness.flip v).le_opNorm y
      exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hy_pos

/-- **Combined Optimal Test Norm and Discrete Mixed PG Witness** on `EuclideanSpace ℝ (Fin 2)`:
1. The optimal test norm of `e₁` under `diagAnisoWitness` is `2 ≠ 1 = ‖e₁‖`.
2. `diagAnisoWitness.optimalTestBilin` is an isometric linear isomorphism onto
   `StrongDual ℝ (OptimalTestSpace diagAnisoWitness)`.
3. For 1D `U_h = ℝ ∙ (e₀ + e₁)` and exact solution `u = e₀`, enriching `V_h = ⊤` (`dim = 2 > 1`)
   yields unique discrete mixed solution `u_h = (1/5)(e₀ + e₁)` with
   `ψ_h = (4/5) e₀ - (2/5) e₁ ≠ 0`, whereas matching the ideal test space
   `V_h = U_h.map diagAnisoWitness.trialToTest` (`dim = 1`) yields the same `u_h` with `ψ_h = 0`. -/
theorem exists_optimalTest_and_discreteMixed_witnesses :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let _instFact : Fact diagAnisoWitness.IsAdjointNondegenerate :=
      ⟨diagAnisoWitness_isAdjointNondegenerate⟩
    let U_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ (e₀ + e₁)
    let V_ideal : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      U_h.map (diagAnisoWitness.trialToTest :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    ‖(OptimalTestSpace.of (B := diagAnisoWitness) e₁)‖ = 2 ∧
      ‖e₁‖ = 1 ∧
      (∀ u : EuclideanSpace ℝ (Fin 2),
        ‖diagAnisoWitness.optimalTestBilin u‖ = ‖u‖) ∧
      Function.Bijective
        (diagAnisoWitness.optimalTestDualEquivOfFlip
          diagAnisoWitness_flip_satisfiesInfSupWith diagAnisoWitness_ker_eq_bot) ∧
      (∃ (ψ_h : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))) (u_h : U_h),
        IsDiscreteMixedSol diagAnisoWitness U_h (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
          (diagAnisoWitness e₀) ψ_h u_h ∧
        ψ_h ≠ 0 ∧
        ψ_h.val = (4 / 5 : ℝ) • e₀ - (2 / 5 : ℝ) • e₁ ∧
        u_h.val = (1 / 5 : ℝ) • (e₀ + e₁) ∧
        finrank ℝ U_h < finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))) ∧
      (∃ u_h : U_h,
        IsDiscreteMixedSol diagAnisoWitness U_h V_ideal (diagAnisoWitness e₀) 0 u_h ∧
        u_h.val = (1 / 5 : ℝ) • (e₀ + e₁) ∧
        finrank ℝ U_h = finrank ℝ V_ideal) := by
  intro e₀ e₁ _ U_h V_ideal
  have he₁_opt : ‖OptimalTestSpace.of (B := diagAnisoWitness) e₁‖ = 2 := by
    rw [OptimalTestSpace.norm_eq diagAnisoWitness, OptimalTestSpace.of_val,
      diagAnisoWitness_optimalTestNorm]
    have h4 : (e₁ 0) ^ 2 + 4 * (e₁ 1) ^ 2 = (2 : ℝ) ^ 2 := by simp [e₁]; norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  have he₁_euc : ‖e₁‖ = 1 := by
    have h1 : ‖e₁‖ ^ 2 = 1 := by rw [e2_norm_sq]; simp [e₁]
    nlinarith [norm_nonneg e₁]
  have hnorm_bilin : ∀ u : E2, ‖diagAnisoWitness.optimalTestBilin u‖ = ‖u‖ :=
    diagAnisoWitness.norm_optimalTestBilin_eq diagAnisoWitness_ker_eq_bot
  have hbij := (diagAnisoWitness.optimalTestDualEquivOfFlip
    diagAnisoWitness_flip_satisfiesInfSupWith diagAnisoWitness_ker_eq_bot).bijective
  let u_h0 : U_h := ⟨(1 / 5 : ℝ) • (e₀ + e₁), Submodule.mem_span_singleton.mpr ⟨1 / 5, rfl⟩⟩
  let ψ_h0 : (⊤ : Submodule ℝ E2) :=
    ⟨(4 / 5 : ℝ) • e₀ - (2 / 5 : ℝ) • e₁, Submodule.mem_top⟩
  have hψ0 : ψ_h0.val 0 = 4 / 5 := by simp [ψ_h0, e₀, e₁]
  have hψ1 : ψ_h0.val 1 = -2 / 5 := by simp [ψ_h0, e₀, e₁]; norm_num
  have hu0 : u_h0.val 0 = 1 / 5 := by simp [u_h0, e₀, e₁]
  have hu1 : u_h0.val 1 = 1 / 5 := by simp [u_h0, e₀, e₁]
  have hsol_top :
      IsDiscreteMixedSol diagAnisoWitness U_h (⊤ : Submodule ℝ E2)
        (diagAnisoWitness e₀) ψ_h0 u_h0 := by
    rw [isDiscreteMixedSol_iff]
    refine ⟨fun v_h ↦ ?_, fun w_h ↦ ?_⟩
    · change ⟪ψ_h0.val, v_h.val⟫_ℝ + diagAnisoWitness u_h0.val v_h.val = diagAnisoWitness e₀ v_h.val
      rw [e2_inner_eq, diagAnisoWitness_apply, diagAnisoWitness_apply, hψ0, hψ1, hu0, hu1]
      simp [e₀]; ring
    · rcases Submodule.mem_span_singleton.mp w_h.property with ⟨c, hc⟩
      have hw0 : w_h.val 0 = c := by rw [← hc]; simp [e₀, e₁]
      have hw1 : w_h.val 1 = c := by rw [← hc]; simp [e₀, e₁]
      rw [diagAnisoWitness_apply, hw0, hw1, hψ0, hψ1]
      ring
  have hψ_ne : ψ_h0 ≠ 0 := by
    intro h0
    have hval := congrArg (fun x : (⊤ : Submodule ℝ E2) ↦ x.val 0) h0
    simp [ψ_h0, e₀, e₁] at hval
  have hU_dim : finrank ℝ U_h = 1 := by
    refine finrank_span_singleton ?_
    intro h0
    have hval := congrFun (congrArg WithLp.ofLp h0) (0 : Fin 2)
    simp [e₀, e₁] at hval
  have hdim_lt : finrank ℝ U_h < finrank ℝ (⊤ : Submodule ℝ E2) := by
    rw [hU_dim, finrank_top, finrank_euclideanSpace_fin]
    norm_num
  have hsol_ideal :
      IsDiscreteMixedSol diagAnisoWitness U_h V_ideal (diagAnisoWitness e₀) 0 u_h0 := by
    rw [isDiscreteMixedSol_iff]
    refine ⟨fun v_h ↦ ?_, fun _ ↦ by simp⟩
    rcases Submodule.mem_map.mp v_h.property with ⟨w_h, hw_h, hTw⟩
    rcases Submodule.mem_span_singleton.mp hw_h with ⟨c, rfl⟩
    have hTw' : diagAnisoWitness.trialToTest (c • (e₀ + e₁)) = v_h.val := hTw
    have hv0 : v_h.val 0 = c := by
      have hcoord : (diagAnisoWitness.trialToTest (c • (e₀ + e₁))) 0 =
          ⟪e₀, diagAnisoWitness.trialToTest (c • (e₀ + e₁))⟫_ℝ := by
        rw [e2_inner_eq]; simp [e₀]
      rw [← hTw', hcoord, inner_trialToTest_right]
      simp [e₀, e₁]
    have hv1 : v_h.val 1 = 2 * c := by
      have hcoord : (diagAnisoWitness.trialToTest (c • (e₀ + e₁))) 1 =
          ⟪e₁, diagAnisoWitness.trialToTest (c • (e₀ + e₁))⟫_ℝ := by
        rw [e2_inner_eq]; simp [e₁]
      rw [← hTw', hcoord, inner_trialToTest_right]
      simp [e₀, e₁]; ring
    change ⟪(0 : V_ideal), v_h⟫_ℝ + diagAnisoWitness u_h0.val v_h.val = diagAnisoWitness e₀ v_h.val
    rw [inner_zero_left, zero_add, diagAnisoWitness_apply, diagAnisoWitness_apply,
      hu0, hu1, hv0, hv1]
    simp [e₀]; ring
  have hdim_eq : finrank ℝ U_h = finrank ℝ V_ideal := by
    have hV_eq : V_ideal = ℝ ∙ diagAnisoWitness.trialToTest (e₀ + e₁) := by
      simp [V_ideal, U_h, Submodule.map_span]
    have hTne : diagAnisoWitness.trialToTest (e₀ + e₁) ≠ 0 := by
      intro h0
      have hinner : diagAnisoWitness (e₀ + e₁) e₀ = 0 := by
        rw [← inner_trialToTest_left, h0, inner_zero_left]
      simp [e₀, e₁] at hinner
    have hV_dim : finrank ℝ V_ideal = 1 := by
      rw [hV_eq]
      exact finrank_span_singleton hTne
    exact hU_dim.trans hV_dim.symm
  exact ⟨he₁_opt, he₁_euc, hnorm_bilin, hbij,
    ⟨ψ_h0, u_h0, hsol_top, hψ_ne, rfl, rfl, hdim_lt⟩,
    ⟨u_h0, hsol_ideal, rfl, hdim_eq⟩⟩

end Witnesses

end ContinuousLinearMap

end
