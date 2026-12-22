module

public import PaperLib.Analysis.Semigroups.RapidStabilization.Gramian

/-!
# Subspace Rapid Stabilization Modulo Conserved Modes

Building on `PaperLib.Analysis.Semigroups.RapidStabilization.Basic` and
`PaperLib.Analysis.Semigroups.RapidStabilization.Gramian`, this module establishes:

* `Semigroups.StronglyContinuousGroup.Subspace.restrictSubmodule`,
  `Semigroups.StronglyContinuousGroup.Subspace.restrictSubmodule_apply`,
  `Semigroups.StronglyContinuousGroup.Subspace.isUnitary_restrictSubmodule`: restriction of a
  unitary strongly continuous group to a `U`-invariant complex subspace.
* `Semigroups.not_observability_of_nontrivial_orthocomplement`: obstruction to full-space
  observability under conserved modes in `H₀ᗮ`.
* `Semigroups.exists_feedback_exponential_stabilization_subspace`: rapid exponential stabilization
  on a closed `U`-invariant subspace `H₀` while preserving `H₀ᗮ` pointwise.
* `Semigroups.twoModePhaseMap`, `Semigroups.twoModePhaseGroup`,
  `Semigroups.isUnitary_twoModePhaseGroup`, `Semigroups.twoModePhaseGroup_witness`: concrete
  positive and negative two-mode stabilization witnesses on `EuclideanSpace ℂ (Fin 2)`.

## References

* Francisco J. Vielma-Leal, Ademir Pastor, *Exact Controllability and Stabilization for Linear
  Dispersive PDE’s on the Two-Dimensional Torus*, arXiv:2210.09130 (2022) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Semigroups.StronglyContinuousGroup.Subspace

open TauCeti.Semigroups
open Semigroups.RapidStabilization

section RestrictSubmodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Restricted unitary group on a `U`-invariant complex subspace `H₀`. -/
@[expose]
def restrictSubmodule (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (H₀ : Submodule ℂ H)
    (hinv : ∀ (t : ℝ), ∀ x ∈ H₀, U t x ∈ H₀) : StronglyContinuousGroup H₀ where
  toFun t := ((unitaryCLM U hU t).restrict (hinv t)).restrictScalars ℝ
  map_zero' := by
    ext x
    change (U 0 (x : H) : H) = (x : H)
    rw [U.map_zero_apply]
  map_add' s t := by
    ext x
    change (U (s + t) (x : H) : H) = U s (U t (x : H))
    rw [U.map_add_apply]
  continuousAt_zero' x :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (U.continuous_orbit (x : H)).continuousAt

/-- Coercion to `H` of `restrictSubmodule U hU H₀ hinv t x`. -/
@[simp]
theorem restrictSubmodule_apply (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (H₀ : Submodule ℂ H) (hinv : ∀ (t : ℝ), ∀ x ∈ H₀, U t x ∈ H₀) (t : ℝ) (x : H₀) :
    ((restrictSubmodule U hU H₀ hinv t x : H₀) : H) = U t (x : H) := rfl

/-- The restriction `restrictSubmodule U hU H₀ hinv` is unitary. -/
theorem isUnitary_restrictSubmodule (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (H₀ : Submodule ℂ H) (hinv : ∀ (t : ℝ), ∀ x ∈ H₀, U t x ∈ H₀) :
    (restrictSubmodule U hU H₀ hinv).IsUnitary :=
  StronglyContinuousGroup.IsUnitary.intro fun t x y ↦ by
    rw [Submodule.coe_inner, Submodule.coe_inner,
      restrictSubmodule_apply, restrictSubmodule_apply]
    exact hU.inner_map_map t (x : H) (y : H)

end RestrictSubmodule

end Semigroups.StronglyContinuousGroup.Subspace

namespace Semigroups

open TauCeti.Semigroups
open Semigroups.RapidStabilization
open Semigroups.StronglyContinuousGroup.Subspace

/-! ### 6. Observability Obstruction and Stabilization Modulo Conserved Subspaces -/

section SubspaceStabilization

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Obstruction to full-space observability under conserved modes.** If `H₀ᗮ` contains a
nonzero vector fixed by `U(t)` for all `t : ℝ` and orthogonal to `B(E)`, then full-space exact
observability fails at every horizon `T : ℝ` and for every `δ > 0`. -/
theorem not_observability_of_nontrivial_orthocomplement (U : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (B : E →L[ℂ] H) (H₀ : Submodule ℂ H)
    (hfix : ∀ (t : ℝ), ∀ y ∈ H₀ᗮ, U t y = y)
    (hB : ∀ e : E, B e ∈ H₀) (hne : ∃ y ∈ H₀ᗮ, y ≠ 0) (T : ℝ) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ φ : H, δ ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2 := by
  rintro ⟨δ, hδ, hobs⟩
  obtain ⟨y, hy_mem, hy_ne⟩ := hne
  have hBy : B.adjoint y = 0 := by
    refine ext_inner_left ℂ fun e ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    exact (Submodule.mem_orthogonal H₀ y).mp hy_mem (B e) (hB e)
  have hint0 : ∀ t : ℝ, B.adjoint ((unitaryCLM U hU (-t)).adjoint y) = 0 := fun t ↦ by
    rw [adjoint_unitaryCLM, neg_neg, unitaryCLM_apply, hfix t y hy_mem, hBy]
  have h0 := hobs y
  simp only [hint0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    intervalIntegral.integral_zero] at h0
  have hpos : 0 < δ ^ 2 * ‖y‖ ^ 2 :=
    mul_pos (sq_pos_of_pos hδ) (sq_pos_of_pos (norm_pos_iff.mpr hy_ne))
  linarith

omit [CompleteSpace E] in
private lemma subspace_duhamel_eq_ambient
    (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (B : E →L[ℂ] H)
    (H₀ : Submodule ℂ H) [CompleteSpace H₀]
    (hinv : ∀ (t : ℝ), ∀ x ∈ H₀, U t x ∈ H₀) (hfix : ∀ (t : ℝ), ∀ y ∈ H₀ᗮ, U t y = y)
    (hB : ∀ e : E, B e ∈ H₀) (K₀ : H₀ →L[ℂ] E) (u₀ : H) (s : ℝ) (hs : 0 ≤ s) :
    let U₀ := restrictSubmodule U hU H₀ hinv
    let hU₀ := isUnitary_restrictSubmodule U hU H₀ hinv
    let B₀ : E →L[ℂ] H₀ := B.codRestrict H₀ hB
    let K : H →L[ℂ] E := K₀.comp H₀.orthogonalProjectionOnto
    let S₀ := closedLoopSemigroup U₀ hU₀ B₀ K₀
    let x₀ : H₀ := H₀.orthogonalProjectionOnto u₀
    let y₀ : H := H₀ᗮ.starProjection u₀
    let u : ℝ → H := fun r ↦ (S₀.realOperator r x₀ : H) + y₀
    u s = unitaryCLM U hU s u₀ +
      ∫ r in (0 : ℝ)..s, unitaryCLM U hU (s - r) (B (K (u r))) := by
  intro U₀ hU₀ B₀ K S₀ x₀ y₀ u
  have hB₀_coe : H₀.subtypeL.comp B₀ = B := ContinuousLinearMap.subtypeL_comp_codRestrict B H₀ hB
  have hy₀_mem : y₀ ∈ H₀ᗮ := H₀ᗮ.starProjection_apply_mem u₀
  have hy₀_eq : u₀ - y₀ = (x₀ : H) := by
    have hy := H₀.starProjection_orthogonal_val u₀
    change y₀ = u₀ - H₀.starProjection u₀ at hy
    rw [hy, sub_sub_cancel]; rfl
  have hduh₀ := closedLoopSemigroup_realOperator_eq_duhamel U₀ hU₀ B₀ K₀ x₀ hs
  have hproj_u : ∀ r : ℝ, K (u r) = K₀ (S₀.realOperator r x₀) := fun r ↦ by
    have hproj : H₀.orthogonalProjectionOnto ((S₀.realOperator r x₀ : H₀) : H) =
        S₀.realOperator r x₀ :=
      Subtype.ext (H₀.starProjection_mem_subspace_eq_self (S₀.realOperator r x₀))
    have hproj_y : H₀.orthogonalProjectionOnto y₀ = 0 :=
      H₀.orthogonalProjectionOnto_eq_zero_iff.mpr hy₀_mem
    change K₀ (H₀.orthogonalProjectionOnto ((S₀.realOperator r x₀ : H) + y₀)) = _
    rw [map_add, hproj, hproj_y, add_zero]
  have hU₀_coe : (unitaryCLM U₀ hU₀ s x₀ : H) = unitaryCLM U hU s (x₀ : H) := rfl
  have hint : IntervalIntegrable
      (fun r ↦ unitaryCLM U₀ hU₀ (s - r) (B₀ (K₀ (S₀.realOperator r x₀)))) volume 0 s := by
    have hc1 : ContinuousOn (fun r : ℝ ↦ (s - r, B₀ (K₀ (S₀.realOperator r x₀))))
        (Set.Icc 0 s) :=
      (continuous_const.sub continuous_id).continuousOn.prodMk
        ((B₀.comp K₀).continuous.comp_continuousOn
          ((S₀.realOperator_continuousOn_Ici x₀).mono Icc_subset_Ici_self))
    exact ((continuous_uncurry_unitaryCLM U₀ hU₀).comp_continuousOn
      hc1).intervalIntegrable_of_Icc hs
  have hcomm := (H₀.subtypeL : H₀ →L[ℂ] H).intervalIntegral_comp_comm hint
  have h_sub_integrand : ∀ r : ℝ,
      H₀.subtypeL (unitaryCLM U₀ hU₀ (s - r) (B₀ (K₀ (S₀.realOperator r x₀)))) =
        unitaryCLM U hU (s - r) (B (K (u r))) := fun r ↦ by
    have h1 : H₀.subtypeL (unitaryCLM U₀ hU₀ (s - r) (B₀ (K₀ (S₀.realOperator r x₀)))) =
        unitaryCLM U hU (s - r) ((B₀ (K₀ (S₀.realOperator r x₀)) : H₀) : H) := rfl
    have h2 : ((B₀ (K₀ (S₀.realOperator r x₀)) : H₀) : H) =
        B (K₀ (S₀.realOperator r x₀)) :=
      congrFun (congrArg DFunLike.coe hB₀_coe) (K₀ (S₀.realOperator r x₀))
    rw [h1, h2, hproj_u r]
  have hU₀_int :
      ((∫ r in (0 : ℝ)..s,
          unitaryCLM U₀ hU₀ (s - r) (B₀ (K₀ (S₀.realOperator r x₀))) : H₀) : H) =
        ∫ r in (0 : ℝ)..s, unitaryCLM U hU (s - r) (B (K (u r))) := by
    change H₀.subtypeL
        (∫ r in (0 : ℝ)..s, unitaryCLM U₀ hU₀ (s - r) (B₀ (K₀ (S₀.realOperator r x₀)))) = _
    rw [← hcomm]
    exact intervalIntegral.integral_congr fun r _ ↦ h_sub_integrand r
  have hsplit_u₀ : unitaryCLM U hU s u₀ = unitaryCLM U hU s (x₀ : H) + y₀ := by
    have hu₀_sum : u₀ = (x₀ : H) + y₀ := by rw [← hy₀_eq, sub_add_cancel]
    conv_lhs => rw [hu₀_sum, map_add]
    rw [unitaryCLM_apply U hU s y₀, hfix s y₀ hy₀_mem]
  have hu_duh : (S₀.realOperator s x₀ : H) = unitaryCLM U hU s (x₀ : H) +
      ∫ r in (0 : ℝ)..s, unitaryCLM U hU (s - r) (B (K (u r))) := by
    have hcoe := congrArg (H₀.subtypeL : H₀ →L[ℂ] H) hduh₀
    change (S₀.realOperator s x₀ : H) =
        (unitaryCLM U₀ hU₀ s x₀ : H) +
          ((∫ r in (0 : ℝ)..s,
            unitaryCLM U₀ hU₀ (s - r) (B₀ (K₀ (S₀.realOperator r x₀))) : H₀) : H) at hcoe
    rw [hU₀_coe, hU₀_int] at hcoe
    exact hcoe
  change (S₀.realOperator s x₀ : H) + y₀ = _
  rw [hu_duh, hsplit_u₀]
  abel

/-- **Rapid Exponential Stabilization Modulo a Conserved Orthogonal Complement.** If `H₀` is a
closed `ℂ`-submodule such that `U(t)` preserves `H₀`, fixes `H₀ᗮ` pointwise, `B(E) ⊆ H₀`, and
`(U, B)` is exactly observable on `H₀` over `[0, T]` (`T > 0`, `δ > 0`), then for every `λ > 0`
there exist a bounded complex-linear feedback `K : H →L[ℂ] E` and `M > 0` such that the closed-loop
semigroup `S := closedLoopSemigroup U hU B K` preserves `H₀ᗮ.starProjection` and decays
exponentially on `u₀ - H₀ᗮ.starProjection u₀` at rate `λ`. -/
theorem exists_feedback_exponential_stabilization_subspace (U : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (B : E →L[ℂ] H) (H₀ : Submodule ℂ H) (hH₀ : IsClosed (H₀ : Set H))
    (hinv : ∀ (t : ℝ), ∀ x ∈ H₀, U t x ∈ H₀) (hfix : ∀ (t : ℝ), ∀ y ∈ H₀ᗮ, U t y = y)
    (hB : ∀ e : E, B e ∈ H₀) {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hobs : ∀ φ ∈ H₀, δ ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ K : H →L[ℂ] E, ∃ M : ℝ, 0 < M ∧ ∀ u₀ : H, ∀ t : ℝ, 0 ≤ t →
      H₀ᗮ.starProjection ((closedLoopSemigroup U hU B K).realOperator t u₀) =
          H₀ᗮ.starProjection u₀ ∧
        ‖(closedLoopSemigroup U hU B K).realOperator t u₀ - H₀ᗮ.starProjection u₀‖ ≤
          M * Real.exp (-lam * t) * ‖u₀ - H₀ᗮ.starProjection u₀‖ := by
  have : CompleteSpace H₀ := IsClosed.completeSpace_coe (hs := hH₀)
  let U₀ : StronglyContinuousGroup H₀ := restrictSubmodule U hU H₀ hinv
  have hU₀ : U₀.IsUnitary := isUnitary_restrictSubmodule U hU H₀ hinv
  let B₀ : E →L[ℂ] H₀ := B.codRestrict H₀ hB
  have hB₀_coe : H₀.subtypeL.comp B₀ = B := ContinuousLinearMap.subtypeL_comp_codRestrict B H₀ hB
  have hB₀_adj : ∀ φ₀ : H₀, B₀.adjoint φ₀ = B.adjoint (φ₀ : H) := fun φ₀ ↦ by
    refine ext_inner_left ℂ fun e ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    change ⟪(B₀ e : H₀), φ₀⟫_ℂ = ⟪B e, (φ₀ : H)⟫_ℂ
    rw [Submodule.coe_inner]
    change ⟪(H₀.subtypeL.comp B₀) e, (φ₀ : H)⟫_ℂ = _
    rw [hB₀_coe]
  have hU₀_coe_all : ∀ s : ℝ, ∀ x₀ : H₀,
      (unitaryCLM U₀ hU₀ s x₀ : H) = unitaryCLM U hU s (x₀ : H) := fun _ _ ↦ rfl
  have hobs₀ : ∀ φ₀ : H₀, δ ^ 2 * ‖φ₀‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B₀.adjoint ((unitaryCLM U₀ hU₀ (-t)).adjoint φ₀)‖ ^ 2 := fun φ₀ ↦ by
    have hnorm : ‖φ₀‖ = ‖(φ₀ : H)‖ := rfl
    rw [hnorm]
    refine (hobs (φ₀ : H) φ₀.property).trans_eq ?_
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [adjoint_unitaryCLM U₀, neg_neg, adjoint_unitaryCLM U, neg_neg, hB₀_adj, hU₀_coe_all]
  obtain ⟨M, hM_pos, hdecay₀⟩ :=
    rapid_exponential_stabilization U₀ hU₀ B₀ hT hδ hobs₀ hlam
  let K₀ : H₀ →L[ℂ] E := slemrodFeedback U₀ hU₀ B₀ hT hδ hlam hobs₀
  let S₀ : StronglyContinuousSemigroup H₀ := closedLoopSemigroup U₀ hU₀ B₀ K₀
  let K : H →L[ℂ] E := K₀.comp H₀.orthogonalProjectionOnto
  let S : StronglyContinuousSemigroup H := closedLoopSemigroup U hU B K
  refine ⟨K, M, hM_pos, fun u₀ t ht ↦ ?_⟩
  let x₀ : H₀ := H₀.orthogonalProjectionOnto u₀
  let y₀ : H := H₀ᗮ.starProjection u₀
  have hy₀_mem : y₀ ∈ H₀ᗮ := H₀ᗮ.starProjection_apply_mem u₀
  have hy₀_eq : u₀ - y₀ = (x₀ : H) := by
    have hy := H₀.starProjection_orthogonal_val u₀
    change y₀ = u₀ - H₀.starProjection u₀ at hy
    rw [hy, sub_sub_cancel]; rfl
  let u : ℝ → H := fun s ↦ (S₀.realOperator s x₀ : H) + y₀
  have hu_cont : ContinuousOn u (Set.Ici 0) := by
    have hs0 : ContinuousOn (fun s ↦ S₀.realOperator s x₀) (Set.Ici 0) :=
      S₀.realOperator_continuousOn_Ici x₀
    exact (H₀.subtypeL.continuous.comp_continuousOn hs0).add continuousOn_const
  have hu_eq : ∀ s : ℝ, 0 ≤ s → u s = unitaryCLM U hU s u₀ +
      ∫ r in (0 : ℝ)..s, unitaryCLM U hU (s - r) (B (K (u r))) :=
    subspace_duhamel_eq_ambient U hU B H₀ hinv hfix hB K₀ u₀
  have hS_eq : S.realOperator t u₀ = (S₀.realOperator t x₀ : H) + y₀ :=
    (eq_closedLoopSemigroup_of_continuousOn_duhamel U hU B K u₀ hu_cont hu_eq ht).symm
  have hproj_S₀ : H₀ᗮ.starProjection (S₀.realOperator t x₀ : H) = 0 :=
    H₀ᗮ.starProjection_apply_eq_zero_iff.mpr
      (by rw [H₀.orthogonal_orthogonal]; exact (S₀.realOperator t x₀).property)
  have hproj_y₀ : H₀ᗮ.starProjection y₀ = y₀ :=
    H₀ᗮ.starProjection_eq_self_iff.mpr hy₀_mem
  refine ⟨?_, ?_⟩
  · rw [hS_eq, map_add, hproj_S₀, hproj_y₀, zero_add]
  · rw [hS_eq, add_sub_cancel_right]
    change ‖S₀.realOperator t x₀‖ ≤ M * Real.exp (-lam * t) * ‖u₀ - y₀‖
    rw [hy₀_eq]
    exact hdecay₀ x₀ t ht

end SubspaceStabilization

/-! ### 7. Two-Mode Unitary Phase-Rotation Witnesses -/

section TwoModeWitness

/-- Bounded complex-linear two-mode phase-rotation operator `(z₀, z₁) ↦ (z₀, exp(i t) z₁)`. -/
@[expose]
def twoModePhaseMap (t : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm.toContinuousLinearMap.comp
    (({ toFun := fun (f : Fin 2 → ℂ) i ↦ if i = 0 then f 0 else Complex.exp (Complex.I * t) * f 1
        map_add' := fun f g ↦ by
          ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun c f ↦ by
          ext i; fin_cases i <;> simp [mul_left_comm] } : (Fin 2 → ℂ) →ₗ[ℂ]
          (Fin 2 → ℂ)).toContinuousLinearMap.comp
      (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap)

private lemma twoModePhaseMap_apply_zero (t : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    twoModePhaseMap t x 0 = x 0 := by
  simp [twoModePhaseMap]

private lemma twoModePhaseMap_apply_one (t : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    twoModePhaseMap t x 1 = Complex.exp (Complex.I * t) * x 1 := by
  simp [twoModePhaseMap]

/-- Unitary two-mode phase-rotation group `U(t)(z₀, z₁) = (z₀, exp(i t) z₁)` on `ℂ²`. -/
@[expose]
def twoModePhaseGroup : StronglyContinuousGroup (EuclideanSpace ℂ (Fin 2)) where
  toFun t := (twoModePhaseMap t).restrictScalars ℝ
  map_zero' := by
    ext x i
    fin_cases i
    · change twoModePhaseMap 0 x 0 = x 0; exact twoModePhaseMap_apply_zero 0 x
    · change twoModePhaseMap 0 x 1 = x 1; simp [twoModePhaseMap_apply_one]
  map_add' s t := by
    ext x i
    fin_cases i
    · change twoModePhaseMap (s + t) x 0 = twoModePhaseMap s (twoModePhaseMap t x) 0
      rw [twoModePhaseMap_apply_zero, twoModePhaseMap_apply_zero, twoModePhaseMap_apply_zero]
    · change twoModePhaseMap (s + t) x 1 = twoModePhaseMap s (twoModePhaseMap t x) 1
      rw [twoModePhaseMap_apply_one, twoModePhaseMap_apply_one, twoModePhaseMap_apply_one,
        Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]
  continuousAt_zero' x := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hexp : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * t) - 1) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
        continuous_const
    have h0 : Complex.exp (Complex.I * (0 : ℝ)) - 1 = 0 := by simp
    rcases le_or_gt ‖x‖ 0 with hx0 | hxpos
    · refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
      have hx0' : x = 0 := norm_le_zero_iff.mp hx0
      simpa [hx0'] using hε
    · obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
        Metric.continuousAt_iff.mp hexp.continuousAt (ε / ‖x‖) (div_pos hε hxpos)
      refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
      have h1 : ‖twoModePhaseMap t x - x‖ =
          ‖Complex.exp (Complex.I * t) - 1‖ * ‖x 1‖ := by
        have hsq : ‖twoModePhaseMap t x - x‖ ^ 2 =
            (‖Complex.exp (Complex.I * t) - 1‖ * ‖x 1‖) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have hz0 : (twoModePhaseMap t x - x) 0 = 0 := by
            change twoModePhaseMap t x 0 - x 0 = 0
            rw [twoModePhaseMap_apply_zero, sub_self]
          have hz1 : (twoModePhaseMap t x - x) 1 = (Complex.exp (Complex.I * t) - 1) * x 1 := by
            change twoModePhaseMap t x 1 - x 1 = _
            rw [twoModePhaseMap_apply_one]
            ring
          rw [hz0, hz1, norm_zero, zero_pow two_ne_zero, zero_add, norm_mul, mul_pow]
        have hsqrt := congrArg Real.sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hsqrt
      have hx1 : ‖x 1‖ ≤ ‖x‖ := PiLp.norm_apply_le x 1
      have hlt : ‖Complex.exp (Complex.I * t) - 1‖ < ε / ‖x‖ := by
        have h := hδ_ball ht
        rwa [h0, dist_zero_right] at h
      have hmap0 : (twoModePhaseMap 0).restrictScalars ℝ x = x := by
        ext i; fin_cases i
        · exact twoModePhaseMap_apply_zero 0 x
        · simp [twoModePhaseMap_apply_one]
      change dist ((twoModePhaseMap t).restrictScalars ℝ x)
          ((twoModePhaseMap 0).restrictScalars ℝ x) < ε
      rw [hmap0]
      calc dist (twoModePhaseMap t x) x = ‖twoModePhaseMap t x - x‖ := dist_eq_norm _ _
        _ = ‖Complex.exp (Complex.I * t) - 1‖ * ‖x 1‖ := h1
        _ ≤ ‖Complex.exp (Complex.I * t) - 1‖ * ‖x‖ :=
            mul_le_mul_of_nonneg_left hx1 (norm_nonneg _)
        _ < (ε / ‖x‖) * ‖x‖ := mul_lt_mul_of_pos_right hlt hxpos
        _ = ε := div_mul_cancel₀ ε hxpos.ne'

private lemma twoModePhaseGroup_apply (t : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    twoModePhaseGroup t x = twoModePhaseMap t x := rfl

/-- The two-mode phase-rotation group is unitary. -/
theorem isUnitary_twoModePhaseGroup : twoModePhaseGroup.IsUnitary :=
  StronglyContinuousGroup.IsUnitary.intro fun t x y ↦ by
    rw [twoModePhaseGroup_apply, twoModePhaseGroup_apply,
      PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      twoModePhaseMap_apply_zero, twoModePhaseMap_apply_zero,
      twoModePhaseMap_apply_one, twoModePhaseMap_apply_one]
    have hunit : starRingEnd ℂ (Complex.exp (Complex.I * t)) * Complex.exp (Complex.I * t) = 1 := by
      have hnorm : ‖Complex.exp (Complex.I * t)‖ = 1 := by simp
      have hsq : starRingEnd ℂ (Complex.exp (Complex.I * t)) * Complex.exp (Complex.I * t) =
          ((‖Complex.exp (Complex.I * t)‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq, hnorm]
      simp
    have hterm : ⟪Complex.exp (Complex.I * t) * x 1, Complex.exp (Complex.I * t) * y 1⟫_ℂ =
        ⟪x 1, y 1⟫_ℂ := by
      simp only [RCLike.inner_apply]
      rw [map_mul]
      calc Complex.exp (Complex.I * t) * y 1 *
            (starRingEnd ℂ (Complex.exp (Complex.I * t)) * starRingEnd ℂ (x 1))
          = (starRingEnd ℂ (Complex.exp (Complex.I * t)) * Complex.exp (Complex.I * t)) *
              (y 1 * starRingEnd ℂ (x 1)) := by ring
        _ = y 1 * starRingEnd ℂ (x 1) := by rw [hunit, one_mul]
    rw [hterm]

/-- **Positive and negative two-mode unitary rapid stabilization witnesses** on
`EuclideanSpace ℂ (Fin 2)`:
(a) with full-space actuation `B_full = id`, exact observability holds at `T = 1, δ = 1`, and
`slemrodFeedback` exponentially stabilizes `ℂ²` at every rate `lam > 0`;
(b) with single-mode actuation `B₁ c = (0, c)` and `H₀ = span {(0, 1)}`, full-space observability
fails for every `T : ℝ`, while rapid exponential stabilization holds on `H₀` while conserving
the `0`-th coordinate. -/
theorem twoModePhaseGroup_witness (lam : ℝ) (hlam : 0 < lam) :
    let U := twoModePhaseGroup
    let hU := isUnitary_twoModePhaseGroup
    let B_full : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
    let H₀ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
      Submodule.span ℂ {EuclideanSpace.single 1 (1 : ℂ)}
    let B₁ : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
        (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
    (∀ φ : EuclideanSpace ℂ (Fin 2), (1 : ℝ) ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..1, ‖B_full.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2) ∧
    (∃ M : ℝ, 0 < M ∧ ∀ u₀ : EuclideanSpace ℂ (Fin 2), ∀ t : ℝ, 0 ≤ t →
      ‖(closedLoopSemigroup U hU B_full
        (slemrodFeedback U hU B_full zero_lt_one zero_lt_one hlam
          (fun φ ↦ by
            have hnorm : ∀ t : ℝ,
                ‖B_full.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2 = ‖φ‖ ^ 2 := fun t ↦ by
              rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
                adjoint_unitaryCLM, neg_neg, norm_unitaryCLM_apply]
            have hint : (∫ t in (0 : ℝ)..1,
                ‖B_full.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2) = ‖φ‖ ^ 2 := by
              simp_rw [hnorm]; simp
            linarith))).realOperator t u₀‖ ≤ M * Real.exp (-lam * t) * ‖u₀‖) ∧
    (∀ T : ℝ, ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ φ : EuclideanSpace ℂ (Fin 2), δ ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B₁.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2) ∧
    (∃ K : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ, ∃ M : ℝ, 0 < M ∧
      ∀ u₀ : EuclideanSpace ℂ (Fin 2), ∀ t : ℝ, 0 ≤ t →
        H₀ᗮ.starProjection ((closedLoopSemigroup U hU B₁ K).realOperator t u₀) =
            H₀ᗮ.starProjection u₀ ∧
          ‖(closedLoopSemigroup U hU B₁ K).realOperator t u₀ - H₀ᗮ.starProjection u₀‖ ≤
            M * Real.exp (-lam * t) * ‖u₀ - H₀ᗮ.starProjection u₀‖) := by
  intro U hU B_full H₀ B₁
  have hobs_full : ∀ φ : EuclideanSpace ℂ (Fin 2), (1 : ℝ) ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..1, ‖B_full.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2 := fun φ ↦ by
    have hnorm : ∀ t : ℝ,
        ‖B_full.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2 = ‖φ‖ ^ 2 := fun t ↦ by
      rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
        adjoint_unitaryCLM, neg_neg, norm_unitaryCLM_apply]
    have hint : (∫ t in (0 : ℝ)..1,
        ‖B_full.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2) = ‖φ‖ ^ 2 := by
      simp_rw [hnorm]; simp
    linarith
  have hstab_full :=
    rapid_exponential_stabilization U hU B_full zero_lt_one zero_lt_one hobs_full hlam
  have he0_orth : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈ H₀ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
    simp
  have hfix : ∀ t : ℝ, ∀ y ∈ H₀ᗮ, U t y = y := fun t y hy ↦ by
    have hy1 : y 1 = 0 := by
      have h0 : ⟪y, EuclideanSpace.single (1 : Fin 2) (1 : ℂ)⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' H₀ y).mp hy _ (Submodule.subset_span (Set.mem_singleton _))
      simpa [PiLp.inner_apply, Fin.sum_univ_two] using h0
    ext i
    fin_cases i
    · change U t y 0 = y 0
      rw [show U t y = twoModePhaseMap t y from twoModePhaseGroup_apply t y,
        twoModePhaseMap_apply_zero]
    · change U t y 1 = y 1
      rw [show U t y = twoModePhaseMap t y from twoModePhaseGroup_apply t y,
        twoModePhaseMap_apply_one, hy1, mul_zero]
  have hinv : ∀ t : ℝ, ∀ x ∈ H₀, U t x ∈ H₀ := fun t x hx ↦ by
    rw [Submodule.mem_span_singleton] at hx ⊢
    obtain ⟨c, rfl⟩ := hx
    refine ⟨Complex.exp (Complex.I * t) * c, ?_⟩
    ext i
    fin_cases i
    · change ((Complex.exp (Complex.I * t) * c) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) 0 =
        U t (c • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) 0
      rw [show U t (c • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
          twoModePhaseMap t (c • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) from
          twoModePhaseGroup_apply t _,
        twoModePhaseMap_apply_zero]
      simp
    · change ((Complex.exp (Complex.I * t) * c) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) 1 =
        U t (c • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) 1
      rw [show U t (c • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
          twoModePhaseMap t (c • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) from
          twoModePhaseGroup_apply t _,
        twoModePhaseMap_apply_one]
      simp
  have hB₁ : ∀ c : ℂ, B₁ c ∈ H₀ := fun c ↦
    Submodule.smul_mem H₀ c (Submodule.subset_span (Set.mem_singleton _))
  have hne : ∃ y ∈ H₀ᗮ, y ≠ 0 := ⟨EuclideanSpace.single 0 1, he0_orth, by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0
    simp at this⟩
  have hfail : ∀ T : ℝ, ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ φ : EuclideanSpace ℂ (Fin 2), δ ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B₁.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2 :=
    fun T ↦ not_observability_of_nontrivial_orthocomplement U hU B₁ H₀ hfix hB₁ hne T
  have hobs_sub : ∀ φ ∈ H₀, (1 : ℝ) ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..1, ‖B₁.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2 := fun φ hφ ↦ by
    rw [Submodule.mem_span_singleton] at hφ
    obtain ⟨c, rfl⟩ := hφ
    have hnorm : ∀ t : ℝ,
        ‖B₁.adjoint ((unitaryCLM U hU (-t)).adjoint (c • EuclideanSpace.single 1 (1 : ℂ)))‖ ^ 2 =
          ‖c • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)‖ ^ 2 := fun t ↦ by
      rw [adjoint_unitaryCLM, neg_neg, unitaryCLM_apply]
      have hadj : ∀ z : EuclideanSpace ℂ (Fin 2), B₁.adjoint z = z 1 := fun z ↦ by
        have hinner : ⟪(1 : ℂ), B₁.adjoint z⟫_ℂ = ⟪EuclideanSpace.single (1 : Fin 2) 1, z⟫_ℂ := by
          rw [ContinuousLinearMap.adjoint_inner_right]
          change ⟪B₁ 1, z⟫_ℂ = _
          simp [B₁]
        simpa [PiLp.inner_apply, Fin.sum_univ_two] using hinner
      rw [hadj, show U t (c • EuclideanSpace.single 1 (1 : ℂ)) =
          twoModePhaseMap t (c • EuclideanSpace.single 1 (1 : ℂ)) from
          twoModePhaseGroup_apply t _,
        twoModePhaseMap_apply_one, PiLp.smul_apply, smul_eq_mul, norm_mul, norm_mul]
      have hnorm_exp : ‖Complex.exp (Complex.I * t)‖ = 1 := by simp
      have hsingle_norm : ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℂ) :
          EuclideanSpace ℂ (Fin 2))‖ = 1 := by
        simp
      rw [hnorm_exp, one_mul, norm_smul, hsingle_norm, mul_one]
      simp
    have hint : (∫ t in (0 : ℝ)..1,
        ‖B₁.adjoint ((unitaryCLM U hU (-t)).adjoint (c • EuclideanSpace.single 1 (1 : ℂ)))‖ ^
          2) = ‖c • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)‖ ^ 2 := by
      simp_rw [hnorm]; simp
    linarith
  have hH₀_closed : IsClosed (H₀ : Set (EuclideanSpace ℂ (Fin 2))) :=
    H₀.isClosed_of_finiteDimensional
  have hsub := exists_feedback_exponential_stabilization_subspace U hU B₁ H₀ hH₀_closed hinv
    hfix hB₁ zero_lt_one zero_lt_one hobs_sub hlam
  exact ⟨hobs_full, hstab_full, hfail, hsub⟩

end TwoModeWitness

end Semigroups

section CompatShims

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`Semigroups.StronglyContinuousGroup.Subspace.restrictSubmodule`. -/
abbrev TauCeti.Semigroups.StronglyContinuousGroup.restrictSubmodule
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) (H₀ : Submodule ℂ H)
    (hinv : ∀ (t : ℝ), ∀ x ∈ H₀, U t x ∈ H₀) :
    TauCeti.Semigroups.StronglyContinuousGroup H₀ :=
  Semigroups.StronglyContinuousGroup.Subspace.restrictSubmodule U hU H₀ hinv

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`Semigroups.StronglyContinuousGroup.Subspace.restrictSubmodule_apply`. -/
theorem TauCeti.Semigroups.StronglyContinuousGroup.restrictSubmodule_apply
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) (H₀ : Submodule ℂ H)
    (hinv : ∀ (t : ℝ), ∀ x ∈ H₀, U t x ∈ H₀) (t : ℝ) (x : H₀) :
    ((Semigroups.StronglyContinuousGroup.Subspace.restrictSubmodule U hU H₀ hinv t x : H₀) :
      H) = U t (x : H) :=
  Semigroups.StronglyContinuousGroup.Subspace.restrictSubmodule_apply U hU H₀ hinv t x

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`Semigroups.StronglyContinuousGroup.Subspace.isUnitary_restrictSubmodule`. -/
theorem TauCeti.Semigroups.StronglyContinuousGroup.isUnitary_restrictSubmodule
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) (H₀ : Submodule ℂ H)
    (hinv : ∀ (t : ℝ), ∀ x ∈ H₀, U t x ∈ H₀) :
    (Semigroups.StronglyContinuousGroup.Subspace.restrictSubmodule U hU H₀ hinv).IsUnitary :=
  Semigroups.StronglyContinuousGroup.Subspace.isUnitary_restrictSubmodule U hU H₀ hinv

end CompatShims
