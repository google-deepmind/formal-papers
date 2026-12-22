module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Inf–Sup Conditions, Adjoint Nondegeneracy, and the Nečas–Babuška Isomorphism Theorem

This module develops the foundational normed-space and Hilbert-space theory of continuous bilinear
forms `B : U →L[ℝ] V →L[ℝ] ℝ` via the trial inf–sup condition and adjoint nondegeneracy:

1. **Inf–sup condition, inf–sup constant, and adjoint nondegeneracy**: `SatisfiesInfSupWith`,
   dual closed-ball supremum characterizations, `IsAdjointNondegenerate` (and equivalence with
   `B.flip.ker = ⊥`), and greatest-lower-bound properties of `ContinuousLinearMap.infSupConstant`.
2. **Nečas–Babuška Isomorphism Theorem**: on real Hilbert spaces, `B : U →L[ℝ] StrongDual ℝ V` is
   invertible if and only if `B` satisfies the trial inf–sup condition and is adjoint-nondegenerate,
   yielding `ContinuousLinearMap.necasBabuskaEquiv`, unique solvability, `β⁻¹` inverse norm
   stability, and automatic adjoint-nondegeneracy in equal finite dimensions.
3. **Domain-authentic separation witnesses**: `indefiniteInfSupWitness` (Nečas–Babuška invertible
   yet non-coercive) and `degenerateInfSupWitness` (failing both inf–sup stability and adjoint
   nondegeneracy) on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `ContinuousLinearMap.SatisfiesInfSupWith`, `ContinuousLinearMap.infSupConstant`,
  `ContinuousLinearMap.IsAdjointNondegenerate`,
  `ContinuousLinearMap.norm_apply_eq_sSup_closedBall`,
  `ContinuousLinearMap.satisfiesInfSupWith_iff_sSup_closedBall`,
  `ContinuousLinearMap.le_infSupConstant_iff`, `ContinuousLinearMap.isGreatest_infSupConstant`,
  `ContinuousLinearMap.satisfiesInfSupWith_iff_le_infSupConstant`,
  `ContinuousLinearMap.isAdjointNondegenerate_iff_ker_flip_eq_bot`.
- `ContinuousLinearMap.isInvertible_iff_infSup_and_isAdjointNondegenerate`,
  `ContinuousLinearMap.necasBabuskaEquiv`,
  `ContinuousLinearMap.existsUnique_of_satisfiesInfSupWith`,
  `ContinuousLinearMap.norm_necasBabuskaEquiv_symm_apply_le`,
  `ContinuousLinearMap.norm_necasBabuskaEquiv_symm_le`,
  `ContinuousLinearMap.isInvertible_of_satisfiesInfSupWith_of_finrank_eq`,
  `ContinuousLinearMap.isAdjointNondegenerate_of_finrank_eq`.
- `ContinuousLinearMap.indefiniteInfSupWitness`, `ContinuousLinearMap.degenerateInfSupWitness`,
  `ContinuousLinearMap.indefiniteInfSupWitness_satisfiesInfSupWith`,
  `ContinuousLinearMap.indefiniteInfSupWitness_isAdjointNondegenerate`,
  `ContinuousLinearMap.not_isCoercive_indefiniteInfSupWitness`,
  `ContinuousLinearMap.not_satisfiesInfSupWith_degenerateInfSupWitness`,
  `ContinuousLinearMap.not_isAdjointNondegenerate_degenerateInfSupWitness`.

## References

* B. V. Rathish Kumar, Manisha Chowdhury, *Subgrid multiscale stabilized finite element analysis
  of fully-coupled unified Stokes-Darcy-Brinkman/Transport model*, arXiv:1911.11392 (2019)
  (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Module
open scoped InnerProductSpace NNReal

namespace ContinuousLinearMap

/-! ### 1. Inf–Sup Condition, Inf–Sup Constant, and Adjoint Nondegeneracy -/

section Seminormed

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- A continuous bilinear form `B : U →L[ℝ] V →L[ℝ] ℝ` satisfies the trial inf–sup condition with
constant `β` if `0 < β` and `β * ‖u‖ ≤ ‖B u‖` for every `u : U`. -/
def SatisfiesInfSupWith (B : U →L[ℝ] V →L[ℝ] ℝ) (β : ℝ) : Prop :=
  0 < β ∧ ∀ u : U, β * ‖u‖ ≤ ‖B u‖

/-- Definitional unfolding of `ContinuousLinearMap.SatisfiesInfSupWith`. -/
lemma satisfiesInfSupWith_def (B : U →L[ℝ] V →L[ℝ] ℝ) (β : ℝ) :
    B.SatisfiesInfSupWith β = (0 < β ∧ ∀ u : U, β * ‖u‖ ≤ ‖B u‖) := by rfl

/-- Equivalence characterization of `ContinuousLinearMap.SatisfiesInfSupWith`. -/
@[simp, grind =]
lemma satisfiesInfSupWith_iff {B : U →L[ℝ] V →L[ℝ] ℝ} {β : ℝ} :
    B.SatisfiesInfSupWith β ↔ 0 < β ∧ ∀ u : U, β * ‖u‖ ≤ ‖B u‖ := by rfl

/-- Positivity of the inf–sup constant from `SatisfiesInfSupWith`. -/
lemma SatisfiesInfSupWith.pos {B : U →L[ℝ] V →L[ℝ] ℝ} {β : ℝ}
    (hB : B.SatisfiesInfSupWith β) : 0 < β := hB.1

/-- Pointwise dual-norm lower bound from `SatisfiesInfSupWith`. -/
lemma SatisfiesInfSupWith.mul_norm_le {B : U →L[ℝ] V →L[ℝ] ℝ} {β : ℝ}
    (hB : B.SatisfiesInfSupWith β) (u : U) : β * ‖u‖ ≤ ‖B u‖ := hB.2 u

/-- Monotonicity of `SatisfiesInfSupWith` with respect to smaller positive constants. -/
lemma SatisfiesInfSupWith.mono {B : U →L[ℝ] V →L[ℝ] ℝ} {β₁ β₂ : ℝ}
    (hB : B.SatisfiesInfSupWith β₂) (hβ₁ : 0 < β₁) (hle : β₁ ≤ β₂) :
    B.SatisfiesInfSupWith β₁ :=
  ⟨hβ₁, fun u ↦ (mul_le_mul_of_nonneg_right hle (norm_nonneg u)).trans (hB.2 u)⟩

/-- Right-separating (adjoint-nondegeneracy) condition on a continuous bilinear form
`B : U →L[ℝ] V →L[ℝ] ℝ`: any `v : V` annihilated by `B u` for all `u : U` must vanish. -/
def IsAdjointNondegenerate (B : U →L[ℝ] V →L[ℝ] ℝ) : Prop :=
  ∀ v : V, (∀ u : U, B u v = 0) → v = 0

/-- Definitional unfolding of `ContinuousLinearMap.IsAdjointNondegenerate`. -/
lemma isAdjointNondegenerate_def (B : U →L[ℝ] V →L[ℝ] ℝ) :
    B.IsAdjointNondegenerate = (∀ v : V, (∀ u : U, B u v = 0) → v = 0) := by rfl

/-- Equivalence characterization of `ContinuousLinearMap.IsAdjointNondegenerate`. -/
@[simp, grind =]
lemma isAdjointNondegenerate_iff {B : U →L[ℝ] V →L[ℝ] ℝ} :
    B.IsAdjointNondegenerate ↔ ∀ v : V, (∀ u : U, B u v = 0) → v = 0 := by rfl

/-- Adjoint nondegeneracy of `B` is equivalent to triviality of the kernel of `B.flip`. -/
theorem isAdjointNondegenerate_iff_ker_flip_eq_bot {B : U →L[ℝ] V →L[ℝ] ℝ} :
    B.IsAdjointNondegenerate ↔ B.flip.ker = ⊥ := by
  rw [Submodule.eq_bot_iff]
  refine ⟨fun h v hv ↦ h v fun u ↦ ?_, fun h v hv ↦ h v ?_⟩
  · have hv' : B.flip v = 0 := hv
    simpa using congr($hv' u)
  · rw [LinearMap.mem_ker]
    ext u
    exact hv u

end Seminormed

section NormedTest

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- For a continuous bilinear form `B : U →L[ℝ] V →L[ℝ] ℝ` with normed test space `V`, the dual
norm `‖B u‖` equals the supremum of `|B u v|` over the closed unit ball of `V`. -/
theorem norm_apply_eq_sSup_closedBall (B : U →L[ℝ] V →L[ℝ] ℝ) (u : U) :
    ‖B u‖ = sSup ((fun v : V ↦ |B u v|) '' Metric.closedBall 0 1) := by
  simpa only [Real.norm_eq_abs] using (B u).sSup_unitClosedBall_eq_norm.symm

/-- Characterization of `SatisfiesInfSupWith` via the supremum over the closed unit ball of `V`. -/
theorem satisfiesInfSupWith_iff_sSup_closedBall {B : U →L[ℝ] V →L[ℝ] ℝ} {β : ℝ} :
    B.SatisfiesInfSupWith β ↔
      0 < β ∧ ∀ u : U, β * ‖u‖ ≤ sSup ((fun v : V ↦ |B u v|) '' Metric.closedBall 0 1) := by
  simp_rw [satisfiesInfSupWith_iff, norm_apply_eq_sSup_closedBall]

end NormedTest

section InfSupConstant

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- A trial inf–sup condition on a normed space `U` implies triviality of `B.ker`. -/
lemma SatisfiesInfSupWith.ker_eq_bot {B : U →L[ℝ] V →L[ℝ] ℝ} {β : ℝ}
    (hB : B.SatisfiesInfSupWith β) : B.ker = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  have h0 : β * ‖u‖ ≤ 0 := by
    have hbu : B u = 0 := hu
    simpa [hbu] using hB.mul_norm_le u
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h0 hB.pos) (norm_nonneg u))

/-- A trial inf–sup condition on a normed space `U` implies injectivity of `B`. -/
lemma SatisfiesInfSupWith.injective {B : U →L[ℝ] V →L[ℝ] ℝ} {β : ℝ}
    (hB : B.SatisfiesInfSupWith β) : Function.Injective B := by
  change Function.Injective B.toLinearMap
  rw [← LinearMap.ker_eq_bot]
  exact hB.ker_eq_bot

/-- The trial inf–sup constant `β(B)` of `B : U →L[ℝ] V →L[ℝ] ℝ`, defined as the infimum of
`‖B u‖ / ‖u‖` over all nonzero `u : U` (and equal to `0` when `U` is a subsingleton, since
`sInf ∅ = 0` in `ℝ`). -/
def infSupConstant (B : U →L[ℝ] V →L[ℝ] ℝ) : ℝ :=
  sInf ((fun u : {u : U // u ≠ 0} ↦ ‖B u.val‖ / ‖u.val‖) '' Set.univ)

/-- Definitional unfolding of `ContinuousLinearMap.infSupConstant`. -/
lemma infSupConstant_def (B : U →L[ℝ] V →L[ℝ] ℝ) :
    B.infSupConstant = sInf ((fun u : {u : U // u ≠ 0} ↦ ‖B u.val‖ / ‖u.val‖) '' Set.univ) := by rfl

private lemma bddBelow_infSup_set (B : U →L[ℝ] V →L[ℝ] ℝ) :
    BddBelow ((fun u : {u : U // u ≠ 0} ↦ ‖B u.val‖ / ‖u.val‖) '' Set.univ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, -, rfl⟩
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- When `U` is subsingleton (`U = {0}`), the inf–sup constant equals `0`. -/
@[simp]
theorem infSupConstant_of_subsingleton [Subsingleton U] (B : U →L[ℝ] V →L[ℝ] ℝ) :
    B.infSupConstant = 0 := by
  have hempty : IsEmpty {u : U // u ≠ 0} := ⟨fun u ↦ u.property (Subsingleton.elim u.val 0)⟩
  simp [infSupConstant_def, Set.image_univ, Set.range_eq_empty]

/-- The inf–sup constant `B.infSupConstant` is always nonnegative. -/
theorem infSupConstant_nonneg (B : U →L[ℝ] V →L[ℝ] ℝ) : 0 ≤ B.infSupConstant := by
  rw [infSupConstant_def]
  apply Real.sInf_nonneg
  rintro _ ⟨u, -, rfl⟩
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- The inf–sup constant is bounded above by the operator norm `‖B‖`. -/
theorem infSupConstant_le_norm (B : U →L[ℝ] V →L[ℝ] ℝ) : B.infSupConstant ≤ ‖B‖ := by
  by_cases hU : Nontrivial U
  · obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
    rw [infSupConstant_def]
    refine csInf_le_of_le (bddBelow_infSup_set B) ⟨⟨u₀, hu₀⟩, Set.mem_univ _, rfl⟩ ?_
    rw [div_le_iff₀ (norm_pos_iff.mpr hu₀)]
    exact B.le_opNorm u₀
  · rw [not_nontrivial_iff_subsingleton] at hU
    rw [infSupConstant_of_subsingleton]
    exact norm_nonneg B

/-- Fundamental lower bound `B.infSupConstant * ‖u‖ ≤ ‖B u‖` for every `u : U`. -/
theorem infSupConstant_mul_norm_le (B : U →L[ℝ] V →L[ℝ] ℝ) (u : U) :
    B.infSupConstant * ‖u‖ ≤ ‖B u‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hle : B.infSupConstant ≤ ‖B u‖ / ‖u‖ :=
      csInf_le (bddBelow_infSup_set B) ⟨⟨u, hu⟩, Set.mem_univ _, rfl⟩
    exact (le_div_iff₀ (norm_pos_iff.mpr hu)).mp hle

/-- On a nontrivial space `U`, `γ ≤ B.infSupConstant` holds if and only if `γ * ‖u‖ ≤ ‖B u‖` for
all `u : U`; in particular `B.infSupConstant` is the greatest nonnegative real `γ` satisfying
`γ * ‖u‖ ≤ ‖B u‖` for every `u : U`. -/
theorem le_infSupConstant_iff [Nontrivial U] {B : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ} :
    γ ≤ B.infSupConstant ↔ ∀ u : U, γ * ‖u‖ ≤ ‖B u‖ := by
  refine ⟨fun h u ↦ (mul_le_mul_of_nonneg_right h (norm_nonneg u)).trans
      (B.infSupConstant_mul_norm_le u), fun h ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
  have hne : ((fun u : {u : U // u ≠ 0} ↦ ‖B u.val‖ / ‖u.val‖) '' Set.univ).Nonempty :=
    ⟨‖B u₀‖ / ‖u₀‖, ⟨u₀, hu₀⟩, Set.mem_univ _, rfl⟩
  rw [infSupConstant_def]
  refine le_csInf hne ?_
  rintro _ ⟨u, -, rfl⟩
  exact (le_div_iff₀ (norm_pos_iff.mpr u.property)).mpr (h u.val)

/-- Greatest-lower-bound `IsGreatest` formulation of `B.infSupConstant` on nontrivial `U`. -/
theorem isGreatest_infSupConstant [Nontrivial U] (B : U →L[ℝ] V →L[ℝ] ℝ) :
    IsGreatest {γ : ℝ | 0 ≤ γ ∧ ∀ u : U, γ * ‖u‖ ≤ ‖B u‖} B.infSupConstant :=
  ⟨⟨B.infSupConstant_nonneg, B.infSupConstant_mul_norm_le⟩,
    fun _ hγ ↦ le_infSupConstant_iff.mpr hγ.2⟩

/-- On a nontrivial space `U`, `B.SatisfiesInfSupWith β` holds if and only if
`0 < β ≤ B.infSupConstant`. -/
theorem satisfiesInfSupWith_iff_le_infSupConstant [Nontrivial U] {B : U →L[ℝ] V →L[ℝ] ℝ}
    {β : ℝ} : B.SatisfiesInfSupWith β ↔ 0 < β ∧ β ≤ B.infSupConstant := by
  rw [satisfiesInfSupWith_iff, le_infSupConstant_iff]

/-- If `0 < B.infSupConstant`, then `B` satisfies the trial inf–sup condition with constant
`B.infSupConstant`. -/
lemma satisfiesInfSupWith_infSupConstant {B : U →L[ℝ] V →L[ℝ] ℝ}
    (hpos : 0 < B.infSupConstant) : B.SatisfiesInfSupWith B.infSupConstant :=
  ⟨hpos, B.infSupConstant_mul_norm_le⟩

end InfSupConstant

/-! ### 2. Nečas–Babuška Isomorphism Theorem -/

section NecasBabuska

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Surjectivity of `B : U →L[ℝ] StrongDual ℝ V` from trial inf–sup stability and
adjoint-nondegeneracy on real Hilbert spaces. -/
lemma SatisfiesInfSupWith.range_eq_top {B : U →L[ℝ] V →L[ℝ] ℝ} {β : ℝ}
    (hβ : B.SatisfiesInfSupWith β) (hnd : B.IsAdjointNondegenerate) :
    B.range = ⊤ := by
  let R : StrongDual ℝ V ≃ₗᵢ[ℝ] V := (InnerProductSpace.toDual ℝ V).symm
  let T : U →L[ℝ] V := R.toContinuousLinearEquiv.toContinuousLinearMap.comp B
  have hT_inner (u : U) (v : V) : ⟪T u, v⟫_ℝ = B u v := by
    change ⟪(InnerProductSpace.toDual ℝ V).symm (B u), v⟫_ℝ = B u v
    exact InnerProductSpace.toDual_symm_apply
  have hT_norm (u : U) : ‖T u‖ = ‖B u‖ := R.norm_map (B u)
  have hanti : AntilipschitzWith β⁻¹.toNNReal T := by
    refine T.antilipschitz_of_bound fun u ↦ ?_
    rw [Real.coe_toNNReal', max_eq_left (inv_nonneg.mpr hβ.pos.le),
      le_inv_mul_iff₀ hβ.pos, hT_norm]
    exact hβ.mul_norm_le u
  have hclosed : IsClosed (T.range : Set V) := hanti.isClosed_range T.uniformContinuous
  have : CompleteSpace T.range := hclosed.completeSpace_coe
  have horth : T.rangeᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    refine hnd v fun u ↦ ?_
    rw [← hT_inner u v]
    exact (Submodule.mem_orthogonal T.range v).mp hv (T u) ⟨u, rfl⟩
  have hTrange : T.range = ⊤ := by
    rw [← T.range.orthogonal_orthogonal, horth, Submodule.bot_orthogonal_eq_top]
  rw [Submodule.eq_top_iff']
  intro ℓ
  have hmem : R ℓ ∈ T.range := hTrange.symm ▸ Submodule.mem_top
  obtain ⟨u, hu⟩ := hmem
  refine ⟨u, ?_⟩
  apply R.injective
  exact hu

/-- **Nečas–Babuška Isomorphism Equivalence.** A continuous bilinear form `B` on real Hilbert spaces
`U` and `V` induces an invertible operator `B : U →L[ℝ] StrongDual ℝ V` if and only if `B`
satisfies the trial inf–sup condition for some `β > 0` and is adjoint-nondegenerate on `V`. -/
theorem isInvertible_iff_infSup_and_isAdjointNondegenerate {B : U →L[ℝ] V →L[ℝ] ℝ} :
    B.IsInvertible ↔ (∃ β : ℝ, B.SatisfiesInfSupWith β) ∧ B.IsAdjointNondegenerate := by
  refine ⟨fun hinv ↦ ⟨?_, ?_⟩, fun ⟨⟨β, hβ⟩, hnd⟩ ↦ ?_⟩
  · by_cases hzero : ‖B.inverse‖ = 0
    · refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
      have hbu : ‖u‖ ≤ 0 := by
        calc ‖u‖ = ‖B.inverse (B u)‖ := by rw [hinv.inverse_apply_self]
          _ ≤ ‖B.inverse‖ * ‖B u‖ := B.inverse.le_opNorm (B u)
          _ = 0 := by rw [hzero, zero_mul]
      have hu0 : ‖u‖ = 0 := le_antisymm hbu (norm_nonneg u)
      simp [hu0]
    · have hpos : 0 < ‖B.inverse‖ := lt_of_le_of_ne (norm_nonneg B.inverse) (Ne.symm hzero)
      refine ⟨‖B.inverse‖⁻¹, inv_pos.mpr hpos, fun u ↦ ?_⟩
      rw [inv_mul_le_iff₀ hpos]
      calc ‖u‖ = ‖B.inverse (B u)‖ := by rw [hinv.inverse_apply_self]
        _ ≤ ‖B.inverse‖ * ‖B u‖ := B.inverse.le_opNorm (B u)
  · intro v hv
    obtain ⟨u, hu⟩ := hinv.surjective ((InnerProductSpace.toDual ℝ V) v)
    have hvv : ⟪v, v⟫_ℝ = 0 := by
      calc ⟪v, v⟫_ℝ = (InnerProductSpace.toDual ℝ V) v v := rfl
        _ = B u v := by rw [← hu]
        _ = 0 := hv u
    exact inner_self_eq_zero.mp hvv
  · exact ⟨ContinuousLinearEquiv.ofBijective B hβ.ker_eq_bot (hβ.range_eq_top hnd), rfl⟩

/-- **Nečas–Babuška Continuous Linear Equivalence.** Under trial inf–sup stability with constant
`β > 0` and adjoint-nondegeneracy, `B` upgrades to a topological linear isomorphism
`U ≃L[ℝ] StrongDual ℝ V`. -/
def necasBabuskaEquiv (B : U →L[ℝ] V →L[ℝ] ℝ) {β : ℝ}
    (hβ : B.SatisfiesInfSupWith β) (hnd : B.IsAdjointNondegenerate) :
    U ≃L[ℝ] StrongDual ℝ V :=
  ContinuousLinearEquiv.ofBijective B hβ.ker_eq_bot (hβ.range_eq_top hnd)

/-- Definitional unfolding of `ContinuousLinearMap.necasBabuskaEquiv`. -/
lemma necasBabuskaEquiv_def (B : U →L[ℝ] V →L[ℝ] ℝ) {β : ℝ}
    (hβ : B.SatisfiesInfSupWith β) (hnd : B.IsAdjointNondegenerate) :
    B.necasBabuskaEquiv hβ hnd =
      ContinuousLinearEquiv.ofBijective B hβ.ker_eq_bot (hβ.range_eq_top hnd) := by rfl

/-- Forward application of `ContinuousLinearMap.necasBabuskaEquiv` agrees with `B`. -/
@[simp, grind =]
lemma necasBabuskaEquiv_apply (B : U →L[ℝ] V →L[ℝ] ℝ) {β : ℝ}
    (hβ : B.SatisfiesInfSupWith β) (hnd : B.IsAdjointNondegenerate) (u : U) :
    B.necasBabuskaEquiv hβ hnd u = B u := by rfl

/-- The inverse Nečas–Babuška isomorphism solves the variational equation `B (B⁻¹ ℓ) v = ℓ v`. -/
@[simp, grind =]
lemma apply_necasBabuskaEquiv_symm (B : U →L[ℝ] V →L[ℝ] ℝ) {β : ℝ}
    (hβ : B.SatisfiesInfSupWith β) (hnd : B.IsAdjointNondegenerate)
    (ℓ : StrongDual ℝ V) (v : V) :
    B ((B.necasBabuskaEquiv hβ hnd).symm ℓ) v = ℓ v := by
  change (B.necasBabuskaEquiv hβ hnd ((B.necasBabuskaEquiv hβ hnd).symm ℓ)) v = ℓ v
  simp

/-- Uniqueness characterization of the inverse Nečas–Babuška operator. -/
theorem eq_necasBabuskaEquiv_symm {B : U →L[ℝ] V →L[ℝ] ℝ} {β : ℝ}
    (hβ : B.SatisfiesInfSupWith β) (hnd : B.IsAdjointNondegenerate)
    {ℓ : StrongDual ℝ V} {u : U} (hu : ∀ v : V, B u v = ℓ v) :
    u = (B.necasBabuskaEquiv hβ hnd).symm ℓ := by
  apply (B.necasBabuskaEquiv hβ hnd).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, necasBabuskaEquiv_apply]
  ext v
  exact hu v

/-- **Nečas–Babuška Existence and Uniqueness.** Under trial inf–sup stability and
adjoint-nondegeneracy, for every `ℓ : StrongDual ℝ V` there exists a unique `u : U` such that
`B u v = ℓ v` for all `v : V`. -/
theorem existsUnique_of_satisfiesInfSupWith {B : U →L[ℝ] V →L[ℝ] ℝ} {β : ℝ}
    (hβ : B.SatisfiesInfSupWith β) (hnd : B.IsAdjointNondegenerate) (ℓ : StrongDual ℝ V) :
    ∃! u : U, ∀ v : V, B u v = ℓ v :=
  ⟨(B.necasBabuskaEquiv hβ hnd).symm ℓ, B.apply_necasBabuskaEquiv_symm hβ hnd ℓ,
    fun _ hu ↦ B.eq_necasBabuskaEquiv_symm hβ hnd hu⟩

/-- **Nečas–Babuška A Priori Stability.** The unique solution `u = (B.necasBabuskaEquiv hβ hnd)⁻¹ ℓ`
satisfies `‖u‖ ≤ ‖ℓ‖ / β`. -/
theorem norm_necasBabuskaEquiv_symm_apply_le {B : U →L[ℝ] V →L[ℝ] ℝ} {β : ℝ}
    (hβ : B.SatisfiesInfSupWith β) (hnd : B.IsAdjointNondegenerate) (ℓ : StrongDual ℝ V) :
    ‖(B.necasBabuskaEquiv hβ hnd).symm ℓ‖ ≤ ‖ℓ‖ / β := by
  rw [le_div_iff₀ hβ.pos, mul_comm]
  calc β * ‖(B.necasBabuskaEquiv hβ hnd).symm ℓ‖
      ≤ ‖B ((B.necasBabuskaEquiv hβ hnd).symm ℓ)‖ := hβ.mul_norm_le _
    _ = ‖ℓ‖ := by
        change ‖B.necasBabuskaEquiv hβ hnd ((B.necasBabuskaEquiv hβ hnd).symm ℓ)‖ = ‖ℓ‖
        simp

/-- Operator-norm bound `‖(B.necasBabuskaEquiv hβ hnd).symm‖ ≤ β⁻¹` on the inverse isomorphism. -/
theorem norm_necasBabuskaEquiv_symm_le {B : U →L[ℝ] V →L[ℝ] ℝ} {β : ℝ}
    (hβ : B.SatisfiesInfSupWith β) (hnd : B.IsAdjointNondegenerate) :
    ‖(B.necasBabuskaEquiv hβ hnd).symm.toContinuousLinearMap‖ ≤ β⁻¹ := by
  refine opNorm_le_bound _ (inv_nonneg.mpr hβ.pos.le) fun ℓ ↦ ?_
  rw [inv_mul_eq_div]
  exact B.norm_necasBabuskaEquiv_symm_apply_le hβ hnd ℓ

end NecasBabuska

section EqualFinrank

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- In finite dimensions with `finrank ℝ U = finrank ℝ V`, the trial inf–sup condition automatically
implies invertibility of `B : U →L[ℝ] StrongDual ℝ V`. -/
theorem isInvertible_of_satisfiesInfSupWith_of_finrank_eq {B : U →L[ℝ] V →L[ℝ] ℝ} {β : ℝ}
    (hβ : B.SatisfiesInfSupWith β) (hdim : finrank ℝ U = finrank ℝ V) :
    B.IsInvertible := by
  have hdual : finrank ℝ U = finrank ℝ (V →L[ℝ] ℝ) :=
    hdim.trans ContinuousLinearMap.dual_finrank_eq.symm
  exact ⟨((B : U →ₗ[ℝ] V →L[ℝ] ℝ).linearEquivOfInjective hβ.injective
    hdual).toContinuousLinearEquiv, by ext u; simp⟩

/-- In finite dimensions with `finrank ℝ U = finrank ℝ V`, the trial inf–sup condition automatically
implies adjoint-nondegeneracy on `V`. -/
theorem isAdjointNondegenerate_of_finrank_eq {B : U →L[ℝ] V →L[ℝ] ℝ} {β : ℝ}
    (hβ : B.SatisfiesInfSupWith β) (hdim : finrank ℝ U = finrank ℝ V) :
    B.IsAdjointNondegenerate := by
  have hinv : B.IsInvertible := B.isInvertible_of_satisfiesInfSupWith_of_finrank_eq hβ hdim
  intro v hv
  by_contra hv0
  obtain ⟨ℓalg, hℓalg⟩ := Module.Projective.exists_dual_eq_one ℝ hv0
  let ℓ : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓalg
  obtain ⟨u, hu⟩ := hinv.surjective ℓ
  have h1 : B u v = 1 := by
    calc B u v = ℓ v := by rw [hu]
      _ = ℓalg v := rfl
      _ = 1 := hℓalg
  exact one_ne_zero (h1.symm.trans (hv u))

end EqualFinrank

/-! ### 3. Domain-Authentic Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Indefinite Lorentzian bilinear form `(x, y) ↦ x 0 * y 0 - x 1 * y 1` on the nontrivial
Hilbert space `EuclideanSpace ℝ (Fin 2)`. -/
def indefiniteInfSupWitness :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) -
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))

/-- Definitional unfolding of `ContinuousLinearMap.indefiniteInfSupWitness`. -/
lemma indefiniteInfSupWitness_def :
    indefiniteInfSupWitness =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) -
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by rfl

/-- Coordinate formula for `ContinuousLinearMap.indefiniteInfSupWitness`. -/
@[simp, grind =]
lemma indefiniteInfSupWitness_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    indefiniteInfSupWitness x y = x 0 * y 0 - x 1 * y 1 := by
  simp [indefiniteInfSupWitness_def]

/-- Positive witness: `indefiniteInfSupWitness` satisfies `SatisfiesInfSupWith 1` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem indefiniteInfSupWitness_satisfiesInfSupWith :
    indefiniteInfSupWitness.SatisfiesInfSupWith 1 := by
  refine ⟨zero_lt_one, fun x ↦ ?_⟩
  rw [one_mul]
  let y : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 (x 0) - EuclideanSpace.single 1 (x 1)
  have hy0 : y 0 = x 0 := by simp [y]
  have hy1 : y 1 = -x 1 := by simp [y]
  have hy_norm_sq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    change ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2
    rw [hy0, hy1, norm_neg]
  have hy_norm : ‖y‖ = ‖x‖ := by
    nlinarith [norm_nonneg x, norm_nonneg y, sq_nonneg (‖y‖ - ‖x‖)]
  have hxy : indefiniteInfSupWitness x y = ‖x‖ ^ 2 := by
    rw [indefiniteInfSupWitness_apply, hy0, hy1, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    change x 0 * x 0 - x 1 * -x 1 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  by_cases hx : ‖x‖ = 0
  · rw [hx]
    exact norm_nonneg _
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hbound : ‖x‖ ^ 2 ≤ ‖indefiniteInfSupWitness x‖ * ‖x‖ := by
      calc ‖x‖ ^ 2 = |indefiniteInfSupWitness x y| := by rw [hxy, abs_of_nonneg (sq_nonneg _)]
        _ = ‖indefiniteInfSupWitness x y‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖indefiniteInfSupWitness x‖ * ‖y‖ := (indefiniteInfSupWitness x).le_opNorm y
        _ = ‖indefiniteInfSupWitness x‖ * ‖x‖ := by rw [hy_norm]
    nlinarith

/-- Positive witness: `indefiniteInfSupWitness` is adjoint-nondegenerate on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem indefiniteInfSupWitness_isAdjointNondegenerate :
    indefiniteInfSupWitness.IsAdjointNondegenerate :=
  indefiniteInfSupWitness.isAdjointNondegenerate_of_finrank_eq
    indefiniteInfSupWitness_satisfiesInfSupWith rfl

/-- Strict separation witness: `indefiniteInfSupWitness` is Nečas–Babuška invertible yet NOT
Lax–Milgram coercive (`¬ IsCoercive indefiniteInfSupWitness`). -/
theorem not_isCoercive_indefiniteInfSupWitness :
    ¬ IsCoercive indefiniteInfSupWitness := by
  intro hcoer
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hdiag : indefiniteInfSupWitness e₁ e₁ = -1 := by
    simp [e₁]
  have hnonneg : 0 ≤ indefiniteInfSupWitness e₁ e₁ := hcoer.apply_self_nonneg e₁
  linarith

/-- Degenerate rank-one bilinear form `(x, y) ↦ x 0 * y 0` on `EuclideanSpace ℝ (Fin 2)`. -/
def degenerateInfSupWitness :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))

/-- Definitional unfolding of `ContinuousLinearMap.degenerateInfSupWitness`. -/
lemma degenerateInfSupWitness_def :
    degenerateInfSupWitness =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) := by rfl

/-- Coordinate formula for `ContinuousLinearMap.degenerateInfSupWitness`. -/
@[simp, grind =]
lemma degenerateInfSupWitness_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    degenerateInfSupWitness x y = x 0 * y 0 := by
  simp [degenerateInfSupWitness_def]

/-- Negative witness: `degenerateInfSupWitness` fails `SatisfiesInfSupWith β` for every `β : ℝ`
on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_satisfiesInfSupWith_degenerateInfSupWitness (β : ℝ) :
    ¬ degenerateInfSupWitness.SatisfiesInfSupWith β := by
  rintro ⟨hβ, hle⟩
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁norm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      change ‖e₁ 0‖ ^ 2 + ‖e₁ 1‖ ^ 2 = 1
      simp [e₁]
    nlinarith [norm_nonneg e₁, sq_nonneg (‖e₁‖ - 1)]
  have hBe₁ : degenerateInfSupWitness e₁ = 0 := by
    ext y
    simp [e₁]
  have h0 := hle e₁
  rw [he₁norm, hBe₁, norm_zero, mul_one] at h0
  linarith

/-- Negative witness for adjoint nondegeneracy on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isAdjointNondegenerate_degenerateInfSupWitness :
    ¬ degenerateInfSupWitness.IsAdjointNondegenerate := by
  intro hnd
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁zero : e₁ = 0 := hnd e₁ fun u ↦ by simp [e₁]
  have h1 : (1 : ℝ) = 0 := by
    simpa [e₁] using congr($he₁zero 1)
  exact one_ne_zero h1

end Witnesses

end ContinuousLinearMap

end
