module

public import PaperLib.Analysis.BanachLocalTheory.ProjectionConstant
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.Meta.Megatheorem
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.KadecSnobar

/-!
# Pisier's Separable Banach Space with Square-Root Projection Lower Bounds

This module defines the predicate `PaperLib.NormedSpace.HasSqrtProjectionLowerBound`, develops its
structural API (`_def`, `_iff`, `ContinuousLinearEquiv` invariance, and domination of
`Submodule.relativeProjectionConstant`), establishes base cases, constant bounds, Hilbert-space
counterexamples, and Kadec–Snobar super-`√n` impossibility theorems under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), and formalizes Pisier's theorem
(`PaperLib.NormedSpace.pisier_exists_separable_banach_sqrt_projection_lower_bound`) as a canonical
published literature `megatheorem` together with its `@[megatheorem_corollary]` consequences.

1. **Predicate and API (under standard Lean axioms)**:
   `PaperLib.NormedSpace.HasSqrtProjectionLowerBound` asserts the existence of `δ > 0` such that
   every continuous idempotent projection `P : X →L[𝕜] X` of finite-dimensional range satisfies
   `δ * √(finrank 𝕜 (range P)) ≤ ‖P‖`. It is invariant under `ContinuousLinearEquiv` and bounds
   `Submodule.relativeProjectionConstant` from below.
2. **Base cases and sharpness obstructions (under standard Lean axioms)**:
   - Every finite-dimensional normed space (in particular `EuclideanSpace ℝ (Fin 2)`) satisfies
     `HasSqrtProjectionLowerBound 𝕜 X` unconditionally under standard Lean axioms.
   - For any `[RCLike 𝕜]` and `[Nontrivial X]`, any witnessing constant satisfies `δ ≤ 1`.
   - No infinite-dimensional `[RCLike 𝕜]` inner product space (in particular
     `lp (fun _ : ℕ ↦ ℝ) 2`) satisfies `HasSqrtProjectionLowerBound 𝕜 H`.
   - By the Kadec–Snobar theorem, every infinite-dimensional normed space over `ℝ` or `ℂ` admits
     rank-`n` projections of norm at most `√n`, ruling out any super-`√n` growth lower bound.
3. **Canonical Pisier megatheorem and `@[megatheorem_corollary]` consequences**:
   `PaperLib.NormedSpace.pisier_exists_separable_banach_sqrt_projection_lower_bound` (Pisier 1983,
   *Acta Math.* **151**, 181–208; Pisier 1986, CBMS Reg. Conf. Ser. Math. **60**, Ch. 10), stated
   universe-polymorphically in `Type u`, together with its bundled predicate, relative projection
   constant, and explicit `ULift` transfer forms.

## Main definitions

* `PaperLib.NormedSpace.HasSqrtProjectionLowerBound`: square-root lower bound property on the
  operator norms of finite-rank continuous idempotent projections on a seminormed space.

## Main results

* `PaperLib.NormedSpace.hasSqrtProjectionLowerBound_def`,
  `PaperLib.NormedSpace.hasSqrtProjectionLowerBound_iff`,
  `PaperLib.NormedSpace.HasSqrtProjectionLowerBound.of_continuousLinearEquiv`,
  `PaperLib.NormedSpace.HasSqrtProjectionLowerBound.continuousLinearEquiv_iff`,
  `PaperLib.NormedSpace.le_relativeProjectionConstant_of_sqrt_bound`,
  `PaperLib.NormedSpace.HasSqrtProjectionLowerBound.le_relativeProjectionConstant`: defining
  characterizations, isomorphism invariance, and relative-projection-constant domination.
* `PaperLib.NormedSpace.hasSqrtProjectionLowerBound_of_finiteDimensional`,
  `PaperLib.NormedSpace.hasSqrtProjectionLowerBound_euclideanSpace_fin_two`,
  `PaperLib.NormedSpace.HasSqrtProjectionLowerBound.le_one_of_nontrivial`: finite-dimensional base
  cases and the universal unit upper bound `δ ≤ 1`.
* `PaperLib.NormedSpace.not_hasSqrtProjectionLowerBound_of_innerProductSpace`,
  `PaperLib.NormedSpace.not_hasSqrtProjectionLowerBound_lp_two`,
  `PaperLib.NormedSpace.exists_finiteRank_idempotent_norm_le_sqrt_finrank`,
  `PaperLib.NormedSpace.not_forall_finiteRank_idempotent_growth_gt_sqrt`,
  `PaperLib.NormedSpace.not_exists_pos_mul_finiteRank_idempotent_growth_gt_sqrt`: Hilbert-space
  counterexamples and Kadec–Snobar super-`√n` impossibility.
* `PaperLib.NormedSpace.pisier_exists_separable_banach_sqrt_projection_lower_bound`: Pisier's
  theorem on the existence of an infinite-dimensional separable real Banach space (in any universe
  `Type u`) with square-root projection lower bounds (`megatheorem`).
* `PaperLib.NormedSpace.exists_separable_banach_hasSqrtProjectionLowerBound`,
  `PaperLib.NormedSpace.exists_separable_banach_relativeProjectionConstant_ge`,
  `PaperLib.NormedSpace.exists_separable_banach_sqrt_projection_lower_bound_ulift`:
  `@[megatheorem_corollary]` consequences.

## References

* G. Pisier (1983), "Counterexamples to a conjecture of Grothendieck", *Acta Math.* **151**,
  181–208 (DOI: `10.1007/BF02393206`).
* G. Pisier (1986), *Factorization of Linear Operators and Geometry of Banach Spaces*, CBMS
  Regional Conference Series in Mathematics **60**, American Mathematical Society, Providence, RI,
  Ch. 10 (DOI: `10.1090/cbms/060`, ISBN `978-0-8218-0710-1`).
* M. I. Kadec and M. G. Snobar (1971), "Some functionals over a compact Minkowski space", *Math.
  Notes* **10**, 694–696; transl. from *Mat. Zametki* **10** (1971), 453–457
  (DOI: `10.1007/BF01106467`).
* B. Grünbaum (1960), "Projection constants", *Trans. Amer. Math. Soc.* **95**, no. 3, 451–465
  (DOI: `10.2307/1993567`).
* G. Pisier (1989), *The Volume of Convex Bodies and Banach Space Geometry*, Cambridge Tracts in
  Mathematics **94**, Cambridge University Press (DOI: `10.1017/CBO9780511662454`).
* P. Wojtaszczyk (1991), *Banach Spaces for Analysts*, Cambridge Studies in Advanced Mathematics
  **25**, Cambridge University Press (DOI: `10.1017/CBO9780511608735`).
* J. Diestel, H. Jarchow, and A. Tonge (1995), *Absolutely Summing Operators*, Cambridge Studies
  in Advanced Mathematics **43**, Cambridge University Press (DOI: `10.1017/CBO9780511526138`).
* V. Kadets, M. Manskova, *Norms of partial sums operators for a basis with respect to a
  filter*, arXiv:2509.20002 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Module
open scoped ENNReal

namespace PaperLib.NormedSpace

/-! ### Section 1: Standard Lean axioms predicate and structural API -/

section PredicateAPI

/-- A normed `𝕜`-vector space `X` satisfies a **square-root projection lower bound** if there
exists `δ > 0` such that every continuous idempotent linear projection `P : X →L[𝕜] X` with
finite-dimensional range satisfies `δ * √(Module.finrank 𝕜 (LinearMap.range ↑P)) ≤ ‖P‖`. -/
def HasSqrtProjectionLowerBound (𝕜 X : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ P : X →L[𝕜] X, IsIdempotentElem P →
      FiniteDimensional 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) →
      δ * Real.sqrt (Module.finrank 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X))) ≤ ‖P‖

/-- Defining equivalence for `PaperLib.NormedSpace.HasSqrtProjectionLowerBound`. -/
theorem hasSqrtProjectionLowerBound_def (𝕜 X : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    HasSqrtProjectionLowerBound 𝕜 X ↔
      ∃ δ : ℝ, 0 < δ ∧
        ∀ P : X →L[𝕜] X, IsIdempotentElem P →
          FiniteDimensional 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) →
          δ * Real.sqrt (Module.finrank 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X))) ≤ ‖P‖ :=
  Iff.rfl

/-- Characterization of `PaperLib.NormedSpace.HasSqrtProjectionLowerBound`. -/
@[grind =]
theorem hasSqrtProjectionLowerBound_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    HasSqrtProjectionLowerBound 𝕜 X ↔
      ∃ δ : ℝ, 0 < δ ∧
        ∀ P : X →L[𝕜] X, IsIdempotentElem P →
          FiniteDimensional 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) →
          δ * Real.sqrt (Module.finrank 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X))) ≤ ‖P‖ :=
  Iff.rfl

private lemma exists_norm_ne_zero_of_hasSqrtProjectionLowerBound {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X]
    (hX : HasSqrtProjectionLowerBound 𝕜 X) : ∃ x : X, ‖x‖ ≠ 0 := by
  by_contra! hzero
  obtain ⟨δ, hδ_pos, hδ⟩ := hasSqrtProjectionLowerBound_iff.1 hX
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  let M : Submodule 𝕜 X := Submodule.span 𝕜 {x₀}
  obtain ⟨K, hMK⟩ := M.exists_isCompl
  let P_lin : X →ₗ[𝕜] X := M.projection K hMK
  let P : X →L[𝕜] X :=
    P_lin.mkContinuous 0 fun x ↦ by rw [hzero (P_lin x), zero_mul]
  have hP_idem : IsIdempotentElem P := by
    ext x
    change P_lin (P_lin x) = P_lin x
    exact M.projection_apply_of_mem_left hMK (M.projection_apply_mem hMK x)
  have hP_range : LinearMap.range (P : X →ₗ[𝕜] X) = M := M.range_projection hMK
  have hP_fin : FiniteDimensional 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) := by
    rw [hP_range]
    exact FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton x₀)
  have hP_dim : Module.finrank 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) = 1 := by
    rw [hP_range, finrank_span_singleton hx₀]
  have hP_norm : ‖P‖ ≤ 0 := P_lin.mkContinuous_norm_le le_rfl _
  have hbound := hδ P hP_idem hP_fin
  rw [hP_dim, Nat.cast_one, Real.sqrt_one, mul_one] at hbound
  linarith

/-- Congruence of `HasSqrtProjectionLowerBound` under a continuous linear equivalence
`e : X ≃L[𝕜] Y`. -/
theorem HasSqrtProjectionLowerBound.of_continuousLinearEquiv {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hX : HasSqrtProjectionLowerBound 𝕜 X) (e : X ≃L[𝕜] Y) :
    HasSqrtProjectionLowerBound 𝕜 Y := by
  rw [hasSqrtProjectionLowerBound_iff]
  rcases subsingleton_or_nontrivial Y with hY | hY
  · refine ⟨1, zero_lt_one, fun Q _ _ ↦ ?_⟩
    have hbot : LinearMap.range (Q : Y →ₗ[𝕜] Y) = ⊥ :=
      Submodule.eq_bot_of_subsingleton
    rw [hbot, finrank_bot]
    simp
  · have : Nontrivial X := e.symm.injective.nontrivial
    obtain ⟨x₀, hx₀⟩ := exists_norm_ne_zero_of_hasSqrtProjectionLowerBound hX
    have hx₀_pos : 0 < ‖x₀‖ := (norm_nonneg x₀).lt_of_ne' hx₀
    have hmul_pos : 0 < ‖(e.symm : Y →L[𝕜] X)‖ * ‖(e : X →L[𝕜] Y)‖ := by
      have hle : ‖x₀‖ ≤ (‖(e.symm : Y →L[𝕜] X)‖ * ‖(e : X →L[𝕜] Y)‖) * ‖x₀‖ := by
        calc ‖x₀‖ = ‖e.symm (e x₀)‖ := by rw [e.symm_apply_apply]
          _ ≤ ‖(e.symm : Y →L[𝕜] X)‖ * ‖e x₀‖ := (e.symm : Y →L[𝕜] X).le_opNorm _
          _ ≤ ‖(e.symm : Y →L[𝕜] X)‖ * (‖(e : X →L[𝕜] Y)‖ * ‖x₀‖) := by
              gcongr; exact (e : X →L[𝕜] Y).le_opNorm _
          _ = (‖(e.symm : Y →L[𝕜] X)‖ * ‖(e : X →L[𝕜] Y)‖) * ‖x₀‖ := by ring
      by_contra! hnonpos
      linarith [mul_nonpos_of_nonpos_of_nonneg hnonpos hx₀_pos.le]
    obtain ⟨δ, hδ_pos, hδ⟩ := hasSqrtProjectionLowerBound_iff.1 hX
    refine ⟨δ / (‖(e.symm : Y →L[𝕜] X)‖ * ‖(e : X →L[𝕜] Y)‖),
      div_pos hδ_pos hmul_pos, fun Q hQ_idem hQ_fin ↦ ?_⟩
    let P : X →L[𝕜] X := e.symm.toContinuousLinearMap.comp (Q.comp e.toContinuousLinearMap)
    have hP_idem : IsIdempotentElem P := by
      ext x
      change e.symm (Q (e (e.symm (Q (e x))))) = e.symm (Q (e x))
      rw [e.apply_symm_apply]
      have hQQ : Q (Q (e x)) = Q (e x) := DFunLike.congr_fun hQ_idem (e x)
      rw [hQQ]
    have hP_range : LinearMap.range (P : X →ₗ[𝕜] X) =
        (LinearMap.range (Q : Y →ₗ[𝕜] Y)).comap (e : X →ₗ[𝕜] Y) := by
      ext x
      simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_comap, P,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      constructor
      · rintro ⟨x', rfl⟩
        exact ⟨e x', (e.apply_symm_apply _).symm⟩
      · rintro ⟨y, hy⟩
        refine ⟨e.symm y, ?_⟩
        change e.symm (Q (e (e.symm y))) = x
        rw [e.apply_symm_apply, hy]
        change e.symm (e x) = x
        rw [e.symm_apply_apply]
    let eRange : LinearMap.range (P : X →ₗ[𝕜] X) ≃ₗ[𝕜] LinearMap.range (Q : Y →ₗ[𝕜] Y) :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, by rw [hP_range] at hx; exact hx⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, by rw [hP_range]; simpa using hy⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y)
        map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Subtype.ext (map_add e _ _)
        map_smul' := fun _ ⟨_, _⟩ ↦ Subtype.ext (map_smul e _ _) }
    have hP_fin : FiniteDimensional 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) :=
      have : FiniteDimensional 𝕜 (LinearMap.range (Q : Y →ₗ[𝕜] Y)) := hQ_fin
      eRange.symm.finiteDimensional
    have hP_dim : Module.finrank 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) =
        Module.finrank 𝕜 (LinearMap.range (Q : Y →ₗ[𝕜] Y)) :=
      eRange.finrank_eq
    have hP_norm : ‖P‖ ≤ ‖(e.symm : Y →L[𝕜] X)‖ * ‖(e : X →L[𝕜] Y)‖ * ‖Q‖ := by
      calc ‖P‖ ≤ ‖(e.symm : Y →L[𝕜] X)‖ * ‖Q.comp e.toContinuousLinearMap‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖(e.symm : Y →L[𝕜] X)‖ * (‖Q‖ * ‖(e : X →L[𝕜] Y)‖) := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖(e.symm : Y →L[𝕜] X)‖ * ‖(e : X →L[𝕜] Y)‖ * ‖Q‖ := by ring
    have hbound := (hδ P hP_idem hP_fin).trans hP_norm
    rw [hP_dim] at hbound
    rw [div_mul_eq_mul_div, div_le_iff₀ hmul_pos]
    linarith

/-- `HasSqrtProjectionLowerBound` is invariant under continuous linear equivalences. -/
theorem HasSqrtProjectionLowerBound.continuousLinearEquiv_iff {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (e : X ≃L[𝕜] Y) :
    HasSqrtProjectionLowerBound 𝕜 X ↔ HasSqrtProjectionLowerBound 𝕜 Y :=
  ⟨fun h ↦ h.of_continuousLinearEquiv e, fun h ↦ h.of_continuousLinearEquiv e.symm⟩

/-- Pointwise relative-projection-constant lower bound for any subspace from a square-root
projection lower bound constant `δ`. -/
theorem le_relativeProjectionConstant_of_sqrt_bound {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {δ : ℝ}
    (hδ : ∀ P : X →L[𝕜] X, IsIdempotentElem P →
      FiniteDimensional 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) →
      δ * Real.sqrt (Module.finrank 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X))) ≤ ‖P‖)
    (M : Submodule 𝕜 X) (hM : FiniteDimensional 𝕜 M) :
    ENNReal.ofReal (δ * Real.sqrt (Module.finrank 𝕜 M)) ≤ M.relativeProjectionConstant := by
  rw [Submodule.le_relativeProjectionConstant_iff]
  intro R hR
  let P : X →L[𝕜] X := M.subtypeL.comp R
  have hP_idem : IsIdempotentElem P := by
    ext x
    change ((R ((R x : M) : X) : M) : X) = (R x : X)
    rw [hR (R x)]
  have hP_range : LinearMap.range (P : X →ₗ[𝕜] X) = M := by
    ext z
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, P,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (R x).property, fun hz ↦ ⟨z, congrArg Subtype.val (hR ⟨z, hz⟩)⟩⟩
  have hP_fin : FiniteDimensional 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) := by
    rw [hP_range]; exact hM
  have hP_le : ‖P‖ ≤ ‖R‖ := by
    calc ‖P‖ ≤ ‖M.subtypeL‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖R‖ := by
          gcongr
          exact M.subtypeₗᵢ.norm_toContinuousLinearMap_le
      _ = ‖R‖ := one_mul _
  have hbound := (hδ P hP_idem hP_fin).trans hP_le
  rw [hP_range] at hbound
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hbound

/-- A space with `HasSqrtProjectionLowerBound 𝕜 X` admits a positive `δ` bounding
`M.relativeProjectionConstant` from below by `ENNReal.ofReal (δ * √(Module.finrank 𝕜 M))` on
every finite-dimensional subspace `M`. -/
theorem HasSqrtProjectionLowerBound.le_relativeProjectionConstant {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (h : HasSqrtProjectionLowerBound 𝕜 X) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ M : Submodule 𝕜 X, FiniteDimensional 𝕜 M →
        ENNReal.ofReal (δ * Real.sqrt (Module.finrank 𝕜 M)) ≤ M.relativeProjectionConstant := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hasSqrtProjectionLowerBound_iff.1 h
  exact ⟨δ, hδ_pos, fun M hM ↦ le_relativeProjectionConstant_of_sqrt_bound hδ M hM⟩

end PredicateAPI

/-! ### Section 2: Standard Lean axioms finite-dimensional base cases and unit constant bound -/

section BaseCases

/-- **Finite-dimensional base case (under standard Lean axioms).** Every finite-dimensional normed
space `X` over a nontrivially normed field `𝕜` satisfies `HasSqrtProjectionLowerBound 𝕜 X`, since
every nonzero idempotent projection satisfies `1 ≤ ‖P‖` and
`Module.finrank 𝕜 (LinearMap.range ↑P) ≤ Module.finrank 𝕜 X`. -/
theorem hasSqrtProjectionLowerBound_of_finiteDimensional {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [FiniteDimensional 𝕜 X] :
    HasSqrtProjectionLowerBound 𝕜 X := by
  rw [hasSqrtProjectionLowerBound_iff]
  let n : ℕ := Module.finrank 𝕜 X
  refine ⟨(Real.sqrt (n + 1))⁻¹, inv_pos.2 (Real.sqrt_pos.2 (by positivity)),
    fun P hP_idem _ ↦ ?_⟩
  by_cases hP0 : P = 0
  · have hbot : LinearMap.range (P : X →ₗ[𝕜] X) = ⊥ := by
      rw [hP0]; simp
    rw [hbot, finrank_bot]
    simp
  · have hP_one : 1 ≤ ‖P‖ := by
      obtain ⟨x, hx⟩ : ∃ x : X, P x ≠ 0 := by
        by_contra! hzero
        exact hP0 (ContinuousLinearMap.ext hzero)
      have hPx_pos : 0 < ‖P x‖ := norm_pos_iff.2 hx
      have hPPx : P (P x) = P x := DFunLike.congr_fun hP_idem x
      have hle : ‖P x‖ ≤ ‖P‖ * ‖P x‖ := by
        calc ‖P x‖ = ‖P (P x)‖ := by rw [hPPx]
          _ ≤ ‖P‖ * ‖P x‖ := P.le_opNorm _
      exact (le_mul_iff_one_le_left hPx_pos).1 hle
    have hdim_le : Module.finrank 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) ≤ n :=
      Submodule.finrank_le _
    have hsqrt_le : Real.sqrt (Module.finrank 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X))) ≤
        Real.sqrt (n + 1) := by
      refine Real.sqrt_le_sqrt ?_
      exact_mod_cast (hdim_le.trans (Nat.le_succ n))
    have hsqrt_pos : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.2 (by positivity)
    calc (Real.sqrt (n + 1))⁻¹ *
          Real.sqrt (Module.finrank 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)))
        ≤ (Real.sqrt (n + 1))⁻¹ * Real.sqrt (n + 1) := by gcongr
      _ = 1 := inv_mul_cancel₀ hsqrt_pos.ne'
      _ ≤ ‖P‖ := hP_one

/-- Concrete `[Nontrivial]` base-case witness on `EuclideanSpace ℝ (Fin 2)` (under standard Lean
axioms). -/
theorem hasSqrtProjectionLowerBound_euclideanSpace_fin_two :
    HasSqrtProjectionLowerBound ℝ (EuclideanSpace ℝ (Fin 2)) :=
  hasSqrtProjectionLowerBound_of_finiteDimensional

/-- **Constant bound (under standard Lean axioms).** Over `𝕜 ∈ {ℝ, ℂ}`, on any nontrivial normed
space `X`, every witnessing constant `δ` for a square-root projection lower bound satisfies
`δ ≤ 1` (witnessed by a rank-one projection of operator norm `1`). -/
theorem HasSqrtProjectionLowerBound.le_one_of_nontrivial {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X] {δ : ℝ}
    (hδ : ∀ P : X →L[𝕜] X, IsIdempotentElem P →
      FiniteDimensional 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) →
      δ * Real.sqrt (Module.finrank 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X))) ≤ ‖P‖) :
    δ ≤ 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  let x₀ : X := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hx_pos), inv_mul_cancel₀ hx_pos.ne']
  have hx₀_ne : x₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hx₀_norm]; exact one_ne_zero)
  obtain ⟨φ, hφ_norm, hφ_apply⟩ := exists_dual_vector 𝕜 x₀ (by rw [hx₀_norm]; exact one_ne_zero)
  rw [hx₀_norm, RCLike.ofReal_one] at hφ_apply
  let P : X →L[𝕜] X := φ.smulRight x₀
  have hP_idem : IsIdempotentElem P := by
    ext v
    change φ (φ v • x₀) • x₀ = φ v • x₀
    rw [map_smul, smul_eq_mul, hφ_apply, mul_one]
  have hP_range : LinearMap.range (P : X →ₗ[𝕜] X) = Submodule.span 𝕜 {x₀} := by
    ext z
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, P,
      ContinuousLinearMap.smulRight_apply, Submodule.mem_span_singleton]
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨φ v, hv⟩, fun ⟨c, hc⟩ ↦ ⟨c • x₀, ?_⟩⟩
    rw [map_smul, smul_eq_mul, hφ_apply, mul_one, hc]
  have hP_fin : FiniteDimensional 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) := by
    rw [hP_range]
    exact FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton x₀)
  have hP_dim : Module.finrank 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) = 1 := by
    rw [hP_range, finrank_span_singleton hx₀_ne]
  have hP_norm : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    change ‖φ v • x₀‖ ≤ 1 * ‖v‖
    rw [norm_smul, hx₀_norm, mul_one, one_mul]
    calc ‖φ v‖ ≤ ‖φ‖ * ‖v‖ := φ.le_opNorm v
      _ = ‖v‖ := by rw [hφ_norm, one_mul]
  have hbound := (hδ P hP_idem hP_fin).trans hP_norm
  rw [hP_dim, Nat.cast_one, Real.sqrt_one, mul_one] at hbound
  exact hbound

end BaseCases

/-! ### Section 3: Hilbert counterexamples and Kadec–Snobar super-`√n` impossibility -/

section SharpnessAndKadecSnobar

private lemma exists_submodule_finrank_eq_of_not_finiteDimensional {𝕜 X : Type*} [DivisionRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] (hX : ¬ FiniteDimensional 𝕜 X) (n : ℕ) :
    ∃ M : Submodule 𝕜 X, FiniteDimensional 𝕜 M ∧ Module.finrank 𝕜 M = n := by
  have hrank : (n : Cardinal) ≤ Module.rank 𝕜 X := by
    refine Cardinal.natCast_lt_aleph0.le.trans ?_
    by_contra! hlt
    exact hX (Module.rank_lt_aleph0_iff.1 hlt)
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank hrank
  refine ⟨Submodule.span 𝕜 (Set.range f),
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range f), ?_⟩
  rw [finrank_span_eq_card hf, Fintype.card_fin]

/-- **Hilbert-space counterexample (under standard Lean axioms).** No infinite-dimensional inner
product space `H` over `ℝ` or `ℂ` satisfies `HasSqrtProjectionLowerBound 𝕜 H`, since every
finite-dimensional subspace `M ≤ H` admits an orthogonal projection of operator norm at most `1`.
-/
theorem not_hasSqrtProjectionLowerBound_of_innerProductSpace {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (hH : ¬ FiniteDimensional 𝕜 H) :
    ¬ HasSqrtProjectionLowerBound 𝕜 H := by
  intro hHas
  obtain ⟨δ, hδ_pos, hδ⟩ := hasSqrtProjectionLowerBound_iff.1 hHas
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ ^ 2)
  obtain ⟨M, hM_fin, hM_dim⟩ := exists_submodule_finrank_eq_of_not_finiteDimensional hH n
  have hM_fin_inst : FiniteDimensional 𝕜 M := hM_fin
  have hM_comp : CompleteSpace M := FiniteDimensional.completeSpace 𝕜 M
  let P : H →L[𝕜] H := M.starProjection
  have hP_idem : IsIdempotentElem P := M.isIdempotentElem_starProjection
  have hP_range : LinearMap.range (P : H →ₗ[𝕜] H) = M := M.range_starProjection
  have hP_fin : FiniteDimensional 𝕜 (LinearMap.range (P : H →ₗ[𝕜] H)) := by
    rw [hP_range]; exact hM_fin
  have hP_norm : ‖P‖ ≤ 1 := M.starProjection_norm_le
  have hbound := (hδ P hP_idem hP_fin).trans hP_norm
  rw [hP_range, hM_dim] at hbound
  have hsq : 1 < (δ * Real.sqrt n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have h1 : 1 / δ ^ 2 * δ ^ 2 < (n : ℝ) * δ ^ 2 :=
      mul_lt_mul_of_pos_right hn (sq_pos_of_pos hδ_pos)
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hδ_pos).ne', mul_comm] at h1
    exact h1
  have hlt : 1 < δ * Real.sqrt n := by
    nlinarith [mul_nonneg hδ_pos.le (Real.sqrt_nonneg n)]
  linarith

/-- Concrete `[Nontrivial]` infinite-dimensional counterexample: `lp (fun _ : ℕ ↦ ℝ) 2` fails
`HasSqrtProjectionLowerBound ℝ`. -/
theorem not_hasSqrtProjectionLowerBound_lp_two :
    ¬ HasSqrtProjectionLowerBound ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  refine not_hasSqrtProjectionLowerBound_of_innerProductSpace ?_
  intro hfin
  have hli : LinearIndependent ℝ (fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hi_eval := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f i) hg
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      FunLike.coe_zero, Pi.zero_apply] at hi_eval
    have hsum : ∑ j ∈ s, g j * (lp.single (E := fun _ : ℕ ↦ ℝ) 2 j (1 : ℝ) i) = g i := by
      have hterm : ∀ j ∈ s, g j * (lp.single (E := fun _ : ℕ ↦ ℝ) 2 j (1 : ℝ) i) =
          if i = j then g j else 0 := fun j _ ↦ by
        rcases eq_or_ne i j with rfl | hij
        · simp
        · simp [lp.single_apply, hij]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq s i g,
        ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    exact hsum.symm.trans hi_eval
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

/-- **Kadec–Snobar rank-`n` projection bound (under standard Lean axioms).** Over `𝕜 ∈ {ℝ, ℂ}`,
every infinite-dimensional normed space `X` admits, for every `n : ℕ`, a continuous idempotent
linear projection `P : X →L[𝕜] X` onto an `n`-dimensional subspace with `‖P‖ ≤ √n`. -/
theorem exists_finiteRank_idempotent_norm_le_sqrt_finrank {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hX : ¬ FiniteDimensional 𝕜 X) (n : ℕ) :
    ∃ P : X →L[𝕜] X, IsIdempotentElem P ∧
      FiniteDimensional 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) ∧
      Module.finrank 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) = n ∧
      ‖P‖ ≤ Real.sqrt n := by
  obtain ⟨M, hM_fin, hM_dim⟩ := exists_submodule_finrank_eq_of_not_finiteDimensional hX n
  have hM_fin_inst : FiniteDimensional 𝕜 M := hM_fin
  obtain ⟨Q, hQ, hQ_norm⟩ := M.exists_projection_norm_le_sqrt_finrank
  let P : X →L[𝕜] X := M.subtypeL.comp Q
  have hP_idem : IsIdempotentElem P := by
    ext x
    change ((Q ((Q x : M) : X) : M) : X) = (Q x : X)
    rw [hQ (Q x)]
  have hP_range : LinearMap.range (P : X →ₗ[𝕜] X) = M := by
    ext z
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, P,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (Q x).property, fun hz ↦ ⟨z, congrArg Subtype.val (hQ ⟨z, hz⟩)⟩⟩
  have hP_fin : FiniteDimensional 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) := by
    rw [hP_range]; exact hM_fin
  have hP_dim : Module.finrank 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) = n := by
    rw [hP_range, hM_dim]
  have hP_norm : ‖P‖ ≤ Real.sqrt n := by
    calc ‖P‖ ≤ ‖M.subtypeL‖ * ‖Q‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖Q‖ := by
          gcongr
          exact M.subtypeₗᵢ.norm_toContinuousLinearMap_le
      _ = ‖Q‖ := one_mul _
      _ ≤ Real.sqrt (Module.finrank 𝕜 M) := hQ_norm
      _ = Real.sqrt n := by rw [hM_dim]
  exact ⟨P, hP_idem, hP_fin, hP_dim, hP_norm⟩

/-- **Kadec–Snobar super-`√n` impossibility (direct growth bound, under standard Lean axioms).**
For any function `g : ℕ → ℝ` satisfying `Real.sqrt n < g n` at some `n : ℕ`, no
infinite-dimensional normed space over `ℝ` or `ℂ` satisfies `g (finrank 𝕜 (range ↑P)) ≤ ‖P‖` for
all finite-rank projections `P`. -/
theorem not_forall_finiteRank_idempotent_growth_gt_sqrt {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hX : ¬ FiniteDimensional 𝕜 X) {g : ℕ → ℝ}
    (hg : ∃ n : ℕ, Real.sqrt n < g n) :
    ¬ ∀ P : X →L[𝕜] X, IsIdempotentElem P →
      FiniteDimensional 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) →
      g (Module.finrank 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X))) ≤ ‖P‖ := by
  intro hAll
  obtain ⟨n, hn⟩ := hg
  obtain ⟨P, hP_idem, hP_fin, hP_dim, hP_norm⟩ :=
    exists_finiteRank_idempotent_norm_le_sqrt_finrank hX n
  have hlow := hAll P hP_idem hP_fin
  rw [hP_dim] at hlow
  linarith

/-- **Kadec–Snobar super-`√n` impossibility (constant-invariant Pisier analogue, under standard
Lean axioms).** For any function `g : ℕ → ℝ` dominating every positive scalar multiple of `√n`
somewhere (`∀ C > 0, ∃ n, C * √n < g n`), no infinite-dimensional normed space over `ℝ` or `ℂ`
satisfies `∃ δ > 0, ∀ P, ... → δ * g (finrank 𝕜 (range ↑P)) ≤ ‖P‖`. -/
theorem not_exists_pos_mul_finiteRank_idempotent_growth_gt_sqrt {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hX : ¬ FiniteDimensional 𝕜 X) {g : ℕ → ℝ}
    (hg : ∀ C : ℝ, 0 < C → ∃ n : ℕ, C * Real.sqrt n < g n) :
    ¬ ∃ δ : ℝ, 0 < δ ∧
      ∀ P : X →L[𝕜] X, IsIdempotentElem P →
        FiniteDimensional 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) →
        δ * g (Module.finrank 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X))) ≤ ‖P‖ := by
  rintro ⟨δ, hδ_pos, hδ⟩
  obtain ⟨n, hn⟩ := hg δ⁻¹ (inv_pos.2 hδ_pos)
  have hlt : Real.sqrt n < δ * g n := by
    have h1 := mul_lt_mul_of_pos_left hn hδ_pos
    rwa [← mul_assoc, mul_inv_cancel₀ hδ_pos.ne', one_mul] at h1
  exact not_forall_finiteRank_idempotent_growth_gt_sqrt (g := fun m ↦ δ * g m) hX
    ⟨n, hlt⟩ hδ

end SharpnessAndKadecSnobar

/-! ### Section 4: Canonical Pisier megatheorem and corollaries -/

section PisierMegatheorem

/-- **Pisier's square-root projection lower bound theorem (1983, 1986).** In every universe `u`,
there exist an infinite-dimensional separable real Banach space `X : Type u` and a constant `δ > 0`
such that every continuous idempotent linear projection `P : X →L[ℝ] X` of finite-dimensional range
satisfies `δ * √(Module.finrank ℝ (LinearMap.range ↑P)) ≤ ‖P‖`.

Literature references:
- G. Pisier (1983), "Counterexamples to a conjecture of Grothendieck", *Acta Math.* **151**,
  181–208 (DOI: `10.1007/BF02393206`) — construction of a separable infinite-dimensional Banach
  space `X` of cotype `2` whose dual `X*` also has cotype `2` and on which `X ⊗̂_π X ≅ X ⊗̂_ε X`,
  yielding the uniform `√n` lower bound on finite-rank projections;
- G. Pisier (1986), *Factorization of Linear Operators and Geometry of Banach Spaces*, CBMS
  Regional Conference Series in Mathematics **60**, American Mathematical Society, Providence, RI,
  Ch. 10 (DOI: `10.1090/cbms/060`, ISBN `978-0-8218-0710-1`) — self-contained monograph exposition
  of the construction and its finite-rank projection lower bound via cotype-`2` Hilbertian
  factorization (Ch. 4) and the GT property. -/
megatheorem pisier_exists_separable_banach_sqrt_projection_lower_bound.{u} :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      CompleteSpace X ∧ TopologicalSpace.SeparableSpace X ∧ ¬ FiniteDimensional ℝ X ∧
        ∃ δ : ℝ, 0 < δ ∧
          ∀ P : X →L[ℝ] X, IsIdempotentElem P →
            FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X)) →
            δ * Real.sqrt (Module.finrank ℝ (LinearMap.range (P : X →ₗ[ℝ] X))) ≤ ‖P‖

/-- Bundled predicate form of Pisier's theorem: in every universe `u`, there exists an
infinite-dimensional separable real Banach space `X : Type u` satisfying
`PaperLib.NormedSpace.HasSqrtProjectionLowerBound ℝ X`. -/
@[megatheorem_corollary]
theorem exists_separable_banach_hasSqrtProjectionLowerBound.{u} :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      CompleteSpace X ∧ TopologicalSpace.SeparableSpace X ∧ ¬ FiniteDimensional ℝ X ∧
        HasSqrtProjectionLowerBound ℝ X := by
  obtain ⟨X, _, _, hComp, hSep, hInf, hHas⟩ :=
    pisier_exists_separable_banach_sqrt_projection_lower_bound.{u}
  exact ⟨X, inferInstance, inferInstance, hComp, hSep, hInf,
    hasSqrtProjectionLowerBound_iff.2 hHas⟩

/-- Relative-projection-constant form of Pisier's theorem: in every universe `u`, there exist an
infinite-dimensional separable real Banach space `X : Type u` and `δ > 0` such that every
finite-dimensional subspace `M ≤ X` satisfies
`ENNReal.ofReal (δ * √(Module.finrank ℝ M)) ≤ M.relativeProjectionConstant`. -/
@[megatheorem_corollary]
theorem exists_separable_banach_relativeProjectionConstant_ge.{u} :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      CompleteSpace X ∧ TopologicalSpace.SeparableSpace X ∧ ¬ FiniteDimensional ℝ X ∧
        ∃ δ : ℝ, 0 < δ ∧
          ∀ M : Submodule ℝ X, FiniteDimensional ℝ M →
            ENNReal.ofReal (δ * Real.sqrt (Module.finrank ℝ M)) ≤
              M.relativeProjectionConstant := by
  obtain ⟨X, _, _, hComp, hSep, hInf, hHas⟩ :=
    exists_separable_banach_hasSqrtProjectionLowerBound.{u}
  exact ⟨X, inferInstance, inferInstance, hComp, hSep, hInf, hHas.le_relativeProjectionConstant⟩

/-- Explicit `ULift.{u, 0}` transfer form of Pisier's theorem lifting a ground-universe witness to
`X : Type u` via `LinearIsometryEquiv.ulift`. -/
@[megatheorem_corollary]
theorem exists_separable_banach_sqrt_projection_lower_bound_ulift.{u} :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      CompleteSpace X ∧ TopologicalSpace.SeparableSpace X ∧ ¬ FiniteDimensional ℝ X ∧
        ∃ δ : ℝ, 0 < δ ∧
          ∀ P : X →L[ℝ] X, IsIdempotentElem P →
            FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X)) →
            δ * Real.sqrt (Module.finrank ℝ (LinearMap.range (P : X →ₗ[ℝ] X))) ≤ ‖P‖ := by
  obtain ⟨X, _, _, hComp, hSep, hInf, hHas⟩ :=
    exists_separable_banach_hasSqrtProjectionLowerBound.{0}
  let e : ULift.{u, 0} X ≃ₗᵢ[ℝ] X := LinearIsometryEquiv.ulift ℝ X
  have hCompU : CompleteSpace (ULift.{u, 0} X) :=
    (completeSpace_congr (e := e.toEquiv) e.isometry.isUniformEmbedding).2 hComp
  have hSepU : TopologicalSpace.SeparableSpace (ULift.{u, 0} X) :=
    e.symm.toHomeomorph.surjective.denseRange.separableSpace e.symm.toHomeomorph.continuous
  have hInfU : ¬ FiniteDimensional ℝ (ULift.{u, 0} X) := fun hfin ↦
    have : FiniteDimensional ℝ (ULift.{u, 0} X) := hfin
    hInf e.toLinearEquiv.finiteDimensional
  have hHasU : HasSqrtProjectionLowerBound ℝ (ULift.{u, 0} X) :=
    hHas.of_continuousLinearEquiv e.symm.toContinuousLinearEquiv
  exact ⟨ULift.{u, 0} X, inferInstance, inferInstance, hCompU, hSepU, hInfU,
    hasSqrtProjectionLowerBound_iff.1 hHasU⟩

end PisierMegatheorem

end PaperLib.NormedSpace

end
