module

public import PaperLib.Analysis.Semigroups.Constructions
public import TauCeti.Analysis.Semigroups.Resolvent.Identity

import PaperLib.Analysis.Semigroups.Approximation
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
import TauCeti.Analysis.Semigroups.Dissipative.Basic
import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Contraction
import TauCeti.Analysis.Semigroups.Generator.IteratedDomain
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Analysis.Semigroups.Resolvent.PowerBounds

/-!
# Regular Contraction Pseudoresolvents and Kurtz's Singular Convergence Theorem

This module develops regular contraction pseudoresolvents and Kurtz's singular perturbation
convergence theorem for strongly continuous one-parameter semigroups on real Banach spaces:

1. **Pseudoresolvents and regular contraction pseudoresolvents**:
   `IsPseudoresolvent R` encodes the Hilbert first resolvent identity on `(0, ∞)`:
   `(λ - μ) • R(μ) ∘ R(λ) = R(μ) - R(λ)`. From this algebraic identity follow commutativity
   `R(λ) ∘ R(μ) = R(μ) ∘ R(λ)`, range invariance `range (R λ) = range (R μ)`, kernel
   invariance, injectivity and dense range whenever `λ • R(λ) x → x` as `λ → ∞`, and the
   existence of a unique `ContractionSemigroup` whose generator resolvent agrees with `R` on
   `(0, ∞)` whenever `IsRegularContractionPseudoresolvent R` holds on a real Banach space.
2. **Asymptotic projections and closed limit subspaces**:
   If a `C₀`-semigroup `S₀` on a real Banach space `X` converges strongly as `t → ∞` to a bounded
   operator `P : X →L[ℝ] X`, then `P` is idempotent (`P.comp P = P`), `S₀` is uniformly bounded
   (`∃ M₀, S₀.HasGrowthBound 0 M₀` via Banach–Steinhaus), and `LinearMap.range P.toLinearMap` is
   closed in `X` and hence complete.
3. **Kurtz's singular convergence theorem**:
   For uniformly bounded `C₀`-semigroups `T i` (`(T i).HasGrowthBound 0 M`) and fast-scale
   parameters `ε i → 0` along a filter `l`, if the rescaled semigroups `(T i).rescale (ε i)`
   satisfy single-point strong resolvent convergence to `S₀` (which relaxes strongly to `P`), and
   `T i` satisfies single-point strong resolvent convergence to a limiting `C₀`-semigroup `S_lim`
   on `LinearMap.range P.toLinearMap` at some
   `lam₁ ∈ LinearPMap.continuousResolventSet S_lim.generator` with `lam₁ > 0`, then:
   * `(T i).realOperator t x → S_lim.realOperator t ⟨x, hx⟩` uniformly on `[0, b]` for every
     `x ∈ LinearMap.range P.toLinearMap` (`tendstoUniformlyOn_kurtz_of_mem_range`), and
   * `(T i).realOperator t x → S_lim.realOperator t ⟨P x, x, rfl⟩` uniformly on `[a, b]` for
     every `x : X` and every `a > 0` (`tendstoUniformlyOn_kurtz_Icc_pos`).
   Corollaries handle growth-bound assumptions on `S_lim`, the rescaled-generator form
   `(ε i : ℝ) • (T i).generator`, and the regular-contraction-pseudoresolvent construction of
   `S_lim`.
4. **Domain-authentic nontrivial witnesses**:
   On `ℝ`, `(λ + 1)⁻¹ • id` is a regular contraction pseudoresolvent generating `t ↦ exp (-t) • id`,
   while `0` is a non-regular contraction pseudoresolvent; on `ℝ × ℝ`, the two-time-scale product
   semigroup `t ↦ (exp (-t) x, exp (-(n + 1) t) y)` with `ε n = 1 / (n + 1)` exhibits uniform
   convergence on `[0, b]` on `ℝ × {0}`, uniform convergence on `[a, b]` (`a > 0`) on all of
   `ℝ × ℝ`, and failure of uniform convergence on `[0, 1]` at `(0, 1)`.

## Main declarations

* `OperatorSemigroup.IsPseudoresolvent`, `OperatorSemigroup.isPseudoresolvent_iff`,
  `OperatorSemigroup.IsPseudoresolvent.comm`, `OperatorSemigroup.IsPseudoresolvent.range_eq`,
  `OperatorSemigroup.IsPseudoresolvent.injective_of_tendsto`,
  `OperatorSemigroup.IsPseudoresolvent.dense_range_of_tendsto`.
* `OperatorSemigroup.IsRegularContractionPseudoresolvent`,
  `OperatorSemigroup.isRegularContractionPseudoresolvent_def`,
  `OperatorSemigroup.isRegularContractionPseudoresolvent_iff`,
  `OperatorSemigroup.IsRegularContractionPseudoresolvent.exists_contractionSemigroup`,
  `OperatorSemigroup.IsRegularContractionPseudoresolvent.existsUnique_contractionSemigroup`,
  `TauCeti.Semigroups.ContractionSemigroup.isRegularContractionPseudoresolvent_resolvent`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.eq_of_resolvent_eq_of_mem`,
  `TauCeti.Semigroups.ContractionSemigroup.eq_of_resolvent_eq`,
  `TauCeti.Semigroups.ContractionSemigroup.eq_of_forall_resolvent_eq`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.isIdempotent_limit_of_tendsto_atTop`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.isClosed_range_limit`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.exists_hasGrowthBound_zero_of_tendsto_atTop`.
* `OperatorSemigroup.tendstoUniformlyOn_kurtz_of_mem_range_of_isIdempotent`,
  `OperatorSemigroup.tendstoUniformlyOn_kurtz_of_mem_range`,
  `OperatorSemigroup.tendstoUniformlyOn_kurtz_Icc_pos`,
  `OperatorSemigroup.tendstoUniformlyOn_kurtz_Icc_pos_of_hasGrowthBound`,
  `OperatorSemigroup.tendstoUniformlyOn_kurtz_Icc_pos_of_smul`,
  `OperatorSemigroup.tendstoUniformlyOn_kurtz_Icc_pos_of_pseudoresolvent`.
* `OperatorSemigroup.exists_kurtz_singular_convergence_witness`,
  `OperatorSemigroup.exists_regular_and_nonregular_pseudoresolvent`.

## References

* Adam Bobrowski, *Concatenation of dishonest Feller processes, exit laws, and limit theorems on
  graphs*, arXiv:2204.09354 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace OperatorSemigroup

open TauCeti.Semigroups

/-! ### Section 1: Regular contraction pseudoresolvents -/

/-- A family `R : ℝ → X →L[ℝ] X` of bounded linear operators on a real normed space `X` is a
**pseudoresolvent** on `(0, ∞)` if it satisfies the Hilbert first resolvent identity
`(λ - μ) • R(μ) ∘ R(λ) = R(μ) - R(λ)` for all `λ, μ > 0`. -/
structure IsPseudoresolvent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : ℝ → X →L[ℝ] X) : Prop where
  /-- The Hilbert first resolvent identity on `(0, ∞)`. -/
  hilbert_eq : ∀ lam mu : ℝ, 0 < lam → 0 < mu →
    (lam - mu) • (R mu).comp (R lam) = R mu - R lam

/-- Logical characterization of `IsPseudoresolvent`. -/
@[simp, grind =]
theorem isPseudoresolvent_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : ℝ → X →L[ℝ] X) :
    IsPseudoresolvent R ↔
      ∀ lam mu : ℝ, 0 < lam → 0 < mu → (lam - mu) • (R mu).comp (R lam) = R mu - R lam :=
  ⟨fun h ↦ h.hilbert_eq, fun h ↦ ⟨h⟩⟩

namespace IsPseudoresolvent

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {R : ℝ → X →L[ℝ] X}

/-- Pointwise evaluation of the Hilbert first resolvent identity on `(0, ∞)`. -/
theorem hilbert_eq_apply (hR : IsPseudoresolvent R) {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (x : X) :
    (lam - mu) • R mu (R lam x) = R mu x - R lam x := by
  simpa only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply] using
    DFunLike.congr_fun (hR.hilbert_eq lam mu hlam hmu) x

/-- Any two operators in a pseudoresolvent on `(0, ∞)` commute. -/
theorem comm (hR : IsPseudoresolvent R) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    (R lam).comp (R mu) = (R mu).comp (R lam) := by
  rcases eq_or_ne lam mu with rfl | hne
  · rfl
  · have hsub : lam - mu ≠ 0 := sub_ne_zero.mpr hne
    have h1 := hR.hilbert_eq lam mu hlam hmu
    have h2 := hR.hilbert_eq mu lam hmu hlam
    have h3 : (lam - mu) • (R mu).comp (R lam) = (lam - mu) • (R lam).comp (R mu) := by
      calc (lam - mu) • (R mu).comp (R lam)
          = R mu - R lam := h1
        _ = -(R lam - R mu) := (neg_sub _ _).symm
        _ = -((mu - lam) • (R lam).comp (R mu)) := by rw [h2]
        _ = (lam - mu) • (R lam).comp (R mu) := by rw [← neg_smul, neg_sub]
    exact (smul_right_inj hsub).mp h3.symm

/-- Pointwise commutativity of a pseudoresolvent on `(0, ∞)`. -/
theorem comm_apply (hR : IsPseudoresolvent R) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (x : X) :
    R lam (R mu x) = R mu (R lam x) :=
  DFunLike.congr_fun (hR.comm hlam hmu) x

private theorem range_subset_range (hR : IsPseudoresolvent R) {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) :
    Set.range (R lam) ⊆ Set.range (R mu) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨x - (lam - mu) • R lam x, ?_⟩
  rw [map_sub, map_smul, hR.hilbert_eq_apply hlam hmu x]
  abel

/-- Every operator `R lam` (`lam > 0`) in a pseudoresolvent has the same set-theoretic range. -/
theorem range_eq (hR : IsPseudoresolvent R) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    Set.range (R lam) = Set.range (R mu) :=
  Set.Subset.antisymm (hR.range_subset_range hlam hmu) (hR.range_subset_range hmu hlam)

/-- Every operator `R lam` (`lam > 0`) in a pseudoresolvent has the same range submodule. -/
theorem linearMap_range_eq (hR : IsPseudoresolvent R) {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) :
    LinearMap.range (R lam).toLinearMap = LinearMap.range (R mu).toLinearMap :=
  SetLike.coe_injective (hR.range_eq hlam hmu)

private theorem ker_le_ker (hR : IsPseudoresolvent R) {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) :
    LinearMap.ker (R lam).toLinearMap ≤ LinearMap.ker (R mu).toLinearMap := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  change R lam x = 0 at hx
  have h1 := hR.hilbert_eq_apply hlam hmu x
  change (lam - mu) • R mu (R lam x) = R mu x - R lam x at h1
  rw [hx, map_zero, smul_zero, sub_zero] at h1
  exact h1.symm

/-- Every operator `R lam` (`lam > 0`) in a pseudoresolvent has the same kernel submodule. -/
theorem ker_eq (hR : IsPseudoresolvent R) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    LinearMap.ker (R lam).toLinearMap = LinearMap.ker (R mu).toLinearMap :=
  le_antisymm (hR.ker_le_ker hlam hmu) (hR.ker_le_ker hmu hlam)

/-- If `R lam x = 0` for some `lam > 0` and `mu • R mu x → x` as `mu → ∞`, then `x = 0`. -/
theorem eq_zero_of_apply_eq_zero (hR : IsPseudoresolvent R) {lam : ℝ} (hlam : 0 < lam) {x : X}
    (hx : R lam x = 0)
    (htend : Tendsto (fun mu : ℝ ↦ mu • R mu x) atTop (𝓝 x)) :
    x = 0 := by
  have hzero : Tendsto (fun mu : ℝ ↦ mu • R mu x) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with mu hmu
    have hmem : x ∈ LinearMap.ker (R mu).toLinearMap := by
      rw [hR.ker_eq hmu hlam, LinearMap.mem_ker]
      exact hx
    rw [LinearMap.mem_ker] at hmem
    change R mu x = 0 at hmem
    rw [hmem, smul_zero]
  exact tendsto_nhds_unique htend hzero

/-- If `mu • R mu x → x` as `mu → ∞` for every `x : X`, then `R lam` is injective for every
`lam > 0`. -/
theorem injective_of_tendsto (hR : IsPseudoresolvent R)
    (htend : ∀ x : X, Tendsto (fun mu : ℝ ↦ mu • R mu x) atTop (𝓝 x))
    {lam : ℝ} (hlam : 0 < lam) :
    Function.Injective (R lam) :=
  (injective_iff_map_eq_zero (R lam)).mpr fun x hx ↦
    hR.eq_zero_of_apply_eq_zero hlam hx (htend x)

/-- If `mu • R mu x → x` as `mu → ∞` for every `x : X`, then `R lam` has dense range for every
`lam > 0`. -/
theorem dense_range_of_tendsto (hR : IsPseudoresolvent R)
    (htend : ∀ x : X, Tendsto (fun mu : ℝ ↦ mu • R mu x) atTop (𝓝 x))
    {lam : ℝ} (hlam : 0 < lam) :
    Dense (Set.range (R lam)) := by
  intro x
  refine mem_closure_of_tendsto (htend x) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with mu hmu
  rw [← hR.range_eq hmu hlam]
  exact ⟨mu • x, by rw [map_smul]⟩

end IsPseudoresolvent

/-- A pseudoresolvent `R : ℝ → X →L[ℝ] X` on `(0, ∞)` is a **regular contraction pseudoresolvent**
if `‖λ • R(λ)‖ ≤ 1` for all `λ > 0` and `λ • R(λ) x → x` as `λ → ∞` for all `x : X`. -/
def IsRegularContractionPseudoresolvent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : ℝ → X →L[ℝ] X) : Prop :=
  IsPseudoresolvent R ∧
    (∀ lam : ℝ, 0 < lam → ‖lam • R lam‖ ≤ 1) ∧
    ∀ x : X, Tendsto (fun lam : ℝ ↦ lam • R lam x) atTop (𝓝 x)

/-- Unfolding equality for `IsRegularContractionPseudoresolvent`. -/
theorem isRegularContractionPseudoresolvent_def {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (R : ℝ → X →L[ℝ] X) :
    IsRegularContractionPseudoresolvent R =
      (IsPseudoresolvent R ∧
        (∀ lam : ℝ, 0 < lam → ‖lam • R lam‖ ≤ 1) ∧
        ∀ x : X, Tendsto (fun lam : ℝ ↦ lam • R lam x) atTop (𝓝 x)) :=
  (rfl)

/-- Logical equivalence unfolding `IsRegularContractionPseudoresolvent`. -/
@[simp, grind =]
theorem isRegularContractionPseudoresolvent_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (R : ℝ → X →L[ℝ] X) :
    IsRegularContractionPseudoresolvent R ↔
      IsPseudoresolvent R ∧
        (∀ lam : ℝ, 0 < lam → ‖lam • R lam‖ ≤ 1) ∧
        ∀ x : X, Tendsto (fun lam : ℝ ↦ lam • R lam x) atTop (𝓝 x) :=
  (Iff.rfl)

namespace IsRegularContractionPseudoresolvent

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {R : ℝ → X →L[ℝ] X}

/-- A regular contraction pseudoresolvent is a pseudoresolvent. -/
theorem isPseudoresolvent (hR : IsRegularContractionPseudoresolvent R) : IsPseudoresolvent R :=
  hR.1

/-- Scaled contraction bound `‖lam • R lam‖ ≤ 1` for `lam > 0`. -/
theorem norm_smul_le (hR : IsRegularContractionPseudoresolvent R) {lam : ℝ} (hlam : 0 < lam) :
    ‖lam • R lam‖ ≤ 1 :=
  hR.2.1 lam hlam

/-- Contraction resolvent norm bound `‖R lam‖ ≤ lam⁻¹` for `lam > 0`. -/
theorem norm_le_inv (hR : IsRegularContractionPseudoresolvent R) {lam : ℝ} (hlam : 0 < lam) :
    ‖R lam‖ ≤ lam⁻¹ := by
  have h1 := hR.norm_smul_le hlam
  rw [norm_smul, Real.norm_of_nonneg hlam.le] at h1
  calc ‖R lam‖ = lam⁻¹ * (lam * ‖R lam‖) := by field_simp [hlam.ne']
    _ ≤ lam⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam.le)
    _ = lam⁻¹ := mul_one _

/-- Strong Yosida approximation convergence `lam • R lam x → x` as `lam → ∞`. -/
theorem tendsto_smul_apply (hR : IsRegularContractionPseudoresolvent R) (x : X) :
    Tendsto (fun lam : ℝ ↦ lam • R lam x) atTop (𝓝 x) :=
  hR.2.2 x

/-- Every operator `R lam` (`lam > 0`) of a regular contraction pseudoresolvent is injective. -/
theorem injective (hR : IsRegularContractionPseudoresolvent R) {lam : ℝ} (hlam : 0 < lam) :
    Function.Injective (R lam) :=
  hR.isPseudoresolvent.injective_of_tendsto hR.tendsto_smul_apply hlam

/-- Every operator `R lam` (`lam > 0`) of a regular contraction pseudoresolvent has dense range. -/
theorem dense_range (hR : IsRegularContractionPseudoresolvent R) {lam : ℝ} (hlam : 0 < lam) :
    Dense (Set.range (R lam)) :=
  hR.isPseudoresolvent.dense_range_of_tendsto hR.tendsto_smul_apply hlam

end IsRegularContractionPseudoresolvent

/-! ### Uniqueness from resolvents and generation from regular contraction pseudoresolvents -/

private theorem linearPMap_eq_of_resolvent_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {A B : X →ₗ.[ℝ] X} {lam : ℝ}
    (hA : lam ∈ LinearPMap.continuousResolventSet A)
    (hB : lam ∈ LinearPMap.continuousResolventSet B)
    (h : LinearPMap.resolvent A lam = LinearPMap.resolvent B lam) :
    A = B := by
  refine LinearPMap.ext ?_ fun x hxA hxB ↦ ?_
  · ext x; constructor
    · intro hx
      have heq : LinearPMap.resolvent B lam (lam • x - A ⟨x, hx⟩) = x := by
        rw [← h]; exact LinearPMap.resolvent_smul_sub_apply hA ⟨x, hx⟩
      exact heq ▸ LinearPMap.resolvent_mem_domain hB _
    · intro hx
      have heq : LinearPMap.resolvent A lam (lam • x - B ⟨x, hx⟩) = x := by
        rw [h]; exact LinearPMap.resolvent_smul_sub_apply hB ⟨x, hx⟩
      exact heq ▸ LinearPMap.resolvent_mem_domain hA _
  · let y : X := lam • x - A ⟨x, hxA⟩
    have hRx : LinearPMap.resolvent A lam y = x :=
      LinearPMap.resolvent_smul_sub_apply hA ⟨x, hxA⟩
    have hRBy : LinearPMap.resolvent B lam y = x := by rw [← h, hRx]
    have hB_apply := LinearPMap.apply_resolvent hB y
    have hsub_eq : (⟨LinearPMap.resolvent B lam y, LinearPMap.resolvent_mem_domain hB y⟩ :
        B.domain) = ⟨x, hxB⟩ := Subtype.ext hRBy
    rw [hsub_eq, hRBy] at hB_apply
    rw [hB_apply]; dsimp only [y]; abel

end OperatorSemigroup

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

open OperatorSemigroup

/-- Two `C₀`-semigroups on a real Banach space whose generator resolvents coincide at a common
resolvent point are equal. -/
theorem eq_of_resolvent_eq_of_mem {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {S T : StronglyContinuousSemigroup X} {lam : ℝ}
    (hS : lam ∈ LinearPMap.continuousResolventSet S.generator)
    (hT : lam ∈ LinearPMap.continuousResolventSet T.generator)
    (h : LinearPMap.resolvent S.generator lam = LinearPMap.resolvent T.generator lam) :
    S = T :=
  eq_of_generator_eq (linearPMap_eq_of_resolvent_eq hS hT h)

end TauCeti.Semigroups.StronglyContinuousSemigroup

namespace TauCeti.Semigroups.ContractionSemigroup

open OperatorSemigroup

/-- Two contraction semigroups on a real Banach space whose generator resolvents coincide at a
single positive parameter `lam₀ > 0` are equal. -/
theorem eq_of_resolvent_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {S T : ContractionSemigroup X} {lam₀ : ℝ}
    (hlam₀ : 0 < lam₀)
    (h : LinearPMap.resolvent S.toStronglyContinuousSemigroup.generator lam₀ =
      LinearPMap.resolvent T.toStronglyContinuousSemigroup.generator lam₀) :
    S = T := by
  have hS := S.mem_continuousResolventSet_generator hlam₀
  have hT := T.mem_continuousResolventSet_generator hlam₀
  exact eq_of_generator_eq (linearPMap_eq_of_resolvent_eq hS hT h)

/-- Two contraction semigroups on a real Banach space whose generator resolvents coincide for all
`lam > 0` are equal. -/
theorem eq_of_forall_resolvent_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {S T : ContractionSemigroup X}
    (h : ∀ lam : ℝ, 0 < lam →
      LinearPMap.resolvent S.toStronglyContinuousSemigroup.generator lam =
        LinearPMap.resolvent T.toStronglyContinuousSemigroup.generator lam) :
    S = T :=
  eq_of_resolvent_eq one_pos (h 1 one_pos)

private theorem isPseudoresolvent_resolvent {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X) :
    IsPseudoresolvent
      (fun lam ↦ LinearPMap.resolvent S.toStronglyContinuousSemigroup.generator lam) := by
  refine ⟨fun lam mu hlam hmu ↦ ?_⟩
  have hl := S.mem_continuousResolventSet_generator hlam
  have hm := S.mem_continuousResolventSet_generator hmu
  exact (LinearPMap.resolvent_sub_resolvent hm hl).symm

/-- The generator resolvents of any contraction semigroup on a real Banach space form a regular
contraction pseudoresolvent on `(0, ∞)`. -/
theorem isRegularContractionPseudoresolvent_resolvent {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X) :
    IsRegularContractionPseudoresolvent
      (fun lam ↦ LinearPMap.resolvent S.toStronglyContinuousSemigroup.generator lam) := by
  refine ⟨S.isPseudoresolvent_resolvent, fun lam hlam ↦ ?_, fun x ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hlam.le]
    exact S.isMDissipative_generator.mul_norm_resolvent_le_one hlam
  · have hlim := S.toStronglyContinuousSemigroup.tendsto_smul_resolventFun_apply S.hasGrowthBound x
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [S.toStronglyContinuousSemigroup.resolventFun_of_lt S.hasGrowthBound hlam,
      S.toStronglyContinuousSemigroup.generator_resolvent_eq S.hasGrowthBound hlam]

end TauCeti.Semigroups.ContractionSemigroup

namespace OperatorSemigroup

open TauCeti.Semigroups

/-- **Representation theorem for regular contraction pseudoresolvents**: on a real Banach space,
every regular contraction pseudoresolvent `R` on `(0, ∞)` is the generator resolvent family of a
`ContractionSemigroup`. -/
theorem IsRegularContractionPseudoresolvent.exists_contractionSemigroup {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {R : ℝ → X →L[ℝ] X}
    (hR : IsRegularContractionPseudoresolvent R) :
    ∃ S : ContractionSemigroup X, ∀ lam : ℝ, 0 < lam →
      LinearPMap.resolvent S.toStronglyContinuousSemigroup.generator lam = R lam := by
  let D : Submodule ℝ X := LinearMap.range (R 1).toLinearMap
  let e : X ≃ₗ[ℝ] D := LinearEquiv.ofInjective (R 1).toLinearMap (hR.injective one_pos)
  let A : X →ₗ.[ℝ] X :=
    { domain := D
      toFun := D.subtype - e.symm.toLinearMap }
  have hdense : Dense (A.domain : Set X) := hR.dense_range one_pos
  have hisRes : ∀ lam : ℝ, 0 < lam → LinearPMap.IsResolventAt A lam (R lam) := by
    intro lam hlam
    have hmem : ∀ y : X, R lam y ∈ A.domain := fun y ↦ by
      change R lam y ∈ Set.range (R 1)
      rw [← hR.isPseudoresolvent.range_eq hlam one_pos]
      exact ⟨y, rfl⟩
    refine ⟨hmem, fun y ↦ ?_, fun x ↦ ?_⟩
    · have he_eq : e (y - (lam - 1) • R lam y) = ⟨R lam y, hmem y⟩ := by
        apply Subtype.ext
        change R 1 (y - (lam - 1) • R lam y) = R lam y
        rw [map_sub, map_smul, hR.isPseudoresolvent.hilbert_eq_apply hlam one_pos y]
        abel
      have hsymm : e.symm ⟨R lam y, hmem y⟩ = y - (lam - 1) • R lam y := by
        rw [← he_eq, LinearEquiv.symm_apply_apply]
      change lam • R lam y - (R lam y - e.symm ⟨R lam y, hmem y⟩) = y
      rw [hsymm, sub_smul, one_smul]
      abel
    · let z : X := e.symm x
      have hx_eq : R 1 z = (x : X) := by
        have h1 : e z = x := e.apply_symm_apply x
        exact congrArg Subtype.val h1
      have hAx : A x = (x : X) - z := rfl
      rw [hAx, ← hx_eq]
      have hsub : lam • R 1 z - (R 1 z - z) = z + (lam - 1) • R 1 z := by
        rw [sub_smul, one_smul]
        abel
      rw [hsub, map_add, map_smul]
      have hhil := hR.isPseudoresolvent.hilbert_eq_apply one_pos hlam z
      have hhil' : (lam - 1) • R lam (R 1 z) = R 1 z - R lam z := by
        rw [← neg_sub 1 lam, neg_smul, hhil, neg_sub]
      rw [hhil']
      abel
  have hres : ∀ lam : ℝ, 0 < lam → lam ∈ LinearPMap.continuousResolventSet A :=
    fun lam hlam ↦ (hisRes lam hlam).mem_continuousResolventSet
  have hres_eq : ∀ lam : ℝ, 0 < lam → LinearPMap.resolvent A lam = R lam :=
    fun lam hlam ↦ LinearPMap.resolvent_eq_of_isResolventAt (hisRes lam hlam)
  have hnorm : ∀ lam : ℝ, 0 < lam → ‖LinearPMap.resolvent A lam‖ ≤ lam⁻¹ := fun lam hlam ↦ by
    rw [hres_eq lam hlam]
    exact hR.norm_le_inv hlam
  obtain ⟨S, hSgen⟩ :=
    (exists_contractionSemigroup_generator_eq_iff_forall_norm_resolvent_le A).mpr
      ⟨hdense, hres, hnorm⟩
  exact ⟨S, fun lam hlam ↦ by rw [hSgen, hres_eq lam hlam]⟩

/-- Unique representation theorem for regular contraction pseudoresolvents on a real Banach space.
-/
theorem IsRegularContractionPseudoresolvent.existsUnique_contractionSemigroup {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {R : ℝ → X →L[ℝ] X}
    (hR : IsRegularContractionPseudoresolvent R) :
    ∃! S : ContractionSemigroup X, ∀ lam : ℝ, 0 < lam →
      LinearPMap.resolvent S.toStronglyContinuousSemigroup.generator lam = R lam := by
  obtain ⟨S, hS⟩ := hR.exists_contractionSemigroup
  refine ⟨S, hS, fun T hT ↦ ContractionSemigroup.eq_of_forall_resolvent_eq fun lam hlam ↦ ?_⟩
  rw [hT lam hlam, hS lam hlam]

private theorem range_eq_ker_one_sub_of_isIdempotent {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {P : X →L[ℝ] X} (hP : P.comp P = P) :
    LinearMap.range P.toLinearMap =
      LinearMap.ker (ContinuousLinearMap.id ℝ X - P).toLinearMap := by
  ext x
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker,
    sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ (DFunLike.congr_fun hP y).symm, fun hPx ↦ ⟨x, hPx.symm⟩⟩

private theorem isClosed_range_of_isIdempotent {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {P : X →L[ℝ] X} (hP : P.comp P = P) :
    IsClosed ((LinearMap.range P.toLinearMap : Submodule ℝ X) : Set X) := by
  rw [range_eq_ker_one_sub_of_isIdempotent hP]
  exact (ContinuousLinearMap.id ℝ X - P).isClosed_ker

end OperatorSemigroup

/-! ### Section 2: Asymptotic projections and closed limit subspaces -/

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

open OperatorSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem realOperator_apply_limit_eq {S₀ : StronglyContinuousSemigroup X} {P : X →L[ℝ] X}
    (hS₀ : ∀ x : X, Tendsto (fun t : ℝ ↦ S₀.realOperator t x) atTop (𝓝 (P x)))
    (s : ℝ) (x : X) :
    S₀.realOperator s (P x) = P x := by
  rcases le_or_gt s 0 with hs | hs
  · exact S₀.realOperator_of_nonpos_apply hs (P x)
  · have h1 : Tendsto (fun t : ℝ ↦ S₀.realOperator s (S₀.realOperator t x))
        atTop (𝓝 (S₀.realOperator s (P x))) :=
      (S₀.realOperator s).continuous.tendsto (P x) |>.comp (hS₀ x)
    have hshift : Tendsto (fun t : ℝ ↦ t + s) atTop atTop :=
      tendsto_atTop_add_const_right atTop s tendsto_id
    have h2 : Tendsto (fun t : ℝ ↦ S₀.realOperator s (S₀.realOperator t x)) atTop (𝓝 (P x)) := by
      refine ((hS₀ x).comp hshift).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp only [Function.comp_apply]
      rw [← S₀.realOperator_add_apply s t hs.le ht, add_comm s t]
    exact tendsto_nhds_unique h1 h2

/-- If `S₀.realOperator t x → P x` as `t → ∞` for every `x : X`, then `P` is an idempotent
bounded linear projection: `P.comp P = P`. -/
theorem isIdempotent_limit_of_tendsto_atTop {S₀ : StronglyContinuousSemigroup X} {P : X →L[ℝ] X}
    (hS₀ : ∀ x : X, Tendsto (fun t : ℝ ↦ S₀.realOperator t x) atTop (𝓝 (P x))) :
    P.comp P = P := by
  ext x
  have hconst : Tendsto (fun t : ℝ ↦ S₀.realOperator t (P x)) atTop (𝓝 (P x)) :=
    tendsto_const_nhds.congr fun t ↦ (S₀.realOperator_apply_limit_eq hS₀ t x).symm
  exact tendsto_nhds_unique (hS₀ (P x)) hconst

/-- If `S₀.realOperator t x → P x` as `t → ∞` for every `x : X`, then
`LinearMap.range P.toLinearMap` is closed in `X`. -/
theorem isClosed_range_limit {S₀ : StronglyContinuousSemigroup X} {P : X →L[ℝ] X}
    (hS₀ : ∀ x : X, Tendsto (fun t : ℝ ↦ S₀.realOperator t x) atTop (𝓝 (P x))) :
    IsClosed ((LinearMap.range P.toLinearMap : Submodule ℝ X) : Set X) :=
  isClosed_range_of_isIdempotent (S₀.isIdempotent_limit_of_tendsto_atTop hS₀)

/-- On a real Banach space, any `C₀`-semigroup `S₀` satisfying `S₀.realOperator t x → P x` as
`t → ∞` for every `x : X` is uniformly bounded: `∃ M₀, S₀.HasGrowthBound 0 M₀`. -/
theorem exists_hasGrowthBound_zero_of_tendsto_atTop [CompleteSpace X]
    {S₀ : StronglyContinuousSemigroup X} {P : X →L[ℝ] X}
    (hS₀ : ∀ x : X, Tendsto (fun t : ℝ ↦ S₀.realOperator t x) atTop (𝓝 (P x))) :
    ∃ M₀ : ℝ, S₀.HasGrowthBound 0 M₀ := by
  have hpt : ∀ x : X, ∃ C : ℝ, ∀ t : ℝ≥0, ‖S₀ t x‖ ≤ C := by
    intro x
    obtain ⟨T, hT⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (hS₀ x) 1 one_pos)
    let T₀ : ℝ := max T 0
    have hcont : ContinuousOn (fun t : ℝ ↦ ‖S₀.realOperator t x‖) (Icc (0 : ℝ) T₀) :=
      (S₀.continuous_realOperator_apply x).norm.continuousOn
    obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    refine ⟨max B (‖P x‖ + 1), fun t ↦ ?_⟩
    rcases le_or_gt (t : ℝ) T₀ with ht | ht
    · exact (hB ⟨(t : ℝ), ⟨t.coe_nonneg, ht⟩, by simp⟩).trans (le_max_left _ _)
    · have hdist : ‖S₀.realOperator (t : ℝ) x - P x‖ < 1 := by
        simpa [dist_eq_norm] using hT (t : ℝ) ((le_max_left T 0).trans ht.le)
      have htri : ‖S₀ t x‖ ≤ ‖S₀.realOperator (t : ℝ) x - P x‖ + ‖P x‖ := by
        rw [← S₀.realOperator_coe]
        calc ‖S₀.realOperator (t : ℝ) x‖
            = ‖(S₀.realOperator (t : ℝ) x - P x) + P x‖ := by rw [sub_add_cancel]
          _ ≤ ‖S₀.realOperator (t : ℝ) x - P x‖ + ‖P x‖ := norm_add_le _ _
      exact (htri.trans (by linarith)).trans (le_max_right _ _)
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine ⟨max C 1, hasGrowthBound_of_bound (le_max_right _ _) fun t ht ↦ ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one, ← Real.coe_toNNReal t ht, S₀.realOperator_coe]
  exact (hC t.toNNReal).trans (le_max_left _ _)

end TauCeti.Semigroups.StronglyContinuousSemigroup

/-! ### Section 3: Kurtz's singular convergence theorem -/

namespace OperatorSemigroup

open TauCeti.Semigroups

private theorem tendstoUniformlyOn_apply_of_isCompact {X ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {l : Filter ι} {L : ι → X →L[ℝ] X} {L₀ : X →L[ℝ] X} {C : ℝ}
    (hL : ∀ᶠ i in l, ‖L i‖ ≤ C) {K : Set X} (hK : IsCompact K)
    (hpt : ∀ x ∈ K, Tendsto (fun i ↦ L i x) l (𝓝 (L₀ x))) :
    TendstoUniformlyOn (fun i x ↦ L i x) (fun x ↦ L₀ x) l K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let B : ℝ := |C| + ‖L₀‖ + 1
  have hB : 0 < B := by positivity
  let δ : ℝ := ε / (2 * B)
  have hδ : 0 < δ := div_pos hε (mul_pos zero_lt_two hB)
  obtain ⟨F, hFK, hFfin, hcov⟩ := hK.elim_finite_subcover_image
    (fun y _ ↦ Metric.isOpen_ball (x := y) (ε := δ))
    (fun y hy ↦ mem_biUnion hy (Metric.mem_ball_self hδ))
  have hFconv : ∀ᶠ i in l, ∀ y ∈ F, ‖L i y - L₀ y‖ < ε / 2 :=
    (eventually_all_finite hFfin).mpr fun y hy ↦ by
      filter_upwards [Metric.tendsto_nhds.mp (hpt y (hFK hy)) (ε / 2) (half_pos hε)] with i hi
      simpa [dist_eq_norm] using hi
  filter_upwards [hL, hFconv] with i hi hFi x hx
  obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.mp (hcov hx)
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  rw [dist_eq_norm, norm_sub_rev]
  have hstep := ContinuousLinearMap.norm_sub_apply_le_of_norm_le
    (T := L i) (S := L₀) (hi.trans (le_abs_self C)) le_rfl x y
  have htail : (|C| + ‖L₀‖) * ‖x - y‖ < B * δ :=
    (mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hxy hB)
  have hBδ : B * δ = ε / 2 := by dsimp only [δ]; field_simp
  linarith [hFi y hyF]

private theorem tendstoUniformlyOn_apply_of_dense_hetero {E F ι Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {D : Set E} (hD : Dense D) {f : ι → Z → E →L[ℝ] F}
    {g : Z → E →L[ℝ] F} {s : Set Z} {C : ℝ}
    (hf : ∀ᶠ i in l, ∀ z ∈ s, ‖f i z‖ ≤ C) (hg : ∀ z ∈ s, ‖g z‖ ≤ C)
    (hconv : ∀ y ∈ D, TendstoUniformlyOn (fun i z ↦ f i z y) (fun z ↦ g z y) l s) (x : E) :
    TendstoUniformlyOn (fun i z ↦ f i z x) (fun z ↦ g z x) l s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set M₀ : ℝ := max C 1
  have hM₀ : 0 < M₀ := by positivity
  obtain ⟨y, hyD, hxy⟩ := Metric.mem_closure_iff.mp (hD x) (ε / (3 * M₀)) (by positivity)
  have hy_norm : ‖x - y‖ < ε / (3 * M₀) := by rwa [dist_eq_norm] at hxy
  have hfy := (Metric.tendstoUniformlyOn_iff.mp (hconv y hyD)) (ε / 3) (by positivity)
  filter_upwards [hf, hfy] with i hi_bound hi_y z hzs
  have hfi : ‖f i z (x - y)‖ < ε / 3 :=
    ((f i z).le_opNorm _).trans_lt
      ((mul_le_mul_of_nonneg_right ((hi_bound z hzs).trans (le_max_left _ _))
        (norm_nonneg _)).trans_lt ((mul_lt_mul_of_pos_left hy_norm hM₀).trans_eq (by field_simp)))
  have hgi : ‖g z (x - y)‖ < ε / 3 :=
    ((g z).le_opNorm _).trans_lt
      ((mul_le_mul_of_nonneg_right ((hg z hzs).trans (le_max_left _ _))
        (norm_nonneg _)).trans_lt ((mul_lt_mul_of_pos_left hy_norm hM₀).trans_eq (by field_simp)))
  have hy_err : ‖f i z y - g z y‖ < ε / 3 := by simpa [dist_eq_norm, norm_sub_rev] using hi_y z hzs
  rw [dist_eq_norm, norm_sub_rev]
  have hsplit : f i z x - g z x = f i z (x - y) + (f i z y - g z y) - g z (x - y) := by
    rw [map_sub, map_sub]; abel
  rw [hsplit]
  have htri : ‖f i z (x - y) + (f i z y - g z y) - g z (x - y)‖ ≤
      ‖f i z (x - y)‖ + ‖f i z y - g z y‖ + ‖g z (x - y)‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

private theorem hasDerivWithinAt_apply_realOperator_of_tendsto_hetero {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (S : StronglyContinuousSemigroup E) (F : ℝ → E →L[ℝ] Z) (x : E) {s : ℝ} (hs : 0 ≤ s)
    {b c : Z}
    (hquot : Tendsto (fun u : ℝ ↦
      F u ((u - s)⁻¹ • (S.realOperator (u - s) (S.realOperator s x) - S.realOperator s x)))
      (𝓝[>] s) (𝓝 b))
    (hslope : HasDerivWithinAt (fun v : ℝ ↦ F v (S.realOperator s x)) c (Ici s) s) :
    HasDerivWithinAt (fun u : ℝ ↦ F u (S.realOperator u x)) (b + c) (Ici s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hslope ⊢
  refine (hquot.add hslope).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hSu : S.realOperator u x = S.realOperator (u - s) (S.realOperator s x) := by
    rw [← S.realOperator_add_apply (u - s) s (sub_nonneg.mpr hu.le) hs, sub_add_cancel]
  simp only [slope_def_module, hSu, map_smul, map_sub, smul_sub]
  abel

private theorem exists_resolvent_resolvent_eq_of_mem_domainPow_two {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (S : StronglyContinuousSemigroup E) {mu₀ : ℝ}
    (hres : mu₀ ∈ LinearPMap.continuousResolventSet S.generator) {x : E}
    (hx : x ∈ S.generator.domainPow 2) :
    ∃ z : E, LinearPMap.resolvent S.generator mu₀ (LinearPMap.resolvent S.generator mu₀ z) = x := by
  obtain ⟨hx1, hAx⟩ := LinearPMap.mem_domainPow_succ.mp hx
  rw [LinearPMap.domainPow_one] at hAx
  let y : E := mu₀ • x - S.generator ⟨x, hx1⟩
  have hy : y ∈ S.generator.domain := sub_mem (Submodule.smul_mem _ mu₀ hx1) hAx
  exact ⟨mu₀ • y - S.generator ⟨y, hy⟩, by
    rw [LinearPMap.resolvent_smul_sub_apply hres ⟨y, hy⟩,
      LinearPMap.resolvent_smul_sub_apply hres ⟨x, hx1⟩]⟩

private theorem hasDerivWithinAt_kato_interpolate_subspace {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (E₀ : Submodule ℝ X)
    (S_lim : StronglyContinuousSemigroup E₀) (Ti : StronglyContinuousSemigroup X)
    {M lam₁ t s : ℝ} (hbTi : Ti.HasGrowthBound 0 M) (hlam₁ : 0 < lam₁)
    (hlam₁_mem : lam₁ ∈ LinearPMap.continuousResolventSet S_lim.generator)
    (hs0 : 0 ≤ s) (hst : s < t) (z : E₀) :
    HasDerivWithinAt
      (fun u : ℝ ↦ Ti.realOperator (t - u)
        (LinearPMap.resolvent Ti.generator lam₁
          (S_lim.realOperator u (LinearPMap.resolvent S_lim.generator lam₁ z) : X)))
      (Ti.realOperator (t - s)
        ((LinearPMap.resolvent S_lim.generator lam₁ (S_lim.realOperator s z) : E₀) -
          LinearPMap.resolvent Ti.generator lam₁ (S_lim.realOperator s z : X)))
      (Ici s) s := by
  have hresTi := Ti.mem_continuousResolventSet_generator hbTi hlam₁
  let R : E₀ →L[ℝ] E₀ := LinearPMap.resolvent S_lim.generator lam₁
  let Ri : X →L[ℝ] X := LinearPMap.resolvent Ti.generator lam₁
  let y : E₀ := R z
  have hy_gen : y ∈ S_lim.generator.domain := LinearPMap.resolvent_mem_domain hlam₁_mem z
  have hy : y ∈ S_lim.domain := S_lim.generator_domain ▸ hy_gen
  let ys : E₀ := S_lim.realOperator s y
  have hys : ys ∈ S_lim.domain := S_lim.realOperator_mem_domain hy
  have hys_gen : ys ∈ S_lim.generator.domain := S_lim.generator_domain.symm ▸ hys
  let w : X := Ri (ys : X)
  have hw_gen : w ∈ Ti.generator.domain := LinearPMap.resolvent_mem_domain hresTi (ys : X)
  have hw : w ∈ Ti.domain := Ti.generator_domain ▸ hw_gen
  have houter : HasDerivAt (fun u : ℝ ↦ Ti.realOperator (t - u) w)
      (-(Ti.realOperator (t - s) (lam₁ • w - (ys : X)))) s := by
    have hpsi := (Ti.realOperator_hasDerivWithinAt_Ici ⟨w, hw⟩ (sub_pos.mpr hst).le).hasDerivAt
      (Ici_mem_nhds (sub_pos.mpr hst))
    rw [Ti.realOperator_generator_map ⟨w, hw⟩, LinearPMap.apply_resolvent hresTi (ys : X)] at hpsi
    exact HasDerivAt.comp_const_sub t s hpsi
  let F : ℝ → E₀ →L[ℝ] X := fun u ↦ ((Ti.realOperator (t - u)).comp Ri).comp E₀.subtypeL
  let a : E₀ := S_lim.generator ⟨ys, hys_gen⟩
  have hquot : Tendsto
      (fun u : ℝ ↦ F u ((u - s)⁻¹ • (S_lim.realOperator (u - s) ys - ys)))
      (𝓝[>] s) (𝓝 (Ti.realOperator (t - s) (Ri (a : X)))) :=
    Ti.tendsto_realOperator_apply
      (((continuous_sub_left t).tendsto s).mono_left nhdsWithin_le_nhds)
      (((Ri.comp E₀.subtypeL).continuous.tendsto a).comp
        (S_lim.generator_tendsto_comp_sub_const ⟨ys, hys⟩ s))
  refine (hasDerivWithinAt_apply_realOperator_of_tendsto_hetero S_lim F y hs0 hquot
    houter.hasDerivWithinAt).congr_deriv ?_
  have ha_eq : a = lam₁ • ys - S_lim.realOperator s z := by
    change S_lim.generator ⟨S_lim.realOperator s y, hys_gen⟩ = _
    rw [S_lim.realOperator_generator_map ⟨y, hy⟩, LinearPMap.apply_resolvent hlam₁_mem z,
      map_sub, map_smul]
  have hys_comm : ys = R (S_lim.realOperator s z) :=
    DFunLike.congr_fun (S_lim.commute_realOperator_resolvent hlam₁_mem s).eq z
  have hRia : Ri (a : X) = lam₁ • w - Ri (S_lim.realOperator s z : X) := by
    rw [ha_eq, Submodule.coe_sub, Submodule.coe_smul_of_tower, map_sub, map_smul]
  rw [hRia, ← sub_eq_add_neg, ← map_sub]
  congr 1
  rw [hys_comm]
  dsimp only [R, Ri]
  abel

private theorem tendstoUniformlyOn_kurtz_resolvent_sq {X ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {l : Filter ι} {T : ι → StronglyContinuousSemigroup X}
    {M : ℝ} (hM : ∀ i, (T i).HasGrowthBound 0 M) (hM1 : 1 ≤ M)
    {P : X →L[ℝ] X} (hP : P.comp P = P)
    (E₀ : Submodule ℝ X) (hE₀ : E₀ = LinearMap.range P.toLinearMap) [CompleteSpace E₀]
    (S_lim : StronglyContinuousSemigroup E₀) {lam₁ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₁_mem : lam₁ ∈ LinearPMap.continuousResolventSet S_lim.generator)
    (hres₁ : ∀ x : X, Tendsto (fun i ↦ LinearPMap.resolvent (T i).generator lam₁ x) l
      (𝓝 ((LinearPMap.resolvent S_lim.generator lam₁
        (P.codRestrict E₀ (fun y ↦ hE₀ ▸ ⟨y, rfl⟩) x) : E₀) : X)))
    (z : E₀) (r : ℝ) (hr : 0 ≤ r) :
    TendstoUniformlyOn
      (fun (i : ι) (t : ℝ) ↦ (T i).realOperator t
        ((LinearPMap.resolvent S_lim.generator lam₁
          (LinearPMap.resolvent S_lim.generator lam₁ z) : E₀) : X))
      (fun t : ℝ ↦ (S_lim.realOperator t
        (LinearPMap.resolvent S_lim.generator lam₁
          (LinearPMap.resolvent S_lim.generator lam₁ z)) : X))
      l (Icc 0 r) := by
  have hP_sub : ∀ u : E₀, P (u : X) = (u : X) := fun u ↦ by
    rcases (hE₀ ▸ u.property : (u : X) ∈ LinearMap.range P.toLinearMap) with ⟨v, hv⟩
    change P v = (u : X) at hv
    rw [← hv]
    exact DFunLike.congr_fun hP v
  let Pc : X →L[ℝ] E₀ := P.codRestrict E₀ (fun y ↦ hE₀ ▸ ⟨y, rfl⟩)
  have hPc_sub : ∀ u : E₀, Pc (u : X) = u := fun u ↦ Subtype.ext (hP_sub u)
  let R : E₀ →L[ℝ] E₀ := LinearPMap.resolvent S_lim.generator lam₁
  let L₀ : X →L[ℝ] X := E₀.subtypeL.comp (R.comp Pc)
  have hL₀_sub : ∀ u : E₀, L₀ (u : X) = (R u : X) := fun u ↦ by
    change (R (Pc (u : X)) : X) = (R u : X)
    rw [hPc_sub u]
  let Ri : ι → X →L[ℝ] X := fun i ↦ LinearPMap.resolvent (T i).generator lam₁
  let y : E₀ := R z
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hRi_bound : ∀ᶠ i in l, ‖Ri i‖ ≤ M / lam₁ := Eventually.of_forall fun i ↦ by
    simpa only [sub_zero] using (T i).norm_generator_resolvent_le (hM i) hlam₁
  have hKz : IsCompact ((fun s : ℝ ↦ (S_lim.realOperator s z : X)) '' Icc 0 r) :=
    isCompact_Icc.image (E₀.subtypeL.continuous.comp (S_lim.continuous_realOperator_apply z))
  have hKy : IsCompact ((fun t : ℝ ↦ (S_lim.realOperator t y : X)) '' Icc 0 r) :=
    isCompact_Icc.image (E₀.subtypeL.continuous.comp (S_lim.continuous_realOperator_apply y))
  have hpt : ∀ w : X, Tendsto (fun i ↦ Ri i w) l (𝓝 (L₀ w)) := fun w ↦ by
    change Tendsto (fun i ↦ Ri i w) l (𝓝 ((R (Pc w) : E₀) : X))
    exact hres₁ w
  have hunif_z := tendstoUniformlyOn_apply_of_isCompact hRi_bound hKz (fun w _ ↦ hpt w)
  have hunif_y := tendstoUniformlyOn_apply_of_isCompact hRi_bound hKy (fun w _ ↦ hpt w)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let η₁ : ℝ := ε / (3 * M)
  let η₂ : ℝ := ε / (3 * (M * r + 1))
  have hMr1 : 0 < M * r + 1 := by nlinarith [mul_nonneg hM_pos.le hr]
  have hη₁ : 0 < η₁ := div_pos hε (by positivity)
  have hη₂ : 0 < η₂ := div_pos hε (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hpt (y : X)) η₁ hη₁,
    (Metric.tendstoUniformlyOn_iff.mp hunif_z) η₂ hη₂,
    (Metric.tendstoUniformlyOn_iff.mp hunif_y) (ε / 3) (by positivity)] with i hi1 hi2 hi3 t ht
  have hT_le : ‖(T i).realOperator t‖ ≤ M := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using (hM i).bound t ht.1
  have hterm1 : ‖(T i).realOperator t (R y : X) - (T i).realOperator t (Ri i (y : X))‖ < ε / 3 := by
    rw [← map_sub]
    have hiy : ‖(R y : X) - Ri i (y : X)‖ < η₁ := by
      simpa [dist_eq_norm, norm_sub_rev, hL₀_sub y] using hi1
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hT_le (norm_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_left hiy hM_pos).trans_eq (by dsimp only [η₁]; field_simp))
  let ψ : ℝ → X := fun u ↦ (T i).realOperator (t - u) (Ri i (S_lim.realOperator u y : X))
  let ψ' : ℝ → X := fun u ↦ (T i).realOperator (t - u)
    ((R (S_lim.realOperator u z) : E₀) - Ri i (S_lim.realOperator u z : X))
  have hψ_cont : ContinuousOn ψ (Icc 0 t) :=
    (T i).continuousOn_realOperator_apply (continuous_sub_left t).continuousOn
      ((Ri i).continuous.comp (E₀.subtypeL.continuous.comp
        (S_lim.continuous_realOperator_apply y))).continuousOn
  have hψ_deriv : ∀ s ∈ Ico (0 : ℝ) t, HasDerivWithinAt ψ (ψ' s) (Ici s) s :=
    fun s hs ↦ hasDerivWithinAt_kato_interpolate_subspace E₀ S_lim (T i) (hM i) hlam₁ hlam₁_mem
      hs.1 hs.2 z
  have hψ'_bound : ∀ s ∈ Ico (0 : ℝ) t, ‖ψ' s‖ ≤ M * η₂ := fun s hs ↦ by
    have hTi_s : ‖(T i).realOperator (t - s)‖ ≤ M := by
      simpa only [zero_mul, Real.exp_zero, mul_one] using
        (hM i).bound (t - s) (sub_nonneg.mpr hs.2.le)
    have hiz : ‖(R (S_lim.realOperator s z) : E₀) - Ri i (S_lim.realOperator s z : X)‖ < η₂ := by
      simpa [dist_eq_norm, norm_sub_rev, hL₀_sub (S_lim.realOperator s z)] using
        hi2 (S_lim.realOperator s z : X) ⟨s, ⟨hs.1, hs.2.le.trans ht.2⟩, rfl⟩
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hTi_s hiz.le (norm_nonneg _) hM_pos.le)
  have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment hψ_cont hψ_deriv hψ'_bound
    t (right_mem_Icc.mpr ht.1)
  simp only [ψ, sub_self, sub_zero, (T i).realOperator_zero_apply, S_lim.realOperator_zero_apply]
    at hmvt
  have hterm2 : ‖(T i).realOperator t (Ri i (y : X)) - Ri i (S_lim.realOperator t y : X)‖ <
      ε / 3 := by
    rw [norm_sub_rev]
    calc ‖Ri i (S_lim.realOperator t y : X) - (T i).realOperator t (Ri i (y : X))‖
        ≤ (M * t) * η₂ := hmvt.trans_eq (by ring)
      _ ≤ (M * r) * η₂ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hM_pos.le) hη₂.le
      _ < (M * r + 1) * η₂ := mul_lt_mul_of_pos_right (lt_add_one _) hη₂
      _ = ε / 3 := by dsimp only [η₂]; field_simp
  have hterm3 : ‖Ri i (S_lim.realOperator t y : X) - (S_lim.realOperator t (R y) : X)‖ <
      ε / 3 := by
    have hcomm_t : S_lim.realOperator t (R y) = R (S_lim.realOperator t y) :=
      DFunLike.congr_fun (S_lim.commute_realOperator_resolvent hlam₁_mem t).eq y
    rw [hcomm_t, ← hL₀_sub (S_lim.realOperator t y)]
    simpa [dist_eq_norm, norm_sub_rev] using hi3 (S_lim.realOperator t y : X) ⟨t, ht, rfl⟩
  rw [dist_eq_norm, norm_sub_rev]
  have htri : ‖(T i).realOperator t (R y : X) - (S_lim.realOperator t (R y) : X)‖ ≤
      ‖(T i).realOperator t (R y : X) - (T i).realOperator t (Ri i (y : X))‖ +
      ‖(T i).realOperator t (Ri i (y : X)) - Ri i (S_lim.realOperator t y : X)‖ +
      ‖Ri i (S_lim.realOperator t y : X) - (S_lim.realOperator t (R y) : X)‖ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (Ri i (S_lim.realOperator t y : X)) _).trans
      (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ ((T i).realOperator t (Ri i (y : X))) _)
        le_rfl)
  linarith

/-- **Idempotent-subspace uniform convergence step of Kurtz's theorem**: if `P : X →L[ℝ] X` is an
idempotent bounded projection, `T i` are uniformly bounded `C₀`-semigroups
`(T i).HasGrowthBound 0 M`, and `R(lam₁, A_i) x → R(lam₁, A_lim) (P x)` strongly for some
`lam₁ > 0` in the resolvent set of `S_lim.generator`, then
`(T i).realOperator t x → S_lim.realOperator t ⟨x, hx⟩` uniformly on `[0, b]` for every
`x ∈ LinearMap.range P.toLinearMap` and `b : ℝ`. -/
theorem tendstoUniformlyOn_kurtz_of_mem_range_of_isIdempotent {X ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {l : Filter ι}
    {T : ι → StronglyContinuousSemigroup X} {M : ℝ} (hM : ∀ i, (T i).HasGrowthBound 0 M)
    {P : X →L[ℝ] X} (hP : P.comp P = P)
    {S_lim : StronglyContinuousSemigroup (LinearMap.range P.toLinearMap)}
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₁_mem : lam₁ ∈ LinearPMap.continuousResolventSet S_lim.generator)
    (hres₁ : ∀ x : X, Tendsto (fun i ↦ LinearPMap.resolvent (T i).generator lam₁ x) l
      (𝓝 ((LinearPMap.resolvent S_lim.generator lam₁
        (P.codRestrict (LinearMap.range P.toLinearMap) (fun y ↦ ⟨y, rfl⟩) x) :
          LinearMap.range P.toLinearMap) : X)))
    {x : X} (hx : x ∈ LinearMap.range P.toLinearMap) (b : ℝ) :
    TendstoUniformlyOn (fun (i : ι) (t : ℝ) ↦ (T i).realOperator t x)
      (fun t : ℝ ↦ (S_lim.realOperator t ⟨x, hx⟩ : X)) l (Icc 0 b) := by
  rcases lt_or_ge b 0 with hb | hb
  · rw [Icc_eq_empty (not_le.mpr hb)]; exact tendstoUniformlyOn_empty
  rcases eq_or_ne l ⊥ with rfl | hl
  · rw [Metric.tendstoUniformlyOn_iff]; intro _ _; simp
  have hl_ne : l.NeBot := ⟨hl⟩
  obtain ⟨i₀, _⟩ := (@Filter.eventually_true ι l).exists
  have hM1 : 1 ≤ M := (hM i₀).one_le
  let E₀ : Submodule ℝ X := LinearMap.range P.toLinearMap
  have hE₀_closed : IsClosed (E₀ : Set X) :=
    isClosed_range_of_isIdempotent hP
  have hE₀_complete : CompleteSpace E₀ := hE₀_closed.completeSpace_coe
  obtain ⟨ω₁, M₁, hb_lim⟩ := S_lim.existsGrowthBound
  let C : ℝ := max M (M₁ * Real.exp (max ω₁ 0 * b))
  have hf_bound : ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) b,
      ‖((T i).realOperator t).comp E₀.subtypeL‖ ≤ C := by
    refine Eventually.of_forall fun i t ht ↦ ?_
    have h1 : ‖(T i).realOperator t‖ ≤ M := by
      simpa only [zero_mul, Real.exp_zero, mul_one] using (hM i).bound t ht.1
    have hsub : ‖E₀.subtypeL‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by simp
    calc ‖((T i).realOperator t).comp E₀.subtypeL‖
        ≤ ‖(T i).realOperator t‖ * ‖E₀.subtypeL‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * 1 := mul_le_mul h1 hsub (norm_nonneg _) (by positivity)
      _ = M := mul_one M
      _ ≤ C := le_max_left _ _
  have hg_bound : ∀ t ∈ Icc (0 : ℝ) b, ‖E₀.subtypeL.comp (S_lim.realOperator t)‖ ≤ C :=
    fun t ht ↦ by
    have h1 : ‖S_lim.realOperator t‖ ≤ M₁ * Real.exp (max ω₁ 0 * b) :=
      hb_lim.norm_le_mul_exp_max_zero_mul_of_le ht.1 ht.2
    have hsub : ‖E₀.subtypeL‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by simp
    calc ‖E₀.subtypeL.comp (S_lim.realOperator t)‖
        ≤ ‖E₀.subtypeL‖ * ‖S_lim.realOperator t‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (M₁ * Real.exp (max ω₁ 0 * b)) := mul_le_mul hsub h1 (norm_nonneg _) zero_le_one
      _ = M₁ * Real.exp (max ω₁ 0 * b) := one_mul _
      _ ≤ C := le_max_right _ _
  have hconv := tendstoUniformlyOn_apply_of_dense_hetero (S_lim.dense_domainPow 2)
    hf_bound hg_bound (fun w hw ↦ ?_) ⟨x, hx⟩
  · simpa using hconv
  · obtain ⟨z, rfl⟩ := exists_resolvent_resolvent_eq_of_mem_domainPow_two S_lim hlam₁_mem hw
    exact tendstoUniformlyOn_kurtz_resolvent_sq hM hM1 hP E₀ rfl S_lim hlam₁ hlam₁_mem hres₁ z b hb

/-- **Kurtz's singular convergence theorem on the limit subspace**: if `S₀.realOperator t x → P x`
as `t → ∞` for every `x : X`, `T i` are uniformly bounded `C₀`-semigroups
`(T i).HasGrowthBound 0 M`, and `R(lam₁, A_i) x → R(lam₁, A_lim) (P x)` strongly for some
`lam₁ > 0` in the resolvent set of `S_lim.generator`, then
`(T i).realOperator t x → S_lim.realOperator t ⟨x, hx⟩` uniformly on `[0, b]` for every
`x ∈ LinearMap.range P.toLinearMap` and `b : ℝ`. -/
theorem tendstoUniformlyOn_kurtz_of_mem_range {X ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {l : Filter ι} {T : ι → StronglyContinuousSemigroup X}
    {M : ℝ} (hM : ∀ i, (T i).HasGrowthBound 0 M) {S₀ : StronglyContinuousSemigroup X}
    {P : X →L[ℝ] X}
    (hS₀_limit : ∀ x : X, Tendsto (fun t : ℝ ↦ S₀.realOperator t x) atTop (𝓝 (P x)))
    {S_lim : StronglyContinuousSemigroup (LinearMap.range P.toLinearMap)}
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₁_mem : lam₁ ∈ LinearPMap.continuousResolventSet S_lim.generator)
    (hres₁ : ∀ x : X, Tendsto (fun i ↦ LinearPMap.resolvent (T i).generator lam₁ x) l
      (𝓝 ((LinearPMap.resolvent S_lim.generator lam₁
        (P.codRestrict (LinearMap.range P.toLinearMap) (fun y ↦ ⟨y, rfl⟩) x) :
          LinearMap.range P.toLinearMap) : X)))
    {x : X} (hx : x ∈ LinearMap.range P.toLinearMap) (b : ℝ) :
    TendstoUniformlyOn (fun (i : ι) (t : ℝ) ↦ (T i).realOperator t x)
      (fun t : ℝ ↦ (S_lim.realOperator t ⟨x, hx⟩ : X)) l (Icc 0 b) :=
  tendstoUniformlyOn_kurtz_of_mem_range_of_isIdempotent hM
    (S₀.isIdempotent_limit_of_tendsto_atTop hS₀_limit) hlam₁ hlam₁_mem hres₁ hx b

/-- **Kurtz's singular convergence theorem**: for uniformly bounded `C₀`-semigroups `T i` on a
real Banach space `X` (`(T i).HasGrowthBound 0 M`) and fast-scale parameters `ε i → 0` along `l`,
assume:
1. `S₀.realOperator t x → P x` as `t → ∞` for every `x : X`,
2. `R(lam₀, ((T i).rescale (ε i)).generator) x → R(lam₀, S₀.generator) x` for some `lam₀ > 0`,
3. `R(lam₁, (T i).generator) x → R(lam₁, S_lim.generator) (P x)` for some `lam₁ > 0` in the
   resolvent set of `S_lim.generator` (where `S_lim` is a `C₀`-semigroup on
   `LinearMap.range P.toLinearMap`).
Then for every `x : X`, `a > 0`, and `b : ℝ`, `(T i).realOperator t x` converges to
`(S_lim.realOperator t ⟨P x, x, rfl⟩ : X)` uniformly for `t ∈ Set.Icc a b` along `l`. -/
theorem tendstoUniformlyOn_kurtz_Icc_pos {X ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {l : Filter ι} {T : ι → StronglyContinuousSemigroup X}
    {M : ℝ} (hM : ∀ i, (T i).HasGrowthBound 0 M) {ε : ι → ℝ≥0}
    (hε_tendsto : Tendsto (fun i ↦ (ε i : ℝ)) l (𝓝 0))
    {S₀ : StronglyContinuousSemigroup X} {P : X →L[ℝ] X}
    (hS₀_limit : ∀ x : X, Tendsto (fun t : ℝ ↦ S₀.realOperator t x) atTop (𝓝 (P x)))
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hres₀ : ∀ x : X, Tendsto (fun i ↦ LinearPMap.resolvent ((T i).rescale (ε i)).generator lam₀ x)
      l (𝓝 (LinearPMap.resolvent S₀.generator lam₀ x)))
    {S_lim : StronglyContinuousSemigroup (LinearMap.range P.toLinearMap)}
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₁_mem : lam₁ ∈ LinearPMap.continuousResolventSet S_lim.generator)
    (hres₁ : ∀ x : X, Tendsto (fun i ↦ LinearPMap.resolvent (T i).generator lam₁ x) l
      (𝓝 ((LinearPMap.resolvent S_lim.generator lam₁
        (P.codRestrict (LinearMap.range P.toLinearMap) (fun y ↦ ⟨y, rfl⟩) x) :
          LinearMap.range P.toLinearMap) : X)))
    (x : X) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    TendstoUniformlyOn (fun (i : ι) (t : ℝ) ↦ (T i).realOperator t x)
      (fun t : ℝ ↦ (S_lim.realOperator t ⟨P x, x, rfl⟩ : X)) l (Icc a b) := by
  rcases lt_or_ge b a with hba | hba
  · rw [Icc_eq_empty (not_le.mpr hba)]; exact tendstoUniformlyOn_empty
  rcases eq_or_ne l ⊥ with rfl | hl
  · rw [Metric.tendstoUniformlyOn_iff]; intro _ _; simp
  have hl_ne : l.NeBot := ⟨hl⟩
  obtain ⟨i₀, _⟩ := (@Filter.eventually_true ι l).exists
  have hM1 : 1 ≤ M := (hM i₀).one_le
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hP : P.comp P = P := S₀.isIdempotent_limit_of_tendsto_atTop hS₀_limit
  let p : X := P x
  let g : X := x - P x
  have hp_mem : p ∈ LinearMap.range P.toLinearMap := ⟨x, rfl⟩
  have hunif_p : TendstoUniformlyOn (fun (i : ι) (t : ℝ) ↦ (T i).realOperator t p)
      (fun t : ℝ ↦ (S_lim.realOperator t ⟨p, hp_mem⟩ : X)) l (Icc a b) :=
    (tendstoUniformlyOn_kurtz_of_mem_range hM hS₀_limit hlam₁ hlam₁_mem hres₁ hp_mem b).mono
      (Icc_subset_Icc_left ha.le)
  have hPg : P g = 0 := by
    dsimp only [g]
    rw [map_sub, show P (P x) = P x from DFunLike.congr_fun hP x, sub_self]
  have hS₀_g : Tendsto (fun t : ℝ ↦ S₀.realOperator t g) atTop (𝓝 0) := by
    simpa only [hPg] using hS₀_limit g
  obtain ⟨M₀, hbS₀⟩ := S₀.exists_hasGrowthBound_zero_of_tendsto_atTop hS₀_limit
  let M' : ℝ := max M M₀
  have hbS₀' : S₀.HasGrowthBound 0 M' := hbS₀.mono_const (le_max_right _ _)
  have hbT_rsc : ∀ i, ((T i).rescale (ε i)).HasGrowthBound 0 M' := fun i ↦ by
    have h1 := ((hM i).rescale (ε i)).mono_const (le_max_left M M₀)
    simpa only [mul_zero] using h1
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hp_err := Metric.tendstoUniformlyOn_iff.mp hunif_p (δ / 2) (by positivity)
  have hS₀_small : ∀ᶠ s : ℝ in atTop, ‖S₀.realOperator s g‖ < δ / (4 * M) := by
    simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hS₀_g (δ / (4 * M)) (by positivity)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (hS₀_small.and (eventually_ge_atTop (0 : ℝ)))
  have hs₀_max : 0 ≤ max 0 s₀ := le_max_left 0 s₀
  obtain ⟨hs₀_norm, -⟩ := hs₀ (max 0 s₀) (le_max_right 0 s₀)
  let s₁ : ℝ≥0 := (max (0 : ℝ) s₀).toNNReal
  have hs₁_coe : (s₁ : ℝ) = max 0 s₀ := Real.coe_toNNReal _ hs₀_max
  have hs₁_norm : ‖S₀ s₁ g‖ < δ / (4 * M) := by
    simpa only [← S₀.realOperator_coe, hs₁_coe] using hs₀_norm
  have hS₀_s₁ := S₀.tendsto_semigroup_of_tendsto_resolvent hbS₀' hbT_rsc hlam₀ hres₀ s₁ g
  have hT_s₁ : ∀ᶠ i in l, ‖((T i).rescale (ε i)) s₁ g‖ < δ / (2 * M) := by
    filter_upwards [Metric.tendsto_nhds.mp hS₀_s₁ (δ / (4 * M)) (by positivity)] with i hi
    have hdiff : ‖((T i).rescale (ε i)) s₁ g - S₀ s₁ g‖ < δ / (4 * M) := by
      simpa only [dist_eq_norm] using hi
    have htri : ‖((T i).rescale (ε i)) s₁ g‖ ≤
        ‖((T i).rescale (ε i)) s₁ g - S₀ s₁ g‖ + ‖S₀ s₁ g‖ := by
      calc ‖((T i).rescale (ε i)) s₁ g‖
          = ‖(((T i).rescale (ε i)) s₁ g - S₀ s₁ g) + S₀ s₁ g‖ := by rw [sub_add_cancel]
        _ ≤ ‖((T i).rescale (ε i)) s₁ g - S₀ s₁ g‖ + ‖S₀ s₁ g‖ := norm_add_le _ _
    have hsum : δ / (4 * M) + δ / (4 * M) = δ / (2 * M) := by ring
    linarith
  have hε_small : ∀ᶠ i in l, (ε i : ℝ) * (s₁ : ℝ) ≤ a := by
    have hmul : Tendsto (fun i ↦ (ε i : ℝ) * (s₁ : ℝ)) l (𝓝 (0 * (s₁ : ℝ))) :=
      hε_tendsto.mul_const (s₁ : ℝ)
    rw [zero_mul] at hmul
    exact (hmul.eventually (gt_mem_nhds ha)).mono fun _ hi ↦ hi.le
  filter_upwards [hp_err, hT_s₁, hε_small] with i hi_p hi_g hi_eps t ht
  have hεs_nn : 0 ≤ (ε i : ℝ) * (s₁ : ℝ) := mul_nonneg (ε i).coe_nonneg s₁.coe_nonneg
  have hts_nn : 0 ≤ t - (ε i : ℝ) * (s₁ : ℝ) := sub_nonneg.mpr (hi_eps.trans ht.1)
  have hTi_g_eq : (T i).realOperator t g =
      (T i).realOperator (t - (ε i : ℝ) * (s₁ : ℝ))
        (((T i).rescale (ε i)) s₁ g) := by
    rw [(T i).rescale_apply_apply (ε i) s₁ g, ← (T i).realOperator_coe (ε i * s₁),
      NNReal.coe_mul, ← (T i).realOperator_add_apply (t - (ε i : ℝ) * (s₁ : ℝ))
        ((ε i : ℝ) * (s₁ : ℝ)) hts_nn hεs_nn,
      sub_add_cancel]
  have hTi_g_norm : ‖(T i).realOperator t g‖ < δ / 2 := by
    rw [hTi_g_eq]
    have hbound : ‖(T i).realOperator (t - (ε i : ℝ) * (s₁ : ℝ))‖ ≤ M := by
      simpa only [zero_mul, Real.exp_zero, mul_one] using (hM i).bound _ hts_nn
    calc ‖(T i).realOperator (t - (ε i : ℝ) * (s₁ : ℝ)) (((T i).rescale (ε i)) s₁ g)‖
        ≤ ‖(T i).realOperator (t - (ε i : ℝ) * (s₁ : ℝ))‖ * ‖((T i).rescale (ε i)) s₁ g‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖((T i).rescale (ε i)) s₁ g‖ :=
          mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
      _ < M * (δ / (2 * M)) := mul_lt_mul_of_pos_left hi_g hM_pos
      _ = δ / 2 := by field_simp
  have hp_dist : ‖(S_lim.realOperator t ⟨p, hp_mem⟩ : X) - (T i).realOperator t p‖ < δ / 2 := by
    simpa only [dist_eq_norm] using hi_p t ht
  rw [dist_eq_norm]
  have hTi_x : (T i).realOperator t x = (T i).realOperator t p + (T i).realOperator t g := by
    rw [← map_add]
    congr 1
    dsimp only [p, g]
    abel
  rw [hTi_x]
  have hsplit : (S_lim.realOperator t ⟨p, hp_mem⟩ : X) -
      ((T i).realOperator t p + (T i).realOperator t g) =
      ((S_lim.realOperator t ⟨p, hp_mem⟩ : X) - (T i).realOperator t p) -
        (T i).realOperator t g := by abel
  rw [hsplit]
  exact (norm_sub_le _ _).trans_lt (by linarith)

/-- **Kurtz's singular convergence theorem with growth bound on the limit semigroup**: replaces
explicit resolvent-set membership `lam₁ ∈ LinearPMap.continuousResolventSet S_lim.generator` by a
growth bound `S_lim.HasGrowthBound ω₁ M₁` with `ω₁ < lam₁`. -/
theorem tendstoUniformlyOn_kurtz_Icc_pos_of_hasGrowthBound {X ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {l : Filter ι}
    {T : ι → StronglyContinuousSemigroup X} {M : ℝ} (hM : ∀ i, (T i).HasGrowthBound 0 M)
    {ε : ι → ℝ≥0} (hε_tendsto : Tendsto (fun i ↦ (ε i : ℝ)) l (𝓝 0))
    {S₀ : StronglyContinuousSemigroup X} {P : X →L[ℝ] X}
    (hS₀_limit : ∀ x : X, Tendsto (fun t : ℝ ↦ S₀.realOperator t x) atTop (𝓝 (P x)))
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hres₀ : ∀ x : X, Tendsto (fun i ↦ LinearPMap.resolvent ((T i).rescale (ε i)).generator lam₀ x)
      l (𝓝 (LinearPMap.resolvent S₀.generator lam₀ x)))
    {S_lim : StronglyContinuousSemigroup (LinearMap.range P.toLinearMap)}
    {ω₁ M₁ lam₁ : ℝ} (hb_lim : S_lim.HasGrowthBound ω₁ M₁) (hω₁ : ω₁ < lam₁)
    (hlam₁ : 0 < lam₁)
    (hres₁ : ∀ x : X, Tendsto (fun i ↦ LinearPMap.resolvent (T i).generator lam₁ x) l
      (𝓝 ((LinearPMap.resolvent S_lim.generator lam₁
        (P.codRestrict (LinearMap.range P.toLinearMap) (fun y ↦ ⟨y, rfl⟩) x) :
          LinearMap.range P.toLinearMap) : X)))
    (x : X) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    TendstoUniformlyOn (fun (i : ι) (t : ℝ) ↦ (T i).realOperator t x)
      (fun t : ℝ ↦ (S_lim.realOperator t ⟨P x, x, rfl⟩ : X)) l (Icc a b) := by
  have hE₀_complete : CompleteSpace (LinearMap.range P.toLinearMap) :=
    (S₀.isClosed_range_limit hS₀_limit).completeSpace_coe
  exact tendstoUniformlyOn_kurtz_Icc_pos hM hε_tendsto hS₀_limit hlam₀ hres₀ hlam₁
    (S_lim.mem_continuousResolventSet_generator hb_lim hω₁) hres₁ x ha b

/-- **Kurtz's singular convergence theorem in generator-scaling form**: states the fast-scale
resolvent convergence directly in terms of `(ε i : ℝ) • (T i).generator` under `∀ᶠ i in l, 0 < ε i`.
-/
theorem tendstoUniformlyOn_kurtz_Icc_pos_of_smul {X ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {l : Filter ι} {T : ι → StronglyContinuousSemigroup X}
    {M : ℝ} (hM : ∀ i, (T i).HasGrowthBound 0 M) {ε : ι → ℝ≥0}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_tendsto : Tendsto (fun i ↦ (ε i : ℝ)) l (𝓝 0))
    {S₀ : StronglyContinuousSemigroup X} {P : X →L[ℝ] X}
    (hS₀_limit : ∀ x : X, Tendsto (fun t : ℝ ↦ S₀.realOperator t x) atTop (𝓝 (P x)))
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hres₀ : ∀ x : X,
      Tendsto (fun i ↦ LinearPMap.resolvent ((ε i : ℝ) • (T i).generator) lam₀ x) l
        (𝓝 (LinearPMap.resolvent S₀.generator lam₀ x)))
    {S_lim : StronglyContinuousSemigroup (LinearMap.range P.toLinearMap)}
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₁_mem : lam₁ ∈ LinearPMap.continuousResolventSet S_lim.generator)
    (hres₁ : ∀ x : X, Tendsto (fun i ↦ LinearPMap.resolvent (T i).generator lam₁ x) l
      (𝓝 ((LinearPMap.resolvent S_lim.generator lam₁
        (P.codRestrict (LinearMap.range P.toLinearMap) (fun y ↦ ⟨y, rfl⟩) x) :
          LinearMap.range P.toLinearMap) : X)))
    (x : X) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    TendstoUniformlyOn (fun (i : ι) (t : ℝ) ↦ (T i).realOperator t x)
      (fun t : ℝ ↦ (S_lim.realOperator t ⟨P x, x, rfl⟩ : X)) l (Icc a b) := by
  have hres₀' : ∀ x : X,
      Tendsto (fun i ↦ LinearPMap.resolvent ((T i).rescale (ε i)).generator lam₀ x) l
        (𝓝 (LinearPMap.resolvent S₀.generator lam₀ x)) := fun x ↦ by
    refine (hres₀ x).congr' ?_
    filter_upwards [hε_pos] with i hi
    rw [(T i).rescale_generator_of_pos hi]
  exact tendstoUniformlyOn_kurtz_Icc_pos hM hε_tendsto hS₀_limit hlam₀ hres₀' hlam₁ hlam₁_mem hres₁
    x ha b

/-- **Kurtz's singular convergence theorem via regular contraction pseudoresolvents**: for
contraction semigroups `T i` whose resolvents converge at `lam₁ > 0` to a regular contraction
pseudoresolvent `R_lim` on `LinearMap.range P.toLinearMap`, there exists a unique contraction
semigroup `S_lim` on `LinearMap.range P.toLinearMap` realizing `R_lim`, and `(T i).realOperator t x`
converges uniformly on `[a, b]` (`a > 0`) to `S_lim.realOperator t ⟨P x, x, rfl⟩`. -/
theorem tendstoUniformlyOn_kurtz_Icc_pos_of_pseudoresolvent {X ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {l : Filter ι}
    {T : ι → ContractionSemigroup X} {ε : ι → ℝ≥0}
    (hε_tendsto : Tendsto (fun i ↦ (ε i : ℝ)) l (𝓝 0))
    {S₀ : StronglyContinuousSemigroup X} {P : X →L[ℝ] X}
    (hS₀_limit : ∀ x : X, Tendsto (fun t : ℝ ↦ S₀.realOperator t x) atTop (𝓝 (P x)))
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hres₀ : ∀ x : X,
      Tendsto (fun i ↦ LinearPMap.resolvent
        ((T i).toStronglyContinuousSemigroup.rescale (ε i)).generator lam₀ x) l
        (𝓝 (LinearPMap.resolvent S₀.generator lam₀ x)))
    {R_lim : ℝ → LinearMap.range P.toLinearMap →L[ℝ] LinearMap.range P.toLinearMap}
    (hR_lim : IsRegularContractionPseudoresolvent R_lim) {lam₁ : ℝ} (hlam₁ : 0 < lam₁)
    (hres₁ : ∀ x : X,
      Tendsto (fun i ↦ LinearPMap.resolvent (T i).toStronglyContinuousSemigroup.generator lam₁ x) l
        (𝓝 ((R_lim lam₁ (P.codRestrict (LinearMap.range P.toLinearMap) (fun y ↦ ⟨y, rfl⟩) x) :
          LinearMap.range P.toLinearMap) : X))) :
    ∃ S_lim : ContractionSemigroup (LinearMap.range P.toLinearMap),
      (∀ lam : ℝ, 0 < lam →
        LinearPMap.resolvent S_lim.toStronglyContinuousSemigroup.generator lam = R_lim lam) ∧
      (∀ (x : X) {a : ℝ}, 0 < a → ∀ b : ℝ,
        TendstoUniformlyOn (fun (i : ι) (t : ℝ) ↦ (T i).realOperator t x)
          (fun t : ℝ ↦ (S_lim.realOperator t ⟨P x, x, rfl⟩ : X)) l (Icc a b)) := by
  have hE₀_complete : CompleteSpace (LinearMap.range P.toLinearMap) :=
    (S₀.isClosed_range_limit hS₀_limit).completeSpace_coe
  obtain ⟨S_lim, hS_res⟩ := hR_lim.exists_contractionSemigroup
  have hres₁' : ∀ x : X,
      Tendsto (fun i ↦ LinearPMap.resolvent (T i).toStronglyContinuousSemigroup.generator lam₁ x) l
        (𝓝 ((LinearPMap.resolvent S_lim.toStronglyContinuousSemigroup.generator lam₁
          (P.codRestrict (LinearMap.range P.toLinearMap) (fun y ↦ ⟨y, rfl⟩) x) :
            LinearMap.range P.toLinearMap) : X)) := fun x ↦ by
    simpa only [hS_res lam₁ hlam₁] using hres₁ x
  refine ⟨S_lim, hS_res, fun x a ha b ↦ ?_⟩
  exact tendstoUniformlyOn_kurtz_Icc_pos (fun i ↦ (T i).hasGrowthBound) hε_tendsto hS₀_limit
    hlam₀ hres₀ hlam₁
    (S_lim.mem_continuousResolventSet_generator hlam₁)
    hres₁' x ha b

/-! ### Section 4: Domain-authentic nontrivial witnesses -/

section Witnesses

private lemma ofBounded_smul_id_apply (c : ℝ) (t : ℝ≥0) (x : ℝ) :
    StronglyContinuousSemigroup.ofBounded (c • ContinuousLinearMap.id ℝ ℝ) t x =
      Real.exp (c * (t : ℝ)) * x := by
  rw [StronglyContinuousSemigroup.ofBounded_apply_apply, smul_smul, mul_comm (t : ℝ) c,
    ContinuousLinearMap.exp_apply_of_apply_eq_smul _ rfl, ← Real.exp_eq_exp_ℝ, smul_eq_mul]

private lemma ofBounded_smul_id_hasGrowthBound_of_nonpos {c : ℝ} (hc : c ≤ 0) :
    (StronglyContinuousSemigroup.ofBounded (c • ContinuousLinearMap.id ℝ ℝ)).HasGrowthBound
      0 1 := by
  refine StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ ?_
  rw [zero_mul, Real.exp_zero, one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [← Real.coe_toNNReal t ht, StronglyContinuousSemigroup.realOperator_coe,
    ofBounded_smul_id_apply, Real.coe_toNNReal t ht, norm_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
  exact mul_le_of_le_one_left (norm_nonneg x)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc ht))

private lemma ofBounded_smul_id_generator_apply (c : ℝ)
    {x : (StronglyContinuousSemigroup.ofBounded (c • ContinuousLinearMap.id ℝ ℝ)).generator.domain}
    : (StronglyContinuousSemigroup.ofBounded (c • ContinuousLinearMap.id ℝ ℝ)).generator x =
      c * (x : ℝ) := by
  have hgen := (LinearPMap.ext_iff.mp
    (StronglyContinuousSemigroup.ofBounded_generator
      (c • ContinuousLinearMap.id ℝ ℝ))).2
      (x := (x : ℝ)) (hf := x.property) (hg := trivial)
  simpa [smul_eq_mul] using hgen

/-- Positive and non-regular witnesses on `ℝ`: `lam ↦ (lam + 1)⁻¹ • id` is a regular contraction
pseudoresolvent generating the contraction semigroup `t ↦ exp (-t) • id` (satisfying
`S 1 1 = exp (-1) ≠ 1`), whereas `lam ↦ 0` is a contraction pseudoresolvent that fails regularity.
-/
theorem exists_regular_and_nonregular_pseudoresolvent :
    ∃ (R₁ R₂ : ℝ → ℝ →L[ℝ] ℝ) (S : ContractionSemigroup ℝ),
      IsRegularContractionPseudoresolvent R₁ ∧
      (∀ lam : ℝ, 0 < lam →
        LinearPMap.resolvent S.toStronglyContinuousSemigroup.generator lam = R₁ lam) ∧
      S 1 1 = Real.exp (-1) ∧
      IsPseudoresolvent R₂ ∧
      (∀ lam : ℝ, 0 < lam → ‖lam • R₂ lam‖ ≤ 1) ∧
      ¬ IsRegularContractionPseudoresolvent R₂ := by
  let R₁ : ℝ → ℝ →L[ℝ] ℝ := fun lam ↦ (lam + 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let R₂ : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ 0
  have hR₁_hilbert : IsPseudoresolvent R₁ := ⟨fun lam mu _ _ ↦ ContinuousLinearMap.ext fun x ↦ by
    simp only [R₁, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, sub_apply, smul_eq_mul]
    have hl : lam + 1 ≠ 0 := by linarith
    have hm : mu + 1 ≠ 0 := by linarith
    field_simp; ring⟩
  have hR₁_norm : ∀ lam : ℝ, 0 < lam → ‖lam • R₁ lam‖ ≤ 1 := fun lam hlam ↦ by
    have hlam1 : 0 < lam + 1 := by linarith
    calc ‖lam • R₁ lam‖
        = ‖(lam * (lam + 1)⁻¹) • ContinuousLinearMap.id ℝ ℝ‖ := by simp [R₁, smul_smul]
      _ = |lam * (lam + 1)⁻¹| * ‖ContinuousLinearMap.id ℝ ℝ‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (lam * (lam + 1)⁻¹) * 1 := by
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)
      _ ≤ 1 := by rw [mul_one, ← div_eq_mul_inv, div_le_one hlam1]; linarith
  have hR₁_tendsto : ∀ x : ℝ, Tendsto (fun lam : ℝ ↦ lam • R₁ lam x) atTop (𝓝 x) := fun x ↦ by
    have hcoeff : Tendsto (fun lam : ℝ ↦ lam * (lam + 1)⁻¹) atTop (𝓝 1) := by
      have hinv : Tendsto (fun lam : ℝ ↦ 1 + lam⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_inv_atTop_zero
      rw [add_zero] at hinv
      have heq : ∀ᶠ lam : ℝ in atTop, (1 + lam⁻¹)⁻¹ = lam * (lam + 1)⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        have hl : lam ≠ 0 := hlam.ne'
        have hl1 : lam + 1 ≠ 0 := by linarith
        field_simp
      simpa only [inv_one] using ((tendsto_inv₀ one_ne_zero).comp hinv).congr' heq
    have hlim := hcoeff.mul_const x
    rw [one_mul] at hlim
    simpa only [R₁, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ← mul_assoc] using hlim
  have hR₁ : IsRegularContractionPseudoresolvent R₁ := ⟨hR₁_hilbert, hR₁_norm, hR₁_tendsto⟩
  obtain ⟨S, hS⟩ := hR₁.exists_contractionSemigroup
  let C₀ : ContractionSemigroup ℝ :=
    { toStronglyContinuousSemigroup :=
        StronglyContinuousSemigroup.ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      contracting := fun t ↦ by
        change ‖StronglyContinuousSemigroup.ofBounded
          ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) t‖ ≤ 1
        rw [← StronglyContinuousSemigroup.realOperator_coe]
        simpa only [zero_mul, Real.exp_zero, mul_one] using
          (ofBounded_smul_id_hasGrowthBound_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)).bound
            (t : ℝ) t.coe_nonneg }
  have hC₀_res : LinearPMap.resolvent C₀.toStronglyContinuousSemigroup.generator 1 = R₁ 1 := by
    refine LinearPMap.resolvent_eq_of_isResolventAt ⟨fun _ ↦ by
      change _ ∈ (StronglyContinuousSemigroup.ofBounded _).generator.domain
      rw [StronglyContinuousSemigroup.generator_domain,
        StronglyContinuousSemigroup.ofBounded_domain_eq_top]
      trivial, fun y ↦ ?_, fun x ↦ ?_⟩
    · change 1 • R₁ 1 y - (StronglyContinuousSemigroup.ofBounded
        ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)).generator ⟨R₁ 1 y, _⟩ = y
      rw [ofBounded_smul_id_generator_apply]
      simp only [R₁, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
    · change R₁ 1 (1 • (x : ℝ) - (StronglyContinuousSemigroup.ofBounded
        ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)).generator x) = (x : ℝ)
      rw [ofBounded_smul_id_generator_apply]
      simp only [R₁, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
  have hSC₀ : S = C₀ :=
    ContractionSemigroup.eq_of_resolvent_eq one_pos ((hS 1 one_pos).trans hC₀_res.symm)
  have hS11 : S 1 1 = Real.exp (-1) := by
    rw [hSC₀]
    change StronglyContinuousSemigroup.ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 1 = _
    rw [ofBounded_smul_id_apply]; norm_num
  have hR₂_hilbert : IsPseudoresolvent R₂ := ⟨fun _ _ _ _ ↦ by ext; simp [R₂]⟩
  have hR₂_norm : ∀ lam : ℝ, 0 < lam → ‖lam • R₂ lam‖ ≤ 1 := fun lam _ ↦ by simp [R₂]
  have hR₂_not_reg : ¬ IsRegularContractionPseudoresolvent R₂ := fun hreg ↦ by
    have h1 := hreg.tendsto_smul_apply (1 : ℝ)
    have h0 : Tendsto (fun lam : ℝ ↦ lam • R₂ lam (1 : ℝ)) atTop (𝓝 (0 : ℝ)) := by simp [R₂]
    have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique h1 h0
    norm_num at h01
  exact ⟨R₁, R₂, S, hR₁, hS, hS11, hR₂_hilbert, hR₂_norm, hR₂_not_reg⟩

/-- Concrete `[Nontrivial]` two-scale singular convergence witness on `ℝ × ℝ`:
`T n t (x, y) = (exp (-t) x, exp (-(n + 1) t) y)` with `ε n = 1 / (n + 1)` relaxes on the fast
scale to `S₀ t (x, y) = (x, exp (-t) y)` and projection `P (x, y) = (x, 0)` onto the proper
nonzero closed subspace `E₀ = ℝ × {0}`, with limit semigroup `S_lim t (x, 0) = (exp (-t) x, 0)`.
Uniform convergence holds on `[0, b]` at `(1, 0) ∈ E₀` and on `[a, b]` (`a > 0`) at `(1, 1) ∉ E₀`,
while uniform convergence on `[0, 1]` fails at `(0, 1) ∉ E₀`, witnessing sharpness of `0 < a`. -/
theorem exists_kurtz_singular_convergence_witness :
    ∃ (T : ℕ → StronglyContinuousSemigroup (ℝ × ℝ))
      (ε : ℕ → ℝ≥0) (S₀ : StronglyContinuousSemigroup (ℝ × ℝ))
      (P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
      (S_lim : StronglyContinuousSemigroup (LinearMap.range P.toLinearMap)),
      ⊥ < LinearMap.range P.toLinearMap ∧
      LinearMap.range P.toLinearMap < ⊤ ∧
      S₀ ≠ StronglyContinuousSemigroup.id (ℝ × ℝ) ∧
      (∀ n, (T n).HasGrowthBound 0 1) ∧
      (∀ n, 0 < ε n) ∧
      Tendsto (fun n ↦ (ε n : ℝ)) atTop (𝓝 0) ∧
      (∀ p : ℝ × ℝ, Tendsto (fun t : ℝ ↦ S₀.realOperator t p) atTop (𝓝 (P p))) ∧
      (∀ (b : ℝ), TendstoUniformlyOn (fun n t ↦ (T n).realOperator t (1, 0))
        (fun t ↦ (S_lim.realOperator t ⟨P (1, 0), (1, 0), rfl⟩ : ℝ × ℝ)) atTop (Icc 0 b)) ∧
      (∀ {a : ℝ}, 0 < a → ∀ b : ℝ,
        TendstoUniformlyOn (fun n t ↦ (T n).realOperator t (1, 1))
          (fun t ↦ (S_lim.realOperator t ⟨P (1, 1), (1, 1), rfl⟩ : ℝ × ℝ)) atTop (Icc a b)) ∧
      ¬ TendstoUniformlyOn (fun n t ↦ (T n).realOperator t (0, 1))
          (fun t ↦ (S_lim.realOperator t ⟨P (0, 1), (0, 1), rfl⟩ : ℝ × ℝ)) atTop (Icc 0 1) := by
  let S₁ : StronglyContinuousSemigroup ℝ :=
    StronglyContinuousSemigroup.ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  let S₂ : ℕ → StronglyContinuousSemigroup ℝ :=
    fun n ↦ StronglyContinuousSemigroup.ofBounded ((-((n : ℝ) + 1)) • ContinuousLinearMap.id ℝ ℝ)
  let T : ℕ → StronglyContinuousSemigroup (ℝ × ℝ) := fun n ↦ S₁.prod (S₂ n)
  let ε : ℕ → ℝ≥0 := fun n ↦ ⟨1 / ((n : ℝ) + 1), by positivity⟩
  let S₀ : StronglyContinuousSemigroup (ℝ × ℝ) := (StronglyContinuousSemigroup.id ℝ).prod S₁
  let P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let E₀ : Submodule ℝ (ℝ × ℝ) := LinearMap.range P.toLinearMap
  have hE₀_mem_iff : ∀ p : ℝ × ℝ, p ∈ E₀ ↔ p.2 = 0 := fun p ↦ by
    simp only [E₀, LinearMap.mem_range, ContinuousLinearMap.coe_coe, P,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ rfl, fun hp2 ↦ ⟨(p.1, 0), Prod.ext rfl hp2.symm⟩⟩
  let S_amb : StronglyContinuousSemigroup (ℝ × ℝ) := S₁.prod (StronglyContinuousSemigroup.id ℝ)
  have hE₀_inv : ∀ t : ℝ≥0, ∀ p ∈ E₀, S_amb t p ∈ E₀ := fun t p hp ↦ by
    rw [hE₀_mem_iff] at hp ⊢; simp [S_amb, hp]
  let S_lim : StronglyContinuousSemigroup E₀ := S_amb.restrict E₀ hE₀_inv
  have hS₁_gb : S₁.HasGrowthBound 0 1 := ofBounded_smul_id_hasGrowthBound_of_nonpos (by norm_num)
  have hS₂_gb : ∀ n, (S₂ n).HasGrowthBound 0 1 := fun n ↦
    ofBounded_smul_id_hasGrowthBound_of_nonpos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hT_gb : ∀ n, (T n).HasGrowthBound 0 1 := fun n ↦ by
    simpa only [max_self] using hS₁_gb.prod (hS₂_gb n)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by change (0 : ℝ) < 1 / ((n : ℝ) + 1); positivity
  have hε_tendsto : Tendsto (fun n ↦ (ε n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ rfl
  have hS₀_limit : ∀ p : ℝ × ℝ, Tendsto (fun t : ℝ ↦ S₀.realOperator t p) atTop (𝓝 (P p)) := by
    intro p
    have h1 : Tendsto (fun t : ℝ ↦ (p.1, Real.exp (-1 * t) * p.2)) atTop (𝓝 (p.1, 0)) := by
      refine tendsto_const_nhds.prodMk_nhds ?_
      simpa only [neg_mul, one_mul, zero_mul] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const p.2)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← Real.coe_toNNReal t ht, StronglyContinuousSemigroup.realOperator_coe,
      StronglyContinuousSemigroup.prod_apply_apply, StronglyContinuousSemigroup.id_apply_apply,
      ofBounded_smul_id_apply, Real.coe_toNNReal t ht]
  have hS₀_gb : S₀.HasGrowthBound 0 1 := by
    simpa only [max_self] using StronglyContinuousSemigroup.id_hasGrowthBound.prod hS₁_gb
  have hres₀ : ∀ p : ℝ × ℝ,
      Tendsto (fun n ↦ LinearPMap.resolvent ((T n).rescale (ε n)).generator 1 p) atTop
        (𝓝 (LinearPMap.resolvent S₀.generator 1 p)) := by
    intro p
    refine S₀.tendsto_resolvent_of_tendsto_semigroup hS₀_gb
      (fun n ↦ by simpa only [mul_zero] using (hT_gb n).rescale (ε n)) ?_
      (by norm_num : (0 : ℝ) < 1) p
    intro t q
    have h_eq : ∀ n : ℕ, ((T n).rescale (ε n)) t q =
        (Real.exp (-((t : ℝ) / ((n : ℝ) + 1))) * q.1, Real.exp (-(t : ℝ)) * q.2) := fun n ↦ by
      rw [StronglyContinuousSemigroup.rescale_apply_apply,
        StronglyContinuousSemigroup.prod_apply_apply,
        ofBounded_smul_id_apply, ofBounded_smul_id_apply]
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      have h1 : (-1 : ℝ) * ((ε n * t : ℝ≥0) : ℝ) = -((t : ℝ) / ((n : ℝ) + 1)) := by
        rw [NNReal.coe_mul]; change (-1 : ℝ) * ((1 / ((n : ℝ) + 1)) * (t : ℝ)) = _; field_simp
      have h2 : (-((n : ℝ) + 1)) * ((ε n * t : ℝ≥0) : ℝ) = -(t : ℝ) := by
        rw [NNReal.coe_mul]
        change (-((n : ℝ) + 1)) * ((1 / ((n : ℝ) + 1)) * (t : ℝ)) = _
        field_simp
      rw [h1, h2]
    have hS₀_q : S₀ t q = (q.1, Real.exp (-(t : ℝ)) * q.2) := by
      rw [StronglyContinuousSemigroup.prod_apply_apply,
        StronglyContinuousSemigroup.id_apply_apply, ofBounded_smul_id_apply, neg_one_mul]
    simp_rw [h_eq, hS₀_q]
    refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
    have harg : Tendsto (fun n : ℕ ↦ -((t : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (t : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((t : ℝ) * 0)) :=
        tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [mul_zero, mul_one_div, neg_zero] using hdiv.neg
    simpa only [Function.comp_apply, Real.exp_zero, one_mul] using
      ((Real.continuous_exp.tendsto 0).comp harg).mul_const q.1
  have hS_lim_gb : S_lim.HasGrowthBound 0 1 :=
    (by simpa only [max_self] using hS₁_gb.prod StronglyContinuousSemigroup.id_hasGrowthBound :
      S_amb.HasGrowthBound 0 1).restrict E₀ hE₀_inv
  have h1_mem_Slim : (1 : ℝ) ∈ LinearPMap.continuousResolventSet S_lim.generator :=
    S_lim.mem_continuousResolventSet_generator hS_lim_gb one_pos
  have hres₁ : ∀ p : ℝ × ℝ,
      Tendsto (fun n ↦ LinearPMap.resolvent (T n).generator 1 p) atTop
        (𝓝 ((LinearPMap.resolvent S_lim.generator 1
          (P.codRestrict E₀ (fun y ↦ ⟨y, rfl⟩) p) : E₀) : ℝ × ℝ)) := by
    intro p
    have hTn_res : ∀ n : ℕ, LinearPMap.resolvent (T n).generator 1 p =
        ((2 : ℝ)⁻¹ * p.1, ((n : ℝ) + 2)⁻¹ * p.2) := fun n ↦ by
      let R_cand : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
        ((2 : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (((n : ℝ) + 2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hR_eval : ∀ q : ℝ × ℝ, R_cand q = ((2 : ℝ)⁻¹ * q.1, ((n : ℝ) + 2)⁻¹ * q.2) :=
        fun _ ↦ rfl
      have hdom : (T n).generator.domain = ⊤ := by
        rw [(T n).generator_domain, StronglyContinuousSemigroup.prod_domain]
        ext q; simp [S₁, S₂]
      have hisRes : LinearPMap.IsResolventAt (T n).generator 1 R_cand := by
        have hgen_eval : ∀ q : (T n).generator.domain,
            (T n).generator q = (-(q : ℝ × ℝ).1, -((n : ℝ) + 1) * (q : ℝ × ℝ).2) := fun q ↦ by
          rw [S₁.prod_generator_apply (S₂ n) q, ofBounded_smul_id_generator_apply,
            ofBounded_smul_id_generator_apply]
          simp
        refine ⟨fun _ ↦ hdom ▸ Submodule.mem_top, fun q ↦ ?_, fun q ↦ ?_⟩
        · change 1 • R_cand q - (T n).generator ⟨R_cand q, _⟩ = q
          rw [hgen_eval ⟨R_cand q, _⟩, hR_eval]
          have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
          ext <;> simp [one_smul]
          · ring
          · field_simp; ring
        · rw [hgen_eval q, hR_eval]
          have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
          ext <;> simp [one_smul]
          · ring
          · field_simp; ring
      rw [LinearPMap.resolvent_eq_of_isResolventAt hisRes, hR_eval]
    have hSlim_res : (LinearPMap.resolvent S_lim.generator 1
        (P.codRestrict E₀ (fun y ↦ ⟨y, rfl⟩) p) : ℝ × ℝ) = ((2 : ℝ)⁻¹ * p.1, 0) := by
      let u : E₀ := P.codRestrict E₀ (fun y ↦ ⟨y, rfl⟩) p
      let q : E₀ := ⟨((2 : ℝ)⁻¹ * p.1, 0), (hE₀_mem_iff _).mpr rfl⟩
      have hE₀_closed : IsClosed (E₀ : Set (ℝ × ℝ)) :=
        StronglyContinuousSemigroup.isClosed_range_limit hS₀_limit
      have hq_dom_amb : (q : ℝ × ℝ) ∈ S_amb.domain := by simp [S_amb, S₁]
      have hq_dom : q ∈ S_lim.generator.domain :=
        S_lim.generator_domain.symm ▸
          (S_amb.mem_restrict_domain_iff E₀ hE₀_inv hE₀_closed q).mpr hq_dom_amb
      have hcoe_gen : (S_lim.generator ⟨q, hq_dom⟩ : ℝ × ℝ) = -(((2 : ℝ)⁻¹ * p.1, 0)) := by
        rw [S_amb.coe_restrict_generator_apply E₀ hE₀_inv,
          S₁.prod_generator_apply (StronglyContinuousSemigroup.id ℝ),
          ofBounded_smul_id_generator_apply]
        have hid : (StronglyContinuousSemigroup.id ℝ).generator ⟨(q : ℝ × ℝ).2, by simp⟩ = 0 := by
          simpa using (LinearPMap.ext_iff.mp StronglyContinuousSemigroup.id_generator_eq_zero).2
            (x := (q : ℝ × ℝ).2) (hf := by simp) (hg := trivial)
        rw [hid]; ext <;> simp [q]
      have h_eq : (1 : ℝ) • q - S_lim.generator ⟨q, hq_dom⟩ = u := by
        apply Subtype.ext
        have hu_coe : (u : ℝ × ℝ) = P p := rfl
        rw [Submodule.coe_sub, Submodule.coe_smul_of_tower, hcoe_gen, hu_coe]
        ext <;> simp [q, P]; ring
      have hback := LinearPMap.resolvent_smul_sub_apply h1_mem_Slim ⟨q, hq_dom⟩
      rw [h_eq] at hback; rw [hback]
    simp_rw [hTn_res, hSlim_res]
    refine Tendsto.prodMk_nhds tendsto_const_nhds ?_
    have hinv2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, one_div]; ring
    simpa only [zero_mul] using hinv2.mul_const p.2
  have hk_range : ∀ b : ℝ, TendstoUniformlyOn (fun n t ↦ (T n).realOperator t (1, 0))
      (fun t ↦ (S_lim.realOperator t ⟨P (1, 0), (1, 0), rfl⟩ : ℝ × ℝ)) atTop (Icc 0 b) :=
    fun b ↦ tendstoUniformlyOn_kurtz_of_mem_range hT_gb hS₀_limit one_pos h1_mem_Slim hres₁
      ⟨(1, 0), by simp [P]⟩ b
  have hk_pos : ∀ {a : ℝ}, 0 < a → ∀ b : ℝ,
      TendstoUniformlyOn (fun n t ↦ (T n).realOperator t (1, 1))
        (fun t ↦ (S_lim.realOperator t ⟨P (1, 1), (1, 1), rfl⟩ : ℝ × ℝ)) atTop (Icc a b) :=
    fun {a} ha b ↦ tendstoUniformlyOn_kurtz_Icc_pos hT_gb hε_tendsto hS₀_limit one_pos hres₀
      one_pos h1_mem_Slim hres₁ (1, 1) ha b
  have hk_not_zero : ¬ TendstoUniformlyOn (fun n t ↦ (T n).realOperator t (0, 1))
      (fun t ↦ (S_lim.realOperator t ⟨P (0, 1), (0, 1), rfl⟩ : ℝ × ℝ)) atTop (Icc 0 1) := by
    intro hunif
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp hunif) (1 / 2) (by norm_num))
    have h0 := hN N le_rfl 0 ⟨le_rfl, zero_le_one⟩
    have hP01 : (⟨P (0, 1), (0, 1), rfl⟩ : E₀) = 0 := Subtype.ext (by simp [P])
    rw [hP01, (T N).realOperator_zero_apply, S_lim.realOperator_zero_apply, Submodule.coe_zero,
      dist_zero_left] at h0
    have hnorm : (1 : ℝ) ≤ ‖((0 : ℝ), (1 : ℝ))‖ := by simp
    linarith
  have hE₀_ne_bot : ⊥ < E₀ := by
    rw [bot_lt_iff_ne_bot, Submodule.ne_bot_iff]
    exact ⟨(1, 0), (hE₀_mem_iff (1, 0)).mpr rfl, by simp⟩
  have hE₀_ne_top : E₀ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop; have hmem : ((0 : ℝ), (1 : ℝ)) ∈ E₀ := htop ▸ trivial
    rw [hE₀_mem_iff] at hmem; norm_num at hmem
  have hS₀_ne_id : S₀ ≠ StronglyContinuousSemigroup.id (ℝ × ℝ) := fun hid ↦ by
    have hval := congrArg (fun U : StronglyContinuousSemigroup (ℝ × ℝ) ↦ (U 1 (0, 1)).2) hid
    rw [StronglyContinuousSemigroup.prod_apply_apply, StronglyContinuousSemigroup.id_apply_apply,
      ofBounded_smul_id_apply] at hval
    norm_num at hval
  exact ⟨T, ε, S₀, P, S_lim, hE₀_ne_bot, hE₀_ne_top, hS₀_ne_id, hT_gb, hε_pos, hε_tendsto,
    hS₀_limit, hk_range, hk_pos, hk_not_zero⟩

end Witnesses

end OperatorSemigroup
end
