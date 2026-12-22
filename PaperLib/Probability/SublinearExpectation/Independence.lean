module

public import PaperLib.Probability.SublinearExpectation.Capacity

/-!
# Nonlinear Distributions, Directional Sublinear Independence, and Peng's Asymmetry Theorem

This module develops Peng's calculus of induced nonlinear distributions, directional sublinear
independence, and finite and countable sequential sublinear independence on the Banach algebra
`Ω →ᵇ ℝ` of bounded continuous observables, proving automatic slice continuity on proper normed
spaces, continuous test-function decoupling via compact box clamping, signed moment factorization,
exact upper second-moment additivity under mean certainty, and Peng's six-state credal asymmetry
theorem for centered observables.

## Main declarations

* `ProbabilityTheory.sublinearDist`, `ProbabilityTheory.HasSameSublinearDist`,
  `ProbabilityTheory.bcfPairComp`, `ProbabilityTheory.bcfSlice`, `ProbabilityTheory.bcfTuple`,
  `ProbabilityTheory.IsSublinearIndep`, `ProbabilityTheory.IsFinSeqSublinearIndep`,
  `ProbabilityTheory.IsSeqSublinearIndep`: induced nonlinear distributions, identical distribution,
  and directional, finite-family sequential, and countable sequential sublinear independence on
  `Ω →ᵇ ℝ`.
* `ProbabilityTheory.IsSublinearExpectation.bcfIteratedSlice`,
  `ProbabilityTheory.IsSublinearExpectation.isSublinearIndep_iff`,
  `ProbabilityTheory.IsSublinearIndep.apply_comp_continuous_pi_of_bdd`,
  `ProbabilityTheory.IsSublinearIndep.apply_comp_continuous_of_bdd`,
  `ProbabilityTheory.IsSublinearIndep.comp_continuous_pi_of_bdd`: proper-space iterated slice
  continuity and continuous test-function decoupling on `(Fin k → ℝ) × ℝ` and `ℝ × ℝ`.
* `ProbabilityTheory.IsSublinearIndep.map_mul_of_nonneg_of_nonneg`,
  `ProbabilityTheory.IsSublinearIndep.map_mul_of_nonneg_of_nonpos`,
  `ProbabilityTheory.IsSublinearIndep.map_mul_eq_zero_of_map_zero`,
  `ProbabilityTheory.IsSublinearIndep.map_add_sq_of_map_zero`: signed moment factorization,
  two-sided zero-mean orthogonality, and exact upper second-moment additivity on `Ω →ᵇ ℝ`.
* `ProbabilityTheory.asymmetryCredalSet`, `ProbabilityTheory.asymmetrySublinearExp`,
  `ProbabilityTheory.asymmetrySublinearExp_eq_bcfUpperExpectation`,
  `ProbabilityTheory.asymmetryX`, `ProbabilityTheory.asymmetryY`,
  `ProbabilityTheory.asymmetryWitnessBCF`, `ProbabilityTheory.exists_isSublinearIndep_and_not_symm`,
  `ProbabilityTheory.exists_not_hasSameSublinearDist`: Peng's finite-space credal asymmetry theorem,
  explicit `0` vs `1 / 2` clamped and unclamped witness evaluations, and non-tautology witness for
  `HasSameSublinearDist`.
-/

public section

open MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Induced nonlinear distributions and directional sublinear independence on `Ω →ᵇ ℝ` -/

section SublinearDist
variable {Ω Ω₁ Ω₂ Ω₃ V W : Type*} [TopologicalSpace Ω] [TopologicalSpace Ω₁]
  [TopologicalSpace Ω₂] [TopologicalSpace Ω₃] [TopologicalSpace V] [TopologicalSpace W]

/-- **Induced nonlinear distribution** `φ ↦ ε (φ.compContinuous X)` of `X : C(Ω, V)` on `V →ᵇ ℝ`. -/
def sublinearDist (ε : (Ω →ᵇ ℝ) → ℝ) (X : C(Ω, V)) (φ : V →ᵇ ℝ) : ℝ :=
  ε (φ.compContinuous X)

/-- Definitional equation unfolding `sublinearDist ε X`. -/
theorem sublinearDist_def (ε : (Ω →ᵇ ℝ) → ℝ) (X : C(Ω, V)) :
    sublinearDist ε X = fun φ : V →ᵇ ℝ ↦ ε (φ.compContinuous X) := by rfl

/-- Evaluation of `sublinearDist ε X` at `φ : V →ᵇ ℝ` as `ε (φ.compContinuous X)`. -/
@[simp, grind =] theorem sublinearDist_apply (ε : (Ω →ᵇ ℝ) → ℝ) (X : C(Ω, V)) (φ : V →ᵇ ℝ) :
    sublinearDist ε X φ = ε (φ.compContinuous X) := by rfl

private noncomputable def compBCFPositiveLinearMap (X : C(Ω, V)) : (V →ᵇ ℝ) →ₚ[ℝ] (Ω →ᵇ ℝ) :=
  PositiveLinearMap.mk₀
    { toFun := fun φ ↦ φ.compContinuous X
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    (fun _ hφ ω ↦ hφ (X ω))

/-- Pulling back a nonlinear expectation on `Ω →ᵇ ℝ` along `X : C(Ω, V)` yields a nonlinear
expectation on `(V →ᵇ ℝ, 1)`. -/
theorem IsNonlinearExpectation.sublinearDist {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsNonlinearExpectation (1 : Ω →ᵇ ℝ) ε) (X : C(Ω, V)) :
    IsNonlinearExpectation (1 : V →ᵇ ℝ) (sublinearDist ε X) :=
  hε.comp_linearMap (compBCFPositiveLinearMap X).toLinearMap
    (OrderHomClass.mono (compBCFPositiveLinearMap X)) (by ext; rfl)

/-- Pulling back a sublinear expectation on `Ω →ᵇ ℝ` along `X : C(Ω, V)` yields a sublinear
expectation on `(V →ᵇ ℝ, 1)`. -/
theorem IsSublinearExpectation.sublinearDist {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) (X : C(Ω, V)) :
    IsSublinearExpectation (1 : V →ᵇ ℝ) (sublinearDist ε X) :=
  hε.comp_positiveLinearMap (compBCFPositiveLinearMap X) (by ext; rfl)

/-- **Identical sublinear distribution** of `X₁ : C(Ω₁, V)` (under `ε₁`) and `X₂ : C(Ω₂, V)`
(under `ε₂`), meaning equality of their induced functionals on `V →ᵇ ℝ`. -/
def HasSameSublinearDist (ε₁ : (Ω₁ →ᵇ ℝ) → ℝ) (X₁ : C(Ω₁, V))
    (ε₂ : (Ω₂ →ᵇ ℝ) → ℝ) (X₂ : C(Ω₂, V)) : Prop :=
  sublinearDist ε₁ X₁ = sublinearDist ε₂ X₂

/-- Definitional equation unfolding `HasSameSublinearDist ε₁ X₁ ε₂ X₂`. -/
theorem hasSameSublinearDist_def (ε₁ : (Ω₁ →ᵇ ℝ) → ℝ) (X₁ : C(Ω₁, V))
    (ε₂ : (Ω₂ →ᵇ ℝ) → ℝ) (X₂ : C(Ω₂, V)) :
    HasSameSublinearDist ε₁ X₁ ε₂ X₂ = (sublinearDist ε₁ X₁ = sublinearDist ε₂ X₂) := by rfl

/-- `HasSameSublinearDist ε₁ X₁ ε₂ X₂` iff `ε₁ (φ.compContinuous X₁) = ε₂ (φ.compContinuous X₂)`
for every `φ : V →ᵇ ℝ`. -/
@[simp, grind =] theorem hasSameSublinearDist_iff {ε₁ : (Ω₁ →ᵇ ℝ) → ℝ} {X₁ : C(Ω₁, V)}
    {ε₂ : (Ω₂ →ᵇ ℝ) → ℝ} {X₂ : C(Ω₂, V)} :
    HasSameSublinearDist ε₁ X₁ ε₂ X₂ ↔
      ∀ φ : V →ᵇ ℝ, ε₁ (φ.compContinuous X₁) = ε₂ (φ.compContinuous X₂) :=
  ⟨fun h φ ↦ congr_fun h φ, fun h ↦ funext h⟩

/-- Reflexivity of `HasSameSublinearDist`. -/
protected theorem HasSameSublinearDist.refl (ε : (Ω →ᵇ ℝ) → ℝ) (X : C(Ω, V)) :
    HasSameSublinearDist ε X ε X := Eq.refl (sublinearDist ε X)

/-- Symmetry of `HasSameSublinearDist`. -/
theorem HasSameSublinearDist.symm {ε₁ : (Ω₁ →ᵇ ℝ) → ℝ} {X₁ : C(Ω₁, V)}
    {ε₂ : (Ω₂ →ᵇ ℝ) → ℝ} {X₂ : C(Ω₂, V)} (h : HasSameSublinearDist ε₁ X₁ ε₂ X₂) :
    HasSameSublinearDist ε₂ X₂ ε₁ X₁ := Eq.symm h

/-- Transitivity of `HasSameSublinearDist`. -/
theorem HasSameSublinearDist.trans {ε₁ : (Ω₁ →ᵇ ℝ) → ℝ} {X₁ : C(Ω₁, V)}
    {ε₂ : (Ω₂ →ᵇ ℝ) → ℝ} {X₂ : C(Ω₂, V)} {ε₃ : (Ω₃ →ᵇ ℝ) → ℝ} {X₃ : C(Ω₃, V)}
    (h₁₂ : HasSameSublinearDist ε₁ X₁ ε₂ X₂) (h₂₃ : HasSameSublinearDist ε₂ X₂ ε₃ X₃) :
    HasSameSublinearDist ε₁ X₁ ε₃ X₃ := Eq.trans h₁₂ h₂₃

/-- Pushforward invariance of `HasSameSublinearDist` along any continuous map `g : C(V, W)`. -/
theorem HasSameSublinearDist.comp_continuous {ε₁ : (Ω₁ →ᵇ ℝ) → ℝ} {X₁ : C(Ω₁, V)}
    {ε₂ : (Ω₂ →ᵇ ℝ) → ℝ} {X₂ : C(Ω₂, V)} (h : HasSameSublinearDist ε₁ X₁ ε₂ X₂) (g : C(V, W)) :
    HasSameSublinearDist ε₁ (g.comp X₁) ε₂ (g.comp X₂) :=
  hasSameSublinearDist_iff.mpr fun ψ ↦
    hasSameSublinearDist_iff.mp h (ψ.compContinuous g)

end SublinearDist

section SublinearIndep
variable {Ω V₁ V₂ W₁ W₂ : Type*} [TopologicalSpace Ω] [TopologicalSpace V₁] [TopologicalSpace V₂]
  [TopologicalSpace W₁] [TopologicalSpace W₂]

/-- Joint bounded continuous composition `ω ↦ φ (X ω, Y ω)` in `Ω →ᵇ ℝ`. -/
def bcfPairComp (φ : (V₁ × V₂) →ᵇ ℝ) (X : C(Ω, V₁)) (Y : C(Ω, V₂)) : Ω →ᵇ ℝ :=
  φ.compContinuous (X.prodMk Y)

/-- Definitional equation unfolding `bcfPairComp φ X Y`. -/
theorem bcfPairComp_def (φ : (V₁ × V₂) →ᵇ ℝ) (X : C(Ω, V₁)) (Y : C(Ω, V₂)) :
    bcfPairComp φ X Y = φ.compContinuous (X.prodMk Y) := by rfl

/-- Pointwise evaluation of `bcfPairComp φ X Y` at `ω : Ω` as `φ (X ω, Y ω)`. -/
@[simp, grind =] theorem bcfPairComp_apply (φ : (V₁ × V₂) →ᵇ ℝ) (X : C(Ω, V₁)) (Y : C(Ω, V₂))
    (ω : Ω) : bcfPairComp φ X Y ω = φ (X ω, Y ω) := by rfl

/-- Frozen-state slice `ω' ↦ φ (x, Y ω')` in `Ω →ᵇ ℝ` at `x : V₁`. -/
def bcfSlice (φ : (V₁ × V₂) →ᵇ ℝ) (Y : C(Ω, V₂)) (x : V₁) : Ω →ᵇ ℝ :=
  φ.compContinuous ((ContinuousMap.const Ω x).prodMk Y)

/-- Definitional equation unfolding `bcfSlice φ Y x`. -/
theorem bcfSlice_def (φ : (V₁ × V₂) →ᵇ ℝ) (Y : C(Ω, V₂)) (x : V₁) :
    bcfSlice φ Y x = φ.compContinuous ((ContinuousMap.const Ω x).prodMk Y) := by rfl

/-- Pointwise evaluation of `bcfSlice φ Y x` at `ω' : Ω` as `φ (x, Y ω')`. -/
@[simp, grind =] theorem bcfSlice_apply (φ : (V₁ × V₂) →ᵇ ℝ) (Y : C(Ω, V₂)) (x : V₁) (ω' : Ω) :
    bcfSlice φ Y x ω' = φ (x, Y ω') := by rfl

/-- **Directional sublinear independence** on `Ω →ᵇ ℝ`: `Y : C(Ω, V₂)` is sublinearly independent
from `X : C(Ω, V₁)` under `ε : (Ω →ᵇ ℝ) → ℝ` if for every `φ : (V₁ × V₂) →ᵇ ℝ`, the slice
expectation map `ω ↦ ε (bcfSlice φ Y (X ω))` belongs to `Ω →ᵇ ℝ` (`∃ ψ : Ω →ᵇ ℝ, ...`) and
`ε (bcfPairComp φ X Y) = ε ψ`. -/
def IsSublinearIndep (ε : (Ω →ᵇ ℝ) → ℝ) (X : C(Ω, V₁)) (Y : C(Ω, V₂)) : Prop :=
  ∀ φ : (V₁ × V₂) →ᵇ ℝ,
    ∃ ψ : Ω →ᵇ ℝ, (∀ ω : Ω, ψ ω = ε (bcfSlice φ Y (X ω))) ∧ ε (bcfPairComp φ X Y) = ε ψ

/-- Definitional equation unfolding `IsSublinearIndep ε X Y`. -/
theorem isSublinearIndep_def (ε : (Ω →ᵇ ℝ) → ℝ) (X : C(Ω, V₁)) (Y : C(Ω, V₂)) :
    IsSublinearIndep ε X Y =
      (∀ φ : (V₁ × V₂) →ᵇ ℝ,
        ∃ ψ : Ω →ᵇ ℝ, (∀ ω : Ω, ψ ω = ε (bcfSlice φ Y (X ω))) ∧ ε (bcfPairComp φ X Y) = ε ψ) := by
  rfl

/-- Characterization of `IsSublinearIndep ε X Y` via bounded continuous slice witnesses `ψ`. -/
@[simp, grind =] theorem isSublinearIndep_iff {ε : (Ω →ᵇ ℝ) → ℝ} {X : C(Ω, V₁)} {Y : C(Ω, V₂)} :
    IsSublinearIndep ε X Y ↔
      ∀ φ : (V₁ × V₂) →ᵇ ℝ,
        ∃ ψ : Ω →ᵇ ℝ, (∀ ω : Ω, ψ ω = ε (bcfSlice φ Y (X ω))) ∧ ε (bcfPairComp φ X Y) = ε ψ := by
  rfl

/-- Any `Y : C(Ω, V₂)` is sublinearly independent from `ContinuousMap.const Ω c` whenever `ε`
preserves constants (`∀ r : ℝ, ε (r • 1) = r`). -/
theorem isSublinearIndep_const_left {ε : (Ω →ᵇ ℝ) → ℝ}
    (hunit : ∀ r : ℝ, ε (r • (1 : Ω →ᵇ ℝ)) = r) (c : V₁) (Y : C(Ω, V₂)) :
    IsSublinearIndep ε (ContinuousMap.const Ω c) Y := fun φ ↦
  ⟨(ε (bcfSlice φ Y c)) • (1 : Ω →ᵇ ℝ), fun _ ↦ by simp, by rw [hunit]; rfl⟩

/-- `ContinuousMap.const Ω c` is sublinearly independent from any `X : C(Ω, V₁)` whenever `ε`
preserves constants (`∀ r : ℝ, ε (r • 1) = r`). -/
theorem isSublinearIndep_const_right {ε : (Ω →ᵇ ℝ) → ℝ}
    (hunit : ∀ r : ℝ, ε (r • (1 : Ω →ᵇ ℝ)) = r) (X : C(Ω, V₁)) (c : V₂) :
    IsSublinearIndep ε X (ContinuousMap.const Ω c) := fun φ ↦ by
  refine ⟨bcfPairComp φ X (ContinuousMap.const Ω c), fun ω ↦ ?_, rfl⟩
  have hslice : bcfSlice φ (ContinuousMap.const Ω c) (X ω) = (φ (X ω, c)) • (1 : Ω →ᵇ ℝ) := by
    ext; simp
  rw [hslice, hunit, bcfPairComp_apply, ContinuousMap.const_apply]

/-- Functoriality of `IsSublinearIndep` under continuous post-compositions `f : C(V₁, W₁)` and
`g : C(V₂, W₂)`. -/
theorem IsSublinearIndep.comp_continuous {ε : (Ω →ᵇ ℝ) → ℝ} {X : C(Ω, V₁)} {Y : C(Ω, V₂)}
    (hind : IsSublinearIndep ε X Y) (f : C(V₁, W₁)) (g : C(V₂, W₂)) :
    IsSublinearIndep ε (f.comp X) (g.comp Y) := fun ψ ↦ by
  let φ : (V₁ × V₂) →ᵇ ℝ :=
    ψ.compContinuous ⟨fun p ↦ (f p.1, g p.2), (f.continuous.comp continuous_fst).prodMk
      (g.continuous.comp continuous_snd)⟩
  obtain ⟨ξ, hξ, heq⟩ := hind φ
  exact ⟨ξ, fun ω ↦ hξ ω, heq⟩

/-- Left continuous post-composition preserves `IsSublinearIndep`. -/
theorem IsSublinearIndep.comp_continuous_left {ε : (Ω →ᵇ ℝ) → ℝ} {X : C(Ω, V₁)} {Y : C(Ω, V₂)}
    (hind : IsSublinearIndep ε X Y) (f : C(V₁, W₁)) :
    IsSublinearIndep ε (f.comp X) Y :=
  hind.comp_continuous f (ContinuousMap.id V₂)

/-- Right continuous post-composition preserves `IsSublinearIndep`. -/
theorem IsSublinearIndep.comp_continuous_right {ε : (Ω →ᵇ ℝ) → ℝ} {X : C(Ω, V₁)} {Y : C(Ω, V₂)}
    (hind : IsSublinearIndep ε X Y) (g : C(V₂, W₂)) :
    IsSublinearIndep ε X (g.comp Y) :=
  hind.comp_continuous (ContinuousMap.id V₁) g

end SublinearIndep

section ProperIteratedSlice
variable {Ω V₁ V₂ : Type*} [TopologicalSpace Ω]
  [SeminormedAddCommGroup V₁] [ProperSpace V₁]
  [SeminormedAddCommGroup V₂] [ProperSpace V₂]

private lemma continuous_eval_slice_proper {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε)
    {f : V₁ × V₂ → ℝ} (hf : Continuous f) (X : Ω →ᵇ V₁) (Y : Ω →ᵇ V₂)
    (slice : V₁ → Ω →ᵇ ℝ) (hslice : ∀ x ω', slice x ω' = f (x, Y ω')) :
    Continuous (fun ω ↦ ε (slice (X ω))) := by
  let K₁ : Set V₁ := Metric.closedBall 0 ‖X‖
  let K₂ : Set V₂ := Metric.closedBall 0 ‖Y‖
  have huc : UniformContinuousOn f (K₁ ×ˢ K₂) :=
    ((isCompact_closedBall 0 ‖X‖).prod
      (isCompact_closedBall 0 ‖Y‖)).uniformContinuousOn_of_continuous hf.continuousOn
  have hcont_K₁ : ContinuousOn slice K₁ := by
    rw [Metric.continuousOn_iff]; intro x₀ hx₀ r hr
    obtain ⟨δ, hδ, hf_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (r / 2) (half_pos hr)
    refine ⟨δ, hδ, fun x hx hdx ↦ ((BoundedContinuousFunction.dist_le (half_pos hr).le).mpr
      fun ω' ↦ ?_).trans_lt (half_lt_self hr)⟩
    have hy : Y ω' ∈ K₂ :=
      Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using Y.norm_coe_le_norm ω')
    rw [hslice, hslice]
    exact (hf_uc (x, Y ω') ⟨hx, hy⟩ (x₀, Y ω') ⟨hx₀, hy⟩
      (by simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hdx)).le
  exact (hε.continuous fun z ω ↦ by simpa using z.apply_le_norm ω).comp
    (hcont_K₁.comp_continuous X.continuous fun ω ↦
      Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using X.norm_coe_le_norm ω))

/-- On proper seminormed target spaces `V₁, V₂` (such as `ℝ` and `Fin k → ℝ`), the iterated slice
observable `ω ↦ ε (bcfSlice φ Y.toContinuousMap (X ω))` automatically belongs to `Ω →ᵇ ℝ` for
every sublinear expectation `ε` on `(Ω →ᵇ ℝ, 1)`. -/
noncomputable def IsSublinearExpectation.bcfIteratedSlice {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) (φ : (V₁ × V₂) →ᵇ ℝ)
    (X : Ω →ᵇ V₁) (Y : Ω →ᵇ V₂) : Ω →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω ↦ ε (bcfSlice φ Y.toContinuousMap (X ω)))
    (continuous_eval_slice_proper hε φ.continuous X Y (bcfSlice φ Y.toContinuousMap) fun _ _ ↦ rfl)
    ‖φ‖
    (fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact (hε.abs_apply_le_norm (fun z ω ↦ by simpa using z.apply_le_norm ω) _).trans
        ((BoundedContinuousFunction.norm_le (norm_nonneg φ)).mpr fun ω' ↦
          φ.norm_coe_le_norm (X ω, Y ω')))

/-- Definitional equation unfolding the coercion of `hε.bcfIteratedSlice φ X Y`. -/
theorem IsSublinearExpectation.bcfIteratedSlice_def {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) (φ : (V₁ × V₂) →ᵇ ℝ)
    (X : Ω →ᵇ V₁) (Y : Ω →ᵇ V₂) :
    (hε.bcfIteratedSlice φ X Y : Ω → ℝ) = fun ω ↦ ε (bcfSlice φ Y.toContinuousMap (X ω)) := by rfl

/-- Pointwise evaluation of `hε.bcfIteratedSlice φ X Y` at `ω : Ω`. -/
@[simp, grind =] theorem IsSublinearExpectation.bcfIteratedSlice_apply {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) (φ : (V₁ × V₂) →ᵇ ℝ)
    (X : Ω →ᵇ V₁) (Y : Ω →ᵇ V₂) (ω : Ω) :
    hε.bcfIteratedSlice φ X Y ω = ε (bcfSlice φ Y.toContinuousMap (X ω)) := by rfl

/-- Witness-free characterization of `IsSublinearIndep` on proper seminormed spaces:
`IsSublinearIndep ε X.toContinuousMap Y.toContinuousMap` holds iff
`∀ φ, ε (bcfPairComp φ X.toContinuousMap Y.toContinuousMap) = ε (hε.bcfIteratedSlice φ X Y)`. -/
theorem IsSublinearExpectation.isSublinearIndep_iff {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) {X : Ω →ᵇ V₁} {Y : Ω →ᵇ V₂} :
    IsSublinearIndep ε X.toContinuousMap Y.toContinuousMap ↔
      ∀ φ : (V₁ × V₂) →ᵇ ℝ,
        ε (bcfPairComp φ X.toContinuousMap Y.toContinuousMap) = ε (hε.bcfIteratedSlice φ X Y) := by
  refine ⟨fun hind φ ↦ ?_, fun h φ ↦ ⟨hε.bcfIteratedSlice φ X Y, fun _ ↦ rfl, h φ⟩⟩
  obtain ⟨ψ, hψ, heq⟩ := hind φ
  have hψ_eq : ψ = hε.bcfIteratedSlice φ X Y := by ext ω; exact hψ ω
  exact heq.trans (congrArg ε hψ_eq)

end ProperIteratedSlice

section SeqSublinearIndep
variable {Ω : Type*} [TopologicalSpace Ω]

/-- Bundled tuple `ω ↦ fun i ↦ X i ω` in `Ω →ᵇ (Fin k → ℝ)` of `k` bounded continuous
observables. -/
noncomputable def bcfTuple {k : ℕ} (X : Fin k → Ω →ᵇ ℝ) : Ω →ᵇ (Fin k → ℝ) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω i ↦ X i ω)
    (continuous_pi fun i ↦ (X i).continuous)
    (∑ i : Fin k, ‖X i‖)
    (fun ω ↦ (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg (X i))).mpr
      fun i ↦ (X i).norm_coe_le_norm ω |>.trans
        (Finset.single_le_sum (fun j _ ↦ norm_nonneg (X j)) (Finset.mem_univ i)))

/-- Definitional equation unfolding the coercion of `bcfTuple X`. -/
theorem bcfTuple_def {k : ℕ} (X : Fin k → Ω →ᵇ ℝ) :
    (bcfTuple X : Ω → Fin k → ℝ) = fun ω i ↦ X i ω := by rfl

/-- Pointwise evaluation of `bcfTuple X` at `ω : Ω` and coordinate `i : Fin k` as `X i ω`. -/
@[simp, grind =] theorem bcfTuple_apply {k : ℕ} (X : Fin k → Ω →ᵇ ℝ) (ω : Ω) (i : Fin k) :
    bcfTuple X ω i = X i ω := by rfl

/-- **Finite-family sequential sublinear independence** of `X : Fin n → Ω →ᵇ ℝ`: for every `k`
with `1 ≤ k` and `k < n`, `X ⟨k, hk⟩` is sublinearly independent from the preceding tuple
`(X 0, …, X (k - 1))`. -/
def IsFinSeqSublinearIndep {n : ℕ} (ε : (Ω →ᵇ ℝ) → ℝ) (X : Fin n → Ω →ᵇ ℝ) : Prop :=
  ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
    IsSublinearIndep ε (bcfTuple fun i : Fin k ↦ X ⟨i.val, i.isLt.trans hk⟩).toContinuousMap
      (X ⟨k, hk⟩).toContinuousMap

/-- Definitional equation unfolding `IsFinSeqSublinearIndep ε X`. -/
theorem isFinSeqSublinearIndep_def {n : ℕ} (ε : (Ω →ᵇ ℝ) → ℝ) (X : Fin n → Ω →ᵇ ℝ) :
    IsFinSeqSublinearIndep ε X =
      (∀ (k : ℕ) (hk : k < n), 1 ≤ k →
        IsSublinearIndep ε (bcfTuple fun i : Fin k ↦ X ⟨i.val, i.isLt.trans hk⟩).toContinuousMap
          (X ⟨k, hk⟩).toContinuousMap) := by rfl

/-- Unfolded predicate characterization of `IsFinSeqSublinearIndep ε X`. -/
@[simp, grind =] theorem isFinSeqSublinearIndep_iff {n : ℕ} {ε : (Ω →ᵇ ℝ) → ℝ}
    {X : Fin n → Ω →ᵇ ℝ} :
    IsFinSeqSublinearIndep ε X ↔
      ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
        IsSublinearIndep ε (bcfTuple fun i : Fin k ↦ X ⟨i.val, i.isLt.trans hk⟩).toContinuousMap
          (X ⟨k, hk⟩).toContinuousMap := by rfl

/-- Restricting a finite sequentially sublinearly independent family to an initial prefix `m ≤ n`
preserves `IsFinSeqSublinearIndep`. -/
theorem IsFinSeqSublinearIndep.take {m n : ℕ} (hmn : m ≤ n) {ε : (Ω →ᵇ ℝ) → ℝ}
    {X : Fin n → Ω →ᵇ ℝ} (hX : IsFinSeqSublinearIndep ε X) :
    IsFinSeqSublinearIndep ε (fun i : Fin m ↦ X ⟨i.val, i.isLt.trans_le hmn⟩) :=
  fun k hk hk1 ↦ hX k (hk.trans_le hmn) hk1

/-- Coordinatewise negation preserves `IsFinSeqSublinearIndep`. -/
theorem IsFinSeqSublinearIndep.neg {n : ℕ} {ε : (Ω →ᵇ ℝ) → ℝ} {X : Fin n → Ω →ᵇ ℝ}
    (hX : IsFinSeqSublinearIndep ε X) : IsFinSeqSublinearIndep ε (fun i ↦ -X i) :=
  fun k hk hk1 ↦ (hX k hk hk1).comp_continuous
    ⟨fun v i ↦ -v i, continuous_pi fun i ↦ continuous_neg.comp (continuous_apply i)⟩
    ⟨Neg.neg, continuous_neg⟩

/-- **Countable sequential sublinear independence** of `X : ℕ → Ω →ᵇ ℝ`: for every `k ≥ 1`, `X k`
is sublinearly independent from `(X 0, …, X (k - 1))`. -/
def IsSeqSublinearIndep (ε : (Ω →ᵇ ℝ) → ℝ) (X : ℕ → Ω →ᵇ ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    IsSublinearIndep ε (bcfTuple fun i : Fin k ↦ X i.val).toContinuousMap (X k).toContinuousMap

/-- Definitional equation unfolding `IsSeqSublinearIndep ε X`. -/
theorem isSeqSublinearIndep_def (ε : (Ω →ᵇ ℝ) → ℝ) (X : ℕ → Ω →ᵇ ℝ) :
    IsSeqSublinearIndep ε X =
      (∀ k : ℕ, 1 ≤ k →
        IsSublinearIndep ε (bcfTuple fun i : Fin k ↦ X i.val).toContinuousMap
          (X k).toContinuousMap) := by rfl

/-- Unfolded predicate characterization of `IsSeqSublinearIndep ε X`. -/
@[simp, grind =] theorem isSeqSublinearIndep_iff {ε : (Ω →ᵇ ℝ) → ℝ} {X : ℕ → Ω →ᵇ ℝ} :
    IsSeqSublinearIndep ε X ↔
      ∀ k : ℕ, 1 ≤ k →
        IsSublinearIndep ε (bcfTuple fun i : Fin k ↦ X i.val).toContinuousMap
          (X k).toContinuousMap := by rfl

/-- Every initial `n`-tuple `(X 0, …, X (n - 1))` of a sequentially sublinearly independent
sequence `X : ℕ → Ω →ᵇ ℝ` satisfies `IsFinSeqSublinearIndep`. -/
theorem IsSeqSublinearIndep.isFinSeqSublinearIndep {ε : (Ω →ᵇ ℝ) → ℝ} {X : ℕ → Ω →ᵇ ℝ}
    (hX : IsSeqSublinearIndep ε X) (n : ℕ) :
    IsFinSeqSublinearIndep ε (fun i : Fin n ↦ X i.val) :=
  fun k _ hk1 ↦ hX k hk1

/-- Coordinatewise negation preserves `IsSeqSublinearIndep`. -/
theorem IsSeqSublinearIndep.neg {ε : (Ω →ᵇ ℝ) → ℝ} {X : ℕ → Ω →ᵇ ℝ}
    (hX : IsSeqSublinearIndep ε X) : IsSeqSublinearIndep ε (fun i ↦ -X i) :=
  fun k hk1 ↦ (hX k hk1).comp_continuous
    ⟨fun v i ↦ -v i, continuous_pi fun i ↦ continuous_neg.comp (continuous_apply i)⟩
    ⟨Neg.neg, continuous_neg⟩

end SeqSublinearIndep

/-! ### 2. Continuous decoupling, moment factorization, and second-moment additivity on `Ω →ᵇ ℝ` -/

section ContinuousDecouplingAndMoments
variable {Ω : Type*} [TopologicalSpace Ω]

private noncomputable def bcfClampPiBox {k : ℕ} (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (f : (Fin k → ℝ) × ℝ → ℝ) (hf : Continuous f) : ((Fin k → ℝ) × ℝ) →ᵇ ℝ :=
  let K : Set ((Fin k → ℝ) × ℝ) :=
    (Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-M) M) ×ˢ Set.Icc (-N) N
  have : CompactSpace K :=
    isCompact_iff_compactSpace.mp ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc)
  let hM' : -M ≤ M := by linarith
  let hN' : -N ≤ N := by linarith
  let g : C((Fin k → ℝ) × ℝ, K) :=
    ⟨fun p ↦ ⟨(fun i ↦ (Set.projIcc (-M) M hM' (p.1 i) : ℝ), (Set.projIcc (-N) N hN' p.2 : ℝ)),
        ⟨fun i _ ↦ (Set.projIcc (-M) M hM' (p.1 i)).property, (Set.projIcc
            (-N) N hN' p.2).property⟩⟩,
      Continuous.subtype_mk
        ((continuous_pi fun i ↦ continuous_subtypeVal.comp
            ((continuous_projIcc (h := hM')).comp
              ((continuous_apply i).comp continuous_fst))).prodMk
          (continuous_subtypeVal.comp ((continuous_projIcc (h := hN')).comp continuous_snd))) _⟩
  (BoundedContinuousFunction.mkOfCompact
    ⟨fun q : K ↦ f q.val, hf.comp continuous_subtypeVal⟩).compContinuous g

private lemma bcfClampPiBox_eq_of_le {k : ℕ} {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    {f : (Fin k → ℝ) × ℝ → ℝ} (hf : Continuous f) {v : Fin k → ℝ} {y : ℝ}
    (hv : ∀ i, |v i| ≤ M) (hy : |y| ≤ N) :
    bcfClampPiBox M N hM hN f hf (v, y) = f (v, y) := by
  change f (fun i ↦ (Set.projIcc (-M) M (by linarith) (v i) : ℝ),
    (Set.projIcc (-N) N (by linarith) y : ℝ)) = f (v, y)
  have hv_eq : (fun i ↦ (Set.projIcc (-M) M (by linarith) (v i) : ℝ)) = v :=
    funext fun i ↦ congrArg Subtype.val (Set.projIcc_of_mem _ (abs_le.mp (hv i)))
  rw [hv_eq, Set.projIcc_of_mem _ (abs_le.mp hy)]

/-- Joint composition `ω ↦ f (X ω, Y ω)` in `Ω →ᵇ ℝ` of a continuous (not necessarily globally
bounded) function `f : V₁ × V₂ → ℝ` with `X : Ω →ᵇ V₁` and `Y : Ω →ᵇ V₂` on proper seminormed
spaces `V₁, V₂`. -/
noncomputable def bcfCompContinuous₂ {V₁ V₂ : Type*}
    [SeminormedAddCommGroup V₁] [ProperSpace V₁]
    [SeminormedAddCommGroup V₂] [ProperSpace V₂]
    (f : V₁ × V₂ → ℝ) (hf : Continuous f) (X : Ω →ᵇ V₁) (Y : Ω →ᵇ V₂) : Ω →ᵇ ℝ :=
  let K : Set (V₁ × V₂) := Metric.closedBall 0 ‖X‖ ×ˢ Metric.closedBall 0 ‖Y‖
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall 0 ‖X‖).prod (isCompact_closedBall 0 ‖Y‖))
  (BoundedContinuousFunction.mkOfCompact
    ⟨fun q : K ↦ f q.val, hf.comp continuous_subtypeVal⟩).compContinuous
    ⟨fun ω ↦ ⟨(X ω, Y ω),
        ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using X.norm_coe_le_norm ω),
         Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using Y.norm_coe_le_norm ω)⟩⟩,
      (X.continuous.prodMk Y.continuous).subtype_mk _⟩

/-- Definitional equation unfolding the coercion of `bcfCompContinuous₂ f hf X Y`. -/
theorem bcfCompContinuous₂_def {V₁ V₂ : Type*}
    [SeminormedAddCommGroup V₁] [ProperSpace V₁]
    [SeminormedAddCommGroup V₂] [ProperSpace V₂]
    (f : V₁ × V₂ → ℝ) (hf : Continuous f) (X : Ω →ᵇ V₁) (Y : Ω →ᵇ V₂) :
    (bcfCompContinuous₂ f hf X Y : Ω → ℝ) = fun ω ↦ f (X ω, Y ω) := by rfl

/-- Pointwise evaluation of `bcfCompContinuous₂ f hf X Y` at `ω : Ω` as `f (X ω, Y ω)`. -/
@[simp, grind =] theorem bcfCompContinuous₂_apply {V₁ V₂ : Type*}
    [SeminormedAddCommGroup V₁] [ProperSpace V₁]
    [SeminormedAddCommGroup V₂] [ProperSpace V₂]
    (f : V₁ × V₂ → ℝ) (hf : Continuous f) (X : Ω →ᵇ V₁) (Y : Ω →ᵇ V₂) (ω : Ω) :
    bcfCompContinuous₂ f hf X Y ω = f (X ω, Y ω) := by rfl

/-- Frozen-state slice `ω' ↦ f (x, Y ω')` in `Ω →ᵇ ℝ` of a continuous `f : V₁ × V₂ → ℝ` along
`Y : Ω →ᵇ V₂` on a proper seminormed space `V₂`. -/
noncomputable def bcfSliceContinuous {V₁ V₂ : Type*} [TopologicalSpace V₁]
    [SeminormedAddCommGroup V₂] [ProperSpace V₂]
    (f : V₁ × V₂ → ℝ) (hf : Continuous f) (Y : Ω →ᵇ V₂) (x : V₁) : Ω →ᵇ ℝ :=
  let K₂ : Set V₂ := Metric.closedBall 0 ‖Y‖
  have : CompactSpace K₂ := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 ‖Y‖)
  (BoundedContinuousFunction.mkOfCompact
    ⟨fun q : K₂ ↦ f (x, q.val),
      hf.comp (continuous_const.prodMk continuous_subtypeVal)⟩).compContinuous
    ⟨fun ω' ↦ ⟨Y ω', Metric.mem_closedBall.mpr
        (by simpa [dist_zero_right] using Y.norm_coe_le_norm ω')⟩,
      Y.continuous.subtype_mk _⟩

/-- Definitional equation unfolding the coercion of `bcfSliceContinuous f hf Y x`. -/
theorem bcfSliceContinuous_def {V₁ V₂ : Type*} [TopologicalSpace V₁]
    [SeminormedAddCommGroup V₂] [ProperSpace V₂]
    (f : V₁ × V₂ → ℝ) (hf : Continuous f) (Y : Ω →ᵇ V₂) (x : V₁) :
    (bcfSliceContinuous f hf Y x : Ω → ℝ) = fun ω' ↦ f (x, Y ω') := by rfl

/-- Pointwise evaluation of `bcfSliceContinuous f hf Y x` at `ω' : Ω` as `f (x, Y ω')`. -/
@[simp, grind =] theorem bcfSliceContinuous_apply {V₁ V₂ : Type*} [TopologicalSpace V₁]
    [SeminormedAddCommGroup V₂] [ProperSpace V₂]
    (f : V₁ × V₂ → ℝ) (hf : Continuous f) (Y : Ω →ᵇ V₂) (x : V₁) (ω' : Ω) :
    bcfSliceContinuous f hf Y x ω' = f (x, Y ω') := by rfl

/-- Iterated slice observable `ω ↦ ε (bcfSliceContinuous f hf Y (X ω))` in `Ω →ᵇ ℝ` for any
continuous `f : V₁ × V₂ → ℝ` on proper seminormed spaces `V₁, V₂`. -/
noncomputable def IsSublinearExpectation.bcfIteratedSliceContinuous {V₁ V₂ : Type*}
    [SeminormedAddCommGroup V₁] [ProperSpace V₁] [SeminormedAddCommGroup V₂] [ProperSpace V₂]
    {ε : (Ω →ᵇ ℝ) → ℝ} (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε)
    (f : V₁ × V₂ → ℝ) (hf : Continuous f) (X : Ω →ᵇ V₁) (Y : Ω →ᵇ V₂) : Ω →ᵇ ℝ :=
  let K : Set (V₁ × V₂) := Metric.closedBall 0 ‖X‖ ×ˢ Metric.closedBall 0 ‖Y‖
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall 0 ‖X‖).prod (isCompact_closedBall 0 ‖Y‖))
  let fK : K →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun q : K ↦ f q.val, hf.comp continuous_subtypeVal⟩
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω ↦ ε (bcfSliceContinuous f hf Y (X ω)))
    (continuous_eval_slice_proper hε hf X Y (bcfSliceContinuous f hf Y) fun _ _ ↦ rfl) ‖fK‖
    (fun ω ↦ by
      rw [Real.norm_eq_abs]
      refine (hε.abs_apply_le_norm (fun z ω ↦ by simpa using z.apply_le_norm ω) _).trans
        ((BoundedContinuousFunction.norm_le (norm_nonneg fK)).mpr fun ω' ↦
          fK.norm_coe_le_norm ⟨(X ω, Y ω'),
            ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using X.norm_coe_le_norm ω),
             Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using Y.norm_coe_le_norm ω')⟩⟩))

/-- Definitional equation unfolding the coercion of `hε.bcfIteratedSliceContinuous f hf X Y`. -/
theorem IsSublinearExpectation.bcfIteratedSliceContinuous_def {V₁ V₂ : Type*}
    [SeminormedAddCommGroup V₁] [ProperSpace V₁]
    [SeminormedAddCommGroup V₂] [ProperSpace V₂]
    {ε : (Ω →ᵇ ℝ) → ℝ} (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε)
    (f : V₁ × V₂ → ℝ) (hf : Continuous f) (X : Ω →ᵇ V₁) (Y : Ω →ᵇ V₂) :
    (hε.bcfIteratedSliceContinuous f hf X Y : Ω → ℝ) =
      fun ω ↦ ε (bcfSliceContinuous f hf Y (X ω)) := by rfl

/-- Pointwise evaluation of `hε.bcfIteratedSliceContinuous f hf X Y` at `ω : Ω`. -/
@[simp, grind =] theorem IsSublinearExpectation.bcfIteratedSliceContinuous_apply {V₁ V₂ : Type*}
    [SeminormedAddCommGroup V₁] [ProperSpace V₁]
    [SeminormedAddCommGroup V₂] [ProperSpace V₂]
    {ε : (Ω →ᵇ ℝ) → ℝ} (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε)
    (f : V₁ × V₂ → ℝ) (hf : Continuous f) (X : Ω →ᵇ V₁) (Y : Ω →ᵇ V₂) (ω : Ω) :
    hε.bcfIteratedSliceContinuous f hf X Y ω = ε (bcfSliceContinuous f hf Y (X ω)) := by rfl

/-- **Vector continuous test-function decoupling** on `Ω →ᵇ ℝ`: if `X : Ω →ᵇ (Fin k → ℝ)` and
`Y : Ω →ᵇ ℝ` satisfy `IsSublinearIndep ε X.toContinuousMap Y.toContinuousMap`, then decoupling
holds for every continuous `f : (Fin k → ℝ) × ℝ → ℝ`. -/
theorem IsSublinearIndep.apply_comp_continuous_pi_of_bdd {k : ℕ} {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) {X : Ω →ᵇ (Fin k → ℝ)} {Y : Ω →ᵇ ℝ}
    (hind : IsSublinearIndep ε X.toContinuousMap Y.toContinuousMap)
    {f : (Fin k → ℝ) × ℝ → ℝ} (hf : Continuous f) :
    ε (bcfCompContinuous₂ f hf X Y) = ε (hε.bcfIteratedSliceContinuous f hf X Y) := by
  let φ : ((Fin k → ℝ) × ℝ) →ᵇ ℝ :=
    bcfClampPiBox ‖X‖ ‖Y‖ (norm_nonneg X) (norm_nonneg Y) f hf
  have hX_le : ∀ ω i, |X ω i| ≤ ‖X‖ := fun ω i ↦ by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (X ω) i).trans (X.norm_coe_le_norm ω)
  have hY_le : ∀ ω', |Y ω'| ≤ ‖Y‖ := fun ω' ↦ by
    simpa [Real.norm_eq_abs] using Y.norm_coe_le_norm ω'
  have hlhs : bcfCompContinuous₂ f hf X Y = bcfPairComp φ X.toContinuousMap Y.toContinuousMap := by
    ext ω
    exact (bcfClampPiBox_eq_of_le (norm_nonneg X) (norm_nonneg Y) hf (hX_le ω) (hY_le ω)).symm
  have hrhs : hε.bcfIteratedSliceContinuous f hf X Y = hε.bcfIteratedSlice φ X Y := by
    ext ω
    simp only [IsSublinearExpectation.bcfIteratedSliceContinuous_apply,
      IsSublinearExpectation.bcfIteratedSlice_apply]
    congr 1; ext ω'
    exact (bcfClampPiBox_eq_of_le (norm_nonneg X) (norm_nonneg Y) hf (hX_le ω) (hY_le ω')).symm
  rw [hlhs, hrhs, hε.isSublinearIndep_iff.mp hind φ]

/-- **Continuous test-function decoupling** for `X, Y : Ω →ᵇ ℝ` when `Y` is sublinearly
independent from `X`. -/
theorem IsSublinearIndep.apply_comp_continuous_of_bdd {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) {X Y : Ω →ᵇ ℝ}
    (hind : IsSublinearIndep ε X.toContinuousMap Y.toContinuousMap)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ε (bcfCompContinuous₂ f hf X Y) = ε (hε.bcfIteratedSliceContinuous f hf X Y) := by
  let X₁ : Ω →ᵇ (Fin 1 → ℝ) := bcfTuple fun _ : Fin 1 ↦ X
  have hind₁ : IsSublinearIndep ε X₁.toContinuousMap Y.toContinuousMap :=
    hind.comp_continuous_left ⟨fun v _ ↦ v, continuous_pi fun _ ↦ continuous_id⟩
  let f₁ : (Fin 1 → ℝ) × ℝ → ℝ := fun p ↦ f (p.1 0, p.2)
  have hf₁ : Continuous f₁ :=
    hf.comp (((continuous_apply 0).comp continuous_fst).prodMk continuous_snd)
  have hdec := hind₁.apply_comp_continuous_pi_of_bdd hε hf₁
  have hlhs : bcfCompContinuous₂ f hf X Y = bcfCompContinuous₂ f₁ hf₁ X₁ Y := by ext; rfl
  have hrhs : hε.bcfIteratedSliceContinuous f hf X Y =
      hε.bcfIteratedSliceContinuous f₁ hf₁ X₁ Y := by
    ext ω
    simp only [IsSublinearExpectation.bcfIteratedSliceContinuous_apply]
    congr 1
  rw [hlhs, hrhs, hdec]

/-- Post-composing `X : Ω →ᵇ (Fin k → ℝ)` with any continuous function `h : (Fin k → ℝ) → ℝ`
produces a bounded continuous observable in `Ω →ᵇ ℝ` from which `Y` remains sublinearly
independent. -/
theorem IsSublinearIndep.comp_continuous_pi_of_bdd {k : ℕ} {ε : (Ω →ᵇ ℝ) → ℝ}
    {X : Ω →ᵇ (Fin k → ℝ)} {Y : Ω →ᵇ ℝ}
    (hind : IsSublinearIndep ε X.toContinuousMap Y.toContinuousMap)
    {h : (Fin k → ℝ) → ℝ} (hh : Continuous h) :
    IsSublinearIndep ε
      (bcfCompContinuous₂ (fun p : (Fin k → ℝ) × ℝ ↦ h p.1)
        (hh.comp continuous_fst) X 0).toContinuousMap
      Y.toContinuousMap :=
  hind.comp_continuous_left ⟨h, hh⟩

/-- **Nonnegative moment factorization** on `Ω →ᵇ ℝ`: if `0 ≤ X`, `Y` is sublinearly independent
from `X`, and `0 ≤ ε Y`, then `ε (X * Y) = ε X * ε Y`. -/
theorem IsSublinearIndep.map_mul_of_nonneg_of_nonneg {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) {X Y : Ω →ᵇ ℝ}
    (hind : IsSublinearIndep ε X.toContinuousMap Y.toContinuousMap)
    (hX_nonneg : 0 ≤ X) (hY_mean : 0 ≤ ε Y) :
    ε (X * Y) = ε X * ε Y := by
  have hdec := hind.apply_comp_continuous_of_bdd hε
    (continuous_mul : Continuous fun p : ℝ × ℝ ↦ p.1 * p.2)
  have hlhs : X * Y = bcfCompContinuous₂ (fun p : ℝ × ℝ ↦ p.1 * p.2) continuous_mul X Y := by
    ext; rfl
  have hslice : hε.bcfIteratedSliceContinuous (fun p : ℝ × ℝ ↦ p.1 * p.2) continuous_mul X Y =
      (ε Y) • X := by
    ext ω
    have hsm : bcfSliceContinuous (fun p : ℝ × ℝ ↦ p.1 * p.2) continuous_mul Y (X ω) =
        (X ω) • Y := by ext; rfl
    rw [IsSublinearExpectation.bcfIteratedSliceContinuous_apply, hsm,
      hε.map_smul_of_nonneg (c := X ω) (hX_nonneg ω) Y, smul_apply, smul_eq_mul,
      mul_comm]
  rw [hlhs, hdec, hslice, hε.map_smul_of_nonneg hY_mean X, mul_comm]

/-- **Signed moment factorization** when `ε Y ≤ 0`: if `0 ≤ X` and `Y` is sublinearly independent
from `X`, then `ε (X * Y) = lowerExpectation ε X * ε Y`. -/
theorem IsSublinearIndep.map_mul_of_nonneg_of_nonpos {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) {X Y : Ω →ᵇ ℝ}
    (hind : IsSublinearIndep ε X.toContinuousMap Y.toContinuousMap)
    (hX_nonneg : 0 ≤ X) (hY_mean : ε Y ≤ 0) :
    ε (X * Y) = lowerExpectation ε X * ε Y := by
  have hdec := hind.apply_comp_continuous_of_bdd hε
    (continuous_mul : Continuous fun p : ℝ × ℝ ↦ p.1 * p.2)
  have hlhs : X * Y = bcfCompContinuous₂ (fun p : ℝ × ℝ ↦ p.1 * p.2) continuous_mul X Y := by
    ext; rfl
  have hslice : hε.bcfIteratedSliceContinuous (fun p : ℝ × ℝ ↦ p.1 * p.2) continuous_mul X Y =
      (-ε Y) • (-X) := by
    ext ω
    have hsm : bcfSliceContinuous (fun p : ℝ × ℝ ↦ p.1 * p.2) continuous_mul Y (X ω) =
        (X ω) • Y := by ext; rfl
    rw [IsSublinearExpectation.bcfIteratedSliceContinuous_apply, hsm,
      hε.map_smul_of_nonneg (c := X ω) (hX_nonneg ω) Y, smul_apply,
      neg_apply, smul_eq_mul]
    ring
  rw [hlhs, hdec, hslice, hε.map_smul_of_nonneg (neg_nonneg.mpr hY_mean) (-X),
    lowerExpectation_apply]
  ring

/-- **Zero-mean orthogonality** (`ε (X * Y) = 0`) on `Ω →ᵇ ℝ` when `Y` is sublinearly independent
from `X` and `ε Y = ε (-Y) = 0`. -/
theorem IsSublinearIndep.map_mul_eq_zero_of_map_zero {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) {X Y : Ω →ᵇ ℝ}
    (hind : IsSublinearIndep ε X.toContinuousMap Y.toContinuousMap)
    (hY_pos : ε Y = 0) (hY_neg : ε (-Y) = 0) :
    ε (X * Y) = 0 := by
  have hcert : ε (-Y) = -ε Y := by rw [hY_neg, hY_pos, neg_zero]
  have hdec := hind.apply_comp_continuous_of_bdd hε
    (continuous_mul : Continuous fun p : ℝ × ℝ ↦ p.1 * p.2)
  have hlhs : X * Y = bcfCompContinuous₂ (fun p : ℝ × ℝ ↦ p.1 * p.2) continuous_mul X Y := by
    ext; rfl
  have hslice : hε.bcfIteratedSliceContinuous (fun p : ℝ × ℝ ↦ p.1 * p.2) continuous_mul X Y =
      0 := by
    ext ω
    have hsm : bcfSliceContinuous (fun p : ℝ × ℝ ↦ p.1 * p.2) continuous_mul Y (X ω) =
        (X ω) • Y := by ext; rfl
    rw [IsSublinearExpectation.bcfIteratedSliceContinuous_apply, hsm,
      hε.map_smul_of_map_neg hcert (X ω), hY_pos, mul_zero]
    rfl
  rw [hlhs, hdec, hslice, hε.map_zero]

/-- **Negated zero-mean orthogonality** (`ε (-(X * Y)) = 0`) on `Ω →ᵇ ℝ` when `Y` is sublinearly
independent from `X` and `ε Y = ε (-Y) = 0`. -/
theorem IsSublinearIndep.map_neg_mul_eq_zero_of_map_zero {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) {X Y : Ω →ᵇ ℝ}
    (hind : IsSublinearIndep ε X.toContinuousMap Y.toContinuousMap)
    (hY_pos : ε Y = 0) (hY_neg : ε (-Y) = 0) :
    ε (-(X * Y)) = 0 := by
  have hneg : -(X * Y) = (-X) * Y := by ext; simp
  rw [hneg]
  exact (hind.comp_continuous_left ⟨Neg.neg, continuous_neg⟩).map_mul_eq_zero_of_map_zero hε
    hY_pos hY_neg

/-- **Exact upper second-moment additivity** on `Ω →ᵇ ℝ`: if `Y` is sublinearly independent from
`X` and `ε Y = ε (-Y) = 0`, then `ε ((X + Y) ^ 2) = ε (X ^ 2) + ε (Y ^ 2)`. -/
theorem IsSublinearIndep.map_add_sq_of_map_zero {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) {X Y : Ω →ᵇ ℝ}
    (hind : IsSublinearIndep ε X.toContinuousMap Y.toContinuousMap)
    (hY_pos : ε Y = 0) (hY_neg : ε (-Y) = 0) :
    ε ((X + Y) ^ 2) = ε (X ^ 2) + ε (Y ^ 2) := by
  have hcert : ε (-Y) = -ε Y := by rw [hY_neg, hY_pos, neg_zero]
  let fsq : ℝ × ℝ → ℝ := fun p ↦ (p.1 + p.2) ^ 2
  have hfsq : Continuous fsq := (continuous_fst.add continuous_snd).pow 2
  have hdec := hind.apply_comp_continuous_of_bdd hε hfsq
  have hlhs : (X + Y) ^ 2 = bcfCompContinuous₂ fsq hfsq X Y := by ext; rfl
  have hslice : hε.bcfIteratedSliceContinuous fsq hfsq X Y =
      X ^ 2 + (ε (Y ^ 2)) • (1 : Ω →ᵇ ℝ) := by
    ext ω
    rw [IsSublinearExpectation.bcfIteratedSliceContinuous_apply]
    have hexp : bcfSliceContinuous fsq hfsq Y (X ω) =
        (Y ^ 2 + (X ω ^ 2) • (1 : Ω →ᵇ ℝ)) + (2 * X ω) • Y := by
      ext ω'; simp [fsq]; ring
    rw [hexp, hε.map_add_smul_of_map_neg hcert _ (2 * X ω), hY_pos, mul_zero, add_zero,
      hε.map_add_smul _ (X ω ^ 2)]
    simp [add_comm]
  rw [hlhs, hdec, hslice, hε.map_add_smul]

end ContinuousDecouplingAndMoments

/-! ### 3. Peng's finite-space credal asymmetry theorem on `(Fin 3 × Fin 2) →ᵇ ℝ` -/

section PengAsymmetryCounterexample

/-- First coordinate observable on `Fin 3 × Fin 2` in `(Fin 3 × Fin 2) →ᵇ ℝ` taking values
`-1, 0, 1`. -/
def asymmetryX : (Fin 3 × Fin 2) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω : Fin 3 × Fin 2 ↦ match ω.1 with | 0 => -1 | 1 => 0 | 2 => 1)
    continuous_of_discreteTopology 1
    (fun ⟨i, _⟩ ↦ by fin_cases i <;> norm_num)

/-- Definitional equation unfolding the coercion of `asymmetryX`. -/
theorem asymmetryX_def :
    (asymmetryX : Fin 3 × Fin 2 → ℝ) =
      fun ω ↦ match ω.1 with | 0 => -1 | 1 => 0 | 2 => 1 := by rfl

/-- Pointwise evaluation of `asymmetryX` at `ω : Fin 3 × Fin 2`. -/
@[simp, grind =] theorem asymmetryX_apply (ω : Fin 3 × Fin 2) :
    asymmetryX ω = match ω.1 with | 0 => -1 | 1 => 0 | 2 => 1 := by rfl

/-- Second coordinate observable on `Fin 3 × Fin 2` in `(Fin 3 × Fin 2) →ᵇ ℝ` taking values
`-1, 1`. -/
def asymmetryY : (Fin 3 × Fin 2) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω : Fin 3 × Fin 2 ↦ match ω.2 with | 0 => -1 | 1 => 1)
    continuous_of_discreteTopology 1
    (fun ⟨_, j⟩ ↦ by fin_cases j <;> norm_num)

/-- Definitional equation unfolding the coercion of `asymmetryY`. -/
theorem asymmetryY_def :
    (asymmetryY : Fin 3 × Fin 2 → ℝ) =
      fun ω ↦ match ω.2 with | 0 => -1 | 1 => 1 := by rfl

/-- Pointwise evaluation of `asymmetryY` at `ω : Fin 3 × Fin 2`. -/
@[simp, grind =] theorem asymmetryY_apply (ω : Fin 3 × Fin 2) :
    asymmetryY ω = match ω.2 with | 0 => -1 | 1 => 1 := by rfl

/-- Marginal Dirac measure `P₀ = δ_1` (corresponding to value `0` of `asymmetryX`) on `Fin 3`. -/
noncomputable def asymmetryMeasureP0 : Measure (Fin 3) :=
  Measure.dirac 1

/-- Definitional equation unfolding `asymmetryMeasureP0` as `Measure.dirac 1`. -/
theorem asymmetryMeasureP0_def : asymmetryMeasureP0 = Measure.dirac 1 := by rfl

/-- Evaluation of `asymmetryMeasureP0` on a set `s : Set (Fin 3)`. -/
@[simp, grind =] theorem asymmetryMeasureP0_apply (s : Set (Fin 3)) :
    asymmetryMeasureP0 s = (Measure.dirac 1 : Measure (Fin 3)) s := by rfl

/-- Symmetric two-point marginal `P₁ = (1/2) δ_0 + (1/2) δ_2` (values `±1` of `asymmetryX`) on
`Fin 3`. -/
noncomputable def asymmetryMeasureP1 : Measure (Fin 3) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

/-- Definitional equation unfolding `asymmetryMeasureP1` as an equal mixture of `δ_0` and `δ_2`. -/
theorem asymmetryMeasureP1_def :
    asymmetryMeasureP1 = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2 := by
  rfl

/-- Evaluation of `asymmetryMeasureP1` on a set `s : Set (Fin 3)`. -/
@[simp, grind =] theorem asymmetryMeasureP1_apply (s : Set (Fin 3)) :
    asymmetryMeasureP1 s =
      (1 / 2 : ℝ≥0∞) * (Measure.dirac 0 : Measure (Fin 3)) s +
      (1 / 2 : ℝ≥0∞) * (Measure.dirac 2 : Measure (Fin 3)) s := by
  simp [asymmetryMeasureP1_def]

/-- Symmetric Rademacher marginal `Q = (1/2) δ_0 + (1/2) δ_1` (values `±1` of `asymmetryY`) on
`Fin 2`. -/
noncomputable def asymmetryMeasureQ : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

/-- Definitional equation unfolding `asymmetryMeasureQ` as an equal mixture of `δ_0` and `δ_1`. -/
theorem asymmetryMeasureQ_def :
    asymmetryMeasureQ = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by
  rfl

/-- Evaluation of `asymmetryMeasureQ` on a set `s : Set (Fin 2)`. -/
@[simp, grind =] theorem asymmetryMeasureQ_apply (s : Set (Fin 2)) :
    asymmetryMeasureQ s =
      (1 / 2 : ℝ≥0∞) * (Measure.dirac 0 : Measure (Fin 2)) s +
      (1 / 2 : ℝ≥0∞) * (Measure.dirac 1 : Measure (Fin 2)) s := by
  simp [asymmetryMeasureQ_def]

/-- Credal set `{P₀ ⊗ Q, P₁ ⊗ Q}` on `Fin 3 × Fin 2` generating Peng's asymmetry example. -/
noncomputable def asymmetryCredalSet : Set (Measure (Fin 3 × Fin 2)) :=
  {asymmetryMeasureP0.prod asymmetryMeasureQ, asymmetryMeasureP1.prod asymmetryMeasureQ}

/-- Definitional equation unfolding `asymmetryCredalSet` as `{P₀ ⊗ Q, P₁ ⊗ Q}`. -/
theorem asymmetryCredalSet_def :
    asymmetryCredalSet =
      {asymmetryMeasureP0.prod asymmetryMeasureQ, asymmetryMeasureP1.prod asymmetryMeasureQ} := by
  rfl

/-- Membership in `asymmetryCredalSet` as the disjunction of its two product measures. -/
@[simp, grind =] theorem mem_asymmetryCredalSet_iff {R : Measure (Fin 3 × Fin 2)} :
    R ∈ asymmetryCredalSet ↔
      R = asymmetryMeasureP0.prod asymmetryMeasureQ ∨
      R = asymmetryMeasureP1.prod asymmetryMeasureQ := by
  rw [asymmetryCredalSet_def]; rfl

/-- `asymmetryCredalSet` is nonempty. -/
theorem nonempty_asymmetryCredalSet : asymmetryCredalSet.Nonempty :=
  ⟨asymmetryMeasureP0.prod asymmetryMeasureQ, Or.inl rfl⟩

private local instance instIsProbAsymmetryP0 : IsProbabilityMeasure asymmetryMeasureP0 :=
  Measure.dirac.isProbabilityMeasure

private local instance instIsProbAsymmetryP1 : IsProbabilityMeasure asymmetryMeasureP1 := by
  constructor
  simp only [asymmetryMeasureP1_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  exact ENNReal.add_halves 1

private local instance instIsProbAsymmetryQ : IsProbabilityMeasure asymmetryMeasureQ := by
  constructor
  simp only [asymmetryMeasureQ_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  exact ENNReal.add_halves 1

/-- Every measure in `asymmetryCredalSet` is a probability measure on `Fin 3 × Fin 2`. -/
theorem isProbabilityMeasure_of_mem_asymmetryCredalSet {R : Measure (Fin 3 × Fin 2)}
    (hR : R ∈ asymmetryCredalSet) : IsProbabilityMeasure R := by
  rcases hR with rfl | rfl <;> infer_instance

private noncomputable def asymmetryExp0 (Z : (Fin 3 × Fin 2) →ᵇ ℝ) : ℝ :=
  (Z (1, 0) + Z (1, 1)) / 2

private noncomputable def asymmetryExp1 (Z : (Fin 3 × Fin 2) →ᵇ ℝ) : ℝ :=
  (Z (0, 0) + Z (0, 1) + Z (2, 0) + Z (2, 1)) / 4

/-- Peng's six-state sublinear expectation on `(Fin 3 × Fin 2) →ᵇ ℝ`:
`max ((Z (1, 0) + Z (1, 1)) / 2) ((Z (0, 0) + Z (0, 1) + Z (2, 0) + Z (2, 1)) / 4)`. -/
noncomputable def asymmetrySublinearExp (Z : (Fin 3 × Fin 2) →ᵇ ℝ) : ℝ :=
  max ((Z (1, 0) + Z (1, 1)) / 2) ((Z (0, 0) + Z (0, 1) + Z (2, 0) + Z (2, 1)) / 4)

/-- Definitional equation unfolding `asymmetrySublinearExp`. -/
theorem asymmetrySublinearExp_def :
    asymmetrySublinearExp = fun Z : (Fin 3 × Fin 2) →ᵇ ℝ ↦
      max ((Z (1, 0) + Z (1, 1)) / 2) ((Z (0, 0) + Z (0, 1) + Z (2, 0) + Z (2, 1)) / 4) := by rfl

/-- Evaluation of `asymmetrySublinearExp` at `Z : (Fin 3 × Fin 2) →ᵇ ℝ`. -/
@[simp, grind =] theorem asymmetrySublinearExp_apply (Z : (Fin 3 × Fin 2) →ᵇ ℝ) :
    asymmetrySublinearExp Z =
      max ((Z (1, 0) + Z (1, 1)) / 2) ((Z (0, 0) + Z (0, 1) + Z (2, 0) + Z (2, 1)) / 4) := by rfl

private lemma integral_asymmetryP0_prod_Q (Z : (Fin 3 × Fin 2) →ᵇ ℝ) :
    ∫ ω, Z ω ∂(asymmetryMeasureP0.prod asymmetryMeasureQ) = asymmetryExp0 Z := by
  rw [integral_fintype (Z.integrable _)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Measure.real,
    ← Set.singleton_prod_singleton, Measure.prod_prod, asymmetryMeasureP0_def,
    asymmetryMeasureQ_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply, Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, Fin.isValue,
    smul_eq_mul, asymmetryExp0]
  norm_num; ring

private lemma integral_asymmetryP1_prod_Q (Z : (Fin 3 × Fin 2) →ᵇ ℝ) :
    ∫ ω, Z ω ∂(asymmetryMeasureP1.prod asymmetryMeasureQ) = asymmetryExp1 Z := by
  rw [integral_fintype (Z.integrable _)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Measure.real,
    ← Set.singleton_prod_singleton, Measure.prod_prod, asymmetryMeasureP1_def,
    asymmetryMeasureQ_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply, Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, Fin.isValue,
    smul_eq_mul, asymmetryExp1]
  norm_num; ring

/-- **Credal representation bridge**: `asymmetrySublinearExp` equals the credal upper expectation
`bcfUpperExpectation asymmetryCredalSet` of `{P₀ ⊗ Q, P₁ ⊗ Q}` on `(Fin 3 × Fin 2) →ᵇ ℝ`. -/
theorem asymmetrySublinearExp_eq_bcfUpperExpectation :
    asymmetrySublinearExp = bcfUpperExpectation asymmetryCredalSet := by
  ext Z
  rw [bcfUpperExpectation_apply, upperExpectation_apply, asymmetryCredalSet_def, Set.image_pair,
    sSup_pair, integral_asymmetryP0_prod_Q, integral_asymmetryP1_prod_Q]
  rfl

/-- `asymmetrySublinearExp` is a sublinear expectation relative to `1` on `(Fin 3 × Fin 2) →ᵇ ℝ`. -/
theorem isSublinearExpectation_asymmetrySublinearExp :
    IsSublinearExpectation (1 : (Fin 3 × Fin 2) →ᵇ ℝ) asymmetrySublinearExp := by
  rw [asymmetrySublinearExp_eq_bcfUpperExpectation]
  exact isSublinearExpectation_bcfUpperExpectation nonempty_asymmetryCredalSet
    fun _ hR ↦ isProbabilityMeasure_of_mem_asymmetryCredalSet hR

/-- `asymmetryX` has zero upper mean under `asymmetrySublinearExp`. -/
theorem asymmetrySublinearExp_asymmetryX : asymmetrySublinearExp asymmetryX = 0 := by
  simp [asymmetrySublinearExp_apply, asymmetryX_apply]

/-- `-asymmetryX` has zero upper mean under `asymmetrySublinearExp`. -/
theorem asymmetrySublinearExp_neg_asymmetryX : asymmetrySublinearExp (-asymmetryX) = 0 := by
  simp [asymmetrySublinearExp_apply, asymmetryX_apply]

/-- `asymmetryY` has zero upper mean under `asymmetrySublinearExp`. -/
theorem asymmetrySublinearExp_asymmetryY : asymmetrySublinearExp asymmetryY = 0 := by
  simp [asymmetrySublinearExp_apply, asymmetryY_apply]

/-- `-asymmetryY` has zero upper mean under `asymmetrySublinearExp`. -/
theorem asymmetrySublinearExp_neg_asymmetryY : asymmetrySublinearExp (-asymmetryY) = 0 := by
  simp [asymmetrySublinearExp_apply, asymmetryY_apply]

/-- `asymmetryY` is sublinearly independent from `asymmetryX` under `asymmetrySublinearExp`. -/
theorem isSublinearIndep_asymmetryX_asymmetryY :
    IsSublinearIndep asymmetrySublinearExp asymmetryX.toContinuousMap
      asymmetryY.toContinuousMap := by
  rw [isSublinearExpectation_asymmetrySublinearExp.isSublinearIndep_iff]
  intro φ
  have hslice : ∀ x : ℝ,
      asymmetrySublinearExp (bcfSlice φ asymmetryY.toContinuousMap x) =
        (φ (x, -1) + φ (x, 1)) / 2 := fun x ↦ by
    simp only [asymmetrySublinearExp_apply, bcfSlice_apply,
      BoundedContinuousFunction.coe_toContinuousMap, asymmetryY_apply]
    have h1 : (φ (x, -1) + φ (x, 1) + φ (x, -1) + φ (x, 1)) / 4 = (φ (x, -1) + φ (x, 1)) / 2 := by
      ring
    rw [h1, max_self]
  rw [asymmetrySublinearExp_apply, asymmetrySublinearExp_apply]
  simp only [bcfPairComp_apply, IsSublinearExpectation.bcfIteratedSlice_apply, hslice,
    BoundedContinuousFunction.coe_toContinuousMap, asymmetryX_apply, asymmetryY_apply]
  congr 1 <;> ring

/-- Unclamped continuous asymmetry witness `ψ(y, x) = y * min (x ^ 2) 1` on `ℝ × ℝ`. -/
def asymmetryWitnessFun (p : ℝ × ℝ) : ℝ :=
  p.1 * min (p.2 ^ 2) 1

/-- Definitional equation unfolding `asymmetryWitnessFun`. -/
theorem asymmetryWitnessFun_def :
    asymmetryWitnessFun = fun p : ℝ × ℝ ↦ p.1 * min (p.2 ^ 2) 1 := by rfl

/-- Pointwise evaluation of `asymmetryWitnessFun` at `p : ℝ × ℝ` as `p.1 * min (p.2 ^ 2) 1`. -/
@[simp, grind =] theorem asymmetryWitnessFun_apply (p : ℝ × ℝ) :
    asymmetryWitnessFun p = p.1 * min (p.2 ^ 2) 1 := by rfl

/-- Continuity of `asymmetryWitnessFun` on `ℝ × ℝ`. -/
theorem continuous_asymmetryWitnessFun : Continuous asymmetryWitnessFun :=
  continuous_fst.mul ((continuous_snd.pow 2).min continuous_const)

/-- Bounded continuous clamped asymmetry witness
`ψ̃(y, x) = max (-1) (min 1 y) * min (x ^ 2) 1` in `(ℝ × ℝ) →ᵇ ℝ`. -/
def asymmetryWitnessBCF : (ℝ × ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : ℝ × ℝ ↦ max (-1) (min 1 p.1) * min (p.2 ^ 2) 1)
    ((continuous_const.max (continuous_const.min continuous_fst)).mul
      ((continuous_snd.pow 2).min continuous_const))
    1
    (fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |max (-1) (min 1 p.1)| ≤ 1 := abs_le.mpr
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have h2 : |min (p.2 ^ 2) 1| ≤ 1 := by
        rw [abs_of_nonneg (le_min (sq_nonneg p.2) zero_le_one)]; exact min_le_right _ _
      nlinarith [abs_nonneg (max (-1) (min 1 p.1)), abs_nonneg (min (p.2 ^ 2) 1)])

/-- Definitional equation unfolding the coercion of `asymmetryWitnessBCF`. -/
theorem asymmetryWitnessBCF_def :
    (asymmetryWitnessBCF : ℝ × ℝ → ℝ) =
      fun p : ℝ × ℝ ↦ max (-1) (min 1 p.1) * min (p.2 ^ 2) 1 := by rfl

/-- Pointwise evaluation of `asymmetryWitnessBCF` at `p : ℝ × ℝ`. -/
@[simp, grind =] theorem asymmetryWitnessBCF_apply (p : ℝ × ℝ) :
    asymmetryWitnessBCF p = max (-1) (min 1 p.1) * min (p.2 ^ 2) 1 := by rfl

/-- Joint evaluation of `asymmetryWitnessBCF (Y, X)` under `asymmetrySublinearExp` equals `0`. -/
theorem asymmetrySublinearExp_asymmetryWitnessBCF_pair :
    asymmetrySublinearExp
      (bcfPairComp asymmetryWitnessBCF asymmetryY.toContinuousMap asymmetryX.toContinuousMap) =
      0 := by
  simp only [asymmetrySublinearExp_apply, bcfPairComp_apply,
    BoundedContinuousFunction.coe_toContinuousMap, asymmetryWitnessBCF_apply, asymmetryX_apply,
    asymmetryY_apply]
  norm_num

/-- Iterated slice evaluation `ε[y ↦ ε[ψ̃(y, X)]|_{y = Y}]` of `asymmetryWitnessBCF` equals
`1 / 2`. -/
theorem asymmetrySublinearExp_asymmetryWitnessBCF_iteratedSlice :
    asymmetrySublinearExp
      (isSublinearExpectation_asymmetrySublinearExp.bcfIteratedSlice
        asymmetryWitnessBCF asymmetryY asymmetryX) = 1 / 2 := by
  simp only [asymmetrySublinearExp_apply, IsSublinearExpectation.bcfIteratedSlice_apply,
    bcfSlice_apply, BoundedContinuousFunction.coe_toContinuousMap, asymmetryWitnessBCF_apply,
    asymmetryX_apply, asymmetryY_apply]
  norm_num

/-- Joint evaluation of the unclamped continuous witness `asymmetryWitnessFun (Y, X)` under
`asymmetrySublinearExp` equals `0`. -/
theorem asymmetrySublinearExp_asymmetryWitnessFun_pair :
    asymmetrySublinearExp
      (bcfCompContinuous₂ asymmetryWitnessFun continuous_asymmetryWitnessFun
        asymmetryY asymmetryX) = 0 := by
  simp only [asymmetrySublinearExp_apply, bcfCompContinuous₂_apply, asymmetryWitnessFun_apply,
    asymmetryX_apply, asymmetryY_apply]
  norm_num

/-- Iterated slice evaluation `ε[y ↦ ε[ψ(y, X)]|_{y = Y}]` of the unclamped continuous witness
`asymmetryWitnessFun` equals `1 / 2`. -/
theorem asymmetrySublinearExp_asymmetryWitnessFun_iteratedSlice :
    asymmetrySublinearExp
      (isSublinearExpectation_asymmetrySublinearExp.bcfIteratedSliceContinuous
        asymmetryWitnessFun continuous_asymmetryWitnessFun asymmetryY asymmetryX) = 1 / 2 := by
  simp only [asymmetrySublinearExp_apply,
    IsSublinearExpectation.bcfIteratedSliceContinuous_apply, bcfSliceContinuous_apply,
    asymmetryWitnessFun_apply, asymmetryX_apply, asymmetryY_apply]
  norm_num

/-- `asymmetryX` is **not** sublinearly independent from `asymmetryY` under
`asymmetrySublinearExp`. -/
theorem not_isSublinearIndep_asymmetryY_asymmetryX :
    ¬ IsSublinearIndep asymmetrySublinearExp asymmetryY.toContinuousMap
        asymmetryX.toContinuousMap := by
  rw [isSublinearExpectation_asymmetrySublinearExp.isSublinearIndep_iff]
  intro h
  have heq := h asymmetryWitnessBCF
  rw [asymmetrySublinearExp_asymmetryWitnessBCF_pair,
    asymmetrySublinearExp_asymmetryWitnessBCF_iteratedSlice] at heq
  norm_num at heq

/-- **Peng's Asymmetry Theorem**: on the six-state discrete space `Fin 3 × Fin 2`, there exist a
credal sublinear expectation `ε` on `(Fin 3 × Fin 2) →ᵇ ℝ` and centered observables `X, Y`
(`ε (±X) = ε (±Y) = 0`) such that `Y` is sublinearly independent from `X` while `X` is not
sublinearly independent from `Y`. -/
theorem exists_isSublinearIndep_and_not_symm :
    ∃ (ε : ((Fin 3 × Fin 2) →ᵇ ℝ) → ℝ) (X Y : (Fin 3 × Fin 2) →ᵇ ℝ),
      IsSublinearExpectation 1 ε ∧
      ε X = 0 ∧ ε (-X) = 0 ∧ ε Y = 0 ∧ ε (-Y) = 0 ∧
      IsSublinearIndep ε X.toContinuousMap Y.toContinuousMap ∧
      ¬ IsSublinearIndep ε Y.toContinuousMap X.toContinuousMap :=
  ⟨asymmetrySublinearExp, asymmetryX, asymmetryY, isSublinearExpectation_asymmetrySublinearExp,
    asymmetrySublinearExp_asymmetryX, asymmetrySublinearExp_neg_asymmetryX,
    asymmetrySublinearExp_asymmetryY, asymmetrySublinearExp_neg_asymmetryY,
    isSublinearIndep_asymmetryX_asymmetryY, not_isSublinearIndep_asymmetryY_asymmetryX⟩

/-- `asymmetryX` and `asymmetryY` do not share the same sublinear distribution under
`asymmetrySublinearExp` (negative non-tautology witness on `Fin 3 × Fin 2`). -/
theorem not_hasSameSublinearDist_asymmetryX_asymmetryY :
    ¬ HasSameSublinearDist asymmetrySublinearExp asymmetryX.toContinuousMap
        asymmetrySublinearExp asymmetryY.toContinuousMap := by
  intro h
  let φ : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun v : ℝ ↦ max (1 - |v|) 0)
    ((continuous_const.sub continuous_abs).max continuous_const)
    1
    (fun v ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self 1 (abs_nonneg v)) zero_le_one)
  have heq := hasSameSublinearDist_iff.mp h φ
  have hφ : ∀ v : ℝ, φ v = max (1 - |v|) 0 := fun _ ↦ rfl
  simp only [asymmetrySublinearExp_apply, BoundedContinuousFunction.compContinuous_apply,
    BoundedContinuousFunction.coe_toContinuousMap, asymmetryX_apply, asymmetryY_apply, hφ] at heq
  norm_num at heq

/-- **Negative non-tautology witness for `HasSameSublinearDist`**: on `Fin 3 × Fin 2`, there exist a
sublinear expectation `ε` and centered observables `X, Y : (Fin 3 × Fin 2) →ᵇ ℝ` (`ε (±X) =
ε (±Y) = 0`) that do not share the same sublinear distribution. -/
theorem exists_not_hasSameSublinearDist :
    ∃ (ε : ((Fin 3 × Fin 2) →ᵇ ℝ) → ℝ) (X Y : (Fin 3 × Fin 2) →ᵇ ℝ),
      IsSublinearExpectation 1 ε ∧
      ε X = 0 ∧ ε (-X) = 0 ∧ ε Y = 0 ∧ ε (-Y) = 0 ∧
      ¬ HasSameSublinearDist ε X.toContinuousMap ε Y.toContinuousMap :=
  ⟨asymmetrySublinearExp, asymmetryX, asymmetryY, isSublinearExpectation_asymmetrySublinearExp,
    asymmetrySublinearExp_asymmetryX, asymmetrySublinearExp_neg_asymmetryX,
    asymmetrySublinearExp_asymmetryY, asymmetrySublinearExp_neg_asymmetryY,
    not_hasSameSublinearDist_asymmetryX_asymmetryY⟩

end PengAsymmetryCounterexample

end ProbabilityTheory
