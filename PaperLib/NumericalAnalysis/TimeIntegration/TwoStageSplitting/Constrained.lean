module

public import PaperLib.NumericalAnalysis.TimeIntegration.SeparableSplitting
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Constrained Two-Stage Symplectic Splitting Integrators (Generalized RATTLE)

Extension of symmetric two-stage splitting integrators to holonomically constrained Hamiltonian
systems $\dot q = M^{-1} p$, $\dot p = -\nabla V(q) + g'(q)^\top \lambda$, $g(q) = 0$,
$g'(q) M^{-1} p = 0$ via generalized RATTLE half-steps (Leimkuhler–Skeel 1994;
Fernández-Pendás–Akhmatskaya–Sanz-Serna 2016):

1. **Constrained manifold and generalized RATTLE steps**:
   `NumericalAnalysis.IsConstrainedPosition`, `NumericalAnalysis.IsConstrainedVelocity`,
   `NumericalAnalysis.IsConstrainedState`, `NumericalAnalysis.IsConstrainedTangent`,
   `NumericalAnalysis.IsGeneralizedRattleStep`, `NumericalAnalysis.IsStandardRattleStep`,
   `NumericalAnalysis.IsConstrainedTwoStageHalf1Step`,
   `NumericalAnalysis.IsConstrainedTwoStageHalf2Step`,
   `NumericalAnalysis.IsConstrainedTwoStageStep`, with `_def`/`_iff` APIs and unscaled multiplier
   bridges.
2. **Canonical symplectic form and Hessian symmetry**:
   `NumericalAnalysis.canonicalSymplecticForm`, relation to
   `SeparableSplitting.pairingSymplecticForm`, `NumericalAnalysis.IsConstrainedSymplecticAt`,
   composition and iteration laws, and `NumericalAnalysis.hasSymmetricFDerivAt_adjoint_fderiv`.
3. **Leimkuhler–Skeel symplecticity theorem**:
   `NumericalAnalysis.isGeneralizedRattleUpdate_symplectic`,
   `NumericalAnalysis.isGeneralizedRattleStep_symplectic`,
   `NumericalAnalysis.isConstrainedTwoStageHalf1Step_symplectic`,
   `NumericalAnalysis.isConstrainedTwoStageHalf2Step_symplectic`, and
   `NumericalAnalysis.isConstrainedTwoStageStep_symplectic`.
4. **Algebraic and geometric properties**:
   exact time-reversibility under $h \mapsto -h$ and $p \mapsto -p$, $b = 1 / 4$ specialization to
   standard RATTLE of step $h / 2$, unconstrained ($g = 0$) reduction to
   `SeparableSplitting.splittingStep`, and velocity-projection multiplier uniqueness.
5. **Concrete non-degenerate intended-domain witness and sharpness**:
   circular pendulum $g(q) = (\|q\|^2 - L^2)/2$ on `EuclideanSpace ℝ (Fin 2)` with an explicit
   differentiable local branch, nonzero Lagrange multipliers, non-degenerate symplectic tangent
   basis verification, and asymmetric-mass non-symplecticity witness.

## Main declarations
- `NumericalAnalysis.IsConstrainedPosition`, `NumericalAnalysis.IsConstrainedVelocity`,
  `NumericalAnalysis.IsConstrainedState`, `NumericalAnalysis.IsConstrainedTangent`,
  `NumericalAnalysis.IsGeneralizedRattleStep`, `NumericalAnalysis.IsStandardRattleStep`,
  `NumericalAnalysis.IsConstrainedTwoStageHalf1Step`,
  `NumericalAnalysis.IsConstrainedTwoStageHalf2Step`, `NumericalAnalysis.IsConstrainedTwoStageStep`.
- `NumericalAnalysis.canonicalSymplecticForm`, `NumericalAnalysis.IsConstrainedSymplecticAt`,
  `NumericalAnalysis.hasSymmetricFDerivAt_adjoint_fderiv`,
  `NumericalAnalysis.isGeneralizedRattleUpdate_symplectic`,
  `NumericalAnalysis.isGeneralizedRattleStep_symplectic`,
  `NumericalAnalysis.isConstrainedTwoStageStep_symplectic`.
- `NumericalAnalysis.IsConstrainedTwoStageStep.reverse_neg`,
  `NumericalAnalysis.IsConstrainedTwoStageStep.reverse_velFlip`,
  `NumericalAnalysis.isConstrainedTwoStageStep_quarter_iff`,
  `NumericalAnalysis.isConstrainedTwoStageStep_zero_constraint_iff`,
  `NumericalAnalysis.IsConstrainedVelocity.existsUnique_multiplier_of_bijective`,
  `NumericalAnalysis.IsConstrainedVelocity.scalar_multiplier_iff`.
- `NumericalAnalysis.sphereConstraint`, `NumericalAnalysis.pendulumBranch`,
  `NumericalAnalysis.pendulumBranch_isConstrainedSymplecticAt`,
  `NumericalAnalysis.pendulum_twoStageStep_witness`,
  `NumericalAnalysis.not_isConstrainedSymplecticAt_asymmetricMass`.

## References

* Mario Fernández-Pendás, Elena Akhmatskaya, J. M. Sanz-Serna, *Adaptive multi-stage integrators
  for optimal energy conservation in molecular simulations*, arXiv:1512.03335 (2015) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace Topology

namespace NumericalAnalysis

/-! ### 1. Constrained Manifold and Generalized RATTLE Predicates -/

section ManifoldPredicates

/-- Position configuration constraint `g q = 0`. -/
def IsConstrainedPosition {E F : Type*} [Zero F] (g : E → F) (q : E) : Prop := g q = 0

lemma isConstrainedPosition_def {E F : Type*} [Zero F] (g : E → F) (q : E) :
    IsConstrainedPosition g q = (g q = 0) := rfl

@[simp, grind =] lemma isConstrainedPosition_iff {E F : Type*} [Zero F] {g : E → F} {q : E} :
    IsConstrainedPosition g q ↔ g q = 0 := Iff.rfl

section DifferentialManifold
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Velocity constraint `fderiv ℝ g q (Minv p) = 0` along `(q, p)`. -/
def IsConstrainedVelocity (g : E → F) (Minv : E →L[ℝ] E) (q p : E) : Prop :=
  fderiv ℝ g q (Minv p) = 0

lemma isConstrainedVelocity_def (g : E → F) (Minv : E →L[ℝ] E) (q p : E) :
    IsConstrainedVelocity g Minv q p = (fderiv ℝ g q (Minv p) = 0) := rfl

@[simp, grind =] lemma isConstrainedVelocity_iff {g : E → F} {Minv : E →L[ℝ] E} {q p : E} :
    IsConstrainedVelocity g Minv q p ↔ fderiv ℝ g q (Minv p) = 0 := Iff.rfl

/-- Negating momentum preserves `IsConstrainedVelocity`. -/
lemma isConstrainedVelocity_neg {g : E → F} {Minv : E →L[ℝ] E} {q p : E}
    (hv : IsConstrainedVelocity g Minv q p) : IsConstrainedVelocity g Minv q (-p) := by
  rw [isConstrainedVelocity_iff, map_neg, map_neg, hv, neg_zero]

/-- Full constrained phase-space state `g z.1 = 0 ∧ fderiv ℝ g z.1 (Minv z.2) = 0`. -/
def IsConstrainedState (g : E → F) (Minv : E →L[ℝ] E) (z : E × E) : Prop :=
  g z.1 = 0 ∧ fderiv ℝ g z.1 (Minv z.2) = 0

lemma isConstrainedState_def (g : E → F) (Minv : E →L[ℝ] E) (z : E × E) :
    IsConstrainedState g Minv z = (g z.1 = 0 ∧ fderiv ℝ g z.1 (Minv z.2) = 0) := rfl

@[simp, grind =] lemma isConstrainedState_iff {g : E → F} {Minv : E →L[ℝ] E} {z : E × E} :
    IsConstrainedState g Minv z ↔ g z.1 = 0 ∧ fderiv ℝ g z.1 (Minv z.2) = 0 := Iff.rfl

/-- Decomposition of `IsConstrainedState` into position and velocity constraints. -/
lemma isConstrainedState_iff_position_velocity {g : E → F} {Minv : E →L[ℝ] E} {z : E × E} :
    IsConstrainedState g Minv z ↔
      IsConstrainedPosition g z.1 ∧ IsConstrainedVelocity g Minv z.1 z.2 := Iff.rfl

/-- Position constraint projection from `IsConstrainedState`. -/
lemma IsConstrainedState.position {g : E → F} {Minv : E →L[ℝ] E} {z : E × E}
    (hz : IsConstrainedState g Minv z) : IsConstrainedPosition g z.1 := hz.1

/-- Velocity constraint projection from `IsConstrainedState`. -/
lemma IsConstrainedState.velocity {g : E → F} {Minv : E →L[ℝ] E} {z : E × E}
    (hz : IsConstrainedState g Minv z) : IsConstrainedVelocity g Minv z.1 z.2 := hz.2

/-- Momentum negation preserves `IsConstrainedState`. -/
lemma IsConstrainedState.velFlip {g : E → F} {Minv : E →L[ℝ] E} {z : E × E}
    (hz : IsConstrainedState g Minv z) : IsConstrainedState g Minv (z.1, -z.2) :=
  ⟨hz.1, isConstrainedVelocity_neg hz.2⟩

/-- Tangent vector condition `fderiv ℝ g q δz.1 = 0` along the configuration constraint
`g(q) = 0` at base position `q`. -/
def IsConstrainedTangent (g : E → F) (q : E) (δz : E × E) : Prop := fderiv ℝ g q δz.1 = 0

lemma isConstrainedTangent_def (g : E → F) (q : E) (δz : E × E) :
    IsConstrainedTangent g q δz = (fderiv ℝ g q δz.1 = 0) := rfl

@[simp, grind =] lemma isConstrainedTangent_iff {g : E → F} {q : E} {δz : E × E} :
    IsConstrainedTangent g q δz ↔ fderiv ℝ g q δz.1 = 0 := Iff.rfl

lemma isConstrainedTangent_zero (g : E → F) (q : E) :
    IsConstrainedTangent g q (0 : E × E) := by simp [IsConstrainedTangent]

/-- Addition preserves `IsConstrainedTangent`. -/
lemma isConstrainedTangent_add {g : E → F} {q : E} {u v : E × E}
    (hu : IsConstrainedTangent g q u) (hv : IsConstrainedTangent g q v) :
    IsConstrainedTangent g q (u + v) := by
  simp only [isConstrainedTangent_iff, Prod.fst_add, map_add] at hu hv ⊢; rw [hu, hv, add_zero]

/-- Scalar multiplication preserves `IsConstrainedTangent`. -/
lemma isConstrainedTangent_smul {g : E → F} {q : E} (c : ℝ) {u : E × E}
    (hu : IsConstrainedTangent g q u) : IsConstrainedTangent g q (c • u) := by
  simp only [isConstrainedTangent_iff, Prod.smul_fst, map_smul] at hu ⊢; rw [hu, smul_zero]

/-- Negation preserves `IsConstrainedTangent`. -/
lemma isConstrainedTangent_neg {g : E → F} {q : E} {u : E × E}
    (hu : IsConstrainedTangent g q u) : IsConstrainedTangent g q (-u) := by
  simpa using isConstrainedTangent_smul (-1 : ℝ) hu

/-- Subtraction preserves `IsConstrainedTangent`. -/
lemma isConstrainedTangent_sub {g : E → F} {q : E} {u v : E × E}
    (hu : IsConstrainedTangent g q u) (hv : IsConstrainedTangent g q v) :
    IsConstrainedTangent g q (u - v) := by
  simpa [sub_eq_add_neg] using isConstrainedTangent_add hu (isConstrainedTangent_neg hv)

lemma isConstrainedTangent_zero_constraint (q : E) (δz : E × E) :
    IsConstrainedTangent (fun _ : E ↦ (0 : F)) q δz := by simp [IsConstrainedTangent]
end DifferentialManifold
end ManifoldPredicates

section RattlePredicates
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Generalized RATTLE step `(q₀, p₀) → (q₁, p₁)` with kick weights `c₁, c₂`, drift weight `a`,
and scaled Lagrange multipliers `μ₁, μ₂ : F`. -/
def IsGeneralizedRattleStep (Minv : E →L[ℝ] E) (gradV : E → E) (g : E → F)
    (c₁ a c₂ : ℝ) (z₀ z₁ : E × E) (μ₁ μ₂ : F) : Prop :=
  let p_mid := z₀.2 - c₁ • gradV z₀.1 + (fderiv ℝ g z₀.1).adjoint μ₁
  z₁.1 = z₀.1 + a • Minv p_mid ∧
    z₁.2 = p_mid - c₂ • gradV z₁.1 + (fderiv ℝ g z₁.1).adjoint μ₂ ∧
    g z₁.1 = 0 ∧ fderiv ℝ g z₁.1 (Minv z₁.2) = 0

lemma isGeneralizedRattleStep_def (Minv : E →L[ℝ] E) (gradV : E → E) (g : E → F)
    (c₁ a c₂ : ℝ) (z₀ z₁ : E × E) (μ₁ μ₂ : F) :
    IsGeneralizedRattleStep Minv gradV g c₁ a c₂ z₀ z₁ μ₁ μ₂ =
      (let p_mid := z₀.2 - c₁ • gradV z₀.1 + (fderiv ℝ g z₀.1).adjoint μ₁
      z₁.1 = z₀.1 + a • Minv p_mid ∧
        z₁.2 = p_mid - c₂ • gradV z₁.1 + (fderiv ℝ g z₁.1).adjoint μ₂ ∧
        g z₁.1 = 0 ∧ fderiv ℝ g z₁.1 (Minv z₁.2) = 0) := rfl

@[simp, grind =] lemma isGeneralizedRattleStep_iff {Minv : E →L[ℝ] E} {gradV : E → E} {g : E → F}
    {c₁ a c₂ : ℝ} {z₀ z₁ : E × E} {μ₁ μ₂ : F} :
    IsGeneralizedRattleStep Minv gradV g c₁ a c₂ z₀ z₁ μ₁ μ₂ ↔
      (let p_mid := z₀.2 - c₁ • gradV z₀.1 + (fderiv ℝ g z₀.1).adjoint μ₁
      z₁.1 = z₀.1 + a • Minv p_mid ∧
        z₁.2 = p_mid - c₂ • gradV z₁.1 + (fderiv ℝ g z₁.1).adjoint μ₂ ∧
        g z₁.1 = 0 ∧ fderiv ℝ g z₁.1 (Minv z₁.2) = 0) := Iff.rfl

/-- Target state `z₁` of a generalized RATTLE step satisfies `IsConstrainedState`. -/
lemma IsGeneralizedRattleStep.state_final {Minv : E →L[ℝ] E} {gradV : E → E} {g : E → F}
    {c₁ a c₂ : ℝ} {z₀ z₁ : E × E} {μ₁ μ₂ : F}
    (h : IsGeneralizedRattleStep Minv gradV g c₁ a c₂ z₀ z₁ μ₁ μ₂) :
    IsConstrainedState g Minv z₁ := ⟨h.2.2.1, h.2.2.2⟩

/-- Bridge between scaled multipliers `(c₁ • λ₁, c₂ • λ₂)` and the unscaled force-form
RATTLE equations. -/
theorem isGeneralizedRattleStep_smul_iff (Minv : E →L[ℝ] E) (gradV : E → E) (g : E → F)
    (c₁ a c₂ : ℝ) (z₀ z₁ : E × E) (lam₁ lam₂ : F) :
    IsGeneralizedRattleStep Minv gradV g c₁ a c₂ z₀ z₁ (c₁ • lam₁) (c₂ • lam₂) ↔
      (let p_mid := z₀.2 - c₁ • gradV z₀.1 + c₁ • (fderiv ℝ g z₀.1).adjoint lam₁
      z₁.1 = z₀.1 + a • Minv p_mid ∧
        z₁.2 = p_mid - c₂ • gradV z₁.1 + c₂ • (fderiv ℝ g z₁.1).adjoint lam₂ ∧
        g z₁.1 = 0 ∧ fderiv ℝ g z₁.1 (Minv z₁.2) = 0) := by
  simp only [isGeneralizedRattleStep_iff, map_smul]

/-- Existence equivalence between scaled `(μ₁, μ₂)` and unscaled `(lam₁, lam₂)` when
`c₁, c₂ ≠ 0`. -/
theorem exists_isGeneralizedRattleStep_iff_unscaled {Minv : E →L[ℝ] E} {gradV : E → E}
    {g : E → F} {c₁ a c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (z₀ z₁ : E × E) :
    (∃ μ₁ μ₂ : F, IsGeneralizedRattleStep Minv gradV g c₁ a c₂ z₀ z₁ μ₁ μ₂) ↔
      ∃ lam₁ lam₂ : F,
        let p_mid := z₀.2 - c₁ • gradV z₀.1 + c₁ • (fderiv ℝ g z₀.1).adjoint lam₁
        z₁.1 = z₀.1 + a • Minv p_mid ∧
          z₁.2 = p_mid - c₂ • gradV z₁.1 + c₂ • (fderiv ℝ g z₁.1).adjoint lam₂ ∧
          g z₁.1 = 0 ∧ fderiv ℝ g z₁.1 (Minv z₁.2) = 0 := by
  constructor
  · rintro ⟨μ₁, μ₂, h⟩
    refine ⟨c₁⁻¹ • μ₁, c₂⁻¹ • μ₂, ?_⟩
    rw [← isGeneralizedRattleStep_smul_iff]
    simpa [smul_smul, hc₁, hc₂] using h
  · rintro ⟨lam₁, lam₂, h⟩
    exact ⟨c₁ • lam₁, c₂ • lam₂, (isGeneralizedRattleStep_smul_iff _ _ _ _ _ _ _ _ _ _).mpr h⟩

/-- Standard velocity-Verlet RATTLE step of step size `h`: `(h / 2, h, h / 2)`. -/
def IsStandardRattleStep (Minv : E →L[ℝ] E) (gradV : E → E) (g : E → F)
    (h : ℝ) (z₀ z₁ : E × E) (μ₁ μ₂ : F) : Prop :=
  IsGeneralizedRattleStep Minv gradV g (h / 2) h (h / 2) z₀ z₁ μ₁ μ₂

lemma isStandardRattleStep_def (Minv : E →L[ℝ] E) (gradV : E → E) (g : E → F)
    (h : ℝ) (z₀ z₁ : E × E) (μ₁ μ₂ : F) :
    IsStandardRattleStep Minv gradV g h z₀ z₁ μ₁ μ₂ =
      IsGeneralizedRattleStep Minv gradV g (h / 2) h (h / 2) z₀ z₁ μ₁ μ₂ := rfl

@[simp, grind =] lemma isStandardRattleStep_iff {Minv : E →L[ℝ] E} {gradV : E → E} {g : E → F}
    {h : ℝ} {z₀ z₁ : E × E} {μ₁ μ₂ : F} :
    IsStandardRattleStep Minv gradV g h z₀ z₁ μ₁ μ₂ ↔
      IsGeneralizedRattleStep Minv gradV g (h / 2) h (h / 2) z₀ z₁ μ₁ μ₂ := Iff.rfl

/-- First half-step of the constrained two-stage splitting family with weights
`(b * h, h / 2, (1 / 2 - b) * h)`. -/
def IsConstrainedTwoStageHalf1Step (Minv : E →L[ℝ] E) (gradV : E → E) (g : E → F)
    (b h : ℝ) (z₀ z₁ : E × E) (μ₁ μ₂ : F) : Prop :=
  IsGeneralizedRattleStep Minv gradV g (b * h) (h / 2) ((1 / 2 - b) * h) z₀ z₁ μ₁ μ₂

lemma isConstrainedTwoStageHalf1Step_def (Minv : E →L[ℝ] E) (gradV : E → E) (g : E → F)
    (b h : ℝ) (z₀ z₁ : E × E) (μ₁ μ₂ : F) :
    IsConstrainedTwoStageHalf1Step Minv gradV g b h z₀ z₁ μ₁ μ₂ =
      IsGeneralizedRattleStep Minv gradV g (b * h) (h / 2) ((1 / 2 - b) * h)
        z₀ z₁ μ₁ μ₂ := rfl

@[simp, grind =] lemma isConstrainedTwoStageHalf1Step_iff {Minv : E →L[ℝ] E} {gradV : E → E}
    {g : E → F} {b h : ℝ} {z₀ z₁ : E × E} {μ₁ μ₂ : F} :
    IsConstrainedTwoStageHalf1Step Minv gradV g b h z₀ z₁ μ₁ μ₂ ↔
      IsGeneralizedRattleStep Minv gradV g (b * h) (h / 2) ((1 / 2 - b) * h)
        z₀ z₁ μ₁ μ₂ := Iff.rfl

/-- Bridge from `IsConstrainedTwoStageHalf1Step` to unscaled multipliers
`μ₁ = (b * h) • λ_n` and `μ₂ = ((1 / 2 - b) * h) • λ_{n+1/2}^{(v)}`. -/
theorem isConstrainedTwoStageHalf1Step_unscaled_iff (Minv : E →L[ℝ] E) (gradV : E → E)
    (g : E → F) (b h : ℝ) (z₀ z₁ : E × E) (lam₀ lam₁ : F) :
    IsConstrainedTwoStageHalf1Step Minv gradV g b h z₀ z₁
        ((b * h) • lam₀) (((1 / 2 - b) * h) • lam₁) ↔
      (let p_mid := z₀.2 - (b * h) • gradV z₀.1 + (b * h) • (fderiv ℝ g z₀.1).adjoint lam₀
      z₁.1 = z₀.1 + (h / 2) • Minv p_mid ∧
        z₁.2 = p_mid - ((1 / 2 - b) * h) • gradV z₁.1 +
          ((1 / 2 - b) * h) • (fderiv ℝ g z₁.1).adjoint lam₁ ∧
        g z₁.1 = 0 ∧ fderiv ℝ g z₁.1 (Minv z₁.2) = 0) :=
  isGeneralizedRattleStep_smul_iff Minv gradV g (b * h) (h / 2) ((1 / 2 - b) * h)
    z₀ z₁ lam₀ lam₁

/-- Second half-step of the constrained two-stage splitting family with weights
`((1 / 2 - b) * h, h / 2, b * h)`. -/
def IsConstrainedTwoStageHalf2Step (Minv : E →L[ℝ] E) (gradV : E → E) (g : E → F)
    (b h : ℝ) (z₀ z₁ : E × E) (μ₁ μ₂ : F) : Prop :=
  IsGeneralizedRattleStep Minv gradV g ((1 / 2 - b) * h) (h / 2) (b * h) z₀ z₁ μ₁ μ₂

lemma isConstrainedTwoStageHalf2Step_def (Minv : E →L[ℝ] E) (gradV : E → E) (g : E → F)
    (b h : ℝ) (z₀ z₁ : E × E) (μ₁ μ₂ : F) :
    IsConstrainedTwoStageHalf2Step Minv gradV g b h z₀ z₁ μ₁ μ₂ =
      IsGeneralizedRattleStep Minv gradV g ((1 / 2 - b) * h) (h / 2) (b * h)
        z₀ z₁ μ₁ μ₂ := rfl

@[simp, grind =] lemma isConstrainedTwoStageHalf2Step_iff {Minv : E →L[ℝ] E} {gradV : E → E}
    {g : E → F} {b h : ℝ} {z₀ z₁ : E × E} {μ₁ μ₂ : F} :
    IsConstrainedTwoStageHalf2Step Minv gradV g b h z₀ z₁ μ₁ μ₂ ↔
      IsGeneralizedRattleStep Minv gradV g ((1 / 2 - b) * h) (h / 2) (b * h)
        z₀ z₁ μ₁ μ₂ := Iff.rfl

/-- Bridge from `IsConstrainedTwoStageHalf2Step` to unscaled multipliers. -/
theorem isConstrainedTwoStageHalf2Step_unscaled_iff (Minv : E →L[ℝ] E) (gradV : E → E)
    (g : E → F) (b h : ℝ) (z₀ z₁ : E × E) (lam₀ lam₁ : F) :
    IsConstrainedTwoStageHalf2Step Minv gradV g b h z₀ z₁
        (((1 / 2 - b) * h) • lam₀) ((b * h) • lam₁) ↔
      (let p_mid := z₀.2 - ((1 / 2 - b) * h) • gradV z₀.1 +
        ((1 / 2 - b) * h) • (fderiv ℝ g z₀.1).adjoint lam₀
      z₁.1 = z₀.1 + (h / 2) • Minv p_mid ∧
        z₁.2 = p_mid - (b * h) • gradV z₁.1 + (b * h) • (fderiv ℝ g z₁.1).adjoint lam₁ ∧
        g z₁.1 = 0 ∧ fderiv ℝ g z₁.1 (Minv z₁.2) = 0) :=
  isGeneralizedRattleStep_smul_iff Minv gradV g ((1 / 2 - b) * h) (h / 2) (b * h)
    z₀ z₁ lam₀ lam₁

/-- Full constrained two-stage splitting step `(z₀ → z_mid → z₁)` composing Half1 and Half2. -/
def IsConstrainedTwoStageStep (Minv : E →L[ℝ] E) (gradV : E → E) (g : E → F)
    (b h : ℝ) (z₀ z_mid z₁ : E × E) (μ₁ μ₂ μ₃ μ₄ : F) : Prop :=
  IsConstrainedTwoStageHalf1Step Minv gradV g b h z₀ z_mid μ₁ μ₂ ∧
    IsConstrainedTwoStageHalf2Step Minv gradV g b h z_mid z₁ μ₃ μ₄

lemma isConstrainedTwoStageStep_def (Minv : E →L[ℝ] E) (gradV : E → E) (g : E → F)
    (b h : ℝ) (z₀ z_mid z₁ : E × E) (μ₁ μ₂ μ₃ μ₄ : F) :
    IsConstrainedTwoStageStep Minv gradV g b h z₀ z_mid z₁ μ₁ μ₂ μ₃ μ₄ =
      (IsConstrainedTwoStageHalf1Step Minv gradV g b h z₀ z_mid μ₁ μ₂ ∧
        IsConstrainedTwoStageHalf2Step Minv gradV g b h z_mid z₁ μ₃ μ₄) := rfl

@[simp, grind =] lemma isConstrainedTwoStageStep_iff {Minv : E →L[ℝ] E} {gradV : E → E}
    {g : E → F} {b h : ℝ} {z₀ z_mid z₁ : E × E} {μ₁ μ₂ μ₃ μ₄ : F} :
    IsConstrainedTwoStageStep Minv gradV g b h z₀ z_mid z₁ μ₁ μ₂ μ₃ μ₄ ↔
      (IsConstrainedTwoStageHalf1Step Minv gradV g b h z₀ z_mid μ₁ μ₂ ∧
        IsConstrainedTwoStageHalf2Step Minv gradV g b h z_mid z₁ μ₃ μ₄) := Iff.rfl

/-- Midpoint constrained state from `IsConstrainedTwoStageStep`. -/
lemma IsConstrainedTwoStageStep.state_mid {Minv : E →L[ℝ] E} {gradV : E → E} {g : E → F}
    {b h : ℝ} {z₀ z_mid z₁ : E × E} {μ₁ μ₂ μ₃ μ₄ : F}
    (hs : IsConstrainedTwoStageStep Minv gradV g b h z₀ z_mid z₁ μ₁ μ₂ μ₃ μ₄) :
    IsConstrainedState g Minv z_mid := hs.1.state_final

/-- Final constrained state from `IsConstrainedTwoStageStep`. -/
lemma IsConstrainedTwoStageStep.state_final {Minv : E →L[ℝ] E} {gradV : E → E} {g : E → F}
    {b h : ℝ} {z₀ z_mid z₁ : E × E} {μ₁ μ₂ μ₃ μ₄ : F}
    (hs : IsConstrainedTwoStageStep Minv gradV g b h z₀ z_mid z₁ μ₁ μ₂ μ₃ μ₄) :
    IsConstrainedState g Minv z₁ := hs.2.state_final

end RattlePredicates

/-! ### 2. Canonical Symplectic Form and Hessian Symmetry -/

section SymplecticForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Canonical symplectic $2$-form `⟪u.1, v.2⟫_ℝ - ⟪u.2, v.1⟫_ℝ` on `(q, p) ∈ E × E`. -/
def canonicalSymplecticForm (u v : E × E) : ℝ := ⟪u.1, v.2⟫_ℝ - ⟪u.2, v.1⟫_ℝ

lemma canonicalSymplecticForm_def (u v : E × E) :
    canonicalSymplecticForm u v = ⟪u.1, v.2⟫_ℝ - ⟪u.2, v.1⟫_ℝ := rfl

@[simp, grind =] lemma canonicalSymplecticForm_apply (u v : E × E) :
    canonicalSymplecticForm u v = ⟪u.1, v.2⟫_ℝ - ⟪u.2, v.1⟫_ℝ := rfl

/-- Over a real inner product space, `canonicalSymplecticForm` agrees identically with
`SeparableSplitting.pairingSymplecticForm`. -/
theorem canonicalSymplecticForm_eq_pairingSymplecticForm (u v : E × E) :
    canonicalSymplecticForm u v = SeparableSplitting.pairingSymplecticForm u v := by
  simp only [canonicalSymplecticForm_apply, SeparableSplitting.pairingSymplecticForm_apply,
    real_inner_comm]

/-- Swapping `(q, p) ↦ (p, q)` negates `SeparableSplitting.pairingSymplecticForm` relative to
`canonicalSymplecticForm`. -/
theorem pairingSymplecticForm_swap (u v : E × E) :
    SeparableSplitting.pairingSymplecticForm u.swap v.swap = -canonicalSymplecticForm u v := by
  rw [← canonicalSymplecticForm_eq_pairingSymplecticForm]
  simp only [canonicalSymplecticForm_apply, Prod.fst_swap, Prod.snd_swap, real_inner_comm]; ring

/-- Swapping `(q, p)` coordinates negates `canonicalSymplecticForm`. -/
theorem canonicalSymplecticForm_swap (u v : E × E) :
    canonicalSymplecticForm u.swap v.swap = -canonicalSymplecticForm u v := by
  rw [canonicalSymplecticForm_eq_pairingSymplecticForm, pairingSymplecticForm_swap]

/-- Skew-symmetry of `canonicalSymplecticForm`. -/
theorem canonicalSymplecticForm_antisymm (u v : E × E) :
    canonicalSymplecticForm u v = -canonicalSymplecticForm v u := by
  simp only [canonicalSymplecticForm_eq_pairingSymplecticForm]
  exact SeparableSplitting.pairingSymplecticForm_antisymm u v

/-- Left nondegeneracy of `canonicalSymplecticForm`. -/
theorem canonicalSymplecticForm_nondegenerate_left {u : E × E}
    (hu : ∀ v : E × E, canonicalSymplecticForm u v = 0) : u = 0 :=
  SeparableSplitting.pairingSymplecticForm_nondegenerate_left fun v ↦
    (canonicalSymplecticForm_eq_pairingSymplecticForm u v).symm.trans (hu v)
end SymplecticForm

section ConstrainedSymplectic
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map `Φ : E × E → E × E` is constrained-symplectic at `z₀` with respect to `g` if it admits
a Fréchet derivative `L` at `z₀` mapping constrained tangents at `z₀.1` to constrained tangents at
`(Φ z₀).1` and preserving `canonicalSymplecticForm` on constrained tangent pairs. -/
def IsConstrainedSymplecticAt (g : E → F) (Φ : E × E → E × E) (z₀ : E × E) : Prop :=
  ∃ L : (E × E) →L[ℝ] (E × E), HasFDerivAt Φ L z₀ ∧
    (∀ u : E × E, IsConstrainedTangent g z₀.1 u → IsConstrainedTangent g (Φ z₀).1 (L u)) ∧
    ∀ u v : E × E, IsConstrainedTangent g z₀.1 u → IsConstrainedTangent g z₀.1 v →
      canonicalSymplecticForm (L u) (L v) = canonicalSymplecticForm u v

lemma isConstrainedSymplecticAt_def (g : E → F) (Φ : E × E → E × E) (z₀ : E × E) :
    IsConstrainedSymplecticAt g Φ z₀ =
      (∃ L : (E × E) →L[ℝ] (E × E), HasFDerivAt Φ L z₀ ∧
        (∀ u : E × E, IsConstrainedTangent g z₀.1 u → IsConstrainedTangent g (Φ z₀).1 (L u)) ∧
        ∀ u v : E × E, IsConstrainedTangent g z₀.1 u → IsConstrainedTangent g z₀.1 v →
          canonicalSymplecticForm (L u) (L v) = canonicalSymplecticForm u v) := rfl

@[simp, grind =] lemma isConstrainedSymplecticAt_iff {g : E → F} {Φ : E × E → E × E}
    {z₀ : E × E} :
    IsConstrainedSymplecticAt g Φ z₀ ↔
      ∃ L : (E × E) →L[ℝ] (E × E), HasFDerivAt Φ L z₀ ∧
        (∀ u : E × E, IsConstrainedTangent g z₀.1 u → IsConstrainedTangent g (Φ z₀).1 (L u)) ∧
        ∀ u v : E × E, IsConstrainedTangent g z₀.1 u → IsConstrainedTangent g z₀.1 v →
          canonicalSymplecticForm (L u) (L v) = canonicalSymplecticForm u v := Iff.rfl

/-- The identity map on `E × E` is constrained-symplectic at every point. -/
theorem isConstrainedSymplecticAt_id (g : E → F) (z₀ : E × E) :
    IsConstrainedSymplecticAt g (id : E × E → E × E) z₀ :=
  ⟨ContinuousLinearMap.id ℝ (E × E), hasFDerivAt_id z₀, fun _ h ↦ h, fun _ _ _ _ ↦ rfl⟩

/-- **Composition Theorem**: composing two constrained-symplectic differentiable maps preserves
tangency and the canonical symplectic $2$-form on constrained tangent vectors. -/
theorem IsConstrainedSymplecticAt.comp {g : E → F} {Φ₁ Φ₂ : E × E → E × E} {z₀ : E × E}
    (h₂ : IsConstrainedSymplecticAt g Φ₂ (Φ₁ z₀)) (h₁ : IsConstrainedSymplecticAt g Φ₁ z₀) :
    IsConstrainedSymplecticAt g (Φ₂ ∘ Φ₁) z₀ := by
  rcases h₂ with ⟨L₂, hL₂, htan₂, hsym₂⟩
  rcases h₁ with ⟨L₁, hL₁, htan₁, hsym₁⟩
  refine ⟨L₂.comp L₁, hL₂.comp z₀ hL₁, fun u hu ↦ htan₂ (L₁ u) (htan₁ u hu), ?_⟩
  intro u v hu hv
  exact (hsym₂ (L₁ u) (L₁ v) (htan₁ u hu) (htan₁ v hv)).trans (hsym₁ u v hu hv)

/-- Iterates of a constrained-symplectic map along an invariant set `S` remain
constrained-symplectic on `S`. -/
theorem IsConstrainedSymplecticAt.iterate_on {g : E → F} {Φ : E × E → E × E} {S : Set (E × E)}
    (hS : ∀ z ∈ S, Φ z ∈ S ∧ IsConstrainedSymplecticAt g Φ z) (n : ℕ) {z₀ : E × E}
    (hz₀ : z₀ ∈ S) : Φ^[n] z₀ ∈ S ∧ IsConstrainedSymplecticAt g (Φ^[n]) z₀ := by
  induction n generalizing z₀ with
  | zero => exact ⟨hz₀, isConstrainedSymplecticAt_id g z₀⟩
  | succ k ih =>
    have hcomp : Φ^[k + 1] = Φ ∘ Φ^[k] := funext (Function.iterate_succ_apply' Φ k)
    obtain ⟨hkS, hkSym⟩ := ih hz₀
    obtain ⟨hnextS, hnextSym⟩ := hS (Φ^[k] z₀) hkS
    rw [hcomp]; exact ⟨hnextS, hnextSym.comp hkSym⟩

/-- Extraction of `SeparableSplitting.pairingSymplecticForm` preservation in swapped `(p, q)`
coordinates from `IsConstrainedSymplecticAt`. -/
theorem IsConstrainedSymplecticAt.pairingSymplecticForm_swap {g : E → F} {Φ : E × E → E × E}
    {DΦ : (E × E) →L[ℝ] (E × E)} {z₀ : E × E} (hsym : IsConstrainedSymplecticAt g Φ z₀)
    (hΦ : HasFDerivAt Φ DΦ z₀) {δz₁ δz₂ : E × E}
    (h₁ : IsConstrainedTangent g z₀.1 δz₁) (h₂ : IsConstrainedTangent g z₀.1 δz₂) :
    SeparableSplitting.pairingSymplecticForm (DΦ δz₁).swap (DΦ δz₂).swap =
      SeparableSplitting.pairingSymplecticForm δz₁.swap δz₂.swap := by
  rcases hsym with ⟨L, hL, _, hpres⟩
  have hEq : L = DΦ := hL.unique hΦ
  calc SeparableSplitting.pairingSymplecticForm (DΦ δz₁).swap (DΦ δz₂).swap
      = -canonicalSymplecticForm (DΦ δz₁) (DΦ δz₂) :=
          NumericalAnalysis.pairingSymplecticForm_swap _ _
    _ = -canonicalSymplecticForm (L δz₁) (L δz₂) := by rw [hEq]
    _ = -canonicalSymplecticForm δz₁ δz₂ := by rw [hpres δz₁ δz₂ h₁ h₂]
    _ = SeparableSplitting.pairingSymplecticForm δz₁.swap δz₂.swap :=
        (NumericalAnalysis.pairingSymplecticForm_swap _ _).symm

/-- For the zero constraint `g = 0`, `IsConstrainedSymplecticAt` coincides with
`SeparableSplitting.IsSymplecticFDerivAt`. -/
theorem isConstrainedSymplecticAt_zero_constraint_iff {Φ : E × E → E × E} {z₀ : E × E} :
    IsConstrainedSymplecticAt (fun _ : E ↦ (0 : F)) Φ z₀ ↔
      SeparableSplitting.IsSymplecticFDerivAt Φ z₀ := by
  simp only [isConstrainedSymplecticAt_iff, SeparableSplitting.isSymplecticFDerivAt_iff,
    SeparableSplitting.isSymplecticLinear_iff, isConstrainedTangent_zero_constraint,
    canonicalSymplecticForm_eq_pairingSymplecticForm, forall_const, true_and]
end ConstrainedSymplectic

section HessianSymmetry

private noncomputable def dualSymmCLM (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : StrongDual ℝ E →L[ℝ] E where
  toFun := (InnerProductSpace.toDual ℝ E).symm
  map_add' := map_add _
  map_smul' r l := by simp
  cont := (InnerProductSpace.toDual ℝ E).symm.continuous

private noncomputable def adjointCLM (E F : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) where
  toFun := ContinuousLinearMap.adjoint
  map_add' := map_add _
  map_smul' r T := by simp
  cont := ContinuousLinearMap.adjoint.continuous

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Hessian Symmetry Lemma**: if `g : E → F` is $C^2$ at `q`, then for every multiplier `μ : F`
the map `x ↦ (fderiv ℝ g x).adjoint μ` is Fréchet differentiable at `q` with symmetric derivative
`H : E →L[ℝ] E` (`∀ u v, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ`). -/
theorem hasSymmetricFDerivAt_adjoint_fderiv {g : E → F} {q : E}
    (hg : ContDiffAt ℝ 2 g q) (μ : F) :
    ∃ H : E →L[ℝ] E, HasFDerivAt (fun x ↦ (fderiv ℝ g x).adjoint μ) H q ∧
        ∀ u v : E, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ := by
  let ψ : E → ℝ := fun x ↦ ⟪μ, g x⟫_ℝ
  have hψ_cd : ContDiffAt ℝ 2 ψ q := contDiffAt_const.inner ℝ hg
  have hψ_symm : IsSymmSndFDerivAt ℝ ψ q := hψ_cd.isSymmSndFDerivAt (by simp)
  have hψ_fderiv : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) q) q :=
    ((hψ_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  let H : E →L[ℝ] E := (dualSymmCLM E).comp (fderiv ℝ (fderiv ℝ ψ) q)
  have hdual : HasFDerivAt (fun x ↦ dualSymmCLM E (fderiv ℝ ψ x)) H q :=
    (dualSymmCLM E).hasFDerivAt.comp q hψ_fderiv
  have hnhds : ∀ᶠ x in 𝓝 q, DifferentiableAt ℝ g x :=
    (hg.eventually (by simp)).mono fun _ hx ↦ hx.differentiableAt two_ne_zero
  have heq : (fun x ↦ (fderiv ℝ g x).adjoint μ) =ᶠ[𝓝 q]
      fun x ↦ dualSymmCLM E (fderiv ℝ ψ x) := by
    filter_upwards [hnhds] with x hx
    have hψ_x : HasFDerivAt ψ ((innerSL ℝ μ).comp (fderiv ℝ g x)) x :=
      (innerSL ℝ μ).hasFDerivAt.comp x hx.hasFDerivAt
    refine ext_inner_right ℝ fun v ↦ ?_
    have h1 : ⟪(fderiv ℝ g x).adjoint μ, v⟫_ℝ = ⟪μ, fderiv ℝ g x v⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    have h2 : ⟪dualSymmCLM E (fderiv ℝ ψ x), v⟫_ℝ = fderiv ℝ ψ x v :=
      InnerProductSpace.toDual_symm_apply
    rw [h1, h2, hψ_x.fderiv]; rfl
  refine ⟨H, hdual.congr_of_eventuallyEq heq, fun u v ↦ ?_⟩
  have hHu : ⟪H u, v⟫_ℝ = fderiv ℝ (fderiv ℝ ψ) q u v := InnerProductSpace.toDual_symm_apply
  have hHv : ⟪H v, u⟫_ℝ = fderiv ℝ (fderiv ℝ ψ) q v u := InnerProductSpace.toDual_symm_apply
  rw [hHu, hψ_symm.eq u v, ← hHv, real_inner_comm]

/-- For any $C^2$ scalar potential `V : E → ℝ`, the Riesz gradient
`x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V x)` has a symmetric Fréchet derivative at
`q`. -/
theorem hasSymmetricFDerivAt_rieszGrad {V : E → ℝ} {q : E} (hV : ContDiffAt ℝ 2 V q) :
    ∃ L : E →L[ℝ] E,
      HasFDerivAt (fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V x)) L q ∧
        ∀ u v : E, ⟪L u, v⟫_ℝ = ⟪u, L v⟫_ℝ := by
  have hV_symm : IsSymmSndFDerivAt ℝ V q := hV.isSymmSndFDerivAt (by simp)
  have hV_fderiv : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) q) q :=
    ((hV.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  let L : E →L[ℝ] E := (dualSymmCLM E).comp (fderiv ℝ (fderiv ℝ V) q)
  refine ⟨L, (dualSymmCLM E).hasFDerivAt.comp q hV_fderiv, fun u v ↦ ?_⟩
  have hLu : ⟪L u, v⟫_ℝ = fderiv ℝ (fderiv ℝ V) q u v := InnerProductSpace.toDual_symm_apply
  have hLv : ⟪L v, u⟫_ℝ = fderiv ℝ (fderiv ℝ V) q v u := InnerProductSpace.toDual_symm_apply
  rw [hLu, hV_symm.eq u v, ← hLv, real_inner_comm]

/-- Derivative formula for the varying adjoint force `(fderiv ℝ g (x z)).adjoint (M z)` at `z₀`. -/
theorem hasFDerivAt_adjoint_fderiv_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : E → F} {x : W → E} {Dx : W →L[ℝ] E} {M : W → F} {DM : W →L[ℝ] F} {z₀ : W}
    (hg : ContDiffAt ℝ 2 g (x z₀)) (hx : HasFDerivAt x Dx z₀) (hM : HasFDerivAt M DM z₀) :
    ∃ H : E →L[ℝ] E, (∀ u v : E, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ) ∧
        HasFDerivAt (fun z ↦ (fderiv ℝ g (x z)).adjoint (M z))
          (H.comp Dx + ((fderiv ℝ g (x z₀)).adjoint).comp DM) z₀ := by
  obtain ⟨H, hH, hH_symm⟩ := hasSymmetricFDerivAt_adjoint_fderiv hg (M z₀)
  have hg_fderiv : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (x z₀)) (x z₀) :=
    ((hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hadj_x : HasFDerivAt (fun y ↦ adjointCLM E F (fderiv ℝ g y))
      ((adjointCLM E F).comp (fderiv ℝ (fderiv ℝ g) (x z₀))) (x z₀) :=
    (adjointCLM E F).hasFDerivAt.comp (x z₀) hg_fderiv
  have hadj_const : HasFDerivAt (fun y ↦ adjointCLM E F (fderiv ℝ g y) (M z₀))
      (((adjointCLM E F).comp (fderiv ℝ (fderiv ℝ g) (x z₀))).flip (M z₀)) (x z₀) := by
    simpa using hadj_x.clm_apply (hasFDerivAt_const (M z₀) (x z₀))
  have hH_eq : H = ((adjointCLM E F).comp (fderiv ℝ (fderiv ℝ g) (x z₀))).flip (M z₀) :=
    hH.unique hadj_const
  have hadj_z : HasFDerivAt (fun z ↦ adjointCLM E F (fderiv ℝ g (x z)))
      (((adjointCLM E F).comp (fderiv ℝ (fderiv ℝ g) (x z₀))).comp Dx) z₀ :=
    hadj_x.comp z₀ hx
  have hprod : HasFDerivAt (fun z ↦ (fderiv ℝ g (x z)).adjoint (M z))
      ((fderiv ℝ g (x z₀)).adjoint.comp DM +
        (((adjointCLM E F).comp (fderiv ℝ (fderiv ℝ g) (x z₀))).comp Dx).flip (M z₀)) z₀ :=
    hadj_z.clm_apply hM
  refine ⟨H, hH_symm, ?_⟩
  have hder : (fderiv ℝ g (x z₀)).adjoint.comp DM +
      (((adjointCLM E F).comp (fderiv ℝ (fderiv ℝ g) (x z₀))).comp Dx).flip (M z₀) =
      H.comp Dx + (fderiv ℝ g (x z₀)).adjoint.comp DM := by
    ext w; simp [hH_eq]; abel
  rwa [hder] at hprod

end HessianSymmetry

/-! ### 3. Symplecticity of Generalized RATTLE and Two-Stage Constrained Integrators -/

section LeimkuhlerSkeel
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
/-- If `g (Φ z).1 = 0` holds near `z₀` and `g` is differentiable at `(Φ z₀).1`, then `DΦ` maps
every tangent vector into `IsConstrainedTangent g (Φ z₀).1`. -/
theorem isConstrainedTangent_of_eventually_eq_zero {g : E → F} {Φ : E × E → E × E}
    {DΦ : (E × E) →L[ℝ] (E × E)} {z₀ : E × E} (hΦ : HasFDerivAt Φ DΦ z₀)
    (hg : DifferentiableAt ℝ g (Φ z₀).1) (hzero : ∀ᶠ z in 𝓝 z₀, g (Φ z).1 = 0) :
    ∀ u : E × E, IsConstrainedTangent g (Φ z₀).1 (DΦ u) := by
  intro u
  have hcomp : HasFDerivAt (fun z ↦ g (Φ z).1)
      ((fderiv ℝ g (Φ z₀).1).comp ((ContinuousLinearMap.fst ℝ E E).comp DΦ)) z₀ :=
    hg.hasFDerivAt.comp z₀ (hasFDerivAt_fst.comp z₀ hΦ)
  have hconst0 : HasFDerivAt (fun _ : E × E ↦ (0 : F)) 0 z₀ :=
    hasFDerivAt_const (𝕜 := ℝ) (0 : F) z₀
  have hconst : HasFDerivAt (fun z ↦ g (Φ z).1) 0 z₀ :=
    hconst0.congr_of_eventuallyEq hzero
  simpa [IsConstrainedTangent] using DFunLike.congr_fun (hcomp.unique hconst) u

private lemma symplectic_kick_step {δq δq' δp δp' δp_next δp_next' : E}
    {A : E →L[ℝ] E} {G : E →L[ℝ] F} {m m' : F}
    (hA : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (hδp : δp_next = δp + A δq + G.adjoint m) (hδp' : δp_next' = δp' + A δq' + G.adjoint m')
    (hG : G δq = 0) (hG' : G δq' = 0) :
    ⟪δq, δp_next'⟫_ℝ - ⟪δp_next, δq'⟫_ℝ = ⟪δq, δp'⟫_ℝ - ⟪δp, δq'⟫_ℝ := by
  rw [hδp, hδp', inner_add_right, inner_add_right, inner_add_left, inner_add_left]
  have hsymA : ⟪δq, A δq'⟫_ℝ - ⟪A δq, δq'⟫_ℝ = 0 := by rw [hA δq δq', sub_self]
  have hGm : ⟪δq, G.adjoint m'⟫_ℝ = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_right, hG, inner_zero_left]
  have hGm' : ⟪G.adjoint m, δq'⟫_ℝ = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_left, hG', inner_zero_right]
  linarith

omit [CompleteSpace E] in
private lemma symplectic_drift_step {δq δq' δq_next δq_next' δp δp' : E}
    {Minv : E →L[ℝ] E} (a : ℝ) (hMinv : ∀ u v : E, ⟪Minv u, v⟫_ℝ = ⟪u, Minv v⟫_ℝ)
    (hδq : δq_next = δq + a • Minv δp) (hδq' : δq_next' = δq' + a • Minv δp') :
    ⟪δq_next, δp'⟫_ℝ - ⟪δp, δq_next'⟫_ℝ = ⟪δq, δp'⟫_ℝ - ⟪δp, δq'⟫_ℝ := by
  rw [hδq, hδq', inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [hMinv δp δp']
  ring

/-- **Leimkuhler–Skeel Generalized RATTLE Symplecticity Theorem (Branch Update Form)**:
preserves `SeparableSplitting.pairingSymplecticForm ∘ Prod.swap` on constrained tangent pairs. -/
theorem isGeneralizedRattleUpdate_symplectic {Minv : E →L[ℝ] E} {gradV : E → E} {g : E → F}
    {c₁ a c₂ : ℝ} {Φ : E × E → E × E} {DΦ : (E × E) →L[ℝ] (E × E)}
    {M₁ M₂ : E × E → F} {DM₁ DM₂ : (E × E) →L[ℝ] F} {z₀ : E × E}
    (hMinv : ∀ u v : E, ⟪Minv u, v⟫_ℝ = ⟪u, Minv v⟫_ℝ)
    (hgradV₀ : ∃ L₀ : E →L[ℝ] E,
      HasFDerivAt gradV L₀ z₀.1 ∧ ∀ u v : E, ⟪L₀ u, v⟫_ℝ = ⟪u, L₀ v⟫_ℝ)
    (hgradV₁ : ∃ L₁ : E →L[ℝ] E,
      HasFDerivAt gradV L₁ (Φ z₀).1 ∧ ∀ u v : E, ⟪L₁ u, v⟫_ℝ = ⟪u, L₁ v⟫_ℝ)
    (hg₀ : ContDiffAt ℝ 2 g z₀.1) (hg₁ : ContDiffAt ℝ 2 g (Φ z₀).1)
    (hΦ : HasFDerivAt Φ DΦ z₀) (hM₁ : HasFDerivAt M₁ DM₁ z₀) (hM₂ : HasFDerivAt M₂ DM₂ z₀)
    (hpos : ∀ᶠ z in 𝓝 z₀,
      (Φ z).1 = z.1 + a • Minv (z.2 - c₁ • gradV z.1 + (fderiv ℝ g z.1).adjoint (M₁ z)))
    (hmom : ∀ᶠ z in 𝓝 z₀,
      (Φ z).2 = (z.2 - c₁ • gradV z.1 + (fderiv ℝ g z.1).adjoint (M₁ z)) -
        c₂ • gradV (Φ z).1 + (fderiv ℝ g (Φ z).1).adjoint (M₂ z))
    {δz₁ δz₂ : E × E} (hδ₁₀ : IsConstrainedTangent g z₀.1 δz₁)
    (hδ₂₀ : IsConstrainedTangent g z₀.1 δz₂)
    (hδ₁₁ : IsConstrainedTangent g (Φ z₀).1 (DΦ δz₁))
    (hδ₂₁ : IsConstrainedTangent g (Φ z₀).1 (DΦ δz₂)) :
    SeparableSplitting.pairingSymplecticForm (DΦ δz₁).swap (DΦ δz₂).swap =
      SeparableSplitting.pairingSymplecticForm δz₁.swap δz₂.swap := by
  rcases hgradV₀ with ⟨L₀, hL₀, hL₀_symm⟩
  rcases hgradV₁ with ⟨L₁, hL₁, hL₁_symm⟩
  let p_mid : E × E → E := fun z ↦ z.2 - c₁ • gradV z.1 + (fderiv ℝ g z.1).adjoint (M₁ z)
  have hfst : HasFDerivAt (fun z : E × E ↦ z.1) (ContinuousLinearMap.fst ℝ E E) z₀ :=
    hasFDerivAt_fst
  have hΦ₁_eq : HasFDerivAt (fun z ↦ (Φ z).1) ((ContinuousLinearMap.fst ℝ E E).comp DΦ) z₀ :=
    hasFDerivAt_fst.comp z₀ hΦ
  obtain ⟨H₀, hH₀_symm, hAdj₀⟩ :=
    hasFDerivAt_adjoint_fderiv_apply (x := fun z : E × E ↦ z.1) hg₀ hfst hM₁
  obtain ⟨H₁, hH₁_symm, hAdj₁⟩ :=
    hasFDerivAt_adjoint_fderiv_apply (x := fun z ↦ (Φ z).1) hg₁ hΦ₁_eq hM₂
  let A₀ : E →L[ℝ] E := H₀ - c₁ • L₀
  let A₁ : E →L[ℝ] E := H₁ - c₂ • L₁
  have hA₀_symm : ∀ u v : E, ⟪A₀ u, v⟫_ℝ = ⟪u, A₀ v⟫_ℝ := fun u v ↦ by
    simp only [A₀, sub_apply, smul_apply,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hH₀_symm u v, hL₀_symm u v]
  have hA₁_symm : ∀ u v : E, ⟪A₁ u, v⟫_ℝ = ⟪u, A₁ v⟫_ℝ := fun u v ↦ by
    simp only [A₁, sub_apply, smul_apply,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hH₁_symm u v, hL₁_symm u v]
  let Dp_mid : (E × E) →L[ℝ] E :=
    ContinuousLinearMap.snd ℝ E E + A₀.comp (ContinuousLinearMap.fst ℝ E E) +
      ((fderiv ℝ g z₀.1).adjoint).comp DM₁
  have hp_mid_der : HasFDerivAt p_mid Dp_mid z₀ := by
    have h1 := hasFDerivAt_snd.sub ((hL₀.comp z₀ hasFDerivAt_fst).const_smul c₁) |>.add hAdj₀
    have hder : ContinuousLinearMap.snd ℝ E E - c₁ • L₀.comp (ContinuousLinearMap.fst ℝ E E) +
        (H₀.comp (ContinuousLinearMap.fst ℝ E E) + ((fderiv ℝ g z₀.1).adjoint).comp DM₁) =
        Dp_mid := by
      ext w
      · simp [Dp_mid, A₀]; abel
      · simp [Dp_mid, A₀]
    rwa [hder] at h1
  have hDΦ₁ : (ContinuousLinearMap.fst ℝ E E).comp DΦ =
      ContinuousLinearMap.fst ℝ E E + a • Minv.comp Dp_mid :=
    hΦ₁_eq.unique ((hasFDerivAt_fst.add
      ((Minv.hasFDerivAt.comp z₀ hp_mid_der).const_smul a)).congr_of_eventuallyEq hpos)
  have hΦ₂_eq : HasFDerivAt (fun z ↦ (Φ z).2) ((ContinuousLinearMap.snd ℝ E E).comp DΦ) z₀ :=
    hasFDerivAt_snd.comp z₀ hΦ
  have hΦ₂_rhs : HasFDerivAt (fun z ↦ p_mid z - c₂ • gradV (Φ z).1 +
      (fderiv ℝ g (Φ z).1).adjoint (M₂ z))
      (Dp_mid + A₁.comp ((ContinuousLinearMap.fst ℝ E E).comp DΦ) +
        ((fderiv ℝ g (Φ z₀).1).adjoint).comp DM₂) z₀ := by
    have h1 := (hp_mid_der.sub ((hL₁.comp z₀ hΦ₁_eq).const_smul c₂)).add hAdj₁
    have hder : Dp_mid - c₂ • L₁.comp ((ContinuousLinearMap.fst ℝ E E).comp DΦ) +
        (H₁.comp ((ContinuousLinearMap.fst ℝ E E).comp DΦ) +
          ((fderiv ℝ g (Φ z₀).1).adjoint).comp DM₂) =
        Dp_mid + A₁.comp ((ContinuousLinearMap.fst ℝ E E).comp DΦ) +
          ((fderiv ℝ g (Φ z₀).1).adjoint).comp DM₂ := by
      ext w <;> (simp [A₁]; abel)
    rwa [hder] at h1
  have hDΦ₂ : (ContinuousLinearMap.snd ℝ E E).comp DΦ =
      Dp_mid + A₁.comp ((ContinuousLinearMap.fst ℝ E E).comp DΦ) +
        ((fderiv ℝ g (Φ z₀).1).adjoint).comp DM₂ :=
    hΦ₂_eq.unique (hΦ₂_rhs.congr_of_eventuallyEq hmom)
  have hq₁ : ∀ δz : E × E, (DΦ δz).1 = δz.1 + a • Minv (Dp_mid δz) := fun δz ↦ by
    simpa using DFunLike.congr_fun hDΦ₁ δz
  have hp₁ : ∀ δz : E × E, (DΦ δz).2 =
      Dp_mid δz + A₁ (DΦ δz).1 + (fderiv ℝ g (Φ z₀).1).adjoint (DM₂ δz) := fun δz ↦ by
    simpa using DFunLike.congr_fun hDΦ₂ δz
  have hDp_mid : ∀ δz : E × E,
      Dp_mid δz = δz.2 + A₀ δz.1 + (fderiv ℝ g z₀.1).adjoint (DM₁ δz) := fun _ ↦ rfl
  have hk₁ := symplectic_kick_step hA₀_symm (hDp_mid δz₁) (hDp_mid δz₂) hδ₁₀ hδ₂₀
  have hd := symplectic_drift_step a hMinv (hq₁ δz₁) (hq₁ δz₂)
  have hk₂ := symplectic_kick_step hA₁_symm (hp₁ δz₁) (hp₁ δz₂) hδ₁₁ hδ₂₁
  rw [pairingSymplecticForm_swap, pairingSymplecticForm_swap]
  simp only [canonicalSymplecticForm_apply]
  linarith

/-- **Generalized RATTLE Half-Step Symplecticity Theorem**: any local differentiable branch
`(Φ, M₁, M₂)` of `IsGeneralizedRattleStep` around `z₀` satisfies
`IsConstrainedSymplecticAt g Φ z₀`. -/
theorem isGeneralizedRattleStep_symplectic {Minv : E →L[ℝ] E} {gradV : E → E} {g : E → F}
    {c₁ a c₂ : ℝ} {Φ : E × E → E × E} {DΦ : (E × E) →L[ℝ] (E × E)}
    {M₁ M₂ : E × E → F} {DM₁ DM₂ : (E × E) →L[ℝ] F} {z₀ : E × E}
    (hMinv : ∀ u v : E, ⟪Minv u, v⟫_ℝ = ⟪u, Minv v⟫_ℝ)
    (hgradV₀ : ∃ L₀ : E →L[ℝ] E,
      HasFDerivAt gradV L₀ z₀.1 ∧ ∀ u v : E, ⟪L₀ u, v⟫_ℝ = ⟪u, L₀ v⟫_ℝ)
    (hgradV₁ : ∃ L₁ : E →L[ℝ] E,
      HasFDerivAt gradV L₁ (Φ z₀).1 ∧ ∀ u v : E, ⟪L₁ u, v⟫_ℝ = ⟪u, L₁ v⟫_ℝ)
    (hg₀ : ContDiffAt ℝ 2 g z₀.1) (hg₁ : ContDiffAt ℝ 2 g (Φ z₀).1)
    (hΦ : HasFDerivAt Φ DΦ z₀) (hM₁ : HasFDerivAt M₁ DM₁ z₀) (hM₂ : HasFDerivAt M₂ DM₂ z₀)
    (hstep : ∀ᶠ z in 𝓝 z₀,
      IsGeneralizedRattleStep Minv gradV g c₁ a c₂ z (Φ z) (M₁ z) (M₂ z)) :
    IsConstrainedSymplecticAt g Φ z₀ := by
  have htan_all : ∀ u : E × E, IsConstrainedTangent g (Φ z₀).1 (DΦ u) :=
    isConstrainedTangent_of_eventually_eq_zero hΦ (hg₁.differentiableAt two_ne_zero)
      (hstep.mono fun z hz ↦ hz.2.2.1)
  refine ⟨DΦ, hΦ, fun u _ ↦ htan_all u, fun δz₁ δz₂ h₁ h₂ ↦ ?_⟩
  have hswap := isGeneralizedRattleUpdate_symplectic hMinv hgradV₀ hgradV₁ hg₀ hg₁ hΦ hM₁ hM₂
    (hstep.mono fun z hz ↦ hz.1) (hstep.mono fun z hz ↦ hz.2.1)
    h₁ h₂ (htan_all δz₁) (htan_all δz₂)
  rw [pairingSymplecticForm_swap, pairingSymplecticForm_swap] at hswap; linarith

/-- Swapped `SeparableSplitting.pairingSymplecticForm` preservation corollary for a local
differentiable branch of `IsGeneralizedRattleStep`. -/
theorem isGeneralizedRattleStep_pairingSymplecticForm_swap {Minv : E →L[ℝ] E} {gradV : E → E}
    {g : E → F} {c₁ a c₂ : ℝ} {Φ : E × E → E × E} {DΦ : (E × E) →L[ℝ] (E × E)}
    {M₁ M₂ : E × E → F} {DM₁ DM₂ : (E × E) →L[ℝ] F} {z₀ : E × E}
    (hMinv : ∀ u v : E, ⟪Minv u, v⟫_ℝ = ⟪u, Minv v⟫_ℝ)
    (hgradV₀ : ∃ L₀ : E →L[ℝ] E,
      HasFDerivAt gradV L₀ z₀.1 ∧ ∀ u v : E, ⟪L₀ u, v⟫_ℝ = ⟪u, L₀ v⟫_ℝ)
    (hgradV₁ : ∃ L₁ : E →L[ℝ] E,
      HasFDerivAt gradV L₁ (Φ z₀).1 ∧ ∀ u v : E, ⟪L₁ u, v⟫_ℝ = ⟪u, L₁ v⟫_ℝ)
    (hg₀ : ContDiffAt ℝ 2 g z₀.1) (hg₁ : ContDiffAt ℝ 2 g (Φ z₀).1)
    (hΦ : HasFDerivAt Φ DΦ z₀) (hM₁ : HasFDerivAt M₁ DM₁ z₀) (hM₂ : HasFDerivAt M₂ DM₂ z₀)
    (hstep : ∀ᶠ z in 𝓝 z₀,
      IsGeneralizedRattleStep Minv gradV g c₁ a c₂ z (Φ z) (M₁ z) (M₂ z))
    {δz₁ δz₂ : E × E} (hδ₁ : IsConstrainedTangent g z₀.1 δz₁)
    (hδ₂ : IsConstrainedTangent g z₀.1 δz₂) :
    SeparableSplitting.pairingSymplecticForm (DΦ δz₁).swap (DΦ δz₂).swap =
      SeparableSplitting.pairingSymplecticForm δz₁.swap δz₂.swap :=
  (isGeneralizedRattleStep_symplectic hMinv hgradV₀ hgradV₁ hg₀ hg₁ hΦ hM₁ hM₂ hstep)
    |>.pairingSymplecticForm_swap hΦ hδ₁ hδ₂

/-- Symplecticity of the first constrained two-stage half-step `IsConstrainedTwoStageHalf1Step`. -/
theorem isConstrainedTwoStageHalf1Step_symplectic {Minv : E →L[ℝ] E} {gradV : E → E} {g : E → F}
    {b h : ℝ} {Φ : E × E → E × E} {DΦ : (E × E) →L[ℝ] (E × E)}
    {M₁ M₂ : E × E → F} {DM₁ DM₂ : (E × E) →L[ℝ] F} {z₀ : E × E}
    (hMinv : ∀ u v : E, ⟪Minv u, v⟫_ℝ = ⟪u, Minv v⟫_ℝ)
    (hgradV₀ : ∃ L₀ : E →L[ℝ] E,
      HasFDerivAt gradV L₀ z₀.1 ∧ ∀ u v : E, ⟪L₀ u, v⟫_ℝ = ⟪u, L₀ v⟫_ℝ)
    (hgradV₁ : ∃ L₁ : E →L[ℝ] E,
      HasFDerivAt gradV L₁ (Φ z₀).1 ∧ ∀ u v : E, ⟪L₁ u, v⟫_ℝ = ⟪u, L₁ v⟫_ℝ)
    (hg₀ : ContDiffAt ℝ 2 g z₀.1) (hg₁ : ContDiffAt ℝ 2 g (Φ z₀).1)
    (hΦ : HasFDerivAt Φ DΦ z₀) (hM₁ : HasFDerivAt M₁ DM₁ z₀) (hM₂ : HasFDerivAt M₂ DM₂ z₀)
    (hstep : ∀ᶠ z in 𝓝 z₀,
      IsConstrainedTwoStageHalf1Step Minv gradV g b h z (Φ z) (M₁ z) (M₂ z)) :
    IsConstrainedSymplecticAt g Φ z₀ :=
  isGeneralizedRattleStep_symplectic hMinv hgradV₀ hgradV₁ hg₀ hg₁ hΦ hM₁ hM₂ hstep

/-- Symplecticity of the second constrained two-stage half-step `IsConstrainedTwoStageHalf2Step`. -/
theorem isConstrainedTwoStageHalf2Step_symplectic {Minv : E →L[ℝ] E} {gradV : E → E} {g : E → F}
    {b h : ℝ} {Φ : E × E → E × E} {DΦ : (E × E) →L[ℝ] (E × E)}
    {M₁ M₂ : E × E → F} {DM₁ DM₂ : (E × E) →L[ℝ] F} {z₀ : E × E}
    (hMinv : ∀ u v : E, ⟪Minv u, v⟫_ℝ = ⟪u, Minv v⟫_ℝ)
    (hgradV₀ : ∃ L₀ : E →L[ℝ] E,
      HasFDerivAt gradV L₀ z₀.1 ∧ ∀ u v : E, ⟪L₀ u, v⟫_ℝ = ⟪u, L₀ v⟫_ℝ)
    (hgradV₁ : ∃ L₁ : E →L[ℝ] E,
      HasFDerivAt gradV L₁ (Φ z₀).1 ∧ ∀ u v : E, ⟪L₁ u, v⟫_ℝ = ⟪u, L₁ v⟫_ℝ)
    (hg₀ : ContDiffAt ℝ 2 g z₀.1) (hg₁ : ContDiffAt ℝ 2 g (Φ z₀).1)
    (hΦ : HasFDerivAt Φ DΦ z₀) (hM₁ : HasFDerivAt M₁ DM₁ z₀) (hM₂ : HasFDerivAt M₂ DM₂ z₀)
    (hstep : ∀ᶠ z in 𝓝 z₀,
      IsConstrainedTwoStageHalf2Step Minv gradV g b h z (Φ z) (M₁ z) (M₂ z)) :
    IsConstrainedSymplecticAt g Φ z₀ :=
  isGeneralizedRattleStep_symplectic hMinv hgradV₀ hgradV₁ hg₀ hg₁ hΦ hM₁ hM₂ hstep

/-- **Full Constrained Two-Stage Step Symplecticity Theorem**: composing a differentiable branch
`Φ₁` of Half1 at `z₀` with a differentiable branch `Φ₂` of Half2 at `Φ₁ z₀` yields a
constrained-symplectic full step `Φ₂ ∘ Φ₁` at `z₀`. -/
theorem isConstrainedTwoStageStep_symplectic {Minv : E →L[ℝ] E} {gradV : E → E} {g : E → F}
    {b h : ℝ} {Φ₁ Φ₂ : E × E → E × E} {DΦ₁ DΦ₂ : (E × E) →L[ℝ] (E × E)}
    {M₁₁ M₁₂ M₂₁ M₂₂ : E × E → F} {DM₁₁ DM₁₂ DM₂₁ DM₂₂ : (E × E) →L[ℝ] F} {z₀ : E × E}
    (hMinv : ∀ u v : E, ⟪Minv u, v⟫_ℝ = ⟪u, Minv v⟫_ℝ)
    (hgradV₀ : ∃ L₀ : E →L[ℝ] E,
      HasFDerivAt gradV L₀ z₀.1 ∧ ∀ u v : E, ⟪L₀ u, v⟫_ℝ = ⟪u, L₀ v⟫_ℝ)
    (hgradV₁ : ∃ L₁ : E →L[ℝ] E,
      HasFDerivAt gradV L₁ (Φ₁ z₀).1 ∧ ∀ u v : E, ⟪L₁ u, v⟫_ℝ = ⟪u, L₁ v⟫_ℝ)
    (hgradV₂ : ∃ L₂ : E →L[ℝ] E,
      HasFDerivAt gradV L₂ (Φ₂ (Φ₁ z₀)).1 ∧ ∀ u v : E, ⟪L₂ u, v⟫_ℝ = ⟪u, L₂ v⟫_ℝ)
    (hg₀ : ContDiffAt ℝ 2 g z₀.1) (hg₁ : ContDiffAt ℝ 2 g (Φ₁ z₀).1)
    (hg₂ : ContDiffAt ℝ 2 g (Φ₂ (Φ₁ z₀)).1)
    (hΦ₁ : HasFDerivAt Φ₁ DΦ₁ z₀) (hΦ₂ : HasFDerivAt Φ₂ DΦ₂ (Φ₁ z₀))
    (hM₁₁ : HasFDerivAt M₁₁ DM₁₁ z₀) (hM₁₂ : HasFDerivAt M₁₂ DM₁₂ z₀)
    (hM₂₁ : HasFDerivAt M₂₁ DM₂₁ (Φ₁ z₀)) (hM₂₂ : HasFDerivAt M₂₂ DM₂₂ (Φ₁ z₀))
    (hstep₁ : ∀ᶠ z in 𝓝 z₀,
      IsConstrainedTwoStageHalf1Step Minv gradV g b h z (Φ₁ z) (M₁₁ z) (M₁₂ z))
    (hstep₂ : ∀ᶠ z in 𝓝 (Φ₁ z₀),
      IsConstrainedTwoStageHalf2Step Minv gradV g b h z (Φ₂ z) (M₂₁ z) (M₂₂ z)) :
    IsConstrainedSymplecticAt g (Φ₂ ∘ Φ₁) z₀ :=
  (isConstrainedTwoStageHalf2Step_symplectic hMinv hgradV₁ hgradV₂ hg₁ hg₂
    hΦ₂ hM₂₁ hM₂₂ hstep₂).comp
    (isConstrainedTwoStageHalf1Step_symplectic hMinv hgradV₀ hgradV₁ hg₀ hg₁
      hΦ₁ hM₁₁ hM₁₂ hstep₁)

end LeimkuhlerSkeel

/-! ### 4. Algebraic and Geometric Properties -/

section AlgebraicProperties
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Time-reversal of a generalized RATTLE step** under step negation and reversed negated
weights/multipliers. -/
theorem IsGeneralizedRattleStep.reverse_neg {Minv : E →L[ℝ] E} {gradV : E → E} {g : E → F}
    {c₁ a c₂ : ℝ} {z₀ z₁ : E × E} {μ₁ μ₂ : F}
    (hstep : IsGeneralizedRattleStep Minv gradV g c₁ a c₂ z₀ z₁ μ₁ μ₂)
    (hz₀ : IsConstrainedState g Minv z₀) :
    IsGeneralizedRattleStep Minv gradV g (-c₂) (-a) (-c₁) z₁ z₀ (-μ₂) (-μ₁) := by
  rcases hstep with ⟨hq₁, hp₁, _, _⟩
  have hmid : z₁.2 - (-c₂) • gradV z₁.1 + (fderiv ℝ g z₁.1).adjoint (-μ₂) =
      z₀.2 - c₁ • gradV z₀.1 + (fderiv ℝ g z₀.1).adjoint μ₁ := by
    rw [hp₁, neg_smul, sub_neg_eq_add, map_neg]; abel
  refine ⟨?_, ?_, hz₀.1, hz₀.2⟩
  · rw [hmid, hq₁, neg_smul]; abel
  · rw [hmid, neg_smul, sub_neg_eq_add, map_neg]; abel

/-- **Velocity-flip time-reversal of a generalized RATTLE step** at `+h`. -/
theorem IsGeneralizedRattleStep.reverse_velFlip {Minv : E →L[ℝ] E} {gradV : E → E} {g : E → F}
    {c₁ a c₂ : ℝ} {z₀ z₁ : E × E} {μ₁ μ₂ : F}
    (hstep : IsGeneralizedRattleStep Minv gradV g c₁ a c₂ z₀ z₁ μ₁ μ₂)
    (hz₀ : IsConstrainedState g Minv z₀) :
    IsGeneralizedRattleStep Minv gradV g c₂ a c₁ (z₁.1, -z₁.2) (z₀.1, -z₀.2) μ₂ μ₁ := by
  rcases hstep with ⟨hq₁, hp₁, _, _⟩
  have hmid : -z₁.2 - c₂ • gradV z₁.1 + (fderiv ℝ g z₁.1).adjoint μ₂ =
      -(z₀.2 - c₁ • gradV z₀.1 + (fderiv ℝ g z₀.1).adjoint μ₁) := by
    rw [hp₁]; abel
  refine ⟨?_, ?_, hz₀.1, by simpa using isConstrainedVelocity_neg hz₀.2⟩
  · rw [hmid, map_neg, smul_neg, hq₁]; abel
  · rw [hmid]; abel_nf

/-- Reversing `IsConstrainedTwoStageHalf1Step` with `-h` yields `IsConstrainedTwoStageHalf2Step`. -/
theorem IsConstrainedTwoStageHalf1Step.reverse_neg {Minv : E →L[ℝ] E} {gradV : E → E} {g : E → F}
    {b h : ℝ} {z₀ z₁ : E × E} {μ₁ μ₂ : F}
    (hstep : IsConstrainedTwoStageHalf1Step Minv gradV g b h z₀ z₁ μ₁ μ₂)
    (hz₀ : IsConstrainedState g Minv z₀) :
    IsConstrainedTwoStageHalf2Step Minv gradV g b (-h) z₁ z₀ (-μ₂) (-μ₁) := by
  have hrev := IsGeneralizedRattleStep.reverse_neg hstep hz₀
  rw [isConstrainedTwoStageHalf2Step_iff]
  rwa [show ((1 / 2 - b) * -h) = -((1 / 2 - b) * h) by ring,
    show (-h / 2) = -(h / 2) by ring, show (b * -h) = -(b * h) by ring]

/-- Reversing `IsConstrainedTwoStageHalf2Step` with `-h` yields `IsConstrainedTwoStageHalf1Step`. -/
theorem IsConstrainedTwoStageHalf2Step.reverse_neg {Minv : E →L[ℝ] E} {gradV : E → E} {g : E → F}
    {b h : ℝ} {z₀ z₁ : E × E} {μ₁ μ₂ : F}
    (hstep : IsConstrainedTwoStageHalf2Step Minv gradV g b h z₀ z₁ μ₁ μ₂)
    (hz₀ : IsConstrainedState g Minv z₀) :
    IsConstrainedTwoStageHalf1Step Minv gradV g b (-h) z₁ z₀ (-μ₂) (-μ₁) := by
  have hrev := IsGeneralizedRattleStep.reverse_neg hstep hz₀
  rw [isConstrainedTwoStageHalf1Step_iff]
  rwa [show (b * -h) = -(b * h) by ring, show (-h / 2) = -(h / 2) by ring,
    show ((1 / 2 - b) * -h) = -((1 / 2 - b) * h) by ring]

/-- **Time-reversibility of the full constrained two-stage step**: `(z₀ → z_mid → z₁)` with
step `h` reverses to `(z₁ → z_mid → z₀)` with step `-h` and multipliers `(-μ₄, -μ₃, -μ₂, -μ₁)`. -/
theorem IsConstrainedTwoStageStep.reverse_neg {Minv : E →L[ℝ] E} {gradV : E → E} {g : E → F}
    {b h : ℝ} {z₀ z_mid z₁ : E × E} {μ₁ μ₂ μ₃ μ₄ : F}
    (hstep : IsConstrainedTwoStageStep Minv gradV g b h z₀ z_mid z₁ μ₁ μ₂ μ₃ μ₄)
    (hz₀ : IsConstrainedState g Minv z₀) :
    IsConstrainedTwoStageStep Minv gradV g b (-h) z₁ z_mid z₀ (-μ₄) (-μ₃) (-μ₂) (-μ₁) :=
  ⟨hstep.2.reverse_neg hstep.state_mid, hstep.1.reverse_neg hz₀⟩

/-- **Velocity-flip time-reversibility of the full constrained two-stage step** at `+h`. -/
theorem IsConstrainedTwoStageStep.reverse_velFlip {Minv : E →L[ℝ] E} {gradV : E → E} {g : E → F}
    {b h : ℝ} {z₀ z_mid z₁ : E × E} {μ₁ μ₂ μ₃ μ₄ : F}
    (hstep : IsConstrainedTwoStageStep Minv gradV g b h z₀ z_mid z₁ μ₁ μ₂ μ₃ μ₄)
    (hz₀ : IsConstrainedState g Minv z₀) :
    IsConstrainedTwoStageStep Minv gradV g b h
      (z₁.1, -z₁.2) (z_mid.1, -z_mid.2) (z₀.1, -z₀.2) μ₄ μ₃ μ₂ μ₁ :=
  ⟨IsGeneralizedRattleStep.reverse_velFlip hstep.2 hstep.state_mid,
    IsGeneralizedRattleStep.reverse_velFlip hstep.1 hz₀⟩

/-- At `b = 1 / 4`, the first half-step coincides with standard RATTLE of step size `h / 2`. -/
theorem isConstrainedTwoStageHalf1Step_quarter_iff (Minv : E →L[ℝ] E) (gradV : E → E)
    (g : E → F) (h : ℝ) (z₀ z₁ : E × E) (μ₁ μ₂ : F) :
    IsConstrainedTwoStageHalf1Step Minv gradV g (1 / 4) h z₀ z₁ μ₁ μ₂ ↔
      IsStandardRattleStep Minv gradV g (h / 2) z₀ z₁ μ₁ μ₂ := by
  rw [isConstrainedTwoStageHalf1Step_iff, isStandardRattleStep_iff]
  have h1 : (1 / 4 : ℝ) * h = (h / 2) / 2 := by ring
  have h2 : (1 / 2 - 1 / 4 : ℝ) * h = (h / 2) / 2 := by ring
  rw [h1, h2]

/-- At `b = 1 / 4`, the second half-step coincides with standard RATTLE of step size `h / 2`. -/
theorem isConstrainedTwoStageHalf2Step_quarter_iff (Minv : E →L[ℝ] E) (gradV : E → E)
    (g : E → F) (h : ℝ) (z₀ z₁ : E × E) (μ₁ μ₂ : F) :
    IsConstrainedTwoStageHalf2Step Minv gradV g (1 / 4) h z₀ z₁ μ₁ μ₂ ↔
      IsStandardRattleStep Minv gradV g (h / 2) z₀ z₁ μ₁ μ₂ := by
  rw [isConstrainedTwoStageHalf2Step_iff, isStandardRattleStep_iff]
  have h1 : (1 / 4 : ℝ) * h = (h / 2) / 2 := by ring
  have h2 : (1 / 2 - 1 / 4 : ℝ) * h = (h / 2) / 2 := by ring
  rw [h1, h2]

/-- At `b = 1 / 4`, the full step coincides with two standard RATTLE steps of size `h / 2`. -/
theorem isConstrainedTwoStageStep_quarter_iff (Minv : E →L[ℝ] E) (gradV : E → E) (g : E → F)
    (h : ℝ) (z₀ z_mid z₁ : E × E) (μ₁ μ₂ μ₃ μ₄ : F) :
    IsConstrainedTwoStageStep Minv gradV g (1 / 4) h z₀ z_mid z₁ μ₁ μ₂ μ₃ μ₄ ↔
      (IsStandardRattleStep Minv gradV g (h / 2) z₀ z_mid μ₁ μ₂ ∧
        IsStandardRattleStep Minv gradV g (h / 2) z_mid z₁ μ₃ μ₄) := by
  rw [isConstrainedTwoStageStep_iff, isConstrainedTwoStageHalf1Step_quarter_iff,
    isConstrainedTwoStageHalf2Step_quarter_iff]

private lemma zero_constraint_rattle_iff (Minv : E →L[ℝ] E) (gradV : E → E)
    (c₁ c₂ h : ℝ) (z₀ z₁ : E × E) (μ₁ μ₂ : F) :
    IsGeneralizedRattleStep Minv gradV (fun _ ↦ (0 : F)) (c₁ * h) (1 / 2 * h) (c₂ * h)
        z₀ z₁ μ₁ μ₂ ↔
      z₁ = (SeparableSplitting.splittingStep (fun p ↦ Minv p) (fun q ↦ -gradV q)
        [Sum.inr c₁, Sum.inl (1 / 2), Sum.inr c₂] h z₀.swap).swap := by
  have hf0 : ∀ q : E, fderiv ℝ (fun _ : E ↦ (0 : F)) q = 0 := fun q ↦
    (hasFDerivAt_const (0 : F) q).fderiv
  simp only [isGeneralizedRattleStep_iff, hf0, map_zero, zero_apply,
    add_zero, and_self, and_true]
  simp only [SeparableSplitting.splittingStep_cons, SeparableSplitting.splittingStep_nil,
    SeparableSplitting.elemStage_inr, SeparableSplitting.elemStage_inl,
    SeparableSplitting.kickStep_def, SeparableSplitting.driftStep_def, Prod.fst_swap,
    Prod.snd_swap, smul_neg, ← sub_eq_add_neg]
  constructor
  · rintro ⟨hq, hp⟩
    rw [hq] at hp
    ext <;> [exact hq; exact hp]
  · intro hz
    have hq : z₁.1 = z₀.1 + (1 / 2 * h) • Minv (z₀.2 - (c₁ * h) • gradV z₀.1) := by
      simpa using congrArg Prod.fst hz
    have hp : z₁.2 = z₀.2 - (c₁ * h) • gradV z₀.1 - (c₂ * h) • gradV z₁.1 := by
      have hp' := congrArg Prod.snd hz
      simpa [hq] using hp'
    exact ⟨hq, hp⟩

/-- **Unconstrained reduction (Half1)**: for `g = 0`, `IsConstrainedTwoStageHalf1Step` reduces
identically to `SeparableSplitting.splittingStep` with Half1 weights in swapped coordinates. -/
theorem isConstrainedTwoStageHalf1Step_zero_constraint_iff (Minv : E →L[ℝ] E) (gradV : E → E)
    (b h : ℝ) (z₀ z₁ : E × E) (μ₁ μ₂ : F) :
    IsConstrainedTwoStageHalf1Step Minv gradV (fun _ ↦ (0 : F)) b h z₀ z₁ μ₁ μ₂ ↔
      z₁ = (SeparableSplitting.splittingStep (fun p ↦ Minv p) (fun q ↦ -gradV q)
        [Sum.inr b, Sum.inl (1 / 2), Sum.inr (1 / 2 - b)] h z₀.swap).swap := by
  rw [isConstrainedTwoStageHalf1Step_iff, show h / 2 = 1 / 2 * h by ring]
  exact zero_constraint_rattle_iff Minv gradV b (1 / 2 - b) h z₀ z₁ μ₁ μ₂

/-- **Unconstrained reduction (Half2)**: for `g = 0`, `IsConstrainedTwoStageHalf2Step` reduces
identically to `SeparableSplitting.splittingStep` with Half2 weights in swapped coordinates. -/
theorem isConstrainedTwoStageHalf2Step_zero_constraint_iff (Minv : E →L[ℝ] E) (gradV : E → E)
    (b h : ℝ) (z₀ z₁ : E × E) (μ₁ μ₂ : F) :
    IsConstrainedTwoStageHalf2Step Minv gradV (fun _ ↦ (0 : F)) b h z₀ z₁ μ₁ μ₂ ↔
      z₁ = (SeparableSplitting.splittingStep (fun p ↦ Minv p) (fun q ↦ -gradV q)
        [Sum.inr (1 / 2 - b), Sum.inl (1 / 2), Sum.inr b] h z₀.swap).swap := by
  rw [isConstrainedTwoStageHalf2Step_iff, show h / 2 = 1 / 2 * h by ring]
  exact zero_constraint_rattle_iff Minv gradV (1 / 2 - b) b h z₀ z₁ μ₁ μ₂

/-- **Unconstrained reduction (Full step)**: for `g = 0`, existence of midpoint and multipliers
satisfying `IsConstrainedTwoStageStep` is equivalent to `z₁` matching the two-stage splitting
step in swapped coordinates. -/
theorem isConstrainedTwoStageStep_zero_constraint_iff (Minv : E →L[ℝ] E) (gradV : E → E)
    (b h : ℝ) (z₀ z₁ : E × E) :
    (∃ z_mid μ₁ μ₂ μ₃ μ₄,
      IsConstrainedTwoStageStep Minv gradV (fun _ : E ↦ (0 : F)) b h z₀ z_mid z₁ μ₁ μ₂ μ₃ μ₄) ↔
      z₁ = (SeparableSplitting.splittingStep (fun p ↦ Minv p) (fun q ↦ -gradV q)
        [Sum.inr b, Sum.inl (1 / 2), Sum.inr (1 - 2 * b), Sum.inl (1 / 2), Sum.inr b]
        h z₀.swap).swap := by
  let drift : E → E := fun p ↦ Minv p
  let kick : E → E := fun q ↦ -gradV q
  have hcomp : SeparableSplitting.splittingStep drift kick
      [Sum.inr b, Sum.inl (1 / 2), Sum.inr (1 - 2 * b), Sum.inl (1 / 2), Sum.inr b] h z₀.swap =
      SeparableSplitting.splittingStep drift kick [Sum.inr (1 / 2 - b), Sum.inl (1 / 2), Sum.inr b]
        h (SeparableSplitting.splittingStep drift kick
          [Sum.inr b, Sum.inl (1 / 2), Sum.inr (1 / 2 - b)] h z₀.swap) := by
    simp only [SeparableSplitting.splittingStep_cons, SeparableSplitting.splittingStep_nil,
      SeparableSplitting.elemStage_inr, SeparableSplitting.elemStage_inl,
      SeparableSplitting.kickStep_kickStep]
    congr 2; rw [show (1 / 2 - b) * h + (1 / 2 - b) * h = (1 - 2 * b) * h by ring]
  constructor
  · rintro ⟨z_mid, μ₁, μ₂, μ₃, μ₄, h₁, h₂⟩
    rw [isConstrainedTwoStageHalf1Step_zero_constraint_iff] at h₁
    rw [isConstrainedTwoStageHalf2Step_zero_constraint_iff] at h₂
    rw [h₂, h₁, Prod.swap_swap, ← hcomp]
  · intro hz₁
    refine ⟨(SeparableSplitting.splittingStep drift kick
      [Sum.inr b, Sum.inl (1 / 2), Sum.inr (1 / 2 - b)] h z₀.swap).swap,
      0, 0, 0, 0, ?_, ?_⟩
    · rw [isConstrainedTwoStageHalf1Step_zero_constraint_iff]
    · rw [isConstrainedTwoStageHalf2Step_zero_constraint_iff, Prod.swap_swap, ← hcomp, hz₁]

/-- **Velocity projection uniqueness (general Hilbert case)**: if `(fderiv ℝ g q₁) ∘L Minv ∘L
(fderiv ℝ g q₁)†` is bijective on `F`, there exists a unique `μ₂ : F` enforcing
`IsConstrainedVelocity g Minv q₁ (p_pred + (fderiv ℝ g q₁).adjoint μ₂)`. -/
theorem IsConstrainedVelocity.existsUnique_multiplier_of_bijective {Minv : E →L[ℝ] E} {g : E → F}
    {q₁ : E} (hbij : Function.Bijective
      ((fderiv ℝ g q₁).comp (Minv.comp (fderiv ℝ g q₁).adjoint))) (p_pred : E) :
    ∃! μ₂ : F, IsConstrainedVelocity g Minv q₁ (p_pred + (fderiv ℝ g q₁).adjoint μ₂) := by
  let S : F →L[ℝ] F := (fderiv ℝ g q₁).comp (Minv.comp (fderiv ℝ g q₁).adjoint)
  obtain ⟨μ₂, hμ₂⟩ := hbij.2 (-fderiv ℝ g q₁ (Minv p_pred))
  refine ⟨μ₂, ?_, ?_⟩
  · dsimp only
    rw [isConstrainedVelocity_iff, map_add, map_add]
    have hS : fderiv ℝ g q₁ (Minv ((fderiv ℝ g q₁).adjoint μ₂)) = S μ₂ := rfl
    rw [hS, hμ₂, add_neg_cancel]
  · intro μ' hμ'
    apply hbij.1
    rw [hμ₂]
    rw [isConstrainedVelocity_iff, map_add, map_add] at hμ'
    have hS : fderiv ℝ g q₁ (Minv ((fderiv ℝ g q₁).adjoint μ')) = S μ' := rfl
    rw [hS] at hμ'
    exact eq_neg_of_add_eq_zero_right hμ'

/-- **Velocity projection closed-form formula (scalar constraint `F = ℝ`)**: when
`⟪gradG, Minv gradG⟫_ℝ ≠ 0` for `gradG = (fderiv ℝ g q₁).adjoint 1`, the velocity constraint
fixes `μ₂ = -(⟪gradG, Minv p_pred⟫_ℝ / ⟪gradG, Minv gradG⟫_ℝ)` uniquely. -/
theorem IsConstrainedVelocity.scalar_multiplier_iff {Minv : E →L[ℝ] E} {g : E → ℝ} {q₁ : E}
    (hnondeg : ⟪(fderiv ℝ g q₁).adjoint (1 : ℝ),
      Minv ((fderiv ℝ g q₁).adjoint (1 : ℝ))⟫_ℝ ≠ 0) (p_pred : E) (μ₂ : ℝ) :
    IsConstrainedVelocity g Minv q₁ (p_pred + (fderiv ℝ g q₁).adjoint μ₂) ↔
      μ₂ = -(⟪(fderiv ℝ g q₁).adjoint (1 : ℝ), Minv p_pred⟫_ℝ /
        ⟪(fderiv ℝ g q₁).adjoint (1 : ℝ), Minv ((fderiv ℝ g q₁).adjoint (1 : ℝ))⟫_ℝ) := by
  let gradG : E := (fderiv ℝ g q₁).adjoint (1 : ℝ)
  have hadj_smul : ∀ c : ℝ, (fderiv ℝ g q₁).adjoint c = c • gradG := fun c ↦ by
    simpa [gradG, smul_eq_mul, mul_one] using (fderiv ℝ g q₁).adjoint.map_smul c (1 : ℝ)
  have hinner_eq : ∀ v : E, fderiv ℝ g q₁ v = ⟪gradG, v⟫_ℝ := fun v ↦ by
    have h := ContinuousLinearMap.adjoint_inner_left (fderiv ℝ g q₁) v (1 : ℝ)
    simpa [gradG, RCLike.inner_apply, conj_trivial] using h.symm
  rw [isConstrainedVelocity_iff, map_add, map_add, hadj_smul μ₂, map_smul, hinner_eq, hinner_eq,
    inner_smul_right]
  constructor
  · intro h0
    have hmul : μ₂ * ⟪gradG, Minv gradG⟫_ℝ = -⟪gradG, Minv p_pred⟫_ℝ :=
      eq_neg_of_add_eq_zero_right h0
    calc μ₂ = (μ₂ * ⟪gradG, Minv gradG⟫_ℝ) / ⟪gradG, Minv gradG⟫_ℝ :=
          (mul_div_cancel_right₀ μ₂ hnondeg).symm
      _ = -(⟪gradG, Minv p_pred⟫_ℝ / ⟪gradG, Minv gradG⟫_ℝ) := by rw [hmul, neg_div]
  · intro hμ
    rw [hμ, neg_mul, div_mul_cancel₀ _ hnondeg, add_neg_cancel]

/-- Uniqueness and existence specialization for scalar velocity projection (`F = ℝ`). -/
theorem IsConstrainedVelocity.existsUnique_scalar_multiplier {Minv : E →L[ℝ] E} {g : E → ℝ}
    {q₁ : E} (hnondeg : ⟪(fderiv ℝ g q₁).adjoint (1 : ℝ),
      Minv ((fderiv ℝ g q₁).adjoint (1 : ℝ))⟫_ℝ ≠ 0) (p_pred : E) :
    ∃! μ₂ : ℝ, IsConstrainedVelocity g Minv q₁ (p_pred + (fderiv ℝ g q₁).adjoint μ₂) := by
  simp only [IsConstrainedVelocity.scalar_multiplier_iff hnondeg]; exact existsUnique_eq

end AlgebraicProperties

/-! ### 5. Concrete Non-Degenerate Circular Pendulum Witness and Sharpness -/

section ConcreteWitness

/-- Spherical / circular holonomic constraint `g(q) = (‖q‖^2 - L^2) / 2` on a normed space `E`. -/
noncomputable def sphereConstraint {E : Type*} [NormedAddCommGroup E] (L : ℝ) (q : E) : ℝ :=
  (‖q‖ ^ 2 - L ^ 2) / 2

lemma sphereConstraint_def {E : Type*} [NormedAddCommGroup E] (L : ℝ) (q : E) :
    sphereConstraint L q = (‖q‖ ^ 2 - L ^ 2) / 2 := rfl

@[simp, grind =] lemma sphereConstraint_apply {E : Type*} [NormedAddCommGroup E] (L : ℝ) (q : E) :
    sphereConstraint L q = (‖q‖ ^ 2 - L ^ 2) / 2 := rfl

/-- `sphereConstraint L` is $C^2$ everywhere on any real inner product space `E`. -/
theorem contDiff_sphereConstraint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) : ContDiff ℝ 2 (sphereConstraint (E := E) L) :=
  ((contDiff_norm_sq ℝ).sub contDiff_const).div_const 2

/-- Explicit Fréchet derivative of `sphereConstraint L` at `q`: `innerSL ℝ q`. -/
theorem hasFDerivAt_sphereConstraint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (q : E) : HasFDerivAt (sphereConstraint L) (innerSL ℝ q) q := by
  have hraw := ((hasStrictFDerivAt_norm_sq q).hasFDerivAt.sub_const (L ^ 2)).const_smul (2⁻¹ : ℝ)
  convert hraw using 1
  · ext x; simp [sphereConstraint_apply]; ring
  · ext v; simp

/-- Value of `fderiv ℝ (sphereConstraint L) q v = ⟪q, v⟫_ℝ`. -/
@[simp, grind =] theorem fderiv_sphereConstraint_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : ℝ) (q v : E) :
    fderiv ℝ (sphereConstraint L) q v = ⟪q, v⟫_ℝ := by
  rw [(hasFDerivAt_sphereConstraint L q).fderiv]; rfl

/-- Adjoint of `fderiv ℝ (sphereConstraint L) q` acting on `c : ℝ` equals `c • q`. -/
@[simp, grind =] theorem adjoint_fderiv_sphereConstraint_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L : ℝ) (q : E) (c : ℝ) :
    (fderiv ℝ (sphereConstraint L) q).adjoint c = c • q := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, fderiv_sphereConstraint_apply,
    RCLike.inner_apply, conj_trivial, inner_smul_left, conj_trivial]; ring

/-- Discriminant polynomial for the radial Lagrange multiplier branch on the unit circle. -/
noncomputable def pendulumDiscrim (a : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a ^ 2 * ⟪z.1, z.2⟫_ℝ ^ 2 + ‖z.1‖ ^ 2 * (1 - a ^ 2 * ‖z.2‖ ^ 2)

/-- Explicit position Lagrange multiplier branch `μ₁(q, p)` solving `‖q₁‖ = 1` on the unit
circle with `Minv = id`, `V = 0`, and drift parameter `a`. -/
noncomputable def pendulumMult1 (a : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((-a * ⟪z.1, z.2⟫_ℝ + Real.sqrt (pendulumDiscrim a z)) / ‖z.1‖ ^ 2 - 1) / a

/-- Explicit updated position `q₁(q, p)` for the unit-circle pendulum RATTLE branch. -/
noncomputable def pendulumQ1Map (a : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  z.1 + a • (z.2 + pendulumMult1 a z • z.1)

/-- Explicit velocity Lagrange multiplier branch `μ₂(q, p)` projecting `p_mid` orthogonally onto
the tangent line at `q₁` for the unit circle pendulum. -/
noncomputable def pendulumMult2 (a : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -⟪pendulumQ1Map a z, z.2 + pendulumMult1 a z • z.1⟫_ℝ / ‖pendulumQ1Map a z‖ ^ 2

/-- Explicit local differentiable generalized RATTLE map `(q, p) ↦ (q₁, p₁)` for the unit-circle
pendulum with `Minv = id`, `V = 0`, and drift parameter `a`. -/
noncomputable def pendulumBranch (a : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  let p_mid := z.2 + pendulumMult1 a z • z.1
  let q₁ := pendulumQ1Map a z
  (q₁, p_mid + pendulumMult2 a z • q₁)

private lemma norm_sq_vec2 (x y : ℝ) :
    ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

private lemma inner_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪(!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)), !₂[x₂, y₂]⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma pendulumBranch_eval_at_z0 :
    let z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (!₂[1, 0], !₂[0, 1])
    pendulumMult1 (3 / 5) z₀ = -1 / 3 ∧
      pendulumQ1Map (3 / 5) z₀ = !₂[4 / 5, 3 / 5] ∧
      pendulumMult2 (3 / 5) z₀ = -1 / 3 ∧
      pendulumBranch (3 / 5) z₀ = (!₂[4 / 5, 3 / 5], !₂[-3 / 5, 4 / 5]) := by
  intro z₀
  have hnorm1 : ‖z₀.1‖ ^ 2 = 1 := by simp [z₀, norm_sq_vec2]
  have hnorm2 : ‖z₀.2‖ ^ 2 = 1 := by simp [z₀, norm_sq_vec2]
  have hinner : ⟪z₀.1, z₀.2⟫_ℝ = 0 := by simp [z₀, inner_vec2]
  have hdisc : pendulumDiscrim (3 / 5) z₀ = (4 / 5) ^ 2 := by
    simp only [pendulumDiscrim, hnorm1, hnorm2, hinner]; norm_num
  have hm1 : pendulumMult1 (3 / 5) z₀ = -1 / 3 := by
    rw [pendulumMult1, hdisc, hnorm1, hinner, Real.sqrt_sq (by norm_num)]; norm_num
  have hq1 : pendulumQ1Map (3 / 5) z₀ = !₂[4 / 5, 3 / 5] := by
    rw [pendulumQ1Map, hm1]
    ext i; fin_cases i
    · simp [z₀]; norm_num
    · simp [z₀]
  have hq1_norm : ‖pendulumQ1Map (3 / 5) z₀‖ ^ 2 = 1 := by rw [hq1, norm_sq_vec2]; norm_num
  have hq1_inner : ⟪pendulumQ1Map (3 / 5) z₀, z₀.2 + pendulumMult1 (3 / 5) z₀ • z₀.1⟫_ℝ =
      1 / 3 := by
    rw [hq1, hm1, inner_add_right, inner_smul_right, inner_vec2, inner_vec2]; norm_num
  have hm2 : pendulumMult2 (3 / 5) z₀ = -1 / 3 := by
    rw [pendulumMult2, hq1_inner, hq1_norm]; norm_num
  have hbr : pendulumBranch (3 / 5) z₀ = (!₂[4 / 5, 3 / 5], !₂[-3 / 5, 4 / 5]) := by
    refine Prod.ext hq1 ?_
    dsimp [pendulumBranch]; rw [hm1, hm2, hq1]
    ext i; fin_cases i <;> (simp [z₀]; norm_num)
  exact ⟨hm1, hq1, hm2, hbr⟩

private lemma pendulum_circle_algebra {u v : EuclideanSpace ℝ (Fin 2)} {a : ℝ}
    (ha : a ≠ 0) (hu : ‖u‖ ^ 2 ≠ 0)
    (hΔ : 0 ≤ a ^ 2 * ⟪u, v⟫_ℝ ^ 2 + ‖u‖ ^ 2 * (1 - a ^ 2 * ‖v‖ ^ 2)) :
    let μ₁ := ((-a * ⟪u, v⟫_ℝ +
      Real.sqrt (a ^ 2 * ⟪u, v⟫_ℝ ^ 2 + ‖u‖ ^ 2 * (1 - a ^ 2 * ‖v‖ ^ 2))) / ‖u‖ ^ 2 - 1) / a
    ‖u + a • (v + μ₁ • u)‖ ^ 2 = 1 := by
  intro μ₁
  set d := ‖u‖ ^ 2
  set c := ⟪u, v⟫_ℝ
  set s := Real.sqrt (a ^ 2 * c ^ 2 + d * (1 - a ^ 2 * ‖v‖ ^ 2))
  set α := (-a * c + s) / d
  have hα : 1 + a * μ₁ = α := by
    dsimp [μ₁, α, d, c, s]; field_simp [ha, hu]; ring
  have hq : u + a • (v + μ₁ • u) = α • u + a • v := by
    rw [smul_add, smul_smul, ← hα, add_smul, one_smul]; abel
  have hs2 : s ^ 2 = a ^ 2 * c ^ 2 + d * (1 - a ^ 2 * ‖v‖ ^ 2) := Real.sq_sqrt hΔ
  have hnorm : ‖α • u + a • v‖ ^ 2 = α ^ 2 * d + 2 * a * c * α + a ^ 2 * ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm v u, c, d]
    ring
  rw [hq, hnorm]
  have hroot : α ^ 2 * d + 2 * a * c * α + a ^ 2 * ‖v‖ ^ 2 - 1 = 0 := by
    dsimp [α]; field_simp [hu]; linear_combination hs2
  linarith

/-- **Concrete Non-Degenerate Intended-Domain Symplecticity Witness**: on the unit-circle pendulum
in `EuclideanSpace ℝ (Fin 2)` with `Minv = id`, `gradV = 0`, `h = 6 / 5`,
`z₀ = (!₂[1, 0], !₂[0, 1])`, and any `b : ℝ`, `pendulumBranch (3 / 5)` is differentiable at `z₀`,
satisfies `IsConstrainedTwoStageHalf1Step` on `𝓝 z₀` with nonzero multipliers `μ₁ = μ₂ = -1 / 3`,
and preserves `SeparableSplitting.pairingSymplecticForm ∘ Prod.swap = -1 ≠ 0` on the non-degenerate
tangent basis `δz₁ = (!₂[0, 1], !₂[-1, 0])`, `δz₂ = (!₂[0, 0], !₂[0, 1])`. -/
theorem pendulumBranch_isConstrainedSymplecticAt (b : ℝ) :
    let z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (!₂[1, 0], !₂[0, 1])
    let Φ := pendulumBranch (3 / 5)
    let δz₁ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (!₂[0, 1], !₂[-1, 0])
    let δz₂ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (!₂[0, 0], !₂[0, 1])
    DifferentiableAt ℝ Φ z₀ ∧
      Φ z₀ = (!₂[4 / 5, 3 / 5], !₂[-3 / 5, 4 / 5]) ∧
      pendulumMult1 (3 / 5) z₀ = -1 / 3 ∧
      pendulumMult2 (3 / 5) z₀ = -1 / 3 ∧
      IsConstrainedState (sphereConstraint 1) (ContinuousLinearMap.id ℝ _) z₀ ∧
      IsConstrainedSymplecticAt (sphereConstraint 1) Φ z₀ ∧
      IsConstrainedTangent (sphereConstraint 1) z₀.1 δz₁ ∧
      IsConstrainedTangent (sphereConstraint 1) z₀.1 δz₂ ∧
      SeparableSplitting.pairingSymplecticForm δz₁.swap δz₂.swap = -1 ∧
      SeparableSplitting.pairingSymplecticForm
        (fderiv ℝ Φ z₀ δz₁).swap (fderiv ℝ Φ z₀ δz₂).swap = -1 := by
  intro z₀ Φ δz₁ δz₂
  obtain ⟨hm1, _, hm2, hbr⟩ := pendulumBranch_eval_at_z0
  have hnorm1_z0 : ‖z₀.1‖ ^ 2 = 1 := by simp [z₀, norm_sq_vec2]
  have hnorm2_z0 : ‖z₀.2‖ ^ 2 = 1 := by simp [z₀, norm_sq_vec2]
  have hinner_z0 : ⟪z₀.1, z₀.2⟫_ℝ = 0 := by simp [z₀, inner_vec2]
  have hdisc_z0 : pendulumDiscrim (3 / 5) z₀ = 16 / 25 := by
    simp only [pendulumDiscrim, hnorm1_z0, hnorm2_z0, hinner_z0]; norm_num
  have hcd_disc : ContDiffAt ℝ 1 (pendulumDiscrim (3 / 5)) z₀ := by
    have h1 : ContDiff ℝ 1 (pendulumDiscrim (3 / 5)) :=
      (contDiff_const.mul ((contDiff_fst.inner ℝ contDiff_snd).pow 2)).add
        ((contDiff_fst.norm_sq ℝ).mul
          (contDiff_const.sub (contDiff_const.mul (contDiff_snd.norm_sq ℝ))))
    exact h1.contDiffAt
  have hcd_m1 : ContDiffAt ℝ 1 (pendulumMult1 (3 / 5)) z₀ := by
    have hnum : ContDiffAt ℝ 1
        (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          -(3 / 5 : ℝ) * ⟪z.1, z.2⟫_ℝ + Real.sqrt (pendulumDiscrim (3 / 5) z)) z₀ :=
      ((contDiffAt_const (c := -(3 / 5 : ℝ))).mul
        (contDiffAt_fst.inner ℝ contDiffAt_snd)).add
        (hcd_disc.sqrt (by rw [hdisc_z0]; norm_num))
    have hden : ContDiffAt ℝ 1
        (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ‖z.1‖ ^ 2) z₀ :=
      (contDiff_fst.norm_sq ℝ).contDiffAt
    exact ((hnum.div hden (by rw [hnorm1_z0]; norm_num)).sub
      (contDiffAt_const (c := (1 : ℝ)))).div_const (3 / 5)
  have hcd_q1 : ContDiffAt ℝ 1 (pendulumQ1Map (3 / 5)) z₀ :=
    contDiffAt_fst.add
      ((contDiffAt_const (c := (3 / 5 : ℝ))).smul (contDiffAt_snd.add (hcd_m1.smul contDiffAt_fst)))
  have hq1_norm_z0 : ‖pendulumQ1Map (3 / 5) z₀‖ ^ 2 = 1 := by
    rw [pendulumBranch_eval_at_z0.2.1, norm_sq_vec2]; norm_num
  have hcd_m2 : ContDiffAt ℝ 1 (pendulumMult2 (3 / 5)) z₀ := by
    have hnum : ContDiffAt ℝ 1
        (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          -⟪pendulumQ1Map (3 / 5) z, z.2 + pendulumMult1 (3 / 5) z • z.1⟫_ℝ) z₀ :=
      (hcd_q1.inner ℝ (contDiffAt_snd.add (hcd_m1.smul contDiffAt_fst))).neg
    exact hnum.div (hcd_q1.norm_sq ℝ) (by rw [hq1_norm_z0]; norm_num)
  have hcd_Φ : ContDiffAt ℝ 1 Φ z₀ :=
    hcd_q1.prodMk ((contDiffAt_snd.add (hcd_m1.smul contDiffAt_fst)).add (hcd_m2.smul hcd_q1))
  have hΦ_diff : DifferentiableAt ℝ Φ z₀ := hcd_Φ.differentiableAt one_ne_zero
  have hm1_diff : DifferentiableAt ℝ (pendulumMult1 (3 / 5)) z₀ :=
    hcd_m1.differentiableAt one_ne_zero
  have hm2_diff : DifferentiableAt ℝ (pendulumMult2 (3 / 5)) z₀ :=
    hcd_m2.differentiableAt one_ne_zero
  have hq1_diff : DifferentiableAt ℝ (pendulumQ1Map (3 / 5)) z₀ :=
    hcd_q1.differentiableAt one_ne_zero
  have hnhds_norm1 : ∀ᶠ z in 𝓝 z₀, 0 < ‖z.1‖ ^ 2 :=
    (continuousAt_const (y := (0 : ℝ))).eventually_lt
      ((contDiffAt_fst (𝕜 := ℝ)).norm_sq ℝ (n := 1)).continuousAt (by rw [hnorm1_z0]; norm_num)
  have hnhds_disc : ∀ᶠ z in 𝓝 z₀, 0 < pendulumDiscrim (3 / 5) z :=
    (continuousAt_const (y := (0 : ℝ))).eventually_lt hcd_disc.continuousAt
      (by rw [hdisc_z0]; norm_num)
  have hnhds_q1 : ∀ᶠ z in 𝓝 z₀, 0 < ‖pendulumQ1Map (3 / 5) z‖ ^ 2 :=
    (continuousAt_const (y := (0 : ℝ))).eventually_lt (hcd_q1.norm_sq ℝ).continuousAt
      (by rw [hq1_norm_z0]; norm_num)
  have hstep : ∀ᶠ z in 𝓝 z₀,
      IsConstrainedTwoStageHalf1Step (ContinuousLinearMap.id ℝ _) 0 (sphereConstraint 1)
        b (6 / 5) z (Φ z) (pendulumMult1 (3 / 5) z) (pendulumMult2 (3 / 5) z) := by
    filter_upwards [hnhds_norm1, hnhds_disc, hnhds_q1] with z hz1 hzΔ hzq1
    have hq_norm1 : ‖pendulumQ1Map (3 / 5) z‖ ^ 2 = 1 :=
      pendulum_circle_algebra (by norm_num) hz1.ne' hzΔ.le
    rw [isConstrainedTwoStageHalf1Step_iff, isGeneralizedRattleStep_iff]
    simp only [Pi.zero_apply, smul_zero, sub_zero, adjoint_fderiv_sphereConstraint_apply,
      ContinuousLinearMap.id_apply, fderiv_sphereConstraint_apply, sphereConstraint_apply, one_pow]
    have ha_eq : (6 / 5 : ℝ) / 2 = 3 / 5 := by norm_num
    refine ⟨by rw [ha_eq]; rfl, rfl, by dsimp [Φ, pendulumBranch]; rw [hq_norm1]; norm_num, ?_⟩
    change ⟪pendulumQ1Map (3 / 5) z,
      (z.2 + pendulumMult1 (3 / 5) z • z.1) +
        pendulumMult2 (3 / 5) z • pendulumQ1Map (3 / 5) z⟫_ℝ = 0
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, pendulumMult2,
      div_mul_cancel₀ _ hzq1.ne', add_neg_cancel]
  have hMinv : ∀ u v : EuclideanSpace ℝ (Fin 2),
      ⟪ContinuousLinearMap.id ℝ _ u, v⟫_ℝ = ⟪u, ContinuousLinearMap.id ℝ _ v⟫_ℝ := fun _ _ ↦ rfl
  have hgradV : ∀ q : EuclideanSpace ℝ (Fin 2), ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] _,
      HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))) L q ∧
        ∀ u v, ⟪L u, v⟫_ℝ = ⟪u, L v⟫_ℝ := fun q ↦
    ⟨0, hasFDerivAt_const 0 q, fun _ _ ↦ by simp⟩
  have hsym : IsConstrainedSymplecticAt (sphereConstraint 1) Φ z₀ :=
    isConstrainedTwoStageHalf1Step_symplectic hMinv (hgradV z₀.1) (hgradV (Φ z₀).1)
      (contDiff_sphereConstraint 1).contDiffAt (contDiff_sphereConstraint 1).contDiffAt
      hΦ_diff.hasFDerivAt hm1_diff.hasFDerivAt hm2_diff.hasFDerivAt hstep
  have hz₀_state : IsConstrainedState (sphereConstraint 1) (ContinuousLinearMap.id ℝ _) z₀ := by
    rw [isConstrainedState_iff, sphereConstraint_apply, one_pow, hnorm1_z0,
      fderiv_sphereConstraint_apply, ContinuousLinearMap.id_apply, hinner_z0]; norm_num
  have hδ₁ : IsConstrainedTangent (sphereConstraint 1) z₀.1 δz₁ := by
    rw [isConstrainedTangent_iff, fderiv_sphereConstraint_apply]; simp [z₀, δz₁, inner_vec2]
  have hδ₂ : IsConstrainedTangent (sphereConstraint 1) z₀.1 δz₂ := by
    rw [isConstrainedTangent_iff, fderiv_sphereConstraint_apply]; simp [z₀, δz₂, inner_vec2]
  have hswap0 : SeparableSplitting.pairingSymplecticForm δz₁.swap δz₂.swap = -1 := by
    rw [pairingSymplecticForm_swap, canonicalSymplecticForm_apply]
    simp only [δz₁, δz₂, inner_vec2]
    norm_num
  have hswap1 : SeparableSplitting.pairingSymplecticForm
      (fderiv ℝ Φ z₀ δz₁).swap (fderiv ℝ Φ z₀ δz₂).swap = -1 := by
    rw [hsym.pairingSymplecticForm_swap hΦ_diff.hasFDerivAt hδ₁ hδ₂, hswap0]
  exact ⟨hΦ_diff, hbr, hm1, hm2, hz₀_state, hsym, hδ₁, hδ₂, hswap0, hswap1⟩

/-- **Explicit Full Two-Stage Constrained Pendulum Witness**: two consecutive half-steps
`(z₀ → z₁ → z₂)` on the unit circle with `z₀ = (!₂[1, 0], !₂[0, 1])`,
`z₁ = (!₂[4 / 5, 3 / 5], !₂[-3 / 5, 4 / 5])`, `z₂ = (!₂[7 / 25, 24 / 25], !₂[-24 / 25, 7 / 25])`,
step size `h = 6 / 5`, and nonzero Lagrange multipliers `-1 / 3` satisfy
`IsConstrainedTwoStageStep` and time-reversibility. -/
theorem pendulum_twoStageStep_witness (b : ℝ) :
    let z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (!₂[1, 0], !₂[0, 1])
    let z₁ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      (!₂[4 / 5, 3 / 5], !₂[-3 / 5, 4 / 5])
    let z₂ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      (!₂[7 / 25, 24 / 25], !₂[-24 / 25, 7 / 25])
    z₀.2 ≠ 0 ∧
      IsConstrainedState (sphereConstraint 1) (ContinuousLinearMap.id ℝ _) z₀ ∧
      IsConstrainedTwoStageStep (ContinuousLinearMap.id ℝ _) 0 (sphereConstraint 1)
        b (6 / 5) z₀ z₁ z₂ (-1 / 3) (-1 / 3) (-1 / 3) (-1 / 3) ∧
      IsConstrainedTwoStageStep (ContinuousLinearMap.id ℝ _) 0 (sphereConstraint 1)
        b (-(6 / 5)) z₂ z₁ z₀ (1 / 3) (1 / 3) (1 / 3) (1 / 3) := by
  intro z₀ z₁ z₂
  have hp0_ne : z₀.2 ≠ 0 := by
    intro h0; have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0; simp [z₀] at h1
  have hz₀ : IsConstrainedState (sphereConstraint 1) (ContinuousLinearMap.id ℝ _) z₀ := by
    rw [isConstrainedState_iff, sphereConstraint_apply, one_pow, fderiv_sphereConstraint_apply,
      ContinuousLinearMap.id_apply]
    simp [z₀, norm_sq_vec2, inner_vec2]
  have h1 : IsConstrainedTwoStageHalf1Step (ContinuousLinearMap.id ℝ _) 0 (sphereConstraint 1)
      b (6 / 5) z₀ z₁ (-1 / 3) (-1 / 3) := by
    rw [isConstrainedTwoStageHalf1Step_iff, isGeneralizedRattleStep_iff]
    simp only [Pi.zero_apply, smul_zero, sub_zero, adjoint_fderiv_sphereConstraint_apply,
      ContinuousLinearMap.id_apply, fderiv_sphereConstraint_apply, sphereConstraint_apply, one_pow]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> (simp [z₀, z₁]; norm_num)
    · ext i; fin_cases i <;> (simp [z₀, z₁]; norm_num)
    · rw [show z₁.1 = !₂[4 / 5, 3 / 5] from rfl, norm_sq_vec2]; norm_num
    · rw [show z₁.1 = !₂[4 / 5, 3 / 5] from rfl, show z₁.2 = !₂[-3 / 5, 4 / 5] from rfl,
        inner_vec2]; norm_num
  have h2 : IsConstrainedTwoStageHalf2Step (ContinuousLinearMap.id ℝ _) 0 (sphereConstraint 1)
      b (6 / 5) z₁ z₂ (-1 / 3) (-1 / 3) := by
    rw [isConstrainedTwoStageHalf2Step_iff, isGeneralizedRattleStep_iff]
    simp only [Pi.zero_apply, smul_zero, sub_zero, adjoint_fderiv_sphereConstraint_apply,
      ContinuousLinearMap.id_apply, fderiv_sphereConstraint_apply, sphereConstraint_apply, one_pow]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> (simp [z₁, z₂]; norm_num)
    · ext i; fin_cases i <;> (simp [z₁, z₂]; norm_num)
    · rw [show z₂.1 = !₂[7 / 25, 24 / 25] from rfl, norm_sq_vec2]; norm_num
    · rw [show z₂.1 = !₂[7 / 25, 24 / 25] from rfl, show z₂.2 = !₂[-24 / 25, 7 / 25] from rfl,
        inner_vec2]; norm_num
  have hstep : IsConstrainedTwoStageStep (ContinuousLinearMap.id ℝ _) 0 (sphereConstraint 1)
      b (6 / 5) z₀ z₁ z₂ (-1 / 3) (-1 / 3) (-1 / 3) (-1 / 3) := ⟨h1, h2⟩
  have hrev : IsConstrainedTwoStageStep (ContinuousLinearMap.id ℝ _) 0 (sphereConstraint 1)
      b (-(6 / 5)) z₂ z₁ z₀ (1 / 3) (1 / 3) (1 / 3) (1 / 3) := by
    have h := hstep.reverse_neg hz₀
    rwa [show -(-1 / 3 : ℝ) = 1 / 3 by norm_num] at h
  exact ⟨hp0_ne, hz₀, hstep, hrev⟩

/-- **Sharpness Witness (Asymmetry of `Minv` breaks symplecticity)**: on
`EuclideanSpace ℝ (Fin 2)` with `g = 0` and `V = 0`, using the asymmetric mass inverse
`Minv (x, y) = (x + y, y)` yields a drift map `(q, p) ↦ (q + Minv p, p)` that fails
`IsConstrainedSymplecticAt`. -/
theorem not_isConstrainedSymplecticAt_asymmetricMass
    (z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    let Minv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun v ↦ !₂[v 0 + v 1, v 1]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_add_add_comm]
        map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp [mul_add]
        cont := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
          (continuous_pi fun i ↦ match i with
            | 0 => (PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)
            | 1 => PiLp.continuous_apply 2 _ 1) }
    ¬ IsConstrainedSymplecticAt (fun _ ↦ (0 : ℝ)) (fun z ↦ (z.1 + Minv z.2, z.2)) z₀ := by
  intro Minv hsym
  have hΦ : HasFDerivAt (fun z ↦ (z.1 + Minv z.2, z.2))
      ((ContinuousLinearMap.fst ℝ _ _ + Minv.comp (ContinuousLinearMap.snd ℝ _ _)).prod
        (ContinuousLinearMap.snd ℝ _ _)) z₀ :=
    (hasFDerivAt_fst.add (Minv.hasFDerivAt.comp z₀ hasFDerivAt_snd)).prodMk hasFDerivAt_snd
  rcases hsym with ⟨L, hL, _, hpres⟩
  have hEq : L = (ContinuousLinearMap.fst ℝ _ _ + Minv.comp (ContinuousLinearMap.snd ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _) := hL.unique hΦ
  let u : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (0, !₂[1, 0])
  let v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (0, !₂[0, 1])
  have heval := hpres u v (isConstrainedTangent_zero_constraint z₀.1 u)
    (isConstrainedTangent_zero_constraint z₀.1 v)
  rw [hEq] at heval
  simp only [canonicalSymplecticForm_apply, ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] at heval
  have hMinv_u : Minv u.2 = !₂[1, 0] := by
    change (!₂[u.2 0 + u.2 1, u.2 1] : EuclideanSpace ℝ (Fin 2)) = !₂[1, 0]
    ext i; fin_cases i <;> simp [u]
  have hMinv_v : Minv v.2 = !₂[1, 1] := by
    change (!₂[v.2 0 + v.2 1, v.2 1] : EuclideanSpace ℝ (Fin 2)) = !₂[1, 1]
    ext i; fin_cases i <;> simp [v]
  rw [hMinv_u, hMinv_v] at heval
  change ⟪(0 : EuclideanSpace ℝ (Fin 2)) + !₂[1, 0], v.2⟫_ℝ -
      ⟪u.2, (0 : EuclideanSpace ℝ (Fin 2)) + !₂[1, 1]⟫_ℝ =
      ⟪(0 : EuclideanSpace ℝ (Fin 2)), v.2⟫_ℝ - ⟪u.2, 0⟫_ℝ at heval
  simp only [zero_add, inner_zero_left, inner_zero_right, sub_zero, u, v, inner_vec2] at heval
  norm_num at heval

end ConcreteWitness

end NumericalAnalysis
