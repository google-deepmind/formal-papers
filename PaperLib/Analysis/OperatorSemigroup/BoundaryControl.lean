module

public import PaperLib.Analysis.OperatorSemigroup.Extrapolation
public import PaperLib.Analysis.Semigroups.Spectral
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification
public import TauCeti.Analysis.Semigroups.Dissipative.Hilbert

import PaperLib.Analysis.Semigroups.HilbertComplexification
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Analysis.Semigroups.Multiplication.Lp.Basic

/-!
# Boundary Control Systems, Extrapolation Control Operators, and Impedance Passivity

Linear boundary control and observation systems on real Hilbert spaces following Curtain and Zwart
(1995), Tucsnak and Weiss (2009), and Jacob and Zwart (2012): the real Hilbert-space
Gearhart–Prüss–Huang theorem (via `TauCeti.Semigroups.StronglyContinuousSemigroup.complexifyL2`);
`BoundaryControlNode`; `extrapolationGeneratorCLM` and `extrapolationControlOp`; elliptic boundary
solution maps (`boundarySolutionCLM`) and transfer functions (`transferLinearMap`, `transferCLM`,
`transferCLMOfGraphBounded`); impedance passivity (`IsImpedancePassive`,
`IsImpedancePassiveStateSpace`); and `ℓ²(ℕ; ℝ)` witnesses.

## References
* R. F. Curtain and H. Zwart, *An Introduction to Infinite-Dimensional Linear Systems Theory*, 1995.
* M. Tucsnak and G. Weiss, *Observation and Control for Operator Semigroups*, Birkhäuser, 2009.
* B. Jacob and H. J. Zwart, *Linear Port-Hamiltonian Systems on Infinite-Dimensional Spaces*, 2012.
* Thavamani Govindaraj, Jukka-Pekka Humaloja, Lassi Paunonen, *Robust Controllers for a Flexible
  Satellite Model*, arXiv:2204.03292 (2022) (source licensed under CC BY 4.0).
-/
public section
noncomputable section
open Filter Function MeasureTheory Set TauCeti TauCeti.Semigroups WithLp
open scoped ENNReal InnerProductSpace NNReal Topology

namespace OperatorSemigroup
universe u v w
local notation "ℂ₂[" E "]" => WithLp 2 (Complexification E)
/-! ### 1. Real Hilbert-Space Gearhart–Prüss–Huang Theorem -/
section RealGearhartPruss
variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
/-- **Gearhart–Prüss–Huang theorem on a real Hilbert space**: a uniformly bounded `C₀`-semigroup
`S` on a real Hilbert space `X` is uniformly exponentially stable if and only if
`i ℝ ⊆ ρ(A_ℂ)` and `sup_{ω ∈ ℝ} ‖R(i ω, A_ℂ)‖ < ∞` for the `L²`-complexified generator
`A_ℂ = S.generator.complexifyL2`. -/
theorem isUniformlyExponentiallyStable_iff_resolvent_bounded_imag_complexifyL2
    (S : StronglyContinuousSemigroup X) {M : ℝ} (hb : S.HasGrowthBound 0 M) :
    S.IsUniformlyExponentiallyStable ↔
      (∀ ω : ℝ,
        ((ω : ℂ) * Complex.I) ∈ LinearPMap.continuousResolventSet S.generator.complexifyL2) ∧
        ∃ K : ℝ, ∀ ω : ℝ,
          ‖LinearPMap.resolvent S.generator.complexifyL2 ((ω : ℂ) * Complex.I)‖ ≤ K := by
  rw [← S.isUniformlyExponentiallyStable_complexifyL2_iff,
    S.complexifyL2.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag
      S.isComplexLinear_complexifyL2 hb.complexifyL2,
    S.complexGenerator_complexifyL2]

/-- **Gearhart–Prüss–Huang theorem for contraction semigroups on a real Hilbert space**. -/
theorem contraction_isUniformlyExponentiallyStable_iff_resolvent_bounded_imag
    (S : ContractionSemigroup X) :
    S.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ↔
      (∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈
          LinearPMap.continuousResolventSet
            S.toStronglyContinuousSemigroup.generator.complexifyL2) ∧
        ∃ K : ℝ, ∀ ω : ℝ,
          ‖LinearPMap.resolvent S.toStronglyContinuousSemigroup.generator.complexifyL2
            ((ω : ℂ) * Complex.I)‖ ≤ K :=
  isUniformlyExponentiallyStable_iff_resolvent_bounded_imag_complexifyL2
    S.toStronglyContinuousSemigroup S.hasGrowthBound
end RealGearhartPruss
/-! ### 2. Extrapolation generator extension and clamped operators -/
section GeneralSemigroup
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
private lemma embed_eq_extrapolation_resolvent (S : StronglyContinuousSemigroup X) (y : X) :
    ExtrapolationSpace.embed S y = (ExtrapolationSpace.semigroup S).generator.resolvent
      S.extrapolationShift ((ExtrapolationSpace.resolventEquiv S S.extrapolationShift
        S.extrapolationShift_mem_resolventSet).symm y) := by
  simpa using ExtrapolationSpace.embed_resolventEquiv S S.canonicalGrowthBound
    S.canonicalGrowthOmega_lt_extrapolationShift ((ExtrapolationSpace.resolventEquiv S
      S.extrapolationShift S.extrapolationShift_mem_resolventSet).symm y)

theorem embed_mem_extrapolationGenerator_domain (S : StronglyContinuousSemigroup X) (y : X) :
    ExtrapolationSpace.embed S y ∈ (ExtrapolationSpace.semigroup S).generator.domain :=
  embed_eq_extrapolation_resolvent S y ▸ LinearPMap.resolvent_mem_domain
    ((ExtrapolationSpace.semigroup S).mem_continuousResolventSet_generator
      (ExtrapolationSpace.hasGrowthBound_semigroup S S.canonicalGrowthBound)
      S.canonicalGrowthOmega_lt_extrapolationShift) _

/-- Bounded extension `A₋₁|_X : X →L[ℝ] ExtrapolationSpace S` of the generator of `S`. -/
def extrapolationGeneratorCLM (S : StronglyContinuousSemigroup X) :
    X →L[ℝ] ExtrapolationSpace S :=
  S.extrapolationShift • ExtrapolationSpace.embed S - (ExtrapolationSpace.resolventEquiv S
    S.extrapolationShift S.extrapolationShift_mem_resolventSet).symm.toContinuousLinearMap

theorem extrapolationGeneratorCLM_apply_eq_generator (S : StronglyContinuousSemigroup X) (y : X) :
    extrapolationGeneratorCLM S y = (ExtrapolationSpace.semigroup S).generator
      ⟨ExtrapolationSpace.embed S y, embed_mem_extrapolationGenerator_domain S y⟩ := by
  have hμExt := (ExtrapolationSpace.semigroup S).mem_continuousResolventSet_generator
    (ExtrapolationSpace.hasGrowthBound_semigroup S S.canonicalGrowthBound)
    S.canonicalGrowthOmega_lt_extrapolationShift
  have heq := embed_eq_extrapolation_resolvent S y
  rw [show (⟨ExtrapolationSpace.embed S y, embed_mem_extrapolationGenerator_domain S y⟩ : _) =
    ⟨_, LinearPMap.resolvent_mem_domain hμExt _⟩ from Subtype.ext heq,
    LinearPMap.apply_resolvent hμExt, ← heq]; rfl

@[simp, grind =] theorem extrapolationGeneratorCLM_apply_of_mem_domain
    (S : StronglyContinuousSemigroup X) (x : S.generator.domain) :
    extrapolationGeneratorCLM S (x : X) = ExtrapolationSpace.embed S (S.generator x) := by
  have hμS := S.extrapolationShift_mem_resolventSet
  have hres : ExtrapolationSpace.resolventEquiv S S.extrapolationShift hμS
      (ExtrapolationSpace.embed S (S.extrapolationShift • (x : X) - S.generator x)) = (x : X) := by
    rw [ExtrapolationSpace.resolventEquiv_embed]; exact LinearPMap.resolvent_smul_sub_apply hμS x
  change S.extrapolationShift • ExtrapolationSpace.embed S (x : X) -
      (ExtrapolationSpace.resolventEquiv S S.extrapolationShift hμS).symm (x : X) = _
  rw [(ContinuousLinearEquiv.symm_apply_eq _).mpr hres.symm, map_sub, map_smul]; abel

theorem resolventEquiv_smul_embed_sub_extrapolationGeneratorCLM
    (S : StronglyContinuousSemigroup X) (y : X) :
    ExtrapolationSpace.resolventEquiv S S.extrapolationShift S.extrapolationShift_mem_resolventSet
      (S.extrapolationShift • ExtrapolationSpace.embed S y - extrapolationGeneratorCLM S y) =
      y := by
  let e := ExtrapolationSpace.resolventEquiv S S.extrapolationShift
    S.extrapolationShift_mem_resolventSet
  exact (congrArg e (sub_sub_cancel _ (e.symm y))).trans (e.apply_symm_apply y)
end GeneralSemigroup
section Clamped
variable {X : Type u} {U : Type v} [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U]
/-- The clamped domain `{x ∈ D(𝒜) | ℬ x = 0}` associated to `sysOp` and `bdryOp`. -/
def clampedDomain (sysOp : X →ₗ.[ℝ] X) (bdryOp : X →ₗ.[ℝ] U) (hdom : sysOp.domain ≤ bdryOp.domain) :
    Submodule ℝ X where
  carrier := {x : X | ∃ hx : x ∈ sysOp.domain, bdryOp ⟨x, hdom hx⟩ = 0}
  zero_mem' := ⟨sysOp.domain.zero_mem, bdryOp.map_zero⟩
  add_mem' := fun ⟨hx, hbx⟩ ⟨hy, hby⟩ ↦ ⟨sysOp.domain.add_mem hx hy, by
    change bdryOp (⟨_, hdom hx⟩ + ⟨_, hdom hy⟩) = 0; rw [bdryOp.map_add, hbx, hby, add_zero]⟩
  smul_mem' := fun c x ⟨hx, hbx⟩ ↦ ⟨sysOp.domain.smul_mem c hx, by
    change bdryOp (c • ⟨x, hdom hx⟩) = 0; rw [bdryOp.map_smul, hbx, smul_zero]⟩

@[simp, grind =] theorem mem_clampedDomain_iff (sysOp : X →ₗ.[ℝ] X) (bdryOp : X →ₗ.[ℝ] U)
    (hdom : sysOp.domain ≤ bdryOp.domain) (x : X) : x ∈ clampedDomain sysOp bdryOp hdom ↔
      ∃ hx : x ∈ sysOp.domain, bdryOp ⟨x, hdom hx⟩ = 0 := by rfl

theorem clampedDomain_le (sysOp : X →ₗ.[ℝ] X) (bdryOp : X →ₗ.[ℝ] U)
    (hdom : sysOp.domain ≤ bdryOp.domain) : clampedDomain sysOp bdryOp hdom ≤ sysOp.domain :=
  fun _ hx ↦ hx.1

/-- The clamped operator `A = 𝒜|_{ker ℬ}` on `clampedDomain sysOp bdryOp hdom`. -/
def clampedOperator (sysOp : X →ₗ.[ℝ] X) (bdryOp : X →ₗ.[ℝ] U)
    (hdom : sysOp.domain ≤ bdryOp.domain) : X →ₗ.[ℝ] X where
  domain := clampedDomain sysOp bdryOp hdom
  toFun := sysOp.toFun.comp (Submodule.inclusion (clampedDomain_le sysOp bdryOp hdom))

@[simp] theorem clampedOperator_domain (sysOp : X →ₗ.[ℝ] X) (bdryOp : X →ₗ.[ℝ] U)
    (hdom : sysOp.domain ≤ bdryOp.domain) :
    (clampedOperator sysOp bdryOp hdom).domain = clampedDomain sysOp bdryOp hdom := by rfl

@[simp] theorem clampedOperator_apply (sysOp : X →ₗ.[ℝ] X) (bdryOp : X →ₗ.[ℝ] U)
    (hdom : sysOp.domain ≤ bdryOp.domain) (x : (clampedOperator sysOp bdryOp hdom).domain) :
    clampedOperator sysOp bdryOp hdom x = sysOp ⟨(x : X), clampedDomain_le sysOp bdryOp hdom
      (clampedOperator_domain sysOp bdryOp hdom ▸ x.property)⟩ := by rfl
end Clamped
/-! ### 3. Boundary control nodes, extrapolation control, elliptic maps, and transfer functions -/
private lemma finiteDimensional_complexification {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : FiniteDimensional ℂ ℂ₂[E] :=
  have : Module.Finite ℝ ℂ₂[E] := Module.Finite.equiv
    ((WithLp.complexificationEquivProd E).toLinearEquiv.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toLinearEquiv).symm
  Module.Finite.of_restrictScalars_finite ℝ ℂ ℂ₂[E]

/-- Curtain–Zwart / Tucsnak–Weiss **boundary control and observation node** on real Hilbert spaces
`(X, U, Y)`. -/
structure BoundaryControlNode (X : Type u) (U : Type v) (Y : Type w)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] where
  /-- The unconstrained system operator `𝒜 : D(𝒜) ⊆ X → X`. -/
  sysOp : X →ₗ.[ℝ] X
  /-- The boundary operator `ℬ : D(ℬ) ⊆ X → U`. -/
  bdryOp : X →ₗ.[ℝ] U
  /-- Inclusion of the system domain into the boundary domain. -/
  domain_le : sysOp.domain ≤ bdryOp.domain
  /-- Linear observation operator `𝒞 : D(𝒜) → Y`. -/
  obsOp : sysOp.domain →ₗ[ℝ] Y
  /-- Strongly continuous semigroup `T(t)` of the homogeneous (`ℬ x = 0`) problem. -/
  semigroup : StronglyContinuousSemigroup X
  /-- Identification of the generator of `semigroup` with `𝒜|_{ker ℬ}`. -/
  generator_eq : semigroup.generator = clampedOperator sysOp bdryOp domain_le
  /-- Bounded right inverse `H : U →L[ℝ] X` of `ℬ` valued in `D(𝒜)`. -/
  rightInverse : U →L[ℝ] X
  /-- Every `rightInverse u` belongs to `D(𝒜)`. -/
  rightInverse_mem_domain : ∀ u : U, rightInverse u ∈ sysOp.domain
  /-- Bounded operator `𝒜 H : U →L[ℝ] X`. -/
  sysRightInverse : U →L[ℝ] X
  /-- Pointwise agreement `sysRightInverse u = 𝒜 (H u)`. -/
  sysRightInverse_apply : ∀ u, sysRightInverse u = sysOp ⟨rightInverse u, rightInverse_mem_domain u⟩
  /-- Right-inverse identity `ℬ (H u) = u`. -/
  bdryOp_rightInverse : ∀ u, bdryOp ⟨rightInverse u, domain_le (rightInverse_mem_domain u)⟩ = u

namespace BoundaryControlNode
variable {X : Type u} {U : Type v} {Y : Type w}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] (sys : BoundaryControlNode X U Y)
/-- The clamped operator `A = 𝒜|_{ker ℬ}` of `sys`. -/
def clampedOp : X →ₗ.[ℝ] X := clampedOperator sys.sysOp sys.bdryOp sys.domain_le

theorem clampedOp_def : sys.clampedOp = clampedOperator sys.sysOp sys.bdryOp sys.domain_le := by rfl

theorem semigroup_generator_eq : sys.semigroup.generator = sys.clampedOp := sys.generator_eq

@[simp, grind =] theorem mem_clampedOp_domain_iff (x : X) : x ∈ sys.clampedOp.domain ↔
    ∃ hx : x ∈ sys.sysOp.domain, sys.bdryOp ⟨x, sys.domain_le hx⟩ = 0 := by rfl

theorem clampedOp_domain_le : sys.clampedOp.domain ≤ sys.sysOp.domain :=
  clampedDomain_le sys.sysOp sys.bdryOp sys.domain_le

@[simp] theorem clampedOp_apply (x : sys.clampedOp.domain) :
    sys.clampedOp x = sys.sysOp ⟨(x : X), sys.clampedOp_domain_le x.property⟩ := by rfl

theorem bdryOp_eq_zero_of_mem_clampedOp {x : X} (hx : x ∈ sys.clampedOp.domain) :
    sys.bdryOp ⟨x, sys.domain_le (sys.clampedOp_domain_le hx)⟩ = 0 :=
  ((sys.mem_clampedOp_domain_iff x).mp hx).2

/-- Restriction `C = 𝒞|_{D(A)}` of the observation operator to `D(A)`. -/
def clampedObsOp : sys.clampedOp.domain →ₗ[ℝ] Y :=
  sys.obsOp.comp (Submodule.inclusion sys.clampedOp_domain_le)

@[simp, grind =] theorem clampedObsOp_apply (x : sys.clampedOp.domain) :
    sys.clampedObsOp x = sys.obsOp ⟨(x : X), sys.clampedOp_domain_le x.property⟩ := by rfl

/-- Graph-boundedness of `obsOp` with respect to `sysOp`: `‖𝒞 x‖ ≤ C (‖x‖ + ‖𝒜 x‖)` on `D(𝒜)`. -/
def IsGraphBoundedObs : Prop :=
  ∃ C : ℝ, ∀ x : sys.sysOp.domain, ‖sys.obsOp x‖ ≤ C * (‖(x : X)‖ + ‖sys.sysOp x‖)

@[simp, grind =] theorem isGraphBoundedObs_iff : sys.IsGraphBoundedObs ↔
    ∃ C : ℝ, ∀ x : sys.sysOp.domain, ‖sys.obsOp x‖ ≤ C * (‖(x : X)‖ + ‖sys.sysOp x‖) := by rfl

/-- Bounded extrapolated generator `A₋₁|_X : X →L[ℝ] ExtrapolationSpace sys.semigroup`. -/
def extrapolatedGenCLM : X →L[ℝ] ExtrapolationSpace sys.semigroup :=
  extrapolationGeneratorCLM sys.semigroup

theorem extrapolatedGenCLM_def : sys.extrapolatedGenCLM = extrapolationGeneratorCLM sys.semigroup :=
  by rfl

@[simp, grind =] theorem extrapolatedGenCLM_apply_clampedOp (x : sys.clampedOp.domain) :
    sys.extrapolatedGenCLM (x : X) = ExtrapolationSpace.embed sys.semigroup (sys.clampedOp x) := by
  let x' : sys.semigroup.generator.domain :=
    ⟨(x : X), sys.semigroup_generator_eq.symm ▸ x.property⟩
  exact (extrapolationGeneratorCLM_apply_of_mem_domain sys.semigroup x').trans
    (congrArg (ExtrapolationSpace.embed sys.semigroup) (sys.semigroup_generator_eq.le.2 rfl))

/-- The **extrapolation control operator** `B : U →L[ℝ] ExtrapolationSpace sys.semigroup`. -/
def extrapolationControlOp : U →L[ℝ] ExtrapolationSpace sys.semigroup :=
  (ExtrapolationSpace.embed sys.semigroup).comp sys.sysRightInverse -
    sys.extrapolatedGenCLM.comp sys.rightInverse

@[simp, grind =] theorem extrapolationControlOp_apply (u : U) :
    sys.extrapolationControlOp u = ExtrapolationSpace.embed sys.semigroup (sys.sysRightInverse u) -
      sys.extrapolatedGenCLM (sys.rightInverse u) := by rfl

/-- **Tucsnak–Weiss representation identity**: `ι (𝒜 x) = A₋₁ x + B (ℬ x)` for all `x ∈ D(𝒜)`. -/
theorem embed_sysOp_eq_add_extrapolationControlOp (x : sys.sysOp.domain) :
    ExtrapolationSpace.embed sys.semigroup (sys.sysOp x) = sys.extrapolatedGenCLM (x : X) +
      sys.extrapolationControlOp (sys.bdryOp ⟨(x : X), sys.domain_le x.property⟩) := by
  set u : U := sys.bdryOp ⟨(x : X), sys.domain_le x.property⟩
  have hw_sys := sys.sysOp.domain.sub_mem x.property (sys.rightInverse_mem_domain u)
  have hw_bdry : sys.bdryOp ⟨(x : X) - sys.rightInverse u, sys.domain_le hw_sys⟩ = 0 := by
    rw [show (⟨(x : X) - sys.rightInverse u, sys.domain_le hw_sys⟩ : sys.bdryOp.domain) =
      ⟨(x : X), sys.domain_le x.property⟩ - ⟨sys.rightInverse u,
        sys.domain_le (sys.rightInverse_mem_domain u)⟩ from rfl,
      LinearPMap.map_sub, sys.bdryOp_rightInverse u, sub_self]
  let w : sys.clampedOp.domain :=
    ⟨(x : X) - sys.rightInverse u, (sys.mem_clampedOp_domain_iff _).mpr ⟨hw_sys, hw_bdry⟩⟩
  have hgen := sys.extrapolatedGenCLM_apply_clampedOp w
  have hw_val : sys.clampedOp w = sys.sysOp x - sys.sysRightInverse u := by
    rw [clampedOp_apply, sys.sysRightInverse_apply u]
    exact LinearPMap.map_sub sys.sysOp x ⟨sys.rightInverse u, sys.rightInverse_mem_domain u⟩
  rw [map_sub sys.extrapolatedGenCLM (x : X) (sys.rightInverse u), hw_val, map_sub] at hgen
  rw [eq_add_of_sub_eq hgen.symm, extrapolationControlOp_apply]; abel

/-- **Tucsnak–Weiss Proposition 10.1.2 (Existence and Uniqueness)**. -/
theorem existsUnique_extrapolationControlOp :
    ∃! B : U →L[ℝ] ExtrapolationSpace sys.semigroup, ∀ x : sys.sysOp.domain,
      ExtrapolationSpace.embed sys.semigroup (sys.sysOp x) =
        sys.extrapolatedGenCLM (x : X) + B (sys.bdryOp ⟨(x : X), sys.domain_le x.property⟩) := by
  refine ⟨sys.extrapolationControlOp, sys.embed_sysOp_eq_add_extrapolationControlOp, fun B hB ↦ ?_⟩
  ext u; have hu := hB ⟨sys.rightInverse u, sys.rightInverse_mem_domain u⟩
  simp only [sys.bdryOp_rightInverse u, ← sys.sysRightInverse_apply u] at hu
  rw [extrapolationControlOp_apply, hu]; abel

theorem domain_le_complexifyL2 : sys.sysOp.complexifyL2.domain ≤ sys.bdryOp.complexifyL2.domain :=
  fun _ hz ↦ by
    rw [LinearPMap.mem_complexifyL2_domain] at hz ⊢; exact ⟨sys.domain_le hz.1, sys.domain_le hz.2⟩

theorem clampedOp_complexifyL2_domain_le :
    sys.clampedOp.complexifyL2.domain ≤ sys.sysOp.complexifyL2.domain := fun _ hz ↦ by
  rw [LinearPMap.mem_complexifyL2_domain] at hz ⊢
  exact ⟨sys.clampedOp_domain_le hz.1, sys.clampedOp_domain_le hz.2⟩

theorem mem_clampedOp_complexifyL2_domain_iff (z : ℂ₂[X]) :
    z ∈ sys.clampedOp.complexifyL2.domain ↔ ∃ hz : z ∈ sys.sysOp.complexifyL2.domain,
      sys.bdryOp.complexifyL2 ⟨z, sys.domain_le_complexifyL2 hz⟩ = 0 := by
  rw [LinearPMap.mem_complexifyL2_domain]; refine ⟨fun ⟨hre, him⟩ ↦ ?_, fun ⟨hz, hbz⟩ ↦ ?_⟩
  · obtain ⟨hre_s, hre_b⟩ := (sys.mem_clampedOp_domain_iff _).mp hre
    obtain ⟨him_s, him_b⟩ := (sys.mem_clampedOp_domain_iff _).mp him
    refine ⟨(LinearPMap.mem_complexifyL2_domain _ _).mpr ⟨hre_s, him_s⟩, ?_⟩
    apply ofLp_injective 2; ext <;> simp [hre_b, him_b]
  · obtain ⟨hre_s, him_s⟩ := (LinearPMap.mem_complexifyL2_domain _ _).mp hz
    exact ⟨(sys.mem_clampedOp_domain_iff _).mpr
        ⟨hre_s, by simpa using congrArg (fun w ↦ w.ofLp.re) hbz⟩,
      (sys.mem_clampedOp_domain_iff _).mpr
        ⟨him_s, by simpa using congrArg (fun w ↦ w.ofLp.im) hbz⟩⟩

private lemma rightInverse_complexifyL2_mem_domain (u : ℂ₂[U]) :
    sys.rightInverse.complexifyL2 u ∈ sys.sysOp.complexifyL2.domain := by
  rw [LinearPMap.mem_complexifyL2_domain]; simp [sys.rightInverse_mem_domain]

private lemma sysOp_complexifyL2_rightInverse (u : ℂ₂[U]) :
    sys.sysOp.complexifyL2 ⟨sys.rightInverse.complexifyL2 u,
      sys.rightInverse_complexifyL2_mem_domain u⟩ = sys.sysRightInverse.complexifyL2 u := by
  apply ofLp_injective 2; ext <;> simp [← sys.sysRightInverse_apply]

private lemma bdryOp_complexifyL2_rightInverse (u : ℂ₂[U]) :
    sys.bdryOp.complexifyL2 ⟨sys.rightInverse.complexifyL2 u,
      sys.domain_le_complexifyL2 (sys.rightInverse_complexifyL2_mem_domain u)⟩ = u := by
  apply ofLp_injective 2; ext <;> simp [sys.bdryOp_rightInverse]

private lemma sysOp_complexifyL2_eq_clampedOp (z : sys.clampedOp.complexifyL2.domain) :
    sys.sysOp.complexifyL2 ⟨(z : _), sys.clampedOp_complexifyL2_domain_le z.property⟩ =
      sys.clampedOp.complexifyL2 z := by apply ofLp_injective 2; ext <;> simp

/-- Domain-valued complexified elliptic boundary solution operator `D_λ : U_ℂ →L[ℂ] D(𝒜_ℂ)`. -/
def boundarySolutionDomainCLM {lam : ℂ}
    (hlam : lam ∈ sys.clampedOp.complexifyL2.continuousResolventSet) :
    ℂ₂[U] →L[ℂ] sys.sysOp.complexifyL2.domain :=
  (sys.rightInverse.complexifyL2 - (sys.clampedOp.complexifyL2.resolvent lam).comp
    (lam • sys.rightInverse.complexifyL2 - sys.sysRightInverse.complexifyL2)).codRestrict
    sys.sysOp.complexifyL2.domain fun u ↦
      sys.sysOp.complexifyL2.domain.sub_mem (sys.rightInverse_complexifyL2_mem_domain u)
        (sys.clampedOp_complexifyL2_domain_le (LinearPMap.resolvent_mem_domain hlam _))

/-- Complexified elliptic boundary solution operator `D_λ : U_ℂ →L[ℂ] X_ℂ` for `lam ∈ ρ(A_ℂ)`. -/
def boundarySolutionCLM {lam : ℂ}
    (hlam : lam ∈ sys.clampedOp.complexifyL2.continuousResolventSet) :
    ℂ₂[U] →L[ℂ] ℂ₂[X] :=
  sys.sysOp.complexifyL2.domain.subtypeL.comp (sys.boundarySolutionDomainCLM hlam)

theorem boundarySolutionCLM_apply {lam : ℂ}
    (hlam : lam ∈ sys.clampedOp.complexifyL2.continuousResolventSet) (u : ℂ₂[U]) :
    sys.boundarySolutionCLM hlam u = sys.rightInverse.complexifyL2 u -
      sys.clampedOp.complexifyL2.resolvent lam
        (lam • sys.rightInverse.complexifyL2 u - sys.sysRightInverse.complexifyL2 u) := by rfl

@[simp] theorem coe_boundarySolutionDomainCLM {lam : ℂ}
    (hlam : lam ∈ sys.clampedOp.complexifyL2.continuousResolventSet) (u : ℂ₂[U]) :
    (sys.boundarySolutionDomainCLM hlam u : ℂ₂[X]) = sys.boundarySolutionCLM hlam u := by rfl

theorem boundarySolutionCLM_mem_domain {lam : ℂ}
    (hlam : lam ∈ sys.clampedOp.complexifyL2.continuousResolventSet) (u : ℂ₂[U]) :
    sys.boundarySolutionCLM hlam u ∈ sys.sysOp.complexifyL2.domain :=
  (sys.boundarySolutionDomainCLM hlam u).property

@[simp, grind =] theorem sysOp_boundarySolutionCLM {lam : ℂ}
    (hlam : lam ∈ sys.clampedOp.complexifyL2.continuousResolventSet) (u : ℂ₂[U]) :
    sys.sysOp.complexifyL2
        ⟨sys.boundarySolutionCLM hlam u, sys.boundarySolutionCLM_mem_domain hlam u⟩ =
      lam • sys.boundarySolutionCLM hlam u := by
  set w := lam • sys.rightInverse.complexifyL2 u - sys.sysRightInverse.complexifyL2 u
  have hmk : (⟨sys.boundarySolutionCLM hlam u, sys.boundarySolutionCLM_mem_domain hlam u⟩ :
      sys.sysOp.complexifyL2.domain) =
      ⟨sys.rightInverse.complexifyL2 u, sys.rightInverse_complexifyL2_mem_domain u⟩ -
        ⟨_, sys.clampedOp_complexifyL2_domain_le (LinearPMap.resolvent_mem_domain hlam w)⟩ := rfl
  rw [congrArg sys.sysOp.complexifyL2 hmk, LinearPMap.map_sub, sys.sysOp_complexifyL2_rightInverse,
    sys.sysOp_complexifyL2_eq_clampedOp ⟨_, LinearPMap.resolvent_mem_domain hlam w⟩,
    LinearPMap.apply_resolvent hlam w, boundarySolutionCLM_apply]; dsimp only [w]; rw [smul_sub]
  abel

@[simp, grind =] theorem bdryOp_boundarySolutionCLM {lam : ℂ}
    (hlam : lam ∈ sys.clampedOp.complexifyL2.continuousResolventSet) (u : ℂ₂[U]) :
    sys.bdryOp.complexifyL2 ⟨sys.boundarySolutionCLM hlam u,
      sys.domain_le_complexifyL2 (sys.boundarySolutionCLM_mem_domain hlam u)⟩ = u := by
  set w := lam • sys.rightInverse.complexifyL2 u - sys.sysRightInverse.complexifyL2 u
  obtain ⟨hres_s, hres_b⟩ :=
    (sys.mem_clampedOp_complexifyL2_domain_iff _).mp (LinearPMap.resolvent_mem_domain hlam w)
  have hmk : (⟨sys.boundarySolutionCLM hlam u,
      sys.domain_le_complexifyL2 (sys.boundarySolutionCLM_mem_domain hlam u)⟩ :
      sys.bdryOp.complexifyL2.domain) =
      ⟨_, sys.domain_le_complexifyL2 (sys.rightInverse_complexifyL2_mem_domain u)⟩ -
        ⟨_, sys.domain_le_complexifyL2 hres_s⟩ := rfl
  rw [congrArg sys.bdryOp.complexifyL2 hmk, LinearPMap.map_sub,
    sys.bdryOp_complexifyL2_rightInverse u, hres_b, sub_zero]

theorem embed_complexifyL2_sysOp (z : sys.sysOp.complexifyL2.domain) :
    (ExtrapolationSpace.embed sys.semigroup).complexifyL2 (sys.sysOp.complexifyL2 z) =
      sys.extrapolatedGenCLM.complexifyL2 (z : ℂ₂[X]) + sys.extrapolationControlOp.complexifyL2
        (sys.bdryOp.complexifyL2 ⟨(z : _), sys.domain_le_complexifyL2 z.property⟩) := by
  obtain ⟨hre, him⟩ := (LinearPMap.mem_complexifyL2_domain _ _).mp z.property
  apply ofLp_injective 2; ext
  · simpa using sys.embed_sysOp_eq_add_extrapolationControlOp ⟨z.val.ofLp.re, hre⟩
  · simpa using sys.embed_sysOp_eq_add_extrapolationControlOp ⟨z.val.ofLp.im, him⟩

/-- **Extrapolation resolvent link**: `(λ ι_ℂ - (A₋₁)_ℂ) (D_λ u) = B_ℂ u`. -/
theorem embed_complexifyL2_boundarySolutionCLM {lam : ℂ}
    (hlam : lam ∈ sys.clampedOp.complexifyL2.continuousResolventSet) (u : ℂ₂[U]) :
    lam • (ExtrapolationSpace.embed sys.semigroup).complexifyL2 (sys.boundarySolutionCLM hlam u) -
      sys.extrapolatedGenCLM.complexifyL2 (sys.boundarySolutionCLM hlam u) =
      sys.extrapolationControlOp.complexifyL2 u := by
  have hrep := sys.embed_complexifyL2_sysOp
    ⟨sys.boundarySolutionCLM hlam u, sys.boundarySolutionCLM_mem_domain hlam u⟩
  rw [sys.sysOp_boundarySolutionCLM hlam u, map_smul, sys.bdryOp_boundarySolutionCLM hlam u] at hrep
  exact sub_eq_of_eq_add' hrep

private lemma eq_zero_of_extrapolatedGenCLM_complexifyL2_eq_smul {lam : ℂ}
    (hlam : lam ∈ sys.clampedOp.complexifyL2.continuousResolventSet) {z : ℂ₂[X]}
    (hz : sys.extrapolatedGenCLM.complexifyL2 z =
      lam • (ExtrapolationSpace.embed sys.semigroup).complexifyL2 z) : z = 0 := by
  let S := sys.semigroup; let μ := S.extrapolationShift
  have hμ := S.extrapolationShift_mem_resolventSet
  let Rinv := (ExtrapolationSpace.resolventEquiv S μ hμ).toContinuousLinearMap
  let ιC := (ExtrapolationSpace.embed S).complexifyL2
  have hid : Rinv.complexifyL2 ((μ : ℂ) • ιC z - sys.extrapolatedGenCLM.complexifyL2 z) = z := by
    rw [sys.extrapolatedGenCLM_def]; apply ofLp_injective 2; ext
    · simpa [S, μ, Rinv, ιC] using resolventEquiv_smul_embed_sub_extrapolationGeneratorCLM S _
    · simpa [S, μ, Rinv, ιC] using resolventEquiv_smul_embed_sub_extrapolationGeneratorCLM S _
  have hcomp : Rinv.comp (ExtrapolationSpace.embed S) = S.generator.resolvent μ :=
    ContinuousLinearMap.ext (ExtrapolationSpace.resolventEquiv_embed S μ hμ)
  have hz_eq : z = ((μ : ℂ) - lam) • (S.generator.resolvent μ).complexifyL2 z := by
    conv_lhs => rw [← hid]
    rw [hz, ← sub_smul, map_smul, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.complexifyL2_comp, hcomp]
  have hz_dom : z ∈ sys.clampedOp.complexifyL2.domain := hz_eq ▸
    sys.clampedOp.complexifyL2.domain.smul_mem _ (by
      rw [LinearPMap.mem_complexifyL2_domain,
        ← congrArg LinearPMap.domain sys.semigroup_generator_eq]
      simp [-StronglyContinuousSemigroup.generator_domain, S, μ,
        LinearPMap.resolvent_mem_domain hμ])
  have hinj : ιC (sys.clampedOp.complexifyL2 ⟨z, hz_dom⟩) = ιC (lam • z) := by
    obtain ⟨hre, him⟩ := (LinearPMap.mem_complexifyL2_domain _ _).mp hz_dom
    rw [map_smul, ← hz]; symm; apply ofLp_injective 2; ext
    · simpa [S, ιC] using sys.extrapolatedGenCLM_apply_clampedOp ⟨z.ofLp.re, hre⟩
    · simpa [S, ιC] using sys.extrapolatedGenCLM_apply_clampedOp ⟨z.ofLp.im, him⟩
  refine congrArg Subtype.val (LinearPMap.eq_zero_of_apply_eq_smul hlam ⟨z, hz_dom⟩ ?_)
  apply ofLp_injective 2; ext
  · exact ExtrapolationSpace.embed_injective S
      (by simpa [ιC] using congrArg (fun w ↦ w.ofLp.re) hinj)
  · exact ExtrapolationSpace.embed_injective S
      (by simpa [ιC] using congrArg (fun w ↦ w.ofLp.im) hinj)

/-- **Uniqueness of the extrapolation resolvent representation**. -/
theorem eq_boundarySolutionCLM_iff_extrapolation {lam : ℂ}
    (hlam : lam ∈ sys.clampedOp.complexifyL2.continuousResolventSet) (x : ℂ₂[X]) (u : ℂ₂[U]) :
    lam • (ExtrapolationSpace.embed sys.semigroup).complexifyL2 x -
      sys.extrapolatedGenCLM.complexifyL2 x =
      sys.extrapolationControlOp.complexifyL2 u ↔ x = sys.boundarySolutionCLM hlam u := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ sys.embed_complexifyL2_boundarySolutionCLM hlam u⟩
  have h0 := sub_eq_zero.mpr (hx.trans (sys.embed_complexifyL2_boundarySolutionCLM hlam u).symm)
  refine sub_eq_zero.mp (sys.eq_zero_of_extrapolatedGenCLM_complexifyL2_eq_smul hlam ?_)
  rw [map_sub, map_sub, smul_sub]
  exact sub_eq_zero.mp (by convert neg_eq_zero.mpr h0 using 1; abel)

/-- **Inhomogeneous elliptic boundary value decomposition (Tucsnak–Weiss Remark 10.1.3)**. -/
theorem eq_resolvent_add_boundarySolutionCLM_iff {lam : ℂ}
    (hlam : lam ∈ sys.clampedOp.complexifyL2.continuousResolventSet)
    (x : sys.sysOp.complexifyL2.domain) (f : ℂ₂[X]) (u : ℂ₂[U]) :
    (lam • (x : ℂ₂[X]) - sys.sysOp.complexifyL2 x = f ∧
        sys.bdryOp.complexifyL2 ⟨(x : _), sys.domain_le_complexifyL2 x.property⟩ = u) ↔
      (x : ℂ₂[X]) =
        sys.clampedOp.complexifyL2.resolvent lam f + sys.boundarySolutionCLM hlam u := by
  let D := sys.boundarySolutionCLM hlam u; have hD := sys.boundarySolutionCLM_mem_domain hlam u
  refine ⟨fun ⟨hf, hu⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hv_sys := sys.sysOp.complexifyL2.domain.sub_mem x.property hD
    have hv_bdry : sys.bdryOp.complexifyL2 ⟨_, sys.domain_le_complexifyL2 hv_sys⟩ = 0 := by
      rw [congrArg sys.bdryOp.complexifyL2 (show (⟨(x : _) - D,
          sys.domain_le_complexifyL2 hv_sys⟩ : sys.bdryOp.complexifyL2.domain) =
          ⟨(x : _), sys.domain_le_complexifyL2 x.property⟩ -
            ⟨D, sys.domain_le_complexifyL2 hD⟩ from rfl),
        LinearPMap.map_sub, hu, sys.bdryOp_boundarySolutionCLM hlam u, sub_self]
    let v : sys.clampedOp.complexifyL2.domain :=
      ⟨(x : _) - D, (sys.mem_clampedOp_complexifyL2_domain_iff _).mpr ⟨hv_sys, hv_bdry⟩⟩
    have hv_eq : lam • (v : ℂ₂[X]) - sys.clampedOp.complexifyL2 v = f := by
      rw [← sys.sysOp_complexifyL2_eq_clampedOp v, congrArg sys.sysOp.complexifyL2
          (show (⟨(v : _), sys.clampedOp_complexifyL2_domain_le v.property⟩ : _) =
            x - ⟨D, hD⟩ from rfl),
        LinearPMap.map_sub, sys.sysOp_boundarySolutionCLM hlam u]
      dsimp only [v, D]; rw [smul_sub, ← hf]; abel
    exact eq_add_of_sub_eq (hv_eq ▸ LinearPMap.resolvent_smul_sub_apply hlam v).symm
  · have hR_clamped := LinearPMap.resolvent_mem_domain hlam f
    obtain ⟨hR_sys, hR_bdry⟩ := (sys.mem_clampedOp_complexifyL2_domain_iff _).mp hR_clamped
    refine ⟨?_, by rw [congrArg sys.bdryOp.complexifyL2 (Subtype.ext hx : (⟨(x : _), _⟩ : _) =
        ⟨_, sys.domain_le_complexifyL2 hR_sys⟩ + ⟨D, sys.domain_le_complexifyL2 hD⟩),
      LinearPMap.map_add, hR_bdry, sys.bdryOp_boundarySolutionCLM hlam u, zero_add]⟩
    rw [hx, congrArg sys.sysOp.complexifyL2 (Subtype.ext hx : x = ⟨_, hR_sys⟩ + ⟨D, hD⟩),
      LinearPMap.map_add, sys.sysOp_complexifyL2_eq_clampedOp ⟨_, hR_clamped⟩,
      LinearPMap.apply_resolvent hlam f, sys.sysOp_boundarySolutionCLM hlam u, smul_add]; abel

theorem continuous_boundarySolutionCLM_of_continuous {α : Type*} [TopologicalSpace α] {g : α → ℂ}
    (hg_cont : Continuous g)
    (hg_mem : ∀ a : α, g a ∈ sys.clampedOp.complexifyL2.continuousResolventSet) :
    Continuous (fun a : α ↦ sys.boundarySolutionCLM (hg_mem a)) := by
  have hcont_res : Continuous (fun a : α ↦ sys.clampedOp.complexifyL2.resolvent (g a)) :=
    (LinearPMap.analyticOnNhd_resolvent sys.clampedOp.complexifyL2).continuousOn.comp_continuous
      hg_cont hg_mem
  rw [show (fun a ↦ sys.boundarySolutionCLM (hg_mem a)) = fun a ↦ sys.rightInverse.complexifyL2 -
    (sys.clampedOp.complexifyL2.resolvent (g a)).comp
      (g a • sys.rightInverse.complexifyL2 - sys.sysRightInverse.complexifyL2) by
    funext a; ext; rfl]
  fun_prop

theorem continuousOn_boundarySolutionCLM_imag :
    Continuous (fun ω : {ω : ℝ | ((ω : ℂ) * Complex.I) ∈
        sys.clampedOp.complexifyL2.continuousResolventSet} ↦
      sys.boundarySolutionCLM ω.property) :=
  sys.continuous_boundarySolutionCLM_of_continuous
    ((Complex.continuous_ofReal.comp continuous_subtypeVal).mul continuous_const)
    fun ω ↦ ω.property

/-- **Transfer function** `G(λ) = 𝒞_ℂ D_λ : U_ℂ →ₗ[ℂ] Y_ℂ` at `lam ∈ ρ(A_ℂ)`. -/
def transferLinearMap {lam : ℂ}
    (hlam : lam ∈ sys.clampedOp.complexifyL2.continuousResolventSet) :
    ℂ₂[U] →ₗ[ℂ] ℂ₂[Y] :=
  let obsC := (LinearPMap.mk sys.sysOp.domain sys.obsOp).complexifyL2
  obsC.toFun.comp ((LinearEquiv.ofEq _ _ (by simp [obsC])).toLinearMap.comp
    (sys.boundarySolutionDomainCLM hlam).toLinearMap)

@[simp] theorem transferLinearMap_apply_re {lam : ℂ}
    (hlam : lam ∈ sys.clampedOp.complexifyL2.continuousResolventSet) (u : ℂ₂[U]) :
    (sys.transferLinearMap hlam u).ofLp.re = sys.obsOp ⟨(sys.boundarySolutionCLM hlam u).ofLp.re,
      ((LinearPMap.mem_complexifyL2_domain _ _).mp
        (sys.boundarySolutionCLM_mem_domain hlam u)).1⟩ := by simp [transferLinearMap]

@[simp] theorem transferLinearMap_apply_im {lam : ℂ}
    (hlam : lam ∈ sys.clampedOp.complexifyL2.continuousResolventSet) (u : ℂ₂[U]) :
    (sys.transferLinearMap hlam u).ofLp.im = sys.obsOp ⟨(sys.boundarySolutionCLM hlam u).ofLp.im,
      ((LinearPMap.mem_complexifyL2_domain _ _).mp
        (sys.boundarySolutionCLM_mem_domain hlam u)).2⟩ := by simp [transferLinearMap]

/-- Continuous linear **transfer function** `G(λ) : U_ℂ →L[ℂ] Y_ℂ` when `FiniteDimensional ℝ U`. -/
def transferCLM [FiniteDimensional ℝ U] {lam : ℂ}
    (hlam : lam ∈ sys.clampedOp.complexifyL2.continuousResolventSet) : ℂ₂[U] →L[ℂ] ℂ₂[Y] :=
  have := finiteDimensional_complexification (E := U)
  (sys.transferLinearMap hlam).toContinuousLinearMap

@[simp, grind =] theorem transferCLM_apply [FiniteDimensional ℝ U] {lam : ℂ}
    (hlam : lam ∈ sys.clampedOp.complexifyL2.continuousResolventSet) (u : ℂ₂[U]) :
    sys.transferCLM hlam u = sys.transferLinearMap hlam u := by rfl

private lemma norm_transferLinearMap_le (hobs : sys.IsGraphBoundedObs) {lam : ℂ}
    (hlam : lam ∈ sys.clampedOp.complexifyL2.continuousResolventSet) (u : ℂ₂[U]) :
    ‖sys.transferLinearMap hlam u‖ ≤
      Real.sqrt 2 * max hobs.choose 0 * (1 + ‖lam‖) * ‖sys.boundarySolutionCLM hlam‖ * ‖u‖ := by
  let C := max hobs.choose 0; set z := sys.boundarySolutionCLM hlam u
  have hsys := sys.sysOp_boundarySolutionCLM hlam u
  let B := C * (1 + ‖lam‖) * (‖sys.boundarySolutionCLM hlam‖ * ‖u‖)
  have hbound : ∀ x : sys.sysOp.domain, ‖(x : X)‖ ≤ ‖z‖ → ‖sys.sysOp x‖ ≤ ‖lam • z‖ →
      ‖sys.obsOp x‖ ≤ B := fun x hx1 hx2 ↦
    ((hobs.choose_spec x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hx1 hx2) (le_max_right _ _)).trans (by
        rw [norm_smul, show C * (‖z‖ + ‖lam‖ * ‖z‖) = C * (1 + ‖lam‖) * ‖z‖ by ring]
        exact mul_le_mul_of_nonneg_left
          ((sys.boundarySolutionCLM hlam).le_opNorm u) (by positivity)))
  have hre : ∀ w : ℂ₂[X], ‖w.ofLp.re‖ ≤ ‖w‖ ∧ ‖w.ofLp.im‖ ≤ ‖w‖ := fun w ↦
    ⟨le_of_sq_le_sq (by nlinarith [WithLp.complexification_norm_sq_eq w, sq_nonneg ‖w.ofLp.im‖])
      (norm_nonneg w),
     le_of_sq_le_sq (by nlinarith [WithLp.complexification_norm_sq_eq w, sq_nonneg ‖w.ofLp.re‖])
      (norm_nonneg w)⟩
  have hobs_re : ‖(sys.transferLinearMap hlam u).ofLp.re‖ ≤ B := by
    have h1 := congrArg (fun w ↦ w.ofLp.re) hsys; rw [LinearPMap.complexifyL2_apply_re] at h1
    rw [sys.transferLinearMap_apply_re]; exact hbound _ (hre z).1 (h1 ▸ (hre (lam • z)).1)
  have hobs_im : ‖(sys.transferLinearMap hlam u).ofLp.im‖ ≤ B := by
    have h1 := congrArg (fun w ↦ w.ofLp.im) hsys; rw [LinearPMap.complexifyL2_apply_im] at h1
    rw [sys.transferLinearMap_apply_im]; exact hbound _ (hre z).2 (h1 ▸ (hre (lam • z)).2)
  refine le_of_sq_le_sq ?_ (by positivity); rw [WithLp.complexification_norm_sq_eq]
  have h2 : (2 : ℝ) * B ^ 2 =
      (Real.sqrt 2 * C * (1 + ‖lam‖) * ‖sys.boundarySolutionCLM hlam‖ * ‖u‖) ^ 2 := by
    conv_lhs => rw [(Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm]
    dsimp only [B]; ring
  linarith [pow_le_pow_left₀ (norm_nonneg _) hobs_re 2, pow_le_pow_left₀ (norm_nonneg _) hobs_im 2]

/-- Continuous linear **transfer function** `G(λ) : U_ℂ →L[ℂ] Y_ℂ` under `IsGraphBoundedObs`. -/
def transferCLMOfGraphBounded (hobs : sys.IsGraphBoundedObs) {lam : ℂ}
    (hlam : lam ∈ sys.clampedOp.complexifyL2.continuousResolventSet) : ℂ₂[U] →L[ℂ] ℂ₂[Y] :=
  (sys.transferLinearMap hlam).mkContinuous
    (Real.sqrt 2 * max hobs.choose 0 * (1 + ‖lam‖) * ‖sys.boundarySolutionCLM hlam‖)
    (sys.norm_transferLinearMap_le hobs hlam)

@[simp, grind =] theorem transferCLMOfGraphBounded_apply (hobs : sys.IsGraphBoundedObs) {lam : ℂ}
    (hlam : lam ∈ sys.clampedOp.complexifyL2.continuousResolventSet) (u : ℂ₂[U]) :
    sys.transferCLMOfGraphBounded hobs hlam u = sys.transferLinearMap hlam u := by rfl
end BoundaryControlNode

/-! ### 4. Impedance passivity for boundary control nodes and state-space triples -/
private lemma hasDerivAt_half_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖f s‖ ^ 2) ⟪f t, f'⟫_ℝ t := by
  simpa [mul_comm, ← mul_assoc] using hf.norm_sq.const_mul (1 / 2 : ℝ)

section BCSPassivity
variable {X : Type u} {U : Type v}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
/-- A classical trajectory `(x, u, y)` on `(0, ∞)` of `sys : BoundaryControlNode X U U`. -/
def IsClassicalBCSTrajectory (sys : BoundaryControlNode X U U) (x : ℝ → X) (u y : ℝ → U) : Prop :=
  ∀ t > 0, ∃ hx : x t ∈ sys.sysOp.domain, HasDerivAt x (sys.sysOp ⟨x t, hx⟩) t ∧
    sys.bdryOp ⟨x t, sys.domain_le hx⟩ = u t ∧ y t = sys.obsOp ⟨x t, hx⟩

@[simp, grind =] theorem isClassicalBCSTrajectory_iff (sys : BoundaryControlNode X U U)
    (x : ℝ → X) (u y : ℝ → U) : IsClassicalBCSTrajectory sys x u y ↔
      ∀ t > 0, ∃ hx : x t ∈ sys.sysOp.domain, HasDerivAt x (sys.sysOp ⟨x t, hx⟩) t ∧
        sys.bdryOp ⟨x t, sys.domain_le hx⟩ = u t ∧ y t = sys.obsOp ⟨x t, hx⟩ := by rfl

/-- **Impedance passivity** of a collocated boundary control node `sys`. -/
def BoundaryControlNode.IsImpedancePassive (sys : BoundaryControlNode X U U) : Prop :=
  ∀ (x : ℝ → X) (u y : ℝ → U), IsClassicalBCSTrajectory sys x u y →
    ∀ t > 0, deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖x s‖ ^ 2) t ≤ ⟪u t, y t⟫_ℝ

@[simp, grind =] theorem BoundaryControlNode.isImpedancePassive_iff
    (sys : BoundaryControlNode X U U) : sys.IsImpedancePassive ↔
      ∀ (x : ℝ → X) (u y : ℝ → U), IsClassicalBCSTrajectory sys x u y →
        ∀ t > 0, deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖x s‖ ^ 2) t ≤ ⟪u t, y t⟫_ℝ := by rfl

theorem BoundaryControlNode.isImpedancePassive_of_inner_le (sys : BoundaryControlNode X U U)
    (h : ∀ x : sys.sysOp.domain,
      ⟪(x : X), sys.sysOp x⟫_ℝ ≤
        ⟪sys.bdryOp ⟨(x : X), sys.domain_le x.property⟩, sys.obsOp x⟫_ℝ) :
    sys.IsImpedancePassive := fun x u y htraj t ht ↦ by
  obtain ⟨hx, hderiv, hbdry, hobs⟩ := htraj t ht
  rw [(hasDerivAt_half_norm_sq hderiv).deriv, ← hbdry, hobs]; exact h ⟨x t, hx⟩

/-- **Inner-product characterization of impedance passivity** under `IsGraphBoundedObs`. -/
theorem BoundaryControlNode.isImpedancePassive_iff_inner_le
    (sys : BoundaryControlNode X U U) (hobs : sys.IsGraphBoundedObs) :
    sys.IsImpedancePassive ↔ ∀ x : sys.sysOp.domain,
      ⟪(x : X), sys.sysOp x⟫_ℝ ≤
        ⟪sys.bdryOp ⟨(x : X), sys.domain_le x.property⟩, sys.obsOp x⟫_ℝ := by
  refine ⟨fun hpass x₀ ↦ ?_, sys.isImpedancePassive_of_inner_le⟩
  let S := sys.semigroup; let v₀ : X := sys.sysOp x₀
  let u₀ : U := sys.bdryOp ⟨(x₀ : X), sys.domain_le x₀.property⟩
  have hf_cont : Continuous (fun s : ℝ ↦ S.realOperator s v₀) := S.continuous_realOperator_apply v₀
  let wIoc : ℝ → X := fun s ↦ ∫ τ in Set.Ioc 0 s, S.realOperator τ v₀
  have hw_clamped : ∀ s : ℝ, wIoc s ∈ sys.clampedOp.domain := fun s ↦ by
    rw [← sys.semigroup_generator_eq, S.generator_domain]; exact S.integral_orbit_mem_domain v₀ s
  let xDom : ℝ → sys.sysOp.domain := fun s ↦ x₀ + ⟨wIoc s, sys.clampedOp_domain_le (hw_clamped s)⟩
  let xTraj : ℝ → X := fun s ↦ (xDom s : X); let yTraj : ℝ → U := fun s ↦ sys.obsOp (xDom s)
  have hsys_traj : ∀ s : ℝ, 0 < s → sys.sysOp (xDom s) = S.realOperator s v₀ := fun s _ ↦ by
    rw [LinearPMap.map_add, ← sys.clampedOp_apply ⟨wIoc s, hw_clamped s⟩]
    let w' : S.generator.domain :=
      ⟨wIoc s, S.generator_domain.symm ▸ S.integral_orbit_mem_domain v₀ s⟩
    rw [← sys.semigroup_generator_eq.le.2 (rfl : (w' : X) = wIoc s),
      S.generator_integral_orbit v₀ s]; dsimp only [v₀]; abel
  have hderiv_at : ∀ t : ℝ, 0 < t → HasDerivAt xTraj (S.realOperator t v₀) t := fun t ht ↦ by
    refine ((intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter volume _) hf_cont.continuousAt).const_add
      (x₀ : X)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with s hs
    change (x₀ : X) + ∫ τ in Set.Ioc 0 s, _ = (x₀ : X) + ∫ τ in (0 : ℝ)..s, _
    rw [intervalIntegral.integral_of_le hs.le]
  have htraj : IsClassicalBCSTrajectory sys xTraj (fun _ ↦ u₀) yTraj := fun t ht ↦
    ⟨(xDom t).property, hsys_traj t ht ▸ hderiv_at t ht, by
      rw [show (⟨xTraj t, sys.domain_le (xDom t).property⟩ : sys.bdryOp.domain) =
        ⟨(x₀ : X), sys.domain_le x₀.property⟩ +
          ⟨wIoc t, sys.domain_le (sys.clampedOp_domain_le (hw_clamped t))⟩ from rfl,
        LinearPMap.map_add, sys.bdryOp_eq_zero_of_mem_clampedOp (hw_clamped t), add_zero], rfl⟩
  have hineq : ∀ s : ℝ, 0 < s → ⟪xTraj s, S.realOperator s v₀⟫_ℝ ≤ ⟪u₀, yTraj s⟫_ℝ := fun s hs ↦ by
    have h1 := hpass xTraj (fun _ ↦ u₀) yTraj htraj s hs
    rwa [(hasDerivAt_half_norm_sq (hderiv_at s hs)).deriv] at h1
  have hx_tendsto : Tendsto xTraj (𝓝[>] 0) (𝓝 (x₀ : X)) := by
    have hcont_prim : Continuous (fun s : ℝ ↦ (x₀ : X) + ∫ τ in (0 : ℝ)..s, S.realOperator τ v₀) :=
      continuous_const.add (intervalIntegral.continuous_primitive
        (fun a b ↦ hf_cont.intervalIntegrable a b) 0)
    have htend := (hcont_prim.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [intervalIntegral.integral_same, add_zero] at htend
    refine htend.congr' ?_; filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    change (x₀ : X) + ∫ τ in (0 : ℝ)..s, _ = (x₀ : X) + ∫ τ in Set.Ioc 0 s, _
    rw [intervalIntegral.integral_of_le hs.le]
  have hv_tendsto : Tendsto (fun s : ℝ ↦ S.realOperator s v₀) (𝓝[>] 0) (𝓝 v₀) := by
    simpa [S.realOperator_zero_apply] using
      (hf_cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨C, hC⟩ := hobs
  have hy_tendsto : Tendsto yTraj (𝓝[>] 0) (𝓝 (sys.obsOp x₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hx_tendsto).add
        (tendsto_iff_norm_sub_tendsto_zero.mp hv_tendsto)).const_mul (max C 0))
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [show yTraj s - sys.obsOp x₀ = sys.obsOp (xDom s - x₀) from (map_sub sys.obsOp _ _).symm]
    refine (hC (xDom s - x₀)).trans ?_; rw [LinearPMap.map_sub, hsys_traj s hs]
    exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
  exact le_of_tendsto_of_tendsto (Filter.Tendsto.inner hx_tendsto hv_tendsto)
    (Filter.Tendsto.inner tendsto_const_nhds hy_tendsto)
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hineq))
end BCSPassivity

section StateSpacePassivity
variable {X : Type u} {U : Type v}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
/-- A classical trajectory `(x, u, y)` on `(0, ∞)` of `x'(t) = A x(t) + B u(t)`, `y(t) = C x(t)`. -/
def IsClassicalStateSpaceTrajectory (A : X →ₗ.[ℝ] X) (B : U →L[ℝ] X) (C : X →L[ℝ] U)
    (x : ℝ → X) (u y : ℝ → U) : Prop :=
  ∀ t > 0, ∃ hx : x t ∈ A.domain, HasDerivAt x (A ⟨x t, hx⟩ + B (u t)) t ∧ y t = C (x t)

@[simp, grind =] theorem isClassicalStateSpaceTrajectory_iff (A : X →ₗ.[ℝ] X) (B : U →L[ℝ] X)
    (C : X →L[ℝ] U) (x : ℝ → X) (u y : ℝ → U) : IsClassicalStateSpaceTrajectory A B C x u y ↔
      ∀ t > 0, ∃ hx : x t ∈ A.domain,
        HasDerivAt x (A ⟨x t, hx⟩ + B (u t)) t ∧ y t = C (x t) := by rfl

/-- **Impedance passivity** of a state-space triple `(A, B, C)` along classical trajectories. -/
def IsImpedancePassiveStateSpace (A : X →ₗ.[ℝ] X) (B : U →L[ℝ] X) (C : X →L[ℝ] U) : Prop :=
  ∀ (x : ℝ → X) (u y : ℝ → U), IsClassicalStateSpaceTrajectory A B C x u y →
    ∀ t > 0, deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖x s‖ ^ 2) t ≤ ⟪u t, y t⟫_ℝ

@[simp, grind =] theorem isImpedancePassiveStateSpace_iff (A : X →ₗ.[ℝ] X) (B : U →L[ℝ] X)
    (C : X →L[ℝ] U) : IsImpedancePassiveStateSpace A B C ↔
      ∀ (x : ℝ → X) (u y : ℝ → U), IsClassicalStateSpaceTrajectory A B C x u y →
        ∀ t > 0, deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖x s‖ ^ 2) t ≤ ⟪u t, y t⟫_ℝ := by rfl

/-- **Collocated dissipative-adjoint passivity**: if `A` is dissipative and `C = B*`, then
`(A, B, C)` is impedance passive. -/
theorem isImpedancePassiveStateSpace_of_dissipative_adjoint [CompleteSpace X] [CompleteSpace U]
    {A : X →ₗ.[ℝ] X} {B : U →L[ℝ] X} {C : X →L[ℝ] U}
    (hA : TauCeti.Semigroups.IsDissipative A) (hBC : ContinuousLinearMap.adjoint B = C) :
    IsImpedancePassiveStateSpace A B C := fun x u y htraj t ht ↦ by
  obtain ⟨hx, hderiv, hy⟩ := htraj t ht
  rw [(hasDerivAt_half_norm_sq hderiv).deriv, inner_add_right]
  have hA_le : ⟪x t, A ⟨x t, hx⟩⟫_ℝ ≤ 0 := real_inner_comm (A ⟨x t, hx⟩) (x t) ▸
    (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos A).mp hA ⟨x t, hx⟩
  have hB_eq : ⟪x t, B (u t)⟫_ℝ = ⟪u t, y t⟫_ℝ := by
    rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right, hBC, hy]
  linarith
end StateSpacePassivity

/-! ### 5. Rank-one boundary control constructors and witnesses on `ℓ²(ℕ; ℝ)` -/
section RankOne
variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
private def rankOneDom (T : StronglyContinuousSemigroup X) (d₀ : X) : Submodule ℝ X :=
  T.generator.domain ⊔ Submodule.span ℝ {d₀}

private lemma exists_unique_decomp_of_not_mem {T : StronglyContinuousSemigroup X} {d₀ : X}
    (hd₀ : d₀ ∉ T.generator.domain) (x : rankOneDom T d₀) :
    ∃! p : T.generator.domain × ℝ, (x : X) = (p.1 : X) + p.2 • d₀ := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp x.property
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  refine ⟨(⟨y, hy⟩, c), hyz.symm, fun ⟨y', c'⟩ heq ↦ ?_⟩
  have hdiff : (c' - c) • d₀ = y - (y' : X) := by
    rw [sub_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr ((add_comm _ _).trans (heq.symm.trans hyz.symm))
  have hc_eq : c' = c := by
    by_contra hne; refine hd₀ ?_
    have h1 := hdiff ▸
      T.generator.domain.smul_mem (c' - c)⁻¹ (T.generator.domain.sub_mem hy y'.property)
    rwa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at h1
  subst hc_eq; rw [sub_self, zero_smul] at hdiff
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp hdiff.symm).symm) rfl

private def rankOneProj {T : StronglyContinuousSemigroup X} {d₀ : X}
    (hd₀ : d₀ ∉ T.generator.domain) : rankOneDom T d₀ →ₗ[ℝ] T.generator.domain × ℝ where
  toFun x := (exists_unique_decomp_of_not_mem hd₀ x).choose
  map_add' x y := by
    set px := (exists_unique_decomp_of_not_mem hd₀ x).choose
    set py := (exists_unique_decomp_of_not_mem hd₀ y).choose
    refine ((exists_unique_decomp_of_not_mem hd₀ (x + y)).choose_spec.2 (px + py) ?_).symm
    change (x : X) + (y : X) = (px.1 : X) + (py.1 : X) + (px.2 + py.2) • d₀
    rw [(exists_unique_decomp_of_not_mem hd₀ x).choose_spec.1,
      (exists_unique_decomp_of_not_mem hd₀ y).choose_spec.1, add_smul]; abel
  map_smul' r x := by
    set px := (exists_unique_decomp_of_not_mem hd₀ x).choose
    refine ((exists_unique_decomp_of_not_mem hd₀ (r • x)).choose_spec.2 (r • px) ?_).symm
    change r • (x : X) = r • (px.1 : X) + (r * px.2) • d₀
    rw [(exists_unique_decomp_of_not_mem hd₀ x).choose_spec.1, smul_add, mul_smul]

private lemma rankOneProj_spec {T : StronglyContinuousSemigroup X} {d₀ : X}
    (hd₀ : d₀ ∉ T.generator.domain) (x : rankOneDom T d₀) :
    (x : X) = ((rankOneProj hd₀ x).1 : X) + (rankOneProj hd₀ x).2 • d₀ :=
  (exists_unique_decomp_of_not_mem hd₀ x).choose_spec.1

private lemma rankOneProj_eq_of_eq {T : StronglyContinuousSemigroup X} {d₀ : X}
    (hd₀ : d₀ ∉ T.generator.domain) (x : rankOneDom T d₀) (y : T.generator.domain) (c : ℝ)
    (h : (x : X) = (y : X) + c • d₀) : rankOneProj hd₀ x = (y, c) :=
  ((exists_unique_decomp_of_not_mem hd₀ x).choose_spec.2 (y, c) h).symm

private def rankOneNode [CompleteSpace X] (T : StronglyContinuousSemigroup X) {d₀ : X}
    (hd₀ : d₀ ∉ T.generator.domain) (α β : ℝ) : BoundaryControlNode X ℝ ℝ :=
  let fst := (LinearMap.fst ℝ T.generator.domain ℝ).comp (rankOneProj hd₀)
  let snd := (LinearMap.snd ℝ T.generator.domain ℝ).comp (rankOneProj hd₀)
  have hsp : ∀ u : ℝ, u • d₀ ∈ rankOneDom T d₀ :=
    fun u ↦ Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨u, rfl⟩)
  { sysOp := ⟨rankOneDom T d₀,
      T.generator.toFun.comp fst + (LinearMap.toSpanSingleton ℝ X (α • d₀)).comp snd⟩
    bdryOp := ⟨rankOneDom T d₀, snd⟩, domain_le := le_rfl
    obsOp := β • (innerSL ℝ d₀).toLinearMap.comp (T.generator.toFun.comp fst), semigroup := T
    generator_eq := LinearPMap.ext (by
      ext x; rw [clampedOperator_domain, mem_clampedDomain_iff]
      refine ⟨fun hx ↦ ⟨Submodule.mem_sup_left hx, congrArg Prod.snd
        (rankOneProj_eq_of_eq hd₀ ⟨x, Submodule.mem_sup_left hx⟩ ⟨x, hx⟩ (0 : ℝ) (by simp))⟩, ?_⟩
      rintro ⟨hx_dom, hcoord⟩
      have heq : x = ((rankOneProj hd₀ ⟨x, hx_dom⟩).1 : X) +
          (rankOneProj hd₀ ⟨x, hx_dom⟩).2 • d₀ := rankOneProj_spec hd₀ ⟨x, hx_dom⟩
      change (rankOneProj hd₀ ⟨x, hx_dom⟩).2 = 0 at hcoord
      rw [hcoord, zero_smul, add_zero] at heq
      exact heq ▸ (rankOneProj hd₀ ⟨x, hx_dom⟩).1.property)
      fun x hx₁ hx₂ ↦ by
        rw [clampedOperator_apply]; let xDom : rankOneDom T d₀ := ⟨x, hx₂.1⟩
        have hp := rankOneProj_eq_of_eq hd₀ xDom ⟨x, hx₁⟩ (0 : ℝ) (by simp [xDom])
        change T.generator ⟨x, hx₁⟩ =
          T.generator (rankOneProj hd₀ xDom).1 + (rankOneProj hd₀ xDom).2 • (α • d₀)
        rw [hp]; simp
    rightInverse := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d₀
    rightInverse_mem_domain := hsp
    sysRightInverse := α • ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d₀
    sysRightInverse_apply := fun u ↦ by
      have hp := rankOneProj_eq_of_eq hd₀ ⟨u • d₀, hsp u⟩ (0 : T.generator.domain) u (by simp)
      change α • (u • d₀) = T.generator (rankOneProj hd₀ ⟨u • d₀, hsp u⟩).1 +
        (rankOneProj hd₀ ⟨u • d₀, hsp u⟩).2 • (α • d₀)
      rw [hp]; dsimp only; rw [LinearPMap.map_zero, zero_add]; exact smul_comm α u d₀
    bdryOp_rightInverse := fun u ↦ congrArg Prod.snd
      (rankOneProj_eq_of_eq hd₀ ⟨u • d₀, hsp u⟩ (0 : T.generator.domain) u (by simp)) }

private lemma exists_passive_and_nonpassive_of_not_mem_domain [CompleteSpace X]
    (S : ContractionSemigroup X) {d₀ : X}
    (hd₀ : d₀ ∉ S.toStronglyContinuousSemigroup.generator.domain) :
    ∃ (sysPass sysAct : BoundaryControlNode X ℝ ℝ),
      sysPass.IsGraphBoundedObs ∧ sysPass.extrapolationControlOp 1 ≠ 0 ∧
        sysPass.IsImpedancePassive ∧ sysAct.IsGraphBoundedObs ∧ ¬ sysAct.IsImpedancePassive := by
  let T := S.toStronglyContinuousSemigroup
  have hd₀_ne : d₀ ≠ 0 := fun h0 ↦ hd₀ (h0 ▸ T.generator.domain.zero_mem)
  let sysPass := rankOneNode T hd₀ 0 1; let sysAct := rankOneNode T hd₀ 1 0
  have hsysP : ∀ x, sysPass.sysOp x = T.generator (rankOneProj hd₀ x).1 := fun x ↦ by
    change T.generator (rankOneProj hd₀ x).1 + (rankOneProj hd₀ x).2 • ((0 : ℝ) • d₀) = _; simp
  have hobsP : ∀ x, sysPass.obsOp x = ⟪d₀, T.generator (rankOneProj hd₀ x).1⟫_ℝ := fun x ↦
    one_mul _
  have hobsA : ∀ x, sysAct.obsOp x = 0 := fun x ↦ zero_mul _
  have hAct_obs : sysAct.IsGraphBoundedObs := ⟨0, fun x ↦ by rw [hobsA x, norm_zero, zero_mul]⟩
  refine ⟨sysPass, sysAct, ⟨‖d₀‖, fun x ↦ ?_⟩, fun hB0 ↦ ?_,
    sysPass.isImpedancePassive_of_inner_le fun x ↦ ?_, hAct_obs, fun hpass ↦ ?_⟩
  · rw [hobsP x, ← hsysP x]
    exact (norm_inner_le_norm d₀ (sysPass.sysOp x)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg (x : X))) (norm_nonneg d₀))
  · have h1 : sysPass.extrapolationControlOp 1 = -extrapolationGeneratorCLM T d₀ := by
      rw [BoundaryControlNode.extrapolationControlOp_apply, sysPass.extrapolatedGenCLM_def]
      change ExtrapolationSpace.embed T ((0 : ℝ) • ((1 : ℝ) • d₀)) -
        extrapolationGeneratorCLM T ((1 : ℝ) • d₀) = _; simp
    have hgen0 : extrapolationGeneratorCLM T d₀ = 0 := neg_eq_zero.mp (h1.symm.trans hB0)
    have hd_eq := resolventEquiv_smul_embed_sub_extrapolationGeneratorCLM T d₀
    rw [hgen0, sub_zero, map_smul, ExtrapolationSpace.resolventEquiv_embed] at hd_eq
    exact hd₀ (hd_eq ▸ T.generator.domain.smul_mem _
      (LinearPMap.resolvent_mem_domain T.extrapolationShift_mem_resolventSet d₀))
  · set p := rankOneProj hd₀ x
    rw [show sysPass.bdryOp ⟨(x : X), sysPass.domain_le x.property⟩ = p.2 from rfl, hsysP x,
      hobsP x, rankOneProj_spec hd₀ x, inner_add_left, real_inner_smul_left,
      show ⟪p.2, ⟪d₀, T.generator p.1⟫_ℝ⟫_ℝ = p.2 * ⟪d₀, T.generator p.1⟫_ℝ from mul_comm _ _]
    exact add_le_of_nonpos_left (real_inner_comm (T.generator p.1) (p.1 : X) ▸
      S.real_inner_generator_nonpos p.1)
  · let x1 : sysAct.sysOp.domain := ⟨sysAct.rightInverse 1, sysAct.rightInverse_mem_domain 1⟩
    have hinner := (sysAct.isImpedancePassive_iff_inner_le hAct_obs).mp hpass x1
    have hsys1 : sysAct.sysOp x1 = d₀ := by
      rw [← sysAct.sysRightInverse_apply 1]; exact (one_smul ℝ ((1 : ℝ) • d₀)).trans (one_smul ℝ d₀)
    rw [hobsA x1, inner_zero_right, hsys1, show (x1 : X) = d₀ from one_smul ℝ d₀,
      real_inner_self_eq_norm_sq] at hinner
    exact (pow_pos (norm_pos_iff.mpr hd₀_ne) 2).not_ge hinner
end RankOne

/-- Existence of infinite-dimensional boundary control nodes on `ℓ²(ℕ; ℝ)` with scalar boundary
input/output `ℝ`, graph-bounded observation, and nonzero extrapolation control operator `B 1 ≠ 0`,
exhibiting both a genuine impedance-passive node and a non-passive node. -/
theorem exists_passive_and_nonpassive_boundaryControlNode_l2 :
    ∃ (sysPass sysAct : BoundaryControlNode (lp (fun _ : ℕ ↦ ℝ) 2) ℝ ℝ),
      sysPass.IsGraphBoundedObs ∧ sysPass.extrapolationControlOp 1 ≠ 0 ∧
        sysPass.IsImpedancePassive ∧ sysAct.IsGraphBoundedObs ∧ ¬ sysAct.IsImpedancePassive := by
  let S : ContractionSemigroup (lp (fun _ : ℕ ↦ ℝ) 2) :=
    ContractionSemigroup.ofLpMultiplication (by norm_num) (fun n : ℕ ↦ (n : ℝ≥0) + 1)
  have hd₀_lp : Memℓp (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) 2 :=
    (memℓp_gen_iff (by norm_num)).mpr (((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun _ ↦ by norm_num)
  let d₀ : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹, hd₀_lp⟩
  refine exists_passive_and_nonpassive_of_not_mem_domain S (d₀ := d₀) ?_
  rw [S.toStronglyContinuousSemigroup.generator_domain,
    ContractionSemigroup.ofLpMultiplication_mem_domain_iff, memℓp_gen_iff (by norm_num)]
  have heq : (fun i : ℕ ↦ ‖((↑((i : ℝ≥0) + 1) : ℝ) * d₀ i)‖ ^ (2 : ℝ)) = fun _ : ℕ ↦ (1 : ℝ) := by
    funext i; have hmul : (↑((i : ℝ≥0) + 1) : ℝ) * ((i : ℝ) + 1)⁻¹ = 1 := by
      push_cast; exact mul_inv_cancel₀ (by positivity)
    change ‖(↑((i : ℝ≥0) + 1) : ℝ) * ((i : ℝ) + 1)⁻¹‖ ^ (2 : ℝ) = 1
    rw [hmul, norm_one, Real.one_rpow]
  exact heq ▸ mt Summable.tendsto_atTop_zero (by simp)

end OperatorSemigroup
end
