module

public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Analysis.Normed.Module.Dual.Functoriality
public import TauCeti.Analysis.Semigroups.Multiplication.Lp.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp

/-!
# Dual Semigroups, the Sun-Dual Banach Space, and Phillips' Reflexive Adjoint Theory

For a strongly continuous semigroup `S` on a real normed space `X`, the dual transposes
`S.adjointOp t` satisfy `S.adjointOp 0 = id`,
`S.adjointOp (s + t) = S.adjointOp s ∘L S.adjointOp t`, and `‖S.adjointOp t‖ = ‖S t‖`, yet
`t ↦ S.adjointOp t φ` need only be weak-$^*$ continuous.
Following R. S. Phillips, this module defines the **sun-dual submodule** `S.sunDualSubmodule` of
functionals with norm-continuous adjoint orbits at `0`, constructs the **sun-dual semigroup**
`S.sunDual`, proves `S.dualDomain.topologicalClosure = S.sunDualSubmodule` on Banach spaces, and
establishes `S.sunDualSubmodule = ⊤` and `(S.dualSemigroup hrefl).generator = S.dualGenerator` on
reflexive Banach spaces.

## Main declarations

* `StronglyContinuousSemigroup.adjointOp`, `StronglyContinuousSemigroup.adjointRealOp`,
  `StronglyContinuousSemigroup.dualDomain`, `StronglyContinuousSemigroup.dualGenerator`,
  `StronglyContinuousSemigroup.sunDualSubmodule`: continuous dual transposes, dual generator
  `A*`, and Phillips' sun-dual submodule `X^⊙(S)`.
* `StronglyContinuousSemigroup.sunDual`, `ContractionSemigroup.sunDual`: restricted sun-dual
  semigroups on `X^⊙(S)`.
* `StronglyContinuousSemigroup.isResolventAt_dualGenerator_precomp_resolvent`,
  `StronglyContinuousSemigroup.norm_adjointRealOp_sub_self_le`,
  `StronglyContinuousSemigroup.tendsto_smul_precomp_resolvent_atTop`,
  `StronglyContinuousSemigroup.topologicalClosure_dualDomain_eq_sunDualSubmodule`:
  adjoint resolvent duality, Lipschitz dual-orbit bound, and `closure D(A*) = X^⊙(S)`.
* `StronglyContinuousSemigroup.dense_dualDomain_of_reflexive`,
  `StronglyContinuousSemigroup.sunDualSubmodule_eq_top_of_reflexive`,
  `StronglyContinuousSemigroup.dualSemigroup`, `ContractionSemigroup.dualSemigroup`,
  `StronglyContinuousSemigroup.dualSemigroup_generator_eq_dualGenerator`,
  `exists_mem_sunDualSubmodule_notMem_dualDomain_lp_two`: reflexive duality and `ℓ²(ℕ)` witness.
-/

public section
noncomputable section

open scoped Topology NNReal ENNReal RealInnerProductSpace
open Filter MeasureTheory

namespace TauCeti.Semigroups

/-! ### 1. Adjoint operator family, dual generator, and sun-dual submodule -/

section Defs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace StronglyContinuousSemigroup

/-- Continuous dual transpose `S(t)*` at nonnegative time `t : ℝ≥0`, acting by precomposition. -/
def adjointOp (S : StronglyContinuousSemigroup X) (t : ℝ≥0) : StrongDual ℝ X →L[ℝ] StrongDual ℝ X :=
  ContinuousLinearMap.precomp ℝ (S t)

/-- Definitional characterization of `S.adjointOp t` as continuous dual precomposition by
`S t`. -/
theorem adjointOp_def (S : StronglyContinuousSemigroup X) (t : ℝ≥0) :
    S.adjointOp t = ContinuousLinearMap.precomp ℝ (S t) := by rw [adjointOp]

/-- Action of `S.adjointOp t` on a functional `φ : StrongDual ℝ X` by composition with `S t`. -/
theorem adjointOp_apply (S : StronglyContinuousSemigroup X) (t : ℝ≥0) (φ : StrongDual ℝ X) :
    S.adjointOp t φ = φ.comp (S t) := by rw [adjointOp_def]; rfl

/-- Pointwise evaluation `(S.adjointOp t φ) x = φ (S t x)` of the dual transpose. -/
@[simp, grind =]
theorem adjointOp_apply_apply (S : StronglyContinuousSemigroup X) (t : ℝ≥0) (φ : StrongDual ℝ X)
    (x : X) : S.adjointOp t φ x = φ (S t x) := by rw [adjointOp_apply]; rfl

/-- Real-time continuous dual transpose `S_ℝ(t)*` at `t : ℝ`. -/
def adjointRealOp (S : StronglyContinuousSemigroup X) (t : ℝ) :
    StrongDual ℝ X →L[ℝ] StrongDual ℝ X := ContinuousLinearMap.precomp ℝ (S.realOperator t)

/-- Definitional characterization of `S.adjointRealOp t` as continuous dual precomposition by
`S.realOperator t`. -/
theorem adjointRealOp_def (S : StronglyContinuousSemigroup X) (t : ℝ) :
    S.adjointRealOp t = ContinuousLinearMap.precomp ℝ (S.realOperator t) := by rw [adjointRealOp]

/-- Action of `S.adjointRealOp t` on a functional `φ : StrongDual ℝ X` by composition with
`S.realOperator t`. -/
theorem adjointRealOp_apply (S : StronglyContinuousSemigroup X) (t : ℝ) (φ : StrongDual ℝ X) :
    S.adjointRealOp t φ = φ.comp (S.realOperator t) := by rw [adjointRealOp_def]; rfl

/-- Pointwise evaluation `(S.adjointRealOp t φ) x = φ (S.realOperator t x)` of the real-time
dual transpose. -/
@[simp, grind =]
theorem adjointRealOp_apply_apply (S : StronglyContinuousSemigroup X) (t : ℝ) (φ : StrongDual ℝ X)
    (x : X) : S.adjointRealOp t φ x = φ (S.realOperator t x) := by rw [adjointRealOp_apply]; rfl

/-- At a nonnegative time `t : ℝ≥0`, `S.adjointRealOp t` agrees with `S.adjointOp t`. -/
@[simp]
theorem adjointRealOp_coe (S : StronglyContinuousSemigroup X) (t : ℝ≥0) :
    S.adjointRealOp t = S.adjointOp t := by
  rw [adjointRealOp_def, S.realOperator_coe, adjointOp_def]

/-- Expresses `S.adjointRealOp t` at any real time `t : ℝ` via `S.adjointOp t.toNNReal`. -/
theorem adjointRealOp_eq_adjointOp_toNNReal (S : StronglyContinuousSemigroup X) (t : ℝ) :
    S.adjointRealOp t = S.adjointOp t.toNNReal := by
  rw [adjointRealOp_def, S.realOperator_def, adjointOp_def]

/-- Domain submodule `D(A*) ≤ StrongDual ℝ X` of the dual generator, consisting of functionals `φ`
such that `x ↦ φ (A x)` extends from `S.domain` to a continuous linear functional on `X`. -/
def dualDomain (S : StronglyContinuousSemigroup X) : Submodule ℝ (StrongDual ℝ X) where
  carrier := {φ : StrongDual ℝ X | ∃ ψ : StrongDual ℝ X,
    ∀ x : S.domain, φ (S.generator ⟨x, S.generator_domain.symm ▸ x.property⟩) = ψ x}
  zero_mem' := ⟨0, fun _ ↦ by simp⟩
  add_mem' := by rintro φ₁ φ₂ ⟨ψ₁, h₁⟩ ⟨ψ₂, h₂⟩; exact ⟨ψ₁ + ψ₂, fun x ↦ by simp [h₁ x, h₂ x]⟩
  smul_mem' := by rintro c φ ⟨ψ, hψ⟩; exact ⟨c • ψ, fun x ↦ by simp [hψ x]⟩

/-- Carrier set of `S.dualDomain` as functionals `φ` for which `x ↦ φ (A x)` extends continuously
from `S.domain` to `X`. -/
theorem dualDomain_def (S : StronglyContinuousSemigroup X) :
    (S.dualDomain : Set (StrongDual ℝ X)) = {φ | ∃ ψ : StrongDual ℝ X,
      ∀ x : S.domain, φ (S.generator ⟨x, S.generator_domain.symm ▸ x.property⟩) = ψ x} := by
  rw [dualDomain]; rfl

/-- Membership characterization of `S.dualDomain`: `φ ∈ S.dualDomain` iff `x ↦ φ (A x)` agrees on
`S.domain` with some `ψ : StrongDual ℝ X`. -/
@[grind =]
theorem mem_dualDomain_iff (S : StronglyContinuousSemigroup X) (φ : StrongDual ℝ X) :
    φ ∈ S.dualDomain ↔ ∃ ψ : StrongDual ℝ X,
      ∀ x : S.domain, φ (S.generator ⟨x, S.generator_domain.symm ▸ x.property⟩) = ψ x := Iff.rfl

/-- Phillips' **sun-dual submodule** `X^⊙(S) ≤ StrongDual ℝ X`, consisting of all functionals `φ`
whose adjoint orbit `t ↦ S.adjointOp t φ` is norm-continuous at `0 : ℝ≥0`. -/
def sunDualSubmodule (S : StronglyContinuousSemigroup X) : Submodule ℝ (StrongDual ℝ X) where
  carrier := {φ : StrongDual ℝ X | ContinuousAt (fun t : ℝ≥0 ↦ S.adjointOp t φ) 0}
  zero_mem' := Set.mem_ofPred.mpr <|
    (show (fun t : ℝ≥0 ↦ S.adjointOp t 0) = fun _ ↦ 0 by ext; simp) ▸ continuousAt_const
  add_mem' := fun {φ₁ φ₂} h₁ h₂ ↦ by
    have h₁' : ContinuousAt (fun t : ℝ≥0 ↦ S.adjointOp t φ₁) 0 := h₁
    have h₂' : ContinuousAt (fun t : ℝ≥0 ↦ S.adjointOp t φ₂) 0 := h₂
    have heq : (fun t : ℝ≥0 ↦ S.adjointOp t (φ₁ + φ₂)) =
        fun t ↦ S.adjointOp t φ₁ + S.adjointOp t φ₂ := by ext; simp
    exact Set.mem_ofPred.mpr (heq ▸ h₁'.add h₂')
  smul_mem' := fun c {φ} hφ ↦ by
    have hφ' : ContinuousAt (fun t : ℝ≥0 ↦ S.adjointOp t φ) 0 := hφ
    have heq : (fun t : ℝ≥0 ↦ S.adjointOp t (c • φ)) = fun t ↦ c • S.adjointOp t φ := by ext; simp
    exact Set.mem_ofPred.mpr (heq ▸ hφ'.const_smul c)

/-- Carrier set of `S.sunDualSubmodule` as functionals whose adjoint orbit is continuous at
`0 : ℝ≥0`. -/
theorem sunDualSubmodule_def (S : StronglyContinuousSemigroup X) :
    (S.sunDualSubmodule : Set (StrongDual ℝ X)) =
      {φ | ContinuousAt (fun t : ℝ≥0 ↦ S.adjointOp t φ) 0} := by rw [sunDualSubmodule]; rfl

/-- Membership characterization of `S.sunDualSubmodule`: `φ ∈ S.sunDualSubmodule` iff
`t ↦ S.adjointOp t φ` is norm-continuous at `0 : ℝ≥0`. -/
@[simp, grind =]
theorem mem_sunDualSubmodule_iff (S : StronglyContinuousSemigroup X) (φ : StrongDual ℝ X) :
    φ ∈ S.sunDualSubmodule ↔ ContinuousAt (fun t : ℝ≥0 ↦ S.adjointOp t φ) 0 := Iff.rfl

section DualGenerator

variable [CompleteSpace X]

private theorem strongDual_ext_of_eqOn_domain (S : StronglyContinuousSemigroup X)
    {ψ₁ ψ₂ : StrongDual ℝ X} (h : ∀ x : S.domain, ψ₁ x = ψ₂ x) : ψ₁ = ψ₂ :=
  ContinuousLinearMap.ext_on (R₁ := ℝ) (s := (S.domain : Set X))
    (by rw [Submodule.span_eq]; exact S.dense_domain) fun x hx ↦ h ⟨x, hx⟩

/-- The unbounded **dual generator** `A* : StrongDual ℝ X →ₗ.[ℝ] StrongDual ℝ X` on a Banach
space `X`, with domain `S.dualDomain` and action `(A* φ) x = φ (A x)` for `x ∈ S.domain`. -/
def dualGenerator (S : StronglyContinuousSemigroup X) :
    StrongDual ℝ X →ₗ.[ℝ] StrongDual ℝ X where
  domain := S.dualDomain
  toFun :=
    { toFun := fun φ ↦ ((S.mem_dualDomain_iff φ.val).mp φ.property).choose
      map_add' := fun φ₁ φ₂ ↦ S.strongDual_ext_of_eqOn_domain fun x ↦ by
        rw [add_apply, ← ((S.mem_dualDomain_iff (φ₁ + φ₂).val).mp (φ₁ + φ₂).property).choose_spec x,
          ← ((S.mem_dualDomain_iff φ₁.val).mp φ₁.property).choose_spec x,
          ← ((S.mem_dualDomain_iff φ₂.val).mp φ₂.property).choose_spec x, Submodule.coe_add,
            add_apply]
      map_smul' := fun c φ ↦ S.strongDual_ext_of_eqOn_domain fun x ↦ by
        rw [RingHom.id_apply, smul_apply,
          ← ((S.mem_dualDomain_iff (c • φ).val).mp (c • φ).property).choose_spec x,
          ← ((S.mem_dualDomain_iff φ.val).mp φ.property).choose_spec x, Submodule.coe_smul,
            smul_apply] }

/-- The domain of the dual generator `S.dualGenerator` is `S.dualDomain`. -/
@[simp]
theorem dualGenerator_domain (S : StronglyContinuousSemigroup X) :
    S.dualGenerator.domain = S.dualDomain := by rw [dualGenerator]

/-- Defining pairing identity `(A* φ) x = φ (A x)` for `φ : S.dualGenerator.domain` and
`x : S.domain`. -/
@[simp, grind =]
theorem dualGenerator_apply_apply (S : StronglyContinuousSemigroup X)
    (φ : S.dualGenerator.domain) (x : S.domain) :
    S.dualGenerator φ (x : X) =
      (φ : StrongDual ℝ X) (S.generator ⟨x, S.generator_domain.symm ▸ x.property⟩) :=
  (((S.mem_dualDomain_iff φ.val).mp (S.dualGenerator_domain ▸ φ.property)).choose_spec x).symm

/-- Uniqueness eliminator: if `φ (A x) = ψ x` on `S.domain`, then `S.dualGenerator φ = ψ`. -/
theorem dualGenerator_eq_of_forall_domain (S : StronglyContinuousSemigroup X)
    {φ : StrongDual ℝ X} (hφ : φ ∈ S.dualDomain) {ψ : StrongDual ℝ X}
    (h : ∀ x : S.domain, φ (S.generator ⟨x, S.generator_domain.symm ▸ x.property⟩) = ψ x) :
    S.dualGenerator ⟨φ, S.dualGenerator_domain.symm ▸ hφ⟩ = ψ :=
  S.strongDual_ext_of_eqOn_domain fun x ↦ (S.dualGenerator_apply_apply _ x).trans (h x)

/-- The dual generator `S.dualGenerator` on a real Banach space is a closed unbounded operator. -/
theorem isClosed_dualGenerator (S : StronglyContinuousSemigroup X) : S.dualGenerator.IsClosed := by
  rw [LinearPMap.IsClosed]
  have hgraph : (S.dualGenerator.graph : Set (StrongDual ℝ X × StrongDual ℝ X)) =
      ⋂ x : S.domain, {p | p.1 (S.generator ⟨x, S.generator_domain.symm ▸ x.property⟩) =
        p.2 x} := by
    ext p; rw [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_iInter]
    refine ⟨fun ⟨φ, hφ, hAφ⟩ x ↦ by simp [← hφ, ← hAφ], fun h ↦ ?_⟩
    have hp₁ : p.1 ∈ S.dualDomain := (S.mem_dualDomain_iff p.1).mpr ⟨p.2, h⟩
    exact ⟨⟨p.1, S.dualGenerator_domain.symm ▸ hp₁⟩, rfl, S.dualGenerator_eq_of_forall_domain hp₁ h⟩
  rw [hgraph]
  exact isClosed_iInter fun x ↦ isClosed_eq
    ((NormedSpace.inclusionInDoubleDual ℝ X
      (S.generator ⟨x, S.generator_domain.symm ▸ x.property⟩)).continuous.comp continuous_fst)
    ((NormedSpace.inclusionInDoubleDual ℝ X (x : X)).continuous.comp continuous_snd)

end DualGenerator
end StronglyContinuousSemigroup
end Defs

/-! ### 2. Algebraic laws, norm isometry, closed invariance, and the sun-dual semigroup -/

section SunDualSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace StronglyContinuousSemigroup

/-- At time `0`, the adjoint operator is the identity on `StrongDual ℝ X`. -/
@[simp]
theorem adjointOp_zero (S : StronglyContinuousSemigroup X) :
    S.adjointOp 0 = ContinuousLinearMap.id ℝ (StrongDual ℝ X) := by
  rw [adjointOp_def, S.map_zero, ContinuousLinearMap.precomp_id]

/-- Pointwise form of `adjointOp_zero`: `S.adjointOp 0 φ = φ`. -/
theorem adjointOp_zero_apply (S : StronglyContinuousSemigroup X) (φ : StrongDual ℝ X) :
    S.adjointOp 0 φ = φ := by rw [S.adjointOp_zero, ContinuousLinearMap.id_apply]

/-- Semigroup law for the adjoint operator family: `S(s + t)* = S(s)* ∘L S(t)*`. -/
@[simp]
theorem adjointOp_add (S : StronglyContinuousSemigroup X) (s t : ℝ≥0) :
    S.adjointOp (s + t) = (S.adjointOp s).comp (S.adjointOp t) := by
  rw [add_comm s t, adjointOp_def, S.map_add, ContinuousLinearMap.precomp_comp,
    ← adjointOp_def, ← adjointOp_def]

/-- Pointwise semigroup law for the adjoint family:
`S.adjointOp (s + t) φ = S.adjointOp s (S.adjointOp t φ)`. -/
theorem adjointOp_add_apply (S : StronglyContinuousSemigroup X) (s t : ℝ≥0) (φ : StrongDual ℝ X) :
    S.adjointOp (s + t) φ = S.adjointOp s (S.adjointOp t φ) := by rw [S.adjointOp_add]; rfl

/-- Adjoint semigroup operators at any two nonnegative times commute. -/
theorem adjointOp_comm (S : StronglyContinuousSemigroup X) (s t : ℝ≥0) :
    (S.adjointOp s).comp (S.adjointOp t) = (S.adjointOp t).comp (S.adjointOp s) := by
  rw [← S.adjointOp_add, add_comm, S.adjointOp_add]

/-- Pointwise commutativity of the adjoint semigroup operators at nonnegative times `s` and `t`. -/
theorem adjointOp_comm_apply (S : StronglyContinuousSemigroup X) (s t : ℝ≥0) (φ : StrongDual ℝ X) :
    S.adjointOp s (S.adjointOp t φ) = S.adjointOp t (S.adjointOp s φ) := by
  rw [← S.adjointOp_add_apply, add_comm, S.adjointOp_add_apply]

/-- Hahn–Banach operator-norm isometry for the adjoint family: `‖S(t)*‖ = ‖S(t)‖`. -/
@[simp]
theorem norm_adjointOp (S : StronglyContinuousSemigroup X) (t : ℝ≥0) :
    ‖S.adjointOp t‖ = ‖S t‖ := by rw [adjointOp_def, ContinuousLinearMap.norm_precomp]

/-- At real time `0`, `S.adjointRealOp 0` is the identity on `StrongDual ℝ X`. -/
@[simp]
theorem adjointRealOp_zero (S : StronglyContinuousSemigroup X) :
    S.adjointRealOp 0 = ContinuousLinearMap.id ℝ (StrongDual ℝ X) := by
  rw [adjointRealOp_def, S.realOperator_zero, ContinuousLinearMap.precomp_id]

/-- Pointwise form of `adjointRealOp_zero`: `S.adjointRealOp 0 φ = φ`. -/
theorem adjointRealOp_zero_apply (S : StronglyContinuousSemigroup X) (φ : StrongDual ℝ X) :
    S.adjointRealOp 0 φ = φ := by rw [S.adjointRealOp_zero]; rfl

/-- Hahn–Banach operator-norm isometry for the real-time adjoint family:
`‖S.adjointRealOp t‖ = ‖S.realOperator t‖`. -/
@[simp]
theorem norm_adjointRealOp (S : StronglyContinuousSemigroup X) (t : ℝ) :
    ‖S.adjointRealOp t‖ = ‖S.realOperator t‖ := by
  rw [adjointRealOp_def, ContinuousLinearMap.norm_precomp]

/-- Norm-limit characterization of `S.sunDualSubmodule`: `‖S.adjointOp t φ - φ‖ → 0` as `t → 0`. -/
theorem mem_sunDualSubmodule_iff_tendsto_norm (S : StronglyContinuousSemigroup X)
    (φ : StrongDual ℝ X) :
    φ ∈ S.sunDualSubmodule ↔ Tendsto (fun t : ℝ≥0 ↦ ‖S.adjointOp t φ - φ‖) (𝓝 0) (𝓝 0) := by
  rw [mem_sunDualSubmodule_iff, ContinuousAt, S.adjointOp_zero_apply,
    tendsto_iff_norm_sub_tendsto_zero]

/-- Real-time characterization of `S.sunDualSubmodule` via continuity at `0 : ℝ`. -/
theorem mem_sunDualSubmodule_iff_realOperator_continuousAt_zero
    (S : StronglyContinuousSemigroup X) (φ : StrongDual ℝ X) :
    φ ∈ S.sunDualSubmodule ↔ ContinuousAt (fun t : ℝ ↦ S.adjointRealOp t φ) 0 := by
  rw [mem_sunDualSubmodule_iff]
  refine ⟨fun hφ ↦ ?_, fun hφ ↦ ?_⟩
  · simp only [adjointRealOp_eq_adjointOp_toNNReal]
    exact hφ.comp_of_eq continuous_real_toNNReal.continuousAt Real.toNNReal_zero
  · have hcoe : (fun t : ℝ≥0 ↦ S.adjointOp t φ) = fun t : ℝ≥0 ↦ S.adjointRealOp (t : ℝ) φ := by
      ext; simp
    exact hcoe ▸ hφ.comp_of_eq NNReal.continuous_coe.continuousAt NNReal.coe_zero

/-- Weak-$^*$ continuity at `0` of every adjoint orbit `t ↦ (S.adjointOp t φ) x`. -/
theorem continuousAt_adjointOp_apply_apply_zero (S : StronglyContinuousSemigroup X)
    (φ : StrongDual ℝ X) (x : X) : ContinuousAt (fun t : ℝ≥0 ↦ S.adjointOp t φ x) 0 := by
  simp only [adjointOp_apply_apply]; exact φ.continuous.continuousAt.comp (S.continuousAt_zero x)

/-- Weak-$^*$ continuity on `ℝ` of every real-time adjoint orbit on a Banach space `X`. -/
theorem continuous_adjointRealOp_apply_apply (S : StronglyContinuousSemigroup X) [CompleteSpace X]
    (φ : StrongDual ℝ X) (x : X) : Continuous (fun t : ℝ ↦ S.adjointRealOp t φ x) := by
  simp only [adjointRealOp_apply_apply]
  exact φ.continuous.comp (S.continuous_realOperator_apply x)

/-- Invariance of `S.sunDualSubmodule` under `S.adjointOp s` for every `s : ℝ≥0`. -/
theorem adjointOp_mem_sunDualSubmodule (S : StronglyContinuousSemigroup X) (s : ℝ≥0)
    {φ : StrongDual ℝ X} (hφ : φ ∈ S.sunDualSubmodule) :
    S.adjointOp s φ ∈ S.sunDualSubmodule := by
  rw [mem_sunDualSubmodule_iff] at hφ ⊢
  have hcomm : (fun t : ℝ≥0 ↦ S.adjointOp t (S.adjointOp s φ)) =
      fun t : ℝ≥0 ↦ S.adjointOp s (S.adjointOp t φ) := by ext; rw [S.adjointOp_comm_apply]
  exact hcomm ▸ (S.adjointOp s).continuous.continuousAt.comp hφ

/-- Whenever `S` is locally bounded in operator norm near `0`, `S.sunDualSubmodule` is norm-closed
in `StrongDual ℝ X`. -/
theorem isClosed_sunDualSubmodule_of_locallyBounded (S : StronglyContinuousSemigroup X)
    (hbdd : ∃ δ : ℝ≥0, 0 < δ ∧ ∃ C : ℝ, ∀ t : ℝ≥0, t < δ → ‖S t‖ ≤ C) :
    IsClosed (S.sunDualSubmodule : Set (StrongDual ℝ X)) := by
  rw [← closure_subset_iff_isClosed]; intro φ hφ
  rw [SetLike.mem_coe, mem_sunDualSubmodule_iff, Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, C, hC⟩ := hbdd
  have hC_nn : 0 ≤ C := (norm_nonneg (S 0)).trans (hC 0 hδ)
  have hK_pos : 0 < C + 2 := by linarith
  obtain ⟨ψ, hψ_mem, hφψ⟩ :=
    Metric.mem_closure_iff.mp hφ (ε / (2 * (C + 2))) (div_pos hε (mul_pos zero_lt_two hK_pos))
  rw [dist_eq_norm] at hφψ
  obtain ⟨η, hη_pos, hψ_cont⟩ :=
    Metric.continuousAt_iff.mp ((S.mem_sunDualSubmodule_iff ψ).mp hψ_mem) (ε / 2) (half_pos hε)
  refine ⟨min (δ : ℝ) η, lt_min (NNReal.coe_pos.mpr hδ) hη_pos, fun {t} ht ↦ ?_⟩
  have ht_δ : t < δ := NNReal.coe_lt_coe.mp <| by
    simpa [NNReal.dist_eq, abs_of_nonneg t.coe_nonneg] using ht.trans_le (min_le_left _ _)
  have ht_ψ : ‖S.adjointOp t ψ - ψ‖ < ε / 2 := by
    simpa [S.adjointOp_zero_apply, dist_eq_norm] using hψ_cont (ht.trans_le (min_le_right _ _))
  have hnorm_t : ‖S.adjointOp t‖ ≤ C := S.norm_adjointOp t ▸ hC t ht_δ
  have hsplit : S.adjointOp t φ - φ =
      S.adjointOp t (φ - ψ) + (S.adjointOp t ψ - ψ) + (ψ - φ) := by rw [map_sub]; abel
  rw [S.adjointOp_zero_apply, dist_eq_norm, hsplit]
  have hS_sub : ‖S.adjointOp t (φ - ψ)‖ ≤ C * ‖φ - ψ‖ :=
    ((S.adjointOp t).le_opNorm (φ - ψ)).trans (mul_le_mul_of_nonneg_right hnorm_t (norm_nonneg _))
  calc ‖S.adjointOp t (φ - ψ) + (S.adjointOp t ψ - ψ) + (ψ - φ)‖
      ≤ ‖S.adjointOp t (φ - ψ)‖ + ‖S.adjointOp t ψ - ψ‖ + ‖φ - ψ‖ := by
        exact (norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) (norm_sub_rev ψ φ).le)
    _ ≤ (C + 2) * ‖φ - ψ‖ + ‖S.adjointOp t ψ - ψ‖ := by linarith [norm_nonneg (φ - ψ)]
    _ < (C + 2) * (ε / (2 * (C + 2))) + ε / 2 :=
        add_lt_add (mul_lt_mul_of_pos_left hφψ hK_pos) ht_ψ
    _ = ε := by have hK_ne : C + 2 ≠ 0 := hK_pos.ne'; field_simp [hK_ne]; ring

/-- On a Banach space `X`, `S.sunDualSubmodule` is norm-closed in `StrongDual ℝ X`. -/
theorem isClosed_sunDualSubmodule (S : StronglyContinuousSemigroup X) [CompleteSpace X] :
    IsClosed (S.sunDualSubmodule : Set (StrongDual ℝ X)) := by
  obtain ⟨M, _, hM⟩ := S.exists_norm_realOperator_le_on_unitInterval
  refine S.isClosed_sunDualSubmodule_of_locallyBounded ⟨1, zero_lt_one, M, fun t ht ↦ ?_⟩
  exact S.realOperator_coe t ▸ hM (t : ℝ) t.coe_nonneg (NNReal.coe_le_coe.mpr ht.le)

/-- On a Banach space `X`, `S.sunDualSubmodule` is complete. -/
instance instCompleteSpaceSunDualSubmodule (S : StronglyContinuousSemigroup X) [CompleteSpace X] :
    CompleteSpace S.sunDualSubmodule :=
  @IsClosed.completeSpace_coe _ _ _ _ S.isClosed_sunDualSubmodule

/-- Phillips' **sun-dual strongly continuous semigroup** `S^⊙` on `S.sunDualSubmodule`, obtained by
restricting each `S.adjointOp t` to the invariant submodule `S.sunDualSubmodule`. -/
def sunDual (S : StronglyContinuousSemigroup X) :
    StronglyContinuousSemigroup S.sunDualSubmodule where
  toFun t := (S.adjointOp t).restrict (fun _ hφ ↦ S.adjointOp_mem_sunDualSubmodule t hφ)
  map_zero' := by ext; simp
  map_add' s t := by ext; simp
  continuousAt_zero' φ := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr φ.property

/-- Definitional characterization of `S.sunDual` as the family of restrictions of `S.adjointOp`
to `S.sunDualSubmodule`. -/
theorem sunDual_def (S : StronglyContinuousSemigroup X) : ⇑S.sunDual =
    fun t ↦ (S.adjointOp t).restrict (fun _ hφ ↦ S.adjointOp_mem_sunDualSubmodule t hφ) := by
  rw [sunDual]; rfl

/-- At time `t : ℝ≥0`, `S.sunDual t` is the restriction of `S.adjointOp t` to
`S.sunDualSubmodule`. -/
theorem sunDual_apply (S : StronglyContinuousSemigroup X) (t : ℝ≥0) : S.sunDual t =
    (S.adjointOp t).restrict (fun _ hφ ↦ S.adjointOp_mem_sunDualSubmodule t hφ) := by
  rw [sunDual]; rfl

/-- Coercing `S.sunDual t φ` into `StrongDual ℝ X` recovers `S.adjointOp t φ`. -/
@[simp, grind =]
theorem coe_sunDual_apply (S : StronglyContinuousSemigroup X) (t : ℝ≥0) (φ : S.sunDualSubmodule) :
    (S.sunDual t φ : StrongDual ℝ X) = S.adjointOp t φ := by
  rw [sunDual_apply, ContinuousLinearMap.coe_restrict_apply]

/-- Coercing `S.sunDual.realOperator t φ` into `StrongDual ℝ X` recovers
`S.adjointRealOp t φ`. -/
@[simp]
theorem coe_sunDual_realOperator_apply (S : StronglyContinuousSemigroup X) (t : ℝ)
    (φ : S.sunDualSubmodule) :
    (S.sunDual.realOperator t φ : StrongDual ℝ X) = S.adjointRealOp t φ := by
  rw [S.sunDual.realOperator_def, S.coe_sunDual_apply, S.adjointRealOp_eq_adjointOp_toNNReal]

/-- Operator-norm bound `‖S.sunDual t‖ ≤ ‖S t‖` at every nonnegative time `t : ℝ≥0`. -/
theorem norm_sunDual_apply_le (S : StronglyContinuousSemigroup X) (t : ℝ≥0) :
    ‖S.sunDual t‖ ≤ ‖S t‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ ↦ ?_
  change ‖((S.sunDual t φ : S.sunDualSubmodule) : StrongDual ℝ X)‖ ≤ ‖S t‖ * ‖(φ : StrongDual ℝ X)‖
  rw [S.coe_sunDual_apply, ← S.norm_adjointOp t]
  exact (S.adjointOp t).le_opNorm (φ : StrongDual ℝ X)

/-- Every exponential growth bound `(ω, M)` of `S` transfers unchanged to `S.sunDual`. -/
theorem HasGrowthBound.sunDual {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) : S.sunDual.HasGrowthBound ω M :=
  hasGrowthBound_of_bound hb.one_le fun t ht ↦ by
    rw [S.sunDual.realOperator_def]
    exact (S.norm_sunDual_apply_le t.toNNReal).trans (S.realOperator_def t ▸ hb.bound t ht)

end StronglyContinuousSemigroup

namespace ContractionSemigroup

/-- For any contraction semigroup `S` on a normed space `X`, the sun-dual submodule is norm-closed
in `StrongDual ℝ X` without completeness assumptions on `X`. -/
theorem isClosed_sunDualSubmodule (S : ContractionSemigroup X) :
    IsClosed (S.toStronglyContinuousSemigroup.sunDualSubmodule : Set (StrongDual ℝ X)) :=
  S.toStronglyContinuousSemigroup.isClosed_sunDualSubmodule_of_locallyBounded
    ⟨1, zero_lt_one, 1, fun t _ ↦ S.contracting t⟩

/-- The sun-dual contraction semigroup `S^⊙` of a contraction semigroup `S`. -/
def sunDual (S : ContractionSemigroup X) :
    ContractionSemigroup S.toStronglyContinuousSemigroup.sunDualSubmodule where
  toStronglyContinuousSemigroup := S.toStronglyContinuousSemigroup.sunDual
  contracting t :=
    (S.toStronglyContinuousSemigroup.norm_sunDual_apply_le t).trans (S.contracting t)

/-- Definitional characterization of `S.sunDual` for a contraction semigroup `S` as the family of
restrictions of `S.toStronglyContinuousSemigroup.adjointOp`. -/
theorem sunDual_def (S : ContractionSemigroup X) : ⇑S.sunDual = fun t ↦
    (S.toStronglyContinuousSemigroup.adjointOp t).restrict
      (fun _ hφ ↦ S.toStronglyContinuousSemigroup.adjointOp_mem_sunDualSubmodule t hφ) := by
  funext t; rw [sunDual]; rfl

/-- The underlying strongly continuous semigroup of `S.sunDual` is
`S.toStronglyContinuousSemigroup.sunDual`. -/
@[simp]
theorem sunDual_toStronglyContinuousSemigroup (S : ContractionSemigroup X) :
    S.sunDual.toStronglyContinuousSemigroup = S.toStronglyContinuousSemigroup.sunDual := by
  rw [sunDual]

/-- Coercing `S.sunDual t φ` into `StrongDual ℝ X` recovers
`S.toStronglyContinuousSemigroup.adjointOp t φ`. -/
@[simp, grind =]
theorem coe_sunDual_apply (S : ContractionSemigroup X) (t : ℝ≥0)
    (φ : S.toStronglyContinuousSemigroup.sunDualSubmodule) :
    (S.sunDual t φ : StrongDual ℝ X) = S.toStronglyContinuousSemigroup.adjointOp t φ := by
  rw [← toStronglyContinuousSemigroup_apply, sunDual_toStronglyContinuousSemigroup,
    StronglyContinuousSemigroup.coe_sunDual_apply]

end ContractionSemigroup
end SunDualSemigroup

/-! ### 3. Adjoint resolvent duality and Phillips' density theorem -/

section ClosureDom

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem linearPMap_eq_of_isResolventAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A B : E →ₗ.[ℝ] E} {lam : ℝ} {R : E →L[ℝ] E}
    (hA : LinearPMap.IsResolventAt A lam R) (hB : LinearPMap.IsResolventAt B lam R) : A = B := by
  have hdom : A.domain = B.domain := by
    refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have h1 : R (lam • x - A ⟨x, hx⟩) = x := hA.apply_smul_sub ⟨x, hx⟩
      exact h1 ▸ hB.mem_domain _
    · have h1 : R (lam • x - B ⟨x, hx⟩) = x := hB.apply_smul_sub ⟨x, hx⟩
      exact h1 ▸ hA.mem_domain _
  refine LinearPMap.ext hdom fun x hxA hxB ↦ ?_
  set y : E := lam • x - A ⟨x, hxA⟩
  have hRy : R y = x := hA.apply_smul_sub ⟨x, hxA⟩
  have hBx : B ⟨R y, hB.mem_domain y⟩ = B ⟨x, hxB⟩ := congrArg B (Subtype.ext hRy)
  have heq : lam • x - B ⟨x, hxB⟩ = lam • x - A ⟨x, hxA⟩ := by
    calc lam • x - B ⟨x, hxB⟩ = lam • R y - B ⟨x, hxB⟩ := by rw [hRy]
      _ = lam • R y - B ⟨R y, hB.mem_domain y⟩ := by rw [hBx]
      _ = lam • x - A ⟨x, hxA⟩ := hB.smul_sub_apply y
  exact (sub_right_injective heq).symm

namespace StronglyContinuousSemigroup

/-- **Adjoint resolvent duality.** Above any growth exponent `ω < lam`, the transpose
`ContinuousLinearMap.precomp ℝ (S.generator.resolvent lam)` inverts `lam • id - S.dualGenerator`. -/
theorem isResolventAt_dualGenerator_precomp_resolvent (S : StronglyContinuousSemigroup X)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) {lam : ℝ} (hlam : ω < lam) :
    LinearPMap.IsResolventAt S.dualGenerator lam
      (ContinuousLinearMap.precomp ℝ (S.generator.resolvent lam)) := by
  have hres := S.mem_continuousResolventSet_generator hb hlam
  set R : X →L[ℝ] X := S.generator.resolvent lam
  have hcomm_apply (φ : StrongDual ℝ X) (x : S.domain) :
      ContinuousLinearMap.precomp ℝ R φ (S.generator ⟨x, S.generator_domain.symm ▸ x.property⟩) =
        (lam • ContinuousLinearMap.precomp ℝ R φ - φ) x := by
    let x' : S.generator.domain := ⟨x, S.generator_domain.symm ▸ x.property⟩
    have hRx : R (S.generator x') = lam • R x - x :=
      (LinearPMap.resolvent_apply_comm hres x').trans (LinearPMap.apply_resolvent hres (x : X))
    change φ (R (S.generator x')) = (lam • ContinuousLinearMap.precomp ℝ R φ - φ) x
    rw [hRx]; simp [ContinuousLinearMap.precomp_apply]
  have hmem (φ : StrongDual ℝ X) : ContinuousLinearMap.precomp ℝ R φ ∈ S.dualDomain :=
    (S.mem_dualDomain_iff _).mpr ⟨lam • ContinuousLinearMap.precomp ℝ R φ - φ, hcomm_apply φ⟩
  refine ⟨fun φ ↦ S.dualGenerator_domain.symm ▸ hmem φ, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · rw [S.dualGenerator_eq_of_forall_domain (hmem φ) (hcomm_apply φ)]; abel
  · ext y
    have hy_dom : R y ∈ S.domain := S.generator_domain ▸ LinearPMap.resolvent_mem_domain hres y
    calc ContinuousLinearMap.precomp ℝ R (lam • (φ : StrongDual ℝ X) - S.dualGenerator φ) y
        = lam * (φ : StrongDual ℝ X) (R y) - S.dualGenerator φ (R y) := by
            simp [ContinuousLinearMap.precomp_apply]
      _ = (φ : StrongDual ℝ X)
            (lam • R y - S.generator ⟨R y, LinearPMap.resolvent_mem_domain hres y⟩) := by
            rw [S.dualGenerator_apply_apply φ ⟨R y, hy_dom⟩]; simp [map_sub, map_smul]
      _ = (φ : StrongDual ℝ X) y := by rw [LinearPMap.smul_sub_apply_resolvent hres y]

/-- Every `lam > ω` above a growth exponent of `S` lies in
`S.dualGenerator.continuousResolventSet`. -/
theorem mem_continuousResolventSet_dualGenerator (S : StronglyContinuousSemigroup X)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) {lam : ℝ} (hlam : ω < lam) :
    lam ∈ S.dualGenerator.continuousResolventSet :=
  (S.isResolventAt_dualGenerator_precomp_resolvent hb hlam).mem_continuousResolventSet

/-- Above any growth exponent `ω < lam`, `R(lam, A*) = R(lam, A)*`. -/
theorem dualGenerator_resolvent_eq_precomp (S : StronglyContinuousSemigroup X)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) {lam : ℝ} (hlam : ω < lam) :
    S.dualGenerator.resolvent lam =
      ContinuousLinearMap.precomp ℝ (S.generator.resolvent lam) :=
  LinearPMap.resolvent_eq_of_isResolventAt
    (S.isResolventAt_dualGenerator_precomp_resolvent hb hlam)

/-- **Lipschitz dual-orbit bound on `D(A*)`.** Under `hb : S.HasGrowthBound ω M`, every
`φ : S.dualGenerator.domain` and `t ≥ 0` satisfy
`‖S.adjointRealOp t φ - φ‖ ≤ M * t * max 1 (exp (ω * t)) * ‖S.dualGenerator φ‖`. -/
theorem norm_adjointRealOp_sub_self_le (S : StronglyContinuousSemigroup X)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) (φ : S.dualGenerator.domain) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.adjointRealOp t (φ : StrongDual ℝ X) - (φ : StrongDual ℝ X)‖ ≤
      M * t * max 1 (Real.exp (ω * t)) * ‖S.dualGenerator φ‖ := by
  have hM_nn : 0 ≤ M := zero_le_one.trans hb.one_le
  have hmax_nn : 0 ≤ max 1 (Real.exp (ω * t)) := zero_le_one.trans (le_max_left _ _)
  set K : ℝ := M * max 1 (Real.exp (ω * t)) * ‖S.dualGenerator φ‖
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hclosed : IsClosed {z : X |
      ‖(S.adjointRealOp t (φ : StrongDual ℝ X) - (φ : StrongDual ℝ X)) z‖ ≤
        (M * t * max 1 (Real.exp (ω * t)) * ‖S.dualGenerator φ‖) * ‖z‖} :=
    isClosed_le ((S.adjointRealOp t (φ : StrongDual ℝ X) - (φ : StrongDual ℝ X)).continuous.norm)
      (continuous_const.mul continuous_norm)
  refine hclosed.closure_subset_iff.mpr (fun z hz ↦ ?_) (S.dense_domain x)
  let g : ℝ → ℝ := fun s ↦ (φ : StrongDual ℝ X) (S.realOperator s z)
  let g' : ℝ → ℝ := fun s ↦ S.dualGenerator φ (S.realOperator s z)
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    (φ : StrongDual ℝ X).continuous.comp_continuousOn
      ((S.realOperator_continuousOn_Ici z).mono Set.Icc_subset_Ici_self)
  have hg_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivWithinAt g (g' s) (Set.Ioi s) s := fun s hs ↦ by
    have hs_dom : S.realOperator s z ∈ S.domain := S.realOperator_mem_domain hz
    simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, g, g',
      S.dualGenerator_apply_apply φ ⟨S.realOperator s z, hs_dom⟩] using
      (φ : StrongDual ℝ X).hasFDerivAt.comp_hasDerivWithinAt s
        ((S.realOperator_hasDerivWithinAt hs.1.le hs_dom).mono Set.Ioi_subset_Ici_self)
  have hg'_int : IntervalIntegrable g' volume 0 t :=
    ((S.dualGenerator φ).continuous.comp (S.continuous_realOperator_apply z)).intervalIntegrable 0 t
  have hftc : ∫ s in (0 : ℝ)..t, g' s =
      (S.adjointRealOp t (φ : StrongDual ℝ X) - (φ : StrongDual ℝ X)) z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hg_cont hg_deriv hg'_int]
    simp [g]
  rw [Set.mem_ofPred_eq, ← hftc]
  have hbound_s : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖g' s‖ ≤ K * ‖z‖ := fun s hs ↦ by
    rw [Set.uIoc_of_le ht] at hs
    have hexp_le : Real.exp (ω * s) ≤ max 1 (Real.exp (ω * t)) := by
      rcases le_or_gt ω 0 with hω | hω
      · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hω hs.1.le)).trans
          (le_max_left _ _)
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hω.le)).trans (le_max_right _ _)
    have hSz : ‖S.realOperator s z‖ ≤ M * max 1 (Real.exp (ω * t)) * ‖z‖ :=
      ((S.realOperator s).le_opNorm z).trans <| mul_le_mul_of_nonneg_right
        ((hb.bound s hs.1.le).trans (mul_le_mul_of_nonneg_left hexp_le hM_nn)) (norm_nonneg z)
    calc ‖S.dualGenerator φ (S.realOperator s z)‖
        ≤ ‖S.dualGenerator φ‖ * (M * max 1 (Real.exp (ω * t)) * ‖z‖) :=
          ((S.dualGenerator φ).le_opNorm _).trans (mul_le_mul_of_nonneg_left hSz (norm_nonneg _))
      _ = K * ‖z‖ := by dsimp [K]; ring
  simpa [sub_zero, abs_of_nonneg ht, K, mul_assoc, mul_left_comm, mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound_s

/-- Every functional in `S.dualDomain` has a norm-continuous adjoint orbit at `0`. -/
theorem dualDomain_le_sunDualSubmodule (S : StronglyContinuousSemigroup X) :
    S.dualDomain ≤ S.sunDualSubmodule := by
  intro φ hφ; obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let φ' : S.dualGenerator.domain := ⟨φ, S.dualGenerator_domain.symm ▸ hφ⟩
  rw [S.mem_sunDualSubmodule_iff_tendsto_norm]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ S.adjointRealOp_coe t ▸ S.norm_adjointRealOp_sub_self_le hb φ' t.coe_nonneg) ?_
  have hcont : Continuous fun t : ℝ≥0 ↦
      M * (t : ℝ) * max 1 (Real.exp (ω * (t : ℝ))) * ‖S.dualGenerator φ'‖ := by fun_prop
  simpa using hcont.tendsto 0

/-- **Normalized adjoint-resolvent convergence on `X^⊙(S)`.** For every `φ ∈ S.sunDualSubmodule`,
`lam • R(lam, A)* φ → φ` in dual operator norm as `lam → +∞`. -/
theorem tendsto_smul_precomp_resolvent_atTop (S : StronglyContinuousSemigroup X)
    {φ : StrongDual ℝ X} (hφ : φ ∈ S.sunDualSubmodule) :
    Tendsto (fun lam : ℝ ↦ lam • ContinuousLinearMap.precomp ℝ (S.generator.resolvent lam) φ)
      atTop (𝓝 φ) := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  set ωp : ℝ := max ω 0; have hωp_nn : 0 ≤ ωp := le_max_right ω 0
  have hb' : S.HasGrowthBound ωp M := hb.mono_omega (le_max_left ω 0)
  have hM_nn : 0 ≤ M := zero_le_one.trans hb'.one_le
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp
    ((S.mem_sunDualSubmodule_iff_realOperator_continuousAt_zero φ).mp hφ) (ε / 2) (half_pos hε)
  set δ : ℝ := δ₀ / 2; have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hnear : ∀ t ∈ Set.Ioc (0 : ℝ) δ, ‖S.adjointRealOp t φ - φ‖ ≤ ε / 2 := fun t ht ↦
    le_of_lt <| by
      have hd : dist t 0 < δ₀ := by
        rw [Real.dist_0_eq_abs, abs_of_pos ht.1]; exact ht.2.trans_lt (half_lt_self hδ₀_pos)
      simpa [S.adjointRealOp_zero_apply, dist_eq_norm] using hδ₀ hd
  have htail_lim : Tendsto
      (fun lam : ℝ ↦ 2 * (M + 1) * ‖φ‖ * Real.exp (-((lam - ωp) * δ))) atTop (𝓝 0) := by
    have hrate : Tendsto (fun lam : ℝ ↦ (lam - ωp) * δ) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-ωp) tendsto_id).atTop_mul_const hδ_pos
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hrate).const_mul (2 * (M + 1) * ‖φ‖)
  obtain ⟨Λ₀, hΛ₀⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 2) (half_pos hε)
  refine ⟨max Λ₀ (2 * ωp + 2), fun lam hlam_ge ↦ ?_⟩
  have hlam_2ωp : 2 * ωp + 2 ≤ lam := (le_max_right _ _).trans hlam_ge
  have hlam_pos : 0 < lam := by linarith
  have hωp_lt : ωp < lam := by linarith
  have hsub_pos : 0 < lam - ωp := sub_pos.mpr hωp_lt
  have hratio_le : lam * (lam - ωp)⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hsub_pos]; linarith
  have htail_lt : 2 * (M + 1) * ‖φ‖ * Real.exp (-((lam - ωp) * δ)) < ε / 2 := by
    have h1 := hΛ₀ lam ((le_max_left _ _).trans hlam_ge)
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at h1
  set B : ℝ := ε / 2 + 2 * (M + 1) * ‖φ‖ * Real.exp (-((lam - ωp) * δ))
  rw [dist_eq_norm, S.generator_resolvent_eq hb' hωp_lt]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_)
    (by dsimp [B]; linarith : B < ε)
  let f : ℝ → ℝ := fun t ↦ lam * Real.exp (-(lam * t)) * ((S.adjointRealOp t φ - φ) x)
  have hint_orb := S.integrableOn_resolvent_integrand hb' lam hωp_lt x
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t))) (Set.Ioi 0) := by
    simpa only [pow_zero, one_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hlam_pos
  have heval_exp : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) = lam⁻¹ := by
    simpa only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, one_div]
      using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hlam_pos
  have h1_int : IntegrableOn (fun t : ℝ ↦ lam * φ (Real.exp (-(lam * t)) • S.realOperator t x))
      (Set.Ioi 0) := (φ.integrable_comp hint_orb.integrable).const_mul lam
  have h2_int : IntegrableOn (fun t : ℝ ↦ (lam * φ x) * Real.exp (-(lam * t))) (Set.Ioi 0) :=
    hint_exp.const_mul (lam * φ x)
  have hf_eq : f = fun t ↦ lam * φ (Real.exp (-(lam * t)) • S.realOperator t x) -
      (lam * φ x) * Real.exp (-(lam * t)) := by
    ext t; dsimp [f]; rw [sub_apply, S.adjointRealOp_apply_apply, map_smul, smul_eq_mul]; ring
  have hf_int : IntegrableOn f (Set.Ioi 0) := hf_eq ▸ h1_int.sub h2_int
  have hrep : (lam • ContinuousLinearMap.precomp ℝ (S.resolvent hb' lam hωp_lt) φ - φ) x =
      ∫ t in Set.Ioi (0 : ℝ), f t := by
    have hc : (lam * φ x) * lam⁻¹ =
        ∫ t in Set.Ioi (0 : ℝ), (lam * φ x) * Real.exp (-(lam * t)) := by
      rw [MeasureTheory.integral_const_mul, heval_exp]
    rw [sub_apply, smul_apply, ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
      S.resolvent_apply, ← φ.integral_comp_comm hint_orb.integrable, smul_eq_mul,
      ← MeasureTheory.integral_const_mul,
      show φ x = (lam * φ x) * lam⁻¹ by field_simp [hlam_pos.ne'], hc,
      ← MeasureTheory.integral_sub h1_int.integrable h2_int.integrable, ← hf_eq]
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), f t =
      (∫ t in Set.Ioc (0 : ℝ) δ, f t) + ∫ t in Set.Ioi δ, f t := by
    have hs := intervalIntegral.integral_interval_add_Ioi hf_int
      (hf_int.mono_set (Set.Ioi_subset_Ioi hδ_pos.le))
    rw [intervalIntegral.integral_of_le hδ_pos.le] at hs; exact hs.symm
  have hnorm_f (t : ℝ) : ‖f t‖ = lam * Real.exp (-(lam * t)) * ‖(S.adjointRealOp t φ - φ) x‖ := by
    change ‖lam * Real.exp (-(lam * t)) * ((S.adjointRealOp t φ - φ) x)‖ = _
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hlam_pos.le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hg1_int : IntegrableOn (fun t : ℝ ↦ (lam * (ε / 2) * ‖x‖) * Real.exp (-(lam * t)))
      (Set.Ioi 0) := hint_exp.const_mul _
  have hI₁ : ‖∫ t in Set.Ioc (0 : ℝ) δ, f t‖ ≤ (ε / 2) * ‖x‖ := by
    calc ‖∫ t in Set.Ioc (0 : ℝ) δ, f t‖
        ≤ ∫ t in Set.Ioc (0 : ℝ) δ, (lam * (ε / 2) * ‖x‖) * Real.exp (-(lam * t)) := by
            refine MeasureTheory.norm_integral_le_of_norm_le
              (hg1_int.mono_set Set.Ioc_subset_Ioi_self).integrable
              ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
            have hfx := ((S.adjointRealOp t φ - φ).le_opNorm x).trans
              (mul_le_mul_of_nonneg_right (hnear t ht) (norm_nonneg x))
            calc ‖f t‖ ≤ lam * Real.exp (-(lam * t)) * ((ε / 2) * ‖x‖) := by
                    rw [hnorm_f t]
                    exact mul_le_mul_of_nonneg_left hfx (mul_nonneg hlam_pos.le (Real.exp_pos _).le)
              _ = (lam * (ε / 2) * ‖x‖) * Real.exp (-(lam * t)) := by ring
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), (lam * (ε / 2) * ‖x‖) * Real.exp (-(lam * t)) :=
            MeasureTheory.setIntegral_mono_set hg1_int (Eventually.of_forall fun _ ↦ by positivity)
              (Eventually.of_forall fun _ (ht : _ ∈ Set.Ioc 0 δ) ↦ ht.1)
      _ = (ε / 2) * ‖x‖ := by rw [MeasureTheory.integral_const_mul, heval_exp]; field_simp
  have hI₂ : ‖∫ t in Set.Ioi δ, f t‖ ≤
      (2 * (M + 1) * ‖φ‖ * Real.exp (-((lam - ωp) * δ))) * ‖x‖ := by
    have hbase : IntegrableOn (fun t : ℝ ↦ Real.exp (-((lam - ωp) * t))) (Set.Ioi 0) := by
      simpa only [pow_zero, one_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hsub_pos
    have hg2_int := (hbase.mono_set (Set.Ioi_subset_Ioi hδ_pos.le)).const_mul
      (lam * (M + 1) * ‖φ‖ * ‖x‖)
    calc ‖∫ t in Set.Ioi δ, f t‖
        ≤ ∫ t in Set.Ioi δ, (lam * (M + 1) * ‖φ‖ * ‖x‖) * Real.exp (-((lam - ωp) * t)) := by
            refine MeasureTheory.norm_integral_le_of_norm_le hg2_int
              ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : δ < t) ↦ ?_)
            have ht0 : 0 ≤ t := (hδ_pos.trans ht).le
            have h1_exp : 1 ≤ Real.exp (ωp * t) := Real.one_le_exp (mul_nonneg hωp_nn ht0)
            have hSφ : ‖S.adjointRealOp t φ‖ ≤ M * Real.exp (ωp * t) * ‖φ‖ :=
              ((S.adjointRealOp t).le_opNorm φ).trans (mul_le_mul_of_nonneg_right
                (S.norm_adjointRealOp t ▸ hb'.bound t ht0) (norm_nonneg φ))
            have hφ_le : ‖φ‖ ≤ Real.exp (ωp * t) * ‖φ‖ :=
              le_mul_of_one_le_left (norm_nonneg φ) h1_exp
            have hnorm_diff : ‖(S.adjointRealOp t φ - φ) x‖ ≤
                (M + 1) * Real.exp (ωp * t) * ‖φ‖ * ‖x‖ :=
              ((S.adjointRealOp t φ - φ).le_opNorm x).trans <|
                (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hSφ hφ_le))
                  (norm_nonneg x)).trans_eq (by ring)
            have hexp : Real.exp (-(lam * t)) * Real.exp (ωp * t) =
                Real.exp (-((lam - ωp) * t)) := by rw [← Real.exp_add]; congr 1; ring
            calc ‖f t‖
                ≤ lam * Real.exp (-(lam * t)) * ((M + 1) * Real.exp (ωp * t) * ‖φ‖ * ‖x‖) := by
                    rw [hnorm_f t]
                    exact mul_le_mul_of_nonneg_left hnorm_diff
                      (mul_nonneg hlam_pos.le (Real.exp_pos _).le)
              _ = (lam * (M + 1) * ‖φ‖ * ‖x‖) * Real.exp (-((lam - ωp) * t)) := by
                    rw [← hexp]; ring
      _ = ((M + 1) * ‖φ‖ * Real.exp (-((lam - ωp) * δ)) * ‖x‖) * (lam * (lam - ωp)⁻¹) := by
            have hexp_shift : (fun u : ℝ ↦ Real.exp (-((lam - ωp) * u))) =
                fun u ↦ Real.exp (-(lam - ωp) * u) := by ext u; congr 1; ring
            rw [MeasureTheory.integral_const_mul, hexp_shift,
              integral_exp_mul_Ioi (neg_lt_zero.mpr hsub_pos) δ, neg_mul]
            field_simp [hsub_pos.ne']
      _ ≤ (2 * (M + 1) * ‖φ‖ * Real.exp (-((lam - ωp) * δ))) * ‖x‖ := by
            nlinarith [mul_le_mul_of_nonneg_left hratio_le
              (by positivity : 0 ≤ (M + 1) * ‖φ‖ * Real.exp (-((lam - ωp) * δ)) * ‖x‖)]
  rw [hrep, hsplit]
  calc ‖(∫ t in Set.Ioc (0 : ℝ) δ, f t) + ∫ t in Set.Ioi δ, f t‖
      ≤ (ε / 2) * ‖x‖ + (2 * (M + 1) * ‖φ‖ * Real.exp (-((lam - ωp) * δ))) * ‖x‖ :=
        (norm_add_le _ _).trans (add_le_add hI₁ hI₂)
    _ = B * ‖x‖ := by dsimp [B]; ring

/-- **Phillips' sun-dual density theorem**: on a real Banach space `X`,
`S.dualDomain.topologicalClosure = S.sunDualSubmodule`. -/
theorem topologicalClosure_dualDomain_eq_sunDualSubmodule (S : StronglyContinuousSemigroup X) :
    S.dualDomain.topologicalClosure = S.sunDualSubmodule := by
  refine le_antisymm
    (S.dualDomain.topologicalClosure_minimal S.dualDomain_le_sunDualSubmodule
      S.isClosed_sunDualSubmodule)
    fun φ hφ ↦ ?_
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  change φ ∈ (S.dualDomain.topologicalClosure : Set (StrongDual ℝ X))
  rw [Submodule.topologicalClosure_coe]
  refine mem_closure_of_tendsto (S.tendsto_smul_precomp_resolvent_atTop hφ) ?_
  filter_upwards [eventually_gt_atTop ω] with lam hlam
  exact S.dualDomain.smul_mem lam
    (S.dualGenerator_domain ▸
      (S.isResolventAt_dualGenerator_precomp_resolvent hb hlam).mem_domain φ)

/-- Set-level form `closure (S.dualDomain : Set (StrongDual ℝ X)) = S.sunDualSubmodule`. -/
theorem closure_dualDomain (S : StronglyContinuousSemigroup X) :
    closure (S.dualDomain : Set (StrongDual ℝ X)) = S.sunDualSubmodule := by
  rw [← Submodule.topologicalClosure_coe, S.topologicalClosure_dualDomain_eq_sunDualSubmodule]

end StronglyContinuousSemigroup
end ClosureDom

/-! ### 4. Phillips' reflexive duality theorem and sequence-space witness -/

section Reflexive

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace StronglyContinuousSemigroup

/-- **Phillips' reflexive density theorem.** When `NormedSpace.inclusionInDoubleDual ℝ X` is
surjective, `S.dualDomain` is norm-dense in `StrongDual ℝ X`. -/
theorem dense_dualDomain_of_reflexive (S : StronglyContinuousSemigroup X)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    Dense (S.dualDomain : Set (StrongDual ℝ X)) := by
  have : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hrefl
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro φ₀ _; by_contra hnotMem
  obtain ⟨Ψ, hΨ_vanish, hΨ_one⟩ :=
    Submodule.exists_dual_forall_mem_eq_zero_eq_one S.dualDomain.isClosed_topologicalClosure hnotMem
  obtain ⟨x, rfl⟩ := hrefl Ψ
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  have hlam : ω < ω + 1 := lt_add_one ω
  have hRx_zero : S.resolvent hb (ω + 1) hlam x = 0 := by
    rw [SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ)]; intro φ
    have hRφ_mem : ContinuousLinearMap.precomp ℝ (S.resolvent hb (ω + 1) hlam) φ ∈
        S.dualDomain.topologicalClosure := Submodule.le_topologicalClosure _ <| by
      rw [← S.generator_resolvent_eq hb hlam]
      exact S.dualGenerator_domain ▸
        (S.isResolventAt_dualGenerator_precomp_resolvent hb hlam).mem_domain φ
    simpa [NormedSpace.dual_def, ContinuousLinearMap.precomp_apply] using hΨ_vanish _ hRφ_mem
  have hx_zero : x = 0 := by
    have hright := S.resolventRightInv hb (ω + 1) hlam x
    have hdom0 : (⟨S.resolvent hb (ω + 1) hlam x,
        S.generator_domain.symm ▸ S.resolvent_mem_domain hb (ω + 1) hlam x⟩ : S.generator.domain) =
        0 := Subtype.ext hRx_zero
    rw [hdom0, hRx_zero, smul_zero, LinearPMap.map_zero, sub_zero] at hright; exact hright.symm
  rw [hx_zero, NormedSpace.dual_def, φ₀.map_zero] at hΨ_one; exact zero_ne_one hΨ_one

/-- **Phillips' reflexive sun-dual theorem**: on a reflexive real normed space `X`,
`S.sunDualSubmodule = ⊤`. -/
theorem sunDualSubmodule_eq_top_of_reflexive (S : StronglyContinuousSemigroup X)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    S.sunDualSubmodule = ⊤ := by
  have : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hrefl
  rw [← S.topologicalClosure_dualDomain_eq_sunDualSubmodule,
    Submodule.dense_iff_topologicalClosure_eq_top.mp (S.dense_dualDomain_of_reflexive hrefl)]

/-- The full **dual strongly continuous semigroup** `S*` on `StrongDual ℝ X` when `X` is reflexive,
sending `t : ℝ≥0` to `S.adjointOp t`. -/
def dualSemigroup (S : StronglyContinuousSemigroup X)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    StronglyContinuousSemigroup (StrongDual ℝ X) where
  toFun := S.adjointOp
  map_zero' := S.adjointOp_zero
  map_add' := S.adjointOp_add
  continuousAt_zero' φ := by
    rw [← S.mem_sunDualSubmodule_iff, S.sunDualSubmodule_eq_top_of_reflexive hrefl]
    exact Submodule.mem_top

/-- Definitional characterization of the reflexive dual semigroup `S.dualSemigroup hrefl` as
`S.adjointOp`. -/
theorem dualSemigroup_def (S : StronglyContinuousSemigroup X)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    ⇑(S.dualSemigroup hrefl) = S.adjointOp := by rw [dualSemigroup]; rfl

/-- At time `t : ℝ≥0`, `S.dualSemigroup hrefl t` equals `S.adjointOp t`. -/
@[simp, grind =]
theorem dualSemigroup_apply (S : StronglyContinuousSemigroup X)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) (t : ℝ≥0) :
    S.dualSemigroup hrefl t = S.adjointOp t := by rw [dualSemigroup]; rfl

/-- At any real time `t : ℝ`, `(S.dualSemigroup hrefl).realOperator t` equals
`S.adjointRealOp t`. -/
@[simp]
theorem dualSemigroup_realOperator (S : StronglyContinuousSemigroup X)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) (t : ℝ) :
    (S.dualSemigroup hrefl).realOperator t = S.adjointRealOp t := by
  rw [realOperator_def, S.dualSemigroup_apply, S.adjointRealOp_eq_adjointOp_toNNReal]

/-- Any exponential growth bound `(ω, M)` of `S` transfers unchanged to `S.dualSemigroup hrefl`. -/
theorem HasGrowthBound.dualSemigroup {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    (S.dualSemigroup hrefl).HasGrowthBound ω M :=
  hasGrowthBound_of_bound hb.one_le fun t ht ↦ by
    rw [S.dualSemigroup_realOperator hrefl, S.norm_adjointRealOp]; exact hb.bound t ht

section CompleteReflexive

variable [CompleteSpace X]

/-- **Infinitesimal generator of the dual semigroup on a reflexive Banach space**:
`(S.dualSemigroup hrefl).generator = S.dualGenerator`. -/
theorem dualSemigroup_generator_eq_dualGenerator (S : StronglyContinuousSemigroup X)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    (S.dualSemigroup hrefl).generator = S.dualGenerator := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let lam : ℝ := ω + 1
  have hlam : ω < lam := lt_add_one ω
  have hres_eq : (S.dualSemigroup hrefl).resolvent (hb.dualSemigroup hrefl) lam hlam =
      ContinuousLinearMap.precomp ℝ (S.resolvent hb (ω + 1) hlam) := by
    ext φ x
    have hcomm₁ := (NormedSpace.inclusionInDoubleDual ℝ X x).integral_comp_comm
      ((S.dualSemigroup hrefl).integrableOn_resolvent_integrand
        (hb.dualSemigroup hrefl) lam hlam φ).integrable
    have hcomm₂ :=
      φ.integral_comp_comm (S.integrableOn_resolvent_integrand hb lam hlam x).integrable
    change NormedSpace.inclusionInDoubleDual ℝ X x
        ((S.dualSemigroup hrefl).resolvent (hb.dualSemigroup hrefl) lam hlam φ) =
      φ (S.resolvent hb (ω + 1) hlam x)
    rw [(S.dualSemigroup hrefl).resolvent_apply, ← hcomm₁, S.resolvent_apply, ← hcomm₂]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp [NormedSpace.dual_def, map_smul, smul_eq_mul]
  have h₁ := (S.dualSemigroup hrefl).isResolventAt_generator (hb.dualSemigroup hrefl) hlam
  rw [hres_eq] at h₁
  have h₂ := S.isResolventAt_dualGenerator_precomp_resolvent hb hlam
  rw [S.generator_resolvent_eq hb hlam] at h₂
  exact linearPMap_eq_of_isResolventAt h₁ h₂

end CompleteReflexive
end StronglyContinuousSemigroup

namespace ContractionSemigroup

/-- The full dual contraction semigroup `S*` on `StrongDual ℝ X` when `X` is reflexive. -/
def dualSemigroup (S : ContractionSemigroup X)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    ContractionSemigroup (StrongDual ℝ X) where
  toStronglyContinuousSemigroup := S.toStronglyContinuousSemigroup.dualSemigroup hrefl
  contracting t := by
    change ‖S.toStronglyContinuousSemigroup.dualSemigroup hrefl t‖ ≤ 1
    rw [StronglyContinuousSemigroup.dualSemigroup_apply,
      StronglyContinuousSemigroup.norm_adjointOp]
    exact S.contracting t

/-- Definitional characterization of the reflexive dual contraction semigroup
`S.dualSemigroup hrefl` as `S.toStronglyContinuousSemigroup.adjointOp`. -/
theorem dualSemigroup_def (S : ContractionSemigroup X)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    ⇑(S.dualSemigroup hrefl) = S.toStronglyContinuousSemigroup.adjointOp := by
  funext t; rw [dualSemigroup]; rfl

/-- The underlying strongly continuous semigroup of `S.dualSemigroup hrefl` is
`S.toStronglyContinuousSemigroup.dualSemigroup hrefl`. -/
@[simp]
theorem dualSemigroup_toStronglyContinuousSemigroup (S : ContractionSemigroup X)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    (S.dualSemigroup hrefl).toStronglyContinuousSemigroup =
      S.toStronglyContinuousSemigroup.dualSemigroup hrefl := by rw [dualSemigroup]

/-- At time `t : ℝ≥0`, `S.dualSemigroup hrefl t` equals
`S.toStronglyContinuousSemigroup.adjointOp t`. -/
@[simp, grind =]
theorem dualSemigroup_apply (S : ContractionSemigroup X)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) (t : ℝ≥0) :
    S.dualSemigroup hrefl t = S.toStronglyContinuousSemigroup.adjointOp t := by
  rw [← toStronglyContinuousSemigroup_apply, dualSemigroup_toStronglyContinuousSemigroup,
    StronglyContinuousSemigroup.dualSemigroup_apply]

end ContractionSemigroup
end Reflexive

section Witnesses

private theorem memℓp_two_harmonic : Memℓp (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hsum := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine hsum.congr fun n ↦ ?_
  push_cast; rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, div_pow, one_pow]

/-- Continuous linear functional on `ℓ²(ℕ)` pairing against `(1 / (n + 1))_{n : ℕ}` via Riesz
duality. -/
def lpTwoHarmonicDual : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
    ⟨fun n : ℕ ↦ 1 / ((n : ℝ) + 1), memℓp_two_harmonic⟩

/-- On `ℓ²(ℕ)` with diagonal multiplication semigroup `S(t) x_n = exp (-t (n + 1)) x_n`,
`S.sunDualSubmodule = ⊤` while `lpTwoHarmonicDual ∈ S.sunDualSubmodule \ S.dualDomain` and
`evalCLM 0 ∈ S.dualDomain \ {0}`, witnessing `⊥ < S.dualDomain < S.sunDualSubmodule = ⊤`. -/
theorem exists_mem_sunDualSubmodule_notMem_dualDomain_lp_two :
    let S := (ContractionSemigroup.ofLpMultiplication (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (fun n : ℕ ↦ (n : ℝ≥0) + 1)).toStronglyContinuousSemigroup
    S.sunDualSubmodule = ⊤ ∧
      S.dualDomain.topologicalClosure = ⊤ ∧
      (∃ φ₀ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2), φ₀ ≠ 0 ∧ φ₀ ∈ S.dualDomain) ∧
      lpTwoHarmonicDual ∈ S.sunDualSubmodule ∧
      lpTwoHarmonicDual ∉ S.dualDomain ∧
      S.dualDomain < S.sunDualSubmodule := by
  intro S
  have hrefl := lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (ι := ℕ)
    (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num)
  have hsun_top : S.sunDualSubmodule = ⊤ := S.sunDualSubmodule_eq_top_of_reflexive hrefl
  have heval_mem : lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0 ∈ S.dualDomain :=
    (S.mem_dualDomain_iff _).mpr ⟨-lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0, fun x ↦ by
      change (S.generator ⟨x, S.generator_domain.symm ▸ x.property⟩ : lp (fun _ : ℕ ↦ ℝ) 2) 0 =
        -(x.val 0)
      rw [ContractionSemigroup.ofLpMultiplication_generator_apply_apply]; simp⟩
  have heval_ne : lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ↦ f (lp.single 2 0 (1 : ℝ))) h0
    simp at h1
  have hφ_sun : lpTwoHarmonicDual ∈ S.sunDualSubmodule := hsun_top ▸ Submodule.mem_top
  have hφ_not_dom : lpTwoHarmonicDual ∉ S.dualDomain := by
    rw [S.mem_dualDomain_iff]; rintro ⟨ψ, hψ⟩
    have hψ_single (n : ℕ) : ψ (lp.single 2 n (1 : ℝ)) = -1 := by
      have hn_dom : lp.single 2 n (1 : ℝ) ∈ S.domain := by
        rw [ContractionSemigroup.ofLpMultiplication_mem_domain_iff]
        have hsingle_eq : (fun i : ℕ ↦ (((i : ℝ≥0) + 1 : ℝ≥0) : ℝ) *
            (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) i) =
            ⇑(lp.single 2 n ((n : ℝ) + 1) : lp (fun _ : ℕ ↦ ℝ) 2) := by
          ext i; by_cases hi : i = n <;> simp [lp.single_apply, hi]
        exact hsingle_eq ▸ lp.memℓp _
      have hgen_single : S.generator ⟨lp.single 2 n (1 : ℝ), S.generator_domain.symm ▸ hn_dom⟩ =
          lp.single 2 n (-((n : ℝ) + 1)) := by
        ext i; rw [ContractionSemigroup.ofLpMultiplication_generator_apply_apply]
        by_cases hi : i = n <;> simp [lp.single_apply, hi]
      have hval := hψ ⟨lp.single 2 n (1 : ℝ), hn_dom⟩
      rw [hgen_single, lpTwoHarmonicDual, InnerProductSpace.toDual_apply_apply,
        lp.inner_single_right, Real.inner_apply] at hval
      have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
      exact hval.symm.trans (by field_simp [hpos] : (1 / ((n : ℝ) + 1)) * (-((n : ℝ) + 1)) = -1)
    let N : ℕ := Nat.floor (‖ψ‖ ^ 2) + 1; have hN_pos : (0 : ℝ) < N := by positivity
    let u : lp (fun _ : ℕ ↦ ℝ) 2 := ∑ n ∈ Finset.range N, lp.single 2 n (-1 : ℝ)
    have hψu : ψ u = (N : ℝ) := by
      rw [map_sum, Finset.sum_congr rfl fun n _ ↦ by
        rw [lp.single_neg, map_neg, hψ_single n, neg_neg]]; simp
    have hu_sq : ‖u‖ ^ 2 = (N : ℝ) := by
      have h := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (p := 2)
        (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (fun _ ↦ (-1 : ℝ)) (Finset.range N)
      rw [ENNReal.toReal_ofNat, Real.rpow_two] at h; simpa [u, Real.rpow_two] using h
    have hle : (N : ℝ) ≤ ‖ψ‖ * ‖u‖ :=
      ((abs_of_pos hN_pos).symm.trans (by rw [hψu, ← Real.norm_eq_abs])).trans_le (ψ.le_opNorm u)
    have hsq : (N : ℝ) ^ 2 ≤ ‖ψ‖ ^ 2 * (N : ℝ) :=
      (pow_le_pow_left₀ hN_pos.le hle 2).trans_eq (by rw [mul_pow, hu_sq])
    exact not_lt_of_ge (by nlinarith : (N : ℝ) ≤ ‖ψ‖ ^ 2)
      (by dsimp [N]; push_cast; exact Nat.lt_floor_add_one _)
  exact ⟨hsun_top, S.topologicalClosure_dualDomain_eq_sunDualSubmodule.trans hsun_top,
    ⟨lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0, heval_ne, heval_mem⟩, hφ_sun, hφ_not_dom,
    lt_of_le_of_ne S.dualDomain_le_sunDualSubmodule fun heq ↦ hφ_not_dom (heq ▸ hφ_sun)⟩

end Witnesses
end TauCeti.Semigroups
end
