/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fredholm.SchafferPreimage
public import PaperLib.Dynamics.NonautonomousDichotomy.Discrete

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Fredholm.Schwartz
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Schäffer's Closedness and Constant Finite Codimension of Covariant Sequences

This module formalizes Schäffer's lemma on regular subcomplete covariant sequences associated to
nonautonomous linear difference equations in Banach spaces over an arbitrary complete nontrivially
normed field `𝕜` (Schäffer, Math. Ann. 187, 1970, Lemma 3.4), together with a bridge to real
discrete evolution families `Dynamics.discreteEvol` and infinite-dimensional `ℓ²(ℕ, ℝ)` positive
and sharpness witnesses.

## Main declarations

* Discrete transitions and covariant-sequence predicates:
  `ContinuousLinearMap.discreteTransitionAux`, `ContinuousLinearMap.discreteTransition`,
  `Submodule.IsSubcomplete`, `ContinuousLinearMap.IsCovariantSequence`,
  `ContinuousLinearMap.IsAlgebraicallyRegular`, `ContinuousLinearMap.IsSubcompleteSequence`.
* Schäffer's Lemma 3.4: `ContinuousLinearMap.quotientEquivSuccOfCovariant`,
  `ContinuousLinearMap.quotientEquivZeroOfCovariant`,
  `ContinuousLinearMap.finiteDimensional_quotient_of_covariant`,
  `ContinuousLinearMap.finrank_quotient_eq_of_covariant`,
  `ContinuousLinearMap.isClosed_of_covariant`,
  `ContinuousLinearMap.closedComplemented_of_covariant`.
* Real discrete evolution bridge: `Dynamics.finiteDimensional_quotient_of_covariant_discreteEvol`,
  `Dynamics.finrank_quotient_eq_of_covariant_discreteEvol`,
  `Dynamics.isClosed_of_covariant_discreteEvol`,
  `Dynamics.closedComplemented_of_covariant_discreteEvol`.
* Infinite-dimensional `ℓ²(ℕ, ℝ)` witnesses: `ContinuousLinearMap.covariantSequence_l2Real_witness`,
  `ContinuousLinearMap.covariantSequence_l2Real_noncompact_sharp_witness`.

## References

* Lucas Backes, Davor Dragičević, Mihály Pituk, *Shadowing, Hyers--Ulam stability and
  hyperbolicity for nonautonomous linear delay differential equations*, arXiv:2401.10764 (2024)
  (source licensed under CC BY 4.0).
-/

open Filter Set Topology
open scoped ENNReal NNReal lp

public section

universe u

namespace Submodule

section Subcomplete

variable (𝕜 : Type*) {X : Type u} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A `𝕜`-submodule `S` of a normed space `X` is *subcomplete* if it is the range of a bounded
linear operator from some Banach space `Z` over `𝕜` into `X`. -/
@[expose] def IsSubcomplete (S : Submodule 𝕜 X) : Prop :=
  ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace 𝕜 Z) (_ : CompleteSpace Z)
    (Φ : Z →L[𝕜] X), LinearMap.range (Φ : Z →ₗ[𝕜] X) = S

lemma isSubcomplete_def (S : Submodule 𝕜 X) :
    S.IsSubcomplete 𝕜 =
      ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace 𝕜 Z) (_ : CompleteSpace Z)
        (Φ : Z →L[𝕜] X), LinearMap.range (Φ : Z →ₗ[𝕜] X) = S :=
  rfl

@[simp, grind =]
lemma isSubcomplete_iff {S : Submodule 𝕜 X} :
    S.IsSubcomplete 𝕜 ↔
      ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace 𝕜 Z) (_ : CompleteSpace Z)
        (Φ : Z →L[𝕜] X), LinearMap.range (Φ : Z →ₗ[𝕜] X) = S :=
  Iff.rfl

/-- Every closed submodule of a Banach space is subcomplete, witnessed by its subtype inclusion. -/
theorem IsSubcomplete.of_isClosed [CompleteSpace X] {S : Submodule 𝕜 X}
    (hS : IsClosed (S : Set X)) : S.IsSubcomplete 𝕜 := by
  have : CompleteSpace S := hS.completeSpace_coe
  refine ⟨S, inferInstance, inferInstance, inferInstance, S.subtypeL, ?_⟩
  exact Submodule.range_subtype S

/-- A subcomplete submodule of finite codimension in a Banach space over a complete nontrivially
normed field is closed. -/
theorem IsSubcomplete.isClosed_of_finiteDimensional_quotient [CompleteSpace 𝕜] [CompleteSpace X]
    {S : Submodule 𝕜 X} (hsub : S.IsSubcomplete 𝕜) [FiniteDimensional 𝕜 (X ⧸ S)] :
    IsClosed (S : Set X) := by
  rcases hsub with ⟨Z, _, _, _, Φ, hrange⟩
  have : FiniteDimensional 𝕜 (X ⧸ LinearMap.range (Φ : Z →ₗ[𝕜] X)) := by
    rw [hrange]
    infer_instance
  rw [← hrange]
  exact Φ.isClosed_range_of_finite_coker

end Subcomplete

end Submodule

namespace ContinuousLinearMap

/-! ### 1. Discrete Transition Operators and Covariant Sequences -/

section DiscreteTransition

variable {𝕜 : Type*} {X : Type u} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Helper recursion defining the forward discrete transition `A (k + d - 1) ∘ ⋯ ∘ A k`. -/
@[expose] def discreteTransitionAux (A : ℕ → X →L[𝕜] X) (k : ℕ) : ℕ → X →L[𝕜] X
  | 0 => ContinuousLinearMap.id 𝕜 X
  | d + 1 => (A (k + d)).comp (discreteTransitionAux A k d)

/-- Forward discrete transition operator `U (m, k) = A (m - 1) ∘ ⋯ ∘ A k` for `m ≥ k`, with
`U (k, k) = id` (defaulting to `id` when `m < k`). -/
@[expose] def discreteTransition (A : ℕ → X →L[𝕜] X) (m k : ℕ) : X →L[𝕜] X :=
  discreteTransitionAux A k (m - k)

lemma discreteTransition_def (A : ℕ → X →L[𝕜] X) (m k : ℕ) :
    discreteTransition A m k = discreteTransitionAux A k (m - k) := rfl

@[simp, grind =]
lemma discreteTransition_self (A : ℕ → X →L[𝕜] X) (k : ℕ) :
    discreteTransition A k k = ContinuousLinearMap.id 𝕜 X := by
  simp [discreteTransition, discreteTransitionAux]

/-- One-step recurrence on the left: for `k ≤ m`, `U (m + 1, k) = A m ∘ U (m, k)`. -/
lemma discreteTransition_succ_left (A : ℕ → X →L[𝕜] X) {m k : ℕ} (hkm : k ≤ m) :
    discreteTransition A (m + 1) k = (A m).comp (discreteTransition A m k) := by
  have hsub : m + 1 - k = (m - k) + 1 := by omega
  have hadd : k + (m - k) = m := by omega
  simp only [discreteTransition, hsub, discreteTransitionAux, hadd]

@[simp, grind =]
lemma discreteTransition_succ_self (A : ℕ → X →L[𝕜] X) (k : ℕ) :
    discreteTransition A (k + 1) k = A k := by
  rw [discreteTransition_succ_left A le_rfl, discreteTransition_self, ContinuousLinearMap.comp_id]

/-- Cocycle (semigroup) law: for `k ≤ n ≤ m`, `U (m, n) ∘ U (n, k) = U (m, k)`. -/
theorem discreteTransition_comp (A : ℕ → X →L[𝕜] X) {m n k : ℕ} (hnm : n ≤ m) (hkn : k ≤ n) :
    (discreteTransition A m n).comp (discreteTransition A n k) = discreteTransition A m k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : n ≤ n + d := Nat.le_add_right n d
    have h2 : k ≤ n + d := le_trans hkn h1
    rw [← Nat.add_assoc, discreteTransition_succ_left A h1, discreteTransition_succ_left A h2,
      ContinuousLinearMap.comp_assoc, ih h1]

/-- Step recurrence on the right: for `k + 1 ≤ m`, `U (m, k + 1) ∘ A k = U (m, k)`. -/
lemma discreteTransition_succ_right (A : ℕ → X →L[𝕜] X) {m k : ℕ} (hkm : k + 1 ≤ m) :
    (discreteTransition A m (k + 1)).comp (A k) = discreteTransition A m k := by
  rw [← discreteTransition_succ_self A k, discreteTransition_comp A hkm (Nat.le_succ k)]

end DiscreteTransition

section RealBridge

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Bridge to `Dynamics.discreteEvol` for `k ≤ m` when `𝕜 = ℝ`. -/
theorem discreteTransition_eq_discreteEvol
    (A : ℕ → X →L[ℝ] X) {m k : ℕ} (hkm : k ≤ m) :
    discreteTransition A m k = Dynamics.discreteEvol A m k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simp [Dynamics.discreteEvol_self]
  | succ d ih =>
    have hkd : k ≤ k + d := Nat.le_add_right k d
    rw [← Nat.add_assoc, discreteTransition_succ_left A hkd,
      Dynamics.discreteEvol_succ_left A hkd, ih hkd]

end RealBridge

section CovariantDefs

variable {𝕜 : Type*} {X : Type u} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A sequence `Y : ℕ → Submodule 𝕜 X` is *covariant* for `A : ℕ → X →L[𝕜] X` if
`A n ⁻¹' (Y (n + 1)) = Y n` for all `n : ℕ`. -/
@[expose] def IsCovariantSequence (A : ℕ → X →L[𝕜] X) (Y : ℕ → Submodule 𝕜 X) : Prop :=
  ∀ n : ℕ, (Y (n + 1)).comap (A n : X →ₗ[𝕜] X) = Y n

lemma isCovariantSequence_def (A : ℕ → X →L[𝕜] X) (Y : ℕ → Submodule 𝕜 X) :
    IsCovariantSequence A Y = ∀ n : ℕ, (Y (n + 1)).comap (A n : X →ₗ[𝕜] X) = Y n :=
  rfl

@[simp, grind =]
lemma isCovariantSequence_iff {A : ℕ → X →L[𝕜] X} {Y : ℕ → Submodule 𝕜 X} :
    IsCovariantSequence A Y ↔ ∀ n : ℕ, (Y (n + 1)).comap (A n : X →ₗ[𝕜] X) = Y n :=
  Iff.rfl

/-- A sequence `Y : ℕ → Submodule 𝕜 X` is *algebraically regular* for `A` if
`range (U (n, 0)) ⊔ Y n = ⊤` for all `n : ℕ`. -/
@[expose] def IsAlgebraicallyRegular (A : ℕ → X →L[𝕜] X) (Y : ℕ → Submodule 𝕜 X) : Prop :=
  ∀ n : ℕ, LinearMap.range (discreteTransition A n 0 : X →ₗ[𝕜] X) ⊔ Y n = ⊤

lemma isAlgebraicallyRegular_def (A : ℕ → X →L[𝕜] X) (Y : ℕ → Submodule 𝕜 X) :
    IsAlgebraicallyRegular A Y =
      ∀ n : ℕ, LinearMap.range (discreteTransition A n 0 : X →ₗ[𝕜] X) ⊔ Y n = ⊤ :=
  rfl

@[simp, grind =]
lemma isAlgebraicallyRegular_iff {A : ℕ → X →L[𝕜] X} {Y : ℕ → Submodule 𝕜 X} :
    IsAlgebraicallyRegular A Y ↔
      ∀ n : ℕ, LinearMap.range (discreteTransition A n 0 : X →ₗ[𝕜] X) ⊔ Y n = ⊤ :=
  Iff.rfl

/-- A sequence `Y : ℕ → Submodule 𝕜 X` is *subcomplete* if each `Y n` is subcomplete in `X`. -/
@[expose] def IsSubcompleteSequence (Y : ℕ → Submodule 𝕜 X) : Prop :=
  ∀ n : ℕ, (Y n).IsSubcomplete 𝕜

lemma isSubcompleteSequence_def (Y : ℕ → Submodule 𝕜 X) :
    IsSubcompleteSequence Y = ∀ n : ℕ, (Y n).IsSubcomplete 𝕜 :=
  rfl

@[simp, grind =]
lemma isSubcompleteSequence_iff {Y : ℕ → Submodule 𝕜 X} :
    IsSubcompleteSequence Y ↔ ∀ n : ℕ, (Y n).IsSubcomplete 𝕜 :=
  Iff.rfl

end CovariantDefs

/-! ### 2. Schäffer's Lemma 3.4 -/

section SchafferCovariant

variable {𝕜 : Type*} {X : Type u} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- One-step quotient isomorphism `X ⧸ Y k ≃ₗ[𝕜] X ⧸ Y (k + 1)` induced by `A k` whenever `Y`
is covariant and algebraically regular for `A`. -/
noncomputable def quotientEquivSuccOfCovariant
    {A : ℕ → X →L[𝕜] X} {Y : ℕ → Submodule 𝕜 X}
    (hcov : IsCovariantSequence A Y) (hreg : IsAlgebraicallyRegular A Y) (k : ℕ) :
    (X ⧸ Y k) ≃ₗ[𝕜] (X ⧸ Y (k + 1)) := by
  let f : X →ₗ[𝕜] (X ⧸ Y (k + 1)) := (Y (k + 1)).mkQ.comp (A k : X →ₗ[𝕜] X)
  have hker : LinearMap.ker f = Y k := by
    ext x
    simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact SetLike.ext_iff.mp (hcov k) x
  have hle_range : LinearMap.range (discreteTransition A (k + 1) 0 : X →ₗ[𝕜] X) ≤
      LinearMap.range (A k : X →ₗ[𝕜] X) := by
    rw [discreteTransition_succ_left A (Nat.zero_le k), toLinearMap_comp]
    exact LinearMap.range_comp_le_range _ _
  have hsup : LinearMap.range (A k : X →ₗ[𝕜] X) ⊔ Y (k + 1) = ⊤ :=
    eq_top_iff.mpr ((hreg (k + 1)) ▸ sup_le_sup_right hle_range (Y (k + 1)))
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    dsimp only [f]
    rw [LinearMap.range_comp]
    exact (Submodule.map_mkQ_eq_top _ _).2 (by simpa only [sup_comm] using hsup)
  exact (Submodule.quotEquivOfEq (Y k) (LinearMap.ker f) hker.symm).trans
    (f.quotKerEquivOfSurjective hsurj)

/-- Transitive quotient isomorphism `X ⧸ Y k ≃ₗ[𝕜] X ⧸ Y 0` for all `k : ℕ` under covariance and
algebraic regularity. -/
noncomputable def quotientEquivZeroOfCovariant
    {A : ℕ → X →L[𝕜] X} {Y : ℕ → Submodule 𝕜 X}
    (hcov : IsCovariantSequence A Y) (hreg : IsAlgebraicallyRegular A Y) :
    ∀ k : ℕ, (X ⧸ Y k) ≃ₗ[𝕜] (X ⧸ Y 0)
  | 0 => LinearEquiv.refl 𝕜 (X ⧸ Y 0)
  | k + 1 => (quotientEquivSuccOfCovariant hcov hreg k).symm.trans
      (quotientEquivZeroOfCovariant hcov hreg k)

/-- **Schäffer's Lemma 3.4 (constant codimension).** Under covariance and algebraic regularity,
all quotients `X ⧸ Y k` have the same dimension over `𝕜`. -/
theorem finrank_quotient_eq_of_covariant
    {A : ℕ → X →L[𝕜] X} {Y : ℕ → Submodule 𝕜 X}
    (hcov : IsCovariantSequence A Y) (hreg : IsAlgebraicallyRegular A Y) (k : ℕ) :
    Module.finrank 𝕜 (X ⧸ Y k) = Module.finrank 𝕜 (X ⧸ Y 0) :=
  (quotientEquivZeroOfCovariant hcov hreg k).finrank_eq

variable [CompleteSpace 𝕜] [CompleteSpace X]

/-- **Schäffer's Lemma 3.4 (finite codimension).** If `Y` is a subcomplete, algebraically
regular, covariant sequence for `A : ℕ → X →L[𝕜] X` in a Banach space `X` over a complete
nontrivially normed field `𝕜`, and some transition `U (n₀, m₀)` (`m₀ ≤ n₀`) is compact, then
every quotient `X ⧸ Y k` is finite-dimensional. -/
theorem finiteDimensional_quotient_of_covariant
    {A : ℕ → X →L[𝕜] X} {Y : ℕ → Submodule 𝕜 X}
    (hcov : IsCovariantSequence A Y) (hreg : IsAlgebraicallyRegular A Y)
    (hsub : IsSubcompleteSequence Y) {m₀ n₀ : ℕ} (hmn : m₀ ≤ n₀)
    (hK : IsCompactOperator (discreteTransition A n₀ m₀)) (k : ℕ) :
    FiniteDimensional 𝕜 (X ⧸ Y k) := by
  have hK0 : IsCompactOperator (discreteTransition A n₀ 0) := by
    rw [← discreteTransition_comp A hmn (Nat.zero_le m₀)]
    exact hK.comp_clm (discreteTransition A m₀ 0)
  rcases hsub n₀ with ⟨Z, _, _, _, Φ, hrange⟩
  have hsurj : Function.Surjective ((discreteTransition A n₀ 0).coprod Φ) := by
    intro x
    have hx : x ∈ LinearMap.range (discreteTransition A n₀ 0 : X →ₗ[𝕜] X) ⊔
        LinearMap.range (Φ : Z →ₗ[𝕜] X) := by
      rw [hrange, hreg n₀]
      trivial
    rcases Submodule.mem_sup.mp hx with ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨(a, b), rfl⟩
  have : FiniteDimensional 𝕜 (X ⧸ LinearMap.range (Φ : Z →ₗ[𝕜] X)) :=
    cofg_range_right_of_surjective_coprod_of_isCompactOperator_left
      (discreteTransition A n₀ 0) Φ hsurj hK0
  have : FiniteDimensional 𝕜 (X ⧸ Y n₀) := by rwa [← hrange]
  have e0 : (X ⧸ Y n₀) ≃ₗ[𝕜] (X ⧸ Y 0) :=
    quotientEquivZeroOfCovariant hcov hreg n₀
  have : FiniteDimensional 𝕜 (X ⧸ Y 0) := e0.finiteDimensional
  exact (quotientEquivZeroOfCovariant hcov hreg k).symm.finiteDimensional

/-- **Schäffer's Lemma 3.4 (closedness).** Under the hypotheses of
`finiteDimensional_quotient_of_covariant`, every subspace `Y k` is closed in `X`. -/
theorem isClosed_of_covariant
    {A : ℕ → X →L[𝕜] X} {Y : ℕ → Submodule 𝕜 X}
    (hcov : IsCovariantSequence A Y) (hreg : IsAlgebraicallyRegular A Y)
    (hsub : IsSubcompleteSequence Y) {m₀ n₀ : ℕ} (hmn : m₀ ≤ n₀)
    (hK : IsCompactOperator (discreteTransition A n₀ m₀)) (k : ℕ) :
    IsClosed (Y k : Set X) := by
  have : FiniteDimensional 𝕜 (X ⧸ Y k) :=
    finiteDimensional_quotient_of_covariant hcov hreg hsub hmn hK k
  exact (hsub k).isClosed_of_finiteDimensional_quotient

/-- **Schäffer's Lemma 3.4 (topological complementedness).** Under the hypotheses of
`finiteDimensional_quotient_of_covariant`, every subspace `Y k` is topologically complemented
in `X`. -/
theorem closedComplemented_of_covariant
    {A : ℕ → X →L[𝕜] X} {Y : ℕ → Submodule 𝕜 X}
    (hcov : IsCovariantSequence A Y) (hreg : IsAlgebraicallyRegular A Y)
    (hsub : IsSubcompleteSequence Y) {m₀ n₀ : ℕ} (hmn : m₀ ≤ n₀)
    (hK : IsCompactOperator (discreteTransition A n₀ m₀)) (k : ℕ) :
    (Y k).ClosedComplemented := by
  have : FiniteDimensional 𝕜 (X ⧸ Y k) :=
    finiteDimensional_quotient_of_covariant hcov hreg hsub hmn hK k
  exact Submodule.ClosedComplemented.of_finiteDimensional_quotient
    (isClosed_of_covariant hcov hreg hsub hmn hK k)

end SchafferCovariant

end ContinuousLinearMap

/-! ### 3. Bridge to Real Discrete Evolution Families -/

namespace Dynamics

section CovariantBridge

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma isRegular_of_discreteEvol {A : ℕ → X →L[ℝ] X} {Y : ℕ → Submodule ℝ X}
    (hreg : ∀ n : ℕ, LinearMap.range (discreteEvol A n 0 : X →ₗ[ℝ] X) ⊔ Y n = ⊤) :
    ContinuousLinearMap.IsAlgebraicallyRegular A Y := by
  intro n
  simpa only [ContinuousLinearMap.discreteTransition_eq_discreteEvol A (Nat.zero_le n)] using
    hreg n

/-- **Schäffer's Lemma 3.4 for `Dynamics.discreteEvol` (constant codimension).** -/
theorem finrank_quotient_eq_of_covariant_discreteEvol
    {A : ℕ → X →L[ℝ] X} {Y : ℕ → Submodule ℝ X}
    (hcov : ContinuousLinearMap.IsCovariantSequence A Y)
    (hreg : ∀ n : ℕ, LinearMap.range (discreteEvol A n 0 : X →ₗ[ℝ] X) ⊔ Y n = ⊤) (k : ℕ) :
    Module.finrank ℝ (X ⧸ Y k) = Module.finrank ℝ (X ⧸ Y 0) :=
  ContinuousLinearMap.finrank_quotient_eq_of_covariant hcov (isRegular_of_discreteEvol hreg) k

variable [CompleteSpace X]

/-- **Schäffer's Lemma 3.4 for `Dynamics.discreteEvol` (finite codimension).** -/
theorem finiteDimensional_quotient_of_covariant_discreteEvol
    {A : ℕ → X →L[ℝ] X} {Y : ℕ → Submodule ℝ X}
    (hcov : ContinuousLinearMap.IsCovariantSequence A Y)
    (hreg : ∀ n : ℕ, LinearMap.range (discreteEvol A n 0 : X →ₗ[ℝ] X) ⊔ Y n = ⊤)
    (hsub : ContinuousLinearMap.IsSubcompleteSequence Y) {m₀ n₀ : ℕ} (hmn : m₀ ≤ n₀)
    (hK : IsCompactOperator (discreteEvol A n₀ m₀)) (k : ℕ) :
    FiniteDimensional ℝ (X ⧸ Y k) :=
  ContinuousLinearMap.finiteDimensional_quotient_of_covariant hcov
    (isRegular_of_discreteEvol hreg) hsub hmn
    (by rwa [ContinuousLinearMap.discreteTransition_eq_discreteEvol A hmn]) k

/-- **Schäffer's Lemma 3.4 for `Dynamics.discreteEvol` (closedness).** -/
theorem isClosed_of_covariant_discreteEvol
    {A : ℕ → X →L[ℝ] X} {Y : ℕ → Submodule ℝ X}
    (hcov : ContinuousLinearMap.IsCovariantSequence A Y)
    (hreg : ∀ n : ℕ, LinearMap.range (discreteEvol A n 0 : X →ₗ[ℝ] X) ⊔ Y n = ⊤)
    (hsub : ContinuousLinearMap.IsSubcompleteSequence Y) {m₀ n₀ : ℕ} (hmn : m₀ ≤ n₀)
    (hK : IsCompactOperator (discreteEvol A n₀ m₀)) (k : ℕ) :
    IsClosed (Y k : Set X) :=
  ContinuousLinearMap.isClosed_of_covariant hcov (isRegular_of_discreteEvol hreg) hsub hmn
    (by rwa [ContinuousLinearMap.discreteTransition_eq_discreteEvol A hmn]) k

/-- **Schäffer's Lemma 3.4 for `Dynamics.discreteEvol` (topological complementedness).** -/
theorem closedComplemented_of_covariant_discreteEvol
    {A : ℕ → X →L[ℝ] X} {Y : ℕ → Submodule ℝ X}
    (hcov : ContinuousLinearMap.IsCovariantSequence A Y)
    (hreg : ∀ n : ℕ, LinearMap.range (discreteEvol A n 0 : X →ₗ[ℝ] X) ⊔ Y n = ⊤)
    (hsub : ContinuousLinearMap.IsSubcompleteSequence Y) {m₀ n₀ : ℕ} (hmn : m₀ ≤ n₀)
    (hK : IsCompactOperator (discreteEvol A n₀ m₀)) (k : ℕ) :
    (Y k).ClosedComplemented :=
  ContinuousLinearMap.closedComplemented_of_covariant hcov (isRegular_of_discreteEvol hreg) hsub
    hmn (by rwa [ContinuousLinearMap.discreteTransition_eq_discreteEvol A hmn]) k

end CovariantBridge

end Dynamics

/-! ### 4. Infinite-Dimensional `ℓ²(ℕ, ℝ)` Positive and Sharpness Witnesses -/

namespace ContinuousLinearMap

section Witnesses

private lemma not_finiteDimensional_l2 :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun _ ↦
  Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := ℝ)).finite

private noncomputable def invBoundSeq : ℓ^∞(ℕ, ℝ) :=
  ⟨fun n : ℕ ↦ (n + 1 : ℝ)⁻¹, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp only
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ hn⟩⟩

private lemma invBoundSeq_apply (n : ℕ) : invBoundSeq n = (n + 1 : ℝ)⁻¹ := rfl

private noncomputable def diagInvOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM (p := 2) invBoundSeq

private lemma diagInvOp_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    diagInvOp x n = (n + 1 : ℝ)⁻¹ * x n := by
  simp [diagInvOp, lp.diagonalCLM_apply, invBoundSeq_apply]

private lemma single_mem_range_diagInvOp (n : ℕ) :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) ∈
      LinearMap.range (diagInvOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
  refine ⟨lp.single 2 n (n + 1 : ℝ), ?_⟩
  change diagInvOp (lp.single 2 n (n + 1 : ℝ)) = lp.single 2 n (1 : ℝ)
  rw [diagInvOp, lp.diagonalCLM_single, invBoundSeq_apply, inv_mul_cancel₀ (by positivity)]

private noncomputable def harmSeq : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n : ℕ ↦ (n + 1 : ℝ)⁻¹, memℓp_gen <| by
    have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2) := by
      simpa only [inv_pow, Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (by norm_num : 1 < (2 : ℕ)))
    refine hsum.congr fun n ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two,
      Real.norm_of_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ n + 1))]⟩

private lemma harmSeq_apply (n : ℕ) : harmSeq n = (n + 1 : ℝ)⁻¹ := rfl

private lemma harmSeq_notMem_range_diagInvOp :
    harmSeq ∉ LinearMap.range
      (diagInvOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
  rintro ⟨x, hx⟩
  have hconst : ∀ n : ℕ, x n = 1 := fun n ↦ by
    have hn := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z n) hx
    change diagInvOp x n = harmSeq n at hn
    rw [diagInvOp_apply, harmSeq_apply] at hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hne : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero hpos.ne'
    exact mul_left_cancel₀ hne (by simpa only [mul_one] using hn)
  have h0 : Tendsto (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal) atTop (𝓝 0) :=
    (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x).summable.tendsto_atTop_zero
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    h0.congr fun n ↦ by simp [hconst n]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

private lemma not_isClosed_range_diagInvOp :
    ¬ IsClosed (LinearMap.range
      (diagInvOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :
        Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro hclosed
  have hdense : Dense (LinearMap.range
      (diagInvOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :
        Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
    intro x
    refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num) x) ?_
    refine Filter.Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun n _ ↦ ?_
    have hsmul : lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (x n) =
        x n • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hsmul]
    exact Submodule.smul_mem _ _ (single_mem_range_diagInvOp n)
  have hmem : harmSeq ∈ closure (LinearMap.range
      (diagInvOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :
        Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
    rw [hdense.closure_eq]
    exact Set.mem_univ _
  exact harmSeq_notMem_range_diagInvOp (SetLike.mem_coe.mp (hclosed.closure_eq ▸ hmem))

/-- **Positive infinite-dimensional witness on `ℓ²(ℕ, ℝ)`**: the constant rank-one sequence
`A n = K` (`K x = x 0 • e₀`) and `Y n = ker K` form a subcomplete, algebraically regular,
covariant sequence with `discreteTransition A 1 0 = K` compact, `Y k` closed and complemented,
and `finrank ℝ (ℓ² ⧸ Y k) = 1` for every `k : ℕ`. -/
theorem covariantSequence_l2Real_witness :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ (A : ℕ → E →L[ℝ] E) (Y : ℕ → Submodule ℝ E),
      ¬ FiniteDimensional ℝ E ∧
      IsCovariantSequence A Y ∧
      IsAlgebraicallyRegular A Y ∧
      IsSubcompleteSequence Y ∧
      IsCompactOperator (discreteTransition A 1 0) ∧
      (∀ k : ℕ, IsClosed (Y k : Set E)) ∧
      (∀ k : ℕ, Module.finrank ℝ (E ⧸ Y k) = 1) ∧
      (∀ k : ℕ, (Y k).ClosedComplemented) := by
  intro E
  let e₀ : E := lp.single 2 0 (1 : ℝ)
  let K : E →L[ℝ] E :=
    (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 0).comp
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0)
  let A : ℕ → E →L[ℝ] E := fun _ ↦ K
  let Y : ℕ → Submodule ℝ E := fun _ ↦ LinearMap.ker (K : E →ₗ[ℝ] E)
  have hKx : ∀ x : E, K x = x 0 • e₀ := fun x ↦ by
    change lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (x 0) = x 0 • e₀
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  have he₀0 : e₀ 0 = 1 := by simp [E, e₀, lp.single_apply]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun z : E ↦ z 0) h0
    simp [he₀0] at h1
  have hKe₀ : K e₀ = e₀ := by rw [hKx e₀, he₀0, one_smul]
  have hKK : ∀ x : E, K (K x) = K x := fun x ↦ by
    rw [hKx (K x), hKx x, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, he₀0, mul_one]
  have hK_range : LinearMap.range (K : E →ₗ[ℝ] E) = Submodule.span ℝ {e₀} := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change K x ∈ Submodule.span ℝ {e₀}
      rw [hKx x]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨e₀, hKe₀⟩
  have hK_cpt : IsCompactOperator K := by
    have hfin : FiniteDimensional ℝ (LinearMap.range (K : E →ₗ[ℝ] E)) := by
      rw [hK_range]
      infer_instance
    exact LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hfin)
  have hcov : IsCovariantSequence A Y := fun _ ↦ by
    ext x
    simp only [Y, A, Submodule.mem_comap, LinearMap.mem_ker, coe_coe]
    change K (K x) = 0 ↔ K x = 0
    rw [hKK x]
  have hU_succ : ∀ n : ℕ, discreteTransition A (n + 1) 0 = K := fun n ↦ by
    induction n with
    | zero => simp [A]
    | succ n ih =>
      rw [discreteTransition_succ_left A (Nat.zero_le (n + 1)), ih]
      refine ContinuousLinearMap.ext fun x ↦ ?_
      exact hKK x
  have hreg : IsAlgebraicallyRegular A Y := fun n ↦ by
    cases n with
    | zero =>
      simp only [discreteTransition_self, Y]
      have htop : LinearMap.range (ContinuousLinearMap.id ℝ E : E →ₗ[ℝ] E) = ⊤ :=
        LinearMap.range_eq_top.mpr fun x ↦ ⟨x, rfl⟩
      rw [htop, top_sup_eq]
    | succ n =>
      rw [hU_succ n]
      simp only [Y]
      rw [eq_top_iff]
      intro x _
      refine Submodule.mem_sup.mpr ⟨K x, ⟨x, rfl⟩, x - K x, ?_, add_sub_cancel _ _⟩
      rw [LinearMap.mem_ker]
      change K (x - K x) = 0
      rw [map_sub, hKK x, sub_self]
  have hclosed_ker : IsClosed (LinearMap.ker (K : E →ₗ[ℝ] E) : Set E) :=
    isClosed_singleton.preimage K.continuous
  have hsub : IsSubcompleteSequence Y := fun _ ↦
    Submodule.IsSubcomplete.of_isClosed ℝ hclosed_ker
  have hU10 : IsCompactOperator (discreteTransition A 1 0) := by
    simpa [discreteTransition_succ_self, A] using hK_cpt
  have hcodim : ∀ k : ℕ, Module.finrank ℝ (E ⧸ Y k) = 1 := fun k ↦ by
    have hq := (LinearMap.quotKerEquivRange (K : E →ₗ[ℝ] E)).finrank_eq
    change Module.finrank ℝ (E ⧸ LinearMap.ker (K : E →ₗ[ℝ] E)) = 1
    rw [hq, hK_range, finrank_span_singleton he₀_ne]
  exact ⟨A, Y, not_finiteDimensional_l2, hcov, hreg, hsub, hU10,
    isClosed_of_covariant hcov hreg hsub (Nat.zero_le 1) hU10, hcodim,
    closedComplemented_of_covariant hcov hreg hsub (Nat.zero_le 1) hU10⟩

/-- **Sharpness counterexample on `ℓ²(ℕ, ℝ)` (omitting compactness)**: taking `A n = id` and
`Y n = range diagInvOp` gives a subcomplete, algebraically regular, covariant sequence for which
no transition `discreteTransition A n m` is compact and `Y k` is neither closed nor
topologically complemented in `ℓ²(ℕ, ℝ)`. -/
theorem covariantSequence_l2Real_noncompact_sharp_witness :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ (A : ℕ → E →L[ℝ] E) (Y : ℕ → Submodule ℝ E),
      IsCovariantSequence A Y ∧
      IsAlgebraicallyRegular A Y ∧
      IsSubcompleteSequence Y ∧
      (∀ m n : ℕ, m ≤ n → ¬ IsCompactOperator (discreteTransition A n m)) ∧
      (∀ k : ℕ, ¬ IsClosed (Y k : Set E)) ∧
      (∀ k : ℕ, ¬ (Y k).ClosedComplemented) := by
  intro E
  let A : ℕ → E →L[ℝ] E := fun _ ↦ ContinuousLinearMap.id ℝ E
  let Y : ℕ → Submodule ℝ E :=
    fun _ ↦ LinearMap.range (diagInvOp : E →ₗ[ℝ] E)
  have hU : ∀ m n : ℕ, discreteTransition A n m = ContinuousLinearMap.id ℝ E := by
    intro m n
    rw [discreteTransition_def]
    induction n - m with
    | zero => rfl
    | succ d ih =>
      change (ContinuousLinearMap.id ℝ E).comp (discreteTransitionAux A m d) = _
      rw [ContinuousLinearMap.id_comp, ih]
  have hcov : IsCovariantSequence A Y := fun _ ↦ by
    ext x
    simp [Y, A]
  have hreg : IsAlgebraicallyRegular A Y := fun n ↦ by
    rw [hU 0 n]
    have htop : LinearMap.range (ContinuousLinearMap.id ℝ E : E →ₗ[ℝ] E) = ⊤ :=
      LinearMap.range_eq_top.mpr fun x ↦ ⟨x, rfl⟩
    rw [htop, top_sup_eq]
  have hsub : IsSubcompleteSequence Y := fun _ ↦
    ⟨E, inferInstance, inferInstance, inferInstance, diagInvOp, rfl⟩
  have hnot_cpt : ∀ m n : ℕ, m ≤ n → ¬ IsCompactOperator (discreteTransition A n m) :=
    fun m n _ hK ↦ by
      rw [hU m n] at hK
      exact not_finiteDimensional_l2 (FiniteDimensional.of_isCompactOperator_id hK)
  have hnot_closed : ∀ k : ℕ, ¬ IsClosed (Y k : Set E) := fun _ ↦ not_isClosed_range_diagInvOp
  exact ⟨A, Y, hcov, hreg, hsub, hnot_cpt, hnot_closed,
    fun k hc ↦ hnot_closed k hc.isClosed⟩

end Witnesses

end ContinuousLinearMap

end
