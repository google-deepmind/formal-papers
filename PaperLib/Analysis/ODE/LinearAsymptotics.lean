/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiCone
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Linear ODE Asymptotics, Cone Invariance, and Almost-Periodic Recurrence

This module develops three reusable components of linear ordinary differential equation theory and
cone dynamics on Banach and finite-dimensional complex normed spaces:

1. **Closed convex cone forward invariance of linear ODEs**: for a bounded linear operator
   `A : E →L[𝕜] E` (`𝕜 = ℝ` or `ℂ`) preserving a closed convex cone `P ⊆ E` (or quasipositive
   `A + c • 1` preserving `P`), the operator exponential `NormedSpace.exp (algebraMap ℝ 𝕜 t • A)`
   leaves `P` forward-invariant for all `t ≥ 0`, extending immediately to shifted operators
   `A + algebraMap ℝ 𝕜 α • 1` and differentiable solutions of `x'(t) = A (x t) + α • x t` on
   `[0, ∞)`.
2. **Generalized-eigenspace exponentials and dominant oscillatory asymptotics**: on any complex
   Banach space, `NormedSpace.exp (z • A)` restricts on `ker ((A - μ • 1) ^ (m + 1))` to the exact
   polynomial-exponential formula
   `Complex.exp (μ * z) • ∑ j < m + 1, (z ^ j / j!) • ((A - μ • 1) ^ j) v`. In finite dimension
   over `ℂ`, every nonzero trajectory `t ↦ NormedSpace.exp ((t : ℂ) • A) x₀` admits a dominant
   rate `α : ℝ`, polynomial order `ν : ℕ`, distinct real frequencies `β : Fin k → ℝ` (`k > 0`),
   and linearly independent eigenvectors `w : Fin k → E` with `A (w i) = (α + β i * I) • w i`
   such that `(Real.exp (-α * t) * (t ^ ν)⁻¹) • NormedSpace.exp ((t : ℂ) • A) x₀` is asymptotic as
   `t → +∞` to the nowhere-vanishing oscillatory profile
   `Γ t = ∑ i, Complex.exp (Complex.I * β i * t) • w i`.
3. **Kronecker-torus recurrence, Bohr Cesàro averaging, and cone eigenvector extraction**:
   compactness of the torus `Fin k → Circle` produces arbitrarily large recurrence times along
   which `y (t + T r) → Γ t`, transferring eventual membership in any closed set `P` to all
   `t ∈ ℝ`. When `P` is a proper closed convex cone (`IsProperConvexCone P`) and `Γ 0 ≠ 0`,
   discrete Cesàro averaging with a non-resonant step `τ = π / (1 + ∑ |β i|)` extracts a nonzero
   zero-frequency component in `P`. Combining all three yields a finite-dimensional real
   eigenvector in `P` for every cone-preserving or quasipositive linear flow.
4. **Nontrivial witnesses**: a concrete `2 × 2` Jordan block on `ℂ × ℂ` exhibiting `ν = 1`
   asymptotics and cone invariance, paired with a sharpness witness showing that a purely
   oscillatory mode cannot remain in any proper closed convex cone.

## Main declarations

- `ContinuousLinearMap.exp_smul_mem_of_mapsTo_cone`,
  `ContinuousLinearMap.exp_smul_mem_of_mapsTo_properCone`,
  `ContinuousLinearMap.exp_smul_add_smul_one_eq`,
  `ContinuousLinearMap.real_exp_smul_exp_mem_of_mapsTo_cone`,
  `ContinuousLinearMap.exp_smul_add_smul_one_mem_of_mapsTo_cone`,
  `ContinuousLinearMap.exp_smul_mem_of_mapsTo_add_smul_one_cone`,
  `ContinuousLinearMap.mem_cone_of_hasDerivWithinAt_add_smul`,
  `ContinuousLinearMap.mem_cone_of_hasDerivAt_add_smul`: closed convex cone forward invariance for
  operator exponentials and linear ODE solutions.
- `ContinuousLinearMap.exp_smul_apply_of_sub_smul_pow_apply_eq_zero`,
  `ContinuousLinearMap.exp_smul_apply_of_mem_genEigenspace`,
  `ContinuousLinearMap.hasDerivAt_sum_exp_I_smul_eigenvector`,
  `ContinuousLinearMap.exists_dominant_oscillatory_asymptotic`: exact generalized-eigenspace
  exponential expansion, oscillatory profile ODE, and finite-dimensional dominant oscillatory
  asymptotic expansion.
- `ODE.sum_exp_I_smul_ne_zero`, `ODE.exists_nat_tendsto_exp_I_mul_one`,
  `ODE.exists_tendsto_profile_of_asymptotic`, `ODE.forall_profile_mem_of_asymptotic`,
  `ODE.exists_zero_freq_and_mem_cone_of_profile_mem_cone`,
  `ODE.exists_zero_freq_and_mem_cone_of_profile_mem_cone_of_injective`: Kronecker-torus
  recurrence, closed-set asymptotic transfer, and Bohr Cesàro zero-frequency cone extraction.
- `ContinuousLinearMap.exists_real_eigenvector_mem_cone_of_exp_mem`,
  `ContinuousLinearMap.exists_real_eigenvector_mem_cone_of_mapsTo_add_smul_one`,
  `ContinuousLinearMap.exists_real_eigenvector_mem_cone_of_mapsTo`: finite-dimensional real
  eigenvector extraction in a proper closed convex cone.
- `ODE.exists_jordan_asymptotic_and_cone_witness`,
  `ODE.not_forall_exp_I_mem_properConvexCone`: nontrivial Jordan-block and sharpness witnesses.
-/

@[expose] public section

open Filter Finset NormedSpace Set Topology

/-! ### Closed Convex Cone Forward Invariance of Linear ODEs -/

namespace ContinuousLinearMap

section ConeInvariance

private lemma cone_add_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    (hP_conv : Convex ℝ P) (hP_smul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ P, c • x ∈ P) {x y : E}
    (hx : x ∈ P) (hy : y ∈ P) : x + y ∈ P := by
  have hmid : (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y ∈ P :=
    hP_conv hx hy (by positivity) (by positivity) (by ring)
  have hscale := hP_smul 2 (by norm_num) _ hmid
  rwa [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, one_smul] at hscale

private lemma cone_sum_mem {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    (hP_conv : Convex ℝ P) (hP_zero : (0 : E) ∈ P)
    (hP_smul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ P, c • x ∈ P) (s : Finset ι) {f : ι → E}
    (hf : ∀ i ∈ s, f i ∈ P) : ∑ i ∈ s, f i ∈ P := by
  classical
  exact Finset.sum_induction f (fun x ↦ x ∈ P)
    (fun _ _ hx hy ↦ cone_add_mem hP_conv hP_smul hx hy) hP_zero hf

private lemma pow_apply_mem_of_mapsTo {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {A : E →L[𝕜] E} {P : Set E} (hA : Set.MapsTo A P P) :
    ∀ (n : ℕ) {x : E}, x ∈ P → (A ^ n) x ∈ P
  | 0, _, hx => by simpa using hx
  | n + 1, x, hx => by
    rw [pow_succ', mul_apply_eq_comp]
    exact hA (pow_apply_mem_of_mapsTo hA n hx)

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-- If a bounded linear operator `A : E →L[𝕜] E` (`𝕜 = ℝ` or `ℂ`) on a Banach space `E` maps a
closed convex cone `P ⊆ E` into itself, then `exp (t • A)` maps `P` into itself for every
`t ≥ 0`. -/
theorem exp_smul_mem_of_mapsTo_cone (A : E →L[𝕜] E) {P : Set E}
    (hP_closed : IsClosed P) (hP_conv : Convex ℝ P) (hP_zero : (0 : E) ∈ P)
    (hP_smul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ P, c • x ∈ P)
    (hA : Set.MapsTo A P P) {t : ℝ} (ht : 0 ≤ t) {x₀ : E} (hx₀ : x₀ ∈ P) :
    NormedSpace.exp (algebraMap ℝ 𝕜 t • A) x₀ ∈ P := by
  have hsum : HasSum
      (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * t ^ n) • (A ^ n) x₀)
      (NormedSpace.exp (algebraMap ℝ 𝕜 t • A) x₀) := by
    have hop := (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) (algebraMap ℝ 𝕜 t • A)).mapL
      (ContinuousLinearMap.apply 𝕜 E x₀)
    refine hop.congr_fun fun n ↦ ?_
    simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_pow, smul_smul]
    rw [← algebraMap_smul 𝕜 ((n.factorial : ℝ)⁻¹ * t ^ n)]
    simp [map_mul, map_inv₀, map_natCast, map_pow]
  have hmem : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n.factorial : ℝ)⁻¹ * t ^ n) • (A ^ n) x₀ ∈ P :=
    fun N ↦ cone_sum_mem hP_conv hP_zero hP_smul _ fun n _ ↦
      hP_smul _ (by positivity) _ (pow_apply_mem_of_mapsTo hA n hx₀)
  exact hP_closed.mem_of_tendsto hsum.tendsto_sum_nat (Eventually.of_forall hmem)

/-- Convenience specialization of `ContinuousLinearMap.exp_smul_mem_of_mapsTo_cone` for a proper
closed convex cone `IsProperConvexCone P`. -/
theorem exp_smul_mem_of_mapsTo_properCone (A : E →L[𝕜] E) {P : Set E}
    (hP : IsProperConvexCone P) (hA : Set.MapsTo A P P) {t : ℝ} (ht : 0 ≤ t) {x₀ : E}
    (hx₀ : x₀ ∈ P) :
    NormedSpace.exp (algebraMap ℝ 𝕜 t • A) x₀ ∈ P :=
  exp_smul_mem_of_mapsTo_cone A hP.isClosed hP.convex hP.zero_mem
    (fun _ hc _ hx ↦ hP.smul_mem hc hx) hA ht hx₀

/-- Shifting a bounded linear operator `A : E →L[𝕜] E` by a real scalar multiple `α • 1` multiplies
its exponential flow `exp (t • A)` by the scalar factor `Real.exp (α * t)`. -/
theorem exp_smul_add_smul_one_eq (A : E →L[𝕜] E) (α t : ℝ) (x : E) :
    NormedSpace.exp (algebraMap ℝ 𝕜 t • (A + algebraMap ℝ 𝕜 α • (1 : E →L[𝕜] E))) x =
      Real.exp (α * t) • NormedSpace.exp (algebraMap ℝ 𝕜 t • A) x := by
  let +nondep : NormedAlgebra ℚ (E →L[𝕜] E) := .restrictScalars ℚ 𝕜 _
  have hsplit : algebraMap ℝ 𝕜 t • (A + algebraMap ℝ 𝕜 α • (1 : E →L[𝕜] E)) =
      algebraMap ℝ 𝕜 (α * t) • (1 : E →L[𝕜] E) + algebraMap ℝ 𝕜 t • A := by
    rw [smul_add, smul_smul, map_mul, mul_comm (algebraMap ℝ 𝕜 α), add_comm]
  have hcomm : Commute (algebraMap ℝ 𝕜 (α * t) • (1 : E →L[𝕜] E)) (algebraMap ℝ 𝕜 t • A) :=
    ((Commute.one_left _).smul_left _).smul_right _
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm, mul_apply_eq_comp]
  have heig : (algebraMap ℝ 𝕜 (α * t) • (1 : E →L[𝕜] E))
      (NormedSpace.exp (algebraMap ℝ 𝕜 t • A) x) =
      algebraMap ℝ 𝕜 (α * t) • NormedSpace.exp (algebraMap ℝ 𝕜 t • A) x := by simp
  rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ heig]
  have hexp : NormedSpace.exp (algebraMap ℝ 𝕜 (α * t)) = algebraMap ℝ 𝕜 (Real.exp (α * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.map_exp (algebraMap ℝ 𝕜) (RCLike.continuous_ofReal) (α * t)).symm
  rw [hexp, algebraMap_smul]

/-- For a bounded linear operator `A : E →L[𝕜] E` preserving a closed convex cone `P ⊆ E`, any
`α : ℝ`, `t ≥ 0`, and `x₀ ∈ P`, the scaled orbit `Real.exp (α * t) • exp (t • A) x₀` remains
in `P`. -/
theorem real_exp_smul_exp_mem_of_mapsTo_cone (A : E →L[𝕜] E) {P : Set E}
    (hP_closed : IsClosed P) (hP_conv : Convex ℝ P) (hP_zero : (0 : E) ∈ P)
    (hP_smul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ P, c • x ∈ P)
    (hA : Set.MapsTo A P P) (α : ℝ) {t : ℝ} (ht : 0 ≤ t) {x₀ : E} (hx₀ : x₀ ∈ P) :
    Real.exp (α * t) • NormedSpace.exp (algebraMap ℝ 𝕜 t • A) x₀ ∈ P :=
  hP_smul _ (Real.exp_nonneg _) _
    (exp_smul_mem_of_mapsTo_cone A hP_closed hP_conv hP_zero hP_smul hA ht hx₀)

/-- If `A : E →L[𝕜] E` preserves a closed convex cone `P ⊆ E`, then for any shift `α : ℝ` and any
`t ≥ 0`, `exp (t • (A + α • 1))` preserves `P`. -/
theorem exp_smul_add_smul_one_mem_of_mapsTo_cone (A : E →L[𝕜] E) {P : Set E}
    (hP_closed : IsClosed P) (hP_conv : Convex ℝ P) (hP_zero : (0 : E) ∈ P)
    (hP_smul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ P, c • x ∈ P)
    (hA : Set.MapsTo A P P) (α : ℝ) {t : ℝ} (ht : 0 ≤ t) {x₀ : E} (hx₀ : x₀ ∈ P) :
    NormedSpace.exp (algebraMap ℝ 𝕜 t • (A + algebraMap ℝ 𝕜 α • (1 : E →L[𝕜] E))) x₀ ∈ P := by
  rw [exp_smul_add_smul_one_eq]
  exact real_exp_smul_exp_mem_of_mapsTo_cone A hP_closed hP_conv hP_zero hP_smul hA α ht hx₀

/-- Quasipositive (Metzler) cone invariance: if `A + c • 1` maps a closed convex cone `P ⊆ E` into
itself for some `c : ℝ`, then `exp (t • A)` leaves `P` forward-invariant for all `t ≥ 0`. -/
theorem exp_smul_mem_of_mapsTo_add_smul_one_cone (A : E →L[𝕜] E) {P : Set E}
    (hP_closed : IsClosed P) (hP_conv : Convex ℝ P) (hP_zero : (0 : E) ∈ P)
    (hP_smul : ∀ r : ℝ, 0 ≤ r → ∀ x ∈ P, r • x ∈ P)
    {c : ℝ} (hAc : Set.MapsTo (A + algebraMap ℝ 𝕜 c • (1 : E →L[𝕜] E)) P P)
    {t : ℝ} (ht : 0 ≤ t) {x₀ : E} (hx₀ : x₀ ∈ P) :
    NormedSpace.exp (algebraMap ℝ 𝕜 t • A) x₀ ∈ P := by
  have h := exp_smul_add_smul_one_mem_of_mapsTo_cone (A + algebraMap ℝ 𝕜 c • (1 : E →L[𝕜] E))
    hP_closed hP_conv hP_zero hP_smul hAc (-c) ht hx₀
  have hEq : A + algebraMap ℝ 𝕜 c • (1 : E →L[𝕜] E) +
      algebraMap ℝ 𝕜 (-c) • (1 : E →L[𝕜] E) = A := by
    rw [map_neg, neg_smul, add_assoc, add_neg_cancel, add_zero]
  rwa [hEq] at h

private lemma exp_restrictScalars_eq (B : E →L[𝕜] E) (t : ℝ) (x : E) :
    NormedSpace.exp (t • B.restrictScalars ℝ) x = NormedSpace.exp (algebraMap ℝ 𝕜 t • B) x := by
  have hpow : ∀ n : ℕ, ((B.restrictScalars ℝ) ^ n) x = (B ^ n) x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      rfl
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • B.restrictScalars ℝ)).mapL
    (ContinuousLinearMap.apply ℝ E x)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) (algebraMap ℝ 𝕜 t • B)).mapL
    (ContinuousLinearMap.apply 𝕜 E x)
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_pow, smul_smul, hpow]
  rw [← algebraMap_smul 𝕜 ((n.factorial : ℝ)⁻¹ * t ^ n)]
  simp [map_mul, map_inv₀, map_natCast, map_pow]

/-- Forward cone invariance for right-differentiable solutions of `x'(t) = A (x t) + α • x t` on
`[0, ∞)` when `A : E →L[𝕜] E` preserves a closed convex cone `P ⊆ E`. -/
theorem mem_cone_of_hasDerivWithinAt_add_smul (A : E →L[𝕜] E) {P : Set E}
    (hP_closed : IsClosed P) (hP_conv : Convex ℝ P) (hP_zero : (0 : E) ∈ P)
    (hP_smul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ P, c • x ∈ P)
    (hA : Set.MapsTo A P P) (α : ℝ) {x : ℝ → E}
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (A (x t) + α • x t) (Set.Ici t) t)
    (hx₀ : x 0 ∈ P) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ P := by
  let B : E →L[𝕜] E := A + algebraMap ℝ 𝕜 α • (1 : E →L[𝕜] E)
  have hderivB : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x ((B.restrictScalars ℝ) (x s)) (Set.Ici s) s := by
    intro s hs
    have hEq : (B.restrictScalars ℝ) (x s) = A (x s) + α • x s := by
      simp [B, algebraMap_smul]
    rw [hEq]
    exact hx_deriv s hs
  rw [ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hx_cont hderivB ht,
    exp_restrictScalars_eq B t (x 0)]
  exact exp_smul_add_smul_one_mem_of_mapsTo_cone A hP_closed hP_conv hP_zero hP_smul hA α ht hx₀

/-- Forward cone invariance for differentiable solutions of `x'(t) = A (x t) + α • x t` on
`[0, ∞)` when `A : E →L[𝕜] E` preserves a closed convex cone `P ⊆ E`. -/
theorem mem_cone_of_hasDerivAt_add_smul (A : E →L[𝕜] E) {P : Set E}
    (hP_closed : IsClosed P) (hP_conv : Convex ℝ P) (hP_zero : (0 : E) ∈ P)
    (hP_smul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ P, c • x ∈ P)
    (hA : Set.MapsTo A P P) (α : ℝ) {x : ℝ → E}
    (hx_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (A (x t) + α • x t) t)
    (hx₀ : x 0 ∈ P) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ P :=
  mem_cone_of_hasDerivWithinAt_add_smul A hP_closed hP_conv hP_zero hP_smul hA α
    (fun s hs ↦ (hx_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hx_deriv s hs).hasDerivWithinAt) hx₀ ht

end ConeInvariance

/-! ### Generalized-Eigenspace Exponentials and Dominant Oscillatory Asymptotics -/

section ComplexAsymptotics

private lemma toLinearMap_sub_smul_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (μ : ℂ) :
    ∀ n : ℕ, ((A - μ • (1 : E →L[ℂ] E)) ^ n).toLinearMap =
      (A.toLinearMap - μ • (1 : Module.End ℂ E)) ^ n
  | 0 => by ext; simp
  | n + 1 => by
    rw [pow_succ', pow_succ', ContinuousLinearMap.toLinearMap_mul, toLinearMap_sub_smul_pow A μ n]
    rfl

/-- Exact polynomial-exponential formula for `exp (z • A)` applied to a generalized eigenvector
annihilated by `(A - μ • 1) ^ (m + 1)` on any complex Banach space. -/
theorem exp_smul_apply_of_sub_smul_pow_apply_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (A : E →L[ℂ] E) {μ : ℂ} {m : ℕ} {v : E}
    (hv : ((A - μ • (1 : E →L[ℂ] E)) ^ (m + 1)) v = 0) (z : ℂ) :
    NormedSpace.exp (z • A) v =
      Complex.exp (μ * z) •
        ∑ j ∈ Finset.range (m + 1),
          (z ^ j / (j.factorial : ℂ)) • (((A - μ • (1 : E →L[ℂ] E)) ^ j) v) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  let N : E →L[ℂ] E := A - μ • (1 : E →L[ℂ] E)
  have hsplit : z • A = (μ * z) • (1 : E →L[ℂ] E) + z • N := by
    simp only [N, smul_sub, smul_smul, mul_comm μ z, add_sub_cancel]
  have hcomm : Commute ((μ * z) • (1 : E →L[ℂ] E)) (z • N) :=
    ((Commute.one_left _).smul_left _).smul_right _
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm, mul_apply_eq_comp]
  have heig : ((μ * z) • (1 : E →L[ℂ] E)) (NormedSpace.exp (z • N) v) =
      (μ * z) • NormedSpace.exp (z • N) v := by simp
  rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ heig, ← Complex.exp_eq_exp_ℂ]
  congr 1
  have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • N)).mapL
    (ContinuousLinearMap.apply ℂ E v)
  have hfin : HasSum
      (fun j : ℕ ↦ ((j.factorial : ℂ)⁻¹ • (z • N) ^ j) v)
      (∑ j ∈ Finset.range (m + 1), (z ^ j / (j.factorial : ℂ)) • ((N ^ j) v)) := by
    have h0 : HasSum (fun j : ℕ ↦ ((j.factorial : ℂ)⁻¹ • (z • N) ^ j) v)
        (∑ j ∈ Finset.range (m + 1), ((j.factorial : ℂ)⁻¹ • (z • N) ^ j) v) :=
      hasSum_sum_of_ne_finset_zero fun j hj ↦ by
        have hle : m + 1 ≤ j := by simpa [Finset.mem_range] using hj
        have hsub : (N ^ j) v = 0 := by
          rw [← Nat.sub_add_cancel hle, pow_add, mul_apply_eq_comp, hv, map_zero]
        simp [smul_pow, hsub]
    have hsumEq : ∑ j ∈ Finset.range (m + 1), ((j.factorial : ℂ)⁻¹ • (z • N) ^ j) v =
        ∑ j ∈ Finset.range (m + 1), (z ^ j / (j.factorial : ℂ)) • ((N ^ j) v) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [smul_pow, smul_smul, div_eq_inv_mul]
    rwa [← hsumEq]
  exact hsum.unique hfin

/-- Exact polynomial-exponential formula for `exp ((t : ℂ) • A)` on a finite-order generalized
eigenspace `Module.End.genEigenspace A.toLinearMap μ (m + 1)`. -/
theorem exp_smul_apply_of_mem_genEigenspace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (A : E →L[ℂ] E) {μ : ℂ} {m : ℕ} {v : E}
    (hv : v ∈ Module.End.genEigenspace A.toLinearMap μ (m + 1)) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • A) v =
      Complex.exp (μ * (t : ℂ)) •
        ∑ j ∈ Finset.range (m + 1),
          ((t : ℂ) ^ j / (j.factorial : ℂ)) • (((A - μ • (1 : E →L[ℂ] E)) ^ j) v) := by
  have hv' : ((A - μ • (1 : E →L[ℂ] E)) ^ (m + 1)) v = 0 := by
    have hv_nat : v ∈ Module.End.genEigenspace A.toLinearMap μ ↑(m + 1) := by
      rwa [Nat.cast_add, Nat.cast_one]
    have hmem := Module.End.mem_genEigenspace_nat.mp hv_nat
    rw [LinearMap.mem_ker, ← toLinearMap_sub_smul_pow A μ (m + 1)] at hmem
    exact hmem
  exact exp_smul_apply_of_sub_smul_pow_apply_eq_zero A hv' (t : ℂ)

/-- An oscillatory eigenmode superposition `Γ(t) = ∑ i, exp (i βᵢ t) • wᵢ` with eigenvectors
`A wᵢ = (α + i βᵢ) wᵢ` satisfies the shifted linear ODE `Γ'(t) = A (Γ(t)) - α • Γ(t)` for all
`t ∈ ℝ`. -/
theorem hasDerivAt_sum_exp_I_smul_eigenvector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) {α : ℝ} {k : ℕ} {β : Fin k → ℝ} {w : Fin k → E}
    (hw : ∀ i : Fin k, A (w i) = ((α : ℂ) + (β i : ℂ) * Complex.I) • w i) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ∑ i : Fin k, Complex.exp (Complex.I * (β i : ℂ) * (s : ℂ)) • w i)
      (A (∑ i : Fin k, Complex.exp (Complex.I * (β i : ℂ) * (t : ℂ)) • w i) -
        (α : ℂ) • ∑ i : Fin k, Complex.exp (Complex.I * (β i : ℂ) * (t : ℂ)) • w i)
      t := by
  have hterm : ∀ i : Fin k,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (β i : ℂ) * (s : ℂ)) • w i)
        ((Complex.exp (Complex.I * (β i : ℂ) * (t : ℂ)) * (Complex.I * (β i : ℂ))) • w i) t := by
    intro i
    have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (β i : ℂ) * (s : ℂ))
        (Complex.I * (β i : ℂ)) t := by
      simpa using hofReal.const_mul (Complex.I * (β i : ℂ))
    exact hlin.cexp.smul_const (w i)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  refine hsum.congr_deriv ?_
  rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hw i, smul_smul, smul_smul, ← sub_smul]
  congr 1
  ring

private lemma tendsto_real_pow_mul_exp_neg_mul_zero {c : ℝ} (hc : 0 < c) (j : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ j * Real.exp (-c * t)) atTop (𝓝 0) := by
  have hcomp : Tendsto (fun t : ℝ ↦ (c * t) ^ j * Real.exp (-(c * t))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp (tendsto_id.const_mul_atTop hc)
  have hscaled := hcomp.const_mul (c ^ j)⁻¹
  rw [mul_zero] at hscaled
  refine hscaled.congr fun t ↦ ?_
  rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero j hc.ne'), one_mul, neg_mul]

private lemma tendsto_term_lt_re_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : ℝ} {μ : ℂ} (hre : μ.re < α) (ν j : ℕ) (u : E) :
    Tendsto (fun t : ℝ ↦
      ((Real.exp (-α * t) * (t ^ ν)⁻¹ : ℝ) : ℂ) •
        (Complex.exp (μ * (t : ℂ)) • (((t : ℂ) ^ j / (j.factorial : ℂ)) • u)))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ᶠ t : ℝ in atTop,
      ‖((Real.exp (-α * t) * (t ^ ν)⁻¹ : ℝ) : ℂ) •
          (Complex.exp (μ * (t : ℂ)) • (((t : ℂ) ^ j / (j.factorial : ℂ)) • u))‖ ≤
        (‖u‖ / (j.factorial : ℝ)) * (t ^ j * Real.exp (-(α - μ.re) * t)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 ≤ t := by linarith
    have hinv : (t ^ ν)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ht)
    have hre_mul : (μ * (t : ℂ)).re = μ.re * t := by simp
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ Real.exp (-α * t) * (t ^ ν)⁻¹), Complex.norm_exp, hre_mul, norm_div, norm_pow,
      Complex.norm_natCast, abs_of_nonneg ht0]
    have hexp : Real.exp (-α * t) * Real.exp (μ.re * t) = Real.exp (-(α - μ.re) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp (-α * t) * (t ^ ν)⁻¹ * (Real.exp (μ.re * t) * (t ^ j / (j.factorial : ℝ) * ‖u‖))
        = (t ^ ν)⁻¹ * ((‖u‖ / (j.factorial : ℝ)) * (t ^ j * (Real.exp (-α * t) *
            Real.exp (μ.re * t)))) := by ring
      _ = (t ^ ν)⁻¹ * ((‖u‖ / (j.factorial : ℝ)) * (t ^ j * Real.exp (-(α - μ.re) * t))) := by
          rw [hexp]
      _ ≤ 1 * ((‖u‖ / (j.factorial : ℝ)) * (t ^ j * Real.exp (-(α - μ.re) * t))) := by gcongr
      _ = (‖u‖ / (j.factorial : ℝ)) * (t ^ j * Real.exp (-(α - μ.re) * t)) := one_mul _
  have hlim : Tendsto
      (fun t : ℝ ↦ (‖u‖ / (j.factorial : ℝ)) * (t ^ j * Real.exp (-(α - μ.re) * t)))
      atTop (𝓝 0) := by
    simpa using (tendsto_real_pow_mul_exp_neg_mul_zero (sub_pos.mpr hre) j).const_mul
      (‖u‖ / (j.factorial : ℝ))
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim

private lemma tendsto_term_eq_re_lt_deg_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : ℝ} {μ : ℂ} (hre : μ.re = α) {ν j : ℕ} (hj : j < ν) (u : E) :
    Tendsto (fun t : ℝ ↦
      ((Real.exp (-α * t) * (t ^ ν)⁻¹ : ℝ) : ℂ) •
        (Complex.exp (μ * (t : ℂ)) • (((t : ℂ) ^ j / (j.factorial : ℂ)) • u)))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ᶠ t : ℝ in atTop,
      ‖((Real.exp (-α * t) * (t ^ ν)⁻¹ : ℝ) : ℂ) •
          (Complex.exp (μ * (t : ℂ)) • (((t : ℂ) ^ j / (j.factorial : ℂ)) • u))‖ =
        (‖u‖ / (j.factorial : ℝ)) * (t ^ (ν - j))⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht0 : 0 ≤ t := ht.le
    have hre_mul : (μ * (t : ℂ)).re = α * t := by simp [hre]
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ Real.exp (-α * t) * (t ^ ν)⁻¹), Complex.norm_exp, hre_mul, norm_div, norm_pow,
      Complex.norm_natCast, abs_of_nonneg ht0]
    have hexp : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    have hpow : (t ^ ν)⁻¹ * t ^ j = (t ^ (ν - j))⁻¹ := by
      conv_lhs =>
        rw [(Nat.sub_add_cancel hj.le).symm, pow_add, mul_inv, mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero j ht.ne'), mul_one]
    calc
      Real.exp (-α * t) * (t ^ ν)⁻¹ * (Real.exp (α * t) * (t ^ j / (j.factorial : ℝ) * ‖u‖))
        = (Real.exp (-α * t) * Real.exp (α * t)) * ((t ^ ν)⁻¹ * t ^ j) *
            (‖u‖ / (j.factorial : ℝ)) := by ring
      _ = (‖u‖ / (j.factorial : ℝ)) * (t ^ (ν - j))⁻¹ := by rw [hexp, hpow]; ring
  have hpow_lim : Tendsto (fun t : ℝ ↦ (t ^ (ν - j))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hj))
  have hlim : Tendsto (fun t : ℝ ↦ (‖u‖ / (j.factorial : ℝ)) * (t ^ (ν - j))⁻¹) atTop (𝓝 0) := by
    simpa using hpow_lim.const_mul (‖u‖ / (j.factorial : ℝ))
  exact hlim.congr' (hbound.mono fun _ h ↦ h.symm)

private lemma dominant_term_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : ℝ} {μ : ℂ} (hre : μ.re = α) (ν : ℕ) (u : E) {t : ℝ} (ht : t ≠ 0) :
    ((Real.exp (-α * t) * (t ^ ν)⁻¹ : ℝ) : ℂ) •
        (Complex.exp (μ * (t : ℂ)) • (((t : ℂ) ^ ν / (ν.factorial : ℂ)) • u)) =
      Complex.exp (Complex.I * (μ.im : ℂ) * (t : ℂ)) • (((ν.factorial : ℂ)⁻¹) • u) := by
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  have hμ : μ * (t : ℂ) = ((α : ℂ) * (t : ℂ)) + Complex.I * (μ.im : ℂ) * (t : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im μ, hre]
    ring
  rw [hμ, Complex.exp_add]
  have hexp : Complex.exp (-(α : ℂ) * (t : ℂ)) * Complex.exp ((α : ℂ) * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  have ht' : (t : ℂ) ^ ν ≠ 0 := pow_ne_zero ν (Complex.ofReal_ne_zero.mpr ht)
  push_cast
  calc
    Complex.exp (-(α : ℂ) * (t : ℂ)) * ((t : ℂ) ^ ν)⁻¹ *
        (Complex.exp ((α : ℂ) * (t : ℂ)) * Complex.exp (Complex.I * (μ.im : ℂ) * (t : ℂ))) *
        ((t : ℂ) ^ ν / (ν.factorial : ℂ))
      = (Complex.exp (-(α : ℂ) * (t : ℂ)) * Complex.exp ((α : ℂ) * (t : ℂ))) *
          (((t : ℂ) ^ ν)⁻¹ * (t : ℂ) ^ ν) *
          (Complex.exp (Complex.I * (μ.im : ℂ) * (t : ℂ)) * (ν.factorial : ℂ)⁻¹) := by ring
    _ = Complex.exp (Complex.I * (μ.im : ℂ) * (t : ℂ)) * (ν.factorial : ℂ)⁻¹ := by
        rw [hexp, inv_mul_cancel₀ ht', one_mul, one_mul]

private lemma tendsto_genEigenComponent_sub_dominant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (A : E →L[ℂ] E) {α : ℝ} {ν : ℕ} {μ : ℂ} {d : ℕ} {v : E}
    (hd_zero : ((A - μ • (1 : E →L[ℂ] E)) ^ (d + 1)) v = 0)
    (hre_le : μ.re ≤ α) (hd_le : μ.re = α → d ≤ ν) :
    Tendsto
      (fun t : ℝ ↦
        ((Real.exp (-α * t) * (t ^ ν)⁻¹ : ℝ) : ℂ) • NormedSpace.exp ((t : ℂ) • A) v -
          if μ.re = α ∧ d = ν then
            Complex.exp (Complex.I * (μ.im : ℂ) * (t : ℂ)) •
              (((ν.factorial : ℂ)⁻¹) • (((A - μ • (1 : E →L[ℂ] E)) ^ ν) v))
          else 0)
      atTop (𝓝 0) := by
  have hexp : ∀ t : ℝ,
      ((Real.exp (-α * t) * (t ^ ν)⁻¹ : ℝ) : ℂ) • NormedSpace.exp ((t : ℂ) • A) v =
        ∑ j ∈ Finset.range (d + 1),
          ((Real.exp (-α * t) * (t ^ ν)⁻¹ : ℝ) : ℂ) • (Complex.exp (μ * (t : ℂ)) •
            (((t : ℂ) ^ j / (j.factorial : ℂ)) • (((A - μ • (1 : E →L[ℂ] E)) ^ j) v))) := by
    intro t
    rw [exp_smul_apply_of_sub_smul_pow_apply_eq_zero A hd_zero (t : ℂ),
      Finset.smul_sum, Finset.smul_sum]
  by_cases hdom : μ.re = α ∧ d = ν
  · rcases hdom with ⟨hre, hdν⟩
    have hsub : ∀ᶠ t : ℝ in atTop,
        ((Real.exp (-α * t) * (t ^ ν)⁻¹ : ℝ) : ℂ) • NormedSpace.exp ((t : ℂ) • A) v -
            (if μ.re = α ∧ d = ν then
              Complex.exp (Complex.I * (μ.im : ℂ) * (t : ℂ)) •
                (((ν.factorial : ℂ)⁻¹) • (((A - μ • (1 : E →L[ℂ] E)) ^ ν) v))
            else 0) =
          ∑ j ∈ Finset.range ν,
            ((Real.exp (-α * t) * (t ^ ν)⁻¹ : ℝ) : ℂ) • (Complex.exp (μ * (t : ℂ)) •
              (((t : ℂ) ^ j / (j.factorial : ℂ)) • (((A - μ • (1 : E →L[ℂ] E)) ^ j) v))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [hexp t, hdν, Finset.sum_range_succ, dominant_term_eq hre ν _ ht.ne']
      simp only [hre, and_self, ↓reduceIte, add_sub_cancel_right]
    have hlim : Tendsto
        (fun t : ℝ ↦ ∑ j ∈ Finset.range ν,
          ((Real.exp (-α * t) * (t ^ ν)⁻¹ : ℝ) : ℂ) • (Complex.exp (μ * (t : ℂ)) •
            (((t : ℂ) ^ j / (j.factorial : ℂ)) • (((A - μ • (1 : E →L[ℂ] E)) ^ j) v))))
        atTop (𝓝 0) := by
      have hsum := tendsto_finsetSum (Finset.range ν) fun j hj ↦
        tendsto_term_eq_re_lt_deg_zero hre (Finset.mem_range.mp hj)
          (((A - μ • (1 : E →L[ℂ] E)) ^ j) v)
      rwa [Finset.sum_const_zero] at hsum
    exact hlim.congr' (hsub.mono fun _ h ↦ h.symm)
  · simp only [hdom, ↓reduceIte, sub_zero]
    have hlim : Tendsto
        (fun t : ℝ ↦ ∑ j ∈ Finset.range (d + 1),
          ((Real.exp (-α * t) * (t ^ ν)⁻¹ : ℝ) : ℂ) • (Complex.exp (μ * (t : ℂ)) •
            (((t : ℂ) ^ j / (j.factorial : ℂ)) • (((A - μ • (1 : E →L[ℂ] E)) ^ j) v))))
        atTop (𝓝 0) := by
      have hsum := tendsto_finsetSum (Finset.range (d + 1)) fun j hj ↦ by
        by_cases hre : μ.re = α
        · have hd_lt : d < ν := lt_of_le_of_ne (hd_le hre) fun hEq ↦ hdom ⟨hre, hEq⟩
          exact tendsto_term_eq_re_lt_deg_zero hre (lt_of_lt_of_le (Finset.mem_range.mp hj) hd_lt)
            (((A - μ • (1 : E →L[ℂ] E)) ^ j) v)
        · exact tendsto_term_lt_re_zero (lt_of_le_of_ne hre_le hre) ν j
            (((A - μ • (1 : E →L[ℂ] E)) ^ j) v)
      rwa [Finset.sum_const_zero] at hsum
    exact hlim.congr fun t ↦ (hexp t).symm

/-- **Dominant oscillatory asymptotic expansion for finite-dimensional complex linear ODEs.**
For any bounded operator `A : E →L[ℂ] E` on a finite-dimensional complex normed space `E` and any
nonzero initial state `x₀ ≠ 0`, there exist a dominant real growth rate `α`, a polynomial degree
`ν`, a positive number `k` of distinct real frequencies `β : Fin k → ℝ`, and `ℂ`-linearly
independent nonzero eigenvectors `w : Fin k → E` with `A (w i) = (α + i βᵢ) • w i` such that
`(Real.exp (-α * t) * (t ^ ν)⁻¹) • exp ((t : ℂ) • A) x₀` is asymptotic to
`∑ i, exp (i βᵢ t) • w i` as `t → +∞`. -/
theorem exists_dominant_oscillatory_asymptotic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (A : E →L[ℂ] E) {x₀ : E} (hx₀ : x₀ ≠ 0) :
    ∃ (α : ℝ) (ν k : ℕ) (β : Fin k → ℝ) (w : Fin k → E),
      0 < k ∧ Function.Injective β ∧ (∀ i, w i ≠ 0) ∧
      (∀ i, A (w i) = ((α : ℂ) + (β i : ℂ) * Complex.I) • w i) ∧
      LinearIndependent ℂ w ∧
      Tendsto
        (fun t : ℝ ↦
          (Real.exp (-α * t) * (t ^ ν)⁻¹) • NormedSpace.exp ((t : ℂ) • A) x₀ -
            ∑ i : Fin k, Complex.exp (Complex.I * (β i : ℂ) * (t : ℂ)) • w i)
        atTop (𝓝 0) := by
  classical
  have := FiniteDimensional.completeSpace ℂ E
  have hmem_top : x₀ ∈ ⨆ μ : ℂ, Module.End.maxGenEigenspace A.toLinearMap μ := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top A.toLinearMap]
    trivial
  obtain ⟨f, hf_mem, hf_sum⟩ := (Submodule.mem_iSup_iff_exists_finsupp
    (fun μ : ℂ ↦ Module.End.maxGenEigenspace A.toLinearMap μ) x₀).mp hmem_top
  let s : Finset ℂ := f.support
  have hs_sum : ∑ μ ∈ s, f μ = x₀ := by simpa [s, Finsupp.sum] using hf_sum
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hs_sum
    exact hx₀ hs_sum.symm
  have hnilp : ∀ μ ∈ s, ∃ m : ℕ, ((A - μ • (1 : E →L[ℂ] E)) ^ (m + 1)) (f μ) = 0 := by
    intro μ hμ
    obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace A.toLinearMap μ (f μ)).mp (hf_mem μ)
    rw [← toLinearMap_sub_smul_pow A μ n] at hn
    cases n with
    | zero =>
      simp only [pow_zero] at hn
      exact absurd hn (Finsupp.mem_support_iff.mp hμ)
    | succ m => exact ⟨m, hn⟩
  let d : ℂ → ℕ := fun μ ↦ if h : μ ∈ s then Nat.find (hnilp μ h) else 0
  have hd_zero : ∀ μ ∈ s, ((A - μ • (1 : E →L[ℂ] E)) ^ (d μ + 1)) (f μ) = 0 := fun μ hμ ↦ by
    simpa [d, hμ] using Nat.find_spec (hnilp μ hμ)
  have hd_ne : ∀ μ ∈ s, ((A - μ • (1 : E →L[ℂ] E)) ^ (d μ)) (f μ) ≠ 0 := by
    intro μ hμ
    simp only [d, hμ, ↓reduceDIte]
    cases hm : Nat.find (hnilp μ hμ) with
    | zero => simpa using Finsupp.mem_support_iff.mp hμ
    | succ m => exact Nat.find_min (hnilp μ hμ) (by omega)
  let α : ℝ := s.sup' hs_ne fun μ ↦ μ.re
  let sα : Finset ℂ := s.filter fun μ ↦ μ.re = α
  have hsα_ne : sα.Nonempty := by
    obtain ⟨μ, hμ, hμeq⟩ := Finset.exists_mem_eq_sup' hs_ne fun μ : ℂ ↦ μ.re
    exact ⟨μ, Finset.mem_filter.mpr ⟨hμ, hμeq.symm⟩⟩
  let ν : ℕ := sα.sup' hsα_ne d
  let sdom : Finset ℂ := sα.filter fun μ ↦ d μ = ν
  have hsdom_ne : sdom.Nonempty := by
    obtain ⟨μ, hμ, hμeq⟩ := Finset.exists_mem_eq_sup' hsα_ne d
    exact ⟨μ, Finset.mem_filter.mpr ⟨hμ, hμeq.symm⟩⟩
  let k : ℕ := sdom.card
  let e : Fin k ≃ sdom := sdom.equivFin.symm
  let β : Fin k → ℝ := fun i ↦ (e i : ℂ).im
  let w : Fin k → E := fun i ↦
    ((ν.factorial : ℂ)⁻¹) • (((A - (e i : ℂ) • (1 : E →L[ℂ] E)) ^ ν) (f (e i : ℂ)))
  have he_sα : ∀ i : Fin k, (e i : ℂ) ∈ sα := fun i ↦ (Finset.mem_filter.mp (e i).property).1
  have he_s : ∀ i : Fin k, (e i : ℂ) ∈ s := fun i ↦ (Finset.mem_filter.mp (he_sα i)).1
  have he_re : ∀ i : Fin k, (e i : ℂ).re = α := fun i ↦ (Finset.mem_filter.mp (he_sα i)).2
  have he_d : ∀ i : Fin k, d (e i : ℂ) = ν := fun i ↦ (Finset.mem_filter.mp (e i).property).2
  have hβ_inj : Function.Injective β := fun i j hij ↦
    e.injective (Subtype.ext (Complex.ext (by rw [he_re i, he_re j]) hij))
  have hw_ne : ∀ i : Fin k, w i ≠ 0 := fun i ↦
    smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ν)))
      (by rw [← he_d i]; exact hd_ne (e i : ℂ) (he_s i))
  have hw_eig : ∀ i : Fin k, A (w i) = ((α : ℂ) + (β i : ℂ) * Complex.I) • w i := by
    intro i
    have hμeq : (e i : ℂ) = (α : ℂ) + (β i : ℂ) * Complex.I := by
      rw [← he_re i]; exact (Complex.re_add_im (e i : ℂ)).symm
    have hkill : (A - (e i : ℂ) • (1 : E →L[ℂ] E))
        (((A - (e i : ℂ) • (1 : E →L[ℂ] E)) ^ ν) (f (e i : ℂ))) = 0 := by
      rw [← mul_apply_eq_comp, ← pow_succ', ← he_d i]; exact hd_zero (e i : ℂ) (he_s i)
    have hAu : A (((A - (e i : ℂ) • (1 : E →L[ℂ] E)) ^ ν) (f (e i : ℂ))) =
        (e i : ℂ) • (((A - (e i : ℂ) • (1 : E →L[ℂ] E)) ^ ν) (f (e i : ℂ))) := by
      rw [sub_apply, smul_apply, one_apply_eq_self] at hkill
      exact sub_eq_zero.mp hkill
    dsimp only [w]
    rw [map_smul, hAu, smul_comm, hμeq]
  have hw_lin : LinearIndependent ℂ w := by
    refine Module.End.eigenvectors_linearIndependent' A.toLinearMap
      (fun i : Fin k ↦ (α : ℂ) + (β i : ℂ) * Complex.I) ?_ w
      (fun i ↦ ⟨Module.End.mem_eigenspace_iff.mpr (hw_eig i), hw_ne i⟩)
    intro i j hij
    have him := congrArg Complex.im hij
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero] at him
    exact hβ_inj him
  refine ⟨α, ν, k, β, w, Finset.card_pos.mpr hsdom_ne, hβ_inj, hw_ne, hw_eig, hw_lin, ?_⟩
  have htotal : Tendsto
      (fun t : ℝ ↦ ∑ μ ∈ s,
        (((Real.exp (-α * t) * (t ^ ν)⁻¹ : ℝ) : ℂ) • NormedSpace.exp ((t : ℂ) • A) (f μ) -
          if μ.re = α ∧ d μ = ν then
            Complex.exp (Complex.I * (μ.im : ℂ) * (t : ℂ)) •
              (((ν.factorial : ℂ)⁻¹) • (((A - μ • (1 : E →L[ℂ] E)) ^ ν) (f μ)))
          else 0))
      atTop (𝓝 0) := by
    have hsum := tendsto_finsetSum s fun μ hμ ↦ tendsto_genEigenComponent_sub_dominant A (ν := ν)
      (hd_zero μ hμ) (Finset.le_sup' (f := fun z : ℂ ↦ z.re) hμ)
      (fun hre ↦ Finset.le_sup' (f := d) (Finset.mem_filter.mpr ⟨hμ, hre⟩))
    rwa [Finset.sum_const_zero] at hsum
  refine htotal.congr fun t ↦ ?_
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← map_sum, hs_sum, ← Finset.sum_filter,
    Complex.coe_smul]
  congr 1
  have hfilter : s.filter (fun μ ↦ μ.re = α ∧ d μ = ν) = sdom := by
    ext μ; simp only [sdom, sα, Finset.mem_filter]; tauto
  rw [hfilter, ← Finset.sum_coe_sort sdom]
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

end ComplexAsymptotics

end ContinuousLinearMap

/-! ### Kronecker-Torus Recurrence and Bohr Cesàro Averaging -/

namespace ODE

section TorusRecurrenceAndCesaro

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A nonempty oscillatory superposition `∑ i, exp (i βᵢ t) • wᵢ` of `ℂ`-linearly independent
vectors never vanishes for any `t ∈ ℝ`. -/
theorem sum_exp_I_smul_ne_zero {k : ℕ} (hk : 0 < k) (β : Fin k → ℝ) {w : Fin k → E}
    (hw : LinearIndependent ℂ w) (t : ℝ) :
    ∑ i : Fin k, Complex.exp (Complex.I * (β i : ℂ) * (t : ℂ)) • w i ≠ 0 := by
  intro hzero
  have hcoeff := Fintype.linearIndependent_iff.mp hw
    (fun i : Fin k ↦ Complex.exp (Complex.I * (β i : ℂ) * (t : ℂ))) hzero ⟨0, hk⟩
  exact Complex.exp_ne_zero _ hcoeff

private lemma strictMono_add_le {φ : ℕ → ℕ} (hφ : StrictMono φ) (a : ℕ) :
    ∀ b : ℕ, φ a + b ≤ φ (a + b)
  | 0 => le_rfl
  | b + 1 => by
    calc
      φ a + (b + 1) = (φ a + b) + 1 := by omega
      _ ≤ φ (a + b) + 1 := Nat.add_le_add_right (strictMono_add_le hφ a b) 1
      _ ≤ φ (a + b + 1) := Nat.succ_le_of_lt (hφ (Nat.lt_succ_self (a + b)))

/-- **Kronecker-torus recurrence**: for any finite tuple of real angles `θ : Fin k → ℝ`, there
exists a sequence of natural numbers `N r ≥ r + 2` such that `exp (i N_r θ_j) → 1` simultaneously
for every `j : Fin k`. -/
theorem exists_nat_tendsto_exp_I_mul_one {k : ℕ} (θ : Fin k → ℝ) :
    ∃ N : ℕ → ℕ, (∀ r, r + 2 ≤ N r) ∧
      ∀ i : Fin k,
        Tendsto (fun r ↦ Complex.exp (Complex.I * (N r : ℂ) * (θ i : ℂ))) atTop (𝓝 1) := by
  let f : ℕ → (Fin k → Circle) := fun n i ↦ Circle.exp ((n : ℝ) * θ i)
  obtain ⟨z, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq f
  refine ⟨fun r ↦ φ (2 * r + 2) - φ r, fun r ↦ ?_, fun i ↦ ?_⟩
  · dsimp only
    have hstep : φ r + (r + 2) ≤ φ (2 * r + 2) := by
      simpa [show r + (r + 2) = 2 * r + 2 by omega] using strictMono_add_le hφ r (r + 2)
    omega
  · have hlim_i : Tendsto (fun r ↦ f (φ r) i) atTop (𝓝 (z i)) :=
      (continuous_apply i).continuousAt.tendsto.comp hlim
    have hlim_2 : Tendsto (fun r ↦ f (φ (2 * r + 2)) i) atTop (𝓝 (z i)) :=
      hlim_i.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
    have hdiv : Tendsto (fun r ↦ f (φ (2 * r + 2)) i / f (φ r) i) atTop (𝓝 1) := by
      simpa [div_eq_mul_inv] using hlim_2.mul hlim_i.inv
    have hcoe : Tendsto (fun r ↦ ((f (φ (2 * r + 2)) i / f (φ r) i : Circle) : ℂ)) atTop (𝓝 1) := by
      rw [← Circle.coe_one]
      exact continuous_subtypeVal.continuousAt.tendsto.comp hdiv
    refine hcoe.congr fun r ↦ ?_
    have hle : φ r ≤ φ (2 * r + 2) := hφ.monotone (by omega)
    have hEq : f (φ (2 * r + 2)) i / f (φ r) i =
        Circle.exp (((φ (2 * r + 2) - φ r : ℕ) : ℝ) * θ i) := by
      simp only [f, ← Circle.exp_sub, Nat.cast_sub hle, sub_mul]
    rw [hEq, Circle.coe_exp]
    congr 1
    push_cast
    ring

/-- **Asymptotic torus recurrence**: if `y(t) - ∑ i, exp (i βᵢ t) • wᵢ → 0` as `t → +∞`, then
there is an unbounded sequence `T r → +∞` such that `y (t + T r) → ∑ i, exp (i βᵢ t) • wᵢ` for
every `t ∈ ℝ`. -/
theorem exists_tendsto_profile_of_asymptotic {k : ℕ} (β : Fin k → ℝ) (w : Fin k → E) {y : ℝ → E}
    (hy : Tendsto
      (fun t : ℝ ↦ y t - ∑ i : Fin k, Complex.exp (Complex.I * (β i : ℂ) * (t : ℂ)) • w i)
      atTop (𝓝 0)) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧
      ∀ t : ℝ, Tendsto (fun r ↦ y (t + T r)) atTop
        (𝓝 (∑ i : Fin k, Complex.exp (Complex.I * (β i : ℂ) * (t : ℂ)) • w i)) := by
  obtain ⟨N, hN_ge, hN_lim⟩ := exists_nat_tendsto_exp_I_mul_one β
  refine ⟨fun r ↦ (N r : ℝ), ?_, fun t ↦ ?_⟩
  · refine tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (max b 0), fun r hr ↦ ?_⟩
    have h1 : b ≤ (Nat.ceil (max b 0) : ℝ) := (le_max_left b 0).trans (Nat.le_ceil _)
    have h2 : (Nat.ceil (max b 0) : ℝ) ≤ (N r : ℝ) := by
      exact_mod_cast (hr.trans (by have := hN_ge r; omega))
    exact h1.trans h2
  · have hshift : Tendsto (fun r : ℕ ↦ t + (N r : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop t
        (tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun r hr ↦ by have := hN_ge r; omega⟩))
    have hdiff : Tendsto
        (fun r ↦ y (t + (N r : ℝ)) -
          ∑ i : Fin k, Complex.exp (Complex.I * (β i : ℂ) * ((t + (N r : ℝ) : ℝ) : ℂ)) • w i)
        atTop (𝓝 0) := hy.comp hshift
    have hprof : Tendsto
        (fun r ↦ ∑ i : Fin k,
          Complex.exp (Complex.I * (β i : ℂ) * ((t + (N r : ℝ) : ℝ) : ℂ)) • w i)
        atTop (𝓝 (∑ i : Fin k, Complex.exp (Complex.I * (β i : ℂ) * (t : ℂ)) • w i)) := by
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      have hmul : Tendsto
          (fun r ↦ (Complex.exp (Complex.I * (β i : ℂ) * (t : ℂ)) *
            Complex.exp (Complex.I * (N r : ℂ) * (β i : ℂ))) • w i)
          atTop (𝓝 (Complex.exp (Complex.I * (β i : ℂ) * (t : ℂ)) • w i)) := by
        have hc := (hN_lim i).const_mul (Complex.exp (Complex.I * (β i : ℂ) * (t : ℂ)))
        simpa using hc.smul_const (w i)
      refine hmul.congr fun r ↦ ?_
      congr 1
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simpa [sub_add_cancel] using hdiff.add hprof

/-- Eventual membership of `y(t)` in a closed set `P` transfers via torus recurrence to global
membership of its asymptotic oscillatory profile `Γ(t) = ∑ i, exp (i βᵢ t) • wᵢ` in `P` for every
`t ∈ ℝ`. -/
theorem forall_profile_mem_of_asymptotic {k : ℕ} (β : Fin k → ℝ) (w : Fin k → E) {P : Set E}
    (hP : IsClosed P) {y : ℝ → E} {t₀ : ℝ} (hy_mem : ∀ t : ℝ, t₀ ≤ t → y t ∈ P)
    (hy : Tendsto
      (fun t : ℝ ↦ y t - ∑ i : Fin k, Complex.exp (Complex.I * (β i : ℂ) * (t : ℂ)) • w i)
      atTop (𝓝 0))
    (t : ℝ) :
    ∑ i : Fin k, Complex.exp (Complex.I * (β i : ℂ) * (t : ℂ)) • w i ∈ P := by
  obtain ⟨T, hT_top, hT_lim⟩ := exists_tendsto_profile_of_asymptotic β w hy
  have hev : ∀ᶠ r in atTop, y (t + T r) ∈ P := by
    filter_upwards [hT_top.eventually_ge_atTop (t₀ - t)] with r hr
    exact hy_mem (t + T r) (by linarith)
  exact hP.mem_of_tendsto (hT_lim t) hev

private lemma exp_I_mul_ne_one_of_abs_lt_pi {x : ℝ} (hx0 : x ≠ 0) (hxpi : |x| < Real.pi) :
    Complex.exp (Complex.I * (x : ℂ)) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have him : x = (n : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Int.cast_zero, zero_mul] at him
    exact hx0 him
  · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
      exact_mod_cast this
    have habs : 2 * Real.pi ≤ |x| := by
      rw [him, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith
    linarith

private lemma sum_profile_step_eq {k : ℕ} (β : Fin k → ℝ) (w : Fin k → E) (τ : ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range N,
        ∑ i : Fin k, Complex.exp (Complex.I * (β i : ℂ) * (((m : ℝ) * τ : ℝ) : ℂ)) • w i =
      ∑ i : Fin k,
        (∑ m ∈ Finset.range N, (Complex.exp (Complex.I * (β i : ℂ) * (τ : ℂ))) ^ m) • w i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Complex.exp_natCast_mul]
  congr 2
  push_cast
  ring

private lemma tendsto_cesaro_profile {k : ℕ} (β : Fin k → ℝ) (w : Fin k → E) {τ : ℝ}
    (hz : ∀ i : Fin k, β i ≠ 0 → Complex.exp (Complex.I * (β i : ℂ) * (τ : ℂ)) ≠ 1) :
    Tendsto
      (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℝ) •
        ∑ m ∈ Finset.range N,
          ∑ i : Fin k, Complex.exp (Complex.I * (β i : ℂ) * (((m : ℝ) * τ : ℝ) : ℂ)) • w i)
      atTop (𝓝 (∑ i : Fin k, if β i = 0 then w i else 0)) := by
  classical
  have hterm : ∀ i : Fin k,
      Tendsto
        (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℂ) *
          ∑ m ∈ Finset.range N, (Complex.exp (Complex.I * (β i : ℂ) * (τ : ℂ))) ^ m) • w i)
        atTop (𝓝 (if β i = 0 then w i else 0)) := by
    intro i
    by_cases hβi : β i = 0
    · simp only [hβi, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
        one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have hNne : N ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNne
      rw [Complex.ofReal_natCast, inv_mul_cancel₀ hN0, one_smul]
    · simp only [hβi, ↓reduceIte]
      set z : ℂ := Complex.exp (Complex.I * (β i : ℂ) * (τ : ℂ))
      have hz1 : z ≠ 1 := hz i hβi
      have hznorm : ‖z‖ = 1 := by
        have hEq : Complex.I * (β i : ℂ) * (τ : ℂ) = ((β i * τ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        simpa [z, hEq] using Complex.norm_exp_ofReal_mul_I (β i * τ)
      have hscalar : Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℂ) * ∑ m ∈ Finset.range N, z ^ m)
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hle_N : ∀ N : ℕ, ‖((N : ℝ)⁻¹ : ℂ) * ∑ m ∈ Finset.range N, z ^ m‖ ≤
            (2 / ‖z - 1‖) * (N : ℝ)⁻¹ := by
          intro N
          rw [geom_sum_eq hz1 N, norm_mul, norm_div, norm_inv, Complex.norm_real,
            Real.norm_natCast]
          have hnum : ‖z ^ N - 1‖ ≤ 2 := by
            calc
              ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = 1 + 1 := by rw [norm_pow, hznorm, one_pow, norm_one]
              _ = 2 := by norm_num
          calc
            (N : ℝ)⁻¹ * (‖z ^ N - 1‖ / ‖z - 1‖) ≤ (N : ℝ)⁻¹ * (2 / ‖z - 1‖) := by gcongr
            _ = (2 / ‖z - 1‖) * (N : ℝ)⁻¹ := mul_comm _ _
        have hlim0 : Tendsto (fun N : ℕ ↦ (2 / ‖z - 1‖) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
            (2 / ‖z - 1‖)
        exact squeeze_zero (fun _ ↦ norm_nonneg _) hle_N hlim0
      simpa using hscalar.smul_const (w i)
  refine (tendsto_finsetSum Finset.univ fun i _ ↦ hterm i).congr fun N ↦ ?_
  rw [sum_profile_step_eq, ← Complex.coe_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]; simp

private lemma properCone_sum_mem {P : Set E} (hP : IsProperConvexCone P) (u : Finset ℕ)
    (g : ℕ → E) (hg : ∀ m ∈ u, g m ∈ P) : ∑ m ∈ u, g m ∈ P :=
  Finset.sum_induction g (fun x ↦ x ∈ P) (fun _ _ hx hy ↦ hP.add_mem hx hy) hP.zero_mem hg

/-- **Bohr Cesàro zero-frequency cone extraction**: if an oscillatory profile
`Γ(t) = ∑ i, exp (i βᵢ t) • wᵢ` lies in a proper closed convex cone `P ⊆ E` for all `t ∈ ℝ` and
`Γ(0) = ∑ i, wᵢ ≠ 0`, then the zero-frequency index set `s = {i | βᵢ = 0}` is nonempty and its
zero-frequency component `∑ i ∈ s, wᵢ` is a nonzero element of `P`. -/
theorem exists_zero_freq_and_mem_cone_of_profile_mem_cone {k : ℕ} (β : Fin k → ℝ) (w : Fin k → E)
    {P : Set E} (hP : IsProperConvexCone P)
    (hΓ_mem : ∀ t : ℝ, ∑ i : Fin k, Complex.exp (Complex.I * (β i : ℂ) * (t : ℂ)) • w i ∈ P)
    (hΓ_ne : (∑ i : Fin k, w i) ≠ 0) :
    ∃ s : Finset (Fin k), (∀ i, i ∈ s ↔ β i = 0) ∧ s.Nonempty ∧
      (∑ i ∈ s, w i) ∈ P ∧ (∑ i ∈ s, w i) ≠ 0 := by
  classical
  let s : Finset (Fin k) := Finset.univ.filter fun i ↦ β i = 0
  let τ : ℝ := Real.pi / (1 + ∑ i : Fin k, |β i|)
  have hden_pos : 0 < 1 + ∑ i : Fin k, |β i| := by
    have : 0 ≤ ∑ i : Fin k, |β i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (β i)
    linarith
  have hτ_pos : 0 < τ := div_pos Real.pi_pos hden_pos
  have hz_ne_one : ∀ i : Fin k, β i ≠ 0 →
      Complex.exp (Complex.I * (β i : ℂ) * (τ : ℂ)) ≠ 1 := by
    intro i hβi
    have hle : |β i| ≤ ∑ j : Fin k, |β j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (β j)) (Finset.mem_univ i)
    have habs_lt : |β i * τ| < Real.pi := by
      rw [abs_mul, abs_of_pos hτ_pos, mul_div_assoc', div_lt_iff₀ hden_pos]
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith
    simpa [mul_assoc, Complex.ofReal_mul] using
      exp_I_mul_ne_one_of_abs_lt_pi (mul_ne_zero hβi hτ_pos.ne') habs_lt
  -- Step 1: Cesàro averages stay in `P` and converge to `∑ i ∈ s, w i ∈ P`.
  have hcesaro_mem : ∀ N : ℕ,
      ((N : ℝ)⁻¹ : ℝ) •
        ∑ m ∈ Finset.range N,
          ∑ i : Fin k, Complex.exp (Complex.I * (β i : ℂ) * (((m : ℝ) * τ : ℝ) : ℂ)) • w i ∈ P :=
    fun N ↦ hP.smul_mem (by positivity)
      (properCone_sum_mem hP _ _ fun m _ ↦ hΓ_mem ((m : ℝ) * τ))
  have hw₀_mem : ∑ i ∈ s, w i ∈ P := by
    have hlim := tendsto_cesaro_profile β w hz_ne_one
    rw [show (∑ i : Fin k, if β i = 0 then w i else 0) = ∑ i ∈ s, w i by
      simp [s, Finset.sum_filter]] at hlim
    exact hP.isClosed.mem_of_tendsto hlim (Eventually.of_forall hcesaro_mem)
  -- Step 2: Nonvanishing of `∑ i ∈ s, w i` via Kronecker recurrence and pointedness of `P`.
  have hw₀_ne : ∑ i ∈ s, w i ≠ 0 := by
    intro hw₀_zero
    obtain ⟨N, hN_ge, hN_lim⟩ := exists_nat_tendsto_exp_I_mul_one (fun i : Fin k ↦ β i * τ)
    have hS_lim : Tendsto
        (fun r ↦ ∑ m ∈ Finset.range (N r),
          ∑ i : Fin k, Complex.exp (Complex.I * (β i : ℂ) * (((m : ℝ) * τ : ℝ) : ℂ)) • w i)
        atTop (𝓝 0) := by
      have hterm_compl : ∀ i ∈ sᶜ,
          Tendsto
            (fun r ↦ (∑ m ∈ Finset.range (N r),
              (Complex.exp (Complex.I * (β i : ℂ) * (τ : ℂ))) ^ m) • w i)
            atTop (𝓝 0) := by
        intro i hi
        have hβi : β i ≠ 0 := by simpa [s] using Finset.mem_compl.mp hi
        set z : ℂ := Complex.exp (Complex.I * (β i : ℂ) * (τ : ℂ))
        have hzpow : ∀ r, z ^ (N r) =
            Complex.exp (Complex.I * (N r : ℂ) * ((β i * τ : ℝ) : ℂ)) := fun r ↦ by
          rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
        have hfrac : Tendsto (fun r ↦ (z ^ (N r) - 1) / (z - 1)) atTop (𝓝 0) := by
          simpa [hzpow] using ((hN_lim i).sub_const (1 : ℂ)).div_const (z - 1)
        have hlim_z : Tendsto (fun r ↦ ((z ^ (N r) - 1) / (z - 1)) • w i) atTop (𝓝 0) := by
          simpa using hfrac.smul_const (w i)
        exact hlim_z.congr fun r ↦ by rw [← geom_sum_eq (hz_ne_one i hβi) (N r)]
      have hsum_compl : Tendsto
          (fun r ↦ ∑ i ∈ sᶜ,
            (∑ m ∈ Finset.range (N r),
              (Complex.exp (Complex.I * (β i : ℂ) * (τ : ℂ))) ^ m) • w i)
          atTop (𝓝 0) := by
        have hsum := tendsto_finsetSum sᶜ hterm_compl
        rwa [Finset.sum_const_zero] at hsum
      refine hsum_compl.congr fun r ↦ ?_
      rw [sum_profile_step_eq, ← Finset.sum_add_sum_compl s]
      have hs_zero : ∑ i ∈ s,
          (∑ m ∈ Finset.range (N r),
            (Complex.exp (Complex.I * (β i : ℂ) * (τ : ℂ))) ^ m) • w i = 0 := by
        have hcongr : ∑ i ∈ s,
            (∑ m ∈ Finset.range (N r),
              (Complex.exp (Complex.I * (β i : ℂ) * (τ : ℂ))) ^ m) • w i =
            (N r : ℂ) • ∑ i ∈ s, w i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [(Finset.mem_filter.mp hi).2]
        rw [hcongr, hw₀_zero, smul_zero]
      rw [hs_zero, zero_add]
    have htail_lim : Tendsto
        (fun r ↦ ∑ m ∈ Finset.Ico 1 (N r),
          ∑ i : Fin k, Complex.exp (Complex.I * (β i : ℂ) * (((m : ℝ) * τ : ℝ) : ℂ)) • w i)
        atTop (𝓝 (-(∑ i : Fin k, w i))) := by
      have hsub := hS_lim.sub_const (∑ i : Fin k, w i)
      rw [zero_sub] at hsub
      refine hsub.congr fun r ↦ ?_
      have h1le : 1 ≤ N r := by have := hN_ge r; omega
      have hsplit : Finset.range (N r) = insert 0 (Finset.Ico 1 (N r)) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [Nat.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        one_smul, add_sub_cancel_left]
    have hneg_mem : -(∑ i : Fin k, w i) ∈ P :=
      hP.isClosed.mem_of_tendsto htail_lim
        (Eventually.of_forall fun r ↦ properCone_sum_mem hP _ _ fun m _ ↦ hΓ_mem ((m : ℝ) * τ))
    exact hΓ_ne (hP.eq_zero_of_neg_mem (by simpa using hΓ_mem 0) hneg_mem)
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hw₀_ne
    exact hw₀_ne rfl
  exact ⟨s, fun i ↦ by simp [s], hs_ne, hw₀_mem, hw₀_ne⟩

/-- When the frequencies `β : Fin k → ℝ` are injective, Bohr Cesàro extraction produces a unique
index `i : Fin k` with `β i = 0`, `w i ∈ P`, and `w i ≠ 0`. -/
theorem exists_zero_freq_and_mem_cone_of_profile_mem_cone_of_injective {k : ℕ}
    {β : Fin k → ℝ} (hβ : Function.Injective β) (w : Fin k → E) {P : Set E}
    (hP : IsProperConvexCone P)
    (hΓ_mem : ∀ t : ℝ, ∑ i : Fin k, Complex.exp (Complex.I * (β i : ℂ) * (t : ℂ)) • w i ∈ P)
    (hΓ_ne : (∑ i : Fin k, w i) ≠ 0) :
    ∃! i : Fin k, β i = 0 ∧ w i ∈ P ∧ w i ≠ 0 := by
  obtain ⟨s, hs_iff, ⟨i, hi⟩, hsum_mem, hsum_ne⟩ :=
    exists_zero_freq_and_mem_cone_of_profile_mem_cone β w hP hΓ_mem hΓ_ne
  have hs_eq : s = {i} := by
    ext j
    simp only [hs_iff, Finset.mem_singleton]
    exact ⟨fun hj ↦ hβ (hj.trans ((hs_iff i).mp hi).symm), fun hj ↦ hj ▸ (hs_iff i).mp hi⟩
  rw [hs_eq, Finset.sum_singleton] at hsum_mem hsum_ne
  exact ⟨i, ⟨(hs_iff i).mp hi, hsum_mem, hsum_ne⟩,
    fun j hj ↦ hβ (hj.1.trans ((hs_iff i).mp hi).symm)⟩

end TorusRecurrenceAndCesaro

end ODE

/-! ### Finite-Dimensional Real Cone Eigenvector Extraction -/

namespace ContinuousLinearMap

section ConeEigenvector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- If an operator exponential orbit `t ↦ exp ((t : ℂ) • A) x₀` starting at a nonzero vector `x₀`
remains in a proper closed convex cone `P ⊆ E` for all `t ≥ 0`, then `A` admits a real eigenvalue
`α : ℝ` with a nonzero eigenvector `w ∈ P`. -/
theorem exists_real_eigenvector_mem_cone_of_exp_mem (A : E →L[ℂ] E) {P : Set E}
    (hP : IsProperConvexCone P) {x₀ : E} (hx₀ : x₀ ≠ 0)
    (horbit : ∀ t : ℝ, 0 ≤ t → NormedSpace.exp ((t : ℂ) • A) x₀ ∈ P) :
    ∃ α : ℝ, ∃ w ∈ P, w ≠ 0 ∧ A w = (α : ℂ) • w := by
  obtain ⟨α, ν, k, β, w, hk, hβ_inj, _, hw_eig, hw_lin, hasymp⟩ :=
    A.exists_dominant_oscillatory_asymptotic hx₀
  have hy_mem : ∀ t : ℝ, 0 ≤ t →
      (Real.exp (-α * t) * (t ^ ν)⁻¹) • NormedSpace.exp ((t : ℂ) • A) x₀ ∈ P :=
    fun t ht ↦ hP.smul_mem (by positivity) (horbit t ht)
  have hΓ_mem : ∀ t : ℝ, ∑ i : Fin k, Complex.exp (Complex.I * (β i : ℂ) * (t : ℂ)) • w i ∈ P :=
    ODE.forall_profile_mem_of_asymptotic β w hP.isClosed hy_mem hasymp
  have hΓ_ne : (∑ i : Fin k, w i) ≠ 0 := by
    simpa using ODE.sum_exp_I_smul_ne_zero hk β hw_lin 0
  obtain ⟨i, ⟨hβi, hwi_mem, hwi_ne⟩, _⟩ :=
    ODE.exists_zero_freq_and_mem_cone_of_profile_mem_cone_of_injective hβ_inj w hP hΓ_mem hΓ_ne
  refine ⟨α, w i, hwi_mem, hwi_ne, ?_⟩
  simpa [hβi] using hw_eig i

/-- Every quasipositive bounded operator `A : E →L[ℂ] E` (satisfying `MapsTo (A + c • 1) P P` for
some `c : ℝ`) on a finite-dimensional complex normed space with a nontrivial proper closed convex
cone `P` admits a real eigenvalue with a nonzero eigenvector in `P`. -/
theorem exists_real_eigenvector_mem_cone_of_mapsTo_add_smul_one (A : E →L[ℂ] E) {P : Set E}
    (hP : IsProperConvexCone P) {c : ℝ}
    (hAc : Set.MapsTo (A + (c : ℂ) • (1 : E →L[ℂ] E)) P P)
    {x₀ : E} (hx₀_mem : x₀ ∈ P) (hx₀_ne : x₀ ≠ 0) :
    ∃ α : ℝ, ∃ w ∈ P, w ≠ 0 ∧ A w = (α : ℂ) • w := by
  have := FiniteDimensional.completeSpace ℂ E
  refine exists_real_eigenvector_mem_cone_of_exp_mem A hP hx₀_ne fun t ht ↦ ?_
  exact exp_smul_mem_of_mapsTo_add_smul_one_cone A hP.isClosed hP.convex hP.zero_mem
    (fun _ hr _ hx ↦ hP.smul_mem hr hx) (c := c) hAc ht hx₀_mem

/-- Every bounded operator `A : E →L[ℂ] E` preserving a nontrivial proper closed convex cone
`P ⊆ E` on a finite-dimensional complex normed space admits a real eigenvalue with a nonzero
eigenvector in `P`. -/
theorem exists_real_eigenvector_mem_cone_of_mapsTo (A : E →L[ℂ] E) {P : Set E}
    (hP : IsProperConvexCone P) (hA : Set.MapsTo A P P)
    {x₀ : E} (hx₀_mem : x₀ ∈ P) (hx₀_ne : x₀ ≠ 0) :
    ∃ α : ℝ, ∃ w ∈ P, w ≠ 0 ∧ A w = (α : ℂ) • w :=
  exists_real_eigenvector_mem_cone_of_mapsTo_add_smul_one A hP (c := 0) (by simpa using hA)
    hx₀_mem hx₀_ne

end ConeEigenvector

end ContinuousLinearMap

/-! ### Nontrivial Jordan-Block and Sharpness Witnesses -/

namespace ODE

section Witnesses

/-- Nontrivial finite-dimensional witness on `ℂ × ℂ`: the `2 × 2` Jordan block
`J (x, y) = (2 x + y, 2 y)` preserves the proper closed convex real first-quadrant cone, has exact
exponential orbit `exp (t J) (0, 1) = e^{2t} (t, 1)`, exhibits dominant asymptotic expansion with
rate `α = 2` and degree `ν = 1` converging to the cone eigenvector `(1, 0)`, and satisfies the real
cone-eigenvector conclusion. -/
theorem exists_jordan_asymptotic_and_cone_witness :
    ∃ (J : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (P : Set (ℂ × ℂ)),
      IsProperConvexCone P ∧ Set.MapsTo J P P ∧ ((0 : ℂ), (1 : ℂ)) ∈ P ∧
      (∀ t : ℝ, NormedSpace.exp ((t : ℂ) • J) (0, 1) = Complex.exp (2 * (t : ℂ)) • ((t : ℂ), 1)) ∧
      Tendsto
        (fun t : ℝ ↦
          (Real.exp (-2 * t) * t⁻¹) • NormedSpace.exp ((t : ℂ) • J) (0, 1) - ((1 : ℂ), (0 : ℂ)))
        atTop (𝓝 0) ∧
      ((1 : ℂ), (0 : ℂ)) ∈ P ∧ J ((1 : ℂ), (0 : ℂ)) = (2 : ℂ) • ((1 : ℂ), (0 : ℂ)) := by
  let J : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    ((2 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + ContinuousLinearMap.snd ℂ ℂ ℂ).prod
      ((2 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)
  let P : Set (ℂ × ℂ) :=
    {p : ℂ × ℂ | p.1.im = 0 ∧ p.2.im = 0 ∧ 0 ≤ p.1.re ∧ 0 ≤ p.2.re}
  have hP : IsProperConvexCone P := by
    refine ⟨?_, ?_, by simp [P], ?_, ?_⟩
    · have hc1 : IsClosed {p : ℂ × ℂ | p.1.im = 0} :=
        isClosed_eq (Complex.continuous_im.comp continuous_fst) continuous_const
      have hc2 : IsClosed {p : ℂ × ℂ | p.2.im = 0} :=
        isClosed_eq (Complex.continuous_im.comp continuous_snd) continuous_const
      have hc3 : IsClosed {p : ℂ × ℂ | (0 : ℝ) ≤ p.1.re} :=
        isClosed_le continuous_const (Complex.continuous_re.comp continuous_fst)
      have hc4 : IsClosed {p : ℂ × ℂ | (0 : ℝ) ≤ p.2.re} :=
        isClosed_le continuous_const (Complex.continuous_re.comp continuous_snd)
      simpa [P, Set.ofPred_and] using hc1.inter (hc2.inter (hc3.inter hc4))
    · intro p hp q hq a b ha hb _
      rcases hp with ⟨hp1i, hp2i, hp1r, hp2r⟩
      rcases hq with ⟨hq1i, hq2i, hq1r, hq2r⟩
      refine ⟨by simp [hp1i, hq1i], by simp [hp2i, hq2i], ?_, ?_⟩
      · simp only [Prod.fst_add, Prod.smul_fst, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        positivity
      · simp only [Prod.snd_add, Prod.smul_snd, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        positivity
    · intro c hc p ⟨hp1i, hp2i, hp1r, hp2r⟩
      refine ⟨by simp [hp1i], by simp [hp2i], ?_, ?_⟩
      · simp only [Prod.smul_fst, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        positivity
      · simp only [Prod.smul_snd, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        positivity
    · intro p ⟨hp1i, hp2i, hp1r, hp2r⟩ ⟨_, _, hnp1r, hnp2r⟩
      simp only [Prod.fst_neg, Prod.snd_neg, Complex.neg_re, Left.nonneg_neg_iff] at hnp1r hnp2r
      exact Prod.ext (Complex.ext (le_antisymm hnp1r hp1r) hp1i)
        (Complex.ext (le_antisymm hnp2r hp2r) hp2i)
  have hJ_maps : Set.MapsTo J P P := by
    intro p ⟨hp1i, hp2i, hp1r, hp2r⟩
    have hJp : J p = (2 * p.1 + p.2, 2 * p.2) := by ext <;> simp [J]
    rw [hJp]
    refine ⟨by simp [hp1i, hp2i], by simp [hp2i], ?_, ?_⟩
    · simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        sub_zero]
      linarith
    · simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      linarith
  have hnil : ((J - (2 : ℂ) • (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))) ^ 2) ((0 : ℂ), (1 : ℂ)) = 0 := by
    rw [pow_two, mul_apply_eq_comp]
    ext <;> simp [J]
  have hexp : ∀ t : ℝ,
      NormedSpace.exp ((t : ℂ) • J) (0, 1) = Complex.exp (2 * (t : ℂ)) • ((t : ℂ), 1) := by
    intro t
    rw [ContinuousLinearMap.exp_smul_apply_of_sub_smul_pow_apply_eq_zero J hnil (t : ℂ)]
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    ext <;> simp [J]
  have hasymp : Tendsto
      (fun t : ℝ ↦
        (Real.exp (-2 * t) * t⁻¹) • NormedSpace.exp ((t : ℂ) • J) (0, 1) - ((1 : ℂ), (0 : ℂ)))
      atTop (𝓝 0) := by
    have hinv_c : Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      rw [← Complex.ofReal_zero]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
    have hzero : Tendsto (fun t : ℝ ↦ ((0 : ℂ), ((t⁻¹ : ℝ) : ℂ))) atTop (𝓝 ((0 : ℂ), (0 : ℂ))) :=
      tendsto_const_nhds.prodMk_nhds hinv_c
    refine hzero.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [hexp t, ← Complex.coe_smul, smul_smul]
    have hmul : ((Real.exp (-2 * t) * t⁻¹ : ℝ) : ℂ) * Complex.exp (2 * (t : ℂ)) =
        ((t⁻¹ : ℝ) : ℂ) := by
      have hexp1 : Complex.exp (-(2 : ℂ) * (t : ℂ)) * Complex.exp (2 * (t : ℂ)) = 1 := by
        rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
      push_cast
      calc
        Complex.exp (-(2 : ℂ) * (t : ℂ)) * (t : ℂ)⁻¹ * Complex.exp (2 * (t : ℂ))
          = (Complex.exp (-(2 : ℂ) * (t : ℂ)) * Complex.exp (2 * (t : ℂ))) * (t : ℂ)⁻¹ := by ring
        _ = (t : ℂ)⁻¹ := by rw [hexp1, one_mul]
    rw [hmul]
    ext
    · simp [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne')]
    · simp
  refine ⟨J, P, hP, hJ_maps, by simp [P], hexp, hasymp, by simp [P], ?_⟩
  ext <;> simp [J]

/-- Sharpness witness: the purely oscillatory mode `t ↦ exp (i t)` in `ℂ` (frequency `β = 1 ≠ 0`)
cannot remain in any proper closed convex cone `P ⊆ ℂ` for all `t ∈ ℝ`. -/
theorem not_forall_exp_I_mem_properConvexCone {P : Set ℂ} (hP : IsProperConvexCone P) :
    ¬ ∀ t : ℝ, Complex.exp (Complex.I * (t : ℂ)) ∈ P := by
  intro hmem
  have h0 : (1 : ℂ) ∈ P := by simpa using hmem 0
  have hpi : -(1 : ℂ) ∈ P := by
    have := hmem Real.pi
    rw [mul_comm, Complex.exp_pi_mul_I] at this
    exact this
  exact one_ne_zero (hP.eq_zero_of_neg_mem h0 hpi)

end Witnesses

end ODE
