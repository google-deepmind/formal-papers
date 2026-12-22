/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.StiefelCanonicalGrad
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Topology.Order.Compact

/-!
# Nonsmooth Stiefel Subgradient Descent and Moreau Envelope Convergence

Reusable convergence theory for retraction-based Riemannian subgradient methods on the real Stiefel
manifold `Matrix.stiefelMatrixSet n r`:

1. **Stiefel Moreau Envelope, Proximal Map, and Stationarity Gap**:
   `Optimization.stiefelMoreauEnvelope`, `Optimization.IsStiefelProxPoint`,
   `Optimization.stiefelProxPoint`, and `Optimization.stiefelMoreauGap`, together with compactness
   attainment (`Optimization.exists_isStiefelProxPoint_of_continuousOn`), envelope identities, and
   proximal decrease bounds.
2. **Retraction-Based Nonsmooth Stiefel Subgradient Descent**:
   iterates `Optimization.stiefelSubgradDescentSeq`, manifold feasibility
   `Optimization.stiefelSubgradDescentSeq_mem`, the one-step Moreau envelope descent inequality
   `Optimization.stiefelMoreauEnvelope_step_le` under any `Matrix.HasStiefelRetractionBounds`
   retraction, polar-retraction specialization `Optimization.stiefelMoreauEnvelope_polar_step_le`,
   and telescoping $O(\tau^{-1/4})$ Moreau-gap convergence rates
   (`Optimization.stiefelSubgradDescent_convergence`, `Optimization.stiefelSubgradDescent_inf_le`,
   `Optimization.stiefelSubgradDescent_sInf_le`).

## Main declarations

* `Optimization.stiefelMoreauEnvelope`, `Optimization.stiefelMoreauEnvelope_def`,
  `Optimization.IsStiefelProxPoint`, `Optimization.isStiefelProxPoint_iff`,
  `Optimization.stiefelProxPoint`, `Optimization.stiefelProxPoint_def`,
  `Optimization.stiefelMoreauGap`, `Optimization.stiefelMoreauGap_def`.
* `Optimization.exists_isStiefelProxPoint_of_continuousOn`, `Optimization.stiefelProxPoint_mem`,
  `Optimization.isStiefelProxPoint_stiefelProxPoint`,
  `Optimization.stiefelMoreauEnvelope_eq_of_isStiefelProxPoint`,
  `Optimization.stiefelMoreauEnvelope_le_of_bddBelow`,
  `Optimization.stiefelMoreauEnvelope_le_of_mem`, `Optimization.stiefelMoreauEnvelope_le_self`,
  `Optimization.sub_le_neg_one_div_two_mul_of_isStiefelProxPoint`.
* `Optimization.stiefelSubgradDescentSeq`, `Optimization.stiefelSubgradDescentSeq_zero`,
  `Optimization.stiefelSubgradDescentSeq_succ`, `Optimization.stiefelSubgradDescentSeq_mem`,
  `Optimization.stiefelMoreauEnvelope_step_le`,
  `Optimization.stiefelMoreauEnvelope_polar_step_le`,
  `Optimization.stiefelSubgradDescent_convergence`, `Optimization.stiefelSubgradDescent_inf_le`,
  `Optimization.stiefelSubgradDescent_sInf_le`.

## References

* Hieu Vu, Toan Tran, Man-Chung Yue, Viet Anh Nguyen, *Distributionally Robust Fair Principal
  Components via Geodesic Descents*, arXiv:2202.03071 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace

namespace Optimization

/-! ### 1. Stiefel Moreau envelope, proximal map, and stationarity gap -/

section MoreauEnvelope

/-- The Stiefel-constrained Moreau envelope of `f : Matrix n r ℝ → ℝ` with parameter `μ : ℝ` at
`U : Matrix n r ℝ`:
`inf_{W ∈ stiefelMatrixSet n r} (f W + (1 / (2 * μ)) * ‖W - U‖ ^ 2)`. -/
@[expose]
noncomputable def stiefelMoreauEnvelope {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (f : Matrix n r ℝ → ℝ) (μ : ℝ) (U : Matrix n r ℝ) : ℝ :=
  sInf ((fun W : Matrix n r ℝ ↦ f W + (1 / (2 * μ)) * ‖W - U‖ ^ 2) ''
    Matrix.stiefelMatrixSet n r)

/-- Definitional expansion of `Optimization.stiefelMoreauEnvelope`. -/
theorem stiefelMoreauEnvelope_def {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (f : Matrix n r ℝ → ℝ) (μ : ℝ) (U : Matrix n r ℝ) :
    stiefelMoreauEnvelope f μ U =
      sInf ((fun W : Matrix n r ℝ ↦ f W + (1 / (2 * μ)) * ‖W - U‖ ^ 2) ''
        Matrix.stiefelMatrixSet n r) := rfl

/-- Predicate expressing that `W : Matrix n r ℝ` is a Stiefel proximal point of `f` with parameter
`μ` at `U`, i.e., `W ∈ Matrix.stiefelMatrixSet n r` and `W` minimizes
`Z ↦ f Z + (1 / (2 * μ)) * ‖Z - U‖ ^ 2` over `Matrix.stiefelMatrixSet n r`. -/
@[expose]
def IsStiefelProxPoint {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (f : Matrix n r ℝ → ℝ) (μ : ℝ) (U W : Matrix n r ℝ) : Prop :=
  W ∈ Matrix.stiefelMatrixSet n r ∧
    ∀ Z ∈ Matrix.stiefelMatrixSet n r,
      f W + (1 / (2 * μ)) * ‖W - U‖ ^ 2 ≤ f Z + (1 / (2 * μ)) * ‖Z - U‖ ^ 2

/-- Characterization of `Optimization.IsStiefelProxPoint`. -/
theorem isStiefelProxPoint_iff {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {f : Matrix n r ℝ → ℝ} {μ : ℝ} {U W : Matrix n r ℝ} :
    IsStiefelProxPoint f μ U W ↔
      W ∈ Matrix.stiefelMatrixSet n r ∧
        ∀ Z ∈ Matrix.stiefelMatrixSet n r,
          f W + (1 / (2 * μ)) * ‖W - U‖ ^ 2 ≤ f Z + (1 / (2 * μ)) * ‖Z - U‖ ^ 2 := Iff.rfl

/-- Feasibility projection of `Optimization.IsStiefelProxPoint`. -/
theorem IsStiefelProxPoint.mem_stiefelMatrixSet {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {f : Matrix n r ℝ → ℝ} {μ : ℝ} {U W : Matrix n r ℝ}
    (hW : IsStiefelProxPoint f μ U W) : W ∈ Matrix.stiefelMatrixSet n r := hW.1

/-- Optimality projection of `Optimization.IsStiefelProxPoint`. -/
theorem IsStiefelProxPoint.le_of_mem {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {f : Matrix n r ℝ → ℝ} {μ : ℝ} {U W : Matrix n r ℝ}
    (hW : IsStiefelProxPoint f μ U W) {Z : Matrix n r ℝ} (hZ : Z ∈ Matrix.stiefelMatrixSet n r) :
    f W + (1 / (2 * μ)) * ‖W - U‖ ^ 2 ≤ f Z + (1 / (2 * μ)) * ‖Z - U‖ ^ 2 := hW.2 Z hZ

/-- Canonical Stiefel proximal point selection `stiefelProxPoint f μ U`, choosing a minimizer via
`Classical.choose` when one exists and defaulting to `U` otherwise. -/
@[expose]
noncomputable def stiefelProxPoint {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (f : Matrix n r ℝ → ℝ) (μ : ℝ) (U : Matrix n r ℝ) : Matrix n r ℝ :=
  @dite _ (∃ W, IsStiefelProxPoint f μ U W) (Classical.dec _)
    (fun h ↦ Classical.choose h) (fun _ ↦ U)

/-- Definitional expansion of `Optimization.stiefelProxPoint`. -/
theorem stiefelProxPoint_def {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (f : Matrix n r ℝ → ℝ) (μ : ℝ) (U : Matrix n r ℝ) :
    stiefelProxPoint f μ U =
      @dite _ (∃ W, IsStiefelProxPoint f μ U W) (Classical.dec _)
        (fun h ↦ Classical.choose h) (fun _ ↦ U) := rfl

/-- The Moreau stationarity gap `‖stiefelProxPoint f μ U - U‖ / μ` on `Matrix.stiefelMatrixSet n r`.
-/
@[expose]
noncomputable def stiefelMoreauGap {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (f : Matrix n r ℝ → ℝ) (μ : ℝ) (U : Matrix n r ℝ) : ℝ :=
  ‖stiefelProxPoint f μ U - U‖ / μ

/-- Definitional expansion of `Optimization.stiefelMoreauGap`. -/
theorem stiefelMoreauGap_def {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (f : Matrix n r ℝ → ℝ) (μ : ℝ) (U : Matrix n r ℝ) :
    stiefelMoreauGap f μ U = ‖stiefelProxPoint f μ U - U‖ / μ := rfl

private lemma continuousOn_moreauObj {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {f : Matrix n r ℝ → ℝ} (hf : ContinuousOn f (Matrix.stiefelMatrixSet n r))
    (μ : ℝ) (U : Matrix n r ℝ) :
    ContinuousOn (fun W : Matrix n r ℝ ↦ f W + (1 / (2 * μ)) * ‖W - U‖ ^ 2)
      (Matrix.stiefelMatrixSet n r) := by
  refine hf.add (continuousOn_const.mul ?_)
  exact ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).continuousOn

/-- Whenever `Fintype.card r ≤ Fintype.card n` and `f` is continuous on
`Matrix.stiefelMatrixSet n r`, a Stiefel proximal point exists at every `U : Matrix n r ℝ`. -/
theorem exists_isStiefelProxPoint_of_continuousOn {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {f : Matrix n r ℝ → ℝ} {μ : ℝ} {U : Matrix n r ℝ}
    (hcard : Fintype.card r ≤ Fintype.card n)
    (hf : ContinuousOn f (Matrix.stiefelMatrixSet n r)) :
    ∃ W, IsStiefelProxPoint f μ U W := by
  have hne : (Matrix.stiefelMatrixSet n r).Nonempty :=
    (Matrix.stiefelMatrixSet_nonempty_iff n r).mpr hcard
  obtain ⟨W, hW_mem, hW_min⟩ := (Matrix.isCompact_stiefelMatrixSet n r).exists_isMinOn hne
    (continuousOn_moreauObj hf μ U)
  exact ⟨W, hW_mem, fun Z hZ ↦ (isMinOn_iff.mp hW_min) Z hZ⟩

/-- Whenever a Stiefel proximal point exists, `stiefelProxPoint f μ U` belongs to
`Matrix.stiefelMatrixSet n r`. -/
theorem stiefelProxPoint_mem {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {f : Matrix n r ℝ → ℝ} {μ : ℝ} {U : Matrix n r ℝ}
    (hex : ∃ W, IsStiefelProxPoint f μ U W) :
    stiefelProxPoint f μ U ∈ Matrix.stiefelMatrixSet n r := by
  rw [stiefelProxPoint_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).1

/-- Whenever a Stiefel proximal point exists, `stiefelProxPoint f μ U` satisfies
`IsStiefelProxPoint f μ U`. -/
theorem isStiefelProxPoint_stiefelProxPoint {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {f : Matrix n r ℝ → ℝ} {μ : ℝ} {U : Matrix n r ℝ}
    (hex : ∃ W, IsStiefelProxPoint f μ U W) :
    IsStiefelProxPoint f μ U (stiefelProxPoint f μ U) := by
  rw [stiefelProxPoint_def, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Exact attainment identity: if `IsStiefelProxPoint f μ U W`, then
`stiefelMoreauEnvelope f μ U = f W + (1 / (2 * μ)) * ‖W - U‖ ^ 2`. -/
theorem stiefelMoreauEnvelope_eq_of_isStiefelProxPoint {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {f : Matrix n r ℝ → ℝ} {μ : ℝ} {U W : Matrix n r ℝ}
    (hW : IsStiefelProxPoint f μ U W) :
    stiefelMoreauEnvelope f μ U = f W + (1 / (2 * μ)) * ‖W - U‖ ^ 2 := by
  rw [stiefelMoreauEnvelope_def]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨f W + (1 / (2 * μ)) * ‖W - U‖ ^ 2, ?_⟩ ⟨W, hW.1, rfl⟩
    rintro y ⟨Z, hZ, rfl⟩
    exact hW.2 Z hZ
  · refine le_csInf ⟨f W + (1 / (2 * μ)) * ‖W - U‖ ^ 2, ⟨W, hW.1, rfl⟩⟩ ?_
    rintro y ⟨Z, hZ, rfl⟩
    exact hW.2 Z hZ

/-- Pointwise upper bound on `stiefelMoreauEnvelope f μ U` from `BddBelow` of the Moreau image. -/
theorem stiefelMoreauEnvelope_le_of_bddBelow {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {f : Matrix n r ℝ → ℝ} {μ : ℝ} {U W : Matrix n r ℝ}
    (hbdd : BddBelow ((fun Z : Matrix n r ℝ ↦ f Z + (1 / (2 * μ)) * ‖Z - U‖ ^ 2) ''
      Matrix.stiefelMatrixSet n r))
    (hW : W ∈ Matrix.stiefelMatrixSet n r) :
    stiefelMoreauEnvelope f μ U ≤ f W + (1 / (2 * μ)) * ‖W - U‖ ^ 2 :=
  csInf_le hbdd ⟨W, hW, rfl⟩

/-- Pointwise upper bound on `stiefelMoreauEnvelope f μ U` for continuous `f` on
`Matrix.stiefelMatrixSet n r`: for every `W ∈ Matrix.stiefelMatrixSet n r`,
`stiefelMoreauEnvelope f μ U ≤ f W + (1 / (2 * μ)) * ‖W - U‖ ^ 2`. -/
theorem stiefelMoreauEnvelope_le_of_mem {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {f : Matrix n r ℝ → ℝ} {μ : ℝ} {U W : Matrix n r ℝ}
    (hf : ContinuousOn f (Matrix.stiefelMatrixSet n r))
    (hW : W ∈ Matrix.stiefelMatrixSet n r) :
    stiefelMoreauEnvelope f μ U ≤ f W + (1 / (2 * μ)) * ‖W - U‖ ^ 2 :=
  stiefelMoreauEnvelope_le_of_bddBelow
    ((Matrix.isCompact_stiefelMatrixSet n r).bddBelow_image (continuousOn_moreauObj hf μ U)) hW

/-- For `U ∈ Matrix.stiefelMatrixSet n r` and `f` continuous on `Matrix.stiefelMatrixSet n r`,
`stiefelMoreauEnvelope f μ U ≤ f U`. -/
theorem stiefelMoreauEnvelope_le_self {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {f : Matrix n r ℝ → ℝ} {μ : ℝ} {U : Matrix n r ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet n r)
    (hf : ContinuousOn f (Matrix.stiefelMatrixSet n r)) :
    stiefelMoreauEnvelope f μ U ≤ f U := by
  have hle := stiefelMoreauEnvelope_le_of_mem (μ := μ) (U := U) hf hU
  simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] using hle

/-- Proximal function-value decrease: for `U ∈ Matrix.stiefelMatrixSet n r` and
`IsStiefelProxPoint f μ U W`, `f W - f U ≤ -(1 / (2 * μ)) * ‖W - U‖ ^ 2`. -/
theorem sub_le_neg_one_div_two_mul_of_isStiefelProxPoint {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {f : Matrix n r ℝ → ℝ} {μ : ℝ} {U W : Matrix n r ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet n r) (hW : IsStiefelProxPoint f μ U W) :
    f W - f U ≤ -(1 / (2 * μ)) * ‖W - U‖ ^ 2 := by
  have hle := hW.2 U hU
  rw [sub_self, norm_zero, zero_pow (by decide), mul_zero, add_zero] at hle
  linarith

end MoreauEnvelope

/-! ### 2. Retraction-based nonsmooth Stiefel subgradient descent -/

section SubgradientDescent

private lemma neg_smul_mem_stiefelTangentSubspace {n r : Type*} [Fintype n] [Fintype r]
    {U Δ : Matrix n r ℝ} (hΔ : Δ ∈ Matrix.stiefelTangentSubspace U) (γ : ℝ) :
    -(γ • Δ) ∈ Matrix.stiefelTangentSubspace U := by
  rw [Matrix.mem_stiefelTangentSubspace_iff] at hΔ ⊢
  simp only [Matrix.transpose_neg, Matrix.transpose_smul, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ← neg_add, hΔ, smul_zero, neg_zero]

/-- Retraction-based Stiefel subgradient descent sequence starting at `U₀` with stepsize `γ`
and subgradient selection `subgrad`: `U_{t+1} = Rtr U_t (-(γ • subgrad U_t))`. -/
@[expose]
def stiefelSubgradDescentSeq {n r : Type*}
    (Rtr : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ)
    (subgrad : Matrix n r ℝ → Matrix n r ℝ) (γ : ℝ)
    (U₀ : Matrix n r ℝ) : ℕ → Matrix n r ℝ
  | 0 => U₀
  | t + 1 => Rtr (stiefelSubgradDescentSeq Rtr subgrad γ U₀ t)
      (-(γ • subgrad (stiefelSubgradDescentSeq Rtr subgrad γ U₀ t)))

/-- Base case of `Optimization.stiefelSubgradDescentSeq`. -/
@[simp]
theorem stiefelSubgradDescentSeq_zero {n r : Type*}
    (Rtr : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ)
    (subgrad : Matrix n r ℝ → Matrix n r ℝ) (γ : ℝ) (U₀ : Matrix n r ℝ) :
    stiefelSubgradDescentSeq Rtr subgrad γ U₀ 0 = U₀ := rfl

/-- Recursive step of `Optimization.stiefelSubgradDescentSeq`. -/
@[simp]
theorem stiefelSubgradDescentSeq_succ {n r : Type*}
    (Rtr : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ)
    (subgrad : Matrix n r ℝ → Matrix n r ℝ) (γ : ℝ) (U₀ : Matrix n r ℝ) (t : ℕ) :
    stiefelSubgradDescentSeq Rtr subgrad γ U₀ (t + 1) =
      Rtr (stiefelSubgradDescentSeq Rtr subgrad γ U₀ t)
        (-(γ • subgrad (stiefelSubgradDescentSeq Rtr subgrad γ U₀ t))) := rfl

/-- Feasibility preservation along `Optimization.stiefelSubgradDescentSeq`: if `U₀` lies in
`Matrix.stiefelMatrixSet n r`, `Rtr` maps tangent steps into `Matrix.stiefelMatrixSet n r`, and
`subgrad U` lies in `Matrix.stiefelTangentSubspace U` on `Matrix.stiefelMatrixSet n r`, then every
iterate remains in `Matrix.stiefelMatrixSet n r`. -/
theorem stiefelSubgradDescentSeq_mem {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {Rtr : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ}
    {subgrad : Matrix n r ℝ → Matrix n r ℝ} {γ : ℝ} {U₀ : Matrix n r ℝ}
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet n r)
    (hR_mem : ∀ U ∈ Matrix.stiefelMatrixSet n r,
      ∀ Δ ∈ Matrix.stiefelTangentSubspace U, Rtr U Δ ∈ Matrix.stiefelMatrixSet n r)
    (hsub : ∀ U ∈ Matrix.stiefelMatrixSet n r,
      subgrad U ∈ Matrix.stiefelTangentSubspace U) (t : ℕ) :
    stiefelSubgradDescentSeq Rtr subgrad γ U₀ t ∈ Matrix.stiefelMatrixSet n r := by
  induction t with
  | zero => exact hU₀
  | succ t ih =>
    rw [stiefelSubgradDescentSeq_succ]
    exact hR_mem _ ih _ (neg_smul_mem_stiefelTangentSubspace (hsub _ ih) γ)

private lemma scalar_curv_quad_bound {L γ k₂ c_curv normΔ x : ℝ}
    (hL : 0 < L) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (hk₂ : 0 < k₂)
    (hΔ_nn : 0 ≤ normΔ) (hΔ_le : normΔ ≤ L) (hx : 0 ≤ x)
    (hc : c_curv ≤ 7 / 8 ∨ (c_curv ≤ 9 / 10 ∧ normΔ ≤ L / 2) ∨
      c_curv ≤ 9 / 10 - (4 / 3) * (normΔ / L) ^ 2) :
    2 * k₂ * L * normΔ ^ 2 * γ ^ 2 * x + 4 * (-2 + c_curv) * γ * L ^ 2 * x ^ 2 ≤
      -4 * γ * L ^ 2 * x ^ 2 + 2 * k₂ ^ 2 * L ^ 4 * γ ^ 2 := by
  have h12 : c_curv ≤ 7 / 8 ∨ (c_curv ≤ 9 / 10 ∧ normΔ ≤ L / 2) := by
    rcases hc with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · by_cases hhalf : normΔ ≤ L / 2
      · refine Or.inr ⟨le_trans h3 ?_, hhalf⟩
        have hsq : 0 ≤ (4 / 3 : ℝ) * (normΔ / L) ^ 2 := by positivity
        linarith
      · refine Or.inl (le_trans h3 ?_)
        have hgt : L / 2 < normΔ := lt_of_not_ge hhalf
        have hdiv : (1 / 2 : ℝ) < normΔ / L := by
          rw [lt_div_iff₀ hL]
          linarith
        have hsq : (1 / 4 : ℝ) < (normΔ / L) ^ 2 := by nlinarith
        linarith
  have hγ3 : γ ^ 3 ≤ γ ^ 2 := by nlinarith
  have hcoef_nn : 0 ≤ 2 * k₂ ^ 2 * L ^ 4 := by positivity
  have hγ_term : 2 * k₂ ^ 2 * L ^ 4 * γ ^ 3 ≤ 2 * k₂ ^ 2 * L ^ 4 * γ ^ 2 :=
    mul_le_mul_of_nonneg_left hγ3 hcoef_nn
  rcases h12 with h1 | ⟨h2a, h2b⟩
  · have hΔsq : normΔ ^ 2 ≤ L ^ 2 := sq_le_sq₀ hΔ_nn hL.le |>.mpr hΔ_le
    have hlin : 2 * k₂ * L * normΔ ^ 2 * γ ^ 2 * x ≤ 2 * k₂ * L ^ 3 * γ ^ 2 * x := by
      have hnonneg : 0 ≤ 2 * k₂ * L * γ ^ 2 * x := by positivity
      calc 2 * k₂ * L * normΔ ^ 2 * γ ^ 2 * x
          = (2 * k₂ * L * γ ^ 2 * x) * normΔ ^ 2 := by ring
        _ ≤ (2 * k₂ * L * γ ^ 2 * x) * L ^ 2 := mul_le_mul_of_nonneg_left hΔsq hnonneg
        _ = 2 * k₂ * L ^ 3 * γ ^ 2 * x := by ring
    have hquad_c : 4 * (-2 + c_curv) * γ * L ^ 2 * x ^ 2 ≤
        (-4 - 1 / 2 : ℝ) * γ * L ^ 2 * x ^ 2 := by
      have hnonneg : 0 ≤ γ * L ^ 2 * x ^ 2 := by positivity
      have h4 : 4 * (-2 + c_curv) ≤ (-4 - 1 / 2 : ℝ) := by linarith
      calc 4 * (-2 + c_curv) * γ * L ^ 2 * x ^ 2
          = 4 * (-2 + c_curv) * (γ * L ^ 2 * x ^ 2) := by ring
        _ ≤ (-4 - 1 / 2 : ℝ) * (γ * L ^ 2 * x ^ 2) := mul_le_mul_of_nonneg_right h4 hnonneg
        _ = (-4 - 1 / 2 : ℝ) * γ * L ^ 2 * x ^ 2 := by ring
    have hsq_comp : (1 / 2 : ℝ) * γ * (L * x - 2 * k₂ * L ^ 2 * γ) ^ 2 ≥ 0 := by positivity
    linarith
  · have hΔsq : normΔ ^ 2 ≤ (L / 2) ^ 2 :=
      sq_le_sq₀ hΔ_nn (by positivity) |>.mpr h2b
    have hlin : 2 * k₂ * L * normΔ ^ 2 * γ ^ 2 * x ≤ (1 / 2 : ℝ) * k₂ * L ^ 3 * γ ^ 2 * x := by
      have hnonneg : 0 ≤ 2 * k₂ * L * γ ^ 2 * x := by positivity
      calc 2 * k₂ * L * normΔ ^ 2 * γ ^ 2 * x
          = (2 * k₂ * L * γ ^ 2 * x) * normΔ ^ 2 := by ring
        _ ≤ (2 * k₂ * L * γ ^ 2 * x) * (L / 2) ^ 2 := mul_le_mul_of_nonneg_left hΔsq hnonneg
        _ = (1 / 2 : ℝ) * k₂ * L ^ 3 * γ ^ 2 * x := by ring
    have hquad_c : 4 * (-2 + c_curv) * γ * L ^ 2 * x ^ 2 ≤
        (-4 - 2 / 5 : ℝ) * γ * L ^ 2 * x ^ 2 := by
      have hnonneg : 0 ≤ γ * L ^ 2 * x ^ 2 := by positivity
      have h4 : 4 * (-2 + c_curv) ≤ (-4 - 2 / 5 : ℝ) := by linarith
      calc 4 * (-2 + c_curv) * γ * L ^ 2 * x ^ 2
          = 4 * (-2 + c_curv) * (γ * L ^ 2 * x ^ 2) := by ring
        _ ≤ (-4 - 2 / 5 : ℝ) * (γ * L ^ 2 * x ^ 2) := mul_le_mul_of_nonneg_right h4 hnonneg
        _ = (-4 - 2 / 5 : ℝ) * γ * L ^ 2 * x ^ 2 := by ring
    have hsq_comp : (2 / 5 : ℝ) * γ * (L * x - (5 / 8 : ℝ) * k₂ * L ^ 2 * γ) ^ 2 ≥ 0 := by
      positivity
    have h532 : (5 / 32 : ℝ) * k₂ ^ 2 * L ^ 4 * γ ^ 3 ≤ 2 * k₂ ^ 2 * L ^ 4 * γ ^ 3 := by
      have hnonneg : 0 ≤ k₂ ^ 2 * L ^ 4 * γ ^ 3 := by positivity
      linarith
    linarith

/-- **One-step Moreau envelope descent inequality on the Stiefel manifold**:
for a continuous objective `f` on `Matrix.stiefelMatrixSet n r`, `μ = 1 / (4 * L)` (`0 < L`),
stepsize `0 < γ ≤ 1`, a retraction `Rtr` satisfying `Matrix.HasStiefelRetractionBounds Rtr k₁ k₂`,
and a tangent step `Δ ∈ Matrix.stiefelTangentSubspace U` with `‖Δ‖ ≤ L` satisfying the curvature
inequality with `W = stiefelProxPoint f μ U`,
`stiefelMoreauEnvelope f μ (Rtr U (-(γ • Δ))) - stiefelMoreauEnvelope f μ U ≤`
`-(γ / 4) * stiefelMoreauGap f μ U ^ 2 + (2 * k₂ ^ 2 * L ^ 4 + 2 * k₁ ^ 2 * L ^ 3) * γ ^ 2`. -/
theorem stiefelMoreauEnvelope_step_le {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {f : Matrix n r ℝ → ℝ} {Rtr : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ}
    {L μ γ k₁ k₂ c_curv : ℝ} {U Δ : Matrix n r ℝ}
    (hL : 0 < L) (hμ : μ = 1 / (4 * L)) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (hU : U ∈ Matrix.stiefelMatrixSet n r)
    (hΔ : Δ ∈ Matrix.stiefelTangentSubspace U) (hΔ_norm : ‖Δ‖ ≤ L)
    (hR : Matrix.HasStiefelRetractionBounds Rtr k₁ k₂)
    (hf : ContinuousOn f (Matrix.stiefelMatrixSet n r))
    (hcurv : ⟪Δ, stiefelProxPoint f μ U - U⟫ ≤
      f (stiefelProxPoint f μ U) - f U + c_curv * L * ‖stiefelProxPoint f μ U - U‖ ^ 2)
    (hc : c_curv ≤ 7 / 8 ∨ (c_curv ≤ 9 / 10 ∧ ‖Δ‖ ≤ L / 2) ∨
      c_curv ≤ 9 / 10 - (4 / 3) * (‖Δ‖ / L) ^ 2) :
    stiefelMoreauEnvelope f μ (Rtr U (-(γ • Δ))) - stiefelMoreauEnvelope f μ U ≤
      -(γ / 4) * stiefelMoreauGap f μ U ^ 2 +
        (2 * k₂ ^ 2 * L ^ 4 + 2 * k₁ ^ 2 * L ^ 3) * γ ^ 2 := by
  have hcard : Fintype.card r ≤ Fintype.card n :=
    (Matrix.stiefelMatrixSet_nonempty_iff n r).mp ⟨U, hU⟩
  have hex : ∃ W', IsStiefelProxPoint f μ U W' :=
    exists_isStiefelProxPoint_of_continuousOn hcard hf
  set W := stiefelProxPoint f μ U
  have hW : IsStiefelProxPoint f μ U W := isStiefelProxPoint_stiefelProxPoint hex
  set V : Matrix n r ℝ := -(γ • Δ)
  set U' : Matrix n r ℝ := Rtr U V
  have hV_tan : V ∈ Matrix.stiefelTangentSubspace U :=
    neg_smul_mem_stiefelTangentSubspace hΔ γ
  have hEnvU : stiefelMoreauEnvelope f μ U = f W + (1 / (2 * μ)) * ‖W - U‖ ^ 2 :=
    stiefelMoreauEnvelope_eq_of_isStiefelProxPoint hW
  have hEnvU' : stiefelMoreauEnvelope f μ U' ≤ f W + (1 / (2 * μ)) * ‖W - U'‖ ^ 2 :=
    stiefelMoreauEnvelope_le_of_mem hf hW.1
  have hhalf_mu : (1 / (2 * μ) : ℝ) = 2 * L := by
    rw [hμ]
    field_simp [hL.ne']
    ring
  have hfWU : f W - f U ≤ -2 * L * ‖W - U‖ ^ 2 := by
    have h1 := sub_le_neg_one_div_two_mul_of_isStiefelProxPoint hU hW
    rw [hhalf_mu] at h1
    linarith
  have hinner_Δ : ⟪Δ, W - U⟫ ≤ (-2 + c_curv) * L * ‖W - U‖ ^ 2 := by
    linarith
  have hV_norm : ‖V‖ = γ * ‖Δ‖ := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le]
  have hU'_diff : ‖U' - U‖ ≤ k₁ * γ * ‖Δ‖ := by
    have h1 := hR.norm_sub_le hU hV_tan
    rwa [hV_norm, ← mul_assoc] at h1
  have hU'_diff_sq : ‖U' - U‖ ^ 2 ≤ k₁ ^ 2 * γ ^ 2 * ‖Δ‖ ^ 2 := by
    have hnonneg : 0 ≤ k₁ * γ * ‖Δ‖ :=
      mul_nonneg (mul_nonneg hR.k₁_pos.le hγ_pos.le) (norm_nonneg Δ)
    calc ‖U' - U‖ ^ 2 ≤ (k₁ * γ * ‖Δ‖) ^ 2 := (sq_le_sq₀ (norm_nonneg _) hnonneg).mpr hU'_diff
      _ = k₁ ^ 2 * γ ^ 2 * ‖Δ‖ ^ 2 := by ring
  have hU'_quad : ‖U' - U - V‖ ≤ (1 / 2 : ℝ) * k₂ * γ ^ 2 * ‖Δ‖ ^ 2 := by
    have h1 := hR.norm_sub_sub_le hU hV_tan
    rw [hV_norm] at h1
    calc ‖U' - U - V‖ ≤ (1 / 2 : ℝ) * k₂ * (γ * ‖Δ‖) ^ 2 := h1
      _ = (1 / 2 : ℝ) * k₂ * γ ^ 2 * ‖Δ‖ ^ 2 := by ring
  have hinner_split : ⟪U' - U, U - W⟫ = ⟪U' - U - V, U - W⟫ + γ * ⟪Δ, W - U⟫ := by
    have hvec : U' - U = (U' - U - V) - (γ • Δ) := by
      dsimp only [V]
      abel
    have h1 : ⟪(U' - U - V) - (γ • Δ), U - W⟫ =
        ⟪U' - U - V, U - W⟫ - ⟪γ • Δ, U - W⟫ := inner_sub_left _ _ _
    have h2 : ⟪γ • Δ, U - W⟫ = γ * ⟪Δ, U - W⟫ := by
      simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_smul,
        RCLike.star_def, conj_trivial, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have h3 : ⟪Δ, U - W⟫ = -⟪Δ, W - U⟫ := by
      rw [← neg_sub W U, inner_neg_right]
    conv_lhs => rw [hvec]
    rw [h1, h2, h3]
    ring
  have hinner_cs : ⟪U' - U - V, U - W⟫ ≤ (1 / 2 : ℝ) * k₂ * γ ^ 2 * ‖Δ‖ ^ 2 * ‖W - U‖ := by
    have h1 := real_inner_le_norm (U' - U - V) (U - W)
    rw [norm_sub_rev U W] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hU'_quad (norm_nonneg (W - U)))
  have hinner_bound : ⟪U' - U, U - W⟫ ≤
      (1 / 2 : ℝ) * k₂ * γ ^ 2 * ‖Δ‖ ^ 2 * ‖W - U‖ + γ * (-2 + c_curv) * L * ‖W - U‖ ^ 2 := by
    have h2 : γ * ⟪Δ, W - U⟫ ≤ γ * (-2 + c_curv) * L * ‖W - U‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hinner_Δ hγ_pos.le
      linarith
    linarith
  have hnorm_sq_diff : ‖W - U'‖ ^ 2 - ‖W - U‖ ^ 2 = ‖U' - U‖ ^ 2 + 2 * ⟪U' - U, U - W⟫ := by
    have hvec : U' - W = (U' - U) + (U - W) := by abel
    rw [norm_sub_rev W U', norm_sub_rev W U, hvec, norm_add_sq_real]
    ring
  have hEnv_diff : stiefelMoreauEnvelope f μ U' - stiefelMoreauEnvelope f μ U ≤
      2 * k₁ ^ 2 * L * ‖Δ‖ ^ 2 * γ ^ 2 + 2 * k₂ * L * ‖Δ‖ ^ 2 * γ ^ 2 * ‖W - U‖ +
        4 * (-2 + c_curv) * γ * L ^ 2 * ‖W - U‖ ^ 2 := by
    have h1 : stiefelMoreauEnvelope f μ U' - stiefelMoreauEnvelope f μ U ≤
        2 * L * (‖W - U'‖ ^ 2 - ‖W - U‖ ^ 2) := by
      have hEnvU'_L : stiefelMoreauEnvelope f μ U' ≤ f W + 2 * L * ‖W - U'‖ ^ 2 := by
        simpa only [hhalf_mu] using hEnvU'
      have hEnvU_L : stiefelMoreauEnvelope f μ U = f W + 2 * L * ‖W - U‖ ^ 2 := by
        rw [hEnvU, hhalf_mu]
      linarith
    rw [hnorm_sq_diff] at h1
    have h2 : 2 * L * (‖U' - U‖ ^ 2 + 2 * ⟪U' - U, U - W⟫) ≤
        2 * L * (k₁ ^ 2 * γ ^ 2 * ‖Δ‖ ^ 2 +
          2 * ((1 / 2 : ℝ) * k₂ * γ ^ 2 * ‖Δ‖ ^ 2 * ‖W - U‖ +
            γ * (-2 + c_curv) * L * ‖W - U‖ ^ 2)) := by
      gcongr
    linarith
  have hk₁_term : 2 * k₁ ^ 2 * L * ‖Δ‖ ^ 2 * γ ^ 2 ≤ 2 * k₁ ^ 2 * L ^ 3 * γ ^ 2 := by
    have hΔsq : ‖Δ‖ ^ 2 ≤ L ^ 2 := (sq_le_sq₀ (norm_nonneg Δ) hL.le).mpr hΔ_norm
    have hnonneg : 0 ≤ 2 * k₁ ^ 2 * L * γ ^ 2 := by positivity
    calc 2 * k₁ ^ 2 * L * ‖Δ‖ ^ 2 * γ ^ 2
        = (2 * k₁ ^ 2 * L * γ ^ 2) * ‖Δ‖ ^ 2 := by ring
      _ ≤ (2 * k₁ ^ 2 * L * γ ^ 2) * L ^ 2 := mul_le_mul_of_nonneg_left hΔsq hnonneg
      _ = 2 * k₁ ^ 2 * L ^ 3 * γ ^ 2 := by ring
  have hcurv_quad := scalar_curv_quad_bound hL hγ_pos hγ_le hR.k₂_pos (norm_nonneg Δ) hΔ_norm
    (norm_nonneg (W - U)) hc
  have hgap_sq : -(γ / 4) * stiefelMoreauGap f μ U ^ 2 = -4 * γ * L ^ 2 * ‖W - U‖ ^ 2 := by
    rw [stiefelMoreauGap_def]
    change -(γ / 4) * (‖W - U‖ / μ) ^ 2 = -4 * γ * L ^ 2 * ‖W - U‖ ^ 2
    rw [hμ]
    field_simp [hL.ne']
  rw [hgap_sq]
  linarith

/-- Specialization of `Optimization.stiefelMoreauEnvelope_step_le` to the polar retraction
`fun X Δ ↦ Matrix.stiefelPolarFactor (X + Δ)` (`k₁ = 1`, `k₂ = 1`), yielding step error constant
`2 * L ^ 3 * (L + 1) * γ ^ 2`. -/
theorem stiefelMoreauEnvelope_polar_step_le {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {f : Matrix n r ℝ → ℝ} {L μ γ c_curv : ℝ} {U Δ : Matrix n r ℝ}
    (hL : 0 < L) (hμ : μ = 1 / (4 * L)) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (hU : U ∈ Matrix.stiefelMatrixSet n r)
    (hΔ : Δ ∈ Matrix.stiefelTangentSubspace U) (hΔ_norm : ‖Δ‖ ≤ L)
    (hf : ContinuousOn f (Matrix.stiefelMatrixSet n r))
    (hcurv : ⟪Δ, stiefelProxPoint f μ U - U⟫ ≤
      f (stiefelProxPoint f μ U) - f U + c_curv * L * ‖stiefelProxPoint f μ U - U‖ ^ 2)
    (hc : c_curv ≤ 7 / 8 ∨ (c_curv ≤ 9 / 10 ∧ ‖Δ‖ ≤ L / 2) ∨
      c_curv ≤ 9 / 10 - (4 / 3) * (‖Δ‖ / L) ^ 2) :
    stiefelMoreauEnvelope f μ (Matrix.stiefelPolarFactor (U + (-(γ • Δ)))) -
        stiefelMoreauEnvelope f μ U ≤
      -(γ / 4) * stiefelMoreauGap f μ U ^ 2 + 2 * L ^ 3 * (L + 1) * γ ^ 2 := by
  have hstep := stiefelMoreauEnvelope_step_le hL hμ hγ_pos hγ_le hU hΔ hΔ_norm
    Matrix.hasStiefelRetractionBounds_polar hf hcurv hc
  have hconst : (2 * (1 : ℝ) ^ 2 * L ^ 4 + 2 * (1 : ℝ) ^ 2 * L ^ 3) * γ ^ 2 =
      2 * L ^ 3 * (L + 1) * γ ^ 2 := by ring
  rwa [hconst] at hstep

/-- **Convergence of retraction-based nonsmooth Stiefel subgradient descent**:
with `μ = 1 / (4 * L)` (`0 < L`) and stepsize `γ = 1 / Real.sqrt (τ + 1)` over `τ + 1` steps, if
`stiefelMoreauEnvelope f μ U ≥ F_min` on `Matrix.stiefelMatrixSet n r` and the subgradient field
satisfies `‖subgrad U‖ ≤ L` and the curvature-subgradient inequality at `stiefelProxPoint f μ U`,
then some iterate `t ∈ Finset.range (τ + 1)` achieves Moreau stationarity gap at most
`2 * Real.sqrt (stiefelMoreauEnvelope f μ U₀ - F_min + (2 * k₂ ^ 2 * L ^ 4 + 2 * k₁ ^ 2 * L ^ 3))`
divided by `(τ + 1 : ℝ) ^ (1 / 4 : ℝ)`. -/
theorem stiefelSubgradDescent_convergence {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {f : Matrix n r ℝ → ℝ} {Rtr : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ}
    {subgrad : Matrix n r ℝ → Matrix n r ℝ} {L μ γ k₁ k₂ c_curv F_min : ℝ}
    {U₀ : Matrix n r ℝ} (τ : ℕ)
    (hL : 0 < L) (hμ : μ = 1 / (4 * L)) (hγ : γ = 1 / Real.sqrt (τ + 1))
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet n r)
    (hR : Matrix.HasStiefelRetractionBounds Rtr k₁ k₂)
    (hf : ContinuousOn f (Matrix.stiefelMatrixSet n r))
    (hFmin : ∀ U ∈ Matrix.stiefelMatrixSet n r, F_min ≤ stiefelMoreauEnvelope f μ U)
    (hsub_tan : ∀ U ∈ Matrix.stiefelMatrixSet n r,
      subgrad U ∈ Matrix.stiefelTangentSubspace U)
    (hsub_norm : ∀ U ∈ Matrix.stiefelMatrixSet n r, ‖subgrad U‖ ≤ L)
    (hcurv : ∀ U ∈ Matrix.stiefelMatrixSet n r,
      ⟪subgrad U, stiefelProxPoint f μ U - U⟫ ≤
        f (stiefelProxPoint f μ U) - f U + c_curv * L * ‖stiefelProxPoint f μ U - U‖ ^ 2)
    (hc : ∀ U ∈ Matrix.stiefelMatrixSet n r,
      c_curv ≤ 7 / 8 ∨ (c_curv ≤ 9 / 10 ∧ ‖subgrad U‖ ≤ L / 2) ∨
        c_curv ≤ 9 / 10 - (4 / 3) * (‖subgrad U‖ / L) ^ 2) :
    ∃ t ∈ Finset.range (τ + 1),
      stiefelMoreauGap f μ (stiefelSubgradDescentSeq Rtr subgrad γ U₀ t) ≤
        2 * Real.sqrt (stiefelMoreauEnvelope f μ U₀ - F_min +
          (2 * k₂ ^ 2 * L ^ 4 + 2 * k₁ ^ 2 * L ^ 3)) / ((τ + 1 : ℝ) ^ (1 / 4 : ℝ)) := by
  set T : ℝ := (τ : ℝ) + 1
  have hT_ge : (1 : ℝ) ≤ T := by
    have hτ : (0 : ℝ) ≤ (τ : ℝ) := Nat.cast_nonneg τ
    linarith
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge
  have hsqrtT_ge : (1 : ℝ) ≤ Real.sqrt T := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hT_ge
  have hsqrtT_pos : 0 < Real.sqrt T := lt_of_lt_of_le zero_lt_one hsqrtT_ge
  have hγ_eq : γ = 1 / Real.sqrt T := hγ
  have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
  have hγ_le : γ ≤ 1 := by
    rw [hγ_eq, div_le_one hsqrtT_pos]
    exact hsqrtT_ge
  have hγ_sq : γ ^ 2 = 1 / T := by
    rw [hγ_eq, div_pow, one_pow, Real.sq_sqrt hT_pos.le]
  set U : ℕ → Matrix n r ℝ := stiefelSubgradDescentSeq Rtr subgrad γ U₀
  have hU_mem : ∀ t : ℕ, U t ∈ Matrix.stiefelMatrixSet n r :=
    stiefelSubgradDescentSeq_mem hU₀ (fun U hU Δ hΔ ↦ hR.mem_stiefelMatrixSet hU hΔ) hsub_tan
  set C : ℝ := 2 * k₂ ^ 2 * L ^ 4 + 2 * k₁ ^ 2 * L ^ 3
  have hstep : ∀ t : ℕ, (γ / 4) * stiefelMoreauGap f μ (U t) ^ 2 ≤
      (stiefelMoreauEnvelope f μ (U t) - stiefelMoreauEnvelope f μ (U (t + 1))) + C * γ ^ 2 := by
    intro t
    have hUt := hU_mem t
    have hs := stiefelMoreauEnvelope_step_le hL hμ hγ_pos hγ_le hUt (hsub_tan _ hUt)
      (hsub_norm _ hUt) hR hf (hcurv _ hUt) (hc _ hUt)
    change stiefelMoreauEnvelope f μ (U (t + 1)) - stiefelMoreauEnvelope f μ (U t) ≤
      -(γ / 4) * stiefelMoreauGap f μ (U t) ^ 2 + C * γ ^ 2 at hs
    linarith
  have hsum_le : ∑ t ∈ Finset.range (τ + 1), (γ / 4) * stiefelMoreauGap f μ (U t) ^ 2 ≤
      (stiefelMoreauEnvelope f μ U₀ - F_min) + C := by
    have h1 : ∑ t ∈ Finset.range (τ + 1), (γ / 4) * stiefelMoreauGap f μ (U t) ^ 2 ≤
        ∑ t ∈ Finset.range (τ + 1),
          ((stiefelMoreauEnvelope f μ (U t) - stiefelMoreauEnvelope f μ (U (t + 1))) +
            C * γ ^ 2) :=
      Finset.sum_le_sum fun t _ ↦ hstep t
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun t ↦ stiefelMoreauEnvelope f μ (U t)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have h0 : U 0 = U₀ := stiefelSubgradDescentSeq_zero Rtr subgrad γ U₀
    have hF : F_min ≤ stiefelMoreauEnvelope f μ (U (τ + 1)) := hFmin _ (hU_mem (τ + 1))
    have hC_term : ((τ + 1 : ℕ) : ℝ) * (C * γ ^ 2) = C := by
      push_cast
      change T * (C * γ ^ 2) = C
      rw [hγ_sq]
      field_simp [hT_pos.ne']
    rw [h0, hC_term] at h1
    linarith
  set M : ℝ := stiefelMoreauEnvelope f μ U₀ - F_min + C
  have hM_nn : 0 ≤ M := by
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range (τ + 1),
        (γ / 4) * stiefelMoreauGap f μ (U t) ^ 2 :=
      Finset.sum_nonneg fun t _ ↦ by positivity
    linarith
  set rpowT : ℝ := T ^ (1 / 4 : ℝ)
  have hrpowT_pos : 0 < rpowT := Real.rpow_pos_of_pos hT_pos _
  set B : ℝ := 2 * Real.sqrt M / rpowT
  have hB_nn : 0 ≤ B := by positivity
  by_contra hno
  push Not at hno
  have hlt_sq : ∀ t ∈ Finset.range (τ + 1),
      (γ / 4) * B ^ 2 < (γ / 4) * stiefelMoreauGap f μ (U t) ^ 2 := by
    intro t ht
    have hlt : B < stiefelMoreauGap f μ (U t) := hno t ht
    have hsq : B ^ 2 < stiefelMoreauGap f μ (U t) ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_left hsq (by positivity)
  have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.nonempty_range_add_one hlt_sq
  have hrpowT_sq : rpowT ^ 2 = Real.sqrt T := by
    dsimp only [rpowT]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le, Real.sqrt_eq_rpow]
    norm_num
  have hB_sq : B ^ 2 = 4 * M * γ := by
    dsimp only [B]
    rw [div_pow, mul_pow, Real.sq_sqrt hM_nn, hrpowT_sq, hγ_eq]
    ring
  have hconst_sum : ∑ _t ∈ Finset.range (τ + 1), (γ / 4) * B ^ 2 = M := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hB_sq]
    push_cast
    change T * ((γ / 4) * (4 * M * γ)) = M
    have hcalc : T * ((γ / 4) * (4 * M * γ)) = T * γ ^ 2 * M := by ring
    rw [hcalc, hγ_sq]
    field_simp [hT_pos.ne']
  rw [hconst_sum] at hsum_lt
  linarith

/-- `Finset.inf'` formulation of `Optimization.stiefelSubgradDescent_convergence` over
`t ∈ Finset.range (τ + 1)`. -/
theorem stiefelSubgradDescent_inf_le {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {f : Matrix n r ℝ → ℝ} {Rtr : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ}
    {subgrad : Matrix n r ℝ → Matrix n r ℝ} {L μ γ k₁ k₂ c_curv F_min : ℝ}
    {U₀ : Matrix n r ℝ} (τ : ℕ)
    (hL : 0 < L) (hμ : μ = 1 / (4 * L)) (hγ : γ = 1 / Real.sqrt (τ + 1))
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet n r)
    (hR : Matrix.HasStiefelRetractionBounds Rtr k₁ k₂)
    (hf : ContinuousOn f (Matrix.stiefelMatrixSet n r))
    (hFmin : ∀ U ∈ Matrix.stiefelMatrixSet n r, F_min ≤ stiefelMoreauEnvelope f μ U)
    (hsub_tan : ∀ U ∈ Matrix.stiefelMatrixSet n r,
      subgrad U ∈ Matrix.stiefelTangentSubspace U)
    (hsub_norm : ∀ U ∈ Matrix.stiefelMatrixSet n r, ‖subgrad U‖ ≤ L)
    (hcurv : ∀ U ∈ Matrix.stiefelMatrixSet n r,
      ⟪subgrad U, stiefelProxPoint f μ U - U⟫ ≤
        f (stiefelProxPoint f μ U) - f U + c_curv * L * ‖stiefelProxPoint f μ U - U‖ ^ 2)
    (hc : ∀ U ∈ Matrix.stiefelMatrixSet n r,
      c_curv ≤ 7 / 8 ∨ (c_curv ≤ 9 / 10 ∧ ‖subgrad U‖ ≤ L / 2) ∨
        c_curv ≤ 9 / 10 - (4 / 3) * (‖subgrad U‖ / L) ^ 2) :
    (Finset.range (τ + 1)).inf' Finset.nonempty_range_add_one
        (fun t ↦ stiefelMoreauGap f μ (stiefelSubgradDescentSeq Rtr subgrad γ U₀ t)) ≤
      2 * Real.sqrt (stiefelMoreauEnvelope f μ U₀ - F_min +
        (2 * k₂ ^ 2 * L ^ 4 + 2 * k₁ ^ 2 * L ^ 3)) / ((τ + 1 : ℝ) ^ (1 / 4 : ℝ)) := by
  obtain ⟨t, ht, hle⟩ := stiefelSubgradDescent_convergence τ hL hμ hγ hU₀ hR hf hFmin
    hsub_tan hsub_norm hcurv hc
  exact (Finset.inf'_le
    (fun s ↦ stiefelMoreauGap f μ (stiefelSubgradDescentSeq Rtr subgrad γ U₀ s)) ht).trans hle

/-- `sInf` formulation of `Optimization.stiefelSubgradDescent_convergence` over the image of
`Finset.range (τ + 1)`. -/
theorem stiefelSubgradDescent_sInf_le {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {f : Matrix n r ℝ → ℝ} {Rtr : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ}
    {subgrad : Matrix n r ℝ → Matrix n r ℝ} {L μ γ k₁ k₂ c_curv F_min : ℝ}
    {U₀ : Matrix n r ℝ} (τ : ℕ)
    (hL : 0 < L) (hμ : μ = 1 / (4 * L)) (hγ : γ = 1 / Real.sqrt (τ + 1))
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet n r)
    (hR : Matrix.HasStiefelRetractionBounds Rtr k₁ k₂)
    (hf : ContinuousOn f (Matrix.stiefelMatrixSet n r))
    (hFmin : ∀ U ∈ Matrix.stiefelMatrixSet n r, F_min ≤ stiefelMoreauEnvelope f μ U)
    (hsub_tan : ∀ U ∈ Matrix.stiefelMatrixSet n r,
      subgrad U ∈ Matrix.stiefelTangentSubspace U)
    (hsub_norm : ∀ U ∈ Matrix.stiefelMatrixSet n r, ‖subgrad U‖ ≤ L)
    (hcurv : ∀ U ∈ Matrix.stiefelMatrixSet n r,
      ⟪subgrad U, stiefelProxPoint f μ U - U⟫ ≤
        f (stiefelProxPoint f μ U) - f U + c_curv * L * ‖stiefelProxPoint f μ U - U‖ ^ 2)
    (hc : ∀ U ∈ Matrix.stiefelMatrixSet n r,
      c_curv ≤ 7 / 8 ∨ (c_curv ≤ 9 / 10 ∧ ‖subgrad U‖ ≤ L / 2) ∨
        c_curv ≤ 9 / 10 - (4 / 3) * (‖subgrad U‖ / L) ^ 2) :
    sInf ((fun t ↦ stiefelMoreauGap f μ (stiefelSubgradDescentSeq Rtr subgrad γ U₀ t)) ''
        ((Finset.range (τ + 1) : Finset ℕ) : Set ℕ)) ≤
      2 * Real.sqrt (stiefelMoreauEnvelope f μ U₀ - F_min +
        (2 * k₂ ^ 2 * L ^ 4 + 2 * k₁ ^ 2 * L ^ 3)) / ((τ + 1 : ℝ) ^ (1 / 4 : ℝ)) := by
  obtain ⟨t, ht, hle⟩ := stiefelSubgradDescent_convergence τ hL hμ hγ hU₀ hR hf hFmin
    hsub_tan hsub_norm hcurv hc
  have hbdd : BddBelow ((fun s ↦ stiefelMoreauGap f μ
      (stiefelSubgradDescentSeq Rtr subgrad γ U₀ s)) ''
      ((Finset.range (τ + 1) : Finset ℕ) : Set ℕ)) :=
    Set.Finite.bddBelow ((Finset.finite_toSet _).image _)
  exact (csInf_le hbdd ⟨t, ht, rfl⟩).trans hle

end SubgradientDescent

/-! ### 3. Nontrivial `Fin 2 × Fin 1` positive and negative witnesses -/

section Witnesses

private lemma real_frobenius_inner_fin2_fin1 (A B : Matrix (Fin 2) (Fin 1) ℝ) :
    ⟪A, B⟫ = A 0 0 * B 0 0 + A 1 0 * B 1 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two]
  simp

private lemma frobenius_norm_sq_fin2_fin1 (A : Matrix (Fin 2) (Fin 1) ℝ) :
    ‖A‖ ^ 2 = A 0 0 ^ 2 + A 1 0 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, real_frobenius_inner_fin2_fin1]
  ring

private lemma mem_stiefelMatrixSet_fin2_fin1_iff (W : Matrix (Fin 2) (Fin 1) ℝ) :
    W ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ↔ W 0 0 ^ 2 + W 1 0 ^ 2 = 1 := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h00 := congr_fun (congr_fun h 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_two, Fin.isValue] at h00
    linarith
  · ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_two, Fin.isValue]
    change W 0 0 * W 0 0 + W 1 0 * W 1 0 = 1
    linarith

/-- Concrete positive and negative witness on `Matrix (Fin 2) (Fin 1) ℝ`:
for the nonsmooth objective `f W = -(9 / 10) * W 0 0 + |W 1 0 - 40 / 41|` with `L = 1` and
`μ = 1 / 4` at `U = !![0; 1]`:
1. `U ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1)` and `W_* = !![9 / 41; 40 / 41]` is the unique
   Stiefel proximal point (`stiefelProxPoint f (1 / 4) U = W_*`), with exact Moreau envelope
   `stiefelMoreauEnvelope f (1 / 4) U = -1 / 10` and stationarity gap
   `stiefelMoreauGap f (1 / 4) U = 4 * Real.sqrt (2 / 41) > 0`.
2. At `Δ = !![-9 / 10; 0] ∈ Matrix.stiefelTangentSubspace U`, the curvature-subgradient inequality
   holds with `c_curv = 1 / 2 ≤ 7 / 8` and `‖Δ‖ = 9 / 10 ≤ 1`, so the polar retraction satisfies
   the one-step Moreau descent inequality (`γ = 1 / 100`).
3. Both the constant zero map `Rtr_zero` and the manifold-preserving jump map
   `Rtr_jump _ _ = !![-1; 0]` fail `Matrix.HasStiefelRetractionBounds` for all `k₁, k₂ : ℝ` and
   strictly violate the one-step Moreau descent bound at `γ = 1 / 100`. -/
theorem stiefelSubgradient_witness_fin2_fin1 :
    let f : Matrix (Fin 2) (Fin 1) ℝ → ℝ :=
      fun W ↦ -(9 / 10 : ℝ) * W 0 0 + |W 1 0 - 40 / 41|
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let W_star : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then (9 / 41 : ℝ) else 40 / 41
    let Δ : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then -(9 / 10 : ℝ) else 0
    let Rtr_zero : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 1) ℝ →
        Matrix (Fin 2) (Fin 1) ℝ := fun _ _ ↦ 0
    let Rtr_jump : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 1) ℝ →
        Matrix (Fin 2) (Fin 1) ℝ := fun _ _ ↦ Matrix.of fun i _ ↦ if i = 0 then -1 else 0
    let γ : ℝ := 1 / 100
    U ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
      stiefelProxPoint f (1 / 4) U = W_star ∧
      stiefelMoreauEnvelope f (1 / 4) U = -(1 / 10 : ℝ) ∧
      stiefelMoreauGap f (1 / 4) U = 4 * Real.sqrt (2 / 41) ∧
      0 < stiefelMoreauGap f (1 / 4) U ∧
      stiefelMoreauEnvelope f (1 / 4) (Matrix.stiefelPolarFactor (U + (-(γ • Δ)))) -
          stiefelMoreauEnvelope f (1 / 4) U ≤
        -(γ / 4) * stiefelMoreauGap f (1 / 4) U ^ 2 + 4 * γ ^ 2 ∧
      (∀ k₁ k₂ : ℝ, ¬ Matrix.HasStiefelRetractionBounds Rtr_zero k₁ k₂) ∧
      (∀ k₁ k₂ : ℝ, ¬ Matrix.HasStiefelRetractionBounds Rtr_jump k₁ k₂) ∧
      ¬ (stiefelMoreauEnvelope f (1 / 4) (Rtr_zero U (-(γ • Δ))) -
          stiefelMoreauEnvelope f (1 / 4) U ≤
        -(γ / 4) * stiefelMoreauGap f (1 / 4) U ^ 2 + 4 * γ ^ 2) ∧
      ¬ (stiefelMoreauEnvelope f (1 / 4) (Rtr_jump U (-(γ • Δ))) -
          stiefelMoreauEnvelope f (1 / 4) U ≤
        -(γ / 4) * stiefelMoreauGap f (1 / 4) U ^ 2 + 4 * γ ^ 2) := by
  intro f U W_star Δ Rtr_zero Rtr_jump γ
  have hU_mem : U ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [mem_stiefelMatrixSet_fin2_fin1_iff]
    simp [U]
  have hW_star_mem : W_star ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [mem_stiefelMatrixSet_fin2_fin1_iff]
    simp only [W_star, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    norm_num
  have h_obj_id : ∀ W : Matrix (Fin 2) (Fin 1) ℝ,
      W ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) →
      f W + (1 / (2 * (1 / 4 : ℝ))) * ‖W - U‖ ^ 2 =
        -(1 / 10 : ℝ) + (1 / 820 : ℝ) *
          ((9 - 41 * W 0 0) ^ 2 + (40 - 41 * W 1 0) ^ 2) + |W 1 0 - 40 / 41| := by
    intro W hW
    rw [mem_stiefelMatrixSet_fin2_fin1_iff] at hW
    have hnorm : ‖W - U‖ ^ 2 = (W 0 0 - 0) ^ 2 + (W 1 0 - 1) ^ 2 := by
      rw [frobenius_norm_sq_fin2_fin1]
      simp [U]
    dsimp only [f]
    rw [hnorm]
    have hcoef : (1 / (2 * (1 / 4 : ℝ))) = 2 := by norm_num
    have hpoly : -(9 / 10 : ℝ) * W 0 0 + 2 * ((W 0 0 - 0) ^ 2 + (W 1 0 - 1) ^ 2) =
        -(1 / 10 : ℝ) + (1 / 820 : ℝ) *
          ((9 - 41 * W 0 0) ^ 2 + (40 - 41 * W 1 0) ^ 2) := by
      linear_combination (-1 / 20 : ℝ) * hW
    linarith
  have h_obj_ge : ∀ W : Matrix (Fin 2) (Fin 1) ℝ,
      W ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) →
      -(1 / 10 : ℝ) ≤ f W + (1 / (2 * (1 / 4 : ℝ))) * ‖W - U‖ ^ 2 := by
    intro W hW
    rw [h_obj_id W hW]
    have h1 : (0 : ℝ) ≤ (1 / 820 : ℝ) * ((9 - 41 * W 0 0) ^ 2 + (40 - 41 * W 1 0) ^ 2) := by
      positivity
    have h2 : (0 : ℝ) ≤ |W 1 0 - 40 / 41| := abs_nonneg _
    linarith
  have h_obj_W_star : f W_star + (1 / (2 * (1 / 4 : ℝ))) * ‖W_star - U‖ ^ 2 = -(1 / 10 : ℝ) := by
    rw [h_obj_id W_star hW_star_mem]
    simp only [W_star, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    norm_num
  have hprox_star : IsStiefelProxPoint f (1 / 4) U W_star := by
    refine ⟨hW_star_mem, fun Z hZ ↦ ?_⟩
    rw [h_obj_W_star]
    exact h_obj_ge Z hZ
  have hprox_uniq : ∀ W : Matrix (Fin 2) (Fin 1) ℝ,
      IsStiefelProxPoint f (1 / 4) U W → W = W_star := by
    intro W hW
    have hle := hW.2 W_star hW_star_mem
    rw [h_obj_W_star, h_obj_id W hW.1] at hle
    have hsq0 : (9 - 41 * W 0 0) ^ 2 + (40 - 41 * W 1 0) ^ 2 ≤ 0 := by
      have habs : (0 : ℝ) ≤ |W 1 0 - 40 / 41| := abs_nonneg _
      linarith
    have h00 : W 0 0 = 9 / 41 := by
      nlinarith [sq_nonneg (9 - 41 * W 0 0), sq_nonneg (40 - 41 * W 1 0)]
    have h10 : W 1 0 = 40 / 41 := by
      nlinarith [sq_nonneg (9 - 41 * W 0 0), sq_nonneg (40 - 41 * W 1 0)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W_star, h00, h10]
  have hprox_eq : stiefelProxPoint f (1 / 4) U = W_star :=
    hprox_uniq _ (isStiefelProxPoint_stiefelProxPoint ⟨W_star, hprox_star⟩)
  have hEnv_eq : stiefelMoreauEnvelope f (1 / 4) U = -(1 / 10 : ℝ) := by
    rw [stiefelMoreauEnvelope_eq_of_isStiefelProxPoint hprox_star, h_obj_W_star]
  have hdiff_norm : ‖W_star - U‖ = Real.sqrt (2 / 41) := by
    rw [← Real.sqrt_sq (norm_nonneg _), frobenius_norm_sq_fin2_fin1]
    simp only [Matrix.sub_apply, W_star, U, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero]
    norm_num
  have hgap_eq : stiefelMoreauGap f (1 / 4) U = 4 * Real.sqrt (2 / 41) := by
    rw [stiefelMoreauGap_def, hprox_eq, hdiff_norm]
    ring
  have hgap_pos : 0 < stiefelMoreauGap f (1 / 4) U := by
    rw [hgap_eq]
    positivity
  have hΔ_tan : Δ ∈ Matrix.stiefelTangentSubspace U := by
    rw [Matrix.mem_stiefelTangentSubspace_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [Δ, U, Matrix.mul_apply]
  have hΔ_norm : ‖Δ‖ ≤ 1 := by
    have hsq : ‖Δ‖ ^ 2 ≤ 1 ^ 2 := by
      rw [frobenius_norm_sq_fin2_fin1]
      simp only [Δ, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      norm_num
    exact (sq_le_sq₀ (norm_nonneg Δ) zero_le_one).mp hsq
  have hf_cont : ContinuousOn f (Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) := by
    refine Continuous.continuousOn ?_
    have h00 : Continuous (fun W : Matrix (Fin 2) (Fin 1) ℝ ↦ W 0 0) :=
      (continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 2))
    have h10 : Continuous (fun W : Matrix (Fin 2) (Fin 1) ℝ ↦ W 1 0) :=
      (continuous_apply (0 : Fin 1)).comp (continuous_apply (1 : Fin 2))
    exact (continuous_const.mul h00).add (continuous_abs.comp (h10.sub continuous_const))
  have hcurv : ⟪Δ, stiefelProxPoint f (1 / 4) U - U⟫ ≤
      f (stiefelProxPoint f (1 / 4) U) - f U +
        (1 / 2 : ℝ) * 1 * ‖stiefelProxPoint f (1 / 4) U - U‖ ^ 2 := by
    rw [hprox_eq, real_frobenius_inner_fin2_fin1, frobenius_norm_sq_fin2_fin1]
    simp only [Matrix.sub_apply, Δ, W_star, U, f, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero]
    norm_num
  have hpolar_step :
      stiefelMoreauEnvelope f (1 / 4) (Matrix.stiefelPolarFactor (U + (-(γ • Δ)))) -
          stiefelMoreauEnvelope f (1 / 4) U ≤
        -(γ / 4) * stiefelMoreauGap f (1 / 4) U ^ 2 + 4 * γ ^ 2 := by
    have hstep := stiefelMoreauEnvelope_polar_step_le (L := 1) (μ := 1 / 4) (γ := γ)
      (c_curv := 1 / 2) zero_lt_one (by norm_num) (by norm_num [γ]) (by norm_num [γ])
      hU_mem hΔ_tan hΔ_norm hf_cont hcurv (Or.inl (by norm_num))
    have h4 : (2 : ℝ) * 1 ^ 3 * (1 + 1) * γ ^ 2 = 4 * γ ^ 2 := by ring
    rwa [h4] at hstep
  have hnot_zero : ∀ k₁ k₂ : ℝ, ¬ Matrix.HasStiefelRetractionBounds Rtr_zero k₁ k₂ :=
    Matrix.not_hasStiefelRetractionBounds_zero (by decide)
  have hnot_jump : ∀ k₁ k₂ : ℝ, ¬ Matrix.HasStiefelRetractionBounds Rtr_jump k₁ k₂ := by
    intro k₁ k₂ hR
    have h0 := hR.norm_sub_le hU_mem (Submodule.zero_mem _)
    rw [norm_zero, mul_zero] at h0
    have h1 : ‖Rtr_jump U 0 - U‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg (Rtr_jump U 0 - U)]
    rw [frobenius_norm_sq_fin2_fin1] at h1
    simp only [Matrix.sub_apply, Rtr_jump, U, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero] at h1
    norm_num at h1
  have hrhs_neg : -(γ / 4) * stiefelMoreauGap f (1 / 4) U ^ 2 + 4 * γ ^ 2 < 0 := by
    rw [hgap_eq]
    have hsq : (4 * Real.sqrt (2 / 41)) ^ 2 = 32 / 41 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsq]
    norm_num [γ]
  have hviol_zero : ¬ (stiefelMoreauEnvelope f (1 / 4) (Rtr_zero U (-(γ • Δ))) -
      stiefelMoreauEnvelope f (1 / 4) U ≤
      -(γ / 4) * stiefelMoreauGap f (1 / 4) U ^ 2 + 4 * γ ^ 2) := by
    have hEnv0 : (11 / 10 : ℝ) ≤ stiefelMoreauEnvelope f (1 / 4) 0 := by
      rw [stiefelMoreauEnvelope_def]
      have hne : ((fun W : Matrix (Fin 2) (Fin 1) ℝ ↦
          f W + (1 / (2 * (1 / 4 : ℝ))) * ‖W - 0‖ ^ 2) ''
          Matrix.stiefelMatrixSet (Fin 2) (Fin 1)).Nonempty :=
        ⟨_, ⟨U, hU_mem, rfl⟩⟩
      refine le_csInf hne ?_
      rintro y ⟨W, hW, rfl⟩
      have hW_mem := (mem_stiefelMatrixSet_fin2_fin1_iff W).mp hW
      have hW0_le : W 0 0 ≤ 1 := by nlinarith [sq_nonneg (W 0 0 - 1), sq_nonneg (W 1 0)]
      have hnorm0 : ‖W - (0 : Matrix (Fin 2) (Fin 1) ℝ)‖ ^ 2 = 1 := by
        rw [sub_zero, frobenius_norm_sq_fin2_fin1, hW_mem]
      dsimp only [f]
      rw [hnorm0]
      have habs : (0 : ℝ) ≤ |W 1 0 - 40 / 41| := abs_nonneg _
      linarith
    change ¬ (stiefelMoreauEnvelope f (1 / 4) 0 - stiefelMoreauEnvelope f (1 / 4) U ≤ _)
    linarith
  have hviol_jump : ¬ (stiefelMoreauEnvelope f (1 / 4) (Rtr_jump U (-(γ • Δ))) -
      stiefelMoreauEnvelope f (1 / 4) U ≤
      -(γ / 4) * stiefelMoreauGap f (1 / 4) U ^ 2 + 4 * γ ^ 2) := by
    set X_bad : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then -1 else 0
    have hEnv_jump : (9 / 10 : ℝ) ≤ stiefelMoreauEnvelope f (1 / 4) X_bad := by
      rw [stiefelMoreauEnvelope_def]
      have hne : ((fun W : Matrix (Fin 2) (Fin 1) ℝ ↦
          f W + (1 / (2 * (1 / 4 : ℝ))) * ‖W - X_bad‖ ^ 2) ''
          Matrix.stiefelMatrixSet (Fin 2) (Fin 1)).Nonempty :=
        ⟨_, ⟨U, hU_mem, rfl⟩⟩
      refine le_csInf hne ?_
      rintro y ⟨W, hW, rfl⟩
      have hW_mem := (mem_stiefelMatrixSet_fin2_fin1_iff W).mp hW
      have hW0_ge : (-1 : ℝ) ≤ W 0 0 := by nlinarith [sq_nonneg (W 0 0 + 1), sq_nonneg (W 1 0)]
      have hnorm_bad : ‖W - X_bad‖ ^ 2 = 2 + 2 * W 0 0 := by
        rw [frobenius_norm_sq_fin2_fin1]
        simp only [Matrix.sub_apply, X_bad, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
        linarith
      dsimp only [f]
      rw [hnorm_bad]
      have habs : (0 : ℝ) ≤ |W 1 0 - 40 / 41| := abs_nonneg _
      linarith
    change ¬ (stiefelMoreauEnvelope f (1 / 4) X_bad - stiefelMoreauEnvelope f (1 / 4) U ≤ _)
    linarith
  exact ⟨hU_mem, hprox_eq, hEnv_eq, hgap_eq, hgap_pos, hpolar_step, hnot_zero, hnot_jump,
    hviol_zero, hviol_jump⟩

end Witnesses

end Optimization
