module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.InnerProductSpace.BlockPositivity
import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.Basic
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.RankOneNet
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Operator Riccati Differential Equations, Vigier Convergence, and Hamiltonian Invariant Subspaces

This module develops time-dependent linear Banach-space ODEs and invertible operator propagators,
global positive self-adjoint solutions of operator Riccati differential equations on real and
complex Hilbert spaces, Vigier's strong operator convergence theorem for antitone positive operator
families, and the existence of nontrivial closed invariant subspaces for bounded Hamiltonian
operator matrices `blockOp K Q P (-K†)` with `0 ≤ P` and `0 ≤ Q`.

## Main declarations

* `ODE.eqOn_Icc_of_hasDerivWithinAt_linear`, `ODE.exists_hasDerivWithinAt_linear_Icc`:
  existence and uniqueness for linear ODEs `x'(t) = A(t)(x(t)) + f(t)` on `[t₀, t₁]`.
* `ODE.eqOn_Ici_of_hasDerivWithinAt_neg_comp`, `ODE.exists_inv_linearOp_Ici`:
  global existence, uniqueness, and invertibility for `U'(t) = -(M(t) ∘L U(t))`, `U(t₀) = 1`.
* `ODE.IsOperatorRiccatiSolOn`, `ODE.isOperatorRiccatiSolOn_def`, `ODE.isOperatorRiccatiSolOn_iff`,
  `ODE.eqOn_Icc_of_isOperatorRiccatiSolOn`, `ODE.eqOn_Ici_of_isOperatorRiccatiSolOn`,
  `ODE.isSelfAdjoint_of_isOperatorRiccatiSolOn`, `ODE.nonneg_of_isOperatorRiccatiSolOn`,
  `ODE.exists_nonneg_operatorRiccati_Ici`, `ODE.monotoneOn_operatorRiccati_zero`:
  global existence, uniqueness, positivity, and monotonicity for operator Riccati equations
  `Y'(t) = R(t) + A(t) Y(t) + Y(t) A(t)† - Y(t) S(t) Y(t)` on Hilbert spaces over `RCLike 𝕜`.
* `ContinuousLinearMap.ringInverse_one_add_nonneg`,
  `ContinuousLinearMap.ringInverse_one_add_le_one`,
  `ContinuousLinearMap.ringInverse_one_add_antitone`,
  `ContinuousLinearMap.exists_tendsto_pointwise_of_antitoneOn_nonneg`:
  Loewner order inversion for `Y ↦ (1 + Y)⁻¹` and Vigier's strong convergence theorem.
* `ContinuousLinearMap.IsIntransitive`, `ContinuousLinearMap.symplecticJ`,
  `ContinuousLinearMap.hamiltonianOp`, `ContinuousLinearMap.IsHamiltonian`,
  `ContinuousLinearMap.isHamiltonian_def`, `ContinuousLinearMap.isHamiltonian_iff`,
  `ContinuousLinearMap.isHamiltonian_blockOp_iff`,
  `ContinuousLinearMap.isHamiltonian_hamiltonianOp`,
  `ContinuousLinearMap.isHamiltonian_iff_symplectic`,
  `ContinuousLinearMap.isIntransitive_hamiltonianOp`:
  bounded Hamiltonian operators, symplectic skew-adjointness characterization, and the invariant
  subspace theorem for `P, Q ≥ 0`.

## References

* Kui Ji, Zhenyue Wang, *Riccati Equations and the Third Problem of Halmos*, arXiv:2610.39605
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped InnerProduct InnerProductSpace NNReal

namespace ODE

/-! ### 1. Time-dependent linear ODEs and invertible operator propagators -/

private def clampIcc (a b s : ℝ) : ℝ := max a (min s b)

private lemma continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_id.min continuous_const)

private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (s : ℝ) : clampIcc a b s ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

private lemma clampIcc_eq {a b s : ℝ} (hs : s ∈ Icc a b) : clampIcc a b s = s := by
  simp only [clampIcc, min_eq_left hs.2, max_eq_right hs.1]

private lemma monotoneOn_of_hasDerivWithinAt_nonneg {s : Set ℝ} (hs : Convex ℝ s)
    {g g' : ℝ → ℝ} (hg : ∀ t ∈ s, HasDerivWithinAt g (g' t) s t)
    (hg' : ∀ t ∈ interior s, 0 ≤ g' t) : MonotoneOn g s :=
  monotoneOn_of_deriv_nonneg hs (fun t ht ↦ (hg t ht).continuousWithinAt)
    (fun t ht ↦ ((hg t (interior_subset ht)).mono interior_subset).differentiableWithinAt)
    fun t ht ↦ by
      rw [(((hg t (interior_subset ht)).mono interior_subset).hasDerivAt
        (isOpen_interior.mem_nhds ht)).deriv]
      exact hg' t ht

section LinearBanachODE

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedSpace 𝕜 X]

@[instance_reducible]
private def clmNormedAlgebraReal [IsScalarTower ℝ 𝕜 X] : NormedAlgebra ℝ (X →L[𝕜] X) :=
  { Algebra.ofModule (fun _ _ _ ↦ rfl) (fun r f g ↦ ContinuousLinearMap.ext fun x ↦ by
      change f (r • g x) = r • f (g x); rw [← algebraMap_smul 𝕜 r, map_smul, algebraMap_smul]) with
    norm_smul_le := norm_smul_le }

/-- Uniqueness for the time-dependent linear ODE `x'(t) = A(t)(x(t)) + f(t)` on a compact
interval `[t₀, t₁]`. -/
theorem eqOn_Icc_of_hasDerivWithinAt_linear {t₀ t₁ : ℝ}
    {A : ℝ → (X →L[𝕜] X)} (hA : ContinuousOn A (Icc t₀ t₁))
    {f x y : ℝ → X}
    (hx : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (A t (x t) + f t) (Icc t₀ t₁) t)
    (hy : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt y (A t (y t) + f t) (Icc t₀ t₁) t)
    (h0 : x t₀ = y t₀) :
    EqOn x y (Icc t₀ t₁) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  set K : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hLip : ∀ t ∈ Ico t₀ t₁, LipschitzOnWith K (fun z : X ↦ A t z + f t) univ := fun t ht ↦
    LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ by
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
      exact ((A t).le_opNorm _).trans <| mul_le_mul_of_nonneg_right
        ((hC t (Ico_subset_Icc_self ht)).trans (le_max_left C 0)) (norm_nonneg _)
  have hright {z : ℝ → X}
      (hz : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt z (A t (z t) + f t) (Icc t₀ t₁) t) :
      ∀ t ∈ Ico t₀ t₁, HasDerivWithinAt z (A t (z t) + f t) (Ici t) t := fun t ht ↦
    (hz t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ico_mem_nhdsGE ht.2) fun s hs ↦ ⟨ht.1.trans hs.1, hs.2.le⟩)
  exact ODE_solution_unique_of_mem_Icc_right hLip
    (fun t ht ↦ (hx t ht).continuousWithinAt) (hright hx) (fun _ _ ↦ mem_univ _)
    (fun t ht ↦ (hy t ht).continuousWithinAt) (hright hy) (fun _ _ ↦ mem_univ _) h0

/-- Existence of a continuously differentiable solution to the time-dependent linear initial value
problem `x'(t) = A(t)(x(t)) + f(t)`, `x(t₀) = x₀` on a compact interval `[t₀, t₁]`. -/
theorem exists_hasDerivWithinAt_linear_Icc [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {A : ℝ → (X →L[𝕜] X)} (hA : ContinuousOn A (Icc t₀ t₁))
    {f : ℝ → X} (hf : ContinuousOn f (Icc t₀ t₁)) (x₀ : X) :
    ∃ x : ℝ → X, x t₀ = x₀ ∧
      (∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (A t (x t) + f t) (Icc t₀ t₁) t) ∧
      ContinuousOn (fun t ↦ A t (x t) + f t) (Icc t₀ t₁) := by
  let φ : ℝ → ℝ := fun u ↦ clampIcc t₀ t₁ (t₀ + u)
  have hφ_cont : Continuous φ :=
    (continuous_clampIcc t₀ t₁).comp (continuous_const.add continuous_id)
  have hφ_mem (u : ℝ) : φ u ∈ Icc t₀ t₁ := clampIcc_mem ht (t₀ + u)
  let M : ℝ → (X →L[ℝ] X) := fun u ↦ (A (φ u)).restrictScalars ℝ
  let g : ℝ → X := fun u ↦ f (φ u)
  have hM : Continuous M := (ContinuousLinearMap.restrictScalarsIsometry 𝕜 X X ℝ ℝ).continuous.comp
    (hA.comp_continuous hφ_cont hφ_mem)
  have hg : Continuous g := hf.comp_continuous hφ_cont hφ_mem
  let y : ℝ → X := fun u ↦
    TauCeti.dysonSeriesLeft M u (x₀ + ∫ s in (0 : ℝ)..u, TauCeti.dysonSeries (-M) s (g s))
  let x : ℝ → X := fun t ↦ y (t - t₀)
  have hx_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (A t (x t) + f t) (Icc t₀ t₁) t := by
    intro t ht'
    have hd : HasDerivAt x (M (t - t₀) (x t) + g (t - t₀)) t := by
      simpa only [x, y, Function.comp_def, one_smul] using
        (TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hM hg x₀ (t - t₀)).scomp
          t ((hasDerivAt_id' t).sub_const t₀)
    have hφt : φ (t - t₀) = t := by simp only [φ, add_sub_cancel, clampIcc_eq ht']
    exact hd.hasDerivWithinAt.congr_deriv <| by
      simp only [M, g, hφt, ContinuousLinearMap.coe_restrictScalars']
  exact ⟨x, by simp [x, y], hx_deriv,
    (hA.clm_apply fun t ht' ↦ (hx_deriv t ht').continuousWithinAt).add hf⟩

/-- Uniqueness for the operator linear ODE `U'(t) = -(M(t) ∘L U(t))` on `[t₀, ∞)`. -/
theorem eqOn_Ici_of_hasDerivWithinAt_neg_comp {t₀ : ℝ}
    {M : ℝ → (X →L[𝕜] X)} (hM : ContinuousOn M (Ici t₀))
    {U V : ℝ → (X →L[𝕜] X)}
    (hU : ∀ t ∈ Ici t₀, HasDerivWithinAt U (-(M t ∘L U t)) (Ici t₀) t)
    (hV : ∀ t ∈ Ici t₀, HasDerivWithinAt V (-(M t ∘L V t)) (Ici t₀) t)
    (h0 : U t₀ = V t₀) :
    EqOn U V (Ici t₀) := by
  intro t ht
  let L : ℝ → ((X →L[𝕜] X) →L[𝕜] (X →L[𝕜] X)) :=
    fun s ↦ -(ContinuousLinearMap.mul 𝕜 (X →L[𝕜] X) (M s))
  have hL : ContinuousOn L (Icc t₀ t) :=
    ((ContinuousLinearMap.mul 𝕜 (X →L[𝕜] X)).continuous.comp_continuousOn
      (hM.mono Icc_subset_Ici_self)).neg
  have hconv {W : ℝ → (X →L[𝕜] X)}
      (hW : ∀ s ∈ Ici t₀, HasDerivWithinAt W (-(M s ∘L W s)) (Ici t₀) s) :
      ∀ s ∈ Icc t₀ t, HasDerivWithinAt W (L s (W s) + 0) (Icc t₀ t) s := fun s hs ↦ by
    simpa only [L, neg_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.mul_def, add_zero] using (hW s hs.1).mono Icc_subset_Ici_self
  exact eqOn_Icc_of_hasDerivWithinAt_linear hL (hconv hU) (hconv hV) h0 ⟨ht, le_rfl⟩

/-- Global existence and invertibility of the propagator solving `U'(t) = -(M(t) ∘L U(t))`,
`U(t₀) = 1` on `[t₀, ∞)`, together with the derivative formula `(U(t)⁻¹)' = U(t)⁻¹ ∘L M(t)`. -/
theorem exists_inv_linearOp_Ici [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] {t₀ : ℝ}
    {M : ℝ → (X →L[𝕜] X)} (hM : ContinuousOn M (Ici t₀)) :
    ∃ U : ℝ → (X →L[𝕜] X),
      U t₀ = 1 ∧
      (∀ t ∈ Ici t₀, HasDerivWithinAt U (-(M t ∘L U t)) (Ici t₀) t) ∧
      (∀ t ∈ Ici t₀, IsUnit (U t)) ∧
      (∀ t ∈ Ici t₀, HasDerivWithinAt (fun s ↦ Ring.inverse (U s))
        (Ring.inverse (U t) ∘L M t) (Ici t₀) t) := by
  let : NormedAlgebra ℝ (X →L[𝕜] X) := clmNormedAlgebraReal
  let p : ℝ → (X →L[𝕜] X) := fun u ↦ -M (max t₀ (t₀ + u))
  have hp : Continuous p :=
    (hM.comp_continuous (continuous_const.max (continuous_const.add continuous_id))
      (fun u ↦ le_max_left t₀ (t₀ + u))).neg
  let U : ℝ → (X →L[𝕜] X) := fun t ↦ TauCeti.dysonSeriesLeft p (t - t₀)
  let V : ℝ → (X →L[𝕜] X) := fun t ↦ TauCeti.dysonSeries (-p) (t - t₀)
  have hp_eq {t : ℝ} (ht : t ∈ Ici t₀) : p (t - t₀) = -M t := by
    simp only [p, add_sub_cancel, max_eq_right ht]
  have hUV (t : ℝ) : U t * V t = 1 := TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hp (t - t₀)
  have hU_unit (t : ℝ) : IsUnit (U t) := TauCeti.isUnit_dysonSeriesLeft hp (t - t₀)
  have hinv_eq (t : ℝ) : Ring.inverse (U t) = V t := by
    calc Ring.inverse (U t) = (Ring.inverse (U t) * U t) * V t := by rw [mul_assoc, hUV t, mul_one]
      _ = V t := by rw [Ring.inverse_mul_cancel _ (hU_unit t), one_mul]
  refine ⟨U, by simp [U], fun t ht ↦ ?_, fun t _ ↦ hU_unit t, fun t ht ↦ ?_⟩
  · refine ((TauCeti.hasDerivAt_dysonSeriesLeft hp (t - t₀)).scomp t
      ((hasDerivAt_id' t).sub_const t₀)).hasDerivWithinAt.congr_deriv ?_
    simp only [U, hp_eq ht, one_smul, neg_mul, ContinuousLinearMap.mul_def]
  · rw [show (fun s ↦ Ring.inverse (U s)) = V from funext hinv_eq, hinv_eq t]
    refine ((TauCeti.hasDerivAt_dysonSeries hp.neg (t - t₀)).scomp t
      ((hasDerivAt_id' t).sub_const t₀)).hasDerivWithinAt.congr_deriv ?_
    simp only [V, Pi.neg_apply, hp_eq ht, one_smul, neg_neg, ContinuousLinearMap.mul_def]

end LinearBanachODE

/-! ### 2. Operator Riccati differential equations -/

section OperatorRiccati

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [InnerProductSpace 𝕜 H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]

/-- A function `Y : ℝ → (H →L[𝕜] H)` solves the operator Riccati differential equation
`Y'(t) = R(t) + A(t) ∘L Y(t) + Y(t) ∘L A(t)† - Y(t) ∘L S(t) ∘L Y(t)` on `s : Set ℝ`. -/
def IsOperatorRiccatiSolOn (A R S Y : ℝ → (H →L[𝕜] H)) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt Y
    (R t + A t ∘L Y t + Y t ∘L (A t).adjoint - Y t ∘L S t ∘L Y t) s t

/-- Definitional equation for `ODE.IsOperatorRiccatiSolOn`. -/
theorem isOperatorRiccatiSolOn_def (A R S Y : ℝ → (H →L[𝕜] H)) (s : Set ℝ) :
    IsOperatorRiccatiSolOn A R S Y s = (∀ t ∈ s, HasDerivWithinAt Y
      (R t + A t ∘L Y t + Y t ∘L (A t).adjoint - Y t ∘L S t ∘L Y t) s t) := rfl

/-- Characterization of `ODE.IsOperatorRiccatiSolOn` via `HasDerivWithinAt`. -/
@[grind =] theorem isOperatorRiccatiSolOn_iff {A R S Y : ℝ → (H →L[𝕜] H)} {s : Set ℝ} :
    IsOperatorRiccatiSolOn A R S Y s ↔ ∀ t ∈ s, HasDerivWithinAt Y
      (R t + A t ∘L Y t + Y t ∘L (A t).adjoint - Y t ∘L S t ∘L Y t) s t := Iff.rfl

/-- Every operator Riccati solution on `s` is continuous on `s`. -/
theorem IsOperatorRiccatiSolOn.continuousOn {A R S Y : ℝ → (H →L[𝕜] H)} {s : Set ℝ}
    (hY : IsOperatorRiccatiSolOn A R S Y s) : ContinuousOn Y s :=
  fun t ht ↦ (hY t ht).continuousWithinAt

/-- Subset monotonicity for `ODE.IsOperatorRiccatiSolOn`. -/
theorem IsOperatorRiccatiSolOn.mono {A R S Y : ℝ → (H →L[𝕜] H)} {s t : Set ℝ}
    (hY : IsOperatorRiccatiSolOn A R S Y t) (hst : s ⊆ t) : IsOperatorRiccatiSolOn A R S Y s :=
  fun u hu ↦ (hY u (hst hu)).mono hst

/-- Congruence of `ODE.IsOperatorRiccatiSolOn` under pointwise equality on `s`. -/
theorem IsOperatorRiccatiSolOn.congr {A₁ R₁ S₁ A₂ R₂ S₂ Y₁ Y₂ : ℝ → (H →L[𝕜] H)} {s : Set ℝ}
    (hY : IsOperatorRiccatiSolOn A₁ R₁ S₁ Y₁ s)
    (hA : EqOn A₁ A₂ s) (hR : EqOn R₁ R₂ s) (hS : EqOn S₁ S₂ s) (hEq : EqOn Y₁ Y₂ s) :
    IsOperatorRiccatiSolOn A₂ R₂ S₂ Y₂ s := fun t ht ↦
  ((hY t ht).congr hEq.symm (hEq ht).symm).congr_deriv <| by rw [hA ht, hR ht, hS ht, hEq ht]

private def adjointCLMReal : (H →L[𝕜] H) →L[ℝ] (H →L[𝕜] H) where
  toFun T := T.adjoint
  map_add' := map_add _
  map_smul' r T := by
    have h1 : r • T = (r : 𝕜) • T := by
      ext x; exact (algebraMap_smul 𝕜 r (T x)).symm
    have h2 : r • T.adjoint = (r : 𝕜) • T.adjoint := by
      ext x; exact (algebraMap_smul 𝕜 r (T.adjoint x)).symm
    change (r • T).adjoint = r • T.adjoint
    rw [h1, h2, map_smulₛₗ, RCLike.conj_ofReal]
  cont := ContinuousLinearMap.adjoint.continuous

omit [CompleteSpace H] in
private def reInnerCLM (x : H) : (H →L[𝕜] H) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ RCLike.re ⟪T x, x⟫_𝕜
      map_add' := fun T₁ T₂ ↦ by simp [inner_add_left]
      map_smul' := fun r T ↦ by
        change RCLike.re ⟪r • T x, x⟫_𝕜 = r * RCLike.re ⟪T x, x⟫_𝕜
        rw [← algebraMap_smul 𝕜 r (T x), RCLike.algebraMap_eq_ofReal, inner_smul_left,
          RCLike.conj_ofReal, RCLike.re_ofReal_mul] }
    (‖x‖ ^ 2)
    fun T ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      calc |RCLike.re ⟪T x, x⟫_𝕜| ≤ ‖⟪T x, x⟫_𝕜‖ := RCLike.abs_re_le_norm _
        _ ≤ ‖T x‖ * ‖x‖ := norm_inner_le_norm _ _
        _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg x)
        _ = ‖x‖ ^ 2 * ‖T‖ := by ring

private lemma hasDerivWithinAt_adjoint {U : ℝ → (H →L[𝕜] H)} {U' : H →L[𝕜] H} {s : Set ℝ} {t : ℝ}
    (hU : HasDerivWithinAt U U' s t) :
    HasDerivWithinAt (fun u ↦ (U u).adjoint) U'.adjoint s t :=
  (adjointCLMReal (𝕜 := 𝕜) (H := H)).hasFDerivAt.comp_hasDerivWithinAt t hU

omit [CompleteSpace H] in
private lemma hasDerivWithinAt_comp_op {U V : ℝ → (H →L[𝕜] H)} {U' V' : H →L[𝕜] H}
    {s : Set ℝ} {t : ℝ}
    (hU : HasDerivWithinAt U U' s t) (hV : HasDerivWithinAt V V' s t) :
    HasDerivWithinAt (fun u ↦ U u ∘L V u) (U' ∘L V t + U t ∘L V') s t := by
  let B : (H →L[𝕜] H) →L[ℝ] (H →L[𝕜] H) →L[ℝ] (H →L[𝕜] H) :=
    (ContinuousLinearMap.compL 𝕜 H H H).bilinearRestrictScalars ℝ ℝ
  exact (B.hasDerivWithinAt_of_bilinear hU hV).congr_deriv (by
    simp only [B]
    exact add_comm _ _)

omit [CompleteSpace H] in
private lemma hasDerivWithinAt_re_inner {U : ℝ → (H →L[𝕜] H)} {U' : H →L[𝕜] H} {s : Set ℝ} {t : ℝ}
    (hU : HasDerivWithinAt U U' s t) (x : H) :
    HasDerivWithinAt (fun u ↦ RCLike.re ⟪U u x, x⟫_𝕜) (RCLike.re ⟪U' x, x⟫_𝕜) s t :=
  (reInnerCLM (𝕜 := 𝕜) x).hasFDerivAt.comp_hasDerivWithinAt t hU

/-- If `R` and `S` are self-adjoint on `s`, the adjoint of an operator Riccati solution is again
a solution of the same Riccati equation on `s`. -/
theorem IsOperatorRiccatiSolOn.adjoint {A R S Y : ℝ → (H →L[𝕜] H)} {s : Set ℝ}
    (hY : IsOperatorRiccatiSolOn A R S Y s)
    (hR : ∀ t ∈ s, IsSelfAdjoint (R t)) (hS : ∀ t ∈ s, IsSelfAdjoint (S t)) :
    IsOperatorRiccatiSolOn A R S (fun t ↦ (Y t).adjoint) s := by
  intro t ht
  refine (hasDerivWithinAt_adjoint (hY t ht)).congr_deriv ?_
  have hR' : (R t).adjoint = R t := (hR t ht).adjoint_eq
  have hS' : (S t).adjoint = S t := (hS t ht).adjoint_eq
  simp only [map_sub, map_add, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, hR', hS', ContinuousLinearMap.comp_assoc]
  abel

private def riccatiRHS (A R S : ℝ → (H →L[𝕜] H)) (t : ℝ) (Y : H →L[𝕜] H) : H →L[𝕜] H :=
  R t + A t ∘L Y + Y ∘L (A t).adjoint - Y ∘L S t ∘L Y

omit [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H] in
private lemma apply_ringInverse_cancel {U : H →L[𝕜] H} (hU : IsUnit U) (y : H) :
    U (Ring.inverse U y) = y := by
  simpa only [mul_apply_eq_comp, one_apply_eq_self] using
    DFunLike.congr_fun (Ring.mul_inverse_cancel U hU) y

omit [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H] in
private lemma re_inner_le_opNorm_mul_sq (T : H →L[𝕜] H) (x : H) :
    RCLike.re ⟪T x, x⟫_𝕜 ≤ ‖T‖ * ‖x‖ ^ 2 := by
  calc RCLike.re ⟪T x, x⟫_𝕜 ≤ ‖⟪T x, x⟫_𝕜‖ := RCLike.re_le_norm _
    _ ≤ ‖T x‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg x)
    _ = ‖T‖ * ‖x‖ ^ 2 := by ring

omit [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] in
private lemma norm_riccatiRHS_sub_le (A R S : ℝ → (H →L[𝕜] H)) (t : ℝ)
    {M_A M_S B : ℝ} (hMA : ‖A t‖ ≤ M_A) (hMS : ‖S t‖ ≤ M_S)
    {U V : H →L[𝕜] H} (hU : ‖U‖ ≤ B) (hV : ‖V‖ ≤ B) :
    ‖riccatiRHS A R S t U - riccatiRHS A R S t V‖ ≤ (2 * M_A + 2 * B * M_S) * ‖U - V‖ := by
  have hdiff : riccatiRHS A R S t U - riccatiRHS A R S t V =
      A t ∘L (U - V) + (U - V) ∘L (A t).adjoint -
        ((U - V) ∘L S t ∘L U + V ∘L S t ∘L (U - V)) := by
    ext x; simp only [riccatiRHS, sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [hdiff]
  have h0 : 0 ≤ ‖U - V‖ := norm_nonneg _
  have h1 := ContinuousLinearMap.opNorm_comp_le (A t) (U - V)
  have h2 := ContinuousLinearMap.opNorm_comp_le (U - V) (A t).adjoint
  rw [ContinuousLinearMap.adjoint.norm_map] at h2
  have h3 := (ContinuousLinearMap.opNorm_comp_le (U - V) (S t ∘L U)).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le (S t) U) h0)
  have h4 := (ContinuousLinearMap.opNorm_comp_le V (S t ∘L (U - V))).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le (S t) (U - V)) (norm_nonneg V))
  have h3' : ‖U - V‖ * (‖S t‖ * ‖U‖) ≤ ‖U - V‖ * (M_S * B) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hMS hU (norm_nonneg _) ((norm_nonneg _).trans hMS)) h0
  have h4' : ‖V‖ * (‖S t‖ * ‖U - V‖) ≤ B * (M_S * ‖U - V‖) :=
    mul_le_mul hV (mul_le_mul_of_nonneg_right hMS h0) (by positivity) ((norm_nonneg _).trans hU)
  linarith [norm_sub_le (A t ∘L (U - V) + (U - V) ∘L (A t).adjoint)
      ((U - V) ∘L S t ∘L U + V ∘L S t ∘L (U - V)),
    norm_add_le (A t ∘L (U - V)) ((U - V) ∘L (A t).adjoint),
    norm_add_le ((U - V) ∘L S t ∘L U) (V ∘L S t ∘L (U - V)),
    mul_le_mul_of_nonneg_right hMA h0]

/-- Uniqueness for operator Riccati solutions on a compact interval `[t₀, t₁]`. -/
theorem eqOn_Icc_of_isOperatorRiccatiSolOn {t₀ t₁ : ℝ}
    {A R S Y₁ Y₂ : ℝ → (H →L[𝕜] H)}
    (hA : ContinuousOn A (Icc t₀ t₁)) (hS : ContinuousOn S (Icc t₀ t₁))
    (hY₁ : IsOperatorRiccatiSolOn A R S Y₁ (Icc t₀ t₁))
    (hY₂ : IsOperatorRiccatiSolOn A R S Y₂ (Icc t₀ t₁))
    (h0 : Y₁ t₀ = Y₂ t₀) :
    EqOn Y₁ Y₂ (Icc t₀ t₁) := by
  obtain ⟨CA, hCA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨CS, hCS⟩ := isCompact_Icc.exists_bound_of_continuousOn hS
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hY₁.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hY₂.continuousOn
  set MA := max CA 0; set MS := max CS 0; set B := max (max C₁ C₂) 0
  set K : ℝ≥0 := ⟨2 * MA + 2 * B * MS, by positivity⟩
  have hLip : ∀ t ∈ Ico t₀ t₁,
      LipschitzOnWith K (riccatiRHS A R S t) (Metric.closedBall 0 B) := fun t ht ↦
    LipschitzOnWith.of_dist_le_mul fun U hU V hV ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_riccatiRHS_sub_le A R S t
        ((hCA t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))
        ((hCS t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))
        (mem_closedBall_zero_iff.mp hU) (mem_closedBall_zero_iff.mp hV)
  have hright {Y : ℝ → (H →L[𝕜] H)} (hY : IsOperatorRiccatiSolOn A R S Y (Icc t₀ t₁)) :
      ∀ t ∈ Ico t₀ t₁, HasDerivWithinAt Y (riccatiRHS A R S t (Y t)) (Ici t) t := fun t ht ↦
    (hY t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ico_mem_nhdsGE ht.2) fun s hs ↦ ⟨ht.1.trans hs.1, hs.2.le⟩)
  exact ODE_solution_unique_of_mem_Icc_right hLip hY₁.continuousOn (hright hY₁)
    (fun t ht ↦ mem_closedBall_zero_iff.mpr <|
      (hC₁ t (Ico_subset_Icc_self ht)).trans ((le_max_left _ _).trans (le_max_left _ _)))
    hY₂.continuousOn (hright hY₂)
    (fun t ht ↦ mem_closedBall_zero_iff.mpr <|
      (hC₂ t (Ico_subset_Icc_self ht)).trans ((le_max_right _ _).trans (le_max_left _ _))) h0

/-- Uniqueness for operator Riccati solutions on `[t₀, ∞)`. -/
theorem eqOn_Ici_of_isOperatorRiccatiSolOn {t₀ : ℝ}
    {A R S Y₁ Y₂ : ℝ → (H →L[𝕜] H)}
    (hA : ContinuousOn A (Ici t₀)) (hS : ContinuousOn S (Ici t₀))
    (hY₁ : IsOperatorRiccatiSolOn A R S Y₁ (Ici t₀))
    (hY₂ : IsOperatorRiccatiSolOn A R S Y₂ (Ici t₀))
    (h0 : Y₁ t₀ = Y₂ t₀) :
    EqOn Y₁ Y₂ (Ici t₀) := fun _ ht ↦
  eqOn_Icc_of_isOperatorRiccatiSolOn (hA.mono Icc_subset_Ici_self) (hS.mono Icc_subset_Ici_self)
    (hY₁.mono Icc_subset_Ici_self) (hY₂.mono Icc_subset_Ici_self) h0 ⟨ht, le_rfl⟩

/-- An operator Riccati solution with self-adjoint `R`, `S`, and initial value `Y(t₀)` remains
self-adjoint throughout `[t₀, t₁]`. -/
theorem isSelfAdjoint_of_isOperatorRiccatiSolOn {t₀ t₁ : ℝ}
    {A R S Y : ℝ → (H →L[𝕜] H)}
    (hA : ContinuousOn A (Icc t₀ t₁)) (hS : ContinuousOn S (Icc t₀ t₁))
    (hR : ∀ t ∈ Icc t₀ t₁, IsSelfAdjoint (R t))
    (hS_sa : ∀ t ∈ Icc t₀ t₁, IsSelfAdjoint (S t))
    (hY : IsOperatorRiccatiSolOn A R S Y (Icc t₀ t₁))
    (h0 : IsSelfAdjoint (Y t₀)) :
    ∀ t ∈ Icc t₀ t₁, IsSelfAdjoint (Y t) := fun _ ht ↦
  ContinuousLinearMap.isSelfAdjoint_iff'.mpr <|
    eqOn_Icc_of_isOperatorRiccatiSolOn hA hS (hY.adjoint hR hS_sa) hY h0.adjoint_eq ht

/-- An operator Riccati solution with nonnegative `R`, `S`, and initial value `Y(t₀) ≥ 0` remains
positive semidefinite throughout `[t₀, t₁]`. -/
theorem nonneg_of_isOperatorRiccatiSolOn {t₀ t₁ : ℝ}
    {A R S Y : ℝ → (H →L[𝕜] H)}
    (hA : ContinuousOn A (Icc t₀ t₁)) (hS : ContinuousOn S (Icc t₀ t₁))
    (hR_pos : ∀ t ∈ Icc t₀ t₁, 0 ≤ R t) (hS_pos : ∀ t ∈ Icc t₀ t₁, 0 ≤ S t)
    (hY : IsOperatorRiccatiSolOn A R S Y (Icc t₀ t₁)) (h0 : 0 ≤ Y t₀) :
    ∀ t ∈ Icc t₀ t₁, 0 ≤ Y t := by
  intro t ht
  have ht01 : t₀ ≤ t₁ := ht.1.trans ht.2
  have hY_sa : ∀ s ∈ Icc t₀ t₁, IsSelfAdjoint (Y s) :=
    isSelfAdjoint_of_isOperatorRiccatiSolOn hA hS
      (fun s hs ↦ (ContinuousLinearMap.nonneg_iff_isPositive.mp (hR_pos s hs)).isSelfAdjoint)
      (fun s hs ↦ (ContinuousLinearMap.nonneg_iff_isPositive.mp (hS_pos s hs)).isSelfAdjoint)
      hY (ContinuousLinearMap.nonneg_iff_isPositive.mp h0).isSelfAdjoint
  let M : ℝ → (H →L[𝕜] H) :=
    fun s ↦ (A (clampIcc t₀ t₁ s)).adjoint - S (clampIcc t₀ t₁ s) ∘L Y (clampIcc t₀ t₁ s)
  have hM : ContinuousOn M (Ici t₀) :=
    ((ContinuousLinearMap.adjoint.continuous.comp
      (hA.comp_continuous (continuous_clampIcc t₀ t₁) (clampIcc_mem ht01))).sub
      ((hS.comp_continuous (continuous_clampIcc t₀ t₁) (clampIcc_mem ht01)).mul
        (hY.continuousOn.comp_continuous (continuous_clampIcc t₀ t₁)
          (clampIcc_mem ht01)))).continuousOn
  obtain ⟨U, hU0, hU_deriv, hU_unit, -⟩ := exists_inv_linearOp_Ici hM
  let Z : ℝ → (H →L[𝕜] H) := fun s ↦ (U s).adjoint ∘L Y s ∘L U s
  have hZ_deriv : ∀ s ∈ Icc t₀ t₁, HasDerivWithinAt Z
      ((U s).adjoint ∘L (R s + Y s ∘L S s ∘L Y s) ∘L U s) (Icc t₀ t₁) s := by
    intro s hs
    have hUs : HasDerivWithinAt U (-(((A s).adjoint - S s ∘L Y s) ∘L U s)) (Icc t₀ t₁) s := by
      simpa only [M, clampIcc_eq hs] using (hU_deriv s hs.1).mono Icc_subset_Ici_self
    have hUadj : HasDerivWithinAt (fun u ↦ (U u).adjoint)
        (-((U s).adjoint ∘L (A s - Y s ∘L S s))) (Icc t₀ t₁) s :=
      (hasDerivWithinAt_adjoint hUs).congr_deriv <| by
        simp only [map_neg, map_sub, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_adjoint, (hY_sa s hs).adjoint_eq,
          (ContinuousLinearMap.nonneg_iff_isPositive.mp (hS_pos s hs)).isSelfAdjoint.adjoint_eq]
    refine (hasDerivWithinAt_comp_op hUadj (hasDerivWithinAt_comp_op (hY s hs) hUs)).congr_deriv ?_
    ext x
    simp only [neg_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      map_add, map_sub, map_neg]
    abel
  refine ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_def'.mpr ⟨hY_sa t ht, fun y ↦ ?_⟩)
  set x : H := Ring.inverse (U t) y
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t₁)
    (fun s hs ↦ hasDerivWithinAt_re_inner (hZ_deriv s hs) x)
    (fun s hs ↦ by
      have hs' := interior_subset hs
      have hEq : RCLike.re ⟪((U s).adjoint ∘L (R s + Y s ∘L S s ∘L Y s) ∘L U s) x, x⟫_𝕜 =
          RCLike.re ⟪R s (U s x), U s x⟫_𝕜 + RCLike.re ⟪S s (Y s (U s x)), Y s (U s x)⟫_𝕜 := by
        simp only [ContinuousLinearMap.comp_apply, add_apply,
          ContinuousLinearMap.adjoint_inner_left, inner_add_left, map_add]
        congr 1; rw [← ContinuousLinearMap.adjoint_inner_right, (hY_sa s hs').adjoint_eq]
      rw [hEq]
      exact add_nonneg
        ((ContinuousLinearMap.nonneg_iff_isPositive.mp (hR_pos s hs')).re_inner_nonneg_left _)
        ((ContinuousLinearMap.nonneg_iff_isPositive.mp (hS_pos s hs')).re_inner_nonneg_left _))
  have hga : 0 ≤ RCLike.re ⟪Z t₀ x, x⟫_𝕜 := by
    simpa only [Z, hU0, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.comp_apply,
      one_apply_eq_self] using
      (ContinuousLinearMap.nonneg_iff_isPositive.mp h0).re_inner_nonneg_left x
  have hUx : U t x = y := apply_ringInverse_cancel (hU_unit t ht.1) y
  simpa only [Z, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, hUx,
    ContinuousLinearMap.reApplyInnerSelf_apply] using hga.trans (hmono ⟨le_rfl, ht01⟩ ht ht.1)

omit [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H] in
private lemma opNorm_le_of_nonneg_re_inner_le {T : H →L[𝕜] H} (hT : 0 ≤ T) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ y : H, RCLike.re ⟪T y, y⟫_𝕜 ≤ M * ‖y‖ ^ 2) : ‖T‖ ≤ M := by
  have hTpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
  rw [T.norm_eq_iSup_rayleighQuotient hTpos.isSymmetric]
  refine ciSup_le fun y ↦ ?_
  by_cases hy : y = 0
  · simp [hy, hM]
  · have hy2 : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      abs_of_nonneg (div_nonneg (hTpos.re_inner_nonneg_left y) hy2.le), div_le_iff₀ hy2]
    exact hbound y

private lemma exists_apriori_bound_operatorRiccati {t₀ T : ℝ} (hT : t₀ ≤ T)
    {A R S : ℝ → (H →L[𝕜] H)}
    (hA : ContinuousOn A (Icc t₀ T)) (hR : ContinuousOn R (Icc t₀ T))
    (hS : ContinuousOn S (Icc t₀ T))
    (hR_pos : ∀ t ∈ Icc t₀ T, 0 ≤ R t) (hS_pos : ∀ t ∈ Icc t₀ T, 0 ≤ S t)
    {K₀ : H →L[𝕜] H} (hK₀ : 0 ≤ K₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {τ : ℝ} (_ : τ ∈ Icc t₀ T) {Y : ℝ → (H →L[𝕜] H)},
      Y t₀ = K₀ → IsOperatorRiccatiSolOn A R S Y (Icc t₀ τ) → ∀ s ∈ Icc t₀ τ, ‖Y s‖ ≤ M := by
  let M_A : ℝ → (H →L[𝕜] H) := fun s ↦ (A (clampIcc t₀ T s)).adjoint
  obtain ⟨V, hV0, hV_deriv, hV_unit, hVinv_deriv⟩ := exists_inv_linearOp_Ici (M := M_A)
    (ContinuousLinearMap.adjoint.continuous.comp
      (hA.comp_continuous (continuous_clampIcc t₀ T) (clampIcc_mem hT))).continuousOn
  obtain ⟨CV0, hCV0⟩ := (isCompact_Icc (a := t₀) (b := T)).exists_bound_of_continuousOn
    (fun s hs ↦ (hV_deriv s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
  obtain ⟨Cinv0, hCinv0⟩ := (isCompact_Icc (a := t₀) (b := T)).exists_bound_of_continuousOn
    (fun s hs ↦ (hVinv_deriv s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
  obtain ⟨CR0, hCR0⟩ := isCompact_Icc.exists_bound_of_continuousOn hR
  set CV := max CV0 0; set Cinv := max Cinv0 0; set CR := max CR0 0
  set M := Cinv ^ 2 * (‖K₀‖ + (T - t₀) * (CV ^ 2 * CR))
  have hT0 : 0 ≤ T - t₀ := sub_nonneg.mpr hT
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M, hM0, fun {τ} hτ {Y} hY0 hY s hs ↦ ?_⟩
  have hsub : Icc t₀ τ ⊆ Icc t₀ T := Icc_subset_Icc_right hτ.2
  have hY_nonneg : ∀ u ∈ Icc t₀ τ, 0 ≤ Y u :=
    nonneg_of_isOperatorRiccatiSolOn (hA.mono hsub) (hS.mono hsub)
      (fun u hu ↦ hR_pos u (hsub hu)) (fun u hu ↦ hS_pos u (hsub hu)) hY (hY0 ▸ hK₀)
  let W : ℝ → (H →L[𝕜] H) := fun u ↦ (V u).adjoint ∘L Y u ∘L V u
  have hW_deriv : ∀ u ∈ Icc t₀ τ, HasDerivWithinAt W
      ((V u).adjoint ∘L (R u - Y u ∘L S u ∘L Y u) ∘L V u) (Icc t₀ τ) u := by
    intro u hu
    have hVu : HasDerivWithinAt V (-((A u).adjoint ∘L V u)) (Icc t₀ τ) u := by
      simpa only [M_A, clampIcc_eq (hsub hu)] using (hV_deriv u hu.1).mono Icc_subset_Ici_self
    have hVadj : HasDerivWithinAt (fun r ↦ (V r).adjoint)
        (-((V u).adjoint ∘L A u)) (Icc t₀ τ) u :=
      (hasDerivWithinAt_adjoint hVu).congr_deriv <| by
        simp only [map_neg, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    refine (hasDerivWithinAt_comp_op hVadj (hasDerivWithinAt_comp_op (hY u hu) hVu)).congr_deriv ?_
    ext z
    simp only [neg_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      map_add, map_sub, map_neg]
    abel
  refine opNorm_le_of_nonneg_re_inner_le (hY_nonneg s hs) hM0 fun y ↦ ?_
  set x : H := Ring.inverse (V s) y
  let C_slope : ℝ := CV ^ 2 * CR * ‖x‖ ^ 2
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ τ)
    (fun u hu ↦ by
      have hlin : HasDerivWithinAt (fun r : ℝ ↦ C_slope * r) C_slope (Icc t₀ τ) u := by
        simpa only [mul_one] using ((hasDerivAt_id' u).const_mul C_slope).hasDerivWithinAt
      exact hlin.sub (hasDerivWithinAt_re_inner (hW_deriv u hu) x))
    (fun u hu ↦ by
      have hu' := interior_subset hu
      have hSnn := (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (hS_pos u (hsub hu'))).re_inner_nonneg_left (Y u (V u x))
      have hVux : ‖V u x‖ ≤ CV * ‖x‖ := ((V u).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right ((hCV0 u (hsub hu')).trans (le_max_left _ _)) (norm_nonneg x))
      have hRbound : RCLike.re ⟪R u (V u x), V u x⟫_𝕜 ≤ C_slope :=
        (re_inner_le_opNorm_mul_sq (R u) (V u x)).trans <| by
          have hRu : ‖R u‖ ≤ CR := (hCR0 u (hsub hu')).trans (le_max_left _ _)
          have hsq : ‖V u x‖ ^ 2 ≤ (CV * ‖x‖) ^ 2 := by gcongr
          calc ‖R u‖ * ‖V u x‖ ^ 2 ≤ CR * (CV * ‖x‖) ^ 2 := by gcongr
            _ = C_slope := by simp only [C_slope]; ring
      have hEq : RCLike.re ⟪((V u).adjoint ∘L (R u - Y u ∘L S u ∘L Y u) ∘L V u) x, x⟫_𝕜 =
          RCLike.re ⟪R u (V u x), V u x⟫_𝕜 - RCLike.re ⟪S u (Y u (V u x)), Y u (V u x)⟫_𝕜 := by
        simp only [ContinuousLinearMap.comp_apply, sub_apply,
          ContinuousLinearMap.adjoint_inner_left, inner_sub_left, map_sub]
        congr 1; rw [← ContinuousLinearMap.adjoint_inner_right,
          (ContinuousLinearMap.nonneg_iff_isPositive.mp
            (hY_nonneg u hu')).isSelfAdjoint.adjoint_eq]
      rw [hEq]; linarith)
  have hle := hmono ⟨le_rfl, hτ.1⟩ hs hs.1
  simp only [Pi.sub_apply] at hle
  have hW0 : RCLike.re ⟪W t₀ x, x⟫_𝕜 ≤ ‖K₀‖ * ‖x‖ ^ 2 := by
    simpa only [W, hV0, hY0, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.comp_apply,
      one_apply_eq_self] using re_inner_le_opNorm_mul_sq K₀ x
  have hVx : V s x = y := apply_ringInverse_cancel (hV_unit s hs.1) y
  have hWs : RCLike.re ⟪W s x, x⟫_𝕜 = RCLike.re ⟪Y s y, y⟫_𝕜 := by
    simp only [W, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, hVx]
  have hnormx : ‖x‖ ≤ Cinv * ‖y‖ := ((Ring.inverse (V s)).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right ((hCinv0 s (hsub hs)).trans (le_max_left _ _)) (norm_nonneg y))
  have hsT : s - t₀ ≤ T - t₀ := sub_le_sub_right (hsub hs).2 t₀
  calc RCLike.re ⟪Y s y, y⟫_𝕜
      ≤ ‖K₀‖ * ‖x‖ ^ 2 + (CV ^ 2 * CR * ‖x‖ ^ 2) * (s - t₀) := by rw [← hWs]; linarith
    _ ≤ (‖K₀‖ + (T - t₀) * (CV ^ 2 * CR)) * ‖x‖ ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg CV) (le_max_right CR0 0)) (sq_nonneg ‖x‖)]
    _ ≤ (‖K₀‖ + (T - t₀) * (CV ^ 2 * CR)) * (Cinv * ‖y‖) ^ 2 := by gcongr
    _ = M * ‖y‖ ^ 2 := by simp only [M]; ring

private lemma glue_operatorRiccati_Icc {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {A R S Y₁ Y₂ : ℝ → (H →L[𝕜] H)}
    (hY₁ : IsOperatorRiccatiSolOn A R S Y₁ (Icc a b))
    (hY₂ : IsOperatorRiccatiSolOn A R S Y₂ (Icc b c))
    (hb : Y₁ b = Y₂ b) :
    let Y : ℝ → (H →L[𝕜] H) := fun t ↦ if t ≤ b then Y₁ t else Y₂ t
    Y a = Y₁ a ∧ IsOperatorRiccatiSolOn A R S Y (Icc a c) := by
  classical
  intro Y
  refine ⟨by simp [Y, hab], fun t ht ↦ ?_⟩
  have hEq1 : EqOn Y Y₁ (Icc a b) := fun s hs ↦ by simp [Y, hs.2]
  have hEq2 : EqOn Y Y₂ (Icc b c) := fun s hs ↦ by
    by_cases hsb : s ≤ b
    · simp [Y, le_antisymm hsb hs.1, hb]
    · simp [Y, hsb]
  rcases lt_trichotomy t b with hlt | rfl | hgt
  · have hmem : Icc a b ∈ 𝓝[Icc a c] t :=
      Filter.mem_of_superset (inter_mem_nhdsWithin (Icc a c) (Iio_mem_nhds hlt))
        fun s hs ↦ ⟨hs.1.1, hs.2.le⟩
    rw [hEq1 ⟨ht.1, hlt.le⟩]
    exact ((hY₁ t ⟨ht.1, hlt.le⟩).congr hEq1 (hEq1 ⟨ht.1, hlt.le⟩)).mono_of_mem_nhdsWithin hmem
  · rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact ((hEq1 ⟨ht.1, le_rfl⟩) ▸ (hY₁ t ⟨ht.1, le_rfl⟩).congr hEq1 (hEq1 ⟨ht.1, le_rfl⟩)).union
      ((hEq2 ⟨le_rfl, ht.2⟩) ▸ (hY₂ t ⟨le_rfl, ht.2⟩).congr hEq2 (hEq2 ⟨le_rfl, ht.2⟩))
  · have hmem : Icc b c ∈ 𝓝[Icc a c] t :=
      Filter.mem_of_superset (inter_mem_nhdsWithin (Icc a c) (Ioi_mem_nhds hgt))
        fun s hs ↦ ⟨hs.2.le, hs.1.2⟩
    rw [hEq2 ⟨hgt.le, ht.2⟩]
    exact ((hY₂ t ⟨hgt.le, ht.2⟩).congr hEq2 (hEq2 ⟨hgt.le, ht.2⟩)).mono_of_mem_nhdsWithin hmem

private lemma exists_operatorRiccati_Icc {t₀ T : ℝ} (hT : t₀ ≤ T)
    {A R S : ℝ → (H →L[𝕜] H)}
    (hA : ContinuousOn A (Icc t₀ T)) (hR : ContinuousOn R (Icc t₀ T))
    (hS : ContinuousOn S (Icc t₀ T))
    (hR_pos : ∀ t ∈ Icc t₀ T, 0 ≤ R t) (hS_pos : ∀ t ∈ Icc t₀ T, 0 ≤ S t)
    {K₀ : H →L[𝕜] H} (hK₀ : 0 ≤ K₀) :
    ∃ Y : ℝ → (H →L[𝕜] H), Y t₀ = K₀ ∧ IsOperatorRiccatiSolOn A R S Y (Icc t₀ T) := by
  obtain ⟨M, hM0, hM⟩ := exists_apriori_bound_operatorRiccati hT hA hR hS hR_pos hS_pos hK₀
  obtain ⟨CA0, hCA0⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨CR0, hCR0⟩ := isCompact_Icc.exists_bound_of_continuousOn hR
  obtain ⟨CS0, hCS0⟩ := isCompact_Icc.exists_bound_of_continuousOn hS
  set MA := max CA0 0; set MR := max CR0 0; set MS := max CS0 0; set B := M + 1
  set L_val : ℝ := MR + 2 * MA * B + B ^ 2 * MS
  have hL0 : 0 ≤ L_val := by positivity
  set L : ℝ≥0 := ⟨L_val, hL0⟩
  set K : ℝ≥0 := ⟨2 * MA + 2 * B * MS, by positivity⟩
  set δ : ℝ := 1 / (L_val + 1)
  have hδ : 0 < δ := by positivity
  have hstep : ∀ n : ℕ, ∃ Y : ℝ → (H →L[𝕜] H),
      Y t₀ = K₀ ∧ IsOperatorRiccatiSolOn A R S Y (Icc t₀ (min T (t₀ + n * δ))) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ ↦ K₀, rfl, ?_⟩
      simp only [Nat.cast_zero, zero_mul, add_zero, min_eq_right hT]
      intro t ht
      obtain rfl : t = t₀ := le_antisymm ht.2 ht.1
      rw [Icc_self, hasDerivWithinAt_iff_isLittleO]; simp [nhdsWithin_singleton]
    | succ n ih =>
      obtain ⟨Y₁, hY₁0, hY₁⟩ := ih
      set τ := min T (t₀ + n * δ); set τ' := min T (t₀ + (n + 1 : ℕ) * δ)
      have hτ_mem : τ ∈ Icc t₀ T := ⟨le_min hT (by nlinarith), min_le_left _ _⟩
      have hττ' : τ ≤ τ' := min_le_min_left T (by push_cast; linarith)
      have hsub_τ : Icc τ τ' ⊆ Icc t₀ T := Icc_subset_Icc hτ_mem.1 (min_le_left _ _)
      have hY₁_norm : ‖Y₁ τ‖ ≤ M := hM hτ_mem hY₁0 hY₁ τ ⟨hτ_mem.1, le_rfl⟩
      have hball_sub : Metric.closedBall (Y₁ τ) 1 ⊆ Metric.closedBall 0 B := fun U hU ↦ by
        rw [mem_closedBall_zero_iff]; rw [Metric.mem_closedBall, dist_eq_norm] at hU
        have htri := norm_add_le (U - Y₁ τ) (Y₁ τ); rw [sub_add_cancel] at htri; linarith
      have hPL : IsPicardLindelof (riccatiRHS A R S) (tmin := τ) (tmax := τ')
          ⟨τ, le_rfl, hττ'⟩ (Y₁ τ) 1 0 L K := by
        refine ⟨fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun U hU V hV ↦ ?_,
          fun U _ ↦ (((hR.mono hsub_τ).add ((hA.mono hsub_τ).mul continuousOn_const)).add
            (continuousOn_const.mul
              (ContinuousLinearMap.adjoint.continuous.comp_continuousOn (hA.mono hsub_τ)))).sub
            ((continuousOn_const.mul (hS.mono hsub_τ)).mul continuousOn_const),
          fun t ht U hU ↦ ?_, ?_⟩
        · rw [dist_eq_norm, dist_eq_norm]
          exact norm_riccatiRHS_sub_le A R S t
            ((hCA0 t (hsub_τ ht)).trans (le_max_left _ _))
            ((hCS0 t (hsub_τ ht)).trans (le_max_left _ _))
            (mem_closedBall_zero_iff.mp (hball_sub hU)) (mem_closedBall_zero_iff.mp (hball_sub hV))
        · have hU' : ‖U‖ ≤ B := mem_closedBall_zero_iff.mp (hball_sub hU)
          have hAt : ‖A t‖ ≤ MA := (hCA0 t (hsub_τ ht)).trans (le_max_left _ _)
          have hRt : ‖R t‖ ≤ MR := (hCR0 t (hsub_τ ht)).trans (le_max_left _ _)
          have hSt : ‖S t‖ ≤ MS := (hCS0 t (hsub_τ ht)).trans (le_max_left _ _)
          have h1 : ‖A t ∘L U‖ ≤ MA * B := (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul hAt hU' (norm_nonneg _) (le_max_right _ _))
          have h2 : ‖U ∘L (A t).adjoint‖ ≤ MA * B := (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (by rw [ContinuousLinearMap.adjoint.norm_map, mul_comm]
                exact mul_le_mul hAt hU' (norm_nonneg _) (le_max_right _ _))
          have h3 : ‖U ∘L S t ∘L U‖ ≤ B ^ 2 * MS := by
            have := (ContinuousLinearMap.opNorm_comp_le U (S t ∘L U)).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le (S t) U)
                (norm_nonneg U))
            have hSB : ‖S t‖ * ‖U‖ ≤ MS * B :=
              mul_le_mul hSt hU' (norm_nonneg _) (le_max_right _ _)
            nlinarith [mul_le_mul hU' hSB (by positivity) (by positivity)]
          change ‖R t + A t ∘L U + U ∘L (A t).adjoint - U ∘L S t ∘L U‖ ≤ L_val
          linarith [norm_sub_le (R t + A t ∘L U + U ∘L (A t).adjoint) (U ∘L S t ∘L U),
            norm_add_le (R t + A t ∘L U) (U ∘L (A t).adjoint), norm_add_le (R t) (A t ∘L U)]
        · simp only [sub_self, NNReal.coe_one, NNReal.coe_zero, sub_zero,
            max_eq_left (sub_nonneg.mpr hττ')]
          have hgap : τ' - τ ≤ δ := by
            by_cases h1 : T ≤ t₀ + n * δ
            · simp only [τ, τ', min_eq_left h1, min_eq_left (show T ≤ t₀ + (n + 1 : ℕ) * δ by
                push_cast; linarith), sub_self]; exact hδ.le
            · push Not at h1
              have hτ'le : τ' ≤ t₀ + (n + 1 : ℕ) * δ := min_le_right _ _
              rw [show τ = t₀ + n * δ from min_eq_right h1.le]; push_cast at hτ'le; linarith
          calc (L : ℝ) * (τ' - τ) ≤ L_val * δ := mul_le_mul_of_nonneg_left hgap hL0
            _ = L_val / (L_val + 1) := by simp only [δ]; ring
            _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      obtain ⟨Y₂, hY₂0, hY₂⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      obtain ⟨hg0, hg⟩ := glue_operatorRiccati_Icc hτ_mem.1 hττ' hY₁ hY₂ hY₂0.symm
      exact ⟨_, hg0.trans hY₁0, hg⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((T - t₀) / δ)
  obtain ⟨Y, hY0, hY⟩ := hstep N
  rw [min_eq_left (by linarith [(div_lt_iff₀ hδ).mp hN])] at hY
  exact ⟨Y, hY0, hY⟩

/-- **Global existence of positive self-adjoint operator Riccati solutions** (Lawson--Lim):
on any complete real or complex Hilbert space `H` over `RCLike 𝕜`, if `A, R, S : ℝ → (H →L[𝕜] H)`
are continuous on `[t₀, ∞)` with `0 ≤ R(t)` and `0 ≤ S(t)` for all `t ≥ t₀`, and `0 ≤ K₀`, then
the operator Riccati initial value problem
`Y'(t) = R(t) + A(t) ∘L Y(t) + Y(t) ∘L A(t)† - Y(t) ∘L S(t) ∘L Y(t)`, `Y(t₀) = K₀`
admits a global continuously differentiable positive solution on `[t₀, ∞)`. -/
theorem exists_nonneg_operatorRiccati_Ici {t₀ : ℝ}
    {A R S : ℝ → (H →L[𝕜] H)}
    (hA : ContinuousOn A (Ici t₀)) (hR : ContinuousOn R (Ici t₀)) (hS : ContinuousOn S (Ici t₀))
    (hR_pos : ∀ t ∈ Ici t₀, 0 ≤ R t) (hS_pos : ∀ t ∈ Ici t₀, 0 ≤ S t)
    {K₀ : H →L[𝕜] H} (hK₀ : 0 ≤ K₀) :
    ∃ Y : ℝ → (H →L[𝕜] H),
      Y t₀ = K₀ ∧
      IsOperatorRiccatiSolOn A R S Y (Ici t₀) ∧
      ∀ t ∈ Ici t₀, 0 ≤ Y t := by
  have hex (n : ℕ) : ∃ Y : ℝ → (H →L[𝕜] H),
      Y t₀ = K₀ ∧ IsOperatorRiccatiSolOn A R S Y (Icc t₀ (t₀ + n)) :=
    exists_operatorRiccati_Icc (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (hA.mono Icc_subset_Ici_self) (hR.mono Icc_subset_Ici_self) (hS.mono Icc_subset_Ici_self)
      (fun t ht ↦ hR_pos t ht.1) (fun t ht ↦ hS_pos t ht.1) hK₀
  choose Yn hYn0 hYn using hex
  have hcompat (m n : ℕ) (hmn : m ≤ n) : EqOn (Yn m) (Yn n) (Icc t₀ (t₀ + m)) :=
    eqOn_Icc_of_isOperatorRiccatiSolOn (hA.mono Icc_subset_Ici_self)
      (hS.mono Icc_subset_Ici_self) (hYn m)
      ((hYn n).mono (Icc_subset_Icc_right (add_le_add_right (Nat.cast_le.mpr hmn) t₀)))
      ((hYn0 m).trans (hYn0 n).symm)
  let N (t : ℝ) : ℕ := Nat.ceil (t - t₀) + 1
  let Y : ℝ → (H →L[𝕜] H) := fun t ↦ Yn (N t) t
  have hlt_N (t : ℝ) : t < t₀ + N t := by
    have := Nat.le_ceil (t - t₀); simp only [N, Nat.cast_add, Nat.cast_one]; linarith
  have hY_eq {n : ℕ} {s : ℝ} (hs : s ∈ Icc t₀ (t₀ + n)) : Y s = Yn n s := by
    rcases le_total (N s) n with hle | hle
    · exact hcompat (N s) n hle ⟨hs.1, (hlt_N s).le⟩
    · exact (hcompat n (N s) hle hs).symm
  refine ⟨Y, by simp [Y, hYn0], fun t ht ↦ ?_, fun t ht ↦
    nonneg_of_isOperatorRiccatiSolOn (hA.mono Icc_subset_Ici_self) (hS.mono Icc_subset_Ici_self)
      (fun s hs ↦ hR_pos s hs.1) (fun s hs ↦ hS_pos s hs.1) (hYn (N t)) (hYn0 (N t) ▸ hK₀)
      t ⟨ht, (hlt_N t).le⟩⟩
  have hmem : Icc t₀ (t₀ + N t) ∈ 𝓝[Ici t₀] t :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Ici t₀) (Iio_mem_nhds (hlt_N t)))
      fun s hs ↦ ⟨hs.1, hs.2.le⟩
  have hmem_N : t ∈ Icc t₀ (t₀ + N t) := ⟨ht, (hlt_N t).le⟩
  have hEq : EqOn Y (Yn (N t)) (Icc t₀ (t₀ + N t)) := fun _ hs ↦ hY_eq hs
  rw [hEq hmem_N]
  exact ((hYn (N t) t hmem_N).congr hEq (hEq hmem_N)).mono_of_mem_nhdsWithin hmem

/-- **Monotonicity of constant-coefficient Riccati flow from zero**: if `Y` solves
`Y'(t) = P + K† ∘L Y(t) + Y(t) ∘L K - Y(t) ∘L Q ∘L Y(t)` on `[0, ∞)` with `Y(0) = 0`, `0 ≤ P`,
`0 ≤ Q`, and `0 ≤ Y(t)` for all `t ≥ 0`, then `Y` is monotone in the Loewner order on `[0, ∞)`. -/
theorem monotoneOn_operatorRiccati_zero {K P Q : H →L[𝕜] H} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    {Y : ℝ → (H →L[𝕜] H)} (hY0 : Y 0 = 0)
    (hY : IsOperatorRiccatiSolOn (fun _ ↦ K.adjoint) (fun _ ↦ P) (fun _ ↦ Q) Y (Ici 0))
    (hY_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ Y t) :
    MonotoneOn Y (Ici 0) := by
  have hQ_sa : IsSelfAdjoint Q := (ContinuousLinearMap.nonneg_iff_isPositive.mp hQ).isSelfAdjoint
  have hY_sa : ∀ t ∈ Ici (0 : ℝ), IsSelfAdjoint (Y t) :=
    fun t ht ↦ (ContinuousLinearMap.nonneg_iff_isPositive.mp (hY_nonneg t ht)).isSelfAdjoint
  let D : ℝ → (H →L[𝕜] H) := fun t ↦ P + K.adjoint ∘L Y t + Y t ∘L K - Y t ∘L Q ∘L Y t
  have hY_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt Y (D t) (Ici 0) t := fun t ht ↦ by
    simpa only [D, ContinuousLinearMap.adjoint_adjoint] using hY t ht
  let N : ℝ → (H →L[𝕜] H) := fun t ↦ K - Q ∘L Y t
  have hD_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt D ((N t).adjoint ∘L D t + D t ∘L N t) (Ici 0) t := by
    intro t ht
    have hdY := hY_deriv t ht
    have h1 := (hasDerivWithinAt_const t (Ici (0 : ℝ)) P).add
      (hasDerivWithinAt_comp_op (hasDerivWithinAt_const t (Ici 0) K.adjoint) hdY)
    have h2 := h1.add (hasDerivWithinAt_comp_op hdY (hasDerivWithinAt_const t (Ici 0) K))
    have h3 := hasDerivWithinAt_comp_op hdY
      (hasDerivWithinAt_comp_op (hasDerivWithinAt_const t (Ici 0) Q) hdY)
    refine (h2.sub h3).congr_deriv ?_
    rw [show (N t).adjoint = K.adjoint - Y t ∘L Q by
      simp only [N, map_sub, ContinuousLinearMap.adjoint_comp, hQ_sa.adjoint_eq,
        (hY_sa t ht).adjoint_eq]]
    ext x
    simp only [N, add_apply, sub_apply, ContinuousLinearMap.comp_apply, zero_apply,
      map_sub, map_zero, zero_add, add_zero]
    abel
  obtain ⟨E, hE0, hE_deriv, hE_unit, -⟩ := exists_inv_linearOp_Ici (M := N)
    (continuousOn_const.sub (continuousOn_const.mul hY.continuousOn))
  let Z : ℝ → (H →L[𝕜] H) := fun t ↦ (E t).adjoint ∘L D t ∘L E t
  have hZ_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt Z 0 (Ici 0) t := by
    intro t ht
    have hEadj : HasDerivWithinAt (fun u ↦ (E u).adjoint) (-((E t).adjoint ∘L (N t).adjoint))
        (Ici 0) t :=
      (hasDerivWithinAt_adjoint (hE_deriv t ht)).congr_deriv <| by
        simp only [map_neg, ContinuousLinearMap.adjoint_comp]
    refine (hasDerivWithinAt_comp_op hEadj
      (hasDerivWithinAt_comp_op (hD_deriv t ht) (hE_deriv t ht))).congr_deriv ?_
    ext x
    simp only [neg_apply, add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_add, map_neg]
    abel
  have hZ_eq : ∀ t ∈ Ici (0 : ℝ), Z t = P := fun t ht ↦
    ((convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun u hu ↦ (hZ_deriv u hu).differentiableWithinAt)
      (fun u hu ↦ by rw [(hZ_deriv u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 u hu)]
                     simp)
      ht Set.self_mem_Ici).trans <| by
        ext x
        simp only [Z, D, hE0, hY0, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.comp_apply,
          one_apply_eq_self, add_apply, sub_apply, zero_apply, map_zero, add_zero, sub_zero]
  have hD_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ D t := by
    intro t ht
    have h1 : E t ∘L Ring.inverse (E t) = 1 := Ring.mul_inverse_cancel (E t) (hE_unit t ht)
    have h2 : (Ring.inverse (E t)).adjoint ∘L (E t).adjoint = 1 := by
      rw [← ContinuousLinearMap.adjoint_comp, h1, ContinuousLinearMap.adjoint_one]
    have hEq : D t = (Ring.inverse (E t)).adjoint ∘L P ∘L Ring.inverse (E t) := by
      rw [← hZ_eq t ht]; ext x
      have hx1 := DFunLike.congr_fun h1 x
      have hx2 := DFunLike.congr_fun h2 (D t x)
      simp only [Z, ContinuousLinearMap.comp_apply, one_apply_eq_self] at hx1 hx2 ⊢
      rw [hx1, hx2]
    rw [hEq]
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hP).adjoint_conj (Ring.inverse (E t)))
  intro s hs t ht hst
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(hY_sa t ht).sub (hY_sa s hs), fun x ↦ ?_⟩
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun u hu ↦ hasDerivWithinAt_re_inner (hY_deriv u hu) x)
    (fun u hu ↦ (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (hD_nonneg u (interior_subset hu))).re_inner_nonneg_left x)
  simpa only [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply,
    inner_sub_left, map_sub, sub_nonneg] using hmono hs ht hst

end OperatorRiccati

end ODE

/-! ### 3. Loewner order inversion and Vigier's strong convergence theorem -/

namespace ContinuousLinearMap

section Vigier

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma isStrictlyPositive_one_add {Y : H →L[𝕜] H} (hY : 0 ≤ Y) :
    IsStrictlyPositive (1 + Y) := by
  have hYpos := nonneg_iff_isPositive.mp hY
  exact isStrictlyPositive_iff_exists_coercive.mpr
    ⟨(IsSelfAdjoint.one _).add hYpos.isSelfAdjoint, 1, one_pos, fun x ↦ by
      rw [one_mul, inner_re_symm, add_apply, one_apply_eq_self, inner_add_left, map_add,
        inner_self_eq_norm_sq]
      exact le_add_of_nonneg_right (hYpos.re_inner_nonneg_left x)⟩

section OrderInversion

attribute [local instance] realAlgebra realIsScalarTower

/-- If `0 ≤ Y`, then `(1 + Y)⁻¹` is positive semidefinite. -/
theorem ringInverse_one_add_nonneg {Y : H →L[𝕜] H} (hY : 0 ≤ Y) :
    0 ≤ Ring.inverse (1 + Y) :=
  (isStrictlyPositive_one_add hY).ringInverse.nonneg

/-- If `0 ≤ Y`, then `(1 + Y)⁻¹ ≤ 1` in the Loewner order. -/
theorem ringInverse_one_add_le_one {Y : H →L[𝕜] H} (hY : 0 ≤ Y) :
    Ring.inverse (1 + Y) ≤ 1 := by
  have hpos := isStrictlyPositive_one_add hY
  set R : H →L[𝕜] H := Ring.inverse (1 + Y)
  have hRsa : R.adjoint = R :=
    (nonneg_iff_isPositive.mp hpos.ringInverse.nonneg).isSelfAdjoint.adjoint_eq
  have hYsa : Y.adjoint = Y := (nonneg_iff_isPositive.mp hY).isSelfAdjoint.adjoint_eq
  have hsub : 1 - R = R.adjoint ∘L (Y + Y.adjoint ∘L Y) ∘L R := by
    rw [hRsa, hYsa, ← mul_def, ← mul_def, ← mul_def]
    calc (1 : H →L[𝕜] H) - R = (1 + Y) * R - R := by rw [Ring.mul_inverse_cancel _ hpos.isUnit]
      _ = Y * R := by rw [add_mul, one_mul, add_sub_cancel_left]
      _ = (R * (1 + Y)) * Y * R := by rw [Ring.inverse_mul_cancel _ hpos.isUnit, one_mul]
      _ = R * ((1 + Y) * Y) * R := by rw [mul_assoc R (1 + Y) Y]
      _ = R * (Y + Y * Y) * R := by rw [add_mul, one_mul]
  rw [le_def, hsub]
  exact ((nonneg_iff_isPositive.mp hY).add (isPositive_adjoint_comp_self Y)).adjoint_conj R

/-- Loewner order reversal for `Y ↦ (1 + Y)⁻¹`: if `0 ≤ Y₁ ≤ Y₂`, then
`(1 + Y₂)⁻¹ ≤ (1 + Y₁)⁻¹`. -/
theorem ringInverse_one_add_antitone {Y₁ Y₂ : H →L[𝕜] H}
    (hY₁ : 0 ≤ Y₁) (hY₂ : 0 ≤ Y₂) (h12 : Y₁ ≤ Y₂) :
    Ring.inverse (1 + Y₂) ≤ Ring.inverse (1 + Y₁) := by
  set A : H →L[𝕜] H := 1 + Y₁
  set B : H →L[𝕜] H := 1 + Y₂
  have hA : IsStrictlyPositive A := isStrictlyPositive_one_add hY₁
  have hB : IsStrictlyPositive B := isStrictlyPositive_one_add hY₂
  have hAB : A ≤ B := add_le_add_right h12 1
  set T : H →L[𝕜] H := invSqrt A ∘L B ∘L invSqrt A
  have h1T : 1 ≤ T := by
    simpa only [adjoint_invSqrt, invSqrt_comp_self_comp_invSqrt hA] using
      conj_le_conj_of_le hAB (invSqrt A)
  have hTinv_le : Ring.inverse T ≤ 1 := by
    simpa only [add_sub_cancel] using ringInverse_one_add_le_one (sub_nonneg.mpr h1T)
  have hTinv_eq : Ring.inverse T = CFC.sqrt A ∘L Ring.inverse B ∘L CFC.sqrt A := by
    have hTu : IsUnit T := by
      simpa only [add_sub_cancel] using (isStrictlyPositive_one_add (sub_nonneg.mpr h1T)).isUnit
    have hmul : (CFC.sqrt A ∘L Ring.inverse B ∘L CFC.sqrt A) * T = 1 := by
      ext x
      simp only [T, mul_apply_eq_comp, comp_apply, one_apply_eq_self, cfcSqrt_apply_invSqrt hA]
      have h2 := DFunLike.congr_fun (Ring.inverse_mul_cancel B hB.isUnit) (invSqrt A x)
      simp only [mul_apply_eq_comp, one_apply_eq_self] at h2
      rw [h2, cfcSqrt_apply_invSqrt hA]
    calc Ring.inverse T = ((CFC.sqrt A ∘L Ring.inverse B ∘L CFC.sqrt A) * T) * Ring.inverse T := by
          rw [hmul, one_mul]
      _ = CFC.sqrt A ∘L Ring.inverse B ∘L CFC.sqrt A := by
          rw [mul_assoc, Ring.mul_inverse_cancel T hTu, mul_one]
  rw [hTinv_eq] at hTinv_le
  have hconj := conj_le_conj_of_le hTinv_le (invSqrt A)
  have hlhs : (invSqrt A).adjoint ∘L (CFC.sqrt A ∘L Ring.inverse B ∘L CFC.sqrt A) ∘L invSqrt A =
      Ring.inverse B := by
    ext x
    simp only [adjoint_invSqrt, comp_apply, cfcSqrt_apply_invSqrt hA, invSqrt_apply_cfcSqrt hA]
  have hrhs : (invSqrt A).adjoint ∘L (1 : H →L[𝕜] H) ∘L invSqrt A = Ring.inverse A := by
    rw [adjoint_invSqrt, ← mul_def, ← mul_def, one_mul, mul_def, invSqrt_comp_invSqrt_eq_inv hA]
  rwa [hlhs, hrhs] at hconj

end OrderInversion

/-- **Vigier's strong convergence theorem**: an antitone family `R : ℝ → (H →L[𝕜] H)` of positive
operators on `[t₀, ∞)` converges in the strong operator topology as `t → ∞` to a positive operator
`R₀` satisfying `0 ≤ R₀ ≤ R t` for all `t ≥ t₀`. -/
theorem exists_tendsto_pointwise_of_antitoneOn_nonneg {t₀ : ℝ}
    {R : ℝ → (H →L[𝕜] H)} (hanti : AntitoneOn R (Ici t₀))
    (hnn : ∀ t ∈ Ici t₀, 0 ≤ R t) :
    ∃ R₀ : H →L[𝕜] H, 0 ≤ R₀ ∧ (∀ t ∈ Ici t₀, R₀ ≤ R t) ∧
      ∀ x : H, Tendsto (fun t ↦ R t x) atTop (𝓝 (R₀ x)) := by
  have hnorm_le : ∀ t ∈ Ici t₀, ‖R t‖ ≤ ‖R t₀‖ :=
    fun t ht ↦ norm_le_norm_of_nonneg_of_le (hnn t ht) (hanti Set.self_mem_Ici ht ht)
  have hconv (x : H) : ∃ y : H, Tendsto (fun t ↦ R t x) atTop (𝓝 y) := by
    let φ : ℝ → ℝ := fun t ↦ RCLike.re ⟪R t x, x⟫_𝕜
    have hφ_anti : AntitoneOn φ (Ici t₀) :=
      fun s hs t ht hst ↦ re_inner_le_of_le (hanti hs ht hst) x
    have hφ_bdd : BddBelow (φ '' Ici t₀) := ⟨0, by
      rintro _ ⟨t, ht, rfl⟩; exact (nonneg_iff_isPositive.mp (hnn t ht)).re_inner_nonneg_left x⟩
    have hφ_lim : Tendsto φ atTop (𝓝 (sInf (φ '' Ici t₀))) :=
      tendsto_order.2 ⟨fun a ha ↦ eventually_atTop.2 ⟨t₀, fun t ht ↦
          ha.trans_le (csInf_le hφ_bdd ⟨t, ht, rfl⟩)⟩,
        fun b hb ↦ by
          obtain ⟨_, ⟨s, hs, rfl⟩, hsb⟩ :=
            (csInf_lt_iff hφ_bdd ⟨φ t₀, t₀, Set.self_mem_Ici, rfl⟩).1 hb
          exact eventually_atTop.2 ⟨s, fun t ht ↦ (hφ_anti hs (hs.trans ht) ht).trans_lt hsb⟩⟩
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    set δ : ℝ := ε ^ 2 / (2 * (‖R t₀‖ + 1))
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq δ (by positivity)
    have hdist {u v : ℝ} (hu : max N t₀ ≤ u) (hv : max N t₀ ≤ v) (huv : u ≤ v) :
        dist (R u x) (R v x) < ε := by
      have hu0 : t₀ ≤ u := (le_max_right N t₀).trans hu
      have hv0 : t₀ ≤ v := (le_max_right N t₀).trans hv
      have hDnn : 0 ≤ R u - R v := sub_nonneg.mpr (hanti hu0 hv0 huv)
      have hDle : R u - R v ≤ R t₀ :=
        (sub_le_self _ (hnn v hv0)).trans (hanti Set.self_mem_Ici hu0 hu0)
      have hφnn : 0 ≤ φ u - φ v := sub_nonneg.mpr (hφ_anti hu0 hv0 huv)
      have hφdiff : φ u - φ v < δ := by
        have := hN u ((le_max_left N t₀).trans hu) v ((le_max_left N t₀).trans hv)
        rwa [Real.dist_eq, abs_of_nonneg hφnn] at this
      have hsq : ‖R u x - R v x‖ ^ 2 ≤ ‖R t₀‖ * (φ u - φ v) := by
        calc ‖R u x - R v x‖ ^ 2 = ‖(R u - R v) x‖ ^ 2 := by simp only [sub_apply]
          _ ≤ ‖R t₀‖ * RCLike.re ⟪(R u - R v) x, x⟫_𝕜 :=
              norm_apply_sq_le_of_nonneg_of_le hDnn hDle x
          _ = ‖R t₀‖ * (φ u - φ v) := by simp only [φ, sub_apply, inner_sub_left, map_sub]
      have hpos : 0 < ‖R t₀‖ + 1 := by positivity
      have hδeq : (‖R t₀‖ + 1) * δ = ε ^ 2 / 2 := by simp only [δ]; field_simp
      rw [dist_eq_norm]
      exact lt_of_pow_lt_pow_left₀ 2 hε.le (by nlinarith [norm_nonneg (R t₀), sq_pos_of_pos hε])
    exact ⟨max N t₀, fun s hs t ht ↦ (le_total s t).elim (hdist hs ht)
      (fun hts ↦ by rw [dist_comm]; exact hdist ht hs hts)⟩
  choose f hf using hconv
  let R₀_lin : H →ₗ[𝕜] H :=
    { toFun := f
      map_add' := fun x y ↦ tendsto_nhds_unique (hf (x + y))
        (by simpa only [map_add] using (hf x).add (hf y))
      map_smul' := fun c x ↦ tendsto_nhds_unique (hf (c • x))
        (by simpa only [map_smul, RingHom.id_apply] using tendsto_const_nhds.smul (hf x)) }
  let R₀ : H →L[𝕜] H := R₀_lin.mkContinuous ‖R t₀‖ fun x ↦
    le_of_tendsto (hf x).norm (eventually_atTop.2 ⟨t₀, fun t ht ↦
      ((R t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hnorm_le t ht) (norm_nonneg x))⟩)
  have hR₀_eq (x : H) : R₀ x = f x := rfl
  have hR₀_sa : IsSelfAdjoint R₀ := isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦
    tendsto_nhds_unique
      (((hf x).inner tendsto_const_nhds).congr' (eventually_atTop.2 ⟨t₀, fun t ht ↦
        (nonneg_iff_isPositive.mp (hnn t ht)).isSymmetric x y⟩))
      (tendsto_const_nhds.inner (hf y))
  refine ⟨R₀, nonneg_iff_isPositive.mpr <| isPositive_def'.mpr ⟨hR₀_sa, fun x ↦
      ge_of_tendsto (RCLike.continuous_re.continuousAt.tendsto.comp
        ((hf x).inner tendsto_const_nhds)) (eventually_atTop.2 ⟨t₀, fun t ht ↦
          (nonneg_iff_isPositive.mp (hnn t ht)).re_inner_nonneg_left x⟩)⟩,
    fun t ht ↦ le_def.mpr <| isPositive_def'.mpr
      ⟨(nonneg_iff_isPositive.mp (hnn t ht)).isSelfAdjoint.sub hR₀_sa, fun x ↦ by
        have h1 : Tendsto (fun s ↦ (R t - R s) x) atTop (𝓝 ((R t - R₀) x)) := by
          simpa only [sub_apply, hR₀_eq] using tendsto_const_nhds.sub (hf x)
        exact ge_of_tendsto (RCLike.continuous_re.continuousAt.tendsto.comp
            (h1.inner tendsto_const_nhds)) (eventually_atTop.2 ⟨t, fun s hs ↦ by
          simpa only [Function.comp_def, sub_apply, inner_sub_left, map_sub, sub_nonneg] using
            re_inner_le_of_le (hanti ht (ht.trans hs) hs) x⟩)⟩,
    hf⟩

end Vigier

/-! ### 4. Hamiltonian operator matrices and invariant subspaces -/

section Intransitive

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A bounded linear operator `T : E →L[𝕜] E` is *intransitive* if it admits a nontrivial
(`≠ ⊥`, `≠ ⊤`) closed invariant subspace. -/
def IsIntransitive (T : E →L[𝕜] E) : Prop :=
  ∃ M : Submodule 𝕜 E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
    M ∈ Module.End.invtSubmodule T.toLinearMap

/-- Definitional equation for `ContinuousLinearMap.IsIntransitive`. -/
theorem isIntransitive_def (T : E →L[𝕜] E) :
    T.IsIntransitive = (∃ M : Submodule 𝕜 E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      M ∈ Module.End.invtSubmodule T.toLinearMap) := rfl

/-- Characterization of `ContinuousLinearMap.IsIntransitive`. -/
@[grind =] theorem isIntransitive_iff (T : E →L[𝕜] E) :
    T.IsIntransitive ↔ ∃ M : Submodule 𝕜 E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      M ∈ Module.End.invtSubmodule T.toLinearMap := Iff.rfl

/-- Elementwise characterization of `ContinuousLinearMap.IsIntransitive`. -/
theorem isIntransitive_iff_forall_mem (T : E →L[𝕜] E) :
    T.IsIntransitive ↔
      ∃ M : Submodule 𝕜 E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M := by
  simp only [isIntransitive_iff, Module.End.mem_invtSubmodule_iff_forall_mem_of_mem, coe_coe]

/-- Intransitivity is preserved under similarity by a continuous linear equivalence. -/
theorem IsIntransitive.conj {T : E →L[𝕜] E} (hT : T.IsIntransitive) (S : E ≃L[𝕜] F) :
    (S.toContinuousLinearMap ∘L T ∘L S.symm.toContinuousLinearMap).IsIntransitive := by
  rw [isIntransitive_iff_forall_mem] at hT ⊢
  obtain ⟨M, hcl, hbot, htop, hinv⟩ := hT
  refine ⟨M.map S.toLinearMap, ?_, ?_, ?_, ?_⟩
  · have heq : (M.map S.toLinearMap : Set F) = S.symm ⁻¹' (M : Set E) := by
      ext y; simp only [SetLike.mem_coe, Submodule.mem_map, Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
        fun hy ↦ ⟨S.symm y, hy, S.apply_symm_apply y⟩⟩
    exact heq ▸ hcl.preimage S.symm.continuous
  · intro h; apply hbot; rw [eq_bot_iff]; intro x hx
    have hSx : S x ∈ (⊥ : Submodule 𝕜 F) := h ▸ Submodule.mem_map_of_mem hx
    rw [Submodule.mem_bot] at hSx ⊢
    exact S.injective (hSx.trans (map_zero S).symm)
  · intro h; apply htop; rw [eq_top_iff]; intro x _
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (h.symm ▸ Submodule.mem_top : S x ∈ _)
    exact (S.injective hyx) ▸ hy
  · intro y hy; obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact Submodule.mem_map.mpr ⟨T x, hinv x hx, by simp⟩

/-- Intransitivity is invariant under similarity by a continuous linear equivalence. -/
theorem isIntransitive_conj_iff (T : E →L[𝕜] E) (S : E ≃L[𝕜] F) :
    (S.toContinuousLinearMap ∘L T ∘L S.symm.toContinuousLinearMap).IsIntransitive ↔
      T.IsIntransitive := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj S⟩
  have h' := h.conj S.symm; rw [ContinuousLinearEquiv.symm_symm] at h'
  have heq : S.symm.toContinuousLinearMap ∘L
      (S.toContinuousLinearMap ∘L T ∘L S.symm.toContinuousLinearMap) ∘L
      S.toContinuousLinearMap = T := by ext x; simp
  rwa [heq] at h'

/-- Nonzero scalar multiplication preserves intransitivity. -/
theorem isIntransitive_smul_iff (T : E →L[𝕜] E) {c : 𝕜} (hc : c ≠ 0) :
    (c • T).IsIntransitive ↔ T.IsIntransitive := by
  simp only [isIntransitive_iff_forall_mem]
  refine exists_congr fun M ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa only [smul_apply, smul_smul, inv_mul_cancel₀ hc, one_smul] using M.smul_mem c⁻¹ (h x hx)
  · simpa only [smul_apply] using M.smul_mem c (h x hx)

/-- Negation preserves intransitivity. -/
theorem isIntransitive_neg_iff (T : E →L[𝕜] E) : (-T).IsIntransitive ↔ T.IsIntransitive := by
  simpa only [neg_one_smul] using isIntransitive_smul_iff T (neg_ne_zero.mpr one_ne_zero)

end Intransitive

section Hamiltonian

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The canonical symplectic operator `J = [[0, -1], [1, 0]]` on `WithLp 2 (H × H)`. -/
def symplecticJ : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) := blockOp 0 (-1) 1 0

/-- Definitional equation for `ContinuousLinearMap.symplecticJ`. -/
theorem symplecticJ_def : symplecticJ (𝕜 := 𝕜) (H := H) = blockOp 0 (-1) 1 0 := rfl

/-- Pointwise action of `symplecticJ`. -/
@[simp, grind =] theorem symplecticJ_apply (z : WithLp 2 (H × H)) :
    symplecticJ (𝕜 := 𝕜) z = WithLp.toLp 2 (-z.snd, z.fst) := by simp [symplecticJ_def]

/-- `symplecticJ ∘L symplecticJ = -1`. -/
@[simp] theorem symplecticJ_comp_symplecticJ :
    (symplecticJ (𝕜 := 𝕜) (H := H)) ∘L symplecticJ = -1 := by
  ext z; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

variable [CompleteSpace H]

/-- The adjoint of `symplecticJ` is `-symplecticJ`. -/
@[simp] theorem adjoint_symplecticJ : (symplecticJ (𝕜 := 𝕜) (H := H)).adjoint = -symplecticJ := by
  rw [symplecticJ_def, adjoint_blockOp, ← blockOp_neg]
  simp only [map_zero, map_neg, adjoint_one, neg_zero, neg_neg]

/-- The bounded Hamiltonian operator matrix `[[K, Q], [P, -K†]]` on `WithLp 2 (H × H)`. -/
def hamiltonianOp (K P Q : H →L[𝕜] H) : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) :=
  blockOp K Q P (-K.adjoint)

/-- Definitional equation for `ContinuousLinearMap.hamiltonianOp`. -/
theorem hamiltonianOp_def (K P Q : H →L[𝕜] H) :
    hamiltonianOp K P Q = blockOp K Q P (-K.adjoint) := rfl

/-- Pointwise action of `hamiltonianOp K P Q`. -/
@[simp, grind =] theorem hamiltonianOp_apply (K P Q : H →L[𝕜] H) (z : WithLp 2 (H × H)) :
    hamiltonianOp K P Q z = WithLp.toLp 2 (K z.fst + Q z.snd, P z.fst - K.adjoint z.snd) := by
  simp [hamiltonianOp_def, sub_eq_add_neg]

/-- Adjoint of `hamiltonianOp K P Q`. -/
@[simp] theorem adjoint_hamiltonianOp (K P Q : H →L[𝕜] H) :
    (hamiltonianOp K P Q).adjoint = blockOp K.adjoint P.adjoint Q.adjoint (-K) := by
  simp [hamiltonianOp_def]

/-- A bounded operator `M` on `WithLp 2 (H × H)` is *Hamiltonian* if `M.blockEntry12` and
`M.blockEntry21` are self-adjoint and `M.blockEntry22 = -(M.blockEntry11)†`. -/
def IsHamiltonian (M : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)) : Prop :=
  IsSelfAdjoint M.blockEntry12 ∧ IsSelfAdjoint M.blockEntry21 ∧
    M.blockEntry22 = -(M.blockEntry11)†

/-- Definitional equation for `ContinuousLinearMap.IsHamiltonian`. -/
theorem isHamiltonian_def (M : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)) :
    M.IsHamiltonian = (IsSelfAdjoint M.blockEntry12 ∧ IsSelfAdjoint M.blockEntry21 ∧
      M.blockEntry22 = -(M.blockEntry11)†) := rfl

/-- Block-entry characterization of `ContinuousLinearMap.IsHamiltonian`. -/
@[grind =] theorem isHamiltonian_iff (M : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)) :
    M.IsHamiltonian ↔ IsSelfAdjoint M.blockEntry12 ∧ IsSelfAdjoint M.blockEntry21 ∧
      M.blockEntry22 = -(M.blockEntry11)† := Iff.rfl

/-- A `2 × 2` block operator `blockOp A B C D` is Hamiltonian iff `B` and `C` are self-adjoint
and `D = -A†`. -/
theorem isHamiltonian_blockOp_iff {A B C D : H →L[𝕜] H} :
    (blockOp A B C D).IsHamiltonian ↔ IsSelfAdjoint B ∧ IsSelfAdjoint C ∧ D = -A† := by
  simp only [isHamiltonian_iff, blockEntry11_blockOp, blockEntry12_blockOp,
    blockEntry21_blockOp, blockEntry22_blockOp]

/-- `hamiltonianOp K P Q` is Hamiltonian whenever `P` and `Q` are self-adjoint. -/
theorem isHamiltonian_hamiltonianOp {K P Q : H →L[𝕜] H}
    (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q) : (hamiltonianOp K P Q).IsHamiltonian :=
  isHamiltonian_blockOp_iff.mpr ⟨hQ, hP, rfl⟩

/-- Symplectic characterization of Hamiltonian operators: `M` is Hamiltonian iff
`M† ∘L symplecticJ + symplecticJ ∘L M = 0`. -/
theorem isHamiltonian_iff_symplectic {M : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)} :
    M.IsHamiltonian ↔ M† ∘L symplecticJ + symplecticJ ∘L M = 0 := by
  conv_rhs => rw [← blockOp_blockEntries M]
  rw [symplecticJ_def, adjoint_blockOp, blockOp_comp_blockOp, blockOp_comp_blockOp, ← blockOp_add,
    ← blockOp_zero, blockOp_eq_iff, isHamiltonian_iff]
  simp only [comp_zero, zero_comp, add_zero, zero_add, comp_neg, neg_comp, one_def, comp_id,
    id_comp, isSelfAdjoint_iff']
  constructor
  · rintro ⟨h12, h21, h22⟩
    refine ⟨by rw [h21]; abel, by rw [h22]; abel, ?_, by rw [h12]; abel⟩
    rw [h22, map_neg, adjoint_adjoint]; abel
  · rintro ⟨h1, h2, -, h4⟩
    exact ⟨eq_of_sub_eq_zero (by rw [← neg_zero, ← h4]; abel),
      eq_of_sub_eq_zero (by rw [← h1]; abel),
      eq_neg_of_add_eq_zero_right (by rw [← neg_zero, ← h2]; abel)⟩

/-- Symplectic skew-adjointness `H† J + J H = 0` for a Hamiltonian operator matrix with
self-adjoint off-diagonal blocks `P` and `Q`. -/
theorem adjoint_hamiltonianOp_comp_symplecticJ_add {K P Q : H →L[𝕜] H}
    (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q) :
    (hamiltonianOp K P Q).adjoint ∘L symplecticJ + symplecticJ ∘L hamiltonianOp K P Q = 0 :=
  isHamiltonian_iff_symplectic.mp (isHamiltonian_hamiltonianOp hP hQ)

private def graphV (S : H →L[𝕜] H) : H →L[𝕜] WithLp 2 (H × H) :=
  WithLp.inlL 2 𝕜 H H ∘L S - WithLp.inrL 2 𝕜 H H ∘L (1 - S)

private def graphW (S : H →L[𝕜] H) : WithLp 2 (H × H) →L[𝕜] H :=
  (1 - S) ∘L WithLp.fstL 2 𝕜 H H + S ∘L WithLp.sndL 2 𝕜 H H

omit [CompleteSpace H] in
private lemma range_graphV_eq_ker_graphW (S : H →L[𝕜] H) :
    LinearMap.range (graphV S).toLinearMap = LinearMap.ker (graphW S).toLinearMap := by
  ext z; simp only [LinearMap.mem_range, LinearMap.mem_ker, coe_coe]
  refine ⟨by rintro ⟨x, rfl⟩; simp [graphV, graphW], fun hz ↦ ⟨z.fst - z.snd, ?_⟩⟩
  simp only [graphW, add_apply, comp_apply, sub_apply, WithLp.fstL_apply, WithLp.sndL_apply,
    one_apply_eq_self] at hz
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp only [graphV, sub_apply, comp_apply, WithLp.inlL_apply, WithLp.inrL_apply,
      WithLp.ofLp_sub, Prod.fst_sub, sub_zero, map_sub]
    change S z.fst - S z.snd = z.fst; exact eq_of_sub_eq_zero (by rw [← neg_zero, ← hz]; abel)
  · simp only [graphV, sub_apply, comp_apply, WithLp.inlL_apply, WithLp.inrL_apply,
      WithLp.ofLp_sub, Prod.snd_sub, zero_sub, one_apply_eq_self, map_sub]
    change -(z.fst - S z.fst) - -(z.snd - S z.snd) = z.snd
    exact eq_of_sub_eq_zero (by rw [← neg_zero, ← hz]; abel)

/-- **Hamiltonian invariant subspace theorem**: on any nontrivial complete real or complex Hilbert
space `H`, every bounded Hamiltonian operator matrix `hamiltonianOp K P Q = [[K, Q], [P, -K†]]`
with `0 ≤ P` and `0 ≤ Q` is intransitive (admits a nontrivial closed invariant subspace). -/
theorem isIntransitive_hamiltonianOp [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [Nontrivial H]
    (K : H →L[𝕜] H) {P Q : H →L[𝕜] H} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    (hamiltonianOp K P Q).IsIntransitive := by
  obtain ⟨Y, hY0, hY_sol, hY_nn⟩ := ODE.exists_nonneg_operatorRiccati_Ici (t₀ := 0)
    (A := fun _ ↦ K.adjoint) (R := fun _ ↦ P) (S := fun _ ↦ Q)
    continuousOn_const continuousOn_const continuousOn_const
    (fun _ _ ↦ hP) (fun _ _ ↦ hQ) le_rfl
  have hY_mono : MonotoneOn Y (Ici 0) :=
    ODE.monotoneOn_operatorRiccati_zero hP hQ hY0 hY_sol hY_nn
  let N : ℝ → (H →L[𝕜] H) := fun t ↦ K - Q ∘L Y t
  obtain ⟨G, hG0, hG_deriv, hG_unit, -⟩ := ODE.exists_inv_linearOp_Ici (M := N)
    (continuousOn_const.sub (continuousOn_const.mul hY_sol.continuousOn))
  let H_op : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) := hamiltonianOp K P Q
  let H_R : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) := (-H_op).restrictScalars ℝ
  let zFun (x : H) (t : ℝ) : WithLp 2 (H × H) := WithLp.toLp 2 (G t x, -(Y t (G t x)))
  have hz_eq (x : H) {t : ℝ} (ht : 0 ≤ t) :
      zFun x t = NormedSpace.exp (t • H_R) (WithLp.toLp 2 (x, 0)) := by
    have hYG_deriv : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ -(Y r ∘L G r))
        (-(K.adjoint ∘L Y u ∘L G u + P ∘L G u)) (Ici 0) u := fun u hu ↦ by
      have hYu : HasDerivWithinAt Y (P + K.adjoint ∘L Y u + Y u ∘L K - Y u ∘L Q ∘L Y u)
          (Ici 0) u := by simpa only [adjoint_adjoint] using hY_sol u hu
      let B := (compL 𝕜 H H H).bilinearRestrictScalars ℝ ℝ
      refine (B.hasDerivWithinAt_of_bilinear hYu (hG_deriv u hu)).neg.congr_deriv ?_
      ext v; simp only [B, N, bilinearRestrictScalars_apply, coe_restrictScalars', compL_apply,
        neg_apply, add_apply, sub_apply, comp_apply, map_add, map_sub, map_neg]; abel
    have hz_deriv : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt (zFun x) (H_R (zFun x u)) (Ici 0) u := by
      intro u hu
      let eval1 := ((WithLp.inlL 2 𝕜 H H).restrictScalars ℝ).comp
        ((ContinuousLinearMap.apply 𝕜 H x).restrictScalars ℝ)
      let eval2 := ((WithLp.inrL 2 𝕜 H H).restrictScalars ℝ).comp
        ((ContinuousLinearMap.apply 𝕜 H x).restrictScalars ℝ)
      have hsum : HasDerivWithinAt (fun r ↦ eval1 (G r) + eval2 (-(Y r ∘L G r)))
          (eval1 (-(N u ∘L G u)) + eval2 (-(K.adjoint ∘L Y u ∘L G u + P ∘L G u))) (Ici 0) u :=
        (eval1.hasFDerivAt.comp_hasDerivWithinAt u (hG_deriv u hu)).add
          (eval2.hasFDerivAt.comp_hasDerivWithinAt u (hYG_deriv u hu))
      have hfun : (fun r ↦ eval1 (G r) + eval2 (-(Y r ∘L G r))) = zFun x := funext fun r ↦
        WithLp.ofLp_injective 2 <| Prod.ext (by simp [eval1, eval2, zFun])
          (by simp [eval1, eval2, zFun])
      rw [hfun] at hsum
      refine hsum.congr_deriv <| WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
      · simp [eval1, eval2, H_R, H_op, zFun, N]; abel
      · simp [eval1, eval2, H_R, H_op, zFun]; abel
    simpa only [show zFun x 0 = WithLp.toLp 2 (x, 0) by simp [zFun, hG0, hY0]] using
      eq_exp_smul_apply_of_hasDerivWithinAt (fun u hu ↦ (hz_deriv u hu).continuousWithinAt)
        (fun u hu ↦ (hz_deriv u hu).mono (Ici_subset_Ici.mpr hu)) ht
  let Rt : ℝ → (H →L[𝕜] H) := fun t ↦ Ring.inverse (1 + Y t)
  have hRt_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ Rt t := fun t ht ↦ ringInverse_one_add_nonneg (hY_nn t ht)
  have hRt_le1 : ∀ t ∈ Ici (0 : ℝ), Rt t ≤ 1 := fun t ht ↦ ringInverse_one_add_le_one (hY_nn t ht)
  obtain ⟨R, -, -, hR_lim⟩ := exists_tendsto_pointwise_of_antitoneOn_nonneg
    (fun s hs t ht hst ↦
      ringInverse_one_add_antitone (hY_nn s hs) (hY_nn t ht) (hY_mono hs ht hst)) hRt_nn
  set M : Submodule 𝕜 (WithLp 2 (H × H)) := LinearMap.ker (graphW R).toLinearMap
  have hM_closed : IsClosed (M : Set (WithLp 2 (H × H))) :=
    isClosed_eq (graphW R).continuous continuous_const
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hM_ne_bot : M ≠ ⊥ := fun hbot ↦ by
    have hmem : graphV R x₀ ∈ M := by
      change graphV R x₀ ∈ LinearMap.ker (graphW R).toLinearMap
      rw [← range_graphV_eq_ker_graphW R]; exact ⟨x₀, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hx₀ <| by simpa [graphV] using congrArg (fun z : WithLp 2 (H × H) ↦ z.fst - z.snd) hmem
  have hM_ne_top : M ≠ ⊤ := fun htop ↦
    hx₀ <| by simpa [graphW] using LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top :
      WithLp.toLp 2 (x₀, x₀) ∈ M)
  have hW_exp_V : ∀ s ≥ (0 : ℝ), ∀ x : H,
      graphW R (NormedSpace.exp (s • H_R) (graphV R x)) = 0 := by
    intro s hs x
    have hstep (t : ℝ) (ht : 0 ≤ t) :
        graphW (Rt (t + s)) (NormedSpace.exp (s • H_R) (graphV (Rt t) x)) = 0 := by
      have hYR : Y t (Rt t x) = (1 - Rt t) x := by
        have hmul := DFunLike.congr_fun
          (Ring.mul_inverse_cancel (1 + Y t) (isStrictlyPositive_one_add (hY_nn t ht)).isUnit) x
        simp only [Rt, mul_apply_eq_comp, add_apply, one_apply_eq_self, sub_apply] at hmul ⊢
        exact eq_sub_of_add_eq' hmul
      set y : H := Ring.inverse (G t) (Rt t x)
      have hGy : G t y = Rt t x := by
        simpa only [mul_apply_eq_comp, one_apply_eq_self] using
          DFunLike.congr_fun (Ring.mul_inverse_cancel (G t) (hG_unit t ht)) (Rt t x)
      have hVt : graphV (Rt t) x = zFun y t := WithLp.ofLp_injective 2 <| Prod.ext
        (by simp [graphV, zFun, hGy]) (by simp [graphV, zFun, hGy, hYR])
      have hts : 0 ≤ t + s := by linarith
      rw [hVt, hz_eq y ht, ← exp_add_smul_apply H_R s t, add_comm s t, ← hz_eq y hts]
      have hRYts : Rt (t + s) (Y (t + s) (G (t + s) y)) = (1 - Rt (t + s)) (G (t + s) y) := by
        have hmul := DFunLike.congr_fun (Ring.inverse_mul_cancel (1 + Y (t + s))
          (isStrictlyPositive_one_add (hY_nn (t + s) hts)).isUnit) (G (t + s) y)
        simp only [Rt, mul_apply_eq_comp, add_apply, one_apply_eq_self, sub_apply,
          map_add] at hmul ⊢
        exact eq_sub_of_add_eq' hmul
      simp [graphW, zFun, hRYts]
    have hV_lim : Tendsto (fun t ↦ graphV (Rt t) x) atTop (𝓝 (graphV R x)) := by
      simpa only [graphV, sub_apply, comp_apply, Function.comp_def] using
        ((WithLp.inlL 2 𝕜 H H).continuous.tendsto _ |>.comp (hR_lim x)).sub
          ((WithLp.inrL 2 𝕜 H H).continuous.tendsto _ |>.comp
            (by simpa only [sub_apply, one_apply_eq_self] using tendsto_const_nhds.sub (hR_lim x)))
    have hW_lim (z : WithLp 2 (H × H)) :
        Tendsto (fun t ↦ (graphW (Rt (t + s))).restrictScalars ℝ z) atTop
          (𝓝 ((graphW R).restrictScalars ℝ z)) := by
      have hshift : Tendsto (fun t : ℝ ↦ t + s) atTop atTop :=
        tendsto_atTop_add_const_right atTop s tendsto_id
      have h1 : Tendsto (fun t ↦ (1 - Rt (t + s)) z.fst) atTop (𝓝 ((1 - R) z.fst)) := by
        simpa only [sub_apply, one_apply_eq_self, Function.comp_def] using
          tendsto_const_nhds.sub ((hR_lim z.fst).comp hshift)
      simpa only [graphW, coe_restrictScalars', add_apply, comp_apply, WithLp.fstL_apply,
        WithLp.sndL_apply, Function.comp_def] using h1.add ((hR_lim z.snd).comp hshift)
    have hW_norm : ∀ᶠ t : ℝ in atTop, ‖(graphW (Rt (t + s))).restrictScalars ℝ‖ ≤ 2 := by
      have hone : ‖(1 : H →L[𝕜] H)‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v ↦ by simp
      refine eventually_atTop.2 ⟨0, fun t ht ↦ ?_⟩
      rw [norm_restrictScalars]
      have hts : t + s ∈ Ici (0 : ℝ) := by simp only [mem_Ici]; linarith
      have hnormR : ‖Rt (t + s)‖ ≤ 1 :=
        (norm_le_norm_of_nonneg_of_le (hRt_nn _ hts) (hRt_le1 _ hts)).trans hone
      have hnorm1R : ‖1 - Rt (t + s)‖ ≤ 1 :=
        (norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr (hRt_le1 _ hts))
          (sub_le_self _ (hRt_nn _ hts))).trans hone
      refine opNorm_le_bound _ (by positivity) fun z ↦ ?_
      change ‖(1 - Rt (t + s)) z.fst + Rt (t + s) z.snd‖ ≤ 2 * ‖z‖
      have h1 := ((1 - Rt (t + s)).le_opNorm z.fst).trans
        (mul_le_mul hnorm1R (WithLp.norm_fst_le H z) (norm_nonneg _) zero_le_one)
      have h2 := ((Rt (t + s)).le_opNorm z.snd).trans
        (mul_le_mul hnormR (WithLp.norm_snd_le H z) (norm_nonneg _) zero_le_one)
      linarith [norm_add_le ((1 - Rt (t + s)) z.fst) (Rt (t + s) z.snd)]
    exact tendsto_nhds_unique
      (tendsto_apply_of_eventually_norm_le hW_norm (hW_lim _)
        ((NormedSpace.exp (s • H_R)).continuous.tendsto _ |>.comp hV_lim))
      (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨0, fun t ht ↦ (hstep t ht).symm⟩))
  have hM_inv : ∀ w ∈ M, H_op w ∈ M := by
    intro w hw
    have hw_range : w ∈ LinearMap.range (graphV R).toLinearMap := by
      rwa [range_graphV_eq_ker_graphW R]
    obtain ⟨x, rfl⟩ := by simpa only [LinearMap.mem_range, coe_coe] using hw_range
    have hderiv0 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • H_R) (graphV R x))
        (H_R (graphV R x)) 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, mul_apply_eq_comp, one_apply_eq_self,
        add_zero] using (hasDerivAt_exp_smul_const' H_R 0).clm_apply (hasDerivAt_const 0 _)
    have hslope : Tendsto (fun s : ℝ ↦ s⁻¹ • (NormedSpace.exp (s • H_R) (graphV R x) - graphV R x))
        (𝓝[>] (0 : ℝ)) (𝓝 (H_R (graphV R x))) :=
      ((hasDerivAt_iff_tendsto_slope.mp hderiv0).mono_left (nhdsWithin_mono 0 (show
        Ioi (0 : ℝ) ⊆ {0}ᶜ from fun s (hs : 0 < s) ↦ Set.mem_compl_singleton_iff.mpr
          (ne_of_gt hs)))).congr fun s ↦ by simp [slope_def_module]
    have hmem_slope : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
        s⁻¹ • (NormedSpace.exp (s • H_R) (graphV R x) - graphV R x) ∈ M :=
      eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ by
        simpa only [algebraMap_smul] using
          M.smul_mem (algebraMap ℝ 𝕜 s⁻¹) (M.sub_mem (hW_exp_V s hs.le x) hw)
    have hneg_mem : -H_op (graphV R x) ∈ M := hM_closed.mem_of_tendsto hslope hmem_slope
    simpa only [neg_neg] using M.neg_mem hneg_mem
  exact (isIntransitive_iff_forall_mem H_op).mpr ⟨M, hM_closed, hM_ne_bot, hM_ne_top, hM_inv⟩

end Hamiltonian

end ContinuousLinearMap

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Active positive witness for `ODE.IsOperatorRiccatiSolOn` on `ℂ`: `Y(t) = (1 + t)⁻¹ • 1`
solves `Y'(t) = -Y(t) ∘L 1 ∘L Y(t)` on `[0, ∞)` with `Y(0) = 1`. -/
theorem ODE.isOperatorRiccatiSolOn_inv_one_add :
    ODE.IsOperatorRiccatiSolOn (𝕜 := ℂ) (H := ℂ) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1)
      (fun t ↦ ((1 + t)⁻¹ : ℝ) • (1 : ℂ →L[ℂ] ℂ)) (Ici 0) := by
  intro t (ht : 0 ≤ t)
  have hd : HasDerivAt (fun s : ℝ ↦ (1 + s)⁻¹) (-(1 + t) ^ (-2 : ℤ)) t :=
    (((hasDerivAt_id' t).const_add (1 : ℝ)).inv (by linarith)).congr_deriv <| by
      rw [zpow_neg, show ((1 + t) ^ (2 : ℤ)) = (1 + t) ^ 2 by norm_cast]; ring
  refine (hd.smul_const (1 : ℂ →L[ℂ] ℂ)).hasDerivWithinAt.congr_deriv
    (ContinuousLinearMap.ext fun z ↦ ?_)
  simp only [map_zero, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp,
    add_zero, zero_sub, neg_apply, ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self,
    zpow_neg, show ((1 + t) ^ (2 : ℤ)) = (1 + t) ^ 2 by norm_cast, Complex.real_smul]
  push_cast; rw [sq, mul_inv]; ring

/-- Negative witness for `ODE.IsOperatorRiccatiSolOn` on `ℂ`: the constant zero path does not
solve `Y'(t) = 1` on `[0, ∞)`. -/
theorem ODE.not_isOperatorRiccatiSolOn_zero_one :
    ¬ ODE.IsOperatorRiccatiSolOn (𝕜 := ℂ) (H := ℂ)
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (Ici 0) := by
  intro h
  have hu := uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici
  have heq := ((h 0 Set.self_mem_Ici).derivWithin hu).symm.trans
    ((hasDerivWithinAt_const 0 (Ici 0) (0 : ℂ →L[ℂ] ℂ)).derivWithin hu)
  have h1 := DFunLike.congr_fun heq (1 : ℂ); simp at h1

/-- Active positive witness for `ContinuousLinearMap.IsHamiltonian` on `WithLp 2 (ℂ × ℂ)`. -/
theorem ContinuousLinearMap.isHamiltonian_hamiltonianOp_witness_complex :
    (ContinuousLinearMap.hamiltonianOp (𝕜 := ℂ) (H := ℂ) 0 1 1).IsHamiltonian :=
  ContinuousLinearMap.isHamiltonian_hamiltonianOp (IsSelfAdjoint.one _) (IsSelfAdjoint.one _)

/-- Negative witness for `ContinuousLinearMap.IsHamiltonian`: the identity on `WithLp 2 (ℂ × ℂ)`
is not Hamiltonian. -/
theorem ContinuousLinearMap.not_isHamiltonian_one_complex :
    ¬ (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).IsHamiltonian := by
  intro h
  have h1 : (1 : ℂ →L[ℂ] ℂ) = -1 := by
    simpa [← ContinuousLinearMap.blockOp_one, ContinuousLinearMap.isHamiltonian_blockOp_iff,
      ContinuousLinearMap.adjoint_one] using h
  have h2 := DFunLike.congr_fun h1 (1 : ℂ); norm_num at h2

/-- Active positive witness for `ContinuousLinearMap.IsIntransitive`: a Hamiltonian operator matrix
on `WithLp 2 (ℂ × ℂ)` is intransitive. -/
theorem ContinuousLinearMap.isIntransitive_hamiltonianOp_witness_complex :
    (ContinuousLinearMap.hamiltonianOp (𝕜 := ℂ) (H := ℂ) 0 1 1).IsIntransitive :=
  ContinuousLinearMap.isIntransitive_hamiltonianOp 0 zero_le_one zero_le_one

/-- Negative witness for `ContinuousLinearMap.IsIntransitive` on `WithLp 2 (ℝ × ℝ)` and sharpness
of positivity in `isIntransitive_hamiltonianOp`: `symplecticJ = hamiltonianOp 0 1 (-1)` has no
nontrivial closed real invariant subspace. -/
theorem ContinuousLinearMap.not_isIntransitive_symplecticJ_real :
    ¬ (ContinuousLinearMap.symplecticJ (𝕜 := ℝ) (H := ℝ)).IsIntransitive := by
  rw [ContinuousLinearMap.isIntransitive_iff_forall_mem]
  rintro ⟨M, _, hbot, htop, hinv⟩
  obtain ⟨v, hv, hv0⟩ := M.ne_bot_iff.mp hbot
  have hnorm : v.fst ^ 2 + v.snd ^ 2 ≠ 0 := fun h0 ↦ hv0 <|
    WithLp.ofLp_injective 2 <| Prod.ext
      (by change v.fst = 0; nlinarith [sq_nonneg v.fst, sq_nonneg v.snd])
      (by change v.snd = 0; nlinarith [sq_nonneg v.fst, sq_nonneg v.snd])
  apply htop; rw [eq_top_iff]; intro w _
  set d : ℝ := v.fst ^ 2 + v.snd ^ 2
  have hcomb : ((v.fst * w.fst + v.snd * w.snd) / d) • v +
      ((-v.snd * w.fst + v.fst * w.snd) / d) •
        ContinuousLinearMap.symplecticJ (𝕜 := ℝ) v = w :=
    WithLp.ofLp_injective 2 <| Prod.ext
      (by simp only [ContinuousLinearMap.symplecticJ_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
            Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          change ((v.fst * w.fst + v.snd * w.snd) / d) * v.fst +
            ((-v.snd * w.fst + v.fst * w.snd) / d) * (-v.snd) = w.fst
          field_simp [hnorm]; ring)
      (by simp only [ContinuousLinearMap.symplecticJ_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
            Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          change ((v.fst * w.fst + v.snd * w.snd) / d) * v.snd +
            ((-v.snd * w.fst + v.fst * w.snd) / d) * v.fst = w.snd
          field_simp [hnorm]; ring)
  rw [← hcomb]; exact M.add_mem (M.smul_mem _ hv) (M.smul_mem _ (hinv v hv))

end Witnesses
