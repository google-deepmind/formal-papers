module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.VariationalAnalysis.NormalCone

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Mangasarian–Fromovitz Constraint Qualification (MFCQ)

Reusable Mangasarian–Fromovitz constraint qualification (MFCQ), multiplier boundedness and
compactness, Abadie tangent-cone equality, KKT necessity, Fréchet normal-cone representation,
and variational inequality equivalence for smooth nonlinear programs
$\min \{ f(x) \mid h_i(x) = 0,\ g_j(x) \ge 0 \}$:

1. **MFCQ (`HasMFCQ`)**: definition, `_def`/`_iff`/gradient characterizations, `HasLICQ.hasMFCQ`,
   and openness (`eventually_of_continuousAt_fderiv`, `eventually_of_contDiffAt`).
2. **KKT multiplier boundedness & compactness**: quantitative bounds and compactness under MFCQ.
3. **Abadie CQ, KKT necessity, normal cone & VI equivalence**: Bouligand tangent cone equality,
   KKT necessity, Fréchet normal cone characterization, and VI KKT equivalence on convex sets.
4. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: MFCQ without LICQ, and failure of MFCQ
   giving unbounded or empty KKT multipliers.

## References

* Qingna Li, Zhen Li, Alain Zemkoho, *Bilevel hyperparameter optimization for support vector
  classification: theoretical analysis and a solution method*, arXiv:2110.01697 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff NNReal

namespace Optimization

private lemma continuousAt_matrix_inv {X κ : Type*} [TopologicalSpace X] [Fintype κ]
    [DecidableEq κ] {M : X → Matrix κ κ ℝ} {x : X} (hM : ContinuousAt M x)
    (hdet : (M x).det ≠ 0) : ContinuousAt (fun y ↦ (M y)⁻¹) x := by
  have heq : (fun y ↦ (M y)⁻¹) = fun y ↦ ((M y).det)⁻¹ • (M y).adjugate :=
    funext fun y ↦ by simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (((continuous_id.matrix_det).continuousAt.comp hM).inv₀ hdet).smul
    ((continuous_id.matrix_adjugate).continuousAt.comp hM)

/-! ### 1. Mangasarian–Fromovitz Constraint Qualification (MFCQ) -/

namespace NonlinearProgram

section MFCQDefs
variable {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mangasarian–Fromovitz Constraint Qualification (MFCQ) at `x`: equality Fréchet derivatives are
linearly independent in `StrongDual ℝ E`, and some direction `d` annihilates equality derivatives
while being strictly positive on every active inequality derivative. -/
def HasMFCQ (P : NonlinearProgram E ιEq ιIneq) (x : E) : Prop :=
  LinearIndependent ℝ (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x) ∧
    ∃ d : E, (∀ i : ιEq, fderiv ℝ (P.eqCon i) x d = 0) ∧
      (∀ j ∈ P.activeSet x, 0 < fderiv ℝ (P.ineqCon j) x d)

/-- Definitional unfolding of `NonlinearProgram.HasMFCQ`. -/
theorem hasMFCQ_def (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.HasMFCQ x = (LinearIndependent ℝ (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x) ∧
      ∃ d : E, (∀ i : ιEq, fderiv ℝ (P.eqCon i) x d = 0) ∧
        (∀ j ∈ P.activeSet x, 0 < fderiv ℝ (P.ineqCon j) x d)) := rfl

@[simp, grind =] theorem hasMFCQ_iff (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.HasMFCQ x ↔ LinearIndependent ℝ (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x) ∧
      ∃ d : E, (∀ i : ιEq, fderiv ℝ (P.eqCon i) x d = 0) ∧
        (∀ j ∈ P.activeSet x, 0 < fderiv ℝ (P.ineqCon j) x d) := Iff.rfl

/-- LICQ implies MFCQ when the constraint index types are finite. -/
theorem HasLICQ.hasMFCQ [Finite ιEq] [Finite ιIneq] {P : NonlinearProgram E ιEq ιIneq} {x : E}
    (hlicq : P.HasLICQ x) : P.HasMFCQ x := by
  refine ⟨hlicq.comp Sum.inl Sum.inl_injective, ?_⟩
  let target : ιEq ⊕ {j : ιIneq // P.ineqCon j x = 0} → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  obtain ⟨d, hd⟩ : target ∈ (ContinuousLinearMap.pi
      (Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)
        (fun j : {j : ιIneq // P.ineqCon j x = 0} ↦ fderiv ℝ (P.ineqCon j.val) x))).range := by
    rw [(P.hasLICQ_iff_range_eq_top x).1 hlicq]; trivial
  exact ⟨d, fun i ↦ by simpa [target] using congr_fun hd (Sum.inl i), fun j hj ↦ by
    have : fderiv ℝ (P.ineqCon j) x d = 1 := by simpa [target] using congr_fun hd (Sum.inr ⟨j, hj⟩)
    linarith⟩

end MFCQDefs

section MFCQGradientAndOpenness
variable {E ιEq ιIneq : Type*}

/-- Equivalent gradient formulation of `HasMFCQ` on a complete real inner product space. -/
theorem hasMFCQ_iff_gradient [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.HasMFCQ x ↔ LinearIndependent ℝ (fun i : ιEq ↦ ∇ (P.eqCon i) x) ∧
      ∃ d : E, (∀ i : ιEq, ⟪∇ (P.eqCon i) x, d⟫_ℝ = 0) ∧
        (∀ j ∈ P.activeSet x, 0 < ⟪∇ (P.ineqCon j) x, d⟫_ℝ) := by
  let e : E ≃ₗ[ℝ] StrongDual ℝ E := (InnerProductSpace.toDual ℝ E).toLinearEquiv
  have hcomp : (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x) =
      e.toLinearMap ∘ (fun i : ιEq ↦ ∇ (P.eqCon i) x) := funext fun i ↦ by simp [e]
  rw [hasMFCQ_iff]; refine and_congr ?_ (exists_congr fun _ ↦ by simp)
  rw [hcomp]; exact ⟨fun h ↦ h.of_comp e.toLinearMap, fun h ↦ h.map' e.toLinearMap e.ker⟩

private theorem linearIndependent_iff_range_pi_eq_top_mfcq {κ : Type*} [Finite κ]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (f : κ → StrongDual ℝ E) :
    LinearIndependent ℝ f ↔ (ContinuousLinearMap.pi f).range = ⊤ := by
  classical
  cases nonempty_fintype κ
  refine ⟨fun hf ↦ by_contra fun hne ↦ ?_,
    fun htop ↦ Fintype.linearIndependent_iff.2 fun c hc k ↦ ?_⟩
  · obtain ⟨Λ, hΛ0, hker⟩ :=
      Submodule.exists_le_ker_of_lt_top (ContinuousLinearMap.pi f).range (lt_top_iff_ne_top.2 hne)
    obtain ⟨c, rfl⟩ := (LinearEquiv.piRing ℝ ℝ κ ℝ).symm.surjective Λ
    have hc_sum : ∑ k : κ, c k • f k = 0 := by
      ext v; simpa [FunLike.coe_sum, Finset.sum_apply, mul_comm] using
        (LinearMap.mem_ker.1 (hker ⟨v, rfl⟩))
    exact hΛ0 (by simp [show c = 0 from funext ((Fintype.linearIndependent_iff.1 hf) c hc_sum)])
  · obtain ⟨v, hv⟩ : (Pi.single k (1 : ℝ) : κ → ℝ) ∈ (ContinuousLinearMap.pi f).range := by
      rw [htop]; trivial
    have hval : (∑ j : κ, c j • f j) v = c k := calc
      (∑ j : κ, c j • f j) v = ∑ j : κ, c j * f j v := by simp
      _ = ∑ j : κ, c j * (Pi.single k (1 : ℝ) : κ → ℝ) j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [show f j v = _ from congr_fun hv j]
      _ = c k := by simp [Pi.single_apply]
    linarith [show (∑ j : κ, c j • f j) v = 0 by rw [hc]; rfl]

/-- **Openness of MFCQ**: if `ιEq` and `ιIneq` are finite, the inequality constraints and all
constraint Fréchet derivatives are continuous at `x`, and MFCQ holds at `x`, then MFCQ holds on a
neighborhood of `x`. -/
theorem HasMFCQ.eventually_of_continuousAt_fderiv [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite ιEq] [Finite ιIneq] {P : NonlinearProgram E ιEq ιIneq} {x : E} (hmfcq : P.HasMFCQ x)
    (hIneqCont : ∀ j, ContinuousAt (P.ineqCon j) x)
    (hEqDeriv : ∀ i, ContinuousAt (fderiv ℝ (P.eqCon i)) x)
    (hIneqDeriv : ∀ j, ContinuousAt (fderiv ℝ (P.ineqCon j)) x) :
    ∀ᶠ y in 𝓝 x, P.HasMFCQ y := by
  classical
  cases nonempty_fintype ιEq; cases nonempty_fintype ιIneq
  obtain ⟨hEqIndep, d, hdEq, hdIneq⟩ := hmfcq
  have hEqTop := (linearIndependent_iff_range_pi_eq_top_mfcq _).1 hEqIndep
  have hv_ex : ∀ k : ιEq, ∃ v : E, ∀ i : ιEq,
      fderiv ℝ (P.eqCon i) x v = if i = k then 1 else 0 := fun k ↦ by
    obtain ⟨v, hv⟩ : (Pi.single k (1 : ℝ) : ιEq → ℝ) ∈
        (ContinuousLinearMap.pi (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)).range := by
      rw [hEqTop]; trivial
    exact ⟨v, fun i ↦ by simpa [Pi.single_apply, eq_comm] using congr_fun hv i⟩
  choose v hv using hv_ex
  let M : E → Matrix ιEq ιEq ℝ := fun y ↦ Matrix.of fun i k ↦ fderiv ℝ (P.eqCon i) y (v k)
  have hMx : M x = 1 := by ext i k; simp [M, hv, Matrix.one_apply]
  have hM_cont : ContinuousAt M x := continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun k ↦
    (ContinuousLinearMap.apply ℝ ℝ (v k)).continuous.continuousAt.comp (hEqDeriv i)
  have hdet_ne : (M x).det ≠ 0 := by rw [hMx, Matrix.det_one]; exact one_ne_zero
  have hadj_cont := continuousAt_matrix_inv hM_cont hdet_ne
  let b : E → ιEq → ℝ := fun y i ↦ fderiv ℝ (P.eqCon i) y d
  have hb_cont : ContinuousAt b x := continuousAt_pi.2 fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ d).continuous.continuousAt.comp (hEqDeriv i)
  let c : E → ιEq → ℝ := fun y ↦ (M y)⁻¹ *ᵥ b y
  have hc_cont : ContinuousAt c x := continuousAt_pi.2 fun k ↦ tendsto_finsetSum _ fun i _ ↦
    ((continuous_apply i).continuousAt.comp
      ((continuous_apply k).continuousAt.comp hadj_cont)).mul
      ((continuous_apply i).continuousAt.comp hb_cont)
  let dFun : E → E := fun y ↦ d - ∑ k : ιEq, c y k • v k
  have hdFun_cont : ContinuousAt dFun x := continuousAt_const.sub <|
    tendsto_finsetSum _ fun k _ ↦ ((continuous_apply k).continuousAt.comp hc_cont).smul
      continuousAt_const
  have hdFun_x : dFun x = d := by
    have hcx : c x = 0 := by simp [c, show b x = 0 from funext hdEq]
    simp [dFun, hcx]
  have hev_ineq : ∀ᶠ y in 𝓝 x, ∀ j ∈ P.activeSet x, 0 < fderiv ℝ (P.ineqCon j) y (dFun y) :=
    Filter.eventually_all.2 fun j ↦ by
      by_cases hj : j ∈ P.activeSet x
      · have hcj : ContinuousAt (fun y ↦ fderiv ℝ (P.ineqCon j) y (dFun y)) x :=
          (isBoundedBilinearMap_apply.continuous.continuousAt).comp
            ((hIneqDeriv j).prodMk hdFun_cont)
        exact (hcj.eventually (Ioi_mem_nhds (by simpa [hdFun_x] using hdIneq j hj))).mono
          fun _ hy _ ↦ hy
      · exact Eventually.of_forall fun _ hj' ↦ absurd hj' hj
  filter_upwards [P.eventually_activeSet_subset hIneqCont,
      (continuousAt_pi.2 hEqDeriv).eventually hEqIndep.eventually,
      ((continuous_id.matrix_det).continuousAt.comp hM_cont).eventually
        (isOpen_ne.mem_nhds hdet_ne), hev_ineq] with y hsub hindep hdet hineq
  refine ⟨hindep, dFun y, fun i ↦ ?_, fun j hj ↦ hineq j (hsub hj)⟩
  have hMc : (M y *ᵥ c y) i = b y i := congr_fun (by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (M y) (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]) i
  have hsum_eq : fderiv ℝ (P.eqCon i) y (∑ k : ιEq, c y k • v k) = (M y *ᵥ c y) i := by
    rw [map_sum]; simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, M, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [map_sub, hsum_eq, hMc]; exact sub_self _

/-- **Openness of MFCQ for $C^1$ constraints**: if `ιEq` and `ιIneq` are finite, every constraint
is $C^1$ at `x`, and MFCQ holds at `x`, then MFCQ holds on a neighborhood of `x`. -/
theorem HasMFCQ.eventually_of_contDiffAt [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite ιEq] [Finite ιIneq] {P : NonlinearProgram E ιEq ιIneq} {x : E}
    (hmfcq : P.HasMFCQ x) (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) x) : ∀ᶠ y in 𝓝 x, P.HasMFCQ y :=
  hmfcq.eventually_of_continuousAt_fderiv (fun j ↦ (hIneq j).continuousAt)
    (fun i ↦ (hEq i).continuousAt_fderiv one_ne_zero)
    (fun j ↦ (hIneq j).continuousAt_fderiv one_ne_zero)

end MFCQGradientAndOpenness

/-! ### 2. Boundedness and Compactness of KKT Multipliers under MFCQ -/

section MultiplierBoundedness
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Under `P.HasMFCQ x`, the set of KKT multipliers `(μ, lam)` at `x` admits an explicit uniform
norm bound `C ≥ 0`. -/
theorem exists_multiplier_bound_of_hasMFCQ (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (hmfcq : P.HasMFCQ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : ιEq → ℝ) (lam : ιIneq → ℝ),
      P.IsKKTPoint x μ lam → ‖μ‖ ≤ C ∧ ‖lam‖ ≤ C := by
  classical
  obtain ⟨hEqIndep, d, hdEq, hdIneq⟩ := hmfcq
  have hlam_bound : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (μ : ιEq → ℝ) (lam : ιIneq → ℝ),
      P.IsKKTPoint x μ lam → ‖lam‖ ≤ C₁ := by
    by_cases hA : (P.activeSet x).Nonempty
    · let Afin : Finset ιIneq := Finset.univ.filter fun j ↦ j ∈ P.activeSet x
      have hAfin_ne : Afin.Nonempty :=
        let ⟨j, hj⟩ := hA; ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
      let δ : ℝ := Afin.inf' hAfin_ne (fun j ↦ fderiv ℝ (P.ineqCon j) x d)
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hAfin_ne).2 fun j hj ↦
        hdIneq j (Finset.mem_filter.1 hj).2
      refine ⟨max 0 ((fderiv ℝ P.obj x d) / δ), le_max_left _ _, fun μ lam hkkt ↦ ?_⟩
      have hstat_d : fderiv ℝ P.obj x d = ∑ j : ιIneq, lam j * fderiv ℝ (P.ineqCon j) x d := by
        have h0 := congr_arg (fun L : StrongDual ℝ E ↦ L d) hkkt.stationarity
        simp only [FunLike.coe_sub, FunLike.coe_sum, FunLike.coe_smul, Pi.sub_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hdEq, mul_zero, Finset.sum_const_zero,
          sub_zero] at h0
        change _ - _ = 0 at h0; linarith
      rw [pi_norm_le_iff_of_nonneg (le_max_left _ _)]; intro j
      rw [Real.norm_eq_abs, abs_of_nonneg (hkkt.2.1 j)]
      by_cases hj : j ∈ P.activeSet x
      · have hδ_le := Finset.inf'_le (f := fun j ↦ fderiv ℝ (P.ineqCon j) x d)
          (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
        have hterm_le : lam j * fderiv ℝ (P.ineqCon j) x d ≤ fderiv ℝ P.obj x d := by
          rw [hstat_d]
          exact Finset.single_le_sum (fun k _ ↦ by
            by_cases hk : k ∈ P.activeSet x
            · exact mul_nonneg (hkkt.2.1 k) (hdIneq k hk).le
            · rw [hkkt.lam_eq_zero_of_not_mem_activeSet hk, zero_mul]) (Finset.mem_univ j)
        exact ((le_div_iff₀ hδ_pos).2 ((mul_le_mul_of_nonneg_left hδ_le (hkkt.2.1 j)).trans
          hterm_le)).trans (le_max_right _ _)
      · rw [hkkt.lam_eq_zero_of_not_mem_activeSet hj]; exact le_max_left _ _
    · refine ⟨0, le_rfl, fun μ lam hkkt ↦ (pi_norm_le_iff_of_nonneg le_rfl).2 fun j ↦ ?_⟩
      rw [hkkt.lam_eq_zero_of_not_mem_activeSet (fun h ↦ hA ⟨j, h⟩), norm_zero]
  obtain ⟨C₁, hC₁_nn, hlam_le⟩ := hlam_bound
  let T : (ιEq → ℝ) →ₗ[ℝ] StrongDual ℝ E :=
    { toFun := fun μ ↦ ∑ i : ιEq, μ i • fderiv ℝ (P.eqCon i) x
      map_add' := fun _ _ ↦ by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Pi.smul_apply, smul_smul, Finset.smul_sum] }
  have hT_ker : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.2 fun μ₁ μ₂ h ↦
    sub_eq_zero.1 (funext ((Fintype.linearIndependent_iff.1 hEqIndep) (μ₁ - μ₂)
      (by rw [show ∑ i, (μ₁ - μ₂) i • fderiv ℝ (P.eqCon i) x = T (μ₁ - μ₂) from rfl,
        map_sub, h, sub_self])))
  obtain ⟨c, -, hantilip⟩ := T.exists_antilipschitzWith hT_ker
  let M : ℝ := ‖fderiv ℝ P.obj x‖ + C₁ * ∑ j : ιIneq, ‖fderiv ℝ (P.ineqCon j) x‖
  refine ⟨max C₁ ((c : ℝ) * M), le_trans hC₁_nn (le_max_left _ _), fun μ lam hkkt ↦ ?_⟩
  have hlam : ‖lam‖ ≤ C₁ := hlam_le μ lam hkkt
  have hTμ_eq : T μ = fderiv ℝ P.obj x - ∑ j : ιIneq, lam j • fderiv ℝ (P.ineqCon j) x := by
    have h1 := sub_eq_zero.1 hkkt.stationarity; change ∑ i, _ = _; rw [← h1]; abel
  have hTμ_norm : ‖T μ‖ ≤ M := by
    rw [hTμ_eq]
    calc ‖fderiv ℝ P.obj x - ∑ j : ιIneq, lam j • fderiv ℝ (P.ineqCon j) x‖
        ≤ ‖fderiv ℝ P.obj x‖ + ∑ j : ιIneq, ‖lam j • fderiv ℝ (P.ineqCon j) x‖ :=
          (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ ‖fderiv ℝ P.obj x‖ + ∑ j : ιIneq, C₁ * ‖fderiv ℝ (P.ineqCon j) x‖ := by
          gcongr with j _; rw [norm_smul]
          exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm lam j).trans hlam) (norm_nonneg _)
      _ = M := by simp [M, Finset.mul_sum]
  have hμ_le : ‖μ‖ ≤ (c : ℝ) * M :=
    (by simpa [map_zero] using hantilip.le_mul_norm_sub μ 0 : ‖μ‖ ≤ (c : ℝ) * ‖T μ‖).trans
      (mul_le_mul_of_nonneg_left hTμ_norm c.coe_nonneg)
  exact ⟨hμ_le.trans (le_max_right _ _), hlam.trans (le_max_left _ _)⟩

/-- Under `P.HasMFCQ x`, the set of KKT multiplier pairs `(μ, lam)` at `x` is compact in
`(ιEq → ℝ) × (ιIneq → ℝ)`. -/
theorem isCompact_kktMultipliers_of_hasMFCQ (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (hmfcq : P.HasMFCQ x) :
    IsCompact {p : (ιEq → ℝ) × (ιIneq → ℝ) | P.IsKKTPoint x p.1 p.2} := by
  obtain ⟨C, -, hbound⟩ := P.exists_multiplier_bound_of_hasMFCQ hmfcq
  let ProdT := (ιEq → ℝ) × (ιIneq → ℝ)
  have hclosed : IsClosed {p : ProdT | P.IsKKTPoint x p.1 p.2} := by
    have heq : {p : ProdT | P.IsKKTPoint x p.1 p.2} =
        {p : ProdT | P.IsFeasible x} ∩ (⋂ j : ιIneq, {p : ProdT | 0 ≤ p.2 j}) ∩
        (⋂ j : ιIneq, {p : ProdT | p.2 j * P.ineqCon j x = 0}) ∩
        {p : ProdT | fderiv ℝ P.obj x -
          (∑ i : ιEq, p.1 i • fderiv ℝ (P.eqCon i) x) -
          (∑ j : ιIneq, p.2 j • fderiv ℝ (P.ineqCon j) x) = 0} := by
      ext p; simp [isKKTPoint_iff, and_assoc]
    rw [heq]
    have hfeas_cl : IsClosed {p : ProdT | P.IsFeasible x} := by
      by_cases hf : P.IsFeasible x
      · have h : {p : ProdT | P.IsFeasible x} = Set.univ :=
          Set.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ hf⟩
        rw [h]; exact isClosed_univ
      · have h : {p : ProdT | P.IsFeasible x} = ∅ :=
          Set.ext fun _ ↦ ⟨fun hp ↦ hf hp, False.elim⟩
        rw [h]; exact isClosed_empty
    refine (((hfeas_cl.inter (isClosed_iInter fun j ↦ isClosed_le continuous_const
      ((continuous_apply j).comp continuous_snd))).inter (isClosed_iInter fun j ↦ isClosed_eq
      (((continuous_apply j).comp continuous_snd).mul continuous_const) continuous_const)).inter
      (isClosed_eq ((continuous_const.sub (continuous_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp continuous_fst).smul continuous_const)).sub
        (continuous_finsetSum _ fun j _ ↦
          ((continuous_apply j).comp continuous_snd).smul continuous_const)) continuous_const))
  refine (isCompact_closedBall (0 : ProdT) C).of_isClosed_subset hclosed fun p hp ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le (hbound p.1 p.2 hp).1 (hbound p.1 p.2 hp).2

end MultiplierBoundedness

/-! ### 3. Abadie CQ, KKT Necessity, Normal Cone, and Variational Inequality Equivalence -/

section AbadieAndKKT
variable {E ιEq ιIneq : Type*}

/-- Every Bouligand tangent vector `v ∈ tangentConeAt ℝ≥0 P.feasibleSet x` at a feasible point `x`
belongs to `P.linearizedFeasibleCone x` when all constraints are Fréchet differentiable at `x`. -/
theorem tangentConeAt_feasibleSet_subset_linearizedFeasibleCone
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) :
    tangentConeAt ℝ≥0 P.feasibleSet x ⊆ P.linearizedFeasibleCone x := by
  intro v hv
  rcases exists_fun_of_mem_tangentConeAt hv with ⟨α, l, hl, c, d, hd₀, hds, hcd⟩
  have hxd : Tendsto (fun n ↦ x + d n) l (𝓝 x) := by simpa using tendsto_const_nhds.add hd₀
  have hlim_deriv : ∀ (φ : E → ℝ), DifferentiableAt ℝ φ x →
      Tendsto (fun n ↦ (c n : ℝ) * (φ (x + d n) - φ x)) l (𝓝 (fderiv ℝ φ x v)) := by
    intro φ hφ
    have ho := (hφ.hasFDerivAt.isLittleO).comp_tendsto hxd
    have h1 : Tendsto (fun n ↦ (c n : ℝ) * fderiv ℝ φ x (d n)) l (𝓝 (fderiv ℝ φ x v)) :=
      (((fderiv ℝ φ x).continuous.tendsto v).comp hcd).congr fun n ↦ by
        change fderiv ℝ φ x ((c n : ℝ) • d n) = _; rw [map_smul, smul_eq_mul]
    have hrem : Tendsto (fun n ↦ (c n : ℝ) * (φ (x + d n) - φ x - fderiv ℝ φ x (d n))) l (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      have hbound_c : ∀ᶠ n in l, ‖(c n : ℝ) • d n‖ ≤ ‖v‖ + 1 :=
        (((continuous_norm.tendsto v).comp hcd).eventually
          (Iio_mem_nhds (lt_add_one ‖v‖))).mono fun _ h ↦ h.le
      let δ : ℝ := ε / (‖v‖ + 2)
      filter_upwards [hbound_c, ho.bound (div_pos hε (by positivity) : 0 < δ)] with n hcn hdn
      rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg (c n).coe_nonneg]
      have hnorm_cn : (c n : ℝ) * ‖d n‖ ≤ ‖v‖ + 1 := by
        simpa [norm_smul, Real.norm_of_nonneg (c n).coe_nonneg] using hcn
      have hdn' : |φ (x + d n) - φ x - fderiv ℝ φ x (d n)| ≤ δ * ‖d n‖ := by
        simpa [Real.norm_eq_abs, add_sub_cancel_left] using hdn
      calc (c n : ℝ) * |φ (x + d n) - φ x - fderiv ℝ φ x (d n)|
          ≤ δ * ((c n : ℝ) * ‖d n‖) := by
            linarith [mul_le_mul_of_nonneg_left hdn' (c n).coe_nonneg]
        _ ≤ δ * (‖v‖ + 1) := mul_le_mul_of_nonneg_left hnorm_cn (div_pos hε (by positivity)).le
        _ < ε := by
            dsimp only [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [norm_nonneg v]
    have hadd := h1.add hrem; rw [add_zero] at hadd; exact hadd.congr fun n ↦ by ring
  refine ⟨fun i ↦ tendsto_nhds_unique (hlim_deriv (P.eqCon i) (hEq i))
      (tendsto_const_nhds.congr' (hds.mono fun n hn ↦ by
        dsimp only; rw [hn.1 i, hx.1 i, sub_self, mul_zero])),
    fun j hj ↦ ge_of_tendsto (hlim_deriv (P.ineqCon j) (hIneq j))
      (hds.mono fun n hn ↦ by rw [hj, sub_zero]; exact mul_nonneg (c n).coe_nonneg (hn.2 j))⟩

/-- Under `P.HasMFCQ x` and strict differentiability of equality constraints (plus differentiability
of inequalities), any strictly interior linearized direction `d` is tangent to a feasible curve. -/
theorem exists_feasible_curve_strict_of_hasMFCQ [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Finite ιEq] [Finite ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x d : E} (hx : P.IsFeasible x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hEqIndep : LinearIndependent ℝ (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x))
    (hdEq : ∀ i, fderiv ℝ (P.eqCon i) x d = 0)
    (hdIneq : ∀ j ∈ P.activeSet x, 0 < fderiv ℝ (P.ineqCon j) x d) :
    ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ d 0 ∧ ∀ᶠ t in 𝓝[≥] (0 : ℝ), γ t ∈ P.feasibleSet := by
  classical
  cases nonempty_fintype ιEq; cases nonempty_fintype ιIneq
  let H : E → (ιEq → ℝ) := fun y i ↦ P.eqCon i y
  let DH : E →L[ℝ] (ιEq → ℝ) := ContinuousLinearMap.pi (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)
  obtain ⟨Pker, hPker⟩ := DH.ker_closedComplemented_of_finiteDimensional_range
  let L : E ≃L[ℝ] (ιEq → ℝ) × DH.ker := DH.equivProdOfSurjectiveOfIsCompl Pker
    ((linearIndependent_iff_range_pi_eq_top_mfcq _).1 hEqIndep)
    (LinearMap.range_eq_of_proj hPker) (LinearMap.isCompl_of_proj hPker)
  let prodFun : E → (ιEq → ℝ) × DH.ker := fun u ↦ (H u, Pker (u - x))
  have hProd : HasStrictFDerivAt prodFun (L : E →L[ℝ] (ιEq → ℝ) × DH.ker) x :=
    (hasStrictFDerivAt_pi.2 hEq).prodMk
      (Pker.hasStrictFDerivAt.comp x ((hasStrictFDerivAt_id x).sub_const x))
  let inv := hProd.localInverse prodFun L x
  let line : ℝ → (ιEq → ℝ) × DH.ker := fun t ↦ prodFun x + t • L d
  let γ : ℝ → E := fun t ↦ inv (line t)
  have hline0 : line 0 = prodFun x := by simp [line]
  have hγ0 : γ 0 = x := by
    change inv (line 0) = x; rw [hline0]; exact hProd.localInverse_apply_image
  have hline_deriv : HasDerivAt line (L d) 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (L d); rw [one_smul] at h1
    exact h1.const_add (prodFun x)
  have hγ_deriv : HasDerivAt γ d 0 := by
    have hinv : HasFDerivAt inv (L.symm : (ιEq → ℝ) × DH.ker →L[ℝ] E) (line 0) := by
      rw [hline0]; exact hProd.to_localInverse.hasFDerivAt
    simpa [γ, Function.comp_def, L.symm_apply_apply d] using hinv.comp_hasDerivAt 0 hline_deriv
  have hHγ : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), H (γ t) = 0 := by
    have htend : Tendsto line (𝓝 (0 : ℝ)) (𝓝 (prodFun x)) := by
      simpa [hline0] using hline_deriv.continuousAt.tendsto
    filter_upwards [htend.eventually hProd.eventually_right_inverse] with t ht
    have hfst : H (γ t) = H x + t • (L d).1 := congr_arg Prod.fst ht
    rwa [show H x = 0 from funext hx.1, show (L d).1 = 0 from funext hdEq, smul_zero, add_zero]
      at hfst
  have hineq_ev : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ), ∀ j : ιIneq, 0 ≤ P.ineqCon j (γ t) :=
    Filter.eventually_all.2 fun j ↦ by
      by_cases hj : j ∈ P.activeSet x
      · have hcomp : HasDerivAt (P.ineqCon j ∘ γ) (fderiv ℝ (P.ineqCon j) x d) 0 :=
          (by rw [hγ0]; exact (hIneq j).hasFDerivAt :
            HasFDerivAt (P.ineqCon j) _ (γ 0)).comp_hasDerivAt 0 hγ_deriv
        have hslope : Tendsto (fun t : ℝ ↦ (P.ineqCon j (γ t) - P.ineqCon j x) / t)
            (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ (P.ineqCon j) x d)) :=
          ((hasDerivAt_iff_tendsto_slope.1 hcomp).mono_left
            (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))).congr'
            (Eventually.of_forall fun _ ↦ by simp [slope_def_field, hγ0])
        have hpos_Ioi : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < P.ineqCon j (γ t) := by
          filter_upwards [hslope.eventually (Ioi_mem_nhds (hdIneq j hj)),
            self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht0
          have hmul := mul_pos ht ht0
          rwa [div_mul_cancel₀ _ ht0.ne', show P.ineqCon j x = 0 from hj, sub_zero] at hmul
        rw [eventually_nhdsWithin_iff] at hpos_Ioi ⊢
        filter_upwards [hpos_Ioi] with t ht ht0
        rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht0) with rfl | hlt
        · rw [hγ0]; exact hx.2 j
        · exact (ht hlt).le
      · have hc : Tendsto (fun t ↦ P.ineqCon j (γ t)) (𝓝 (0 : ℝ)) (𝓝 (P.ineqCon j x)) :=
          (hIneq j).continuousAt.tendsto.comp (by simpa [hγ0] using hγ_deriv.continuousAt.tendsto)
        exact nhdsWithin_le_nhds
          ((hc.eventually (Ioi_mem_nhds (hx.ineqCon_pos_of_not_mem_activeSet hj))).mono
            fun _ h ↦ h.le)
  refine ⟨γ, hγ0, hγ_deriv, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hHγ, hineq_ev] with t htH htI
  exact ⟨fun i ↦ congr_fun htH i, htI⟩

/-- **Abadie Constraint Qualification from MFCQ**: under strict differentiability of equality
constraints, differentiability of inequalities, and `P.HasMFCQ x` at a feasible point `x`,
`tangentConeAt ℝ≥0 P.feasibleSet x = P.linearizedFeasibleCone x`. -/
theorem tangentConeAt_feasibleSet_eq_linearizedFeasibleCone_of_hasMFCQ
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Finite ιEq] [Finite ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) (hmfcq : P.HasMFCQ x) :
    tangentConeAt ℝ≥0 P.feasibleSet x = P.linearizedFeasibleCone x := by
  refine Subset.antisymm
    (P.tangentConeAt_feasibleSet_subset_linearizedFeasibleCone hx
      (fun i ↦ (hEq i).differentiableAt) hIneq) ?_
  intro v hv
  obtain ⟨hEqIndep, d, hdEq, hdIneq⟩ := hmfcq
  have hstrict_mem : ∀ w : E, (∀ i, fderiv ℝ (P.eqCon i) x w = 0) →
      (∀ j ∈ P.activeSet x, 0 < fderiv ℝ (P.ineqCon j) x w) →
      w ∈ tangentConeAt ℝ≥0 P.feasibleSet x := fun w hwEq hwIneq ↦ by
    obtain ⟨γ, hγ0, hγ_deriv, hfeas⟩ :=
      P.exists_feasible_curve_strict_of_hasMFCQ hx hEq hIneq hEqIndep hwEq hwIneq
    have hcont : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := by
      simpa [hγ0] using hγ_deriv.continuousAt.tendsto
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (γ t - x)) (𝓝[>] (0 : ℝ)) (𝓝 w) :=
      ((hasDerivAt_iff_tendsto_slope.1 hγ_deriv).mono_left
        (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))).congr'
        (Eventually.of_forall fun _ ↦ by simp [slope_def_module, hγ0])
    refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ))
      (fun t ↦ (⟨(max 0 t)⁻¹, inv_nonneg.2 (le_max_left 0 t)⟩ : ℝ≥0)) (fun t ↦ γ t - x) ?_ ?_ ?_
    · have hsub : Tendsto (fun t : ℝ ↦ γ t - x) (𝓝[>] (0 : ℝ)) (𝓝 (x - x)) :=
        (hcont.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
      rwa [sub_self] at hsub
    · filter_upwards [hfeas.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)] with t ht
      simpa [add_sub_cancel] using ht
    · refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht : 0 < t)
      change t⁻¹ • (γ t - x) = (max 0 t)⁻¹ • (γ t - x); rw [max_eq_right ht.le]
  have hclosed : IsClosed (tangentConeAt ℝ≥0 P.feasibleSet x) := by
    rw [tangentConeAt_eq_biInter_closure]; exact isClosed_biInter fun _ _ ↦ isClosed_closure
  have hseq_mem : ∀ n : ℕ, v + ((1 : ℝ) / ((n : ℝ) + 1)) • d ∈ tangentConeAt ℝ≥0 P.feasibleSet x :=
    fun n ↦ hstrict_mem _ (fun i ↦ by rw [map_add, map_smul, hv.1 i, hdEq i, smul_zero, add_zero])
      (fun j hj ↦ by
        rw [map_add, map_smul, smul_eq_mul]
        linarith [hv.2 j hj, mul_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) (hdIneq j hj)])
  have hlim : Tendsto (fun n : ℕ ↦ v + ((1 : ℝ) / ((n : ℝ) + 1)) • d) atTop (𝓝 v) := by
    have hsm : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • d) atTop (𝓝 ((0 : ℝ) • d)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.smul_const d
    simpa using tendsto_const_nhds.add hsm
  exact hclosed.mem_of_tendsto hlim (Eventually.of_forall hseq_mem)

/-- First-order necessary optimality condition on `P.linearizedFeasibleCone x` under `P.HasMFCQ x`:
`0 ≤ fderiv ℝ P.obj x v` for every `v ∈ P.linearizedFeasibleCone x`. -/
theorem fderiv_obj_nonneg_of_isLocalMinOn_hasMFCQ [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Finite ιEq] [Finite ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) (hmfcq : P.HasMFCQ x)
    {v : E} (hv : v ∈ P.linearizedFeasibleCone x) : 0 ≤ fderiv ℝ P.obj x v := by
  have hnorm := VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hx hmin
    hObj.hasFDerivAt
  have hv_tan : v ∈ tangentConeAt ℝ≥0 P.feasibleSet x := by
    rwa [P.tangentConeAt_feasibleSet_eq_linearizedFeasibleCone_of_hasMFCQ hx hEq hIneq hmfcq]
  simpa using VariationalAnalysis.apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt
    hnorm hv_tan

private lemma exists_multipliers_of_forall_linearized_nonneg [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (ψ : StrongDual ℝ E)
    (hψ : ∀ v ∈ P.linearizedFeasibleCone x, 0 ≤ ψ v) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.ineqCon j x = 0) ∧
      (∑ i, μ i • fderiv ℝ (P.eqCon i) x) + (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) = ψ := by
  classical
  let A := {j : ιIneq // P.ineqCon j x = 0}
  obtain ⟨lamA, hlamA_nn, μ, hsum⟩ :=
    (TauCeti.forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq
      (fun j : A ↦ -(fderiv ℝ (P.ineqCon j.val) x).toLinearMap)
      (fun i : ιEq ↦ -(fderiv ℝ (P.eqCon i) x).toLinearMap) (-ψ.toLinearMap)).1 fun d hI hE ↦
      neg_nonpos.2 <| hψ d
        ⟨fun i ↦ neg_eq_zero.1 (hE i), fun j hj ↦ neg_nonpos.1 (hI ⟨j, hj⟩)⟩
  let lam : ιIneq → ℝ := fun j ↦ if h : P.ineqCon j x = 0 then lamA ⟨j, h⟩ else 0
  have hsum_lam : ∑ j : ιIneq, lam j • fderiv ℝ (P.ineqCon j) x =
      ∑ j : A, lamA j • fderiv ℝ (P.ineqCon j.val) x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ P.ineqCon j x = 0)]
    have hinact : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ ¬ P.ineqCon j x = 0),
        lam j • fderiv ℝ (P.ineqCon j) x = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [lam, (Finset.mem_filter.1 hj).2]
    rw [hinact, add_zero]
    refine Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_filter.1 hj).2⟩ : A))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
      (fun j _ ↦ ⟨j.val, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.property⟩, rfl⟩)
      (fun j hj ↦ by simp [lam, (Finset.mem_filter.1 hj).2])
  refine ⟨μ, lam, fun j ↦ by
      dsimp only [lam]; split_ifs with h
      · exact hlamA_nn _
      · exact le_rfl,
    fun j ↦ by dsimp only [lam]; split_ifs with h <;> simp [h], ?_⟩
  rw [hsum_lam]
  ext v
  have hv := congr_arg (fun L : Module.Dual ℝ E ↦ L v) hsum
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.neg_apply,
    ContinuousLinearMap.coe_coe, smul_eq_mul, mul_neg, Finset.sum_neg_distrib] at hv
  simp only [FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  linarith

/-- **Karush–Kuhn–Tucker first-order necessity under MFCQ (Banach spaces)**: at a local minimizer
`x` on `P.feasibleSet` with differentiable objective, strictly differentiable equality constraints,
differentiable inequality constraints, and `P.HasMFCQ x`, there exist KKT multipliers `(μ, lam)`. -/
theorem exists_isKKTPoint_of_isLocalMinOn_hasMFCQ [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) (hmfcq : P.HasMFCQ x) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P.IsKKTPoint x μ lam := by
  obtain ⟨μ, lam, hnn, hcomp, hsplit⟩ := P.exists_multipliers_of_forall_linearized_nonneg
    (fderiv ℝ P.obj x) fun _ hv ↦
      P.fderiv_obj_nonneg_of_isLocalMinOn_hasMFCQ hx hmin hObj hEq hIneq hmfcq hv
  exact ⟨μ, lam, hx, hnn, hcomp, by rw [sub_sub, hsplit, sub_self]⟩

/-- $C^1$ specialization of `exists_isKKTPoint_of_isLocalMinOn_hasMFCQ`. -/
theorem exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasMFCQ [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) x)
    (hmfcq : P.HasMFCQ x) : ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P.IsKKTPoint x μ lam :=
  P.exists_isKKTPoint_of_isLocalMinOn_hasMFCQ hx hmin hObj
    (fun i ↦ (hEq i).hasStrictFDerivAt_fderiv one_ne_zero)
    (fun j ↦ (hIneq j).differentiableAt one_ne_zero) hmfcq

/-- **Fréchet normal cone representation under MFCQ**: at a feasible point `x` where equality
constraints are strictly differentiable, inequality constraints are differentiable, and MFCQ holds,
`w ∈ VariationalAnalysis.frechetNormalCone P.feasibleSet x` iff
`w = -(∑ i, μ i • fderiv (eqCon i) x + ∑ j, lam j • fderiv (ineqCon j) x)` for complementary
nonnegative multipliers `(μ, lam)`. -/
theorem mem_frechetNormalCone_feasibleSet_iff_of_hasMFCQ [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) (hmfcq : P.HasMFCQ x)
    (w : StrongDual ℝ E) :
    w ∈ VariationalAnalysis.frechetNormalCone P.feasibleSet x ↔
      ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.ineqCon j x = 0) ∧
        w = -((∑ i, μ i • fderiv ℝ (P.eqCon i) x) +
          (∑ j, lam j • fderiv ℝ (P.ineqCon j) x)) := by
  classical
  constructor
  · intro hw
    obtain ⟨μ, lam, hnn, hcomp, hsplit⟩ := P.exists_multipliers_of_forall_linearized_nonneg (-w)
      fun v hv ↦ by
        have hv_tan : v ∈ tangentConeAt ℝ≥0 P.feasibleSet x := by
          rwa [P.tangentConeAt_feasibleSet_eq_linearizedFeasibleCone_of_hasMFCQ hx hEq hIneq hmfcq]
        simpa using VariationalAnalysis.apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt
          hw hv_tan
    exact ⟨μ, lam, hnn, hcomp, by rw [hsplit, neg_neg]⟩
  · rintro ⟨μ, lam, hlam_nn, hcomp, rfl⟩
    refine ⟨hx, fun ε hε ↦ ?_⟩
    let M : ℝ := (∑ i : ιEq, |μ i|) + (∑ j : ιIneq, lam j) + 1
    have hM_pos : 0 < M := by
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (μ i)
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hlam_nn j
      linarith
    have hεM : 0 < ε / M := div_pos hε hM_pos
    have hEq_o := Filter.eventually_all.2 fun i ↦ ((hEq i).hasFDerivAt.isLittleO).bound hεM
    have hIneq_o := Filter.eventually_all.2 fun j ↦ ((hIneq j).hasFDerivAt.isLittleO).bound hεM
    filter_upwards [nhdsWithin_le_nhds hEq_o, nhdsWithin_le_nhds hIneq_o,
      self_mem_nhdsWithin (s := P.feasibleSet)] with y hyEq hyIneq hyFeas
    have h1 : -∑ i : ιEq, μ i * fderiv ℝ (P.eqCon i) x (y - x) ≤
        (∑ i : ιEq, |μ i|) * ((ε / M) * ‖y - x‖) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := hyEq i
      rw [hyFeas.1 i, hx.1 i, sub_self, zero_sub, norm_neg, Real.norm_eq_abs] at hi
      calc -(μ i * fderiv ℝ (P.eqCon i) x (y - x))
          ≤ |μ i| * |fderiv ℝ (P.eqCon i) x (y - x)| := by
            simpa [abs_neg, abs_mul] using le_abs_self (-(μ i * fderiv ℝ (P.eqCon i) x (y - x)))
        _ ≤ |μ i| * ((ε / M) * ‖y - x‖) := mul_le_mul_of_nonneg_left hi (abs_nonneg _)
    have h2 : -∑ j : ιIneq, lam j * fderiv ℝ (P.ineqCon j) x (y - x) ≤
        (∑ j : ιIneq, lam j) * ((ε / M) * ‖y - x‖) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : j ∈ P.activeSet x
      · have hj' := hyIneq j
        rw [show P.ineqCon j x = 0 from hj, sub_zero, Real.norm_eq_abs] at hj'
        have hneg : -fderiv ℝ (P.ineqCon j) x (y - x) ≤ (ε / M) * ‖y - x‖ := by
          linarith [(le_abs_self _).trans hj', hyFeas.2 j]
        calc -(lam j * fderiv ℝ (P.ineqCon j) x (y - x))
            = lam j * (-fderiv ℝ (P.ineqCon j) x (y - x)) := by ring
          _ ≤ lam j * ((ε / M) * ‖y - x‖) := mul_le_mul_of_nonneg_left hneg (hlam_nn j)
      · rw [(mul_eq_zero.1 (hcomp j)).resolve_right hj]; simp
    have hval : (-((∑ i : ιEq, μ i • fderiv ℝ (P.eqCon i) x) +
        (∑ j : ιIneq, lam j • fderiv ℝ (P.ineqCon j) x))) (y - x) =
        (-∑ i : ιEq, μ i * fderiv ℝ (P.eqCon i) x (y - x)) +
        (-∑ j : ιIneq, lam j * fderiv ℝ (P.ineqCon j) x (y - x)) := by simp [add_comm]
    rw [hval]
    have hcoeff : ((∑ i : ιEq, |μ i|) + ∑ j : ιIneq, lam j) * ((ε / M) * ‖y - x‖) ≤
        ε * ‖y - x‖ := calc
      ((∑ i : ιEq, |μ i|) + ∑ j : ιIneq, lam j) * ((ε / M) * ‖y - x‖)
          ≤ M * ((ε / M) * ‖y - x‖) :=
            mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith)
              (mul_nonneg hεM.le (norm_nonneg _))
      _ = ε * ‖y - x‖ := by rw [← mul_assoc, mul_div_cancel₀ _ hM_pos.ne']
    linarith

/-- **Variational inequality KKT equivalence under MFCQ on convex feasible sets**: on a complete
real inner product space, when `P.feasibleSet` is convex, `x ∈ P.feasibleSet`, constraints satisfy
strict/Fréchet differentiability and `P.HasMFCQ x`, `x` solves `VI(P.feasibleSet, G)` iff there
exist complementary nonnegative multipliers `(μ, lam)` representing `G x`. -/
theorem isVariationalInequalitySol_iff_exists_kkt_of_hasMFCQ
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {G : E → E} {x : E}
    (hconv : Convex ℝ P.feasibleSet) (hx : P.IsFeasible x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) (hmfcq : P.HasMFCQ x) :
    GameTheory.IsVariationalInequalitySol P.feasibleSet G x ↔
      ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.ineqCon j x = 0) ∧
        G x = (∑ i, μ i • ∇ (P.eqCon i) x) + (∑ j, lam j • ∇ (P.ineqCon j) x) := by
  have hvi_iff_nc : GameTheory.IsVariationalInequalitySol P.feasibleSet G x ↔
      -(InnerProductSpace.toDual ℝ E (G x)) ∈
        VariationalAnalysis.frechetNormalCone P.feasibleSet x := by
    rw [GameTheory.isVariationalInequalitySol_iff,
      VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hconv hx]
    exact ⟨fun ⟨_, h⟩ y hy ↦ by
        simpa [InnerProductSpace.toDual_apply_apply] using neg_nonpos.2 (h y hy),
      fun h ↦ ⟨hx, fun y hy ↦ by
        simpa [InnerProductSpace.toDual_apply_apply] using neg_nonpos.1 (h y hy)⟩⟩
  rw [hvi_iff_nc, P.mem_frechetNormalCone_feasibleSet_iff_of_hasMFCQ hx hEq hIneq hmfcq]
  refine exists_congr fun μ ↦ exists_congr fun lam ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hmap : InnerProductSpace.toDual ℝ E
      ((∑ i, μ i • ∇ (P.eqCon i) x) + (∑ j, lam j • ∇ (P.ineqCon j) x)) =
      (∑ i, μ i • fderiv ℝ (P.eqCon i) x) + (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) := by
    simp [map_add, map_sum, map_smul]
  rw [neg_inj, ← hmap]; exact (InnerProductSpace.toDual ℝ E).injective.eq_iff

end AbadieAndKKT

end NonlinearProgram

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private abbrev e0 : R2 := WithLp.toLp 2 ![1, 0]

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl

private lemma fderiv_coord (i : Fin 2) (x : R2) : fderiv ℝ (fun y : R2 ↦ y i) x = proj2 i :=
  (proj2 i).hasFDerivAt.fderiv

/-- Positive witness separating MFCQ from LICQ on `EuclideanSpace ℝ (Fin 2)`: two active
inequalities `y 0 ≥ 0` and `2 * y 0 ≥ 0` at `0` have positively dependent derivatives (so LICQ
fails), while `d = (1, 0)` strictly satisfies both (so MFCQ holds). -/
theorem exists_hasMFCQ_not_hasLICQ_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      P.IsFeasible x ∧ P.HasMFCQ x ∧ ¬ P.HasLICQ x := by
  let P : NonlinearProgram R2 (Fin 0) (Fin 2) :=
    ⟨fun y ↦ y 0, fun i ↦ Fin.elim0 i, fun j y ↦ if j = 0 then y 0 else 2 * y 0⟩
  have hfeas : P.IsFeasible 0 := ⟨fun i ↦ Fin.elim0 i, fun j ↦ by fin_cases j <;> simp [P]⟩
  have hderiv0 : fderiv ℝ (P.ineqCon 0) 0 = proj2 0 := fderiv_coord 0 0
  have hderiv1 : fderiv ℝ (P.ineqCon 1) 0 = (2 : ℝ) • proj2 0 :=
    ((proj2 0).hasFDerivAt.const_mul (2 : ℝ)).fderiv
  have hmfcq : P.HasMFCQ 0 := by
    refine ⟨linearIndependent_empty_type, e0, fun i ↦ Fin.elim0 i, fun j _ ↦ ?_⟩
    fin_cases j
    · change 0 < fderiv ℝ (P.ineqCon 0) 0 e0; rw [hderiv0]; norm_num [proj2_apply, e0]
    · change 0 < fderiv ℝ (P.ineqCon 1) 0 e0; rw [hderiv1]; norm_num [proj2_apply, e0]
  have hnotlicq : ¬ P.HasLICQ 0 := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero 0]; intro hall
    have hsum : (∑ i : Fin 0, (Fin.elim0 i : ℝ) • fderiv ℝ (P.eqCon i) 0) +
        (∑ j : Fin 2, (if j = 0 then (2 : ℝ) else -1) • fderiv ℝ (P.ineqCon j) 0) = 0 := by
      ext v; simp [Fin.sum_univ_two, hderiv0, hderiv1]
    have ⟨_, hlam⟩ := hall Fin.elim0 (fun j ↦ if j = 0 then (2 : ℝ) else -1)
      (fun j hj ↦ by fin_cases j <;> simp [P] at hj) hsum
    have h0 := congr_fun hlam 0; norm_num at h0
  exact ⟨P, 0, hfeas, hmfcq, hnotlicq⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)` where MFCQ fails and the KKT multiplier set is
unbounded: `min y 0` subject to `y 0 ≥ 0` and `-y 0 ≥ 0` at `x = 0` admits KKT multipliers
`lam = (1 + t, t)` for every `t ≥ 0`. -/
theorem exists_not_hasMFCQ_unbounded_kkt_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      P.IsFeasible x ∧ ¬ P.HasMFCQ x ∧
      ∀ t : ℝ, 0 ≤ t → ∃ (μ : Fin 0 → ℝ) (lam : Fin 2 → ℝ),
        P.IsKKTPoint x μ lam ∧ t ≤ ‖lam‖ := by
  let P : NonlinearProgram R2 (Fin 0) (Fin 2) :=
    ⟨fun y ↦ y 0, fun i ↦ Fin.elim0 i, fun j y ↦ if j = 0 then y 0 else -y 0⟩
  have hfeas : P.IsFeasible 0 := ⟨fun i ↦ Fin.elim0 i, fun j ↦ by fin_cases j <;> simp [P]⟩
  have hderiv0 : fderiv ℝ (P.ineqCon 0) 0 = proj2 0 := fderiv_coord 0 0
  have hderiv1 : fderiv ℝ (P.ineqCon 1) 0 = -proj2 0 := (proj2 0).hasFDerivAt.neg.fderiv
  have hnotmfcq : ¬ P.HasMFCQ 0 := by
    rintro ⟨-, d, -, hd⟩
    have h0 : 0 < d 0 := by simpa [hderiv0, proj2_apply] using hd 0 (by simp [P])
    have h1 : 0 < -d 0 := by simpa [hderiv1, proj2_apply] using hd 1 (by simp [P])
    linarith
  refine ⟨P, 0, hfeas, hnotmfcq, fun t ht ↦
    ⟨Fin.elim0, fun j : Fin 2 ↦ if j = 0 then 1 + t else t, ?_, ?_⟩⟩
  · refine ⟨hfeas, fun j ↦ by fin_cases j <;> simp <;> linarith,
      fun j ↦ by fin_cases j <;> simp [P], ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, one_ne_zero, hderiv0, hderiv1]
    have hobj : fderiv ℝ P.obj 0 = proj2 0 := fderiv_coord 0 0
    rw [hobj]; ext v; simp; ring
  · let lam : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 + t else t
    calc t ≤ |t| := le_abs_self t
      _ = ‖lam 1‖ := by simp [lam, Real.norm_eq_abs]
      _ ≤ ‖lam‖ := norm_le_pi_norm lam 1

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)` where MFCQ fails and a global minimizer admits
no KKT multipliers: `min y 0` subject to `-(y 0)^2 ≥ 0` at `x = 0`. -/
theorem exists_not_hasMFCQ_no_kkt_localMin_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)),
      P.IsFeasible x ∧ IsMinOn P.obj P.feasibleSet x ∧ ¬ P.HasMFCQ x ∧
      ¬ ∃ (μ : Fin 0 → ℝ) (lam : Fin 1 → ℝ), P.IsKKTPoint x μ lam := by
  let P : NonlinearProgram R2 (Fin 0) (Fin 1) :=
    ⟨fun y ↦ y 0, fun i ↦ Fin.elim0 i, fun _ y ↦ -(y 0) ^ 2⟩
  have hfeas : P.IsFeasible 0 := ⟨fun i ↦ Fin.elim0 i, fun _ ↦ by simp [P]⟩
  have hmin : IsMinOn P.obj P.feasibleSet 0 := fun y hy ↦ by
    have hsq : 0 ≤ -(y 0) ^ 2 := hy.2 0
    have hy0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0)]
    change (0 : R2) 0 ≤ y 0; simp [hy0]
  have hderiv_g : fderiv ℝ (P.ineqCon 0) 0 = 0 := by
    have h1 : HasFDerivAt (fun y : R2 ↦ (y 0) ^ 2) (0 : StrongDual ℝ R2) 0 := by
      simpa using (HasFDerivAt.pow (proj2 0).hasFDerivAt 2 :
        HasFDerivAt (fun y : R2 ↦ (proj2 0 y) ^ 2) _ 0)
    have h2 : HasFDerivAt (fun y : R2 ↦ -(y 0) ^ 2) (0 : StrongDual ℝ R2) 0 := by
      simpa using h1.fun_neg
    exact h2.fderiv
  have hnotmfcq : ¬ P.HasMFCQ 0 := by
    rintro ⟨-, d, -, hd⟩
    have hpos := hd 0 (by simp [P]); rw [hderiv_g] at hpos; simp at hpos
  have hnokkt : ¬ ∃ (μ : Fin 0 → ℝ) (lam : Fin 1 → ℝ), P.IsKKTPoint 0 μ lam := by
    rintro ⟨μ, lam, hkkt⟩
    have hst := hkkt.stationarity
    have hobj : fderiv ℝ P.obj 0 = proj2 0 := fderiv_coord 0 0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Fin.sum_univ_one, hderiv_g,
      smul_zero, hobj] at hst
    have h0 := congr_arg (fun L : StrongDual ℝ R2 ↦ L e0) hst
    norm_num [proj2_apply, e0] at h0
  exact ⟨P, 0, hfeas, hmin, hnotmfcq, hnokkt⟩

end Witnesses

end Optimization
