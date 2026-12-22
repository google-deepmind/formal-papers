module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftmaxPolicy
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Softmax Policy Gradient, Quadratic Smoothness, and Optimal Hessian Coercivity

Analytical theory of tabular softmax policy gradients in finite-state, finite-action
entropy-regularized discounted Markov decision processes: $C^n$-smoothness of the regularized cost
objective and policy gradient via Neumann-series resolvent inversion, the exact Euclidean policy
gradient theorem (Sutton, McAllester, Singh, and Mansour, 1999; Mei, Xiao, Szepesvári, and
Schuurmans, 2020), global Lipschitz continuity and quadratic smoothness of the policy gradient,
local quadratic Taylor remainder bounds, and the exact self-adjoint Hessian operator at
`softmaxOptLogits` together with its shift kernel and strict positive-definiteness on the
row-centered subspace.

## References

* Wouter Jongeneel, Daniel Kuhn, Mengmeng Li, *A Large Deviations Perspective on Policy Gradient
  Algorithms*, arXiv:2311.07411 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### Smoothness and the Tabular Softmax Policy Gradient Theorem -/

section PolicyGradientAndSmoothness
variable {S A : Type*} [Fintype S] [Fintype A]

private def coordCLM (sa : S × A) : EuclideanSpace ℝ (S × A) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj sa).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : S × A ↦ ℝ)).toContinuousLinearMap

omit [Fintype S] [Fintype A] in
@[simp]
private lemma coordCLM_apply (sa : S × A) (θ : EuclideanSpace ℝ (S × A)) :
    coordCLM sa θ = θ sa := rfl

private lemma norm_coord_le (θ : EuclideanSpace ℝ (S × A)) (sa : S × A) : |θ sa| ≤ ‖θ‖ :=
  Real.norm_eq_abs (θ sa) ▸ PiLp.norm_apply_le θ sa

omit [Fintype S] [Fintype A] in
private lemma abs_sum_pmf_mul_le {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) : |∑ x : α, (p x).toReal * f x| ≤ M := by
  calc |∑ x : α, (p x).toReal * f x|
      ≤ ∑ x : α, (p x).toReal * M := (Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun x _ ↦ by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hM x) ENNReal.toReal_nonneg
    _ = M := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

omit [Fintype S] [Fintype A] in
private lemma abs_le_div_one_sub_of_step [Finite S] {f : S → ℝ} {γ C : ℝ} (hγ₁ : γ < 1)
    (hstep : ∀ M : ℝ, 0 ≤ M → (∀ s', |f s'| ≤ M) → ∀ s', |f s'| ≤ γ * M + C) (s : S) :
    |f s| ≤ C / (1 - γ) := by
  have _ : Nonempty S := ⟨s⟩
  let g : S → ℝ := fun s' ↦ |f s'|
  have hg_bdd : ∀ s', |f s'| ≤ ⨆ s₁, g s₁ := fun s' ↦ le_ciSup (Set.finite_range g).bddAbove s'
  have hle := ciSup_le (hstep _ ((abs_nonneg (f s)).trans (hg_bdd s)) hg_bdd)
  rw [le_div_iff₀ (sub_pos.mpr hγ₁)]
  linarith [mul_le_mul_of_nonneg_right (hg_bdd s) (sub_pos.mpr hγ₁).le]

private lemma contDiff_toReal_softmaxPolicy [Nonempty A] {n : WithTop ℕ∞} (s : S) (a : A) :
    ContDiff ℝ n (fun θ : EuclideanSpace ℝ (S × A) ↦ (softmaxPolicy θ s a).toReal) := by
  have heq : (fun θ : EuclideanSpace ℝ (S × A) ↦ (softmaxPolicy θ s a).toReal) =
      fun θ ↦ Real.exp (coordCLM (s, a) θ) / ∑ b : A, Real.exp (coordCLM (s, b) θ) :=
    funext fun θ ↦ toReal_softmaxPolicy_eq_exp_div_sum θ s a
  exact heq ▸ (Real.contDiff_exp.comp (coordCLM (s, a)).contDiff).div
    (ContDiff.sum fun b _ ↦ Real.contDiff_exp.comp (coordCLM (s, b)).contDiff) fun _ ↦
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

private lemma contDiff_mdpStateEntropy_softmax [Nonempty A] {n : WithTop ℕ∞} (s : S) :
    ContDiff ℝ n (fun θ : EuclideanSpace ℝ (S × A) ↦ mdpStateEntropy (softmaxPolicy θ) s) := by
  have heq : (fun θ : EuclideanSpace ℝ (S × A) ↦ mdpStateEntropy (softmaxPolicy θ) s) =
      fun θ ↦ ∑ a : A, -(softmaxPolicy θ s a).toReal *
        (coordCLM (s, a) θ - Real.log (∑ b : A, Real.exp (coordCLM (s, b) θ))) := by
    ext θ; rw [mdpStateEntropy_def]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hlog := log_toReal_softmaxPolicy θ s a
    rw [Finset.logSumExp_def] at hlog; simp only [Real.negMulLog_def, hlog, coordCLM_apply]
  refine heq ▸ ContDiff.sum fun a _ ↦ ((contDiff_toReal_softmaxPolicy s a).neg).mul <|
    (coordCLM (s, a)).contDiff.sub <|
      (ContDiff.sum fun b _ ↦ Real.contDiff_exp.comp (coordCLM (s, b)).contDiff).log fun _ ↦
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

private def singleTransCLM (P : S → A → PMF S) (γ : ℝ) (s : S) (a : A) :
    (S → ℝ) →L[ℝ] (S → ℝ) := by
  classical
  exact ContinuousLinearMap.pi fun s₁ ↦
    if s₁ = s then γ • ∑ s' : S, (P s a s').toReal • ContinuousLinearMap.proj s' else 0

private def softmaxTransCLM [Nonempty A] (P : S → A → PMF S) (γ : ℝ)
    (θ : EuclideanSpace ℝ (S × A)) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  ∑ s : S, ∑ a : A, (softmaxPolicy θ s a).toReal • singleTransCLM P γ s a

private lemma softmaxTransCLM_apply [Nonempty A] (P : S → A → PMF S) (γ : ℝ)
    (θ : EuclideanSpace ℝ (S × A)) (v : S → ℝ) (s : S) :
    softmaxTransCLM P γ θ v s =
      γ * ∑ a : A, (softmaxPolicy θ s a).toReal * ∑ s' : S, (P s a s').toReal * v s' := by
  classical
  have h1 : ∀ s₀ a, (singleTransCLM P γ s₀ a v) s =
      if s = s₀ then γ * ∑ s' : S, (P s₀ a s').toReal * v s' else 0 := fun s₀ a ↦ by
    simp only [singleTransCLM, ContinuousLinearMap.pi_apply]; split_ifs <;> simp [smul_eq_mul]
  simp only [softmaxTransCLM, sum_apply, smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    h1]
  rw [Finset.sum_eq_single s]
  · simp only [↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring_nf
  · exact fun s₀ _ hs₀ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hs₀.symm]
  · exact fun hs ↦ absurd (Finset.mem_univ s) hs

private lemma norm_softmaxTransCLM_le [Nonempty A] (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (θ : EuclideanSpace ℝ (S × A)) : ‖softmaxTransCLM P γ θ‖ ≤ γ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hγ₀ fun v ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg v))).mpr fun s ↦ ?_
  rw [Real.norm_eq_abs, softmaxTransCLM_apply, abs_mul, abs_of_nonneg hγ₀]
  exact mul_le_mul_of_nonneg_left (abs_sum_pmf_mul_le (softmaxPolicy θ s) _ fun a ↦
    abs_sum_pmf_mul_le (P s a) _ fun s' ↦ Real.norm_eq_abs (v s') ▸ norm_le_pi_norm v s') hγ₀

private lemma contDiff_mdpRegCostVec_softmax [Nonempty A] (P : S → A → PMF S) (c : S → A → ℝ)
    {γ : ℝ} (τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {n : WithTop ℕ∞} :
    ContDiff ℝ n
      (fun θ : EuclideanSpace ℝ (S × A) ↦ mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ)) := by
  let rMap : EuclideanSpace ℝ (S × A) → (S → ℝ) := fun θ s ↦
    ∑ a : A, (softmaxPolicy θ s a).toReal * c s a - τ * mdpStateEntropy (softmaxPolicy θ) s
  have hr : ContDiff ℝ n rMap := contDiff_pi.mpr fun s ↦
    (ContDiff.sum fun a _ ↦ (contDiff_toReal_softmaxPolicy s a).mul contDiff_const).sub
      (contDiff_const.mul (contDiff_mdpStateEntropy_softmax s))
  have hT : ContDiff ℝ n (softmaxTransCLM P γ) :=
    ContDiff.sum fun s _ ↦ ContDiff.sum fun a _ ↦
      (contDiff_toReal_softmaxPolicy s a).smul contDiff_const
  have hInv : ContDiff ℝ n
      (fun θ ↦ Ring.inverse ((1 : (S → ℝ) →L[ℝ] (S → ℝ)) - softmaxTransCLM P γ θ)) :=
    contDiff_iff_contDiffAt.mpr fun θ ↦ by
      have hu : IsUnit ((1 : (S → ℝ) →L[ℝ] (S → ℝ)) - softmaxTransCLM P γ θ) :=
        isUnit_one_sub_of_norm_lt_one ((norm_softmaxTransCLM_le P hγ₀ θ).trans_lt hγ₁)
      exact (contDiffAt_ringInverse ℝ hu.unit).comp θ (contDiff_const.sub hT).contDiffAt
  have heq :
      (fun θ ↦ Ring.inverse ((1 : (S → ℝ) →L[ℝ] (S → ℝ)) - softmaxTransCLM P γ θ) (rMap θ)) =
        fun θ ↦ mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ) := by
    funext θ
    have hu := isUnit_one_sub_of_norm_lt_one ((norm_softmaxTransCLM_le P hγ₀ θ).trans_lt hγ₁)
    set w := Ring.inverse ((1 : (S → ℝ) →L[ℝ] (S → ℝ)) - softmaxTransCLM P γ θ) (rMap θ)
    have hw_eq : ((1 : (S → ℝ) →L[ℝ] (S → ℝ)) - softmaxTransCLM P γ θ) w = rMap θ := by
      change (↑hu.unit * Ring.inverse ↑hu.unit : (S → ℝ) →L[ℝ] (S → ℝ)) (rMap θ) = rMap θ
      rw [Ring.inverse_unit, Units.mul_inv, one_apply_eq_self]
    rw [mdpRegCostVec_def]
    refine randPolicyValue_unique P
      (fun s' a ↦ c s' a - τ * mdpStateEntropy (softmaxPolicy θ) s') hγ₀ hγ₁
      (softmaxPolicy θ) (v := w) ?_
    ext s; have hs := congr_fun hw_eq s
    simp only [sub_apply, one_apply_eq_self, Pi.sub_apply, softmaxTransCLM_apply, rMap] at hs
    rw [randPolicyBellmanOp_apply]
    have h1 : ∀ a : A, (softmaxPolicy θ s a).toReal *
        bellmanActionVal P (fun s' b ↦ c s' b - τ * mdpStateEntropy (softmaxPolicy θ) s') γ
          w s a = (softmaxPolicy θ s a).toReal * c s a -
          (softmaxPolicy θ s a).toReal * (τ * mdpStateEntropy (softmaxPolicy θ) s) +
          γ * ((softmaxPolicy θ s a).toReal * ∑ s' : S, (P s a s').toReal * w s') := fun _ ↦ by
      simp only [bellmanActionVal_def]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      PMF.sum_toReal_eq_one, one_mul, ← Finset.mul_sum]
    linarith
  exact heq ▸ hInv.clm_apply hr

private def softmaxProbFDeriv [Nonempty A] (θ : EuclideanSpace ℝ (S × A)) (s : S) (a : A) :
    EuclideanSpace ℝ (S × A) →L[ℝ] ℝ :=
  (softmaxPolicy θ s a).toReal •
    (coordCLM (s, a) - ∑ b : A, (softmaxPolicy θ s b).toReal • coordCLM (s, b))

omit [Fintype S] in
private lemma hasFDerivAt_toReal_softmaxPolicy [Finite S] [Nonempty A]
    (θ : EuclideanSpace ℝ (S × A)) (s : S) (a : A) :
    HasFDerivAt (fun θ' : EuclideanSpace ℝ (S × A) ↦ (softmaxPolicy θ' s a).toReal)
      (softmaxProbFDeriv θ s a) θ := by
  let _ := Fintype.ofFinite S
  have heq : (fun θ' : EuclideanSpace ℝ (S × A) ↦ (softmaxPolicy θ' s a).toReal) =
      fun θ' ↦ Real.exp (coordCLM (s, a) θ') * (∑ b : A, Real.exp (coordCLM (s, b) θ'))⁻¹ := by
    ext θ'; rw [toReal_softmaxPolicy_eq_exp_div_sum, div_eq_mul_inv]; rfl
  rw [heq]
  set Z := ∑ b : A, Real.exp (coordCLM (s, b) θ)
  have hZ : 0 < Z := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hnum := (Real.hasDerivAt_exp (coordCLM (s, a) θ)).comp_hasFDerivAt θ
    (coordCLM (s, a)).hasFDerivAt
  have hden0 : HasFDerivAt (∑ b : A, fun θ' ↦ Real.exp (coordCLM (s, b) θ'))
      (∑ b : A, Real.exp (coordCLM (s, b) θ) • coordCLM (s, b)) θ :=
    HasFDerivAt.sum fun b _ ↦
      (Real.hasDerivAt_exp (coordCLM (s, b) θ)).comp_hasFDerivAt θ (coordCLM (s, b)).hasFDerivAt
  have hden_fn : (∑ b : A, fun θ' ↦ Real.exp (coordCLM (s, b) θ')) =
      fun θ' ↦ ∑ b : A, Real.exp (coordCLM (s, b) θ') := by ext θ'; simp
  rw [hden_fn] at hden0
  refine (hnum.mul ((hasDerivAt_inv hZ.ne').comp_hasFDerivAt θ hden0)).congr_fderiv ?_
  ext h
  simp only [softmaxProbFDeriv, add_apply, sub_apply, smul_apply, sum_apply, smul_eq_mul,
    toReal_softmaxPolicy_eq_exp_div_sum, coordCLM_apply]
  have hsum' : ∑ x : A, Real.exp (θ (s, x)) / Z * h (s, x) =
      (∑ x : A, Real.exp (θ (s, x)) * h (s, x)) / Z := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ div_mul_eq_mul_div _ _ _
  change Real.exp (θ (s, a)) * (-(Z ^ 2)⁻¹ * ∑ i : A, Real.exp (θ (s, i)) * h (s, i)) +
      Z⁻¹ * (Real.exp (θ (s, a)) * h (s, a)) =
    Real.exp (θ (s, a)) / Z * (h (s, a) - ∑ i : A, Real.exp (θ (s, i)) / Z * h (s, i))
  rw [hsum', inv_eq_one_div, inv_eq_one_div]; field_simp [hZ.ne']; ring

omit [Fintype S] in
private lemma hasFDerivAt_negMulLog_softmaxPolicy [Finite S] [Nonempty A]
    (θ : EuclideanSpace ℝ (S × A)) (s : S) (a : A) :
    HasFDerivAt (fun θ' : EuclideanSpace ℝ (S × A) ↦
        Real.negMulLog (softmaxPolicy θ' s a).toReal)
      (-(Real.log (softmaxPolicy θ s a).toReal + 1) • softmaxProbFDeriv θ s a) θ := by
  let _ := Fintype.ofFinite S
  refine ((Real.hasDerivAt_negMulLog (softmaxPolicy_pos θ s a).ne').comp_hasFDerivAt θ
    (hasFDerivAt_toReal_softmaxPolicy θ s a)).congr_fderiv ?_
  ext h; simp only [smul_apply, smul_eq_mul]; ring

private lemma differentiableAt_mdpRegCostVec_apply [Nonempty A] (P : S → A → PMF S)
    (c : S → A → ℝ) {γ : ℝ} (τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (θ : EuclideanSpace ℝ (S × A)) (s : S) :
    DifferentiableAt ℝ
      (fun θ' : EuclideanSpace ℝ (S × A) ↦ mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ') s) θ :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) s).contDiff.comp
    (contDiff_mdpRegCostVec_softmax P c τ hγ₀ hγ₁ (n := 1))).differentiable one_ne_zero) θ

private lemma fderiv_mdpRegCostVec_rel [Nonempty A] (P : S → A → PMF S) (c : S → A → ℝ)
    {γ : ℝ} (τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (θ h : EuclideanSpace ℝ (S × A)) (s : S) :
    let V := fun θ' ↦ mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ')
    fderiv ℝ (fun θ' ↦ V θ' s) θ h -
      γ * ∑ a : A, (softmaxPolicy θ s a).toReal *
        ∑ s' : S, (P s a s').toReal * fderiv ℝ (fun θ' ↦ V θ' s') θ h =
      ∑ a : A, (softmaxPolicy θ s a).toReal *
        mdpRegAdvantage P c τ hγ₀ hγ₁ (softmaxPolicy θ) s a * h (s, a) := by
  intro V
  have hVdiff := differentiableAt_mdpRegCostVec_apply P c τ hγ₀ hγ₁ θ
  let rhsFn : EuclideanSpace ℝ (S × A) → ℝ := fun θ' ↦
    ∑ a : A, (softmaxPolicy θ' s a).toReal *
        (c s a + γ * ∑ s' : S, (P s a s').toReal * V θ' s') -
      τ * ∑ a : A, Real.negMulLog (softmaxPolicy θ' s a).toReal
  have hterm : ∀ a : A, HasFDerivAt
      (fun θ' ↦ (softmaxPolicy θ' s a).toReal *
        (c s a + γ * ∑ s' : S, (P s a s').toReal * V θ' s'))
      ((c s a + γ * ∑ s' : S, (P s a s').toReal * V θ s') • softmaxProbFDeriv θ s a +
        (softmaxPolicy θ s a).toReal •
          (γ • ∑ s' : S, (P s a s').toReal • fderiv ℝ (fun θ' ↦ V θ' s') θ)) θ := fun a ↦ by
    have hs0 := HasFDerivAt.sum fun s' (_ : s' ∈ Finset.univ) ↦
      (hVdiff s').hasFDerivAt.const_smul (P s a s').toReal
    have hs_fn : (∑ s' : S, (P s a s').toReal • fun θ' ↦ V θ' s') =
        fun θ' ↦ ∑ s' : S, (P s a s').toReal * V θ' s' := by ext θ'; simp
    rw [hs_fn] at hs0
    refine ((hasFDerivAt_toReal_softmaxPolicy θ s a).mul
      (by simpa using (hs0.const_smul γ).const_add (c s a))).congr_fderiv ?_
    ext u; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hsum1 := HasFDerivAt.sum fun a (_ : a ∈ Finset.univ) ↦ hterm a
  have hsum1_fn : (∑ a : A, fun θ' ↦ (softmaxPolicy θ' s a).toReal *
      (c s a + γ * ∑ s' : S, (P s a s').toReal * V θ' s')) =
    fun θ' ↦ ∑ a : A, (softmaxPolicy θ' s a).toReal *
      (c s a + γ * ∑ s' : S, (P s a s').toReal * V θ' s') := by ext θ'; simp
  rw [hsum1_fn] at hsum1
  have hsum2 := (HasFDerivAt.sum fun a (_ : a ∈ Finset.univ) ↦
    hasFDerivAt_negMulLog_softmaxPolicy θ s a).const_smul τ
  have hsum2_fn : (τ • ∑ a : A, fun θ' ↦ Real.negMulLog (softmaxPolicy θ' s a).toReal) =
    fun θ' ↦ τ * ∑ a : A, Real.negMulLog (softmaxPolicy θ' s a).toReal := by ext θ'; simp
  rw [hsum2_fn] at hsum2
  have hfun_eq : (fun θ' ↦ V θ' s) = rhsFn := by
    ext θ'; dsimp [V, rhsFn]
    rw [mdpRegCostVec_eq_sum_actionCost_sub_entropy P c τ hγ₀ hγ₁ (softmaxPolicy θ') s,
      mdpStateEntropy_def]
    simp only [mdpRegActionCost_def, bellmanActionVal_def]
  have hLHS : HasFDerivAt rhsFn (fderiv ℝ (fun θ' ↦ V θ' s) θ) θ :=
    hfun_eq ▸ (hVdiff s).hasFDerivAt
  have heq := ContinuousLinearMap.ext_iff.mp (hLHS.unique (hsum1.sub hsum2)) h
  simp only [sub_apply, sum_apply, add_apply, smul_apply, smul_eq_mul] at heq
  set m := ∑ b : A, (softmaxPolicy θ s b).toReal * h (s, b)
  have hpt : ∀ a : A,
      ((c s a + γ * ∑ s' : S, (P s a s').toReal * V θ s') * softmaxProbFDeriv θ s a h +
        (softmaxPolicy θ s a).toReal *
          (γ * ∑ s' : S, (P s a s').toReal * fderiv ℝ (fun θ' ↦ V θ' s') θ h)) -
        τ * (-(Real.log (softmaxPolicy θ s a).toReal + 1) * softmaxProbFDeriv θ s a h) =
      γ * ((softmaxPolicy θ s a).toReal *
          ∑ s' : S, (P s a s').toReal * fderiv ℝ (fun θ' ↦ V θ' s') θ h) +
        (softmaxPolicy θ s a).toReal *
          mdpRegAdvantage P c τ hγ₀ hγ₁ (softmaxPolicy θ) s a * h (s, a) -
        ((softmaxPolicy θ s a).toReal *
          mdpRegAdvantage P c τ hγ₀ hγ₁ (softmaxPolicy θ) s a) * m +
        (V θ s + τ) * ((softmaxPolicy θ s a).toReal * h (s, a) -
          (softmaxPolicy θ s a).toReal * m) := fun a ↦ by
    have hadv_a := mdpRegAdvantage_def P c τ hγ₀ hγ₁ (softmaxPolicy θ) s a
    rw [mdpRegActionCost_def, bellmanActionVal_def] at hadv_a
    simp only [softmaxProbFDeriv, smul_apply, sub_apply, sum_apply, smul_eq_mul, coordCLM_apply]
    change _ = γ * ((softmaxPolicy θ s a).toReal *
          ∑ s' : S, (P s a s').toReal * fderiv ℝ (fun θ' ↦ V θ' s') θ h) +
        (softmaxPolicy θ s a).toReal *
          mdpRegAdvantage P c τ hγ₀ hγ₁ (softmaxPolicy θ) s a * h (s, a) -
        ((softmaxPolicy θ s a).toReal *
          mdpRegAdvantage P c τ hγ₀ hγ₁ (softmaxPolicy θ) s a) * m +
        (V θ s + τ) * ((softmaxPolicy θ s a).toReal * h (s, a) -
          (softmaxPolicy θ s a).toReal * m)
    dsimp only [V, m] at hadv_a ⊢; linear_combination -((softmaxPolicy θ s a).toReal *
      (h (s, a) - ∑ b : A, (softmaxPolicy θ s b).toReal * h (s, b))) * hadv_a
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at heq
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, sum_mul_mdpRegAdvantage_eq_zero P c τ hγ₀ hγ₁ (softmaxPolicy θ) s,
    zero_mul, sub_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul] at heq
  have hm_sub : ∑ a : A, (softmaxPolicy θ s a).toReal * h (s, a) - m = 0 := sub_self m
  rw [hm_sub, mul_zero, add_zero] at heq; linarith

section WithInitLaw
variable [Nonempty A] (P : S → A → PMF S) (c : S → A → ℝ) {γ : ℝ} (τ : ℝ)
variable (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S)

/-- Smoothness ($C^n$ for all $n \in \mathbb{N}_\infty^\omega$) of the tabular softmax
entropy-regularized MDP cost objective $\theta \mapsto V^{\pi_\theta}_\tau(\rho)$. -/
theorem contDiff_mdpRegCostValue_softmax {n : WithTop ℕ∞} :
    ContDiff ℝ n
      (fun θ : EuclideanSpace ℝ (S × A) ↦ mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ) := by
  have heq : (fun θ : EuclideanSpace ℝ (S × A) ↦
        mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ) =
      fun θ ↦ ∑ s : S, (ρ s).toReal * mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ) s :=
    funext fun θ ↦ mdpRegCostValue_eq_sum_mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ
  exact heq ▸ ContDiff.sum fun s _ ↦ contDiff_const.mul
    ((ContinuousLinearMap.proj s).contDiff.comp (contDiff_mdpRegCostVec_softmax P c τ hγ₀ hγ₁))

/-- Differentiability of the tabular softmax entropy-regularized MDP cost objective. -/
theorem differentiable_mdpRegCostValue_softmax :
    Differentiable ℝ
      (fun θ : EuclideanSpace ℝ (S × A) ↦ mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ) :=
  (contDiff_mdpRegCostValue_softmax P c τ hγ₀ hγ₁ ρ (n := 1)).differentiable one_ne_zero

/-- Policy gradient theorem for the tabular softmax entropy-regularized MDP cost objective
(Sutton, McAllester, Singh, and Mansour, 1999; Mei, Xiao, Szepesvári, and Schuurmans, 2020):
`softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ` is the exact Euclidean gradient of
$\theta \mapsto V^{\pi_\theta}_\tau(\rho)$ at $\theta$. -/
theorem hasGradientAt_mdpRegCostValue_softmax (θ : EuclideanSpace ℝ (S × A)) :
    HasGradientAt
      (fun θ' : EuclideanSpace ℝ (S × A) ↦ mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ') ρ)
      (softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ) θ := by
  let V := fun θ' ↦ mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ')
  have hVdiff := differentiableAt_mdpRegCostVec_apply P c τ hγ₀ hγ₁ θ
  have hf : HasFDerivAt
      (fun θ' : EuclideanSpace ℝ (S × A) ↦ mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ') ρ)
      (∑ s : S, (ρ s).toReal • fderiv ℝ (fun θ' ↦ V θ' s) θ) θ := by
    have heq : (fun θ' : EuclideanSpace ℝ (S × A) ↦
          mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ') ρ) =
        fun θ' ↦ ∑ s : S, (ρ s).toReal * V θ' s :=
      funext fun θ' ↦ mdpRegCostValue_eq_sum_mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ') ρ
    have hs0 := HasFDerivAt.sum fun s (_ : s ∈ Finset.univ) ↦
      (hVdiff s).hasFDerivAt.const_smul (ρ s).toReal
    have hs_fn : (∑ s : S, (ρ s).toReal • fun θ' ↦ V θ' s) =
        fun θ' ↦ ∑ s : S, (ρ s).toReal * V θ' s := by ext θ'; simp
    rwa [heq, ← hs_fn]
  rw [hasGradientAt_iff_hasFDerivAt]; refine hf.congr_fderiv ?_
  ext h; simp only [sum_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  set dOcc := stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal) (softmaxPolicy θ)
  have hflow : ∀ s' : S, (ρ s').toReal = dOcc s' - γ * ∑ s : S, ∑ a : A,
      dOcc s * (softmaxPolicy θ s a).toReal * (P s a s').toReal := fun s' ↦
    (stateOccupancy_flow_eq P hγ₀ hγ₁ (fun s₁ ↦ (ρ s₁).toReal) (softmaxPolicy θ) s').symm
  calc ∑ s' : S, (ρ s').toReal * fderiv ℝ (fun θ' ↦ V θ' s') θ h
      = ∑ s' : S, (dOcc s' - γ * ∑ s : S, ∑ a : A,
          dOcc s * (softmaxPolicy θ s a).toReal * (P s a s').toReal) *
          fderiv ℝ (fun θ' ↦ V θ' s') θ h := Finset.sum_congr rfl fun s' _ ↦ by rw [hflow s']
    _ = ∑ s : S, dOcc s * (fderiv ℝ (fun θ' ↦ V θ' s) θ h -
          γ * ∑ a : A, (softmaxPolicy θ s a).toReal *
            ∑ s' : S, (P s a s').toReal * fderiv ℝ (fun θ' ↦ V θ' s') θ h) := by
        simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]; congr 1
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ s : S, ∑ a : A, softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ (s, a) * h (s, a) :=
        Finset.sum_congr rfl fun s _ ↦ by
          rw [fderiv_mdpRegCostVec_rel P c τ hγ₀ hγ₁ θ h s, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [softmaxRegGrad_apply_eq_stateOccupancy]; ring
    _ = ⟪softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ, h⟫_ℝ := by
        rw [PiLp.inner_apply, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- Identification of the Euclidean `gradient` of the softmax regularized objective with
`softmaxRegGrad`. -/
theorem gradient_mdpRegCostValue_softmax (θ : EuclideanSpace ℝ (S × A)) :
    gradient (fun θ' : EuclideanSpace ℝ (S × A) ↦
      mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ') ρ) θ =
        softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ :=
  (hasGradientAt_mdpRegCostValue_softmax P c τ hγ₀ hγ₁ ρ θ).gradient

/-- Smoothness ($C^n$ for all $n \in \mathbb{N}_\infty^\omega$) of `softmaxRegGrad`. -/
theorem contDiff_softmaxRegGrad {n : WithTop ℕ∞} :
    ContDiff ℝ n (softmaxRegGrad P c τ hγ₀ hγ₁ ρ) := by
  let f : EuclideanSpace ℝ (S × A) → ℝ := fun θ ↦
    mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ
  have heq : softmaxRegGrad P c τ hγ₀ hγ₁ ρ = fun θ ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (S × A))).symm (fderiv ℝ f θ) := by
    ext θ sa; rw [← gradient_mdpRegCostValue_softmax P c τ hγ₀ hγ₁ ρ θ, gradient]
  exact heq ▸ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (S × A))).symm.contDiff.comp
    ((contDiff_mdpRegCostValue_softmax P c τ hγ₀ hγ₁ ρ (n := ⊤)).fderiv_right le_top)

/-- Differentiability of `softmaxRegGrad`. -/
theorem differentiable_softmaxRegGrad : Differentiable ℝ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ) :=
  (contDiff_softmaxRegGrad P c τ hγ₀ hγ₁ ρ (n := 1)).differentiable one_ne_zero

end WithInitLaw

/-! ### Global Lipschitz Policy Gradient, Quadratic Smoothness, and Local Taylor Remainder -/

private lemma abs_negMulLog_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.negMulLog x| ≤ 1 := by
  rw [abs_of_nonneg (Real.negMulLog_nonneg hx0 hx1)]
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · rw [Real.negMulLog_def]
    have hlog : -Real.log x ≤ 1 / x := by
      rw [← Real.log_inv, one_div]
      exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)).trans (by linarith)
    calc -x * Real.log x = x * (-Real.log x) := by ring
      _ ≤ x * (1 / x) := mul_le_mul_of_nonneg_left hlog hx0
      _ = 1 := mul_one_div_cancel hpos.ne'

private lemma abs_coord_sub_sum_softmax_le [Nonempty A] (θ h : EuclideanSpace ℝ (S × A))
    (s : S) (a : A) :
    |h (s, a) - ∑ b : A, (softmaxPolicy θ s b).toReal * h (s, b)| ≤ 2 * ‖h‖ :=
  (abs_sub _ _).trans <| (add_le_add (norm_coord_le h (s, a))
    (abs_sum_pmf_mul_le (softmaxPolicy θ s) _ fun b ↦ norm_coord_le h (s, b))).trans_eq
    (two_mul ‖h‖).symm

private lemma lipschitzWith_toReal_softmaxPolicy [Nonempty A] (s : S) (a : A) :
    LipschitzWith 2 (fun θ : EuclideanSpace ℝ (S × A) ↦ (softmaxPolicy θ s a).toReal) := by
  refine lipschitzWith_of_nnNorm_fderiv_le
    (fun θ ↦ (hasFDerivAt_toReal_softmaxPolicy θ s a).differentiableAt) fun θ ↦ ?_
  rw [(hasFDerivAt_toReal_softmaxPolicy θ s a).fderiv, ← NNReal.coe_le_coe, coe_nnNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h ↦ ?_
  simp only [softmaxProbFDeriv, smul_apply, sub_apply, sum_apply, smul_eq_mul, coordCLM_apply,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (mul_le_mul (softmaxPolicy_toReal_le_one θ s a)
    (abs_coord_sub_sum_softmax_le θ h s a) (abs_nonneg _) zero_le_one).trans_eq (by norm_num)

private lemma lipschitzWith_negMulLog_softmaxPolicy [Nonempty A] (s : S) (a : A) :
    LipschitzWith 4
      (fun θ : EuclideanSpace ℝ (S × A) ↦ Real.negMulLog (softmaxPolicy θ s a).toReal) := by
  refine lipschitzWith_of_nnNorm_fderiv_le
    (fun θ ↦ (hasFDerivAt_negMulLog_softmaxPolicy θ s a).differentiableAt) fun θ ↦ ?_
  rw [(hasFDerivAt_negMulLog_softmaxPolicy θ s a).fderiv, ← NNReal.coe_le_coe, coe_nnNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h ↦ ?_
  simp only [smul_apply, smul_eq_mul, softmaxProbFDeriv, sub_apply, sum_apply, coordCLM_apply,
    Real.norm_eq_abs]
  set p := (softmaxPolicy θ s a).toReal
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := softmaxPolicy_toReal_le_one θ s a
  have h1 : |-(Real.log p + 1) * p| ≤ 2 := by
    rw [show -(Real.log p + 1) * p = Real.negMulLog p - p by rw [Real.negMulLog_def]; ring]
    exact (abs_sub _ _).trans (by linarith [abs_negMulLog_le_one hp0 hp1, abs_of_nonneg hp0])
  rw [← mul_assoc, abs_mul]
  exact (mul_le_mul h1 (abs_coord_sub_sum_softmax_le θ h s a) (abs_nonneg _)
    zero_le_two).trans_eq (by push_cast; ring)

private lemma sum_stateOccupancy_pmf_eq (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ : PMF S) (π : S → PMF A) :
    ∑ s : S, stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal) π s = 1 / (1 - γ) := by
  have h := sum_mdpStateVisitation P hγ₀ hγ₁ ρ π
  simp_rw [mdpStateVisitation_def, ← Finset.mul_sum] at h
  rw [eq_div_iff (sub_pos.mpr hγ₁).ne']; linarith

private lemma sum_abs_stateOccupancy_sub_le (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : ∀ s : S, 0 ≤ μ s) (π₁ π₂ : S → PMF A) :
    ∑ s : S, |stateOccupancy P hγ₀ hγ₁ μ π₁ s - stateOccupancy P hγ₀ hγ₁ μ π₂ s| ≤
      (γ / (1 - γ)) * ∑ s : S, stateOccupancy P hγ₀ hγ₁ μ π₂ s *
        ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal| := by
  set d₁ := stateOccupancy P hγ₀ hγ₁ μ π₁; set d₂ := stateOccupancy P hγ₀ hγ₁ μ π₂
  have hd₂ : ∀ s : S, 0 ≤ d₂ s := stateOccupancy_nonneg P hγ₀ hγ₁ hμ π₂
  have htri : ∑ s' : S, |d₁ s' - d₂ s'| ≤
      ∑ s' : S, |occupancyAdjointOp P γ μ π₁ d₁ s' - occupancyAdjointOp P γ μ π₁ d₂ s'| +
        ∑ s' : S, |occupancyAdjointOp P γ μ π₁ d₂ s' - occupancyAdjointOp P γ μ π₂ d₂ s'| := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun s' _ ↦ ?_
    have hf₁ := congr_fun (occupancyAdjointOp_stateOccupancy P hγ₀ hγ₁ μ π₁) s'
    have hf₂ := congr_fun (occupancyAdjointOp_stateOccupancy P hγ₀ hγ₁ μ π₂) s'
    rw [show d₁ s' - d₂ s' =
      (occupancyAdjointOp P γ μ π₁ d₁ s' - occupancyAdjointOp P γ μ π₁ d₂ s') +
        (occupancyAdjointOp P γ μ π₁ d₂ s' - occupancyAdjointOp P γ μ π₂ d₂ s') by
      rw [hf₁, hf₂]; ring]
    exact abs_add_le _ _
  have hterm1 := sum_abs_occupancyAdjointOp_sub_le P hγ₀ μ π₁ d₁ d₂
  have hterm2 : ∑ s' : S,
      |occupancyAdjointOp P γ μ π₁ d₂ s' - occupancyAdjointOp P γ μ π₂ d₂ s'| ≤
      γ * ∑ s : S, d₂ s * ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal| := by
    calc ∑ s' : S, |occupancyAdjointOp P γ μ π₁ d₂ s' - occupancyAdjointOp P γ μ π₂ d₂ s'|
        ≤ ∑ s' : S, γ * ∑ s : S, ∑ a : A,
            d₂ s * |(π₁ s a).toReal - (π₂ s a).toReal| * (P s a s').toReal := by
          refine Finset.sum_le_sum fun s' _ ↦ ?_
          have heq : occupancyAdjointOp P γ μ π₁ d₂ s' - occupancyAdjointOp P γ μ π₂ d₂ s' =
              γ * ∑ s : S, ∑ a : A,
                d₂ s * ((π₁ s a).toReal - (π₂ s a).toReal) * (P s a s').toReal := by
            simp only [occupancyAdjointOp_apply, add_sub_add_left_eq_sub, ← mul_sub,
              ← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [heq, abs_mul, abs_of_nonneg hγ₀]; refine mul_le_mul_of_nonneg_left ?_ hγ₀
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (hd₂ s), abs_of_nonneg ENNReal.toReal_nonneg]
      _ = γ * ∑ s : S, d₂ s * ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal| := by
          rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp_rw [mul_assoc, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hγ₁), mul_comm]; linarith

private lemma lipschitzWith_stateOccupancy_softmax [Nonempty A] (P : S → A → PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) (s : S) :
    ∃ Ld : ℝ≥0, LipschitzWith Ld (fun θ : EuclideanSpace ℝ (S × A) ↦
      stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal) (softmaxPolicy θ) s) := by
  have hγpos : 0 < 1 - γ := sub_pos.mpr hγ₁
  let Bd : ℝ := 1 / (1 - γ)
  let μ : S → ℝ := fun s' ↦ (ρ s').toReal
  have hμ₀ : ∀ s', 0 ≤ μ s' := fun _ ↦ ENNReal.toReal_nonneg
  refine ⟨⟨(γ / (1 - γ)) * Bd * (2 * Fintype.card A), by positivity⟩,
    LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_⟩
  rw [Real.dist_eq]; change _ ≤ ((γ / (1 - γ)) * Bd * (2 * Fintype.card A)) * dist θ₁ θ₂
  have h1 := Finset.single_le_sum (fun s' _ ↦ abs_nonneg
    (stateOccupancy P hγ₀ hγ₁ μ (softmaxPolicy θ₁) s' -
      stateOccupancy P hγ₀ hγ₁ μ (softmaxPolicy θ₂) s')) (Finset.mem_univ s)
  have h2 := sum_abs_stateOccupancy_sub_le P hγ₀ hγ₁ hμ₀ (softmaxPolicy θ₁) (softmaxPolicy θ₂)
  have h3 : ∑ s' : S, stateOccupancy P hγ₀ hγ₁ μ (softmaxPolicy θ₂) s' *
        ∑ a : A, |(softmaxPolicy θ₁ s' a).toReal - (softmaxPolicy θ₂ s' a).toReal| ≤
      Bd * (2 * Fintype.card A * dist θ₁ θ₂) := by
    calc ∑ s' : S, stateOccupancy P hγ₀ hγ₁ μ (softmaxPolicy θ₂) s' *
            ∑ a : A, |(softmaxPolicy θ₁ s' a).toReal - (softmaxPolicy θ₂ s' a).toReal|
        ≤ ∑ s' : S, stateOccupancy P hγ₀ hγ₁ μ (softmaxPolicy θ₂) s' *
            (2 * Fintype.card A * dist θ₁ θ₂) := Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun a _ ↦ by
            simpa [Real.dist_eq] using
              (lipschitzWith_toReal_softmaxPolicy s' a).dist_le_mul θ₁ θ₂).trans_eq
            (by simp; ring)) (stateOccupancy_nonneg P hγ₀ hγ₁ hμ₀ (softmaxPolicy θ₂) s')
      _ = Bd * (2 * Fintype.card A * dist θ₁ θ₂) := by
          rw [← Finset.sum_mul, sum_stateOccupancy_pmf_eq]
  exact h1.trans <| (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))).trans_eq (by ring)

private lemma lipschitzWith_mul_of_bdd {E : Type*} [PseudoMetricSpace E]
    {f g : E → ℝ} {Lf Lg : ℝ≥0} {Bf Bg : ℝ} (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g)
    (hBf : ∀ x, |f x| ≤ Bf) (hBg : ∀ x, |g x| ≤ Bg) (hBf₀ : 0 ≤ Bf) (_hBg₀ : 0 ≤ Bg) :
    ∃ L : ℝ≥0, LipschitzWith L (fun x ↦ f x * g x) := by
  refine ⟨⟨Bf * Lg + Bg * Lf, by positivity⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq]; change |f x * g x - f y * g y| ≤ (Bf * Lg + Bg * Lf) * dist x y
  rw [show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  exact (add_le_add
    (mul_le_mul (hBf x) (by simpa [Real.dist_eq] using hg.dist_le_mul x y) (abs_nonneg _) hBf₀)
    (mul_le_mul (by simpa [Real.dist_eq] using hf.dist_le_mul x y) (hBg y) (abs_nonneg _)
      (mul_nonneg Lf.coe_nonneg dist_nonneg))).trans_eq (by ring)

omit [Fintype S] [Fintype A] in
private lemma quad_upper_of_deriv_lip {g g' : ℝ → ℝ} {d K : ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, g' t - d ≤ K * t) :
    g 1 - g 0 - d ≤ K / 2 := by
  let ψ : ℝ → ℝ := fun t ↦ g t - g 0 - t * d - (K / 2) * t ^ 2
  have hψ : ∀ t, HasDerivAt ψ (g' t - d - (K / 2) * (2 * t ^ (2 - 1))) t := fun t ↦
    (((hg t).sub_const (g 0)).sub (by simpa using (hasDerivAt_id t).mul_const d)).sub
      ((hasDerivAt_pow 2 t).const_mul (K / 2))
  have hle := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    (fun t _ ↦ (hψ t).continuousAt.continuousWithinAt) (fun t _ ↦ (hψ t).hasDerivWithinAt)
    (fun t ht ↦ by have hbt := hb t (interior_subset ht); norm_num at *; linarith)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  dsimp only [ψ] at hle; linarith

section SmoothnessTheorems
variable [Nonempty A] (P : S → A → PMF S) (c : S → A → ℝ) {γ : ℝ} (τ : ℝ)
variable (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S)

/-- Global Lipschitz continuity of the softmax regularized policy gradient
$\theta \mapsto \nabla_\theta V^{\pi_\theta}_\tau(\rho)$ (Mei et al., 2020, Lemmas 7 and 14). -/
theorem exists_lipschitzWith_grad_mdpRegCostValue_softmax :
    ∃ L : ℝ≥0, LipschitzWith L (softmaxRegGrad P c τ hγ₀ hγ₁ ρ) := by
  have hγpos : 0 < 1 - γ := sub_pos.mpr hγ₁
  let V : EuclideanSpace ℝ (S × A) → S → ℝ := fun θ ↦
    mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ)
  let cMax : ℝ := ∑ s : S, ∑ a : A, |c s a|
  have hc_le : ∀ s a, |c s a| ≤ cMax := fun s a ↦
    (Finset.single_le_sum (fun b _ ↦ abs_nonneg (c s b)) (Finset.mem_univ a)).trans
      (Finset.single_le_sum
        (fun s' _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg (c s' b)) (Finset.mem_univ s))
  let BV : ℝ := (cMax + |τ| * Fintype.card A) / (1 - γ)
  have hBV₀ : 0 ≤ BV := by positivity
  have hV_bdd : ∀ θ s, |V θ s| ≤ BV := fun θ s ↦
    abs_le_div_one_sub_of_step hγ₁ (fun M _ hM s₁ ↦ by
      have hfix : V θ s₁ = randPolicyBellmanOp P
          (fun s₂ a₂ ↦ c s₂ a₂ - τ * mdpStateEntropy (softmaxPolicy θ) s₂) γ
          (softmaxPolicy θ) (V θ) s₁ := by
        dsimp only [V]; rw [mdpRegCostVec_def]
        exact congr_fun (randPolicyBellmanOp_randPolicyValue P
          (fun s₂ a₂ ↦ c s₂ a₂ - τ * mdpStateEntropy (softmaxPolicy θ) s₂) hγ₀ hγ₁
          (softmaxPolicy θ)).symm s₁
      rw [hfix, randPolicyBellmanOp_apply]
      refine abs_sum_pmf_mul_le (softmaxPolicy θ s₁) _ fun a ↦ ?_
      rw [bellmanActionVal_def]
      have hEnt : |mdpStateEntropy (softmaxPolicy θ) s₁| ≤ Fintype.card A := by
        rw [mdpStateEntropy_def]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact (Finset.sum_le_sum fun b _ ↦ abs_negMulLog_le_one ENNReal.toReal_nonneg
          (softmaxPolicy_toReal_le_one θ s₁ b)).trans_eq (by simp)
      have h1 := abs_add_le (c s₁ a - τ * mdpStateEntropy (softmaxPolicy θ) s₁)
        (γ * ∑ s₂ : S, (P s₁ a s₂).toReal * V θ s₂)
      have h2 := abs_sub (c s₁ a) (τ * mdpStateEntropy (softmaxPolicy θ) s₁)
      rw [abs_mul τ] at h2; rw [abs_mul γ, abs_of_nonneg hγ₀] at h1
      linarith [hc_le s₁ a, mul_le_mul_of_nonneg_left hEnt (abs_nonneg τ),
        mul_le_mul_of_nonneg_left (abs_sum_pmf_mul_le (P s₁ a) _ hM) hγ₀]) s
  let BA : ℝ := cMax + γ * BV + BV + |τ|
  have hBA₀ : 0 ≤ BA := by positivity
  have hQ_bdd : ∀ θ s a,
      |mdpRegActionCost P c τ hγ₀ hγ₁ (softmaxPolicy θ) s a| ≤ cMax + γ * BV := fun θ s a ↦ by
    rw [mdpRegActionCost_def, bellmanActionVal_def]
    refine (abs_add_le _ _).trans (add_le_add (hc_le s a) ?_)
    rw [abs_mul, abs_of_nonneg hγ₀]
    exact mul_le_mul_of_nonneg_left (abs_sum_pmf_mul_le (P s a) _ (hV_bdd θ)) hγ₀
  have hpA_eq : ∀ θ s a,
      (softmaxPolicy θ s a).toReal * mdpRegAdvantage P c τ hγ₀ hγ₁ (softmaxPolicy θ) s a =
        (softmaxPolicy θ s a).toReal *
          (mdpRegActionCost P c τ hγ₀ hγ₁ (softmaxPolicy θ) s a - V θ s) -
          τ * Real.negMulLog (softmaxPolicy θ s a).toReal := fun θ s a ↦ by
    rw [mdpRegAdvantage_def, Real.negMulLog_def]; dsimp only [V]; ring
  have hpA_bdd_rhs : ∀ θ s a,
      |(softmaxPolicy θ s a).toReal *
          (mdpRegActionCost P c τ hγ₀ hγ₁ (softmaxPolicy θ) s a - V θ s) -
        τ * Real.negMulLog (softmaxPolicy θ s a).toReal| ≤ BA := fun θ s a ↦ by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul]
    have h1 := mul_le_mul (softmaxPolicy_toReal_le_one θ s a)
      ((abs_sub _ _).trans (add_le_add (hQ_bdd θ s a) (hV_bdd θ s))) (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul_of_nonneg_left
      (abs_negMulLog_le_one ENNReal.toReal_nonneg (softmaxPolicy_toReal_le_one θ s a))
      (abs_nonneg τ)
    dsimp only [BA]; linarith
  let LV : ℝ≥0 := ⟨(Fintype.card A * BA) / (1 - γ), by positivity⟩
  have hV_lip : ∀ s : S, LipschitzWith LV (fun θ ↦ V θ s) := fun s ↦ by
    refine lipschitzWith_of_nnNorm_fderiv_le
      (fun θ ↦ differentiableAt_mdpRegCostVec_apply P c τ hγ₀ hγ₁ θ s) fun θ ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ LV.coe_nonneg fun h ↦ ?_
    rw [Real.norm_eq_abs]
    refine (abs_le_div_one_sub_of_step (f := fun s' ↦ fderiv ℝ (fun θ' ↦ V θ' s') θ h)
      (C := Fintype.card A * BA * ‖h‖) hγ₁ (fun M _ hM s' ↦ ?_) s).trans_eq
      (div_mul_eq_mul_div _ _ _).symm
    have hrel := fderiv_mdpRegCostVec_rel P c τ hγ₀ hγ₁ θ h s'
    have hAdv : |∑ a : A, (softmaxPolicy θ s' a).toReal *
        mdpRegAdvantage P c τ hγ₀ hγ₁ (softmaxPolicy θ) s' a * h (s', a)| ≤
          Fintype.card A * BA * ‖h‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun _ : A ↦ BA * ‖h‖) fun a _ ↦ by
          rw [abs_mul, hpA_eq θ s' a]
          exact mul_le_mul (hpA_bdd_rhs θ s' a) (norm_coord_le h (s', a))
            (abs_nonneg _) hBA₀).trans_eq (by simp [mul_assoc])
    have hRec : |γ * ∑ a : A, (softmaxPolicy θ s' a).toReal *
        ∑ s₁ : S, (P s' a s₁).toReal * fderiv ℝ (fun θ' ↦ V θ' s₁) θ h| ≤ γ * M := by
      rw [abs_mul, abs_of_nonneg hγ₀]
      exact mul_le_mul_of_nonneg_left
        (abs_sum_pmf_mul_le (softmaxPolicy θ s') _ fun a ↦ abs_sum_pmf_mul_le (P s' a) _ hM) hγ₀
    rw [show fderiv ℝ (fun θ' ↦ V θ' s') θ h =
      (fderiv ℝ (fun θ' ↦ V θ' s') θ h - γ * ∑ a : A, (softmaxPolicy θ s' a).toReal *
        ∑ s₁ : S, (P s' a s₁).toReal * fderiv ℝ (fun θ' ↦ V θ' s₁) θ h) +
      γ * ∑ a : A, (softmaxPolicy θ s' a).toReal *
        ∑ s₁ : S, (P s' a s₁).toReal * fderiv ℝ (fun θ' ↦ V θ' s₁) θ h by ring, hrel]
    exact (abs_add_le _ _).trans (by linarith)
  let Bd : ℝ := 1 / (1 - γ)
  have hBd₀ : 0 ≤ Bd := by positivity
  let μ : S → ℝ := fun s ↦ (ρ s).toReal
  have hd_bdd : ∀ θ s, |stateOccupancy P hγ₀ hγ₁ μ (softmaxPolicy θ) s| ≤ Bd := fun θ s ↦ by
    have hμ₀ : ∀ s', 0 ≤ μ s' := fun _ ↦ ENNReal.toReal_nonneg
    rw [abs_of_nonneg (stateOccupancy_nonneg P hγ₀ hγ₁ hμ₀ (softmaxPolicy θ) s)]
    have hle := Finset.single_le_sum
      (fun s' _ ↦ stateOccupancy_nonneg P hγ₀ hγ₁ hμ₀ (softmaxPolicy θ) s') (Finset.mem_univ s)
    rwa [sum_stateOccupancy_pmf_eq] at hle
  have hcomp_lip : ∀ sa : S × A,
      ∃ Lsa : ℝ≥0, LipschitzWith Lsa (fun θ ↦ softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ sa) := by
    rintro ⟨s, a⟩
    obtain ⟨Ld, hd_lip⟩ := lipschitzWith_stateOccupancy_softmax P hγ₀ hγ₁ ρ s
    have hQ_lip : LipschitzWith ⟨γ * LV, by positivity⟩
        (fun θ ↦ mdpRegActionCost P c τ hγ₀ hγ₁ (softmaxPolicy θ) s a) := by
      refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
      simp only [Real.dist_eq, mdpRegActionCost_def, bellmanActionVal_def]
      change _ ≤ (γ * LV) * dist θ₁ θ₂
      have heq : c s a + γ * ∑ s' : S, (P s a s').toReal * V θ₁ s' -
          (c s a + γ * ∑ s' : S, (P s a s').toReal * V θ₂ s') =
          γ * ∑ s' : S, (P s a s').toReal * (V θ₁ s' - V θ₂ s') := by
        rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
      rw [heq, abs_mul, abs_of_nonneg hγ₀, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_sum_pmf_mul_le (P s a) _ fun s' ↦ by
        simpa [Real.dist_eq] using (hV_lip s').dist_le_mul θ₁ θ₂) hγ₀
    obtain ⟨L1, hL1⟩ := lipschitzWith_mul_of_bdd
      (lipschitzWith_toReal_softmaxPolicy s a) (hQ_lip.sub (hV_lip s))
      (fun θ ↦ (abs_of_nonneg ENNReal.toReal_nonneg).trans_le (softmaxPolicy_toReal_le_one θ s a))
      (fun θ ↦ (abs_sub _ _).trans (add_le_add (hQ_bdd θ s a) (hV_bdd θ s)))
      zero_le_one (by positivity)
    have hL2 : LipschitzWith ⟨|τ| * 4, by positivity⟩
        (fun θ ↦ τ * Real.negMulLog (softmaxPolicy θ s a).toReal) := by
      refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
      rw [Real.dist_eq, ← mul_sub, abs_mul]; change _ ≤ (|τ| * 4) * dist θ₁ θ₂; rw [mul_assoc]
      have hlip := (lipschitzWith_negMulLog_softmaxPolicy s a).dist_le_mul θ₁ θ₂
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hlip) (abs_nonneg τ)
    obtain ⟨Ltot, hLtot⟩ := lipschitzWith_mul_of_bdd hd_lip (hL1.sub hL2)
      (fun θ ↦ hd_bdd θ s) (fun θ ↦ hpA_bdd_rhs θ s a) hBd₀ hBA₀
    have heq : (fun θ ↦ softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ (s, a)) =
        fun θ ↦ stateOccupancy P hγ₀ hγ₁ μ (softmaxPolicy θ) s *
          ((softmaxPolicy θ s a).toReal *
            (mdpRegActionCost P c τ hγ₀ hγ₁ (softmaxPolicy θ) s a - V θ s) -
          τ * Real.negMulLog (softmaxPolicy θ s a).toReal) := by
      ext θ; rw [softmaxRegGrad_apply_eq_stateOccupancy, mul_assoc, hpA_eq θ s a]
    exact ⟨Ltot, heq ▸ hLtot⟩
  choose Lsa hLsa using hcomp_lip
  set Ltot : ℝ := Real.sqrt (∑ sa : S × A, (Lsa sa : ℝ) ^ 2)
  refine ⟨⟨Ltot, Real.sqrt_nonneg _⟩, LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_⟩
  rw [dist_eq_norm]; change ‖softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ₁ -
    softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ₂‖ ≤ Ltot * dist θ₁ θ₂
  have hsq : ‖softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ₁ - softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ₂‖ ^ 2 ≤
      (Ltot * dist θ₁ θ₂) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
    refine Finset.sum_le_sum fun sa _ ↦ ?_
    have hc : ‖(softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ₁ - softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ₂) sa‖ ≤
        (Lsa sa : ℝ) * dist θ₁ θ₂ := by
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      simpa [Real.dist_eq] using (hLsa sa).dist_le_mul θ₁ θ₂
    exact (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans_eq (mul_pow _ _ 2)
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
    (by linarith [hsq])

/-- Quadratic Taylor bound for `mdpRegCostValue` from any Lipschitz bound $L$ on
`softmaxRegGrad`. -/
theorem abs_mdpRegCostValue_sub_inner_le_of_lipschitzWith
    {L : ℝ≥0} (hL : LipschitzWith L (softmaxRegGrad P c τ hγ₀ hγ₁ ρ))
    (θ₁ θ₂ : EuclideanSpace ℝ (S × A)) :
    |mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ₂) ρ -
        mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ₁) ρ -
        ⟪softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ₁, θ₂ - θ₁⟫_ℝ| ≤
      ((L : ℝ) / 2) * ‖θ₂ - θ₁‖ ^ 2 := by
  let f : EuclideanSpace ℝ (S × A) → ℝ := fun θ ↦
    mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ
  let gradf := softmaxRegGrad P c τ hγ₀ hγ₁ ρ
  let g : ℝ → ℝ := fun t ↦ f (θ₁ + t • (θ₂ - θ₁))
  let g' : ℝ → ℝ := fun t ↦ ⟪gradf (θ₁ + t • (θ₂ - θ₁)), θ₂ - θ₁⟫_ℝ
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ θ₁ + s • (θ₂ - θ₁)) (θ₂ - θ₁) t := by
      simpa using ((hasDerivAt_id t).smul_const (θ₂ - θ₁)).const_add θ₁
    have hcomp := (hasGradientAt_mdpRegCostValue_softmax P c τ hγ₀ hγ₁ ρ
      (θ₁ + t • (θ₂ - θ₁))).hasFDerivAt.comp_hasDerivAt t hline
    rwa [InnerProductSpace.toDual_apply_apply] at hcomp
  have hg_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |g' t - ⟪gradf θ₁, θ₂ - θ₁⟫_ℝ| ≤ ((L : ℝ) * ‖θ₂ - θ₁‖ ^ 2) * t := by
    rintro t ⟨ht₀, _⟩; dsimp only [g']; rw [← inner_sub_left]
    calc |⟪gradf (θ₁ + t • (θ₂ - θ₁)) - gradf θ₁, θ₂ - θ₁⟫_ℝ|
        ≤ ‖gradf (θ₁ + t • (θ₂ - θ₁)) - gradf θ₁‖ * ‖θ₂ - θ₁‖ := abs_real_inner_le_norm _ _
      _ ≤ ((L : ℝ) * ‖(θ₁ + t • (θ₂ - θ₁)) - θ₁‖) * ‖θ₂ - θ₁‖ :=
          mul_le_mul_of_nonneg_right
            (by simpa [dist_eq_norm] using hL.dist_le_mul (θ₁ + t • (θ₂ - θ₁)) θ₁) (norm_nonneg _)
      _ = ((L : ℝ) * ‖θ₂ - θ₁‖ ^ 2) * t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₀]; ring
  have hp := quad_upper_of_deriv_lip hg_deriv fun t ht ↦ (abs_le.mp (hg_bound t ht)).2
  have hm := quad_upper_of_deriv_lip (K := (L : ℝ) * ‖θ₂ - θ₁‖ ^ 2)
    (fun t ↦ (hg_deriv t).neg) (d := -⟪gradf θ₁, θ₂ - θ₁⟫_ℝ) fun t ht ↦ by
      linarith [(abs_le.mp (hg_bound t ht)).1]
  have hg0 : g 0 = f θ₁ := by simp [g]
  have hg1 : g 1 = f θ₂ := by simp [g]
  simp only [Pi.neg_apply, hg0, hg1] at hp hm
  rw [abs_le]; constructor <;> linarith

/-- Global Lipschitz gradient and quadratic smoothness ($L_1$-smoothness with $L_1 > 0$) of the
softmax regularized objective $\theta \mapsto V^{\pi_\theta}_\tau(\rho)$
(Mei et al., 2020, Lemmas 7 and 14). -/
theorem exists_quadSmooth_mdpRegCostValue_softmax :
    ∃ (L₁ : ℝ) (hL₁ : 0 < L₁),
      LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ) ∧
      ∀ θ₁ θ₂ : EuclideanSpace ℝ (S × A),
        |mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ₂) ρ -
            mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ₁) ρ -
            ⟪softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ₁, θ₂ - θ₁⟫_ℝ| ≤
          (L₁ / 2) * ‖θ₂ - θ₁‖ ^ 2 := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_grad_mdpRegCostValue_softmax P c τ hγ₀ hγ₁ ρ
  have hL₁ : 0 < (L : ℝ) + 1 := by positivity
  have hLip : LipschitzWith ⟨(L : ℝ) + 1, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ) :=
    hL.weaken (by exact_mod_cast le_add_of_nonneg_right zero_le_one)
  exact ⟨(L : ℝ) + 1, hL₁, hLip,
    abs_mdpRegCostValue_sub_inner_le_of_lipschitzWith P c τ hγ₀ hγ₁ ρ hLip⟩

/-- Quadratic-smoothness gradient norm upper bound: if $V^{\pi_\theta}_\tau(\rho)$ is
$\beta$-smooth and $\theta^\star$ is a global minimizer, then
$\|\nabla_\theta V^{\pi_\theta}_\tau(\rho)\|_2^2 \le 2\beta\bigl(V^{\pi_\theta}_\tau(\rho) -
V^{\pi_{\theta^\star}}_\tau(\rho)\bigr)$. -/
theorem norm_softmaxRegGrad_sq_le_two_mul_mul_sub {β : ℝ} (hβ₀ : 0 ≤ β)
    (hsmooth : ∀ θ₁ θ₂ : EuclideanSpace ℝ (S × A),
      |mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ₂) ρ -
          mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ₁) ρ -
          ⟪softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ₁, θ₂ - θ₁⟫_ℝ| ≤
        (β / 2) * ‖θ₂ - θ₁‖ ^ 2)
    {θStar : EuclideanSpace ℝ (S × A)}
    (hmin : IsMinOn
      (fun θ ↦ mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ) Set.univ θStar)
    (θ : EuclideanSpace ℝ (S × A)) :
    ‖softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ‖ ^ 2 ≤
      2 * β * (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ -
        mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ) := by
  let f := fun θ' ↦ mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ') ρ
  let g := softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ
  have hg : softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ = g := rfl
  rw [hg]
  rcases eq_or_lt_of_le hβ₀ with rfl | hβpos
  · by_cases hg0 : g = 0
    · simp [hg0]
    · have hgsq : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg0)
      let α : ℝ := (f θ - f θStar + 1) / ‖g‖ ^ 2
      have hstep := (abs_le.mp (hsmooth θ (θ - α • g))).2
      have hdiff : θ - α • g - θ = -(α • g) := by abel
      rw [hg, hdiff, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hgsq.ne', zero_div, zero_mul] at hstep
      have hopt : f θStar ≤ f (θ - α • g) := hmin (Set.mem_univ _)
      dsimp only [f] at hopt; linarith
  · set θ' := θ - β⁻¹ • g
    have hstep := mul_le_mul_of_nonneg_left ((abs_le.mp (hsmooth θ θ')).2)
      (by positivity : 0 ≤ 2 * β)
    have hdiff : θ' - θ = -(β⁻¹ • g) := by dsimp [θ']; abel
    rw [hg, hdiff, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβpos)] at hstep
    have hc1 : 2 * β * ((β / 2) * (β⁻¹ * ‖g‖) ^ 2) = ‖g‖ ^ 2 := by field_simp [hβpos.ne']
    have hc2 : 2 * β * (f θ' - f θ - -(β⁻¹ * ‖g‖ ^ 2)) =
        2 * β * (f θ' - f θ) + 2 * ‖g‖ ^ 2 := by
      rw [sub_neg_eq_add, mul_add, mul_assoc 2 β (β⁻¹ * ‖g‖ ^ 2), mul_inv_cancel_left₀ hβpos.ne']
    have hopt := mul_le_mul_of_nonneg_left
      (show f θStar ≤ f θ' from hmin (Set.mem_univ _)) (by positivity : 0 ≤ 2 * β)
    dsimp only [f] at hc2 hopt; rw [hc1, hc2] at hstep; linarith

/-- Local quadratic first-order Taylor remainder bound for `softmaxRegGrad` on closed balls
around any $\theta_0 \in \mathbb{R}^{S \times A}$. -/
theorem exists_taylor_residual_softmaxRegGrad_le_sq (θ₀ : EuclideanSpace ℝ (S × A))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : EuclideanSpace ℝ (S × A), ‖θ - θ₀‖ ≤ R →
      ‖softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ - softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ₀ -
          fderiv ℝ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ) θ₀ (θ - θ₀)‖ ≤
        M * ‖θ - θ₀‖ ^ 2 := by
  let G := softmaxRegGrad P c τ hγ₀ hγ₁ ρ
  have hG1 : ContDiff ℝ 1 (fderiv ℝ G) :=
    (contDiff_softmaxRegGrad P c τ hγ₀ hγ₁ ρ (n := 2)).fderiv_right (by norm_num)
  have hG2_cont : Continuous (fun y ↦ ‖fderiv ℝ (fderiv ℝ G) y‖) :=
    (hG1.fderiv_right (m := 0) (by norm_num)).continuous.norm
  obtain ⟨yMax, _, hyMax⟩ := (isCompact_closedBall θ₀ R).exists_isMaxOn
    ⟨θ₀, Metric.mem_closedBall_self hR⟩ hG2_cont.continuousOn
  set M : ℝ := ‖fderiv ℝ (fderiv ℝ G) yMax‖
  have hM₀ : 0 ≤ M := norm_nonneg (fderiv ℝ (fderiv ℝ G) yMax)
  refine ⟨M, hM₀, fun θ hθ ↦ ?_⟩
  have hDG_diff : Differentiable ℝ (fderiv ℝ G) := hG1.differentiable one_ne_zero
  have hDG_lip : ∀ y ∈ Metric.closedBall θ₀ R, ‖fderiv ℝ G y - fderiv ℝ G θ₀‖ ≤ M * ‖y - θ₀‖ :=
    fun y hy ↦ Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hDG_diff z)
      (fun z hz ↦ hyMax hz) (convex_closedBall θ₀ R) (Metric.mem_closedBall_self hR) hy
  have hsub := Metric.closedBall_subset_closedBall (x := θ₀) hθ
  have hG_diff : Differentiable ℝ G := differentiable_softmaxRegGrad P c τ hγ₀ hγ₁ ρ
  have hbound : ∀ y ∈ Metric.closedBall θ₀ ‖θ - θ₀‖,
      ‖fderiv ℝ G y - fderiv ℝ G θ₀‖ ≤ M * ‖θ - θ₀‖ := fun y hy ↦
    (hDG_lip y (hsub hy)).trans (mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hy) hM₀)
  exact (Convex.norm_image_sub_le_of_norm_fderiv_le' (fun y _ ↦ hG_diff y) hbound
    (convex_closedBall θ₀ ‖θ - θ₀‖) (Metric.mem_closedBall_self (norm_nonneg _))
    (by simp [Metric.mem_closedBall, dist_eq_norm])).trans_eq (by ring)

end SmoothnessTheorems
end PolicyGradientAndSmoothness

/-! ### Exact Hessian Operator at `softmaxOptLogits` and Row-Centered Coercivity -/

section OptimalHessian
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ}
variable (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)

/-- Exact Euclidean Hessian operator $H^\star_\tau = D(\nabla V^{\pi_\theta}_\tau(\rho))
(\theta^\star_\tau)$ of the softmax entropy-regularized MDP cost objective at
`softmaxOptLogits`. -/
def softmaxOptHessian : EuclideanSpace ℝ (S × A) →L[ℝ] EuclideanSpace ℝ (S × A) :=
  fderiv ℝ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ) (softmaxOptLogits P c hγ₀ hγ₁ hτ)

lemma softmaxOptHessian_def :
    softmaxOptHessian P c hγ₀ hγ₁ hτ ρ =
      fderiv ℝ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ) (softmaxOptLogits P c hγ₀ hγ₁ hτ) := (rfl)

omit [Fintype S] [Fintype A] [Nonempty A] in
private lemma hasFDerivAt_mul_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F A : E → ℝ} {dA : E →L[ℝ] ℝ} {x : E} (hF : ContinuousAt F x) (hAx : A x = 0)
    (hA : HasFDerivAt A dA x) : HasFDerivAt (fun y ↦ F y * A y) (F x • dA) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, ← Asymptotics.isLittleO_norm_right] at hA ⊢
  have hF0 : ContinuousAt (fun h : E ↦ F (x + h)) 0 :=
    (show ContinuousAt F (x + 0) by simpa using hF).comp
      (continuous_const.add continuous_id).continuousAt
  have h1 := (hF0.norm.isBoundedUnder_le.isBigO_const
    (one_ne_zero : (1 : ℝ) ≠ 0)).mul_isLittleO hA
  have h2 : (fun h : E ↦ F (x + h) - F x) =o[𝓝 0] (fun _ : E ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    simpa [sub_self] using hF0.tendsto.sub (tendsto_const_nhds (x := F x))
  refine (h1.add (h2.mul_isBigO (dA.isBigO_id (𝓝 0)).norm_right)).congr'
    (Filter.Eventually.of_forall fun h ↦ ?_) (Filter.Eventually.of_forall fun h ↦ one_mul ‖h‖)
  simp only [smul_apply, smul_eq_mul, hAx, mul_zero, sub_zero]; ring

private lemma fderiv_mdpRegCostVec_softmaxOptLogits_eq_zero (s : S) :
    fderiv ℝ (fun θ' ↦ mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ') s)
      (softmaxOptLogits P c hγ₀ hγ₁ hτ) = 0 := by
  let θStar := softmaxOptLogits P c hγ₀ hγ₁ hτ
  let V := fun θ' ↦ mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ')
  ext u; rw [zero_apply]
  have h0 : |fderiv ℝ (fun θ' ↦ V θ' s) θStar u| ≤ 0 / (1 - γ) :=
    abs_le_div_one_sub_of_step (f := fun s' ↦ fderiv ℝ (fun θ' ↦ V θ' s') θStar u) hγ₁
      (fun M _ hM s' ↦ by
        have hrel := fderiv_mdpRegCostVec_rel P c τ hγ₀ hγ₁ θStar u s'
        simp only [θStar, mdpRegAdvantage_softmaxOptLogits_eq_zero P c hγ₀ hγ₁ hτ,
          mul_zero, zero_mul, Finset.sum_const_zero] at hrel
        rw [show fderiv ℝ (fun θ' ↦ V θ' s') θStar u = γ * ∑ a : A,
          (softmaxPolicy θStar s' a).toReal *
            ∑ s₁ : S, (P s' a s₁).toReal * fderiv ℝ (fun θ' ↦ V θ' s₁) θStar u by linarith,
          abs_mul, abs_of_nonneg hγ₀, add_zero]
        exact mul_le_mul_of_nonneg_left
          (abs_sum_pmf_mul_le (softmaxPolicy θStar s') _ fun a ↦ abs_sum_pmf_mul_le (P s' a) _ hM)
          hγ₀) s
  rw [zero_div] at h0; exact abs_nonpos_iff.mp h0

private lemma hasFDerivAt_mdpRegAdvantage_softmaxOptLogits (s : S) (a : A) :
    let θStar := softmaxOptLogits P c hγ₀ hγ₁ hτ
    HasFDerivAt (fun θ' ↦ mdpRegAdvantage P c τ hγ₀ hγ₁ (softmaxPolicy θ') s a)
      (τ • (coordCLM (s, a) - ∑ b : A, (softmaxPolicy θStar s b).toReal • coordCLM (s, b)))
      θStar := by
  intro θStar
  let V := fun θ' ↦ mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ')
  have hV0 : ∀ s' : S,
      HasFDerivAt (fun θ' ↦ V θ' s') (0 : EuclideanSpace ℝ (S × A) →L[ℝ] ℝ) θStar := fun s' ↦ by
    have hd := (differentiableAt_mdpRegCostVec_apply P c τ hγ₀ hγ₁ θStar s').hasFDerivAt
    rwa [fderiv_mdpRegCostVec_softmaxOptLogits_eq_zero P c hγ₀ hγ₁ hτ s'] at hd
  have hQ0 : HasFDerivAt (fun θ' ↦ mdpRegActionCost P c τ hγ₀ hγ₁ (softmaxPolicy θ') s a)
      (0 : EuclideanSpace ℝ (S × A) →L[ℝ] ℝ) θStar := by
    have hs0 : HasFDerivAt (fun θ' ↦ ∑ s' : S, (P s a s').toReal * V θ' s')
        (0 : EuclideanSpace ℝ (S × A) →L[ℝ] ℝ) θStar := by
      have hraw := HasFDerivAt.sum fun s' (_ : s' ∈ Finset.univ) ↦
        (hV0 s').const_smul (P s a s').toReal
      have hs_fn : (∑ s' : S, (P s a s').toReal • fun θ' ↦ V θ' s') =
          fun θ' ↦ ∑ s' : S, (P s a s').toReal * V θ' s' := by ext θ'; simp
      rw [hs_fn] at hraw; simpa only [smul_zero, Finset.sum_const_zero] using hraw
    have hq := (hs0.const_smul γ).const_add (c s a); rw [smul_zero] at hq
    simp_rw [mdpRegActionCost_def, bellmanActionVal_def]; exact hq
  have hp : 0 < (softmaxPolicy θStar s a).toReal := softmaxPolicy_pos θStar s a
  have hlog := ((Real.hasDerivAt_log hp.ne').comp_hasFDerivAt θStar
    (hasFDerivAt_toReal_softmaxPolicy θStar s a)).const_smul τ
  have hfn : (τ • (Real.log ∘ fun θ' ↦ (softmaxPolicy θ' s a).toReal)) =
      fun θ' ↦ τ * Real.log (softmaxPolicy θ' s a).toReal := by ext θ'; simp
  rw [hfn] at hlog; simp_rw [mdpRegAdvantage_def]
  refine ((hQ0.add hlog).sub (hV0 s)).congr_fderiv ?_
  ext u; simp only [softmaxProbFDeriv, zero_add, sub_zero, smul_apply, sub_apply, sum_apply,
    smul_eq_mul]
  field_simp [hp.ne']

/-- Exact closed-form coordinatewise action of `softmaxOptHessian` at `softmaxOptLogits`. -/
@[simp, grind =]
theorem softmaxOptHessian_apply (u : EuclideanSpace ℝ (S × A)) (s : S) (a : A) :
    softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u (s, a) =
      τ * stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal)
          (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) s *
        (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ) s a).toReal *
        (u (s, a) - ∑ b : A,
          (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ) s b).toReal * u (s, b)) := by
  let θStar := softmaxOptLogits P c hγ₀ hγ₁ hτ
  let F : EuclideanSpace ℝ (S × A) → ℝ := fun θ ↦
    stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal) (softmaxPolicy θ) s *
      (softmaxPolicy θ s a).toReal
  obtain ⟨_, hd_lip⟩ := lipschitzWith_stateOccupancy_softmax P hγ₀ hγ₁ ρ s
  have hF_cont : ContinuousAt F θStar :=
    (hd_lip.continuous.mul (lipschitzWith_toReal_softmaxPolicy s a).continuous).continuousAt
  have hprod := hasFDerivAt_mul_of_eq_zero hF_cont
    (mdpRegAdvantage_softmaxOptLogits_eq_zero P c hγ₀ hγ₁ hτ s a)
    (hasFDerivAt_mdpRegAdvantage_softmaxOptLogits P c hγ₀ hγ₁ hτ s a)
  have hfun : (fun θ ↦ F θ * mdpRegAdvantage P c τ hγ₀ hγ₁ (softmaxPolicy θ) s a) =
      fun θ ↦ coordCLM (s, a) (softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ) := by
    ext θ; rw [coordCLM_apply, softmaxRegGrad_apply_eq_stateOccupancy]
  rw [hfun] at hprod
  have hcomp : HasFDerivAt (fun θ ↦ coordCLM (s, a) (softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ))
      ((coordCLM (s, a)).comp (softmaxOptHessian P c hγ₀ hγ₁ hτ ρ)) θStar :=
    (coordCLM (s, a)).hasFDerivAt.comp θStar
      ((differentiable_softmaxRegGrad P c τ hγ₀ hγ₁ ρ) θStar).hasFDerivAt
  have heq := ContinuousLinearMap.ext_iff.mp (hcomp.unique hprod) u
  simp only [ContinuousLinearMap.comp_apply, smul_apply, sub_apply, sum_apply, smul_eq_mul,
    coordCLM_apply, F, θStar] at heq
  linarith

/-- Self-adjointness of `softmaxOptHessian` with respect to the Euclidean inner product. -/
theorem isSymm_softmaxOptHessian (u v : EuclideanSpace ℝ (S × A)) :
    ⟪softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u, v⟫_ℝ =
      ⟪u, softmaxOptHessian P c hγ₀ hγ₁ hτ ρ v⟫_ℝ := by
  let θStar := softmaxOptLogits P c hγ₀ hγ₁ hτ
  let p := fun s a ↦ (softmaxPolicy θStar s a).toReal
  let occ := stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal) (softmaxPolicy θStar)
  have hrow : ∀ (s : S) (x y : EuclideanSpace ℝ (S × A)),
      ∑ a : A, y (s, a) * (τ * occ s * p s a * (x (s, a) - ∑ b : A, p s b * x (s, b))) =
        τ * occ s * (∑ a : A, p s a * x (s, a) * y (s, a) -
          (∑ a : A, p s a * y (s, a)) * (∑ b : A, p s b * x (s, b))) := fun s x y ↦ by
    have h1 : ∀ a : A, y (s, a) * (τ * occ s * p s a * (x (s, a) - ∑ b : A, p s b * x (s, b))) =
        τ * occ s * (p s a * x (s, a) * y (s, a)) -
          τ * occ s * ((p s a * y (s, a)) * ∑ b : A, p s b * x (s, b)) := fun _ ↦ by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [softmaxOptHessian_apply P c hγ₀ hγ₁ hτ ρ]
  rw [hrow s u v]
  have hcomm : ∑ a : A, (τ * occ s * p s a * (v (s, a) - ∑ b : A, p s b * v (s, b))) * u (s, a) =
      ∑ a : A, u (s, a) * (τ * occ s * p s a * (v (s, a) - ∑ b : A, p s b * v (s, b))) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm, hrow s v u]; congr 1
  have hprod : ∑ a : A, p s a * u (s, a) * v (s, a) = ∑ a : A, p s a * v (s, a) * u (s, a) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hprod]; ring

/-- Exact conditional-variance representation of the quadratic form of `softmaxOptHessian`. -/
theorem inner_softmaxOptHessian_self_eq (u : EuclideanSpace ℝ (S × A)) :
    let θStar := softmaxOptLogits P c hγ₀ hγ₁ hτ
    ⟪u, softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u⟫_ℝ =
      ∑ s : S, τ * stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal) (softmaxPolicy θStar) s *
        ∑ a : A, (softmaxPolicy θStar s a).toReal *
          (u (s, a) - ∑ b : A, (softmaxPolicy θStar s b).toReal * u (s, b)) ^ 2 := by
  intro θStar
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  set p := fun a : A ↦ (softmaxPolicy θStar s a).toReal
  set m := ∑ b : A, p b * u (s, b)
  set w := τ * stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal) (softmaxPolicy θStar) s
  simp_rw [softmaxOptHessian_apply P c hγ₀ hγ₁ hτ ρ]
  change ∑ a : A, (w * p a * (u (s, a) - m)) * u (s, a) = w * ∑ a : A, p a * (u (s, a) - m) ^ 2
  have hzero : ∑ a : A, p a * (u (s, a) - m) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hp1 : ∑ a : A, p a = 1 := PMF.sum_toReal_eq_one (softmaxPolicy θStar s)
    rw [hp1, one_mul, sub_self]
  have h1 : ∀ a : A, p a * (u (s, a) - m) ^ 2 =
      p a * (u (s, a) - m) * u (s, a) - m * (p a * (u (s, a) - m)) := fun _ ↦ by ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, mul_zero, sub_zero,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive semidefiniteness of `softmaxOptHessian` on the full parameter space. -/
theorem inner_softmaxOptHessian_self_nonneg (u : EuclideanSpace ℝ (S × A)) :
    0 ≤ ⟪u, softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u⟫_ℝ := by
  rw [inner_softmaxOptHessian_self_eq P c hγ₀ hγ₁ hτ ρ u]
  exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (mul_nonneg hτ.le
    (stateOccupancy_nonneg P hγ₀ hγ₁ (fun _ ↦ ENNReal.toReal_nonneg) _ s))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))

/-- Every state-only logit shift in the kernel of `rowCenterLogits` lies in the kernel of
`softmaxOptHessian`. -/
theorem softmaxOptHessian_eq_zero_of_rowCenterLogits_eq_zero {u : EuclideanSpace ℝ (S × A)}
    (hu : rowCenterLogits u = 0) :
    softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u = 0 := by
  obtain ⟨b, hb⟩ := rowCenterLogits_eq_zero_iff.mp hu
  ext ⟨s, a⟩; rw [softmaxOptHessian_apply, PiLp.zero_apply]
  simp_rw [hb s, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, sub_self, mul_zero]

/-- The image of `softmaxOptHessian` lies in the row-centered subspace. -/
@[simp]
theorem rowCenterLogits_softmaxOptHessian (u : EuclideanSpace ℝ (S × A)) :
    rowCenterLogits (softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u) =
      softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u := by
  ext ⟨s, a⟩; rw [rowCenterLogits_apply, rowMeanLogits_apply]
  have hsum : ∑ a' : A, softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u (s, a') = 0 := by
    simp_rw [softmaxOptHessian_apply]
    set θStar := softmaxOptLogits P c hγ₀ hγ₁ hτ
    set w := τ * stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal) (softmaxPolicy θStar) s
    have h1 : ∀ a' : A, w * (softmaxPolicy θStar s a').toReal *
        (u (s, a') - ∑ b : A, (softmaxPolicy θStar s b).toReal * u (s, b)) =
      w * ((softmaxPolicy θStar s a').toReal * u (s, a') -
        (softmaxPolicy θStar s a').toReal *
          ∑ b : A, (softmaxPolicy θStar s b).toReal * u (s, b)) := fun _ ↦ by ring
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
      PMF.sum_toReal_eq_one, one_mul, sub_self, mul_zero]
  rw [hsum, mul_zero, sub_zero]

/-- `softmaxOptHessian` is invariant under pre-composition with `rowCenterLogits`. -/
@[simp]
theorem softmaxOptHessian_rowCenterLogits (u : EuclideanSpace ℝ (S × A)) :
    softmaxOptHessian P c hγ₀ hγ₁ hτ ρ (rowCenterLogits u) =
      softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u := by
  have hker : rowCenterLogits (u - rowCenterLogits u) = 0 := by
    rw [map_sub, rowCenterLogits_idem, sub_self]
  have hz := softmaxOptHessian_eq_zero_of_rowCenterLogits_eq_zero P c hγ₀ hγ₁ hτ ρ hker
  rw [map_sub, sub_eq_zero] at hz; exact hz.symm

/-- Operator-norm and quadratic-form upper bounds on `softmaxOptHessian` from a Lipschitz bound
$L$ on `softmaxRegGrad`. -/
theorem inner_softmaxOptHessian_le_lipschitz {L : ℝ≥0}
    (hL : LipschitzWith L (softmaxRegGrad P c τ hγ₀ hγ₁ ρ))
    (u : EuclideanSpace ℝ (S × A)) :
    ‖softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u‖ ≤ (L : ℝ) * ‖u‖ ∧
      ⟪u, softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u⟫_ℝ ≤ (L : ℝ) * ‖u‖ ^ 2 := by
  have hop : ‖softmaxOptHessian P c hγ₀ hγ₁ hτ ρ‖ ≤ (L : ℝ) :=
    softmaxOptHessian_def P c hγ₀ hγ₁ hτ ρ ▸ norm_fderiv_le_of_lipschitz ℝ hL
  have hnorm : ‖softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u‖ ≤ (L : ℝ) * ‖u‖ :=
    (ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg u))
  exact ⟨hnorm, (real_inner_le_norm _ _).trans <|
    (mul_le_mul_of_nonneg_left hnorm (norm_nonneg u)).trans_eq (by ring)⟩

/-- Coercive quadratic lower bound for `softmaxOptHessian` on row-centered directions
$u = P_0 u$. -/
theorem le_inner_softmaxOptHessian_of_rowCenterLogits_eq [Nonempty S]
    {u : EuclideanSpace ℝ (S × A)} (hu : rowCenterLogits u = u) :
    (τ * (⨅ s : S, (ρ s).toReal) *
        (⨅ sa : S × A,
          (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ) sa.1 sa.2).toReal)) *
      ‖u‖ ^ 2 ≤ ⟪u, softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u⟫_ℝ := by
  let θStar := softmaxOptLogits P c hγ₀ hγ₁ hτ
  set ρMin : ℝ := ⨅ s : S, (ρ s).toReal
  set pMin : ℝ := ⨅ sa : S × A, (softmaxPolicy θStar sa.1 sa.2).toReal
  have hpMin₀ : 0 ≤ pMin := le_ciInf fun _ ↦ ENNReal.toReal_nonneg
  have hρ_le : ∀ s : S, ρMin ≤ (ρ s).toReal :=
    fun s ↦ ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ ENNReal.toReal_nonneg⟩ s
  have hp_le : ∀ s : S, ∀ a : A, pMin ≤ (softmaxPolicy θStar s a).toReal := fun s a ↦
    ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ ENNReal.toReal_nonneg⟩ (s, a)
  rw [inner_softmaxOptHessian_self_eq P c hγ₀ hγ₁ hτ ρ u]
  have hnorm_sq : ‖u‖ ^ 2 = ∑ s : S, ∑ a : A, u (s, a) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Real.norm_eq_abs _ ▸ sq_abs _
  rw [hnorm_sq, Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
  have hvis := mul_toReal_le_mdpStateVisitation P hγ₀ hγ₁ ρ (softmaxPolicy θStar) s
  rw [mdpStateVisitation_def] at hvis
  have hocc : ρMin ≤
      stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal) (softmaxPolicy θStar) s :=
    (hρ_le s).trans (le_of_mul_le_mul_left hvis (sub_pos.mpr hγ₁))
  set m := ∑ b : A, (softmaxPolicy θStar s b).toReal * u (s, b)
  have hsum_u : ∑ a : A, u (s, a) = 0 := hu ▸ sum_rowCenterLogits_eq_zero u s
  have hvar : ∑ a : A, u (s, a) ^ 2 ≤ ∑ a : A, (u (s, a) - m) ^ 2 := by
    have h1 : ∀ a : A, (u (s, a) - m) ^ 2 = u (s, a) ^ 2 - 2 * m * u (s, a) + m ^ 2 :=
      fun _ ↦ by ring
    have hexp : ∑ a : A, (u (s, a) - m) ^ 2 =
        ∑ a : A, u (s, a) ^ 2 - 2 * m * (∑ a : A, u (s, a)) + Fintype.card A * m ^ 2 := by
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hexp, hsum_u, mul_zero, sub_zero]; nlinarith [sq_nonneg m]
  have hp_sum : pMin * ∑ a : A, u (s, a) ^ 2 ≤
      ∑ a : A, (softmaxPolicy θStar s a).toReal * (u (s, a) - m) ^ 2 :=
    (mul_le_mul_of_nonneg_left hvar hpMin₀).trans <| (Finset.mul_sum _ _ _).trans_le <|
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hp_le s a) (sq_nonneg _)
  rw [mul_assoc (τ * ρMin) pMin]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hocc hτ.le) hp_sum
    (mul_nonneg hpMin₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg hτ.le (stateOccupancy_nonneg P hγ₀ hγ₁ (fun _ ↦ ENNReal.toReal_nonneg) _ s))

/-- Strict positive-definiteness of `softmaxOptHessian` on the row-centered subspace under a
full-support initial state distribution $\rho$. -/
theorem exists_pos_le_inner_rowCenterLogits_softmaxOptHessian
    (hρ : ∀ s : S, 0 < (ρ s).toReal) :
    ∃ μMin : ℝ, 0 < μMin ∧ ∀ u : EuclideanSpace ℝ (S × A),
      μMin * ‖rowCenterLogits u‖ ^ 2 ≤
        ⟪rowCenterLogits u, softmaxOptHessian P c hγ₀ hγ₁ hτ ρ (rowCenterLogits u)⟫_ℝ := by
  rcases isEmpty_or_nonempty S with _ | _
  · refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
    have hu0 : rowCenterLogits u = 0 := Subsingleton.elim _ _
    simp [hu0]
  · let θStar := softmaxOptLogits P c hγ₀ hγ₁ hτ
    obtain ⟨s₀, _, hs₀⟩ :=
      Finset.exists_min_image Finset.univ (fun s : S ↦ (ρ s).toReal) Finset.univ_nonempty
    obtain ⟨sa₀, _, hsa₀⟩ := Finset.exists_min_image Finset.univ
      (fun sa : S × A ↦ (softmaxPolicy θStar sa.1 sa.2).toReal) Finset.univ_nonempty
    have hρMin : 0 < ⨅ s : S, (ρ s).toReal :=
      (hρ s₀).trans_le (le_ciInf fun s ↦ hs₀ s (Finset.mem_univ s))
    have hpMin : 0 < ⨅ sa : S × A, (softmaxPolicy θStar sa.1 sa.2).toReal :=
      (softmaxPolicy_pos θStar sa₀.1 sa₀.2).trans_le
        (le_ciInf fun sa ↦ hsa₀ sa (Finset.mem_univ sa))
    refine ⟨τ * (⨅ s : S, (ρ s).toReal) *
      (⨅ sa : S × A, (softmaxPolicy θStar sa.1 sa.2).toReal), by positivity, fun u ↦ ?_⟩
    exact le_inner_softmaxOptHessian_of_rowCenterLogits_eq P c hγ₀ hγ₁ hτ ρ
      (rowCenterLogits_idem u)

/-- Under a full-support initial state distribution $\rho$, the kernel of `softmaxOptHessian`
coincides with the kernel of `rowCenterLogits`. -/
theorem softmaxOptHessian_eq_zero_iff_rowCenterLogits_eq_zero
    (hρ : ∀ s : S, 0 < (ρ s).toReal) (u : EuclideanSpace ℝ (S × A)) :
    softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u = 0 ↔ rowCenterLogits u = 0 := by
  refine ⟨fun h ↦ ?_, softmaxOptHessian_eq_zero_of_rowCenterLogits_eq_zero P c hγ₀ hγ₁ hτ ρ⟩
  obtain ⟨μMin, hμ, hcoerc⟩ :=
    exists_pos_le_inner_rowCenterLogits_softmaxOptHessian P c hγ₀ hγ₁ hτ ρ hρ
  have h0 := hcoerc u
  rw [softmaxOptHessian_rowCenterLogits, h, inner_zero_right] at h0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))

end OptimalHessian

/-! ### Concrete Two-State, Two-Action Hessian Witness -/

section FinTwoHessianWitness

/-- Concrete witness on $S = \mathrm{Fin}\,2$, $A = \mathrm{Fin}\,2$ exhibiting a nonzero
state-shift eigenvector in the kernel of `softmaxOptHessian` together with strict quadratic
positivity on a nonzero row-centered perturbation. -/
theorem exists_softmaxOptHessian_witness_fin_two :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (c : Fin 2 → Fin 2 → ℝ) (ρ : PMF (Fin 2))
      (u₀ u₁ : EuclideanSpace ℝ (Fin 2 × Fin 2)),
      let hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
      let hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
      let hτ : (0 : ℝ) < 1 := by norm_num
      u₀ ≠ 0 ∧ softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u₀ = 0 ∧
      rowCenterLogits u₁ ≠ 0 ∧ 0 < ⟪u₁, softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u₁⟫_ℝ := by
  let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ _ ↦ PMF.pure 0
  let c : Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 0 else 1
  let ρ : PMF (Fin 2) := PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹)
    (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])
  let u₀ : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 fun _ ↦ 1
  let u₁ : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 fun sa ↦ if sa.2 = 0 then 1 else -1
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hτ : (0 : ℝ) < 1 := by norm_num
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ v (0, 0)) h; simp [u₀] at h0
  have hu₀_rc : rowCenterLogits u₀ = 0 :=
    rowCenterLogits_eq_zero_iff.mpr ⟨fun _ ↦ 1, fun _ _ ↦ rfl⟩
  have hu₁_rc : rowCenterLogits u₁ ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ v (0, 0)) h
    simp [rowCenterLogits_apply, rowMeanLogits_apply, Fin.sum_univ_two, u₁] at h0
  have hρ : ∀ s : Fin 2, 0 < (ρ s).toReal := fun _ ↦ by simp [ρ]
  obtain ⟨μMin, hμ, hcoerc⟩ :=
    exists_pos_le_inner_rowCenterLogits_softmaxOptHessian P c hγ₀ hγ₁ hτ ρ hρ
  refine ⟨P, c, ρ, u₀, u₁, hu₀_ne,
    softmaxOptHessian_eq_zero_of_rowCenterLogits_eq_zero P c hγ₀ hγ₁ hτ ρ hu₀_rc, hu₁_rc, ?_⟩
  have hpos : 0 < μMin * ‖rowCenterLogits u₁‖ ^ 2 :=
    mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hu₁_rc))
  have heq : ⟪rowCenterLogits u₁, softmaxOptHessian P c hγ₀ hγ₁ hτ ρ (rowCenterLogits u₁)⟫_ℝ =
      ⟪u₁, softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u₁⟫_ℝ := by
    rw [softmaxOptHessian_rowCenterLogits, inner_rowCenterLogits_left,
      rowCenterLogits_softmaxOptHessian]
  exact hpos.trans_le (heq ▸ hcoerc u₁)

end FinTwoHessianWitness

end ProbabilityTheory

end
end
