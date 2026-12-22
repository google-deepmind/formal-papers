module

public import PaperLib.Probability.RandomMatrixUniversality.AiryFredholmTrace

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tracy--Widom Operator ODE System, Painlevé II, and GUE/GOE Integral Identities

This module develops the Tracy--Widom operator differentiation calculus for the parameterized Airy
resolvent `R_{lam, s} = (I - lam * K_s)⁻¹` on `L²(0, ∞)`, proves the first-integral identity
`u² - 2 v = q²` via 1D Hankel integration by parts, deduces the Painlevé II ODE
`q''(s) = s * q(s) + 2 * q(s)³` and `C²` regularity of `airyq 1`, establishes quantitative
right-tail Airy asymptotics, and derives the exact GUE and GOE Painlevé integral identities.
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped InnerProductSpace

namespace ProbabilityTheory

/-! ### Tracy--Widom resolvent functions and basic algebraic identities -/

/-- Scaled Airy resolvent state $Q_\lambda(s) = \sqrt{\lambda}\, R_{\lambda,s} \mathbf{a}_s$. -/
@[expose] def airyQ (lam s : ℝ) : AirySpace :=
  Real.sqrt lam • airyResolventOp lam s (airyVec s)

/-- Scaled Airy-derivative resolvent state
$P_\lambda(s) = \sqrt{\lambda}\, R_{\lambda,s} \mathbf{a}'_s$. -/
@[expose] def airyP (lam s : ℝ) : AirySpace :=
  Real.sqrt lam • airyResolventOp lam s (airyDerivVec s)

/-- Resolvent diagonal functional $u_\lambda(s) = \sqrt{\lambda}\,\langle\mathbf{a}_s,
Q_\lambda(s)\rangle$. -/
@[expose] def airyU (lam s : ℝ) : ℝ :=
  Real.sqrt lam * ⟪airyVec s, airyQ lam s⟫_ℝ

/-- Cross pairing $v_\lambda(s) = \sqrt{\lambda}\,\langle\mathbf{a}'_s, Q_\lambda(s)\rangle$. -/
@[expose] def airyV (lam s : ℝ) : ℝ :=
  Real.sqrt lam * ⟪airyDerivVec s, airyQ lam s⟫_ℝ

/-- Parameterized Tracy--Widom Painlevé II function
$q_\lambda(s) = \sqrt{\lambda}\,\mathrm{Ai}(s) + \lambda\langle\mathbf{b}_s, Q_\lambda(s)\rangle$.
-/
@[expose] def airyq (lam s : ℝ) : ℝ :=
  Real.sqrt lam * Real.airyAi s + lam * ⟪airyBVec s, airyQ lam s⟫_ℝ

/-- Conjugate Painlevé II function
$p_\lambda(s) = \sqrt{\lambda}\,\mathrm{Ai}'(s) + \lambda\langle\mathbf{b}_s, P_\lambda(s)\rangle$.
-/
@[expose] def airyp (lam s : ℝ) : ℝ :=
  Real.sqrt lam * deriv Real.airyAi s + lam * ⟪airyBVec s, airyP lam s⟫_ℝ

/-- Weighted state
$M_x Q_\lambda(s) = \sqrt{\lambda}\, M_x \mathbf{a}_s + \lambda L_s Q_\lambda(s)$. -/
@[expose] def airyMQ (lam s : ℝ) : AirySpace :=
  Real.sqrt lam • airyMulXVec s + lam • airyMulXOp s (airyQ lam s)

/-- Definitional expansion of `airyQ`. -/
theorem airyQ_def (lam s : ℝ) :
    airyQ lam s = Real.sqrt lam • airyResolventOp lam s (airyVec s) := rfl

/-- Definitional expansion of `airyP`. -/
theorem airyP_def (lam s : ℝ) :
    airyP lam s = Real.sqrt lam • airyResolventOp lam s (airyDerivVec s) := rfl

/-- Definitional expansion of `airyU`. -/
theorem airyU_def (lam s : ℝ) :
    airyU lam s = Real.sqrt lam * ⟪airyVec s, airyQ lam s⟫_ℝ := rfl

/-- Definitional expansion of `airyV`. -/
theorem airyV_def (lam s : ℝ) :
    airyV lam s = Real.sqrt lam * ⟪airyDerivVec s, airyQ lam s⟫_ℝ := rfl

/-- Definitional expansion of `airyq`. -/
theorem airyq_def (lam s : ℝ) :
    airyq lam s = Real.sqrt lam * Real.airyAi s + lam * ⟪airyBVec s, airyQ lam s⟫_ℝ := rfl

/-- Definitional expansion of `airyp`. -/
theorem airyp_def (lam s : ℝ) :
    airyp lam s = Real.sqrt lam * deriv Real.airyAi s + lam * ⟪airyBVec s, airyP lam s⟫_ℝ := rfl

/-- Definitional expansion of `airyMQ`. -/
theorem airyMQ_def (lam s : ℝ) :
    airyMQ lam s = Real.sqrt lam • airyMulXVec s + lam • airyMulXOp s (airyQ lam s) := rfl

/-- Vanishing of `airyQ` at `lam = 0`. -/
@[simp] theorem airyQ_zero (s : ℝ) : airyQ 0 s = 0 := by simp [airyQ_def]

/-- Vanishing of `airyP` at `lam = 0`. -/
@[simp] theorem airyP_zero (s : ℝ) : airyP 0 s = 0 := by simp [airyP_def]

/-- Vanishing of `airyU` at `lam = 0`. -/
@[simp] theorem airyU_zero (s : ℝ) : airyU 0 s = 0 := by simp [airyU_def]

/-- Vanishing of `airyV` at `lam = 0`. -/
@[simp] theorem airyV_zero (s : ℝ) : airyV 0 s = 0 := by simp [airyV_def]

/-- Vanishing of `airyq` at `lam = 0`. -/
@[simp] theorem airyq_zero (s : ℝ) : airyq 0 s = 0 := by simp [airyq_def]

/-- Vanishing of `airyp` at `lam = 0`. -/
@[simp] theorem airyp_zero (s : ℝ) : airyp 0 s = 0 := by simp [airyp_def]

/-- Vanishing of `airyMQ` at `lam = 0`. -/
@[simp] theorem airyMQ_zero (s : ℝ) : airyMQ 0 s = 0 := by simp [airyMQ_def]

/-- Normalization of `airyQ` at `lam = 1`. -/
theorem airyQ_one (s : ℝ) : airyQ 1 s = airyResolventOp 1 s (airyVec s) := by
  simp [airyQ_def]

/-- Normalization of `airyU` at `lam = 1`. -/
theorem airyU_one (s : ℝ) : airyU 1 s = ⟪airyVec s, airyResolventOp 1 s (airyVec s)⟫_ℝ := by
  simp [airyU_def, airyQ_one]

/-- Normalization of `airyq` at `lam = 1`. -/
theorem airyq_one (s : ℝ) :
    airyq 1 s = Real.airyAi s + ⟪airyBVec s, airyResolventOp 1 s (airyVec s)⟫_ℝ := by
  simp [airyq_def, airyQ_one]

/-- For `0 ≤ lam`, `airyU lam s = lam * ⟪a_s, R_{lam, s} a_s⟫`. -/
theorem airyU_eq_mul_inner {lam s : ℝ} (hlam : 0 ≤ lam) :
    airyU lam s = lam * ⟪airyVec s, airyResolventOp lam s (airyVec s)⟫_ℝ := by
  rw [airyU_def, airyQ_def, real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt hlam]

/-- Symmetry `airyV lam s = √lam * ⟪a_s, P_lam(s)⟫` on the resolvent convergence domain. -/
theorem airyV_eq_inner_airyP {lam s : ℝ} (h : |lam| * airyOpNorm s < 1) :
    airyV lam s = Real.sqrt lam * ⟪airyVec s, airyP lam s⟫_ℝ := by
  have hadj : ContinuousLinearMap.adjoint (airyResolventOp lam s) = airyResolventOp lam s :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_airyResolventOp h)
  rw [airyV_def, airyQ_def, airyP_def, real_inner_smul_right, real_inner_smul_right]
  congr 2
  rw [← ContinuousLinearMap.adjoint_inner_left, hadj, real_inner_comm]

/-- Resolvent equation `Q = √lam • a_s + lam • K_s Q`. -/
theorem airyQ_eq_add_shifted {lam s : ℝ} (h : |lam| * airyOpNorm s < 1) :
    airyQ lam s = Real.sqrt lam • airyVec s + lam • airyShiftedOp s (airyQ lam s) := by
  have hR := airyResolventOp_eq_one_add_left h
  rw [airyQ_def]
  nth_rw 1 [hR]
  change Real.sqrt lam •
      (airyVec s + (lam • airyShiftedOp s) (airyResolventOp lam s (airyVec s))) = _
  rw [smul_add, FunLike.coe_smul, Pi.smul_apply, smul_comm, ← map_smul]

/-- Almost-everywhere coordinate multiplication identity
`(airyMQ lam s) x = x * (airyQ lam s) x`. -/
theorem coeFn_airyMQ {lam s : ℝ} (h : |lam| * airyOpNorm s < 1) :
    airyMQ lam s =ᵐ[airyPosMeasure] fun x ↦ x * airyQ lam s x := by
  have hQ := airyQ_eq_add_shifted h
  have hQ_ae : airyQ lam s =ᵐ[airyPosMeasure]
      fun x ↦ Real.sqrt lam * Real.airyAi (x + s) + lam * airyShiftedOp s (airyQ lam s) x := by
    filter_upwards [show airyQ lam s =ᵐ[airyPosMeasure]
        ↑(Real.sqrt lam • airyVec s + lam • airyShiftedOp s (airyQ lam s)) by rw [← hQ],
      Lp.coeFn_add (Real.sqrt lam • airyVec s) (lam • airyShiftedOp s (airyQ lam s)),
      Lp.coeFn_smul (Real.sqrt lam) (airyVec s),
      Lp.coeFn_smul lam (airyShiftedOp s (airyQ lam s)),
      coeFn_airyVec s] with x hx hadd hs1 hs2 ha
    rw [hx, hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ha]
  rw [airyMQ_def]
  filter_upwards [Lp.coeFn_add (Real.sqrt lam • airyMulXVec s) (lam • airyMulXOp s (airyQ lam s)),
    Lp.coeFn_smul (Real.sqrt lam) (airyMulXVec s),
    Lp.coeFn_smul lam (airyMulXOp s (airyQ lam s)),
    coeFn_airyMulXVec s, coeFn_airyMulXOp s (airyQ lam s), hQ_ae]
    with x hadd hs1 hs2 hmx hL hq
  rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    hmx, hL, hq]
  ring

/-! ### Joint continuity on the resolvent domain `|lam| * airyOpNorm s < 1` -/

private lemma continuous_airyVec : Continuous airyVec :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_airyVec s).continuousAt

private lemma continuous_airyDerivVec : Continuous airyDerivVec :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_airyDerivVec s).continuousAt

private lemma continuous_airyBVec : Continuous airyBVec :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_airyBVec s).continuousAt

/-- Joint continuity of `(lam, s) ↦ airyQ lam s` where `|lam| * airyOpNorm s < 1`. -/
theorem continuousAt_airyQ {p : ℝ × ℝ} (hp : |p.1| * airyOpNorm p.2 < 1) :
    ContinuousAt (fun q : ℝ × ℝ ↦ airyQ q.1 q.2) p := by
  have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ Real.sqrt q.1) p :=
    (Real.continuous_sqrt.comp continuous_fst).continuousAt
  have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ airyResolventOp q.1 q.2 (airyVec q.2)) p :=
    (continuousAt_airyResolventOp hp).clm_apply
      (continuous_airyVec.comp continuous_snd).continuousAt
  exact h1.smul h2

/-- Joint continuity of `(lam, s) ↦ airyP lam s` where `|lam| * airyOpNorm s < 1`. -/
theorem continuousAt_airyP {p : ℝ × ℝ} (hp : |p.1| * airyOpNorm p.2 < 1) :
    ContinuousAt (fun q : ℝ × ℝ ↦ airyP q.1 q.2) p := by
  have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ Real.sqrt q.1) p :=
    (Real.continuous_sqrt.comp continuous_fst).continuousAt
  have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ airyResolventOp q.1 q.2 (airyDerivVec q.2)) p :=
    (continuousAt_airyResolventOp hp).clm_apply
      (continuous_airyDerivVec.comp continuous_snd).continuousAt
  exact h1.smul h2

/-- Joint continuity of `(lam, s) ↦ airyU lam s` where `|lam| * airyOpNorm s < 1`. -/
theorem continuousAt_airyU {p : ℝ × ℝ} (hp : |p.1| * airyOpNorm p.2 < 1) :
    ContinuousAt (fun q : ℝ × ℝ ↦ airyU q.1 q.2) p := by
  have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ Real.sqrt q.1) p :=
    (Real.continuous_sqrt.comp continuous_fst).continuousAt
  have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ ⟪airyVec q.2, airyQ q.1 q.2⟫_ℝ) p :=
    (continuous_airyVec.comp continuous_snd).continuousAt.inner (continuousAt_airyQ hp)
  exact h1.mul h2

/-- Joint continuity of `(lam, s) ↦ airyq lam s` where `|lam| * airyOpNorm s < 1`. -/
theorem continuousAt_airyq {p : ℝ × ℝ} (hp : |p.1| * airyOpNorm p.2 < 1) :
    ContinuousAt (fun q : ℝ × ℝ ↦ airyq q.1 q.2) p := by
  have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ Real.sqrt q.1 * Real.airyAi q.2) p :=
    ((Real.continuous_sqrt.comp continuous_fst).mul
      (Real.contDiff_airyAi.continuous.comp continuous_snd)).continuousAt
  have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ q.1 * ⟪airyBVec q.2, airyQ q.1 q.2⟫_ℝ) p :=
    continuous_fst.continuousAt.mul
      ((continuous_airyBVec.comp continuous_snd).continuousAt.inner (continuousAt_airyQ hp))
  exact h1.add h2

/-- Joint continuity of `(lam, s) ↦ airyp lam s` where `|lam| * airyOpNorm s < 1`. -/
theorem continuousAt_airyp {p : ℝ × ℝ} (hp : |p.1| * airyOpNorm p.2 < 1) :
    ContinuousAt (fun q : ℝ × ℝ ↦ airyp q.1 q.2) p := by
  have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ Real.sqrt q.1 * deriv Real.airyAi q.2) p :=
    ((Real.continuous_sqrt.comp continuous_fst).mul
      ((Real.contDiff_airyAi.continuous_deriv (by norm_num)).comp continuous_snd)).continuousAt
  have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ q.1 * ⟪airyBVec q.2, airyP q.1 q.2⟫_ℝ) p :=
    continuous_fst.continuousAt.mul
      ((continuous_airyBVec.comp continuous_snd).continuousAt.inner (continuousAt_airyP hp))
  exact h1.add h2

/-! ### Tracy--Widom closed ODE system -/

/-- State ODE $\frac{d}{ds} Q_\lambda = P_\lambda - u_\lambda Q_\lambda$. -/
theorem hasDerivAt_airyQ {lam s₀ : ℝ} (hlam : 0 ≤ lam) (h : |lam| * airyOpNorm s₀ < 1) :
    HasDerivAt (airyQ lam) (airyP lam s₀ - airyU lam s₀ • airyQ lam s₀) s₀ := by
  have hRa := (hasDerivAt_airyResolventOp h).clm_apply (hasDerivAt_airyVec s₀)
  have hd := hRa.const_smul (Real.sqrt lam)
  refine hd.congr_deriv ?_
  rw [airyP_def, airyU_def, airyQ_def]
  simp only [FunLike.coe_smul, Pi.smul_apply, rankOne_apply, smul_add, smul_smul,
    real_inner_smul_right]
  have hmul : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam
  have hsq : Real.sqrt lam * (-lam * ⟪airyResolventOp lam s₀ (airyVec s₀), airyVec s₀⟫_ℝ) =
      -(Real.sqrt lam * (Real.sqrt lam * ⟪airyVec s₀, airyResolventOp lam s₀ (airyVec s₀)⟫_ℝ) *
        Real.sqrt lam) := by
    rw [real_inner_comm (airyVec s₀) (airyResolventOp lam s₀ (airyVec s₀))]
    linear_combination (Real.sqrt lam * ⟪airyVec s₀, airyResolventOp lam s₀ (airyVec s₀)⟫_ℝ) * hmul
  rw [hsq, neg_smul, sub_eq_add_neg, add_comm]

/-- Scalar ODE $\frac{d}{ds} q_\lambda = p_\lambda - u_\lambda q_\lambda$. -/
theorem hasDerivAt_airyq {lam s₀ : ℝ} (hlam : 0 ≤ lam) (h : |lam| * airyOpNorm s₀ < 1) :
    HasDerivAt (airyq lam) (airyp lam s₀ - airyU lam s₀ * airyq lam s₀) s₀ := by
  have hAi : HasDerivAt Real.airyAi (deriv Real.airyAi s₀) s₀ :=
    (Real.contDiff_airyAi.differentiable (by norm_num) s₀).hasDerivAt
  have hin := (hasDerivAt_airyBVec s₀).inner ℝ (hasDerivAt_airyQ hlam h)
  have hd := (hAi.const_mul (Real.sqrt lam)).add (hin.const_mul lam)
  refine hd.congr_deriv ?_
  rw [airyp_def, airyq_def, airyU_def]
  simp only [inner_sub_right, real_inner_smul_right, real_inner_smul_left, neg_mul]
  have hmul : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam
  linear_combination (Real.airyAi s₀ * ⟪airyVec s₀, airyQ lam s₀⟫_ℝ) * hmul

/-- Diagonal pairing ODE $\frac{d}{ds} u_\lambda = 2 v_\lambda - u_\lambda^2$. -/
theorem hasDerivAt_airyU {lam s₀ : ℝ} (hlam : 0 ≤ lam) (h : |lam| * airyOpNorm s₀ < 1) :
    HasDerivAt (airyU lam) (2 * airyV lam s₀ - airyU lam s₀ ^ 2) s₀ := by
  have hin := (hasDerivAt_airyVec s₀).inner ℝ (hasDerivAt_airyQ hlam h)
  have hd := hin.const_mul (Real.sqrt lam)
  refine hd.congr_deriv ?_
  have hv2 : Real.sqrt lam * ⟪airyVec s₀, airyP lam s₀⟫_ℝ = airyV lam s₀ :=
    (airyV_eq_inner_airyP h).symm
  simp only [inner_sub_right, real_inner_smul_right]
  rw [mul_add, mul_sub, hv2, ← airyV_def, mul_left_comm, ← airyU_def]
  ring

/-- Commutator identity $\sqrt{\lambda}\, R_{\lambda,s}(M_x \mathbf{a}_s) =
M_x Q_\lambda - v_\lambda Q_\lambda + u_\lambda P_\lambda$. -/
theorem smul_airyResolventOp_airyMulXVec {lam s : ℝ} (hlam : 0 ≤ lam)
    (h : |lam| * airyOpNorm s < 1) :
    Real.sqrt lam • airyResolventOp lam s (airyMulXVec s) =
      airyMQ lam s - airyV lam s • airyQ lam s + airyU lam s • airyP lam s := by
  have hKM : airyShiftedOp s (airyMQ lam s) =
      ContinuousLinearMap.adjoint (airyMulXOp s) (airyQ lam s) :=
    airyShiftedOp_mulX s (coeFn_airyMQ h)
  have hsub := congrArg (fun T : AirySpace →L[ℝ] AirySpace ↦ T (airyQ lam s))
    (airyMulXOp_sub_adjoint s)
  simp only [sub_apply, rankOne_apply] at hsub
  have hone : (1 - lam • airyShiftedOp s) (airyMQ lam s) =
      Real.sqrt lam • airyMulXVec s +
        (lam * ⟪airyDerivVec s, airyQ lam s⟫_ℝ) • airyVec s -
        (lam * ⟪airyVec s, airyQ lam s⟫_ℝ) • airyDerivVec s := by
    change airyMQ lam s - lam • airyShiftedOp s (airyMQ lam s) = _
    nth_rw 1 [airyMQ_def]
    rw [hKM, add_sub_assoc, ← smul_sub, hsub, smul_sub, smul_smul, smul_smul, add_sub_assoc]
  have hR := congrArg (fun T : AirySpace →L[ℝ] AirySpace ↦ T (airyMQ lam s))
    (airyResolventOp_mul_one_sub h)
  change airyResolventOp lam s ((1 - lam • airyShiftedOp s) (airyMQ lam s)) = airyMQ lam s at hR
  rw [hone, map_sub, map_add, map_smul, map_smul, map_smul] at hR
  have hmul : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam
  have h1 : (lam * ⟪airyDerivVec s, airyQ lam s⟫_ℝ) • airyResolventOp lam s (airyVec s) =
      airyV lam s • airyQ lam s := by
    rw [airyV_def]
    nth_rw 3 [airyQ_def]
    rw [smul_smul]
    congr 1
    linear_combination -⟪airyDerivVec s, airyQ lam s⟫_ℝ * hmul
  have h2 : (lam * ⟪airyVec s, airyQ lam s⟫_ℝ) • airyResolventOp lam s (airyDerivVec s) =
      airyU lam s • airyP lam s := by
    rw [airyU_def, airyP_def, smul_smul]
    congr 1
    linear_combination -⟪airyVec s, airyQ lam s⟫_ℝ * hmul
  rw [h1, h2] at hR
  rw [← hR]
  abel

/-- Derivative-state ODE $\frac{d}{ds} P_\lambda = M_x Q_\lambda + (s - 2 v_\lambda) Q_\lambda
+ u_\lambda P_\lambda$. -/
theorem hasDerivAt_airyP {lam s₀ : ℝ} (hlam : 0 ≤ lam) (h : |lam| * airyOpNorm s₀ < 1) :
    HasDerivAt (airyP lam)
      (airyMQ lam s₀ + (s₀ - 2 * airyV lam s₀) • airyQ lam s₀ +
        airyU lam s₀ • airyP lam s₀) s₀ := by
  have hRd := (hasDerivAt_airyResolventOp h).clm_apply (hasDerivAt_airyDerivVec s₀)
  have hd := hRd.const_smul (Real.sqrt lam)
  refine hd.congr_deriv ?_
  have hmx := smul_airyResolventOp_airyMulXVec hlam h
  simp only [FunLike.coe_smul, Pi.smul_apply, rankOne_apply, map_add, map_smul, smul_add, smul_smul]
  have hmul : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam
  have hterm1 : (Real.sqrt lam * (-lam * ⟪airyResolventOp lam s₀ (airyVec s₀),
      airyDerivVec s₀⟫_ℝ)) • airyResolventOp lam s₀ (airyVec s₀) =
      -(airyV lam s₀) • airyQ lam s₀ := by
    rw [airyV_def, airyQ_def, smul_smul, real_inner_smul_right,
      real_inner_comm (airyDerivVec s₀) (airyResolventOp lam s₀ (airyVec s₀))]
    congr 1
    linear_combination (Real.sqrt lam * ⟪airyDerivVec s₀, airyResolventOp lam s₀ (airyVec s₀)⟫_ℝ) *
      hmul
  have hterm2 : (Real.sqrt lam * s₀) • airyResolventOp lam s₀ (airyVec s₀) =
      s₀ • airyQ lam s₀ := by
    rw [airyQ_def, smul_smul, mul_comm]
  rw [hterm1, hmx, hterm2, neg_smul, sub_smul, two_mul, add_smul]
  abel

/-- Conjugate scalar ODE $\frac{d}{ds} p_\lambda = (s - 2 v_\lambda) q_\lambda
+ u_\lambda p_\lambda$. -/
theorem hasDerivAt_airyp {lam s₀ : ℝ} (hlam : 0 ≤ lam) (h : |lam| * airyOpNorm s₀ < 1) :
    HasDerivAt (airyp lam)
      ((s₀ - 2 * airyV lam s₀) * airyq lam s₀ + airyU lam s₀ * airyp lam s₀) s₀ := by
  have hcd2 : ContDiff ℝ (1 + 1 : WithTop ℕ∞) Real.airyAi :=
    Real.contDiff_airyAi.of_le (WithTop.coe_le_coe.mpr le_top)
  have hcd1 : ContDiff ℝ 1 (deriv Real.airyAi) := (contDiff_succ_iff_deriv.mp hcd2).2.2
  have hdAi : HasDerivAt (deriv Real.airyAi) (s₀ * Real.airyAi s₀) s₀ := by
    have h1 := (hcd1.differentiable (by norm_num) s₀).hasDerivAt
    rwa [Real.deriv_deriv_airyAi] at h1
  have hin := (hasDerivAt_airyBVec s₀).inner ℝ (hasDerivAt_airyP hlam h)
  have hd := (hdAi.const_mul (Real.sqrt lam)).add (hin.const_mul lam)
  refine hd.congr_deriv ?_
  have hbm := inner_airyBVec_mulX s₀ (coeFn_airyMQ h)
  have hmul : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam
  have hu : lam * ⟪airyVec s₀, airyQ lam s₀⟫_ℝ = Real.sqrt lam * airyU lam s₀ := by
    rw [airyU_def]; linear_combination -⟪airyVec s₀, airyQ lam s₀⟫_ℝ * hmul
  have hv1 : lam * ⟪airyDerivVec s₀, airyQ lam s₀⟫_ℝ = Real.sqrt lam * airyV lam s₀ := by
    rw [airyV_def]; linear_combination -⟪airyDerivVec s₀, airyQ lam s₀⟫_ℝ * hmul
  have hv2 : lam * ⟪airyVec s₀, airyP lam s₀⟫_ℝ = Real.sqrt lam * airyV lam s₀ := by
    rw [airyV_eq_inner_airyP h]; linear_combination -⟪airyVec s₀, airyP lam s₀⟫_ℝ * hmul
  rw [airyq_def, airyp_def]
  simp only [inner_add_right, real_inner_smul_right, real_inner_smul_left, hbm]
  linear_combination deriv Real.airyAi s₀ * hu - Real.airyAi s₀ * hv1 - Real.airyAi s₀ * hv2

/-! ### 1D Hankel integration by parts and the first integral `u² - 2 v = q²` -/

private def hankelEval (s : ℝ) (v : AirySpace) (x : ℝ) : ℝ :=
  ∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y + s) * v y

private def hankelDerivEval (s : ℝ) (v : AirySpace) (x : ℝ) : ℝ :=
  ∫ y in Set.Ioi (0 : ℝ), deriv Real.airyAi (x + y + s) * v y

private lemma abs_integral_exp_mul_airyspace_le {c : ℝ} (hc : 0 < c) (v : AirySpace) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-c * y) * |v y| ≤
      ‖(memLp_exp_neg_Ioi hc).toLp (fun y : ℝ ↦ Real.exp (-c * y))‖ * ‖v‖ := by
  let e : AirySpace := (memLp_exp_neg_Ioi hc).toLp (fun y : ℝ ↦ Real.exp (-c * y))
  let va : AirySpace := (Lp.memLp v).abs.toLp |⇑v|
  have hva_norm : ‖va‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp v).abs.coeFn_toLp] with y hy
    change ⟪va y, va y⟫_ℝ = ⟪v y, v y⟫_ℝ
    dsimp only [va]
    rw [hy, Pi.abs_apply, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial,
      ← sq, ← sq, sq_abs]
  have hint_eq : (∫ y in Set.Ioi (0 : ℝ), Real.exp (-c * y) * |v y|) = ⟪e, va⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_exp_neg_Ioi hc).coeFn_toLp, (Lp.memLp v).abs.coeFn_toLp] with y he hv
    dsimp only [e, va]
    rw [he, hv, Pi.abs_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hint_eq, ← hva_norm]
  exact (le_abs_self _).trans (abs_real_inner_le_norm e va)

private lemma abs_hankel_integral_le {f : ℝ → ℝ} (hf_cont : Continuous f) (s : ℝ) (v : AirySpace)
    {c C₀ : ℝ} (hc : 0 < c) (hC₀ : 0 ≤ C₀) (hf : ∀ x : ℝ, |f x| ≤ C₀ * Real.exp (-c * x)) :
    ∃ C ≥ 0, ∀ x : ℝ, |∫ y in Set.Ioi (0 : ℝ), f (x + y + s) * v y| ≤ C * Real.exp (-c * x) := by
  let e : AirySpace := (memLp_exp_neg_Ioi hc).toLp (fun y : ℝ ↦ Real.exp (-c * y))
  refine ⟨C₀ * Real.exp (-c * s) * (‖e‖ * ‖v‖), by positivity, fun x ↦ ?_⟩
  have hdom : Integrable (fun y : ℝ ↦ (C₀ * Real.exp (-c * (x + s))) *
      (Real.exp (-c * y) * |v y|)) airyPosMeasure :=
    ((memLp_exp_neg_Ioi hc).integrable_mul (Lp.memLp v).abs).const_mul _
  have hpt : ∀ y : ℝ, |f (x + y + s) * v y| ≤
      (C₀ * Real.exp (-c * (x + s))) * (Real.exp (-c * y) * |v y|) := fun y ↦ by
    rw [abs_mul]
    calc |f (x + y + s)| * |v y|
        ≤ (C₀ * Real.exp (-c * (x + y + s))) * |v y| :=
          mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)
      _ = (C₀ * Real.exp (-c * (x + s))) * (Real.exp (-c * y) * |v y|) := by
          rw [show -c * (x + y + s) = -c * (x + s) + -c * y by ring, Real.exp_add]; ring
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ f (x + y + s) * v y) airyPosMeasure :=
    (hf_cont.comp ((continuous_const.add continuous_id).add continuous_const)).aestronglyMeasurable
      |>.mul (Lp.aestronglyMeasurable v)
  have hint : Integrable (fun y : ℝ ↦ f (x + y + s) * v y) airyPosMeasure :=
    hdom.mono' hmeas (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hpt y)
  calc |∫ y in Set.Ioi (0 : ℝ), f (x + y + s) * v y|
      ≤ ∫ y in Set.Ioi (0 : ℝ), |f (x + y + s) * v y| := abs_integral_le_integral_abs
    _ ≤ ∫ y in Set.Ioi (0 : ℝ), (C₀ * Real.exp (-c * (x + s))) *
          (Real.exp (-c * y) * |v y|) := integral_mono_ae hint.abs hdom (.of_forall hpt)
    _ = C₀ * Real.exp (-c * (x + s)) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-c * y) * |v y| :=
        integral_const_mul _ _
    _ ≤ C₀ * Real.exp (-c * (x + s)) * (‖e‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (abs_integral_exp_mul_airyspace_le hc v) (by positivity)
    _ = C₀ * Real.exp (-c * s) * (‖e‖ * ‖v‖) * Real.exp (-c * x) := by
        rw [show -c * (x + s) = -c * s + -c * x by ring, Real.exp_add]; ring

private lemma abs_hankelEval_le (s : ℝ) (v : AirySpace) {c : ℝ} (hc : 0 < c) :
    ∃ C ≥ 0, ∀ x : ℝ, |hankelEval s v x| ≤ C * Real.exp (-c * x) := by
  obtain ⟨C₀, hC₀, hAi⟩ := exists_abs_real_airyAi_le_exp hc
  exact abs_hankel_integral_le Real.contDiff_airyAi.continuous s v hc hC₀.le hAi

private lemma abs_hankelDerivEval_le (s : ℝ) (v : AirySpace) {c : ℝ} (hc : 0 < c) :
    ∃ C ≥ 0, ∀ x : ℝ, |hankelDerivEval s v x| ≤ C * Real.exp (-c * x) := by
  obtain ⟨C₁, hC₁, hdAi⟩ := exists_abs_deriv_real_airyAi_le_exp hc
  exact abs_hankel_integral_le (Real.contDiff_airyAi.continuous_deriv (by norm_num)) s v hc
    hC₁.le hdAi

private lemma abs_deriv_airyAi_mul_le_of_mem_ball {s x₀ x y C₁ : ℝ} {v : AirySpace}
    (hC₁ : 0 ≤ C₁) (hdAi : ∀ z : ℝ, |deriv Real.airyAi z| ≤ C₁ * Real.exp (-1 * z))
    (hx : x ∈ Metric.ball x₀ 1) :
    ‖deriv Real.airyAi (x + y + s) * v y‖ ≤
      (C₁ * Real.exp (-1 * (x₀ - 1 + s))) * (Real.exp (-1 * y) * |v y|) := by
  have hx_ge : x₀ - 1 ≤ x := by
    have := abs_lt.mp (by rwa [Metric.mem_ball, Real.dist_eq] at hx)
    linarith
  rw [Real.norm_eq_abs, abs_mul]
  calc |deriv Real.airyAi (x + y + s)| * |v y|
      ≤ (C₁ * Real.exp (-1 * (x + y + s))) * |v y| :=
        mul_le_mul_of_nonneg_right (hdAi _) (abs_nonneg _)
    _ = C₁ * Real.exp (-1 * (x + s)) * (Real.exp (-1 * y) * |v y|) := by
        rw [show -1 * (x + y + s) = -1 * (x + s) + -1 * y by ring, Real.exp_add]; ring
    _ ≤ (C₁ * Real.exp (-1 * (x₀ - 1 + s))) * (Real.exp (-1 * y) * |v y|) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC₁) (by positivity)

private lemma continuous_hankelDerivEval (s : ℝ) (v : AirySpace) :
    Continuous (hankelDerivEval s v) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨C₁, hC₁, hdAi⟩ := exists_abs_deriv_real_airyAi_le_exp zero_lt_one
  let bound : ℝ → ℝ := fun y ↦ (C₁ * Real.exp (-1 * (x₀ - 1 + s))) * (Real.exp (-1 * y) * |v y|)
  have hbound_int : Integrable bound airyPosMeasure :=
    ((memLp_exp_neg_Ioi zero_lt_one).integrable_mul (Lp.memLp v).abs).const_mul _
  refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · refine .of_forall fun x ↦ ?_
    exact ((Real.contDiff_airyAi.continuous_deriv (by norm_num)).comp
      ((continuous_const.add continuous_id).add continuous_const)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable v)
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    exact .of_forall fun y ↦ abs_deriv_airyAi_mul_le_of_mem_ball hC₁.le hdAi hx
  · refine .of_forall fun y ↦ ?_
    exact (((Real.contDiff_airyAi.continuous_deriv (by norm_num)).comp
      ((continuous_id.add continuous_const).add continuous_const)).continuousAt).mul
      continuousAt_const

private lemma hasDerivAt_hankelEval (s : ℝ) (v : AirySpace) (x₀ : ℝ) :
    HasDerivAt (hankelEval s v) (hankelDerivEval s v x₀) x₀ := by
  obtain ⟨C₀, hC₀, hAi⟩ := exists_abs_real_airyAi_le_exp zero_lt_one
  obtain ⟨C₁, hC₁, hdAi⟩ := exists_abs_deriv_real_airyAi_le_exp zero_lt_one
  let bound : ℝ → ℝ := fun y ↦ (C₁ * Real.exp (-1 * (x₀ - 1 + s))) * (Real.exp (-1 * y) * |v y|)
  have hbound_int : Integrable bound airyPosMeasure :=
    ((memLp_exp_neg_Ioi zero_lt_one).integrable_mul (Lp.memLp v).abs).const_mul _
  have hmeas_F : ∀ x : ℝ, AEStronglyMeasurable (fun y : ℝ ↦ Real.airyAi (x + y + s) * v y)
      airyPosMeasure := fun x ↦
    (Real.contDiff_airyAi.continuous.comp
      ((continuous_const.add continuous_id).add continuous_const)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable v)
  have hmeas_F' : AEStronglyMeasurable (fun y : ℝ ↦ deriv Real.airyAi (x₀ + y + s) * v y)
      airyPosMeasure :=
    ((Real.contDiff_airyAi.continuous_deriv (by norm_num)).comp
      ((continuous_const.add continuous_id).add continuous_const)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable v)
  have hF_int : Integrable (fun y : ℝ ↦ Real.airyAi (x₀ + y + s) * v y) airyPosMeasure := by
    have hdom0 : Integrable (fun y : ℝ ↦ (C₀ * Real.exp (-1 * (x₀ + s))) *
        (Real.exp (-1 * y) * |v y|)) airyPosMeasure :=
      ((memLp_exp_neg_Ioi zero_lt_one).integrable_mul (Lp.memLp v).abs).const_mul _
    refine hdom0.mono' (hmeas_F x₀) (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |Real.airyAi (x₀ + y + s)| * |v y|
        ≤ (C₀ * Real.exp (-1 * (x₀ + y + s))) * |v y| :=
          mul_le_mul_of_nonneg_right (hAi _) (abs_nonneg _)
      _ = (C₀ * Real.exp (-1 * (x₀ + s))) * (Real.exp (-1 * y) * |v y|) := by
          rw [show -1 * (x₀ + y + s) = -1 * (x₀ + s) + -1 * y by ring, Real.exp_add]; ring
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x y ↦ Real.airyAi (x + y + s) * v y)
    (F' := fun x y ↦ deriv Real.airyAi (x + y + s) * v y)
    (bound := bound)
    (Metric.ball_mem_nhds x₀ zero_lt_one) (.of_forall hmeas_F) hF_int hmeas_F'
    (.of_forall fun y x hx ↦
      abs_deriv_airyAi_mul_le_of_mem_ball (s := s) (y := y) (v := v) hC₁.le hdAi hx)
    hbound_int
    (.of_forall fun y x _ ↦ by
      have hAi_d : HasDerivAt (fun t : ℝ ↦ Real.airyAi (t + y + s))
          (deriv Real.airyAi (x + y + s)) x := by
        have h1 := ((Real.contDiff_airyAi.differentiable (by norm_num) (x + y + s)).hasDerivAt).comp
          x (((hasDerivAt_id x).add_const y).add_const s)
        simpa only [Function.comp_def, id_eq, mul_one] using h1
      exact hAi_d.mul_const (v y))
  exact hres.2

private lemma memLp_hankelDerivEval (s : ℝ) (v : AirySpace) :
    MemLp (hankelDerivEval s v) 2 airyPosMeasure := by
  obtain ⟨C, _, hbd⟩ := abs_hankelDerivEval_le s v zero_lt_one
  exact memLp_of_abs_le_exp_Ioi (continuous_hankelDerivEval s v).aestronglyMeasurable
    zero_lt_one (fun x _ ↦ hbd x)

private lemma integrableOn_shift_mul_of_exp_bound {f g : ℝ → ℝ} (s x : ℝ) {Cf Cg : ℝ}
    (hCf : 0 ≤ Cf)
    (hf_cont : Continuous f) (hg_meas : AEStronglyMeasurable g airyPosMeasure)
    (hf_bd : ∀ z : ℝ, |f z| ≤ Cf * Real.exp (-1 * z))
    (hg_bd : ∀ y ≥ 0, |g y| ≤ Cg * Real.exp (-1 * y)) :
    IntegrableOn (fun y : ℝ ↦ f (x + y + s) * g y) (Set.Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ f (x + y + s) * g y) airyPosMeasure :=
    (hf_cont.comp ((continuous_const.add continuous_id).add continuous_const)).aestronglyMeasurable
      |>.mul hg_meas
  refine ((integrableOn_exp_mul_Ioi (by norm_num : -(2 : ℝ) < 0) 0).const_mul
    (Cf * Cg * Real.exp (-1 * (x + s)))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : 0 ≤ y := (Set.mem_Ioi.mp hy).le
  rw [Real.norm_eq_abs, abs_mul]
  calc |f (x + y + s)| * |g y|
      ≤ (Cf * Real.exp (-1 * (x + y + s))) * (Cg * Real.exp (-1 * y)) :=
        mul_le_mul (hf_bd _) (hg_bd y hy0) (abs_nonneg _) (by positivity)
    _ = (Cf * Cg * Real.exp (-1 * (x + s))) * Real.exp (-(2 : ℝ) * y) := by
        rw [show Cf * Real.exp (-1 * (x + y + s)) * (Cg * Real.exp (-1 * y)) =
          Cf * Cg * (Real.exp (-1 * (x + y + s)) * Real.exp (-1 * y)) by ring,
          ← Real.exp_add, show -1 * (x + y + s) + -1 * y = -1 * (x + s) + -(2 : ℝ) * y by ring,
          Real.exp_add]; ring

private lemma hankel_ibp_identity (s x : ℝ) {g g' : ℝ → ℝ}
    (hg_deriv : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' y) y)
    (hg'_cont : Continuous g')
    {C C' : ℝ}
    (hg_bd : ∀ y ≥ 0, |g y| ≤ C * Real.exp (-1 * y))
    (hg'_bd : ∀ y ≥ 0, |g' y| ≤ C' * Real.exp (-1 * y)) :
    ∫ y in Set.Ioi (0 : ℝ), deriv Real.airyAi (x + y + s) * g y =
      -Real.airyAi (x + s) * g 0 -
        ∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y + s) * g' y := by
  obtain ⟨C₀, hC₀, hAi⟩ := exists_abs_real_airyAi_le_exp zero_lt_one
  obtain ⟨C₁, hC₁, hdAi⟩ := exists_abs_deriv_real_airyAi_le_exp zero_lt_one
  have hg_cont : ContinuousOn g (Set.Ici 0) := fun y hy ↦
    (hg_deriv y hy).continuousAt.continuousWithinAt
  have h1_int : IntegrableOn (fun y : ℝ ↦ deriv Real.airyAi (x + y + s) * g y)
      (Set.Ioi 0) volume :=
    integrableOn_shift_mul_of_exp_bound s x hC₁.le
      (Real.contDiff_airyAi.continuous_deriv (by norm_num))
      ((hg_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) hdAi hg_bd
  have h2_int : IntegrableOn (fun y : ℝ ↦ Real.airyAi (x + y + s) * g' y)
      (Set.Ioi 0) volume :=
    integrableOn_shift_mul_of_exp_bound s x hC₀.le Real.contDiff_airyAi.continuous
      hg'_cont.aestronglyMeasurable hAi hg'_bd
  have hderiv_prod : ∀ y ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ Real.airyAi (x + t + s) * g t)
        (deriv Real.airyAi (x + y + s) * g y + Real.airyAi (x + y + s) * g' y) y := fun y hy ↦ by
    have hAi_d : HasDerivAt (fun t : ℝ ↦ Real.airyAi (x + t + s))
        (deriv Real.airyAi (x + y + s)) y := by
      have h1 := ((Real.contDiff_airyAi.differentiable (by norm_num) (x + y + s)).hasDerivAt).comp
        y (((hasDerivAt_id y).const_add x).add_const s)
      simpa only [Function.comp_def, id_eq, mul_one] using h1
    exact hAi_d.mul (hg_deriv y hy)
  have hlim : Tendsto (fun y : ℝ ↦ Real.airyAi (x + y + s) * g y) atTop (𝓝 0) := by
    have hbd_lim : Tendsto (fun y : ℝ ↦ (C₀ * C * Real.exp (-1 * (x + s))) * Real.exp (-2 * y))
        atTop (𝓝 0) := by
      have h2 := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
      simpa only [Function.comp_def, id_eq, mul_zero] using
        h2.const_mul (C₀ * C * Real.exp (-1 * (x + s)))
    refine squeeze_zero_norm' ?_ hbd_lim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    calc |Real.airyAi (x + y + s)| * |g y|
        ≤ (C₀ * Real.exp (-1 * (x + y + s))) * (C * Real.exp (-1 * y)) :=
          mul_le_mul (hAi _) (hg_bd y hy) (abs_nonneg _) (by positivity)
      _ = (C₀ * C * Real.exp (-1 * (x + s))) * Real.exp (-2 * y) := by
          rw [show C₀ * Real.exp (-1 * (x + y + s)) * (C * Real.exp (-1 * y)) =
            C₀ * C * (Real.exp (-1 * (x + y + s)) * Real.exp (-1 * y)) by ring,
            ← Real.exp_add, show -1 * (x + y + s) + -1 * y = -1 * (x + s) + -2 * y by ring,
            Real.exp_add]; ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv_prod (h1_int.add h2_int) hlim
  rw [integral_add h1_int h2_int, add_zero] at hftc
  linarith

private lemma abs_airy_lincomb_le {lam s C₁ Ch : ℝ} {f h : ℝ → ℝ}
    (hf : ∀ z : ℝ, |f z| ≤ C₁ * Real.exp (-1 * z))
    (hh : ∀ y : ℝ, |h y| ≤ Ch * Real.exp (-1 * y)) (y : ℝ) :
    |Real.sqrt lam * f (y + s) + lam * h y| ≤
      (Real.sqrt lam * C₁ * Real.exp (-1 * s) + |lam| * Ch) * Real.exp (-1 * y) := by
  calc |Real.sqrt lam * f (y + s) + lam * h y|
      ≤ |Real.sqrt lam * f (y + s)| + |lam * h y| := abs_add_le _ _
    _ = Real.sqrt lam * |f (y + s)| + |lam| * |h y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ Real.sqrt lam * (C₁ * Real.exp (-1 * (y + s))) + |lam| * (Ch * Real.exp (-1 * y)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hf _) (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left (hh y) (abs_nonneg _))
    _ = (Real.sqrt lam * C₁ * Real.exp (-1 * s) + |lam| * Ch) * Real.exp (-1 * y) := by
        rw [show -1 * (y + s) = -1 * s + -1 * y by ring, Real.exp_add]; ring

/-- First-integral identity $u_\lambda(s)^2 - 2 v_\lambda(s) = q_\lambda(s)^2$ on the resolvent
domain for `0 ≤ lam`. -/
theorem airyU_sq_sub_two_mul_airyV {lam s : ℝ} (hlam : 0 ≤ lam)
    (h : |lam| * airyOpNorm s < 1) :
    airyU lam s ^ 2 - 2 * airyV lam s = airyq lam s ^ 2 := by
  let Q : AirySpace := airyQ lam s
  let f : AirySpace := airyHankelOp s Q
  let f_fun : ℝ → ℝ := hankelEval s Q
  let f'_fun : ℝ → ℝ := hankelDerivEval s Q
  let Q_fun : ℝ → ℝ := fun x ↦ Real.sqrt lam * Real.airyAi (x + s) + lam * hankelEval s f x
  let Q'_fun : ℝ → ℝ :=
    fun x ↦ Real.sqrt lam * deriv Real.airyAi (x + s) + lam * hankelDerivEval s f x
  have hf_ae : f =ᵐ[airyPosMeasure] f_fun := by
    filter_upwards [coeFn_airyHankelOp s Q] with x hx
    exact hx
  have hQ_eq : Q = Real.sqrt lam • airyVec s + lam • airyHankelOp s f := by
    have h1 := airyQ_eq_add_shifted h
    rw [airyShiftedOp_eq_comp] at h1
    exact h1
  have hQ_ae : Q =ᵐ[airyPosMeasure] Q_fun := by
    filter_upwards [show Q =ᵐ[airyPosMeasure] ↑(Real.sqrt lam • airyVec s + lam • airyHankelOp s f)
        by rw [← hQ_eq],
      Lp.coeFn_add (Real.sqrt lam • airyVec s) (lam • airyHankelOp s f),
      Lp.coeFn_smul (Real.sqrt lam) (airyVec s),
      Lp.coeFn_smul lam (airyHankelOp s f),
      coeFn_airyVec s, coeFn_airyHankelOp s f] with x hx hadd hs1 hs2 ha hBf
    rw [hx, hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ha, hBf]
    rfl
  have hf0 : f_fun 0 = ⟪airyVec s, Q⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_airyVec s] with y hy
    rw [hy, zero_add, RCLike.inner_apply, conj_trivial, mul_comm]
  have hQ0 : Q_fun 0 = airyq lam s := by
    rw [airyq_def]
    dsimp only [Q_fun, hankelEval]
    rw [zero_add]
    congr 2
    have hinner : (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (0 + y + s) * f y) =
        ⟪airyVec s, f⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_airyVec s] with y hy
      rw [hy, zero_add, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner]
    have hadj : ContinuousLinearMap.adjoint (airyHankelOp s) = airyHankelOp s :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_airyHankelOp s)
    dsimp only [f]
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj, airyHankelOp_airyVec s]
  obtain ⟨Cf, _, hf_bd⟩ := abs_hankelEval_le s Q zero_lt_one
  obtain ⟨Cf', _, hf'_bd⟩ := abs_hankelDerivEval_le s Q zero_lt_one
  obtain ⟨C₀, _, hAi⟩ := exists_abs_real_airyAi_le_exp zero_lt_one
  obtain ⟨C₁, _, hdAi⟩ := exists_abs_deriv_real_airyAi_le_exp zero_lt_one
  obtain ⟨Ch, _, hh_bd⟩ := abs_hankelEval_le s f zero_lt_one
  obtain ⟨Ch', _, hh'_bd⟩ := abs_hankelDerivEval_le s f zero_lt_one
  have hQ_bd : ∀ y ≥ 0,
      |Q_fun y| ≤ (Real.sqrt lam * C₀ * Real.exp (-1 * s) + |lam| * Ch) * Real.exp (-1 * y) :=
    fun y _ ↦ abs_airy_lincomb_le hAi hh_bd y
  have hQ'_bd : ∀ y ≥ 0,
      |Q'_fun y| ≤ (Real.sqrt lam * C₁ * Real.exp (-1 * s) + |lam| * Ch') * Real.exp (-1 * y) :=
    fun y _ ↦ abs_airy_lincomb_le hdAi hh'_bd y
  have hQ'_cont : Continuous Q'_fun :=
    (continuous_const.mul ((Real.contDiff_airyAi.continuous_deriv (by norm_num)).comp
      (continuous_id.add continuous_const))).add
      (continuous_const.mul (continuous_hankelDerivEval s f))
  have hQ_deriv : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt Q_fun (Q'_fun y) y := fun y _ ↦ by
    have hAi_d : HasDerivAt (fun t : ℝ ↦ Real.airyAi (t + s)) (deriv Real.airyAi (y + s)) y := by
      have h1 := ((Real.contDiff_airyAi.differentiable (by norm_num) (y + s)).hasDerivAt).comp
        y ((hasDerivAt_id y).add_const s)
      simpa only [Function.comp_def, id_eq, mul_one] using h1
    exact (hAi_d.const_mul (Real.sqrt lam)).add ((hasDerivAt_hankelEval s f y).const_mul lam)
  have hQ'_memLp : MemLp Q'_fun 2 airyPosMeasure :=
    memLp_of_abs_le_exp_Ioi hQ'_cont.aestronglyMeasurable zero_lt_one (fun y hy ↦ hQ'_bd y hy.le)
  let f'_vec : AirySpace := (memLp_hankelDerivEval s Q).toLp f'_fun
  let Q'_vec : AirySpace := hQ'_memLp.toLp Q'_fun
  have hf'_eq : f'_vec = -(airyq lam s) • airyVec s - airyHankelOp s Q'_vec := by
    refine Lp.ext ?_
    filter_upwards [(memLp_hankelDerivEval s Q).coeFn_toLp,
      Lp.coeFn_sub (-(airyq lam s) • airyVec s) (airyHankelOp s Q'_vec),
      Lp.coeFn_smul (-(airyq lam s)) (airyVec s),
      coeFn_airyVec s, coeFn_airyHankelOp s Q'_vec] with x hx hsub hsm ha hBQ'
    rw [hx, hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, ha, hBQ']
    have h1 : hankelDerivEval s Q x =
        ∫ y in Set.Ioi (0 : ℝ), deriv Real.airyAi (x + y + s) * Q_fun y := by
      refine integral_congr_ae ?_
      filter_upwards [hQ_ae] with y hy
      rw [hy]
    have hibp := hankel_ibp_identity s x hQ_deriv hQ'_cont hQ_bd hQ'_bd
    have h2 : (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y + s) * Q'_fun y) =
        ∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y + s) * Q'_vec y := by
      refine integral_congr_ae ?_
      filter_upwards [hQ'_memLp.coeFn_toLp] with y hy
      rw [hy]
    rw [h1, hibp, hQ0, h2]; ring
  have hQ'_vec_eq : Q'_vec =
      airyP lam s - airyU lam s • Q + (lam * airyq lam s) • airyResolventOp lam s (airyBVec s) := by
    have hQ'_raw : Q'_vec = Real.sqrt lam • airyDerivVec s -
        (lam * ⟪airyVec s, Q⟫_ℝ) • airyVec s - lam • airyHankelOp s f'_vec := by
      refine Lp.ext ?_
      filter_upwards [hQ'_memLp.coeFn_toLp,
        Lp.coeFn_sub (Real.sqrt lam • airyDerivVec s - (lam * ⟪airyVec s, Q⟫_ℝ) • airyVec s)
          (lam • airyHankelOp s f'_vec),
        Lp.coeFn_sub (Real.sqrt lam • airyDerivVec s) ((lam * ⟪airyVec s, Q⟫_ℝ) • airyVec s),
        Lp.coeFn_smul (Real.sqrt lam) (airyDerivVec s),
        Lp.coeFn_smul (lam * ⟪airyVec s, Q⟫_ℝ) (airyVec s),
        Lp.coeFn_smul lam (airyHankelOp s f'_vec),
        coeFn_airyDerivVec s, coeFn_airyVec s, coeFn_airyHankelOp s f'_vec]
        with x hx hsub1 hsub2 hs1 hs2 hs3 hda ha hBf'
      rw [hx, hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hs1, hs2, hs3, Pi.smul_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, hda, ha, hBf']
      dsimp only [Q'_fun]
      have h1 : hankelDerivEval s f x =
          ∫ y in Set.Ioi (0 : ℝ), deriv Real.airyAi (x + y + s) * hankelEval s Q y := by
        refine integral_congr_ae ?_
        filter_upwards [hf_ae] with y hy
        rw [hy]
      have hibp := hankel_ibp_identity s x (fun y _ ↦ hasDerivAt_hankelEval s Q y)
        (continuous_hankelDerivEval s Q) (fun y _ ↦ hf_bd y) (fun y _ ↦ hf'_bd y)
      have h2 : (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y + s) * hankelDerivEval s Q y) =
          ∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y + s) * f'_vec y := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_hankelDerivEval s Q).coeFn_toLp] with y hy
        rw [hy]
      have hf0' : hankelEval s Q 0 = ⟪airyVec s, Q⟫_ℝ := hf0
      rw [h1, hibp, hf0', h2]; ring
    have hone : (1 - lam • airyShiftedOp s) Q'_vec =
        Real.sqrt lam • airyDerivVec s - (lam * ⟪airyVec s, Q⟫_ℝ) • airyVec s +
          (lam * airyq lam s) • airyBVec s := by
      change Q'_vec - lam • airyShiftedOp s Q'_vec = _
      have hBB : airyHankelOp s (airyHankelOp s Q'_vec) = airyShiftedOp s Q'_vec := by
        rw [airyShiftedOp_eq_comp]; rfl
      nth_rw 1 [hQ'_raw]
      rw [hf'_eq, map_sub, map_smul, airyHankelOp_airyVec s, hBB, smul_sub, smul_smul]
      simp only [neg_smul, mul_neg]
      abel
    have hR := congrArg (fun T : AirySpace →L[ℝ] AirySpace ↦ T Q'_vec)
      (airyResolventOp_mul_one_sub h)
    change airyResolventOp lam s ((1 - lam • airyShiftedOp s) Q'_vec) = Q'_vec at hR
    rw [hone, map_add, map_sub, map_smul, map_smul, map_smul] at hR
    have hmul : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam
    have hterm : (lam * ⟪airyVec s, Q⟫_ℝ) • airyResolventOp lam s (airyVec s) =
        airyU lam s • Q := by
      rw [airyU_def]
      dsimp only [Q]
      nth_rw 3 [airyQ_def]
      rw [smul_smul]
      congr 1
      linear_combination -⟪airyVec s, airyQ lam s⟫_ℝ * hmul
    rw [← airyP_def, hterm] at hR
    exact hR.symm
  have hibp0 := hankel_ibp_identity s 0 hQ_deriv hQ'_cont hQ_bd hQ'_bd
  have hin_lhs : ⟪airyDerivVec s, Q⟫_ℝ =
      ∫ y in Set.Ioi (0 : ℝ), deriv Real.airyAi (0 + y + s) * Q_fun y := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_airyDerivVec s, hQ_ae] with y hda hq
    rw [hda, hq, zero_add, RCLike.inner_apply, conj_trivial, mul_comm]
  have hin_rhs : ⟪airyVec s, Q'_vec⟫_ℝ =
      ∫ y in Set.Ioi (0 : ℝ), Real.airyAi (0 + y + s) * Q'_fun y := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_airyVec s, hQ'_memLp.coeFn_toLp] with y ha hq'
    rw [ha, hq', zero_add, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← hin_lhs, ← hin_rhs, zero_add, hQ0] at hibp0
  have hadjR : ContinuousLinearMap.adjoint (airyResolventOp lam s) = airyResolventOp lam s :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_airyResolventOp h)
  have hRb : Real.sqrt lam * ⟪airyVec s, airyResolventOp lam s (airyBVec s)⟫_ℝ =
      ⟪airyBVec s, Q⟫_ℝ := by
    dsimp only [Q]
    rw [airyQ_def, real_inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left, hadjR,
      real_inner_comm]
  have hv2 := airyV_eq_inner_airyP h
  have hstep3 : airyV lam s = -(Real.sqrt lam * Real.airyAi s) * airyq lam s -
      Real.sqrt lam * ⟪airyVec s, Q'_vec⟫_ℝ := by
    rw [airyV_def]
    dsimp only [Q] at hibp0
    rw [hibp0]; ring
  rw [hQ'_vec_eq, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    at hstep3
  have hstep3' : airyV lam s = -(Real.sqrt lam * Real.airyAi s) * airyq lam s -
      (airyV lam s - airyU lam s ^ 2 + airyq lam s * (lam * ⟪airyBVec s, Q⟫_ℝ)) := by
    nth_rw 1 [hstep3]
    rw [hv2, airyU_def]
    dsimp only [Q] at hRb ⊢
    linear_combination -(lam * airyq lam s) * hRb
  rw [airyq_def] at hstep3' ⊢
  dsimp only [Q] at hstep3'
  nlinarith

/-! ### Painlevé II differential equation and `C²` regularity -/

/-- Exact ODE $\frac{d}{ds} u_\lambda = -q_\lambda^2$ on the resolvent domain for `0 ≤ lam`. -/
theorem hasDerivAt_airyU_eq_neg_sq {lam s₀ : ℝ} (hlam : 0 ≤ lam)
    (h : |lam| * airyOpNorm s₀ < 1) :
    HasDerivAt (airyU lam) (-(airyq lam s₀) ^ 2) s₀ := by
  refine (hasDerivAt_airyU hlam h).congr_deriv ?_
  linarith [airyU_sq_sub_two_mul_airyV hlam h]

/-- Derivative formula `deriv (airyq lam) s₀ = airyp lam s₀ - airyU lam s₀ * airyq lam s₀`. -/
theorem deriv_airyq_eq {lam s₀ : ℝ} (hlam : 0 ≤ lam) (h : |lam| * airyOpNorm s₀ < 1) :
    deriv (airyq lam) s₀ = airyp lam s₀ - airyU lam s₀ * airyq lam s₀ :=
  (hasDerivAt_airyq hlam h).deriv

/-- Painlevé II differential equation: for `0 ≤ lam` and `|lam| * airyOpNorm s₀ < 1`,
`deriv (airyq lam)` has derivative `s₀ * airyq lam s₀ + 2 * (airyq lam s₀) ^ 3` at `s₀`. -/
theorem hasDerivAt_deriv_airyq {lam s₀ : ℝ} (hlam : 0 ≤ lam) (h : |lam| * airyOpNorm s₀ < 1) :
    HasDerivAt (deriv (airyq lam)) (s₀ * airyq lam s₀ + 2 * (airyq lam s₀) ^ 3) s₀ := by
  have hev : ∀ᶠ s in 𝓝 s₀, |lam| * airyOpNorm s < 1 :=
    ((continuous_const.mul continuous_airyOpNorm).tendsto s₀).eventually (gt_mem_nhds h)
  have hcongr : deriv (airyq lam) =ᶠ[𝓝 s₀]
      fun s ↦ airyp lam s - airyU lam s * airyq lam s := by
    filter_upwards [hev] with s hs
    exact deriv_airyq_eq hlam hs
  have hd : HasDerivAt (fun s ↦ airyp lam s - airyU lam s * airyq lam s)
      (((s₀ - 2 * airyV lam s₀) * airyq lam s₀ + airyU lam s₀ * airyp lam s₀) -
        ((-(airyq lam s₀) ^ 2) * airyq lam s₀ +
          airyU lam s₀ * (airyp lam s₀ - airyU lam s₀ * airyq lam s₀))) s₀ :=
    (hasDerivAt_airyp hlam h).sub
      ((hasDerivAt_airyU_eq_neg_sq hlam h).mul (hasDerivAt_airyq hlam h))
  refine (hd.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have h2v : 2 * airyV lam s₀ = airyU lam s₀ ^ 2 - airyq lam s₀ ^ 2 := by
    linarith [airyU_sq_sub_two_mul_airyV hlam h]
  rw [h2v]
  ring

/-- Pointwise Painlevé II equation `q''(s₀) = s₀ * q(s₀) + 2 * q(s₀)³`. -/
theorem deriv_deriv_airyq_eq {lam s₀ : ℝ} (hlam : 0 ≤ lam) (h : |lam| * airyOpNorm s₀ < 1) :
    deriv (deriv (airyq lam)) s₀ = s₀ * airyq lam s₀ + 2 * (airyq lam s₀) ^ 3 :=
  (hasDerivAt_deriv_airyq hlam h).deriv

/-- Global `C²` regularity of `airyq 1` on `ℝ`. -/
theorem contDiff_airyq_one : ContDiff ℝ 2 (airyq 1) := by
  have hrad : ∀ s : ℝ, |(1 : ℝ)| * airyOpNorm s < 1 := fun s ↦ by
    rw [abs_one, one_mul]; exact airyOpNorm_lt_one s
  have hdiff1 : Differentiable ℝ (airyq 1) := fun s ↦
    (hasDerivAt_airyq zero_le_one (hrad s)).differentiableAt
  have hdiff2 : Differentiable ℝ (deriv (airyq 1)) := fun s ↦
    (hasDerivAt_deriv_airyq zero_le_one (hrad s)).differentiableAt
  have hcont2 : Continuous (deriv (deriv (airyq 1))) := by
    have heq : deriv (deriv (airyq 1)) =
        fun s : ℝ ↦ s * airyq 1 s + 2 * (airyq 1 s) ^ 3 :=
      funext fun s ↦ deriv_deriv_airyq_eq zero_le_one (hrad s)
    rw [heq]
    exact (continuous_id.mul hdiff1.continuous).add (continuous_const.mul (hdiff1.continuous.pow 3))
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hdiff1, fun h ↦ by simp at h, ?_⟩
  rw [contDiff_one_iff_deriv]
  exact ⟨hdiff2, hcont2⟩

/-! ### Quantitative right-tail Airy asymptotics and exponential decay -/

private lemma norm_sq_airyVec_eq_integral (s : ℝ) :
    ‖airyVec s‖ ^ 2 = ∫ x in Set.Ioi (0 : ℝ), Real.airyAi (x + s) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_airyVec s] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, sq]

private lemma integrable_airyAi_shift_sq (s : ℝ) :
    Integrable (fun x : ℝ ↦ Real.airyAi (x + s) ^ 2) airyPosMeasure :=
  ((Lp.memLp (airyVec s)).ae_eq (coeFn_airyVec s)).integrable_mul
    ((Lp.memLp (airyVec s)).ae_eq (coeFn_airyVec s)) |>.congr (.of_forall fun _ ↦ by simp [sq])

/-- Quantitative right-tail bound comparing `airyq lam s` to `√lam * Ai(s)` for `s ≥ 0`. -/
theorem exists_abs_airyq_sub_le :
    ∃ C > 0, ∀ {lam s : ℝ}, 0 ≤ lam → 0 ≤ s → lam * airyOpNorm s < 1 →
      |airyq lam s - Real.sqrt lam * Real.airyAi s| ≤
        Real.sqrt lam * Real.airyAi s *
          (lam * (1 - lam * airyOpNorm s)⁻¹ * C * Real.exp (-s)) := by
  obtain ⟨C₀, hC₀, hAi⟩ := exists_abs_real_airyAi_le_exp zero_lt_one
  refine ⟨C₀, hC₀, fun {lam s} hlam hs hrad ↦ ?_⟩
  have hrad_abs : |lam| * airyOpNorm s < 1 := by rwa [abs_of_nonneg hlam]
  have hnorm_sq : ‖airyVec s‖ ^ 2 ≤ Real.airyAi s * (C₀ * Real.exp (-s)) := by
    have hAi_s_pos : 0 < Real.airyAi s := real_airyAi_pos hs
    have hdom : Integrable (fun x : ℝ ↦ Real.airyAi s * (C₀ * Real.exp (-s)) * Real.exp (-1 * x))
        airyPosMeasure :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul _
    rw [norm_sq_airyVec_eq_integral]
    calc ∫ x in Set.Ioi (0 : ℝ), Real.airyAi (x + s) ^ 2
        ≤ ∫ x in Set.Ioi (0 : ℝ),
            Real.airyAi s * (C₀ * Real.exp (-s)) * Real.exp (-1 * x) := by
          refine integral_mono_ae (integrable_airyAi_shift_sq s) hdom ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 < x := Set.mem_Ioi.mp hx
          have hxs0 : 0 ≤ x + s := by linarith
          have hAi_pos : 0 < Real.airyAi (x + s) := real_airyAi_pos hxs0
          have hAi_le : Real.airyAi (x + s) ≤ Real.airyAi s :=
            (strictAntiOn_real_airyAi_Ici (Set.mem_Ici.mpr hs) (Set.mem_Ici.mpr hxs0)
              (by linarith)).le
          calc Real.airyAi (x + s) ^ 2
              = Real.airyAi (x + s) * Real.airyAi (x + s) := sq _
            _ ≤ Real.airyAi s * |Real.airyAi (x + s)| := by
                rw [abs_of_pos hAi_pos]
                exact mul_le_mul_of_nonneg_right hAi_le hAi_pos.le
            _ ≤ Real.airyAi s * (C₀ * Real.exp (-1 * (x + s))) :=
                mul_le_mul_of_nonneg_left (hAi _) hAi_s_pos.le
            _ = Real.airyAi s * (C₀ * Real.exp (-s)) * Real.exp (-1 * x) := by
                rw [show -1 * (x + s) = -s + -1 * x by ring, Real.exp_add]; ring
      _ = Real.airyAi s * (C₀ * Real.exp (-s)) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0]
          norm_num
  have hb_norm : ‖airyBVec s‖ ≤ ‖airyVec s‖ := by
    rw [← airyHankelOp_airyVec s]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (by simpa using mul_le_mul_of_nonneg_right (norm_airyHankelOp_lt_one s).le (norm_nonneg _))
  have hR_norm : ‖airyResolventOp lam s‖ ≤ (1 - lam * airyOpNorm s)⁻¹ := by
    simpa [abs_of_nonneg hlam] using norm_airyResolventOp_le hrad_abs
  rw [airyq_def, add_sub_cancel_left, airyQ_def, real_inner_smul_right, abs_mul, abs_mul,
    abs_of_nonneg hlam, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc lam * (Real.sqrt lam * |⟪airyBVec s, airyResolventOp lam s (airyVec s)⟫_ℝ|)
      ≤ lam * (Real.sqrt lam * (‖airyBVec s‖ * ‖airyResolventOp lam s (airyVec s)‖)) := by
        gcongr; exact abs_real_inner_le_norm _ _
    _ ≤ lam * (Real.sqrt lam * (‖airyVec s‖ * (‖airyResolventOp lam s‖ * ‖airyVec s‖))) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = lam * Real.sqrt lam * ‖airyResolventOp lam s‖ * ‖airyVec s‖ ^ 2 := by ring
    _ ≤ lam * Real.sqrt lam * (1 - lam * airyOpNorm s)⁻¹ *
          (Real.airyAi s * (C₀ * Real.exp (-s))) := by
        have h1 : 0 ≤ (1 - lam * airyOpNorm s)⁻¹ := by
          have : 0 < 1 - lam * airyOpNorm s := by linarith
          positivity
        gcongr
    _ = Real.sqrt lam * Real.airyAi s *
          (lam * (1 - lam * airyOpNorm s)⁻¹ * C₀ * Real.exp (-s)) := by ring

/-- Uniform right-tail positivity of `airyq lam s` for `lam ∈ (0, M]` and `s ≥ S₀`. -/
theorem exists_airyq_pos_uniform (M : ℝ) :
    ∃ S₀ ≥ (0 : ℝ), ∀ {lam s : ℝ}, 0 < lam → lam ≤ M → S₀ ≤ s →
      lam * airyOpNorm s < 1 ∧ 0 < airyq lam s := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_airyq_sub_le
  let M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have h1 : ∀ᶠ s in atTop, M' * airyOpNorm s ≤ 1 / 2 := by
    have hlim : Tendsto (fun s : ℝ ↦ M' * airyOpNorm s) atTop (𝓝 0) := by
      simpa using tendsto_airyOpNorm_atTop.const_mul M'
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with s hs
    exact hs.le
  have h2 : ∀ᶠ s in atTop, 2 * M' * C * Real.exp (-s) ≤ 1 / 2 := by
    have hlim : Tendsto (fun s : ℝ ↦ 2 * M' * C * Real.exp (-s)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (2 * M' * C)
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with s hs
    exact hs.le
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.mp (h1.and h2)
  refine ⟨max S₁ 0, le_max_right S₁ 0, fun {lam s} hlam hlamM hs ↦ ?_⟩
  have hs0 : 0 ≤ s := (le_max_right S₁ 0).trans hs
  have hs1 : S₁ ≤ s := (le_max_left S₁ 0).trans hs
  obtain ⟨hop, hexp⟩ := hS₁ s hs1
  have hlamM' : lam ≤ M' := hlamM.trans (le_max_left M 1)
  have hrad_half : lam * airyOpNorm s ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hlamM' (airyOpNorm_pos s).le).trans hop
  have hrad : lam * airyOpNorm s < 1 := by linarith
  refine ⟨hrad, ?_⟩
  have hdiff := hbd hlam.le hs0 hrad
  have hinv_le : (1 - lam * airyOpNorm s)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hfac_le : lam * (1 - lam * airyOpNorm s)⁻¹ * C * Real.exp (-s) ≤ 1 / 2 := by
    calc lam * (1 - lam * airyOpNorm s)⁻¹ * C * Real.exp (-s)
        ≤ M' * 2 * C * Real.exp (-s) := by gcongr
      _ = 2 * M' * C * Real.exp (-s) := by ring
      _ ≤ 1 / 2 := hexp
  have hmain_pos : 0 < Real.sqrt lam * Real.airyAi s :=
    mul_pos (Real.sqrt_pos.mpr hlam) (real_airyAi_pos hs0)
  have habs_le : |airyq lam s - Real.sqrt lam * Real.airyAi s| ≤
      Real.sqrt lam * Real.airyAi s * (1 / 2) :=
    hdiff.trans (mul_le_mul_of_nonneg_left hfac_le hmain_pos.le)
  have hlow := (abs_le.mp habs_le).1
  linarith

/-- Right-tail asymptotic `airyq lam s / (√lam * Ai(s)) → 1` as `s → +∞` for `0 < lam`. -/
theorem tendsto_airyq_div_sqrt_airyAi_atTop {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun s : ℝ ↦ airyq lam s / (Real.sqrt lam * Real.airyAi s)) atTop (𝓝 1) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_airyq_sub_le
  have hlim_rad : Tendsto (fun s : ℝ ↦ lam * airyOpNorm s) atTop (𝓝 0) := by
    simpa using tendsto_airyOpNorm_atTop.const_mul lam
  have hrad_ev : ∀ᶠ s in atTop, lam * airyOpNorm s ≤ 1 / 2 := by
    filter_upwards [hlim_rad.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with s hs
    exact hs.le
  have hlim_err : Tendsto (fun s : ℝ ↦ 2 * lam * C * Real.exp (-s)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (2 * lam * C)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hlim_err
  filter_upwards [eventually_ge_atTop (0 : ℝ), hrad_ev] with s hs0 hrad_half
  have hrad : lam * airyOpNorm s < 1 := by linarith
  have hmain_pos : 0 < Real.sqrt lam * Real.airyAi s :=
    mul_pos (Real.sqrt_pos.mpr hlam) (real_airyAi_pos hs0)
  have hsub_eq : airyq lam s / (Real.sqrt lam * Real.airyAi s) - 1 =
      (airyq lam s - Real.sqrt lam * Real.airyAi s) / (Real.sqrt lam * Real.airyAi s) := by
    rw [sub_div, div_self hmain_pos.ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _), hsub_eq, abs_div,
    abs_of_pos hmain_pos]
  have hdiv : |airyq lam s - Real.sqrt lam * Real.airyAi s| /
      (Real.sqrt lam * Real.airyAi s) ≤
      lam * (1 - lam * airyOpNorm s)⁻¹ * C * Real.exp (-s) :=
    (div_le_iff₀ hmain_pos).mpr
      (by rw [mul_comm _ (Real.sqrt lam * Real.airyAi s)]; exact hbd hlam.le hs0 hrad)
  have hinv_le : (1 - lam * airyOpNorm s)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  exact hdiv.trans (by
    calc lam * (1 - lam * airyOpNorm s)⁻¹ * C * Real.exp (-s)
        ≤ lam * 2 * C * Real.exp (-s) := by gcongr
      _ = 2 * lam * C * Real.exp (-s) := by ring)

/-- Airy right-tail asymptotic `airyq 1 s / (TauCeti.airyAi (s : ℂ)).re → 1` as `s → +∞`. -/
theorem tendsto_airyq_one_div_re_airyAi_atTop :
    Tendsto (fun s : ℝ ↦ airyq 1 s / (TauCeti.airyAi (s : ℂ)).re) atTop (𝓝 1) := by
  have h := tendsto_airyq_div_sqrt_airyAi_atTop zero_lt_one
  refine h.congr fun s ↦ ?_
  rw [Real.sqrt_one, one_mul, TauCeti.airyAi_ofReal, Complex.ofReal_re]

private lemma norm_sq_airyVec_le_exp {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ s : ℝ, ‖airyVec s‖ ^ 2 ≤ C * Real.exp (-(2 * c) * s) := by
  obtain ⟨C₀, hC₀, hAi⟩ := exists_abs_real_airyAi_le_exp hc
  refine ⟨C₀ ^ 2 / (2 * c), by positivity, fun s ↦ ?_⟩
  have hdom : Integrable (fun x : ℝ ↦ (C₀ ^ 2 * Real.exp (-(2 * c) * s)) *
      Real.exp (-(2 * c) * x)) airyPosMeasure :=
    (integrableOn_exp_mul_Ioi (by linarith : -(2 * c) < 0) 0).const_mul _
  rw [norm_sq_airyVec_eq_integral]
  calc ∫ x in Set.Ioi (0 : ℝ), Real.airyAi (x + s) ^ 2
      ≤ ∫ x in Set.Ioi (0 : ℝ), (C₀ ^ 2 * Real.exp (-(2 * c) * s)) *
          Real.exp (-(2 * c) * x) := by
        refine integral_mono_ae (integrable_airyAi_shift_sq s) hdom (.of_forall fun x ↦ ?_)
        dsimp only
        calc Real.airyAi (x + s) ^ 2
            = |Real.airyAi (x + s)| ^ 2 := (sq_abs _).symm
          _ ≤ (C₀ * Real.exp (-c * (x + s))) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hAi _) 2
          _ = (C₀ ^ 2 * Real.exp (-(2 * c) * s)) * Real.exp (-(2 * c) * x) := by
              rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
              congr 2; push_cast; ring
    _ = C₀ ^ 2 / (2 * c) * Real.exp (-(2 * c) * s) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(2 * c) < 0) 0]
        simp only [mul_zero, Real.exp_zero]
        ring

/-- Arbitrary-rate exponential tail bound for `airyq lam` on `[s₀, ∞)` whenever
`lam * airyOpNorm s₀ < 1`. -/
theorem exists_abs_airyq_le_exp {lam s₀ c : ℝ} (hlam : 0 ≤ lam) (h : lam * airyOpNorm s₀ < 1)
    (hc : 0 < c) :
    ∃ C ≥ 0, ∀ s ≥ s₀, |airyq lam s| ≤ C * Real.exp (-c * s) := by
  obtain ⟨C₀, hC₀, hAi⟩ := exists_abs_real_airyAi_le_exp hc
  obtain ⟨C₂, hC₂, hvec⟩ := norm_sq_airyVec_le_exp hc
  let M : ℝ := (1 - lam * airyOpNorm s₀)⁻¹
  have hM : 0 < M := inv_pos.mpr (by linarith)
  refine ⟨Real.sqrt lam * C₀ + lam * Real.sqrt lam * M * C₂ * Real.exp (-c * s₀),
    by positivity, fun s hs ↦ ?_⟩
  have hrad_le : lam * airyOpNorm s ≤ lam * airyOpNorm s₀ :=
    mul_le_mul_of_nonneg_left (strictAnti_airyOpNorm.antitone hs) hlam
  have hrad : |lam| * airyOpNorm s < 1 := by rw [abs_of_nonneg hlam]; linarith
  have hR_le : ‖airyResolventOp lam s‖ ≤ M := by
    refine (norm_airyResolventOp_le hrad).trans ?_
    rw [abs_of_nonneg hlam]
    exact inv_anti₀ (by linarith) (by linarith)
  have hb_norm : ‖airyBVec s‖ ≤ ‖airyVec s‖ := by
    rw [← airyHankelOp_airyVec s]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (by simpa using mul_le_mul_of_nonneg_right (norm_airyHankelOp_lt_one s).le (norm_nonneg _))
  have hexp_le : Real.exp (-(2 * c) * s) ≤ Real.exp (-c * s₀) * Real.exp (-c * s) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [airyq_def, airyQ_def, real_inner_smul_right]
  calc |Real.sqrt lam * Real.airyAi s +
          lam * (Real.sqrt lam * ⟪airyBVec s, airyResolventOp lam s (airyVec s)⟫_ℝ)|
      ≤ |Real.sqrt lam * Real.airyAi s| +
          |lam * (Real.sqrt lam * ⟪airyBVec s, airyResolventOp lam s (airyVec s)⟫_ℝ)| :=
        abs_add_le _ _
    _ = Real.sqrt lam * |Real.airyAi s| +
          lam * Real.sqrt lam * |⟪airyBVec s, airyResolventOp lam s (airyVec s)⟫_ℝ| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hlam, abs_of_nonneg (Real.sqrt_nonneg _),
          mul_assoc]
    _ ≤ Real.sqrt lam * (C₀ * Real.exp (-c * s)) +
          lam * Real.sqrt lam * (‖airyBVec s‖ * ‖airyResolventOp lam s (airyVec s)‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (hAi s) (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity))
    _ ≤ Real.sqrt lam * (C₀ * Real.exp (-c * s)) +
          lam * Real.sqrt lam * (M * ‖airyVec s‖ ^ 2) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
        calc ‖airyBVec s‖ * ‖airyResolventOp lam s (airyVec s)‖
            ≤ ‖airyVec s‖ * (‖airyResolventOp lam s‖ * ‖airyVec s‖) :=
              mul_le_mul hb_norm (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
                (norm_nonneg _)
          _ ≤ ‖airyVec s‖ * (M * ‖airyVec s‖) := by gcongr
          _ = M * ‖airyVec s‖ ^ 2 := by ring
    _ ≤ Real.sqrt lam * (C₀ * Real.exp (-c * s)) +
          lam * Real.sqrt lam * (M * (C₂ * (Real.exp (-c * s₀) * Real.exp (-c * s)))) := by
        gcongr
        exact (hvec s).trans (mul_le_mul_of_nonneg_left hexp_le hC₂.le)
    _ = (Real.sqrt lam * C₀ + lam * Real.sqrt lam * M * C₂ * Real.exp (-c * s₀)) *
          Real.exp (-c * s) := by ring

/-- Right-tail limit `airyq lam s → 0` as `s → +∞` for `0 ≤ lam`. -/
theorem tendsto_airyq_atTop {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (airyq lam) atTop (𝓝 0) := by
  have hlim_rad : Tendsto (fun s : ℝ ↦ lam * airyOpNorm s) atTop (𝓝 0) := by
    simpa using tendsto_airyOpNorm_atTop.const_mul lam
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (hlim_rad.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨C, _, hbd⟩ := exists_abs_airyq_le_exp hlam (hs₀ s₀ le_rfl) zero_lt_one
  have hlim_bd : Tendsto (fun s : ℝ ↦ C * Real.exp (-1 * s)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0))).const_mul C
  refine squeeze_zero_norm' ?_ hlim_bd
  filter_upwards [eventually_ge_atTop s₀] with s hs
  rw [Real.norm_eq_abs]
  exact hbd s hs

/-- Right-tail limit `airyU lam s → 0` as `s → +∞` for `0 ≤ lam`. -/
theorem tendsto_airyU_atTop {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (airyU lam) atTop (𝓝 0) := by
  obtain ⟨C₂, hC₂, hvec⟩ := norm_sq_airyVec_le_exp zero_lt_one
  have hlim_rad : Tendsto (fun s : ℝ ↦ lam * airyOpNorm s) atTop (𝓝 0) := by
    simpa using tendsto_airyOpNorm_atTop.const_mul lam
  have hrad_ev : ∀ᶠ s in atTop, lam * airyOpNorm s ≤ 1 / 2 := by
    filter_upwards [hlim_rad.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with s hs
    exact hs.le
  have hlim_bd : Tendsto (fun s : ℝ ↦ 2 * lam * C₂ * Real.exp (-(2 * 1) * s)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(2 * 1 : ℝ) < 0))).const_mul
        (2 * lam * C₂)
  refine squeeze_zero_norm' ?_ hlim_bd
  filter_upwards [hrad_ev] with s hrad_half
  have hrad : |lam| * airyOpNorm s < 1 := by rw [abs_of_nonneg hlam]; linarith
  have hR_le : ‖airyResolventOp lam s‖ ≤ 2 := by
    refine (norm_airyResolventOp_le hrad).trans ?_
    rw [abs_of_nonneg hlam, inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  rw [Real.norm_eq_abs, airyU_eq_mul_inner hlam, abs_mul, abs_of_nonneg hlam]
  calc lam * |⟪airyVec s, airyResolventOp lam s (airyVec s)⟫_ℝ|
      ≤ lam * (‖airyVec s‖ * ‖airyResolventOp lam s (airyVec s)‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hlam
    _ ≤ lam * (‖airyVec s‖ * (‖airyResolventOp lam s‖ * ‖airyVec s‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)) hlam
    _ ≤ lam * (‖airyVec s‖ * (2 * ‖airyVec s‖)) := by gcongr
    _ = 2 * lam * ‖airyVec s‖ ^ 2 := by ring
    _ ≤ 2 * lam * (C₂ * Real.exp (-(2 * 1) * s)) := by gcongr; exact hvec s
    _ = 2 * lam * C₂ * Real.exp (-(2 * 1) * s) := by ring

/-! ### Integrability and GUE / GOE Painlevé integral identities -/

private lemma integrableOn_Ioi_of_exp_bound {f : ℝ → ℝ} {s₀ c C : ℝ} (hc : 0 < c)
    (hf : ContinuousOn f (Set.Ioi s₀))
    (hbd : ∀ x > s₀, |f x| ≤ C * Real.exp (-c * x)) :
    IntegrableOn f (Set.Ioi s₀) volume := by
  have hdom : IntegrableOn (fun x : ℝ ↦ C * Real.exp (-c * x)) (Set.Ioi s₀) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -c < 0) s₀).const_mul C
  refine hdom.mono' (hf.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs]
  exact hbd x (Set.mem_Ioi.mp hx)

private lemma continuousOn_airyq_Ici {lam s₀ : ℝ} (hlam : 0 ≤ lam)
    (h : lam * airyOpNorm s₀ < 1) :
    ContinuousOn (airyq lam) (Set.Ici s₀) := fun s hs ↦ by
  have hrad : |lam| * airyOpNorm s < 1 := by
    rw [abs_of_nonneg hlam]
    exact (mul_le_mul_of_nonneg_left (strictAnti_airyOpNorm.antitone hs) hlam).trans_lt h
  exact (hasDerivAt_airyq hlam hrad).continuousAt.continuousWithinAt

/-- Integrability of `airyq lam` on `(s₀, ∞)` whenever `lam * airyOpNorm s₀ < 1`. -/
theorem integrableOn_airyq {lam s₀ : ℝ} (hlam : 0 ≤ lam) (h : lam * airyOpNorm s₀ < 1) :
    IntegrableOn (airyq lam) (Set.Ioi s₀) volume := by
  obtain ⟨C, _, hbd⟩ := exists_abs_airyq_le_exp hlam h zero_lt_one
  exact integrableOn_Ioi_of_exp_bound zero_lt_one
    ((continuousOn_airyq_Ici hlam h).mono Set.Ioi_subset_Ici_self)
    (fun x hx ↦ hbd x hx.le)

/-- Integrability of `(airyq lam) ^ 2` on `(s₀, ∞)` whenever `lam * airyOpNorm s₀ < 1`. -/
theorem integrableOn_airyq_sq {lam s₀ : ℝ} (hlam : 0 ≤ lam) (h : lam * airyOpNorm s₀ < 1) :
    IntegrableOn (fun x : ℝ ↦ airyq lam x ^ 2) (Set.Ioi s₀) volume := by
  obtain ⟨C, _, hbd⟩ := exists_abs_airyq_le_exp hlam h zero_lt_one
  refine integrableOn_Ioi_of_exp_bound (C := C ^ 2) (by norm_num : (0 : ℝ) < 2)
    (((continuousOn_airyq_Ici hlam h).mono Set.Ioi_subset_Ici_self).pow 2) (fun x hx ↦ ?_)
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  calc |airyq lam x| ^ 2 ≤ (C * Real.exp (-1 * x)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hbd x hx.le) 2
    _ = C ^ 2 * Real.exp (-(2 : ℝ) * x) := by
        rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring

private lemma abs_mul_exp_neg_le_of_gt {s₀ x : ℝ} (hx : s₀ < x) :
    |x| * Real.exp (-1 * x) ≤ Real.exp (-1) + |s₀| * Real.exp (-s₀) := by
  by_cases hx0 : 0 ≤ x
  · rw [abs_of_nonneg hx0, neg_one_mul]
    have h1 : x * Real.exp (-x) ≤ Real.exp (-1) := by
      have := Real.add_one_le_exp (x - 1)
      have hmul := mul_le_mul_of_nonneg_right this (Real.exp_pos (-x)).le
      rw [← Real.exp_add, show x - 1 + -x = -1 by ring] at hmul
      linarith [show (x - 1 + 1) * Real.exp (-x) = x * Real.exp (-x) by ring]
    have h2 : 0 ≤ |s₀| * Real.exp (-s₀) := by positivity
    linarith
  · push Not at hx0
    have hxs : |x| ≤ |s₀| := by
      rw [abs_of_neg hx0, abs_of_neg (lt_trans hx hx0)]; linarith
    have hexp : Real.exp (-1 * x) ≤ Real.exp (-s₀) := Real.exp_le_exp.mpr (by linarith)
    have h1 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
    calc |x| * Real.exp (-1 * x) ≤ |s₀| * Real.exp (-s₀) :=
          mul_le_mul hxs hexp (Real.exp_pos _).le (abs_nonneg _)
      _ ≤ Real.exp (-1) + |s₀| * Real.exp (-s₀) := by linarith

private lemma abs_mul_airyq_sq_le {lam s₀ C x : ℝ}
    (hbd : ∀ s ≥ s₀, |airyq lam s| ≤ C * Real.exp (-1 * s)) (hx : s₀ < x) :
    |x * airyq lam x ^ 2| ≤
      C ^ 2 * (Real.exp (-1) + |s₀| * Real.exp (-s₀)) * Real.exp (-1 * x) := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg (airyq lam x)), ← sq_abs]
  calc |x| * |airyq lam x| ^ 2
      ≤ |x| * (C * Real.exp (-1 * x)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hbd x hx.le) 2) (abs_nonneg _)
    _ = C ^ 2 * (|x| * Real.exp (-1 * x)) * Real.exp (-1 * x) := by ring
    _ ≤ C ^ 2 * (Real.exp (-1) + |s₀| * Real.exp (-s₀)) * Real.exp (-1 * x) := by
        have hx_bound := abs_mul_exp_neg_le_of_gt hx
        gcongr

/-- Integrability of `x ↦ x * airyq lam x ^ 2` on `(s₀, ∞)` whenever `lam * airyOpNorm s₀ < 1`. -/
theorem integrableOn_mul_airyq_sq {lam s₀ : ℝ} (hlam : 0 ≤ lam) (h : lam * airyOpNorm s₀ < 1) :
    IntegrableOn (fun x : ℝ ↦ x * airyq lam x ^ 2) (Set.Ioi s₀) volume := by
  obtain ⟨C, _, hbd⟩ := exists_abs_airyq_le_exp hlam h zero_lt_one
  exact integrableOn_Ioi_of_exp_bound
    (C := C ^ 2 * (Real.exp (-1) + |s₀| * Real.exp (-s₀))) zero_lt_one
    (continuousOn_id.mul (((continuousOn_airyq_Ici hlam h).mono Set.Ioi_subset_Ici_self).pow 2))
    (fun x hx ↦ abs_mul_airyq_sq_le hbd hx)

private lemma hasDerivAt_setIntegral_Ioi {f : ℝ → ℝ} {c t₀ : ℝ} (ht₀ : c < t₀)
    (hf_cont : ContinuousOn f (Set.Ioi c))
    (hf_int : ∀ t > c, IntegrableOn f (Set.Ioi t) volume) :
    HasDerivAt (fun t : ℝ ↦ ∫ x in Set.Ioi t, f x) (-f t₀) t₀ := by
  let a : ℝ := (c + t₀) / 2
  have hca : c < a := by dsimp only [a]; linarith
  have hat₀ : a < t₀ := by dsimp only [a]; linarith
  have hcongr : (fun t : ℝ ↦ ∫ x in Set.Ioi t, f x) =ᶠ[𝓝 t₀]
      fun t : ℝ ↦ (∫ x in Set.Ioi a, f x) - ∫ x in a..t, f x := by
    filter_upwards [Ioi_mem_nhds hat₀] with t ht
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi' (hf_int a hca) (hf_int t (hca.trans ht))
    linarith
  have hcont_at : ContinuousAt f t₀ := hf_cont.continuousAt (Ioi_mem_nhds ht₀)
  have hmeas : StronglyMeasurableAtFilter f (𝓝 t₀) volume :=
    hf_cont.stronglyMeasurableAtFilter isOpen_Ioi t₀ ht₀
  have hint_at : IntervalIntegrable f volume a t₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hat₀.le]
    exact (hf_int a hca).mono_set Set.Ioc_subset_Ioi_self
  have hd_int := intervalIntegral.integral_hasDerivAt_right hint_at hmeas hcont_at
  have hd := (hasDerivAt_const t₀ (∫ x in Set.Ioi a, f x)).sub hd_int
  simpa only [zero_sub] using hd.congr_of_eventuallyEq hcongr

private lemma tendsto_setIntegral_Ioi_zero_of_exp_bound {f : ℝ → ℝ} {s₀ c C : ℝ} (hc : 0 < c)
    (hf : ContinuousOn f (Set.Ioi s₀))
    (hbd : ∀ x > s₀, |f x| ≤ C * Real.exp (-c * x)) :
    Tendsto (fun t : ℝ ↦ ∫ x in Set.Ioi t, f x) atTop (𝓝 0) := by
  have hC : 0 ≤ C := by
    have h1 := (abs_nonneg (f (s₀ + 1))).trans (hbd (s₀ + 1) (by linarith))
    exact nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)
  have hlim_bd : Tendsto (fun t : ℝ ↦ (C / c) * Real.exp (-c * t)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -c < 0))
    simpa only [Function.comp_def, id_eq, mul_zero] using h1.const_mul (C / c)
  refine squeeze_zero_norm' ?_ hlim_bd
  filter_upwards [eventually_gt_atTop s₀] with t ht
  have hint : IntegrableOn f (Set.Ioi t) volume :=
    integrableOn_Ioi_of_exp_bound hc (hf.mono (Set.Ioi_subset_Ioi ht.le))
      (fun x hx ↦ hbd x (ht.trans hx))
  have hdom : IntegrableOn (fun x : ℝ ↦ C * Real.exp (-c * x)) (Set.Ioi t) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -c < 0) t).const_mul C
  rw [Real.norm_eq_abs]
  calc |∫ x in Set.Ioi t, f x|
      ≤ ∫ x in Set.Ioi t, |f x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Set.Ioi t, C * Real.exp (-c * x) := by
        refine integral_mono_ae hint.abs hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact hbd x (ht.trans (Set.mem_Ioi.mp hx))
    _ = (C / c) * Real.exp (-c * t) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -c < 0) t]
        field_simp [hc.ne']

/-- Integral representation $u_\lambda(s) = \int_s^\infty q_\lambda(x)^2\,dx$. -/
theorem airyU_eq_integral_sq {lam s₀ : ℝ} (hlam : 0 ≤ lam) (h : lam * airyOpNorm s₀ < 1) :
    airyU lam s₀ = ∫ x in Set.Ioi s₀, airyq lam x ^ 2 := by
  have hderiv : ∀ x ∈ Set.Ici s₀, HasDerivAt (airyU lam) (-(airyq lam x) ^ 2) x := fun x hx ↦ by
    have hrad : |lam| * airyOpNorm x < 1 := by
      rw [abs_of_nonneg hlam]
      exact (mul_le_mul_of_nonneg_left (strictAnti_airyOpNorm.antitone hx) hlam).trans_lt h
    exact hasDerivAt_airyU_eq_neg_sq hlam hrad
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_airyq_sq hlam h).neg (tendsto_airyU_atTop hlam)
  rw [integral_neg, zero_sub] at hftc
  linarith

/-- GUE Painlevé log-determinant identity: for `0 ≤ lam` and `lam * airyOpNorm s₀ < 1`,
`airyGUELogDet lam s₀ = -∫ x in Set.Ioi s₀, (x - s₀) * airyq lam x ^ 2`. -/
theorem airyGUELogDet_eq_neg_integral {lam s₀ : ℝ} (hlam : 0 ≤ lam)
    (h : lam * airyOpNorm s₀ < 1) :
    airyGUELogDet lam s₀ = -∫ x in Set.Ioi s₀, (x - s₀) * airyq lam x ^ 2 := by
  have hev : ∀ᶠ s in 𝓝 s₀, lam * airyOpNorm s < 1 :=
    ((continuous_const.mul continuous_airyOpNorm).tendsto s₀).eventually (gt_mem_nhds h)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let s₁ : ℝ := s₀ - δ / 2
  have hs₁_lt : s₁ < s₀ := by dsimp only [s₁]; linarith
  have hs₁_rad : lam * airyOpNorm s₁ < 1 := by
    refine hball ?_
    rw [Real.dist_eq, show s₁ - s₀ = -(δ / 2) by dsimp only [s₁]; ring, abs_neg,
      abs_of_pos (half_pos hδ)]
    linarith
  have hrad_of_gt : ∀ t > s₁, lam * airyOpNorm t < 1 := fun t ht ↦
    (mul_le_mul_of_nonneg_left (strictAnti_airyOpNorm.antitone ht.le) hlam).trans_lt hs₁_rad
  let F : ℝ → ℝ := fun t ↦ airyGUELogDet lam t +
    (∫ x in Set.Ioi t, x * airyq lam x ^ 2) - t * ∫ x in Set.Ioi t, airyq lam x ^ 2
  have hF_deriv : ∀ t ∈ Set.Ici s₀, HasDerivAt F 0 t := fun t ht ↦ by
    have ht1 : s₁ < t := hs₁_lt.trans_le ht
    have hrad_t : lam * airyOpNorm t < 1 := hrad_of_gt t ht1
    have hrad_abs : |lam| * airyOpNorm t < 1 := by rwa [abs_of_nonneg hlam]
    have hL : HasDerivAt (airyGUELogDet lam) (airyU lam t) t := by
      rw [airyU_eq_mul_inner hlam]
      exact hasDerivAt_airyGUELogDet hrad_abs
    have hI1 : HasDerivAt (fun u ↦ ∫ x in Set.Ioi u, x * airyq lam x ^ 2)
        (-(t * airyq lam t ^ 2)) t :=
      hasDerivAt_setIntegral_Ioi ht1
        (continuousOn_id.mul
          (((continuousOn_airyq_Ici hlam hs₁_rad).mono Set.Ioi_subset_Ici_self).pow 2))
        (fun u hu ↦ integrableOn_mul_airyq_sq hlam (hrad_of_gt u hu))
    have hI2 : HasDerivAt (fun u ↦ ∫ x in Set.Ioi u, airyq lam x ^ 2) (-(airyq lam t ^ 2)) t :=
      hasDerivAt_setIntegral_Ioi ht1
        (((continuousOn_airyq_Ici hlam hs₁_rad).mono Set.Ioi_subset_Ici_self).pow 2)
        (fun u hu ↦ integrableOn_airyq_sq hlam (hrad_of_gt u hu))
    have hd := (hL.add hI1).sub ((hasDerivAt_id t).mul hI2)
    refine hd.congr_deriv ?_
    rw [airyU_eq_integral_sq hlam hrad_t]
    simp only [id_eq]
    ring
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    obtain ⟨C, _, hbd⟩ := exists_abs_airyq_le_exp hlam hs₁_rad zero_lt_one
    have h1 := tendsto_airyGUELogDet_atTop lam
    have h2 : Tendsto (fun t ↦ ∫ x in Set.Ioi t, x * airyq lam x ^ 2) atTop (𝓝 0) :=
      tendsto_setIntegral_Ioi_zero_of_exp_bound (s₀ := s₁) (c := 1)
        (C := C ^ 2 * (Real.exp (-1) + |s₁| * Real.exp (-s₁))) zero_lt_one
        (continuousOn_id.mul
          (((continuousOn_airyq_Ici hlam hs₁_rad).mono Set.Ioi_subset_Ici_self).pow 2))
        (fun x hx ↦ abs_mul_airyq_sq_le hbd hx)
    have h3 : Tendsto (fun t ↦ t * ∫ x in Set.Ioi t, airyq lam x ^ 2) atTop (𝓝 0) := by
      have hlim_bd : Tendsto (fun t : ℝ ↦ (C ^ 2 / 2) * (t * Real.exp (-2 * t))) atTop (𝓝 0) := by
        have ht_exp : Tendsto (fun t : ℝ ↦ t * Real.exp (-2 * t)) atTop (𝓝 0) := by
          have h0 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
            simpa [Real.exp_neg, div_eq_mul_inv] using
              Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
          have hcomp := h0.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
          simpa only [mul_zero] using
            (hcomp.const_mul (1 / 2 : ℝ)).congr fun t ↦ by
              dsimp only [Function.comp_def, id_eq]
              rw [show -(2 * t) = -2 * t by ring]; ring
        simpa only [mul_zero] using ht_exp.const_mul (C ^ 2 / 2)
      refine squeeze_zero_norm' ?_ hlim_bd
      filter_upwards [eventually_gt_atTop (max s₁ 0)] with t ht
      have ht1 : s₁ < t := (le_max_left s₁ 0).trans_lt ht
      have ht0 : 0 ≤ t := ((le_max_right s₁ 0).trans_lt ht).le
      have hint_t := integrableOn_airyq_sq hlam (hrad_of_gt t ht1)
      have hdom : IntegrableOn (fun x : ℝ ↦ C ^ 2 * Real.exp (-(2 : ℝ) * x)) (Set.Ioi t) volume :=
        (integrableOn_exp_mul_Ioi (by norm_num : -(2 : ℝ) < 0) t).const_mul (C ^ 2)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht0,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _)]
      have hle : ∫ x in Set.Ioi t, airyq lam x ^ 2 ≤ (C ^ 2 / 2) * Real.exp (-2 * t) := by
        calc ∫ x in Set.Ioi t, airyq lam x ^ 2
            ≤ ∫ x in Set.Ioi t, C ^ 2 * Real.exp (-(2 : ℝ) * x) := by
              refine integral_mono_ae hint_t hdom ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
              have hx1 : s₁ ≤ x := (ht1.trans (Set.mem_Ioi.mp hx)).le
              rw [← sq_abs]
              calc |airyq lam x| ^ 2 ≤ (C * Real.exp (-1 * x)) ^ 2 :=
                    pow_le_pow_left₀ (abs_nonneg _) (hbd x hx1) 2
                _ = C ^ 2 * Real.exp (-(2 : ℝ) * x) := by
                    rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
          _ = (C ^ 2 / 2) * Real.exp (-2 * t) := by
              rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(2 : ℝ) < 0) t]
              ring
      calc t * ∫ x in Set.Ioi t, airyq lam x ^ 2
          ≤ t * ((C ^ 2 / 2) * Real.exp (-2 * t)) := mul_le_mul_of_nonneg_left hle ht0
        _ = (C ^ 2 / 2) * (t * Real.exp (-2 * t)) := by ring
    simpa only [add_zero, sub_zero] using (h1.add h2).sub h3
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv
    (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioi s₀) volume) hF_lim
  rw [integral_zero, zero_sub] at hftc
  have hF0 : F s₀ = 0 := by linarith
  have hsplit : ∫ x in Set.Ioi s₀, (x - s₀) * airyq lam x ^ 2 =
      (∫ x in Set.Ioi s₀, x * airyq lam x ^ 2) - s₀ * ∫ x in Set.Ioi s₀, airyq lam x ^ 2 := by
    have hfun : (fun x : ℝ ↦ (x - s₀) * airyq lam x ^ 2) =
        fun x : ℝ ↦ x * airyq lam x ^ 2 - s₀ * airyq lam x ^ 2 :=
      funext fun x ↦ sub_mul x s₀ (airyq lam x ^ 2)
    rw [hfun, integral_sub (integrableOn_mul_airyq_sq hlam h)
      ((integrableOn_airyq_sq hlam h).const_mul s₀), integral_const_mul]
  dsimp only [F] at hF0
  linarith

/-- GUE Tracy--Widom Painlevé II representation for `airyq 1`. -/
theorem tracyWidomGUECdf_eq_exp_integral (s : ℝ) :
    tracyWidomGUECdf s = Real.exp (-∫ x in Set.Ioi s, (x - s) * airyq 1 x ^ 2) := by
  have hrad : |(1 : ℝ)| * airyOpNorm s < 1 := by
    rw [abs_one, one_mul]; exact airyOpNorm_lt_one s
  rw [← airyGUEParamDet_one s, airyGUEParamDet_eq_exp hrad,
    airyGUELogDet_eq_neg_integral zero_le_one (by simpa using hrad)]

/-- GOE Tracy--Widom Painlevé II representation for `airyq 1`. -/
theorem tracyWidomGOECdf_eq_sqrt_mul_exp (s : ℝ) :
    tracyWidomGOECdf s =
      Real.sqrt (Real.exp (-∫ x in Set.Ioi s, (x - s) * airyq 1 x ^ 2)) *
        Real.exp (-(1 / 2) * ∫ x in Set.Ioi s, airyq 1 x) := by
  have hrad : ∀ t : ℝ, |(1 : ℝ)| * airyOpNorm t < 1 := fun t ↦ by
    rw [abs_one, one_mul]; exact airyOpNorm_lt_one t
  let G : ℝ → ℝ := fun t ↦
    airyGOELogDet t - (1 / 2 : ℝ) * airyGUELogDet 1 t +
      (1 / 2 : ℝ) * ∫ x in Set.Ioi t, airyq 1 x
  have hG_deriv : ∀ t ∈ Set.Ici s, HasDerivAt G 0 t := fun t _ ↦ by
    have h1 := hasDerivAt_airyGOELogDet t
    have h2 := (hasDerivAt_airyGUELogDet (hrad t)).const_mul (1 / 2 : ℝ)
    have h3 : HasDerivAt (fun u ↦ ∫ x in Set.Ioi u, airyq 1 x) (-airyq 1 t) t :=
      hasDerivAt_setIntegral_Ioi (c := t - 1) (by linarith)
        ((continuousOn_airyq_Ici zero_le_one (by simpa using hrad (t - 1))).mono
          Set.Ioi_subset_Ici_self)
        (fun u _ ↦ integrableOn_airyq zero_le_one (by simpa using hrad u))
    have hd := (h1.sub h2).add (h3.const_mul (1 / 2 : ℝ))
    refine hd.congr_deriv ?_
    rw [airyq_one t]
    ring
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    obtain ⟨C, _, hbd⟩ := exists_abs_airyq_le_exp zero_le_one (by simpa using hrad 0) zero_lt_one
    have h1 := tendsto_airyGOELogDet_atTop
    have h2 := (tendsto_airyGUELogDet_atTop 1).const_mul (1 / 2 : ℝ)
    have h3 : Tendsto (fun t ↦ ∫ x in Set.Ioi t, airyq 1 x) atTop (𝓝 0) :=
      tendsto_setIntegral_Ioi_zero_of_exp_bound (s₀ := 0) (c := 1) (C := C) zero_lt_one
        ((continuousOn_airyq_Ici zero_le_one (by simpa using hrad 0)).mono Set.Ioi_subset_Ici_self)
        (fun x hx ↦ hbd x hx.le)
    simpa only [mul_zero, sub_zero, add_zero] using (h1.sub h2).add (h3.const_mul (1 / 2 : ℝ))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv
    (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioi s) volume) hG_lim
  rw [integral_zero, zero_sub] at hftc
  have hG0 : G s = 0 := by linarith
  have hL1 : airyGOELogDet s = (1 / 2 : ℝ) * airyGUELogDet 1 s +
      (-(1 / 2 : ℝ) * ∫ x in Set.Ioi s, airyq 1 x) := by
    dsimp only [G] at hG0; linarith
  rw [tracyWidomGOECdf_eq_exp s, hL1, Real.exp_add,
    airyGUELogDet_eq_neg_integral zero_le_one (by simpa using hrad s)]
  congr 1
  rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_natCast_mul]
  congr 2; push_cast; ring

end ProbabilityTheory
