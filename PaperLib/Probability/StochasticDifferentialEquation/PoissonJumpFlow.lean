module

public import PaperLib.Probability.StochasticDifferentialEquation.PoissonJump
public import TauCeti.Analysis.ODE.Nonautonomous

import Mathlib.Analysis.ODE.Gronwall

/-!
# Sample-Path Solution Flows for Poisson Jump-Driven SDEs

This module constructs and analyzes sample-path solution flows for multi-channel and
single-channel stochastic differential equations driven by independent filtered Poisson counting
processes on real Banach spaces:

1. **Two-sided non-autonomous ODE growth and displacement bounds**
   (`ProbabilityTheory.norm_nonautonomousSolution_le`,
   `ProbabilityTheory.norm_nonautonomousSolution_sub_self_le`): linear-growth trajectory bounds
   and displacement estimates for `ODE.nonautonomousSolution` (from
   `TauCeti.Analysis.ODE.Nonautonomous`, which already provides time-reversal, symmetric Gronwall
   separation, and joint continuity).
2. **Multi-channel and single-channel Poisson jump SDE flows**
   (`ProbabilityTheory.multiPoissonJumpSDEFlow`, `ProbabilityTheory.poissonJumpSDEFlow`):
   pathwise construction interleaving `ODE.nonautonomousSolution` between consecutive
   hitting times `ProbabilityTheory.jumpTimeSeq` of the pooled counting path
   $M(s) = \sum_{k \in \kappa} N_k(s)$ with instantaneous resets $x \mapsto x + g_k(\tau, x)$,
   piecewise-ODE, constant-count, and single-jump characterizations, flow cocycle property,
   and pathwise exponential growth bounds under global Lipschitz and linear-growth conditions.

## Main declarations

* `ProbabilityTheory.norm_nonautonomousSolution_le`,
  `ProbabilityTheory.norm_nonautonomousSolution_sub_self_le`.
* `ProbabilityTheory.multiPoissonJumpSDEFlow`, `ProbabilityTheory.multiPoissonJumpSDEFlow_def`,
  `ProbabilityTheory.multiPoissonJumpSDEFlow_self`,
  `ProbabilityTheory.multiPoissonJumpSDEFlow_of_lt`,
  `ProbabilityTheory.multiPoissonJumpSDEFlow_eq_of_count_eq`,
  `ProbabilityTheory.multiPoissonJumpSDEFlow_eq_nonautonomousSolution_of_mem_Ico`,
  `ProbabilityTheory.multiPoissonJumpSDEFlow_jump_reset`,
  `ProbabilityTheory.multiPoissonJumpSDEFlow_eq_single_jump`,
  `ProbabilityTheory.multiPoissonJumpSDEFlow_trans`,
  `ProbabilityTheory.multiPoissonJumpSDEFlow_eq_on_const_count`,
  `ProbabilityTheory.norm_multiPoissonJumpSDEFlow_le`.
* `ProbabilityTheory.poissonJumpSDEFlow`, `ProbabilityTheory.poissonJumpSDEFlow_def`,
  `ProbabilityTheory.poissonJumpSDEFlow_self`.

## References

* Marc Weber, John Paul Strachan, Christian Ebenbauer, *A Poisson Jump-driven SDE Approach to
  Distributed Gradient Descent with Sparse Communication*, arXiv:2511.06379 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter ProbabilityTheory Set Finset Function
open scoped NNReal Topology

namespace ProbabilityTheory

/-! ### Two-sided non-autonomous ODE growth and displacement estimates -/

section ODEFlowBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma norm_nonautonomousSolution_zero_le_right {f : ℝ → E → E}
    (hfc : ∀ x, Continuous fun t ↦ f t x) {L : ℝ≥0} (hf_lip : ∀ t, LipschitzWith L (f t))
    {B : ℝ≥0} (hf_zero : ∀ t, ‖f t 0‖ ≤ B) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    ‖ODE.nonautonomousSolution f hfc hf_lip t₀ 0 t‖ ≤
      (B : ℝ) * (t - t₀) * Real.exp ((L : ℝ) * (t - t₀)) := by
  let z := ODE.nonautonomousSolution f hfc hf_lip t₀ 0
  have hzd := ODE.hasDerivAt_nonautonomousSolution f hfc hf_lip t₀ 0
  have hgb := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0)
    (fun u _ ↦ (hzd u).continuousAt.continuousWithinAt) (fun u _ ↦ (hzd u).hasDerivWithinAt)
    (by simp [ODE.nonautonomousSolution_self])
    (fun u _ ↦ (norm_le_norm_sub_add _ _).trans
      (add_le_add
        (by simpa only [dist_eq_norm, sub_zero] using (hf_lip u).dist_le_mul (z u) 0)
        (hf_zero u)))
    t ⟨ht, le_rfl⟩
  refine hgb.trans ?_
  by_cases hL : (L : ℝ) = 0
  · rw [hL, gronwallBound_K0]; simp
  · rw [gronwallBound_of_K_ne_0 hL]; dsimp only; simp only [zero_mul, zero_add]
    have h1 : Real.exp ((L : ℝ) * (t - t₀)) - 1 ≤
        (L : ℝ) * (t - t₀) * Real.exp ((L : ℝ) * (t - t₀)) := by
      have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-((L : ℝ) * (t - t₀))))
        (Real.exp_pos ((L : ℝ) * (t - t₀))).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      linarith [show (-((L : ℝ) * (t - t₀)) + 1) * Real.exp ((L : ℝ) * (t - t₀)) =
        Real.exp ((L : ℝ) * (t - t₀)) - (L : ℝ) * (t - t₀) * Real.exp ((L : ℝ) * (t - t₀)) by
          ring]
    have h3 : (B : ℝ) / (L : ℝ) * (Real.exp ((L : ℝ) * (t - t₀)) - 1) ≤
        (B : ℝ) / (L : ℝ) * ((L : ℝ) * (t - t₀) * Real.exp ((L : ℝ) * (t - t₀))) :=
      mul_le_mul_of_nonneg_left h1 (div_nonneg (NNReal.coe_nonneg B) (NNReal.coe_nonneg L))
    refine h3.trans_eq ?_
    field_simp [hL]

/-- Two-sided linear-growth trajectory bound for `ODE.nonautonomousSolution` under a uniform
bound on the drift at the origin. -/
theorem norm_nonautonomousSolution_le {f : ℝ → E → E}
    (hfc : ∀ x, Continuous fun t ↦ f t x) {L : ℝ≥0} (hf_lip : ∀ t, LipschitzWith L (f t))
    {B : ℝ≥0} (hf_zero : ∀ t, ‖f t 0‖ ≤ B) (t₀ t : ℝ) (x : E) :
    ‖ODE.nonautonomousSolution f hfc hf_lip t₀ x t‖ ≤
      (‖x‖ + (B : ℝ) * |t - t₀|) * Real.exp ((L : ℝ) * |t - t₀|) := by
  have h0 : ‖ODE.nonautonomousSolution f hfc hf_lip t₀ 0 t‖ ≤
      (B : ℝ) * |t - t₀| * Real.exp ((L : ℝ) * |t - t₀|) := by
    rcases le_total t₀ t with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact norm_nonautonomousSolution_zero_le_right hfc hf_lip hf_zero hle
    · have hneg := ODE.nonautonomousSolution_neg f hfc hf_lip t₀ 0 (-t)
      rw [neg_neg] at hneg
      rw [hneg, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, sub_eq_add_neg]
      have hneg_zero : ∀ s, ‖-f (-s) 0‖ ≤ B := fun s ↦ by rw [norm_neg]; exact hf_zero (-s)
      simpa [sub_eq_add_neg, add_comm] using
        norm_nonautonomousSolution_zero_le_right _ _ hneg_zero (neg_le_neg hle)
  have hsub := ODE.dist_nonautonomousSolution_le f hfc hf_lip t₀ x 0 t
  rw [dist_eq_norm, dist_eq_norm, sub_zero] at hsub
  calc ‖ODE.nonautonomousSolution f hfc hf_lip t₀ x t‖
    _ ≤ ‖ODE.nonautonomousSolution f hfc hf_lip t₀ x t -
          ODE.nonautonomousSolution f hfc hf_lip t₀ 0 t‖ +
        ‖ODE.nonautonomousSolution f hfc hf_lip t₀ 0 t‖ :=
        norm_le_norm_sub_add _ _
    _ ≤ (‖x‖ + (B : ℝ) * |t - t₀|) * Real.exp ((L : ℝ) * |t - t₀|) := by
        linarith [hsub, h0, show (‖x‖ + (B : ℝ) * |t - t₀|) * Real.exp ((L : ℝ) * |t - t₀|) =
          ‖x‖ * Real.exp ((L : ℝ) * |t - t₀|) +
            (B : ℝ) * |t - t₀| * Real.exp ((L : ℝ) * |t - t₀|) by ring]

/-- Two-sided displacement bound `‖Φ(t₀, x, t) - x‖ ≤ O(|t - t₀|)` for
`ODE.nonautonomousSolution` under a uniform bound on the drift at the origin. -/
theorem norm_nonautonomousSolution_sub_self_le {f : ℝ → E → E}
    (hfc : ∀ x, Continuous fun t ↦ f t x) {L : ℝ≥0} (hf_lip : ∀ t, LipschitzWith L (f t))
    {B : ℝ≥0} (hf_zero : ∀ t, ‖f t 0‖ ≤ B) (t₀ t : ℝ) (x : E) :
    ‖ODE.nonautonomousSolution f hfc hf_lip t₀ x t - x‖ ≤
      ((L : ℝ) * (‖x‖ + (B : ℝ) * |t - t₀|) + (B : ℝ)) * |t - t₀| *
        Real.exp ((L : ℝ) * |t - t₀|) := by
  let C := ((L : ℝ) * (‖x‖ + (B : ℝ) * |t - t₀|) + (B : ℝ)) * Real.exp ((L : ℝ) * |t - t₀|)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := C) (f := ODE.nonautonomousSolution f hfc hf_lip t₀ x)
    (f' := fun u ↦ f u (ODE.nonautonomousSolution f hfc hf_lip t₀ x u))
    (s := Set.uIcc t₀ t)
    (fun u _ ↦ (ODE.hasDerivAt_nonautonomousSolution f hfc hf_lip t₀ x u).hasDerivWithinAt)
    (fun u hu ↦ by
      have hu_abs : |u - t₀| ≤ |t - t₀| := by
        rcases le_total t₀ t with h | h
        · rw [Set.uIcc_of_le h] at hu
          rw [abs_of_nonneg (sub_nonneg.mpr hu.1), abs_of_nonneg (sub_nonneg.mpr h)]
          linarith [hu.2]
        · rw [Set.uIcc_of_ge h] at hu
          rw [abs_of_nonpos (sub_nonpos.mpr hu.2), abs_of_nonpos (sub_nonpos.mpr h)]
          linarith [hu.1]
      have hnu := norm_nonautonomousSolution_le hfc hf_lip hf_zero t₀ u x
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu_abs (NNReal.coe_nonneg L))
      have hBu := mul_le_mul_of_nonneg_left hu_abs (NNReal.coe_nonneg B)
      have h3 := mul_le_mul (add_le_add_right hBu ‖x‖) hexp (Real.exp_pos _).le
        (add_nonneg (norm_nonneg x) (mul_nonneg (NNReal.coe_nonneg B) (abs_nonneg _)))
      have hB_le : (B : ℝ) ≤ (B : ℝ) * Real.exp ((L : ℝ) * |t - t₀|) :=
        le_mul_of_one_le_right (NNReal.coe_nonneg B)
          (Real.one_le_exp (mul_nonneg (NNReal.coe_nonneg L) (abs_nonneg _)))
      have h1 : ‖f u (ODE.nonautonomousSolution f hfc hf_lip t₀ x u)‖ ≤
          (L : ℝ) * ‖ODE.nonautonomousSolution f hfc hf_lip t₀ x u‖ + (B : ℝ) :=
        (norm_le_norm_sub_add _ _).trans
          (add_le_add
            (by
              simpa only [dist_eq_norm, sub_zero] using
                (hf_lip u).dist_le_mul (ODE.nonautonomousSolution f hfc hf_lip t₀ x u) 0)
            (hf_zero u))
      have hL3 := mul_le_mul_of_nonneg_left (hnu.trans h3) (NNReal.coe_nonneg L)
      have hC : (L : ℝ) * ((‖x‖ + (B : ℝ) * |t - t₀|) * Real.exp ((L : ℝ) * |t - t₀|)) + (B : ℝ) ≤
          C := by
        dsimp [C]
        linarith [show ((L : ℝ) * (‖x‖ + (B : ℝ) * |t - t₀|) + (B : ℝ)) *
            Real.exp ((L : ℝ) * |t - t₀|) =
          (L : ℝ) * ((‖x‖ + (B : ℝ) * |t - t₀|) * Real.exp ((L : ℝ) * |t - t₀|)) +
            (B : ℝ) * Real.exp ((L : ℝ) * |t - t₀|) by ring]
      exact h1.trans ((add_le_add hL3 le_rfl).trans hC))
    (convex_uIcc t₀ t) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [ODE.nonautonomousSolution_self, Real.norm_eq_abs] at hmvt
  exact hmvt.trans_eq (by dsimp [C]; ring)

end ODEFlowBounds

/-! ### Multi-channel and single-channel Poisson jump-driven SDE flows -/

section JumpSDEFlow

private def nonautonomousODEFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (t : ℝ) : E := by
  classical
  exact if h : (∀ x, Continuous fun s ↦ f s x) ∧ ∃ K : ℝ≥0, ∀ s, LipschitzWith K (f s) then
    ODE.nonautonomousSolution f h.1 h.2.choose_spec t₀ x₀ t
  else x₀

private lemma nonautonomousODEFlow_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E → E} (hfc : ∀ x, Continuous fun s ↦ f s x)
    {L : ℝ≥0} (hf_lip : ∀ s, LipschitzWith L (f s)) (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    nonautonomousODEFlow f t₀ x₀ t = ODE.nonautonomousSolution f hfc hf_lip t₀ x₀ t := by
  classical
  unfold nonautonomousODEFlow
  have h : (∀ x, Continuous fun s ↦ f s x) ∧ ∃ K : ℝ≥0, ∀ s, LipschitzWith K (f s) :=
    ⟨hfc, L, hf_lip⟩
  rw [dite_eq_left h]
  exact congrFun (congrFun (congrFun (ODE.nonautonomousSolution_congr f hfc h.2.choose_spec hf_lip)
    t₀) x₀) t

private lemma nonautonomousODEFlow_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) :
    nonautonomousODEFlow f t₀ x₀ t₀ = x₀ := by
  classical
  unfold nonautonomousODEFlow
  split_ifs with h
  · exact ODE.nonautonomousSolution_self f h.1 h.2.choose_spec t₀ x₀
  · rfl

private lemma nonautonomousODEFlow_trans {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E → E} (hfc : ∀ x, Continuous fun s ↦ f s x)
    {L : ℝ≥0} (hf_lip : ∀ s, LipschitzWith L (f s)) (r s t : ℝ) (x : E) :
    nonautonomousODEFlow f s (nonautonomousODEFlow f r x s) t = nonautonomousODEFlow f r x t := by
  simp only [nonautonomousODEFlow_eq hfc hf_lip]
  exact ODE.nonautonomousSolution_trans f hfc hf_lip r s t x

private def pooledCount {Ω κ : Type*} [Fintype κ]
    (N : κ → ℝ≥0 → Ω → ℕ) (ω : Ω) (s : ℝ≥0) : ℕ :=
  ∑ k : κ, N k s ω

private lemma pooledCount_mono {Ω κ : Type*} [Fintype κ] {N : κ → ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hm : ∀ k, Monotone (fun s ↦ N k s ω)) : Monotone (pooledCount N ω) := fun _ _ hab ↦
  Finset.sum_le_sum fun k _ ↦ hm k hab

private lemma pooledCount_rc {Ω κ : Type*} [Fintype κ] {N : κ → ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hrc : ∀ k, IsRightContinuous (fun s ↦ N k s ω)) : IsRightContinuous (pooledCount N ω) :=
  fun u ↦ by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    filter_upwards [eventually_all.mpr fun k ↦ by
      have hk : ContinuousWithinAt (fun s ↦ N k s ω) (Set.Ioi u) u := hrc k u
      rwa [ContinuousWithinAt, nhds_discrete, tendsto_pure] at hk] with v hv
    exact Finset.sum_congr rfl fun k _ ↦ hv k

private def activeJumpStep {Ω E κ : Type*} [AddCommGroup E]
    (g : κ → ℝ → E → E) (N : κ → ℝ≥0 → Ω → ℕ) (ω : Ω) (τ : ℝ≥0) (x : E) : E := by
  classical
  exact if h : ∃ k : κ, ∀ s < τ, N k s ω < N k τ ω then
    x + g h.choose (τ : ℝ) x
  else x

private def jumpSDEStateAt {Ω E κ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Fintype κ]
    (f : ℝ → E → E) (g : κ → ℝ → E → E) (N : κ → ℝ≥0 → Ω → ℕ)
    (t₀ t : ℝ≥0) (x₀ : E) (ω : Ω) (m : ℕ) : E :=
  Nat.rec x₀ (fun j xj ↦
    let M := pooledCount N ω
    let τ₂ := jumpTimeSeq M t₀ t (j + 1)
    activeJumpStep g N ω τ₂ (nonautonomousODEFlow f (jumpTimeSeq M t₀ t j : ℝ) xj (τ₂ : ℝ))) m

/-- Sample-path solution flow $X(t_0, x_0, t, \omega)$ on a real Banach space $E$ to the
multi-channel Poisson jump-driven stochastic differential equation
$\mathrm{d}X_t = f(t, X_{t-})\,\mathrm{d}t + \sum_{k \in \kappa} g_k(t, X_{t-})\,\mathrm{d}N_k(t)$
with initial value $X(t_0) = x_0$, constructed pathwise from `ProbabilityTheory.jumpTimeSeq`
on the pooled count $M(s) = \sum_{k \in \kappa} N_k(s, \omega)$ and
`ODE.nonautonomousSolution`. Returns $x_0$ for $t < t_0$. -/
def multiPoissonJumpSDEFlow {Ω E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Finite κ]
    (f : ℝ → E → E) (g : κ → ℝ → E → E) (N : κ → ℝ≥0 → Ω → ℕ)
    (t₀ : ℝ≥0) (x₀ : E) (t : ℝ≥0) (ω : Ω) : E := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  exact if t₀ ≤ t then
    let M := pooledCount N ω
    let m := M t - M t₀
    nonautonomousODEFlow f (jumpTimeSeq M t₀ t m : ℝ) (jumpSDEStateAt f g N t₀ t x₀ ω m) (t : ℝ)
  else x₀

/-- Defining recursion for `ProbabilityTheory.multiPoissonJumpSDEFlow` on a `Fintype` index
set. -/
theorem multiPoissonJumpSDEFlow_def {Ω E κ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Fintype κ]
    {f : ℝ → E → E} (hfc : ∀ x, Continuous fun s ↦ f s x)
    {Lf : ℝ≥0} (hf_lip : ∀ s, LipschitzWith Lf (f s))
    (g : κ → ℝ → E → E) (N : κ → ℝ≥0 → Ω → ℕ)
    (t₀ : ℝ≥0) (x₀ : E) (t : ℝ≥0) (ω : Ω) :
    multiPoissonJumpSDEFlow f g N t₀ x₀ t ω =
      if t₀ ≤ t then
        let M := fun s ↦ ∑ k : κ, N k s ω
        let m := M t - M t₀
        let τm := jumpTimeSeq M t₀ t m
        let xm := Nat.rec x₀
          (fun j xj ↦
            let τ₁ := jumpTimeSeq M t₀ t j
            let τ₂ := jumpTimeSeq M t₀ t (j + 1)
            let xMinus := ODE.nonautonomousSolution f hfc hf_lip (τ₁ : ℝ) xj (τ₂ : ℝ)
            let _ := Classical.propDecidable
            if h : ∃ k : κ, ∀ s < τ₂, N k s ω < N k τ₂ ω then
              xMinus + g h.choose (τ₂ : ℝ) xMinus
            else xMinus)
          m
        ODE.nonautonomousSolution f hfc hf_lip (τm : ℝ) xm (t : ℝ)
      else x₀ := by
  classical
  unfold multiPoissonJumpSDEFlow
  have hfin : Fintype.ofFinite κ = ‹Fintype κ› := Subsingleton.elim _ _
  rw [hfin]
  split_ifs with ht
  · let m := ∑ k : κ, N k t ω - ∑ k : κ, N k t₀ ω
    rw [nonautonomousODEFlow_eq hfc hf_lip]
    suffices ∀ j : ℕ, jumpSDEStateAt f g N t₀ t x₀ ω j =
        Nat.rec x₀
          (fun j xj ↦
            let M := fun s ↦ ∑ k : κ, N k s ω
            let τ₁ := jumpTimeSeq M t₀ t j
            let τ₂ := jumpTimeSeq M t₀ t (j + 1)
            let xMinus := ODE.nonautonomousSolution f hfc hf_lip (τ₁ : ℝ) xj (τ₂ : ℝ)
            let _ := Classical.propDecidable
            if h : ∃ k : κ, ∀ s < τ₂, N k s ω < N k τ₂ ω then
              xMinus + g h.choose (τ₂ : ℝ) xMinus
            else xMinus)
          j from congrArg (fun z ↦
            ODE.nonautonomousSolution f hfc hf_lip
              (jumpTimeSeq (fun s ↦ ∑ k : κ, N k s ω) t₀ t m : ℝ) z (t : ℝ))
            (this m)
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change activeJumpStep g N ω (jumpTimeSeq (fun s ↦ ∑ k : κ, N k s ω) t₀ t (j + 1))
          (nonautonomousODEFlow f (jumpTimeSeq (fun s ↦ ∑ k : κ, N k s ω) t₀ t j : ℝ)
            (jumpSDEStateAt f g N t₀ t x₀ ω j)
            (jumpTimeSeq (fun s ↦ ∑ k : κ, N k s ω) t₀ t (j + 1) : ℝ)) = _
      rw [ih, nonautonomousODEFlow_eq hfc hf_lip]
      unfold activeJumpStep
      rfl
  · rfl

/-- At the initial time $t = t_0$, `ProbabilityTheory.multiPoissonJumpSDEFlow` equals $x_0$. -/
@[simp]
theorem multiPoissonJumpSDEFlow_self {Ω E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Finite κ]
    (f : ℝ → E → E) (g : κ → ℝ → E → E) (N : κ → ℝ≥0 → Ω → ℕ)
    (t₀ : ℝ≥0) (x₀ : E) (ω : Ω) :
    multiPoissonJumpSDEFlow f g N t₀ x₀ t₀ ω = x₀ := by
  unfold multiPoissonJumpSDEFlow
  simp [jumpSDEStateAt, nonautonomousODEFlow_self]

/-- Prior to the initial time ($t < t_0$), `ProbabilityTheory.multiPoissonJumpSDEFlow` returns
$x_0$. -/
theorem multiPoissonJumpSDEFlow_of_lt {Ω E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Finite κ]
    (f : ℝ → E → E) (g : κ → ℝ → E → E) (N : κ → ℝ≥0 → Ω → ℕ)
    {t₀ t : ℝ≥0} (ht : t < t₀) (x₀ : E) (ω : Ω) :
    multiPoissonJumpSDEFlow f g N t₀ x₀ t ω = x₀ := by
  unfold multiPoissonJumpSDEFlow
  rw [ite_eq_right]
  exact fun hle ↦ absurd hle (not_le_of_gt ht)

/-- When no jumps occur on $[t_0, t]$ ($\sum_k N_k(t) = \sum_k N_k(t_0)$),
`ProbabilityTheory.multiPoissonJumpSDEFlow` coincides with `ODE.nonautonomousSolution`. -/
theorem multiPoissonJumpSDEFlow_eq_of_count_eq {Ω E κ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Fintype κ]
    {f : ℝ → E → E} (hfc : ∀ x, Continuous fun s ↦ f s x)
    {Lf : ℝ≥0} (hf_lip : ∀ s, LipschitzWith Lf (f s))
    (g : κ → ℝ → E → E) (N : κ → ℝ≥0 → Ω → ℕ)
    {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (x₀ : E) {ω : Ω}
    (hcount : ∑ k : κ, N k t ω = ∑ k : κ, N k t₀ ω) :
    multiPoissonJumpSDEFlow f g N t₀ x₀ t ω =
      ODE.nonautonomousSolution f hfc hf_lip (t₀ : ℝ) x₀ (t : ℝ) := by
  rw [multiPoissonJumpSDEFlow_def hfc hf_lip, ite_eq_left ht]
  have hm : ∑ k : κ, N k t ω - ∑ k : κ, N k t₀ ω = 0 := by omega
  simp [hm, jumpTimeSeq_zero _ ht]

private lemma jumpTimeSeq_eq_of_le {M : ℝ≥0 → ℕ} (hmono : Monotone M)
    {t₀ u T : ℝ≥0} (ht₀u : t₀ ≤ u) (hut : u ≤ T) {j : ℕ} (hj : j ≤ M u - M t₀) :
    jumpTimeSeq M t₀ u j = jumpTimeSeq M t₀ T j := by
  have hle : M t₀ ≤ M u := hmono ht₀u
  rw [jumpTimeSeq_def, jumpTimeSeq_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨T, Or.inr rfl⟩ ?_
    rintro s (⟨⟨hs1, _⟩, hsM⟩ | rfl)
    · rcases le_total s u with hsu | hus
      · exact csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (Or.inl ⟨⟨hs1, hsu⟩, hsM⟩)
      · exact (csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (Or.inr rfl)).trans hus
    · exact (csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (Or.inr rfl)).trans hut
  · refine le_csInf ⟨u, Or.inr rfl⟩ ?_
    rintro s (⟨⟨hs1, hs2⟩, hsM⟩ | rfl)
    · exact csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (Or.inl ⟨⟨hs1, hs2.trans hut⟩, hsM⟩)
    · exact csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (Or.inl ⟨⟨ht₀u, hut⟩, by omega⟩)

private lemma apply_jumpTimeSeq_eq_of_isSimpleDisjointCounting {Ω κ : Type*} [Fintype κ]
    {N : κ → ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hpath : IsSimpleDisjointCounting (fun k s ↦ N k s ω))
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) {j : ℕ}
    (hj : j ≤ pooledCount N ω T - pooledCount N ω t₀) :
    pooledCount N ω (jumpTimeSeq (pooledCount N ω) t₀ T j) = pooledCount N ω t₀ + j := by
  classical
  rw [isSimpleDisjointCounting_iff] at hpath
  obtain ⟨_, hmono, hrc, hunit, hdisj⟩ := hpath
  have hMm := pooledCount_mono hmono
  have hMr := pooledCount_rc hrc
  induction j with
  | zero => rw [jumpTimeSeq_zero _ ht₀T, add_zero]
  | succ j ih =>
    have hge := le_apply_jumpTimeSeq hMm hMr ht₀T hj
    let τ := jumpTimeSeq (pooledCount N ω) t₀ T (j + 1)
    change pooledCount N ω τ = pooledCount N ω t₀ + (j + 1)
    change pooledCount N ω t₀ + (j + 1) ≤ pooledCount N ω τ at hge
    refine le_antisymm ?_ hge
    have hτ_mem : τ ∈ Set.Icc t₀ T := jumpTimeSeq_mem_Icc (pooledCount N ω) ht₀T (j + 1)
    have hτ_pos : 0 < τ := by
      by_contra h0
      have hτ0 : τ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
      have ht₀0 : t₀ = 0 := nonpos_iff_eq_zero.mp (hτ0 ▸ hτ_mem.1)
      simp [τ, hτ0, ht₀0] at hge
    have hex_jump : ∃ k : κ, ∀ s < τ, N k s ω < N k τ ω := by
      by_contra hnone; push Not at hnone
      choose sk hsk_lt hsk_ge using hnone
      let s₀ := max t₀ (Finset.univ.sup sk)
      have hs₀_lt : s₀ < τ := max_lt (lt_of_le_of_ne hτ_mem.1 fun h ↦ by
        simp [← h] at hge) ((Finset.sup_lt_iff hτ_pos).mpr fun k _ ↦ hsk_lt k)
      have hM_s₀ : pooledCount N ω s₀ ≤ pooledCount N ω t₀ + j :=
        apply_le_of_lt_jumpTimeSeq (le_max_left t₀ _) hs₀_lt
      have hM_le : pooledCount N ω τ ≤ pooledCount N ω s₀ := Finset.sum_le_sum fun k _ ↦
        (hsk_ge k).trans (hmono k (le_trans (Finset.le_sup (Finset.mem_univ k)) (le_max_right _ _)))
      omega
    obtain ⟨k₀, hk₀_jump⟩ := hex_jump
    obtain ⟨sk₀, hsk₀_lt, hsk₀_unit⟩ := hunit k₀ τ hτ_pos
    have hother : ∀ k : κ, k ≠ k₀ → ∃ uk < τ, N k uk ω = N k τ ω := fun k hne ↦
      hdisj k₀ k hne.symm τ hτ_pos hk₀_jump
    let u_fn : κ → ℝ≥0 := fun k ↦ if h : k = k₀ then sk₀ else (hother k h).choose
    have hu_lt : ∀ k, u_fn k < τ := fun k ↦ by
      dsimp [u_fn]; split_ifs with h
      · exact hsk₀_lt
      · exact (hother k h).choose_spec.1
    let s₁ := max t₀ (Finset.univ.sup u_fn)
    have hs₁_lt : s₁ < τ := max_lt (lt_of_le_of_ne hτ_mem.1 fun h ↦ by
      simp [← h] at hge) ((Finset.sup_lt_iff hτ_pos).mpr fun k _ ↦ hu_lt k)
    have hM_s₁ : pooledCount N ω s₁ ≤ pooledCount N ω t₀ + j :=
      apply_le_of_lt_jumpTimeSeq (le_max_left t₀ _) hs₁_lt
    have hsum_le : pooledCount N ω τ ≤ pooledCount N ω s₁ + 1 := by
      dsimp [pooledCount]
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ N k τ ω) (Finset.mem_univ k₀),
        ← Finset.add_sum_erase Finset.univ (fun k ↦ N k s₁ ω) (Finset.mem_univ k₀)]
      have hk₀_le : N k₀ τ ω ≤ N k₀ s₁ ω + 1 := by
        have hle : sk₀ ≤ s₁ := (show u_fn k₀ = sk₀ by simp [u_fn]) ▸
          le_trans (Finset.le_sup (Finset.mem_univ k₀)) (le_max_right _ _)
        exact hsk₀_unit.trans (Nat.add_le_add_right (hmono k₀ hle) 1)
      have hrest : ∑ k ∈ Finset.univ.erase k₀, N k τ ω =
          ∑ k ∈ Finset.univ.erase k₀, N k s₁ ω := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : k ≠ k₀ := Finset.ne_of_mem_erase hk
        have hle : u_fn k ≤ s₁ := le_trans (Finset.le_sup (Finset.mem_univ k)) (le_max_right _ _)
        have heq1 : N k (u_fn k) ω = N k τ ω := by
          dsimp [u_fn]; rw [dite_eq_right hne]; exact (hother k hne).choose_spec.2
        exact le_antisymm (heq1 ▸ hmono k hle) (hmono k (le_of_lt hs₁_lt))
      omega
    omega

private lemma jumpSDEStateAt_eq_of_le {Ω E κ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Fintype κ]
    {f : ℝ → E → E} {g : κ → ℝ → E → E} {N : κ → ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hpath : IsSimpleDisjointCounting (fun k s ↦ N k s ω))
    {t₀ u T : ℝ≥0} (ht₀u : t₀ ≤ u) (hut : u ≤ T) (x₀ : E)
    {j : ℕ} (hj : j ≤ pooledCount N ω u - pooledCount N ω t₀) :
    jumpSDEStateAt f g N t₀ u x₀ ω j = jumpSDEStateAt f g N t₀ T x₀ ω j := by
  rw [isSimpleDisjointCounting_iff] at hpath
  have hMm := pooledCount_mono hpath.2.1
  induction j with
  | zero => rfl
  | succ j ih =>
    have hstep_l : jumpSDEStateAt f g N t₀ u x₀ ω (j + 1) =
        activeJumpStep g N ω (jumpTimeSeq (pooledCount N ω) t₀ u (j + 1))
          (nonautonomousODEFlow f (jumpTimeSeq (pooledCount N ω) t₀ u j : ℝ)
            (jumpSDEStateAt f g N t₀ u x₀ ω j)
            (jumpTimeSeq (pooledCount N ω) t₀ u (j + 1) : ℝ)) := rfl
    have hstep_r : jumpSDEStateAt f g N t₀ T x₀ ω (j + 1) =
        activeJumpStep g N ω (jumpTimeSeq (pooledCount N ω) t₀ T (j + 1))
          (nonautonomousODEFlow f (jumpTimeSeq (pooledCount N ω) t₀ T j : ℝ)
            (jumpSDEStateAt f g N t₀ T x₀ ω j)
            (jumpTimeSeq (pooledCount N ω) t₀ T (j + 1) : ℝ)) := rfl
    rw [hstep_l, hstep_r, ih (Nat.le_of_succ_le hj),
      jumpTimeSeq_eq_of_le hMm ht₀u hut (Nat.le_of_succ_le hj),
      jumpTimeSeq_eq_of_le hMm ht₀u hut hj]

private lemma multiPoissonJumpSDEFlow_at_jumpTimeSeq {Ω E κ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Fintype κ]
    (f : ℝ → E → E) (g : κ → ℝ → E → E) (N : κ → ℝ≥0 → Ω → ℕ)
    {ω : Ω} (hpath : IsSimpleDisjointCounting (fun k s ↦ N k s ω))
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) (x₀ : E) {j : ℕ}
    (hj : j ≤ pooledCount N ω T - pooledCount N ω t₀) :
    multiPoissonJumpSDEFlow f g N t₀ x₀ (jumpTimeSeq (pooledCount N ω) t₀ T j) ω =
      jumpSDEStateAt f g N t₀ T x₀ ω j := by
  let M := pooledCount N ω
  let τ := jumpTimeSeq M t₀ T j
  have hτ_mem := jumpTimeSeq_mem_Icc M ht₀T j
  have hMτ := apply_jumpTimeSeq_eq_of_isSimpleDisjointCounting hpath ht₀T hj
  have hmτ : M τ - M t₀ = j := by dsimp [M, τ]; omega
  have hpath' := hpath
  rw [isSimpleDisjointCounting_iff] at hpath'
  unfold multiPoissonJumpSDEFlow
  rw [Subsingleton.elim (Fintype.ofFinite κ) ‹Fintype κ›, ite_eq_left hτ_mem.1]
  dsimp only
  change nonautonomousODEFlow f (jumpTimeSeq M t₀ τ (M τ - M t₀) : ℝ)
      (jumpSDEStateAt f g N t₀ τ x₀ ω (M τ - M t₀)) (τ : ℝ) =
    jumpSDEStateAt f g N t₀ T x₀ ω j
  have hmτ' : pooledCount N ω (jumpTimeSeq M t₀ T j) - pooledCount N ω t₀ = j := hmτ
  rw [hmτ, jumpTimeSeq_eq_of_le (pooledCount_mono hpath'.2.1) hτ_mem.1 hτ_mem.2
      (Nat.le_of_eq hmτ'.symm),
    nonautonomousODEFlow_self,
    jumpSDEStateAt_eq_of_le hpath hτ_mem.1 hτ_mem.2 x₀ (Nat.le_of_eq hmτ'.symm)]

/-- Along any simple disjoint counting sample path, `ProbabilityTheory.multiPoissonJumpSDEFlow`
evolves purely along `ODE.nonautonomousSolution` on every inter-jump interval
$[\tau_j, \tau_{j+1})$ (and $[\tau_m, T]$). -/
theorem multiPoissonJumpSDEFlow_eq_nonautonomousSolution_of_mem_Ico {Ω E κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype κ]
    {f : ℝ → E → E} (hfc : ∀ x, Continuous fun s ↦ f s x)
    {Lf : ℝ≥0} (hf_lip : ∀ s, LipschitzWith Lf (f s))
    (g : κ → ℝ → E → E) (N : κ → ℝ≥0 → Ω → ℕ)
    {ω : Ω} (hpath : IsSimpleDisjointCounting (fun k s ↦ N k s ω))
    {t₀ T u : ℝ≥0} (ht₀T : t₀ ≤ T) (x₀ : E) {j : ℕ}
    (hj : j ≤ ∑ k : κ, N k T ω - ∑ k : κ, N k t₀ ω)
    (hlu : jumpTimeSeq (fun s ↦ ∑ k : κ, N k s ω) t₀ T j ≤ u)
    (hut : u ≤ T)
    (hu_lt : j < ∑ k : κ, N k T ω - ∑ k : κ, N k t₀ ω →
      u < jumpTimeSeq (fun s ↦ ∑ k : κ, N k s ω) t₀ T (j + 1)) :
    multiPoissonJumpSDEFlow f g N t₀ x₀ u ω =
      ODE.nonautonomousSolution f hfc hf_lip
        (jumpTimeSeq (fun s ↦ ∑ k : κ, N k s ω) t₀ T j : ℝ)
        (multiPoissonJumpSDEFlow f g N t₀ x₀
          (jumpTimeSeq (fun s ↦ ∑ k : κ, N k s ω) t₀ T j) ω)
        (u : ℝ) := by
  let M := pooledCount N ω
  change j ≤ M T - M t₀ at hj
  have hpath' := hpath
  rw [isSimpleDisjointCounting_iff] at hpath'
  have hMm := pooledCount_mono hpath'.2.1
  have ht₀u : t₀ ≤ u := (jumpTimeSeq_mem_Icc M ht₀T j).1.trans hlu
  have hMu_ge : M t₀ + j ≤ M u :=
    (apply_jumpTimeSeq_eq_of_isSimpleDisjointCounting hpath ht₀T hj) ▸ hMm hlu
  have hMu_le : M u ≤ M t₀ + j := by
    by_cases hlt : j < M T - M t₀
    · exact apply_le_of_lt_jumpTimeSeq ht₀u (hu_lt hlt)
    · have hMT : M u ≤ M T := hMm hut
      have h0T : M t₀ ≤ M T := hMm ht₀T
      omega
  have hmu : M u - M t₀ = j := by omega
  have hmu' : pooledCount N ω u - pooledCount N ω t₀ = j := hmu
  change multiPoissonJumpSDEFlow f g N t₀ x₀ u ω =
    ODE.nonautonomousSolution f hfc hf_lip (jumpTimeSeq M t₀ T j : ℝ)
      (multiPoissonJumpSDEFlow f g N t₀ x₀ (jumpTimeSeq M t₀ T j) ω) (u : ℝ)
  rw [multiPoissonJumpSDEFlow_at_jumpTimeSeq f g N hpath ht₀T x₀ hj]
  unfold multiPoissonJumpSDEFlow
  rw [Subsingleton.elim (Fintype.ofFinite κ) ‹Fintype κ›, ite_eq_left ht₀u]
  dsimp only
  change nonautonomousODEFlow f (jumpTimeSeq M t₀ u (M u - M t₀) : ℝ)
      (jumpSDEStateAt f g N t₀ u x₀ ω (M u - M t₀)) (u : ℝ) =
    ODE.nonautonomousSolution f hfc hf_lip (jumpTimeSeq M t₀ T j : ℝ)
      (jumpSDEStateAt f g N t₀ T x₀ ω j) (u : ℝ)
  rw [nonautonomousODEFlow_eq hfc hf_lip, hmu,
    jumpTimeSeq_eq_of_le hMm ht₀u hut (hmu' ▸ le_rfl),
    jumpSDEStateAt_eq_of_le hpath ht₀u hut x₀ (hmu' ▸ le_rfl)]

/-- At each positive jump time $\tau_{j+1}$ ($j < M(T) - M(t_0)$) of a simple disjoint counting
path, a unique channel $k \in \kappa$ jumps by $+1$ while all other channels remain constant, and
`ProbabilityTheory.multiPoissonJumpSDEFlow` updates the left limit $X_{\tau_{j+1}-}$ by
$X_{\tau_{j+1}-} + g_k(\tau_{j+1}, X_{\tau_{j+1}-})$. -/
theorem multiPoissonJumpSDEFlow_jump_reset {Ω E κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype κ]
    {f : ℝ → E → E} (hfc : ∀ x, Continuous fun s ↦ f s x)
    {Lf : ℝ≥0} (hf_lip : ∀ s, LipschitzWith Lf (f s))
    (g : κ → ℝ → E → E) (N : κ → ℝ≥0 → Ω → ℕ)
    {ω : Ω} (hpath : IsSimpleDisjointCounting (fun k s ↦ N k s ω))
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) (x₀ : E) {j : ℕ}
    (hj : j < ∑ k : κ, N k T ω - ∑ k : κ, N k t₀ ω) :
    let M := fun s ↦ ∑ k : κ, N k s ω
    let τ₁ := jumpTimeSeq M t₀ T j
    let τ₂ := jumpTimeSeq M t₀ T (j + 1)
    let xMinus := ODE.nonautonomousSolution f hfc hf_lip (τ₁ : ℝ)
      (multiPoissonJumpSDEFlow f g N t₀ x₀ τ₁ ω) (τ₂ : ℝ)
    (∃! k : κ, ∀ s < τ₂, N k s ω < N k τ₂ ω) ∧
      ∀ k : κ, (∀ s < τ₂, N k s ω < N k τ₂ ω) →
        multiPoissonJumpSDEFlow f g N t₀ x₀ τ₂ ω = xMinus + g k (τ₂ : ℝ) xMinus ∧
          N k τ₂ ω = N k τ₁ ω + 1 ∧
          ∀ k' ≠ k, N k' τ₂ ω = N k' τ₁ ω := by
  classical
  have hpath' := hpath
  rw [isSimpleDisjointCounting_iff] at hpath'
  obtain ⟨_, hm_path, _, _, hdisj_path⟩ := hpath'
  let M := pooledCount N ω
  let τ₁ := jumpTimeSeq M t₀ T j
  let τ₂ := jumpTimeSeq M t₀ T (j + 1)
  have hM₁ : M τ₁ = M t₀ + j :=
    apply_jumpTimeSeq_eq_of_isSimpleDisjointCounting hpath ht₀T (Nat.le_of_lt hj)
  have hM₂ : M τ₂ = M t₀ + (j + 1) := apply_jumpTimeSeq_eq_of_isSimpleDisjointCounting hpath ht₀T hj
  have hτ₁_lt_τ₂ : τ₁ < τ₂ := by
    by_contra hle
    have hle' : M τ₂ ≤ M τ₁ := Finset.sum_le_sum fun k _ ↦ hm_path k (not_lt.mp hle)
    omega
  have hτ₂_pos : 0 < τ₂ := lt_of_le_of_lt bot_le hτ₁_lt_τ₂
  have hex : ∃ k : κ, ∀ s < τ₂, N k s ω < N k τ₂ ω := by
    by_contra hnone; push Not at hnone
    choose sk hsk_lt hsk_ge using hnone
    let s₀ := max τ₁ (Finset.univ.sup sk)
    have hs₀_lt : s₀ < τ₂ := max_lt hτ₁_lt_τ₂ ((Finset.sup_lt_iff hτ₂_pos).mpr fun k _ ↦ hsk_lt k)
    have hM_le : M τ₂ ≤ M s₀ := Finset.sum_le_sum fun k _ ↦
      (hsk_ge k).trans (hm_path k (le_trans (Finset.le_sup (Finset.mem_univ k)) (le_max_right _ _)))
    have hM_s₀ : M s₀ ≤ M t₀ + j :=
      apply_le_of_lt_jumpTimeSeq ((jumpTimeSeq_mem_Icc M ht₀T j).1.trans (le_max_left _ _)) hs₀_lt
    omega
  refine ⟨?_, ?_⟩
  · obtain ⟨k₀, hk₀⟩ := hex
    refine ⟨k₀, hk₀, fun k hk ↦ ?_⟩
    by_contra hne
    change k ≠ k₀ at hne
    obtain ⟨s, hs_lt, hs_eq⟩ := hdisj_path k₀ k hne.symm τ₂ hτ₂_pos hk₀
    have hk_lt := hk s hs_lt
    change N k s ω < N k τ₂ ω at hk_lt
    omega
  · intro k hk
    have hstate : multiPoissonJumpSDEFlow f g N t₀ x₀ τ₂ ω =
        ODE.nonautonomousSolution f hfc hf_lip (τ₁ : ℝ)
            (multiPoissonJumpSDEFlow f g N t₀ x₀ τ₁ ω) (τ₂ : ℝ) +
          g k (τ₂ : ℝ)
            (ODE.nonautonomousSolution f hfc hf_lip (τ₁ : ℝ)
              (multiPoissonJumpSDEFlow f g N t₀ x₀ τ₁ ω) (τ₂ : ℝ)) := by
      rw [multiPoissonJumpSDEFlow_at_jumpTimeSeq f g N hpath ht₀T x₀ hj,
        multiPoissonJumpSDEFlow_at_jumpTimeSeq f g N hpath ht₀T x₀ (Nat.le_of_lt hj)]
      simp only [jumpSDEStateAt, activeJumpStep]
      rw [dite_eq_left hex, nonautonomousODEFlow_eq hfc hf_lip]
      have hchoose : hex.choose = k := by
        by_contra hne
        obtain ⟨s, hs_lt, hs_eq⟩ := hdisj_path k hex.choose (Ne.symm hne) τ₂ hτ₂_pos hk
        have hch := hex.choose_spec s hs_lt
        omega
      rw [hchoose]
    have hother : ∀ k' ≠ k, N k' τ₂ ω = N k' τ₁ ω := by
      intro k' hne
      obtain ⟨s, hs_lt, hs_eq⟩ := hdisj_path k k' hne.symm τ₂ hτ₂_pos hk
      let u := max τ₁ s
      have hu_lt : u < τ₂ := max_lt hτ₁_lt_τ₂ hs_lt
      have hMu : M u = M t₀ + j := le_antisymm
        (apply_le_of_lt_jumpTimeSeq
          ((jumpTimeSeq_mem_Icc M ht₀T j).1.trans (le_max_left _ _)) hu_lt)
        (hM₁ ▸ Finset.sum_le_sum fun i _ ↦ hm_path i (le_max_left τ₁ s))
      have hdiff_zero : ∑ i ∈ Finset.univ, (N i u ω - N i τ₁ ω) = 0 := by
        rw [Finset.sum_tsub_distrib Finset.univ (f := fun i ↦ N i u ω) (g := fun i ↦ N i τ₁ ω)
          (fun i _ ↦ hm_path i (le_max_left τ₁ s))]
        change M u - M τ₁ = 0; omega
      have hk'_u : N k' u ω = N k' τ₁ ω := by
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hdiff_zero k'
          (Finset.mem_univ k')
        have hle : N k' τ₁ ω ≤ N k' u ω := hm_path k' (le_max_left τ₁ s)
        omega
      have hk'_le : N k' τ₂ ω ≤ N k' u ω := hs_eq ▸ hm_path k' (le_max_right τ₁ s)
      have hk'_ge : N k' τ₁ ω ≤ N k' τ₂ ω := hm_path k' (le_of_lt hτ₁_lt_τ₂)
      omega
    have hk_eq : N k τ₂ ω = N k τ₁ ω + 1 := by
      have hsplit₂ := Finset.add_sum_erase Finset.univ (fun i ↦ N i τ₂ ω) (Finset.mem_univ k)
      have hsplit₁ := Finset.add_sum_erase Finset.univ (fun i ↦ N i τ₁ ω) (Finset.mem_univ k)
      have hrest : ∑ i ∈ Finset.univ.erase k, N i τ₂ ω = ∑ i ∈ Finset.univ.erase k, N i τ₁ ω :=
        Finset.sum_congr rfl fun i hi ↦ hother i (Finset.ne_of_mem_erase hi)
      have hsum_eq : ∑ i ∈ Finset.univ, N i τ₂ ω = ∑ i ∈ Finset.univ, N i τ₁ ω + 1 := by
        change M τ₂ = M τ₁ + 1; omega
      linarith
    exact ⟨hstate, hk_eq, hother⟩

/-- Single-jump sample-path characterization: on any simple disjoint counting path where the
pooled count increases by $+1$ on $[t_0, t]$ due to channel $k_0$, there is a jump time
$\tau \in (t_0, t]$ such that `ProbabilityTheory.multiPoissonJumpSDEFlow` flows via
`ODE.nonautonomousSolution` from $t_0$ to $\tau$, jumps by $g_{k_0}(\tau, \cdot)$, and
flows via `ODE.nonautonomousSolution` from $\tau$ to $t$. -/
theorem multiPoissonJumpSDEFlow_eq_single_jump {Ω E κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype κ]
    {f : ℝ → E → E} (hfc : ∀ x, Continuous fun s ↦ f s x)
    {Lf : ℝ≥0} (hf_lip : ∀ s, LipschitzWith Lf (f s))
    (g : κ → ℝ → E → E) (N : κ → ℝ≥0 → Ω → ℕ)
    {ω : Ω} (hpath : IsSimpleDisjointCounting (fun k s ↦ N k s ω))
    {t₀ t : ℝ≥0} (ht₀t : t₀ ≤ t) (x₀ : E) (k₀ : κ)
    (hsum : ∑ k : κ, N k t ω = ∑ k : κ, N k t₀ ω + 1)
    (hk₀ : N k₀ t ω = N k₀ t₀ ω + 1) :
    ∃ τ : ℝ≥0, t₀ < τ ∧ τ ≤ t ∧
      multiPoissonJumpSDEFlow f g N t₀ x₀ t ω =
        ODE.nonautonomousSolution f hfc hf_lip (τ : ℝ)
          (ODE.nonautonomousSolution f hfc hf_lip (t₀ : ℝ) x₀ (τ : ℝ) +
            g k₀ (τ : ℝ) (ODE.nonautonomousSolution f hfc hf_lip (t₀ : ℝ) x₀ (τ : ℝ)))
          (t : ℝ) := by
  classical
  have hpath' := hpath
  rw [isSimpleDisjointCounting_iff] at hpath'
  obtain ⟨_, hm_path, _, _, _⟩ := hpath'
  have hj : 0 < ∑ k : κ, N k t ω - ∑ k : κ, N k t₀ ω := by omega
  obtain ⟨⟨k, hk_jump, _⟩, hk_all⟩ :=
    multiPoissonJumpSDEFlow_jump_reset hfc hf_lip g N hpath ht₀t x₀ hj
  let M := fun s ↦ ∑ i : κ, N i s ω
  let τ : ℝ≥0 := jumpTimeSeq M t₀ t 1
  have hτ0 : jumpTimeSeq M t₀ t 0 = t₀ := jumpTimeSeq_zero M ht₀t
  have hflow0 : multiPoissonJumpSDEFlow f g N t₀ x₀ t₀ ω = x₀ :=
    multiPoissonJumpSDEFlow_self f g N t₀ x₀ ω
  obtain ⟨hreset, hk_τ, _⟩ := hk_all k hk_jump
  change multiPoissonJumpSDEFlow f g N t₀ x₀ τ ω =
    ODE.nonautonomousSolution f hfc hf_lip (jumpTimeSeq M t₀ t 0 : ℝ)
      (multiPoissonJumpSDEFlow f g N t₀ x₀ (jumpTimeSeq M t₀ t 0) ω) (τ : ℝ) +
    g k (τ : ℝ) (ODE.nonautonomousSolution f hfc hf_lip (jumpTimeSeq M t₀ t 0 : ℝ)
      (multiPoissonJumpSDEFlow f g N t₀ x₀ (jumpTimeSeq M t₀ t 0) ω) (τ : ℝ)) at hreset
  change N k τ ω = N k (jumpTimeSeq M t₀ t 0) ω + 1 at hk_τ
  rw [hτ0] at hreset hk_τ
  rw [hflow0] at hreset
  have hk_eq : k = k₀ := by
    by_contra hne
    have hle_k : N k t₀ ω + 1 ≤ N k t ω := hk_τ ▸ hm_path k (jumpTimeSeq_mem_Icc M ht₀t 1).2
    have hsum_ge : ∑ i : κ, N i t₀ ω + 2 ≤ ∑ i : κ, N i t ω := by
      have h1 : ∀ i ∈ (Finset.univ : Finset κ),
          (if i = k ∨ i = k₀ then N i t₀ ω + 1 else N i t₀ ω) ≤ N i t ω := by
        intro i _
        split_ifs with h
        · rcases h with rfl | rfl
          · exact hle_k
          · omega
        · exact hm_path i ht₀t
      have h2 : ∑ i : κ, (if i = k ∨ i = k₀ then N i t₀ ω + 1 else N i t₀ ω) =
          ∑ i : κ, N i t₀ ω + 2 := by
        have hsplit : (fun i : κ ↦ if i = k ∨ i = k₀ then N i t₀ ω + 1 else N i t₀ ω) =
            fun i : κ ↦ N i t₀ ω + (if i = k then 1 else 0) + (if i = k₀ then 1 else 0) := by
          ext i; by_cases hik : i = k <;> by_cases hik₀ : i = k₀ <;>
            simp [hik, hik₀, hne, Ne.symm hne]
        rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp
      exact h2 ▸ Finset.sum_le_sum h1
    omega
  subst hk_eq
  have hτ_mem := jumpTimeSeq_mem_Icc M ht₀t 1
  have hτ_gt : t₀ < τ := by
    refine lt_of_le_of_ne hτ_mem.1 ?_
    intro heq
    simp [τ, ← heq] at hk_τ
  have htail := multiPoissonJumpSDEFlow_eq_nonautonomousSolution_of_mem_Ico hfc hf_lip g N
    hpath ht₀t x₀ (u := t) (j := 1) (by omega) hτ_mem.2 le_rfl (fun hlt ↦ by omega)
  change multiPoissonJumpSDEFlow f g N t₀ x₀ t ω =
    ODE.nonautonomousSolution f hfc hf_lip (τ : ℝ)
      (multiPoissonJumpSDEFlow f g N t₀ x₀ τ ω) (t : ℝ) at htail
  refine ⟨τ, hτ_gt, hτ_mem.2, ?_⟩
  rw [htail, hreset]

/-- Flow cocycle property: along any simple disjoint counting sample path, evolving from $t_0$ to
$s$ and then from $s$ to $t$ coincides with evolving directly from $t_0$ to $t$ for
$t_0 \le s \le t$. -/
theorem multiPoissonJumpSDEFlow_trans {Ω E κ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Finite κ]
    {f : ℝ → E → E} (hfc : ∀ x, Continuous fun s ↦ f s x)
    {Lf : ℝ≥0} (hf_lip : ∀ s, LipschitzWith Lf (f s))
    (g : κ → ℝ → E → E) (N : κ → ℝ≥0 → Ω → ℕ)
    {ω : Ω} (hpath : IsSimpleDisjointCounting (fun k u ↦ N k u ω))
    {t₀ s t : ℝ≥0} (ht₀s : t₀ ≤ s) (hst : s ≤ t) (x₀ : E) :
    multiPoissonJumpSDEFlow f g N s (multiPoissonJumpSDEFlow f g N t₀ x₀ s ω) t ω =
      multiPoissonJumpSDEFlow f g N t₀ x₀ t ω := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  have hpath' := hpath
  rw [isSimpleDisjointCounting_iff] at hpath'
  obtain ⟨_, hm_path, hrc_path, _, hdisj_path⟩ := hpath'
  let M := pooledCount N ω
  have hMm := pooledCount_mono hm_path
  have hMr := pooledCount_rc hrc_path
  let j₀ := M s - M t₀
  let m := M t - M s
  have hMs_ge : M t₀ ≤ M s := hMm ht₀s
  have hMt_ge : M s ≤ M t := hMm hst
  have hj₀_def : j₀ = M s - M t₀ := rfl
  have hm_def : m = M t - M s := rfl
  have hτj₀_le_s : jumpTimeSeq M t₀ t j₀ ≤ s := by
    rw [jumpTimeSeq_def]
    exact csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (Or.inl ⟨⟨ht₀s, hst⟩, by omega⟩)
  have hs_lt : j₀ < M t - M t₀ → s < jumpTimeSeq M t₀ t (j₀ + 1) := fun hlt ↦ by
    by_contra hle
    have h1 := (le_apply_jumpTimeSeq hMm hMr (ht₀s.trans hst) hlt).trans (hMm (not_lt.mp hle))
    change M t₀ + (j₀ + 1) ≤ M s at h1
    omega
  have hflow_s_ode : multiPoissonJumpSDEFlow f g N t₀ x₀ s ω =
      nonautonomousODEFlow f (jumpTimeSeq M t₀ t j₀ : ℝ)
        (jumpSDEStateAt f g N t₀ t x₀ ω j₀) (s : ℝ) := by
    have hflow_s := multiPoissonJumpSDEFlow_eq_nonautonomousSolution_of_mem_Ico hfc hf_lip g N
      hpath (ht₀s.trans hst) x₀ (Nat.sub_le_sub_right hMt_ge _) hτj₀_le_s hst hs_lt
    have hat_j₀ := multiPoissonJumpSDEFlow_at_jumpTimeSeq f g N
      hpath (ht₀s.trans hst) x₀ (Nat.sub_le_sub_right hMt_ge _)
    rw [hflow_s, nonautonomousODEFlow_eq hfc hf_lip]
    change ODE.nonautonomousSolution f hfc hf_lip (jumpTimeSeq M t₀ t j₀ : ℝ)
      (multiPoissonJumpSDEFlow f g N t₀ x₀ (jumpTimeSeq M t₀ t j₀) ω) (s : ℝ) = _
    rw [hat_j₀]
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · have hcount_eq : ∑ k : κ, N k t ω = ∑ k : κ, N k s ω := by
      change M t = M s; omega
    rw [multiPoissonJumpSDEFlow_eq_of_count_eq hfc hf_lip g N hst _ hcount_eq, hflow_s_ode,
      nonautonomousODEFlow_eq hfc hf_lip, ODE.nonautonomousSolution_trans]
    unfold multiPoissonJumpSDEFlow
    rw [Subsingleton.elim (Fintype.ofFinite κ) ‹Fintype κ›, ite_eq_left (ht₀s.trans hst)]
    dsimp only
    have hjm : M t - M t₀ = j₀ := by omega
    change ODE.nonautonomousSolution f hfc hf_lip (jumpTimeSeq M t₀ t j₀ : ℝ)
        (jumpSDEStateAt f g N t₀ t x₀ ω j₀) (t : ℝ) =
      nonautonomousODEFlow f (jumpTimeSeq M t₀ t (M t - M t₀) : ℝ)
        (jumpSDEStateAt f g N t₀ t x₀ ω (M t - M t₀)) (t : ℝ)
    rw [hjm, nonautonomousODEFlow_eq hfc hf_lip]
  · have hτ_shift : ∀ i, 1 ≤ i → i ≤ m → jumpTimeSeq M s t i = jumpTimeSeq M t₀ t (j₀ + i) := by
      intro i hi1 hi
      rw [jumpTimeSeq_def, jumpTimeSeq_def]
      refine le_antisymm ?_ ?_
      · refine le_csInf ⟨t, Or.inr rfl⟩ ?_
        rintro u (⟨⟨_, hut⟩, huM⟩ | rfl)
        · by_cases hsu : s ≤ u
          · exact csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (Or.inl ⟨⟨hsu, hut⟩, by omega⟩)
          · have hu_le : M u ≤ M s := hMm (le_of_lt (not_le.mp hsu)); omega
        · exact csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (Or.inr rfl)
      · refine le_csInf ⟨t, Or.inr rfl⟩ ?_
        rintro u (⟨⟨hsu, hut⟩, huM⟩ | rfl)
        · exact csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (Or.inl ⟨⟨ht₀s.trans hsu, hut⟩, by omega⟩)
        · exact csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (Or.inr rfl)
    have hstate_shift : ∀ i, 1 ≤ i → i ≤ m →
        jumpSDEStateAt f g N s t (multiPoissonJumpSDEFlow f g N t₀ x₀ s ω) ω i =
          jumpSDEStateAt f g N t₀ t x₀ ω (j₀ + i) := by
      intro i hi1 hi
      induction i with
      | zero => omega
      | succ i ih =>
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · change activeJumpStep g N ω (jumpTimeSeq M s t 1)
              (nonautonomousODEFlow f (jumpTimeSeq M s t 0 : ℝ)
                (multiPoissonJumpSDEFlow f g N t₀ x₀ s ω)
                (jumpTimeSeq M s t 1 : ℝ)) =
            activeJumpStep g N ω (jumpTimeSeq M t₀ t (j₀ + 1))
              (nonautonomousODEFlow f (jumpTimeSeq M t₀ t j₀ : ℝ)
                (jumpSDEStateAt f g N t₀ t x₀ ω j₀)
                (jumpTimeSeq M t₀ t (j₀ + 1) : ℝ))
          rw [jumpTimeSeq_zero M hst, hflow_s_ode, nonautonomousODEFlow_trans hfc hf_lip,
            hτ_shift 1 le_rfl hi]
        · have hstep_l :
              jumpSDEStateAt f g N s t (multiPoissonJumpSDEFlow f g N t₀ x₀ s ω) ω (i + 1) =
              activeJumpStep g N ω (jumpTimeSeq M s t (i + 1))
                (nonautonomousODEFlow f (jumpTimeSeq M s t i : ℝ)
                  (jumpSDEStateAt f g N s t (multiPoissonJumpSDEFlow f g N t₀ x₀ s ω) ω i)
                  (jumpTimeSeq M s t (i + 1) : ℝ)) := rfl
          have hstep_r : jumpSDEStateAt f g N t₀ t x₀ ω (j₀ + (i + 1)) =
              activeJumpStep g N ω (jumpTimeSeq M t₀ t (j₀ + i + 1))
                (nonautonomousODEFlow f (jumpTimeSeq M t₀ t (j₀ + i) : ℝ)
                  (jumpSDEStateAt f g N t₀ t x₀ ω (j₀ + i))
                  (jumpTimeSeq M t₀ t (j₀ + i + 1) : ℝ)) := by
            rw [← Nat.add_assoc]; rfl
          have hτ_succ : jumpTimeSeq M s t (i + 1) = jumpTimeSeq M t₀ t (j₀ + i + 1) :=
            (hτ_shift (i + 1) (Nat.le_add_left 1 i) hi).trans (by rw [Nat.add_assoc])
          rw [hstep_l, hstep_r, ih hipos (Nat.le_of_succ_le hi),
            hτ_shift i hipos (Nat.le_of_succ_le hi), hτ_succ]
    unfold multiPoissonJumpSDEFlow
    rw [Subsingleton.elim (Fintype.ofFinite κ) ‹Fintype κ›, ite_eq_left hst,
      ite_eq_left (ht₀s.trans hst)]
    dsimp only
    change nonautonomousODEFlow f (jumpTimeSeq M s t m : ℝ)
        (jumpSDEStateAt f g N s t (multiPoissonJumpSDEFlow f g N t₀ x₀ s ω) ω m) (t : ℝ) =
      nonautonomousODEFlow f (jumpTimeSeq M t₀ t (M t - M t₀) : ℝ)
        (jumpSDEStateAt f g N t₀ t x₀ ω (M t - M t₀)) (t : ℝ)
    have hsum_m : j₀ + m = M t - M t₀ := by omega
    rw [hτ_shift m hmpos le_rfl, hstate_shift m hmpos le_rfl, hsum_m]

/-- If all counting paths are monotone and the pooled count is constant on $[v_1, v_2]$ with
$t_0 \le v_1 \le v_2$, then on $[v_1, v_2]$ `ProbabilityTheory.multiPoissonJumpSDEFlow`
coincides with `ODE.nonautonomousSolution` started from the state at $v_1$. -/
theorem multiPoissonJumpSDEFlow_eq_on_const_count {Ω E κ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Fintype κ]
    {f : ℝ → E → E} (hfc : ∀ x, Continuous fun s ↦ f s x)
    {Lf : ℝ≥0} (hf_lip : ∀ s, LipschitzWith Lf (f s))
    (g : κ → ℝ → E → E) (N : κ → ℝ≥0 → Ω → ℕ)
    {ω : Ω} (hpath : IsSimpleDisjointCounting (fun k s ↦ N k s ω))
    {t₀ v₁ v₂ : ℝ≥0} (ht₀v₁ : t₀ ≤ v₁) (_hv₁₂ : v₁ ≤ v₂) (x₀ : E)
    (hconst : ∑ k : κ, N k v₂ ω = ∑ k : κ, N k v₁ ω) :
    ∀ v ∈ Set.Icc v₁ v₂,
      multiPoissonJumpSDEFlow f g N t₀ x₀ v ω =
        ODE.nonautonomousSolution f hfc hf_lip (v₁ : ℝ)
          (multiPoissonJumpSDEFlow f g N t₀ x₀ v₁ ω) (v : ℝ) := by
  have hpath' := hpath
  rw [isSimpleDisjointCounting_iff] at hpath'
  obtain ⟨_, hm_path, _, _, _⟩ := hpath'
  intro v hv
  have hle1 : ∑ k : κ, N k v₁ ω ≤ ∑ k : κ, N k v ω :=
    Finset.sum_le_sum fun k _ ↦ hm_path k hv.1
  have hle2 : ∑ k : κ, N k v ω ≤ ∑ k : κ, N k v₂ ω :=
    Finset.sum_le_sum fun k _ ↦ hm_path k hv.2
  have hv_count : ∑ k : κ, N k v ω = ∑ k : κ, N k v₁ ω := by omega
  rw [← multiPoissonJumpSDEFlow_trans hfc hf_lip g N hpath ht₀v₁ hv.1 x₀,
    multiPoissonJumpSDEFlow_eq_of_count_eq hfc hf_lip g N hv.1 _ hv_count]

/-- Pathwise exponential growth bound for `ProbabilityTheory.multiPoissonJumpSDEFlow` under
global Lipschitz and linear-growth bounds on $f$ and $(g_k)_{k \in \kappa}$. -/
theorem norm_multiPoissonJumpSDEFlow_le {Ω E κ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Fintype κ]
    {f : ℝ → E → E} (hfc : ∀ x, Continuous fun s ↦ f s x)
    {Lf Bf : ℝ≥0} (hf_lip : ∀ s, LipschitzWith Lf (f s))
    (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0}
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖)
    (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    (N : κ → ℝ≥0 → Ω → ℕ) {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (x₀ : E) (ω : Ω) :
    1 + ‖multiPoissonJumpSDEFlow f g N t₀ x₀ t ω‖ ≤
      (1 + ‖x₀‖) * Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((t : ℝ) - (t₀ : ℝ))) *
        (1 + (Lg : ℝ) + (Bg : ℝ)) ^ (∑ k : κ, N k t ω - ∑ k : κ, N k t₀ ω) := by
  have hode_step : ∀ {a b : ℝ} (hab : a ≤ b) (x : E),
      1 + ‖nonautonomousODEFlow f a x b‖ ≤
        (1 + ‖x‖) * Real.exp (((Lf : ℝ) + (Bf : ℝ)) * (b - a)) := by
    intro a b hab x
    rw [nonautonomousODEFlow_eq hfc hf_lip]
    have h1 := norm_nonautonomousSolution_le hfc hf_lip hf_zero a b x
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h1
    have h2 : 1 ≤ Real.exp ((Lf : ℝ) * (b - a)) := Real.one_le_exp (by positivity)
    have h3 : 1 + ‖x‖ + (Bf : ℝ) * (b - a) ≤ (1 + ‖x‖) * (1 + (Bf : ℝ) * (b - a)) := by
      nlinarith [norm_nonneg x, show (0 : ℝ) ≤ (Bf : ℝ) * (b - a) by positivity]
    have h4 : 1 + (Bf : ℝ) * (b - a) ≤ Real.exp ((Bf : ℝ) * (b - a)) := by
      linarith [Real.add_one_le_exp ((Bf : ℝ) * (b - a))]
    have h34 : 1 + ‖x‖ + (Bf : ℝ) * (b - a) ≤ (1 + ‖x‖) * Real.exp ((Bf : ℝ) * (b - a)) :=
      h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    calc 1 + ‖ODE.nonautonomousSolution f hfc hf_lip a x b‖
      _ ≤ (1 + ‖x‖ + (Bf : ℝ) * (b - a)) * Real.exp ((Lf : ℝ) * (b - a)) := by linarith
      _ ≤ (1 + ‖x‖) * Real.exp ((Bf : ℝ) * (b - a)) * Real.exp ((Lf : ℝ) * (b - a)) := by gcongr
      _ = (1 + ‖x‖) * Real.exp (((Lf : ℝ) + (Bf : ℝ)) * (b - a)) := by
          rw [mul_assoc, ← Real.exp_add]
          exact congrArg ((1 + ‖x‖) * Real.exp ·) (by ring)
  let M := pooledCount N ω
  let m := M t - M t₀
  have hrec : ∀ j ≤ m, 1 + ‖jumpSDEStateAt f g N t₀ t x₀ ω j‖ ≤
      (1 + ‖x₀‖) * Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((jumpTimeSeq M t₀ t j : ℝ) - (t₀ : ℝ))) *
        (1 + (Lg : ℝ) + (Bg : ℝ)) ^ j := by
    intro j hj; induction j with
    | zero =>
      rw [jumpTimeSeq_zero M ht, sub_self, mul_zero, Real.exp_zero, pow_zero, mul_one, mul_one]
      exact le_rfl
    | succ j ih =>
      simp only [jumpSDEStateAt]
      let τ₁ := jumpTimeSeq M t₀ t j
      let τ₂ := jumpTimeSeq M t₀ t (j + 1)
      let xM := nonautonomousODEFlow f (τ₁ : ℝ) (jumpSDEStateAt f g N t₀ t x₀ ω j) (τ₂ : ℝ)
      have hτ₁₂ : (τ₁ : ℝ) ≤ (τ₂ : ℝ) :=
        NNReal.coe_le_coe.mpr (monotone_jumpTimeSeq M t₀ t (Nat.le_succ j))
      have hτ₁₀ : (t₀ : ℝ) ≤ (τ₁ : ℝ) :=
        NNReal.coe_le_coe.mpr (jumpTimeSeq_mem_Icc M ht j).1
      have hjump : 1 + ‖activeJumpStep g N ω τ₂ xM‖ ≤
          (1 + (Lg : ℝ) + (Bg : ℝ)) * (1 + ‖xM‖) := by
        dsimp [activeJumpStep]; split_ifs with h
        · have hg1 : ‖g h.choose (τ₂ : ℝ) xM‖ ≤ (Lg : ℝ) * ‖xM‖ + (Bg : ℝ) :=
            (norm_le_norm_sub_add _ _).trans
              (add_le_add (by simpa only [sub_zero] using hg_lip h.choose (τ₂ : ℝ) xM 0)
                (hg_zero h.choose (τ₂ : ℝ)))
          have hg2 : ‖xM + g h.choose (τ₂ : ℝ) xM‖ ≤ ‖xM‖ + (Lg : ℝ) * ‖xM‖ + (Bg : ℝ) :=
            (norm_add_le _ _).trans (by linarith)
          linarith [norm_nonneg xM, NNReal.coe_nonneg Lg, NNReal.coe_nonneg Bg,
            show (1 + (Lg : ℝ) + (Bg : ℝ)) * (1 + ‖xM‖) =
              1 + ‖xM‖ + (Lg : ℝ) * ‖xM‖ + (Bg : ℝ) + ((Lg : ℝ) + (Bg : ℝ) * ‖xM‖) by ring,
            mul_nonneg (NNReal.coe_nonneg Bg) (norm_nonneg xM)]
        · linarith [norm_nonneg xM, NNReal.coe_nonneg Lg, NNReal.coe_nonneg Bg,
            show (1 + (Lg : ℝ) + (Bg : ℝ)) * (1 + ‖xM‖) =
              1 + ‖xM‖ + ((Lg : ℝ) + (Bg : ℝ)) * (1 + ‖xM‖) by ring,
            mul_nonneg (add_nonneg (NNReal.coe_nonneg Lg) (NNReal.coe_nonneg Bg))
              (by linarith [norm_nonneg xM] : (0 : ℝ) ≤ 1 + ‖xM‖)]
      calc 1 + ‖activeJumpStep g N ω τ₂ xM‖
        _ ≤ (1 + (Lg : ℝ) + (Bg : ℝ)) * (1 + ‖xM‖) := hjump
        _ ≤ (1 + (Lg : ℝ) + (Bg : ℝ)) *
              ((1 + ‖jumpSDEStateAt f g N t₀ t x₀ ω j‖) *
                Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((τ₂ : ℝ) - (τ₁ : ℝ)))) := by
            gcongr
            exact hode_step hτ₁₂ _
        _ ≤ (1 + (Lg : ℝ) + (Bg : ℝ)) *
              (((1 + ‖x₀‖) * Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((τ₁ : ℝ) - (t₀ : ℝ))) *
                (1 + (Lg : ℝ) + (Bg : ℝ)) ^ j) *
                Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((τ₂ : ℝ) - (τ₁ : ℝ)))) := by
            gcongr; exact ih (Nat.le_of_succ_le hj)
        _ = (1 + ‖x₀‖) *
              (Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((τ₁ : ℝ) - (t₀ : ℝ))) *
                Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((τ₂ : ℝ) - (τ₁ : ℝ)))) *
              ((1 + (Lg : ℝ) + (Bg : ℝ)) ^ j * (1 + (Lg : ℝ) + (Bg : ℝ))) := by ring
        _ = (1 + ‖x₀‖) * Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((τ₂ : ℝ) - (t₀ : ℝ))) *
              (1 + (Lg : ℝ) + (Bg : ℝ)) ^ (j + 1) := by
            rw [← Real.exp_add, ← pow_succ]
            exact congrArg (fun u : ℝ ↦ (1 + ‖x₀‖) * Real.exp u *
              (1 + (Lg : ℝ) + (Bg : ℝ)) ^ (j + 1)) (by ring)
  unfold multiPoissonJumpSDEFlow
  rw [Subsingleton.elim (Fintype.ofFinite κ) ‹Fintype κ›, ite_eq_left ht]
  dsimp only
  have hτm : (jumpTimeSeq M t₀ t m : ℝ) ≤ (t : ℝ) :=
    NNReal.coe_le_coe.mpr (jumpTimeSeq_mem_Icc M ht m).2
  calc 1 + ‖nonautonomousODEFlow f (jumpTimeSeq M t₀ t m : ℝ)
        (jumpSDEStateAt f g N t₀ t x₀ ω m) (t : ℝ)‖
    _ ≤ (1 + ‖jumpSDEStateAt f g N t₀ t x₀ ω m‖) *
          Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((t : ℝ) - (jumpTimeSeq M t₀ t m : ℝ))) :=
        hode_step hτm _
    _ ≤ ((1 + ‖x₀‖) * Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((jumpTimeSeq M t₀ t m : ℝ) - (t₀ : ℝ))) *
          (1 + (Lg : ℝ) + (Bg : ℝ)) ^ m) *
          Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((t : ℝ) - (jumpTimeSeq M t₀ t m : ℝ))) := by
        gcongr; exact hrec m le_rfl
    _ = (1 + ‖x₀‖) *
          (Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((jumpTimeSeq M t₀ t m : ℝ) - (t₀ : ℝ))) *
            Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((t : ℝ) - (jumpTimeSeq M t₀ t m : ℝ)))) *
          (1 + (Lg : ℝ) + (Bg : ℝ)) ^ m := by ring
    _ = (1 + ‖x₀‖) * Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((t : ℝ) - (t₀ : ℝ))) *
          (1 + (Lg : ℝ) + (Bg : ℝ)) ^ m := by
        rw [← Real.exp_add]
        exact congrArg (fun u : ℝ ↦ (1 + ‖x₀‖) * Real.exp u *
          (1 + (Lg : ℝ) + (Bg : ℝ)) ^ m) (by ring)

/-- Sample-path solution flow $X(t_0, x_0, t, \omega)$ on a real Banach space $E$ to the
autonomous single-channel Poisson jump-driven stochastic differential equation
$\mathrm{d}X_t = f(X_{t-})\,\mathrm{d}t + g(X_{t-})\,\mathrm{d}N_t$. -/
def poissonJumpSDEFlow {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (f g : E → E) (N : ℝ≥0 → Ω → ℕ) (t₀ : ℝ≥0) (x₀ : E) (t : ℝ≥0) (ω : Ω) : E :=
  multiPoissonJumpSDEFlow (fun _ x ↦ f x) (fun (_ : Unit) _ x ↦ g x) (fun _ : Unit ↦ N) t₀ x₀ t ω

/-- Defining equation for `ProbabilityTheory.poissonJumpSDEFlow`. -/
theorem poissonJumpSDEFlow_def {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (f g : E → E) (N : ℝ≥0 → Ω → ℕ) (t₀ : ℝ≥0) (x₀ : E) (t : ℝ≥0) (ω : Ω) :
    poissonJumpSDEFlow f g N t₀ x₀ t ω =
      multiPoissonJumpSDEFlow (fun _ x ↦ f x) (fun (_ : Unit) _ x ↦ g x) (fun _ : Unit ↦ N)
        t₀ x₀ t ω := by
  unfold poissonJumpSDEFlow; rfl

/-- At the initial time $t = t_0$, `ProbabilityTheory.poissonJumpSDEFlow` equals $x_0$. -/
@[simp]
theorem poissonJumpSDEFlow_self {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (f g : E → E) (N : ℝ≥0 → Ω → ℕ) (t₀ : ℝ≥0) (x₀ : E) (ω : Ω) :
    poissonJumpSDEFlow f g N t₀ x₀ t₀ ω = x₀ :=
  multiPoissonJumpSDEFlow_self _ _ _ t₀ x₀ ω

end JumpSDEFlow

end ProbabilityTheory
