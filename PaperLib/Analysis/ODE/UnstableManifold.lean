module

public import PaperLib.Dynamics.CenterManifoldReduction.SpectralSplitting
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.ContDiff.UniformOn
public import TauCeti.Analysis.ODE.LyapunovPerron.Linear
public import TauCeti.Topology.ContinuousMap.Bounded.Normed

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.ODE.Transform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.FDeriv.BoundedContinuousFunction
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Nonhyperbolic Local $C^k$ Unstable Manifold Theorem

Unconditional finite-dimensional $C^k$ ($k \ge 1$) local unstable manifold theorem at an equilibrium
$f(0) = 0$ without assuming hyperbolicity of $M := \mathrm{D}f(0)$: center and stable directions are
separated cleanly from the unstable spectral subspace via exponential trichotomy and exponential
time-shifting $\beta = \alpha / 2$.

## Main declarations

- `Dynamics.HasExponentialTrichotomy.ker_projUnstable_eq_range_add`,
  `Dynamics.HasExponentialTrichotomy.mem_range_projUnstable_iff`: kernel and range
  characterizations of the unstable spectral projection `Pu`.
- `Dynamics.HasExponentialTrichotomy.eq_zero_center_stable_of_pow_sub_apply_eq_zero_pos`,
  `Dynamics.HasExponentialTrichotomy.projUnstable_apply_eq_zero_of_pow_sub_apply_eq_zero_nonpos`:
  generalized eigenvector membership in `Set.range (Pu : X →ₗ[ℝ] X)` for positive real
  eigenvalues and vanishing on nonpositive generalized eigenspaces.
- `Dynamics.HasExponentialTrichotomy.norm_exp_shifted_projUnstable_le`,
  `Dynamics.HasExponentialTrichotomy.norm_exp_shifted_sub_projUnstable_le`: shifted exponential
  dichotomy for `B = (α / 2) • 1 - M` and `Q = Pu` with rate `α / 4` and constant
  `max Kh (Kc + Kh)`.
- `ODE.weightedExpDecayCLM`, `ODE.weightedNonlinearityOp`, `ODE.contDiffAt_weightedNonlinearityOp`,
  `ODE.lyapunovPerronOpFixedPoint`, `ODE.contDiffAt_lyapunovPerronOpFixedPoint`:
  exponentially weighted scaling CLM, $C^k$ cut-off weighted Nemytskii operator, and Banach
  fixed-point / implicit-function solver on `ℝ≥0 →ᵇ E`.
- `ODE.exists_localUnstableManifold_of_trichotomy`,
  `ODE.exists_localUnstableManifold_of_contDiffAt`: nonhyperbolic local $C^k$ unstable manifold
  theorem with tangency, strict negative invariance on `V₀ ∩ Set.range (Pu : E →ₗ[ℝ] E)`,
  exponential backward decay, backward integral-curve uniqueness, and positive-eigenvalue
  eigenvector membership in `Set.range (Pu : E →ₗ[ℝ] E)`.
- `ODE.exists_localUnstableManifold_diagNonhyperbolic_witness`,
  `ODE.exists_localUnstableManifold_obliqueNonhyperbolic_witness`,
  `ODE.not_mem_range_projUnstable_center_witness`: concrete nonhyperbolic positive and
  sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Pablo Almaraz, Piotr Kalita, José A. Langa, Fernando Soler-Toscano, *Structural stability of
  invasion graphs for Lotka--Volterra systems*, arXiv:2209.09802 (2022) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Function Metric NormedSpace Set Topology
open scoped BoundedContinuousFunction ContDiff NNReal Pointwise

/-! ### Part 1: Trichotomy subspaces and generalized eigenspaces -/

namespace Dynamics

section TrichotomySubspaces

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Under an exponential trichotomy, the kernel of the unstable projection `Pu` coincides with
the range of `Pc + Ps`. -/
theorem HasExponentialTrichotomy.ker_projUnstable_eq_range_add
    {A Pc Ps Pu : X →L[ℝ] X} {Kc Kh γ α : ℝ}
    (h : HasExponentialTrichotomy A Pc Ps Pu Kc Kh γ α) :
    LinearMap.ker (Pu : X →ₗ[ℝ] X) =
      LinearMap.range ((Pc + Ps : X →L[ℝ] X) : X →ₗ[ℝ] X) := by
  rcases hasExponentialTrichotomy_iff.mp h with
    ⟨_, _, _, _, _, _, huc, _, hus, hsum, _, _, _, _, _, _, _, _, _, _⟩
  ext v; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_range, add_apply]
  constructor
  · intro hv; refine ⟨v, ?_⟩
    have h1 := congrArg (fun T : X →L[ℝ] X ↦ T v) hsum
    simp only [add_apply, one_apply_eq_self, hv, add_zero] at h1; exact h1
  · rintro ⟨w, rfl⟩
    rw [map_add, ← mul_apply_eq_comp, huc, ← mul_apply_eq_comp, hus, zero_apply, add_zero]

/-- Under an exponential trichotomy, a vector lies in the range of `Pu` if and only if `Pu` fixes
it. -/
theorem HasExponentialTrichotomy.mem_range_projUnstable_iff
    {A Pc Ps Pu : X →L[ℝ] X} {Kc Kh γ α : ℝ}
    (h : HasExponentialTrichotomy A Pc Ps Pu Kc Kh γ α) {v : X} :
    v ∈ Set.range (Pu : X →ₗ[ℝ] X) ↔ Pu v = v := by
  rcases hasExponentialTrichotomy_iff.mp h with
    ⟨_, _, hPu, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  exact ⟨by rintro ⟨w, rfl⟩; change Pu (Pu w) = Pu w; rw [← mul_apply_eq_comp, hPu.eq],
    fun hv ↦ ⟨v, hv⟩⟩

private lemma apply_eq_zero_of_pow_sub_smul_one_eq_zero
    {A P : X →L[ℝ] X} (hP : IsIdempotentElem P) (hAP : Commute A P)
    {μ : ℝ} (h_eig : ∀ u : X, A u = μ • u → P u = 0) :
    ∀ (m : ℕ) (v : X), ((A - μ • (1 : X →L[ℝ] X)) ^ m) v = 0 → P v = 0
  | 0, v, hv => by simp only [pow_zero, one_apply_eq_self] at hv; simp [hv]
  | m + 1, v, hv => by
    have hw : ((A - μ • (1 : X →L[ℝ] X)) ^ m) ((A - μ • 1) v) = 0 := by
      simpa only [pow_succ, mul_apply_eq_comp] using hv
    have hPw := apply_eq_zero_of_pow_sub_smul_one_eq_zero hP hAP h_eig m _ hw
    have hcomm := hAP.sub_left ((Commute.one_left P).smul_left μ)
    have hAPv : (A - μ • (1 : X →L[ℝ] X)) (P v) = 0 := by
      rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp, hPw]
    have hPPv := h_eig (P v) (by
      simpa only [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] using hAPv)
    rwa [← mul_apply_eq_comp, hP.eq] at hPPv

section CompleteEigenspaces

variable [CompleteSpace X]

private lemma exp_smul_proj_apply_of_apply_eq_smul {A P : X →L[ℝ] X} (hAP : Commute A P)
    {u : X} {μ : ℝ} (hu : A u = μ • u) (t : ℝ) :
    NormedSpace.exp (t • A) (P u) = Real.exp (μ * t) • P u := by
  have hcomm : Commute (NormedSpace.exp (t • A)) P := (hAP.smul_left t).exp_left
  rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp,
    ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • A)
      (by rw [smul_apply, hu, smul_smul, mul_comm]), ← Real.exp_eq_exp_ℝ, map_smul]

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma eq_zero_of_exp_smul_bound {x : X} {μ β K B : ℝ} (hβμ : β < μ)
    (h : ∀ s : ℝ, 0 ≤ s → Real.exp (μ * s) * ‖x‖ ≤ K * Real.exp (β * s) * B) : x = 0 := by
  have h0 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (sub_pos.mpr hβμ))).const_mul (K * B)
  rw [mul_zero] at h0
  have hlim : Tendsto (fun s : ℝ ↦ (K * B) * Real.exp ((β - μ) * s)) atTop (𝓝 0) :=
    h0.congr fun s ↦ by dsimp [Function.comp_def]; congr 2; ring
  refine norm_le_zero_iff.mp (ge_of_tendsto hlim ((eventually_ge_atTop 0).mono fun s hs ↦ ?_))
  have hmul := mul_le_mul_of_nonneg_left (h s hs) (Real.exp_pos (-μ * s)).le
  rw [show Real.exp (-μ * s) * (Real.exp (μ * s) * ‖x‖) = ‖x‖ by
      rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul],
    show Real.exp (-μ * s) * (K * Real.exp (β * s) * B) = (K * B) * Real.exp ((β - μ) * s) by
      rw [show Real.exp (-μ * s) * (K * Real.exp (β * s) * B) =
        (K * B) * (Real.exp (β * s) * Real.exp (-μ * s)) by ring, ← Real.exp_add]; congr 2; ring]
    at hmul
  exact hmul

/-- Any real eigenvector `A v = μ • v` with `0 < μ` satisfies `Pc v = 0`, `Ps v = 0`, and
`Pu v = v` whenever `(Pc, Ps, Pu, Kh, α)` gives an exponential trichotomy for every center rate
`0 < γ < α`. -/
theorem HasExponentialTrichotomy.eq_zero_center_stable_of_apply_eq_smul_pos
    {A Pc Ps Pu : X →L[ℝ] X} {Kh α : ℝ} (hα : 0 < α)
    (htrich : ∀ γ : ℝ, 0 < γ → γ < α →
      ∃ Kc : ℝ, 0 < Kc ∧ HasExponentialTrichotomy A Pc Ps Pu Kc Kh γ α)
    {μ : ℝ} (hμ : 0 < μ) {v : X} (hv : A v = μ • v) :
    Pc v = 0 ∧ Ps v = 0 ∧ Pu v = v := by
  set γ : ℝ := min (α / 2) (μ / 2)
  obtain ⟨Kc, _, h⟩ := htrich γ (lt_min (half_pos hα) (half_pos hμ))
    ((min_le_left _ _).trans_lt (half_lt_self hα))
  rcases hasExponentialTrichotomy_iff.mp h with
    ⟨_, _, _, _, _, _, _, _, _, hsum, hcA, hsA, _, _, _, _, _, hbc, hbs, _⟩
  have hPc : Pc v = 0 := by
    refine eq_zero_of_exp_smul_bound (μ := μ) (β := γ) (K := Kc) (B := ‖v‖)
      ((min_le_right _ _).trans_lt (half_lt_self hμ)) fun s hs ↦ ?_
    simpa [exp_smul_proj_apply_of_apply_eq_smul hcA hv s, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _), abs_of_nonneg hs] using hbc s v
  have hPs : Ps v = 0 := by
    refine eq_zero_of_exp_smul_bound (μ := μ) (β := -α) (K := Kh) (B := ‖v‖)
      (by linarith) fun s hs ↦ ?_
    simpa [exp_smul_proj_apply_of_apply_eq_smul hsA hv s, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _)] using hbs s hs v
  have hPu : Pu v = v := by
    have h1 := congrArg (fun T : X →L[ℝ] X ↦ T v) hsum
    simp only [add_apply, one_apply_eq_self, hPc, hPs, zero_add] at h1; exact h1
  exact ⟨hPc, hPs, hPu⟩

/-- Any generalized eigenvector `((A - μ • 1) ^ m) v = 0` with `0 < μ` satisfies `Pc v = 0`,
`Ps v = 0`, `Pu v = v`, and `v ∈ Set.range (Pu : X →ₗ[ℝ] X)`, whenever `(Pc, Ps, Pu, Kh, α)` gives
an exponential trichotomy for every center rate `0 < γ < α`. -/
theorem HasExponentialTrichotomy.eq_zero_center_stable_of_pow_sub_apply_eq_zero_pos
    {A Pc Ps Pu : X →L[ℝ] X} {Kh α : ℝ} (hα : 0 < α)
    (htrich : ∀ γ : ℝ, 0 < γ → γ < α →
      ∃ Kc : ℝ, 0 < Kc ∧ HasExponentialTrichotomy A Pc Ps Pu Kc Kh γ α)
    {μ : ℝ} (hμ : 0 < μ) {m : ℕ} {v : X}
    (hv : ((A - μ • (1 : X →L[ℝ] X)) ^ m) v = 0) :
    Pc v = 0 ∧ Ps v = 0 ∧ Pu v = v ∧ v ∈ Set.range (Pu : X →ₗ[ℝ] X) := by
  obtain ⟨Kc, _, h⟩ := htrich (α / 2) (half_pos hα) (half_lt_self hα)
  rcases hasExponentialTrichotomy_iff.mp h with
    ⟨hPc_id, hPs_id, _, _, _, _, _, _, _, hsum, hcA, hsA, _, _, _, _, _, _, _, _⟩
  have hPc : Pc v = 0 := apply_eq_zero_of_pow_sub_smul_one_eq_zero hPc_id hcA
    (fun u hu ↦ (HasExponentialTrichotomy.eq_zero_center_stable_of_apply_eq_smul_pos
      hα htrich hμ hu).1) m v hv
  have hPs : Ps v = 0 := apply_eq_zero_of_pow_sub_smul_one_eq_zero hPs_id hsA
    (fun u hu ↦ (HasExponentialTrichotomy.eq_zero_center_stable_of_apply_eq_smul_pos
      hα htrich hμ hu).2.1) m v hv
  have hPu : Pu v = v := by
    have h1 := congrArg (fun T : X →L[ℝ] X ↦ T v) hsum
    simp only [add_apply, one_apply_eq_self, hPc, hPs, zero_add] at h1; exact h1
  exact ⟨hPc, hPs, hPu, ⟨v, hPu⟩⟩

/-- Any generalized eigenvector `((A - μ • 1) ^ m) v = 0` with `μ ≤ 0` satisfies `Pu v = 0` under
an exponential trichotomy. -/
theorem HasExponentialTrichotomy.projUnstable_apply_eq_zero_of_pow_sub_apply_eq_zero_nonpos
    {A Pc Ps Pu : X →L[ℝ] X} {Kc Kh γ α : ℝ}
    (h : HasExponentialTrichotomy A Pc Ps Pu Kc Kh γ α)
    {μ : ℝ} (hμ : μ ≤ 0) {m : ℕ} {v : X}
    (hv : ((A - μ • (1 : X →L[ℝ] X)) ^ m) v = 0) :
    Pu v = 0 := by
  have hα : 0 < α := h.rate_pos
  rcases hasExponentialTrichotomy_iff.mp h with
    ⟨_, _, hPu_id, _, _, _, _, _, _, _, _, _, huA, _, _, _, _, _, _, hbu⟩
  refine apply_eq_zero_of_pow_sub_smul_one_eq_zero hPu_id huA (fun u hu ↦ ?_) m v hv
  refine eq_zero_of_exp_smul_bound (μ := -μ) (β := -α) (K := Kh) (B := ‖u‖) (by linarith)
    fun s hs ↦ ?_
  have hexp := hbu (-s) (neg_nonpos.mpr hs) u
  rw [exp_smul_proj_apply_of_apply_eq_smul huA hu (-s), norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _), show μ * -s = -μ * s by ring,
    show α * -s = -α * s by ring] at hexp
  exact hexp

/-! ### Part 2: Shifted exponential dichotomy for `B = (α / 2) • 1 - M` and `Q = Pu` -/

private lemma exp_smul_shifted_eq (M : X →L[ℝ] X) (β t : ℝ) :
    NormedSpace.exp (t • (β • (1 : X →L[ℝ] X) - M)) =
      Real.exp (β * t) • NormedSpace.exp ((-t) • M) := by
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
  have hsplit : t • (β • (1 : X →L[ℝ] X) - M) = (β * t) • (1 : X →L[ℝ] X) + (-t) • M := by
    rw [smul_sub, smul_smul, mul_comm t β, neg_smul, sub_eq_add_neg]
  rw [hsplit, NormedSpace.exp_add_of_commute ((Commute.one_left _).smul_left _),
    NormedSpace.exp_real_smul_one, smul_mul_assoc, one_mul]

/-- **Forward shifted dichotomy estimate**: under `HasExponentialTrichotomy M Pc Ps Pu Kc Kh
(α / 4) α`, the shifted operator `B := (α / 2) • 1 - M` damps `Pu v` exponentially at rate
`α / 4` in forward time with constant `max Kh (Kc + Kh)`. -/
theorem HasExponentialTrichotomy.norm_exp_shifted_projUnstable_le
    {M Pc Ps Pu : X →L[ℝ] X} {Kc Kh α : ℝ}
    (h : HasExponentialTrichotomy M Pc Ps Pu Kc Kh (α / 4) α)
    {t : ℝ} (ht : 0 ≤ t) (v : X) :
    ‖NormedSpace.exp (t • ((α / 2) • (1 : X →L[ℝ] X) - M)) (Pu v)‖ ≤
      max Kh (Kc + Kh) * Real.exp (-(α / 4) * t) * ‖v‖ := by
  have hα : 0 < α := h.rate_pos
  rcases hasExponentialTrichotomy_iff.mp h with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbu⟩
  rw [exp_smul_shifted_eq, smul_apply, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc Real.exp ((α / 2) * t) * ‖NormedSpace.exp ((-t) • M) (Pu v)‖
      ≤ Real.exp ((α / 2) * t) * (Kh * Real.exp (α * -t) * ‖v‖) :=
        mul_le_mul_of_nonneg_left (hbu (-t) (neg_nonpos.mpr ht) v) (Real.exp_nonneg _)
    _ = Kh * Real.exp (-(α / 2) * t) * ‖v‖ := by
        rw [show Real.exp ((α / 2) * t) * (Kh * Real.exp (α * -t) * ‖v‖) =
          Kh * (Real.exp ((α / 2) * t) * Real.exp (α * -t)) * ‖v‖ by ring, ← Real.exp_add,
          show (α / 2) * t + α * -t = -(α / 2) * t by ring]
    _ ≤ max Kh (Kc + Kh) * Real.exp (-(α / 4) * t) * ‖v‖ := by
        gcongr; exacts [le_max_left _ _, by nlinarith]

/-- **Backward shifted dichotomy estimate**: under
`HasExponentialTrichotomy M Pc Ps Pu Kc Kh (α / 4) α`, the shifted operator `B := (α / 2) • 1 - M`
damps `v - Pu v` exponentially at rate `α / 4` in backward time with constant
`max Kh (Kc + Kh)`. -/
theorem HasExponentialTrichotomy.norm_exp_shifted_sub_projUnstable_le
    {M Pc Ps Pu : X →L[ℝ] X} {Kc Kh α : ℝ}
    (h : HasExponentialTrichotomy M Pc Ps Pu Kc Kh (α / 4) α)
    {t : ℝ} (ht : t ≤ 0) (v : X) :
    ‖NormedSpace.exp (t • ((α / 2) • (1 : X →L[ℝ] X) - M)) (v - Pu v)‖ ≤
      max Kh (Kc + Kh) * Real.exp ((α / 4) * t) * ‖v‖ := by
  have hα : 0 < α := h.rate_pos
  rcases hasExponentialTrichotomy_iff.mp h with
    ⟨_, _, _, _, _, _, _, _, _, hsum, _, _, _, _, _, _, _, hbc, hbs, _⟩
  have hv_split : v - Pu v = Pc v + Ps v := by
    have h1 := congrArg (fun T : X →L[ℝ] X ↦ T v) hsum
    simp only [add_apply, one_apply_eq_self] at h1; exact sub_eq_iff_eq_add.mpr h1.symm
  rw [exp_smul_shifted_eq, smul_apply, hv_split, map_add, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hc : ‖NormedSpace.exp ((-t) • M) (Pc v)‖ ≤ Kc * Real.exp (-(α / 4) * t) * ‖v‖ := by
    have h1 := hbc (-t) v; rw [abs_of_nonneg (neg_nonneg.mpr ht)] at h1
    simpa only [show α / 4 * -t = -(α / 4) * t by ring] using h1
  have hs : ‖NormedSpace.exp ((-t) • M) (Ps v)‖ ≤ Kh * Real.exp (-(α / 4) * t) * ‖v‖ := by
    have h1 := hbs (-t) (neg_nonneg.mpr ht) v; rw [show -α * -t = α * t by ring] at h1
    have hle : α * t ≤ -(α / 4) * t := by nlinarith
    exact h1.trans (by gcongr)
  have hsum_norm : ‖NormedSpace.exp ((-t) • M) (Pc v) + NormedSpace.exp ((-t) • M) (Ps v)‖ ≤
      (Kc + Kh) * Real.exp (-(α / 4) * t) * ‖v‖ :=
    (norm_add_le _ _).trans ((add_le_add hc hs).trans_eq (by ring))
  calc Real.exp ((α / 2) * t) *
        ‖NormedSpace.exp ((-t) • M) (Pc v) + NormedSpace.exp ((-t) • M) (Ps v)‖
      ≤ Real.exp ((α / 2) * t) * ((Kc + Kh) * Real.exp (-(α / 4) * t) * ‖v‖) :=
        mul_le_mul_of_nonneg_left hsum_norm (Real.exp_nonneg _)
    _ = (Kc + Kh) * (Real.exp ((α / 2) * t) * Real.exp (-(α / 4) * t)) * ‖v‖ := by ring
    _ = (Kc + Kh) * Real.exp ((α / 4) * t) * ‖v‖ := by
        rw [← Real.exp_add, show (α / 2) * t + -(α / 4) * t = (α / 4) * t by ring]
    _ ≤ max Kh (Kc + Kh) * Real.exp ((α / 4) * t) * ‖v‖ := by gcongr; exact le_max_right _ _

end CompleteEigenspaces

end TrichotomySubspaces

end Dynamics

/-! ### Part 3: Weighted scaling, $C^k$ weighted Nemytskii operator, and fixed points -/

namespace ODE

section WeightedOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exponential decay multiplier `exp (-β * s) ≤ 1` preserves the uniform `ℝ≥0 →ᵇ E` norm. -/
theorem norm_exp_neg_smul_coe_le {β : ℝ} (hβ : 0 ≤ β) (w : ℝ≥0 →ᵇ E) (s : ℝ≥0) :
    ‖Real.exp (-β * (s : ℝ)) • w s‖ ≤ ‖w‖ := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hexp : Real.exp (-β * (s : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) s.val_nonneg)
  exact (mul_le_mul hexp (w.norm_coe_le_norm s) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Exponentially decaying time-scaling operator `w ↦ (s ↦ exp (-β * s) • w s)` on
`ℝ≥0 →ᵇ E`, of operator norm at most `1` for `0 ≤ β`. -/
noncomputable def weightedExpDecayCLM (β : ℝ) (hβ : 0 ≤ β) :
    (ℝ≥0 →ᵇ E) →L[ℝ] (ℝ≥0 →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun s : ℝ≥0 ↦ Real.exp (-β * (s : ℝ)) • w s)
        ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).smul
          w.continuous)
        ‖w‖ (norm_exp_neg_smul_coe_le hβ w)
      map_add' := fun u v ↦ by ext s; simp [smul_add]
      map_smul' := fun c u ↦ by ext s; dsimp; exact smul_comm _ _ _ }
    1 fun w ↦ by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg w)).2 (norm_exp_neg_smul_coe_le hβ w)

/-- Definitional expansion of `ODE.weightedExpDecayCLM`. -/
theorem weightedExpDecayCLM_def (β : ℝ) (hβ : 0 ≤ β) (w : ℝ≥0 →ᵇ E) :
    (weightedExpDecayCLM (E := E) β hβ w : ℝ≥0 → E) =
      fun s : ℝ≥0 ↦ Real.exp (-β * (s : ℝ)) • w s := by rfl

/-- Pointwise evaluation of `ODE.weightedExpDecayCLM`. -/
@[simp, grind =]
theorem weightedExpDecayCLM_apply (β : ℝ) (hβ : 0 ≤ β) (w : ℝ≥0 →ᵇ E) (s : ℝ≥0) :
    weightedExpDecayCLM (E := E) β hβ w s = Real.exp (-β * (s : ℝ)) • w s := by rfl

/-- The operator norm of `ODE.weightedExpDecayCLM` is at most `1`. -/
theorem norm_weightedExpDecayCLM_le (β : ℝ) (hβ : 0 ≤ β) :
    ‖weightedExpDecayCLM (E := E) β hβ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The weighted Nemytskii operator `Θ w s := -exp (β * s) • G (exp (-β * s) • w s)` on
`ℝ≥0 →ᵇ E`, for a globally `ε`-Lipschitz map `G : E → E` fixing `0`. -/
noncomputable def weightedNonlinearityOp (β : ℝ) (G : E → E) {ε : ℝ≥0}
    (hG : LipschitzWith ε G) (hG0 : G 0 = 0) (w : ℝ≥0 →ᵇ E) : ℝ≥0 →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s : ℝ≥0 ↦ -(Real.exp (β * (s : ℝ)) • G (Real.exp (-β * (s : ℝ)) • w s)))
    (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).smul
      (hG.continuous.comp
        ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).smul
          w.continuous))).neg)
    (ε * ‖w‖) fun s ↦ by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hGz : ‖G (Real.exp (-β * (s : ℝ)) • w s)‖ ≤
          ε * (Real.exp (-β * (s : ℝ)) * ‖w s‖) := by
        have hd := hG.dist_le_mul (Real.exp (-β * (s : ℝ)) • w s) 0
        rwa [hG0, dist_zero_right, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (Real.exp_nonneg _)] at hd
      calc Real.exp (β * s) * ‖G (Real.exp (-β * s) • w s)‖
          ≤ Real.exp (β * s) * (ε * (Real.exp (-β * s) * ‖w s‖)) :=
            mul_le_mul_of_nonneg_left hGz (Real.exp_nonneg _)
        _ = ε * (Real.exp (β * s) * Real.exp (-β * s)) * ‖w s‖ := by ring
        _ = ε * ‖w s‖ := by
            rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ ε * ‖w‖ := mul_le_mul_of_nonneg_left (w.norm_coe_le_norm s) ε.coe_nonneg

/-- Definitional expansion of `ODE.weightedNonlinearityOp`. -/
theorem weightedNonlinearityOp_def (β : ℝ) (G : E → E) {ε : ℝ≥0}
    (hG : LipschitzWith ε G) (hG0 : G 0 = 0) (w : ℝ≥0 →ᵇ E) :
    (weightedNonlinearityOp β G hG hG0 w : ℝ≥0 → E) =
      fun s : ℝ≥0 ↦ -(Real.exp (β * (s : ℝ)) • G (Real.exp (-β * (s : ℝ)) • w s)) := by rfl

/-- Pointwise evaluation of `ODE.weightedNonlinearityOp`. -/
@[simp, grind =]
theorem weightedNonlinearityOp_apply (β : ℝ) (G : E → E) {ε : ℝ≥0}
    (hG : LipschitzWith ε G) (hG0 : G 0 = 0) (w : ℝ≥0 →ᵇ E) (s : ℝ≥0) :
    weightedNonlinearityOp β G hG hG0 w s =
      -(Real.exp (β * (s : ℝ)) • G (Real.exp (-β * (s : ℝ)) • w s)) := by rfl

/-- `ODE.weightedNonlinearityOp` maps the zero curve to the zero curve. -/
@[simp]
theorem weightedNonlinearityOp_zero (β : ℝ) (G : E → E) {ε : ℝ≥0}
    (hG : LipschitzWith ε G) (hG0 : G 0 = 0) :
    weightedNonlinearityOp β G hG hG0 0 = 0 := by ext s; simp [hG0]

/-- `ODE.weightedNonlinearityOp` is globally `ε`-Lipschitz on `ℝ≥0 →ᵇ E`. -/
theorem lipschitzWith_weightedNonlinearityOp (β : ℝ) (G : E → E) {ε : ℝ≥0}
    (hG : LipschitzWith ε G) (hG0 : G 0 = 0) :
    LipschitzWith ε (weightedNonlinearityOp β G hG hG0) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  refine (BoundedContinuousFunction.dist_le (mul_nonneg ε.coe_nonneg dist_nonneg)).2 fun s ↦ ?_
  rw [dist_eq_norm (weightedNonlinearityOp _ _ _ _ _ s), weightedNonlinearityOp_apply,
    weightedNonlinearityOp_apply, neg_sub_neg, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _), norm_sub_rev]
  have hd := hG.dist_le_mul (Real.exp (-β * (s : ℝ)) • w₁ s) (Real.exp (-β * (s : ℝ)) • w₂ s)
  simp_rw [dist_eq_norm] at hd
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)] at hd
  calc Real.exp (β * s) * ‖G (Real.exp (-β * s) • w₁ s) - G (Real.exp (-β * s) • w₂ s)‖
      ≤ Real.exp (β * s) * (ε * (Real.exp (-β * s) * ‖w₁ s - w₂ s‖)) :=
        mul_le_mul_of_nonneg_left hd (Real.exp_nonneg _)
    _ = ε * (Real.exp (β * s) * Real.exp (-β * s)) * ‖w₁ s - w₂ s‖ := by ring
    _ = ε * dist (w₁ s) (w₂ s) := by
        rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one, dist_eq_norm]
    _ ≤ ε * dist w₁ w₂ :=
        mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist s) ε.coe_nonneg

/-- Fréchet derivative of `ODE.weightedNonlinearityOp` inside the open `r`-ball of `ℝ≥0 →ᵇ E`:
exponential weights cancel inside the mean-value remainder bound. -/
theorem hasFDerivAt_weightedNonlinearityOp {β r : ℝ} (hβ : 0 ≤ β)
    {G N : E → E} {ε : ℝ≥0} (hG : LipschitzWith ε G) (hG0 : G 0 = 0)
    (hGN : EqOn G N (ball (0 : E) r))
    {N' : E → E →L[ℝ] E} (hNs : ∀ x ∈ ball (0 : E) r, HasFDerivAt N (N' x) x)
    (hN' : UniformContinuousOn N' (ball (0 : E) r))
    {w : ℝ≥0 →ᵇ E} (hw : w ∈ ball (0 : ℝ≥0 →ᵇ E) r)
    {Φ : ℝ≥0 →ᵇ (E →L[ℝ] E)}
    (hΦ : ∀ s : ℝ≥0, Φ s = -(N' (Real.exp (-β * (s : ℝ)) • w s))) :
    HasFDerivAt (weightedNonlinearityOp β G hG hG0)
      (BoundedContinuousFunction.applyCLM Φ) w := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc; obtain ⟨η, hη, hN'η⟩ := Metric.uniformContinuousOn_iff_le.1 hN' c hc
  have hwr : ‖w‖ < r := by simpa [mem_ball, dist_zero_right] using hw
  let ρ : ℝ := min (r - ‖w‖) η; have hρ : 0 < ρ := lt_min (sub_pos.mpr hwr) hη
  filter_upwards [ball_mem_nhds (0 : ℝ≥0 →ᵇ E) hρ] with h hh
  rw [mem_ball_zero_iff] at hh
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun s ↦ ?_
  let eneg : ℝ := Real.exp (-β * (s : ℝ)); let epos : ℝ := Real.exp (β * (s : ℝ))
  have he_prod : epos * eneg = 1 := by
    dsimp [epos, eneg]; rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  have heneg_le : eneg ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) s.val_nonneg)
  let u : E := eneg • w s; let k : E := eneg • h s
  have hu_norm : ‖u‖ ≤ ‖w‖ := norm_exp_neg_smul_coe_le hβ w s
  have hball_sub : ball u ρ ⊆ ball (0 : E) r := fun y hy ↦ by
    rw [mem_ball, dist_zero_right]; rw [mem_ball, dist_eq_norm] at hy
    calc ‖y‖ ≤ ‖y - u‖ + ‖u‖ := (congrArg norm (sub_add_cancel y u).symm).trans_le (norm_add_le _ _)
      _ < ρ + ‖w‖ := add_lt_add_of_lt_of_le hy hu_norm
      _ ≤ (r - ‖w‖) + ‖w‖ := by gcongr; exact min_le_left _ _
      _ = r := sub_add_cancel _ _
  have hk_lt : ‖k‖ < ρ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc eneg * ‖h s‖ ≤ 1 * ‖h s‖ := mul_le_mul_of_nonneg_right heneg_le (norm_nonneg _)
      _ < ρ := by simpa using (h.norm_coe_le_norm s).trans_lt hh
  have huk_mem : u + k ∈ ball u ρ := by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left]
  have hmvt := (convex_ball u ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun y hy ↦ (hNs y (hball_sub hy)).hasFDerivWithinAt)
    (fun y hy ↦ by
      rw [← dist_eq_norm]
      exact hN'η y (hball_sub hy) u (hball_sub (mem_ball_self hρ))
        ((mem_ball.1 hy).le.trans (min_le_right _ _)))
    (mem_ball_self hρ) huk_mem
  rw [add_sub_cancel_left] at hmvt
  have hdiff_eq : (weightedNonlinearityOp β G hG hG0 (w + h) -
      weightedNonlinearityOp β G hG hG0 w - BoundedContinuousFunction.applyCLM Φ h) s =
      -(epos • (N (u + k) - N u - N' u k)) := by
    simp only [FunLike.coe_sub, Pi.sub_apply, weightedNonlinearityOp_apply,
      BoundedContinuousFunction.applyCLM_apply, hΦ s, FunLike.coe_add, Pi.add_apply, smul_add,
      neg_apply]
    change -(epos • G (u + k)) - -(epos • G u) - -(N' u (h s)) =
      -(epos • (N (u + k) - N u - N' u k))
    rw [hGN (hball_sub huk_mem), hGN (hball_sub (mem_ball_self hρ)), smul_sub, smul_sub,
      ContinuousLinearMap.map_smul, smul_smul, he_prod, one_smul]
    abel
  rw [hdiff_eq, norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc epos * ‖N (u + k) - N u - N' u k‖
      ≤ epos * (c * ‖k‖) := mul_le_mul_of_nonneg_left hmvt (Real.exp_nonneg _)
    _ = c * (epos * eneg) * ‖h s‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]; ring
    _ = c * ‖h s‖ := by rw [he_prod, mul_one]
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_left (h.norm_coe_le_norm s) hc.le

/-- **`C^k` smoothness of the weighted Nemytskii operator on `ball 0 r`**: if `N` is uniformly `C^k`
(`1 ≤ k`) on `ball (0 : E) r` and agrees with `G` there, then `weightedNonlinearityOp β G hG hG0` is
`C^k` at every `w₀ ∈ ball (0 : ℝ≥0 →ᵇ E) r`. -/
theorem contDiffAt_weightedNonlinearityOp {β r : ℝ} (hβ : 0 ≤ β)
    {G N : E → E} {ε : ℝ≥0} (hG : LipschitzWith ε G) (hG0 : G 0 = 0)
    (hGN : EqOn G N (ball (0 : E) r)) {k : ℕ} (hk : 1 ≤ k)
    (hN : TauCeti.UniformContDiffOn ℝ k N (ball (0 : E) r))
    {w₀ : ℝ≥0 →ᵇ E} (hw₀ : w₀ ∈ ball (0 : ℝ≥0 →ᵇ E) r) :
    ContDiffAt ℝ k (weightedNonlinearityOp β G hG hG0) w₀ := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨hNd, _, ⟨C, hC⟩, hN'⟩ :=
    (TauCeti.uniformContDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).1 hN
  have hNs : ∀ x ∈ ball (0 : E) r, HasFDerivAt N (fderiv ℝ N x) x := fun x hx ↦
    ((hNd x hx).differentiableAt (isOpen_ball.mem_nhds hx)).hasFDerivAt
  let Θ' : (ℝ≥0 →ᵇ E) → ℝ≥0 →ᵇ (E →L[ℝ] E) := fun u ↦
    if hu : ∀ s, u s ∈ ball (0 : E) r then
      BoundedContinuousFunction.ofNormedAddCommGroup (fun s ↦ -(fderiv ℝ N (u s)))
        ((hN'.continuousOn.neg).comp_continuous u.continuous hu) C
        fun s ↦ by rw [norm_neg]; exact hC _ (hu s)
    else 0
  have hΘ'_apply : ∀ (u : ℝ≥0 →ᵇ E) (hu : ∀ s, u s ∈ ball (0 : E) r) (s : ℝ≥0),
      Θ' u s = -(fderiv ℝ N (u s)) := fun u hu s ↦ by
    dsimp only [Θ']; rw [dite_eq_left hu]; rfl
  let Wβ := weightedExpDecayCLM (E := E) β hβ
  have hw₀_norm : ‖w₀‖ < r := by simpa [mem_ball, dist_zero_right] using hw₀
  let δ : ℝ := r - ‖w₀‖
  have hWβ_ball : ∀ s : ℝ≥0, ball (Wβ w₀ s) δ ⊆ ball (0 : E) r := fun s y hy ↦ by
    rw [mem_ball, dist_zero_right]; rw [mem_ball, dist_eq_norm] at hy
    calc ‖y‖ ≤ ‖y - Wβ w₀ s‖ + ‖Wβ w₀ s‖ :=
          (congrArg norm (sub_add_cancel y (Wβ w₀ s)).symm).trans_le (norm_add_le _ _)
      _ < δ + ‖w₀‖ := add_lt_add_of_lt_of_le hy (norm_exp_neg_smul_coe_le hβ w₀ s)
      _ = r := sub_add_cancel _ _
  have hΘ'_cd : ContDiffAt ℝ m Θ' (Wβ w₀) :=
    BoundedContinuousFunction.contDiffAt_of_forall_apply_eq hN'.neg (sub_pos.mpr hw₀_norm) hWβ_ball
      fun u hu s ↦ hΘ'_apply u (BoundedContinuousFunction.apply_mem_of_mem_ball hWβ_ball hu) s
  rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun w ↦ BoundedContinuousFunction.applyCLM (Θ' (Wβ w)),
    ⟨ball (0 : ℝ≥0 →ᵇ E) r, isOpen_ball.mem_nhds hw₀, fun w hw ↦ ?_⟩, ?_⟩
  · have hWβ_mem : ∀ s : ℝ≥0, Wβ w s ∈ ball (0 : E) r := fun s ↦ by
      rw [mem_ball, dist_zero_right]
      exact (norm_exp_neg_smul_coe_le hβ w s).trans_lt
        (by simpa [mem_ball, dist_zero_right] using hw)
    exact hasFDerivAt_weightedNonlinearityOp hβ hG hG0 hGN hNs hN'.uniformContinuousOn hw
      fun s ↦ hΘ'_apply (Wβ w) hWβ_mem s
  · have hA : ContDiff ℝ m (BoundedContinuousFunction.applyCLM :
        (ℝ≥0 →ᵇ (E →L[ℝ] E)) →L[ℝ] (ℝ≥0 →ᵇ E) →L[ℝ] (ℝ≥0 →ᵇ E)) :=
      ContinuousLinearMap.contDiff _
    exact (hA.contDiffAt.comp (Wβ w₀) hΘ'_cd).comp w₀ Wβ.contDiff.contDiffAt

end WeightedOperators

section OpFixedPoint

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- Exponential forward damping bound on `exp (t • B) (Q ξ)` for `t : ℝ≥0`. -/
theorem norm_exp_smul_Q_le {B Q : X →L[ℝ] X} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X,
      ‖NormedSpace.exp (t • B) (Q v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (ξ : X) (t : ℝ≥0) :
    ‖NormedSpace.exp ((t : ℝ) • B) (Q ξ)‖ ≤ K * ‖ξ‖ := by
  have hexp : Real.exp (-(α : ℝ) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr α.val_nonneg) t.val_nonneg)
  calc ‖NormedSpace.exp ((t : ℝ) • B) (Q ξ)‖
      ≤ K * Real.exp (-(α : ℝ) * t) * ‖ξ‖ := hs t t.val_nonneg ξ
    _ ≤ K * 1 * ‖ξ‖ := by gcongr
    _ = K * ‖ξ‖ := by ring

/-- Homogeneous linear evolution `ξ ↦ (t ↦ exp (t • B) (Q ξ))` into `ℝ≥0 →ᵇ X` under a forward
exponential bound on `Q`. -/
noncomputable def lyapunovPerronOpHomogeneousCLM (B Q : X →L[ℝ] X) {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X,
      ‖NormedSpace.exp (t • B) (Q v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) :
    X →L[ℝ] (ℝ≥0 →ᵇ X) :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t : ℝ≥0 ↦ NormedSpace.exp ((t : ℝ) • B) (Q ξ))
        (((differentiable_exp_smul_const ℝ B).continuous.comp NNReal.continuous_coe).clm_apply
          continuous_const)
        (K * ‖ξ‖) (norm_exp_smul_Q_le hs ξ)
      map_add' := fun ξ ζ ↦ by ext t; simp
      map_smul' := fun c ξ ↦ by ext t; simp }
    K fun ξ ↦ (BoundedContinuousFunction.norm_le (by positivity)).2 (norm_exp_smul_Q_le hs ξ)

/-- Evaluation of `ODE.lyapunovPerronOpHomogeneousCLM`. -/
@[simp, grind =]
theorem lyapunovPerronOpHomogeneousCLM_apply (B Q : X →L[ℝ] X) {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X,
      ‖NormedSpace.exp (t • B) (Q v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (ξ : X) (t : ℝ≥0) :
    lyapunovPerronOpHomogeneousCLM B Q hs ξ t = NormedSpace.exp ((t : ℝ) • B) (Q ξ) := by rfl

/-- The operator norm of `ODE.lyapunovPerronOpHomogeneousCLM` is at most `K`. -/
theorem norm_lyapunovPerronOpHomogeneousCLM_le (B Q : X →L[ℝ] X) {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X,
      ‖NormedSpace.exp (t • B) (Q v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) :
    ‖lyapunovPerronOpHomogeneousCLM B Q hs‖ ≤ K :=
  LinearMap.mkContinuous_norm_le _ K.coe_nonneg _

/-- Contraction property of the Lyapunov–Perron fixed-point step operator on `ℝ≥0 →ᵇ X`. -/
theorem contractingWith_lyapunovPerronOpStep (B Q : X →L[ℝ] X)
    (Θ : (ℝ≥0 →ᵇ X) → ℝ≥0 →ᵇ X) {K α ε : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X,
      ‖NormedSpace.exp (t • B) (Q v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : X,
      ‖NormedSpace.exp (t • B) (v - Q v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) (hΘ : LipschitzWith ε Θ) (hsmall : 2 * K * ε < α) (ξ : X) :
    ContractingWith (2 * K * ε / α) (fun w ↦ lyapunovPerronOpHomogeneousCLM B Q hs ξ +
      ContinuousLinearMap.lyapunovPerronIntegralCLM B Q hs hu hα (Θ w)) := by
  refine ⟨(div_lt_one hα).2 hsmall, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  let I := ContinuousLinearMap.lyapunovPerronIntegralCLM B Q hs hu hα
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
  calc ‖I (Θ w₁ - Θ w₂)‖
      ≤ ‖I‖ * ‖Θ w₁ - Θ w₂‖ := I.le_opNorm _
    _ ≤ (2 * K / α) * (ε * dist w₁ w₂) := mul_le_mul
        (ContinuousLinearMap.norm_lyapunovPerronIntegralCLM_le hs hu hα)
        (by simpa only [dist_eq_norm] using hΘ.dist_le_mul w₁ w₂) (norm_nonneg _) (by positivity)
    _ = ((2 * K * ε / α : ℝ≥0) : ℝ) * dist w₁ w₂ := by
        rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat]; ring

/-- **The operator-valued Lyapunov--Perron fixed point** solving
`w = lyapunovPerronOpHomogeneousCLM hs ξ + lyapunovPerronIntegralCLM B Q hs hu hα (Θ w)`
for a globally `ε`-Lipschitz curve operator `Θ : (ℝ≥0 →ᵇ X) → (ℝ≥0 →ᵇ X)` with `2 * K * ε < α`. -/
noncomputable def lyapunovPerronOpFixedPoint (B Q : X →L[ℝ] X)
    (Θ : (ℝ≥0 →ᵇ X) → ℝ≥0 →ᵇ X) {K α ε : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X,
      ‖NormedSpace.exp (t • B) (Q v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : X,
      ‖NormedSpace.exp (t • B) (v - Q v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) (hΘ : LipschitzWith ε Θ) (hsmall : 2 * K * ε < α) (ξ : X) : ℝ≥0 →ᵇ X :=
  ContractingWith.fixedPoint _
    (contractingWith_lyapunovPerronOpStep B Q Θ hs hu hα hΘ hsmall ξ)

section Solver

variable {B Q : X →L[ℝ] X} {Θ : (ℝ≥0 →ᵇ X) → ℝ≥0 →ᵇ X} {K α ε : ℝ≥0}
  (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X,
    ‖NormedSpace.exp (t • B) (Q v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
  (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : X,
    ‖NormedSpace.exp (t • B) (v - Q v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
  (hα : 0 < α) (hΘ : LipschitzWith ε Θ) (hsmall : 2 * K * ε < α)

/-- Fixed-point equation satisfied by `ODE.lyapunovPerronOpFixedPoint`. -/
theorem lyapunovPerronOpFixedPoint_eq (ξ : X) :
    lyapunovPerronOpFixedPoint B Q Θ hs hu hα hΘ hsmall ξ =
      lyapunovPerronOpHomogeneousCLM B Q hs ξ +
        ContinuousLinearMap.lyapunovPerronIntegralCLM B Q hs hu hα
          (Θ (lyapunovPerronOpFixedPoint B Q Θ hs hu hα hΘ hsmall ξ)) :=
  (ContractingWith.fixedPoint_isFixedPt
    (contractingWith_lyapunovPerronOpStep B Q Θ hs hu hα hΘ hsmall ξ)).symm

/-- Uniqueness of solutions to the operator Lyapunov--Perron fixed-point equation. -/
theorem eq_lyapunovPerronOpFixedPoint {ξ : X} {w : ℝ≥0 →ᵇ X}
    (hw : w = lyapunovPerronOpHomogeneousCLM B Q hs ξ +
      ContinuousLinearMap.lyapunovPerronIntegralCLM B Q hs hu hα (Θ w)) :
    w = lyapunovPerronOpFixedPoint B Q Θ hs hu hα hΘ hsmall ξ :=
  ContractingWith.fixedPoint_unique
    (contractingWith_lyapunovPerronOpStep B Q Θ hs hu hα hΘ hsmall ξ) hw.symm

/-- When `Θ 0 = 0`, the fixed point at parameter `0` is the zero curve. -/
@[simp]
theorem lyapunovPerronOpFixedPoint_zero (hΘ0 : Θ 0 = 0) :
    lyapunovPerronOpFixedPoint B Q Θ hs hu hα hΘ hsmall 0 = 0 := by
  refine (eq_lyapunovPerronOpFixedPoint hs hu hα hΘ hsmall ?_).symm; simp [hΘ0]

/-- When `Q` is idempotent, `ODE.lyapunovPerronOpFixedPoint` depends only on `Q ξ`. -/
@[simp]
theorem lyapunovPerronOpFixedPoint_proj (hQ : IsIdempotentElem Q) (ξ : X) :
    lyapunovPerronOpFixedPoint B Q Θ hs hu hα hΘ hsmall (Q ξ) =
      lyapunovPerronOpFixedPoint B Q Θ hs hu hα hΘ hsmall ξ := by
  refine (eq_lyapunovPerronOpFixedPoint hs hu hα hΘ hsmall ?_).symm
  have hE : lyapunovPerronOpHomogeneousCLM B Q hs (Q ξ) =
      lyapunovPerronOpHomogeneousCLM B Q hs ξ := by
    ext t; simp only [lyapunovPerronOpHomogeneousCLM_apply, ← mul_apply_eq_comp, hQ.eq]
  rw [hE, ← lyapunovPerronOpFixedPoint_eq]

/-- When `Q` is idempotent and commutes with `B`, the `Q`-component of `w_* ξ 0` equals `Q ξ`. -/
@[simp]
theorem apply_lyapunovPerronOpFixedPoint_zero (hQ : IsIdempotentElem Q) (hBQ : Commute B Q)
    (ξ : X) :
    Q (lyapunovPerronOpFixedPoint B Q Θ hs hu hα hΘ hsmall ξ 0) = Q ξ := by
  have heq := congrArg (fun f : ℝ≥0 →ᵇ X ↦ Q (f 0))
    (lyapunovPerronOpFixedPoint_eq hs hu hα hΘ hsmall ξ)
  simp only [FunLike.coe_add, Pi.add_apply, map_add, lyapunovPerronOpHomogeneousCLM_apply,
    NNReal.coe_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self,
    ContinuousLinearMap.lyapunovPerronIntegralCLM_apply,
    ContinuousLinearMap.apply_lyapunovPerronIntegral_zero hQ hBQ, add_zero] at heq
  rwa [← mul_apply_eq_comp, hQ.eq] at heq

/-- Lipschitz dependence of `ODE.lyapunovPerronOpFixedPoint` on `ξ`. -/
theorem lipschitzWith_lyapunovPerronOpFixedPoint :
    LipschitzWith (K / (1 - 2 * K * ε / α))
      (lyapunovPerronOpFixedPoint B Q Θ hs hu hα hΘ hsmall) := by
  have hlt : 2 * K * ε / α < 1 := (div_lt_one hα).2 hsmall
  refine LipschitzWith.of_dist_le_mul fun ξ ζ ↦ ?_
  have hdist (w : ℝ≥0 →ᵇ X) :
      dist (lyapunovPerronOpHomogeneousCLM B Q hs ξ +
          ContinuousLinearMap.lyapunovPerronIntegralCLM B Q hs hu hα (Θ w))
        (lyapunovPerronOpHomogeneousCLM B Q hs ζ +
          ContinuousLinearMap.lyapunovPerronIntegralCLM B Q hs hu hα (Θ w)) ≤
      (K : ℝ) * dist ξ ζ := by
    rw [dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub, dist_eq_norm]
    exact ((lyapunovPerronOpHomogeneousCLM B Q hs).le_opNorm (ξ - ζ)).trans
      (mul_le_mul_of_nonneg_right (norm_lyapunovPerronOpHomogeneousCLM_le B Q hs) (norm_nonneg _))
  have h := ContractingWith.dist_fixedPoint_fixedPoint_of_dist_le'
    (contractingWith_lyapunovPerronOpStep B Q Θ hs hu hα hΘ hsmall ξ)
    (fun w ↦ lyapunovPerronOpHomogeneousCLM B Q hs ζ +
      ContinuousLinearMap.lyapunovPerronIntegralCLM B Q hs hu hα (Θ w))
    (ContractingWith.fixedPoint_isFixedPt
      (contractingWith_lyapunovPerronOpStep B Q Θ hs hu hα hΘ hsmall ξ))
    (ContractingWith.fixedPoint_isFixedPt
      (contractingWith_lyapunovPerronOpStep B Q Θ hs hu hα hΘ hsmall ζ)) hdist
  rw [NNReal.coe_div, NNReal.coe_sub hlt.le, NNReal.coe_one]
  calc dist (lyapunovPerronOpFixedPoint B Q Θ hs hu hα hΘ hsmall ξ)
        (lyapunovPerronOpFixedPoint B Q Θ hs hu hα hΘ hsmall ζ)
      ≤ K * dist ξ ζ / (1 - ((2 * K * ε / α : ℝ≥0) : ℝ)) := h
    _ = (K : ℝ) / (1 - ((2 * K * ε / α : ℝ≥0) : ℝ)) * dist ξ ζ := by ring

/-- Uniform norm bound `‖w_* ξ‖ ≤ K / (1 - 2 K ε / α) * ‖Q ξ‖` when `Θ 0 = 0` and `Q` is
idempotent. -/
theorem norm_lyapunovPerronOpFixedPoint_le (hΘ0 : Θ 0 = 0) (hQ : IsIdempotentElem Q) (ξ : X) :
    ‖lyapunovPerronOpFixedPoint B Q Θ hs hu hα hΘ hsmall ξ‖ ≤
      (K : ℝ) / (1 - 2 * K * ε / α) * ‖Q ξ‖ := by
  have hlt : 2 * K * ε / α < 1 := (div_lt_one hα).2 hsmall
  have h := (lipschitzWith_lyapunovPerronOpFixedPoint hs hu hα hΘ hsmall).dist_le_mul (Q ξ) 0
  rwa [lyapunovPerronOpFixedPoint_proj hs hu hα hΘ hsmall hQ,
    lyapunovPerronOpFixedPoint_zero hs hu hα hΘ hsmall hΘ0,
    dist_zero_right, dist_zero_right, NNReal.coe_div, NNReal.coe_sub hlt.le, NNReal.coe_one,
    NNReal.coe_div, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat] at h

/-- For every `ξ : X`, the extension `t ↦ exp (t • B) (Q ξ) + I (Θ (w_* ξ)) t` agrees with
`w_* ξ t.toNNReal` on `[0, ∞)` and solves `W' = B W + Θ (w_* ξ)` everywhere on `ℝ`. -/
theorem hasDerivAt_lyapunovPerronOpFixedPoint_ext (ξ : X) :
    let w := lyapunovPerronOpFixedPoint B Q Θ hs hu hα hΘ hsmall ξ
    let g : ℝ → X := fun s ↦ Θ w s.toNNReal
    let W : ℝ → X := fun t ↦ NormedSpace.exp (t • B) (Q ξ) +
      ContinuousLinearMap.lyapunovPerronIntegral B Q g t
    (∀ t ≥ (0 : ℝ), W t = w t.toNNReal) ∧
      ∀ t : ℝ, HasDerivAt W (B (W t) + g t) t := by
  intro w g W
  refine ⟨fun t ht ↦ ?_, fun t ↦ ?_⟩
  · have hfix := congrArg (fun f : ℝ≥0 →ᵇ X ↦ f t.toNNReal)
      (lyapunovPerronOpFixedPoint_eq hs hu hα hΘ hsmall ξ)
    simpa only [W, g, FunLike.coe_add, Pi.add_apply, lyapunovPerronOpHomogeneousCLM_apply,
      ContinuousLinearMap.lyapunovPerronIntegralCLM_apply,
      Real.coe_toNNReal t ht] using hfix.symm
  · have hD := ((hasDerivAt_exp_smul_const' B t).clm_apply (hasDerivAt_const t (Q ξ))).add
      (ContinuousLinearMap.hasDerivAt_lyapunovPerronIntegral hu hα
        ((Θ w).continuous.comp continuous_real_toNNReal) (fun s ↦ (Θ w).norm_coe_le_norm _) t)
    refine hD.congr_deriv ?_; simp only [W, map_add, map_zero, add_zero, mul_apply_eq_comp]; abel

/-- **Uniqueness of bounded forward forced solutions**: when `Q` is idempotent and commutes with
`B`, any bounded continuous curve `z : ℝ≥0 →ᵇ X` whose extension `t ↦ z t.toNNReal` solves
`z' = B z + Θ z` on `[0, ∞)` satisfies `z = w_* (Q (z 0))`. -/
theorem eq_lyapunovPerronOpFixedPoint_of_isIntegralCurveOn (hQ : IsIdempotentElem Q)
    (hBQ : Commute B Q) {z : ℝ≥0 →ᵇ X}
    (hz : IsIntegralCurveOn (fun t : ℝ ↦ z t.toNNReal)
      (fun s y ↦ B y + Θ z s.toNNReal) (Ici 0)) :
    z = lyapunovPerronOpFixedPoint B Q Θ hs hu hα hΘ hsmall (Q (z 0)) := by
  rw [lyapunovPerronOpFixedPoint_proj hs hu hα hΘ hsmall hQ]
  refine eq_lyapunovPerronOpFixedPoint hs hu hα hΘ hsmall ?_
  let g : ℝ → X := fun s ↦ Θ z s.toNNReal
  let W : ℝ → X := fun t ↦ NormedSpace.exp (t • B) (Q (z 0)) +
    ContinuousLinearMap.lyapunovPerronIntegral B Q g t
  have hW_deriv (t : ℝ) : HasDerivAt W (B (W t) + g t) t := by
    have hD := ((hasDerivAt_exp_smul_const' B t).clm_apply (hasDerivAt_const t (Q (z 0)))).add
      (ContinuousLinearMap.hasDerivAt_lyapunovPerronIntegral hu hα
        ((Θ z).continuous.comp continuous_real_toNNReal) (fun s ↦ (Θ z).norm_coe_le_norm _) t)
    refine hD.congr_deriv ?_; simp only [W, map_add, map_zero, add_zero, mul_apply_eq_comp]; abel
  let diff : ℝ → X := fun t ↦ z t.toNNReal - W t
  have hdiff_exp (t : ℝ) (ht : 0 ≤ t) : diff t = NormedSpace.exp (t • B) (diff 0) :=
    ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
      ((z.continuous.comp continuous_real_toNNReal).continuousOn.sub
        (continuous_iff_continuousAt.2 fun t ↦ (hW_deriv t).continuousAt).continuousOn)
      (fun t ht ↦ (((hz t ht).mono (Ici_subset_Ici.2 ht)).sub
        (hW_deriv t).hasDerivWithinAt).congr_deriv (by
          simp only [g, Pi.sub_apply, Function.comp_apply, map_sub]; abel)) ht
  have hQdiff0 : Q (diff 0) = 0 := by
    have hint := ContinuousLinearMap.apply_lyapunovPerronIntegral_zero (g := g) hQ hBQ
    simp only [diff, W, Real.toNNReal_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self,
      map_sub, map_add, hint, add_zero]
    rw [← mul_apply_eq_comp, hQ.eq, sub_self]
  have hdiff0 : diff 0 = 0 := by
    refine ContinuousLinearMap.eq_zero_of_norm_exp_smul_apply_le hu hα hBQ hQdiff0
      (C := ‖z‖ + (K * ‖z 0‖ + 2 * K * ‖Θ z‖ / α)) fun t ht ↦ ?_
    rw [← hdiff_exp t ht]
    refine (norm_sub_le _ _).trans (add_le_add (z.norm_coe_le_norm _) ((norm_add_le _ _).trans
      (add_le_add ?_ (ContinuousLinearMap.norm_lyapunovPerronIntegral_le hs hu hα
        (fun s ↦ (Θ z).norm_coe_le_norm _) ht))))
    have hexp1 : Real.exp (-(α : ℝ) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr α.val_nonneg) ht)
    exact (hs t ht _).trans (by gcongr; exact
        (mul_le_of_le_one_right K.val_nonneg hexp1).trans_eq rfl)
  ext s
  have h := hdiff_exp (s : ℝ) s.val_nonneg; rw [hdiff0, map_zero] at h
  have hzs : z s = W (s : ℝ) := sub_eq_zero.mp (by simpa only [diff, Real.toNNReal_coe] using h)
  rw [hzs]
  simp only [W, g, FunLike.coe_add, Pi.add_apply, lyapunovPerronOpHomogeneousCLM_apply,
    ContinuousLinearMap.lyapunovPerronIntegralCLM_apply]

/-- **`C^k` smoothness of `ODE.lyapunovPerronOpFixedPoint` via the implicit function theorem**:
if `1 ≤ k` and `Θ` is `C^k` at `w_* ξ₀`, then `ξ ↦ w_* ξ` is `C^k` at `ξ₀`. -/
theorem contDiffAt_lyapunovPerronOpFixedPoint {k : ℕ} (hk : 1 ≤ k) {ξ₀ : X}
    (hΘ_cd : ContDiffAt ℝ k Θ (lyapunovPerronOpFixedPoint B Q Θ hs hu hα hΘ hsmall ξ₀)) :
    ContDiffAt ℝ k (lyapunovPerronOpFixedPoint B Q Θ hs hu hα hΘ hsmall) ξ₀ := by
  let w₀ := lyapunovPerronOpFixedPoint B Q Θ hs hu hα hΘ hsmall ξ₀
  let E := lyapunovPerronOpHomogeneousCLM B Q hs
  let I := ContinuousLinearMap.lyapunovPerronIntegralCLM B Q hs hu hα
  let F : X × (ℝ≥0 →ᵇ X) → ℝ≥0 →ᵇ X := fun p ↦ p.2 - (E p.1 + I (Θ p.2))
  have hk_ne : ((k : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hk
  have hF_cd : ContDiffAt ℝ k F (ξ₀, w₀) :=
    contDiffAt_snd.sub ((E.contDiff.contDiffAt.comp (ξ₀, w₀) contDiffAt_fst).add
      (I.contDiff.contDiffAt.comp (ξ₀, w₀) (hΘ_cd.comp (ξ₀, w₀) contDiffAt_snd)))
  have hΘ_der : HasFDerivAt Θ (fderiv ℝ Θ w₀) w₀ := (hΘ_cd.differentiableAt hk_ne).hasFDerivAt
  have hF_der : HasFDerivAt F (ContinuousLinearMap.snd ℝ X (ℝ≥0 →ᵇ X) -
      (E ∘L ContinuousLinearMap.fst ℝ X (ℝ≥0 →ᵇ X) +
        I ∘L fderiv ℝ Θ w₀ ∘L ContinuousLinearMap.snd ℝ X (ℝ≥0 →ᵇ X))) (ξ₀, w₀) :=
    hasFDerivAt_snd.sub ((E.hasFDerivAt.comp (ξ₀, w₀) hasFDerivAt_fst).add
      (I.hasFDerivAt.comp (ξ₀, w₀) (hΘ_der.comp (ξ₀, w₀) hasFDerivAt_snd)))
  have hnorm_lt : ‖I ∘L fderiv ℝ Θ w₀‖ < 1 := by
    calc ‖I ∘L fderiv ℝ Θ w₀‖ ≤ ‖I‖ * ‖fderiv ℝ Θ w₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (2 * K / α) * ε := mul_le_mul
          (ContinuousLinearMap.norm_lyapunovPerronIntegralCLM_le hs hu hα)
          (hΘ_der.le_of_lipschitz hΘ) (norm_nonneg _) (by positivity)
      _ = 2 * K * ε / α := by ring
      _ < 1 := (div_lt_one (show (0 : ℝ) < α from hα)).mpr hsmall
  have hinv : (fderiv ℝ F (ξ₀, w₀) ∘L ContinuousLinearMap.inr ℝ X (ℝ≥0 →ᵇ X)).IsInvertible := by
    have hpart : fderiv ℝ F (ξ₀, w₀) ∘L ContinuousLinearMap.inr ℝ X (ℝ≥0 →ᵇ X) =
        1 - I ∘L fderiv ℝ Θ w₀ := by rw [hF_der.fderiv]; ext h; simp
    rw [hpart]
    exact ⟨ContinuousLinearEquiv.ofUnit (isUnit_one_sub_of_norm_lt_one hnorm_lt).unit, rfl⟩
  have hF0 : F (ξ₀, w₀) = 0 := by
    dsimp [F, E, I, w₀]; rw [sub_eq_zero]
    exact lyapunovPerronOpFixedPoint_eq hs hu hα hΘ hsmall ξ₀
  refine (hF_cd.contDiffAt_implicitFunction hk_ne hinv).congr_of_eventuallyEq ?_
  filter_upwards [hF_cd.eventually_apply_implicitFunction hk_ne hinv] with ξ hξ
  exact (eq_lyapunovPerronOpFixedPoint hs hu hα hΘ hsmall
    (sub_eq_zero.mp (hξ.trans hF0))).symm

end Solver

end OpFixedPoint

/-! ### Part 4: Nonhyperbolic Local $C^k$ Unstable Manifold Theorem -/

section UnstableManifoldTheorem

private noncomputable def orbitalGauge {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Q : X →L[ℝ] X) (β : ℝ) (w_star : X → ℝ≥0 →ᵇ X) (ξ : X) : ℝ :=
  sSup (Set.range fun s : ℝ≥0 ↦ ‖Q (Real.exp (-β * (s : ℝ)) • w_star ξ s)‖)

private lemma orbitalGauge_bddAbove {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Q : X →L[ℝ] X) {β : ℝ} (hβ : 0 ≤ β) (w_star : X → ℝ≥0 →ᵇ X) (ξ : X) :
    BddAbove (Set.range fun s : ℝ≥0 ↦ ‖Q (Real.exp (-β * (s : ℝ)) • w_star ξ s)‖) := by
  refine ⟨‖Q‖ * ‖w_star ξ‖, ?_⟩
  rintro _ ⟨s, rfl⟩; dsimp only
  rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hexp1 : Real.exp (-β * (s : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) s.val_nonneg)
  calc Real.exp (-β * s) * ‖Q (w_star ξ s)‖
      ≤ 1 * (‖Q‖ * ‖w_star ξ s‖) := mul_le_mul hexp1 (Q.le_opNorm _) (norm_nonneg _) zero_le_one
    _ ≤ ‖Q‖ * ‖w_star ξ‖ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left ((w_star ξ).norm_coe_le_norm s) (norm_nonneg _)

private lemma continuous_orbitalGauge {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Q : X →L[ℝ] X) {β C_LP : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C_LP)
    {w_star : X → ℝ≥0 →ᵇ X} (hw_lip : ∀ a b : X, dist (w_star a) (w_star b) ≤ C_LP * dist a b) :
    Continuous (orbitalGauge Q β w_star) := by
  refine continuous_iff_continuousAt.2 fun ξ ↦ Metric.continuousAt_iff.2 fun δ hδ ↦ ?_
  let L_M : ℝ := ‖Q‖ * C_LP
  have hL_M : 0 ≤ L_M := mul_nonneg (norm_nonneg _) hC
  refine ⟨δ / (L_M + 1), div_pos hδ (by positivity), fun ζ hζ ↦ ?_⟩
  have hle (a b : X) : orbitalGauge Q β w_star a - orbitalGauge Q β w_star b ≤ L_M * dist a b := by
    refine sub_le_iff_le_add.mpr (csSup_le (Set.range_nonempty _) ?_)
    rintro _ ⟨s, rfl⟩; dsimp only
    have hexp1 : Real.exp (-β * (s : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) s.val_nonneg)
    have htri := norm_sub_norm_le
      (Q (Real.exp (-β * (s : ℝ)) • w_star a s)) (Q (Real.exp (-β * (s : ℝ)) • w_star b s))
    have hdiff : ‖Q (Real.exp (-β * (s : ℝ)) • w_star a s) -
        Q (Real.exp (-β * (s : ℝ)) • w_star b s)‖ ≤ L_M * dist a b := by
      rw [← map_sub, ← smul_sub, map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hwas : ‖w_star a s - w_star b s‖ ≤ C_LP * dist a b := by
        rw [← dist_eq_norm]
        exact (BoundedContinuousFunction.dist_coe_le_dist (f := w_star a) (g := w_star b) s).trans
          (hw_lip a b)
      have hQexp : ‖Q (w_star a s - w_star b s)‖ ≤ L_M * dist a b :=
        (Q.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hwas (norm_nonneg _)).trans_eq (by ring))
      exact (mul_le_mul hexp1 hQexp (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hsup : ‖Q (Real.exp (-β * (s : ℝ)) • w_star b s)‖ ≤ orbitalGauge Q β w_star b :=
      le_csSup (orbitalGauge_bddAbove Q hβ w_star b) ⟨s, rfl⟩
    linarith
  have hmul : (L_M + 1) * dist ζ ξ < δ := by
    rw [mul_comm]; exact (lt_div_iff₀ (by positivity : (0 : ℝ) < L_M + 1)).mp hζ
  have h1 : orbitalGauge Q β w_star ζ - orbitalGauge Q β w_star ξ < δ :=
    (hle ζ ξ).trans_lt (by nlinarith [dist_nonneg (x := ζ) (y := ξ)])
  have h2 : orbitalGauge Q β w_star ξ - orbitalGauge Q β w_star ζ < δ := by
    rw [dist_comm] at hmul
    exact (hle ξ ζ).trans_lt (by nlinarith [dist_nonneg (x := ξ) (y := ζ)])
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma backwardCurve_solves {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {M_lin : E →L[ℝ] E} {Nr : E → E} {B Q : E →L[ℝ] E}
    {Θ : (ℝ≥0 →ᵇ E) → ℝ≥0 →ᵇ E} {K α ε : ℝ≥0} {β r : ℝ} (hβ : 0 ≤ β)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • B) (Q v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • B) (v - Q v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) (hΘ : LipschitzWith ε Θ) (hsmall : 2 * K * ε < α)
    (hB : ∀ x, B x = β • x - M_lin x)
    (hNr_eq : EqOn Nr (fun z ↦ f z - M_lin z) (closedBall (0 : E) r))
    (hΘ_apply : ∀ w (s : ℝ≥0),
      Θ w s = -(Real.exp (β * (s : ℝ)) • Nr (Real.exp (-β * (s : ℝ)) • w s)))
    {ξ : E} (hξ : ‖lyapunovPerronOpFixedPoint B Q Θ hs hu hα hΘ hsmall ξ‖ < r) :
    let w := lyapunovPerronOpFixedPoint B Q Θ hs hu hα hΘ hsmall ξ
    let y : ℝ → E := fun t ↦ Real.exp (β * t) • w (-t).toNNReal
    (∀ t ≤ (0 : ℝ), y t ∈ ball (0 : E) r) ∧
    (∀ t ≤ (0 : ℝ), HasDerivWithinAt y (f (y t)) (Iic 0) t) ∧
    (∀ t < (0 : ℝ), HasDerivAt y (f (y t)) t) := by
  intro w y
  have hy_ball : ∀ t ≤ (0 : ℝ), y t ∈ ball (0 : E) r := fun t ht ↦ by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp1 : Real.exp (β * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ ht)
    exact (mul_le_mul hexp1 (w.norm_coe_le_norm _) (norm_nonneg _) zero_le_one).trans_lt
      (by simpa only [one_mul] using hξ)
  have hW := hasDerivAt_lyapunovPerronOpFixedPoint_ext hs hu hα hΘ hsmall ξ
  dsimp only at hW
  let g : ℝ → E := fun s ↦ Θ w s.toNNReal
  let W : ℝ → E := fun s ↦ NormedSpace.exp (s • B) (Q ξ) +
    ContinuousLinearMap.lyapunovPerronIntegral B Q g s
  let y_ext : ℝ → E := fun t ↦ Real.exp (β * t) • W (-t)
  have hy_eq : EqOn y y_ext (Iic 0) := fun t ht ↦ by
    have hWt := hW.1 (-t) (neg_nonneg.mpr ht); change W (-t) = w (-t).toNNReal at hWt
    dsimp [y, y_ext]; rw [hWt]
  have hy_ext_deriv : ∀ t ≤ (0 : ℝ), HasDerivAt y_ext (f (y t)) t := fun t ht ↦ by
    have hexp_d : HasDerivAt (fun τ : ℝ ↦ Real.exp (β * τ)) (β * Real.exp (β * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul β).exp
    have hW_d : HasDerivAt (fun τ : ℝ ↦ W (-τ)) (-(B (W (-t)) + g (-t))) t :=
      ((hW.2 (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp only [W, g, neg_one_smul]; abel)
    refine (hexp_d.smul hW_d).congr_deriv ?_
    have hWt : W (-t) = w (-t).toNNReal := hW.1 (-t) (neg_nonneg.mpr ht)
    have hyt : Real.exp (β * t) • W (-t) = y t := by rw [hWt]
    have hgt : g (-t) = -(Real.exp (β * -t) • Nr (y t)) := by
      dsimp [g, y]
      rw [hΘ_apply w (-t).toNNReal, Real.coe_toNNReal (-t) (neg_nonneg.mpr ht),
        show -β * -t = β * t by ring]
    have hNr_yt : Nr (y t) = f (y t) - M_lin (y t) :=
      hNr_eq (ball_subset_closedBall (hy_ball t ht))
    rw [hB, hgt, hNr_yt]
    simp only [neg_add, smul_add, smul_neg, smul_sub, neg_neg, smul_smul]
    rw [← Real.exp_add, show β * t + β * -t = 0 by ring, Real.exp_zero, ← map_smul, hyt,
      mul_comm (Real.exp (β * t)) β]
    simp only [one_smul]; abel
  refine ⟨hy_ball, fun t ht ↦ (hy_ext_deriv t ht).hasDerivWithinAt.congr hy_eq (hy_eq ht),
    fun t ht ↦ (hy_ext_deriv t ht.le).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_Iio.mem_nhds ht) fun τ hτ ↦ hy_eq hτ.le)⟩

private lemma reverse_integralCurveOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {r : ℝ} {γ : ℝ → E}
    (h_ball : ∀ t ≤ (0 : ℝ), γ t ∈ ball (0 : E) r)
    (h_deriv : ∀ t ≤ (0 : ℝ), HasDerivWithinAt γ (f (γ t)) (Iic 0) t) :
    ∀ τ ∈ Ici (0 : ℝ), γ (-τ) ∈ ball (0 : E) r ∧
      HasDerivWithinAt (fun s ↦ γ (-s)) (-f (γ (-τ))) (Ici 0) τ := by
  intro τ hτ
  have hrev := (isIntegralCurveOn_comp_mul_ne_zero (γ := γ) (v := fun _ ↦ f) (s := Iic 0)
    (a := -1) (by norm_num)).mpr h_deriv
  rw [show ((-1 : ℝ)⁻¹ • Iic (0 : ℝ)) = Ici (0 : ℝ) by ext s; simp] at hrev
  exact ⟨h_ball (-τ) (neg_nonpos.mpr hτ),
    by simpa [Function.comp_def, mul_neg_one] using hrev τ hτ⟩

private lemma backwardCurve_unique_in_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {r : ℝ} (hf_cd : ContDiffOn ℝ 1 f (ball (0 : E) r))
    {y z : ℝ → E} (hy0 : y 0 = z 0)
    (hy_ball : ∀ t ≤ (0 : ℝ), y t ∈ ball (0 : E) r)
    (hy_deriv : ∀ t ≤ (0 : ℝ), HasDerivWithinAt y (f (y t)) (Iic 0) t)
    (hz_sol : ∀ t ∈ Iic (0 : ℝ),
      z t ∈ ball (0 : E) r ∧ HasDerivWithinAt z (f (z t)) (Iic 0) t) :
    EqOn z y (Iic 0) := by
  have heq_rev : EqOn (fun s ↦ z (-s)) (fun s ↦ y (-s)) (Ici 0) :=
    eqOn_Ici_of_contDiffOn_open isOpen_ball hf_cd.neg
      (reverse_integralCurveOn (fun t ht ↦ (hz_sol t ht).1) (fun t ht ↦ (hz_sol t ht).2))
      (reverse_integralCurveOn hy_ball hy_deriv) (by simp [hy0])
  intro t ht; simpa only [neg_neg] using heq_rev (neg_nonneg.mpr ht)

private lemma backwardCurve_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {M_lin Nr : E → E} {B Q : E →L[ℝ] E}
    {Θ : (ℝ≥0 →ᵇ E) → ℝ≥0 →ᵇ E} {K α ε : ℝ≥0} {β r ρ : ℝ} (hβ : 0 < β)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • B) (Q v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • B) (v - Q v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) (hΘ : LipschitzWith ε Θ) (hsmall : 2 * K * ε < α)
    (hQ : IsIdempotentElem Q) (hBQ : Commute B Q)
    (hB : ∀ x, B x = β • x - M_lin x) (hM_smul : ∀ (c : ℝ) (x : E), M_lin (c • x) = c • M_lin x)
    (hNr_eq : EqOn Nr (fun z ↦ f z - M_lin z) (closedBall (0 : E) r))
    (hΘ_apply : ∀ w (s : ℝ≥0),
      Θ w s = -(Real.exp (β * (s : ℝ)) • Nr (Real.exp (-β * (s : ℝ)) • w s)))
    {v : E}
    (hv_gauge : orbitalGauge Q β (lyapunovPerronOpFixedPoint B Q Θ hs hu hα hΘ hsmall) v < ρ)
    {y : ℝ → E}
    (hy_def : ∀ t : ℝ, y t = Real.exp (β * t) •
      lyapunovPerronOpFixedPoint B Q Θ hs hu hα hΘ hsmall v (-t).toNNReal)
    (hy_ball : ∀ t ≤ (0 : ℝ), y t ∈ ball (0 : E) r)
    (hy_deriv : ∀ t ≤ (0 : ℝ), HasDerivWithinAt y (f (y t)) (Iic 0) t) :
    let w_star := lyapunovPerronOpFixedPoint B Q Θ hs hu hα hΘ hsmall
    let Φ := fun ξ : E ↦ w_star ξ 0 - Q ξ
    ∀ t ≤ (0 : ℝ),
      y t ∈ (fun x ↦ x + Φ x) '' ({ξ : E | orbitalGauge Q β w_star ξ < ρ} ∩
        Set.range (Q : E →ₗ[ℝ] E)) := by
  intro w_star Φ t ht
  let s₀ : ℝ≥0 := (-t).toNNReal
  have hs₀_coe : (s₀ : ℝ) = -t := Real.coe_toNNReal (-t) (neg_nonneg.mpr ht)
  let z_fun : ℝ≥0 → E := fun s ↦ Real.exp (β * t) • w_star v (s₀ + s)
  let z : ℝ≥0 →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup z_fun
    (continuous_const.smul ((w_star v).continuous.comp (continuous_const.add continuous_id)))
    ‖w_star v‖ fun s ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hexp1 : Real.exp (β * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le ht)
      exact (mul_le_mul hexp1 ((w_star v).norm_coe_le_norm _) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)
  have hz_eq (s : ℝ) (hs' : 0 ≤ s) : z s.toNNReal = Real.exp (β * s) • y (t - s) := by
    have hto : (-(t - s)).toNNReal = s₀ + s.toNNReal := by
      apply NNReal.coe_injective
      rw [Real.coe_toNNReal _ (neg_nonneg.mpr (by linarith)), NNReal.coe_add, hs₀_coe,
        Real.coe_toNNReal _ hs']; ring
    dsimp only [z, z_fun, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    rw [hy_def (t - s), hto, smul_smul, ← Real.exp_add]; congr 2; ring
  have hz_ic : IsIntegralCurveOn (fun s : ℝ ↦ z s.toNNReal)
      (fun τ u ↦ B u + Θ z τ.toNNReal) (Ici 0) := by
    intro s hs'
    have hexp_d : HasDerivAt (fun τ : ℝ ↦ Real.exp (β * τ)) (β * Real.exp (β * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id' s).const_mul β).exp
    have hy_d : HasDerivWithinAt (fun τ : ℝ ↦ y (t - τ)) (-f (y (t - s))) (Ici 0) s := by
      have hsub_d : HasDerivWithinAt (fun τ : ℝ ↦ t - τ) (-1 : ℝ) (Ici 0) s := by
        simpa using ((hasDerivAt_const s t).fun_sub (hasDerivAt_id' s)).hasDerivWithinAt
      have hcomp := (hy_deriv (t - s) (sub_nonpos.mpr (ht.trans hs'))).scomp s hsub_d
        (fun τ hτ ↦ mem_Iic.mpr (sub_nonpos.mpr (ht.trans (mem_Ici.mp hτ))))
      simpa only [Function.comp_def, neg_one_smul] using hcomp
    refine ((hexp_d.hasDerivWithinAt.smul hy_d).congr (fun τ hτ ↦ hz_eq τ hτ)
      (hz_eq s hs')).congr_deriv ?_
    have hf_eq : f (y (t - s)) = M_lin (y (t - s)) + Nr (y (t - s)) := by
      rw [hNr_eq (ball_subset_closedBall (hy_ball (t - s) (sub_nonpos.mpr (ht.trans hs')))),
        add_sub_cancel]
    have hys_eq : y (t - s) = Real.exp (-β * (s : ℝ)) • z s.toNNReal := by
      rw [hz_eq s hs', smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]
    have hM_eq : Real.exp (β * s) • M_lin (y (t - s)) = M_lin (z s.toNNReal) := by
      rw [← hM_smul, ← hz_eq s hs']
    have hβ_eq : (β * Real.exp (β * s)) • y (t - s) = β • z s.toNNReal := by
      rw [mul_smul, ← hz_eq s hs']
    dsimp only
    rw [hf_eq, smul_neg, smul_add, neg_add, hM_eq, hβ_eq, hB, hΘ_apply, Real.coe_toNNReal s hs',
      ← hys_eq]
    abel
  have hz_fix : z = w_star (Q (z 0)) :=
    eq_lyapunovPerronOpFixedPoint_of_isIntegralCurveOn hs hu hα hΘ hsmall hQ hBQ hz_ic
  have hz0 : z 0 = y t := by
    change Real.exp (β * t) • w_star v (s₀ + 0) = y t; rw [add_zero, hy_def t]
  let v' : E := Q (y t)
  have hv'_V₀ : orbitalGauge Q β w_star v' < ρ := by
    refine (csSup_le (Set.range_nonempty _) ?_).trans_lt hv_gauge
    rintro _ ⟨s, rfl⟩; dsimp only
    have hw_v' : w_star v' s = z s := by
      rw [hz0] at hz_fix; exact congrArg (fun f : ℝ≥0 →ᵇ E ↦ f s) hz_fix.symm
    have hterm : ‖Q (Real.exp (-β * (s : ℝ)) • w_star v' s)‖ =
        ‖Q (Real.exp (-β * ((s₀ + s : ℝ≥0) : ℝ)) • w_star v (s₀ + s))‖ := by
      rw [hw_v']; dsimp [z, z_fun]
      rw [smul_smul, ← Real.exp_add, hs₀_coe,
        show -β * (s : ℝ) + β * t = -β * (-t + (s : ℝ)) by ring]
    rw [hterm]
    exact le_csSup (orbitalGauge_bddAbove Q hβ.le w_star v) ⟨s₀ + s, rfl⟩
  refine ⟨v', ⟨hv'_V₀, ⟨y t, rfl⟩⟩, ?_⟩
  have hw_v'0 : w_star v' 0 = y t := by dsimp [v']; rw [← hz0, ← hz_fix]
  have hQv' : Q v' = v' := by dsimp [v']; rw [← mul_apply_eq_comp, hQ.eq]
  dsimp [Φ]; rw [hQv', hw_v'0]; abel

/-- **Nonhyperbolic Local `C^k` Unstable Manifold Theorem (given trichotomy)**: at an equilibrium
`f 0 = 0` of a `C^k` (`k ≥ 1`) vector field on a finite-dimensional real normed space `E`, given an
exponential trichotomy `(Pc, Ps, Pu, Kh, α)` of `fderiv ℝ f 0`, there exist an open neighborhood
`V₀` of `0`, a confinement ball `ball 0 r`, and a `C^k` graph map `Φ : E → E` on `V₀` tangent to
`Set.range (Pu : E →ₗ[ℝ] E)` at `0` whose graph over `U := V₀ ∩ Set.range (Pu : E →ₗ[ℝ] E)` is
negatively invariant, carries unique backward integral curves in `ball 0 r` tending exponentially
to `0` as `t → -∞`, and accounts for all positive-eigenvalue eigenvectors. -/
theorem exists_localUnstableManifold_of_trichotomy {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {k : ℕ} (hk : 1 ≤ k) (hf : ContDiffAt ℝ k f 0) (hf0 : f 0 = 0)
    (Pc Ps Pu : E →L[ℝ] E) {Kh α : ℝ} (hα : 0 < α)
    (htrich : ∀ γ : ℝ, 0 < γ → γ < α →
      ∃ Kc : ℝ, 0 < Kc ∧
        Dynamics.HasExponentialTrichotomy (fderiv ℝ f 0) Pc Ps Pu Kc Kh γ α) :
    (∀ (μ : ℝ) (v : E), 0 < μ → fderiv ℝ f 0 v = μ • v →
      Pu v = v ∧ v ∈ Set.range (Pu : E →ₗ[ℝ] E)) ∧
    ∃ (V₀ : Set E) (r : ℝ) (Φ : E → E),
      IsOpen V₀ ∧ (0 : E) ∈ V₀ ∧ 0 < r ∧
      ContDiffOn ℝ k Φ V₀ ∧
      Φ 0 = 0 ∧ HasFDerivAt Φ (0 : E →L[ℝ] E) 0 ∧
      (∀ ξ : E, Pu (Φ ξ) = 0) ∧ (∀ ξ : E, Φ (Pu ξ) = Φ ξ) ∧
      ∀ v ∈ V₀ ∩ Set.range (Pu : E →ₗ[ℝ] E), ∃ y : ℝ → E,
        y 0 = v + Φ v ∧
        (∀ t ≤ (0 : ℝ), HasDerivWithinAt y (f (y t)) (Iic 0) t) ∧
        (∀ t < (0 : ℝ), HasDerivAt y (f (y t)) t) ∧
        (∀ t ≤ (0 : ℝ),
          y t ∈ (fun x ↦ x + Φ x) '' (V₀ ∩ Set.range (Pu : E →ₗ[ℝ] E))) ∧
        (∀ t ≤ (0 : ℝ), y t ∈ Metric.ball (0 : E) r) ∧
        Tendsto y atBot (𝓝 0) ∧
        (∀ z : ℝ → E, z 0 = v + Φ v →
          (∀ t ∈ Iic (0 : ℝ),
            z t ∈ Metric.ball (0 : E) r ∧ HasDerivWithinAt z (f (z t)) (Iic 0) t) →
          EqOn z y (Iic 0)) := by
  have heig : ∀ (μ : ℝ) (v : E), 0 < μ → fderiv ℝ f 0 v = μ • v →
      Pu v = v ∧ v ∈ Set.range (Pu : E →ₗ[ℝ] E) := fun μ v hμ hv ↦ by
    have hres := Dynamics.HasExponentialTrichotomy.eq_zero_center_stable_of_apply_eq_smul_pos
      hα htrich hμ hv
    exact ⟨hres.2.2, ⟨v, hres.2.2⟩⟩
  refine ⟨heig, ?_⟩
  obtain ⟨Kc, _, h_trich⟩ := htrich (α / 4) (by positivity) (by linarith)
  rcases Dynamics.hasExponentialTrichotomy_iff.mp h_trich with
    ⟨_, _, hPu, _, _, _, _, _, _, _, _, _, hMPu, _, hKh_pos, _, _, _, _, _⟩
  let M : E →L[ℝ] E := fderiv ℝ f 0
  let β : ℝ := α / 2
  have hβ_pos : 0 < β := half_pos hα
  let B : E →L[ℝ] E := β • (1 : E →L[ℝ] E) - M
  let Q : E →L[ℝ] E := Pu
  have hBQ : Commute B Q := ((Commute.one_left Q).smul_left β).sub_left hMPu
  let K_B : ℝ≥0 := ⟨max Kh (Kc + Kh), le_max_of_le_left hKh_pos.le⟩
  let α_B : ℝ≥0 := ⟨α / 4, by positivity⟩
  have hα_B_pos : 0 < α_B := show (0 : ℝ) < α / 4 by positivity
  have hs_B : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • B) (Q v)‖ ≤ K_B * Real.exp (-α_B * t) * ‖v‖ :=
    fun t ht v ↦ h_trich.norm_exp_shifted_projUnstable_le ht v
  have hu_B : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • B) (v - Q v)‖ ≤ K_B * Real.exp (α_B * t) * ‖v‖ :=
    fun t ht v ↦ h_trich.norm_exp_shifted_sub_projUnstable_le ht v
  let ε : ℝ≥0 := α_B / (8 * (K_B + 1))
  have hsmall : 2 * K_B * (ε * 2) < α_B := by
    have hαR : (0 : ℝ) < α_B := hα_B_pos
    rw [← NNReal.coe_lt_coe]; push_cast [ε]
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [α_B.coe_nonneg, K_B.coe_nonneg]
  let N : E → E := fun z ↦ f z - M z
  have hN_cd : ContDiffAt ℝ k N 0 := hf.sub M.contDiff.contDiffAt
  have hk_ne : ((k : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hk
  have hN_der0 : HasFDerivAt N (0 : E →L[ℝ] E) 0 := by
    simpa only [N, M, Pi.sub_def, sub_self] using
      (hf.differentiableAt hk_ne).hasFDerivAt.fun_sub M.hasFDerivAt
  obtain ⟨s₁, hs₁, hN_lip₁⟩ :=
    ((hN_cd.of_le (by exact_mod_cast hk)).hasStrictFDerivAt hN_der0
      one_ne_zero).exists_lipschitzOnWith_of_nnNorm_lt ε (by simpa [ε] using hα_B_pos)
  obtain ⟨r₁, hr₁, hr₁s⟩ := Metric.mem_nhds_iff.1 hs₁
  obtain ⟨r₂, hr₂, hN_ucd₂⟩ := hN_cd.exists_uniformContDiffOn_closedBall
  let r : ℝ := min (r₁ / 2) r₂
  have hr : 0 < r := lt_min (half_pos hr₁) hr₂
  have hN_lip : LipschitzOnWith ε N (closedBall (0 : E) r) := hN_lip₁.mono
    ((closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁))).trans hr₁s)
  have hN_ucd : TauCeti.UniformContDiffOn ℝ k N (ball (0 : E) r) :=
    hN_ucd₂.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_right _ _)))
  let Nr : E → E := N ∘ TauCeti.radialRetraction r
  have hNr_lip : LipschitzWith (ε * 2) Nr := hN_lip.comp_radialRetraction hr.le
  have hNr0 : Nr 0 = 0 := by simp [Nr, N, hf0]
  have hNr_eq : EqOn Nr N (closedBall (0 : E) r) := fun x hx ↦ by
    simp [Nr, TauCeti.radialRetraction_of_norm_le (mem_closedBall_zero_iff.1 hx)]
  let Θ := weightedNonlinearityOp β Nr hNr_lip hNr0
  have hΘ_lip : LipschitzWith (ε * 2) Θ := lipschitzWith_weightedNonlinearityOp β Nr hNr_lip hNr0
  have hΘ0 : Θ 0 = 0 := weightedNonlinearityOp_zero β Nr hNr_lip hNr0
  let w_star := lyapunovPerronOpFixedPoint B Q Θ hs_B hu_B hα_B_pos hΘ_lip hsmall
  let Φ : E → E := fun ξ ↦ w_star ξ 0 - Q ξ
  have hlt_small : 2 * K_B * (ε * 2) / α_B < 1 := (div_lt_one hα_B_pos).mpr hsmall
  let C_LP : ℝ := (K_B : ℝ) / (1 - 2 * K_B * ((ε * 2 : ℝ≥0) : ℝ) / α_B)
  have hC_LP_nn : 0 ≤ C_LP := div_nonneg K_B.coe_nonneg
    (sub_pos.mpr ((div_lt_one (show (0 : ℝ) < α_B from hα_B_pos)).mpr hsmall)).le
  let ρ : ℝ := r / (2 * (C_LP + 1))
  have hρ_pos : 0 < ρ := div_pos hr (by positivity)
  have hC_LP_ρ : C_LP * ρ < r := by
    have hlt1 : C_LP / (2 * (C_LP + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    rw [show C_LP * ρ = r * (C_LP / (2 * (C_LP + 1))) by dsimp [ρ]; ring]
    exact (mul_lt_mul_of_pos_left hlt1 hr).trans_eq (mul_one r)
  have hM_le_Q (ξ : E) : ‖Q ξ‖ ≤ orbitalGauge Q β w_star ξ := by
    have h0 : ‖Q (w_star ξ 0)‖ ≤ orbitalGauge Q β w_star ξ :=
      le_csSup (orbitalGauge_bddAbove Q hβ_pos.le w_star ξ) ⟨0, by simp⟩
    rwa [apply_lyapunovPerronOpFixedPoint_zero hs_B hu_B hα_B_pos hΘ_lip hsmall hPu hBQ] at h0
  have hM_cont : Continuous (orbitalGauge Q β w_star) := by
    refine continuous_orbitalGauge Q hβ_pos.le hC_LP_nn fun a b ↦ ?_
    have hl := (lipschitzWith_lyapunovPerronOpFixedPoint hs_B hu_B hα_B_pos hΘ_lip
      hsmall).dist_le_mul a b
    change dist (w_star a) (w_star b) ≤ _ at hl
    rwa [NNReal.coe_div, NNReal.coe_sub hlt_small.le, NNReal.coe_one, NNReal.coe_div,
      NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat] at hl
  let V₀ : Set E := {ξ : E | orbitalGauge Q β w_star ξ < ρ}
  have h0V₀ : (0 : E) ∈ V₀ := by
    have hconst : ∀ s : ℝ≥0, ‖Q (Real.exp (-β * (s : ℝ)) • w_star 0 s)‖ = 0 := fun s ↦ by
      simp [w_star, lyapunovPerronOpFixedPoint_zero hs_B hu_B hα_B_pos hΘ_lip hsmall hΘ0]
    have hM0 : orbitalGauge Q β w_star 0 = 0 := le_antisymm
      (csSup_le (Set.range_nonempty _) (by rintro _ ⟨s, rfl⟩; exact (hconst s).le))
      (le_csSup (orbitalGauge_bddAbove Q hβ_pos.le w_star 0) ⟨0, hconst 0⟩)
    simpa [V₀, hM0] using hρ_pos
  have hw_ball : ∀ ξ ∈ V₀, w_star ξ ∈ ball (0 : ℝ≥0 →ᵇ E) r := fun ξ hξ ↦ by
    rw [mem_ball, dist_zero_right]
    exact (norm_lyapunovPerronOpFixedPoint_le hs_B hu_B hα_B_pos hΘ_lip hsmall hΘ0 hPu ξ).trans_lt
      ((mul_le_mul_of_nonneg_left ((hM_le_Q ξ).trans_lt hξ).le hC_LP_nn).trans_lt hC_LP_ρ)
  have hw_cd : ∀ ξ ∈ V₀, ContDiffAt ℝ k w_star ξ := fun ξ hξ ↦
    contDiffAt_lyapunovPerronOpFixedPoint hs_B hu_B hα_B_pos hΘ_lip hsmall hk
      (contDiffAt_weightedNonlinearityOp hβ_pos.le hNr_lip hNr0
        (hNr_eq.mono ball_subset_closedBall) hk hN_ucd (hw_ball ξ hξ))
  have hΦ_cd : ContDiffOn ℝ k Φ V₀ := fun ξ hξ ↦ by
    have h1 := ((BoundedContinuousFunction.evalCLM ℝ (0 : ℝ≥0)).contDiff.contDiffAt.comp ξ
      (hw_cd ξ hξ)).sub Q.contDiff.contDiffAt
    exact (show (fun x ↦ BoundedContinuousFunction.evalCLM ℝ (0 : ℝ≥0) (w_star x) - Q x) = Φ from
      rfl) ▸ h1.contDiffWithinAt
  have hΦ0 : Φ 0 = 0 := by
    simp [Φ, w_star, lyapunovPerronOpFixedPoint_zero hs_B hu_B hα_B_pos hΘ_lip hsmall hΘ0]
  have hΦ_der0 : HasFDerivAt Φ (0 : E →L[ℝ] E) 0 := by
    have hΘ_der0 : HasFDerivAt Θ (0 : (ℝ≥0 →ᵇ E) →L[ℝ] (ℝ≥0 →ᵇ E)) 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hN'u := ((TauCeti.uniformContDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).1
        hN_ucd).2.2.2.uniformContinuousOn
      simpa using hasFDerivAt_weightedNonlinearityOp hβ_pos.le hNr_lip hNr0
        (hNr_eq.mono ball_subset_closedBall)
        (fun x hx ↦ (hN_ucd.differentiableAt hk hx).hasFDerivAt)
        hN'u (mem_ball_self hr) (Φ := 0) fun s ↦ by simp [hN_der0.fderiv]
    have hw_comp0 : HasFDerivAt (fun ξ ↦ Θ (w_star ξ)) (0 : E →L[ℝ] (ℝ≥0 →ᵇ E)) 0 := by
      have hw0 : w_star 0 = 0 :=
        lyapunovPerronOpFixedPoint_zero hs_B hu_B hα_B_pos hΘ_lip hsmall hΘ0
      simpa only [ContinuousLinearMap.zero_comp] using
        (hw0 ▸ hΘ_der0).comp 0 ((hw_cd 0 h0V₀).differentiableAt hk_ne).hasFDerivAt
    let E_hom := lyapunovPerronOpHomogeneousCLM B Q hs_B
    let I_op := ContinuousLinearMap.lyapunovPerronIntegralCLM B Q hs_B hu_B hα_B_pos
    have hw_der0 : HasFDerivAt w_star E_hom 0 := by
      have hrhs : HasFDerivAt (⇑E_hom + ⇑I_op ∘ fun ξ ↦ Θ (w_star ξ)) E_hom 0 := by
        simpa only [add_zero, ContinuousLinearMap.comp_zero] using
          E_hom.hasFDerivAt.add (I_op.hasFDerivAt.comp 0 hw_comp0)
      exact hrhs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ξ ↦
        lyapunovPerronOpFixedPoint_eq hs_B hu_B hα_B_pos hΘ_lip hsmall ξ)
    have heval_E : (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ≥0) : (ℝ≥0 →ᵇ E) →L[ℝ] E) ∘L
        E_hom = Q := by ext ξ; simp [E_hom]
    have hΦ_der_raw :=
      ((BoundedContinuousFunction.evalCLM ℝ (0 : ℝ≥0)).hasFDerivAt.comp 0 hw_der0).sub
        Q.hasFDerivAt
    rw [heval_E, sub_self] at hΦ_der_raw
    exact (show (⇑(BoundedContinuousFunction.evalCLM ℝ (0 : ℝ≥0)) ∘ w_star - ⇑Q) = Φ from
      rfl) ▸ hΦ_der_raw
  have hQΦ : ∀ ξ : E, Q (Φ ξ) = 0 := fun ξ ↦ by
    dsimp [Φ]; rw [map_sub, apply_lyapunovPerronOpFixedPoint_zero hs_B hu_B hα_B_pos hΘ_lip hsmall
      hPu hBQ, ← mul_apply_eq_comp, hPu.eq, sub_self]
  have hΦQ : ∀ ξ : E, Φ (Q ξ) = Φ ξ := fun ξ ↦ by
    dsimp [Φ, w_star]; rw [lyapunovPerronOpFixedPoint_proj hs_B hu_B hα_B_pos hΘ_lip hsmall hPu,
      ← mul_apply_eq_comp, hPu.eq]
  have hf_cd_ball : ContDiffOn ℝ 1 f (ball (0 : E) r) :=
    ((hN_ucd.contDiffOn.of_le (by exact_mod_cast hk)).add M.contDiff.contDiffOn).congr
      fun x _ ↦ by simp [N]
  refine ⟨V₀, r, Φ, isOpen_Iio.preimage hM_cont, h0V₀, hr, hΦ_cd, hΦ0, hΦ_der0, hQΦ, hΦQ, ?_⟩
  rintro v ⟨hvV₀, ⟨v_pre, hv_eq⟩⟩
  have hQv : Q v = v := by
    have hv' : Pu v_pre = v := hv_eq; rw [← hv', ← mul_apply_eq_comp, hPu.eq]
  let y : ℝ → E := fun t ↦ Real.exp (β * t) • w_star v (-t).toNNReal
  obtain ⟨hy_ball, hy_deriv_within, hy_deriv_at⟩ := backwardCurve_solves hβ_pos.le hs_B hu_B
    hα_B_pos hΘ_lip hsmall (fun x ↦ rfl) hNr_eq (fun _ _ ↦ rfl)
    (by simpa [mem_ball, dist_zero_right] using hw_ball v hvV₀)
  have hy0 : y 0 = v + Φ v := by
    simp only [y, mul_zero, Real.exp_zero, one_smul, neg_zero, Real.toNNReal_zero, Φ, hQv]; abel
  have hy_lim : Tendsto y atBot (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ ↦ ‖w_star v‖ * Real.exp (β * t)) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hβ_pos)).const_mul
        ‖w_star v‖
    refine squeeze_zero_norm' ((eventually_le_atBot 0).mono fun t ht ↦ ?_) hlim
    dsimp [y]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right ((w_star v).norm_coe_le_norm _) (Real.exp_nonneg _)
  have hy_inv := backwardCurve_invariant hβ_pos hs_B hu_B hα_B_pos hΘ_lip hsmall hPu hBQ
    (fun _ ↦ rfl) (fun c x ↦ M.map_smul c x) hNr_eq (fun _ _ ↦ rfl) hvV₀
    (fun _ ↦ rfl) hy_ball hy_deriv_within
  exact ⟨y, hy0, hy_deriv_within, hy_deriv_at, hy_inv, hy_ball, hy_lim, fun z hz0 hz_sol ↦
    backwardCurve_unique_in_ball hf_cd_ball (hy0.trans hz0.symm) hy_ball hy_deriv_within hz_sol⟩

/-- **Unconditional Nonhyperbolic Local `C^k` Unstable Manifold Theorem**: for any `C^k` (`k ≥ 1`)
vector field `f : E → E` on a finite-dimensional real normed space `E` with `f 0 = 0`,
`fderiv ℝ f 0` admits a spectral trichotomy `(Pc, Ps, Pu, Kh, α)` whose unstable projection `Pu`
captures every positive-eigenvalue eigenvector (`fderiv ℝ f 0 v = μ • v`, `0 < μ`), together with
an open neighborhood `V₀` of `0`, a confinement ball `ball 0 r`, and a `C^k` graph map `Φ : E → E`
on `V₀` satisfying tangency (`Φ 0 = 0`, `HasFDerivAt Φ 0 0`), spectral graph structure
(`Pu (Φ ξ) = 0`, `Φ (Pu ξ) = Φ ξ`), strict negative invariance on
`U := V₀ ∩ Set.range (Pu : E →ₗ[ℝ] E)`, backward exponential convergence `y t → 0` as `t → -∞`,
and backward integral-curve uniqueness in `ball 0 r`. -/
theorem exists_localUnstableManifold_of_contDiffAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {k : ℕ} (hk : 1 ≤ k) (hf : ContDiffAt ℝ k f 0) (hf0 : f 0 = 0) :
    ∃ (Pc Ps Pu : E →L[ℝ] E) (Kh α : ℝ), 0 < Kh ∧ 0 < α ∧
      (∀ γ : ℝ, 0 < γ → γ < α →
        ∃ Kc : ℝ, 0 < Kc ∧
          Dynamics.HasExponentialTrichotomy (fderiv ℝ f 0) Pc Ps Pu Kc Kh γ α) ∧
      (∀ (μ : ℝ) (v : E), 0 < μ → fderiv ℝ f 0 v = μ • v →
        Pu v = v ∧ v ∈ Set.range (Pu : E →ₗ[ℝ] E)) ∧
      ∃ (V₀ : Set E) (r : ℝ) (Φ : E → E),
        IsOpen V₀ ∧ (0 : E) ∈ V₀ ∧ 0 < r ∧
        ContDiffOn ℝ k Φ V₀ ∧
        Φ 0 = 0 ∧ HasFDerivAt Φ (0 : E →L[ℝ] E) 0 ∧
        (∀ ξ : E, Pu (Φ ξ) = 0) ∧ (∀ ξ : E, Φ (Pu ξ) = Φ ξ) ∧
        ∀ v ∈ V₀ ∩ Set.range (Pu : E →ₗ[ℝ] E), ∃ y : ℝ → E,
          y 0 = v + Φ v ∧
          (∀ t ≤ (0 : ℝ), HasDerivWithinAt y (f (y t)) (Iic 0) t) ∧
          (∀ t < (0 : ℝ), HasDerivAt y (f (y t)) t) ∧
          (∀ t ≤ (0 : ℝ),
            y t ∈ (fun x ↦ x + Φ x) '' (V₀ ∩ Set.range (Pu : E →ₗ[ℝ] E))) ∧
          (∀ t ≤ (0 : ℝ), y t ∈ Metric.ball (0 : E) r) ∧
          Tendsto y atBot (𝓝 0) ∧
          (∀ z : ℝ → E, z 0 = v + Φ v →
            (∀ t ∈ Iic (0 : ℝ),
              z t ∈ Metric.ball (0 : E) r ∧ HasDerivWithinAt z (f (z t)) (Iic 0) t) →
            EqOn z y (Iic 0)) := by
  obtain ⟨Pc, Ps, Pu, Kh, α, hKh, hα, htrich⟩ :=
    Dynamics.exists_hasExponentialTrichotomy (fderiv ℝ f 0)
  obtain ⟨heig, hman⟩ :=
    exists_localUnstableManifold_of_trichotomy hk hf hf0 Pc Ps Pu hα htrich
  exact ⟨Pc, Ps, Pu, Kh, α, hKh, hα, htrich, heig, hman⟩

end UnstableManifoldTheorem

/-! ### Part 5: Nonhyperbolic Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma hasFDerivAt_proj_sq_zero (i : Fin 2) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.proj i x ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 2)))
  simpa only [pow_two, map_zero, zero_smul, add_zero] using hp.fun_mul hp

private lemma hasFDerivAt_proj_cube_zero (i : Fin 2) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.proj i x ^ 3)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 2)))
  simpa only [show ∀ t : ℝ, t ^ 2 * t = t ^ 3 from fun t ↦ by ring, map_zero,
    zero_pow two_ne_zero, zero_smul, add_zero] using (hasFDerivAt_proj_sq_zero i).fun_mul hp

private lemma hasFDerivAt_proj_mul_zero :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
        EuclideanSpace.proj 0 x * EuclideanSpace.proj 1 x)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := 0)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := 0)
  simpa only [map_zero, zero_smul, add_zero] using h0.fun_mul h1

/-- **Positive nonhyperbolic diagonal witness on `EuclideanSpace ℝ (Fin 2)`**: for the decoupled
planar system `f(x, y) = (x ^ 2, y + x ^ 2)` (eigenvalues `0` and `1`),
`exists_localUnstableManifold_of_contDiffAt` yields a spectral trichotomy and a `C^k` unstable
manifold over `Set.range Pu = Submodule.span ℝ {e₁}` with `Pu e₀ = 0`, `Pu e₁ = e₁`, and
exponentially decaying backward integral curves. -/
theorem exists_localUnstableManifold_diagNonhyperbolic_witness {k : ℕ} (hk : 1 ≤ k) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      (EuclideanSpace.proj 0 x ^ 2) • e₀ +
        (EuclideanSpace.proj 1 x + EuclideanSpace.proj 0 x ^ 2) • e₁
    ∃ (Pc Ps Pu : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (Kh α : ℝ),
      0 < Kh ∧ 0 < α ∧
      (∀ γ : ℝ, 0 < γ → γ < α → ∃ Kc : ℝ, 0 < Kc ∧
        Dynamics.HasExponentialTrichotomy (fderiv ℝ f 0) Pc Ps Pu Kc Kh γ α) ∧
      Pu e₀ = 0 ∧ Pu e₁ = e₁ ∧
      Set.range (Pu : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        (Submodule.span ℝ {e₁} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∃ (V₀ : Set (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
        (Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        IsOpen V₀ ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ V₀ ∧ 0 < r ∧ ContDiffOn ℝ k Φ V₀ ∧
        Φ 0 = 0 ∧ HasFDerivAt Φ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 ∧
        ∀ v ∈ V₀ ∩ Set.range (Pu : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
          ∃ y : ℝ → EuclideanSpace ℝ (Fin 2), y 0 = v + Φ v ∧
            (∀ t ≤ (0 : ℝ), HasDerivWithinAt y (f (y t)) (Iic 0) t) ∧
            Tendsto y atBot (𝓝 0) := by
  intro e₀ e₁ f; let π₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let π₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hf_cd : ContDiffAt ℝ k f 0 := (((π₀.contDiff.pow 2).smul_const e₀).add
    ((π₁.contDiff.add (π₀.contDiff.pow 2)).smul_const e₁)).contDiffAt
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := π₁.smulRight e₁
  have hf_der : HasFDerivAt f M 0 := by
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (π₀ x ^ 2) • e₀) 0 0 :=
      ((hasFDerivAt_proj_sq_zero 0).smul_const e₀).congr_fderiv (by ext x; simp)
    have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (π₁ x + π₀ x ^ 2) • e₁) M 0 := by
      simpa only [add_zero] using
        (π₁.hasFDerivAt.fun_add (hasFDerivAt_proj_sq_zero 0)).smul_const e₁
    simpa only [f, zero_add] using h1.fun_add h2
  obtain ⟨Pc, Ps, Pu, Kh, α, hKh, hα, htrich, heig, V₀, r, Φ, hV₀, h0V₀, hr, hΦ_cd, hΦ0,
    hΦ_der, _, _, hcurve⟩ := exists_localUnstableManifold_of_contDiffAt hk hf_cd (by simp [f])
  obtain ⟨Kc, _, h_trich⟩ := htrich (α / 2) (half_pos hα) (half_lt_self hα)
  have hPu0 : Pu e₀ = 0 := h_trich.projUnstable_apply_eq_zero_of_pow_sub_apply_eq_zero_nonpos
    (μ := 0) (m := 1) le_rfl (by simp [hf_der.fderiv, M, π₁, e₀, e₁])
  have hPu1 : Pu e₁ = e₁ := (heig 1 e₁ zero_lt_one (by rw [hf_der.fderiv]; simp [M, π₁, e₁])).1
  have hrange : Set.range (Pu : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (Submodule.span ℝ {e₁} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext z; simp only [Set.mem_range, ContinuousLinearMap.coe_coe, SetLike.mem_coe,
      Submodule.mem_span_singleton]
    have hz_basis (w : EuclideanSpace ℝ (Fin 2)) : w = π₀ w • e₀ + π₁ w • e₁ := by
      ext i; fin_cases i <;> simp [π₀, π₁, e₀, e₁]
    constructor
    · rintro ⟨w, rfl⟩; refine ⟨π₁ w, ?_⟩
      conv_rhs => rw [hz_basis w]
      rw [map_add, map_smul, map_smul, hPu0, hPu1, smul_zero, zero_add]
    · rintro ⟨c, rfl⟩; exact ⟨c • e₁, by rw [map_smul, hPu1]⟩
  refine ⟨Pc, Ps, Pu, Kh, α, hKh, hα, htrich, hPu0, hPu1, hrange, V₀, r, Φ, hV₀, h0V₀, hr,
    hΦ_cd, hΦ0, hΦ_der, fun v hv ↦ ?_⟩
  obtain ⟨y, hy0, hyd, _, _, _, hylim, _⟩ := hcurve v hv; exact ⟨y, hy0, hyd, hylim⟩

/-- **Positive nonhyperbolic oblique witness on `EuclideanSpace ℝ (Fin 2)`**: for
`f(x, y) = (y + x ^ 2, y + x * y)` (eigenvalues `0` along `e₀ = (1, 0)` and `1` along
`v₁ = (1, 1)`), the unstable projection satisfies `Pu e₀ = 0` and `Pu v₁ = v₁`, so the local
`C^k` unstable manifold is tangent to the oblique eigenspace `ℝ · (1, 1)`. -/
theorem exists_localUnstableManifold_obliqueNonhyperbolic_witness {k : ℕ} (hk : 1 ≤ k) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let v₁ : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      (EuclideanSpace.proj 1 x + EuclideanSpace.proj 0 x ^ 2) • e₀ +
        (EuclideanSpace.proj 1 x + EuclideanSpace.proj 0 x * EuclideanSpace.proj 1 x) • e₁
    ∃ (Pc Ps Pu : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (Kh α : ℝ),
      0 < Kh ∧ 0 < α ∧
      (∀ γ : ℝ, 0 < γ → γ < α → ∃ Kc : ℝ, 0 < Kc ∧
        Dynamics.HasExponentialTrichotomy (fderiv ℝ f 0) Pc Ps Pu Kc Kh γ α) ∧
      Pu e₀ = 0 ∧ Pu v₁ = v₁ ∧
      v₁ ∈ Set.range (Pu : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (V₀ : Set (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
        (Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        IsOpen V₀ ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ V₀ ∧ 0 < r ∧ ContDiffOn ℝ k Φ V₀ ∧
        Φ 0 = 0 ∧ HasFDerivAt Φ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 ∧
        ∀ v ∈ V₀ ∩ Set.range (Pu : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
          ∃ y : ℝ → EuclideanSpace ℝ (Fin 2), y 0 = v + Φ v ∧
            (∀ t ≤ (0 : ℝ), HasDerivWithinAt y (f (y t)) (Iic 0) t) ∧
            Tendsto y atBot (𝓝 0) := by
  intro e₀ e₁ v₁ f; let π₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let π₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hf_cd : ContDiffAt ℝ k f 0 := (((π₁.contDiff.add (π₀.contDiff.pow 2)).smul_const e₀).add
    ((π₁.contDiff.add (π₀.contDiff.mul π₁.contDiff)).smul_const e₁)).contDiffAt
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := π₁.smulRight (e₀ + e₁)
  have hf_der : HasFDerivAt f M 0 := by
    have h1 := (π₁.hasFDerivAt.fun_add (hasFDerivAt_proj_sq_zero 0)).smul_const e₀
    have h2 := (π₁.hasFDerivAt.fun_add hasFDerivAt_proj_mul_zero).smul_const e₁
    simp only [add_zero] at h1 h2
    exact (h1.fun_add h2).congr_fderiv (by ext x i; simp [M, smul_add])
  obtain ⟨Pc, Ps, Pu, Kh, α, hKh, hα, htrich, heig, V₀, r, Φ, hV₀, h0V₀, hr, hΦ_cd, hΦ0,
    hΦ_der, _, _, hcurve⟩ := exists_localUnstableManifold_of_contDiffAt hk hf_cd (by simp [f])
  obtain ⟨Kc, _, h_trich⟩ := htrich (α / 2) (half_pos hα) (half_lt_self hα)
  have hPu0 : Pu e₀ = 0 := h_trich.projUnstable_apply_eq_zero_of_pow_sub_apply_eq_zero_nonpos
    (μ := 0) (m := 1) le_rfl (by simp [hf_der.fderiv, M, π₁, e₀, e₁])
  have hPuv1 := heig 1 v₁ zero_lt_one (by rw [hf_der.fderiv]; simp [M, π₁, v₁, e₀, e₁])
  refine ⟨Pc, Ps, Pu, Kh, α, hKh, hα, htrich, hPu0, hPuv1.1, hPuv1.2, V₀, r, Φ, hV₀, h0V₀, hr,
    hΦ_cd, hΦ0, hΦ_der, fun v hv ↦ ?_⟩
  obtain ⟨y, hy0, hyd, _, _, _, hylim, _⟩ := hcurve v hv; exact ⟨y, hy0, hyd, hylim⟩

/-- **Sharpness witness on `EuclideanSpace ℝ (Fin 2)`**: for the center-stable system
`f(x, y) = (-x + y ^ 2, y ^ 3)` (eigenvalues `-1` along `e₀` and `0` along `e₁`), both `e₀` and `e₁`
lie outside `Set.range (Pu : E →ₗ[ℝ] E)` (`Pu e₀ = 0 ≠ e₀` and `Pu e₁ = 0 ≠ e₁`). -/
theorem not_mem_range_projUnstable_center_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      (-EuclideanSpace.proj 0 x + EuclideanSpace.proj 1 x ^ 2) • e₀ +
        (EuclideanSpace.proj 1 x ^ 3) • e₁
    ∀ (Pc Ps Pu : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) {Kc Kh γ α : ℝ},
      Dynamics.HasExponentialTrichotomy (fderiv ℝ f 0) Pc Ps Pu Kc Kh γ α →
      Pu e₀ = 0 ∧ Pu e₁ = 0 ∧
      e₀ ∉ Set.range ⇑(Pu : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∧
      e₁ ∉ Set.range ⇑(Pu : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  intro e₀ e₁ f Pc Ps Pu Kc Kh γ α h_trich
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    -(EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight e₀
  have hf_der : HasFDerivAt f M 0 := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.fun_neg.fun_add
      (hasFDerivAt_proj_sq_zero 1)).smul_const e₀
    have h2 := (hasFDerivAt_proj_cube_zero 1).smul_const e₁
    simp only [add_zero] at h1 h2; exact (h1.fun_add h2).congr_fderiv (by ext x i; simp [M])
  have hPu0 : Pu e₀ = 0 := h_trich.projUnstable_apply_eq_zero_of_pow_sub_apply_eq_zero_nonpos
    (μ := -1) (m := 1) (by norm_num) (by simp [hf_der.fderiv, M, e₀])
  have hPu1 : Pu e₁ = 0 := h_trich.projUnstable_apply_eq_zero_of_pow_sub_apply_eq_zero_nonpos
    (μ := 0) (m := 1) le_rfl (by simp [hf_der.fderiv, M, e₁, e₀])
  refine ⟨hPu0, hPu1, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · rw [h_trich.mem_range_projUnstable_iff, hPu0] at h0
    have hp := congrArg (EuclideanSpace.proj 0) h0; simp [e₀] at hp
  · rw [h_trich.mem_range_projUnstable_iff, hPu1] at h0
    have hp := congrArg (EuclideanSpace.proj 1) h0; simp [e₁] at hp

end Witnesses
end ODE
