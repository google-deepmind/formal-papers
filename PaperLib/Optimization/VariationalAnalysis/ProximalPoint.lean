/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.InfimalConvolution
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Geometry.Convex.Cone.Pointed
public import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
public import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
public import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
public import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

/-!
# Proximal Point Iterations, Subspace Invariance, and Cone Recession Monotonicity

This module develops discrete-time Hilbert proximal point iterations
`z (k + 1) ∈ TauCeti.moreauYosidaResolvent φ τ (z k)` (`VariationalAnalysis.IsProximalStepSeq`) on
top of `TauCeti.proximalMap`, under standard Lean axioms:

* Weak-to-strong lower semicontinuity (`VariationalAnalysis.lowerSemicontinuous_of_weakSpace`),
  exact iterate equivalence `z k = (TauCeti.proximalMap φ τ)^[k] (z 0)`, energy antitonicity, and
  Martinet–Rockafellar weak convergence
  (`VariationalAnalysis.existsUnique_tendsto_toWeakSpace_proximalStepSeq`).
* **Subspace invariance**: when `φ (x + η) = φ x` on `K : Submodule ℝ H`
  (`[K.HasOrthogonalProjection]`) with `{z | IsMinOn φ univ z} = K`, `⟪η, z k⟫` is conserved and
  `z k` converges weakly to `K.starProjection (z 0)` at distance `sInf ((fun y ↦ ‖z 0 - y‖) '' K)`.
* **Recession and cone constraints**: when `φ (x + w) ≤ φ x`, `k ↦ ⟪w, z k⟫` is `Monotone`; if
  `0 < ⟪w, z 0⟫` and `IsMinOn φ univ w`, the weak limit is non-zero, specializing to
  `ψ + TauCeti.erealIndicator C` on a closed `PointedCone ℝ H`.

## Main declarations

* `VariationalAnalysis.IsProximalStepSeq`, `VariationalAnalysis.lowerSemicontinuous_of_weakSpace`,
  `VariationalAnalysis.isProximalStepSeq_iff_eq_iterate_proximalMap`,
  `VariationalAnalysis.existsUnique_tendsto_toWeakSpace_proximalStepSeq`.
* `VariationalAnalysis.inner_proximalStepSeq_eq_of_add_eq`,
  `VariationalAnalysis.tendsto_toWeakSpace_proximalStepSeq_starProjection`,
  `VariationalAnalysis.norm_sub_starProjection_eq_sInf`.
* `VariationalAnalysis.monotone_inner_proximalStepSeq_of_add_smul_le`,
  `VariationalAnalysis.existsUnique_tendsto_toWeakSpace_proximalStepSeq_ne_zero`,
  `VariationalAnalysis.monotone_inner_constrained_proximalStepSeq`,
  `VariationalAnalysis.existsUnique_tendsto_toWeakSpace_constrained_proximalStepSeq_ne_zero`.

## References

* Ryohei Chihara, *Proximal algorithm and calibrated cycles*, arXiv:2312.11304 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace VariationalAnalysis

/-! ### Proximal step sequences, weak lower semicontinuity, and Martinet–Rockafellar convergence -/

section ProximalStepDefs

variable {X : Type*} [PseudoEMetricSpace X]

/-- A sequence `z : ℕ → X` is a *proximal step sequence* for `φ : X → EReal` with step `τ : ℝ≥0`
if `z (k + 1) ∈ moreauYosidaResolvent φ τ (z k)` for every `k : ℕ`. -/
def IsProximalStepSeq (φ : X → EReal) (τ : ℝ≥0) (z : ℕ → X) : Prop :=
  ∀ k : ℕ, z (k + 1) ∈ moreauYosidaResolvent φ τ (z k)

/-- Definitional formula for `IsProximalStepSeq`. -/
theorem isProximalStepSeq_def (φ : X → EReal) (τ : ℝ≥0) (z : ℕ → X) :
    IsProximalStepSeq φ τ z = (∀ k : ℕ, z (k + 1) ∈ moreauYosidaResolvent φ τ (z k)) := (rfl)

/-- Characterization of `IsProximalStepSeq`. -/
theorem isProximalStepSeq_iff {φ : X → EReal} {τ : ℝ≥0} {z : ℕ → X} :
    IsProximalStepSeq φ τ z ↔ ∀ k : ℕ, z (k + 1) ∈ moreauYosidaResolvent φ τ (z k) := Iff.rfl

/-- Shifting a proximal step sequence by any index `m : ℕ` yields a proximal step sequence. -/
theorem IsProximalStepSeq.shift {φ : X → EReal} {τ : ℝ≥0} {z : ℕ → X}
    (hz : IsProximalStepSeq φ τ z) (m : ℕ) : IsProximalStepSeq φ τ (fun k ↦ z (k + m)) :=
  fun k ↦ by simpa only [Nat.add_right_comm k 1 m] using hz (k + m)

end ProximalStepDefs

/-- Any functional on `E` that is lower semicontinuous on `WeakSpace 𝕜 E` via
`(toWeakSpace 𝕜 E).symm` is lower semicontinuous in the ambient topology of `E`. -/
theorem lowerSemicontinuous_of_weakSpace {𝕜 E β : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] [Preorder β] {φ : E → β}
    (hw : LowerSemicontinuous (fun w : WeakSpace 𝕜 E ↦ φ ((toWeakSpace 𝕜 E).symm w))) :
    LowerSemicontinuous φ := by
  convert hw.comp (toWeakSpaceCLM 𝕜 E).continuous using 1
  ext x
  simp [toWeakSpaceCLM_apply]

private lemma isProperPotential_of_isProper {E : Type*} {φ : E → EReal} (hφ : IsProper φ) :
    IsProperPotential φ := by
  rwa [isProperPotential_iff, ← isProper_iff]

private lemma proximalOp_eq_proximalMap {H : Type*} [NormedAddCommGroup H] (φ : H → EReal)
    (τ : ℝ≥0) (x : H) : proximalOp φ τ x = proximalMap φ τ x := by
  rw [proximalOp_def, proximalMap_def]

private lemma iterate_proximalOp_eq_iterate_proximalMap {H : Type*} [NormedAddCommGroup H]
    (φ : H → EReal) (τ : ℝ≥0) (k : ℕ) (x : H) :
    (proximalOp φ τ)^[k] x = (proximalMap φ τ)^[k] x := by
  rw [show proximalOp φ τ = proximalMap φ τ from funext (proximalOp_eq_proximalMap φ τ)]

section HilbertProximalSeq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal} {τ : ℝ≥0}

/-- For proper lower semicontinuous `φ : H → EReal` with convex real epigraph and `0 < τ`,
iterating `proximalMap φ τ` from any `z₀ : H` produces a proximal step sequence. -/
theorem isProximalStepSeq_iterate_proximalMap (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (z₀ : H) : IsProximalStepSeq φ τ (fun k ↦ (proximalMap φ τ)^[k] z₀) := fun k ↦ by
  dsimp only
  rw [Function.iterate_succ_apply']
  exact proximalMap_mem_moreauYosidaResolvent hφ hconv hlsc hτ _

/-- For proper lower semicontinuous `φ : H → EReal` with convex real epigraph and `0 < τ`,
`IsProximalStepSeq φ τ z` holds if and only if `∀ k, z k = (proximalMap φ τ)^[k] (z 0)`. -/
theorem isProximalStepSeq_iff_eq_iterate_proximalMap (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    {z : ℕ → H} : IsProximalStepSeq φ τ z ↔ ∀ k : ℕ, z k = (proximalMap φ τ)^[k] (z 0) := by
  refine ⟨fun hz k ↦ ?_, fun h k ↦ ?_⟩
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih]
      exact (eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτ).2 (hz k)
  · rw [h (k + 1), h k, Function.iterate_succ_apply']
    exact proximalMap_mem_moreauYosidaResolvent hφ hconv hlsc hτ _

/-- For proper lower semicontinuous `φ : H → EReal` with convex real epigraph and `0 < τ`,
evaluating `φ` at `proximalMap φ τ x` satisfies `φ (proximalMap φ τ x) ≤ φ x`. -/
theorem apply_proximalMap_le (hφ : IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) (x : H) : φ (proximalMap φ τ x) ≤ φ x :=
  apply_le_of_mem_moreauYosidaResolvent (proximalMap_mem_moreauYosidaResolvent hφ hconv hlsc hτ x)

/-- For proper lower semicontinuous `φ : H → EReal` with convex real epigraph and `0 < τ`,
the objective values `k ↦ φ (z k)` are `Antitone` along any proximal step sequence `z`. -/
theorem antitone_apply_proximalStepSeq (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    {z : ℕ → H} (hz : IsProximalStepSeq φ τ z) : Antitone (fun k ↦ φ (z k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [(eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτ).2 (hz k)]
    exact apply_proximalMap_le hφ hconv hlsc hτ (z k)

/-- For proper lower semicontinuous `φ : H → EReal` with convex real epigraph and `0 < τ`,
`φ (z (k + 1)) ≠ ⊤` for every `k : ℕ` along a proximal step sequence `z`. -/
theorem apply_proximalStepSeq_succ_ne_top (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    {z : ℕ → H} (hz : IsProximalStepSeq φ τ z) (k : ℕ) : φ (z (k + 1)) ≠ ⊤ := by
  rw [(eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτ).2 (hz k)]
  exact apply_proximalMap_ne_top hφ hconv hlsc hτ (z k)

/-- **Asymptotic regularity of proximal step sequences**: for proper lower semicontinuous `φ` with
convex real epigraph, `0 < τ`, and a global minimizer, `‖z k - z (k + 1)‖ → 0` as `k → ∞`. -/
theorem tendsto_norm_sub_proximalStepSeq (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (hmin : ∃ u, IsMinOn φ univ u) {z : ℕ → H} (hz : IsProximalStepSeq φ τ z) :
    Tendsto (fun k ↦ ‖z k - z (k + 1)‖) atTop (𝓝 0) := by
  have heq := (isProximalStepSeq_iff_eq_iterate_proximalMap hφ hconv hlsc hτ).1 hz
  refine (tendsto_norm_sub_iterate_proximalOp (isProperPotential_of_isProper hφ) hconv hlsc hτ
    hmin (z 0)).congr fun k ↦ ?_
  rw [(eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτ).2 (hz k), heq k,
    iterate_proximalOp_eq_iterate_proximalMap, proximalOp_eq_proximalMap]

/-- **Martinet–Rockafellar weak convergence for proximal step sequences**: for proper lower
semicontinuous `φ` with convex real epigraph, `0 < τ`, and a global minimizer, every proximal step
sequence `z` converges weakly to a unique global minimizer `z_∞` of `φ`. -/
theorem existsUnique_tendsto_toWeakSpace_proximalStepSeq (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (hmin : ∃ u, IsMinOn φ univ u) {z : ℕ → H} (hz : IsProximalStepSeq φ τ z) :
    ∃! z_inf : H, IsMinOn φ univ z_inf ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H z_inf)) := by
  have heq := (isProximalStepSeq_iff_eq_iterate_proximalMap hφ hconv hlsc hτ).1 hz
  have hlim := existsUnique_tendsto_toWeakSpace_iterate_proximalOp
    (isProperPotential_of_isProper hφ) hconv hlsc hτ hmin (z 0)
  have hseq : (fun n ↦ toWeakSpace ℝ H ((proximalOp φ τ)^[n] (z 0))) =
      fun k ↦ toWeakSpace ℝ H (z k) :=
    funext fun k ↦ by rw [iterate_proximalOp_eq_iterate_proximalMap, ← heq k]
  rwa [hseq] at hlim

/-- For proper lower semicontinuous `φ` with convex real epigraph and `0 < τ`, if `0` is the unique
global minimizer of `φ`, every proximal step sequence converges weakly to `0`. -/
theorem tendsto_toWeakSpace_proximalStepSeq_zero_of_unique_isMinOn (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (hzero : IsMinOn φ univ (0 : H)) (huniq : ∀ u, IsMinOn φ univ u → u = 0)
    {z : ℕ → H} (hz : IsProximalStepSeq φ τ z) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H (0 : H))) := by
  obtain ⟨z_inf, ⟨hmin, hweak⟩, _⟩ :=
    existsUnique_tendsto_toWeakSpace_proximalStepSeq hφ hconv hlsc hτ ⟨0, hzero⟩ hz
  rwa [huniq z_inf hmin] at hweak

/-! ### Subspace-invariant functionals and convergence to orthogonal projection -/

/-- For proper lower semicontinuous `φ` with convex real epigraph and `0 < τ`, if
`φ (p + η) = φ p` and `φ (p - η) = φ p` at `p = proximalMap φ τ x`, then
`⟪η, proximalMap φ τ x⟫ = ⟪η, x⟫`. -/
theorem inner_proximalMap_eq_of_add_eq (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x η : H) (hinv_pos : φ (proximalMap φ τ x + η) = φ (proximalMap φ τ x))
    (hinv_neg : φ (proximalMap φ τ x - η) = φ (proximalMap φ τ x)) :
    ⟪η, proximalMap φ τ x⟫ = ⟪η, x⟫ := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  set p := proximalMap φ τ x
  have hsub := smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτ x
  have hp_top : φ p ≠ ⊤ := apply_proximalMap_ne_top hφ hconv hlsc hτ x
  have h1 := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub
    (show φ (p + η) ≠ ⊤ by rw [hinv_pos]; exact hp_top)
  have h2 := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub
    (show φ (p - η) ≠ ⊤ by rw [hinv_neg]; exact hp_top)
  rw [hinv_pos, innerₗ_apply_apply, add_sub_cancel_left, real_inner_smul_right] at h1
  rw [hinv_neg, innerₗ_apply_apply, sub_sub_cancel_left, inner_neg_left,
    real_inner_smul_right] at h2
  have hle1 : ⟪η, x - p⟫ ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) (inv_pos.2 hτ')
  have hle2 : 0 ≤ ⟪η, x - p⟫ := nonneg_of_mul_nonneg_right (by linarith) (inv_pos.2 hτ')
  have hzero : ⟪η, x - p⟫ = 0 := le_antisymm hle1 hle2
  rw [inner_sub_right, sub_eq_zero] at hzero
  exact hzero.symm

/-- Along any proximal step sequence `z` of a proper lower semicontinuous functional `φ` with
convex real epigraph (`0 < τ`) invariant under translations by `K : Submodule ℝ H`, the inner
product `⟪η, z k⟫` equals `⟪η, z 0⟫` for every `η ∈ K` and `k : ℕ`. -/
theorem inner_proximalStepSeq_eq_of_add_eq (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    {K : Submodule ℝ H} (hinv : ∀ u : H, ∀ η ∈ K, φ (u + η) = φ u)
    {z : ℕ → H} (hz : IsProximalStepSeq φ τ z) {η : H} (hη : η ∈ K) (k : ℕ) :
    ⟪η, z k⟫ = ⟪η, z 0⟫ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [(eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτ).2 (hz k),
      inner_proximalMap_eq_of_add_eq hφ hconv hlsc hτ (z k) η (hinv _ η hη)
        (by rw [sub_eq_add_neg]; exact hinv _ (-η) (K.neg_mem hη)), ih]

private lemma tendsto_inner_of_tendsto_toWeakSpace {z : ℕ → H} {z_inf : H}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H z_inf))) (η : H) :
    Tendsto (fun k ↦ ⟪η, z k⟫) atTop (𝓝 ⟪η, z_inf⟫) := by
  simpa only [InnerProductSpace.toDual_apply_apply] using
    (tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hw) (InnerProductSpace.toDual ℝ H η)

/-- **Weak convergence to the orthogonal projection for subspace-invariant functionals**: for
proper lower semicontinuous `φ` with convex real epigraph and `0 < τ`, if `K : Submodule ℝ H` has
an orthogonal projection, `φ` is invariant under translations by `K`, and the global minimizers of
`φ` are precisely `K`, then every proximal step sequence `z` converges weakly to
`K.starProjection (z 0)`, which globally minimizes `φ`. -/
theorem tendsto_toWeakSpace_proximalStepSeq_starProjection (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (K : Submodule ℝ H) [K.HasOrthogonalProjection] (hinv : ∀ u : H, ∀ η ∈ K, φ (u + η) = φ u)
    (hmin_iff : ∀ u : H, IsMinOn φ univ u ↔ u ∈ K) {z : ℕ → H} (hz : IsProximalStepSeq φ τ z) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop
      (𝓝 (toWeakSpace ℝ H (K.starProjection (z 0)))) ∧
      IsMinOn φ univ (K.starProjection (z 0)) := by
  obtain ⟨z_inf, ⟨hz_min, hz_weak⟩, _⟩ := existsUnique_tendsto_toWeakSpace_proximalStepSeq
    hφ hconv hlsc hτ ⟨0, (hmin_iff 0).2 K.zero_mem⟩ hz
  have hz_mem : z_inf ∈ K := (hmin_iff z_inf).1 hz_min
  have horth : z 0 - z_inf ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro η hη
    have hconst : (fun k ↦ ⟪η, z k⟫) = fun _ ↦ ⟪η, z 0⟫ :=
      funext fun k ↦ inner_proximalStepSeq_eq_of_add_eq hφ hconv hlsc hτ hinv hz hη k
    have hlim := tendsto_inner_of_tendsto_toWeakSpace hz_weak η
    rw [hconst] at hlim
    rw [inner_sub_right, tendsto_nhds_unique tendsto_const_nhds hlim, sub_self]
  rw [← (Submodule.eq_starProjection_of_mem_orthogonal hz_mem horth).symm]
  exact ⟨hz_weak, hz_min⟩

/-! ### Recession-monotone and cone-constrained proximal iterations -/

/-- **One-step inner-product monotonicity along a recession direction**: for proper lower
semicontinuous `φ` with convex real epigraph and `0 < τ`, if
`φ (proximalMap φ τ x + w) ≤ φ (proximalMap φ τ x)`, then `⟪w, x⟫ ≤ ⟪w, proximalMap φ τ x⟫`. -/
theorem le_inner_proximalMap_of_add_le (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x w : H) (hrec : φ (proximalMap φ τ x + w) ≤ φ (proximalMap φ τ x)) :
    ⟪w, x⟫ ≤ ⟪w, proximalMap φ τ x⟫ := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  set p := proximalMap φ τ x
  have hp_top : φ p ≠ ⊤ := apply_proximalMap_ne_top hφ hconv hlsc hτ x
  have hpw_top : φ (p + w) ≠ ⊤ := ne_top_of_le_ne_top hp_top hrec
  have hineq := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτ x) hpw_top
  rw [innerₗ_apply_apply, add_sub_cancel_left, real_inner_smul_right] at hineq
  have hrec_real : (φ (p + w)).toReal ≤ (φ p).toReal :=
    EReal.toReal_le_toReal hrec (hφ.ne_bot (p + w)) hp_top
  have hnonpos : ⟪w, x - p⟫ ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) (inv_pos.2 hτ')
  rw [inner_sub_right] at hnonpos
  linarith

/-- For proper lower semicontinuous `φ` with convex real epigraph and `0 < τ`, if
`φ (u + t • w) ≤ φ u` for all `u : H` and `t ≥ 0`, then `⟪w, x⟫ ≤ ⟪w, proximalMap φ τ x⟫`. -/
theorem le_inner_proximalMap_of_add_smul_le (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x w : H) (hrec : ∀ u : H, ∀ t : ℝ, 0 ≤ t → φ (u + t • w) ≤ φ u) :
    ⟪w, x⟫ ≤ ⟪w, proximalMap φ τ x⟫ :=
  le_inner_proximalMap_of_add_le hφ hconv hlsc hτ x w (by simpa using hrec _ 1 zero_le_one)

/-- **Monotonicity of inner products along recession directions**: for proper lower semicontinuous
`φ` with convex real epigraph and `0 < τ`, if `φ (u + w) ≤ φ u` for all `u : H`, then
`k ↦ ⟪w, z k⟫` is monotonically increasing along every proximal step sequence `z`. -/
theorem monotone_inner_proximalStepSeq_of_add_smul_le (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    {w : H} (hrec : ∀ u : H, φ (u + w) ≤ φ u) {z : ℕ → H} (hz : IsProximalStepSeq φ τ z) :
    Monotone (fun k ↦ ⟪w, z k⟫) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [(eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτ).2 (hz k)]
    exact le_inner_proximalMap_of_add_le hφ hconv hlsc hτ (z k) w (hrec _)

/-- **Weak convergence to a non-zero minimizer under positive initial alignment**: for proper lower
semicontinuous `φ` with convex real epigraph and `0 < τ`, if `w` globally minimizes `φ` with
`∀ u, φ (u + w) ≤ φ u` and `0 < ⟪w, z 0⟫`, then any proximal step sequence `z` converges weakly to
a unique global minimizer `z_∞` of `φ` with `⟪w, z 0⟫ ≤ ⟪w, z_∞⟫` and `z_∞ ≠ 0`. -/
theorem existsUnique_tendsto_toWeakSpace_proximalStepSeq_ne_zero (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    {w : H} (hw_min : IsMinOn φ univ w) (hrec : ∀ u : H, φ (u + w) ≤ φ u)
    {z : ℕ → H} (hz : IsProximalStepSeq φ τ z) (hpos : 0 < ⟪w, z 0⟫) :
    ∃! z_inf : H, IsMinOn φ univ z_inf ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H z_inf)) ∧
      ⟪w, z 0⟫ ≤ ⟪w, z_inf⟫ ∧ z_inf ≠ 0 := by
  obtain ⟨z_inf, ⟨hz_min, hz_weak⟩, hz_uniq⟩ :=
    existsUnique_tendsto_toWeakSpace_proximalStepSeq hφ hconv hlsc hτ ⟨w, hw_min⟩ hz
  have hmono := monotone_inner_proximalStepSeq_of_add_smul_le hφ hconv hlsc hτ hrec hz
  have hle : ⟪w, z 0⟫ ≤ ⟪w, z_inf⟫ :=
    ge_of_tendsto (tendsto_inner_of_tendsto_toWeakSpace hz_weak w)
      (Filter.Eventually.of_forall fun k ↦ hmono (Nat.zero_le k))
  have hne : z_inf ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_right] at hle; linarith
  exact ⟨z_inf, ⟨hz_min, hz_weak, hle, hne⟩, fun y ⟨hy_min, hy_weak, _, _⟩ ↦
    hz_uniq y ⟨hy_min, hy_weak⟩⟩

end HilbertProximalSeq

/-- **Infimal distance identity for orthogonal projection**: for any subspace `K : Submodule ℝ H`
with orthogonal projection and any `x : H`,
`‖x - K.starProjection x‖ = sInf ((fun y : H ↦ ‖x - y‖) '' K)`. -/
theorem norm_sub_starProjection_eq_sInf {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Submodule ℝ H) [K.HasOrthogonalProjection] (x : H) :
    ‖x - K.starProjection x‖ = sInf ((fun y : H ↦ ‖x - y‖) '' (K : Set H)) := by
  have hmem : (K.starProjection x : H) ∈ (K : Set H) := Submodule.starProjection_apply_mem K x
  refine le_antisymm (le_csInf ⟨‖x - K.starProjection x‖, K.starProjection x, hmem, rfl⟩ ?_)
    (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨K.starProjection x, hmem, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩
  rw [K.starProjection_minimal x]
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨y, hy⟩ : K)

/-! ### Constrained proximal sequences on closed convex cones -/

/-- If `ψ : E → EReal` never takes `⊥` and is finite at some point `x₀ ∈ s`, then
`ψ + erealIndicator s` is proper. -/
theorem isProper_add_erealIndicator {E : Type*} {ψ : E → EReal} {s : Set E}
    (hbot : ∀ x, ψ x ≠ ⊥) {x₀ : E} (hx₀ : x₀ ∈ s) (hfin : ψ x₀ ≠ ⊤) :
    IsProper (fun x ↦ ψ x + erealIndicator s x) := by
  rw [isProper_iff]
  exact ⟨fun x h ↦ (EReal.add_eq_bot_iff.1 h).elim (hbot x) (erealIndicator_ne_bot s x),
    x₀, by rwa [erealIndicator_of_mem hx₀, add_zero]⟩

/-- If `ψ : E → EReal` never takes `⊥` and has convex real epigraph, and `s : Set E` is convex,
then `ψ + erealIndicator s` has convex real epigraph. -/
theorem convex_epigraph_add_erealIndicator {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ψ : E → EReal} {s : Set E} (hbot : ∀ x, ψ x ≠ ⊥)
    (hconv : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2}) (hs : Convex ℝ s) :
    Convex ℝ {p : E × ℝ | ψ p.1 + erealIndicator s p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq] at hp₁ hp₂ ⊢
  have hmem {p : E × ℝ} (hp : ψ p.1 + erealIndicator s p.1 ≤ p.2) : p.1 ∈ s := by
    by_contra hnot
    rw [erealIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (hbot p.1), top_le_iff] at hp
    exact EReal.coe_ne_top p.2 hp
  have hx₁ := hmem hp₁; have hx₂ := hmem hp₂
  have hcomb : (a • p₁ + b • p₂).1 ∈ s := hs hx₁ hx₂ ha hb hab
  rw [erealIndicator_of_mem hx₁, add_zero] at hp₁
  rw [erealIndicator_of_mem hx₂, add_zero] at hp₂
  rw [erealIndicator_of_mem hcomb, add_zero]
  exact hconv hp₁ hp₂ ha hb hab

/-- If `ψ : E → EReal` never takes `⊥` and is lower semicontinuous, and `s : Set E` is closed, then
`ψ + erealIndicator s` is lower semicontinuous. -/
theorem lowerSemicontinuous_add_erealIndicator {E : Type*} [TopologicalSpace E]
    {ψ : E → EReal} {s : Set E} (hbot : ∀ x, ψ x ≠ ⊥) (hlsc : LowerSemicontinuous ψ)
    (hs : IsClosed s) : LowerSemicontinuous (fun x ↦ ψ x + erealIndicator s x) :=
  hlsc.add' (lowerSemicontinuous_erealIndicator_iff.2 hs) fun x ↦
    EReal.continuousAt_add (.inr (erealIndicator_ne_bot s x)) (.inl (hbot x))

/-- When `ψ : E → EReal` never takes `⊥` and `ψ x₀ ≠ ⊤` at some `x₀ ∈ s`, `w` globally minimizes
`ψ + erealIndicator s` if and only if `w ∈ s` and `IsMinOn ψ s w`. -/
theorem isMinOn_univ_add_erealIndicator_iff {E : Type*} {ψ : E → EReal} {s : Set E}
    (hbot : ∀ x, ψ x ≠ ⊥) {x₀ : E} (hx₀ : x₀ ∈ s) (hfin : ψ x₀ ≠ ⊤) {w : E} :
    IsMinOn (fun x ↦ ψ x + erealIndicator s x) univ w ↔ w ∈ s ∧ IsMinOn ψ s w := by
  rw [isMinOn_univ_iff, isMinOn_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hws, hmin⟩ x ↦ ?_⟩
  · have hws : w ∈ s := by
      by_contra hnot
      have hle := h x₀
      rw [erealIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (hbot w),
        erealIndicator_of_mem hx₀, add_zero, top_le_iff] at hle
      exact hfin hle
    refine ⟨hws, fun x hxs ↦ ?_⟩
    have hle := h x
    rwa [erealIndicator_of_mem hws, add_zero, erealIndicator_of_mem hxs, add_zero] at hle
  · by_cases hxs : x ∈ s
    · rw [erealIndicator_of_mem hws, add_zero, erealIndicator_of_mem hxs, add_zero]
      exact hmin x hxs
    · rw [erealIndicator_of_notMem hxs, EReal.add_top_of_ne_bot (hbot x)]
      exact le_top

/-- On a pseudo-metric space with `0 < τ`, `ψ` avoiding `⊥`, and `x₀ ∈ s` with `ψ x₀ ≠ ⊤`, `p`
lies in `moreauYosidaResolvent (ψ + erealIndicator s) τ x` if and only if `p ∈ s` and `p` minimizes
`y ↦ ψ y + dist x y ^ 2 / (2 * τ)` over `y ∈ s`. -/
theorem mem_moreauYosidaResolvent_add_erealIndicator_iff {X : Type*} [PseudoMetricSpace X]
    {ψ : X → EReal} {s : Set X} (hbot : ∀ y, ψ y ≠ ⊥) {x₀ : X} (hx₀ : x₀ ∈ s) (hfin : ψ x₀ ≠ ⊤)
    {τ : ℝ≥0} (hτ : 0 < τ) {x p : X} :
    p ∈ moreauYosidaResolvent (fun y ↦ ψ y + erealIndicator s y) τ x ↔
      p ∈ s ∧ IsMinOn (fun y ↦ ψ y + ((dist x y ^ 2 / (2 * τ) : ℝ) : EReal)) s p := by
  rw [mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hps, hmin⟩ y ↦ ?_⟩
  · have hps : p ∈ s := by
      by_contra hnot
      have hle := h x₀
      rw [erealIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (hbot p),
        EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _), erealIndicator_of_mem hx₀, add_zero,
        coe_edist_sq_div_eq_coe_dist_sq_div hτ, top_le_iff] at hle
      exact EReal.add_ne_top hfin (EReal.coe_ne_top _) hle
    refine ⟨hps, fun y hys ↦ ?_⟩
    have hle := h y
    rwa [erealIndicator_of_mem hps, add_zero, erealIndicator_of_mem hys, add_zero,
      coe_edist_sq_div_eq_coe_dist_sq_div hτ, coe_edist_sq_div_eq_coe_dist_sq_div hτ] at hle
  · by_cases hys : y ∈ s
    · rw [erealIndicator_of_mem hps, add_zero, erealIndicator_of_mem hys, add_zero,
        coe_edist_sq_div_eq_coe_dist_sq_div hτ, coe_edist_sq_div_eq_coe_dist_sq_div hτ]
      exact hmin y hys
    · rw [erealIndicator_of_notMem hys, EReal.add_top_of_ne_bot (hbot y),
        EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
      exact le_top

private lemma add_erealIndicator_cone_le {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ψ : E → EReal} {C : PointedCone ℝ E} (hbot : ∀ u, ψ u ≠ ⊥) {w : E} (hwC : w ∈ C)
    (hrec : ∀ u ∈ C, ψ (u + w) ≤ ψ u) (u : E) :
    ψ (u + w) + erealIndicator (C : Set E) (u + w) ≤ ψ u + erealIndicator (C : Set E) u := by
  by_cases hu : u ∈ (C : Set E)
  · rw [erealIndicator_of_mem hu, erealIndicator_of_mem (C.add_mem hu hwC), add_zero, add_zero]
    exact hrec u hu
  · rw [erealIndicator_of_notMem hu, EReal.add_top_of_ne_bot (hbot u)]
    exact le_top

section HilbertCone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ψ : H → EReal} {C : PointedCone ℝ H} {τ : ℝ≥0}

/-- **Monotonicity of inner products for cone-constrained proximal iterations**: let `C` be a closed
pointed convex cone in `H` and `ψ : H → EReal` a lower semicontinuous functional with convex real
epigraph avoiding `⊥` and finite at `0`. For `0 < τ` and any `w ∈ C` satisfying
`∀ u ∈ C, ψ (u + w) ≤ ψ u`, `k ↦ ⟪w, z k⟫` is monotonically increasing along every proximal step
sequence `z` of `ψ + erealIndicator C`. -/
theorem monotone_inner_constrained_proximalStepSeq (hbot : ∀ u, ψ u ≠ ⊥) (hfin0 : ψ 0 ≠ ⊤)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (hC_closed : IsClosed (C : Set H)) (hτ : 0 < τ) {w : H} (hwC : w ∈ C)
    (hrec : ∀ u ∈ C, ψ (u + w) ≤ ψ u)
    {z : ℕ → H} (hz : IsProximalStepSeq (fun u ↦ ψ u + erealIndicator (C : Set H) u) τ z) :
    Monotone (fun k ↦ ⟪w, z k⟫) :=
  monotone_inner_proximalStepSeq_of_add_smul_le
    (isProper_add_erealIndicator hbot C.zero_mem hfin0)
    (convex_epigraph_add_erealIndicator hbot hconv C.convex)
    (lowerSemicontinuous_add_erealIndicator hbot hlsc hC_closed) hτ
    (add_erealIndicator_cone_le hbot hwC hrec) hz

/-- **Weak convergence to a non-zero constrained minimizer on a closed pointed convex cone**: for
lower semicontinuous `ψ : H → EReal` with convex real epigraph avoiding `⊥`, closed pointed convex
cone `C`, and `0 < τ`, if `w ∈ C` minimizes `ψ` on `C` with `ψ w ≠ ⊤` and
`∀ u ∈ C, ψ (u + w) ≤ ψ u`, then every proximal step sequence `z` of `ψ + erealIndicator C` with
`0 < ⟪w, z 0⟫` converges weakly to a unique constrained minimizer `z_∞ ∈ C` with `IsMinOn ψ C z_∞`,
`⟪w, z 0⟫ ≤ ⟪w, z_∞⟫`, and `z_∞ ≠ 0`. -/
theorem existsUnique_tendsto_toWeakSpace_constrained_proximalStepSeq_ne_zero
    (hbot : ∀ u, ψ u ≠ ⊥) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous ψ) (hC_closed : IsClosed (C : Set H)) (hτ : 0 < τ)
    {w : H} (hwC : w ∈ C) (hw_fin : ψ w ≠ ⊤) (hw_min : IsMinOn ψ (C : Set H) w)
    (hrec : ∀ u ∈ C, ψ (u + w) ≤ ψ u)
    {z : ℕ → H} (hz : IsProximalStepSeq (fun u ↦ ψ u + erealIndicator (C : Set H) u) τ z)
    (hpos : 0 < ⟪w, z 0⟫) :
    ∃! z_inf : H, z_inf ∈ C ∧ IsMinOn ψ (C : Set H) z_inf ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H z_inf)) ∧
      ⟪w, z 0⟫ ≤ ⟪w, z_inf⟫ ∧ z_inf ≠ 0 := by
  obtain ⟨z_inf, ⟨hz_min, hz_weak, hz_le, hz_ne⟩, hz_uniq⟩ :=
    existsUnique_tendsto_toWeakSpace_proximalStepSeq_ne_zero
      (isProper_add_erealIndicator hbot hwC hw_fin)
      (convex_epigraph_add_erealIndicator hbot hconv C.convex)
      (lowerSemicontinuous_add_erealIndicator hbot hlsc hC_closed) hτ
      ((isMinOn_univ_add_erealIndicator_iff hbot hwC hw_fin).2 ⟨hwC, hw_min⟩)
      (add_erealIndicator_cone_le hbot hwC hrec) hz hpos
  obtain ⟨hzC, hz_minC⟩ := (isMinOn_univ_add_erealIndicator_iff hbot hwC hw_fin).1 hz_min
  refine ⟨z_inf, ⟨hzC, hz_minC, hz_weak, hz_le, hz_ne⟩,
    fun y ⟨hyC, hy_minC, hy_weak, hy_le, hy_ne⟩ ↦
      hz_uniq y ⟨(isMinOn_univ_add_erealIndicator_iff hbot hwC hw_fin).2 ⟨hyC, hy_minC⟩,
        hy_weak, hy_le, hy_ne⟩⟩

end HilbertCone

/-! ### Necessity of the recession hypothesis -/

/-- Without the recession hypothesis `∀ u, φ (u + w) ≤ φ u`, the inner product
`k ↦ ⟪w, (proximalMap φ τ)^[k] z₀⟫` need not be monotone even when `0 < ⟪w, z₀⟫`. Taking
`φ(y) = y² / 2` on `ℝ`, `τ = 1`, `w = 1`, and `z₀ = 2` gives `z₁ = 1`, so
`⟪w, z₁⟫ = 1 < 2 = ⟪w, z₀⟫`. -/
theorem not_monotone_inner_proximalMap_without_recession :
    let φ : ℝ → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
    IsProper φ ∧ Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2} ∧ LowerSemicontinuous φ ∧
      0 < ⟪(1 : ℝ), (2 : ℝ)⟫ ∧
      ¬ Monotone (fun k : ℕ ↦ ⟪(1 : ℝ), (proximalMap φ 1)^[k] (2 : ℝ)⟫) := by
  refine ⟨isProper_half_norm_sq, convex_epigraph_half_norm_sq, lowerSemicontinuous_half_norm_sq,
    by simp, fun hmono ↦ ?_⟩
  have hle := hmono (Nat.zero_le 1)
  simp only [Function.iterate_zero, id_eq, Function.iterate_one, proximalMap_half_norm_sq,
    NNReal.coe_one, smul_eq_mul, RCLike.inner_apply, conj_trivial] at hle
  norm_num at hle

end VariationalAnalysis

end
