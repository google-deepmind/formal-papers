/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus

import PaperLib.Analysis.Convex.DirectionalDerivative
import PaperLib.Optimization.Convex.FenchelRockafellar
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Subdifferential Calculus for Norms, Monotone Convex Compositions, and Solution-Set Duality

Convex subdifferential calculus for norms on real seminormed spaces, coordinatewise-monotone convex
compositions `x ↦ Φ (fun i ↦ f i x)` (`[Fintype ι]`), regularity and coercive existence in reflexive
real normed spaces, and Burke–Ferris / Hieu–Cuong dual optimality and solution-set formulas.

## Main declarations

* `TauCeti.piDotPairing`, `TauCeti.exists_eq_toContinuousLinearMap_piDotPairing`,
  `TauCeti.mem_subdifferential_piDotPairing_iff_toContinuousLinearMap`,
  `TauCeti.mem_subdifferential_norm_iff`, `TauCeti.subdifferential_norm_zero`,
  `TauCeti.mem_subdifferential_norm_of_norm_ne_zero_iff`, `TauCeti.subdifferential_norm_of_ne_zero`
* `TauCeti.posPartVec`, `TauCeti.convexOn_comp_posPartVec`, `TauCeti.monotone_comp_posPartVec`,
  `TauCeti.nonnegExt`, `TauCeti.mem_subdifferential_nonnegExt_iff`,
  `TauCeti.subdifferential_comp_posPartVec_eq`
* `TauCeti.subdifferential_comp_eq`, `TauCeti.subdifferential_comp_of_monotoneOn_eq`,
  `TauCeti.convexOn_comp_of_monotoneOn`, `TauCeti.locallyLipschitz_comp_of_monotoneOn`,
  `TauCeti.isClosed_and_convex_setOf_isMinOn_comp`, `TauCeti.lipschitzWith_comp_of_lipschitzOnWith`,
  `TauCeti.isNormCoercive_coe_iff_tendsto_cobounded`,
  `TauCeti.nonempty_and_isBounded_setOf_isMinOn_comp`,
  `TauCeti.isMinOn_comp_iff_exists_subdifferential`, `TauCeti.setOf_isMinOn_comp_eq`,
  `TauCeti.setOf_isMinOn_abs_add_one_add_abs_sub_one_eq_Icc`,
  `TauCeti.exists_not_monotoneOn_not_convexOn_comp`

## References

* Tim Hoheisel, Elliot Paquette, *Flatness of the nuclear norm sphere, simultaneous
  polarization, and uniqueness in nuclear norm minimization*, arXiv:2205.08442 (2022) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

open Bornology Filter Set Topology
open scoped NNReal Pointwise

namespace TauCeti

/-! ### Coordinate dot-product pairing on `ι → ℝ` -/
section DotPairing

/-- The standard coordinate dot-product bilinear pairing `(u, v) ↦ ∑ i, u i * v i` on `ι → ℝ`. -/
def piDotPairing (ι : Type*) [Fintype ι] : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ ∑ i, u i * v i)
    (fun u₁ u₂ v ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun c u v ↦ by simp [mul_assoc, Finset.mul_sum])
    (fun u v₁ v₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun c u v ↦ by simp [mul_left_comm, Finset.mul_sum])

/-- Definitional formula for `TauCeti.piDotPairing`. -/
theorem piDotPairing_def (ι : Type*) [Fintype ι] (u v : ι → ℝ) :
    piDotPairing ι u v = ∑ i, u i * v i := (rfl)

/-- Evaluation of `TauCeti.piDotPairing` as a finite coordinate sum. -/
@[simp, grind =] theorem piDotPairing_apply (ι : Type*) [Fintype ι] (u v : ι → ℝ) :
    piDotPairing ι u v = ∑ i, u i * v i := (rfl)

variable {ι : Type*} [Fintype ι]

/-- Symmetry of the coordinate dot-product pairing `piDotPairing ι`. -/
theorem piDotPairing_comm (u v : ι → ℝ) : piDotPairing ι u v = piDotPairing ι v u := by
  simp only [piDotPairing_apply, mul_comm]

/-- Every continuous linear functional on `ι → ℝ` is represented under `piDotPairing ι`. -/
theorem exists_eq_toContinuousLinearMap_piDotPairing (ℓ : StrongDual ℝ (ι → ℝ)) :
    ∃ α : ι → ℝ, ℓ = LinearMap.toContinuousLinearMap ((piDotPairing ι).flip α) := by
  classical
  refine ⟨fun i ↦ ℓ (Pi.single i (1 : ℝ)), ContinuousLinearMap.ext fun u ↦ ?_⟩
  conv_lhs => rw [pi_eq_sum_univ u]
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
    LinearMap.flip_apply, piDotPairing_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; apply congrArg ℓ; ext j; simp [Pi.single_apply, eq_comm]

/-- Equivalence between `subdifferential (piDotPairing ι)` and `topDualPairing` on `ι → ℝ`. -/
theorem mem_subdifferential_piDotPairing_iff_toContinuousLinearMap
    {g : (ι → ℝ) → EReal} {u α : ι → ℝ} :
    α ∈ subdifferential (piDotPairing ι) g u ↔
      LinearMap.toContinuousLinearMap ((piDotPairing ι).flip α) ∈
        subdifferential (topDualPairing ℝ (ι → ℝ)).flip g u := by simp [mem_subdifferential_iff]

end DotPairing

/-! ### Subdifferential of the norm on seminormed and normed spaces -/

section NormSubdifferential

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Subdifferential of a seminorm or norm.** `xStar ∈ ∂‖·‖(x) ↔ ‖xStar‖ ≤ 1 ∧ xStar x = ‖x‖`. -/
theorem mem_subdifferential_norm_iff {x : E} {xStar : StrongDual ℝ E} :
    xStar ∈ subdifferential (topDualPairing ℝ E).flip (fun z : E ↦ (‖z‖ : EReal)) x ↔
      ‖xStar‖ ≤ 1 ∧ xStar x = ‖x‖ := by
  rw [mem_subdifferential_coe_iff]; simp only [LinearMap.flip_apply, topDualPairing_apply]
  have hle_op (h : ‖xStar‖ ≤ 1) (z : E) : xStar z ≤ ‖z‖ :=
    ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (xStar.le_opNorm z))).trans
      ((mul_le_mul_of_nonneg_right h (norm_nonneg z)).trans_eq (one_mul _))
  constructor
  · intro h
    have h0 : ‖x‖ ≤ xStar x := by have hz := h 0; rw [norm_zero, zero_sub, map_neg] at hz; linarith
    have hnorm : ‖xStar‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound xStar zero_le_one fun v ↦ by
      rw [one_mul, Real.norm_eq_abs, abs_le]
      have h1 := h (x + v); rw [add_sub_cancel_left] at h1
      have h2 := h (x - v); rw [sub_sub_cancel_left, map_neg] at h2
      have htri : ‖x - v‖ ≤ ‖x‖ + ‖v‖ := by
        simpa [sub_eq_add_neg, norm_neg] using norm_add_le x (-v)
      exact ⟨by linarith, by linarith [norm_add_le x v]⟩
    exact ⟨hnorm, le_antisymm (hle_op hnorm x) h0⟩
  · rintro ⟨hnorm, hval⟩ z; rw [map_sub, hval]; linarith [hle_op hnorm z]

/-- At the origin, the subdifferential of the norm is the closed unit ball of `StrongDual ℝ E`. -/
theorem subdifferential_norm_zero :
    subdifferential (topDualPairing ℝ E).flip (fun z : E ↦ (‖z‖ : EReal)) 0 =
      Metric.closedBall (0 : StrongDual ℝ E) 1 := by
  ext xStar; rw [mem_subdifferential_norm_iff]; simp [Metric.mem_closedBall, dist_zero_right]

/-- Whenever `‖x‖ ≠ 0`, `xStar ∈ ∂‖·‖(x)` if and only if `‖xStar‖ = 1` and `xStar x = ‖x‖`. -/
theorem mem_subdifferential_norm_of_norm_ne_zero_iff {x : E} (hx : ‖x‖ ≠ 0)
    {xStar : StrongDual ℝ E} :
    xStar ∈ subdifferential (topDualPairing ℝ E).flip (fun z : E ↦ (‖z‖ : EReal)) x ↔
      ‖xStar‖ = 1 ∧ xStar x = ‖x‖ := by
  rw [mem_subdifferential_norm_iff]
  refine ⟨fun ⟨hnorm, hval⟩ ↦ ⟨le_antisymm hnorm ?_, hval⟩, fun ⟨hnorm, hval⟩ ↦ ⟨hnorm.le, hval⟩⟩
  have hmul : 1 * ‖x‖ ≤ ‖xStar‖ * ‖x‖ := by
    rw [one_mul]
    exact hval.symm.trans_le
      ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (xStar.le_opNorm x)))
  exact le_of_mul_le_mul_right hmul (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx))

/-- Set characterization of `∂‖·‖(x)` whenever `‖x‖ ≠ 0`. -/
theorem subdifferential_norm_of_norm_ne_zero {x : E} (hx : ‖x‖ ≠ 0) :
    subdifferential (topDualPairing ℝ E).flip (fun z : E ↦ (‖z‖ : EReal)) x =
      {xStar : StrongDual ℝ E | ‖xStar‖ = 1 ∧ xStar x = ‖x‖} :=
  Set.ext fun _ ↦ mem_subdifferential_norm_of_norm_ne_zero_iff hx

end NormSubdifferential

section NormSubdifferentialNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a real normed space, for `x ≠ 0`, `xStar ∈ ∂‖·‖(x) ↔ ‖xStar‖ = 1 ∧ xStar x = ‖x‖`. -/
theorem mem_subdifferential_norm_of_ne_zero_iff {x : E} (hx : x ≠ 0) {xStar : StrongDual ℝ E} :
    xStar ∈ subdifferential (topDualPairing ℝ E).flip (fun z : E ↦ (‖z‖ : EReal)) x ↔
      ‖xStar‖ = 1 ∧ xStar x = ‖x‖ :=
  mem_subdifferential_norm_of_norm_ne_zero_iff (norm_ne_zero_iff.2 hx)

/-- Set characterization of `∂‖·‖(x)` for `x ≠ 0` in a real normed space. -/
theorem subdifferential_norm_of_ne_zero {x : E} (hx : x ≠ 0) :
    subdifferential (topDualPairing ℝ E).flip (fun z : E ↦ (‖z‖ : EReal)) x =
      {xStar : StrongDual ℝ E | ‖xStar‖ = 1 ∧ xStar x = ‖x‖} :=
  subdifferential_norm_of_norm_ne_zero (norm_ne_zero_iff.2 hx)

end NormSubdifferentialNormed

/-! ### Positive-part extension and nonnegative-orthant extension -/

section PositivePartAndNonnegExt

variable {ι : Type*}

/-- Coordinatewise positive-part projection `u⁺ := fun i ↦ max (u i) 0` on `ι → ℝ`. -/
def posPartVec (u : ι → ℝ) : ι → ℝ := fun i ↦ max (u i) 0

/-- Definitional unfolding of `TauCeti.posPartVec`. -/
theorem posPartVec_def (u : ι → ℝ) : posPartVec u = fun i ↦ max (u i) 0 := (rfl)

/-- Coordinate evaluation of `TauCeti.posPartVec`. -/
@[simp, grind =]
theorem posPartVec_apply (u : ι → ℝ) (i : ι) : posPartVec u i = max (u i) 0 := (rfl)

/-- Every coordinate of `posPartVec u` is nonnegative. -/
theorem posPartVec_nonneg (u : ι → ℝ) : 0 ≤ posPartVec u := fun i ↦ le_max_right (u i) 0

/-- Every vector lies coordinatewise below its positive part. -/
theorem le_posPartVec (u : ι → ℝ) : u ≤ posPartVec u := fun i ↦ le_max_left (u i) 0

/-- On the nonnegative orthant `0 ≤ u`, `posPartVec u = u`. -/
theorem posPartVec_eq_self_of_nonneg {u : ι → ℝ} (hu : 0 ≤ u) : posPartVec u = u :=
  funext fun i ↦ max_eq_left (hu i)

/-- Coordinatewise monotonicity of `posPartVec`. -/
theorem posPartVec_mono : Monotone (posPartVec (ι := ι)) :=
  fun _ _ huv i ↦ max_le_max_right 0 (huv i)

/-- Sublinearity of `posPartVec` under nonnegative linear combinations. -/
theorem posPartVec_add_smul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : ι → ℝ) :
    posPartVec (a • u + b • v) ≤ a • posPartVec u + b • posPartVec v := fun i ↦ by
  simp only [posPartVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact max_le
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
    (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))

/-- **Positive-part extension preserves convexity.** If `Φ : (ι → ℝ) → ℝ` is convex and
coordinatewise nondecreasing on `Set.Ici 0`, then `u ↦ Φ (posPartVec u)` is convex on `Set.univ`. -/
theorem convexOn_comp_posPartVec {Φ : (ι → ℝ) → ℝ}
    (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) :
    ConvexOn ℝ Set.univ (fun u ↦ Φ (posPartVec u)) :=
  ⟨convex_univ, fun u _ v _ _ _ ha hb hab ↦
    (hΦ_mono (posPartVec_nonneg _)
      (fun i ↦ add_nonneg (mul_nonneg ha (posPartVec_nonneg u i))
        (mul_nonneg hb (posPartVec_nonneg v i)))
      (posPartVec_add_smul_le ha hb u v)).trans
      (hΦ_conv.2 (posPartVec_nonneg u) (posPartVec_nonneg v) ha hb hab)⟩

/-- **Positive-part extension preserves monotonicity.** If `Φ : (ι → ℝ) → ℝ` is coordinatewise
nondecreasing on `Set.Ici 0`, then `u ↦ Φ (posPartVec u)` is globally monotone on `ι → ℝ`. -/
theorem monotone_comp_posPartVec {Φ : (ι → ℝ) → ℝ} (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) :
    Monotone (fun u ↦ Φ (posPartVec u)) :=
  fun u v huv ↦ hΦ_mono (posPartVec_nonneg u) (posPartVec_nonneg v) (posPartVec_mono huv)

/-- On the nonnegative orthant `Set.Ici 0`, `Φ (posPartVec u) = Φ u`. -/
theorem comp_posPartVec_eq_of_mem_Ici (Φ : (ι → ℝ) → ℝ) {u : ι → ℝ} (hu : u ∈ Set.Ici (0 : ι → ℝ)) :
    Φ (posPartVec u) = Φ u := by rw [posPartVec_eq_self_of_nonneg hu]

/-- Extended-real restriction of `Φ : (ι → ℝ) → ℝ` to `Set.Ici 0`, taking `⊤` outside. -/
def nonnegExt (Φ : (ι → ℝ) → ℝ) (u : ι → ℝ) : EReal := by
  classical exact if u ∈ Set.Ici (0 : ι → ℝ) then (Φ u : EReal) else ⊤

/-- Definitional formula for `TauCeti.nonnegExt`. -/
theorem nonnegExt_def (Φ : (ι → ℝ) → ℝ) (u : ι → ℝ) :
    nonnegExt Φ u = by classical exact if u ∈ Set.Ici (0 : ι → ℝ) then (Φ u : EReal) else ⊤ :=
  (rfl)

/-- On `0 ≤ u`, `nonnegExt Φ u` evaluates to `(Φ u : EReal)`. -/
@[simp, grind =]
theorem nonnegExt_of_nonneg {Φ : (ι → ℝ) → ℝ} {u : ι → ℝ} (hu : 0 ≤ u) :
    nonnegExt Φ u = (Φ u : EReal) := by classical simp [nonnegExt_def, hu]

/-- Outside `0 ≤ u`, `nonnegExt Φ u` evaluates to `⊤`. -/
@[simp, grind =]
theorem nonnegExt_of_not_nonneg {Φ : (ι → ℝ) → ℝ} {u : ι → ℝ} (hu : ¬ 0 ≤ u) :
    nonnegExt Φ u = ⊤ := by classical simp [nonnegExt_def, hu]

/-- `nonnegExt Φ` never takes the value `⊥`. -/
theorem nonnegExt_ne_bot (Φ : (ι → ℝ) → ℝ) (u : ι → ℝ) : nonnegExt Φ u ≠ ⊥ := by
  by_cases hu : 0 ≤ u <;> simp [hu]

/-- Subdifferential characterization of `nonnegExt Φ` with respect to `piDotPairing ι`. -/
theorem mem_subdifferential_nonnegExt_iff [Fintype ι] {Φ : (ι → ℝ) → ℝ} {u α : ι → ℝ} :
    α ∈ subdifferential (piDotPairing ι) (nonnegExt Φ) u ↔
      0 ≤ u ∧ ∀ v : ι → ℝ, 0 ≤ v → Φ u + ∑ i, α i * (v i - u i) ≤ Φ v := by
  by_cases hu : 0 ≤ u
  · simp only [hu, true_and, mem_subdifferential_iff, nonnegExt_of_nonneg hu, ne_eq,
      EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top]
    refine ⟨fun h v hv ↦ ?_, fun h v ↦ ?_⟩
    · have hv' := h v
      rw [nonnegExt_of_nonneg hv, piDotPairing_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hv'
      simpa only [Pi.sub_apply, mul_comm] using hv'
    · by_cases hv : 0 ≤ v
      · rw [nonnegExt_of_nonneg hv, piDotPairing_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
        simpa only [Pi.sub_apply, mul_comm] using h v hv
      · rw [nonnegExt_of_not_nonneg hv]; exact le_top
  · simp [hu, subdifferential_eq_empty_of_eq_top]

/-- **Subdifferential of the positive-part extension.** For `Φ` coordinatewise nondecreasing on
`Set.Ici 0` and any `u ∈ Set.Ici 0`, `∂(Φ ∘ posPartVec)(u) = ∂(nonnegExt Φ)(u) ∩ Set.Ici 0`. -/
theorem subdifferential_comp_posPartVec_eq [Fintype ι] {Φ : (ι → ℝ) → ℝ}
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) {u : ι → ℝ} (hu : u ∈ Set.Ici (0 : ι → ℝ)) :
    subdifferential (piDotPairing ι) (fun v ↦ (Φ (posPartVec v) : EReal)) u =
      subdifferential (piDotPairing ι) (nonnegExt Φ) u ∩ Set.Ici 0 := by
  classical
  ext α
  rw [mem_subdifferential_coe_iff, Set.mem_inter_iff, mem_subdifferential_nonnegExt_iff,
    Set.mem_Ici]
  constructor
  · intro h; refine ⟨⟨hu, fun v hv ↦ ?_⟩, fun i ↦ ?_⟩
    · have hv' := h v
      rw [posPartVec_eq_self_of_nonneg hu, posPartVec_eq_self_of_nonneg hv, piDotPairing_apply]
        at hv'
      simpa only [Pi.sub_apply, mul_comm] using hv'
    · have hsub := h (u - Pi.single i (1 : ℝ))
      have hle : u - Pi.single i (1 : ℝ) ≤ u := fun j ↦ by
        simp only [Pi.sub_apply]; by_cases hij : j = i <;> simp [hij]
      have hmono := hΦ_mono (posPartVec_nonneg _) hu
        ((posPartVec_mono hle).trans_eq (posPartVec_eq_self_of_nonneg hu))
      have hpair : piDotPairing ι ((u - Pi.single i (1 : ℝ)) - u) α = -α i := by
        rw [sub_sub_cancel_left, piDotPairing_apply]; simp [Pi.single_apply]
      rw [posPartVec_eq_self_of_nonneg hu, hpair] at hsub; change 0 ≤ α i; linarith
  · rintro ⟨⟨_, hsub⟩, hα⟩ v; rw [posPartVec_eq_self_of_nonneg hu, piDotPairing_apply]
    have hle_sum : ∑ i, (v - u) i * α i ≤ ∑ i, α i * (posPartVec v i - u i) :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [Pi.sub_apply, mul_comm]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right (le_posPartVec v i) (u i)) (hα i)
    exact (add_le_add le_rfl hle_sum).trans (hsub (posPartVec v) (posPartVec_nonneg v))

end PositivePartAndNonnegExt

/-! ### Convex composition subdifferential chain rule -/

section ChainRule

private lemma rightDirDeriv_mono_of_nonneg_subdiff {ι : Type*} [Fintype ι] {Φ : (ι → ℝ) → ℝ}
    (hΦ : ConvexOn ℝ Set.univ Φ) {u₀ : ι → ℝ} (hΦ_cont : ContinuousAt Φ u₀)
    (hnonneg : ∀ α ∈ subdifferential (piDotPairing ι) (fun v ↦ (Φ v : EReal)) u₀, 0 ≤ α) :
    Monotone (rightDirDeriv Φ u₀) := by
  intro u w huw
  obtain ⟨ℓ, hℓ, hℓu⟩ := (isGreatest_eval_subdifferential_coe hΦ hΦ_cont u).1
  obtain ⟨α, rfl⟩ := exists_eq_toContinuousLinearMap_piDotPairing ℓ
  have hα0 : 0 ≤ α := hnonneg α (mem_subdifferential_piDotPairing_iff_toContinuousLinearMap.2 hℓ)
  have hle : LinearMap.toContinuousLinearMap ((piDotPairing ι).flip α) u ≤
      LinearMap.toContinuousLinearMap ((piDotPairing ι).flip α) w := by
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.flip_apply, piDotPairing_apply]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (huw i) (hα0 i)
  exact hℓu.symm.trans_le (hle.trans
    ((mem_subdifferential_coe_iff_forall_le_rightDirDeriv hΦ).1 hℓ w))

private lemma eq_zero_of_mem_subdifferential_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {x₀ : E} {ξ : StrongDual ℝ E}
    (hξ : ξ ∈ subdifferential (topDualPairing ℝ E).flip (fun _ : E ↦ ((0 : ℝ) : EReal)) x₀) :
    ξ = 0 := by
  rw [mem_subdifferential_coe_iff] at hξ
  ext v
  have h1 := hξ (x₀ + v); have h2 := hξ (x₀ - v)
  rw [zero_add, add_sub_cancel_left, LinearMap.flip_apply, topDualPairing_apply] at h1
  rw [zero_add, sub_sub_cancel_left, LinearMap.flip_apply, topDualPairing_apply, map_neg] at h2
  simp only [zero_apply]; linarith

private lemma le_rightDirDeriv_comp {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {ι : Type*} [Finite ι] {x₀ : E} {f : ι → E → ℝ} {Φ : (ι → ℝ) → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hΦ : ConvexOn ℝ Set.univ Φ)
    {ξ : StrongDual ℝ E}
    (hξ : ξ ∈ subdifferential (topDualPairing ℝ E).flip
      (fun x ↦ (Φ (fun i ↦ f i x) : EReal)) x₀) (v : E) :
    ξ v ≤ rightDirDeriv Φ (fun i ↦ f i x₀) (fun i ↦ rightDirDeriv (f i) x₀ v) := by
  have : Fintype ι := Fintype.ofFinite ι
  set u₀ : ι → ℝ := fun i ↦ f i x₀
  set w₀ : ι → ℝ := fun i ↦ rightDirDeriv (f i) x₀ v
  set w : ℝ → ι → ℝ := fun t i ↦ (f i (x₀ + t • v) - f i x₀) / t
  have hw : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 w₀) := tendsto_pi_nhds.2 fun i ↦ by
    simpa only [rightDirDerivOn_univ] using
      tendsto_rightDirDerivOn (hf_conv i) (mem_univ x₀) ⟨1, zero_lt_one, mem_univ _, mem_univ _⟩
  obtain ⟨K, U, hU, hK⟩ := (locallyLipschitzOn_univ.1 (hΦ.locallyLipschitzOn isOpen_univ)) u₀
  have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hmem₁ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), u₀ + t • w t ∈ U :=
    (by simpa using (tendsto_const_nhds (x := u₀)).add (ht0.smul hw) :
      Tendsto (fun t : ℝ ↦ u₀ + t • w t) (𝓝[>] (0 : ℝ)) (𝓝 u₀)).eventually hU
  have hmem₂ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), u₀ + t • w₀ ∈ U :=
    (by simpa using (tendsto_const_nhds (x := u₀)).add (ht0.smul (tendsto_const_nhds (x := w₀))) :
      Tendsto (fun t : ℝ ↦ u₀ + t • w₀) (𝓝[>] (0 : ℝ)) (𝓝 u₀)).eventually hU
  have hdiff : Tendsto (fun t : ℝ ↦ (Φ (u₀ + t • w t) - Φ (u₀ + t • w₀)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using ((hw.sub (tendsto_const_nhds (x := w₀))).norm).const_mul (K : ℝ))
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hmem₁, hmem₂] with t ht ht1 ht2
    have hlip := (lipschitzOnWith_iff_dist_le_mul.1 hK) _ ht1 _ ht2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg ht.le] at hlip
    linarith
  have hmain : Tendsto (fun t : ℝ ↦ (Φ (u₀ + t • w₀) - Φ u₀) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (rightDirDeriv Φ u₀ w₀)) := by
    simpa only [rightDirDerivOn_univ] using
      tendsto_rightDirDerivOn hΦ (mem_univ u₀) ⟨1, zero_lt_one, mem_univ _, mem_univ _⟩
  have htotal : Tendsto (fun t : ℝ ↦ (Φ (fun i ↦ f i (x₀ + t • v)) - Φ u₀) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (rightDirDeriv Φ u₀ w₀)) := by
    have hsum := hdiff.add hmain; rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have hfeq : u₀ + t • w t = fun i ↦ f i (x₀ + t • v) := funext fun i ↦ by
      simp only [u₀, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [ht.ne']; ring
    rw [hfeq]; ring
  refine ge_of_tendsto htotal ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  have hsub := (mem_subdifferential_coe_iff (topDualPairing ℝ E).flip
    (fun x ↦ Φ (fun i ↦ f i x))).1 hξ (x₀ + t • v)
  rw [add_sub_cancel_left, LinearMap.flip_apply, topDualPairing_apply, map_smul,
    smul_eq_mul] at hsub
  rw [le_div_iff₀ ht]; linarith

private lemma exists_alpha_dominating_rightDirDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {ι : Type*} [Fintype ι] {x₀ : E} {f : ι → E → ℝ} {Φ : (ι → ℝ) → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hΦ : ConvexOn ℝ Set.univ Φ)
    (hnonneg : ∀ α ∈ subdifferential (piDotPairing ι) (fun v ↦ (Φ v : EReal)) (fun i ↦ f i x₀),
      0 ≤ α)
    {ξ : StrongDual ℝ E}
    (hξ : ξ ∈ subdifferential (topDualPairing ℝ E).flip
      (fun x ↦ (Φ (fun i ↦ f i x) : EReal)) x₀) :
    ∃ α ∈ subdifferential (piDotPairing ι) (fun v ↦ (Φ v : EReal)) (fun i ↦ f i x₀),
      ∀ v : E, ξ v ≤ ∑ i, α i * rightDirDeriv (f i) x₀ v := by
  set u₀ : ι → ℝ := fun i ↦ f i x₀
  set p : (ι → ℝ) → ℝ := rightDirDeriv Φ u₀
  set q : ι → E → ℝ := fun i v ↦ rightDirDeriv (f i) x₀ v
  have hΦ_cont : ContinuousAt Φ u₀ :=
    (hΦ.continuousOn isOpen_univ).continuousAt (isOpen_univ.mem_nhds (mem_univ u₀))
  have hp_eq : p = rightDirDerivOn Φ Set.univ u₀ := funext fun _ ↦ (rightDirDerivOn_univ ..).symm
  have hq_eq (i : ι) : q i = rightDirDerivOn (f i) Set.univ x₀ :=
    funext fun _ ↦ (rightDirDerivOn_univ ..).symm
  have hp_cont : Continuous p := hp_eq ▸
    continuous_rightDirDerivOn hΦ (by simp : u₀ ∈ interior (Set.univ : Set (ι → ℝ))) hΦ_cont
  have hp_conv : ConvexOn ℝ Set.univ p := hp_eq ▸
    convexOn_rightDirDerivOn hΦ (fun _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ mem_univ _⟩)
  have hq_conv (i : ι) : ConvexOn ℝ Set.univ (q i) := hq_eq i ▸
    convexOn_rightDirDerivOn (hf_conv i) (fun _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ mem_univ _⟩)
  let U : Set ((ι → ℝ) × ℝ) := {z | p z.1 < z.2}
  let C : Set ((ι → ℝ) × ℝ) := {z | ∃ v : E, (∀ i, q i v ≤ z.1 i) ∧ z.2 ≤ ξ v}
  have hU_conv : Convex ℝ U := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
    change p z₁.1 < z₁.2 at hz₁; change p z₂.1 < z₂.2 at hz₂
    change p (a • z₁.1 + b • z₂.1) < a * z₁.2 + b * z₂.2
    refine (hp_conv.2 (mem_univ _) (mem_univ _) ha hb hab).trans_lt ?_
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hz₂
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz₁ ha_pos)
        (mul_le_mul_of_nonneg_left hz₂.le hb)
  have hC_conv : Convex ℝ C := by
    rintro z₁ ⟨v₁, hv₁, hr₁⟩ z₂ ⟨v₂, hv₂, hr₂⟩ a b ha hb hab
    refine ⟨a • v₁ + b • v₂, fun i ↦ ((hq_conv i).2 (mem_univ _) (mem_univ _) ha hb hab).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hv₁ i) ha) (mul_le_mul_of_nonneg_left (hv₂ i) hb)),
      ?_⟩
    simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, map_add, map_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left hr₁ ha) (mul_le_mul_of_nonneg_left hr₂ hb)
  have hdisj : Disjoint U C := Set.disjoint_left.2 fun ⟨u, r⟩ hU ⟨v, hv, hr⟩ ↦ by
    have h1 := (le_rightDirDeriv_comp hf_conv hΦ hξ v).trans
      (rightDirDeriv_mono_of_nonneg_subdiff hΦ hΦ_cont hnonneg hv)
    change p u < r at hU; linarith
  obtain ⟨L, γ, hLU, hLC⟩ := geometric_hahn_banach_open hU_conv
    (isOpen_lt (hp_cont.comp continuous_fst) continuous_snd) hC_conv hdisj
  set ℓ : StrongDual ℝ (ι → ℝ) := L.comp (ContinuousLinearMap.inl ℝ (ι → ℝ) ℝ)
  set β : ℝ := L (0, 1)
  have hL (u : ι → ℝ) (r : ℝ) : L (u, r) = ℓ u + β * r := by
    conv_lhs => rw [show ((u, r) : (ι → ℝ) × ℝ) = (u, 0) + r • ((0 : ι → ℝ), (1 : ℝ)) by simp]
    rw [map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]; ring
  have hγ_le : γ ≤ 0 := by simpa [hL] using hLC (0, 0) ⟨0, fun _ ↦ by simp [q], by simp⟩
  have hβ_neg : β < 0 := by
    have h := hLU (0, 1) (by change p 0 < 1; simp [p])
    rw [hL, map_zero, zero_add, mul_one] at h; linarith
  have hγ0 : γ = 0 := le_antisymm hγ_le <| by
    by_contra hlt; push Not at hlt
    have hε : 0 < γ / (2 * β) := div_pos_of_neg_of_neg hlt (by linarith)
    have h := hLU (0, γ / (2 * β)) (by change p 0 < _; simpa [p] using hε)
    rw [hL, map_zero, zero_add, show β * (γ / (2 * β)) = γ / 2 by field_simp [hβ_neg.ne]] at h
    linarith
  have hpos : 0 < -β := neg_pos.2 hβ_neg
  set η : StrongDual ℝ (ι → ℝ) := (-β)⁻¹ • ℓ
  have hη_le : ∀ u : ι → ℝ, η u ≤ p u := fun u ↦ le_of_forall_pos_le_add fun ε hε ↦ by
    have h := hLU (u, p u + ε) (by change p u < p u + ε; linarith); rw [hL, hγ0] at h
    have h2 := mul_lt_mul_of_pos_left (show ℓ u < (-β) * (p u + ε) by linarith) (inv_pos.2 hpos)
    rw [inv_mul_cancel_left₀ hpos.ne'] at h2; exact h2.le
  obtain ⟨α, hα_eq⟩ := exists_eq_toContinuousLinearMap_piDotPairing η
  refine ⟨α, mem_subdifferential_piDotPairing_iff_toContinuousLinearMap.2
    (hα_eq ▸ (mem_subdifferential_coe_iff_forall_le_rightDirDeriv hΦ).2 hη_le), fun v ↦ ?_⟩
  have h := hLC (fun i ↦ q i v, ξ v) ⟨v, fun _ ↦ le_rfl, le_rfl⟩; rw [hL, hγ0] at h
  have h2 := mul_le_mul_of_nonneg_left (show (-β) * ξ v ≤ ℓ (fun i ↦ q i v) by linarith)
    (inv_nonneg.2 hpos.le)
  rw [inv_mul_cancel_left₀ hpos.ne'] at h2
  have h3 : ξ v ≤ η (fun i ↦ q i v) := h2; rw [hα_eq] at h3
  simpa only [LinearMap.coe_toContinuousLinearMap', LinearMap.flip_apply, piDotPairing_apply,
    mul_comm] using h3

private lemma subdifferential_finset_sum_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {ι : Type*}
    {x₀ : E} {f : ι → E → ℝ} (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_cont : ∀ i, ContinuousAt (f i) x₀) {α : ι → ℝ} (hα : 0 ≤ α) :
    ∀ (s : Finset ι) {ξ : StrongDual ℝ E},
      ξ ∈ subdifferential (topDualPairing ℝ E).flip
        (fun x ↦ ((∑ i ∈ s, α i * f i x : ℝ) : EReal)) x₀ →
      ∃ y : ι → StrongDual ℝ E,
        (∀ i ∈ s, y i ∈ subdifferential (topDualPairing ℝ E).flip
          (fun x ↦ ((α i * f i x : ℝ) : EReal)) x₀) ∧
        ξ = ∑ i ∈ s, y i := by
  classical
  intro s; induction s using Finset.induction_on with
  | empty =>
    intro ξ hξ
    have h0 : (fun x : E ↦ ((∑ i ∈ (∅ : Finset ι), α i * f i x : ℝ) : EReal)) =
        fun _ ↦ ((0 : ℝ) : EReal) := by simp
    exact ⟨0, by simp, by simp [eq_zero_of_mem_subdifferential_zero (h0 ▸ hξ)]⟩
  | @insert a s ha ih =>
    intro ξ hξ
    let g₁ : E → ℝ := fun x ↦ ∑ i ∈ s, α i * f i x
    let g₂ : E → ℝ := fun x ↦ α a * f a x
    have hg₁_conv : ConvexOn ℝ Set.univ g₁ := ⟨convex_univ, fun x _ y _ c d hc hd hcd ↦ by
      simp only [g₁, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : f i (c • x + d • y) ≤ c * f i x + d * f i y :=
        (hf_conv i).2 (mem_univ _) (mem_univ _) hc hd hcd
      linarith [mul_le_mul_of_nonneg_left hi (hα i)]⟩
    have hg₂_conv : ConvexOn ℝ Set.univ g₂ := (hf_conv a).smul (hα a)
    have hg₂_cont : ContinuousAt g₂ x₀ := continuousAt_const.mul (hf_cont a)
    have hsum_eq : (fun x ↦ ((∑ i ∈ insert a s, α i * f i x : ℝ) : EReal)) =
        fun x ↦ (g₁ x : EReal) + (g₂ x : EReal) := funext fun x ↦ by
      simp only [g₁, g₂, Finset.sum_insert ha, EReal.coe_add, add_comm]
    have hqual : HasFenchelQualification (fun x ↦ (g₁ x : EReal)) (fun x ↦ (g₂ x : EReal))
        (ContinuousLinearMap.id ℝ E) :=
      (hasFenchelQualification_def _ _ _).2 ⟨fun _ ↦ EReal.coe_ne_bot _, fun _ ↦ EReal.coe_ne_bot _,
        x₀, g₂ ⁻¹' Set.Iio (g₂ x₀ + 1), g₂ x₀ + 1,
        hg₂_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds (lt_add_one _)),
        EReal.coe_ne_top _, fun _ hy ↦ EReal.coe_le_coe_iff.2 hy.le⟩
    have hadd := hqual.subdifferential_add_eq
      (by simpa using convexOn_iff_convex_epigraph_ite.1 hg₁_conv)
      (by simpa using convexOn_iff_convex_epigraph_ite.1 hg₂_conv) x₀
    rw [strongDualPairing_def] at hadd
    rw [hsum_eq, hadd] at hξ
    rcases Set.mem_add.1 hξ with ⟨ξ₁, hξ₁, ξ₂, hξ₂, rfl⟩
    obtain ⟨y, hy, hξ₁_eq⟩ := ih hξ₁
    refine ⟨Function.update y a ξ₂, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | his
      · rw [Function.update_self]; exact hξ₂
      · rw [Function.update_of_ne (show i ≠ a from fun h ↦ ha (h ▸ his))]; exact hy i his
    · rw [Finset.sum_insert ha, Function.update_self, add_comm, hξ₁_eq]
      congr 1
      exact Finset.sum_congr rfl fun i his ↦
        (Function.update_of_ne (show i ≠ a from fun h ↦ ha (h ▸ his)) ξ₂ y).symm

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {ι : Type*} [Fintype ι]

/-- **Convex composition subdifferential chain rule.** Let `f i : E → ℝ` (`i : ι`) be convex on
`E` and continuous at `x₀`, and let `Φ : (ι → ℝ) → ℝ` be convex on `ι → ℝ` such that every
`α ∈ ∂Φ(f x₀)` satisfies `0 ≤ α`. Then `∂(Φ ∘ f)(x₀)` consists of all sums `∑ i, α i • xStar i`
with `α ∈ ∂Φ(f x₀)` and `xStar i ∈ ∂(f i)(x₀)`. -/
theorem subdifferential_comp_eq {x₀ : E} {f : ι → E → ℝ} {Φ : (ι → ℝ) → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hf_cont : ∀ i, ContinuousAt (f i) x₀)
    (hΦ : ConvexOn ℝ Set.univ Φ)
    (hnonneg : ∀ α ∈ subdifferential (piDotPairing ι) (fun v ↦ (Φ v : EReal)) (fun i ↦ f i x₀),
      0 ≤ α) :
    subdifferential (topDualPairing ℝ E).flip (fun x ↦ (Φ (fun i ↦ f i x) : EReal)) x₀ =
      {ξ : StrongDual ℝ E |
        ∃ (α : ι → ℝ) (xStar : ι → StrongDual ℝ E),
          α ∈ subdifferential (piDotPairing ι) (fun v ↦ (Φ v : EReal)) (fun i ↦ f i x₀) ∧
          (∀ i, xStar i ∈ subdifferential (topDualPairing ℝ E).flip
            (fun x ↦ (f i x : EReal)) x₀) ∧
          ξ = ∑ i, α i • xStar i} := by
  ext ξ; constructor
  · intro hξ
    obtain ⟨α, hα_sub, hα_dom⟩ := exists_alpha_dominating_rightDirDeriv hf_conv hΦ hnonneg hξ
    have hα0 : 0 ≤ α := hnonneg α hα_sub
    have hξ_sum : ξ ∈ subdifferential (topDualPairing ℝ E).flip
        (fun x ↦ ((∑ i, α i * f i x : ℝ) : EReal)) x₀ := by
      rw [mem_subdifferential_coe_iff]; intro x
      simp only [LinearMap.flip_apply, topDualPairing_apply]
      have hsec (i : ι) : rightDirDeriv (f i) x₀ (x - x₀) ≤ f i x - f i x₀ := by
        simpa only [rightDirDerivOn_univ, one_smul, add_sub_cancel, div_one] using
          rightDirDerivOn_le_secant (hf_conv i) (x := x₀) (u := x - x₀)
            ⟨1, zero_lt_one, mem_univ _⟩ zero_lt_one (mem_univ _)
      have hle := (hα_dom (x - x₀)).trans
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hsec i) (hα0 i))
      have hlin : ∑ i, α i * (f i x - f i x₀) = (∑ i, α i * f i x) - ∑ i, α i * f i x₀ := by
        simp [mul_sub, Finset.sum_sub_distrib]
      linarith
    obtain ⟨y, hy, hξ_eq⟩ := subdifferential_finset_sum_mem hf_conv hf_cont hα0 Finset.univ hξ_sum
    have hex_i (i : ι) : ∃ xStar_i : StrongDual ℝ E,
        xStar_i ∈ subdifferential (topDualPairing ℝ E).flip (fun x ↦ (f i x : EReal)) x₀ ∧
        α i • xStar_i = y i := by
      have hαi_nn : 0 ≤ α i := hα0 i
      rcases hαi_nn.eq_or_lt with hαi0 | hαi_pos
      · have hy0 : (fun x : E ↦ ((α i * f i x : ℝ) : EReal)) = fun _ ↦ ((0 : ℝ) : EReal) :=
          funext fun _ ↦ by simp [← hαi0]
        have hyi0 := eq_zero_of_mem_subdifferential_zero (hy0 ▸ hy i (Finset.mem_univ i))
        obtain ⟨xStar_i, hxStar_i⟩ : (subdifferential (topDualPairing ℝ E).flip
            (fun x ↦ (f i x : EReal)) x₀).Nonempty := by
          classical
          simpa using nonempty_subdifferential_ite (S := Set.univ) (hf_conv i)
            (by simp : x₀ ∈ interior (Set.univ : Set E)) (hf_cont i)
        exact ⟨xStar_i, hxStar_i, by rw [← hαi0, zero_smul, hyi0]⟩
      · refine ⟨(α i)⁻¹ • y i, ?_, smul_inv_smul₀ hαi_pos.ne' (y i)⟩
        rw [mem_subdifferential_coe_iff]; intro x
        have hyi := (mem_subdifferential_coe_iff (topDualPairing ℝ E).flip
          (fun z ↦ α i * f i z)).1 (hy i (Finset.mem_univ i)) x
        simp only [LinearMap.flip_apply, topDualPairing_apply, smul_apply, smul_eq_mul] at hyi ⊢
        have hmul := mul_le_mul_of_nonneg_left hyi (inv_nonneg.2 hαi_pos.le)
        rwa [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hαi_pos.ne', one_mul, one_mul]
          at hmul
    choose xStar hxStar hαxStar using hex_i
    exact ⟨α, xStar, hα_sub, hxStar, hξ_eq.trans (Finset.sum_congr rfl fun i _ ↦ (hαxStar i).symm)⟩
  · rintro ⟨α, xStar, hα_sub, hxStar, rfl⟩; rw [mem_subdifferential_coe_iff]; intro x
    simp only [LinearMap.flip_apply, topDualPairing_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul]
    have hsum : ∑ i, α i * xStar i (x - x₀) ≤ ∑ i, α i * (f i x - f i x₀) :=
      Finset.sum_le_sum fun i _ ↦ by
        have hfi := (mem_subdifferential_coe_iff (topDualPairing ℝ E).flip (f i)).1 (hxStar i) x
        simp only [LinearMap.flip_apply, topDualPairing_apply] at hfi
        exact mul_le_mul_of_nonneg_left (by linarith) (hnonneg α hα_sub i)
    have hΦ_sub := (mem_subdifferential_coe_iff (piDotPairing ι) Φ).1 hα_sub (fun i ↦ f i x)
    simp only [piDotPairing_apply, Pi.sub_apply] at hΦ_sub
    have hcomm : ∑ i, (f i x - f i x₀) * α i = ∑ i, α i * (f i x - f i x₀) :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    linarith

/-- **Subdifferential chain rule for nonnegative-orthant monotone convex compositions.** If
`0 ≤ f i x`, each `f i` is convex on `E` and continuous at `x₀`, and `Φ` is convex and
coordinatewise nondecreasing on `Set.Ici 0`, then `∂(Φ ∘ f)(x₀)` equals the set of combinations
`∑ i, α i • xStar i` with `α ∈ ∂(nonnegExt Φ)(f x₀)`, `0 ≤ α`, and `xStar i ∈ ∂(f i)(x₀)`. -/
theorem subdifferential_comp_of_monotoneOn_eq {x₀ : E} {f : ι → E → ℝ} {Φ : (ι → ℝ) → ℝ}
    (hf_nonneg : ∀ i x, 0 ≤ f i x) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_cont : ∀ i, ContinuousAt (f i) x₀) (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) :
    subdifferential (topDualPairing ℝ E).flip (fun x ↦ (Φ (fun i ↦ f i x) : EReal)) x₀ =
      {ξ : StrongDual ℝ E | ∃ (α : ι → ℝ) (xStar : ι → StrongDual ℝ E),
        α ∈ subdifferential (piDotPairing ι) (nonnegExt Φ) (fun i ↦ f i x₀) ∧ 0 ≤ α ∧
        (∀ i, xStar i ∈ subdifferential (topDualPairing ℝ E).flip (fun x ↦ (f i x : EReal)) x₀) ∧
        ξ = ∑ i, α i • xStar i} := by
  have hcomp_eq : (fun x ↦ (Φ (fun i ↦ f i x) : EReal)) =
      fun x ↦ (Φ (posPartVec (fun i ↦ f i x)) : EReal) :=
    funext fun x ↦ by rw [posPartVec_eq_self_of_nonneg (fun i ↦ hf_nonneg i x)]
  have hsub_ext := subdifferential_comp_posPartVec_eq hΦ_mono (u := fun i ↦ f i x₀)
    (fun i ↦ hf_nonneg i x₀)
  rw [hcomp_eq, subdifferential_comp_eq hf_conv hf_cont (convexOn_comp_posPartVec hΦ_conv hΦ_mono)
    (fun α hα ↦ (hsub_ext ▸ hα).2)]
  ext ξ; simp only [Set.mem_ofPred_eq, hsub_ext, Set.mem_inter_iff, Set.mem_Ici, and_assoc]

end TopologicalVectorSpace

section SeminormedChainRule

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

/-- Locally-Lipschitz-at-`x₀` specialization of `subdifferential_comp_eq`. -/
theorem subdifferential_comp_eq_of_isLocallyLipschitzAt {x₀ : E} {f : ι → E → ℝ} {Φ : (ι → ℝ) → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, VariationalAnalysis.IsLocallyLipschitzAt (f i) x₀) (hΦ : ConvexOn ℝ Set.univ Φ)
    (hnonneg : ∀ α ∈ subdifferential (piDotPairing ι) (fun v ↦ (Φ v : EReal)) (fun i ↦ f i x₀),
      0 ≤ α) :
    subdifferential (topDualPairing ℝ E).flip (fun x ↦ (Φ (fun i ↦ f i x) : EReal)) x₀ =
      {ξ : StrongDual ℝ E | ∃ (α : ι → ℝ) (xStar : ι → StrongDual ℝ E),
        α ∈ subdifferential (piDotPairing ι) (fun v ↦ (Φ v : EReal)) (fun i ↦ f i x₀) ∧
        (∀ i, xStar i ∈ subdifferential (topDualPairing ℝ E).flip (fun x ↦ (f i x : EReal)) x₀) ∧
        ξ = ∑ i, α i • xStar i} :=
  subdifferential_comp_eq hf_conv (fun i ↦ (hf_lip i).continuousAt) hΦ hnonneg

/-- Globally-locally-Lipschitz specialization of `subdifferential_comp_eq`. -/
theorem subdifferential_comp_eq_of_locallyLipschitz {x₀ : E} {f : ι → E → ℝ} {Φ : (ι → ℝ) → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hf_lip : ∀ i, LocallyLipschitz (f i))
    (hΦ : ConvexOn ℝ Set.univ Φ)
    (hnonneg : ∀ α ∈ subdifferential (piDotPairing ι) (fun v ↦ (Φ v : EReal)) (fun i ↦ f i x₀),
      0 ≤ α) :
    subdifferential (topDualPairing ℝ E).flip (fun x ↦ (Φ (fun i ↦ f i x) : EReal)) x₀ =
      {ξ : StrongDual ℝ E | ∃ (α : ι → ℝ) (xStar : ι → StrongDual ℝ E),
        α ∈ subdifferential (piDotPairing ι) (fun v ↦ (Φ v : EReal)) (fun i ↦ f i x₀) ∧
        (∀ i, xStar i ∈ subdifferential (topDualPairing ℝ E).flip (fun x ↦ (f i x : EReal)) x₀) ∧
        ξ = ∑ i, α i • xStar i} :=
  subdifferential_comp_eq hf_conv (fun i ↦ (hf_lip i).continuous.continuousAt) hΦ hnonneg

/-- Locally-Lipschitz specialization of `subdifferential_comp_of_monotoneOn_eq`. -/
theorem subdifferential_comp_of_monotoneOn_eq_of_locallyLipschitz {x₀ : E} {f : ι → E → ℝ}
    {Φ : (ι → ℝ) → ℝ} (hf_nonneg : ∀ i x, 0 ≤ f i x) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, LocallyLipschitz (f i)) (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) :
    subdifferential (topDualPairing ℝ E).flip (fun x ↦ (Φ (fun i ↦ f i x) : EReal)) x₀ =
      {ξ : StrongDual ℝ E | ∃ (α : ι → ℝ) (xStar : ι → StrongDual ℝ E),
        α ∈ subdifferential (piDotPairing ι) (nonnegExt Φ) (fun i ↦ f i x₀) ∧ 0 ≤ α ∧
        (∀ i, xStar i ∈ subdifferential (topDualPairing ℝ E).flip (fun x ↦ (f i x : EReal)) x₀) ∧
        ξ = ∑ i, α i • xStar i} :=
  subdifferential_comp_of_monotoneOn_eq hf_nonneg hf_conv
    (fun i ↦ (hf_lip i).continuous.continuousAt) hΦ_conv hΦ_mono

end SeminormedChainRule

end ChainRule

/-! ### Regularity, global Lipschitz bounds, and coercive existence -/

section RegularityAndExistence

/-- **Convexity of monotone convex compositions.** If `f i : E → ℝ` are nonnegative and convex on
`E` and `Φ : (ι → ℝ) → ℝ` is convex and coordinatewise nondecreasing on `Set.Ici 0`, then
`x ↦ Φ (fun i ↦ f i x)` is convex on `Set.univ`. -/
theorem convexOn_comp_of_monotoneOn {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι : Type*}
    {f : ι → E → ℝ} {Φ : (ι → ℝ) → ℝ} (hf_nonneg : ∀ i x, 0 ≤ f i x)
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) :
    ConvexOn ℝ Set.univ (fun x ↦ Φ (fun i ↦ f i x)) :=
  ⟨convex_univ, fun x _ y _ _ _ ha hb hab ↦
    (hΦ_mono (fun i ↦ hf_nonneg i _)
      (fun i ↦ add_nonneg (mul_nonneg ha (hf_nonneg i x)) (mul_nonneg hb (hf_nonneg i y)))
      (fun i ↦ (hf_conv i).2 (mem_univ x) (mem_univ y) ha hb hab)).trans
      (hΦ_conv.2 (fun i ↦ hf_nonneg i x) (fun i ↦ hf_nonneg i y) ha hb hab)⟩

/-- **Local Lipschitzness of monotone convex compositions.** Under `[Finite ι]`, if each `f i` is
nonnegative and locally Lipschitz on `E` and `Φ` is convex and monotone on `Set.Ici 0`, then
`x ↦ Φ (fun i ↦ f i x)` is locally Lipschitz on `E`. -/
theorem locallyLipschitz_comp_of_monotoneOn {E : Type*} [SeminormedAddCommGroup E]
    {ι : Type*} [Finite ι] {f : ι → E → ℝ} {Φ : (ι → ℝ) → ℝ}
    (hf_nonneg : ∀ i x, 0 ≤ f i x) (hf_lip : ∀ i, LocallyLipschitz (f i))
    (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) :
    LocallyLipschitz (fun x ↦ Φ (fun i ↦ f i x)) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hΦ_ext : LocallyLipschitz (fun u ↦ Φ (posPartVec u)) :=
    locallyLipschitzOn_univ.1
      ((convexOn_comp_posPartVec hΦ_conv hΦ_mono).locallyLipschitzOn isOpen_univ)
  have hf_vec : LocallyLipschitz (fun x : E ↦ fun i : ι ↦ f i x) := fun x₀ ↦ by
    choose K U hU hK using fun i ↦ hf_lip i x₀
    refine ⟨Finset.univ.sup K, ⋂ i, U i, Filter.iInter_mem.2 hU,
      lipschitzOnWith_iff_dist_le_mul.2 fun x hx y hy ↦
        (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).2 fun i ↦
          ((lipschitzOnWith_iff_dist_le_mul.1 (hK i)) x (Set.mem_iInter.1 hx i) y
            (Set.mem_iInter.1 hy i)).trans (mul_le_mul_of_nonneg_right
              (NNReal.coe_le_coe.2 (Finset.le_sup (Finset.mem_univ i))) dist_nonneg)⟩
  have hcomp : LocallyLipschitz (fun x ↦ Φ (posPartVec (fun i ↦ f i x))) := hΦ_ext.comp hf_vec
  simpa only [fun x ↦ posPartVec_eq_self_of_nonneg (fun i ↦ hf_nonneg i x)] using hcomp

/-- **Closedness and convexity of the composite minimizer set.** Under nonnegativity, convexity,
and local Lipschitzness of `f i` with `Φ` convex and monotone on `Set.Ici 0`, the minimizer set of
`z ↦ Φ (fun i ↦ f i z)` is closed and convex. -/
theorem isClosed_and_convex_setOf_isMinOn_comp {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} [Finite ι] {f : ι → E → ℝ} {Φ : (ι → ℝ) → ℝ}
    (hf_nonneg : ∀ i x, 0 ≤ f i x) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, LocallyLipschitz (f i)) (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) :
    IsClosed {x : E | IsMinOn (fun z ↦ Φ (fun i ↦ f i z)) Set.univ x} ∧
      Convex ℝ {x : E | IsMinOn (fun z ↦ Φ (fun i ↦ f i z)) Set.univ x} := by
  let F : E → ℝ := fun z ↦ Φ (fun i ↦ f i z)
  have hset_eq : {x : E | IsMinOn F Set.univ x} =
      {x ∈ (Set.univ : Set E) | IsMinOn (fun z ↦ (F z : EReal)) Set.univ x} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, isMinOn_iff, EReal.coe_le_coe_iff]
  rw [hset_eq]
  refine ⟨isClosed_setOf_isMinOn isClosed_univ
      ((continuous_coe_real_ereal.comp (locallyLipschitz_comp_of_monotoneOn hf_nonneg hf_lip
        hΦ_conv hΦ_mono).continuous).lowerSemicontinuous.lowerSemicontinuousOn _),
    convex_setOf_isMinOn convex_univ ?_⟩
  simpa using convexOn_iff_convex_epigraph_ite.1
    (convexOn_comp_of_monotoneOn hf_nonneg hf_conv hΦ_conv hΦ_mono)

/-- **Global Lipschitz bound for composite objectives.** If `Φ` is `K₀`-Lipschitz on `Set.Ici 0`
and each `f i` is nonnegative and `K i`-Lipschitz, then `x ↦ Φ (fun i ↦ f i x)` is
`(K₀ * Finset.univ.sup K)`-Lipschitz. -/
theorem lipschitzWith_comp_of_lipschitzOnWith {E : Type*} [PseudoMetricSpace E] {ι : Type*}
    [Fintype ι] {f : ι → E → ℝ} {Φ : (ι → ℝ) → ℝ} {K₀ : ℝ≥0} {K : ι → ℝ≥0}
    (hf_nonneg : ∀ i x, 0 ≤ f i x) (hΦ_lip : LipschitzOnWith K₀ Φ (Set.Ici 0))
    (hf_lip : ∀ i, LipschitzWith (K i) (f i)) :
    LipschitzWith (K₀ * Finset.univ.sup K) (fun x ↦ Φ (fun i ↦ f i x)) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  have h1 := (lipschitzOnWith_iff_dist_le_mul.1 hΦ_lip)
    (fun i ↦ f i x) (fun i ↦ hf_nonneg i x) (fun i ↦ f i y) (fun i ↦ hf_nonneg i y)
  have h2 : dist (fun i ↦ f i x) (fun i ↦ f i y) ≤ ((Finset.univ.sup K : ℝ≥0) : ℝ) * dist x y :=
    (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).2 fun i ↦
      ((lipschitzWith_iff_dist_le_mul.1 (hf_lip i)) x y).trans (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.2 (Finset.le_sup (Finset.mem_univ i))) dist_nonneg)
  calc dist (Φ (fun i ↦ f i x)) (Φ (fun i ↦ f i y))
      ≤ (K₀ : ℝ) * dist (fun i ↦ f i x) (fun i ↦ f i y) := h1
    _ ≤ (K₀ : ℝ) * (((Finset.univ.sup K : ℝ≥0) : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg K₀)
    _ = ((K₀ * Finset.univ.sup K : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

/-- `IsNormCoercive (fun x ↦ (F x : EReal))` iff `Tendsto F (Bornology.cobounded E) atTop`. -/
theorem isNormCoercive_coe_iff_tendsto_cobounded {E : Type*} [SeminormedAddCommGroup E]
    {F : E → ℝ} :
    IsNormCoercive (fun x ↦ (F x : EReal)) ↔ Tendsto F (Bornology.cobounded E) atTop := by
  rw [isNormCoercive_iff_tendsto_cobounded, tendsto_atTop]
  refine ⟨fun h t ↦ ?_, fun h ↦ tendsto_def.2 fun s hs ↦ ?_⟩
  · filter_upwards [h (Ioi_mem_nhds (EReal.coe_lt_top t))] with x hx
    exact (EReal.coe_lt_coe_iff.1 hx).le
  · obtain ⟨t, ht⟩ := EReal.mem_nhds_top_iff.1 hs
    filter_upwards [h (t + 1)] with x hx; exact ht (EReal.coe_lt_coe_iff.2 (by linarith))

/-- **Existence and boundedness of minimizers in reflexive real normed spaces.** Under
nonnegativity, convexity, and continuity of `f i`, convexity and monotonicity of `Φ` on
`Set.Ici 0`, and norm coercivity of `Φ ∘ f`, the global minimizer set is nonempty and bounded. -/
theorem nonempty_and_isBounded_setOf_isMinOn_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {ι : Type*} [Finite ι] {f : ι → E → ℝ} {Φ : (ι → ℝ) → ℝ}
    (hf_nonneg : ∀ i x, 0 ≤ f i x) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_cont : ∀ i, Continuous (f i)) (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    (hcoerc : IsNormCoercive (fun x ↦ (Φ (fun i ↦ f i x) : EReal))) :
    {x : E | IsMinOn (fun z ↦ Φ (fun i ↦ f i z)) Set.univ x}.Nonempty ∧
      Bornology.IsBounded {x : E | IsMinOn (fun z ↦ Φ (fun i ↦ f i z)) Set.univ x} := by
  have : Fintype ι := Fintype.ofFinite ι
  let F : E → ℝ := fun z ↦ Φ (fun i ↦ f i z)
  let φ : E → EReal := fun z ↦ (F z : EReal)
  have hF_cont : Continuous F := by
    have hcomp : Continuous (fun z ↦ Φ (posPartVec (fun i ↦ f i z))) :=
      (continuousOn_univ.1 ((convexOn_comp_posPartVec hΦ_conv hΦ_mono).continuousOn
        isOpen_univ)).comp (continuous_pi hf_cont)
    simpa only [F, fun z ↦ posPartVec_eq_self_of_nonneg (fun i ↦ hf_nonneg i z)] using hcomp
  have hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2} := by
    simpa [φ] using convexOn_iff_convex_epigraph_ite.1
      (convexOn_comp_of_monotoneOn hf_nonneg hf_conv hΦ_conv hΦ_mono)
  have hφ_lsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp hF_cont).lowerSemicontinuous
  have hset_eq : {x : E | IsMinOn F Set.univ x} =
      {x ∈ (Set.univ : Set E) | IsMinOn φ Set.univ x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, isMinOn_iff, φ, EReal.coe_le_coe_iff]
  obtain ⟨x₀, -, hx₀_min, -⟩ := exists_isMinOn_of_convex_epigraph hE ⟨0, mem_univ 0⟩
    isClosed_univ convex_univ hφ_conv hφ_lsc (Or.inr (isNormCoerciveOn_univ.2 hcoerc))
  rw [hset_eq]
  exact ⟨⟨x₀, mem_univ x₀, hx₀_min⟩,
    (isCompact_toWeakSpace_setOf_isMinOn hE isClosed_univ convex_univ hφ_conv hφ_lsc
      (Or.inr ⟨isNormCoerciveOn_univ.2 hcoerc, ⟨0, mem_univ 0, EReal.coe_ne_top _⟩,
        fun _ _ ↦ EReal.coe_ne_bot _⟩)).1⟩

end RegularityAndExistence

/-! ### Dual optimality and Burke–Ferris / Hieu–Cuong solution-set characterization -/

section OptimalityAndSolutionSet

/-- **Dual optimality condition for monotone convex compositions.** On a real TVS `E`, under
nonnegativity, convexity, and continuity at `x₀` of `f i` together with convexity and monotonicity
of `Φ` on `Set.Ici 0`, `x₀` minimizes `x ↦ Φ (fun i ↦ f i x)` iff there exist
`α ∈ ∂(nonnegExt Φ)(f x₀)` with `0 ≤ α` and `xStar i ∈ ∂(f i)(x₀)` with `∑ i, α i • xStar i = 0`. -/
theorem isMinOn_comp_iff_exists_subdifferential {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {ι : Type*} [Fintype ι]
    {x₀ : E} {f : ι → E → ℝ} {Φ : (ι → ℝ) → ℝ} (hf_nonneg : ∀ i x, 0 ≤ f i x)
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hf_cont : ∀ i, ContinuousAt (f i) x₀)
    (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) :
    IsMinOn (fun x ↦ Φ (fun i ↦ f i x)) Set.univ x₀ ↔
      ∃ (α : ι → ℝ) (xStar : ι → StrongDual ℝ E),
        α ∈ subdifferential (piDotPairing ι) (nonnegExt Φ) (fun i ↦ f i x₀) ∧ 0 ≤ α ∧
        (∀ i, xStar i ∈ subdifferential (topDualPairing ℝ E).flip (fun x ↦ (f i x : EReal)) x₀) ∧
        ∑ i, α i • xStar i = 0 := by
  have hmin_iff : IsMinOn (fun x ↦ Φ (fun i ↦ f i x)) Set.univ x₀ ↔
      (0 : StrongDual ℝ E) ∈ subdifferential (topDualPairing ℝ E).flip
        (fun x ↦ (Φ (fun i ↦ f i x) : EReal)) x₀ := by
    rw [mem_subdifferential_coe_iff, isMinOn_iff]; simp [LinearMap.flip_apply]
  rw [hmin_iff, subdifferential_comp_of_monotoneOn_eq hf_nonneg hf_conv hf_cont hΦ_conv hΦ_mono]
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ eq_comm

/-- **Burke–Ferris / Hieu–Cuong solution-set characterization.** Given a global minimizer `x₀` of
`z ↦ Φ (fun i ↦ f i z)` with dual optimality witness `(α, xStar)` at `x₀`, the minimizer set is
`{x | (∀ i, 0 < α i → xStar i ∈ ∂(f i)(x)) ∧ α ∈ ∂(nonnegExt Φ)(f x)}`. -/
theorem setOf_isMinOn_comp_eq {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [Fintype ι] {x₀ : E} {f : ι → E → ℝ} {Φ : (ι → ℝ) → ℝ}
    {α : ι → ℝ} {xStar : ι → StrongDual ℝ E} (hf_nonneg : ∀ i x, 0 ≤ f i x)
    (hmin : IsMinOn (fun z ↦ Φ (fun i ↦ f i z)) Set.univ x₀)
    (hα : α ∈ subdifferential (piDotPairing ι) (nonnegExt Φ) (fun i ↦ f i x₀))
    (hα_nonneg : 0 ≤ α)
    (hxStar : ∀ i, xStar i ∈ subdifferential (topDualPairing ℝ E).flip
      (fun z ↦ (f i z : EReal)) x₀)
    (hsum : ∑ i, α i • xStar i = 0) :
    {x : E | IsMinOn (fun z ↦ Φ (fun i ↦ f i z)) Set.univ x} =
      {x : E | (∀ i, 0 < α i → xStar i ∈ subdifferential (topDualPairing ℝ E).flip
          (fun z ↦ (f i z : EReal)) x) ∧
        α ∈ subdifferential (piDotPairing ι) (nonnegExt Φ) (fun i ↦ f i x)} := by
  have hsum_eval (v : E) : ∑ i, α i * xStar i v = 0 := by
    simpa only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, zero_apply] using
      DFunLike.congr_fun hsum v
  ext x; simp only [Set.mem_ofPred_eq]; constructor
  · intro hx_min
    have hval_eq := le_antisymm (hx_min (mem_univ x₀)) (hmin (mem_univ x))
    have hΦ_ineq : ∑ i, α i * (f i x - f i x₀) ≤ 0 := by
      have h1 := (mem_subdifferential_nonnegExt_iff.1 hα).2 (fun i ↦ f i x) (fun i ↦ hf_nonneg i x)
      linarith
    have hterm_nn (i : ι) : 0 ≤ α i * (f i x - f i x₀ - xStar i (x - x₀)) := by
      have hfi := (mem_subdifferential_coe_iff (topDualPairing ℝ E).flip (f i)).1 (hxStar i) x
      simp only [LinearMap.flip_apply, topDualPairing_apply] at hfi
      exact mul_nonneg (hα_nonneg i) (by linarith)
    have hsum_terms :
        ∑ i, α i * (f i x - f i x₀ - xStar i (x - x₀)) = ∑ i, α i * (f i x - f i x₀) := by
      rw [show (∑ i, α i * (f i x - f i x₀ - xStar i (x - x₀))) =
        (∑ i, α i * (f i x - f i x₀)) - ∑ i, α i * xStar i (x - x₀) by
          simp [mul_sub, Finset.sum_sub_distrib], hsum_eval, sub_zero]
    have hsum0 := le_antisymm (hsum_terms ▸ hΦ_ineq) (Finset.sum_nonneg fun i _ ↦ hterm_nn i)
    have hdot0 : ∑ i, α i * (f i x - f i x₀) = 0 := hsum_terms.symm.trans hsum0
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nn i).1 hsum0
    refine ⟨fun i hαi ↦ ?_,
      mem_subdifferential_nonnegExt_iff.2 ⟨fun i ↦ hf_nonneg i x, fun y hy ↦ ?_⟩⟩
    · have hdiff := (mul_eq_zero.1 (hterm0 i (Finset.mem_univ i))).resolve_left hαi.ne'
      rw [mem_subdifferential_coe_iff]; intro u
      have hfu := (mem_subdifferential_coe_iff (topDualPairing ℝ E).flip (f i)).1 (hxStar i) u
      simp only [LinearMap.flip_apply, topDualPairing_apply] at hfu ⊢
      have hsplit : xStar i (u - x) = xStar i (u - x₀) - xStar i (x - x₀) := by
        rw [← map_sub]; congr 1; abel
      linarith
    · have h1 := (mem_subdifferential_nonnegExt_iff.1 hα).2 y hy
      have hsplit : ∑ i, α i * (y i - f i x₀) =
          (∑ i, α i * (y i - f i x)) + ∑ i, α i * (f i x - f i x₀) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
  · rintro ⟨hx_sub, hα_x⟩
    have hterm_eq (i : ι) : α i * (f i x - f i x₀) = α i * xStar i (x - x₀) := by
      rcases (hα_nonneg i).eq_or_lt with hαi0 | hαi_pos
      · simp [← hαi0]
      · have h1 := (mem_subdifferential_coe_iff (topDualPairing ℝ E).flip (f i)).1 (hxStar i) x
        have h2 := (mem_subdifferential_coe_iff (topDualPairing ℝ E).flip (f i)).1
          (hx_sub i hαi_pos) x₀
        simp only [LinearMap.flip_apply, topDualPairing_apply] at h1 h2
        have hneg : xStar i (x₀ - x) = -xStar i (x - x₀) := by rw [← map_neg, neg_sub]
        rw [show f i x - f i x₀ = xStar i (x - x₀) by linarith]
    have hdot0 : ∑ i, α i * (f i x₀ - f i x) = 0 := by
      have h1 : ∑ i, α i * (f i x - f i x₀) = 0 :=
        (Finset.sum_congr rfl fun i _ ↦ hterm_eq i).trans (hsum_eval (x - x₀))
      have h2 : ∑ i, α i * (f i x₀ - f i x) = -(∑ i, α i * (f i x - f i x₀)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hle : Φ (fun i ↦ f i x) ≤ Φ (fun i ↦ f i x₀) := by
      have h := (mem_subdifferential_nonnegExt_iff.1 hα_x).2 (fun i ↦ f i x₀)
        (fun i ↦ hf_nonneg i x₀)
      linarith
    exact isMinOn_iff.2 fun z hz ↦ hle.trans (isMinOn_iff.1 hmin z hz)

end OptimalityAndSolutionSet

/-! ### Examples and sharpness -/

section Witnesses

private lemma convexOn_abs_add_const (c : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x + c|) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    change |a * x + b * y + c| ≤ a * |x + c| + b * |y + c|
    rw [show a * x + b * y + c = a * (x + c) + b * (y + c) by linear_combination -c * hab]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])⟩

/-- **Worked example for dual optimality and solution-set characterization.** On `ℝ` with
`f 0 x = |x + 1|`, `f 1 x = |x - 1|`, and `Φ u = u 0 + u 1`, the solution set recovered via
`setOf_isMinOn_comp_eq` is the nontrivial interval `Set.Icc (-1) 1`. -/
theorem setOf_isMinOn_abs_add_one_add_abs_sub_one_eq_Icc :
    let f : Fin 2 → ℝ → ℝ := ![fun x ↦ |x + 1|, fun x ↦ |x - 1|]
    let Φ : (Fin 2 → ℝ) → ℝ := fun u ↦ u 0 + u 1
    {x : ℝ | IsMinOn (fun z ↦ Φ (fun i ↦ f i z)) Set.univ x} = Set.Icc (-1 : ℝ) 1 ∧
      {x : ℝ | IsMinOn (fun z ↦ Φ (fun i ↦ f i z)) Set.univ x}.Nontrivial := by
  intro f Φ
  have hf_nn : ∀ i x, 0 ≤ f i x := fun i x ↦ by fin_cases i <;> exact abs_nonneg _
  have hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i) := fun i ↦ by
    fin_cases i
    · exact convexOn_abs_add_const 1
    · change ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x - 1|)
      simpa only [sub_eq_add_neg] using convexOn_abs_add_const (-1)
  have hf_cont : ∀ i, ContinuousAt (f i) 0 := fun i ↦ by
    fin_cases i <;> exact (continuous_abs.comp (by fun_prop)).continuousAt
  have hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ := ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith⟩
  have hΦ_mono : MonotoneOn Φ (Set.Ici 0) := fun _ _ _ _ huv ↦ add_le_add (huv 0) (huv 1)
  let α : Fin 2 → ℝ := fun _ ↦ 1
  let xStar : Fin 2 → StrongDual ℝ ℝ := ![ContinuousLinearMap.id ℝ ℝ, -ContinuousLinearMap.id ℝ ℝ]
  have hα_mem (x : ℝ) : α ∈ subdifferential (piDotPairing (Fin 2)) (nonnegExt Φ) (fun i ↦ f i x) :=
    mem_subdifferential_nonnegExt_iff.2 ⟨fun i ↦ hf_nn i x, fun _ _ ↦ by
      simp only [Φ, α, Fin.sum_univ_two, one_mul]; linarith⟩
  have hxStar_mem {x : ℝ} (hlo : -1 ≤ x) (hhi : x ≤ 1) (i : Fin 2) :
      xStar i ∈ subdifferential (topDualPairing ℝ ℝ).flip (fun z ↦ (f i z : EReal)) x := by
    rw [mem_subdifferential_coe_iff]; intro z; fin_cases i
    · change |x + 1| + (z - x) ≤ |z + 1|
      rw [abs_of_nonneg (by linarith)]; linarith [le_abs_self (z + 1)]
    · change |x - 1| + -(z - x) ≤ |z - 1|
      rw [abs_of_nonpos (by linarith)]; linarith [neg_le_abs (z - 1)]
  have hxStar0 := hxStar_mem (x := 0) (by norm_num) (by norm_num)
  have hsum : ∑ i, α i • xStar i = 0 :=
    ContinuousLinearMap.ext fun _ ↦ by simp [α, xStar, Fin.sum_univ_two]
  have hmin0 : IsMinOn (fun z ↦ Φ (fun i ↦ f i z)) Set.univ 0 :=
    (isMinOn_comp_iff_exists_subdifferential hf_nn hf_conv hf_cont hΦ_conv hΦ_mono).2
      ⟨α, xStar, hα_mem 0, fun _ ↦ zero_le_one, hxStar0, hsum⟩
  have hset : {x : ℝ | IsMinOn (fun z ↦ Φ (fun i ↦ f i z)) Set.univ x} = Set.Icc (-1 : ℝ) 1 := by
    rw [setOf_isMinOn_comp_eq hf_nn hmin0 (hα_mem 0) (fun _ ↦ zero_le_one) hxStar0 hsum]
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Icc, hα_mem x, and_true]; constructor
    · intro hx
      have h0 := (mem_subdifferential_coe_iff (topDualPairing ℝ ℝ).flip (f 0)).1
        (hx 0 zero_lt_one) (-1)
      have h1 := (mem_subdifferential_coe_iff (topDualPairing ℝ ℝ).flip (f 1)).1
        (hx 1 zero_lt_one) 1
      change |x + 1| + (-1 - x) ≤ |-1 + 1| at h0; change |x - 1| + -(1 - x) ≤ |1 - 1| at h1
      simp only [neg_add_cancel, sub_self, abs_zero] at h0 h1
      exact ⟨by linarith [neg_le_abs (x + 1)], by linarith [le_abs_self (x - 1)]⟩
    · rintro ⟨hlo, hhi⟩ i _; exact hxStar_mem hlo hhi i
  exact ⟨hset, hset ▸ ⟨-1, ⟨le_rfl, by norm_num⟩, 1, ⟨by norm_num, le_rfl⟩, by norm_num⟩⟩

/-- **Sharpness witness for coordinatewise monotonicity.** Taking `f 0 x = |x|` and `Φ u = -u 0`
on `Fin 1 → ℝ`, `f` is nonnegative and convex and `Φ` is convex on `Set.Ici 0`, yet `Φ` is not
monotone on `Set.Ici 0` and `x ↦ -|x|` is not convex on `ℝ`. -/
theorem exists_not_monotoneOn_not_convexOn_comp :
    ∃ (f : Fin 1 → ℝ → ℝ) (Φ : (Fin 1 → ℝ) → ℝ),
      (∀ i x, 0 ≤ f i x) ∧ (∀ i, ConvexOn ℝ Set.univ (f i)) ∧ ConvexOn ℝ (Set.Ici 0) Φ ∧
      ¬ MonotoneOn Φ (Set.Ici 0) ∧ ¬ ConvexOn ℝ Set.univ (fun x ↦ Φ (fun i ↦ f i x)) := by
  refine ⟨fun _ x ↦ |x|, fun u ↦ -u 0, fun _ x ↦ abs_nonneg x,
    fun _ ↦ by simpa only [add_zero] using convexOn_abs_add_const 0,
    ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                                              linarith⟩,
    fun hmono ↦ ?_, fun hconv ↦ ?_⟩
  · have hle := hmono (Set.mem_Ici.2 (le_rfl : (0 : Fin 1 → ℝ) ≤ 0))
      (show (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ Set.Ici 0 from fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
    norm_num at hle
  · have hmid := hconv.2 (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num at hmid

end Witnesses

end TauCeti
end
end
