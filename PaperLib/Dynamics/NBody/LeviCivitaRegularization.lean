module

public import PaperLib.Dynamics.NBody.RestrictedThreeBody
public import PaperLib.Dynamics.NBody.LeviCivitaMap

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Levi-Civita Regularization of Planar Restricted Three-Body and Hill Systems

Planar Levi-Civita regularization around the first primary $P_1(\mu) = (\mu, 0)$ in the circular
restricted three-body problem (RTBP) and around the origin in Hill's lunar problem: regularized
energies and Fréchet force gradients, adjoint pullback of synodic potential gradients, energy
conservation, dihedral reflection-reversal symmetries, and Hill-region confinement.

## Main declarations

- `Dynamics.rtbpLeviCivitaR2Sq`, `Dynamics.rtbpLeviCivitaR2`, `Dynamics.rtbpLeviCivitaEnergy`,
  `Dynamics.rtbpLeviCivitaForce`, `Dynamics.hasFDerivAt_four_mul_rtbpLeviCivitaEnergy`,
  `Dynamics.rtbpLeviCivitaForce_eq_potentialGrad`, `Dynamics.IsRTBPLeviCivitaSolutionOn`,
  `Dynamics.isRTBPLeviCivitaSolutionOn_of_energy_at_point`,
  `Dynamics.IsRTBPLeviCivitaSolutionOn.neg`,
  `Dynamics.IsRTBPLeviCivitaSolutionOn.planarReflX_time_rev`,
  `Dynamics.IsRTBPLeviCivitaSolutionOn.planarReflY_time_rev`,
  `Dynamics.IsRTBPLeviCivitaSolutionOn.norm_lt_of_jacobi_ge`,
  `Dynamics.IsRTBPLeviCivitaSolutionOn.norm_lt_inv_sqrt_two_of_eq_zero`,
  `Dynamics.IsRTBPLeviCivitaSolutionOn.norm_lt_inv_sqrt_two`: regularized planar RTBP around
  $P_1(\mu)$, Fréchet force gradient, energy conservation, symmetries, and Hill confinement.
- `Dynamics.hillLeviCivitaEnergy`, `Dynamics.hillLeviCivitaForce`,
  `Dynamics.hasFDerivAt_four_mul_hillLeviCivitaEnergy`,
  `Dynamics.hillLeviCivitaForce_eq_potentialGrad`, `Dynamics.IsHillLeviCivitaSolutionOn`,
  `Dynamics.isHillLeviCivitaSolutionOn_of_energy_at_point`,
  `Dynamics.IsHillLeviCivitaSolutionOn.neg`,
  `Dynamics.IsHillLeviCivitaSolutionOn.planarReflX_time_rev`,
  `Dynamics.IsHillLeviCivitaSolutionOn.planarReflY_time_rev`,
  `Dynamics.IsHillLeviCivitaSolutionOn.planarSwap_time_rev`,
  `Dynamics.IsHillLeviCivitaSolutionOn.norm_lt_inv_sqrt_two`: globally nonsingular regularized Hill
  system, symmetries (including diagonal swap time-reversal), and Hill confinement.

## References

* Tere M-Seara, Mercè Ollé, Óscar Rodríguez, Jaume Soler, *Generalised analytical results on
  $n$-ejection-collision orbits in the RTBP. Analysis of bifurcations*, arXiv:2203.02950 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter Set Topology
open scoped RealInnerProductSpace

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

section PrivateHelpers

private lemma inner_coords (q v : E₂) : ⟪q, v⟫ = q 0 * v 0 + q 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma eq_of_innerSL_eq {u v : E₂} (h : (innerSL ℝ u : E₂ →L[ℝ] ℝ) = innerSL ℝ v) :
    u = v := by
  have hv : ⟪u - v, u - v⟫ = 0 := by
    have h1 := ContinuousLinearMap.ext_iff.mp h (u - v)
    simp only [innerSL_apply_apply] at h1; rw [inner_sub_left, h1, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hv)

private lemma hasFDerivAt_coord0 (w : E₂) :
    HasFDerivAt (fun y : E₂ ↦ y 0) (innerSL ℝ (planarVec 1 0)) w :=
  (innerSL ℝ (planarVec 1 0)).hasFDerivAt.congr_of_eventuallyEq
    (.of_forall fun y ↦ by simp [inner_coords])

private lemma hasFDerivAt_coord1 (w : E₂) :
    HasFDerivAt (fun y : E₂ ↦ y 1) (innerSL ℝ (planarVec 0 1)) w :=
  (innerSL ℝ (planarVec 0 1)).hasFDerivAt.congr_of_eventuallyEq
    (.of_forall fun y ↦ by simp [inner_coords])

private noncomputable def lcCLM (w : E₂) : E₂ →L[ℝ] E₂ :=
  (innerSL ℝ (planarVec (2 * w 0) (-2 * w 1))).smulRight (planarVec 1 0) +
    (innerSL ℝ (planarVec (2 * w 1) (2 * w 0))).smulRight (planarVec 0 1)

private lemma lcCLM_apply (w dw : E₂) : lcCLM w dw = leviCivitaDeriv w dw :=
  planarVec_ext (by simp [lcCLM, inner_coords]; ring) (by simp [lcCLM, inner_coords]; ring)

private lemma hasFDerivAt_leviCivitaSq (w : E₂) : HasFDerivAt leviCivitaSq (lcCLM w) w := by
  have h0 := ((hasFDerivAt_coord0 w).pow 2).sub ((hasFDerivAt_coord1 w).pow 2)
  have h1 := ((hasFDerivAt_coord0 w).const_mul 2).mul (hasFDerivAt_coord1 w)
  refine ((h0.smul_const (planarVec 1 0)).add (h1.smul_const (planarVec 0 1))).congr_of_eventuallyEq
    (.of_forall fun y ↦ planarVec_ext (by simp) (by simp)) |>.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ planarVec_ext ?_ ?_ <;>
    simp [lcCLM, inner_coords] <;> ring

private noncomputable def planarCLM_isom (a b c d : ℝ) : E₂ →L[ℝ] E₂ :=
  (innerSL ℝ (planarVec a b)).smulRight (planarVec 1 0) +
    (innerSL ℝ (planarVec c d)).smulRight (planarVec 0 1)

private lemma planarCLM_isom_apply (a b c d : ℝ) (v : E₂) :
    planarCLM_isom a b c d v = planarVec (a * v 0 + b * v 1) (c * v 0 + d * v 1) :=
  planarVec_ext (by simp [planarCLM_isom, inner_coords]) (by simp [planarCLM_isom, inner_coords])

private lemma const_of_derivWithin_zero {S : Set ℝ} (hS : Convex ℝ S) {f : ℝ → ℝ}
    (hf : ∀ u ∈ S, HasDerivWithinAt f 0 S u) {t s : ℝ} (ht : t ∈ S) (hs : s ∈ S) : f t = f s :=
  sub_eq_zero.mp <| norm_le_zero_iff.mp <| by
    simpa using hS.norm_image_sub_le_of_norm_hasDerivWithin_le hf (C := 0) (fun _ _ ↦ by simp) hs ht

private lemma reg_energy_congr {E : E₂ → ℝ} {F : E₂ → E₂} {S : Set ℝ} (hS : Convex ℝ S)
    {w w' : ℝ → E₂} (hdF : ∀ s ∈ S, HasFDerivAt (fun y ↦ 4 * E y) (innerSL ℝ (F (w s))) (w s))
    (hdw : ∀ s ∈ S, HasDerivWithinAt w (w' s) S s)
    (hdw' : ∀ s ∈ S, HasDerivWithinAt w' (F (w s) - (8 * ‖w s‖ ^ 2) • planarJ (w' s)) S s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ S) (hen₀ : ‖w' s₀‖ ^ 2 = 8 * E (w s₀)) {s : ℝ} (hs : s ∈ S) :
    ‖w' s‖ ^ 2 = 8 * E (w s) := by
  have hd0 : ∀ u ∈ S, HasDerivWithinAt (fun τ ↦ 8 * E (w τ) - ‖w' τ‖ ^ 2) 0 S u := fun u hu ↦ by
    have hp : HasDerivWithinAt (fun τ ↦ 4 * E (w τ)) ⟪F (w u), w' u⟫ S u := by
      simpa [Function.comp_def] using (hdF u hu).comp_hasDerivWithinAt u (hdw u hu)
    have hp2 : HasDerivWithinAt (fun τ ↦ 8 * E (w τ)) (2 * ⟪F (w u), w' u⟫) S u :=
      (hp.const_mul 2).congr_of_eventuallyEq (.of_forall fun τ ↦ by dsimp only; ring) (by ring)
    have hk : HasDerivWithinAt (fun τ ↦ ‖w' τ‖ ^ 2)
        (2 * ⟪w' u, F (w u) - (8 * ‖w u‖ ^ 2) • planarJ (w' u)⟫) S u :=
      ((hasStrictFDerivAt_norm_sq (w' u)).hasFDerivAt.comp_hasDerivWithinAt u (hdw' u hu))
        |>.congr_deriv (by simp [nsmul_eq_mul])
    refine (hp2.sub hk).congr_deriv ?_
    rw [inner_sub_right, real_inner_smul_right, inner_self_planarJ, mul_zero, sub_zero,
      real_inner_comm (w' u), sub_self]
  linarith [const_of_derivWithin_zero hS hd0 hs hs₀]

private lemma reg_refl_time_rev (L : E₂ →L[ℝ] E₂) (E : E₂ → ℝ) (F : E₂ → E₂)
    (hL_norm : ∀ v, ‖L v‖ = ‖v‖) (hE : ∀ x, E (L x) = E x) (hF : ∀ x, F (L x) = L (F x))
    (hJ : ∀ v, L (planarJ v) = -planarJ (L v)) {S : Set ℝ} {w w' : ℝ → E₂}
    (hdw : ∀ s ∈ S, HasDerivWithinAt w (w' s) S s)
    (hdw' : ∀ s ∈ S, HasDerivWithinAt w' (F (w s) - (8 * ‖w s‖ ^ 2) • planarJ (w' s)) S s)
    (hen : ∀ s ∈ S, ‖w' s‖ ^ 2 = 8 * E (w s)) (s₀ : ℝ) :
    ∃ v' : ℝ → E₂,
      (∀ s ∈ {u | s₀ - u ∈ S},
        HasDerivWithinAt (fun u ↦ L (w (s₀ - u))) (v' s) {u | s₀ - u ∈ S} s) ∧
      (∀ s ∈ {u | s₀ - u ∈ S}, HasDerivWithinAt v'
        (F (L (w (s₀ - s))) - (8 * ‖L (w (s₀ - s))‖ ^ 2) • planarJ (v' s)) {u | s₀ - u ∈ S} s) ∧
      (∀ s ∈ {u | s₀ - u ∈ S}, ‖v' s‖ ^ 2 = 8 * E (L (w (s₀ - s)))) := by
  let S' : Set ℝ := {u | s₀ - u ∈ S}
  have hφ : ∀ s : ℝ, HasDerivWithinAt (fun u ↦ s₀ - u) (-1) S' s := fun s ↦
    (((hasDerivAt_const s s₀).sub (hasDerivAt_id s)).congr_deriv (by ring)).hasDerivWithinAt
  refine ⟨fun s ↦ -L (w' (s₀ - s)), fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · exact (L.hasFDerivAt.comp_hasDerivWithinAt s ((hdw (s₀ - s) hs).scomp s (hφ s)
      (fun _ hu ↦ hu))).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl) rfl |>.congr_deriv (by simp)
  · refine ((-L).hasFDerivAt.comp_hasDerivWithinAt s ((hdw' (s₀ - s) hs).scomp s (hφ s)
      (fun _ hu ↦ hu))).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl) rfl |>.congr_deriv ?_
    rw [neg_apply, neg_smul, one_smul, map_neg, neg_neg, map_sub, map_smul, hF, hJ, hL_norm,
      planarJ_neg, smul_neg]
  · rw [norm_neg, hL_norm, hE, hen (s₀ - s) hs]

private lemma reg_norm_lt_barrier {E : E₂ → ℝ} {S : Set ℝ} {w : ℝ → E₂} {R : ℝ}
    (hS : IsPreconnected S) (hw_cont : ContinuousOn w S) (hen_nn : ∀ s ∈ S, 0 ≤ E (w s))
    (hbar : ∀ y : E₂, ‖y‖ = R → E y < 0) {s₀ : ℝ} (hs₀ : s₀ ∈ S) (h0 : ‖w s₀‖ < R)
    {s : ℝ} (hs : s ∈ S) : ‖w s‖ < R := by
  by_contra! hge
  rcases hS.intermediate_value hs₀ hs hw_cont.norm ⟨h0.le, hge⟩ with ⟨u, huS, huR⟩
  linarith [hen_nn u huS, hbar (w u) huR]

end PrivateHelpers

/-! ### 1. Regularized Planar RTBP around $P_1(\mu)$ -/

/-- Squared distance $\|P_1(\mu) + \mathcal{L}(w) - P_2(\mu)\|^2$ in Levi-Civita coordinates. -/
def rtbpLeviCivitaR2Sq (w : E₂) : ℝ := (1 + w 0 ^ 2 - w 1 ^ 2) ^ 2 + 4 * w 0 ^ 2 * w 1 ^ 2

lemma rtbpLeviCivitaR2Sq_def (w : E₂) :
    rtbpLeviCivitaR2Sq w = (1 + w 0 ^ 2 - w 1 ^ 2) ^ 2 + 4 * w 0 ^ 2 * w 1 ^ 2 := by rfl

@[simp, grind =] lemma rtbpLeviCivitaR2Sq_zero : rtbpLeviCivitaR2Sq 0 = 1 := by
  simp [rtbpLeviCivitaR2Sq_def]

@[simp, grind =] lemma rtbpLeviCivitaR2Sq_neg (w : E₂) :
    rtbpLeviCivitaR2Sq (-w) = rtbpLeviCivitaR2Sq w := by simp [rtbpLeviCivitaR2Sq_def]

@[simp, grind =] lemma rtbpLeviCivitaR2Sq_planarReflX (w : E₂) :
    rtbpLeviCivitaR2Sq (planarReflX w) = rtbpLeviCivitaR2Sq w := by simp [rtbpLeviCivitaR2Sq_def]

@[simp, grind =] lemma rtbpLeviCivitaR2Sq_planarReflY (w : E₂) :
    rtbpLeviCivitaR2Sq (planarReflY w) = rtbpLeviCivitaR2Sq w := by simp [rtbpLeviCivitaR2Sq_def]

/-- Norm-squared representation `rtbpLeviCivitaR2Sq w = ‖planarVec 1 0 + leviCivitaSq w‖ ^ 2`. -/
theorem rtbpLeviCivitaR2Sq_eq_norm_sq (w : E₂) :
    rtbpLeviCivitaR2Sq w = ‖planarVec 1 0 + leviCivitaSq w‖ ^ 2 := by
  rw [rtbpLeviCivitaR2Sq_def, norm_sq_eq_coords]; simp; ring

theorem rtbpLeviCivitaR2Sq_nonneg (w : E₂) : 0 ≤ rtbpLeviCivitaR2Sq w := by
  rw [rtbpLeviCivitaR2Sq_eq_norm_sq]; positivity

private lemma rtbpLeviCivitaR2Sq_eq_radial_diff (w : E₂) :
    rtbpLeviCivitaR2Sq w = (1 - ‖w‖ ^ 2) ^ 2 + 4 * w 0 ^ 2 := by
  rw [rtbpLeviCivitaR2Sq_def, norm_sq_eq_coords]; ring

/-- Zero locus of `rtbpLeviCivitaR2Sq`: preimages $(0, \pm 1)$ of $P_2(\mu)$. -/
theorem rtbpLeviCivitaR2Sq_eq_zero_iff (w : E₂) :
    rtbpLeviCivitaR2Sq w = 0 ↔ w = planarVec 0 1 ∨ w = planarVec 0 (-1) := by
  rw [rtbpLeviCivitaR2Sq_eq_radial_diff]
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  have hw0 : w 0 = 0 := by nlinarith [sq_nonneg (1 - ‖w‖ ^ 2), sq_nonneg (w 0)]
  have hn1 : ‖w‖ ^ 2 = 1 := by nlinarith [sq_nonneg (1 - ‖w‖ ^ 2), sq_nonneg (w 0)]
  rw [norm_sq_eq_coords, hw0] at hn1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show w 1 ^ 2 = 1 ^ 2 by linarith) with h1 | h1
  · exact Or.inl (planarVec_ext (by simp [hw0]) (by simp [h1]))
  · exact Or.inr (planarVec_ext (by simp [hw0]) (by simp [h1]))

/-- Positivity of `rtbpLeviCivitaR2Sq` on the open unit disk `‖w‖ < 1`. -/
theorem rtbpLeviCivitaR2Sq_pos_of_norm_lt_one {w : E₂} (hw : ‖w‖ < 1) :
    0 < rtbpLeviCivitaR2Sq w := by
  rw [rtbpLeviCivitaR2Sq_eq_radial_diff]
  have h1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  positivity

/-- Euclidean distance $\|P_1(\mu) + \mathcal{L}(w) - P_2(\mu)\|$ to the second primary. -/
noncomputable def rtbpLeviCivitaR2 (w : E₂) : ℝ := √(rtbpLeviCivitaR2Sq w)

lemma rtbpLeviCivitaR2_def (w : E₂) : rtbpLeviCivitaR2 w = √(rtbpLeviCivitaR2Sq w) := by rfl

@[simp, grind =] lemma rtbpLeviCivitaR2_zero : rtbpLeviCivitaR2 0 = 1 := by
  simp [rtbpLeviCivitaR2_def]

lemma rtbpLeviCivitaR2_nonneg (w : E₂) : 0 ≤ rtbpLeviCivitaR2 w := Real.sqrt_nonneg _

@[simp, grind =] lemma rtbpLeviCivitaR2_neg (w : E₂) :
    rtbpLeviCivitaR2 (-w) = rtbpLeviCivitaR2 w := by simp [rtbpLeviCivitaR2_def]

@[simp, grind =] lemma rtbpLeviCivitaR2_planarReflX (w : E₂) :
    rtbpLeviCivitaR2 (planarReflX w) = rtbpLeviCivitaR2 w := by simp [rtbpLeviCivitaR2_def]

@[simp, grind =] lemma rtbpLeviCivitaR2_planarReflY (w : E₂) :
    rtbpLeviCivitaR2 (planarReflY w) = rtbpLeviCivitaR2 w := by simp [rtbpLeviCivitaR2_def]

/-- Norm identity `rtbpLeviCivitaR2 w = ‖planarVec 1 0 + leviCivitaSq w‖`. -/
theorem rtbpLeviCivitaR2_eq_norm (w : E₂) :
    rtbpLeviCivitaR2 w = ‖planarVec 1 0 + leviCivitaSq w‖ := by
  rw [rtbpLeviCivitaR2_def, rtbpLeviCivitaR2Sq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Synodic primary-distance identity for `rtbpLeviCivitaR2`. -/
theorem rtbpLeviCivitaR2_eq_dist_primary2 (μ : ℝ) (w : E₂) :
    rtbpLeviCivitaR2 w = ‖(rtbpPrimary1 μ + leviCivitaSq w) - rtbpPrimary2 μ‖ := by
  rw [rtbpLeviCivitaR2_eq_norm]; congr 1
  exact planarVec_ext (by simp [rtbpPrimary1_def, rtbpPrimary2_def]; ring)
    (by simp [rtbpPrimary1_def, rtbpPrimary2_def])

theorem rtbpLeviCivitaR2_pos_of_norm_lt_one {w : E₂} (hw : ‖w‖ < 1) : 0 < rtbpLeviCivitaR2 w :=
  Real.sqrt_pos.mpr (rtbpLeviCivitaR2Sq_pos_of_norm_lt_one hw)

/-- Regularized RTBP energy $W_{\mu, C}(w)$, smooth across collision $w = 0$. -/
noncomputable def rtbpLeviCivitaEnergy (μ C : ℝ) (w : E₂) : ℝ :=
  (1 / 2) * ‖w‖ ^ 2 * ((1 - μ) * ‖w‖ ^ 4 + μ * rtbpLeviCivitaR2Sq w) + (1 - μ) +
    μ * ‖w‖ ^ 2 / rtbpLeviCivitaR2 w - (C / 2) * ‖w‖ ^ 2

lemma rtbpLeviCivitaEnergy_def (μ C : ℝ) (w : E₂) :
    rtbpLeviCivitaEnergy μ C w =
      (1 / 2) * ‖w‖ ^ 2 * ((1 - μ) * ‖w‖ ^ 4 + μ * rtbpLeviCivitaR2Sq w) + (1 - μ) +
        μ * ‖w‖ ^ 2 / rtbpLeviCivitaR2 w - (C / 2) * ‖w‖ ^ 2 := by rfl

@[simp, grind =] theorem rtbpLeviCivitaEnergy_zero (μ C : ℝ) :
    rtbpLeviCivitaEnergy μ C 0 = 1 - μ := by simp [rtbpLeviCivitaEnergy_def]

@[simp, grind =] lemma rtbpLeviCivitaEnergy_neg (μ C : ℝ) (w : E₂) :
    rtbpLeviCivitaEnergy μ C (-w) = rtbpLeviCivitaEnergy μ C w := by simp [rtbpLeviCivitaEnergy_def]

@[simp, grind =] lemma rtbpLeviCivitaEnergy_planarReflX (μ C : ℝ) (w : E₂) :
    rtbpLeviCivitaEnergy μ C (planarReflX w) = rtbpLeviCivitaEnergy μ C w := by
  simp [rtbpLeviCivitaEnergy_def]

@[simp, grind =] lemma rtbpLeviCivitaEnergy_planarReflY (μ C : ℝ) (w : E₂) :
    rtbpLeviCivitaEnergy μ C (planarReflY w) = rtbpLeviCivitaEnergy μ C w := by
  simp [rtbpLeviCivitaEnergy_def]

/-- Desingularization identity $W_{\mu, C}(w) = \|w\|^2(\Omega_\mu(P_1(\mu) + \mathcal{L}(w)) -
C / 2)$ for $w \ne 0$. -/
theorem rtbpLeviCivitaEnergy_eq_mul_potential (μ C : ℝ) {w : E₂} (hw : w ≠ 0) :
    rtbpLeviCivitaEnergy μ C w =
      ‖w‖ ^ 2 * (rtbpPotential μ (rtbpPrimary1 μ + leviCivitaSq w) - C / 2) := by
  have hn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  rw [rtbpPotential_eq_barycentric, add_sub_cancel_left, norm_leviCivitaSq,
    ← rtbpLeviCivitaR2_eq_dist_primary2, rtbpLeviCivitaEnergy_def,
    ← Real.sq_sqrt (rtbpLeviCivitaR2Sq_nonneg w), ← rtbpLeviCivitaR2_def]
  have hmul_div : ‖w‖ ^ 2 * (μ / rtbpLeviCivitaR2 w) = μ * ‖w‖ ^ 2 / rtbpLeviCivitaR2 w := by ring
  have h1 : ‖w‖ ^ 2 * ((1 - μ) / ‖w‖ ^ 2) = 1 - μ := mul_div_cancel₀ _ hn
  linear_combination (norm := ring_nf) -h1 - hmul_div

/-- Regularized force vector field $\nabla_w(4 W_{\mu, C}(w))$ around $P_1(\mu)$. -/
noncomputable def rtbpLeviCivitaForce (μ C : ℝ) (w : E₂) : E₂ :=
  let u := w 0; let v := w 1; let r2 := rtbpLeviCivitaR2 w
  planarVec
    (4 * μ * u + 16 * μ * u ^ 3 + 12 * ‖w‖ ^ 4 * u + 8 * μ * u / r2 -
      8 * μ * u * ‖w‖ ^ 2 * (‖w‖ ^ 2 + 1) / r2 ^ 3 - 4 * C * u)
    (4 * μ * v - 16 * μ * v ^ 3 + 12 * ‖w‖ ^ 4 * v + 8 * μ * v / r2 -
      8 * μ * v * ‖w‖ ^ 2 * (‖w‖ ^ 2 - 1) / r2 ^ 3 - 4 * C * v)

lemma rtbpLeviCivitaForce_def (μ C : ℝ) (w : E₂) :
    rtbpLeviCivitaForce μ C w =
      let u := w 0; let v := w 1; let r2 := rtbpLeviCivitaR2 w
      planarVec
        (4 * μ * u + 16 * μ * u ^ 3 + 12 * ‖w‖ ^ 4 * u + 8 * μ * u / r2 -
          8 * μ * u * ‖w‖ ^ 2 * (‖w‖ ^ 2 + 1) / r2 ^ 3 - 4 * C * u)
        (4 * μ * v - 16 * μ * v ^ 3 + 12 * ‖w‖ ^ 4 * v + 8 * μ * v / r2 -
          8 * μ * v * ‖w‖ ^ 2 * (‖w‖ ^ 2 - 1) / r2 ^ 3 - 4 * C * v) := by rfl

@[simp, grind =] theorem rtbpLeviCivitaForce_zero (μ C : ℝ) :
    rtbpLeviCivitaForce μ C 0 = 0 := by
  rw [rtbpLeviCivitaForce_def]; exact planarVec_ext (by simp) (by simp)

@[simp, grind =] lemma rtbpLeviCivitaForce_neg (μ C : ℝ) (w : E₂) :
    rtbpLeviCivitaForce μ C (-w) = -rtbpLeviCivitaForce μ C w :=
  planarVec_ext
    (by simp only [rtbpLeviCivitaForce_def, PiLp.neg_apply, norm_neg, rtbpLeviCivitaR2_neg,
          planarVec_neg, planarVec_zero_apply]; ring)
    (by simp only [rtbpLeviCivitaForce_def, PiLp.neg_apply, norm_neg, rtbpLeviCivitaR2_neg,
          planarVec_neg, planarVec_one_apply]; ring)

@[simp, grind =] lemma rtbpLeviCivitaForce_planarReflX (μ C : ℝ) (w : E₂) :
    rtbpLeviCivitaForce μ C (planarReflX w) = planarReflX (rtbpLeviCivitaForce μ C w) :=
  planarVec_ext
    (by simp only [rtbpLeviCivitaForce_def, planarReflX_zero_apply, norm_planarReflX,
          rtbpLeviCivitaR2_planarReflX, planarVec_zero_apply])
    (by simp only [rtbpLeviCivitaForce_def, planarReflX_one_apply, norm_planarReflX,
          rtbpLeviCivitaR2_planarReflX, planarVec_one_apply]; ring)

@[simp, grind =] lemma rtbpLeviCivitaForce_planarReflY (μ C : ℝ) (w : E₂) :
    rtbpLeviCivitaForce μ C (planarReflY w) = planarReflY (rtbpLeviCivitaForce μ C w) :=
  planarVec_ext
    (by simp only [rtbpLeviCivitaForce_def, planarReflY_zero_apply, norm_planarReflY,
          rtbpLeviCivitaR2_planarReflY, planarVec_zero_apply]; ring)
    (by simp only [rtbpLeviCivitaForce_def, planarReflY_one_apply, norm_planarReflY,
          rtbpLeviCivitaR2_planarReflY, planarVec_one_apply])

/-- Fréchet derivative of $4 W_{\mu, C}$ away from $r_2(w) = 0$. -/
theorem hasFDerivAt_four_mul_rtbpLeviCivitaEnergy (μ C : ℝ) {w : E₂}
    (hr2 : rtbpLeviCivitaR2 w ≠ 0) :
    HasFDerivAt (fun y ↦ 4 * rtbpLeviCivitaEnergy μ C y)
      (innerSL ℝ (rtbpLeviCivitaForce μ C w)) w := by
  have hr2Sq_ne : rtbpLeviCivitaR2Sq w ≠ 0 := fun h0 ↦
    hr2 (by rw [rtbpLeviCivitaR2_def, h0, Real.sqrt_zero])
  have h0 := hasFDerivAt_coord0 w; have h1 := hasFDerivAt_coord1 w
  have hns : HasFDerivAt (fun y : E₂ ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt.congr_fderiv (by ext v; simp [nsmul_eq_mul])
  have hr2Sq_d : HasFDerivAt rtbpLeviCivitaR2Sq
      ((2 * (1 + w 0 ^ 2 - w 1 ^ 2)) • ((2 * w 0) • innerSL ℝ (planarVec 1 0) -
        (2 * w 1) • innerSL ℝ (planarVec 0 1)) +
        ((8 * w 0 * w 1 ^ 2) • innerSL ℝ (planarVec 1 0) +
          (8 * w 0 ^ 2 * w 1) • innerSL ℝ (planarVec 0 1))) w := by
    have ha := (((h0.pow 2).const_add 1).sub (h1.pow 2)).pow 2
    have hb := ((h0.pow 2).const_mul 4).mul (h1.pow 2)
    refine (ha.add hb).congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp [rtbpLeviCivitaR2Sq_def]) |>.congr_fderiv ?_
    ext v; simp [inner_coords]; ring
  have hr2_d : HasFDerivAt rtbpLeviCivitaR2
      ((2 * rtbpLeviCivitaR2 w)⁻¹ • ((2 * (1 + w 0 ^ 2 - w 1 ^ 2)) •
        ((2 * w 0) • innerSL ℝ (planarVec 1 0) - (2 * w 1) • innerSL ℝ (planarVec 0 1)) +
        ((8 * w 0 * w 1 ^ 2) • innerSL ℝ (planarVec 1 0) +
          (8 * w 0 ^ 2 * w 1) • innerSL ℝ (planarVec 0 1)))) w :=
    ((Real.hasDerivAt_sqrt hr2Sq_ne).comp_hasFDerivAt w hr2Sq_d).congr_of_eventuallyEq
      (.of_forall fun y ↦ rtbpLeviCivitaR2_def y) |>.congr_fderiv
      (by ext v; simp [rtbpLeviCivitaR2_def])
  have hpoly : HasFDerivAt
      (fun y : E₂ ↦ 2 * ‖y‖ ^ 6 + (2 * μ - 2 * C) * ‖y‖ ^ 2 +
        4 * μ * (y 0 ^ 4 - y 1 ^ 4) + 4 * (1 - μ))
      ((6 * (‖w‖ ^ 2) ^ 2 + (2 * μ - 2 * C)) • ((2 : ℝ) • innerSL ℝ w) +
        ((16 * μ * w 0 ^ 3) • innerSL ℝ (planarVec 1 0) -
          (16 * μ * w 1 ^ 3) • innerSL ℝ (planarVec 0 1))) w := by
    have hp1 := ((hns.pow 3).const_mul 2).add (hns.const_mul (2 * μ - 2 * C))
    have hp2 := (((h0.pow 4).sub (h1.pow 4)).const_mul (4 * μ)).add_const (4 * (1 - μ))
    refine (hp1.add hp2).congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring) |>.congr_fderiv ?_
    ext v; simp [inner_coords]; ring
  have hr2_inv := (hasDerivAt_inv hr2).comp_hasFDerivAt w hr2_d
  have hquot := (hns.const_mul (4 * μ)).mul hr2_inv
  refine (hpoly.add hquot).congr_of_eventuallyEq (.of_forall fun y ↦ ?_) |>.congr_fderiv ?_
  · simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, rtbpLeviCivitaEnergy_def,
      rtbpLeviCivitaR2Sq_def, div_eq_mul_inv]
    rw [show ‖y‖ ^ 4 = (‖y‖ ^ 2) ^ 2 by ring, show ‖y‖ ^ 6 = (‖y‖ ^ 2) ^ 3 by ring,
      norm_sq_eq_coords]; ring
  · ext v
    simp only [add_apply, sub_apply, smul_apply, Function.comp_apply, innerSL_apply_apply,
      smul_eq_mul, inner_coords, planarVec_zero_apply, planarVec_one_apply, rtbpLeviCivitaForce_def]
    field_simp [hr2]
    rw [show ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 by ring, norm_sq_eq_coords]; ring

/-- Chain rule for $4 W_{\mu, C}$ along a curve with `HasDerivWithinAt`. -/
theorem hasDerivWithinAt_four_mul_rtbpLeviCivitaEnergy_comp (μ C : ℝ) {w : ℝ → E₂} {dw : E₂}
    {S : Set ℝ} {s : ℝ} (hr2 : rtbpLeviCivitaR2 (w s) ≠ 0) (hd : HasDerivWithinAt w dw S s) :
    HasDerivWithinAt (fun τ ↦ 4 * rtbpLeviCivitaEnergy μ C (w τ))
      ⟪rtbpLeviCivitaForce μ C (w s), dw⟫ S s := by
  simpa [Function.comp_def] using
    (hasFDerivAt_four_mul_rtbpLeviCivitaEnergy μ C hr2).comp_hasDerivWithinAt s hd

/-- Adjoint pullback identity relating `rtbpLeviCivitaForce` to `rtbpPotentialGrad`. -/
theorem rtbpLeviCivitaForce_eq_potentialGrad (μ C : ℝ) {w : E₂} (hw : w ≠ 0)
    (hr2 : rtbpLeviCivitaR2 w ≠ 0) :
    rtbpLeviCivitaForce μ C w =
      (8 * (rtbpPotential μ (rtbpPrimary1 μ + leviCivitaSq w) - C / 2)) • w +
        (4 * ‖w‖ ^ 2) • leviCivitaAdj w
          (rtbpPotentialGrad μ (rtbpPrimary1 μ + leviCivitaSq w)) := by
  let q := rtbpPrimary1 μ + leviCivitaSq w
  have hq1 : q ≠ rtbpPrimary1 μ := fun h ↦
    hw ((leviCivitaSq_eq_zero_iff w).mp (add_eq_left.mp h))
  have hq2 : q ≠ rtbpPrimary2 μ := fun h ↦
    hr2 (by rw [rtbpLeviCivitaR2_eq_dist_primary2 μ w, sub_eq_zero.mpr h, norm_zero])
  have h_lhs := hasFDerivAt_four_mul_rtbpLeviCivitaEnergy μ C hr2
  have h_pot : HasFDerivAt (fun y ↦ rtbpPotential μ (rtbpPrimary1 μ + leviCivitaSq y) - C / 2)
      ((innerSL ℝ (rtbpPotentialGrad μ q)).comp (lcCLM w)) w :=
    ((hasFDerivAt_rtbpPotential μ hq1 hq2).comp w
      ((hasFDerivAt_leviCivitaSq w).const_add (rtbpPrimary1 μ))).sub_const (C / 2)
  have h_ns : HasFDerivAt (fun y : E₂ ↦ 4 * ‖y‖ ^ 2) ((8 : ℝ) • innerSL ℝ w) w :=
    ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul 4).congr_fderiv
      (by ext v; simp [nsmul_eq_mul]; ring)
  have h_prod : HasFDerivAt (fun y ↦ 4 * rtbpLeviCivitaEnergy μ C y) _ w :=
    (h_ns.mul h_pot).congr_of_eventuallyEq (by
      filter_upwards [isOpen_ne.mem_nhds hw] with y hy
      simp only [Pi.mul_apply]; rw [rtbpLeviCivitaEnergy_eq_mul_potential μ C hy]; ring)
  apply eq_of_innerSL_eq; rw [h_lhs.unique h_prod]; ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, lcCLM_apply]
  rw [real_inner_comm (leviCivitaDeriv w v) (rtbpPotentialGrad μ q), inner_leviCivitaDeriv_left,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm v w,
    real_inner_comm v]; ring

/-- Regularized planar RTBP trajectory predicate on $S \subset \mathbb{R}$ at Jacobi level $C$. -/
def IsRTBPLeviCivitaSolutionOn (μ C : ℝ) (S : Set ℝ) (w : ℝ → E₂) : Prop :=
  (∀ s ∈ S, rtbpLeviCivitaR2 (w s) ≠ 0) ∧
  ∃ w' : ℝ → E₂,
    (∀ s ∈ S, HasDerivWithinAt w (w' s) S s) ∧
    (∀ s ∈ S, HasDerivWithinAt w'
      (rtbpLeviCivitaForce μ C (w s) - (8 * ‖w s‖ ^ 2) • planarJ (w' s)) S s) ∧
    (∀ s ∈ S, ‖w' s‖ ^ 2 = 8 * rtbpLeviCivitaEnergy μ C (w s))

lemma isRTBPLeviCivitaSolutionOn_def (μ C : ℝ) (S : Set ℝ) (w : ℝ → E₂) :
    IsRTBPLeviCivitaSolutionOn μ C S w =
      ((∀ s ∈ S, rtbpLeviCivitaR2 (w s) ≠ 0) ∧
      ∃ w' : ℝ → E₂, (∀ s ∈ S, HasDerivWithinAt w (w' s) S s) ∧
        (∀ s ∈ S, HasDerivWithinAt w'
          (rtbpLeviCivitaForce μ C (w s) - (8 * ‖w s‖ ^ 2) • planarJ (w' s)) S s) ∧
        (∀ s ∈ S, ‖w' s‖ ^ 2 = 8 * rtbpLeviCivitaEnergy μ C (w s))) := by rfl

/-- **Regularized RTBP energy conservation** from one point $s_0 \in S$ on convex $S$. -/
theorem isRTBPLeviCivitaSolutionOn_of_energy_at_point {μ C : ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    {w w' : ℝ → E₂} (hr2 : ∀ s ∈ S, rtbpLeviCivitaR2 (w s) ≠ 0)
    (hdw : ∀ s ∈ S, HasDerivWithinAt w (w' s) S s)
    (hdw' : ∀ s ∈ S, HasDerivWithinAt w'
      (rtbpLeviCivitaForce μ C (w s) - (8 * ‖w s‖ ^ 2) • planarJ (w' s)) S s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ S) (hen₀ : ‖w' s₀‖ ^ 2 = 8 * rtbpLeviCivitaEnergy μ C (w s₀)) :
    IsRTBPLeviCivitaSolutionOn μ C S w :=
  ⟨hr2, w', hdw, hdw', fun _ hs ↦ reg_energy_congr hS
    (fun u hu ↦ hasFDerivAt_four_mul_rtbpLeviCivitaEnergy μ C (hr2 u hu)) hdw hdw' hs₀ hen₀ hs⟩

theorem IsRTBPLeviCivitaSolutionOn.rtbpLeviCivitaEnergy_nonneg {μ C : ℝ} {S : Set ℝ} {w : ℝ → E₂}
    (hsol : IsRTBPLeviCivitaSolutionOn μ C S w) {s : ℝ} (hs : s ∈ S) :
    0 ≤ rtbpLeviCivitaEnergy μ C (w s) := by
  rcases hsol with ⟨_, w', _, _, hen⟩; linarith [hen s hs, sq_nonneg ‖w' s‖]

/-- **Sign-flip deck symmetry** of `IsRTBPLeviCivitaSolutionOn`. -/
theorem IsRTBPLeviCivitaSolutionOn.neg {μ C : ℝ} {S : Set ℝ} {w : ℝ → E₂}
    (hsol : IsRTBPLeviCivitaSolutionOn μ C S w) :
    IsRTBPLeviCivitaSolutionOn μ C S (fun s ↦ -w s) := by
  rcases hsol with ⟨hr2, w', hdw, hdw', hen⟩
  refine ⟨fun s hs ↦ by simpa using hr2 s hs, fun s ↦ -w' s, fun s hs ↦ (hdw s hs).neg,
    fun s hs ↦ (hdw' s hs).neg.congr_deriv ?_, fun s hs ↦ by simpa using hen s hs⟩
  rw [rtbpLeviCivitaForce_neg, norm_neg, planarJ_neg, smul_neg, sub_neg_eq_add, neg_sub,
    sub_eq_neg_add]

/-- **Horizontal reflection time-reversal symmetry** of `IsRTBPLeviCivitaSolutionOn`. -/
theorem IsRTBPLeviCivitaSolutionOn.planarReflX_time_rev {μ C : ℝ} {S : Set ℝ} {w : ℝ → E₂}
    (hsol : IsRTBPLeviCivitaSolutionOn μ C S w) (s₀ : ℝ) :
    IsRTBPLeviCivitaSolutionOn μ C {s | s₀ - s ∈ S} (fun s ↦ planarReflX (w (s₀ - s))) := by
  rcases hsol with ⟨hr2, w', hdw, hdw', hen⟩
  have hL : ∀ v, planarCLM_isom 1 0 0 (-1) v = planarReflX v := fun v ↦ by
    rw [planarCLM_isom_apply]; exact planarVec_ext (by simp) (by simp)
  refine ⟨fun s hs ↦ by simpa using hr2 (s₀ - s) hs, ?_⟩
  simpa [hL] using reg_refl_time_rev (planarCLM_isom 1 0 0 (-1)) (rtbpLeviCivitaEnergy μ C)
    (rtbpLeviCivitaForce μ C) (fun v ↦ by simp [hL]) (fun x ↦ by simp [hL])
    (fun x ↦ by simp [hL]) (fun v ↦ by simp [hL, planarJ_planarReflX]) hdw hdw' hen s₀

/-- **Vertical reflection time-reversal symmetry** of `IsRTBPLeviCivitaSolutionOn`. -/
theorem IsRTBPLeviCivitaSolutionOn.planarReflY_time_rev {μ C : ℝ} {S : Set ℝ} {w : ℝ → E₂}
    (hsol : IsRTBPLeviCivitaSolutionOn μ C S w) (s₀ : ℝ) :
    IsRTBPLeviCivitaSolutionOn μ C {s | s₀ - s ∈ S} (fun s ↦ planarReflY (w (s₀ - s))) := by
  rcases hsol with ⟨hr2, w', hdw, hdw', hen⟩
  have hL : ∀ v, planarCLM_isom (-1) 0 0 1 v = planarReflY v := fun v ↦ by
    rw [planarCLM_isom_apply]; exact planarVec_ext (by simp) (by simp)
  refine ⟨fun s hs ↦ by simpa using hr2 (s₀ - s) hs, ?_⟩
  simpa [hL] using reg_refl_time_rev (planarCLM_isom (-1) 0 0 1) (rtbpLeviCivitaEnergy μ C)
    (rtbpLeviCivitaForce μ C) (fun v ↦ by simp [hL]) (fun x ↦ by simp [hL])
    (fun x ↦ by simp [hL]) (fun v ↦ by simp [hL, planarJ_planarReflY]) hdw hdw' hen s₀

/-- **Rescaled Hill-region confinement** around $P_1(\mu)$ when $C \ge 3\mu + 16(1 - \mu)^{2/3}$.
-/
theorem IsRTBPLeviCivitaSolutionOn.norm_lt_of_jacobi_ge {μ C : ℝ} {S : Set ℝ} {w : ℝ → E₂}
    (hsol : IsRTBPLeviCivitaSolutionOn μ C S w) (hμ : μ ∈ Ioo (0 : ℝ) 1)
    (hC : 3 * μ + 16 * (1 - μ) ^ (2 / 3 : ℝ) ≤ C) (hS : IsPreconnected S)
    {s₀ : ℝ} (hs₀ : s₀ ∈ S) (hw₀ : ‖w s₀‖ < (1 - μ) ^ (1 / 6 : ℝ) / √2)
    {s : ℝ} (hs : s ∈ S) : ‖w s‖ < (1 - μ) ^ (1 / 6 : ℝ) / √2 := by
  have hw_cont : ContinuousOn w S := by
    rcases hsol with ⟨_, _, hdw, _, _⟩; exact fun u hu ↦ (hdw u hu).continuousWithinAt
  refine reg_norm_lt_barrier hS hw_cont (fun u hu ↦ hsol.rtbpLeviCivitaEnergy_nonneg hu)
    (fun y hy ↦ ?_) hs₀ hw₀ hs
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ.2
  have h1m_lt : 1 - μ < 1 := by linarith [hμ.1]
  let ε := (1 - μ) ^ (1 / 3 : ℝ)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos h1m _
  have hε_lt : ε < 1 := Real.rpow_lt_one h1m.le h1m_lt (by norm_num)
  have hε3 : ε ^ 3 = 1 - μ := by
    dsimp [ε]; rw [← Real.rpow_natCast, ← Real.rpow_mul h1m.le]; norm_num
  have hε2 : ε ^ 2 = (1 - μ) ^ (2 / 3 : ℝ) := by
    dsimp [ε]; rw [← Real.rpow_natCast, ← Real.rpow_mul h1m.le]; norm_num
  have hysq : ‖y‖ ^ 2 = ε / 2 := by
    dsimp [ε]
    rw [hy, div_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul h1m.le]
    norm_num
  have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hysq; linarith
  have hr2_ge : 1 - ε / 2 ≤ rtbpLeviCivitaR2 y := by
    have hsq : (1 - ε / 2) ^ 2 ≤ rtbpLeviCivitaR2 y ^ 2 := by
      rw [rtbpLeviCivitaR2_def, Real.sq_sqrt (rtbpLeviCivitaR2Sq_nonneg y),
        rtbpLeviCivitaR2Sq_eq_radial_diff, hysq]; linarith [sq_nonneg (y 0)]
    nlinarith [rtbpLeviCivitaR2_nonneg y]
  have hr2_pos : 1 / 2 < rtbpLeviCivitaR2 y := by linarith
  have hr2_le : rtbpLeviCivitaR2 y ≤ 1 + ε / 2 := by
    rw [rtbpLeviCivitaR2_eq_norm]
    calc ‖planarVec 1 0 + leviCivitaSq y‖ ≤ ‖planarVec 1 0‖ + ‖leviCivitaSq y‖ := norm_add_le _ _
      _ = 1 + ε / 2 := by rw [norm_planarVec, norm_leviCivitaSq, hysq]; norm_num
  rw [rtbpLeviCivitaEnergy_eq_mul_potential μ C hy_ne, rtbpPotential_eq_barycentric,
    add_sub_cancel_left, norm_leviCivitaSq, ← rtbpLeviCivitaR2_eq_dist_primary2, hysq]
  set R := rtbpLeviCivitaR2 y
  have hR_id : (1 / 2) * R ^ 2 + 1 / R = 3 / 2 + (R - 1) ^ 2 * (R + 2) / (2 * R) := by
    field_simp [(by linarith : R ≠ 0)]; ring
  have hR_bound : (R - 1) ^ 2 * (R + 2) / (2 * R) ≤ (5 / 8) * ε ^ 2 := by
    have hd2 : (R - 1) ^ 2 ≤ (ε / 2) ^ 2 := by nlinarith
    have hR5 : R + 2 ≤ 5 * R := by linarith
    have hm : (R - 1) ^ 2 * (R + 2) ≤ (ε / 2) ^ 2 * (5 * R) :=
      mul_le_mul hd2 hR5 (by linarith) (by positivity)
    rw [div_le_iff₀ (by linarith)]; linarith
  have hpot_le : (1 / 2) * ((1 - μ) * (ε / 2) ^ 2 + μ * R ^ 2) +
      (1 - μ) / (ε / 2) + μ / R < (3 / 2) * μ + 8 * ε ^ 2 := by
    have hsplit : (1 / 2) * ((1 - μ) * (ε / 2) ^ 2 + μ * R ^ 2) + (1 - μ) / (ε / 2) + μ / R =
        (1 / 8) * (1 - μ) * ε ^ 2 + 2 * (1 - μ) / ε + μ * ((1 / 2) * R ^ 2 + 1 / R) := by
      field_simp [hε_pos.ne']; ring
    rw [hsplit, show 2 * (1 - μ) / ε = 2 * ε ^ 2 by rw [← hε3]; field_simp [hε_pos.ne'], hR_id]
    nlinarith [hμ.1, hμ.2, mul_lt_mul_of_pos_right h1m_lt (sq_pos_of_pos hε_pos)]
  have hC' : (3 / 2) * μ + 8 * ε ^ 2 ≤ C / 2 := by rw [hε2]; linarith
  nlinarith

/-- Collision trajectories ($w(s_0) = 0$) with $C \ge 3\mu + 16(1 - \mu)^{2/3}$ satisfy
$\|w(s)\| < 1 / \sqrt{2}$. -/
theorem IsRTBPLeviCivitaSolutionOn.norm_lt_inv_sqrt_two_of_eq_zero {μ C : ℝ} {S : Set ℝ}
    {w : ℝ → E₂} (hsol : IsRTBPLeviCivitaSolutionOn μ C S w) (hμ : μ ∈ Ioo (0 : ℝ) 1)
    (hC : 3 * μ + 16 * (1 - μ) ^ (2 / 3 : ℝ) ≤ C) (hS : IsPreconnected S)
    {s₀ : ℝ} (hs₀ : s₀ ∈ S) (hw₀ : w s₀ = 0) {s : ℝ} (hs : s ∈ S) : ‖w s‖ < 1 / √2 := by
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hlt1 : (1 - μ) ^ (1 / 6 : ℝ) < 1 :=
    Real.rpow_lt_one h1m.le (by linarith [hμ.1]) (by norm_num)
  have hpos : 0 < (1 - μ) ^ (1 / 6 : ℝ) / √2 :=
    div_pos (Real.rpow_pos_of_pos h1m _) (Real.sqrt_pos.mpr zero_lt_two)
  exact (hsol.norm_lt_of_jacobi_ge hμ hC hS hs₀ (by rw [hw₀, norm_zero]; exact hpos) hs).trans
    (div_lt_div_of_pos_right hlt1 (Real.sqrt_pos.mpr zero_lt_two))

/-- Fixed-disk confinement $\|w(s)\| < 1 / \sqrt{2}$ when $\mu \in (0, 1)$ and $C \ge 7$. -/
theorem IsRTBPLeviCivitaSolutionOn.norm_lt_inv_sqrt_two {μ C : ℝ} {S : Set ℝ} {w : ℝ → E₂}
    (hsol : IsRTBPLeviCivitaSolutionOn μ C S w) (hμ : μ ∈ Ioo (0 : ℝ) 1) (hC : 7 ≤ C)
    (hS : IsPreconnected S) {s₀ : ℝ} (hs₀ : s₀ ∈ S) (hw₀ : ‖w s₀‖ < 1 / √2)
    {s : ℝ} (hs : s ∈ S) : ‖w s‖ < 1 / √2 := by
  have hw_cont : ContinuousOn w S := by
    rcases hsol with ⟨_, _, hdw, _, _⟩; exact fun u hu ↦ (hdw u hu).continuousWithinAt
  refine reg_norm_lt_barrier hS hw_cont (fun u hu ↦ hsol.rtbpLeviCivitaEnergy_nonneg hu)
    (fun y hy ↦ ?_) hs₀ hw₀ hs
  have hysq : ‖y‖ ^ 2 = 1 / 2 := by rw [hy, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hr2Sq_le : rtbpLeviCivitaR2Sq y ≤ 9 / 4 := by
    rw [rtbpLeviCivitaR2Sq_eq_norm_sq]
    have hn : ‖planarVec 1 0 + leviCivitaSq y‖ ≤ 3 / 2 :=
      (norm_add_le _ _).trans (by rw [norm_planarVec, norm_leviCivitaSq, hysq]; norm_num)
    nlinarith [norm_nonneg (planarVec 1 0 + leviCivitaSq y)]
  have hr2_ge : 1 / 2 ≤ rtbpLeviCivitaR2 y := by
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ rtbpLeviCivitaR2 y ^ 2 := by
      rw [rtbpLeviCivitaR2_def, Real.sq_sqrt (rtbpLeviCivitaR2Sq_nonneg y),
        rtbpLeviCivitaR2Sq_eq_radial_diff, hysq]; nlinarith [sq_nonneg (y 0)]
    nlinarith [rtbpLeviCivitaR2_nonneg y]
  have hdiv_le : μ * (1 / 2) / rtbpLeviCivitaR2 y ≤ μ := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [hμ.1]
  rw [rtbpLeviCivitaEnergy_def, show ‖y‖ ^ 4 = (‖y‖ ^ 2) ^ 2 by ring, hysq]
  nlinarith [hμ.1, hμ.2]

/-! ### 2. Regularized Hill Problem around the Origin -/

/-- Globally polynomial regularized Hill energy $W_{\mathrm{H}, K}(w)$. -/
noncomputable def hillLeviCivitaEnergy (K : ℝ) (w : E₂) : ℝ :=
  (3 / 2) * ‖w‖ ^ 2 * (w 0 ^ 2 - w 1 ^ 2) ^ 2 + 1 - (K / 2) * ‖w‖ ^ 2

lemma hillLeviCivitaEnergy_def (K : ℝ) (w : E₂) :
    hillLeviCivitaEnergy K w =
      (3 / 2) * ‖w‖ ^ 2 * (w 0 ^ 2 - w 1 ^ 2) ^ 2 + 1 - (K / 2) * ‖w‖ ^ 2 := by rfl

@[simp, grind =] theorem hillLeviCivitaEnergy_zero (K : ℝ) : hillLeviCivitaEnergy K 0 = 1 := by
  simp [hillLeviCivitaEnergy_def]

@[simp, grind =] lemma hillLeviCivitaEnergy_neg (K : ℝ) (w : E₂) :
    hillLeviCivitaEnergy K (-w) = hillLeviCivitaEnergy K w := by simp [hillLeviCivitaEnergy_def]

@[simp, grind =] lemma hillLeviCivitaEnergy_planarReflX (K : ℝ) (w : E₂) :
    hillLeviCivitaEnergy K (planarReflX w) = hillLeviCivitaEnergy K w := by
  simp [hillLeviCivitaEnergy_def]

@[simp, grind =] lemma hillLeviCivitaEnergy_planarReflY (K : ℝ) (w : E₂) :
    hillLeviCivitaEnergy K (planarReflY w) = hillLeviCivitaEnergy K w := by
  simp [hillLeviCivitaEnergy_def]

@[simp, grind =] lemma hillLeviCivitaEnergy_planarSwap (K : ℝ) (w : E₂) :
    hillLeviCivitaEnergy K (planarSwap w) = hillLeviCivitaEnergy K w := by
  simp only [hillLeviCivitaEnergy_def, norm_planarSwap, planarSwap_zero_apply,
    planarSwap_one_apply]; ring

/-- Desingularization identity $W_{\mathrm{H}, K}(w) = \|w\|^2 (\Psi(\mathcal{L}(w)) - K / 2)$
for $w \ne 0$. -/
theorem hillLeviCivitaEnergy_eq_mul_potential (K : ℝ) {w : E₂} (hw : w ≠ 0) :
    hillLeviCivitaEnergy K w = ‖w‖ ^ 2 * (hillPotential (leviCivitaSq w) - K / 2) := by
  have hn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  rw [hillPotential_def, leviCivitaSq_zero_apply, norm_leviCivitaSq, hillLeviCivitaEnergy_def]
  field_simp [hn]

/-- Globally polynomial regularized Hill force $\nabla_w(4 W_{\mathrm{H}, K}(w))$. -/
noncomputable def hillLeviCivitaForce (K : ℝ) (w : E₂) : E₂ :=
  let u := w 0; let v := w 1
  planarVec
    (-4 * K * u + 12 * (2 * (u ^ 4 - 2 * u ^ 2 * v ^ 2 - v ^ 4) + ‖w‖ ^ 4) * u)
    (-4 * K * v + 12 * (2 * (v ^ 4 - 2 * u ^ 2 * v ^ 2 - u ^ 4) + ‖w‖ ^ 4) * v)

lemma hillLeviCivitaForce_def (K : ℝ) (w : E₂) :
    hillLeviCivitaForce K w =
      let u := w 0; let v := w 1
      planarVec
        (-4 * K * u + 12 * (2 * (u ^ 4 - 2 * u ^ 2 * v ^ 2 - v ^ 4) + ‖w‖ ^ 4) * u)
        (-4 * K * v + 12 * (2 * (v ^ 4 - 2 * u ^ 2 * v ^ 2 - u ^ 4) + ‖w‖ ^ 4) * v) := by rfl

@[simp, grind =] theorem hillLeviCivitaForce_zero (K : ℝ) : hillLeviCivitaForce K 0 = 0 := by
  rw [hillLeviCivitaForce_def]; exact planarVec_ext (by simp) (by simp)

@[simp, grind =] lemma hillLeviCivitaForce_neg (K : ℝ) (w : E₂) :
    hillLeviCivitaForce K (-w) = -hillLeviCivitaForce K w :=
  planarVec_ext
    (by simp only [hillLeviCivitaForce_def, PiLp.neg_apply, norm_neg, planarVec_neg,
          planarVec_zero_apply]; ring)
    (by simp only [hillLeviCivitaForce_def, PiLp.neg_apply, norm_neg, planarVec_neg,
          planarVec_one_apply]; ring)

@[simp, grind =] lemma hillLeviCivitaForce_planarReflX (K : ℝ) (w : E₂) :
    hillLeviCivitaForce K (planarReflX w) = planarReflX (hillLeviCivitaForce K w) :=
  planarVec_ext
    (by simp only [hillLeviCivitaForce_def, planarReflX_zero_apply, planarReflX_one_apply,
          norm_planarReflX, planarVec_zero_apply]; ring)
    (by simp only [hillLeviCivitaForce_def, planarReflX_zero_apply, planarReflX_one_apply,
          norm_planarReflX, planarVec_one_apply]; ring)

@[simp, grind =] lemma hillLeviCivitaForce_planarReflY (K : ℝ) (w : E₂) :
    hillLeviCivitaForce K (planarReflY w) = planarReflY (hillLeviCivitaForce K w) :=
  planarVec_ext
    (by simp only [hillLeviCivitaForce_def, planarReflY_zero_apply, planarReflY_one_apply,
          norm_planarReflY, planarVec_zero_apply]; ring)
    (by simp only [hillLeviCivitaForce_def, planarReflY_zero_apply, planarReflY_one_apply,
          norm_planarReflY, planarVec_one_apply]; ring)

@[simp, grind =] lemma hillLeviCivitaForce_planarSwap (K : ℝ) (w : E₂) :
    hillLeviCivitaForce K (planarSwap w) = planarSwap (hillLeviCivitaForce K w) :=
  planarVec_ext
    (by simp only [hillLeviCivitaForce_def, planarSwap_zero_apply, planarSwap_one_apply,
          norm_planarSwap, planarVec_zero_apply, planarVec_one_apply]; ring)
    (by simp only [hillLeviCivitaForce_def, planarSwap_zero_apply, planarSwap_one_apply,
          norm_planarSwap, planarVec_zero_apply, planarVec_one_apply]; ring)

/-- Global Fréchet derivative of $4 W_{\mathrm{H}, K}$ on $\mathbb{R}^2$. -/
theorem hasFDerivAt_four_mul_hillLeviCivitaEnergy (K : ℝ) (w : E₂) :
    HasFDerivAt (fun y ↦ 4 * hillLeviCivitaEnergy K y)
      (innerSL ℝ (hillLeviCivitaForce K w)) w := by
  have h0 := hasFDerivAt_coord0 w; have h1 := hasFDerivAt_coord1 w
  have hns : HasFDerivAt (fun y : E₂ ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt.congr_fderiv (by ext v; simp [nsmul_eq_mul])
  have hall := ((((hns.const_mul 6).mul (((h0.pow 2).sub (h1.pow 2)).pow 2)).add_const 4).sub
    (hns.const_mul (2 * K)))
  refine hall.congr_of_eventuallyEq
    (.of_forall fun y ↦ by simp only [Pi.sub_apply, Pi.mul_apply, hillLeviCivitaEnergy_def]; ring)
    |>.congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, Pi.sub_apply, innerSL_apply_apply, smul_eq_mul,
    inner_coords, planarVec_zero_apply, planarVec_one_apply, hillLeviCivitaForce_def]
  rw [show ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 by ring, norm_sq_eq_coords]; ring

/-- Chain rule for $4 W_{\mathrm{H}, K}$ along a curve with `HasDerivWithinAt`. -/
theorem hasDerivWithinAt_four_mul_hillLeviCivitaEnergy_comp (K : ℝ) {w : ℝ → E₂} {dw : E₂}
    {S : Set ℝ} {s : ℝ} (hd : HasDerivWithinAt w dw S s) :
    HasDerivWithinAt (fun τ ↦ 4 * hillLeviCivitaEnergy K (w τ))
      ⟪hillLeviCivitaForce K (w s), dw⟫ S s := by
  simpa [Function.comp_def] using
    (hasFDerivAt_four_mul_hillLeviCivitaEnergy K (w s)).comp_hasDerivWithinAt s hd

/-- Adjoint pullback identity relating `hillLeviCivitaForce` to `hillPotentialGrad` for $w \ne 0$.
-/
theorem hillLeviCivitaForce_eq_potentialGrad (K : ℝ) {w : E₂} (hw : w ≠ 0) :
    hillLeviCivitaForce K w =
      (8 * (hillPotential (leviCivitaSq w) - K / 2)) • w +
        (4 * ‖w‖ ^ 2) • leviCivitaAdj w (hillPotentialGrad (leviCivitaSq w)) := by
  have hq : leviCivitaSq w ≠ 0 := (leviCivitaSq_eq_zero_iff w).not.mpr hw
  have h_lhs := hasFDerivAt_four_mul_hillLeviCivitaEnergy K w
  have h_pot : HasFDerivAt (fun y ↦ hillPotential (leviCivitaSq y) - K / 2)
      ((innerSL ℝ (hillPotentialGrad (leviCivitaSq w))).comp (lcCLM w)) w :=
    ((hasFDerivAt_hillPotential hq).comp w (hasFDerivAt_leviCivitaSq w)).sub_const (K / 2)
  have h_ns : HasFDerivAt (fun y : E₂ ↦ 4 * ‖y‖ ^ 2) ((8 : ℝ) • innerSL ℝ w) w :=
    ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul 4).congr_fderiv
      (by ext v; simp [nsmul_eq_mul]; ring)
  have h_prod : HasFDerivAt (fun y ↦ 4 * hillLeviCivitaEnergy K y) _ w :=
    (h_ns.mul h_pot).congr_of_eventuallyEq (by
      filter_upwards [isOpen_ne.mem_nhds hw] with y hy
      simp only [Pi.mul_apply]; rw [hillLeviCivitaEnergy_eq_mul_potential K hy]; ring)
  apply eq_of_innerSL_eq; rw [h_lhs.unique h_prod]; ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, lcCLM_apply]
  rw [real_inner_comm (leviCivitaDeriv w v) (hillPotentialGrad (leviCivitaSq w)),
    inner_leviCivitaDeriv_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm v w, real_inner_comm v]; ring

/-- Globally nonsingular regularized Hill solution predicate on $S \subset \mathbb{R}$. -/
def IsHillLeviCivitaSolutionOn (K : ℝ) (S : Set ℝ) (w : ℝ → E₂) : Prop :=
  ∃ w' : ℝ → E₂,
    (∀ s ∈ S, HasDerivWithinAt w (w' s) S s) ∧
    (∀ s ∈ S, HasDerivWithinAt w'
      (hillLeviCivitaForce K (w s) - (8 * ‖w s‖ ^ 2) • planarJ (w' s)) S s) ∧
    (∀ s ∈ S, ‖w' s‖ ^ 2 = 8 * hillLeviCivitaEnergy K (w s))

lemma isHillLeviCivitaSolutionOn_def (K : ℝ) (S : Set ℝ) (w : ℝ → E₂) :
    IsHillLeviCivitaSolutionOn K S w =
      (∃ w' : ℝ → E₂, (∀ s ∈ S, HasDerivWithinAt w (w' s) S s) ∧
        (∀ s ∈ S, HasDerivWithinAt w'
          (hillLeviCivitaForce K (w s) - (8 * ‖w s‖ ^ 2) • planarJ (w' s)) S s) ∧
        (∀ s ∈ S, ‖w' s‖ ^ 2 = 8 * hillLeviCivitaEnergy K (w s))) := by rfl

/-- **Regularized Hill energy conservation** from a single point $s_0 \in S$ on convex $S$. -/
theorem isHillLeviCivitaSolutionOn_of_energy_at_point {K : ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    {w w' : ℝ → E₂} (hdw : ∀ s ∈ S, HasDerivWithinAt w (w' s) S s)
    (hdw' : ∀ s ∈ S, HasDerivWithinAt w'
      (hillLeviCivitaForce K (w s) - (8 * ‖w s‖ ^ 2) • planarJ (w' s)) S s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ S) (hen₀ : ‖w' s₀‖ ^ 2 = 8 * hillLeviCivitaEnergy K (w s₀)) :
    IsHillLeviCivitaSolutionOn K S w :=
  ⟨w', hdw, hdw', fun _ hs ↦ reg_energy_congr hS
    (fun u _ ↦ hasFDerivAt_four_mul_hillLeviCivitaEnergy K (w u)) hdw hdw' hs₀ hen₀ hs⟩

theorem IsHillLeviCivitaSolutionOn.hillLeviCivitaEnergy_nonneg {K : ℝ} {S : Set ℝ} {w : ℝ → E₂}
    (hsol : IsHillLeviCivitaSolutionOn K S w) {s : ℝ} (hs : s ∈ S) :
    0 ≤ hillLeviCivitaEnergy K (w s) := by
  rcases hsol with ⟨w', _, _, hen⟩; linarith [hen s hs, sq_nonneg ‖w' s‖]

/-- **Sign-flip deck symmetry** of `IsHillLeviCivitaSolutionOn`. -/
theorem IsHillLeviCivitaSolutionOn.neg {K : ℝ} {S : Set ℝ} {w : ℝ → E₂}
    (hsol : IsHillLeviCivitaSolutionOn K S w) :
    IsHillLeviCivitaSolutionOn K S (fun s ↦ -w s) := by
  rcases hsol with ⟨w', hdw, hdw', hen⟩
  refine ⟨fun s ↦ -w' s, fun s hs ↦ (hdw s hs).neg,
    fun s hs ↦ (hdw' s hs).neg.congr_deriv ?_, fun s hs ↦ by simpa using hen s hs⟩
  rw [hillLeviCivitaForce_neg, norm_neg, planarJ_neg, smul_neg, sub_neg_eq_add, neg_sub,
    sub_eq_neg_add]

/-- **Horizontal reflection time-reversal symmetry** of `IsHillLeviCivitaSolutionOn`. -/
theorem IsHillLeviCivitaSolutionOn.planarReflX_time_rev {K : ℝ} {S : Set ℝ} {w : ℝ → E₂}
    (hsol : IsHillLeviCivitaSolutionOn K S w) (s₀ : ℝ) :
    IsHillLeviCivitaSolutionOn K {s | s₀ - s ∈ S} (fun s ↦ planarReflX (w (s₀ - s))) := by
  rcases hsol with ⟨w', hdw, hdw', hen⟩; rw [isHillLeviCivitaSolutionOn_def]
  have hL : ∀ v, planarCLM_isom 1 0 0 (-1) v = planarReflX v := fun v ↦ by
    rw [planarCLM_isom_apply]; exact planarVec_ext (by simp) (by simp)
  simpa [hL] using reg_refl_time_rev (planarCLM_isom 1 0 0 (-1)) (hillLeviCivitaEnergy K)
    (hillLeviCivitaForce K) (fun v ↦ by simp [hL]) (fun x ↦ by simp [hL])
    (fun x ↦ by simp [hL]) (fun v ↦ by simp [hL, planarJ_planarReflX]) hdw hdw' hen s₀

/-- **Vertical reflection time-reversal symmetry** of `IsHillLeviCivitaSolutionOn`. -/
theorem IsHillLeviCivitaSolutionOn.planarReflY_time_rev {K : ℝ} {S : Set ℝ} {w : ℝ → E₂}
    (hsol : IsHillLeviCivitaSolutionOn K S w) (s₀ : ℝ) :
    IsHillLeviCivitaSolutionOn K {s | s₀ - s ∈ S} (fun s ↦ planarReflY (w (s₀ - s))) := by
  rcases hsol with ⟨w', hdw, hdw', hen⟩; rw [isHillLeviCivitaSolutionOn_def]
  have hL : ∀ v, planarCLM_isom (-1) 0 0 1 v = planarReflY v := fun v ↦ by
    rw [planarCLM_isom_apply]; exact planarVec_ext (by simp) (by simp)
  simpa [hL] using reg_refl_time_rev (planarCLM_isom (-1) 0 0 1) (hillLeviCivitaEnergy K)
    (hillLeviCivitaForce K) (fun v ↦ by simp [hL]) (fun x ↦ by simp [hL])
    (fun x ↦ by simp [hL]) (fun v ↦ by simp [hL, planarJ_planarReflY]) hdw hdw' hen s₀

/-- **Diagonal coordinate-swap time-reversal symmetry** of `IsHillLeviCivitaSolutionOn`. -/
theorem IsHillLeviCivitaSolutionOn.planarSwap_time_rev {K : ℝ} {S : Set ℝ} {w : ℝ → E₂}
    (hsol : IsHillLeviCivitaSolutionOn K S w) (s₀ : ℝ) :
    IsHillLeviCivitaSolutionOn K {s | s₀ - s ∈ S} (fun s ↦ planarSwap (w (s₀ - s))) := by
  rcases hsol with ⟨w', hdw, hdw', hen⟩; rw [isHillLeviCivitaSolutionOn_def]
  have hL : ∀ v, planarCLM_isom 0 1 1 0 v = planarSwap v := fun v ↦ by
    rw [planarCLM_isom_apply]; exact planarVec_ext (by simp) (by simp)
  have hJ : ∀ v : E₂, planarSwap (planarJ v) = -planarJ (planarSwap v) := fun v ↦
    planarVec_ext (by simp) (by simp)
  simpa [hL] using reg_refl_time_rev (planarCLM_isom 0 1 1 0) (hillLeviCivitaEnergy K)
    (hillLeviCivitaForce K) (fun v ↦ by simp [hL]) (fun x ↦ by simp [hL])
    (fun x ↦ by simp [hL]) (fun v ↦ by simp [hL, hJ]) hdw hdw' hen s₀

/-- **Hill-region confinement** in Levi-Civita coordinates for $K \ge 16$. -/
theorem IsHillLeviCivitaSolutionOn.norm_lt_inv_sqrt_two {K : ℝ} {S : Set ℝ} {w : ℝ → E₂}
    (hsol : IsHillLeviCivitaSolutionOn K S w) (hK : 16 ≤ K) (hS : IsPreconnected S)
    {s₀ : ℝ} (hs₀ : s₀ ∈ S) (hw₀ : ‖w s₀‖ < 1 / √2) {s : ℝ} (hs : s ∈ S) : ‖w s‖ < 1 / √2 := by
  have hw_cont : ContinuousOn w S := by
    rcases hsol with ⟨_, hdw, _, _⟩; exact fun u hu ↦ (hdw u hu).continuousWithinAt
  refine reg_norm_lt_barrier hS hw_cont (fun u hu ↦ hsol.hillLeviCivitaEnergy_nonneg hu)
    (fun y hy ↦ ?_) hs₀ hw₀ hs
  have hysq : ‖y‖ ^ 2 = 1 / 2 := by rw [hy, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hdiff_le : (y 0 ^ 2 - y 1 ^ 2) ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [← hysq, norm_sq_eq_coords]; nlinarith [sq_nonneg (y 0 * y 1)]
  rw [hillLeviCivitaEnergy_def, hysq]; linarith

/-! ### 3. Intended-Domain Positive and Sharpness Benchmarks -/

section Benchmarks

/-- **Positive global regularized collision-orbit benchmark**: at $\mu = 0$ and $C = 4$, the
synodic Kepler ejection-collision curve $w(s) = \frac{\sin(4 s)}{\sqrt{2}}(\cos\theta(s),
\sin\theta(s))$ with $\theta(s) = -\frac{s}{2} + \frac{\sin(8 s)}{16}$ solves
`IsRTBPLeviCivitaSolutionOn 0 4 Set.univ w`, passes smoothly through $w(0) = w(\pi / 4) = 0$, and
is strictly nonzero on $(0, \pi / 4)$. -/
theorem exists_isRTBPLeviCivitaSolutionOn_zero_harmonic :
    ∃ w : ℝ → E₂, IsRTBPLeviCivitaSolutionOn 0 4 univ w ∧
      w 0 = 0 ∧ w (Real.pi / 4) = 0 ∧ ∀ s ∈ Ioo 0 (Real.pi / 4), w s ≠ 0 := by
  let r : ℝ → ℝ := fun s ↦ (1 / √2) * Real.sin (4 * s)
  let r' : ℝ → ℝ := fun s ↦ 2 * √2 * Real.cos (4 * s)
  let θ : ℝ → ℝ := fun s ↦ -(s / 2) + Real.sin (8 * s) / 16
  let e : ℝ → E₂ := fun s ↦ planarVec (Real.cos (θ s)) (Real.sin (θ s))
  let w : ℝ → E₂ := fun s ↦ r s • e s
  let w' : ℝ → E₂ := fun s ↦ r' s • e s - (2 * r s ^ 3) • planarJ (e s)
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h2ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have he_norm : ∀ s, ‖e s‖ ^ 2 = 1 := fun s ↦ by
    rw [norm_planarVec_sq]; exact Real.cos_sq_add_sin_sq (θ s)
  have hw_norm_sq : ∀ s, ‖w s‖ ^ 2 = r s ^ 2 := fun s ↦ by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, he_norm, mul_one]
  have hw_lt1 : ∀ s, ‖w s‖ < 1 := fun s ↦ by
    have hsq : ‖w s‖ ^ 2 ≤ 1 / 2 := by
      rw [hw_norm_sq]; dsimp [r]
      have hs2 : Real.sin (4 * s) ^ 2 ≤ 1 := Real.sin_sq_le_one (4 * s)
      rw [mul_pow, one_div, inv_pow, h2sq]; linarith
    nlinarith [norm_nonneg (w s)]
  have hr_d : ∀ s, HasDerivAt r (r' s) s := fun s ↦
    (((Real.hasDerivAt_sin (4 * s)).comp s ((hasDerivAt_id s).const_mul 4)).const_mul (1 / √2))
      |>.congr_deriv (by dsimp [r']; field_simp [h2ne]; rw [h2sq]; ring)
  have hr'_d : ∀ s, HasDerivAt r' (-16 * r s) s := fun s ↦
    (((Real.hasDerivAt_cos (4 * s)).comp s ((hasDerivAt_id s).const_mul 4)).const_mul (2 * √2))
      |>.congr_deriv (by dsimp [r]; field_simp [h2ne]; rw [h2sq]; ring)
  have hθ_d : ∀ s, HasDerivAt θ (-2 * r s ^ 2) s := fun s ↦ by
    have hd1 := ((hasDerivAt_id s).div_const 2).neg
    have hd2 := ((Real.hasDerivAt_sin (8 * s)).comp s
      ((hasDerivAt_id s).const_mul 8)).div_const 16
    refine (hd1.add hd2).congr_deriv ?_
    dsimp [r]; rw [mul_pow, div_pow, one_pow, h2sq, show 8 * s = 2 * (4 * s) by ring,
      Real.cos_two_mul']
    linarith [Real.cos_sq_add_sin_sq (4 * s)]
  have he_d : ∀ s, HasDerivAt e ((-2 * r s ^ 2) • planarJ (e s)) s := fun s ↦ by
    rw [show e = fun u ↦ planarVec (Real.cos (θ u)) (Real.sin (θ u)) from rfl,
      show (-2 * r s ^ 2) • planarJ (e s) =
        planarVec (2 * r s ^ 2 * Real.sin (θ s)) (-2 * r s ^ 2 * Real.cos (θ s)) from
        planarVec_ext (by simp [e]) (by simp [e]), hasDerivAt_planarVec_iff]
    exact ⟨(hθ_d s).cos.congr_deriv (by ring), (hθ_d s).sin.congr_deriv (by ring)⟩
  have hJe_d : ∀ s, HasDerivAt (fun u ↦ planarJ (e u)) ((2 * r s ^ 2) • e s) s := fun s ↦ by
    let hJ : E₂ →L[ℝ] E₂ := planarCLM_isom 0 (-1) 1 0
    have hJe : ∀ v, hJ v = planarJ v := fun v ↦
      planarVec_ext (by simp [hJ, planarCLM_isom_apply]) (by simp [hJ, planarCLM_isom_apply])
    refine ((hJ.hasFDerivAt.comp_hasDerivAt s (he_d s)).congr_of_eventuallyEq
      (.of_forall fun u ↦ (hJe (e u)).symm)).congr_deriv ?_
    rw [hJe]; exact planarVec_ext (by simp [e]) (by simp [e])
  have hw_d : ∀ s, HasDerivAt w (w' s) s := fun s ↦
    ((hr_d s).smul (he_d s)).congr_deriv (planarVec_ext (by simp [w', e]; ring)
      (by simp [w', e]; ring))
  have hw'_d : ∀ s, HasDerivAt w'
      (rtbpLeviCivitaForce 0 4 (w s) - (8 * ‖w s‖ ^ 2) • planarJ (w' s)) s := fun s ↦ by
    have h1 := (hr'_d s).smul (he_d s)
    have h2 := (((hr_d s).pow 3).const_mul 2).smul (hJe_d s)
    refine (h1.sub h2).congr_deriv ?_
    rw [rtbpLeviCivitaForce_def, show ‖w s‖ ^ 4 = (‖w s‖ ^ 2) ^ 2 by ring, hw_norm_sq s]
    exact planarVec_ext (by simp [w, w', e]; ring) (by simp [w, w', e]; ring)
  have hen : ∀ s, ‖w' s‖ ^ 2 = 8 * rtbpLeviCivitaEnergy 0 4 (w s) := fun s ↦ by
    have htrig : r' s ^ 2 + 16 * r s ^ 2 = 8 := by
      dsimp [r, r']; rw [mul_pow, mul_pow, mul_pow, div_pow, one_pow, h2sq]
      linear_combination 8 * Real.cos_sq_add_sin_sq (4 * s)
    have hw'sq : ‖w' s‖ ^ 2 = r' s ^ 2 + 4 * r s ^ 6 := by
      rw [norm_sq_eq_coords]
      have h1 := Real.cos_sq_add_sin_sq (θ s)
      dsimp [w', e]; simp only [planarJ_planarVec, planarVec_zero_apply, planarVec_one_apply]
      linear_combination (r' s ^ 2 + 4 * r s ^ 6) * h1
    rw [hw'sq, rtbpLeviCivitaEnergy_def, show ‖w s‖ ^ 4 = (‖w s‖ ^ 2) ^ 2 by ring, hw_norm_sq s]
    linear_combination htrig
  refine ⟨w, ?_, by simp [w, r],
    by simp [w, r, show 4 * (Real.pi / 4) = Real.pi by ring], fun s hs h0 ↦ ?_⟩
  · rw [isRTBPLeviCivitaSolutionOn_def]
    exact ⟨fun s _ ↦ (rtbpLeviCivitaR2_pos_of_norm_lt_one (hw_lt1 s)).ne', w',
      fun s _ ↦ (hw_d s).hasDerivWithinAt, fun s _ ↦ (hw'_d s).hasDerivWithinAt,
      fun s _ ↦ hen s⟩
  · have hsin : 0 < Real.sin (4 * s) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2])
    have hrp : 0 < r s := mul_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)) hsin
    have hn : ‖w s‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow (by decide)]
    rw [hw_norm_sq] at hn; nlinarith

/-- **Sharpness and symmetry-breaking benchmark**: $w \equiv 0$ solves
`IsRTBPLeviCivitaSolutionOn μ C Set.univ` if and only if $\mu = 1$, and `planarSwap` fails to
preserve `rtbpLeviCivitaEnergy` for $\mu = 1 / 2$. -/
theorem isRTBPLeviCivitaSolutionOn_const_zero_iff_and_not_planarSwap_energy (C : ℝ) :
    (∀ μ : ℝ, IsRTBPLeviCivitaSolutionOn μ C univ (fun _ ↦ 0) ↔ μ = 1) ∧
      rtbpLeviCivitaEnergy (1 / 2) 0 (planarSwap (planarVec (1 / 2) 0)) ≠
        rtbpLeviCivitaEnergy (1 / 2) 0 (planarVec (1 / 2) 0) := by
  refine ⟨fun μ ↦ ⟨fun hsol ↦ ?_, fun hμ ↦ ?_⟩, ?_⟩
  · rw [isRTBPLeviCivitaSolutionOn_def] at hsol
    rcases hsol with ⟨_, w', hdw, _, hen⟩
    have hw'0 : w' 0 = 0 :=
      (hasDerivWithinAt_univ.mp (hdw 0 (mem_univ 0))).unique (hasDerivAt_const 0 0)
    have he0 := hen 0 (mem_univ 0)
    rw [hw'0, norm_zero, rtbpLeviCivitaEnergy_zero] at he0; linarith
  · subst hμ; rw [isRTBPLeviCivitaSolutionOn_def]
    exact ⟨fun _ _ ↦ by simp, fun _ ↦ 0, fun s _ ↦ hasDerivWithinAt_const s univ 0,
      fun s _ ↦ by simpa using hasDerivWithinAt_const s univ (0 : E₂), fun _ _ ↦ by simp⟩
  · have hrSq_a : rtbpLeviCivitaR2Sq (planarVec (1 / 2) 0) = (5 / 4) ^ 2 := by
      rw [rtbpLeviCivitaR2Sq_def]; simp; norm_num
    have hrSq_b : rtbpLeviCivitaR2Sq (planarVec 0 (1 / 2)) = (3 / 4) ^ 2 := by
      rw [rtbpLeviCivitaR2Sq_def]; simp; norm_num
    have hr_a : rtbpLeviCivitaR2 (planarVec (1 / 2) 0) = 5 / 4 := by
      rw [rtbpLeviCivitaR2_def, hrSq_a, Real.sqrt_sq (by norm_num)]
    have hr_b : rtbpLeviCivitaR2 (planarVec 0 (1 / 2)) = 3 / 4 := by
      rw [rtbpLeviCivitaR2_def, hrSq_b, Real.sqrt_sq (by norm_num)]
    have hn_a : ‖planarVec (1 / 2) 0‖ ^ 2 = 1 / 4 := by rw [norm_planarVec_sq]; norm_num
    have hn_b : ‖planarVec 0 (1 / 2)‖ ^ 2 = 1 / 4 := by rw [norm_planarVec_sq]; norm_num
    rw [planarSwap_planarVec, rtbpLeviCivitaEnergy_def, rtbpLeviCivitaEnergy_def, hr_a, hr_b,
      hrSq_a, hrSq_b, show ‖planarVec (1 / 2) 0‖ ^ 4 = (‖planarVec (1 / 2) 0‖ ^ 2) ^ 2 by ring,
      show ‖planarVec 0 (1 / 2)‖ ^ 4 = (‖planarVec 0 (1 / 2)‖ ^ 2) ^ 2 by ring, hn_a, hn_b]
    norm_num

end Benchmarks

end Dynamics
