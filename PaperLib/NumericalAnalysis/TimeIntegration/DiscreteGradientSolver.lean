module

public import PaperLib.NumericalAnalysis.TimeIntegration.CoordinateDiscreteGradient
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Local Banach Contraction Solvability for Coordinate Increment Discrete Gradients

Local Banach fixed-point solvability and uniqueness on closed sup-norm balls `Metric.closedBall c r`
(`Fin m → ℝ`) for the forward (`cidgForwardBallStep`), adjoint (`cidgAdjointBallStep`), and
symmetric composite (`cidgSymmBallStep`) coordinate increment discrete gradient integrators,
together with exact energy conservation, local adjoint inversion, local time-symmetry, and a
nonlinear non-separable 2D instantiation witness.

## Main declarations

- `NumericalAnalysis.mapsTo_cidgForwardBallMap`, `NumericalAnalysis.mapsTo_cidgAdjointBallMap`,
  `NumericalAnalysis.contractingWith_cidgForwardBallMap`,
  `NumericalAnalysis.contractingWith_cidgAdjointBallMap`: self-mapping and `ContractingWith`
  certificates on `↥(Metric.closedBall c r)`.
- `NumericalAnalysis.half_contr_of_contr`, `NumericalAnalysis.half_ball_of_ball`,
  `NumericalAnalysis.cidgForwardBallStep`, `NumericalAnalysis.cidgAdjointBallStep`,
  `NumericalAnalysis.cidgSymmBallStep`, `NumericalAnalysis.cidgForwardBallStep_zero`,
  `NumericalAnalysis.cidgAdjointBallStep_zero`, `NumericalAnalysis.cidgSymmBallStep_zero`.
- `NumericalAnalysis.cidgForwardBallStep_mem_closedBall`,
  `NumericalAnalysis.cidgAdjointBallStep_mem_closedBall`,
  `NumericalAnalysis.cidgSymmBallStep_mem_closedBall`,
  `NumericalAnalysis.dist_cidgSymmBallStep_center_le`,
  `NumericalAnalysis.cidgSymmBallStep_mem_closedBall_add`,
  `NumericalAnalysis.cidgSymmBallStep_mem_three_quarter_closedBall`.
- `NumericalAnalysis.cidgForwardBallStep_isCoordIncStepForward`,
  `NumericalAnalysis.cidgAdjointBallStep_isCoordIncStepAdjoint`,
  `NumericalAnalysis.cidgSymmBallStep_isCoordIncStepSymm`.
- `NumericalAnalysis.dist_cidgForwardBallStep_sub_le`,
  `NumericalAnalysis.dist_cidgAdjointBallStep_sub_le`,
  `NumericalAnalysis.dist_cidgSymmBallStep_sub_le`.
- `NumericalAnalysis.eq_cidgForwardBallStep_of_isCoordIncStepForward`,
  `NumericalAnalysis.existsUnique_isCoordIncStepForward_closedBall`,
  `NumericalAnalysis.eq_cidgAdjointBallStep_of_isCoordIncStepAdjoint`,
  `NumericalAnalysis.existsUnique_isCoordIncStepAdjoint_closedBall`,
  `NumericalAnalysis.eq_cidgSymmBallStep_of_isCoordIncStepSymm`.
- `NumericalAnalysis.cidgForwardBallStep_energy_eq`,
  `NumericalAnalysis.cidgAdjointBallStep_energy_eq`,
  `NumericalAnalysis.cidgSymmBallStep_energy_eq`.
- `NumericalAnalysis.cidgAdjointBallStep_cidgForwardBallStep_neg`,
  `NumericalAnalysis.cidgForwardBallStep_cidgAdjointBallStep_neg`,
  `NumericalAnalysis.cidgSymmBallStep_neg_self`,
  `NumericalAnalysis.cidgForwardBallStep_cidgAdjointBallStep_neg_of_symm`.
- `NumericalAnalysis.exists_cidgSymmBallStep_stdSymplectic2D_nontrivial`.

## Source correspondence

Companion to `PaperLib.NumericalAnalysis.TimeIntegration.CoordinateDiscreteGradient`,
developing local Banach fixed-point solvability, uniqueness, adjoint inversion, and time-symmetry
of CIDG-I, CIDG-II, and CIDG-C integrators on `Metric.closedBall c r`.

## References

* Yexin Li, Ping Jiang, Haochen Li, *A novel directly energy-preserving method for charged
  particle dynamics*, arXiv:2403.17322 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set

open PaperLib

namespace NumericalAnalysis

/-! ### Local Banach Contraction Solvability on Closed Balls -/

section BallSolvability

private lemma mem_closedBall_midpoint {m : ℕ} {c x y : Fin m → ℝ} {r : ℝ}
    (hx : x ∈ Metric.closedBall c r) (hy : y ∈ Metric.closedBall c r) :
    (1 / 2 : ℝ) • (x + y) ∈ Metric.closedBall c r := by
  have hhalf : (1 / 2 : ℝ) • (x + y) - c = (1 / 2 : ℝ) • ((x - c) + (y - c)) := by module
  rw [Metric.mem_closedBall, dist_eq_norm, hhalf, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have hx' : ‖x - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hy' : ‖y - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  linarith [norm_add_le (x - c) (y - c)]

private lemma mapsTo_cidgMap {m : ℕ} {K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    {c : Fin m → ℝ} {r M_G M_K h : ℝ}
    (hMK : ∀ x ∈ Metric.closedBall c r, ∀ v : Fin m → ℝ, ‖(K x).mulVec v‖ ≤ M_K * ‖v‖)
    (hMK_nonneg : 0 ≤ M_K) (hMG_nonneg : 0 ≤ M_G)
    {z : Fin m → ℝ} (hz : dist z c + |h| * M_K * M_G ≤ r)
    {G : (Fin m → ℝ) → Fin m → ℝ}
    (hG_bound : ∀ w ∈ Metric.closedBall c r, ‖G w‖ ≤ M_G) :
    MapsTo (fun w ↦ z + h • (K ((1 / 2 : ℝ) • (w + z))).mulVec (G w))
      (Metric.closedBall c r) (Metric.closedBall c r) := by
  intro w hw
  have hzc : z ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall]
    have : 0 ≤ |h| * M_K * M_G := mul_nonneg (mul_nonneg (abs_nonneg _) hMK_nonneg) hMG_nonneg
    linarith
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hm := mem_closedBall_midpoint hw hzc
  have hsplit : (z + h • (K ((1 / 2 : ℝ) • (w + z))).mulVec (G w)) - c =
      (z - c) + h • (K ((1 / 2 : ℝ) • (w + z))).mulVec (G w) := by abel
  have hnorm : ‖(z + h • (K ((1 / 2 : ℝ) • (w + z))).mulVec (G w)) - c‖ ≤
      ‖z - c‖ + |h| * ‖(K ((1 / 2 : ℝ) • (w + z))).mulVec (G w)‖ := by
    rw [hsplit]; exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
  have hvec : ‖(K ((1 / 2 : ℝ) • (w + z))).mulVec (G w)‖ ≤ M_K * M_G :=
    (hMK _ hm (G w)).trans (mul_le_mul_of_nonneg_left (hG_bound w hw) hMK_nonneg)
  have hz' : ‖z - c‖ = dist z c := (dist_eq_norm z c).symm
  nlinarith [abs_nonneg h]

private lemma contractingWith_cidgMap {m : ℕ} {K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    {c : Fin m → ℝ} {r M_G L_G M_K L_K θ h : ℝ}
    (hMK : ∀ x ∈ Metric.closedBall c r, ∀ v : Fin m → ℝ, ‖(K x).mulVec v‖ ≤ M_K * ‖v‖)
    (hLK : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r, ∀ v : Fin m → ℝ,
      ‖(K x - K y).mulVec v‖ ≤ L_K * ‖x - y‖ * ‖v‖)
    (hMK_nonneg : 0 ≤ M_K) (hLK_nonneg : 0 ≤ L_K) (hMG_nonneg : 0 ≤ M_G)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    {z : Fin m → ℝ} (hz : dist z c + |h| * M_K * M_G ≤ r)
    {G : (Fin m → ℝ) → Fin m → ℝ}
    (hG_bound : ∀ w ∈ Metric.closedBall c r, ‖G w‖ ≤ M_G)
    (hG_lip : ∀ w₁ ∈ Metric.closedBall c r, ∀ w₂ ∈ Metric.closedBall c r,
      ‖G w₁ - G w₂‖ ≤ L_G * ‖w₁ - w₂‖)
    (hmaps : MapsTo (fun w ↦ z + h • (K ((1 / 2 : ℝ) • (w + z))).mulVec (G w))
      (Metric.closedBall c r) (Metric.closedBall c r)) :
    ContractingWith ⟨θ, hθ.1⟩ (hmaps.restrict _ _ _) := by
  let F : (Fin m → ℝ) → Fin m → ℝ :=
    fun w ↦ z + h • (K ((1 / 2 : ℝ) • (w + z))).mulVec (G w)
  have hzc : z ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall]
    have : 0 ≤ |h| * M_K * M_G := mul_nonneg (mul_nonneg (abs_nonneg _) hMK_nonneg) hMG_nonneg
    linarith
  refine ⟨by exact_mod_cast hθ.2, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  change dist (F w₁.val) (F w₂.val) ≤ θ * dist w₁.val w₂.val
  rw [dist_eq_norm, dist_eq_norm]
  let m₁ : Fin m → ℝ := (1 / 2 : ℝ) • (w₁.val + z)
  let m₂ : Fin m → ℝ := (1 / 2 : ℝ) • (w₂.val + z)
  have hm₁ := mem_closedBall_midpoint w₁.property hzc
  have hm₂ := mem_closedBall_midpoint w₂.property hzc
  have hm_norm : ‖m₁ - m₂‖ = (1 / 2 : ℝ) * ‖w₁.val - w₂.val‖ := by
    rw [show m₁ - m₂ = (1 / 2 : ℝ) • (w₁.val - w₂.val) by simp only [m₁, m₂]; module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hdiff : F w₁.val - F w₂.val =
      h • ((K m₁ - K m₂).mulVec (G w₁.val) + (K m₂).mulVec (G w₁.val - G w₂.val)) := by
    simp only [F, m₁, m₂, Matrix.sub_mulVec, Matrix.mulVec_sub]
    rw [add_sub_add_left_eq_sub, ← smul_sub]; congr 1; abel
  have h1 : ‖(K m₁ - K m₂).mulVec (G w₁.val)‖ ≤ L_K / 2 * M_G * ‖w₁.val - w₂.val‖ := by
    have hK := hLK m₁ hm₁ m₂ hm₂ (G w₁.val)
    rw [hm_norm] at hK
    have hcoeff : 0 ≤ L_K * ((1 / 2 : ℝ) * ‖w₁.val - w₂.val‖) :=
      mul_nonneg hLK_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
    exact (hK.trans
      (mul_le_mul_of_nonneg_left (hG_bound w₁.val w₁.property) hcoeff)).trans_eq (by ring)
  have h2 : ‖(K m₂).mulVec (G w₁.val - G w₂.val)‖ ≤ M_K * L_G * ‖w₁.val - w₂.val‖ :=
    ((hMK m₂ hm₂ _).trans (mul_le_mul_of_nonneg_left
      (hG_lip w₁.val w₁.property w₂.val w₂.property) hMK_nonneg)).trans_eq (by ring)
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  calc |h| * ‖(K m₁ - K m₂).mulVec (G w₁.val) + (K m₂).mulVec (G w₁.val - G w₂.val)‖
      ≤ |h| * (‖(K m₁ - K m₂).mulVec (G w₁.val)‖ + ‖(K m₂).mulVec (G w₁.val - G w₂.val)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg h)
    _ ≤ |h| * (L_K / 2 * M_G * ‖w₁.val - w₂.val‖ + M_K * L_G * ‖w₁.val - w₂.val‖) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (abs_nonneg h)
    _ = |h| * (L_K / 2 * M_G + M_K * L_G) * ‖w₁.val - w₂.val‖ := by ring
    _ ≤ θ * ‖w₁.val - w₂.val‖ := mul_le_mul_of_nonneg_right hh_contr (norm_nonneg _)

/-- Half-step contraction bound deduced from the full-step contraction bound for any `θ ≥ 0`. -/
theorem half_contr_of_contr {h A θ : ℝ} (hθ0 : 0 ≤ θ) (hh : |h| * A ≤ θ) :
    |h / 2| * A ≤ θ := by
  rw [abs_div, abs_two]
  rcases le_total 0 A with hA | hA
  · exact (mul_le_mul_of_nonneg_right (half_le_self (abs_nonneg h)) hA).trans hh
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hA).trans hθ0

/-- Half-step ball margin deduced from the full-step ball margin. -/
theorem half_ball_of_ball {m : ℕ} {z c : Fin m → ℝ} {h M_K M_G r : ℝ}
    (hMK_nonneg : 0 ≤ M_K) (hMG_nonneg : 0 ≤ M_G)
    (hz : dist z c + |h| * M_K * M_G ≤ r) : dist z c + |h / 2| * M_K * M_G ≤ r := by
  rw [abs_div, abs_two]
  have : 0 ≤ |h| * M_K * M_G := mul_nonneg (mul_nonneg (abs_nonneg _) hMK_nonneg) hMG_nonneg
  linarith

section BallMaps

variable {m : ℕ} {K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} {H : (Fin m → ℝ) → ℝ}
  {Ω : Set (Fin m → ℝ)} {c : Fin m → ℝ} {r M_G L_G M_K L_K θ : ℝ}
  (hΩ : IsOpen Ω) (hsub : Metric.closedBall c r ⊆ Ω)
  (hH : DifferentiableOn ℝ H Ω)
  (hcont : ∀ i : Fin m, ContinuousOn (Dynamics.partialDeriv i H) (Metric.closedBall c r))
  (hMG : ∀ x ∈ Metric.closedBall c r, ‖Dynamics.grad H x‖ ≤ M_G)
  (hLG : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r,
    ‖Dynamics.grad H x - Dynamics.grad H y‖ ≤ L_G * ‖x - y‖)
  (hMK : ∀ x ∈ Metric.closedBall c r, ∀ v : Fin m → ℝ, ‖(K x).mulVec v‖ ≤ M_K * ‖v‖)
  (hLK : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r, ∀ v : Fin m → ℝ,
    ‖(K x - K y).mulVec v‖ ≤ L_K * ‖x - y‖ * ‖v‖)
  (hMK_nonneg : 0 ≤ M_K) (hLK_nonneg : 0 ≤ L_K) (hMG_nonneg : 0 ≤ M_G)
  (hθ : θ ∈ Set.Ico (0 : ℝ) 1)

include hΩ hsub hH hcont hMG hMK hMK_nonneg hMG_nonneg in
/-- Forward CIDG-I fixed-point map preserves `Metric.closedBall c r`. -/
theorem mapsTo_cidgForwardBallMap (h : ℝ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    MapsTo (fun w ↦ z + h • (K ((1 / 2 : ℝ) • (w + z))).mulVec (coordIncDiscreteGrad H w z))
      (Metric.closedBall c r) (Metric.closedBall c r) := by
  have hzc : z ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall]
    have : 0 ≤ |h| * M_K * M_G := mul_nonneg (mul_nonneg (abs_nonneg _) hMK_nonneg) hMG_nonneg
    linarith
  exact mapsTo_cidgMap hMK hMK_nonneg hMG_nonneg hz
    (fun w hw ↦ norm_coordIncDiscreteGrad_le hΩ hsub hH hcont hMG hw hzc)

include hΩ hsub hH hcont hMG hMK hMK_nonneg hMG_nonneg in
/-- Adjoint CIDG-II fixed-point map preserves `Metric.closedBall c r`. -/
theorem mapsTo_cidgAdjointBallMap (h : ℝ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    MapsTo (fun w ↦ z + h • (K ((1 / 2 : ℝ) • (w + z))).mulVec (coordIncDiscreteGrad H z w))
      (Metric.closedBall c r) (Metric.closedBall c r) := by
  have hzc : z ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall]
    have : 0 ≤ |h| * M_K * M_G := mul_nonneg (mul_nonneg (abs_nonneg _) hMK_nonneg) hMG_nonneg
    linarith
  exact mapsTo_cidgMap hMK hMK_nonneg hMG_nonneg hz
    (fun w hw ↦ norm_coordIncDiscreteGrad_le hΩ hsub hH hcont hMG hzc hw)

include hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg hMG_nonneg hθ in
/-- Forward CIDG-I fixed-point map on `↥(Metric.closedBall c r)` under the local contraction
hypotheses. -/
theorem contractingWith_cidgForwardBallMap (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    ContractingWith ⟨θ, hθ.1⟩
      ((mapsTo_cidgForwardBallMap hΩ hsub hH hcont hMG hMK hMK_nonneg hMG_nonneg
        h z hz).restrict _ _ _) := by
  have hzc : z ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall]
    have : 0 ≤ |h| * M_K * M_G := mul_nonneg (mul_nonneg (abs_nonneg _) hMK_nonneg) hMG_nonneg
    linarith
  exact contractingWith_cidgMap hMK hLK hMK_nonneg hLK_nonneg hMG_nonneg hθ hh_contr hz
    (fun w hw ↦ norm_coordIncDiscreteGrad_le hΩ hsub hH hcont hMG hw hzc)
    (fun w₁ hw₁ w₂ hw₂ ↦ by
      simpa using norm_coordIncDiscreteGrad_sub_le hΩ hsub hH hcont hLG hw₁ hzc hw₂ hzc) _

include hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg hMG_nonneg hθ in
/-- Adjoint CIDG-II fixed-point map on `↥(Metric.closedBall c r)` under the local contraction
hypotheses. -/
theorem contractingWith_cidgAdjointBallMap (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    ContractingWith ⟨θ, hθ.1⟩
      ((mapsTo_cidgAdjointBallMap hΩ hsub hH hcont hMG hMK hMK_nonneg hMG_nonneg
        h z hz).restrict _ _ _) := by
  have hzc : z ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall]
    have : 0 ≤ |h| * M_K * M_G := mul_nonneg (mul_nonneg (abs_nonneg _) hMK_nonneg) hMG_nonneg
    linarith
  exact contractingWith_cidgMap hMK hLK hMK_nonneg hLK_nonneg hMG_nonneg hθ hh_contr hz
    (fun w hw ↦ norm_coordIncDiscreteGrad_le hΩ hsub hH hcont hMG hzc hw)
    (fun w₁ hw₁ w₂ hw₂ ↦ by
      simpa using norm_coordIncDiscreteGrad_sub_le hΩ hsub hH hcont hLG hzc hw₁ hzc hw₂) _

end BallMaps

section BallSteps

variable {m : ℕ} {K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} {H : (Fin m → ℝ) → ℝ}
  {Ω : Set (Fin m → ℝ)} {c : Fin m → ℝ} {r M_G L_G M_K L_K θ : ℝ}
  (hr : 0 < r) (hΩ : IsOpen Ω) (hsub : Metric.closedBall c r ⊆ Ω)
  (hH : DifferentiableOn ℝ H Ω)
  (hcont : ∀ i : Fin m, ContinuousOn (Dynamics.partialDeriv i H) (Metric.closedBall c r))
  (hMG : ∀ x ∈ Metric.closedBall c r, ‖Dynamics.grad H x‖ ≤ M_G)
  (hLG : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r,
    ‖Dynamics.grad H x - Dynamics.grad H y‖ ≤ L_G * ‖x - y‖)
  (hMK : ∀ x ∈ Metric.closedBall c r, ∀ v : Fin m → ℝ, ‖(K x).mulVec v‖ ≤ M_K * ‖v‖)
  (hLK : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r, ∀ v : Fin m → ℝ,
    ‖(K x - K y).mulVec v‖ ≤ L_K * ‖x - y‖ * ‖v‖)
  (hMK_nonneg : 0 ≤ M_K) (hLK_nonneg : 0 ≤ L_K) (hMG_nonneg : 0 ≤ M_G)
  (hθ : θ ∈ Set.Ico (0 : ℝ) 1)

/-- Local Banach contraction forward CIDG-I one-step map on `Metric.closedBall c r`. -/
noncomputable def cidgForwardBallStep (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) : Fin m → ℝ :=
  let hc := contractingWith_cidgForwardBallMap hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg
    hLK_nonneg hMG_nonneg hθ h hh_contr z hz
  have : Nonempty ↥(Metric.closedBall c r) := ⟨⟨c, Metric.mem_closedBall_self hr.le⟩⟩
  have : CompleteSpace ↥(Metric.closedBall c r) := Metric.isClosed_closedBall.completeSpace_coe
  (hc.fixedPoint _).val

/-- Local Banach contraction adjoint CIDG-II one-step map on `Metric.closedBall c r`. -/
noncomputable def cidgAdjointBallStep (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) : Fin m → ℝ :=
  let hc := contractingWith_cidgAdjointBallMap hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg
    hLK_nonneg hMG_nonneg hθ h hh_contr z hz
  have : Nonempty ↥(Metric.closedBall c r) := ⟨⟨c, Metric.mem_closedBall_self hr.le⟩⟩
  have : CompleteSpace ↥(Metric.closedBall c r) := Metric.isClosed_closedBall.completeSpace_coe
  (hc.fixedPoint _).val

/-- Symmetric composite CIDG-C one-step map `cidgForwardBallStep (h/2) ∘ cidgAdjointBallStep (h/2)`
on `Metric.closedBall c r`. -/
noncomputable def cidgSymmBallStep (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) : Fin m → ℝ :=
  let hh_half := half_contr_of_contr hθ.1 hh_contr
  let hz_half := half_ball_of_ball hMK_nonneg hMG_nonneg hz
  let w := cidgAdjointBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
    hMG_nonneg hθ (h / 2) hh_half z hz_half
  have hw : dist w c + |h / 2| * M_K * M_G ≤ r := by
    let hc := contractingWith_cidgAdjointBallMap hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg
      hLK_nonneg hMG_nonneg hθ (h / 2) hh_half z hz_half
    have : Nonempty ↥(Metric.closedBall c r) := ⟨⟨c, Metric.mem_closedBall_self hr.le⟩⟩
    have : CompleteSpace ↥(Metric.closedBall c r) := Metric.isClosed_closedBall.completeSpace_coe
    have hw_mem : w ∈ Metric.closedBall c r := (hc.fixedPoint _).property
    have hzc : z ∈ Metric.closedBall c r := by
      rw [Metric.mem_closedBall]
      have : 0 ≤ |h| * M_K * M_G := mul_nonneg (mul_nonneg (abs_nonneg _) hMK_nonneg) hMG_nonneg
      linarith
    have hfix : w = z + (h / 2) • (K ((1 / 2 : ℝ) • (w + z))).mulVec
        (coordIncDiscreteGrad H z w) :=
      (congrArg Subtype.val hc.fixedPoint_isFixedPt).symm
    have hdw : dist w z ≤ |h / 2| * M_K * M_G := by
      rw [dist_eq_norm, hfix, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hm := mem_closedBall_midpoint hw_mem hzc
      have hg := norm_coordIncDiscreteGrad_le hΩ hsub hH hcont hMG hzc hw_mem
      have hvec := (hMK _ hm _).trans (mul_le_mul_of_nonneg_left hg hMK_nonneg)
      exact (mul_le_mul_of_nonneg_left hvec (abs_nonneg _)).trans_eq (by ring)
    have hhalf : |h / 2| = |h| / 2 := by rw [abs_div, abs_two]
    have htri := dist_triangle w z c
    rw [hhalf] at hdw ⊢; linarith
  cidgForwardBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
    hMG_nonneg hθ (h / 2) hh_half w hw

omit hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg hMG_nonneg hθ in
/-- Existence and uniqueness (`∃!`) of forward CIDG-I solutions in `Metric.closedBall c r`. -/
theorem existsUnique_isCoordIncStepForward_closedBall
    (hr : 0 < r) (hΩ : IsOpen Ω) (hsub : Metric.closedBall c r ⊆ Ω)
    (hH : DifferentiableOn ℝ H Ω)
    (hcont : ∀ i : Fin m, ContinuousOn (Dynamics.partialDeriv i H) (Metric.closedBall c r))
    (hMG : ∀ x ∈ Metric.closedBall c r, ‖Dynamics.grad H x‖ ≤ M_G)
    (hLG : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r,
      ‖Dynamics.grad H x - Dynamics.grad H y‖ ≤ L_G * ‖x - y‖)
    (hMK : ∀ x ∈ Metric.closedBall c r, ∀ v : Fin m → ℝ, ‖(K x).mulVec v‖ ≤ M_K * ‖v‖)
    (hLK : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r, ∀ v : Fin m → ℝ,
      ‖(K x - K y).mulVec v‖ ≤ L_K * ‖x - y‖ * ‖v‖)
    (hMK_nonneg : 0 ≤ M_K) (hLK_nonneg : 0 ≤ L_K) (hMG_nonneg : 0 ≤ M_G)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    ∃! w, w ∈ Metric.closedBall c r ∧ IsCoordIncStepForward K H h z w := by
  let hc := contractingWith_cidgForwardBallMap hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg
    hLK_nonneg hMG_nonneg hθ h hh_contr z hz
  have : Nonempty ↥(Metric.closedBall c r) := ⟨⟨c, Metric.mem_closedBall_self hr.le⟩⟩
  have : CompleteSpace ↥(Metric.closedBall c r) := Metric.isClosed_closedBall.completeSpace_coe
  let fp := hc.fixedPoint _
  refine ⟨fp.val, ⟨fp.property, ?_⟩, ?_⟩
  · rw [isCoordIncStepForward_iff, sub_eq_iff_eq_add, add_comm]
    exact (congrArg Subtype.val hc.fixedPoint_isFixedPt).symm
  · rintro w ⟨hw, hstep⟩
    rw [isCoordIncStepForward_iff, sub_eq_iff_eq_add, add_comm] at hstep
    have hfp : fp.val = z + h • (K ((1 / 2 : ℝ) • (fp.val + z))).mulVec
        (coordIncDiscreteGrad H fp.val z) :=
      (congrArg Subtype.val hc.fixedPoint_isFixedPt).symm
    have hd := hc.dist_le_mul ⟨w, hw⟩ fp
    rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply,
      MapsTo.val_restrict_apply] at hd
    dsimp only at hd
    rw [← hstep, ← hfp] at hd
    have hd' : dist w fp.val ≤ θ * dist w fp.val := hd
    exact dist_le_zero.mp (by nlinarith [hθ.2, dist_nonneg (x := w) (y := fp.val)])

omit hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg hMG_nonneg hθ in
/-- Existence and uniqueness (`∃!`) of adjoint CIDG-II solutions in `Metric.closedBall c r`. -/
theorem existsUnique_isCoordIncStepAdjoint_closedBall
    (hr : 0 < r) (hΩ : IsOpen Ω) (hsub : Metric.closedBall c r ⊆ Ω)
    (hH : DifferentiableOn ℝ H Ω)
    (hcont : ∀ i : Fin m, ContinuousOn (Dynamics.partialDeriv i H) (Metric.closedBall c r))
    (hMG : ∀ x ∈ Metric.closedBall c r, ‖Dynamics.grad H x‖ ≤ M_G)
    (hLG : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r,
      ‖Dynamics.grad H x - Dynamics.grad H y‖ ≤ L_G * ‖x - y‖)
    (hMK : ∀ x ∈ Metric.closedBall c r, ∀ v : Fin m → ℝ, ‖(K x).mulVec v‖ ≤ M_K * ‖v‖)
    (hLK : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r, ∀ v : Fin m → ℝ,
      ‖(K x - K y).mulVec v‖ ≤ L_K * ‖x - y‖ * ‖v‖)
    (hMK_nonneg : 0 ≤ M_K) (hLK_nonneg : 0 ≤ L_K) (hMG_nonneg : 0 ≤ M_G)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    ∃! w, w ∈ Metric.closedBall c r ∧ IsCoordIncStepAdjoint K H h z w := by
  let hc := contractingWith_cidgAdjointBallMap hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg
    hLK_nonneg hMG_nonneg hθ h hh_contr z hz
  have : Nonempty ↥(Metric.closedBall c r) := ⟨⟨c, Metric.mem_closedBall_self hr.le⟩⟩
  have : CompleteSpace ↥(Metric.closedBall c r) := Metric.isClosed_closedBall.completeSpace_coe
  let fp := hc.fixedPoint _
  refine ⟨fp.val, ⟨fp.property, ?_⟩, ?_⟩
  · rw [isCoordIncStepAdjoint_iff, sub_eq_iff_eq_add, add_comm]
    exact (congrArg Subtype.val hc.fixedPoint_isFixedPt).symm
  · rintro w ⟨hw, hstep⟩
    rw [isCoordIncStepAdjoint_iff, sub_eq_iff_eq_add, add_comm] at hstep
    have hfp : fp.val = z + h • (K ((1 / 2 : ℝ) • (fp.val + z))).mulVec
        (coordIncDiscreteGrad H z fp.val) :=
      (congrArg Subtype.val hc.fixedPoint_isFixedPt).symm
    have hd := hc.dist_le_mul ⟨w, hw⟩ fp
    rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply,
      MapsTo.val_restrict_apply] at hd
    dsimp only at hd
    rw [← hstep, ← hfp] at hd
    have hd' : dist w fp.val ≤ θ * dist w fp.val := hd
    exact dist_le_zero.mp (by nlinarith [hθ.2, dist_nonneg (x := w) (y := fp.val)])

end BallSteps

section BallProps

variable {m : ℕ} {K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} {H : (Fin m → ℝ) → ℝ}
  {Ω : Set (Fin m → ℝ)} {c : Fin m → ℝ} {r M_G L_G M_K L_K θ : ℝ}
  (hr : 0 < r) (hΩ : IsOpen Ω) (hsub : Metric.closedBall c r ⊆ Ω)
  (hH : DifferentiableOn ℝ H Ω)
  (hcont : ∀ i : Fin m, ContinuousOn (Dynamics.partialDeriv i H) (Metric.closedBall c r))
  (hMG : ∀ x ∈ Metric.closedBall c r, ‖Dynamics.grad H x‖ ≤ M_G)
  (hLG : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r,
    ‖Dynamics.grad H x - Dynamics.grad H y‖ ≤ L_G * ‖x - y‖)
  (hMK : ∀ x ∈ Metric.closedBall c r, ∀ v : Fin m → ℝ, ‖(K x).mulVec v‖ ≤ M_K * ‖v‖)
  (hLK : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r, ∀ v : Fin m → ℝ,
    ‖(K x - K y).mulVec v‖ ≤ L_K * ‖x - y‖ * ‖v‖)
  (hMK_nonneg : 0 ≤ M_K) (hLK_nonneg : 0 ≤ L_K) (hMG_nonneg : 0 ≤ M_G)
  (hθ : θ ∈ Set.Ico (0 : ℝ) 1)

include hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg hMG_nonneg hθ

/-- `cidgForwardBallStep` stays inside `Metric.closedBall c r`. -/
theorem cidgForwardBallStep_mem_closedBall (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    cidgForwardBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ h hh_contr z hz ∈ Metric.closedBall c r := by
  dsimp only [cidgForwardBallStep]
  exact Subtype.coe_prop _

/-- `cidgAdjointBallStep` stays inside `Metric.closedBall c r`. -/
theorem cidgAdjointBallStep_mem_closedBall (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    cidgAdjointBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ h hh_contr z hz ∈ Metric.closedBall c r := by
  dsimp only [cidgAdjointBallStep]
  exact Subtype.coe_prop _

/-- `cidgForwardBallStep` solves `IsCoordIncStepForward`. -/
theorem cidgForwardBallStep_isCoordIncStepForward (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    IsCoordIncStepForward K H h z (cidgForwardBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK
      hMK_nonneg hLK_nonneg hMG_nonneg hθ h hh_contr z hz) := by
  dsimp only [cidgForwardBallStep]
  let hc := contractingWith_cidgForwardBallMap hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg
    hLK_nonneg hMG_nonneg hθ h hh_contr z hz
  have : Nonempty ↥(Metric.closedBall c r) := ⟨⟨c, Metric.mem_closedBall_self hr.le⟩⟩
  have : CompleteSpace ↥(Metric.closedBall c r) := Metric.isClosed_closedBall.completeSpace_coe
  rw [isCoordIncStepForward_iff, sub_eq_iff_eq_add, add_comm]
  exact (congrArg Subtype.val hc.fixedPoint_isFixedPt).symm

/-- `cidgAdjointBallStep` solves `IsCoordIncStepAdjoint`. -/
theorem cidgAdjointBallStep_isCoordIncStepAdjoint (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    IsCoordIncStepAdjoint K H h z (cidgAdjointBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK
      hMK_nonneg hLK_nonneg hMG_nonneg hθ h hh_contr z hz) := by
  dsimp only [cidgAdjointBallStep]
  let hc := contractingWith_cidgAdjointBallMap hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg
    hLK_nonneg hMG_nonneg hθ h hh_contr z hz
  have : Nonempty ↥(Metric.closedBall c r) := ⟨⟨c, Metric.mem_closedBall_self hr.le⟩⟩
  have : CompleteSpace ↥(Metric.closedBall c r) := Metric.isClosed_closedBall.completeSpace_coe
  rw [isCoordIncStepAdjoint_iff, sub_eq_iff_eq_add, add_comm]
  exact (congrArg Subtype.val hc.fixedPoint_isFixedPt).symm

omit hr hLG hLK hLK_nonneg hθ in
private lemma dist_step_sub_le_aux {h : ℝ} {z z' : Fin m → ℝ}
    (hz : dist z c + |h| * M_K * M_G ≤ r) (hz' : z' ∈ Metric.closedBall c r)
    (heq : z' - z = h • (K ((1 / 2 : ℝ) • (z' + z))).mulVec (coordIncDiscreteGrad H z' z) ∨
      z' - z = h • (K ((1 / 2 : ℝ) • (z' + z))).mulVec (coordIncDiscreteGrad H z z')) :
    dist z' z ≤ |h| * M_K * M_G := by
  have hz_mem : z ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall]
    have : 0 ≤ |h| * M_K * M_G := mul_nonneg (mul_nonneg (abs_nonneg _) hMK_nonneg) hMG_nonneg
    linarith
  have hm := mem_closedBall_midpoint hz' hz_mem
  rcases heq with hstep | hstep <;>
    rw [dist_eq_norm, hstep, norm_smul, Real.norm_eq_abs]
  · have hg := norm_coordIncDiscreteGrad_le hΩ hsub hH hcont hMG hz' hz_mem
    have hvec := (hMK _ hm _).trans (mul_le_mul_of_nonneg_left hg hMK_nonneg)
    exact (mul_le_mul_of_nonneg_left hvec (abs_nonneg h)).trans_eq (by ring)
  · have hg := norm_coordIncDiscreteGrad_le hΩ hsub hH hcont hMG hz_mem hz'
    have hvec := (hMK _ hm _).trans (mul_le_mul_of_nonneg_left hg hMK_nonneg)
    exact (mul_le_mul_of_nonneg_left hvec (abs_nonneg h)).trans_eq (by ring)

/-- Step-displacement bound `dist (cidgForwardBallStep ... h z) z ≤ |h| * M_K * M_G`. -/
theorem dist_cidgForwardBallStep_sub_le (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    dist (cidgForwardBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ h hh_contr z hz) z ≤ |h| * M_K * M_G :=
  dist_step_sub_le_aux hΩ hsub hH hcont hMG hMK hMK_nonneg hMG_nonneg hz
    (cidgForwardBallStep_mem_closedBall hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg
      hLK_nonneg hMG_nonneg hθ h hh_contr z hz)
    (Or.inl (cidgForwardBallStep_isCoordIncStepForward hr hΩ hsub hH hcont hMG hLG hMK hLK
      hMK_nonneg hLK_nonneg hMG_nonneg hθ h hh_contr z hz))

/-- Step-displacement bound `dist (cidgAdjointBallStep ... h z) z ≤ |h| * M_K * M_G`. -/
theorem dist_cidgAdjointBallStep_sub_le (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    dist (cidgAdjointBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ h hh_contr z hz) z ≤ |h| * M_K * M_G :=
  dist_step_sub_le_aux hΩ hsub hH hcont hMG hMK hMK_nonneg hMG_nonneg hz
    (cidgAdjointBallStep_mem_closedBall hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg
      hLK_nonneg hMG_nonneg hθ h hh_contr z hz)
    (Or.inr (cidgAdjointBallStep_isCoordIncStepAdjoint hr hΩ hsub hH hcont hMG hLG hMK hLK
      hMK_nonneg hLK_nonneg hMG_nonneg hθ h hh_contr z hz))

/-- Uniqueness of forward CIDG-I solutions inside `Metric.closedBall c r`. -/
theorem eq_cidgForwardBallStep_of_isCoordIncStepForward (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r)
    {w : Fin m → ℝ} (hw : w ∈ Metric.closedBall c r)
    (hstep : IsCoordIncStepForward K H h z w) :
    w = cidgForwardBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ h hh_contr z hz := by
  let z' := cidgForwardBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
    hMG_nonneg hθ h hh_contr z hz
  have hstep1 := cidgForwardBallStep_isCoordIncStepForward hr hΩ hsub hH hcont hMG hLG hMK hLK
    hMK_nonneg hLK_nonneg hMG_nonneg hθ h hh_contr z hz
  have hmem1 : z' ∈ Metric.closedBall c r := cidgForwardBallStep_mem_closedBall hr hΩ hsub hH
    hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg hMG_nonneg hθ h hh_contr z hz
  rw [isCoordIncStepForward_iff, sub_eq_iff_eq_add, add_comm] at hstep hstep1
  have hc := contractingWith_cidgForwardBallMap hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg
    hLK_nonneg hMG_nonneg hθ h hh_contr z hz
  have hd := hc.dist_le_mul ⟨w, hw⟩ ⟨z', hmem1⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply,
    MapsTo.val_restrict_apply] at hd
  dsimp only at hd
  rw [← hstep, ← hstep1] at hd
  have hd' : dist w z' ≤ θ * dist w z' := hd
  exact dist_le_zero.mp (by nlinarith [hθ.2, dist_nonneg (x := w) (y := z')])

/-- Uniqueness of adjoint CIDG-II solutions inside `Metric.closedBall c r`. -/
theorem eq_cidgAdjointBallStep_of_isCoordIncStepAdjoint (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r)
    {w : Fin m → ℝ} (hw : w ∈ Metric.closedBall c r)
    (hstep : IsCoordIncStepAdjoint K H h z w) :
    w = cidgAdjointBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ h hh_contr z hz := by
  let z' := cidgAdjointBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
    hMG_nonneg hθ h hh_contr z hz
  have hstep1 := cidgAdjointBallStep_isCoordIncStepAdjoint hr hΩ hsub hH hcont hMG hLG hMK hLK
    hMK_nonneg hLK_nonneg hMG_nonneg hθ h hh_contr z hz
  have hmem1 : z' ∈ Metric.closedBall c r := cidgAdjointBallStep_mem_closedBall hr hΩ hsub hH
    hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg hMG_nonneg hθ h hh_contr z hz
  rw [isCoordIncStepAdjoint_iff, sub_eq_iff_eq_add, add_comm] at hstep hstep1
  have hc := contractingWith_cidgAdjointBallMap hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg
    hLK_nonneg hMG_nonneg hθ h hh_contr z hz
  have hd := hc.dist_le_mul ⟨w, hw⟩ ⟨z', hmem1⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply,
    MapsTo.val_restrict_apply] at hd
  dsimp only at hd
  rw [← hstep, ← hstep1] at hd
  have hd' : dist w z' ≤ θ * dist w z' := hd
  exact dist_le_zero.mp (by nlinarith [hθ.2, dist_nonneg (x := w) (y := z')])

/-- Exact energy conservation for `cidgForwardBallStep` when `K` is skew-symmetric. -/
theorem cidgForwardBallStep_energy_eq (hK : Dynamics.IsSkewSymmetricOperatorField K) (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    H (cidgForwardBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ h hh_contr z hz) = H z :=
  (cidgForwardBallStep_isCoordIncStepForward hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg
    hLK_nonneg hMG_nonneg hθ h hh_contr z hz).energy_eq hK

/-- Exact energy conservation for `cidgAdjointBallStep` when `K` is skew-symmetric. -/
theorem cidgAdjointBallStep_energy_eq (hK : Dynamics.IsSkewSymmetricOperatorField K) (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    H (cidgAdjointBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ h hh_contr z hz) = H z :=
  (cidgAdjointBallStep_isCoordIncStepAdjoint hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg
    hLK_nonneg hMG_nonneg hθ h hh_contr z hz).energy_eq hK

/-- Exact local adjoint inversion: `cidgAdjointBallStep h (cidgForwardBallStep (-h) z) = z`. -/
theorem cidgAdjointBallStep_cidgForwardBallStep_neg (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (hh_neg : |-h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r)
    (hz_neg : dist z c + |-h| * M_K * M_G ≤ r)
    (hz' : dist (cidgForwardBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ (-h) hh_neg z hz_neg) c + |h| * M_K * M_G ≤ r) :
    cidgAdjointBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ h hh_contr
      (cidgForwardBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
        hMG_nonneg hθ (-h) hh_neg z hz_neg) hz' = z := by
  have hz_mem : z ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall]
    have : 0 ≤ |h| * M_K * M_G := mul_nonneg (mul_nonneg (abs_nonneg _) hMK_nonneg) hMG_nonneg
    linarith
  have hstep := cidgForwardBallStep_isCoordIncStepForward hr hΩ hsub hH hcont hMG hLG hMK hLK
    hMK_nonneg hLK_nonneg hMG_nonneg hθ (-h) hh_neg z hz_neg
  have hadj := (isCoordIncStepAdjoint_iff_forward_neg K H h _ z).mpr
    (by simpa only [neg_neg] using hstep)
  exact (eq_cidgAdjointBallStep_of_isCoordIncStepAdjoint hr hΩ hsub hH hcont hMG hLG hMK hLK
    hMK_nonneg hLK_nonneg hMG_nonneg hθ h hh_contr _ hz' hz_mem hadj).symm

/-- Exact local adjoint inversion in reverse order:
`cidgForwardBallStep h (cidgAdjointBallStep (-h) z) = z`. -/
theorem cidgForwardBallStep_cidgAdjointBallStep_neg (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (hh_neg : |-h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r)
    (hz_neg : dist z c + |-h| * M_K * M_G ≤ r)
    (hz' : dist (cidgAdjointBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ (-h) hh_neg z hz_neg) c + |h| * M_K * M_G ≤ r) :
    cidgForwardBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ h hh_contr
      (cidgAdjointBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
        hMG_nonneg hθ (-h) hh_neg z hz_neg) hz' = z := by
  have hz_mem : z ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall]
    have : 0 ≤ |h| * M_K * M_G := mul_nonneg (mul_nonneg (abs_nonneg _) hMK_nonneg) hMG_nonneg
    linarith
  have hstep := cidgAdjointBallStep_isCoordIncStepAdjoint hr hΩ hsub hH hcont hMG hLG hMK hLK
    hMK_nonneg hLK_nonneg hMG_nonneg hθ (-h) hh_neg z hz_neg
  have hfwd := (isCoordIncStepAdjoint_iff_forward_neg K H (-h) z _).mp hstep
  rw [neg_neg] at hfwd
  exact (eq_cidgForwardBallStep_of_isCoordIncStepForward hr hΩ hsub hH hcont hMG hLG hMK hLK
    hMK_nonneg hLK_nonneg hMG_nonneg hθ h hh_contr _ hz' hz_mem hfwd).symm

/-- `cidgSymmBallStep` stays inside `Metric.closedBall c r`. -/
theorem cidgSymmBallStep_mem_closedBall (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    cidgSymmBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ h hh_contr z hz ∈ Metric.closedBall c r := by
  dsimp only [cidgSymmBallStep]
  exact cidgForwardBallStep_mem_closedBall hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg
    hLK_nonneg hMG_nonneg hθ (h / 2) (half_contr_of_contr hθ.1 hh_contr) _ _

/-- Step-displacement bound `dist (cidgSymmBallStep ... h z) z ≤ |h| * M_K * M_G`. -/
theorem dist_cidgSymmBallStep_sub_le (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    dist (cidgSymmBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ h hh_contr z hz) z ≤ |h| * M_K * M_G := by
  dsimp only [cidgSymmBallStep]
  have hh_half := half_contr_of_contr hθ.1 hh_contr
  have hz_half := half_ball_of_ball hMK_nonneg hMG_nonneg hz
  let w := cidgAdjointBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
    hMG_nonneg hθ (h / 2) hh_half z hz_half
  have h1 := dist_cidgAdjointBallStep_sub_le hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg
    hLK_nonneg hMG_nonneg hθ (h / 2) hh_half z hz_half
  have hw : dist w c + |h / 2| * M_K * M_G ≤ r := by
    have hhalf : |h / 2| = |h| / 2 := by rw [abs_div, abs_two]
    rw [hhalf] at h1 ⊢; linarith [dist_triangle w z c]
  have h2 := dist_cidgForwardBallStep_sub_le hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg
    hLK_nonneg hMG_nonneg hθ (h / 2) hh_half w hw
  have hhalf : |h / 2| = |h| / 2 := by rw [abs_div, abs_two]
  have htri := dist_triangle
    (cidgForwardBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ (h / 2) hh_half w hw) w z
  rw [hhalf] at h1 h2; linarith

/-- When `z ∈ closedBall c (r / 4)` and `|h / 2| * M_K * M_G ≤ r / 4`, `cidgSymmBallStep ... h z`
lands inside `Metric.closedBall c (3 * r / 4)`. -/
theorem cidgSymmBallStep_mem_three_quarter_closedBall (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (hh_quarter : |h / 2| * M_K * M_G ≤ r / 4)
    (z : Fin m → ℝ) (hz : z ∈ Metric.closedBall c (r / 4))
    (hz_ball : dist z c + |h| * M_K * M_G ≤ r) :
    cidgSymmBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ h hh_contr z hz_ball ∈ Metric.closedBall c (3 * r / 4) := by
  have hd := dist_cidgSymmBallStep_sub_le hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg
    hLK_nonneg hMG_nonneg hθ h hh_contr z hz_ball
  rw [Metric.mem_closedBall] at hz ⊢
  rw [abs_div, abs_two] at hh_quarter
  linarith [dist_triangle (cidgSymmBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg
    hLK_nonneg hMG_nonneg hθ h hh_contr z hz_ball) z c]

/-- `cidgSymmBallStep` solves `IsCoordIncStepSymm`. -/
theorem cidgSymmBallStep_isCoordIncStepSymm (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    IsCoordIncStepSymm K H h z (cidgSymmBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK
      hMK_nonneg hLK_nonneg hMG_nonneg hθ h hh_contr z hz) := by
  dsimp only [cidgSymmBallStep]
  have hh_half := half_contr_of_contr hθ.1 hh_contr
  have hz_half := half_ball_of_ball hMK_nonneg hMG_nonneg hz
  let w := cidgAdjointBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
    hMG_nonneg hθ (h / 2) hh_half z hz_half
  have h1 := cidgAdjointBallStep_isCoordIncStepAdjoint hr hΩ hsub hH hcont hMG hLG hMK hLK
    hMK_nonneg hLK_nonneg hMG_nonneg hθ (h / 2) hh_half z hz_half
  have hw : dist w c + |h / 2| * M_K * M_G ≤ r := by
    have hdw := dist_cidgAdjointBallStep_sub_le hr hΩ hsub hH hcont hMG hLG hMK hLK
      hMK_nonneg hLK_nonneg hMG_nonneg hθ (h / 2) hh_half z hz_half
    have hhalf : |h / 2| = |h| / 2 := by rw [abs_div, abs_two]
    rw [hhalf] at hdw ⊢; linarith [dist_triangle w z c]
  exact ⟨w, h1, cidgForwardBallStep_isCoordIncStepForward hr hΩ hsub hH hcont hMG hLG hMK hLK
    hMK_nonneg hLK_nonneg hMG_nonneg hθ (h / 2) hh_half w hw⟩

/-- Uniqueness of symmetric CIDG-C solutions whose intermediate and final points both lie in
`Metric.closedBall c r`. -/
theorem eq_cidgSymmBallStep_of_isCoordIncStepSymm (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r)
    {w z' : Fin m → ℝ} (hw : w ∈ Metric.closedBall c r) (hz' : z' ∈ Metric.closedBall c r)
    (h1 : IsCoordIncStepAdjoint K H (h / 2) z w)
    (h2 : IsCoordIncStepForward K H (h / 2) w z') :
    z' = cidgSymmBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ h hh_contr z hz := by
  dsimp only [cidgSymmBallStep]
  have hw_eq := eq_cidgAdjointBallStep_of_isCoordIncStepAdjoint hr hΩ hsub hH hcont hMG hLG hMK
    hLK hMK_nonneg hLK_nonneg hMG_nonneg hθ (h / 2) (half_contr_of_contr hθ.1 hh_contr) z
    (half_ball_of_ball hMK_nonneg hMG_nonneg hz) hw h1
  subst hw_eq
  exact eq_cidgForwardBallStep_of_isCoordIncStepForward hr hΩ hsub hH hcont hMG hLG hMK hLK
    hMK_nonneg hLK_nonneg hMG_nonneg hθ (h / 2) _ _ _ hz' h2

/-- Exact energy conservation for `cidgSymmBallStep` when `K` is skew-symmetric. -/
theorem cidgSymmBallStep_energy_eq (hK : Dynamics.IsSkewSymmetricOperatorField K) (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    H (cidgSymmBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ h hh_contr z hz) = H z :=
  (cidgSymmBallStep_isCoordIncStepSymm hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg
    hLK_nonneg hMG_nonneg hθ h hh_contr z hz).energy_eq hK

/-- Exact local time-symmetry of `cidgSymmBallStep`:
`cidgSymmBallStep (-h) (cidgSymmBallStep h z) = z`. -/
theorem cidgSymmBallStep_neg_self (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (hh_neg : |-h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r)
    (hz' : dist (cidgSymmBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ h hh_contr z hz) c + |-h| * M_K * M_G ≤ r) :
    cidgSymmBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ (-h) hh_neg
      (cidgSymmBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
        hMG_nonneg hθ h hh_contr z hz) hz' = z := by
  have hz_mem : z ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall]
    have : 0 ≤ |h| * M_K * M_G := mul_nonneg (mul_nonneg (abs_nonneg _) hMK_nonneg) hMG_nonneg
    linarith
  have hh_half := half_contr_of_contr hθ.1 hh_contr
  have hz_half := half_ball_of_ball hMK_nonneg hMG_nonneg hz
  let w := cidgAdjointBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
    hMG_nonneg hθ (h / 2) hh_half z hz_half
  have hw_mem := cidgAdjointBallStep_mem_closedBall hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg
    hLK_nonneg hMG_nonneg hθ (h / 2) hh_half z hz_half
  have h1 := cidgAdjointBallStep_isCoordIncStepAdjoint hr hΩ hsub hH hcont hMG hLG hMK hLK
    hMK_nonneg hLK_nonneg hMG_nonneg hθ (h / 2) hh_half z hz_half
  have hw_ball : dist w c + |h / 2| * M_K * M_G ≤ r := by
    have hdw := dist_cidgAdjointBallStep_sub_le hr hΩ hsub hH hcont hMG hLG hMK hLK
      hMK_nonneg hLK_nonneg hMG_nonneg hθ (h / 2) hh_half z hz_half
    have hhalf : |h / 2| = |h| / 2 := by rw [abs_div, abs_two]
    rw [hhalf] at hdw ⊢; linarith [dist_triangle w z c]
  let z' := cidgSymmBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
    hMG_nonneg hθ h hh_contr z hz
  have h2 : IsCoordIncStepForward K H (h / 2) w z' :=
    cidgForwardBallStep_isCoordIncStepForward hr hΩ hsub hH hcont hMG hLG hMK hLK
      hMK_nonneg hLK_nonneg hMG_nonneg hθ (h / 2) hh_half w hw_ball
  have hneg : (-h) / 2 = -(h / 2) := neg_div 2 h
  have h1' : IsCoordIncStepForward K H ((-h) / 2) w z := by
    rw [hneg]; exact (isCoordIncStepAdjoint_iff_forward_neg K H (h / 2) z w).mp h1
  have h2' : IsCoordIncStepAdjoint K H ((-h) / 2) z' w := by
    rw [hneg]
    exact (isCoordIncStepAdjoint_iff_forward_neg K H (-(h / 2)) z' w).mpr
      (by simpa only [neg_neg] using h2)
  exact (eq_cidgSymmBallStep_of_isCoordIncStepSymm hr hΩ hsub hH hcont hMG hLG hMK hLK
    hMK_nonneg hLK_nonneg hMG_nonneg hθ (-h) hh_neg z' hz' hw_mem hz_mem h2' h1').symm

/-- Substep-by-substep exact time-reversal inversion of `cidgSymmBallStep` for
`z ∈ Metric.closedBall c (r / 4)` under `|h / 2| * M_K * M_G ≤ r / 4`. -/
theorem cidgForwardBallStep_cidgAdjointBallStep_neg_of_symm (h : ℝ)
    (hh_contr : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (hh_nh : |-(h / 2)| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r)
    (hz' : dist (cidgSymmBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ h hh_contr z hz) c + |-(h / 2)| * M_K * M_G ≤ r)
    (hw₁ : dist (cidgAdjointBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ (-(h / 2)) hh_nh
      (cidgSymmBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
        hMG_nonneg hθ h hh_contr z hz) hz') c + |-(h / 2)| * M_K * M_G ≤ r) :
    cidgForwardBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ (-(h / 2)) hh_nh
      (cidgAdjointBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
        hMG_nonneg hθ (-(h / 2)) hh_nh
        (cidgSymmBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
          hMG_nonneg hθ h hh_contr z hz) hz') hw₁ = z := by
  let z' := cidgSymmBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
    hMG_nonneg hθ h hh_contr z hz
  let w₁ := cidgAdjointBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
    hMG_nonneg hθ (-(h / 2)) hh_nh z' hz'
  have hh_half := half_contr_of_contr hθ.1 hh_contr
  have hz_half := half_ball_of_ball hMK_nonneg hMG_nonneg hz
  let w := cidgAdjointBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
    hMG_nonneg hθ (h / 2) hh_half z hz_half
  have hw_mem := cidgAdjointBallStep_mem_closedBall hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg
    hLK_nonneg hMG_nonneg hθ (h / 2) hh_half z hz_half
  have hw_ball : dist w c + |h / 2| * M_K * M_G ≤ r := by
    have hdw := dist_cidgAdjointBallStep_sub_le hr hΩ hsub hH hcont hMG hLG hMK hLK
      hMK_nonneg hLK_nonneg hMG_nonneg hθ (h / 2) hh_half z hz_half
    have hhalf : |h / 2| = |h| / 2 := by rw [abs_div, abs_two]
    rw [hhalf] at hdw ⊢; linarith [dist_triangle w z c]
  have hstep_fwd : IsCoordIncStepForward K H (h / 2) w z' :=
    cidgForwardBallStep_isCoordIncStepForward hr hΩ hsub hH hcont hMG hLG hMK hLK
      hMK_nonneg hLK_nonneg hMG_nonneg hθ (h / 2) hh_half w hw_ball
  have hadj := (isCoordIncStepAdjoint_iff_forward_neg K H (-(h / 2)) z' w).mpr
    (by simpa only [neg_neg] using hstep_fwd)
  have hw1_eq : w₁ = w := (eq_cidgAdjointBallStep_of_isCoordIncStepAdjoint hr hΩ hsub hH hcont hMG
    hLG hMK hLK hMK_nonneg hLK_nonneg hMG_nonneg hθ (-(h / 2)) hh_nh z' hz' hw_mem hadj).symm
  have hstep_adj : IsCoordIncStepAdjoint K H (h / 2) z w :=
    cidgAdjointBallStep_isCoordIncStepAdjoint hr hΩ hsub hH hcont hMG hLG hMK hLK
      hMK_nonneg hLK_nonneg hMG_nonneg hθ (h / 2) hh_half z hz_half
  have hfwd_back : IsCoordIncStepForward K H (-(h / 2)) w₁ z := by
    rw [hw1_eq]; exact (isCoordIncStepAdjoint_iff_forward_neg K H (h / 2) z w).mp hstep_adj
  have hz_mem : z ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall]
    have : 0 ≤ |h| * M_K * M_G := mul_nonneg (mul_nonneg (abs_nonneg _) hMK_nonneg) hMG_nonneg
    linarith
  exact (eq_cidgForwardBallStep_of_isCoordIncStepForward hr hΩ hsub hH hcont hMG hLG hMK hLK
    hMK_nonneg hLK_nonneg hMG_nonneg hθ (-(h / 2)) hh_nh w₁ hw₁ hz_mem hfwd_back).symm

/-- At step size `0`, `cidgForwardBallStep` reduces to the identity. -/
@[simp, grind =] lemma cidgForwardBallStep_zero
    (hh_contr : |(0 : ℝ)| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |(0 : ℝ)| * M_K * M_G ≤ r) :
    cidgForwardBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ 0 hh_contr z hz = z := by
  have hz_mem : z ∈ Metric.closedBall c r := by simpa [Metric.mem_closedBall] using hz
  exact (eq_cidgForwardBallStep_of_isCoordIncStepForward hr hΩ hsub hH hcont hMG hLG hMK hLK
    hMK_nonneg hLK_nonneg hMG_nonneg hθ 0 hh_contr z hz hz_mem
    ((isCoordIncStepForward_zero_iff K H).mpr rfl)).symm

/-- At step size `0`, `cidgAdjointBallStep` reduces to the identity. -/
@[simp, grind =] lemma cidgAdjointBallStep_zero
    (hh_contr : |(0 : ℝ)| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |(0 : ℝ)| * M_K * M_G ≤ r) :
    cidgAdjointBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ 0 hh_contr z hz = z := by
  have hz_mem : z ∈ Metric.closedBall c r := by simpa [Metric.mem_closedBall] using hz
  exact (eq_cidgAdjointBallStep_of_isCoordIncStepAdjoint hr hΩ hsub hH hcont hMG hLG hMK hLK
    hMK_nonneg hLK_nonneg hMG_nonneg hθ 0 hh_contr z hz hz_mem
    ((isCoordIncStepAdjoint_zero_iff K H).mpr rfl)).symm

/-- At step size `0`, `cidgSymmBallStep` reduces to the identity. -/
@[simp, grind =] lemma cidgSymmBallStep_zero
    (hh_contr : |(0 : ℝ)| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |(0 : ℝ)| * M_K * M_G ≤ r) :
    cidgSymmBallStep hr hΩ hsub hH hcont hMG hLG hMK hLK hMK_nonneg hLK_nonneg
      hMG_nonneg hθ 0 hh_contr z hz = z := by
  have hz_mem : z ∈ Metric.closedBall c r := by simpa [Metric.mem_closedBall] using hz
  have h1 : IsCoordIncStepAdjoint K H ((0 : ℝ) / 2) z z := by
    rw [zero_div]; exact (isCoordIncStepAdjoint_zero_iff K H).mpr rfl
  have h2 : IsCoordIncStepForward K H ((0 : ℝ) / 2) z z := by
    rw [zero_div]; exact (isCoordIncStepForward_zero_iff K H).mpr rfl
  exact (eq_cidgSymmBallStep_of_isCoordIncStepSymm hr hΩ hsub hH hcont hMG hLG hMK hLK
    hMK_nonneg hLK_nonneg hMG_nonneg hθ 0 hh_contr z hz hz_mem hz_mem h1 h2).symm

end BallProps

end BallSolvability

/-! ### Concrete Nonlinear Banach-Solvability Witness -/

section Witnesses

private noncomputable def cubicQuarticEnergyBall (w : Fin 2 → ℝ) : ℝ :=
  w 0 ^ 2 * w 1 + w 1 ^ 4 / 4

private lemma cubicQuarticEnergyBall_eq :
    cubicQuarticEnergyBall =
      fun y : Fin 2 → ℝ ↦ (y 0 * y 0) * y 1 + (1 / 4 : ℝ) * ((y 1 * y 1) * (y 1 * y 1)) :=
  funext fun y ↦ by simp only [cubicQuarticEnergyBall]; ring

private lemma differentiable_cubicQuarticEnergyBall :
    Differentiable ℝ cubicQuarticEnergyBall := fun w ↦ by
  have h0 := (hasFDerivAt_apply (𝕜 := ℝ) 0 w).differentiableAt
  have h1 := (hasFDerivAt_apply (𝕜 := ℝ) 1 w).differentiableAt
  rw [cubicQuarticEnergyBall_eq]
  exact ((h0.fun_mul h0).fun_mul h1).add
    (((h1.fun_mul h1).fun_mul (h1.fun_mul h1)).const_mul (1 / 4 : ℝ))

private lemma partialDeriv_cubicQuarticEnergyBall (i : Fin 2) (w : Fin 2 → ℝ) :
    Dynamics.partialDeriv i cubicQuarticEnergyBall w =
      (if i = 0 then 1 else 0) * (2 * w 0 * w 1) +
        (if i = 1 then 1 else 0) * (w 0 ^ 2 + w 1 ^ 3) := by
  have h0 := (hasFDerivAt_apply (𝕜 := ℝ) 0 w).differentiableAt
  have h1 := (hasFDerivAt_apply (𝕜 := ℝ) 1 w).differentiableAt
  rw [cubicQuarticEnergyBall_eq, Dynamics.partialDeriv_add i ((h0.fun_mul h0).fun_mul h1)
      (((h1.fun_mul h1).fun_mul (h1.fun_mul h1)).const_mul (1 / 4 : ℝ)),
    Dynamics.partialDeriv_mul i (h0.fun_mul h0) h1, Dynamics.partialDeriv_mul i h0 h0,
    Dynamics.partialDeriv_const_mul i (1 / 4 : ℝ),
    Dynamics.partialDeriv_mul i (h1.fun_mul h1) (h1.fun_mul h1), Dynamics.partialDeriv_mul i h1 h1]
  fin_cases i <;> simp only [Fin.reduceFinMk]
  · rw [Dynamics.partialDeriv_coord_self 0 w,
      Dynamics.partialDeriv_coord_of_ne (zero_ne_one : (0 : Fin 2) ≠ 1) w]
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte]; ring
  · rw [Dynamics.partialDeriv_coord_of_ne (one_ne_zero : (1 : Fin 2) ≠ 0) w,
      Dynamics.partialDeriv_coord_self 1 w]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]; ring

private lemma partialDeriv_zero_cubicQuarticEnergyBall (w : Fin 2 → ℝ) :
    Dynamics.partialDeriv 0 cubicQuarticEnergyBall w = 2 * w 0 * w 1 := by
  simpa using partialDeriv_cubicQuarticEnergyBall 0 w

private lemma partialDeriv_one_cubicQuarticEnergyBall (w : Fin 2 → ℝ) :
    Dynamics.partialDeriv 1 cubicQuarticEnergyBall w = w 0 ^ 2 + w 1 ^ 3 := by
  simpa using partialDeriv_cubicQuarticEnergyBall 1 w

private lemma cubicQuarticEnergyBall_grad_bounds :
    (∀ x ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1, ‖Dynamics.grad cubicQuarticEnergyBall x‖ ≤ 2) ∧
    (∀ x ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1, ∀ y ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1,
      ‖Dynamics.grad cubicQuarticEnergyBall x - Dynamics.grad cubicQuarticEnergyBall y‖ ≤
        5 * ‖x - y‖) := by
  have coord_abs : ∀ z ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1, ∀ i : Fin 2, |z i| ≤ 1 :=
    fun z hz i ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm z i).trans hz
  refine ⟨fun x hx ↦ (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_,
      fun x hx y hy ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_⟩
  · have hx0 := coord_abs x hx 0; have hx1 := coord_abs x hx 1
    fin_cases i <;> simp only [Fin.reduceFinMk]
    · rw [Dynamics.grad_apply, partialDeriv_zero_cubicQuarticEnergyBall, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
      nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
    · rw [Dynamics.grad_apply, partialDeriv_one_cubicQuarticEnergyBall, Real.norm_eq_abs]
      have h1 : x 0 ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx0]
      have h2 : |x 1 ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx1
      linarith [abs_add_le (x 0 ^ 2) (x 1 ^ 3), abs_of_nonneg (sq_nonneg (x 0))]
  · have hx0 := coord_abs x hx 0; have hx1 := coord_abs x hx 1
    have hy0 := coord_abs y hy 0; have hy1 := coord_abs y hy 1
    have hd0 : |x 0 - y 0| ≤ ‖x - y‖ := Real.norm_eq_abs _ ▸ norm_le_pi_norm (x - y) 0
    have hd1 : |x 1 - y 1| ≤ ‖x - y‖ := Real.norm_eq_abs _ ▸ norm_le_pi_norm (x - y) 1
    fin_cases i <;> simp only [Fin.reduceFinMk]
    · rw [Pi.sub_apply, Dynamics.grad_apply, Dynamics.grad_apply,
        partialDeriv_zero_cubicQuarticEnergyBall, partialDeriv_zero_cubicQuarticEnergyBall,
        Real.norm_eq_abs, show 2 * x 0 * x 1 - 2 * y 0 * y 1 =
          2 * (x 0 - y 0) * x 1 + 2 * y 0 * (x 1 - y 1) by ring]
      calc |2 * (x 0 - y 0) * x 1 + 2 * y 0 * (x 1 - y 1)|
          ≤ 2 * |x 0 - y 0| * |x 1| + 2 * |y 0| * |x 1 - y 1| := by
            simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
              abs_add_le (2 * (x 0 - y 0) * x 1) (2 * y 0 * (x 1 - y 1))
        _ ≤ 2 * ‖x - y‖ * 1 + 2 * 1 * ‖x - y‖ := add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left hd0 (by norm_num)) hx1 (abs_nonneg _)
              (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left hy0 (by norm_num)) hd1 (abs_nonneg _)
              (by positivity))
        _ ≤ 5 * ‖x - y‖ := by linarith [norm_nonneg (x - y)]
    · rw [Pi.sub_apply, Dynamics.grad_apply, Dynamics.grad_apply,
        partialDeriv_one_cubicQuarticEnergyBall, partialDeriv_one_cubicQuarticEnergyBall,
        Real.norm_eq_abs, show (x 0 ^ 2 + x 1 ^ 3) - (y 0 ^ 2 + y 1 ^ 3) =
          (x 0 + y 0) * (x 0 - y 0) + (x 1 ^ 2 + x 1 * y 1 + y 1 ^ 2) * (x 1 - y 1) by ring]
      have hxy0 : |x 0 + y 0| ≤ 2 := (abs_add_le _ _).trans (by linarith)
      have hxy1 : |x 1 ^ 2 + x 1 * y 1 + y 1 ^ 2| ≤ 3 := by
        have hx1sq : x 1 ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx1]
        have hy1sq : y 1 ^ 2 ≤ 1 := by nlinarith [abs_le.mp hy1]
        have hmul1 : |x 1 * y 1| ≤ 1 := by
          rw [abs_mul]; nlinarith [abs_nonneg (x 1), abs_nonneg (y 1)]
        calc |x 1 ^ 2 + x 1 * y 1 + y 1 ^ 2|
            ≤ |x 1 ^ 2 + x 1 * y 1| + |y 1 ^ 2| := abs_add_le _ _
          _ ≤ x 1 ^ 2 + |x 1 * y 1| + y 1 ^ 2 := by
            linarith [abs_add_le (x 1 ^ 2) (x 1 * y 1),
              abs_of_nonneg (sq_nonneg (x 1)), abs_of_nonneg (sq_nonneg (y 1))]
          _ ≤ 3 := by linarith
      calc |(x 0 + y 0) * (x 0 - y 0) + (x 1 ^ 2 + x 1 * y 1 + y 1 ^ 2) * (x 1 - y 1)|
          ≤ |x 0 + y 0| * |x 0 - y 0| + |x 1 ^ 2 + x 1 * y 1 + y 1 ^ 2| * |x 1 - y 1| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ 2 * ‖x - y‖ + 3 * ‖x - y‖ := add_le_add
            (mul_le_mul hxy0 hd0 (abs_nonneg _) (by norm_num))
            (mul_le_mul hxy1 hd1 (abs_nonneg _) (by norm_num))
        _ = 5 * ‖x - y‖ := by ring

/-- Positive local Banach-solvability witness: `cidgSymmBallStep` is non-vacuously instantiated on
the nonlinear non-separable 2D Hamiltonian `H(x, y) = x^2 * y + y^4 / 4` and skew operator
`Dynamics.stdSymplecticMatrix2D` on `Metric.closedBall 0 1`, producing a nontrivial step
(`z' ≠ z`) that conserves energy (`H z' = H z`). -/
theorem exists_cidgSymmBallStep_stdSymplectic2D_nontrivial :
    ∃ (H : (Fin 2 → ℝ) → ℝ) (z z' : Fin 2 → ℝ),
      H = (fun w ↦ w 0 ^ 2 * w 1 + w 1 ^ 4 / 4) ∧ z' ≠ z ∧
      IsCoordIncStepSymm (fun _ ↦ Dynamics.stdSymplecticMatrix2D) H (1 / 16) z z' ∧
      H z' = H z := by
  have hDiff : DifferentiableOn ℝ cubicQuarticEnergyBall Set.univ :=
    differentiable_cubicQuarticEnergyBall.differentiableOn
  have hCont : ∀ i : Fin 2, ContinuousOn (Dynamics.partialDeriv i cubicQuarticEnergyBall)
      (Metric.closedBall 0 1) := fun i ↦ by
    fin_cases i
    · change ContinuousOn (Dynamics.partialDeriv 0 cubicQuarticEnergyBall) _
      rw [show Dynamics.partialDeriv 0 cubicQuarticEnergyBall = fun w ↦ 2 * w 0 * w 1 from
        funext partialDeriv_zero_cubicQuarticEnergyBall]
      fun_prop
    · change ContinuousOn (Dynamics.partialDeriv 1 cubicQuarticEnergyBall) _
      rw [show Dynamics.partialDeriv 1 cubicQuarticEnergyBall = fun w ↦ w 0 ^ 2 + w 1 ^ 3 from
        funext partialDeriv_one_cubicQuarticEnergyBall]
      fun_prop
  have hMK : ∀ _ ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1, ∀ v : Fin 2 → ℝ,
      ‖Dynamics.stdSymplecticMatrix2D.mulVec v‖ ≤ 1 * ‖v‖ := fun _ _ v ↦ by
    rw [one_mul]; refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
    fin_cases i <;> simp only [Fin.reduceFinMk]
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Dynamics.stdSymplecticMatrix2D_apply,
        Real.norm_eq_abs] using norm_le_pi_norm v 1
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Dynamics.stdSymplecticMatrix2D_apply,
        Real.norm_eq_abs] using norm_le_pi_norm v 0
  have hLK : ∀ x ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1,
      ∀ y ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1, ∀ v : Fin 2 → ℝ,
      ‖(Dynamics.stdSymplecticMatrix2D - Dynamics.stdSymplecticMatrix2D).mulVec v‖ ≤
        0 * ‖x - y‖ * ‖v‖ := fun _ _ _ _ v ↦ by simp
  let z : Fin 2 → ℝ := ![1 / 8, 1 / 8]
  have hz_ball : dist z 0 + |(1 / 16 : ℝ)| * 1 * 2 ≤ 1 := by
    have hz_norm : dist z 0 = 1 / 8 := by
      rw [dist_zero_right]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_) ?_
      · fin_cases i <;> norm_num [z, Real.norm_eq_abs]
      · simpa [z, Real.norm_eq_abs] using norm_le_pi_norm z 0
    rw [hz_norm]; norm_num
  let z' := cidgSymmBallStep (K := fun _ ↦ Dynamics.stdSymplecticMatrix2D)
    (H := cubicQuarticEnergyBall) (Ω := Set.univ) (c := 0) (r := 1)
    (M_G := 2) (L_G := 5) (M_K := 1) (L_K := 0) (θ := 1 / 2)
    zero_lt_one isOpen_univ (Set.subset_univ _) hDiff hCont
    cubicQuarticEnergyBall_grad_bounds.1 cubicQuarticEnergyBall_grad_bounds.2 hMK hLK
    zero_le_one le_rfl (by norm_num) ⟨by norm_num, by norm_num⟩ (1 / 16) (by norm_num) z hz_ball
  have hsymm : IsCoordIncStepSymm (fun _ ↦ Dynamics.stdSymplecticMatrix2D)
      cubicQuarticEnergyBall (1 / 16) z z' :=
    cidgSymmBallStep_isCoordIncStepSymm (θ := 1 / 2) zero_lt_one isOpen_univ
      (Set.subset_univ _) hDiff hCont cubicQuarticEnergyBall_grad_bounds.1
      cubicQuarticEnergyBall_grad_bounds.2 hMK hLK zero_le_one le_rfl (by norm_num)
      ⟨by norm_num, by norm_num⟩ (1 / 16) (by norm_num) z hz_ball
  refine ⟨cubicQuarticEnergyBall, z, z', rfl, fun hzz' ↦ ?_, hsymm,
    hsymm.energy_eq Dynamics.isSkewSymmetricOperatorField_const_stdSymplecticMatrix2D⟩
  rcases hsymm with ⟨w, hw1, hw2⟩; rw [hzz'] at hw2
  have h1 := (isCoordIncStepAdjoint_iff (K := fun _ ↦ Dynamics.stdSymplecticMatrix2D)
    (H := cubicQuarticEnergyBall)).mp hw1
  have h2 := (isCoordIncStepForward_iff (K := fun _ ↦ Dynamics.stdSymplecticMatrix2D)
    (H := cubicQuarticEnergyBall)).mp hw2
  have hsum : (w - z) + (z - w) = (1 / 16 : ℝ) • Dynamics.stdSymplecticMatrix2D.mulVec
      (coordIncDiscreteGrad cubicQuarticEnergyBall z w) := by
    rw [h1, h2, ← add_smul]; norm_num
  have hmul0 : Dynamics.stdSymplecticMatrix2D.mulVec
      (coordIncDiscreteGrad cubicQuarticEnergyBall z w) = 0 := by
    have hzero : (w - z) + (z - w) = 0 := by abel
    rw [hzero] at hsum
    exact (smul_eq_zero.mp hsum.symm).resolve_left (by norm_num)
  have hg_zero : coordIncDiscreteGrad cubicQuarticEnergyBall z w = 0 := by
    ext i; fin_cases i
    · change coordIncDiscreteGrad cubicQuarticEnergyBall z w 0 = 0
      have hr1 := congrFun hmul0 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Dynamics.stdSymplecticMatrix2D_apply]
        using hr1
    · change coordIncDiscreteGrad cubicQuarticEnergyBall z w 1 = 0
      have hr0 := congrFun hmul0 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Dynamics.stdSymplecticMatrix2D_apply]
        using hr0
  rw [hg_zero, Matrix.mulVec_zero, smul_zero, sub_eq_zero] at h1
  rw [h1, coordIncDiscreteGrad_self] at hg_zero
  have hz0 := congrFun hg_zero 0
  rw [Dynamics.grad_apply, partialDeriv_zero_cubicQuarticEnergyBall] at hz0
  norm_num [z] at hz0

end Witnesses

end NumericalAnalysis
