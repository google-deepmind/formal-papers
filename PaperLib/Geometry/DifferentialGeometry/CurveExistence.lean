/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fundamental Theorem of Space Curves (Existence and Cauchy Initial-Value Uniqueness)

Building on `PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem` (and the underlying
Frenet–Serret ODE integration in `PaperLib.Geometry.DifferentialGeometry.BonnetTheorem`), this
module packages the open-interval existence and Cauchy initial-value uniqueness halves of the
Fundamental Theorem of Space Curves in `EuclideanSpace ℝ (Fin 3)` ($\mathbb{R}^3$):

1. **Global Frenet–Serret frame ODE existence on an open interval $(a, b)$**:
   `InnerProductGeometry.exists_frenetFrame_ode_on_Ioo` specializes
   `InnerProductGeometry.exists_frenetFrame_ode_on_open_convex` to $(a, b)$.
2. **$C^3$ curve existence and Cauchy IVP uniqueness**:
   `InnerProductGeometry.exists_unitSpeed_curve_of_curvature_torsion_ivp` specializes
   `InnerProductGeometry.exists_unitSpeed_curve_of_contDiffOn_one_continuousOn` to $(a, b)$,
   yielding `exists_unitSpeed_curve_of_curvature_torsion_on_Ioo`; pairing with
   `InnerProductGeometry.existsUnique_rigidMotion_of_frenet_eqOn_Ioo` gives Cauchy initial-value
   uniqueness `InnerProductGeometry.eqOn_unitSpeed_curve_of_curvature_torsion_ivp`.
3. **Benchmarks and hypothesis sharpness**: we verify non-uniqueness when the initial position is
   omitted (parallel translates of `unitSpeedHelix 1 1`) and sharpness of the positivity
   requirement $\kappa > 0$ (`¬ ∃ γ, frenetCurvature γ s = c` for any $c < 0$).

## Main declarations

- `InnerProductGeometry.exists_frenetFrame_ode_on_Ioo`: global existence of a right-handed
  orthonormal moving frame $(T, N, B)$ solving the Frenet–Serret ODE on $(a, b)$ from an initial
  frame at $s_0 \in (a, b)$.
- `InnerProductGeometry.eqOn_unitSpeed_curve_of_curvature_torsion_ivp`: Cauchy initial-value
  uniqueness on $(a, b)$ for $C^3$ unit-speed space curves with prescribed curvature, torsion,
  initial point, tangent, and principal normal.
- `InnerProductGeometry.exists_unitSpeed_curve_of_curvature_torsion_ivp`: existence of a $C^3$
  unit-speed space curve on $(a, b)$ solving the Frenet–Serret initial-value problem.
- `InnerProductGeometry.exists_unitSpeed_curve_of_curvature_torsion_on_Ioo`: unconditional
  existence of a $C^3$ unit-speed space curve on $(a, b)$ with prescribed $C^1$ curvature
  $\kappa > 0$ and continuous torsion $\tau$.
- `InnerProductGeometry.exists_ne_unitSpeed_curves_same_curvature_torsion`,
  `InnerProductGeometry.not_exists_curve_frenetCurvature_neg`: benchmark non-uniqueness without
  initial data and curvature-nonnegativity sharpness witness.

## References

* Muhittin Evren Aydin, Aykut Has, Beyhan Yilmaz, *A non-Newtonian approach in differential
  geometry of curves: multiplicative rectifying curves*, arXiv:2307.16782 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set Topology WithLp
open scoped ContDiff EuclideanSpace RealInnerProductSpace

namespace InnerProductGeometry

section CurveExistence

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **Existence of Frenet–Serret frame solutions on an open interval**: given continuous curvature
and torsion functions $\kappa, \tau : \mathbb{R} \to \mathbb{R}$ on an open interval $(a, b)$,
a base point $s_0 \in (a, b)$, and an initial right-handed orthonormal frame $(t_0, n_0, b_0)$,
there exist moving vectors $T, N, B : \mathbb{R} \to \mathbb{R}^3$ satisfying the Frenet–Serret
ODEs on $(a, b)$, matching $(t_0, n_0, b_0)$ at $s_0$, and forming a right-handed orthonormal
frame at every $s \in (a, b)$. -/
theorem exists_frenetFrame_ode_on_Ioo {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    {κ τ : ℝ → ℝ} (hκ : ContinuousOn κ (Ioo a b)) (hτ : ContinuousOn τ (Ioo a b))
    {t₀ n₀ b₀ : ℝ³} (hf₀ : IsRightHandedFrame3 t₀ n₀ b₀) :
    ∃ T N B : ℝ → ℝ³,
      T s₀ = t₀ ∧ N s₀ = n₀ ∧ B s₀ = b₀ ∧
      (∀ s ∈ Ioo a b, HasDerivAt T (κ s • N s) s) ∧
      (∀ s ∈ Ioo a b, HasDerivAt N (-(κ s • T s) + τ s • B s) s) ∧
      (∀ s ∈ Ioo a b, HasDerivAt B (-(τ s • N s)) s) ∧
      (∀ s ∈ Ioo a b, IsRightHandedFrame3 (T s) (N s) (B s)) :=
  exists_frenetFrame_ode_on_open_convex isOpen_Ioo (convex_Ioo a b) hs₀ hκ hτ hf₀

/-- **Cauchy initial-value uniqueness for space curves on an open interval**: if two $C^3$
unit-speed curves $\gamma_1, \gamma_2 : \mathbb{R} \to \mathbb{R}^3$ on $(a, b)$ have the same
strictly positive curvature and the same torsion on $(a, b)$, and agree in position, unit
tangent, and principal normal at a base point $s_0 \in (a, b)$, then $\gamma_1(s) = \gamma_2(s)$
for all $s \in (a, b)$. -/
theorem eqOn_unitSpeed_curve_of_curvature_torsion_ivp {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    {γ₁ γ₂ : ℝ → ℝ³} (hγ₁ : ContDiffOn ℝ 3 γ₁ (Ioo a b)) (hγ₂ : ContDiffOn ℝ 3 γ₂ (Ioo a b))
    (hs₁ : ∀ s ∈ Ioo a b, ‖deriv γ₁ s‖ = 1) (hs₂ : ∀ s ∈ Ioo a b, ‖deriv γ₂ s‖ = 1)
    (hκpos : ∀ s ∈ Ioo a b, 0 < frenetCurvature γ₁ s)
    (hκeq : ∀ s ∈ Ioo a b, frenetCurvature γ₁ s = frenetCurvature γ₂ s)
    (hτeq : ∀ s ∈ Ioo a b, frenetTorsion γ₁ s = frenetTorsion γ₂ s)
    (hp₀ : γ₁ s₀ = γ₂ s₀) (ht₀ : curveTangent γ₁ s₀ = curveTangent γ₂ s₀)
    (hn₀ : principalNormal γ₁ s₀ = principalNormal γ₂ s₀) :
    ∀ s ∈ Ioo a b, γ₁ s = γ₂ s := by
  obtain ⟨⟨ρ, c⟩, ⟨hdet, heq⟩, _⟩ := existsUnique_rigidMotion_of_frenet_eqOn_Ioo hs₀ hγ₁ hγ₂
    hs₁ hs₂ hκpos hκeq hτeq
  have hreg₁ : deriv γ₁ s₀ ≠ 0 := (frenetCurvature_pos_iff.mp (hκpos s₀ hs₀)).1
  have hacc₁ : curveNormalAccel γ₁ s₀ ≠ 0 := (frenetCurvature_pos_iff.mp (hκpos s₀ hs₀)).2
  have hreg₂ : deriv γ₂ s₀ ≠ 0 :=
    (frenetCurvature_pos_iff.mp ((hκeq s₀ hs₀) ▸ hκpos s₀ hs₀)).1
  have hacc₂ : curveNormalAccel γ₂ s₀ ≠ 0 :=
    (frenetCurvature_pos_iff.mp ((hκeq s₀ hs₀) ▸ hκpos s₀ hs₀)).2
  have hf₁ := isRightHandedFrame3_frenetFrame hreg₁ hacc₁
  have hf₂ := isRightHandedFrame3_frenetFrame hreg₂ hacc₂
  have hb₀ : curveBinormal γ₁ s₀ = curveBinormal γ₂ s₀ := by
    rw [curveBinormal_eq_cross3, curveBinormal_eq_cross3, ht₀, hn₀]
  have hρ_uniq := hf₁.existsUnique_linearIsometryEquiv_det_one hf₂
  have hρ_is_id : ρ = LinearIsometryEquiv.refl ℝ ℝ³ := by
    have hopen : IsOpen (Ioo a b) := isOpen_Ioo
    have hev : (fun s ↦ ρ (γ₁ s) + c) =ᶠ[nhds s₀] γ₂ :=
      Filter.eventually_of_mem (hopen.mem_nhds hs₀) fun s hs ↦ (heq s hs).symm
    have hγ₁_at : ContDiffAt ℝ 3 γ₁ s₀ := hγ₁.contDiffAt (hopen.mem_nhds hs₀)
    have hTρ : ρ (curveTangent γ₁ s₀) = curveTangent γ₂ s₀ := by
      have h1 := curveTangent_rigidMotion ρ.toLinearIsometry c
        (hγ₁_at.differentiableAt (by norm_num))
      have h2 : curveTangent (fun s ↦ ρ (γ₁ s) + c) s₀ = curveTangent γ₂ s₀ := by
        simp only [curveTangent_def, hev.deriv_eq]
      exact h1.symm.trans h2
    have hNρ : ρ (principalNormal γ₁ s₀) = principalNormal γ₂ s₀ := by
      have h1 := principalNormal_rigidMotion ρ.toLinearIsometry c (hγ₁_at.of_le (by norm_num))
      have h2 : principalNormal (fun s ↦ ρ (γ₁ s) + c) s₀ = principalNormal γ₂ s₀ := by
        have hev_d : deriv (fun s ↦ ρ (γ₁ s) + c) =ᶠ[nhds s₀] deriv γ₂ := hev.deriv
        simp only [principalNormal_def, curveNormalAccel_def, hev.deriv_eq, hev_d.deriv_eq]
      exact h1.symm.trans h2
    have hBρ : ρ (curveBinormal γ₁ s₀) = curveBinormal γ₂ s₀ := by
      rw [curveBinormal_eq_cross3, ← cross3_linearIsometryEquiv_of_det_one hdet,
        hTρ, hNρ, ← curveBinormal_eq_cross3]
    have hid_det : (LinearIsometryEquiv.refl ℝ ℝ³).toLinearMap.det = 1 := by simp
    exact hρ_uniq.unique ⟨hdet, hTρ, hNρ, hBρ⟩
      ⟨hid_det, ht₀, hn₀, hb₀⟩
  have hc_zero : c = 0 := by
    have hpt := heq s₀ hs₀
    rw [hρ_is_id, LinearIsometryEquiv.coe_refl, id_eq, hp₀] at hpt
    exact add_eq_left.mp hpt.symm
  intro s hs
  have hpt := heq s hs
  rw [hρ_is_id, hc_zero, LinearIsometryEquiv.coe_refl, id_eq, add_zero] at hpt
  exact hpt.symm

/-- **Fundamental Theorem of Space Curves (Existence for the Cauchy IVP)**: given a $C^1$
strictly positive curvature function $\kappa : \mathbb{R} \to \mathbb{R}$ and continuous torsion
$\tau : \mathbb{R} \to \mathbb{R}$ on an open interval $(a, b)$, a base point $s_0 \in (a, b)$,
an initial position $p_0 \in \mathbb{R}^3$, and an initial right-handed orthonormal frame
$(t_0, n_0, b_0)$, there exists a $C^3$ unit-speed space curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ on $(a, b)$ satisfying $\gamma(s_0) = p_0$,
$(T_\gamma(s_0), N_\gamma(s_0), B_\gamma(s_0)) = (t_0, n_0, b_0)$, $\kappa_\gamma(s) = \kappa(s)$,
and $\tau_\gamma(s) = \tau(s)$ for all $s \in (a, b)$. -/
theorem exists_unitSpeed_curve_of_curvature_torsion_ivp {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    {κ τ : ℝ → ℝ} (hκ : ContDiffOn ℝ 1 κ (Ioo a b)) (hκ_pos : ∀ s ∈ Ioo a b, 0 < κ s)
    (hτ : ContinuousOn τ (Ioo a b)) (p₀ : ℝ³) {t₀ n₀ b₀ : ℝ³}
    (hf₀ : IsRightHandedFrame3 t₀ n₀ b₀) :
    ∃ γ : ℝ → ℝ³,
      ContDiffOn ℝ 3 γ (Ioo a b) ∧
      (∀ s ∈ Ioo a b, ‖deriv γ s‖ = 1) ∧
      γ s₀ = p₀ ∧
      curveTangent γ s₀ = t₀ ∧
      principalNormal γ s₀ = n₀ ∧
      curveBinormal γ s₀ = b₀ ∧
      (∀ s ∈ Ioo a b, frenetCurvature γ s = κ s) ∧
      (∀ s ∈ Ioo a b, frenetTorsion γ s = τ s) :=
  exists_unitSpeed_curve_of_contDiffOn_one_continuousOn isOpen_Ioo (convex_Ioo a b) hs₀ hκ hκ_pos
    hτ p₀ hf₀

/-- **Fundamental Theorem of Space Curves (Unconditional Existence on an Open Interval)**:
for any open interval $(a, b)$ with $a < b$, any $C^1$ strictly positive function
$\kappa : \mathbb{R} \to \mathbb{R}$ on $(a, b)$, and any continuous function
$\tau : \mathbb{R} \to \mathbb{R}$ on $(a, b)$, there exists a $C^3$ unit-speed space curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ on $(a, b)$ with $\kappa_\gamma(s) = \kappa(s)$ and
$\tau_\gamma(s) = \tau(s)$ for all $s \in (a, b)$. -/
theorem exists_unitSpeed_curve_of_curvature_torsion_on_Ioo {a b : ℝ} (hab : a < b)
    {κ τ : ℝ → ℝ} (hκ : ContDiffOn ℝ 1 κ (Ioo a b)) (hκ_pos : ∀ s ∈ Ioo a b, 0 < κ s)
    (hτ : ContinuousOn τ (Ioo a b)) :
    ∃ γ : ℝ → ℝ³,
      ContDiffOn ℝ 3 γ (Ioo a b) ∧
      (∀ s ∈ Ioo a b, ‖deriv γ s‖ = 1) ∧
      (∀ s ∈ Ioo a b, frenetCurvature γ s = κ s) ∧
      (∀ s ∈ Ioo a b, frenetTorsion γ s = τ s) := by
  let s₀ : ℝ := (a + b) / 2
  have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  obtain ⟨γ, hcd, hspd, _, _, _, _, hκeq, hτeq⟩ :=
    exists_unitSpeed_curve_of_curvature_torsion_ivp hs₀ hκ hκ_pos hτ 0
      isRightHandedFrame3_basisFun
  exact ⟨γ, hcd, hspd, hκeq, hτeq⟩

/-- **Non-uniqueness without initial position**: there exist distinct globally $C^3$ unit-speed
space curves having identical constant curvature $1 > 0$ and torsion $1$. -/
theorem exists_ne_unitSpeed_curves_same_curvature_torsion :
    ∃ γ₁ γ₂ : ℝ → ℝ³,
      ContDiff ℝ 3 γ₁ ∧ ContDiff ℝ 3 γ₂ ∧
      (∀ s : ℝ, ‖deriv γ₁ s‖ = 1) ∧ (∀ s : ℝ, ‖deriv γ₂ s‖ = 1) ∧
      (∀ s : ℝ, frenetCurvature γ₁ s = 1) ∧ (∀ s : ℝ, frenetCurvature γ₂ s = 1) ∧
      (∀ s : ℝ, frenetTorsion γ₁ s = 1) ∧ (∀ s : ℝ, frenetTorsion γ₂ s = 1) ∧
      γ₁ ≠ γ₂ := by
  let v : ℝ³ := EuclideanSpace.single 0 1
  let γ₁ : ℝ → ℝ³ := unitSpeedHelix 1 1
  let γ₂ : ℝ → ℝ³ := fun s ↦ unitSpeedHelix 1 1 s + v
  have h1 := isUnitSpeedHelix_iff.mp (isUnitSpeedHelix_unitSpeedHelix one_pos 1)
  have hv0 : v ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : ℝ³ ↦ x.ofLp 0) h
    simp [v] at h0
  refine ⟨γ₁, γ₂, contDiff_unitSpeedHelix 1 1,
    (contDiff_unitSpeedHelix 1 1).add contDiff_const, h1.2.2.1, ?_, h1.2.2.2.1, ?_,
    h1.2.2.2.2, ?_, ?_⟩
  · intro s
    have hd : deriv γ₂ s = deriv γ₁ s := by
      have h : HasDerivAt γ₂ (deriv γ₁ s) s :=
        ((contDiff_unitSpeedHelix 1 1 (n := 1)).differentiable
          one_ne_zero s).hasDerivAt.add_const v
      exact h.deriv
    rw [hd, h1.2.2.1 s]
  · intro s
    have h := frenetCurvature_rigidMotion (LinearIsometry.id (R := ℝ) (E := ℝ³)) v
      ((contDiff_unitSpeedHelix 1 1 (n := 2)).contDiffAt (x := s))
    simpa [γ₂, γ₁, h1.2.2.2.1 s] using h
  · intro s
    have hreg : deriv γ₁ s ≠ 0 := by
      intro h0
      have hn := h1.2.2.1 s
      rw [h0, norm_zero] at hn
      norm_num at hn
    have hacc : curveNormalAccel γ₁ s ≠ 0 :=
      (frenetCurvature_pos_iff.mp (by rw [h1.2.2.2.1 s]; exact one_pos)).2
    have hdet : (LinearIsometryEquiv.refl ℝ ℝ³).toLinearMap.det = 1 := by simp
    have h := frenetTorsion_rigidMotion_of_det_one hdet v
      ((contDiff_unitSpeedHelix 1 1 (n := 3)).contDiffAt (x := s)) hreg hacc
    simpa [γ₂, γ₁, h1.2.2.2.2 s] using h
  · intro heq
    have h0 := congrFun heq 0
    have hz : γ₁ 0 + v = γ₁ 0 := by simpa [γ₂, γ₁] using h0.symm
    exact hv0 (add_eq_left.mp hz)

/-- **Sharpness of positivity $\kappa > 0$**: no space curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ can achieve a negative Frenet curvature $c < 0$ at any
parameter $s \in \mathbb{R}$. -/
theorem not_exists_curve_frenetCurvature_neg {c : ℝ} (hc : c < 0) (s : ℝ) :
    ¬ ∃ γ : ℝ → ℝ³, frenetCurvature γ s = c := by
  rintro ⟨γ, hγ⟩
  linarith [frenetCurvature_nonneg γ s]

end CurveExistence

end InnerProductGeometry
