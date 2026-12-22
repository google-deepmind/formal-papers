module

public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ThetaSystem

import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity

/-!
# Normalized Complex Differential System and Real-Axis Restriction of Jacobi Elliptic Functions

For a real elliptic modulus `k : ℝ` with `k ^ 2 < 1`, this module identifies the unnormalized
parameters `jacobiQuadParam k = k ^ 2` and `jacobiDerivScale k = 1` by comparing the real and
purely imaginary quarter-periods via Gronwall uniqueness and strict monotonicity of `legendreK`,
and establishes:

1. `JacobiElliptic.complexJacobiDn_sq_add_sq_mul_complexJacobiSn_sq`:
   `dn(z, k)^2 + k^2 sn(z, k)^2 = 1` on `{z : ℂ | |z.im| < legendreK (complementaryModulus k)}`.
2. `JacobiElliptic.complexJacobiSn_ofReal`, `JacobiElliptic.complexJacobiCn_ofReal`,
   `JacobiElliptic.complexJacobiDn_ofReal`: agreement of the complex Jacobi elliptic functions
   with `TauCeti.Real.jacobiSn`, `jacobiCn`, and `jacobiDn` along `ℝ`.
3. `JacobiElliptic.hasDerivAt_complexJacobiSn`, `JacobiElliptic.hasDerivAt_complexJacobiCn`,
   `JacobiElliptic.hasDerivAt_complexJacobiDn`: the normalized complex differential system
   `sn' = cn dn`, `cn' = -sn dn`, `dn' = -k^2 sn cn` on the horizontal strip.

## Source correspondence

- E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §§22.3–22.4 (normalization of theta quotients and real-axis agreement).

## References

* Luc Haine, *On a generalization of Jacobi's elegantissima*, arXiv:2305.06717 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Set Topology
open scoped Real

namespace JacobiElliptic

open TauCeti.Real

/-! ### Gronwall uniqueness for Jacobi first-order ODE systems -/

private lemma gronwall_jacobi_diff {R c m : ℝ} (hR : 0 ≤ R) (hc : 0 < c) (hm : 0 < m)
    {s₁ c₁ d₁ s₂ c₂ d₂ : ℝ → ℝ}
    (hs0 : s₁ 0 = s₂ 0) (hc0 : c₁ 0 = c₂ 0) (hd0 : d₁ 0 = d₂ 0)
    (hds₁ : ∀ t ∈ Icc (-R) R, HasDerivAt s₁ (c * c₁ t * d₁ t) t)
    (hdc₁ : ∀ t ∈ Icc (-R) R, HasDerivAt c₁ (-c * s₁ t * d₁ t) t)
    (hdd₁ : ∀ t ∈ Icc (-R) R, HasDerivAt d₁ (-c * m * s₁ t * c₁ t) t)
    (hds₂ : ∀ t ∈ Icc (-R) R, HasDerivAt s₂ (c * c₂ t * d₂ t) t)
    (hdc₂ : ∀ t ∈ Icc (-R) R, HasDerivAt c₂ (-c * s₂ t * d₂ t) t)
    (hdd₂ : ∀ t ∈ Icc (-R) R, HasDerivAt d₂ (-c * m * s₂ t * c₂ t) t) :
    ∀ t ∈ Icc (-R) R, s₁ t = s₂ t ∧ c₁ t = c₂ t ∧ d₁ t = d₂ t := by
  let u : ℝ → ℝ := fun t ↦ s₁ t - s₂ t
  let v : ℝ → ℝ := fun t ↦ c₁ t - c₂ t
  let w : ℝ → ℝ := fun t ↦ d₁ t - d₂ t
  let E : ℝ → ℝ := fun t ↦ u t ^ 2 + v t ^ 2 + w t ^ 2
  have hE0 : E 0 = 0 := by simp [E, u, v, w, hs0, hc0, hd0]
  have hdE : ∀ t ∈ Icc (-R) R, HasDerivAt E
      (2 * (c * (c₂ t - m * c₁ t) * (u t * w t) - c * (1 + m) * s₂ t * (v t * w t))) t := by
    intro t ht
    have h1 := (((hds₁ t ht).sub (hds₂ t ht)).pow 2).add
      (((hdc₁ t ht).sub (hdc₂ t ht)).pow 2) |>.add
      (((hdd₁ t ht).sub (hdd₂ t ht)).pow 2)
    refine h1.congr_deriv ?_
    simp only [Pi.sub_apply, Nat.cast_ofNat]
    dsimp only [E, u, v, w]
    ring
  have hcont : ContinuousOn (fun t : ℝ ↦ |c₁ t| + |c₂ t| + |s₂ t|) (Icc (-R) R) :=
    (((ContinuousOn.abs fun t ht ↦ (hdc₁ t ht).continuousAt.continuousWithinAt).add
      (ContinuousOn.abs fun t ht ↦ (hdc₂ t ht).continuousAt.continuousWithinAt)).add
      (ContinuousOn.abs fun t ht ↦ (hds₂ t ht).continuousAt.continuousWithinAt))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hcont
  let M : ℝ := 4 * (c * (1 + m) * (|B| + 1)) + 1
  have hM : 0 < M := by positivity
  have hE_nonneg : ∀ t : ℝ, 0 ≤ E t := fun t ↦ by dsimp [E]; positivity
  have hbound : ∀ t ∈ Icc (-R) R,
      2 * |c * (c₂ t - m * c₁ t) * (u t * w t) - c * (1 + m) * s₂ t * (v t * w t)| ≤ M * E t := by
    intro t ht
    have hBt : |c₁ t| + |c₂ t| + |s₂ t| ≤ |B| + 1 := by
      have h1 := hB t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
      linarith [le_abs_self B]
    have hc₁_b : |c₁ t| ≤ |B| + 1 := by linarith [abs_nonneg (c₂ t), abs_nonneg (s₂ t)]
    have hc₂_b : |c₂ t| ≤ |B| + 1 := by linarith [abs_nonneg (c₁ t), abs_nonneg (s₂ t)]
    have hs₂_b : |s₂ t| ≤ |B| + 1 := by linarith [abs_nonneg (c₁ t), abs_nonneg (c₂ t)]
    have huw : |u t * w t| ≤ u t ^ 2 + w t ^ 2 := by
      rw [abs_mul]; nlinarith [sq_abs (u t), sq_abs (w t), sq_nonneg (|u t| - |w t|)]
    have hvw : |v t * w t| ≤ v t ^ 2 + w t ^ 2 := by
      rw [abs_mul]; nlinarith [sq_abs (v t), sq_abs (w t), sq_nonneg (|v t| - |w t|)]
    have hcm : |c₂ t - m * c₁ t| ≤ (1 + m) * (|B| + 1) := by
      calc |c₂ t - m * c₁ t| ≤ |c₂ t| + |m * c₁ t| := abs_sub _ _
        _ = |c₂ t| + m * |c₁ t| := by rw [abs_mul, abs_of_pos hm]
        _ ≤ (|B| + 1) + m * (|B| + 1) := by gcongr
        _ = (1 + m) * (|B| + 1) := by ring
    have hstep : |c * (c₂ t - m * c₁ t) * (u t * w t) - c * (1 + m) * s₂ t * (v t * w t)| ≤
        2 * (c * (1 + m) * (|B| + 1)) * E t := by
      calc |c * (c₂ t - m * c₁ t) * (u t * w t) - c * (1 + m) * s₂ t * (v t * w t)|
          ≤ |c * (c₂ t - m * c₁ t) * (u t * w t)| + |c * (1 + m) * s₂ t * (v t * w t)| :=
              abs_sub _ _
        _ = c * |c₂ t - m * c₁ t| * |u t * w t| + c * (1 + m) * |s₂ t| * |v t * w t| := by
              have h1m : 0 ≤ 1 + m := by linarith
              simp only [abs_mul, abs_of_pos hc, abs_of_nonneg h1m]
        _ ≤ c * ((1 + m) * (|B| + 1)) * (u t ^ 2 + w t ^ 2) +
              c * (1 + m) * (|B| + 1) * (v t ^ 2 + w t ^ 2) := by gcongr
        _ = c * (1 + m) * (|B| + 1) * (u t ^ 2 + v t ^ 2 + 2 * w t ^ 2) := by ring
        _ ≤ c * (1 + m) * (|B| + 1) * (2 * E t) := by
              gcongr; dsimp [E]; linarith [sq_nonneg (u t), sq_nonneg (v t)]
        _ = 2 * (c * (1 + m) * (|B| + 1)) * E t := by ring
    dsimp [M]; nlinarith [hE_nonneg t]
  have hright : ∀ x ∈ Icc (-R) R, 0 ≤ x → E x = 0 := by
    intro x hx hx0
    let F : ℝ → ℝ := fun t ↦ E t * Real.exp (-M * t)
    have hF_deriv : ∀ t ∈ Icc (0 : ℝ) x, HasDerivAt F
        ((2 * (c * (c₂ t - m * c₁ t) * (u t * w t) - c * (1 + m) * s₂ t * (v t * w t)) -
          M * E t) * Real.exp (-M * t)) t := by
      intro t ht
      have htI : t ∈ Icc (-R) R := (convex_Icc (-R) R).ordConnected.out ⟨by linarith, hR⟩ hx ht
      refine ((hdE t htI).mul ((hasDerivAt_id t).const_mul (-M) |>.exp)).congr_deriv ?_
      simp only [id_eq]; ring
    have hF_anti : AntitoneOn F (Icc (0 : ℝ) x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
        (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hF_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      have htI : t ∈ Icc (-R) R :=
        (convex_Icc (-R) R).ordConnected.out ⟨by linarith, hR⟩ hx (interior_subset ht)
      rw [(hF_deriv t (interior_subset ht)).deriv]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
      have hb := hbound t htI
      have h1 := le_abs_self
        (c * (c₂ t - m * c₁ t) * (u t * w t) - c * (1 + m) * s₂ t * (v t * w t))
      linarith
    have hFx := hF_anti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    simp only [F, hE0, zero_mul] at hFx
    exact le_antisymm (nonpos_of_mul_nonpos_left hFx (Real.exp_pos _)) (hE_nonneg x)
  have hleft : ∀ x ∈ Icc (-R) R, x ≤ 0 → E x = 0 := by
    intro x hx hx0
    let F : ℝ → ℝ := fun t ↦ E t * Real.exp (M * t)
    have hF_deriv : ∀ t ∈ Icc x (0 : ℝ), HasDerivAt F
        ((2 * (c * (c₂ t - m * c₁ t) * (u t * w t) - c * (1 + m) * s₂ t * (v t * w t)) +
          M * E t) * Real.exp (M * t)) t := by
      intro t ht
      have htI : t ∈ Icc (-R) R := (convex_Icc (-R) R).ordConnected.out hx ⟨by linarith, hR⟩ ht
      refine ((hdE t htI).mul ((hasDerivAt_id t).const_mul M |>.exp)).congr_deriv ?_
      simp only [id_eq]; ring
    have hF_mono : MonotoneOn F (Icc x (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x 0)
        (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hF_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      have htI : t ∈ Icc (-R) R :=
        (convex_Icc (-R) R).ordConnected.out hx ⟨by linarith, hR⟩ (interior_subset ht)
      rw [(hF_deriv t (interior_subset ht)).deriv]
      refine mul_nonneg ?_ (Real.exp_pos _).le
      have hb := hbound t htI
      have h1 := neg_abs_le
        (c * (c₂ t - m * c₁ t) * (u t * w t) - c * (1 + m) * s₂ t * (v t * w t))
      linarith
    have hFx := hF_mono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    simp only [F, hE0, zero_mul] at hFx
    exact le_antisymm (nonpos_of_mul_nonpos_left hFx (Real.exp_pos _)) (hE_nonneg x)
  intro t ht
  have hEt : E t = 0 := by
    rcases le_total 0 t with ht0 | ht0
    · exact hright t ht ht0
    · exact hleft t ht ht0
  have hu2 : u t ^ 2 = 0 := by
    have := hEt; dsimp [E] at this; nlinarith [sq_nonneg (u t), sq_nonneg (v t), sq_nonneg (w t)]
  have hv2 : v t ^ 2 = 0 := by
    have := hEt; dsimp [E] at this; nlinarith [sq_nonneg (u t), sq_nonneg (v t), sq_nonneg (w t)]
  have hw2 : w t ^ 2 = 0 := by
    have := hEt; dsimp [E] at this; nlinarith [sq_nonneg (u t), sq_nonneg (v t), sq_nonneg (w t)]
  exact ⟨sub_eq_zero.1 (sq_eq_zero_iff.1 hu2), sub_eq_zero.1 (sq_eq_zero_iff.1 hv2),
    sub_eq_zero.1 (sq_eq_zero_iff.1 hw2)⟩

private lemma gronwall_jacobi_lin_zero {R c m : ℝ} (hR : 0 ≤ R) (hc : 0 < c) (hm : 0 < m)
    {s_re c_re d_re u v w : ℝ → ℝ}
    (hu0 : u 0 = 0) (hv0 : v 0 = 0) (hw0 : w 0 = 0)
    (hs_cont : ContinuousOn s_re (Icc (-R) R))
    (hc_cont : ContinuousOn c_re (Icc (-R) R))
    (hdu : ∀ t ∈ Icc (-R) R, HasDerivAt u (c * (v t * d_re t + c_re t * w t)) t)
    (hdv : ∀ t ∈ Icc (-R) R, HasDerivAt v (-c * (u t * d_re t + s_re t * w t)) t)
    (hdw : ∀ t ∈ Icc (-R) R, HasDerivAt w (-c * m * (u t * c_re t + s_re t * v t)) t) :
    ∀ t ∈ Icc (-R) R, u t = 0 ∧ v t = 0 ∧ w t = 0 := by
  let E : ℝ → ℝ := fun t ↦ u t ^ 2 + v t ^ 2 + w t ^ 2
  have hE0 : E 0 = 0 := by simp [E, hu0, hv0, hw0]
  have hdE : ∀ t ∈ Icc (-R) R, HasDerivAt E
      (2 * (c * (1 - m) * c_re t * (u t * w t) - c * (1 + m) * s_re t * (v t * w t))) t := by
    intro t ht
    have h1 := (((hdu t ht).pow 2).add ((hdv t ht).pow 2)).add ((hdw t ht).pow 2)
    refine h1.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hcont : ContinuousOn (fun t : ℝ ↦ |c_re t| + |s_re t|) (Icc (-R) R) :=
    (ContinuousOn.abs hc_cont).add (ContinuousOn.abs hs_cont)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hcont
  let M : ℝ := 4 * (c * (1 + m) * (|B| + 1)) + 1
  have hM : 0 < M := by positivity
  have hE_nonneg : ∀ t : ℝ, 0 ≤ E t := fun t ↦ by dsimp [E]; positivity
  have hbound : ∀ t ∈ Icc (-R) R,
      2 * |c * (1 - m) * c_re t * (u t * w t) - c * (1 + m) * s_re t * (v t * w t)| ≤ M * E t := by
    intro t ht
    have hBt : |c_re t| + |s_re t| ≤ |B| + 1 := by
      have h1 := hB t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
      linarith [le_abs_self B]
    have hc_b : |c_re t| ≤ |B| + 1 := by linarith [abs_nonneg (s_re t)]
    have hs_b : |s_re t| ≤ |B| + 1 := by linarith [abs_nonneg (c_re t)]
    have huw : |u t * w t| ≤ u t ^ 2 + w t ^ 2 := by
      rw [abs_mul]; nlinarith [sq_abs (u t), sq_abs (w t), sq_nonneg (|u t| - |w t|)]
    have hvw : |v t * w t| ≤ v t ^ 2 + w t ^ 2 := by
      rw [abs_mul]; nlinarith [sq_abs (v t), sq_abs (w t), sq_nonneg (|v t| - |w t|)]
    have h1m : |1 - m| ≤ 1 + m := by
      calc |1 - m| ≤ |(1 : ℝ)| + |m| := abs_sub _ _
        _ = 1 + m := by simp [abs_of_pos hm]
    have h1m_pos : 0 ≤ 1 + m := by linarith
    have hstep : |c * (1 - m) * c_re t * (u t * w t) - c * (1 + m) * s_re t * (v t * w t)| ≤
        2 * (c * (1 + m) * (|B| + 1)) * E t := by
      calc |c * (1 - m) * c_re t * (u t * w t) - c * (1 + m) * s_re t * (v t * w t)|
          ≤ |c * (1 - m) * c_re t * (u t * w t)| + |c * (1 + m) * s_re t * (v t * w t)| :=
              abs_sub _ _
        _ = c * |1 - m| * |c_re t| * |u t * w t| + c * (1 + m) * |s_re t| * |v t * w t| := by
              simp only [abs_mul, abs_of_pos hc, abs_of_nonneg h1m_pos]
        _ ≤ c * (1 + m) * (|B| + 1) * (u t ^ 2 + w t ^ 2) +
              c * (1 + m) * (|B| + 1) * (v t ^ 2 + w t ^ 2) := by gcongr
        _ = c * (1 + m) * (|B| + 1) * (u t ^ 2 + v t ^ 2 + 2 * w t ^ 2) := by ring
        _ ≤ c * (1 + m) * (|B| + 1) * (2 * E t) := by
              gcongr; dsimp [E]; linarith [sq_nonneg (u t), sq_nonneg (v t)]
        _ = 2 * (c * (1 + m) * (|B| + 1)) * E t := by ring
    dsimp [M]; nlinarith [hE_nonneg t]
  have hright : ∀ x ∈ Icc (-R) R, 0 ≤ x → E x = 0 := by
    intro x hx hx0
    let F : ℝ → ℝ := fun t ↦ E t * Real.exp (-M * t)
    have hF_deriv : ∀ t ∈ Icc (0 : ℝ) x, HasDerivAt F
        ((2 * (c * (1 - m) * c_re t * (u t * w t) - c * (1 + m) * s_re t * (v t * w t)) -
          M * E t) * Real.exp (-M * t)) t := by
      intro t ht
      have htI : t ∈ Icc (-R) R := (convex_Icc (-R) R).ordConnected.out ⟨by linarith, hR⟩ hx ht
      refine ((hdE t htI).mul ((hasDerivAt_id t).const_mul (-M) |>.exp)).congr_deriv ?_
      simp only [id_eq]; ring
    have hF_anti : AntitoneOn F (Icc (0 : ℝ) x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
        (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hF_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      have htI : t ∈ Icc (-R) R :=
        (convex_Icc (-R) R).ordConnected.out ⟨by linarith, hR⟩ hx (interior_subset ht)
      rw [(hF_deriv t (interior_subset ht)).deriv]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
      have hb := hbound t htI
      have h1 := le_abs_self
        (c * (1 - m) * c_re t * (u t * w t) - c * (1 + m) * s_re t * (v t * w t))
      linarith
    have hFx := hF_anti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    simp only [F, hE0, zero_mul] at hFx
    exact le_antisymm (nonpos_of_mul_nonpos_left hFx (Real.exp_pos _)) (hE_nonneg x)
  have hleft : ∀ x ∈ Icc (-R) R, x ≤ 0 → E x = 0 := by
    intro x hx hx0
    let F : ℝ → ℝ := fun t ↦ E t * Real.exp (M * t)
    have hF_deriv : ∀ t ∈ Icc x (0 : ℝ), HasDerivAt F
        ((2 * (c * (1 - m) * c_re t * (u t * w t) - c * (1 + m) * s_re t * (v t * w t)) +
          M * E t) * Real.exp (M * t)) t := by
      intro t ht
      have htI : t ∈ Icc (-R) R := (convex_Icc (-R) R).ordConnected.out hx ⟨by linarith, hR⟩ ht
      refine ((hdE t htI).mul ((hasDerivAt_id t).const_mul M |>.exp)).congr_deriv ?_
      simp only [id_eq]; ring
    have hF_mono : MonotoneOn F (Icc x (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x 0)
        (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hF_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      have htI : t ∈ Icc (-R) R :=
        (convex_Icc (-R) R).ordConnected.out hx ⟨by linarith, hR⟩ (interior_subset ht)
      rw [(hF_deriv t (interior_subset ht)).deriv]
      refine mul_nonneg ?_ (Real.exp_pos _).le
      have hb := hbound t htI
      have h1 := neg_abs_le
        (c * (1 - m) * c_re t * (u t * w t) - c * (1 + m) * s_re t * (v t * w t))
      linarith
    have hFx := hF_mono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    simp only [F, hE0, zero_mul] at hFx
    exact le_antisymm (nonpos_of_mul_nonpos_left hFx (Real.exp_pos _)) (hE_nonneg x)
  intro t ht
  have hEt : E t = 0 := by
    rcases le_total 0 t with ht0 | ht0
    · exact hright t ht ht0
    · exact hleft t ht ht0
  have hu2 : u t ^ 2 = 0 := by
    have := hEt; dsimp [E] at this; nlinarith [sq_nonneg (u t), sq_nonneg (v t), sq_nonneg (w t)]
  have hv2 : v t ^ 2 = 0 := by
    have := hEt; dsimp [E] at this; nlinarith [sq_nonneg (u t), sq_nonneg (v t), sq_nonneg (w t)]
  have hw2 : w t ^ 2 = 0 := by
    have := hEt; dsimp [E] at this; nlinarith [sq_nonneg (u t), sq_nonneg (v t), sq_nonneg (w t)]
  exact ⟨sq_eq_zero_iff.1 hu2, sq_eq_zero_iff.1 hv2, sq_eq_zero_iff.1 hw2⟩

/-! ### Identification of the unnormalized parameters on `(0, 1)` -/

private lemma hasDerivAt_re_of_complex {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s ↦ (f s).re) v.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_im_of_complex {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s ↦ (f s).im) v.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

private lemma quadParam_and_derivScale_eq_of_Ioo {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    jacobiQuadParam k = k ^ 2 ∧ jacobiDerivScale k = 1 := by
  have hk_sq : k ^ 2 < 1 := by nlinarith
  have hK_pos : 0 < legendreK k := legendreK_pos hk_sq
  have hK'_pos : 0 < legendreK (complementaryModulus k) :=
    legendreK_pos (complementaryModulus_sq_lt_one hk0.ne')
  set c₀ : ℝ := jacobiDerivScale k
  set m₀ : ℝ := jacobiQuadParam k
  have hc₀ : 0 < c₀ := jacobiDerivScale_pos hk_sq
  have hm₀ : 0 < m₀ := jacobiQuadParam_pos hk0.ne' hk_sq
  have hreal_im : ∀ x : ℝ,
      (complexJacobiSn k (x : ℂ)).im = 0 ∧
      (complexJacobiCn k (x : ℂ)).im = 0 ∧
      (complexJacobiDn k (x : ℂ)).im = 0 := by
    intro x
    have h := gronwall_jacobi_lin_zero (abs_nonneg x) hc₀ hm₀
      (s_re := fun t ↦ (complexJacobiSn k (t : ℂ)).re)
      (c_re := fun t ↦ (complexJacobiCn k (t : ℂ)).re)
      (d_re := fun t ↦ (complexJacobiDn k (t : ℂ)).re)
      (u := fun t ↦ (complexJacobiSn k (t : ℂ)).im)
      (v := fun t ↦ (complexJacobiCn k (t : ℂ)).im)
      (w := fun t ↦ (complexJacobiDn k (t : ℂ)).im)
      (by simp [complexJacobiSn_zero]) (by simp [complexJacobiCn_zero])
      (by simp [complexJacobiDn_zero])
      (Complex.continuous_re.comp
        ((differentiableOn_complexJacobiSn_strip hk_sq).continuousOn.comp_continuous
          Complex.continuous_ofReal (fun t ↦ by simpa using hK'_pos))).continuousOn
      (Complex.continuous_re.comp
        ((differentiableOn_complexJacobiCn_strip hk_sq).continuousOn.comp_continuous
          Complex.continuous_ofReal (fun t ↦ by simpa using hK'_pos))).continuousOn
      (fun t _ ↦ by
        have hd := (hasDerivAt_complexJacobiSn_scaled hk_sq (z := (t : ℂ))
          (by simpa using hK'_pos)).comp_ofReal
        refine (hasDerivAt_im_of_complex hd).congr_deriv ?_
        dsimp only [c₀]; simp [mul_im]; ring)
      (fun t _ ↦ by
        have hd := (hasDerivAt_complexJacobiCn_scaled hk_sq (z := (t : ℂ))
          (by simpa using hK'_pos)).comp_ofReal
        refine (hasDerivAt_im_of_complex hd).congr_deriv ?_
        dsimp only [c₀]; simp [mul_im]; ring)
      (fun t _ ↦ by
        have hd := (hasDerivAt_complexJacobiDn_scaled hk_sq (z := (t : ℂ))
          (by simpa using hK'_pos)).comp_ofReal
        refine (hasDerivAt_im_of_complex hd).congr_deriv ?_
        dsimp only [c₀, m₀]; simp [mul_im]; ring)
    exact h x ⟨neg_abs_le x, le_abs_self x⟩
  have hm₀_lt_one : m₀ < 1 := by
    have hdn2 := complexJacobiDn_sq_add_quadParam_mul_complexJacobiSn_sq hk_sq
      (z := (legendreK k : ℂ)) (by simpa using hK'_pos)
    obtain ⟨hdnK_pos, hdnK_im⟩ := complexJacobiDn_legendreK_re_pos hk_sq
    have hdnK_eq : complexJacobiDn k (legendreK k : ℂ) =
        ((complexJacobiDn k (legendreK k : ℂ)).re : ℂ) := Complex.ext rfl hdnK_im
    rw [complexJacobiSn_legendreK hk_sq, hdnK_eq] at hdn2
    have hre := congr_arg Complex.re hdn2
    simp only [← Complex.ofReal_pow, add_re, ofReal_re, one_pow, one_re, mul_one] at hre
    dsimp only [m₀]
    nlinarith [sq_pos_of_pos hdnK_pos]
  let κ₀ : ℝ := Real.sqrt m₀
  have hκ₀_pos : 0 < κ₀ := Real.sqrt_pos.2 hm₀
  have hκ₀_sq_val : κ₀ ^ 2 = m₀ := Real.sq_sqrt hm₀.le
  have hκ₀_sq : κ₀ ^ 2 < 1 := by linarith
  have hκ₀_lt_one : κ₀ < 1 := by nlinarith
  have hreal_jacobi : ∀ x : ℝ,
      (complexJacobiSn k (x : ℂ)).re = jacobiSn κ₀ (c₀ * x) ∧
      (complexJacobiCn k (x : ℂ)).re = jacobiCn κ₀ (c₀ * x) ∧
      (complexJacobiDn k (x : ℂ)).re = jacobiDn κ₀ (c₀ * x) := by
    intro x
    have h := gronwall_jacobi_diff (abs_nonneg x) hc₀ hm₀
      (s₁ := fun t ↦ (complexJacobiSn k (t : ℂ)).re)
      (c₁ := fun t ↦ (complexJacobiCn k (t : ℂ)).re)
      (d₁ := fun t ↦ (complexJacobiDn k (t : ℂ)).re)
      (s₂ := fun t ↦ jacobiSn κ₀ (c₀ * t)) (c₂ := fun t ↦ jacobiCn κ₀ (c₀ * t))
      (d₂ := fun t ↦ jacobiDn κ₀ (c₀ * t))
      (by simp [complexJacobiSn_zero, jacobiSn_zero])
      (by simp [complexJacobiCn_zero, jacobiCn_zero])
      (by simp [complexJacobiDn_zero, jacobiDn_zero])
      (fun t _ ↦ by
        have hd := (hasDerivAt_complexJacobiSn_scaled hk_sq (z := (t : ℂ))
          (by simpa using hK'_pos)).comp_ofReal
        have h1 := hasDerivAt_re_of_complex hd
        have hcn_c : complexJacobiCn k (t : ℂ) = ((complexJacobiCn k (t : ℂ)).re : ℂ) :=
          Complex.ext rfl (hreal_im t).2.1
        have hdn_c : complexJacobiDn k (t : ℂ) = ((complexJacobiDn k (t : ℂ)).re : ℂ) :=
          Complex.ext rfl (hreal_im t).2.2
        rw [hcn_c, hdn_c] at h1
        simpa [c₀] using h1)
      (fun t _ ↦ by
        have hd := (hasDerivAt_complexJacobiCn_scaled hk_sq (z := (t : ℂ))
          (by simpa using hK'_pos)).comp_ofReal
        have h1 := hasDerivAt_re_of_complex hd
        have hsn_c : complexJacobiSn k (t : ℂ) = ((complexJacobiSn k (t : ℂ)).re : ℂ) :=
          Complex.ext rfl (hreal_im t).1
        have hdn_c : complexJacobiDn k (t : ℂ) = ((complexJacobiDn k (t : ℂ)).re : ℂ) :=
          Complex.ext rfl (hreal_im t).2.2
        rw [hsn_c, hdn_c] at h1
        simpa [c₀] using h1)
      (fun t _ ↦ by
        have hd := (hasDerivAt_complexJacobiDn_scaled hk_sq (z := (t : ℂ))
          (by simpa using hK'_pos)).comp_ofReal
        have h1 := hasDerivAt_re_of_complex hd
        have hsn_c : complexJacobiSn k (t : ℂ) = ((complexJacobiSn k (t : ℂ)).re : ℂ) :=
          Complex.ext rfl (hreal_im t).1
        have hcn_c : complexJacobiCn k (t : ℂ) = ((complexJacobiCn k (t : ℂ)).re : ℂ) :=
          Complex.ext rfl (hreal_im t).2.1
        rw [hsn_c, hcn_c] at h1
        simpa [c₀, m₀] using h1)
      (fun t _ ↦ by
        refine ((hasDerivAt_jacobiSn hκ₀_sq (c₀ * t)).comp t
          ((hasDerivAt_id t).const_mul c₀)).congr_deriv ?_
        ring)
      (fun t _ ↦ by
        refine ((hasDerivAt_jacobiCn hκ₀_sq (c₀ * t)).comp t
          ((hasDerivAt_id t).const_mul c₀)).congr_deriv ?_
        ring)
      (fun t _ ↦ by
        refine ((hasDerivAt_jacobiDn hκ₀_sq (c₀ * t)).comp t
          ((hasDerivAt_id t).const_mul c₀)).congr_deriv ?_
        rw [hκ₀_sq_val]; ring)
    exact h x ⟨neg_abs_le x, le_abs_self x⟩
  have hper_real : c₀ * legendreK k = legendreK κ₀ := by
    have hsn1 : jacobiSn κ₀ (c₀ * legendreK k) = 1 := by
      rw [← (hreal_jacobi (legendreK k)).1, complexJacobiSn_legendreK hk_sq, one_re]
    obtain ⟨n, hn⟩ := (jacobiSn_eq_one_iff hκ₀_sq).1 hsn1
    have hKκ_pos : 0 < legendreK κ₀ := legendreK_pos hκ₀_sq
    have hn_nonneg : 0 ≤ n := by
      by_contra hlt
      have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.1 hlt)
      have : c₀ * legendreK k < 0 := by nlinarith
      linarith [mul_pos hc₀ hK_pos]
    have hn_le_zero : n ≤ 0 := by
      by_contra hgt
      have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 (not_le.1 hgt)
      have hden : (5 : ℝ) ≤ 1 + 4 * (n : ℝ) := by linarith
      let x₁ : ℝ := legendreK k / (1 + 4 * (n : ℝ))
      have hx₁_pos : 0 < x₁ := div_pos hK_pos (by linarith)
      have hx₁_lt : x₁ < legendreK k := by
        rw [div_lt_iff₀ (by linarith)]; nlinarith
      have hc₀x₁ : c₀ * x₁ = legendreK κ₀ := by
        dsimp only [x₁]
        rw [← mul_div_assoc, ← hn, div_eq_iff (by linarith)]
        ring
      have hsn_x₁ : complexJacobiSn k (x₁ : ℂ) = 1 := by
        apply Complex.ext
        · rw [(hreal_jacobi x₁).1, hc₀x₁, jacobiSn_legendreK hκ₀_sq, one_re]
        · rw [(hreal_im x₁).1, one_im]
      have hpy := complexJacobiSn_sq_add_complexJacobiCn_sq hk_sq (z := (x₁ : ℂ))
        (by simpa using hK'_pos)
      rw [hsn_x₁] at hpy
      have hcn_zero : complexJacobiCn k (x₁ : ℂ) = 0 := by
        have h2 : complexJacobiCn k (x₁ : ℂ) ^ 2 = 0 := by linear_combination hpy
        exact sq_eq_zero_iff.1 h2
      exact complexJacobiCn_ne_zero_of_abs_re_lt_of_abs_im_lt hk0 hk1 (z := (x₁ : ℂ))
        (by simpa [abs_of_pos hx₁_pos] using hx₁_lt) (by simpa using hK'_pos) hcn_zero
    have hn0 : n = 0 := le_antisymm hn_le_zero hn_nonneg
    subst hn0; simp at hn; exact hn.symm
  let κ₀' : ℝ := complementaryModulus κ₀
  have hκ₀'_pos : 0 < κ₀' := complementaryModulus_pos hκ₀_sq
  have hκ₀'_sq : κ₀' ^ 2 < 1 := complementaryModulus_sq_lt_one hκ₀_pos.ne'
  have hκ₀'_lt_one : κ₀' < 1 := complementaryModulus_lt_one hκ₀_pos.ne'
  have hκ₀'_sq_val : κ₀' ^ 2 = 1 - m₀ := by
    rw [complementaryModulus_sq hκ₀_sq.le, hκ₀_sq_val]
  let Φ : ℝ → ℂ := fun t ↦
    -Complex.I * complexJacobiSn k (Complex.I * (t : ℂ)) /
      complexJacobiCn k (Complex.I * (t : ℂ))
  let Ψ : ℝ → ℂ := fun t ↦ 1 / complexJacobiCn k (Complex.I * (t : ℂ))
  let Χ : ℝ → ℂ := fun t ↦
    complexJacobiDn k (Complex.I * (t : ℂ)) / complexJacobiCn k (Complex.I * (t : ℂ))
  have himag_both : ∀ y ∈ Ioo (-legendreK (complementaryModulus k))
      (legendreK (complementaryModulus k)),
      (Φ y).im = 0 ∧ (Ψ y).im = 0 ∧ (Χ y).im = 0 ∧
      (Φ y).re = jacobiSn κ₀' (c₀ * y) ∧
      (Ψ y).re = jacobiCn κ₀' (c₀ * y) ∧
      (Χ y).re = jacobiDn κ₀' (c₀ * y) := by
    intro y hy
    let R : ℝ := |y|
    have hR : 0 ≤ R := abs_nonneg y
    have hR_lt : R < legendreK (complementaryModulus k) := abs_lt.2 hy
    let I_sub : Set ℝ := Icc (-R) R
    have hsub_strip : ∀ t ∈ I_sub,
        |(Complex.I * (t : ℂ)).im| < legendreK (complementaryModulus k) := by
      intro t ⟨ht1, ht2⟩
      have him : (Complex.I * (t : ℂ)).im = t := by simp
      rw [him]; exact lt_of_le_of_lt (abs_le.2 ⟨ht1, ht2⟩) hR_lt
    have hcn_ne : ∀ t ∈ I_sub, complexJacobiCn k (Complex.I * (t : ℂ)) ≠ 0 := fun t ht ↦
      complexJacobiCn_ne_zero_of_abs_re_lt_of_abs_im_lt hk0 hk1 (by simpa using hK_pos)
        (hsub_strip t ht)
    have hdΦ : ∀ t ∈ I_sub, HasDerivAt Φ ((c₀ : ℂ) * Ψ t * Χ t) t := by
      intro t ht
      have hst := hsub_strip t ht
      have hcn := hcn_ne t ht
      have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
        simpa using (hasDerivAt_id t).ofReal_comp.const_mul Complex.I
      have hq := (((hasDerivAt_complexJacobiSn_scaled hk_sq hst).comp t harg).const_mul
        (-Complex.I)).div ((hasDerivAt_complexJacobiCn_scaled hk_sq hst).comp t harg) hcn
      refine hq.congr_deriv ?_
      dsimp only [Φ, Ψ, Χ, c₀, Function.comp_apply, Pi.div_apply, Pi.mul_apply]
      field_simp [hcn]
      have hpyth : complexJacobiCn k (Complex.I * (t : ℂ)) ^ 2 +
          complexJacobiSn k (Complex.I * (t : ℂ)) ^ 2 = 1 := by
        linear_combination complexJacobiSn_sq_add_complexJacobiCn_sq hk_sq hst
      linear_combination -(jacobiDerivScale k : ℂ) *
        complexJacobiDn k (Complex.I * (t : ℂ)) *
        (complexJacobiCn k (Complex.I * (t : ℂ)) ^ 2 +
          complexJacobiSn k (Complex.I * (t : ℂ)) ^ 2) * Complex.I_sq +
        (jacobiDerivScale k : ℂ) * complexJacobiDn k (Complex.I * (t : ℂ)) * hpyth
    have hdΨ : ∀ t ∈ I_sub, HasDerivAt Ψ (-(c₀ : ℂ) * Φ t * Χ t) t := by
      intro t ht
      have hst := hsub_strip t ht
      have hcn := hcn_ne t ht
      have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
        simpa using (hasDerivAt_id t).ofReal_comp.const_mul Complex.I
      have hq := (hasDerivAt_const t (1 : ℂ)).div
        ((hasDerivAt_complexJacobiCn_scaled hk_sq hst).comp t harg) hcn
      refine hq.congr_deriv ?_
      dsimp only [Φ, Ψ, Χ, c₀, Function.comp_apply, Pi.div_apply]
      field_simp [hcn]
      ring
    have hdΧ : ∀ t ∈ I_sub, HasDerivAt Χ (-(c₀ : ℂ) * (κ₀' : ℂ) ^ 2 * Φ t * Ψ t) t := by
      intro t ht
      have hst := hsub_strip t ht
      have hcn := hcn_ne t ht
      have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
        simpa using (hasDerivAt_id t).ofReal_comp.const_mul Complex.I
      have hq := ((hasDerivAt_complexJacobiDn_scaled hk_sq hst).comp t harg).div
        ((hasDerivAt_complexJacobiCn_scaled hk_sq hst).comp t harg) hcn
      refine hq.congr_deriv ?_
      dsimp only [Φ, Ψ, Χ, c₀, Function.comp_apply, Pi.div_apply]
      field_simp [hcn]
      have hpyth1 := complexJacobiSn_sq_add_complexJacobiCn_sq hk_sq hst
      have hpyth2 := complexJacobiDn_sq_add_quadParam_mul_complexJacobiSn_sq hk_sq hst
      have hκ_c : (κ₀' : ℂ) ^ 2 = 1 - (jacobiQuadParam k : ℂ) := by
        exact_mod_cast hκ₀'_sq_val
      rw [hκ_c]
      linear_combination (jacobiDerivScale k : ℂ) *
        complexJacobiSn k (Complex.I * (t : ℂ)) *
        (hpyth2 - (jacobiQuadParam k : ℂ) * hpyth1)
    have him0 := gronwall_jacobi_lin_zero hR hc₀ (sq_pos_of_pos hκ₀'_pos)
      (s_re := fun t ↦ (Φ t).re) (c_re := fun t ↦ (Ψ t).re) (d_re := fun t ↦ (Χ t).re)
      (u := fun t ↦ (Φ t).im) (v := fun t ↦ (Ψ t).im) (w := fun t ↦ (Χ t).im)
      (by simp [Φ, complexJacobiSn_zero]) (by simp [Ψ, complexJacobiCn_zero])
      (by simp [Χ, complexJacobiCn_zero, complexJacobiDn_zero])
      (Complex.continuous_re.comp_continuousOn fun t ht ↦
        (hdΦ t ht).continuousAt.continuousWithinAt)
      (Complex.continuous_re.comp_continuousOn fun t ht ↦
        (hdΨ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        refine (hasDerivAt_im_of_complex (hdΦ t ht)).congr_deriv ?_
        dsimp only [c₀]; simp [mul_im]; ring)
      (fun t ht ↦ by
        refine (hasDerivAt_im_of_complex (hdΨ t ht)).congr_deriv ?_
        dsimp only [c₀]; simp [mul_im]; ring)
      (fun t ht ↦ by
        refine (hasDerivAt_im_of_complex (hdΧ t ht)).congr_deriv ?_
        dsimp only [c₀]; simp [← Complex.ofReal_pow, mul_im]; ring)
    have hre_eq := gronwall_jacobi_diff hR hc₀ (sq_pos_of_pos hκ₀'_pos)
      (s₁ := fun t ↦ (Φ t).re) (c₁ := fun t ↦ (Ψ t).re) (d₁ := fun t ↦ (Χ t).re)
      (s₂ := fun t ↦ jacobiSn κ₀' (c₀ * t)) (c₂ := fun t ↦ jacobiCn κ₀' (c₀ * t))
      (d₂ := fun t ↦ jacobiDn κ₀' (c₀ * t))
      (by simp [Φ, complexJacobiSn_zero, jacobiSn_zero])
      (by simp [Ψ, complexJacobiCn_zero, jacobiCn_zero])
      (by simp [Χ, complexJacobiCn_zero, complexJacobiDn_zero, jacobiDn_zero])
      (fun t ht ↦ by
        have h1 := hasDerivAt_re_of_complex (hdΦ t ht)
        have hΨ_c : Ψ t = ((Ψ t).re : ℂ) := Complex.ext rfl (him0 t ht).2.1
        have hΧ_c : Χ t = ((Χ t).re : ℂ) := Complex.ext rfl (him0 t ht).2.2
        rw [hΨ_c, hΧ_c] at h1; simpa [c₀] using h1)
      (fun t ht ↦ by
        have h1 := hasDerivAt_re_of_complex (hdΨ t ht)
        have hΦ_c : Φ t = ((Φ t).re : ℂ) := Complex.ext rfl (him0 t ht).1
        have hΧ_c : Χ t = ((Χ t).re : ℂ) := Complex.ext rfl (him0 t ht).2.2
        rw [hΦ_c, hΧ_c] at h1; simpa [c₀] using h1)
      (fun t ht ↦ by
        have h1 := hasDerivAt_re_of_complex (hdΧ t ht)
        have hΦ_c : Φ t = ((Φ t).re : ℂ) := Complex.ext rfl (him0 t ht).1
        have hΨ_c : Ψ t = ((Ψ t).re : ℂ) := Complex.ext rfl (him0 t ht).2.1
        rw [hΦ_c, hΨ_c] at h1; dsimp only [c₀] at h1 ⊢; norm_cast at h1)
      (fun t _ ↦ by
        refine ((hasDerivAt_jacobiSn hκ₀'_sq (c₀ * t)).comp t
          ((hasDerivAt_id t).const_mul c₀)).congr_deriv ?_
        ring)
      (fun t _ ↦ by
        refine ((hasDerivAt_jacobiCn hκ₀'_sq (c₀ * t)).comp t
          ((hasDerivAt_id t).const_mul c₀)).congr_deriv ?_
        ring)
      (fun t _ ↦ by
        refine ((hasDerivAt_jacobiDn hκ₀'_sq (c₀ * t)).comp t
          ((hasDerivAt_id t).const_mul c₀)).congr_deriv ?_
        ring)
    have hy_sub : y ∈ I_sub := ⟨neg_abs_le y, le_abs_self y⟩
    exact ⟨(him0 y hy_sub).1, (him0 y hy_sub).2.1, (him0 y hy_sub).2.2,
      (hre_eq y hy_sub).1, (hre_eq y hy_sub).2.1, (hre_eq y hy_sub).2.2⟩
  have hper_imag : c₀ * legendreK (complementaryModulus k) = legendreK κ₀' := by
    have hle : c₀ * legendreK (complementaryModulus k) ≤ legendreK κ₀' := by
      by_contra hlt
      have hgt : legendreK κ₀' < c₀ * legendreK (complementaryModulus k) := not_le.1 hlt
      have hy_mem : legendreK κ₀' / c₀ ∈ Ioo (-legendreK (complementaryModulus k))
          (legendreK (complementaryModulus k)) :=
        ⟨by
          rw [lt_div_iff₀ hc₀]
          linarith [mul_pos hK'_pos hc₀, legendreK_pos hκ₀'_sq],
         by rw [div_lt_iff₀ hc₀]; nlinarith⟩
      have h1 := (himag_both (legendreK κ₀' / c₀) hy_mem).2.2.2.2.1
      have hmul : c₀ * (legendreK κ₀' / c₀) = legendreK κ₀' := by field_simp [hc₀.ne']
      rw [hmul, jacobiCn_legendreK hκ₀'_sq] at h1
      have hzero : Ψ (legendreK κ₀' / c₀) = 0 :=
        Complex.ext (by simp [h1]) (himag_both (legendreK κ₀' / c₀) hy_mem).2.1
      refine one_div_ne_zero (complexJacobiCn_ne_zero_of_abs_re_lt_of_abs_im_lt hk0 hk1
        (by simpa using hK_pos) ?_) hzero
      have him' : (Complex.I * ((legendreK κ₀' / c₀ : ℝ) : ℂ)).im = legendreK κ₀' / c₀ := by
        simp
      rw [him']; exact abs_lt.2 hy_mem
    have hge : legendreK κ₀' ≤ c₀ * legendreK (complementaryModulus k) := by
      by_contra hlt
      have hlt' : c₀ * legendreK (complementaryModulus k) < legendreK κ₀' := not_le.1 hlt
      have hcn_pos : 0 < jacobiCn κ₀' (c₀ * legendreK (complementaryModulus k)) := by
        rw [jacobiCn_def]
        refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
        · have : 0 ≤ jacobiAm κ₀' (c₀ * legendreK (complementaryModulus k)) := by
            rw [← jacobiAm_zero κ₀']
            exact (strictMono_jacobiAm κ₀').monotone (mul_pos hc₀ hK'_pos).le
          linarith [Real.pi_pos]
        · rw [← jacobiAm_legendreK hκ₀'_sq]; exact strictMono_jacobiAm κ₀' hlt'
      have hlim1 : Tendsto (fun y : ℝ ↦ jacobiCn κ₀' (c₀ * y))
          (𝓝[Iio (legendreK (complementaryModulus k))] (legendreK (complementaryModulus k)))
          (𝓝 (jacobiCn κ₀' (c₀ * legendreK (complementaryModulus k)))) :=
        ((continuous_jacobiCn κ₀').comp
          (continuous_const.mul continuous_id)).continuousAt.continuousWithinAt
      have hlim2 : Tendsto (fun y : ℝ ↦ jacobiCn κ₀' (c₀ * y))
          (𝓝[Iio (legendreK (complementaryModulus k))] (legendreK (complementaryModulus k)))
          (𝓝 0) := by
        refine (complexJacobiSn_I_mul_tendsto_zero hk0 hk1).congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds
          (by linarith : -legendreK (complementaryModulus k) <
            legendreK (complementaryModulus k))), self_mem_nhdsWithin] with y hy1 hy2
        exact (himag_both y ⟨hy1, hy2⟩).2.2.2.2.1
      have hcn_zero := tendsto_nhds_unique hlim1 hlim2
      linarith
    exact le_antisymm hle hge
  have hκ₀_eq_k : κ₀ = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hK_lt : legendreK κ₀ < legendreK k :=
        strictMonoOn_legendreK ⟨hκ₀_pos.le, hκ₀_lt_one⟩ ⟨hk0.le, hk1⟩ hlt
      have hcomp_gt : complementaryModulus k < complementaryModulus κ₀ := by
        rw [complementaryModulus_def, complementaryModulus_def]
        exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
      have hK'_gt : legendreK (complementaryModulus k) < legendreK κ₀' :=
        strictMonoOn_legendreK ⟨(complementaryModulus_pos hk_sq).le,
          complementaryModulus_lt_one hk0.ne'⟩ ⟨hκ₀'_pos.le, hκ₀'_lt_one⟩ hcomp_gt
      have hKκ'_pos : 0 < legendreK κ₀' := legendreK_pos hκ₀'_sq
      have h1 : c₀ * legendreK k =
          c₀ * legendreK (complementaryModulus k) * (legendreK κ₀ / legendreK κ₀') := by
        rw [hper_real, hper_imag]; field_simp [hKκ'_pos.ne']
      have h2 : c₀ * legendreK (complementaryModulus k) * (legendreK κ₀ / legendreK κ₀') <
          c₀ * legendreK k := by
        have hratio : legendreK κ₀ / legendreK κ₀' <
            legendreK k / legendreK (complementaryModulus k) :=
          div_lt_div₀ hK_lt (le_of_lt hK'_gt) hK_pos.le hK'_pos
        calc c₀ * legendreK (complementaryModulus k) * (legendreK κ₀ / legendreK κ₀')
            < c₀ * legendreK (complementaryModulus k) *
                (legendreK k / legendreK (complementaryModulus k)) := by gcongr
          _ = c₀ * legendreK k := by field_simp [hK'_pos.ne']
      linarith
    · have hK_gt : legendreK k < legendreK κ₀ :=
        strictMonoOn_legendreK ⟨hk0.le, hk1⟩ ⟨hκ₀_pos.le, hκ₀_lt_one⟩ hgt
      have hcomp_lt : complementaryModulus κ₀ < complementaryModulus k := by
        rw [complementaryModulus_def, complementaryModulus_def]
        exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
      have hK'_lt : legendreK κ₀' < legendreK (complementaryModulus k) :=
        strictMonoOn_legendreK ⟨hκ₀'_pos.le, hκ₀'_lt_one⟩
          ⟨(complementaryModulus_pos hk_sq).le, complementaryModulus_lt_one hk0.ne'⟩ hcomp_lt
      have hKκ'_pos : 0 < legendreK κ₀' := legendreK_pos hκ₀'_sq
      have h1 : c₀ * legendreK k =
          c₀ * legendreK (complementaryModulus k) * (legendreK κ₀ / legendreK κ₀') := by
        rw [hper_real, hper_imag]; field_simp [hKκ'_pos.ne']
      have h2 : c₀ * legendreK k <
          c₀ * legendreK (complementaryModulus k) * (legendreK κ₀ / legendreK κ₀') := by
        have hratio : legendreK k / legendreK (complementaryModulus k) <
            legendreK κ₀ / legendreK κ₀' :=
          div_lt_div₀ hK_gt (le_of_lt hK'_lt) (legendreK_pos hκ₀_sq).le hKκ'_pos
        calc c₀ * legendreK k
            = c₀ * legendreK (complementaryModulus k) *
                (legendreK k / legendreK (complementaryModulus k)) := by field_simp [hK'_pos.ne']
          _ < c₀ * legendreK (complementaryModulus k) * (legendreK κ₀ / legendreK κ₀') := by gcongr
      linarith
  have hc₀_eq_one : c₀ = 1 := by
    rw [hκ₀_eq_k] at hper_real
    exact mul_right_cancel₀ hK_pos.ne' (hper_real.trans (one_mul _).symm)
  exact ⟨by rw [← hκ₀_sq_val, hκ₀_eq_k], hc₀_eq_one⟩

/-! ### Public parameter normalization, quadratic identity, real-axis agreement, and derivatives -/

/-- Exact value `jacobiQuadParam k = k ^ 2` for `0 < k ^ 2 < 1`. -/
theorem jacobiQuadParam_eq_sq {k : ℝ} (hk0 : k ≠ 0) (hk : k ^ 2 < 1) :
    jacobiQuadParam k = k ^ 2 := by
  have ha0 : 0 < |k| := abs_pos.2 hk0
  have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
  have ha_sq : |k| ^ 2 < 1 := by rwa [sq_abs]
  have hquad_abs : jacobiQuadParam |k| = jacobiQuadParam k := by
    have h1 := complexJacobiDn_sq_add_quadParam_mul_complexJacobiSn_sq hk
      (z := (legendreK k : ℂ))
      (by simpa using legendreK_pos (complementaryModulus_sq_lt_one hk0))
    have h2 := complexJacobiDn_sq_add_quadParam_mul_complexJacobiSn_sq ha_sq
      (z := (legendreK k : ℂ))
      (by simpa [complementaryModulus_abs] using
        legendreK_pos (complementaryModulus_sq_lt_one hk0))
    rw [complexJacobiSn_legendreK hk, one_pow, mul_one] at h1
    rcases le_total 0 k with hk_ge | hk_le
    · rw [abs_of_nonneg hk_ge]
    · rw [abs_of_nonpos hk_le] at h2 ⊢
      rw [complexJacobiSn_neg_modulus, complexJacobiDn_neg_modulus,
        complexJacobiSn_legendreK hk, one_pow, mul_one] at h2
      have heq : (jacobiQuadParam (-k) : ℂ) = (jacobiQuadParam k : ℂ) := by
        linear_combination h2 - h1
      exact Complex.ofReal_injective heq
  rw [← hquad_abs, (quadParam_and_derivScale_eq_of_Ioo ha0 ha1).1, sq_abs]

/-- Exact value `jacobiDerivScale k = 1` for `k ^ 2 < 1`. -/
theorem jacobiDerivScale_eq_one {k : ℝ} (hk : k ^ 2 < 1) :
    jacobiDerivScale k = 1 := by
  by_cases hk0 : k = 0
  · subst hk0
    have hd1 := hasDerivAt_complexJacobiSn_zero hk
    have hd2 : HasDerivAt (complexJacobiSn 0) 1 0 := by
      rw [show complexJacobiSn 0 = Complex.sin from funext complexJacobiSn_zero_modulus]
      simpa using Complex.hasDerivAt_sin (0 : ℂ)
    exact Complex.ofReal_injective (hd1.unique hd2)
  · have ha0 : 0 < |k| := abs_pos.2 hk0
    have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
    have ha_sq : |k| ^ 2 < 1 := by rwa [sq_abs]
    have hscale_abs : jacobiDerivScale |k| = jacobiDerivScale k := by
      have hd1 := hasDerivAt_complexJacobiSn_zero hk
      have hd2 := hasDerivAt_complexJacobiSn_zero ha_sq
      rcases le_total 0 k with hk_ge | hk_le
      · rw [abs_of_nonneg hk_ge]
      · rw [abs_of_nonpos hk_le] at hd2 ⊢
        rw [show complexJacobiSn (-k) = complexJacobiSn k from
          funext (complexJacobiSn_neg_modulus k)] at hd2
        exact Complex.ofReal_injective (hd2.unique hd1)
    rw [← hscale_abs, (quadParam_and_derivScale_eq_of_Ioo ha0 ha1).2]

/-- Second fundamental quadratic identity `dn(z, k)^2 + k^2 sn(z, k)^2 = 1` on the strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` for `k ^ 2 < 1`. -/
theorem complexJacobiDn_sq_add_sq_mul_complexJacobiSn_sq {k : ℝ} (hk : k ^ 2 < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    complexJacobiDn k z ^ 2 + (k : ℂ) ^ 2 * complexJacobiSn k z ^ 2 = 1 := by
  by_cases hk0 : k = 0
  · subst hk0; simp [complexJacobiDn_zero_modulus]
  · have h := complexJacobiDn_sq_add_quadParam_mul_complexJacobiSn_sq hk hz
    rwa [jacobiQuadParam_eq_sq hk0 hk, Complex.ofReal_pow] at h

private lemma complexJacobi_ofReal_of_Ioo {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (y : ℝ) :
    complexJacobiSn m (y : ℂ) = (jacobiSn m y : ℂ) ∧
    complexJacobiCn m (y : ℂ) = (jacobiCn m y : ℂ) ∧
    complexJacobiDn m (y : ℂ) = (jacobiDn m y : ℂ) := by
  have hm_sq : m ^ 2 < 1 := by nlinarith
  have hK'_pos : 0 < legendreK (complementaryModulus m) :=
    legendreK_pos (complementaryModulus_sq_lt_one hm0.ne')
  have hsc := jacobiDerivScale_eq_one hm_sq
  have hqp := jacobiQuadParam_eq_sq hm0.ne' hm_sq
  have him := gronwall_jacobi_lin_zero (abs_nonneg y) one_pos (sq_pos_of_pos hm0)
    (s_re := fun t ↦ (complexJacobiSn m (t : ℂ)).re)
    (c_re := fun t ↦ (complexJacobiCn m (t : ℂ)).re)
    (d_re := fun t ↦ (complexJacobiDn m (t : ℂ)).re)
    (u := fun t ↦ (complexJacobiSn m (t : ℂ)).im)
    (v := fun t ↦ (complexJacobiCn m (t : ℂ)).im)
    (w := fun t ↦ (complexJacobiDn m (t : ℂ)).im)
    (by simp [complexJacobiSn_zero]) (by simp [complexJacobiCn_zero])
    (by simp [complexJacobiDn_zero])
    (Complex.continuous_re.comp
      ((differentiableOn_complexJacobiSn_strip hm_sq).continuousOn.comp_continuous
        Complex.continuous_ofReal (fun t ↦ by simpa using hK'_pos))).continuousOn
    (Complex.continuous_re.comp
      ((differentiableOn_complexJacobiCn_strip hm_sq).continuousOn.comp_continuous
        Complex.continuous_ofReal (fun t ↦ by simpa using hK'_pos))).continuousOn
    (fun t _ ↦ by
      have hd := (hasDerivAt_complexJacobiSn_scaled hm_sq (z := (t : ℂ))
        (by simpa using hK'_pos)).comp_ofReal
      refine (hasDerivAt_im_of_complex hd).congr_deriv ?_
      simp [hsc, mul_im]; ring)
    (fun t _ ↦ by
      have hd := (hasDerivAt_complexJacobiCn_scaled hm_sq (z := (t : ℂ))
        (by simpa using hK'_pos)).comp_ofReal
      refine (hasDerivAt_im_of_complex hd).congr_deriv ?_
      simp [hsc, mul_im]; ring)
    (fun t _ ↦ by
      have hd := (hasDerivAt_complexJacobiDn_scaled hm_sq (z := (t : ℂ))
        (by simpa using hK'_pos)).comp_ofReal
      rw [hsc, hqp] at hd
      refine (hasDerivAt_im_of_complex hd).congr_deriv ?_
      simp [-Complex.ofReal_pow, mul_im]; ring)
  have hre := gronwall_jacobi_diff (abs_nonneg y) one_pos (sq_pos_of_pos hm0)
    (s₁ := fun t ↦ (complexJacobiSn m (t : ℂ)).re)
    (c₁ := fun t ↦ (complexJacobiCn m (t : ℂ)).re)
    (d₁ := fun t ↦ (complexJacobiDn m (t : ℂ)).re)
    (s₂ := jacobiSn m) (c₂ := jacobiCn m) (d₂ := jacobiDn m)
    (by simp [complexJacobiSn_zero, jacobiSn_zero])
    (by simp [complexJacobiCn_zero, jacobiCn_zero])
    (by simp [complexJacobiDn_zero, jacobiDn_zero])
    (fun t ht ↦ by
      have hd := (hasDerivAt_complexJacobiSn_scaled hm_sq (z := (t : ℂ))
        (by simpa using hK'_pos)).comp_ofReal
      have h1 := hasDerivAt_re_of_complex hd
      have hcn_c : complexJacobiCn m (t : ℂ) = ((complexJacobiCn m (t : ℂ)).re : ℂ) :=
        Complex.ext rfl (him t ht).2.1
      have hdn_c : complexJacobiDn m (t : ℂ) = ((complexJacobiDn m (t : ℂ)).re : ℂ) :=
        Complex.ext rfl (him t ht).2.2
      rw [hsc, hcn_c, hdn_c] at h1; simpa using h1)
    (fun t ht ↦ by
      have hd := (hasDerivAt_complexJacobiCn_scaled hm_sq (z := (t : ℂ))
        (by simpa using hK'_pos)).comp_ofReal
      have h1 := hasDerivAt_re_of_complex hd
      have hsn_c : complexJacobiSn m (t : ℂ) = ((complexJacobiSn m (t : ℂ)).re : ℂ) :=
        Complex.ext rfl (him t ht).1
      have hdn_c : complexJacobiDn m (t : ℂ) = ((complexJacobiDn m (t : ℂ)).re : ℂ) :=
        Complex.ext rfl (him t ht).2.2
      rw [hsc, hsn_c, hdn_c] at h1; simpa using h1)
    (fun t ht ↦ by
      have hd := (hasDerivAt_complexJacobiDn_scaled hm_sq (z := (t : ℂ))
        (by simpa using hK'_pos)).comp_ofReal
      rw [hsc, hqp] at hd
      have h1 := hasDerivAt_re_of_complex hd
      have hsn_c : complexJacobiSn m (t : ℂ) = ((complexJacobiSn m (t : ℂ)).re : ℂ) :=
        Complex.ext rfl (him t ht).1
      have hcn_c : complexJacobiCn m (t : ℂ) = ((complexJacobiCn m (t : ℂ)).re : ℂ) :=
        Complex.ext rfl (him t ht).2.1
      rw [hsn_c, hcn_c] at h1; simpa [-Complex.ofReal_pow] using h1)
    (fun t _ ↦ by simpa using hasDerivAt_jacobiSn hm_sq t)
    (fun t _ ↦ by simpa using hasDerivAt_jacobiCn hm_sq t)
    (fun t _ ↦ by simpa using hasDerivAt_jacobiDn hm_sq t)
  have hy_mem : y ∈ Icc (-|y|) |y| := ⟨neg_abs_le y, le_abs_self y⟩
  exact ⟨Complex.ext (hre y hy_mem).1 (him y hy_mem).1,
    Complex.ext (hre y hy_mem).2.1 (him y hy_mem).2.1,
    Complex.ext (hre y hy_mem).2.2 (him y hy_mem).2.2⟩

/-- Agreement of `complexJacobiSn k` with `TauCeti.Real.jacobiSn k` along `ℝ` for `k ^ 2 < 1`. -/
theorem complexJacobiSn_ofReal {k : ℝ} (hk : k ^ 2 < 1) (x : ℝ) :
    complexJacobiSn k (x : ℂ) = (jacobiSn k x : ℂ) := by
  by_cases hk0 : k = 0
  · subst hk0; simp [complexJacobiSn_zero_modulus, jacobiSn_zero_modulus]
  · have ha0 : 0 < |k| := abs_pos.2 hk0
    have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
    rcases le_total 0 k with hk_ge | hk_le
    · rw [← abs_of_nonneg hk_ge]; exact (complexJacobi_ofReal_of_Ioo ha0 ha1 x).1
    · have habs : |k| = -k := abs_of_nonpos hk_le
      have h := (complexJacobi_ofReal_of_Ioo ha0 ha1 x).1
      rwa [habs, complexJacobiSn_neg_modulus, jacobiSn_neg_modulus] at h

/-- Agreement of `complexJacobiCn k` with `TauCeti.Real.jacobiCn k` along `ℝ` for `k ^ 2 < 1`. -/
theorem complexJacobiCn_ofReal {k : ℝ} (hk : k ^ 2 < 1) (x : ℝ) :
    complexJacobiCn k (x : ℂ) = (jacobiCn k x : ℂ) := by
  by_cases hk0 : k = 0
  · subst hk0; simp [complexJacobiCn_zero_modulus, jacobiCn_zero_modulus]
  · have ha0 : 0 < |k| := abs_pos.2 hk0
    have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
    rcases le_total 0 k with hk_ge | hk_le
    · rw [← abs_of_nonneg hk_ge]; exact (complexJacobi_ofReal_of_Ioo ha0 ha1 x).2.1
    · have habs : |k| = -k := abs_of_nonpos hk_le
      have h := (complexJacobi_ofReal_of_Ioo ha0 ha1 x).2.1
      rwa [habs, complexJacobiCn_neg_modulus, jacobiCn_neg_modulus] at h

/-- Agreement of `complexJacobiDn k` with `TauCeti.Real.jacobiDn k` along `ℝ` for `k ^ 2 < 1`. -/
theorem complexJacobiDn_ofReal {k : ℝ} (hk : k ^ 2 < 1) (x : ℝ) :
    complexJacobiDn k (x : ℂ) = (jacobiDn k x : ℂ) := by
  by_cases hk0 : k = 0
  · subst hk0; simp [complexJacobiDn_zero_modulus, jacobiDn_zero_modulus]
  · have ha0 : 0 < |k| := abs_pos.2 hk0
    have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
    rcases le_total 0 k with hk_ge | hk_le
    · rw [← abs_of_nonneg hk_ge]; exact (complexJacobi_ofReal_of_Ioo ha0 ha1 x).2.2
    · have habs : |k| = -k := abs_of_nonpos hk_le
      have h := (complexJacobi_ofReal_of_Ioo ha0 ha1 x).2.2
      rwa [habs, complexJacobiDn_neg_modulus, jacobiDn_neg_modulus] at h

/-- Complex derivative `d/dz sn(z, k) = cn(z, k) dn(z, k)` on the strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` for `k ^ 2 < 1`. -/
theorem hasDerivAt_complexJacobiSn {k : ℝ} (hk : k ^ 2 < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    HasDerivAt (complexJacobiSn k) (complexJacobiCn k z * complexJacobiDn k z) z := by
  have hd := hasDerivAt_complexJacobiSn_scaled hk hz
  rwa [jacobiDerivScale_eq_one hk, Complex.ofReal_one, one_mul] at hd

/-- Complex derivative `d/dz cn(z, k) = -sn(z, k) dn(z, k)` on the strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` for `k ^ 2 < 1`. -/
theorem hasDerivAt_complexJacobiCn {k : ℝ} (hk : k ^ 2 < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    HasDerivAt (complexJacobiCn k) (-complexJacobiSn k z * complexJacobiDn k z) z := by
  have hd := hasDerivAt_complexJacobiCn_scaled hk hz
  rwa [jacobiDerivScale_eq_one hk, Complex.ofReal_one, neg_one_mul] at hd

/-- Complex derivative `d/dz dn(z, k) = -k^2 sn(z, k) cn(z, k)` on the strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` for `k ^ 2 < 1`. -/
theorem hasDerivAt_complexJacobiDn {k : ℝ} (hk : k ^ 2 < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    HasDerivAt (complexJacobiDn k)
      (-(k : ℂ) ^ 2 * complexJacobiSn k z * complexJacobiCn k z) z := by
  by_cases hk0 : k = 0
  · subst hk0
    have hconst : complexJacobiDn 0 = fun _ : ℂ ↦ (1 : ℂ) := funext complexJacobiDn_zero_modulus
    simpa [hconst] using hasDerivAt_const z (1 : ℂ)
  · have hd := hasDerivAt_complexJacobiDn_scaled hk hz
    rwa [jacobiDerivScale_eq_one hk, jacobiQuadParam_eq_sq hk0 hk, Complex.ofReal_one,
      Complex.ofReal_pow, neg_one_mul] at hd

end JacobiElliptic

end
