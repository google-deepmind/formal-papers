module

public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.UnivalentFunctions.CaratheodoryCoeff

import Mathlib.Analysis.Calculus.Deriv.Pow
import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur

/-!
# Sharp Coefficient Inequalities on the Carathéodory Class

This module establishes two classical sharp inequalities used in coefficient problems for
normalized Carathéodory functions $\mathcal{P}$ on `Metric.ball (0 : ℂ) 1`, proved under
standard Lean axioms:

1. **Ali third-order Carathéodory inequality** (Ali, 2003, Lemma 1): the sharp bound
   `‖p'''(0)/6 - 2 B p'(0) (p''(0)/2) + D p'(0)³‖ ≤ 2` for `0 ≤ B ≤ 1` and `B (2 B - 1) ≤ D ≤ B`,
   together with an explicit extremal witness `z ↦ caratheodoryExtremalOne 1 (z ^ 3)` attaining
   equality for every `(B, D)`.
2. **Sim–Thomas moduli-difference inequalities** (Sim–Thomas, 2020, Lemma 2): sharp upper bounds
   and attainment witnesses for both
   `‖B₂ p'(0)² + B₃ (p''(0)/2)‖ - ‖B₁ p'(0)‖` and
   `‖B₁ p'(0)‖ - ‖B₂ p'(0)² + B₃ (p''(0)/2)‖` for `0 < B₁`, `B₂ : ℂ`, and `B₃ : ℝ`.

## Main declarations

- `Complex.IsNormalizedCaratheodory.norm_third_coeff_sub_le`,
  `Complex.norm_third_coeff_sub_caratheodoryExtremalOne_zero`: Ali's sharp third-order
  coefficient inequality on $\mathcal{P}$ and its extremal witness.
- `Complex.IsNormalizedCaratheodory.norm_quad_sub_norm_linear_le`,
  `Complex.exists_isNormalizedCaratheodory_norm_quad_sub_norm_linear_eq`: Sim–Thomas upper bound
  and sharpness for `‖B₂ c₁² + B₃ c₂‖ - ‖B₁ c₁‖`.
- `Complex.IsNormalizedCaratheodory.norm_linear_sub_norm_quad_le`,
  `Complex.exists_isNormalizedCaratheodory_norm_linear_sub_norm_quad_eq`: Sim–Thomas upper bound
  and sharpness for `‖B₁ c₁‖ - ‖B₂ c₁² + B₃ c₂‖`.

## References

* Sanju Mandal, Molla Basir Ahamed, *Results on Logarithmic Coefficients for the Class of
  Bounded Turning Functions*, arXiv:2502.02898 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Ali's third-order Carathéodory coefficient inequality -/

section AliThirdCoeff

private lemma hasDerivAt_iteratedDeriv_two_on_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f z) z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hf.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt

private lemma hasDerivAt_iteratedDeriv_three_on_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f z) z := by
  have hfn : iteratedDeriv 2 f = deriv (deriv f) := by
    ext w; rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hfn, iteratedDeriv_succ, hfn]
  exact (((hf.deriv isOpen_ball).deriv isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds hz)).hasDerivAt

private lemma norm_add_real_mul_le_of_mem_Icc (u v : ℂ) {D D₁ D₂ M : ℝ}
    (hlo : D₁ ≤ D) (hhi : D ≤ D₂)
    (h1 : ‖u + (D₁ : ℂ) * v‖ ≤ M) (h2 : ‖u + (D₂ : ℂ) * v‖ ≤ M) :
    ‖u + (D : ℂ) * v‖ ≤ M := by
  rcases eq_or_lt_of_le (hlo.trans hhi) with hEq | hlt
  · rw [le_antisymm (hhi.trans hEq.symm.le) hlo]; exact h1
  · set θ : ℝ := (D - D₁) / (D₂ - D₁)
    have hdenom : 0 < D₂ - D₁ := sub_pos.mpr hlt
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hlo) hdenom.le
    have hθ1 : θ ≤ 1 := (div_le_one hdenom).mpr (by linarith)
    have hDcast : (D : ℂ) = ((1 - θ : ℝ) : ℂ) * (D₁ : ℂ) + (θ : ℂ) * (D₂ : ℂ) := by
      have hreal : (1 - θ) * D₁ + θ * D₂ = D := by dsimp [θ]; field_simp [hdenom.ne']; ring
      exact_mod_cast hreal.symm
    have hcomb : u + (D : ℂ) * v =
        ((1 - θ : ℝ) : ℂ) * (u + (D₁ : ℂ) * v) + (θ : ℂ) * (u + (D₂ : ℂ) * v) := by
      rw [hDcast]; push_cast; ring
    calc ‖u + (D : ℂ) * v‖
        ≤ ‖((1 - θ : ℝ) : ℂ) * (u + (D₁ : ℂ) * v)‖ + ‖(θ : ℂ) * (u + (D₂ : ℂ) * v)‖ := by
            rw [hcomb]; exact norm_add_le _ _
      _ = (1 - θ) * ‖u + (D₁ : ℂ) * v‖ + θ * ‖u + (D₂ : ℂ) * v‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
      _ ≤ M := by nlinarith only [hθ0, hθ1, h1, h2]

private lemma iteratedDeriv_three_inv_zero_div_six {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    iteratedDeriv 3 (fun z ↦ (p z)⁻¹) 0 / 6 =
      -(iteratedDeriv 3 p 0 / 6 - 2 * deriv p 0 * (iteratedDeriv 2 p 0 / 2) +
        (deriv p 0) ^ 3) := by
  let q : ℂ → ℂ := fun z ↦ (p z)⁻¹
  have hp_diff : DifferentiableOn ℂ p (ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hp0 : p 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  have hq : IsNormalizedCaratheodory q := hp.inv
  have hq_diff : DifferentiableOn ℂ q (ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hq).1).1
  have hq0 : q 0 = 1 := (isNormalizedCaratheodory_iff.mp hq).2
  have hd1 : ∀ z ∈ ball (0 : ℂ) 1, deriv p z * q z + p z * deriv q z = 0 := fun z hz ↦ by
    have h1 := (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.fun_mul
      (hq_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hev : (fun w ↦ p w * q w) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball 0 1, isOpen_ball.mem_nhds hz, fun w hw ↦ mul_inv_cancel₀ (hp.ne_zero hw)⟩
    simpa [deriv_const] using h1.deriv.symm.trans hev.deriv_eq
  have hd2 : ∀ z ∈ ball (0 : ℂ) 1,
      iteratedDeriv 2 p z * q z + 2 * deriv p z * deriv q z + p z * iteratedDeriv 2 q z = 0 :=
    fun z hz ↦ by
      have hsum := ((hasDerivAt_iteratedDeriv_two_on_ball hp_diff hz).fun_mul
          (hq_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).fun_add
        ((hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.fun_mul
          (hasDerivAt_iteratedDeriv_two_on_ball hq_diff hz))
      have hev : (fun w ↦ deriv p w * q w + p w * deriv q w) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 1, isOpen_ball.mem_nhds hz, hd1⟩
      have h0 := hsum.deriv.symm.trans hev.deriv_eq
      simp only [deriv_const] at h0; linear_combination h0
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd3_zero :
      iteratedDeriv 3 p 0 * q 0 + 3 * iteratedDeriv 2 p 0 * deriv q 0 +
        3 * deriv p 0 * iteratedDeriv 2 q 0 + p 0 * iteratedDeriv 3 q 0 = 0 := by
    have hsum := (((hasDerivAt_iteratedDeriv_three_on_ball hp_diff h0_mem).fun_mul
        (hq_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt).fun_add
      (((hasDerivAt_iteratedDeriv_two_on_ball hp_diff h0_mem).const_mul 2).fun_mul
        (hasDerivAt_iteratedDeriv_two_on_ball hq_diff h0_mem))).fun_add
      ((hp_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt.fun_mul
        (hasDerivAt_iteratedDeriv_three_on_ball hq_diff h0_mem))
    have hev :
        (fun w ↦ iteratedDeriv 2 p w * q w + 2 * deriv p w * deriv q w +
          p w * iteratedDeriv 2 q w) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (0 : ℂ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 1, isOpen_ball.mem_nhds h0_mem, hd2⟩
    have h0 := hsum.deriv.symm.trans hev.deriv_eq
    simp only [deriv_const] at h0; linear_combination h0
  have h1_0 := hd1 0 h0_mem
  have h2_0 := hd2 0 h0_mem
  rw [hp0, hq0] at h1_0 h2_0 hd3_zero
  have hq1_0 : deriv q 0 = -deriv p 0 := by linear_combination h1_0
  have hq2_0 : iteratedDeriv 2 q 0 = -iteratedDeriv 2 p 0 + 2 * (deriv p 0) ^ 2 := by
    linear_combination h2_0 - 2 * deriv p 0 * hq1_0
  linear_combination (hd3_zero - 3 * iteratedDeriv 2 p 0 * hq1_0 - 3 * deriv p 0 * hq2_0) / 6

private lemma iteratedDeriv_three_comp_mul_zero_div_six {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    iteratedDeriv 3 (fun z ↦ p (u * z)) 0 / 6 = u ^ 3 * (iteratedDeriv 3 p 0 / 6) := by
  have hp_diff : DifferentiableOn ℂ p (ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hmaps : ∀ z ∈ ball (0 : ℂ) 1, u * z ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    calc ‖u * z‖ = ‖u‖ * ‖z‖ := norm_mul u z
      _ ≤ 1 * ‖z‖ := by gcongr
      _ < 1 := by simpa using hz
  have hmul : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ u * w) u z := fun z ↦ by
    simpa using (hasDerivAt_id z).const_mul u
  have hd1 : ∀ z ∈ ball (0 : ℂ) 1, deriv (fun w ↦ p (u * w)) z = u * deriv p (u * z) :=
    fun z hz ↦ by
      have hcomp : HasDerivAt (fun w ↦ p (u * w)) (deriv p (u * z) * u) z :=
        (hp_diff.differentiableAt (isOpen_ball.mem_nhds (hmaps z hz))).hasDerivAt.comp z (hmul z)
      rw [hcomp.deriv, mul_comm]
  have hd2 : ∀ z ∈ ball (0 : ℂ) 1,
      iteratedDeriv 2 (fun w ↦ p (u * w)) z = u ^ 2 * iteratedDeriv 2 p (u * z) := fun z hz ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (fun w ↦ p (u * w)) =ᶠ[𝓝 z] fun w ↦ u * deriv p (u * w) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 1, isOpen_ball.mem_nhds hz, hd1⟩
    rw [hev.deriv_eq]
    have hcomp : HasDerivAt (fun w ↦ u * deriv p (u * w))
        (u * (iteratedDeriv 2 p (u * z) * u)) z :=
      ((hasDerivAt_iteratedDeriv_two_on_ball hp_diff (hmaps z hz)).comp z (hmul z)).const_mul u
    rw [hcomp.deriv]; ring
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd3 : iteratedDeriv 3 (fun w ↦ p (u * w)) 0 = u ^ 3 * iteratedDeriv 3 p 0 := by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv 2 (fun w ↦ p (u * w)) =ᶠ[𝓝 (0 : ℂ)]
        fun w ↦ u ^ 2 * iteratedDeriv 2 p (u * w) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 1, isOpen_ball.mem_nhds h0_mem, hd2⟩
    rw [hev.deriv_eq]
    have h0' : u * 0 ∈ ball (0 : ℂ) 1 := by simp
    have hcomp : HasDerivAt (fun w ↦ u ^ 2 * iteratedDeriv 2 p (u * w))
        (u ^ 2 * (iteratedDeriv 3 p (u * 0) * u)) 0 :=
      ((hasDerivAt_iteratedDeriv_three_on_ball hp_diff h0').comp 0 (hmul 0)).const_mul (u ^ 2)
    rw [hcomp.deriv, mul_zero]; ring
  rw [hd3]; ring

private lemma ali_endpoint_nonneg {t q r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hq0 : -1 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ (t ^ 2 + r ^ 2 * (1 - t ^ 2)) ^ 2 -
      ((2 * q ^ 2 - 1) * t ^ 3 - 2 * q * t * (1 - t ^ 2) * r - t * (1 - t ^ 2) * r ^ 2) ^ 2 := by
  set M : ℝ := t ^ 2 + r ^ 2 * (1 - t ^ 2)
  set Z : ℝ := (2 * q ^ 2 - 1) * t ^ 3 - 2 * q * t * (1 - t ^ 2) * r - t * (1 - t ^ 2) * r ^ 2
  have hsub : M - Z = (1 - t) * ((1 + t) * r + q * t) ^ 2 + t ^ 2 * (1 + t) * (1 - q ^ 2) := by
    dsimp [M, Z]; ring
  have hadd : M + Z = (1 + t) * ((1 - t) * r - q * t) ^ 2 + t ^ 2 * (1 - t) * (1 - q ^ 2) := by
    dsimp [M, Z]; ring
  rw [show M ^ 2 - Z ^ 2 = (M - Z) * (M + Z) by ring, hsub, hadd]
  have h1q : 0 ≤ 1 - q ^ 2 := by nlinarith only [hq0, hq1]
  have h1t : 0 ≤ 1 - t := by linarith
  apply mul_nonneg <;> positivity

private lemma ali_quadratic_bound {t q : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hq0 : -1 ≤ q) (hq1 : q ≤ 1) (x : ℂ) :
    ‖(((2 * q ^ 2 - 1) * t ^ 3 : ℝ) : ℂ) -
        ((2 * q * t * (1 - t ^ 2) : ℝ) : ℂ) * x -
        ((t * (1 - t ^ 2) : ℝ) : ℂ) * x ^ 2‖ ≤
      t ^ 2 + ‖x‖ ^ 2 * (1 - t ^ 2) := by
  set r : ℝ := ‖x‖
  set M : ℝ := t ^ 2 + r ^ 2 * (1 - t ^ 2)
  set α : ℝ := (2 * q ^ 2 - 1) * t ^ 3
  set β : ℝ := -2 * q * t * (1 - t ^ 2)
  set γ : ℝ := -t * (1 - t ^ 2)
  set Z : ℂ := (α : ℂ) + (β : ℂ) * x + (γ : ℂ) * x ^ 2
  have hZeq : (((2 * q ^ 2 - 1) * t ^ 3 : ℝ) : ℂ) -
      ((2 * q * t * (1 - t ^ 2) : ℝ) : ℂ) * x -
      ((t * (1 - t ^ 2) : ℝ) : ℂ) * x ^ 2 = Z := by dsimp [Z, α, β, γ]; push_cast; ring
  rw [hZeq]
  have hr0 : 0 ≤ r := norm_nonneg x
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht0, ht1]
  have hM0 : 0 ≤ M := by positivity
  suffices hsq : 0 ≤ M ^ 2 - ‖Z‖ ^ 2 by nlinarith only [hsq, hM0, norm_nonneg Z]
  rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
  · have hZ0 : Z = (α : ℂ) := by simp [Z, norm_eq_zero.mp hr_eq.symm]
    rw [hZ0, Complex.norm_real, Real.norm_eq_abs, sq_abs, show M = t ^ 2 by simp [M, ← hr_eq],
      show (t ^ 2) ^ 2 - α ^ 2 = t ^ 4 * (1 - (2 * q ^ 2 - 1) ^ 2 * t ^ 2) by dsimp [α]; ring]
    have hq2 : q ^ 2 ≤ 1 := by nlinarith only [hq0, hq1]
    have hq_sq : (2 * q ^ 2 - 1) ^ 2 ≤ 1 := by nlinarith only [sq_nonneg q, hq2]
    have h1 : 0 ≤ 1 - (2 * q ^ 2 - 1) ^ 2 * t ^ 2 := by
      nlinarith only [hq_sq, sq_nonneg (2 * q ^ 2 - 1), h1t, sq_nonneg t]
    exact mul_nonneg (by positivity) h1
  · set c : ℝ := x.re / r
    set s : ℝ := x.im / r
    have hx_re : x.re = r * c := by dsimp [c]; field_simp [hr_pos.ne']
    have hx_im : x.im = r * s := by dsimp [s]; field_simp [hr_pos.ne']
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      have hnorm : x.re ^ 2 + x.im ^ 2 = r ^ 2 := by
        have := Complex.normSq_eq_norm_sq x; rw [Complex.normSq_apply] at this; linarith
      have h2 : r ^ 2 * (c ^ 2 + s ^ 2) = r ^ 2 := by
        calc r ^ 2 * (c ^ 2 + s ^ 2) = (r * c) ^ 2 + (r * s) ^ 2 := by ring
          _ = x.re ^ 2 + x.im ^ 2 := by rw [← hx_re, ← hx_im]
          _ = r ^ 2 := hnorm
      nlinarith only [h2, sq_pos_of_pos hr_pos]
    have hc_lo : -1 ≤ c := by nlinarith only [hcs, sq_nonneg s]
    have hc_hi : c ≤ 1 := by nlinarith only [hcs, sq_nonneg s]
    have hZ_norm_sq : ‖Z‖ ^ 2 = Z.re ^ 2 + Z.im ^ 2 := by
      have := Complex.normSq_eq_norm_sq Z; rw [Complex.normSq_apply] at this; linarith
    have hZ_re : Z.re = α + β * (r * c) + γ * (r ^ 2 * (2 * c ^ 2 - 1)) := by
      have hre : Z.re = α + β * x.re + γ * (x.re * x.re - x.im * x.im) := by simp [Z, sq]
      rw [hre, hx_re, hx_im]; linear_combination -γ * r ^ 2 * hcs
    have hZ_im : Z.im = r * s * (β + 2 * γ * r * c) := by
      have him : Z.im = β * x.im + γ * (x.re * x.im + x.im * x.re) := by simp [Z, sq]
      rw [him, hx_re, hx_im]; ring
    set A : ℝ := 4 * r ^ 2 * t ^ 4 * (1 - t ^ 2) * (2 * q ^ 2 - 1)
    set Bc : ℝ := 4 * q * r * t ^ 2 * (1 - t ^ 2) * (t ^ 2 * (2 * q ^ 2 - 1) - (1 - t ^ 2) * r ^ 2)
    set Cc : ℝ := M ^ 2 - (α - γ * r ^ 2) ^ 2 - r ^ 2 * β ^ 2
    have hAeq : -4 * α * γ * r ^ 2 = A := by dsimp [A, α, γ]; ring
    have hBeq : -2 * β * r * (α + γ * r ^ 2) = Bc := by dsimp [Bc, α, β, γ]; ring
    have hP : M ^ 2 - ‖Z‖ ^ 2 = A * c ^ 2 + Bc * c + Cc := by
      rw [hZ_norm_sq, hZ_re, hZ_im]
      have hZim2 : (r * s * (β + 2 * γ * r * c)) ^ 2 =
          r ^ 2 * (1 - c ^ 2) * (β + 2 * γ * r * c) ^ 2 := by
        rw [show (r * s * (β + 2 * γ * r * c)) ^ 2 = r ^ 2 * s ^ 2 * (β + 2 * γ * r * c) ^ 2
          by ring, show s ^ 2 = 1 - c ^ 2 by linarith]
      rw [hZim2, ← hAeq, ← hBeq]; dsimp [Cc]; ring
    have hP1 : 0 ≤ A + Bc + Cc := by
      rw [show A + Bc + Cc = M ^ 2 - (α + β * r + γ * r ^ 2) ^ 2 by
        rw [← hAeq, ← hBeq]; dsimp [Cc]; ring]
      simpa [M, α, β, γ, sub_eq_add_neg, mul_assoc, mul_left_comm, mul_comm] using
        ali_endpoint_nonneg (r := r) ht0 ht1 hq0 hq1
    have hPm1 : 0 ≤ A - Bc + Cc := by
      rw [show A - Bc + Cc = M ^ 2 - (α - β * r + γ * r ^ 2) ^ 2 by
        rw [← hAeq, ← hBeq]; dsimp [Cc]; ring]
      have hneg := ali_endpoint_nonneg (r := r) ht0 ht1 (q := -q) (by linarith) (by linarith)
      convert hneg using 2; dsimp [M, α, β, γ]; ring
    rw [hP]
    by_cases hA : A ≤ 0
    · rw [show A * c ^ 2 + Bc * c + Cc =
        ((1 + c) / 2) * (A + Bc + Cc) + ((1 - c) / 2) * (A - Bc + Cc) + (-A) * (1 - c ^ 2) by ring]
      have h1c2 : 0 ≤ 1 - c ^ 2 := by nlinarith only [hc_lo, hc_hi]
      have hnegA : 0 ≤ -A := by linarith
      have hc1 : 0 ≤ (1 + c) / 2 := by linarith
      have hc2 : 0 ≤ (1 - c) / 2 := by linarith
      positivity
    · push Not at hA
      by_cases hBc : 2 * A ≤ |Bc|
      · rcases le_abs.mp hBc with hpos | hneg
        · rw [show A * c ^ 2 + Bc * c + Cc =
            (A - Bc + Cc) + (c + 1) * (A * (c - 1) + Bc) by ring]
          have hterm : 0 ≤ A * (c - 1) + Bc := by nlinarith only [hA, hc_lo, hpos]
          have := mul_nonneg (show 0 ≤ c + 1 by linarith) hterm
          linarith
        · rw [show A * c ^ 2 + Bc * c + Cc =
            (A + Bc + Cc) + (1 - c) * (-A * (c + 1) - Bc) by ring]
          have hterm : 0 ≤ -A * (c + 1) - Bc := by nlinarith only [hA, hc_hi, hneg]
          have := mul_nonneg (show 0 ≤ 1 - c by linarith) hterm
          linarith
      · push Not at hBc
        have h2q : 0 < 2 * q ^ 2 - 1 := by
          by_contra hle; push Not at hle
          have : A ≤ 0 := by dsimp [A]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
          linarith
        have hq2_pos : 0 < q ^ 2 := by linarith
        have ht_pos : 0 < t := by
          by_contra hle; have : A = 0 := by simp [A, le_antisymm (not_lt.mp hle) ht0]
          linarith
        have h1t_pos : 0 < 1 - t ^ 2 := by
          by_contra hle; have : A = 0 := by simp [A, le_antisymm (not_lt.mp hle) h1t]
          linarith
        set T : ℝ := t ^ 2
        set Q : ℝ := q ^ 2
        set u : ℝ := (1 - T) * r ^ 2
        set v : ℝ := T * (2 * Q - 1)
        have hu_pos : 0 < u := mul_pos h1t_pos (sq_pos_of_pos hr_pos)
        have hA_uv : A = 4 * T * u * v := by dsimp [A, T, Q, u, v]; ring
        have hBc_sq_eq : Bc ^ 2 = 16 * Q * T ^ 2 * (1 - T) * u * (v - u) ^ 2 := by
          dsimp [Bc, T, Q, u, v]; ring
        have hCc_uv : Cc = (T + u) ^ 2 - T * (v + u) ^ 2 - 4 * Q * T * (1 - T) * u := by
          dsimp [Cc, M, α, β, γ, T, Q, u, v]; ring
        have hBc_sq : Bc ^ 2 ≤ 4 * A ^ 2 := by
          calc Bc ^ 2 = |Bc| ^ 2 := (sq_abs Bc).symm
            _ ≤ (2 * A) ^ 2 := by nlinarith only [hBc, hA, abs_nonneg Bc]
            _ = 4 * A ^ 2 := by ring
        have hdiff_nonneg : 0 ≤ 4 * u * v ^ 2 - (1 - T) * Q * (v - u) ^ 2 := by
          have hid : 4 * A ^ 2 - Bc ^ 2 =
              16 * T ^ 2 * u * (4 * u * v ^ 2 - (1 - T) * Q * (v - u) ^ 2) := by
            rw [hA_uv, hBc_sq_eq]; ring
          have hT_pos : 0 < T := sq_pos_of_pos ht_pos
          exact nonneg_of_mul_nonneg_right
            (show 0 ≤ 16 * T ^ 2 * u * (4 * u * v ^ 2 - (1 - T) * Q * (v - u) ^ 2) by linarith)
            (by positivity)
        have hdisc_id :
            Q * (4 * A * Cc - Bc ^ 2) =
              16 * T ^ 2 * u * (1 - Q) *
                ((4 * u * v ^ 2 - (1 - T) * Q * (v - u) ^ 2) +
                  4 * T ^ 2 * (2 * Q - 1) * (Q ^ 2 + (1 - Q) * u)) := by
          rw [hA_uv, hCc_uv, hBc_sq_eq]; dsimp [v]; ring
        have h1q : 0 ≤ 1 - Q := by dsimp [Q]; nlinarith only [hq0, hq1]
        have hdisc_mul : 0 ≤ Q * (4 * A * Cc - Bc ^ 2) := by
          rw [hdisc_id]
          have hT0 : 0 ≤ T := sq_nonneg t
          have hQ0 : 0 ≤ Q := sq_nonneg q
          have h2Q : 0 ≤ 2 * Q - 1 := h2q.le
          have hsec : 0 ≤ 4 * T ^ 2 * (2 * Q - 1) * (Q ^ 2 + (1 - Q) * u) := by positivity
          exact mul_nonneg (by positivity) (by linarith)
        have hdisc : 0 ≤ 4 * A * Cc - Bc ^ 2 := nonneg_of_mul_nonneg_right hdisc_mul hq2_pos
        have h4AP : 0 ≤ 4 * A * (A * c ^ 2 + Bc * c + Cc) := by
          rw [show 4 * A * (A * c ^ 2 + Bc * c + Cc) =
            (2 * A * c + Bc) ^ 2 + (4 * A * Cc - Bc ^ 2) by ring]
          linarith [sq_nonneg (2 * A * c + Bc)]
        exact nonneg_of_mul_nonneg_right h4AP (by linarith)

/-- **Ali's third-order Carathéodory coefficient inequality** (Ali, 2003, Lemma 1): for every
normalized Carathéodory function `p` and real parameters `B, D` satisfying `0 ≤ B ≤ 1` and
`B (2 B - 1) ≤ D ≤ B`, the third-order functional
`p'''(0)/6 - 2 B p'(0) (p''(0)/2) + D p'(0)³` has norm at most `2`. -/
theorem IsNormalizedCaratheodory.norm_third_coeff_sub_le {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {B D : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (hD_lo : B * (2 * B - 1) ≤ D) (hD_hi : D ≤ B) :
    ‖iteratedDeriv 3 p 0 / 6 - 2 * (B : ℂ) * deriv p 0 * (iteratedDeriv 2 p 0 / 2) +
      (D : ℂ) * (deriv p 0) ^ 3‖ ≤ 2 := by
  apply norm_add_real_mul_le_of_mem_Icc
    (iteratedDeriv 3 p 0 / 6 - 2 * (B : ℂ) * deriv p 0 * (iteratedDeriv 2 p 0 / 2))
    ((deriv p 0) ^ 3) hD_lo hD_hi
  · set u : ℂ := if deriv p 0 = 0 then 1 else ((‖deriv p 0‖ : ℝ) : ℂ) / deriv p 0
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]; split_ifs with h0
      · simp
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
    let p' : ℂ → ℂ := fun z ↦ p (u * z)
    have hp' : IsNormalizedCaratheodory p' := hp.comp_mul hu_norm.le
    have hc1' : deriv p' 0 = u * deriv p 0 := hp.deriv_comp_mul_zero u
    have hscale :
        iteratedDeriv 3 p' 0 / 6 - 2 * (B : ℂ) * deriv p' 0 * (iteratedDeriv 2 p' 0 / 2) +
          ((B * (2 * B - 1) : ℝ) : ℂ) * (deriv p' 0) ^ 3 =
        u ^ 3 * (iteratedDeriv 3 p 0 / 6 - 2 * (B : ℂ) * deriv p 0 * (iteratedDeriv 2 p 0 / 2) +
          ((B * (2 * B - 1) : ℝ) : ℂ) * (deriv p 0) ^ 3) := by
      rw [hc1', hp.iteratedDeriv_two_comp_mul_zero_div_two u,
        iteratedDeriv_three_comp_mul_zero_div_six hp hu_norm.le]; ring
    rw [show ‖iteratedDeriv 3 p 0 / 6 - 2 * (B : ℂ) * deriv p 0 * (iteratedDeriv 2 p 0 / 2) +
          ((B * (2 * B - 1) : ℝ) : ℂ) * (deriv p 0) ^ 3‖ =
        ‖iteratedDeriv 3 p' 0 / 6 - 2 * (B : ℂ) * deriv p' 0 * (iteratedDeriv 2 p' 0 / 2) +
          ((B * (2 * B - 1) : ℝ) : ℂ) * (deriv p' 0) ^ 3‖ by
      rw [hscale, norm_mul, norm_pow, hu_norm, one_pow, one_mul]]
    have hp'1_real : deriv p' 0 = ((‖deriv p 0‖ : ℝ) : ℂ) := by
      rw [hc1']; dsimp [u]; split_ifs with h0
      · simp [h0]
      · exact div_mul_cancel₀ _ h0
    obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, h1, h2, h3⟩ := hp'.exists_coeff_one_two_three_repr
    set t : ℝ := ‖deriv p 0‖ / 2
    have ht₁_eq : t₁ = (t : ℂ) := by
      have h2t : 2 * t₁ = ((‖deriv p 0‖ : ℝ) : ℂ) := h1.symm.trans hp'1_real
      dsimp [t]; push_cast; linear_combination h2t / 2
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      have : ‖(t : ℂ)‖ ≤ 1 := ht₁_eq ▸ ht₁
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0] at this
    have ht₁_norm : ‖t₁‖ = t := by
      rw [ht₁_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    have ht₁_conj : starRingEnd ℂ t₁ = (t : ℂ) := by rw [ht₁_eq, conj_ofReal]
    set q : ℝ := 2 * B - 1
    have hdecomp :
        iteratedDeriv 3 p' 0 / 6 - 2 * (B : ℂ) * deriv p' 0 * (iteratedDeriv 2 p' 0 / 2) +
          ((B * (2 * B - 1) : ℝ) : ℂ) * (deriv p' 0) ^ 3 =
        2 * ((((1 - t ^ 2) * (1 - ‖t₂‖ ^ 2) : ℝ) : ℂ) * t₃ +
          ((((2 * q ^ 2 - 1) * t ^ 3 : ℝ) : ℂ) -
            ((2 * q * t * (1 - t ^ 2) : ℝ) : ℂ) * t₂ -
            ((t * (1 - t ^ 2) : ℝ) : ℂ) * t₂ ^ 2)) := by
      rw [h1, h2, h3, ht₁_norm, ht₁_conj, ht₁_eq,
        show (B : ℂ) = ((q + 1 : ℝ) : ℂ) / 2 by dsimp [q]; push_cast; ring,
        show ((B * (2 * B - 1) : ℝ) : ℂ) = ((q + 1 : ℝ) : ℂ) * (q : ℂ) / 2 by
          dsimp [q]; push_cast; ring]
      push_cast; ring
    rw [hdecomp, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have htri := norm_add_le
      ((((1 - t ^ 2) * (1 - ‖t₂‖ ^ 2) : ℝ) : ℂ) * t₃)
      ((((2 * q ^ 2 - 1) * t ^ 3 : ℝ) : ℂ) -
        ((2 * q * t * (1 - t ^ 2) : ℝ) : ℂ) * t₂ -
        ((t * (1 - t ^ 2) : ℝ) : ℂ) * t₂ ^ 2)
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht0, ht1]
    have h1x : 0 ≤ 1 - ‖t₂‖ ^ 2 := by nlinarith only [ht₂, norm_nonneg t₂]
    have hterm1 : ‖(((1 - t ^ 2) * (1 - ‖t₂‖ ^ 2) : ℝ) : ℂ) * t₃‖ ≤
        (1 - t ^ 2) * (1 - ‖t₂‖ ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1t h1x)]
      exact mul_le_of_le_one_right (mul_nonneg h1t h1x) ht₃
    have hterm2 := ali_quadratic_bound (q := q) ht0 ht1 (by linarith) (by linarith) t₂
    nlinarith only [htri, hterm1, hterm2]
  · rw [show iteratedDeriv 3 p 0 / 6 - 2 * (B : ℂ) * deriv p 0 * (iteratedDeriv 2 p 0 / 2) +
        (B : ℂ) * (deriv p 0) ^ 3 =
      iteratedDeriv 3 p 0 / 6 +
        (B : ℂ) * ((deriv p 0) ^ 3 - 2 * deriv p 0 * (iteratedDeriv 2 p 0 / 2)) by ring]
    apply norm_add_real_mul_le_of_mem_Icc _ _ hB0 hB1
    · simpa [Nat.factorial] using hp.norm_iteratedDeriv_zero_div_factorial_le (n := 3) (by omega)
    · have hinv := hp.inv.norm_iteratedDeriv_zero_div_factorial_le (n := 3) (by omega)
      have hfac : ((Nat.factorial 3 : ℕ) : ℂ) = 6 := by norm_num [Nat.factorial]
      rw [hfac, iteratedDeriv_three_inv_zero_div_six hp, norm_neg] at hinv
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hinv

/-- **Sharpness of Ali's third-order Carathéodory inequality**: the normalized Carathéodory
function `z ↦ caratheodoryExtremalOne 1 (z ^ 3) = (1 + z³) / (1 - z³)` has first two Taylor
coefficients zero and third Taylor coefficient `2`, attaining equality `= 2` in
`Complex.IsNormalizedCaratheodory.norm_third_coeff_sub_le` for all real `B, D`. -/
theorem norm_third_coeff_sub_caratheodoryExtremalOne_zero (B D : ℝ) :
    IsNormalizedCaratheodory (fun z ↦ caratheodoryExtremalOne 1 (z ^ 3)) ∧
      ‖iteratedDeriv 3 (fun z ↦ caratheodoryExtremalOne 1 (z ^ 3)) 0 / 6 -
        2 * (B : ℂ) * deriv (fun z ↦ caratheodoryExtremalOne 1 (z ^ 3)) 0 *
          (iteratedDeriv 2 (fun z ↦ caratheodoryExtremalOne 1 (z ^ 3)) 0 / 2) +
        (D : ℂ) * (deriv (fun z ↦ caratheodoryExtremalOne 1 (z ^ 3)) 0) ^ 3‖ = 2 := by
  let f : ℂ → ℂ := fun z ↦ caratheodoryExtremalOne 1 (z ^ 3)
  have hf_car : IsNormalizedCaratheodory f := by
    have hbase := isNormalizedCaratheodory_caratheodoryExtremalOne (t₁ := (1 : ℂ)) (by simp)
    rw [isNormalizedCaratheodory_iff] at hbase ⊢
    refine ⟨hbase.1.comp_mapsTo (differentiable_pow 3).differentiableOn fun z hz ↦ ?_, by simp [f]⟩
    rw [mem_ball_zero_iff] at hz ⊢; rw [norm_pow]
    nlinarith only [hz, norm_nonneg z, sq_nonneg ‖z‖]
  have hf_diff : DifferentiableOn ℂ f (ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hf_car).1).1
  have hf0 : f 0 = 1 := (isNormalizedCaratheodory_iff.mp hf_car).2
  have hrel : ∀ z ∈ ball (0 : ℂ) 1, (1 - z ^ 3) * f z = 1 + z ^ 3 := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz
    have hne : 1 - z ^ 3 ≠ 0 := fun h0 ↦ by
      have hnorm : ‖z ^ 3‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      rw [norm_pow] at hnorm; nlinarith only [hz, hnorm, norm_nonneg z, sq_nonneg ‖z‖]
    simp only [f, caratheodoryExtremalOne_apply, one_mul]
    exact mul_div_cancel₀ _ hne
  have hd1 : ∀ z ∈ ball (0 : ℂ) 1, -3 * z ^ 2 * f z + (1 - z ^ 3) * deriv f z = 3 * z ^ 2 :=
    fun z hz ↦ by
      have hL := ((hasDerivAt_pow 3 z).const_sub (1 : ℂ)).fun_mul
        (hf_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hev : (fun w : ℂ ↦ (1 - w ^ 3) * f w) =ᶠ[𝓝 z] fun w : ℂ ↦ 1 + w ^ 3 :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 1, isOpen_ball.mem_nhds hz, hrel⟩
      have hEq := hL.deriv.symm.trans (hev.deriv_eq.trans ((hasDerivAt_pow 3 z).const_add 1).deriv)
      linear_combination hEq
  have hd2 : ∀ z ∈ ball (0 : ℂ) 1,
      -6 * z * f z - 6 * z ^ 2 * deriv f z + (1 - z ^ 3) * iteratedDeriv 2 f z = 6 * z :=
    fun z hz ↦ by
      have h1 : HasDerivAt (fun w : ℂ ↦ -3 * w ^ 2) (-6 * z) z := by
        convert (hasDerivAt_pow 2 z).const_mul (-3 : ℂ) using 1; ring
      have h2 : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 3) (-3 * z ^ 2) z := by
        convert (hasDerivAt_pow 3 z).const_sub (1 : ℂ) using 1; ring
      have hL := (h1.fun_mul
        (hf_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).fun_add
        (h2.fun_mul (hasDerivAt_iteratedDeriv_two_on_ball hf_diff hz))
      have hR : HasDerivAt (fun w : ℂ ↦ 3 * w ^ 2) (6 * z) z := by
        convert (hasDerivAt_pow 2 z).const_mul (3 : ℂ) using 1; ring
      have hev : (fun w : ℂ ↦ -3 * w ^ 2 * f w + (1 - w ^ 3) * deriv f w) =ᶠ[𝓝 z]
          fun w : ℂ ↦ 3 * w ^ 2 :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 1, isOpen_ball.mem_nhds hz, hd1⟩
      have hEq := hL.deriv.symm.trans (hev.deriv_eq.trans hR.deriv)
      linear_combination hEq
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hc1 : deriv f 0 = 0 := by simpa using hd1 0 h0_mem
  have hc2 : iteratedDeriv 2 f 0 = 0 := by simpa using hd2 0 h0_mem
  have hc3 : iteratedDeriv 3 f 0 = 12 := by
    have ha : HasDerivAt (fun w : ℂ ↦ -6 * w) (-6) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-6 : ℂ)
    have hb : HasDerivAt (fun w : ℂ ↦ 6 * w ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℂ)).const_mul (6 : ℂ)
    have hc : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 3) 0 0 := by
      simpa using (hasDerivAt_pow 3 (0 : ℂ)).const_sub (1 : ℂ)
    have hL := ((ha.fun_mul
        (hf_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt).fun_sub
      (hb.fun_mul (hasDerivAt_iteratedDeriv_two_on_ball hf_diff h0_mem))).fun_add
      (hc.fun_mul (hasDerivAt_iteratedDeriv_three_on_ball hf_diff h0_mem))
    have hR : HasDerivAt (fun w : ℂ ↦ 6 * w) 6 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (6 : ℂ)
    have hev :
        (fun w : ℂ ↦ -6 * w * f w - 6 * w ^ 2 * deriv f w +
          (1 - w ^ 3) * iteratedDeriv 2 f w) =ᶠ[𝓝 (0 : ℂ)] fun w : ℂ ↦ 6 * w :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 1, isOpen_ball.mem_nhds h0_mem, hd2⟩
    have hEq := hL.deriv.symm.trans (hev.deriv_eq.trans hR.deriv)
    simp only [hf0, mul_zero, zero_mul, sub_zero, add_zero, zero_add,
      zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0), mul_one, one_mul] at hEq
    linear_combination hEq
  refine ⟨hf_car, ?_⟩
  change ‖iteratedDeriv 3 f 0 / 6 - 2 * (B : ℂ) * deriv f 0 * (iteratedDeriv 2 f 0 / 2) +
    (D : ℂ) * (deriv f 0) ^ 3‖ = 2
  rw [hc1, hc2, hc3]; norm_num

end AliThirdCoeff

/-! ### Sim–Thomas moduli-difference inequalities on $\mathcal{P}$ -/

section SimThomas

/-- **Sim–Thomas upper bound** for `‖B₂ p'(0)² + B₃ (p''(0)/2)‖ - ‖B₁ p'(0)‖` (Sim–Thomas, 2020,
Lemma 2(i)): for any normalized Carathéodory function `p`, `0 < B₁`, `B₂ : ℂ`, and `B₃ : ℝ`, the
difference is bounded by `‖4 B₂ + 2 B₃‖ - 2 B₁` when `|B₃| + B₁ ≤ ‖2 B₂ + B₃‖` and by `2 |B₃|`
otherwise. -/
theorem IsNormalizedCaratheodory.norm_quad_sub_norm_linear_le {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {B₁ : ℝ} (hB₁ : 0 < B₁) (B₂ : ℂ) (B₃ : ℝ) :
    ‖B₂ * (deriv p 0) ^ 2 + (B₃ : ℂ) * (iteratedDeriv 2 p 0 / 2)‖ - ‖(B₁ : ℂ) * deriv p 0‖ ≤
      if |B₃| + B₁ ≤ ‖2 * B₂ + (B₃ : ℂ)‖ then ‖4 * B₂ + 2 * (B₃ : ℂ)‖ - 2 * B₁
      else 2 * |B₃| := by
  obtain ⟨t₁, t₂, ht₁, ht₂, hc1, hc2⟩ := hp.exists_coeff_one_two_repr
  set r : ℝ := ‖t₁‖
  set B₄ : ℝ := ‖4 * B₂ + 2 * (B₃ : ℂ)‖
  have hr0 : 0 ≤ r := norm_nonneg t₁
  have hB₄_eq : B₄ = 2 * ‖2 * B₂ + (B₃ : ℂ)‖ := by
    rw [show B₄ = ‖2 * (2 * B₂ + (B₃ : ℂ))‖ by dsimp [B₄]; ring_nf, norm_mul]; norm_num
  have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith only [hr0, ht₁]
  have hcomb : B₂ * (deriv p 0) ^ 2 + (B₃ : ℂ) * (iteratedDeriv 2 p 0 / 2) =
      (4 * B₂ + 2 * (B₃ : ℂ)) * t₁ ^ 2 + 2 * (B₃ : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * t₂ := by
    rw [hc1, hc2]; ring
  have hquad_le :
      ‖B₂ * (deriv p 0) ^ 2 + (B₃ : ℂ) * (iteratedDeriv 2 p 0 / 2)‖ ≤
        B₄ * r ^ 2 + 2 * |B₃| * (1 - r ^ 2) := by
    rw [hcomb]
    calc ‖(4 * B₂ + 2 * (B₃ : ℂ)) * t₁ ^ 2 + 2 * (B₃ : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * t₂‖
        ≤ ‖(4 * B₂ + 2 * (B₃ : ℂ)) * t₁ ^ 2‖ +
            ‖2 * (B₃ : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * t₂‖ := norm_add_le _ _
      _ = B₄ * r ^ 2 + 2 * |B₃| * (1 - r ^ 2) * ‖t₂‖ := by
          simp only [B₄, r, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg h1r2]; norm_num
      _ ≤ B₄ * r ^ 2 + 2 * |B₃| * (1 - r ^ 2) := by
          have : 0 ≤ 2 * |B₃| * (1 - r ^ 2) := by positivity
          nlinarith only [this, ht₂]
  have hlin_eq : ‖(B₁ : ℂ) * deriv p 0‖ = 2 * B₁ * r := by
    rw [hc1, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB₁]
    norm_num [r]; ring
  have hdiff_le :
      ‖B₂ * (deriv p 0) ^ 2 + (B₃ : ℂ) * (iteratedDeriv 2 p 0 / 2)‖ - ‖(B₁ : ℂ) * deriv p 0‖ ≤
        (B₄ - 2 * |B₃|) * r ^ 2 - 2 * B₁ * r + 2 * |B₃| := by linarith
  split_ifs with h
  · have hge : 2 * |B₃| + 2 * B₁ ≤ B₄ := by linarith
    have hid : B₄ - 2 * B₁ - ((B₄ - 2 * |B₃|) * r ^ 2 - 2 * B₁ * r + 2 * |B₃|) =
        (1 - r) * ((B₄ - 2 * |B₃|) * (1 + r) - 2 * B₁) := by ring
    have := mul_nonneg (show 0 ≤ 1 - r by linarith)
      (show 0 ≤ (B₄ - 2 * |B₃|) * (1 + r) - 2 * B₁ by nlinarith only [hr0, hB₁, hge])
    linarith
  · push Not at h
    have hlt : B₄ < 2 * |B₃| + 2 * B₁ := by linarith
    have hid : 2 * |B₃| - ((B₄ - 2 * |B₃|) * r ^ 2 - 2 * B₁ * r + 2 * |B₃|) =
        r * (2 * B₁ - (B₄ - 2 * |B₃|) * r) := by ring
    have hnonneg : 0 ≤ r * (2 * B₁ - (B₄ - 2 * |B₃|) * r) := by
      apply mul_nonneg hr0
      by_cases hsign : B₄ - 2 * |B₃| ≤ 0
      · nlinarith only [hr0, hB₁, hsign]
      · push Not at hsign; nlinarith only [ht₁, hlt, hsign]
    linarith

/-- **Sharpness of the Sim–Thomas first moduli-difference bound**: for every `0 < B₁`, `B₂ : ℂ`,
and `B₃ : ℝ`, there exists a normalized Carathéodory function `p` attaining equality in
`Complex.IsNormalizedCaratheodory.norm_quad_sub_norm_linear_le`. -/
theorem exists_isNormalizedCaratheodory_norm_quad_sub_norm_linear_eq
    {B₁ : ℝ} (hB₁ : 0 < B₁) (B₂ : ℂ) (B₃ : ℝ) :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      ‖B₂ * (deriv p 0) ^ 2 + (B₃ : ℂ) * (iteratedDeriv 2 p 0 / 2)‖ - ‖(B₁ : ℂ) * deriv p 0‖ =
        if |B₃| + B₁ ≤ ‖2 * B₂ + (B₃ : ℂ)‖ then ‖4 * B₂ + 2 * (B₃ : ℂ)‖ - 2 * B₁
        else 2 * |B₃| := by
  split_ifs with h
  · refine ⟨caratheodoryExtremalOne 1, isNormalizedCaratheodory_caratheodoryExtremalOne_one, ?_⟩
    rw [deriv_caratheodoryExtremalOne_zero, iteratedDeriv_two_caratheodoryExtremalOne_zero_div_two]
    rw [show B₂ * (2 * 1) ^ 2 + (B₃ : ℂ) * (2 * 1 ^ 2) = 4 * B₂ + 2 * (B₃ : ℂ) by ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB₁]
    norm_num; ring
  · refine ⟨caratheodoryExtremalTwo 0 1, isNormalizedCaratheodory_caratheodoryExtremalTwo_zero_one,
      ?_⟩
    rw [deriv_caratheodoryExtremalTwo_zero, iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two]
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), norm_zero, sub_zero, zero_add,
      Complex.ofReal_one, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num; ring

/-- **Sim–Thomas upper bound** for `‖B₁ p'(0)‖ - ‖B₂ p'(0)² + B₃ (p''(0)/2)‖` (Sim–Thomas, 2020,
Lemma 2(ii)): for any normalized Carathéodory function `p`, `0 < B₁`, `B₂ : ℂ`, and `B₃ : ℝ`,
setting `B₄ = ‖4 B₂ + 2 B₃‖`, the difference is sharply bounded in three regimes by
`2 B₁ - B₄`, `2 B₁ √(2 |B₃| / (B₄ + 2 |B₃|))`, and `2 |B₃| + B₁² / (B₄ + 2 |B₃|)`. -/
theorem IsNormalizedCaratheodory.norm_linear_sub_norm_quad_le {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {B₁ : ℝ} (hB₁ : 0 < B₁) (B₂ : ℂ) (B₃ : ℝ) :
    ‖(B₁ : ℂ) * deriv p 0‖ - ‖B₂ * (deriv p 0) ^ 2 + (B₃ : ℂ) * (iteratedDeriv 2 p 0 / 2)‖ ≤
      let B₄ := ‖4 * B₂ + 2 * (B₃ : ℂ)‖
      if B₄ + 2 * |B₃| ≤ B₁ then 2 * B₁ - B₄
      else if B₁ ^ 2 ≤ 2 * |B₃| * (B₄ + 2 * |B₃|) then
        2 * B₁ * Real.sqrt (2 * |B₃| / (B₄ + 2 * |B₃|))
      else 2 * |B₃| + B₁ ^ 2 / (B₄ + 2 * |B₃|) := by
  dsimp only
  obtain ⟨t₁, t₂, ht₁, ht₂, hc1, hc2⟩ := hp.exists_coeff_one_two_repr
  set r : ℝ := ‖t₁‖; set w : ℂ := 4 * B₂ + 2 * (B₃ : ℂ)
  set B₄ : ℝ := ‖w‖; set a : ℝ := 2 * |B₃|; set S : ℝ := B₄ + a
  have hr0 : 0 ≤ r := norm_nonneg t₁
  have ha0 : 0 ≤ a := by positivity
  have hS0 : 0 ≤ S := add_nonneg (norm_nonneg w) ha0
  have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith only [hr0, ht₁]
  have hlin_eq : ‖(B₁ : ℂ) * deriv p 0‖ = 2 * B₁ * r := by
    rw [hc1, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB₁]
    norm_num [r]; ring
  have hcomb : B₂ * (deriv p 0) ^ 2 + (B₃ : ℂ) * (iteratedDeriv 2 p 0 / 2) =
      w * t₁ ^ 2 + 2 * (B₃ : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * t₂ := by rw [hc1, hc2]; dsimp [w]; ring
  have hbound1 :
      ‖(B₁ : ℂ) * deriv p 0‖ - ‖B₂ * (deriv p 0) ^ 2 + (B₃ : ℂ) * (iteratedDeriv 2 p 0 / 2)‖ ≤
        2 * B₁ * r := by
    linarith [norm_nonneg (B₂ * (deriv p 0) ^ 2 + (B₃ : ℂ) * (iteratedDeriv 2 p 0 / 2))]
  have hquad_ge :
      S * r ^ 2 - a ≤ ‖B₂ * (deriv p 0) ^ 2 + (B₃ : ℂ) * (iteratedDeriv 2 p 0 / 2)‖ := by
    rw [hcomb]
    have hrev := norm_sub_norm_le (w * t₁ ^ 2) (-(2 * (B₃ : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * t₂))
    rw [sub_neg_eq_add, norm_neg] at hrev
    have hnorm1 : ‖w * t₁ ^ 2‖ = B₄ * r ^ 2 := by rw [norm_mul, norm_pow]
    have hnorm2 : ‖2 * (B₃ : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * t₂‖ ≤ a * (1 - r ^ 2) := by
      have heq : ‖2 * (B₃ : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * t₂‖ = a * (1 - r ^ 2) * ‖t₂‖ := by
        simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1r2]; norm_num
      rw [heq]; exact mul_le_of_le_one_right (mul_nonneg ha0 h1r2) ht₂
    have hSdef : S * r ^ 2 - a = B₄ * r ^ 2 - a * (1 - r ^ 2) := by dsimp [S]; ring
    linarith
  have hbound2 :
      ‖(B₁ : ℂ) * deriv p 0‖ - ‖B₂ * (deriv p 0) ^ 2 + (B₃ : ℂ) * (iteratedDeriv 2 p 0 / 2)‖ ≤
        2 * B₁ * r - S * r ^ 2 + a := by linarith
  split_ifs with h1 h2
  · have hid : (2 * B₁ - B₄) - (2 * B₁ * r - S * r ^ 2 + a) =
        (1 - r) * (2 * B₁ - S * (1 + r)) := by dsimp [S]; ring
    have := mul_nonneg (show 0 ≤ 1 - r by linarith)
      (show 0 ≤ 2 * B₁ - S * (1 + r) by nlinarith only [ht₁, hS0, h1])
    linarith
  · push Not at h1
    have hS_pos : 0 < S := lt_trans hB₁ h1
    set r₀ : ℝ := Real.sqrt (a / S)
    have hr₀0 : 0 ≤ r₀ := Real.sqrt_nonneg _
    have hSr₀_sq : S * r₀ ^ 2 = a := by
      rw [Real.sq_sqrt (div_nonneg ha0 hS_pos.le)]; exact mul_div_cancel₀ a hS_pos.ne'
    by_cases hrr₀ : r ≤ r₀
    · exact hbound1.trans (by nlinarith only [hB₁, hrr₀])
    · push Not at hrr₀
      have hB₁_le : B₁ ≤ S * r₀ := by
        have hsq : B₁ ^ 2 ≤ (S * r₀) ^ 2 := by
          calc B₁ ^ 2 ≤ a * S := h2
            _ = (S * r₀) ^ 2 := by rw [← hSr₀_sq]; ring
        nlinarith only [hsq, hB₁, mul_nonneg hS_pos.le hr₀0]
      have hid : 2 * B₁ * r₀ - (2 * B₁ * r - S * r ^ 2 + a) =
          (r - r₀) * (S * (r + r₀) - 2 * B₁) := by linear_combination hSr₀_sq
      have := mul_nonneg (show 0 ≤ r - r₀ by linarith)
        (show 0 ≤ S * (r + r₀) - 2 * B₁ by nlinarith only [hrr₀, hS_pos, hB₁_le])
      linarith
  · push Not at h1 h2
    have hS_pos : 0 < S := lt_trans hB₁ h1
    have hid : (a + B₁ ^ 2 / S) - (2 * B₁ * r - S * r ^ 2 + a) = (S * r - B₁) ^ 2 / S := by
      field_simp [hS_pos.ne']; ring
    have : 0 ≤ (S * r - B₁) ^ 2 / S := div_nonneg (sq_nonneg _) hS_pos.le
    linarith

private lemma exists_caratheodoryExtremalTwo_norm_sub_eq
    {B₁ : ℝ} (hB₁ : 0 < B₁) (B₂ : ℂ) (B₃ : ℝ)
    (hB₄ : 0 < ‖4 * B₂ + 2 * (B₃ : ℂ)‖) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      ‖(B₁ : ℂ) * deriv p 0‖ - ‖B₂ * (deriv p 0) ^ 2 + (B₃ : ℂ) * (iteratedDeriv 2 p 0 / 2)‖ =
        2 * B₁ * r - abs ((‖4 * B₂ + 2 * (B₃ : ℂ)‖ + 2 * |B₃|) * r ^ 2 - 2 * |B₃|) := by
  set w : ℂ := 4 * B₂ + 2 * (B₃ : ℂ)
  set B₄ : ℝ := ‖w‖
  set σ : ℝ := if 0 ≤ B₃ then 1 else -1
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hB₃σ : B₃ * σ = |B₃| := by
    dsimp [σ]
    split_ifs with hB₃
    · rw [mul_one, abs_of_nonneg hB₃]
    · push Not at hB₃; rw [mul_neg_one, abs_of_neg hB₃]
  set t₂ : ℂ := -(w / (B₄ : ℂ) * (σ : ℂ))
  have ht₂_norm : ‖t₂‖ = 1 := by
    dsimp [t₂]
    rw [norm_neg, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, hσ_abs, mul_one, abs_of_pos hB₄, show ‖w‖ = B₄ from rfl, div_self hB₄.ne']
  have hnr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  refine ⟨caratheodoryExtremalTwo (r : ℂ) t₂,
    isNormalizedCaratheodory_caratheodoryExtremalTwo (hnr.symm ▸ hr1) ht₂_norm.le, ?_⟩
  rw [deriv_caratheodoryExtremalTwo_zero, iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two,
    hnr]
  have hlin : ‖(B₁ : ℂ) * (2 * (r : ℂ))‖ = 2 * B₁ * r := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hB₁, abs_of_nonneg hr0]
    norm_num; ring
  have hquad_eq :
      B₂ * (2 * (r : ℂ)) ^ 2 + (B₃ : ℂ) * (2 * (r : ℂ) ^ 2 + 2 * ((1 - r ^ 2 : ℝ) : ℂ) * t₂) =
        (w / (B₄ : ℂ)) * (((B₄ + 2 * |B₃|) * r ^ 2 - 2 * |B₃| : ℝ) : ℂ) := by
    have hB₃cast : (B₃ : ℂ) * (σ : ℂ) = ((|B₃| : ℝ) : ℂ) := by exact_mod_cast hB₃σ
    have hB₄c : (B₄ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB₄.ne'
    dsimp [t₂, w]; push_cast; field_simp [hB₄c]
    linear_combination -2 * (1 - (r : ℂ) ^ 2) * (4 * B₂ + 2 * (B₃ : ℂ)) * hB₃cast
  have hquad_norm :
      ‖(w / (B₄ : ℂ)) * (((B₄ + 2 * |B₃|) * r ^ 2 - 2 * |B₃| : ℝ) : ℂ)‖ =
        abs ((B₄ + 2 * |B₃|) * r ^ 2 - 2 * |B₃|) := by
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hB₄, show ‖w‖ = B₄ from rfl, div_self hB₄.ne', one_mul]
  rw [hlin, hquad_eq, hquad_norm]

/-- **Sharpness of the Sim–Thomas second moduli-difference bound**: for every `0 < B₁`, `B₂ : ℂ`,
and `B₃ : ℝ`, there exists a normalized Carathéodory function `p` attaining equality in
`Complex.IsNormalizedCaratheodory.norm_linear_sub_norm_quad_le`. -/
theorem exists_isNormalizedCaratheodory_norm_linear_sub_norm_quad_eq
    {B₁ : ℝ} (hB₁ : 0 < B₁) (B₂ : ℂ) (B₃ : ℝ) :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      ‖(B₁ : ℂ) * deriv p 0‖ - ‖B₂ * (deriv p 0) ^ 2 + (B₃ : ℂ) * (iteratedDeriv 2 p 0 / 2)‖ =
        let B₄ := ‖4 * B₂ + 2 * (B₃ : ℂ)‖
        if B₄ + 2 * |B₃| ≤ B₁ then 2 * B₁ - B₄
        else if B₁ ^ 2 ≤ 2 * |B₃| * (B₄ + 2 * |B₃|) then
          2 * B₁ * Real.sqrt (2 * |B₃| / (B₄ + 2 * |B₃|))
        else 2 * |B₃| + B₁ ^ 2 / (B₄ + 2 * |B₃|) := by
  dsimp only
  set w : ℂ := 4 * B₂ + 2 * (B₃ : ℂ); set B₄ : ℝ := ‖w‖
  set a : ℝ := 2 * |B₃|; set S : ℝ := B₄ + a
  have hB₄0 : 0 ≤ B₄ := norm_nonneg w
  have ha0 : 0 ≤ a := by positivity
  have hExt1 :
      ‖(B₁ : ℂ) * deriv (caratheodoryExtremalOne 1) 0‖ -
        ‖B₂ * (deriv (caratheodoryExtremalOne 1) 0) ^ 2 +
          (B₃ : ℂ) * (iteratedDeriv 2 (caratheodoryExtremalOne 1) 0 / 2)‖ = 2 * B₁ - B₄ := by
    rw [deriv_caratheodoryExtremalOne_zero, iteratedDeriv_two_caratheodoryExtremalOne_zero_div_two,
      show B₂ * (2 * 1) ^ 2 + (B₃ : ℂ) * (2 * 1 ^ 2) = w by dsimp [w]; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB₁]
    norm_num [B₄]; ring
  split_ifs with h1 h2
  · exact ⟨caratheodoryExtremalOne 1, isNormalizedCaratheodory_caratheodoryExtremalOne_one, hExt1⟩
  · push Not at h1
    have hS_pos : 0 < S := lt_trans hB₁ h1
    by_cases hB₄_zero : B₄ = 0
    · refine ⟨caratheodoryExtremalOne 1, isNormalizedCaratheodory_caratheodoryExtremalOne_one, ?_⟩
      have ha_pos : 0 < a := by dsimp [S] at hS_pos; linarith
      rw [hExt1, hB₄_zero, sub_zero, show S = a by dsimp [S]; linarith, div_self ha_pos.ne',
        Real.sqrt_one, mul_one]
    · have hB₄_pos : 0 < B₄ := lt_of_le_of_ne hB₄0 (Ne.symm hB₄_zero)
      set r₀ : ℝ := Real.sqrt (a / S)
      have hr₀0 : 0 ≤ r₀ := Real.sqrt_nonneg _
      have hr₀_sq : r₀ ^ 2 = a / S := Real.sq_sqrt (div_nonneg ha0 hS_pos.le)
      have hr₀_lt : r₀ < 1 := by
        have hlt1 : a / S < 1 := (div_lt_one hS_pos).mpr (by dsimp [S]; linarith)
        nlinarith only [hr₀0, hr₀_sq, hlt1]
      obtain ⟨p, hp, hpeq⟩ :=
        exists_caratheodoryExtremalTwo_norm_sub_eq hB₁ B₂ B₃ hB₄_pos hr₀0 hr₀_lt
      refine ⟨p, hp, ?_⟩
      rw [hpeq, show (‖4 * B₂ + 2 * (B₃ : ℂ)‖ + 2 * |B₃|) * r₀ ^ 2 - 2 * |B₃| = S * r₀ ^ 2 - a
          from rfl,
        show S * r₀ ^ 2 - a = 0 by rw [hr₀_sq, mul_div_cancel₀ a hS_pos.ne', sub_self],
        abs_zero, sub_zero]
  · push Not at h1 h2
    have hS_pos : 0 < S := lt_trans hB₁ h1
    have hB₄_pos : 0 < B₄ := by
      have ha_lt : a < S := by nlinarith only [hB₁, h1, h2, hS_pos]
      dsimp [S] at ha_lt; linarith
    set r₁ : ℝ := B₁ / S
    obtain ⟨p, hp, hpeq⟩ := exists_caratheodoryExtremalTwo_norm_sub_eq hB₁ B₂ B₃ hB₄_pos
      (div_nonneg hB₁.le hS_pos.le) ((div_lt_one hS_pos).mpr h1)
    refine ⟨p, hp, ?_⟩
    have hpos : 0 < S * r₁ ^ 2 - a := by
      rw [show S * r₁ ^ 2 - a = (B₁ ^ 2 - a * S) / S by dsimp [r₁]; field_simp [hS_pos.ne']]
      exact div_pos (by linarith) hS_pos
    rw [hpeq, show (‖4 * B₂ + 2 * (B₃ : ℂ)‖ + 2 * |B₃|) * r₁ ^ 2 - 2 * |B₃| = S * r₁ ^ 2 - a
        from rfl, abs_of_pos hpos]
    dsimp [r₁]; field_simp [hS_pos.ne']; ring

end SimThomas

end Complex
