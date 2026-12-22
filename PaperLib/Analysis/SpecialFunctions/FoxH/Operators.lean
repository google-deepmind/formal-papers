module

public import PaperLib.Analysis.SpecialFunctions.FoxH.Contour
public import PaperLib.Analysis.SpecialFunctions.FoxH.GaussEuler

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Euler Differential Shifts and Riemann--Liouville Fractional Derivatives of $H_{p,q}^{m,0}$

Establishes smoothness on $(0, \infty)$, iterated vertical Mellin--Barnes derivative formulas,
Euler differential operator shift identities, and left-sided Riemann--Liouville fractional
integration and differentiation identities for the Fox $H$-function compositions
$z \mapsto H_{p,q}^{m,0}[c z^{-\alpha_p}]$ ($l = 0$) on the positive half-line:

1. **Smoothness and iterated derivatives on $(0, \infty)$**:
   for $c \in \mathbb{C} \setminus \{0\}$ in the convergence sector
   $|\arg c| < \pi \omega / 2$ ($\omega = \mathrm{foxHOmega}\ m\ 0\ (p+1)\ q\ \alpha\ \beta > 0$),
   uniform $K$-moment integrability along any pole-separating vertical contour justifies repeated
   differentiation under the integral sign on $(0, \infty)$, proving $C^\infty$ regularity
   (`Complex.contDiffOn_foxH_rpow_neg`) and explicit first- and $n$-th-order contour derivative
   formulas (`Complex.hasDerivAt_foxH_rpow_neg`, `Complex.iteratedDeriv_foxH_rpow_neg`).
2. **Euler differential shift identities**:
   applying $\bigl((\beta_{\mathrm{idx}} / \alpha_p) z \frac{\mathrm{d}}{\mathrm{d}z} +
   b_{\mathrm{idx}}\bigr)$ ($\mathrm{idx} < m$) multiplies the Mellin--Barnes kernel by
   $b_{\mathrm{idx}} - \beta_{\mathrm{idx}} s$, shifting $b_{\mathrm{idx}} \mapsto b_{\mathrm{idx}}
   + 1$ (`Complex.eulerShift_foxH_rpow_neg`, `Complex.eulerShift_zero_foxH_rpow_neg`, and the
   $\beta_{\mathrm{idx}} = 1$ `Complex.realEulerDeriv` corollaries
   `Complex.realEulerDeriv_foxH_rpow_neg` and `Complex.realEulerDeriv_sub_foxH_rpow_neg`).
3. **Left-sided Riemann--Liouville fractional integrals and derivatives**:
   when $a_p = 1$ and $c > 0$, choosing an abscissa $\gamma \in \mathcal{I}$ sufficiently negative
   commutes $I_{0^+}^{\beta}$ ($\beta > 0$) with the vertical Mellin--Barnes contour via Fubini's
   theorem and evaluates the inner integral by Euler's scaled complex Beta identity
   (`Complex.riemannLiouvilleIntegrable_foxH_rpow_neg`,
   `Complex.riemannLiouvilleIntegral_foxH_rpow_neg`,
   `Complex.contDiffOn_riemannLiouvilleIntegral_foxH_rpow_neg`). Differentiating $N$ times under
   the contour integral yields the exact Riemann--Liouville fractional derivative of order
   $\alpha_{\mathrm{ord}} > 0$ (`Complex.riemannLiouvilleDerivOrder_foxH_rpow_neg`,
   `Complex.riemannLiouvilleDerivOrder_floor_foxH_rpow_neg`,
   `Complex.riemannLiouvilleDeriv_foxH_rpow_neg`), alongside $1 \le p$ index wrappers and a joint
   non-vacuity benchmark (`Complex.foxH_operators_benchmark`).

## Main declarations

* `Real.foxHStrip_zero_left`
* `Complex.mul_ofReal_rpow_cpow`, `Complex.foxH_rpow_neg_sector`,
  `Complex.contDiffOn_foxH_rpow_neg`, `Complex.differentiableOn_iteratedDeriv_foxH_rpow_neg`,
  `Complex.hasDerivAt_foxH_rpow_neg`, `Complex.iteratedDeriv_foxH_rpow_neg`
* `Complex.eulerShift_foxH_rpow_neg`, `Complex.eulerShift_zero_foxH_rpow_neg`,
  `Complex.realEulerDeriv_foxH_rpow_neg`, `Complex.realEulerDeriv_sub_foxH_rpow_neg`
* `Complex.riemannLiouvilleIntegrable_foxH_rpow_neg`,
  `Complex.riemannLiouvilleIntegral_foxH_rpow_neg`,
  `Complex.contDiffOn_riemannLiouvilleIntegral_foxH_rpow_neg`
* `Complex.riemannLiouvilleDerivOrder_foxH_rpow_neg`,
  `Complex.riemannLiouvilleDerivOrder_floor_foxH_rpow_neg`,
  `Complex.riemannLiouvilleDeriv_foxH_rpow_neg`
* `Complex.contDiffOn_foxH_rpow_neg_of_one_le`, `Complex.eulerShift_foxH_rpow_neg_of_one_le`,
  `Complex.riemannLiouvilleDerivOrder_foxH_rpow_neg_of_one_le`,
  `Complex.foxH_operators_benchmark`

## References

* Ganbileg Bat-Ochir, Khongorzul Dorjgotov, Uuganbayar Zunderiya, *Solutions of time fractional
  anomalous diffusion equations with coefficients depending on both time and space variables*,
  arXiv:2405.07285 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set MeasureTheory
open scoped ContDiff Real Topology

namespace Real

/-- When $l = 0$, the pole-separation strip `Real.foxHStrip` depends only on $(m, q, b, \beta)$ and
imposes no lower-pole constraints on $(a, \alpha)$. -/
theorem foxHStrip_zero_left (m p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) :
    foxHStrip m 0 p q a α b β = {γ : ℝ | ∀ j : Fin q, j.val < m → β j * γ < (b j).re} := by
  ext γ; simp [mem_foxHStrip_iff]

end Real

namespace Complex

/-! ### Private Helpers: Positive-Real Power Factorization and Parametric Vertical Integrals -/

section PrivateEngine

private lemma mul_ofReal_rpow_ne_zero {c : ℂ} (hc0 : c ≠ 0) {z : ℝ} (hz : 0 < z) (r : ℝ) :
    c * ((z ^ r : ℝ) : ℂ) ≠ 0 :=
  mul_ne_zero hc0 (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hz r).ne')

private lemma arg_mul_ofReal_rpow (c : ℂ) {z : ℝ} (hz : 0 < z) (r : ℝ) :
    (c * ((z ^ r : ℝ) : ℂ)).arg = c.arg :=
  arg_mul_ofReal c (Real.rpow_pos_of_pos hz r)

private lemma ofReal_rpow_cpow {z : ℝ} (hz : 0 < z) (r : ℝ) (s : ℂ) :
    ((z ^ r : ℝ) : ℂ) ^ s = (z : ℂ) ^ ((r : ℂ) * s) := by
  have hzr : 0 < z ^ r := Real.rpow_pos_of_pos hz r
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hzr.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hz.ne'),
    ← ofReal_log hzr.le, ← ofReal_log hz.le, Real.log_rpow hz, ofReal_mul]
  congr 1; ring

/-- Complex power factorization along positive real rays: for $c \in \mathbb{C}$, $z > 0$,
$r \in \mathbb{R}$, and $s \in \mathbb{C}$,
$(c z^r)^s = c^s z^{r s}$ without branch-cut ambiguity. -/
theorem mul_ofReal_rpow_cpow (c : ℂ) {z : ℝ} (hz : 0 < z) (r : ℝ) (s : ℂ) :
    (c * ((z ^ r : ℝ) : ℂ)) ^ s = c ^ s * (z : ℂ) ^ ((r : ℂ) * s) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · rcases eq_or_ne s 0 with rfl | hs0 <;> simp [zero_cpow, *]
  · have hu : 0 < z ^ r := Real.rpow_pos_of_pos hz r
    have hu0 : ((z ^ r : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
    have hlog : Complex.log (c * ((z ^ r : ℝ) : ℂ)) =
        Complex.log c + Complex.log ((z ^ r : ℝ) : ℂ) := by
      rw [Complex.log, Complex.log, ← ofReal_log hu.le, norm_mul, norm_real,
        Real.norm_of_nonneg hu.le, Real.log_mul (norm_ne_zero_iff.mpr hc0) hu.ne', ofReal_add,
        arg_mul_ofReal c hu]
      ring
    rw [cpow_def_of_ne_zero (mul_ne_zero hc0 hu0), hlog, add_mul, Complex.exp_add,
      ← cpow_def_of_ne_zero hc0, ← cpow_def_of_ne_zero hu0, ofReal_rpow_cpow hz r s]

private lemma rpow_le_max_of_Icc {z a b : ℝ} (ha : 0 < a) (hz : z ∈ Icc a b) (ρ : ℝ) :
    z ^ ρ ≤ max (a ^ ρ) (b ^ ρ) := by
  rcases le_total 0 ρ with hρ | hρ
  · exact (Real.rpow_le_rpow (ha.le.trans hz.1) hz.2 hρ).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha hz.1 hρ).trans (le_max_left _ _)

private lemma hasDerivAt_ofReal_cpow_const {z : ℝ} (hz : 0 < z) (w : ℂ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ w) (w * (z : ℂ) ^ (w - 1)) z := by
  have hd : HasDerivAt (fun y : ℂ ↦ y ^ w) (w * (z : ℂ) ^ (w - 1)) (z : ℂ) := by
    simpa only [id_eq, mul_one] using
      (hasDerivAt_id (z : ℂ)).cpow_const (ofReal_mem_slitPlane.mpr hz)
  exact hd.comp_ofReal

private noncomputable def fallingFactor (n : ℕ) (w : ℂ) : ℂ :=
  ∏ r ∈ Finset.range n, (w - (r : ℂ))

private lemma fallingFactor_zero (w : ℂ) : fallingFactor 0 w = 1 := by
  simp [fallingFactor]

private lemma fallingFactor_succ (n : ℕ) (w : ℂ) :
    fallingFactor (n + 1) w = fallingFactor n w * (w - (n : ℂ)) := by
  simp [fallingFactor, Finset.prod_range_succ]

private lemma integrable_mul_eval_vertical {M : ℝ → ℂ} {γ : ℝ}
    (hM : ∀ K : ℕ, Integrable (fun τ : ℝ ↦ M τ * ((γ : ℂ) + (τ : ℂ) * Complex.I) ^ K) volume)
    (Q : Polynomial ℂ) :
    Integrable (fun τ : ℝ ↦ M τ * Q.eval ((γ : ℂ) + (τ : ℂ) * Complex.I)) volume := by
  induction Q using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    exact (ih₁.add ih₂).congr (.of_forall fun τ ↦ by simp [Polynomial.eval_add, mul_add])
  | monomial K c =>
    have heq : (fun τ : ℝ ↦
          M τ * (Polynomial.monomial K c).eval ((γ : ℂ) + (τ : ℂ) * Complex.I)) =
        fun τ : ℝ ↦ c * (M τ * ((γ : ℂ) + (τ : ℂ) * Complex.I) ^ K) := by
      ext τ; rw [Polynomial.eval_monomial]; ring
    rw [heq]
    exact (hM K).const_mul c

private lemma integrable_mul_fallingFactor_vertical {M : ℝ → ℂ} {γ : ℝ} (u v : ℝ)
    (hM : ∀ K : ℕ, Integrable (fun τ : ℝ ↦ M τ * ((γ : ℂ) + (τ : ℂ) * Complex.I) ^ K) volume)
    (m : ℕ) :
    Integrable (fun τ : ℝ ↦
      M τ * fallingFactor m ((u : ℂ) + (v : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I))) volume := by
  let Q : Polynomial ℂ := ∏ r ∈ Finset.range m,
    (Polynomial.C (u : ℂ) + Polynomial.C (v : ℂ) * Polynomial.X - Polynomial.C (r : ℂ))
  refine (integrable_mul_eval_vertical hM Q).congr (.of_forall fun τ ↦ ?_)
  dsimp only [Q, fallingFactor]
  rw [Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp

private noncomputable def vertParamIntegral (M : ℝ → ℂ) (γ u v : ℝ) (m : ℕ) (z : ℝ) : ℂ :=
  ∫ τ : ℝ, M τ * fallingFactor m ((u : ℂ) + (v : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I)) *
    (z : ℂ) ^ ((u : ℂ) + (v : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I) - (m : ℂ))

private lemma norm_ofReal_cpow_affine_vertical {z : ℝ} (hz : 0 < z) (γ u v : ℝ) (m : ℕ) (τ : ℝ) :
    ‖(z : ℂ) ^ ((u : ℂ) + (v : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I) - (m : ℂ))‖ =
      z ^ (u + v * γ - (m : ℝ)) := by
  rw [norm_cpow_eq_rpow_re_of_pos hz]
  congr 1
  simp

private lemma integrable_vertParamIntegrand {M : ℝ → ℂ} {γ : ℝ} (u v : ℝ)
    (hM : ∀ K : ℕ, Integrable (fun τ : ℝ ↦ M τ * ((γ : ℂ) + (τ : ℂ) * Complex.I) ^ K) volume)
    (m : ℕ) {z : ℝ} (hz : 0 < z) :
    Integrable (fun τ : ℝ ↦
      M τ * fallingFactor m ((u : ℂ) + (v : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I)) *
        (z : ℂ) ^ ((u : ℂ) + (v : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I) - (m : ℂ))) volume := by
  have hg := integrable_mul_fallingFactor_vertical u v hM m
  have hcpow_cont : Continuous (fun τ : ℝ ↦
      (z : ℂ) ^ ((u : ℂ) + (v : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I) - (m : ℂ))) := by
    have haff : Continuous (fun τ : ℝ ↦
        (u : ℂ) + (v : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I) - (m : ℂ)) := by fun_prop
    exact (differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hz.ne'))).continuous.comp haff
  refine (hg.norm.mul_const (z ^ (u + v * γ - (m : ℝ)))).mono'
    (hg.aestronglyMeasurable.mul hcpow_cont.aestronglyMeasurable) (.of_forall fun τ ↦ ?_)
  rw [norm_mul, norm_ofReal_cpow_affine_vertical hz]

private lemma hasDerivAt_vertParamIntegral {M : ℝ → ℂ} {γ : ℝ} (u v : ℝ)
    (hM : ∀ K : ℕ, Integrable (fun τ : ℝ ↦ M τ * ((γ : ℂ) + (τ : ℂ) * Complex.I) ^ K) volume)
    (m : ℕ) {z₀ : ℝ} (hz₀ : 0 < z₀) :
    HasDerivAt (vertParamIntegral M γ u v m) (vertParamIntegral M γ u v (m + 1) z₀) z₀ := by
  let s_nhd : Set ℝ := Ioo (z₀ / 2) (2 * z₀)
  have hs_nhd : s_nhd ∈ 𝓝 z₀ := Ioo_mem_nhds (by linarith) (by linarith)
  let F : ℝ → ℝ → ℂ := fun z τ ↦
    M τ * fallingFactor m ((u : ℂ) + (v : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I)) *
      (z : ℂ) ^ ((u : ℂ) + (v : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I) - (m : ℂ))
  let F' : ℝ → ℝ → ℂ := fun z τ ↦
    M τ * fallingFactor (m + 1) ((u : ℂ) + (v : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I)) *
      (z : ℂ) ^ ((u : ℂ) + (v : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I) - ((m + 1 : ℕ) : ℂ))
  let ρ : ℝ := u + v * γ - ((m + 1 : ℕ) : ℝ)
  let C_z : ℝ := max ((z₀ / 2) ^ ρ) ((2 * z₀) ^ ρ)
  have hg_succ := integrable_mul_fallingFactor_vertical u v hM (m + 1)
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) volume := by
    filter_upwards [hs_nhd] with z hz
    exact (integrable_vertParamIntegrand u v hM m
      (lt_trans (half_pos hz₀) hz.1)).aestronglyMeasurable
  have hF0_int : Integrable (F z₀) volume := integrable_vertParamIntegrand u v hM m hz₀
  have hF'0_meas : AEStronglyMeasurable (F' z₀) volume :=
    (integrable_vertParamIntegrand u v hM (m + 1) hz₀).aestronglyMeasurable
  have h_bound : ∀ᵐ τ ∂volume, ∀ z ∈ s_nhd, ‖F' z τ‖ ≤
      C_z * ‖M τ * fallingFactor (m + 1)
        ((u : ℂ) + (v : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I))‖ := by
    refine .of_forall fun τ z hz ↦ ?_
    have hz_pos : 0 < z := lt_trans (half_pos hz₀) hz.1
    rw [norm_mul, norm_ofReal_cpow_affine_vertical hz_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_max_of_Icc (half_pos hz₀) ⟨hz.1.le, hz.2.le⟩ ρ) (norm_nonneg _)
  have h_diff : ∀ᵐ τ ∂volume, ∀ z ∈ s_nhd, HasDerivAt (F · τ) (F' z τ) z := by
    refine .of_forall fun τ z hz ↦ ?_
    have hz_pos : 0 < z := lt_trans (half_pos hz₀) hz.1
    let w : ℂ := (u : ℂ) + (v : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I)
    have hd := (hasDerivAt_ofReal_cpow_const hz_pos (w - (m : ℂ))).const_mul
      (M τ * fallingFactor m w)
    refine hd.congr_deriv ?_
    dsimp only [F', w]
    rw [fallingFactor_succ, Nat.cast_add, Nat.cast_one,
      show w - ((m : ℂ) + 1) = w - (m : ℂ) - 1 by ring]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhd hF_meas hF0_int hF'0_meas
    h_bound (hg_succ.norm.const_mul C_z) h_diff).2

private lemma iteratedDeriv_vertParamIntegral_zero {M : ℝ → ℂ} {γ : ℝ} (u v : ℝ)
    (hM : ∀ K : ℕ, Integrable (fun τ : ℝ ↦ M τ * ((γ : ℂ) + (τ : ℂ) * Complex.I) ^ K) volume)
    (n : ℕ) {z : ℝ} (hz : 0 < z) :
    iteratedDeriv n (vertParamIntegral M γ u v 0) z = vertParamIntegral M γ u v n z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (vertParamIntegral M γ u v 0) =ᶠ[𝓝 z]
        vertParamIntegral M γ u v n := by
      filter_upwards [Ioi_mem_nhds hz] with y hy using ih (mem_Ioi.mp hy)
    rw [hev.deriv_eq, (hasDerivAt_vertParamIntegral u v hM n hz).deriv]

private lemma contDiffOn_vertParamIntegral {M : ℝ → ℂ} {γ : ℝ} (u v : ℝ)
    (hM : ∀ K : ℕ, Integrable (fun τ : ℝ ↦ M τ * ((γ : ℂ) + (τ : ℂ) * Complex.I) ^ K) volume) :
    ContDiffOn ℝ ∞ (vertParamIntegral M γ u v 0) (Ioi 0) := by
  suffices h : ∀ (n m : ℕ), ContDiffOn ℝ n (vertParamIntegral M γ u v m) (Ioi 0) from
    contDiffOn_infty.mpr fun n ↦ h n 0
  intro n
  induction n with
  | zero =>
    intro m
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun z hz ↦ (hasDerivAt_vertParamIntegral u v hM m hz).continuousAt.continuousWithinAt
  | succ n ih =>
    intro m
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun z hz ↦
        (hasDerivAt_vertParamIntegral u v hM m hz).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h,
      (ih (m + 1)).congr fun z hz ↦ (hasDerivAt_vertParamIntegral u v hM m hz).deriv⟩

end PrivateEngine

/-! ### Part 1: Smoothness and Iterated Derivatives on $(0, \infty)$ -/

section Smoothness

/-- Sectorial preservation and power factorization for $c z^{-\alpha_p}$ ($z > 0$):
when $c \ne 0$ satisfies $|\arg c| < \pi \omega / 2$, the scaled argument $c z^{-\alpha_p}$ is
nonzero with argument equal to $\arg c$ inside the Fox $H$ convergence sector, and
$(c z^{-\alpha_p})^s = c^s z^{-\alpha_p s}$ for every $s \in \mathbb{C}$. -/
theorem foxH_rpow_neg_sector {m p q : ℕ} {α : Fin (p + 1) → ℝ} {β : Fin q → ℝ}
    {c : ℂ} (hc0 : c ≠ 0)
    (hc_arg : |c.arg| < Real.pi * Real.foxHOmega m 0 (p + 1) q α β / 2)
    {z : ℝ} (hz : 0 < z) :
    c * ((z ^ (-α (Fin.last p)) : ℝ) : ℂ) ≠ 0 ∧
      |(c * ((z ^ (-α (Fin.last p)) : ℝ) : ℂ)).arg| = |c.arg| ∧
      |(c * ((z ^ (-α (Fin.last p)) : ℝ) : ℂ)).arg| <
        Real.pi * Real.foxHOmega m 0 (p + 1) q α β / 2 ∧
      ∀ s : ℂ, (c * ((z ^ (-α (Fin.last p)) : ℝ) : ℂ)) ^ s =
        c ^ s * (z : ℂ) ^ (-(α (Fin.last p) : ℂ) * s) :=
  ⟨mul_ofReal_rpow_ne_zero hc0 hz _,
    by rw [arg_mul_ofReal_rpow c hz],
    by rwa [arg_mul_ofReal_rpow c hz],
    fun s ↦ by rw [mul_ofReal_rpow_cpow c hz (-α (Fin.last p)) s, ofReal_neg]⟩

private lemma foxH_rpow_neg_eq_vertParamIntegral {m p q : ℕ} (a : Fin (p + 1) → ℂ)
    {α : Fin (p + 1) → ℝ} (b : Fin q → ℂ) {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) {c : ℂ} (hc0 : c ≠ 0)
    (hc_arg : |c.arg| < Real.pi * Real.foxHOmega m 0 (p + 1) q α β / 2)
    {γ : ℝ} (hγ : γ ∈ Real.foxHStrip m 0 (p + 1) q a α b β) {z : ℝ} (hz : 0 < z) :
    foxHAuto m 0 (p + 1) q a α b β (c * ((z ^ (-α (Fin.last p)) : ℝ) : ℂ)) =
      (2 * Real.pi : ℂ)⁻¹ * vertParamIntegral
        (fun τ : ℝ ↦ foxHTheta m 0 (p + 1) q a α b β ((γ : ℂ) + (τ : ℂ) * Complex.I) *
          c ^ ((γ : ℂ) + (τ : ℂ) * Complex.I))
        γ 0 (-α (Fin.last p)) 0 z := by
  have harg_z : |(c * ((z ^ (-α (Fin.last p)) : ℝ) : ℂ)).arg| <
      Real.pi * Real.foxHOmega m 0 (p + 1) q α β / 2 := by
    rwa [arg_mul_ofReal_rpow c hz]
  rw [foxH_eq_foxHContour hα hβ (mul_ofReal_rpow_ne_zero hc0 hz _) harg_z hγ, foxHContour_def]
  congr 1
  dsimp only [vertParamIntegral]
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  dsimp only
  rw [fallingFactor_zero, mul_one, ofReal_zero, zero_add, Nat.cast_zero, sub_zero,
    mul_ofReal_rpow_cpow c hz (-α (Fin.last p)), ofReal_neg, mul_assoc]

/-- **Smoothness of $z \mapsto H_{p+1, q}^{m, 0}[c z^{-\alpha_p}]$ on $(0, \infty)$**:
whenever $\alpha_i > 0$, $\beta_j > 0$, $c \ne 0$, and $|\arg c| < \pi \omega / 2$, the composed
Fox $H$-function is $C^\infty$ on $(0, \infty)$. -/
theorem contDiffOn_foxH_rpow_neg {m p q : ℕ} (a : Fin (p + 1) → ℂ) {α : Fin (p + 1) → ℝ}
    (b : Fin q → ℂ) {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    {c : ℂ} (hc0 : c ≠ 0)
    (hc_arg : |c.arg| < Real.pi * Real.foxHOmega m 0 (p + 1) q α β / 2) :
    ContDiffOn ℝ ∞
      (fun z : ℝ ↦ foxHAuto m 0 (p + 1) q a α b β (c * ((z ^ (-α (Fin.last p)) : ℝ) : ℂ)))
      (Ioi 0) := by
  obtain ⟨γ, hγ⟩ := Real.foxHStrip_nonempty_of_zero_left a α b hβ
  have hM : ∀ K : ℕ, Integrable (fun τ : ℝ ↦
      (foxHTheta m 0 (p + 1) q a α b β ((γ : ℂ) + (τ : ℂ) * Complex.I) *
        c ^ ((γ : ℂ) + (τ : ℂ) * Complex.I)) *
      ((γ : ℂ) + (τ : ℂ) * Complex.I) ^ K) volume :=
    integrable_foxHTheta_mul_cpow_mul_pow hα hβ hc0 hc_arg hγ
  exact (contDiffOn_const.mul (contDiffOn_vertParamIntegral 0 (-α (Fin.last p)) hM)).congr
    fun z hz ↦ foxH_rpow_neg_eq_vertParamIntegral a b hα hβ hc0 hc_arg hγ hz

/-- Every iterated real derivative of $z \mapsto H_{p+1, q}^{m, 0}[c z^{-\alpha_p}]$ is
differentiable on $(0, \infty)$. -/
theorem differentiableOn_iteratedDeriv_foxH_rpow_neg {m p q : ℕ} (a : Fin (p + 1) → ℂ)
    {α : Fin (p + 1) → ℝ} (b : Fin q → ℂ) {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) {c : ℂ} (hc0 : c ≠ 0)
    (hc_arg : |c.arg| < Real.pi * Real.foxHOmega m 0 (p + 1) q α β / 2) (k : ℕ) :
    DifferentiableOn ℝ
      (iteratedDeriv k
        (fun z : ℝ ↦ foxHAuto m 0 (p + 1) q a α b β (c * ((z ^ (-α (Fin.last p)) : ℝ) : ℂ))))
      (Ioi 0) := by
  have hcd := (contDiffOn_foxH_rpow_neg a b hα hβ hc0 hc_arg).of_le
    (by norm_cast; exact le_top : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ∞)
  exact (hcd.differentiableOn_iteratedDerivWithin (by norm_cast; exact Nat.lt_succ_self k)
    isOpen_Ioi.uniqueDiffOn).congr (iteratedDerivWithin_of_isOpen isOpen_Ioi).symm

/-- **Iterated derivative of $z \mapsto H_{p+1, q}^{m, 0}[c z^{-\alpha_p}]$ along a vertical
Mellin--Barnes contour**: for every $\gamma \in \mathcal{I}$, $n \in \mathbb{N}$, and $z > 0$,
the $n$-th derivative equals $(2\pi)^{-1} \int_{-\infty}^{\infty} \Theta(s) c^s
\bigl(\prod_{r=0}^{n-1} (-\alpha_p s - r)\bigr) z^{-\alpha_p s - n}\,\mathrm{d}\tau$. -/
theorem iteratedDeriv_foxH_rpow_neg {m p q : ℕ} (a : Fin (p + 1) → ℂ) {α : Fin (p + 1) → ℝ}
    (b : Fin q → ℂ) {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    {c : ℂ} (hc0 : c ≠ 0)
    (hc_arg : |c.arg| < Real.pi * Real.foxHOmega m 0 (p + 1) q α β / 2)
    {γ : ℝ} (hγ : γ ∈ Real.foxHStrip m 0 (p + 1) q a α b β) (n : ℕ) {z : ℝ} (hz : 0 < z) :
    iteratedDeriv n
        (fun t : ℝ ↦ foxHAuto m 0 (p + 1) q a α b β (c * ((t ^ (-α (Fin.last p)) : ℝ) : ℂ))) z =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ τ : ℝ, foxHTheta m 0 (p + 1) q a α b β ((γ : ℂ) + (τ : ℂ) * Complex.I) *
          c ^ ((γ : ℂ) + (τ : ℂ) * Complex.I) *
          (∏ r ∈ Finset.range n, (-(α (Fin.last p) : ℂ) *
            ((γ : ℂ) + (τ : ℂ) * Complex.I) - (r : ℂ))) *
          (z : ℂ) ^ (-(α (Fin.last p) : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I) - (n : ℂ)) := by
  have hM : ∀ K : ℕ, Integrable (fun τ : ℝ ↦
      (foxHTheta m 0 (p + 1) q a α b β ((γ : ℂ) + (τ : ℂ) * Complex.I) *
        c ^ ((γ : ℂ) + (τ : ℂ) * Complex.I)) *
      ((γ : ℂ) + (τ : ℂ) * Complex.I) ^ K) volume :=
    integrable_foxHTheta_mul_cpow_mul_pow hα hβ hc0 hc_arg hγ
  have hev : (fun t : ℝ ↦ foxHAuto m 0 (p + 1) q a α b β (c * ((t ^ (-α (Fin.last p)) : ℝ) : ℂ)))
      =ᶠ[𝓝 z] fun t : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * vertParamIntegral
        (fun τ : ℝ ↦ foxHTheta m 0 (p + 1) q a α b β ((γ : ℂ) + (τ : ℂ) * Complex.I) *
          c ^ ((γ : ℂ) + (τ : ℂ) * Complex.I))
        γ 0 (-α (Fin.last p)) 0 t := by
    filter_upwards [Ioi_mem_nhds hz] with t ht
    exact foxH_rpow_neg_eq_vertParamIntegral a b hα hβ hc0 hc_arg hγ (mem_Ioi.mp ht)
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_const_mul_field,
    iteratedDeriv_vertParamIntegral_zero 0 (-α (Fin.last p)) hM n hz]
  congr 1
  dsimp only [vertParamIntegral, fallingFactor]
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  simp only [ofReal_zero, zero_add, ofReal_neg]

/-- **First derivative (`HasDerivAt`) of $z \mapsto H_{p+1, q}^{m, 0}[c z^{-\alpha_p}]$ on
$(0, \infty)$** differentiated under the vertical Mellin--Barnes integral along
$\gamma \in \mathcal{I}$. -/
theorem hasDerivAt_foxH_rpow_neg {m p q : ℕ} (a : Fin (p + 1) → ℂ) {α : Fin (p + 1) → ℝ}
    (b : Fin q → ℂ) {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    {c : ℂ} (hc0 : c ≠ 0)
    (hc_arg : |c.arg| < Real.pi * Real.foxHOmega m 0 (p + 1) q α β / 2)
    {γ : ℝ} (hγ : γ ∈ Real.foxHStrip m 0 (p + 1) q a α b β) {z : ℝ} (hz : 0 < z) :
    HasDerivAt
      (fun t : ℝ ↦ foxHAuto m 0 (p + 1) q a α b β (c * ((t ^ (-α (Fin.last p)) : ℝ) : ℂ)))
      ((2 * Real.pi : ℂ)⁻¹ *
        ∫ τ : ℝ, foxHTheta m 0 (p + 1) q a α b β ((γ : ℂ) + (τ : ℂ) * Complex.I) *
          c ^ ((γ : ℂ) + (τ : ℂ) * Complex.I) *
          (-(α (Fin.last p) : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I)) *
          (z : ℂ) ^ (-(α (Fin.last p) : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I) - 1)) z := by
  have hdiff := (differentiableOn_iteratedDeriv_foxH_rpow_neg a b hα hβ hc0 hc_arg 0)
    z hz |>.differentiableAt (Ioi_mem_nhds hz)
  rw [iteratedDeriv_zero] at hdiff
  have hd1 := iteratedDeriv_foxH_rpow_neg a b hα hβ hc0 hc_arg hγ 1 hz
  rw [iteratedDeriv_one] at hd1
  refine hdiff.hasDerivAt.congr_deriv ?_
  rw [hd1]
  congr 2
  ext τ
  simp

end Smoothness

/-! ### Part 2: Euler Differential Shift Identities -/

section EulerShift

private lemma foxHTheta_update_b_eq_mul {m p q : ℕ} (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) {idx : Fin q} (hidx : idx.val < m) {s : ℂ}
    (hs : b idx - (β idx : ℂ) * s ≠ 0) :
    foxHTheta m 0 p q a α (Function.update b idx (b idx + 1)) β s =
      (b idx - (β idx : ℂ) * s) * foxHTheta m 0 p q a α b β s := by
  let S : Finset (Fin q) := Finset.univ.filter (fun j : Fin q ↦ j.val < m)
  let T : Finset (Fin q) := Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val)
  have hmem : idx ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx⟩
  have hS : (∏ j ∈ S, Complex.Gamma (Function.update b idx (b idx + 1) j - (β j : ℂ) * s)) =
      (b idx - (β idx : ℂ) * s) * ∏ j ∈ S, Complex.Gamma (b j - (β j : ℂ) * s) := by
    rw [← Finset.mul_prod_erase S _ hmem,
      ← Finset.mul_prod_erase S (fun j ↦ Complex.Gamma (b j - (β j : ℂ) * s)) hmem,
      Function.update_self,
      show b idx + 1 - (β idx : ℂ) * s = (b idx - (β idx : ℂ) * s) + 1 by ring,
      Complex.Gamma_add_one _ hs, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hT : (∏ j ∈ T, Complex.Gamma (1 - Function.update b idx (b idx + 1) j + (β j : ℂ) * s)) =
      ∏ j ∈ T, Complex.Gamma (1 - b j + (β j : ℂ) * s) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_ge : m ≤ j.val := (Finset.mem_filter.mp hj).2
    have hne : j ≠ idx := fun h ↦ by subst h; omega
    rw [Function.update_of_ne hne]
  rw [foxHTheta_def, foxHTheta_def]
  dsimp only [S, T] at hS hT
  rw [hS, hT]; ring

/-- **Euler differential operator shift for $H_{p+1, q}^{m, 0}[c z^{-\alpha_p}]$**:
for any numerator index $\mathrm{idx} < m$, $c \ne 0$ with $|\arg c| < \pi \omega / 2$, and
$z > 0$, applying $\bigl((\beta_{\mathrm{idx}} / \alpha_p) z \frac{\mathrm{d}}{\mathrm{d}z} +
b_{\mathrm{idx}}\bigr)$ increments $b_{\mathrm{idx}}$ to $b_{\mathrm{idx}} + 1$. -/
theorem eulerShift_foxH_rpow_neg {m p q : ℕ} (a : Fin (p + 1) → ℂ) {α : Fin (p + 1) → ℝ}
    (b : Fin q → ℂ) {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    {idx : Fin q} (hidx : idx.val < m) {c : ℂ} (hc0 : c ≠ 0)
    (hc_arg : |c.arg| < Real.pi * Real.foxHOmega m 0 (p + 1) q α β / 2)
    {z : ℝ} (hz : 0 < z) :
    ((β idx / α (Fin.last p) : ℝ) : ℂ) * (z : ℂ) *
        deriv (fun t : ℝ ↦ foxHAuto m 0 (p + 1) q a α b β
          (c * ((t ^ (-α (Fin.last p)) : ℝ) : ℂ))) z +
      b idx * foxHAuto m 0 (p + 1) q a α b β (c * ((z ^ (-α (Fin.last p)) : ℝ) : ℂ)) =
    foxHAuto m 0 (p + 1) q a α (Function.update b idx (b idx + 1)) β
      (c * ((z ^ (-α (Fin.last p)) : ℝ) : ℂ)) := by
  obtain ⟨γ, hγ⟩ := Real.foxHStrip_nonempty_of_zero_left a α b hβ
  have hγ_upd : γ ∈ Real.foxHStrip m 0 (p + 1) q a α (Function.update b idx (b idx + 1)) β := by
    rw [Real.foxHStrip_zero_left] at hγ ⊢
    intro j hj
    by_cases hjeq : j = idx
    · subst hjeq
      rw [Function.update_self, add_re, one_re]
      linarith [hγ j hj]
    · rw [Function.update_of_ne hjeq]
      exact hγ j hj
  let w_z : ℂ := c * ((z ^ (-α (Fin.last p)) : ℝ) : ℂ)
  have hw0 : w_z ≠ 0 := mul_ofReal_rpow_ne_zero hc0 hz _
  have hw_arg : |w_z.arg| < Real.pi * Real.foxHOmega m 0 (p + 1) q α β / 2 := by
    dsimp only [w_z]; rwa [arg_mul_ofReal_rpow c hz]
  have hd := (hasDerivAt_foxH_rpow_neg a b hα hβ hc0 hc_arg hγ hz).deriv
  have hα_ne : (α (Fin.last p) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hα (Fin.last p)).ne'
  have hz_ne : (z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz.ne'
  have hint_f := integrable_foxHTheta_mul_cpow hα hβ hw0 hw_arg hγ
  have hint_d : Integrable (fun τ : ℝ ↦
      foxHTheta m 0 (p + 1) q a α b β ((γ : ℂ) + (τ : ℂ) * Complex.I) *
        c ^ ((γ : ℂ) + (τ : ℂ) * Complex.I) *
        (-(α (Fin.last p) : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I)) *
        (z : ℂ) ^ (-(α (Fin.last p) : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I) - 1)) volume := by
    have hM := integrable_foxHTheta_mul_cpow_mul_pow hα hβ hc0 hc_arg hγ
    exact (integrable_vertParamIntegrand 0 (-α (Fin.last p)) hM 1 hz).congr (.of_forall fun τ ↦ by
      simp [fallingFactor])
  rw [hd, foxH_eq_foxHContour hα hβ hw0 hw_arg hγ, foxH_eq_foxHContour hα hβ hw0 hw_arg hγ_upd,
    foxHContour_def, foxHContour_def,
    ← mul_left_comm ((2 * Real.pi : ℂ)⁻¹), ← mul_left_comm ((2 * Real.pi : ℂ)⁻¹) (b idx),
    ← mul_add]
  congr 1
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint_d.const_mul _) (hint_f.const_mul _)]
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  dsimp only
  set s : ℂ := (γ : ℂ) + (τ : ℂ) * Complex.I
  have hs_ne : b idx - (β idx : ℂ) * s ≠ 0 := fun h0 ↦ by
    have hre : (b idx - (β idx : ℂ) * s).re = 0 := by rw [h0, zero_re]
    simp only [s, sub_re, mul_re, ofReal_re, ofReal_im, add_re, add_im, I_re, I_im, mul_zero,
      sub_zero, zero_mul, add_zero] at hre
    linarith [(Real.mem_foxHStrip_iff.mp hγ).2 idx hidx]
  have hpow_z : (z : ℂ) * (z : ℂ) ^ (-(α (Fin.last p) : ℂ) * s - 1) =
      (z : ℂ) ^ (-(α (Fin.last p) : ℂ) * s) := by
    calc (z : ℂ) * (z : ℂ) ^ (-(α (Fin.last p) : ℂ) * s - 1)
        = (z : ℂ) ^ (1 : ℂ) * (z : ℂ) ^ (-(α (Fin.last p) : ℂ) * s - 1) := by rw [cpow_one]
      _ = (z : ℂ) ^ ((1 : ℂ) + (-(α (Fin.last p) : ℂ) * s - 1)) := (cpow_add _ _ hz_ne).symm
      _ = (z : ℂ) ^ (-(α (Fin.last p) : ℂ) * s) := by congr 1; ring
  have hw_pow : w_z ^ s = c ^ s * (z : ℂ) ^ (-(α (Fin.last p) : ℂ) * s) := by
    dsimp only [w_z]; rw [mul_ofReal_rpow_cpow c hz (-α (Fin.last p)) s, ofReal_neg]
  rw [foxHTheta_update_b_eq_mul a α b β hidx hs_ne, hw_pow, ofReal_div]
  calc ((β idx : ℂ) / (α (Fin.last p) : ℂ)) * (z : ℂ) *
        (foxHTheta m 0 (p + 1) q a α b β s * c ^ s *
          (-(α (Fin.last p) : ℂ) * s) * (z : ℂ) ^ (-(α (Fin.last p) : ℂ) * s - 1)) +
        b idx * (foxHTheta m 0 (p + 1) q a α b β s *
          (c ^ s * (z : ℂ) ^ (-(α (Fin.last p) : ℂ) * s)))
      = (-((β idx : ℂ) / (α (Fin.last p) : ℂ) * (α (Fin.last p) : ℂ)) * s) *
          foxHTheta m 0 (p + 1) q a α b β s * c ^ s *
          ((z : ℂ) * (z : ℂ) ^ (-(α (Fin.last p) : ℂ) * s - 1)) +
          b idx * foxHTheta m 0 (p + 1) q a α b β s * c ^ s *
            (z : ℂ) ^ (-(α (Fin.last p) : ℂ) * s) := by ring
    _ = ((b idx - (β idx : ℂ) * s) * foxHTheta m 0 (p + 1) q a α b β s) *
          (c ^ s * (z : ℂ) ^ (-(α (Fin.last p) : ℂ) * s)) := by
        rw [div_mul_cancel₀ _ hα_ne, hpow_z]; ring

/-- Specialization of `Complex.eulerShift_foxH_rpow_neg` to the first parameter index `0` for
$m + 1$ and $q + 1$:
$\bigl((\beta_0 / \alpha_p) z \frac{\mathrm{d}}{\mathrm{d}z} + b_0\bigr)
H_{p+1, q+1}^{m+1, 0}[c z^{-\alpha_p}] =
H_{p+1, q+1}^{m+1, 0}[c z^{-\alpha_p} \mid (b_0 + 1, \beta_0), \dots]$. -/
theorem eulerShift_zero_foxH_rpow_neg {m p q : ℕ} (a : Fin (p + 1) → ℂ) {α : Fin (p + 1) → ℝ}
    (b : Fin (q + 1) → ℂ) {β : Fin (q + 1) → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    {c : ℂ} (hc0 : c ≠ 0)
    (hc_arg : |c.arg| < Real.pi * Real.foxHOmega (m + 1) 0 (p + 1) (q + 1) α β / 2)
    {z : ℝ} (hz : 0 < z) :
    ((β 0 / α (Fin.last p) : ℝ) : ℂ) * (z : ℂ) *
        deriv (fun t : ℝ ↦ foxHAuto (m + 1) 0 (p + 1) (q + 1) a α b β
          (c * ((t ^ (-α (Fin.last p)) : ℝ) : ℂ))) z +
      b 0 * foxHAuto (m + 1) 0 (p + 1) (q + 1) a α b β
        (c * ((z ^ (-α (Fin.last p)) : ℝ) : ℂ)) =
    foxHAuto (m + 1) 0 (p + 1) (q + 1) a α (Function.update b 0 (b 0 + 1)) β
      (c * ((z ^ (-α (Fin.last p)) : ℝ) : ℂ)) :=
  eulerShift_foxH_rpow_neg a b hα hβ (idx := 0) (Nat.zero_lt_succ m) hc0 hc_arg hz

/-- `Complex.realEulerDeriv` corollary of `Complex.eulerShift_foxH_rpow_neg` when
$\beta_{\mathrm{idx}} = 1$:
$(\alpha_p^{-1} \theta + b_{\mathrm{idx}}) H_{p+1, q}^{m, 0}[c z^{-\alpha_p}] =
H_{p+1, q}^{m, 0}[c z^{-\alpha_p} \mid b_{\mathrm{idx}} \mapsto b_{\mathrm{idx}} + 1]$. -/
theorem realEulerDeriv_foxH_rpow_neg {m p q : ℕ} (a : Fin (p + 1) → ℂ) {α : Fin (p + 1) → ℝ}
    (b : Fin q → ℂ) {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    {idx : Fin q} (hidx : idx.val < m) (hβ_idx : β idx = 1) {c : ℂ} (hc0 : c ≠ 0)
    (hc_arg : |c.arg| < Real.pi * Real.foxHOmega m 0 (p + 1) q α β / 2)
    {z : ℝ} (hz : 0 < z) :
    (α (Fin.last p) : ℂ)⁻¹ *
        realEulerDeriv (fun t : ℝ ↦ foxHAuto m 0 (p + 1) q a α b β
          (c * ((t ^ (-α (Fin.last p)) : ℝ) : ℂ))) z +
      b idx * foxHAuto m 0 (p + 1) q a α b β (c * ((z ^ (-α (Fin.last p)) : ℝ) : ℂ)) =
    foxHAuto m 0 (p + 1) q a α (Function.update b idx (b idx + 1)) β
      (c * ((z ^ (-α (Fin.last p)) : ℝ) : ℂ)) := by
  have hshift := eulerShift_foxH_rpow_neg a b hα hβ hidx hc0 hc_arg hz
  rw [hβ_idx, ofReal_div, ofReal_one, one_div, mul_assoc, ← realEulerDeriv_apply] at hshift
  exact hshift

/-- Linear-factor Euler shift corollary when $\beta_{\mathrm{idx}} = 1$ and
$b_{\mathrm{idx}} = -s_{\mathrm{val}} / \alpha_p$:
$(\theta - s_{\mathrm{val}})(t \mapsto H_{p+1, q}^{m, 0}[c t^{-\alpha_p}])(z) =
\alpha_p\, H_{p+1, q}^{m, 0}[c z^{-\alpha_p} \mid b_{\mathrm{idx}} \mapsto
b_{\mathrm{idx}} + 1]$. -/
theorem realEulerDeriv_sub_foxH_rpow_neg {m p q : ℕ} (a : Fin (p + 1) → ℂ) {α : Fin (p + 1) → ℝ}
    (b : Fin q → ℂ) {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    {idx : Fin q} (hidx : idx.val < m) (hβ_idx : β idx = 1) {s_val : ℂ}
    (hb_idx : b idx = -s_val / (α (Fin.last p) : ℂ)) {c : ℂ} (hc0 : c ≠ 0)
    (hc_arg : |c.arg| < Real.pi * Real.foxHOmega m 0 (p + 1) q α β / 2)
    {z : ℝ} (hz : 0 < z) :
    realEulerDeriv (fun t : ℝ ↦ foxHAuto m 0 (p + 1) q a α b β
        (c * ((t ^ (-α (Fin.last p)) : ℝ) : ℂ))) z -
      s_val * foxHAuto m 0 (p + 1) q a α b β (c * ((z ^ (-α (Fin.last p)) : ℝ) : ℂ)) =
    (α (Fin.last p) : ℂ) * foxHAuto m 0 (p + 1) q a α (Function.update b idx (b idx + 1)) β
      (c * ((z ^ (-α (Fin.last p)) : ℝ) : ℂ)) := by
  have hα_ne : (α (Fin.last p) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hα (Fin.last p)).ne'
  have h := congr_arg ((α (Fin.last p) : ℂ) * ·)
    (realEulerDeriv_foxH_rpow_neg a b hα hβ hidx hβ_idx hc0 hc_arg hz)
  nth_rw 1 [hb_idx] at h
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul, ← mul_assoc,
    mul_div_cancel₀ _ hα_ne, neg_mul, ← sub_eq_add_neg] at h
  exact h

end EulerShift

/-! ### Part 3: Left-Sided Riemann--Liouville Fractional Integrals and Derivatives -/

section RiemannLiouville

private lemma foxHTheta_update_last_mul_div (m : ℕ) {p q : ℕ} (a : Fin (p + 1) → ℂ)
    (α : Fin (p + 1) → ℝ) (b : Fin q → ℂ) (β : Fin q → ℝ) (v₁ v₂ s : ℂ)
    (hG : Complex.Gamma (v₁ - (α (Fin.last p) : ℂ) * s) ≠ 0) :
    foxHTheta m 0 (p + 1) q (Function.update a (Fin.last p) v₁) α b β s *
        (Complex.Gamma (v₁ - (α (Fin.last p) : ℂ) * s) /
          Complex.Gamma (v₂ - (α (Fin.last p) : ℂ) * s)) =
      foxHTheta m 0 (p + 1) q (Function.update a (Fin.last p) v₂) α b β s := by
  have hprod : ∀ v : ℂ,
      (∏ i : Fin (p + 1),
          (Complex.Gamma (Function.update a (Fin.last p) v i - (α i : ℂ) * s))⁻¹) =
        (∏ i : Fin p, (Complex.Gamma (a i.castSucc - (α i.castSucc : ℂ) * s))⁻¹) *
          (Complex.Gamma (v - (α (Fin.last p) : ℂ) * s))⁻¹ := fun v ↦ by
    rw [Fin.prod_univ_castSucc, Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Function.update_of_ne (Fin.castSucc_ne_last i)]
  rw [foxHTheta_eq_prod_mul_inv, foxHTheta_eq_prod_mul_inv]
  simp only [Nat.not_lt_zero, Finset.filter_false, Finset.prod_empty, mul_one,
    Nat.zero_le, Finset.filter_true, hprod, div_eq_mul_inv]
  set P1 := ∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m), Complex.Gamma (b j -
      (β j : ℂ) * s)
  set P3 := ∏ i : Fin p, (Complex.Gamma (a i.castSucc - (α i.castSucc : ℂ) * s))⁻¹
  set P4 := ∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
    (Complex.Gamma (1 - b j + (β j : ℂ) * s))⁻¹
  calc P1 * (P3 * (Complex.Gamma (v₁ - (α (Fin.last p) : ℂ) * s))⁻¹) * P4 *
        (Complex.Gamma (v₁ - (α (Fin.last p) : ℂ) * s) *
          (Complex.Gamma (v₂ - (α (Fin.last p) : ℂ) * s))⁻¹)
      = ((Complex.Gamma (v₁ - (α (Fin.last p) : ℂ) * s))⁻¹ *
          Complex.Gamma (v₁ - (α (Fin.last p) : ℂ) * s)) *
        (P1 * (P3 * (Complex.Gamma (v₂ - (α (Fin.last p) : ℂ) * s))⁻¹) * P4) := by ring
    _ = P1 * (P3 * (Complex.Gamma (v₂ - (α (Fin.last p) : ℂ) * s))⁻¹) * P4 := by
        rw [inv_mul_cancel₀ hG, one_mul]

private lemma gamma_add_nat_eq_falling_prod_mul (N : ℕ) {w : ℂ} (hw : 0 < w.re) :
    Complex.Gamma (w + (N : ℂ)) =
      (∏ r ∈ Finset.range N, (w + (N : ℂ) - 1 - (r : ℂ))) * Complex.Gamma w := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hwN_ne : w + (N : ℂ) ≠ 0 := by
      intro h0
      have hre : (w + (N : ℂ)).re = 0 := by rw [h0, zero_re]
      simp only [add_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hprod : (∏ r ∈ Finset.range (N + 1), (w + (N : ℂ) + 1 - 1 - (r : ℂ))) =
        (∏ r ∈ Finset.range N, (w + (N : ℂ) - 1 - (r : ℂ))) * (w + (N : ℂ)) := by
      rw [Finset.prod_range_succ']
      congr 1
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        push_cast; ring
      · simp
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.Gamma_add_one _ hwN_ne, ih, hprod]
    ring

private lemma ofReal_pos_sector {m p q : ℕ} {α : Fin (p + 1) → ℝ} {β : Fin q → ℝ}
    (hμ : 0 < Real.foxHOmega m 0 (p + 1) q α β) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ≠ 0 ∧ |(x : ℂ).arg| < Real.pi * Real.foxHOmega m 0 (p + 1) q α β / 2 :=
  ⟨ofReal_ne_zero.mpr hx.ne', by
    rw [arg_ofReal_of_nonneg hx.le, abs_zero]
    exact div_pos (mul_pos Real.pi_pos hμ) two_pos⟩

private lemma integrable_rl_foxH_prod {m p q : ℕ} (a : Fin (p + 1) → ℂ)
    {α : Fin (p + 1) → ℝ} (b : Fin q → ℂ) {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hμ : 0 < Real.foxHOmega m 0 (p + 1) q α β) {c : ℝ} (hc : 0 < c)
    {β_ord : ℝ} (hβ_ord : 0 < β_ord) (y : ℝ)
    {γ : ℝ} (hγ : γ ∈ Real.foxHStrip m 0 (p + 1) q a α b β) (hγ_neg : γ < 0) :
    Integrable
      (Function.uncurry fun t τ : ℝ ↦
        (((y - t) ^ (β_ord - 1) / Real.Gamma β_ord : ℝ) : ℂ) *
          (foxHTheta m 0 (p + 1) q a α b β ((γ : ℂ) + (τ : ℂ) * Complex.I) *
            (c : ℂ) ^ ((γ : ℂ) + (τ : ℂ) * Complex.I) *
            (t : ℂ) ^ (-(α (Fin.last p) : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I))))
      ((volume.restrict (Ioo 0 y)).prod volume) := by
  have hpos_exp : 0 < -α (Fin.last p) * γ := by nlinarith [hα (Fin.last p)]
  obtain ⟨hc0, hc_arg⟩ := ofReal_pos_sector hμ hc
  let F : ℝ → ℝ → ℂ := fun t τ ↦
    (((y - t) ^ (β_ord - 1) / Real.Gamma β_ord : ℝ) : ℂ) *
      (foxHTheta m 0 (p + 1) q a α b β ((γ : ℂ) + (τ : ℂ) * Complex.I) *
        (c : ℂ) ^ ((γ : ℂ) + (τ : ℂ) * Complex.I) *
        (t : ℂ) ^ (-(α (Fin.last p) : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I)))
  let f_dom : ℝ → ℝ := fun t ↦ ((y - t) ^ (β_ord - 1) / Real.Gamma β_ord) *
    y ^ (-α (Fin.last p) * γ)
  let g_dom : ℝ → ℝ := fun τ ↦
    ‖foxHTheta m 0 (p + 1) q a α b β ((γ : ℂ) + (τ : ℂ) * Complex.I) *
      (c : ℂ) ^ ((γ : ℂ) + (τ : ℂ) * Complex.I)‖
  have hf_dom : Integrable f_dom (volume.restrict (Ioo 0 y)) := by
    have h := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (a := 0) (x := y)
      hβ_ord (continuousOn_const (c := y ^ (-α (Fin.last p) * γ)))
    rwa [MeasureTheory.riemannLiouvilleIntegrable_iff] at h
  have hg_dom : Integrable g_dom volume :=
    (integrable_foxHTheta_mul_cpow hα hβ hc0 hc_arg hγ).norm
  have hm_eq : (volume.restrict (Ioo 0 y)).prod (volume : Measure ℝ) =
      (volume.prod volume).restrict (Ioo 0 y ×ˢ (univ : Set ℝ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hmeas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Ioo 0 y)).prod volume) := by
    have hline : Continuous (fun x : ℝ × ℝ ↦ (γ : ℂ) + (x.2 : ℂ) * Complex.I) := by fun_prop
    have hker : Continuous (fun x : ℝ × ℝ ↦
        foxHTheta m 0 (p + 1) q a α b β ((γ : ℂ) + (x.2 : ℂ) * Complex.I) *
          (c : ℂ) ^ ((γ : ℂ) + (x.2 : ℂ) * Complex.I)) :=
      (Continuous.comp
        (continuous_iff_continuousAt.mpr fun t ↦
          ContinuousAt.comp (g := foxHTheta m 0 (p + 1) q a α b β)
            (f := fun r : ℝ ↦ (γ : ℂ) + (r : ℂ) * Complex.I)
            (differentiableAt_foxHTheta a α b β (by simpa using hγ)).continuousAt
            (by fun_prop))
        continuous_snd).mul
        ((differentiable_id.const_cpow (Or.inl hc0)).continuous.comp hline)
    have hrl_ker : ContinuousOn (fun x : ℝ × ℝ ↦
        (((y - x.1) ^ (β_ord - 1) / Real.Gamma β_ord : ℝ) : ℂ)) (Ioo 0 y ×ˢ univ) :=
      continuous_ofReal.comp_continuousOn
        ((ContinuousOn.rpow_const
          ((continuousOn_const (s := Ioo 0 y ×ˢ univ)).sub continuous_fst.continuousOn)
          fun x hx ↦ Or.inl (sub_ne_zero.mpr hx.1.2.ne')).div_const _)
    have htp : ContinuousOn (fun x : ℝ × ℝ ↦
        (x.1 : ℂ) ^ (-(α (Fin.last p) : ℂ) * ((γ : ℂ) + (x.2 : ℂ) * Complex.I)))
        (Ioo 0 y ×ˢ univ) := by
      have hexp : ContinuousOn (fun x : ℝ × ℝ ↦
          Complex.exp (((Real.log x.1 : ℝ) : ℂ) *
            (-(α (Fin.last p) : ℂ) * ((γ : ℂ) + (x.2 : ℂ) * Complex.I))))
          (Ioo 0 y ×ˢ univ) :=
        Complex.continuous_exp.comp_continuousOn
          ((continuous_ofReal.comp_continuousOn
            ((continuous_fst.continuousOn (s := Ioo 0 y ×ˢ univ)).log fun x hx ↦ hx.1.1.ne')).mul
            (continuousOn_const.mul hline.continuousOn))
      refine hexp.congr fun x hx ↦ ?_
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.1.1.ne'), ← ofReal_log hx.1.1.le]
    rw [hm_eq]
    exact (hrl_ker.mul (hker.continuousOn.mul htp)).aestronglyMeasurable
      (measurableSet_Ioo.prod MeasurableSet.univ)
  refine (hf_dom.mul_prod hg_dom).mono' hmeas ?_
  rw [hm_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with x hx
  have hyt : 0 < y - x.1 := sub_pos.mpr hx.1.2
  have hG : 0 < Real.Gamma β_ord := Real.Gamma_pos_of_pos hβ_ord
  dsimp only [Function.uncurry, F, f_dom, g_dom]
  rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity),
    norm_cpow_eq_rpow_re_of_pos hx.1.1]
  have hre : (-(α (Fin.last p) : ℂ) * ((γ : ℂ) + (x.2 : ℂ) * Complex.I)).re =
      -α (Fin.last p) * γ := by simp
  rw [hre]
  have hrpow_le : x.1 ^ (-α (Fin.last p) * γ) ≤ y ^ (-α (Fin.last p) * γ) :=
    Real.rpow_le_rpow hx.1.1.le hx.1.2.le hpos_exp.le
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hrpow_le (norm_nonneg _)) (by positivity)).trans_eq (by ring)

private lemma rl_smul_foxH_eq_integral {m p q : ℕ} (a : Fin (p + 1) → ℂ)
    {α : Fin (p + 1) → ℝ} (b : Fin q → ℂ) {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hμ : 0 < Real.foxHOmega m 0 (p + 1) q α β) {c : ℝ} (hc : 0 < c)
    (β_ord y : ℝ) {γ : ℝ} (hγ : γ ∈ Real.foxHStrip m 0 (p + 1) q a α b β)
    {t : ℝ} (ht : 0 < t) :
    ((y - t) ^ (β_ord - 1) / Real.Gamma β_ord) •
        foxHAuto m 0 (p + 1) q a α b β (((c * t ^ (-α (Fin.last p)) : ℝ) : ℂ)) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ τ : ℝ, (((y - t) ^ (β_ord - 1) / Real.Gamma β_ord : ℝ) : ℂ) *
          (foxHTheta m 0 (p + 1) q a α b β ((γ : ℂ) + (τ : ℂ) * Complex.I) *
            (c : ℂ) ^ ((γ : ℂ) + (τ : ℂ) * Complex.I) *
            (t : ℂ) ^ (-(α (Fin.last p) : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I))) := by
  obtain ⟨hct0, hct_arg⟩ := ofReal_pos_sector hμ (mul_pos hc (Real.rpow_pos_of_pos ht _))
  rw [real_smul, foxH_eq_foxHContour hα hβ hct0 hct_arg hγ, foxHContour_def,
    ← mul_left_comm ((2 * Real.pi : ℂ)⁻¹)]
  refine congrArg ((2 * Real.pi : ℂ)⁻¹ * ·) ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  dsimp only
  rw [ofReal_mul c, mul_ofReal_rpow_cpow (c : ℂ) ht (-α (Fin.last p)), ofReal_neg, mul_assoc]

/-- **Left-sided Riemann--Liouville fractional integrability of
$t \mapsto H_{p+1, q}^{m, 0}[c t^{-\alpha_p}]$ anchored at $0$**:
for $c > 0$, $\omega > 0$, and fractional order $\beta_{\mathrm{ord}} > 0$, the composed Fox
$H$-function is Riemann--Liouville integrable at every $y \in \mathbb{R}$. -/
theorem riemannLiouvilleIntegrable_foxH_rpow_neg {m p q : ℕ} (a : Fin (p + 1) → ℂ)
    {α : Fin (p + 1) → ℝ} (b : Fin q → ℂ) {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hμ : 0 < Real.foxHOmega m 0 (p + 1) q α β) {c : ℝ} (hc : 0 < c)
    {β_ord : ℝ} (hβ_ord : 0 < β_ord) (y : ℝ) :
    MeasureTheory.RiemannLiouvilleIntegrable β_ord 0
      (fun t : ℝ ↦ foxHAuto m 0 (p + 1) q a α b β (((c * t ^ (-α (Fin.last p)) : ℝ) : ℂ))) y := by
  obtain ⟨γ, hγ, hγ_neg⟩ := Real.exists_lt_mem_foxHStrip_of_zero_left a α b hβ 0
  have hprod := (integrable_rl_foxH_prod a b hα hβ hμ hc hβ_ord y hγ hγ_neg).integral_prod_left
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
  refine (hprod.const_mul (2 * Real.pi : ℂ)⁻¹).congr
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
  exact (rl_smul_foxH_eq_integral a b hα hβ hμ hc β_ord y hγ ht.1).symm

/-- **Left-sided Riemann--Liouville fractional integral of
$t \mapsto H_{p+1, q}^{m, 0}[c t^{-\alpha_p}]$** when $a_p = 1$, $c > 0$, $\omega > 0$,
$\beta_{\mathrm{ord}} > 0$, and $y > 0$:
$(I_{0^+}^{\beta_{\mathrm{ord}}} (t \mapsto H_{p+1, q}^{m, 0}[c t^{-\alpha_p}]))(y) =
y^{\beta_{\mathrm{ord}}} H_{p+1, q}^{m, 0}[c y^{-\alpha_p} \mid a_p \mapsto 1 +
\beta_{\mathrm{ord}}]$. -/
theorem riemannLiouvilleIntegral_foxH_rpow_neg {m p q : ℕ} (a : Fin (p + 1) → ℂ)
    {α : Fin (p + 1) → ℝ} (b : Fin q → ℂ) {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hμ : 0 < Real.foxHOmega m 0 (p + 1) q α β) (ha_last : a (Fin.last p) = 1)
    {c : ℝ} (hc : 0 < c) {β_ord : ℝ} (hβ_ord : 0 < β_ord) {y : ℝ} (hy : 0 < y) :
    MeasureTheory.riemannLiouvilleIntegral β_ord 0
        (fun t : ℝ ↦ foxHAuto m 0 (p + 1) q a α b β (((c * t ^ (-α (Fin.last p)) : ℝ) : ℂ))) y =
      ((y ^ β_ord : ℝ) : ℂ) *
        foxHAuto m 0 (p + 1) q (Function.update a (Fin.last p) ((1 + β_ord : ℝ) : ℂ)) α b β
          (((c * y ^ (-α (Fin.last p)) : ℝ) : ℂ)) := by
  obtain ⟨γ, hγ, hγ_neg⟩ := Real.exists_lt_mem_foxHStrip_of_zero_left a α b hβ 0
  have hpos_exp : 0 < -α (Fin.last p) * γ := by nlinarith [hα (Fin.last p)]
  let a_int : Fin (p + 1) → ℂ := Function.update a (Fin.last p) ((1 + β_ord : ℝ) : ℂ)
  have hγ_int : γ ∈ Real.foxHStrip m 0 (p + 1) q a_int α b β := by
    rwa [Real.foxHStrip_zero_left, ← Real.foxHStrip_zero_left m (p + 1) q a α b β]
  let F : ℝ → ℝ → ℂ := fun t τ ↦
    (((y - t) ^ (β_ord - 1) / Real.Gamma β_ord : ℝ) : ℂ) *
      (foxHTheta m 0 (p + 1) q a α b β ((γ : ℂ) + (τ : ℂ) * Complex.I) *
        (c : ℂ) ^ ((γ : ℂ) + (τ : ℂ) * Complex.I) *
        (t : ℂ) ^ (-(α (Fin.last p) : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I)))
  have hrl_eq : MeasureTheory.riemannLiouvilleIntegral β_ord 0
        (fun t : ℝ ↦ foxHAuto m 0 (p + 1) q a α b β (((c * t ^ (-α (Fin.last p)) : ℝ) : ℂ))) y =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t in Ioo 0 y, ∫ τ : ℝ, F t τ := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      rl_smul_foxH_eq_integral a b hα hβ hμ hc β_ord y hγ ht.1
  have hF_prod : Integrable (Function.uncurry F) ((volume.restrict (Ioo 0 y)).prod volume) :=
    integrable_rl_foxH_prod a b hα hβ hμ hc hβ_ord y hγ hγ_neg
  rw [hrl_eq, MeasureTheory.integral_integral_swap hF_prod]
  have hinner : ∀ τ : ℝ, (∫ t in Ioo 0 y, F t τ) =
      ((y ^ β_ord : ℝ) : ℂ) *
        (foxHTheta m 0 (p + 1) q a_int α b β ((γ : ℂ) + (τ : ℂ) * Complex.I) *
          (((c * y ^ (-α (Fin.last p)) : ℝ) : ℂ)) ^ ((γ : ℂ) + (τ : ℂ) * Complex.I)) := by
    intro τ
    let s : ℂ := (γ : ℂ) + (τ : ℂ) * Complex.I
    let u_b : ℂ := 1 - (α (Fin.last p) : ℂ) * s
    let v_b : ℂ := (β_ord : ℂ)
    have hu_re : 0 < u_b.re := by
      simp only [u_b, s, sub_re, one_re, mul_re, ofReal_re, ofReal_im, add_re, add_im, I_re, I_im,
        mul_zero, sub_zero, zero_mul, add_zero]
      linarith
    have hv_re : 0 < v_b.re := by simpa [v_b] using hβ_ord
    have huv_re : 0 < (u_b + v_b).re := by rw [add_re]; exact add_pos hu_re hv_re
    have hGu_ne : Complex.Gamma u_b ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hu_re
    have hGv_ne : Complex.Gamma v_b ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hv_re
    have hGuv_ne : Complex.Gamma (u_b + v_b) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos huv_re
    have hbeta_eq : (Real.Gamma β_ord : ℂ)⁻¹ * Complex.betaIntegral u_b v_b =
        Complex.Gamma u_b / Complex.Gamma (u_b + v_b) := by
      have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral hu_re hv_re
      rw [← Complex.Gamma_ofReal, show (β_ord : ℂ) = v_b by rfl]
      field_simp [hGv_ne, hGuv_ne]; linear_combination -hG
    have hset : (∫ t in Ioo 0 y, F t τ) =
        ((Real.Gamma β_ord : ℂ)⁻¹ *
          foxHTheta m 0 (p + 1) q a α b β s * (c : ℂ) ^ s) *
          ∫ t in Ioo 0 y, (t : ℂ) ^ (u_b - 1) * ((y : ℂ) - (t : ℂ)) ^ (v_b - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hyt : 0 < y - t := sub_pos.mpr ht.2
      dsimp only [F, s, u_b, v_b]
      rw [ofReal_div, div_eq_mul_inv, ofReal_cpow hyt.le, ofReal_sub, ofReal_sub, ofReal_one,
        show (1 : ℂ) - (α (Fin.last p) : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I) - 1 =
          -(α (Fin.last p) : ℂ) * ((γ : ℂ) + (τ : ℂ) * Complex.I) by ring]
      ring
    rw [hset, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.le,
      Complex.betaIntegral_scaled u_b v_b hy]
    have ha_upd1 : Function.update a (Fin.last p) 1 = a := by
      ext i; by_cases hi : i = Fin.last p
      · subst hi; simp [ha_last]
      · simp [hi]
    have hker_upd := foxHTheta_update_last_mul_div m a α b β 1 ((1 + β_ord : ℝ) : ℂ) s
      (by simpa [u_b] using hGu_ne)
    rw [ha_upd1, show (1 : ℂ) - (α (Fin.last p) : ℂ) * s = u_b by rfl,
      show ((1 + β_ord : ℝ) : ℂ) - (α (Fin.last p) : ℂ) * s = u_b + v_b by
        dsimp only [u_b, v_b]; push_cast; ring] at hker_upd
    have hy_pow : (y : ℂ) ^ (u_b + v_b - 1) =
        ((y ^ β_ord : ℝ) : ℂ) * (y : ℂ) ^ (-(α (Fin.last p) : ℂ) * s) := by
      have hexp : u_b + v_b - 1 = (β_ord : ℂ) + (-(α (Fin.last p) : ℂ) * s) := by
        dsimp only [u_b, v_b]; ring
      rw [hexp, cpow_add _ _ (ofReal_ne_zero.mpr hy.ne'), ofReal_cpow hy.le]
    have hcy_pow : (((c * y ^ (-α (Fin.last p)) : ℝ) : ℂ)) ^ s =
        (c : ℂ) ^ s * (y : ℂ) ^ (-(α (Fin.last p) : ℂ) * s) := by
      rw [ofReal_mul, mul_ofReal_rpow_cpow (c : ℂ) hy (-α (Fin.last p)) s, ofReal_neg]
    calc ((Real.Gamma β_ord : ℂ)⁻¹ * foxHTheta m 0 (p + 1) q a α b β s * (c : ℂ) ^ s) *
          ((y : ℂ) ^ (u_b + v_b - 1) * Complex.betaIntegral u_b v_b)
        = (foxHTheta m 0 (p + 1) q a α b β s *
            ((Real.Gamma β_ord : ℂ)⁻¹ * Complex.betaIntegral u_b v_b)) *
          ((c : ℂ) ^ s * (y : ℂ) ^ (u_b + v_b - 1)) := by ring
      _ = foxHTheta m 0 (p + 1) q a_int α b β s *
            ((c : ℂ) ^ s * (((y ^ β_ord : ℝ) : ℂ) * (y : ℂ) ^ (-(α (Fin.last p) : ℂ) * s))) := by
          rw [hbeta_eq, hker_upd, hy_pow]
      _ = ((y ^ β_ord : ℝ) : ℂ) *
            (foxHTheta m 0 (p + 1) q a_int α b β s *
              (((c * y ^ (-α (Fin.last p)) : ℝ) : ℂ)) ^ s) := by
          rw [hcy_pow]; ring
  obtain ⟨hcy0, harg_y⟩ := ofReal_pos_sector hμ (mul_pos hc (Real.rpow_pos_of_pos hy _))
  rw [integral_congr_ae (.of_forall hinner), integral_const_mul,
    ← mul_left_comm ((y ^ β_ord : ℝ) : ℂ), ← foxHContour_def,
    ← foxH_eq_foxHContour hα hβ hcy0 harg_y hγ_int]

/-- **Smoothness of the left-sided Riemann--Liouville fractional integral**
$y \mapsto (I_{0^+}^{\beta_{\mathrm{ord}}} (t \mapsto H_{p+1, q}^{m, 0}[c t^{-\alpha_p}]))(y)$ on
$(0, \infty)$ when $a_p = 1$, $c > 0$, $\omega > 0$, and $\beta_{\mathrm{ord}} > 0$. -/
theorem contDiffOn_riemannLiouvilleIntegral_foxH_rpow_neg {m p q : ℕ} (a : Fin (p + 1) → ℂ)
    {α : Fin (p + 1) → ℝ} (b : Fin q → ℂ) {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hμ : 0 < Real.foxHOmega m 0 (p + 1) q α β) (ha_last : a (Fin.last p) = 1)
    {c : ℝ} (hc : 0 < c) {β_ord : ℝ} (hβ_ord : 0 < β_ord) :
    ContDiffOn ℝ ∞
      (MeasureTheory.riemannLiouvilleIntegral β_ord 0
        (fun t : ℝ ↦ foxHAuto m 0 (p + 1) q a α b β (((c * t ^ (-α (Fin.last p)) : ℝ) : ℂ))))
      (Ioi 0) := by
  obtain ⟨hc0, hc_arg⟩ := ofReal_pos_sector hμ hc
  have hy_pow : ContDiffOn ℝ ∞ (fun y : ℝ ↦ ((y ^ β_ord : ℝ) : ℂ)) (Ioi 0) :=
    ofRealCLM.contDiff.comp_contDiffOn
      (fun y hy ↦ (contDiffAt_id.rpow_const_of_ne (mem_Ioi.mp hy).ne').contDiffWithinAt)
  have hfox : ContDiffOn ℝ ∞
      (fun y : ℝ ↦ foxHAuto m 0 (p + 1) q
        (Function.update a (Fin.last p) ((1 + β_ord : ℝ) : ℂ)) α b β
        (((c * y ^ (-α (Fin.last p)) : ℝ) : ℂ))) (Ioi 0) :=
    (contDiffOn_foxH_rpow_neg (Function.update a (Fin.last p) ((1 + β_ord : ℝ) : ℂ))
      b hα hβ hc0 hc_arg).congr fun y _ ↦ by rw [ofReal_mul]
  exact (hy_pow.mul hfox).congr fun y hy ↦
    riemannLiouvilleIntegral_foxH_rpow_neg a b hα hβ hμ ha_last hc hβ_ord hy

/-- **Left-sided Riemann--Liouville fractional derivative of
$t \mapsto H_{p+1, q}^{m, 0}[c t^{-\alpha_p}]$ of arbitrary ceiling $N > \alpha_{\mathrm{ord}}$**:
when $a_p = 1$, $c > 0$, $\omega > 0$, $0 < \alpha_{\mathrm{ord}} < N$, and $z > 0$,
$(D_{0^+}^{N, \alpha_{\mathrm{ord}}} (t \mapsto H_{p+1, q}^{m, 0}[c t^{-\alpha_p}]))(z) =
z^{-\alpha_{\mathrm{ord}}} H_{p+1, q}^{m, 0}[c z^{-\alpha_p} \mid a_p \mapsto 1 -
\alpha_{\mathrm{ord}}]$. -/
theorem riemannLiouvilleDerivOrder_foxH_rpow_neg {m p q : ℕ} (a : Fin (p + 1) → ℂ)
    {α : Fin (p + 1) → ℝ} (b : Fin q → ℂ) {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hμ : 0 < Real.foxHOmega m 0 (p + 1) q α β) (ha_last : a (Fin.last p) = 1)
    {c : ℝ} (hc : 0 < c) {α_ord : ℝ} (hα_ord : 0 < α_ord) {N : ℕ} (hN : α_ord < (N : ℝ))
    {z : ℝ} (hz : 0 < z) :
    MeasureTheory.riemannLiouvilleDerivOrder N α_ord 0
        (fun t : ℝ ↦ foxHAuto m 0 (p + 1) q a α b β (((c * t ^ (-α (Fin.last p)) : ℝ) : ℂ))) z =
      ((z ^ (-α_ord) : ℝ) : ℂ) *
        foxHAuto m 0 (p + 1) q (Function.update a (Fin.last p) ((1 - α_ord : ℝ) : ℂ)) α b β
          (((c * z ^ (-α (Fin.last p)) : ℝ) : ℂ)) := by
  have hβ_ord : 0 < (N : ℝ) - α_ord := sub_pos.mpr hN
  obtain ⟨hc0, hc_arg⟩ := ofReal_pos_sector hμ hc
  obtain ⟨γ, hγ, hγ_lt⟩ := Real.exists_lt_mem_foxHStrip_of_zero_left a α b hβ
    (-((N : ℝ) + 2) / α (Fin.last p))
  have hprod_lt : (N : ℝ) + 2 < -α (Fin.last p) * γ := by
    have hmul := (lt_div_iff₀ (hα (Fin.last p))).mp hγ_lt
    linarith
  let a_int : Fin (p + 1) → ℂ :=
    Function.update a (Fin.last p) ((1 + ((N : ℝ) - α_ord) : ℝ) : ℂ)
  let a_out : Fin (p + 1) → ℂ :=
    Function.update a (Fin.last p) ((1 - α_ord : ℝ) : ℂ)
  have hγ_int : γ ∈ Real.foxHStrip m 0 (p + 1) q a_int α b β := by
    rwa [Real.foxHStrip_zero_left, ← Real.foxHStrip_zero_left m (p + 1) q a α b β]
  have hγ_out : γ ∈ Real.foxHStrip m 0 (p + 1) q a_out α b β := by
    rwa [Real.foxHStrip_zero_left, ← Real.foxHStrip_zero_left m (p + 1) q a α b β]
  let M : ℝ → ℂ := fun τ ↦
    foxHTheta m 0 (p + 1) q a_int α b β ((γ : ℂ) + (τ : ℂ) * Complex.I) *
      (c : ℂ) ^ ((γ : ℂ) + (τ : ℂ) * Complex.I)
  have hM : ∀ K : ℕ, Integrable (fun τ : ℝ ↦ M τ * ((γ : ℂ) + (τ : ℂ) * Complex.I) ^ K) volume :=
    integrable_foxHTheta_mul_cpow_mul_pow hα hβ hc0 hc_arg hγ_int
  have hev : MeasureTheory.riemannLiouvilleIntegral ((N : ℝ) - α_ord) 0
        (fun t : ℝ ↦ foxHAuto m 0 (p + 1) q a α b β (((c * t ^ (-α (Fin.last p)) : ℝ) : ℂ)))
      =ᶠ[𝓝 z] fun y : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
        vertParamIntegral M γ ((N : ℝ) - α_ord) (-α (Fin.last p)) 0 y := by
    filter_upwards [Ioi_mem_nhds hz] with y hy
    have hy_pos : 0 < y := mem_Ioi.mp hy
    obtain ⟨hcy0, harg_y⟩ := ofReal_pos_sector hμ (mul_pos hc (Real.rpow_pos_of_pos hy_pos _))
    rw [riemannLiouvilleIntegral_foxH_rpow_neg a b hα hβ hμ ha_last hc hβ_ord hy_pos,
      foxH_eq_foxHContour hα hβ hcy0 harg_y hγ_int, foxHContour_def,
      ← mul_left_comm ((2 * Real.pi : ℂ)⁻¹), ← integral_const_mul]
    congr 1
    dsimp only [vertParamIntegral, M]
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    dsimp only
    rw [fallingFactor_zero, mul_one, Nat.cast_zero, sub_zero, ofReal_mul c,
      mul_ofReal_rpow_cpow (c : ℂ) hy_pos (-α (Fin.last p)), ofReal_neg,
      cpow_add _ _ (ofReal_ne_zero.mpr hy_pos.ne'), ofReal_cpow hy_pos.le]
    ring
  rw [MeasureTheory.riemannLiouvilleDerivOrder_def, hev.iteratedDeriv_eq N,
    iteratedDeriv_const_mul_field,
    iteratedDeriv_vertParamIntegral_zero ((N : ℝ) - α_ord) (-α (Fin.last p)) hM N hz]
  obtain ⟨hcz0, harg_z⟩ := ofReal_pos_sector hμ (mul_pos hc (Real.rpow_pos_of_pos hz _))
  rw [foxH_eq_foxHContour hα hβ hcz0 harg_z hγ_out, foxHContour_def,
    ← mul_left_comm ((2 * Real.pi : ℂ)⁻¹), ← integral_const_mul]
  congr 1
  dsimp only [vertParamIntegral, M]
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  dsimp only
  set s : ℂ := (γ : ℂ) + (τ : ℂ) * Complex.I
  let w : ℂ := ((1 - α_ord : ℝ) : ℂ) - (α (Fin.last p) : ℂ) * s
  have hw_re : 0 < w.re := by
    simp only [w, s, ofReal_sub, ofReal_one, sub_re, one_re, mul_re, ofReal_re, ofReal_im,
      add_re, add_im, I_re, I_im, mul_zero, sub_zero, zero_mul, add_zero]
    linarith
  have hw_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw_re
  have hwN_ne : Complex.Gamma (w + (N : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos
      (by rw [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) N])
  have hwN_eq : ((1 + ((N : ℝ) - α_ord) : ℝ) : ℂ) - (α (Fin.last p) : ℂ) * s = w + (N : ℂ) := by
    dsimp only [w]; push_cast; ring
  have hfall : fallingFactor N ((((N : ℝ) - α_ord : ℝ) : ℂ) + ((-α (Fin.last p) : ℝ) : ℂ) * s) =
      Complex.Gamma (w + (N : ℂ)) / Complex.Gamma w := by
    rw [gamma_add_nat_eq_falling_prod_mul N hw_re, mul_div_cancel_right₀ _ hw_ne]
    dsimp only [fallingFactor, w]
    exact Finset.prod_congr rfl fun r _ ↦ by push_cast; ring
  have hker := foxHTheta_update_last_mul_div m a_int α b β
    ((1 + ((N : ℝ) - α_ord) : ℝ) : ℂ) ((1 - α_ord : ℝ) : ℂ) s (by rw [hwN_eq]; exact hwN_ne)
  have hupd_int : Function.update a_int (Fin.last p) ((1 + ((N : ℝ) - α_ord) : ℝ) : ℂ) = a_int := by
    dsimp only [a_int]; simp
  have hupd_out : Function.update a_int (Fin.last p) ((1 - α_ord : ℝ) : ℂ) = a_out := by
    dsimp only [a_int, a_out]; simp
  rw [hupd_int, hupd_out, hwN_eq,
    show ((1 - α_ord : ℝ) : ℂ) - (α (Fin.last p) : ℂ) * s = w by rfl] at hker
  have hz_pow : (z : ℂ) ^
        ((((N : ℝ) - α_ord : ℝ) : ℂ) + ((-α (Fin.last p) : ℝ) : ℂ) * s - (N : ℂ)) =
      ((z ^ (-α_ord) : ℝ) : ℂ) * (z : ℂ) ^ (-(α (Fin.last p) : ℂ) * s) := by
    have hexp : ((((N : ℝ) - α_ord : ℝ) : ℂ) + ((-α (Fin.last p) : ℝ) : ℂ) * s - (N : ℂ)) =
        ((-α_ord : ℝ) : ℂ) + (-(α (Fin.last p) : ℂ) * s) := by push_cast; ring
    rw [hexp, cpow_add _ _ (ofReal_ne_zero.mpr hz.ne'), ofReal_cpow hz.le]
  have hcz_pow : (((c * z ^ (-α (Fin.last p)) : ℝ) : ℂ)) ^ s =
      (c : ℂ) ^ s * (z : ℂ) ^ (-(α (Fin.last p) : ℂ) * s) := by
    rw [ofReal_mul, mul_ofReal_rpow_cpow (c : ℂ) hz (-α (Fin.last p)) s, ofReal_neg]
  rw [hfall, hz_pow, hcz_pow]
  linear_combination ((z ^ (-α_ord) : ℝ) : ℂ) *
    ((c : ℂ) ^ s * (z : ℂ) ^ (-(α (Fin.last p) : ℂ) * s)) * hker

/-- Canonical ceiling specialization $N = \lfloor \alpha_{\mathrm{ord}} \rfloor_+ + 1$ of
`Complex.riemannLiouvilleDerivOrder_foxH_rpow_neg` for every fractional order
$\alpha_{\mathrm{ord}} > 0$. -/
theorem riemannLiouvilleDerivOrder_floor_foxH_rpow_neg {m p q : ℕ} (a : Fin (p + 1) → ℂ)
    {α : Fin (p + 1) → ℝ} (b : Fin q → ℂ) {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hμ : 0 < Real.foxHOmega m 0 (p + 1) q α β) (ha_last : a (Fin.last p) = 1)
    {c : ℝ} (hc : 0 < c) {α_ord : ℝ} (hα_ord : 0 < α_ord) {z : ℝ} (hz : 0 < z) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α_ord⌋₊ + 1) α_ord 0
        (fun t : ℝ ↦ foxHAuto m 0 (p + 1) q a α b β (((c * t ^ (-α (Fin.last p)) : ℝ) : ℂ))) z =
      ((z ^ (-α_ord) : ℝ) : ℂ) *
        foxHAuto m 0 (p + 1) q (Function.update a (Fin.last p) ((1 - α_ord : ℝ) : ℂ)) α b β
          (((c * z ^ (-α (Fin.last p)) : ℝ) : ℂ)) :=
  riemannLiouvilleDerivOrder_foxH_rpow_neg a b hα hβ hμ ha_last hc hα_ord
    (by exact_mod_cast Nat.lt_floor_add_one α_ord) hz

/-- Order-$\alpha_{\mathrm{ord}} \in (0, 1)$ specialization of
`Complex.riemannLiouvilleDerivOrder_foxH_rpow_neg` for `MeasureTheory.riemannLiouvilleDeriv`. -/
theorem riemannLiouvilleDeriv_foxH_rpow_neg {m p q : ℕ} (a : Fin (p + 1) → ℂ)
    {α : Fin (p + 1) → ℝ} (b : Fin q → ℂ) {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hμ : 0 < Real.foxHOmega m 0 (p + 1) q α β) (ha_last : a (Fin.last p) = 1)
    {c : ℝ} (hc : 0 < c) {α_ord : ℝ} (hα_ord : 0 < α_ord) (hα_lt_one : α_ord < 1)
    {z : ℝ} (hz : 0 < z) :
    MeasureTheory.riemannLiouvilleDeriv α_ord 0
        (fun t : ℝ ↦ foxHAuto m 0 (p + 1) q a α b β (((c * t ^ (-α (Fin.last p)) : ℝ) : ℂ))) z =
      ((z ^ (-α_ord) : ℝ) : ℂ) *
        foxHAuto m 0 (p + 1) q (Function.update a (Fin.last p) ((1 - α_ord : ℝ) : ℂ)) α b β
          (((c * z ^ (-α (Fin.last p)) : ℝ) : ℂ)) := by
  rw [← MeasureTheory.riemannLiouvilleDerivOrder_one]
  exact riemannLiouvilleDerivOrder_foxH_rpow_neg a b hα hβ hμ ha_last hc hα_ord
    (by simpa using hα_lt_one) hz

end RiemannLiouville

/-! ### Part 4: `1 ≤ p` Index Wrappers and Joint Non-Vacuity Benchmark -/

section WrappersAndBenchmark

/-- `1 ≤ p` wrapper for `Complex.contDiffOn_foxH_rpow_neg` indexed at `⟨p - 1, _⟩ : Fin p`. -/
theorem contDiffOn_foxH_rpow_neg_of_one_le {m p q : ℕ} (hp : 1 ≤ p) (a : Fin p → ℂ)
    {α : Fin p → ℝ} (b : Fin q → ℂ) {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) {c : ℂ} (hc0 : c ≠ 0)
    (hc_arg : |c.arg| < Real.pi * Real.foxHOmega m 0 p q α β / 2) :
    ContDiffOn ℝ ∞
      (fun z : ℝ ↦ foxHAuto m 0 p q a α b β
        (c * ((z ^ (-α (⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩ : Fin p)) : ℝ) : ℂ)))
      (Ioi 0) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hp)
  exact contDiffOn_foxH_rpow_neg a b hα hβ hc0 hc_arg

/-- `1 ≤ p` wrapper for `Complex.eulerShift_foxH_rpow_neg` indexed at `⟨p - 1, _⟩ : Fin p`. -/
theorem eulerShift_foxH_rpow_neg_of_one_le {m p q : ℕ} (hp : 1 ≤ p) (a : Fin p → ℂ)
    {α : Fin p → ℝ} (b : Fin q → ℂ) {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) {idx : Fin q} (hidx : idx.val < m)
    {c : ℂ} (hc0 : c ≠ 0) (hc_arg : |c.arg| < Real.pi * Real.foxHOmega m 0 p q α β / 2)
    {z : ℝ} (hz : 0 < z) :
    ((β idx / α (⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩ : Fin p) : ℝ) : ℂ) * (z : ℂ) *
        deriv (fun t : ℝ ↦ foxHAuto m 0 p q a α b β
          (c * ((t ^ (-α (⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩ : Fin p)) : ℝ) : ℂ))) z +
      b idx * foxHAuto m 0 p q a α b β
        (c * ((z ^ (-α (⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩ : Fin p)) : ℝ) : ℂ)) =
    foxHAuto m 0 p q a α (Function.update b idx (b idx + 1)) β
      (c * ((z ^ (-α (⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩ : Fin p)) : ℝ) : ℂ)) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hp)
  exact eulerShift_foxH_rpow_neg a b hα hβ hidx hc0 hc_arg hz

/-- `1 ≤ p` wrapper for `Complex.riemannLiouvilleDerivOrder_foxH_rpow_neg` indexed at
`⟨p - 1, _⟩ : Fin p`. -/
theorem riemannLiouvilleDerivOrder_foxH_rpow_neg_of_one_le {m p q : ℕ} (hp : 1 ≤ p)
    (a : Fin p → ℂ) {α : Fin p → ℝ} (b : Fin q → ℂ) {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hμ : 0 < Real.foxHOmega m 0 p q α β)
    (ha_last : a (⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩ : Fin p) = 1)
    {c : ℝ} (hc : 0 < c) {α_ord : ℝ} (hα_ord : 0 < α_ord) {N : ℕ} (hN : α_ord < (N : ℝ))
    {z : ℝ} (hz : 0 < z) :
    MeasureTheory.riemannLiouvilleDerivOrder N α_ord 0
        (fun t : ℝ ↦ foxHAuto m 0 p q a α b β
          (((c * t ^ (-α (⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩ : Fin p)) : ℝ) : ℂ))) z =
      ((z ^ (-α_ord) : ℝ) : ℂ) *
        foxHAuto m 0 p q
          (Function.update a (⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩ : Fin p)
            ((1 - α_ord : ℝ) : ℂ)) α b β
          (((c * z ^ (-α (⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩ : Fin p)) : ℝ) : ℂ)) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hp)
  exact riemannLiouvilleDerivOrder_foxH_rpow_neg a b hα hβ hμ ha_last hc hα_ord hN hz

/-- **Joint intended-domain non-vacuity benchmark** for $H_{1,2}^{2,0}[z^{-1}]$
($m = 2$, $p = 0$, $q = 2$, $a_0 = 1$, $\alpha_0 = 1$, $b_j = 1$, $\beta_j = 1$):
verifies $\omega = 1 > 0$ and instantiates smoothness, the Euler shift, and the half-order
Riemann--Liouville fractional derivative at $z > 0$. -/
theorem foxH_operators_benchmark {z : ℝ} (hz : 0 < z) :
    Real.foxHOmega 2 0 1 2 (fun _ ↦ 1) (fun _ ↦ 1) = 1 ∧
      ContDiffOn ℝ ∞
        (fun t : ℝ ↦ foxHAuto 2 0 1 2 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
          (((1 * t ^ (-(1 : ℝ)) : ℝ) : ℂ))) (Ioi 0) ∧
      realEulerDeriv
          (fun t : ℝ ↦ foxHAuto 2 0 1 2 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
            (1 * ((t ^ (-(1 : ℝ)) : ℝ) : ℂ))) z +
        foxHAuto 2 0 1 2 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
          (1 * ((z ^ (-(1 : ℝ)) : ℝ) : ℂ)) =
      foxHAuto 2 0 1 2 (fun _ ↦ 1) (fun _ ↦ 1) (Function.update (fun _ ↦ 1) 0 2) (fun _ ↦ 1)
        (1 * ((z ^ (-(1 : ℝ)) : ℝ) : ℂ)) ∧
      MeasureTheory.riemannLiouvilleDeriv (1 / 2) 0
          (fun t : ℝ ↦ foxHAuto 2 0 1 2 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
            (((1 * t ^ (-(1 : ℝ)) : ℝ) : ℂ))) z =
        ((z ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          foxHAuto 2 0 1 2 (fun _ ↦ (1 / 2 : ℂ)) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
            (((1 * z ^ (-(1 : ℝ)) : ℝ) : ℂ)) := by
  have hlt2 : Finset.univ.filter (fun j : Fin 2 ↦ j.val < 2) = Finset.univ := by
    ext j; fin_cases j <;> simp
  have hge2 : Finset.univ.filter (fun j : Fin 2 ↦ 2 ≤ j.val) = ∅ := by
    ext j; fin_cases j <;> simp
  have homega : Real.foxHOmega 2 0 1 2 (fun _ ↦ 1) (fun _ ↦ 1) = 1 := by
    rw [Real.foxHOmega_zero_left, hlt2, hge2]; norm_num
  have hμ : 0 < Real.foxHOmega 2 0 1 2 (fun _ ↦ 1) (fun _ ↦ 1) := by rw [homega]; exact one_pos
  have harg1 : |(1 : ℂ).arg| < Real.pi * Real.foxHOmega 2 0 1 2 (fun _ ↦ 1) (fun _ ↦ 1) / 2 := by
    rw [arg_one, abs_zero, homega]; positivity
  refine ⟨homega, ?_, ?_, ?_⟩
  · exact (contDiffOn_foxH_rpow_neg (m := 2) (p := 0) (q := 2)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ one_pos) (fun _ ↦ one_pos) one_ne_zero harg1).congr
      fun t _ ↦ by simp
  · have heul := realEulerDeriv_foxH_rpow_neg (m := 2) (p := 0) (q := 2)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ one_pos) (fun _ ↦ one_pos)
      (idx := 0) (by decide) rfl one_ne_zero harg1 hz
    simpa [show (1 : ℂ) + 1 = 2 by norm_num] using heul
  · have hrl := riemannLiouvilleDeriv_foxH_rpow_neg (m := 2) (p := 0) (q := 2)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ one_pos) (fun _ ↦ one_pos) hμ rfl one_pos
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hz
    have hupd : Function.update (fun _ : Fin 1 ↦ (1 : ℂ)) (Fin.last 0)
        (((1 - 1 / 2 : ℝ) : ℂ)) = fun _ ↦ (1 / 2 : ℂ) := by
      ext i; fin_cases i; norm_num
    rw [hupd] at hrl
    exact hrl

end WrappersAndBenchmark

end Complex
