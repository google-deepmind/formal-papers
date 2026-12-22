module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fintype.BigOperators

/-!
# Complex Angular-Arc Cones, Sum Lower Bounds, and Phasor Cancellation

This module develops geometric cone bounds and destructive-interference identities for complex
amplitudes and phasors:

1. **Angular-arc cones (`Complex.InAngularArc`)**:
   A complex number $z \in \mathbb{C}$ lies in the closed angular arc of center angle
   $\alpha \in \mathbb{R}$ and angular width $\Theta \in \mathbb{R}$ (half-angle $\Theta / 2$)
   if $z = r e^{i\varphi}$ for some $r \ge 0$ and $|\varphi - \alpha| \le \Theta / 2$. We establish
   monotonicity in $\Theta$, closure under nonnegative real scaling, phase shifts, conjugation,
   multiplication, and finite products (`Complex.inAngularArc_mul`, `Complex.inAngularArc_prod`),
   together with the rotated half-plane projection equivalence
   $\cos(\Theta / 2) \|z\| \le \mathrm{Re}(e^{-i\alpha} z)$ for $0 \le \Theta \le \pi$
   (`Complex.inAngularArc_iff_re_ge_of_le_pi`, `Complex.inAngularArc_iff_re_ge`).
2. **Cone lower bounds for finite complex sums**:
   When all terms $z_j$ of a finite sum lie in a common angular arc of width $\Theta < \pi$
   (or $\Theta \le \pi$), rotating by $e^{-i\alpha}$ aligns their real projections and yields the
   coherent modulus lower bound
   $$\cos(\Theta / 2) \sum_j \|z_j\| \le \left\| \sum_j z_j \right\|$$
   (`Complex.cos_half_mul_sum_norm_le_norm_sum` and `Finset` form
   `Complex.norm_sum_mem_ge_cos_half_mul_sum_norm`), the angular-margin sine form in terms of
   $\delta = \pi - \Theta$ (`Complex.sin_half_margin_mul_sum_norm_le_norm_sum`), the squared
   probability bound $\cos^2(\Theta / 2) (\sum_j \|z_j\|)^2 \le \|\sum_j z_j\|^2$
   (`Complex.cos_sq_half_mul_sq_sum_norm_le_norm_sum_sq`), and strict positivity when at least one
   term is nonzero (`Complex.norm_sum_pos_of_inAngularArc`).
3. **Phasor cancellation and root-of-unity sums**:
   Exact cancellation $z_1 + z_2 = 0$ for equal-modulus phasors whose phases differ by $\pi$ or
   $(2k + 1)\pi$ (`Complex.add_eq_zero_of_eq_mul_exp_I_of_sub_eq_odd_mul_pi`,
   `Complex.add_eq_zero_of_norm_eq_of_sub_eq_odd_mul_pi`), and vanishing of cyclic root-of-unity
   sums $\sum_{j=0}^{q-1} e^{2\pi i j / q} = 0$ for $q \ge 2$
   (`Complex.sum_exp_two_pi_mul_div_eq_zero`, `Complex.sum_exp_two_pi_mul_int_div_eq_zero`).

## Main declarations

* `Complex.InAngularArc`, `Complex.inAngularArc_def`, `Complex.inAngularArc_zero`,
  `Complex.inAngularArc_mono`, `Complex.inAngularArc_ofReal_mul`,
  `Complex.inAngularArc_exp_I_mul`, `Complex.inAngularArc_neg_I_mul_exp`,
  `Complex.inAngularArc_mul`, `Complex.inAngularArc_prod`,
  `Complex.re_exp_neg_I_mul_ge_of_inAngularArc`, `Complex.inAngularArc_iff_re_ge`.
* `Complex.norm_sum_mem_ge_cos_half_mul_sum_norm`,
  `Complex.cos_half_mul_sum_norm_le_norm_sum`,
  `Complex.sin_half_margin_mul_sum_norm_le_norm_sum`,
  `Complex.cos_sq_half_mul_sq_sum_norm_le_norm_sum_sq`,
  `Complex.norm_sum_pos_of_inAngularArc`.
* `Complex.exp_I_mul_add_exp_I_mul_eq_zero_of_sub_eq_odd_mul_pi`,
  `Complex.add_eq_zero_of_eq_mul_exp_I_of_sub_eq_odd_mul_pi`,
  `Complex.add_eq_zero_of_norm_eq_of_sub_eq_odd_mul_pi`,
  `Complex.sum_exp_two_pi_mul_int_div_eq_zero`,
  `Complex.sum_exp_two_pi_mul_div_eq_zero`.

## References

* Chinonso Onah, Stuart Hadfield, Kristel Michielsen, *Separating Geometry From Interference in
  Constrained Quantum Optimization*, arXiv:2607.13630 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace Complex

section AngularArc

/-- A complex number $z \in \mathbb{C}$ lies in the closed angular arc centered at angle
$\alpha \in \mathbb{R}$ with total angular width $\Theta \in \mathbb{R}$ (half-angle $\Theta / 2$)
if $z = r e^{i\varphi}$ for some $r \ge 0$ and $\varphi \in \mathbb{R}$ satisfying
$|\varphi - \alpha| \le \Theta / 2$. -/
@[expose] def InAngularArc (z : ℂ) (α Θ : ℝ) : Prop :=
  ∃ r ≥ (0 : ℝ), ∃ φ : ℝ, |φ - α| ≤ Θ / 2 ∧ z = (r : ℂ) * exp (I * φ)

/-- Definitional characterization of `Complex.InAngularArc`. -/
theorem inAngularArc_def (z : ℂ) (α Θ : ℝ) :
    InAngularArc z α Θ ↔
      ∃ r ≥ (0 : ℝ), ∃ φ : ℝ, |φ - α| ≤ Θ / 2 ∧ z = (r : ℂ) * exp (I * φ) :=
  Iff.rfl

/-- Any inhabited angular arc has nonnegative angular width $\Theta \ge 0$. -/
lemma nonneg_of_inAngularArc {z : ℂ} {α Θ : ℝ} (hz : InAngularArc z α Θ) : 0 ≤ Θ := by
  obtain ⟨_, _, φ, hφ, _⟩ := hz
  linarith [abs_nonneg (φ - α)]

/-- The origin $0 \in \mathbb{C}$ lies in every angular arc of nonnegative width $\Theta \ge 0$. -/
@[simp]
theorem inAngularArc_zero (α Θ : ℝ) (hΘ : 0 ≤ Θ) : InAngularArc 0 α Θ :=
  ⟨0, le_rfl, α, by simpa using div_nonneg hΘ zero_le_two, by simp⟩

/-- The unit $1 \in \mathbb{C}$ lies in the degenerate zero-width arc centered at $0$. -/
theorem inAngularArc_one : InAngularArc 1 0 0 :=
  ⟨1, zero_le_one, 0, by simp, by simp⟩

/-- Monotonicity of `InAngularArc` in the angular width $\Theta$. -/
theorem inAngularArc_mono {z : ℂ} {α Θ₁ Θ₂ : ℝ} (h : Θ₁ ≤ Θ₂) :
    InAngularArc z α Θ₁ → InAngularArc z α Θ₂ := by
  rintro ⟨r, hr, φ, hφ, rfl⟩
  exact ⟨r, hr, φ, le_trans hφ (by linarith), rfl⟩

/-- Closure of `InAngularArc` under multiplication by a nonnegative real scalar $c \ge 0$. -/
theorem inAngularArc_ofReal_mul {z : ℂ} {c α Θ : ℝ} (hc : 0 ≤ c) :
    InAngularArc z α Θ → InAngularArc ((c : ℂ) * z) α Θ := by
  rintro ⟨r, hr, φ, hφ, rfl⟩
  refine ⟨c * r, mul_nonneg hc hr, φ, hφ, ?_⟩
  push_cast
  ring

/-- Every unit phasor $e^{i\varphi}$ with $|\varphi - \alpha| \le \Theta / 2$ lies in the
angular arc centered at $\alpha$ of width $\Theta$. -/
theorem inAngularArc_exp_I_mul {φ α Θ : ℝ} (h : |φ - α| ≤ Θ / 2) :
    InAngularArc (exp (I * φ)) α Θ :=
  ⟨1, zero_le_one, φ, h, by simp⟩

/-- The center ray $e^{i\alpha}$ lies in every angular arc centered at $\alpha$ of width
$\Theta \ge 0$. -/
theorem inAngularArc_self (α Θ : ℝ) (hΘ : 0 ≤ Θ) : InAngularArc (exp (I * α)) α Θ :=
  inAngularArc_exp_I_mul (by simpa using div_nonneg hΘ zero_le_two)

/-- For $a \le \varphi \le b$, the conjugate phasor $e^{-i\varphi}$ lies in the angular arc
centered at $-(a + b) / 2$ of width $b - a$. -/
theorem inAngularArc_neg_I_mul_exp {φ a b : ℝ} (ha : a ≤ φ) (hb : φ ≤ b) :
    InAngularArc (exp (-I * φ)) (-(a + b) / 2) (b - a) := by
  have hexp : exp (-I * (φ : ℂ)) = exp (I * ((-φ : ℝ) : ℂ)) := by
    congr 1
    push_cast
    ring
  rw [hexp]
  refine inAngularArc_exp_I_mul ?_
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Shifting the center angle $\alpha$ by an integer multiple of $2\pi$ preserves `InAngularArc`. -/
theorem inAngularArc_add_two_pi_mul_int {z : ℂ} {α Θ : ℝ} (k : ℤ) :
    InAngularArc z (α + k * (2 * Real.pi)) Θ ↔ InAngularArc z α Θ := by
  constructor
  · rintro ⟨r, hr, φ, hφ, rfl⟩
    refine ⟨r, hr, φ - k * (2 * Real.pi), ?_, ?_⟩
    · convert hφ using 2
      ring
    · congr 1
      have harg : I * ((φ - k * (2 * Real.pi) : ℝ) : ℂ) =
          I * (φ : ℂ) - (k : ℂ) * (2 * Real.pi * I) := by
        push_cast
        ring
      rw [harg, exp_sub, exp_int_mul_two_pi_mul_I, div_one]
  · rintro ⟨r, hr, φ, hφ, rfl⟩
    refine ⟨r, hr, φ + k * (2 * Real.pi), ?_, ?_⟩
    · convert hφ using 2
      ring
    · congr 1
      have harg : I * ((φ + k * (2 * Real.pi) : ℝ) : ℂ) =
          I * (φ : ℂ) + (k : ℂ) * (2 * Real.pi * I) := by
        push_cast
        ring
      rw [harg, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- Complex conjugation reflects the center angle $\alpha \mapsto -\alpha$ of an angular arc. -/
theorem inAngularArc_conj {z : ℂ} {α Θ : ℝ} :
    InAngularArc (starRingEnd ℂ z) (-α) Θ ↔ InAngularArc z α Θ := by
  have hfwd : ∀ (w : ℂ) (β : ℝ), InAngularArc w β Θ → InAngularArc (starRingEnd ℂ w) (-β) Θ := by
    rintro w β ⟨r, hr, φ, hφ, rfl⟩
    refine ⟨r, hr, -φ, ?_, ?_⟩
    · rw [show (-φ : ℝ) - -β = -(φ - β) by ring, abs_neg]
      exact hφ
    · rw [map_mul, conj_ofReal, ← exp_conj]
      congr 2
      simp [mul_comm]
  refine ⟨fun h ↦ ?_, hfwd z α⟩
  simpa using hfwd (starRingEnd ℂ z) (-α) h

/-- Multiplicative composition of angular arcs: if $z_1$ lies in the arc $(\alpha_1, \Theta_1)$
and $z_2$ lies in $(\alpha_2, \Theta_2)$, then $z_1 z_2$ lies in $(\alpha_1 + \alpha_2,
\Theta_1 + \Theta_2)$. -/
theorem inAngularArc_mul {z₁ z₂ : ℂ} {α₁ α₂ Θ₁ Θ₂ : ℝ} :
    InAngularArc z₁ α₁ Θ₁ → InAngularArc z₂ α₂ Θ₂ →
      InAngularArc (z₁ * z₂) (α₁ + α₂) (Θ₁ + Θ₂) := by
  rintro ⟨r₁, hr₁, φ₁, hφ₁, rfl⟩ ⟨r₂, hr₂, φ₂, hφ₂, rfl⟩
  refine ⟨r₁ * r₂, mul_nonneg hr₁ hr₂, φ₁ + φ₂, ?_, ?_⟩
  · calc |(φ₁ + φ₂) - (α₁ + α₂)|
        = |(φ₁ - α₁) + (φ₂ - α₂)| := by ring_nf
      _ ≤ |φ₁ - α₁| + |φ₂ - α₂| := abs_add_le _ _
      _ ≤ Θ₁ / 2 + Θ₂ / 2 := add_le_add hφ₁ hφ₂
      _ = (Θ₁ + Θ₂) / 2 := by ring
  · have hexp : I * ((φ₁ + φ₂ : ℝ) : ℂ) = I * (φ₁ : ℂ) + I * (φ₂ : ℂ) := by
      push_cast
      ring
    rw [hexp, exp_add]
    push_cast
    ring

/-- Finite-product composition of angular arcs over a `Finset`: if $z_i$ lies in
$(\alpha_i, \Theta_i)$ for every $i \in s$, then $\prod_{i \in s} z_i$ lies in
$(\sum_{i \in s} \alpha_i, \sum_{i \in s} \Theta_i)$. -/
theorem inAngularArc_prod {ι : Type*} (s : Finset ι) (z : ι → ℂ) (α Θ : ι → ℝ) :
    (∀ i ∈ s, InAngularArc (z i) (α i) (Θ i)) →
      InAngularArc (∏ i ∈ s, z i) (∑ i ∈ s, α i) (∑ i ∈ s, Θ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simpa using inAngularArc_one
  | @insert a s ha ih =>
    intro hz
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact inAngularArc_mul (hz a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hz i (Finset.mem_insert_of_mem hi))

/-- Natural-number powers scale both center angle and angular width by the exponent $n$. -/
theorem inAngularArc_pow {z : ℂ} {α Θ : ℝ} (n : ℕ) :
    InAngularArc z α Θ → InAngularArc (z ^ n) (n * α) (n * Θ) := by
  intro hz
  simpa [nsmul_eq_mul] using
    inAngularArc_prod (Finset.range n) (fun _ ↦ z) (fun _ ↦ α) (fun _ ↦ Θ) (fun _ _ ↦ hz)

private lemma norm_exp_ofReal_mul_I' (t : ℝ) : ‖exp (I * (t : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact norm_exp_ofReal_mul_I t

private lemma norm_exp_neg_I_mul (t : ℝ) : ‖exp (-I * (t : ℂ))‖ = 1 := by
  have h : -I * (t : ℂ) = ((-t : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h]
  exact norm_exp_ofReal_mul_I (-t)

/-- Rotated half-plane projection lower bound for elements of an angular arc of width
$0 \le \Theta \le \pi$: $\cos(\Theta / 2) \|z\| \le \mathrm{Re}(e^{-i\alpha} z)$. -/
theorem re_exp_neg_I_mul_ge_of_inAngularArc {z : ℂ} {α Θ : ℝ}
    (hΘ0 : 0 ≤ Θ) (hΘpi : Θ ≤ Real.pi) (hz : InAngularArc z α Θ) :
    Real.cos (Θ / 2) * ‖z‖ ≤ (exp (-I * α) * z).re := by
  obtain ⟨r, hr, φ, hφ, rfl⟩ := hz
  have hhalf_nonneg : 0 ≤ Θ / 2 := div_nonneg hΘ0 zero_le_two
  have hhalf_le_pi : Θ / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hnorm : ‖(r : ℂ) * exp (I * (φ : ℂ))‖ = r := by
    rw [norm_mul, norm_exp_ofReal_mul_I', mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have hrot : exp (-I * (α : ℂ)) * ((r : ℂ) * exp (I * (φ : ℂ))) =
      (r : ℂ) * exp (((φ - α : ℝ) : ℂ) * I) := by
    have hexp : -I * (α : ℂ) + I * (φ : ℂ) = ((φ - α : ℝ) : ℂ) * I := by
      push_cast
      ring
    calc exp (-I * (α : ℂ)) * ((r : ℂ) * exp (I * (φ : ℂ)))
        = (r : ℂ) * (exp (-I * (α : ℂ)) * exp (I * (φ : ℂ))) := by ring
      _ = (r : ℂ) * exp (-I * (α : ℂ) + I * (φ : ℂ)) := by rw [← exp_add]
      _ = (r : ℂ) * exp (((φ - α : ℝ) : ℂ) * I) := by rw [hexp]
  rw [hnorm, hrot, re_ofReal_mul, exp_ofReal_mul_I_re, mul_comm (Real.cos (Θ / 2)) r]
  refine mul_le_mul_of_nonneg_left ?_ hr
  rw [← Real.cos_abs (φ - α)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hhalf_le_pi
    (by linarith [hhalf_nonneg])

/-- Exact equivalence between membership in an angular arc of width $0 \le \Theta \le \pi$ and
the rotated half-plane projection inequality
$\cos(\Theta / 2) \|z\| \le \mathrm{Re}(e^{-i\alpha} z)$. -/
theorem inAngularArc_iff_re_ge_of_le_pi {z : ℂ} {α Θ : ℝ}
    (hΘ0 : 0 ≤ Θ) (hΘpi : Θ ≤ Real.pi) :
    InAngularArc z α Θ ↔ Real.cos (Θ / 2) * ‖z‖ ≤ (exp (-I * α) * z).re := by
  refine ⟨re_exp_neg_I_mul_ge_of_inAngularArc hΘ0 hΘpi, fun hre ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0
    exact inAngularArc_zero α Θ hΘ0
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let w : ℂ := exp (-I * α) * z
    have hnw : ‖w‖ = ‖z‖ := by
      dsimp [w]
      rw [norm_mul, norm_exp_neg_I_mul, one_mul]
    have hw_re : w.re = Real.cos w.arg * ‖z‖ := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I w]
      rw [re_ofReal_mul, exp_ofReal_mul_I_re, hnw, mul_comm]
    have hcos : Real.cos (Θ / 2) ≤ Real.cos w.arg := by
      have hre' : Real.cos (Θ / 2) * ‖z‖ ≤ Real.cos w.arg * ‖z‖ := by
        rw [← hw_re]
        exact hre
      exact le_of_mul_le_mul_right hre' hnorm_pos
    have hmem_half : Θ / 2 ∈ Set.Icc 0 Real.pi :=
      ⟨div_nonneg hΘ0 zero_le_two, by linarith [Real.pi_pos]⟩
    have hmem_arg : |w.arg| ∈ Set.Icc 0 Real.pi :=
      ⟨abs_nonneg _, abs_le.mpr ⟨(neg_pi_lt_arg w).le, arg_le_pi w⟩⟩
    have harg_le : |w.arg| ≤ Θ / 2 := by
      by_contra hlt
      push Not at hlt
      have hstrict := Real.strictAntiOn_cos hmem_half hmem_arg hlt
      rw [Real.cos_abs] at hstrict
      exact hstrict.not_ge hcos
    refine ⟨‖z‖, norm_nonneg z, α + w.arg, by simpa using harg_le, ?_⟩
    have hcancel : I * (α : ℂ) + -I * (α : ℂ) = 0 := by ring
    have hexp : I * ((α + w.arg : ℝ) : ℂ) = I * (α : ℂ) + (w.arg : ℂ) * I := by
      push_cast
      ring
    calc z = (exp (I * (α : ℂ)) * exp (-I * (α : ℂ))) * z := by
          rw [← exp_add, hcancel, exp_zero, one_mul]
      _ = exp (I * (α : ℂ)) * w := by
          dsimp [w]
          ring
      _ = exp (I * (α : ℂ)) * ((‖w‖ : ℂ) * exp ((w.arg : ℂ) * I)) := by
          rw [norm_mul_exp_arg_mul_I]
      _ = (‖z‖ : ℂ) * exp (I * ((α + w.arg : ℝ) : ℂ)) := by
          rw [hnw, hexp, exp_add]
          ring

/-- Exact equivalence between membership in an acute angular arc ($0 \le \Theta < \pi$) and
the rotated half-plane projection inequality
$\cos(\Theta / 2) \|z\| \le \mathrm{Re}(e^{-i\alpha} z)$. -/
theorem inAngularArc_iff_re_ge {z : ℂ} {α Θ : ℝ}
    (hΘ0 : 0 ≤ Θ) (hΘpi : Θ < Real.pi) :
    InAngularArc z α Θ ↔ Real.cos (Θ / 2) * ‖z‖ ≤ (exp (-I * α) * z).re :=
  inAngularArc_iff_re_ge_of_le_pi hΘ0 hΘpi.le

/-- Semicircular ($\Theta = \pi$) angular arcs coincide with rotated closed right half-planes
$\mathrm{Re}(e^{-i\alpha} z) \ge 0$. -/
theorem inAngularArc_pi_iff_re_nonneg (z : ℂ) (α : ℝ) :
    InAngularArc z α Real.pi ↔ 0 ≤ (exp (-I * α) * z).re := by
  simpa using inAngularArc_iff_re_ge_of_le_pi Real.pi_pos.le le_rfl

end AngularArc

section ConeSumBounds

/-- Coherent cone lower bound over a `Finset` for $0 \le \Theta \le \pi$:
if every $z_j$ ($j \in s$) lies in the angular arc $(\alpha, \Theta)$, then
$\cos(\Theta / 2) \sum_{j \in s} \|z_j\| \le \left\| \sum_{j \in s} z_j \right\|$. -/
theorem norm_sum_mem_ge_cos_half_mul_sum_norm_of_le_pi {ι : Type*} (s : Finset ι)
    (z : ι → ℂ) {α Θ : ℝ} (hΘ0 : 0 ≤ Θ) (hΘpi : Θ ≤ Real.pi)
    (hz : ∀ j ∈ s, InAngularArc (z j) α Θ) :
    Real.cos (Θ / 2) * ∑ j ∈ s, ‖z j‖ ≤ ‖∑ j ∈ s, z j‖ := by
  let u : ℂ := exp (-I * α)
  have hu_norm : ‖u‖ = 1 := norm_exp_neg_I_mul α
  have hsum_eq : ‖∑ j ∈ s, z j‖ = ‖∑ j ∈ s, u * z j‖ := by
    rw [← Finset.mul_sum, norm_mul, hu_norm, one_mul]
  rw [hsum_eq, Finset.mul_sum]
  calc ∑ j ∈ s, Real.cos (Θ / 2) * ‖z j‖
      ≤ ∑ j ∈ s, (u * z j).re :=
        Finset.sum_le_sum fun j hj ↦
          re_exp_neg_I_mul_ge_of_inAngularArc hΘ0 hΘpi (hz j hj)
    _ = (∑ j ∈ s, u * z j).re := by rw [re_sum]
    _ ≤ ‖∑ j ∈ s, u * z j‖ := re_le_norm _

/-- Coherent cone lower bound over a `Finset` for $0 \le \Theta < \pi$:
if every $z_j$ ($j \in s$) lies in the angular arc $(\alpha, \Theta)$, then
$\cos(\Theta / 2) \sum_{j \in s} \|z_j\| \le \left\| \sum_{j \in s} z_j \right\|$. -/
theorem norm_sum_mem_ge_cos_half_mul_sum_norm {ι : Type*} (s : Finset ι)
    (z : ι → ℂ) {α Θ : ℝ} (hΘ0 : 0 ≤ Θ) (hΘpi : Θ < Real.pi)
    (hz : ∀ j ∈ s, InAngularArc (z j) α Θ) :
    Real.cos (Θ / 2) * ∑ j ∈ s, ‖z j‖ ≤ ‖∑ j ∈ s, z j‖ :=
  norm_sum_mem_ge_cos_half_mul_sum_norm_of_le_pi s z hΘ0 hΘpi.le hz

/-- Coherent cone lower bound over a finite index type `[Fintype ι]` for $0 \le \Theta \le \pi$:
$\cos(\Theta / 2) \sum_j \|z_j\| \le \left\| \sum_j z_j \right\|$. -/
theorem norm_sum_ge_cos_half_mul_sum_norm_of_le_pi {ι : Type*} [Fintype ι]
    (z : ι → ℂ) {α Θ : ℝ} (hΘ0 : 0 ≤ Θ) (hΘpi : Θ ≤ Real.pi)
    (hz : ∀ j, InAngularArc (z j) α Θ) :
    Real.cos (Θ / 2) * ∑ j, ‖z j‖ ≤ ‖∑ j, z j‖ :=
  norm_sum_mem_ge_cos_half_mul_sum_norm_of_le_pi Finset.univ z hΘ0 hΘpi fun j _ ↦ hz j

/-- Coherent cone lower bound over a finite index type `[Fintype ι]` for $0 \le \Theta < \pi$:
$\cos(\Theta / 2) \sum_j \|z_j\| \le \left\| \sum_j z_j \right\|$. -/
theorem cos_half_mul_sum_norm_le_norm_sum {ι : Type*} [Fintype ι]
    (z : ι → ℂ) {α Θ : ℝ} (hΘ0 : 0 ≤ Θ) (hΘpi : Θ < Real.pi)
    (hz : ∀ j, InAngularArc (z j) α Θ) :
    Real.cos (Θ / 2) * ∑ j, ‖z j‖ ≤ ‖∑ j, z j‖ :=
  norm_sum_mem_ge_cos_half_mul_sum_norm Finset.univ z hΘ0 hΘpi fun j _ ↦ hz j

private lemma cos_half_eq_sin_half_margin (Θ : ℝ) :
    Real.cos (Θ / 2) = Real.sin ((Real.pi - Θ) / 2) := by
  have h : (Real.pi - Θ) / 2 = Real.pi / 2 - Θ / 2 := by ring
  rw [h, Real.sin_pi_div_two_sub]

/-- Angular-margin sine form of the coherent cone lower bound over a `Finset`:
with angular margin $\delta = \pi - \Theta > 0$,
$\sin((\pi - \Theta) / 2) \sum_{j \in s} \|z_j\| \le \left\| \sum_{j \in s} z_j \right\|$. -/
theorem sin_half_margin_mul_sum_norm_mem_le_norm_sum {ι : Type*} (s : Finset ι)
    (z : ι → ℂ) {α Θ : ℝ} (hΘ0 : 0 ≤ Θ) (hΘpi : Θ < Real.pi)
    (hz : ∀ j ∈ s, InAngularArc (z j) α Θ) :
    Real.sin ((Real.pi - Θ) / 2) * ∑ j ∈ s, ‖z j‖ ≤ ‖∑ j ∈ s, z j‖ := by
  rw [← cos_half_eq_sin_half_margin]
  exact norm_sum_mem_ge_cos_half_mul_sum_norm s z hΘ0 hΘpi hz

/-- Angular-margin sine form of the coherent cone lower bound over `[Fintype ι]`:
with angular margin $\delta = \pi - \Theta > 0$,
$\sin((\pi - \Theta) / 2) \sum_j \|z_j\| \le \left\| \sum_j z_j \right\|$. -/
theorem sin_half_margin_mul_sum_norm_le_norm_sum {ι : Type*} [Fintype ι]
    (z : ι → ℂ) {α Θ : ℝ} (hΘ0 : 0 ≤ Θ) (hΘpi : Θ < Real.pi)
    (hz : ∀ j, InAngularArc (z j) α Θ) :
    Real.sin ((Real.pi - Θ) / 2) * ∑ j, ‖z j‖ ≤ ‖∑ j, z j‖ :=
  sin_half_margin_mul_sum_norm_mem_le_norm_sum Finset.univ z hΘ0 hΘpi fun j _ ↦ hz j

/-- Squared probability lower bound over a `Finset` for amplitudes in an angular arc of
width $0 \le \Theta < \pi$:
$\cos^2(\Theta / 2) (\sum_{j \in s} \|z_j\|)^2 \le \| \sum_{j \in s} z_j \|^2$. -/
theorem cos_sq_half_mul_sq_sum_norm_mem_le_norm_sum_sq {ι : Type*} (s : Finset ι)
    (z : ι → ℂ) {α Θ : ℝ} (hΘ0 : 0 ≤ Θ) (hΘpi : Θ < Real.pi)
    (hz : ∀ j ∈ s, InAngularArc (z j) α Θ) :
    Real.cos (Θ / 2) ^ 2 * (∑ j ∈ s, ‖z j‖) ^ 2 ≤ ‖∑ j ∈ s, z j‖ ^ 2 := by
  have hcos_nonneg : 0 ≤ Real.cos (Θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsum_nonneg : 0 ≤ ∑ j ∈ s, ‖z j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hlin := norm_sum_mem_ge_cos_half_mul_sum_norm s z hΘ0 hΘpi hz
  have hsq := pow_le_pow_left₀ (mul_nonneg hcos_nonneg hsum_nonneg) hlin 2
  simpa [mul_pow] using hsq

/-- Squared probability lower bound over `[Fintype ι]` for amplitudes in an angular arc of width
$0 \le \Theta < \pi$:
$\cos^2(\Theta / 2) \left(\sum_j \|z_j\|\right)^2 \le \left\| \sum_j z_j \right\|^2$. -/
theorem cos_sq_half_mul_sq_sum_norm_le_norm_sum_sq {ι : Type*} [Fintype ι]
    (z : ι → ℂ) {α Θ : ℝ} (hΘ0 : 0 ≤ Θ) (hΘpi : Θ < Real.pi)
    (hz : ∀ j, InAngularArc (z j) α Θ) :
    Real.cos (Θ / 2) ^ 2 * (∑ j, ‖z j‖) ^ 2 ≤ ‖∑ j, z j‖ ^ 2 :=
  cos_sq_half_mul_sq_sum_norm_mem_le_norm_sum_sq Finset.univ z hΘ0 hΘpi fun j _ ↦ hz j

/-- Angular-margin sine squared probability lower bound over `[Fintype ι]`:
$\sin^2((\pi - \Theta) / 2) \left(\sum_j \|z_j\|\right)^2 \le \left\| \sum_j z_j \right\|^2$. -/
theorem sin_sq_half_margin_mul_sq_sum_norm_le_norm_sum_sq {ι : Type*} [Fintype ι]
    (z : ι → ℂ) {α Θ : ℝ} (hΘ0 : 0 ≤ Θ) (hΘpi : Θ < Real.pi)
    (hz : ∀ j, InAngularArc (z j) α Θ) :
    Real.sin ((Real.pi - Θ) / 2) ^ 2 * (∑ j, ‖z j‖) ^ 2 ≤ ‖∑ j, z j‖ ^ 2 := by
  rw [← cos_half_eq_sin_half_margin]
  exact cos_sq_half_mul_sq_sum_norm_le_norm_sum_sq z hΘ0 hΘpi hz

/-- Non-vanishing of finite sums in an acute angular arc ($0 \le \Theta < \pi$) when at least one
summand is nonzero. -/
theorem norm_sum_pos_of_inAngularArc {ι : Type*} [Fintype ι]
    (z : ι → ℂ) {α Θ : ℝ} (hΘ0 : 0 ≤ Θ) (hΘpi : Θ < Real.pi)
    (hz : ∀ j, InAngularArc (z j) α Θ) (hne : ∃ j, z j ≠ 0) :
    0 < ‖∑ j, z j‖ := by
  obtain ⟨j₀, hj₀⟩ := hne
  have hcos_pos : 0 < Real.cos (Θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsum_pos : 0 < ∑ j, ‖z j‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hj₀)
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (z j)) (Finset.mem_univ j₀))
  exact lt_of_lt_of_le (mul_pos hcos_pos hsum_pos)
    (cos_half_mul_sum_norm_le_norm_sum z hΘ0 hΘpi hz)

end ConeSumBounds

section PhasorCancellation

/-- Two unit phasors whose phases differ by an odd integer multiple of $\pi$,
$\varphi_1 - \varphi_2 = (2k + 1)\pi$, cancel destructively:
$e^{i\varphi_1} + e^{i\varphi_2} = 0$. -/
theorem exp_I_mul_add_exp_I_mul_eq_zero_of_sub_eq_odd_mul_pi {φ₁ φ₂ : ℝ}
    (h : ∃ k : ℤ, φ₁ - φ₂ = (2 * k + 1) * Real.pi) :
    exp (I * φ₁) + exp (I * φ₂) = 0 := by
  obtain ⟨k, hk⟩ := h
  have hφ₁ : φ₁ = φ₂ + (2 * (k : ℝ) + 1) * Real.pi := by linarith
  have hexp : I * (φ₁ : ℂ) =
      (I * (φ₂ : ℂ) + (k : ℂ) * (2 * Real.pi * I)) + Real.pi * I := by
    rw [hφ₁]
    push_cast
    ring
  rw [hexp, exp_add, exp_add, exp_int_mul_two_pi_mul_I, exp_pi_mul_I]
  ring

/-- Antipodal unit phasors with $\varphi_1 - \varphi_2 = \pi$ cancel destructively:
$e^{i\varphi_1} + e^{i\varphi_2} = 0$. -/
theorem exp_I_mul_add_exp_I_mul_eq_zero_of_sub_eq_pi {φ₁ φ₂ : ℝ}
    (h : φ₁ - φ₂ = Real.pi) :
    exp (I * φ₁) + exp (I * φ₂) = 0 :=
  exp_I_mul_add_exp_I_mul_eq_zero_of_sub_eq_odd_mul_pi ⟨0, by simpa using h⟩

/-- Pairwise phasor cancellation for common-amplitude complex numbers $z_1 = r e^{i\varphi_1}$
and $z_2 = r e^{i\varphi_2}$ whose phases differ by an odd multiple of $\pi$. -/
theorem add_eq_zero_of_eq_mul_exp_I_of_sub_eq_odd_mul_pi {z₁ z₂ r : ℂ} {φ₁ φ₂ : ℝ}
    (hz₁ : z₁ = r * exp (I * φ₁)) (hz₂ : z₂ = r * exp (I * φ₂))
    (hφ : ∃ k : ℤ, φ₁ - φ₂ = (2 * k + 1) * Real.pi) :
    z₁ + z₂ = 0 := by
  rw [hz₁, hz₂, ← mul_add, exp_I_mul_add_exp_I_mul_eq_zero_of_sub_eq_odd_mul_pi hφ, mul_zero]

/-- Pairwise phasor cancellation for common-amplitude complex numbers $z_1 = r e^{i\varphi_1}$
and $z_2 = r e^{i\varphi_2}$ with $\varphi_1 - \varphi_2 = \pi$. -/
theorem add_eq_zero_of_eq_mul_exp_I_of_sub_eq_pi {z₁ z₂ r : ℂ} {φ₁ φ₂ : ℝ}
    (hz₁ : z₁ = r * exp (I * φ₁)) (hz₂ : z₂ = r * exp (I * φ₂))
    (hφ : φ₁ - φ₂ = Real.pi) :
    z₁ + z₂ = 0 :=
  add_eq_zero_of_eq_mul_exp_I_of_sub_eq_odd_mul_pi hz₁ hz₂ ⟨0, by simpa using hφ⟩

/-- Pairwise phasor cancellation for equal-modulus complex numbers $z_1 = r_1 e^{i\varphi_1}$
and $z_2 = r_2 e^{i\varphi_2}$ ($r_1, r_2 \ge 0$, $\|z_1\| = \|z_2\|$) whose phases differ by an
odd multiple of $\pi$. -/
theorem add_eq_zero_of_norm_eq_of_sub_eq_odd_mul_pi {z₁ z₂ : ℂ} {r₁ r₂ φ₁ φ₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hnorm : ‖z₁‖ = ‖z₂‖)
    (hz₁ : z₁ = (r₁ : ℂ) * exp (I * φ₁)) (hz₂ : z₂ = (r₂ : ℂ) * exp (I * φ₂))
    (hφ : ∃ k : ℤ, φ₁ - φ₂ = (2 * k + 1) * Real.pi) :
    z₁ + z₂ = 0 := by
  have hr_eq : r₁ = r₂ := by
    have h1 : ‖z₁‖ = r₁ := by
      rw [hz₁, norm_mul, norm_exp_ofReal_mul_I', mul_one, norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr₁]
    have h2 : ‖z₂‖ = r₂ := by
      rw [hz₂, norm_mul, norm_exp_ofReal_mul_I', mul_one, norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr₂]
    linarith
  subst hr_eq
  exact add_eq_zero_of_eq_mul_exp_I_of_sub_eq_odd_mul_pi hz₁ hz₂ hφ

/-- Pairwise phasor cancellation for equal-modulus complex numbers $z_1 = r_1 e^{i\varphi_1}$
and $z_2 = r_2 e^{i\varphi_2}$ ($r_1, r_2 \ge 0$, $\|z_1\| = \|z_2\|$) with
$\varphi_1 - \varphi_2 = \pi$. -/
theorem add_eq_zero_of_norm_eq_of_sub_eq_pi {z₁ z₂ : ℂ} {r₁ r₂ φ₁ φ₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hnorm : ‖z₁‖ = ‖z₂‖)
    (hz₁ : z₁ = (r₁ : ℂ) * exp (I * φ₁)) (hz₂ : z₂ = (r₂ : ℂ) * exp (I * φ₂))
    (hφ : φ₁ - φ₂ = Real.pi) :
    z₁ + z₂ = 0 :=
  add_eq_zero_of_norm_eq_of_sub_eq_odd_mul_pi hr₁ hr₂ hnorm hz₁ hz₂ ⟨0, by simpa using hφ⟩

/-- Pairwise phasor cancellation for equal-modulus complex numbers written in polar form
$z_1 = \|z_1\| e^{i\varphi_1}$ and $z_2 = \|z_2\| e^{i\varphi_2}$ ($\|z_1\| = \|z_2\|$) whose
phases differ by an odd multiple of $\pi$. -/
theorem add_eq_zero_of_norm_eq_of_eq_norm_mul_exp_I_of_sub_eq_odd_mul_pi
    {z₁ z₂ : ℂ} {φ₁ φ₂ : ℝ} (hnorm : ‖z₁‖ = ‖z₂‖)
    (hz₁ : z₁ = (‖z₁‖ : ℂ) * exp (I * φ₁))
    (hz₂ : z₂ = (‖z₂‖ : ℂ) * exp (I * φ₂))
    (hφ : ∃ k : ℤ, φ₁ - φ₂ = (2 * k + 1) * Real.pi) :
    z₁ + z₂ = 0 :=
  add_eq_zero_of_norm_eq_of_sub_eq_odd_mul_pi
    (norm_nonneg z₁) (norm_nonneg z₂) hnorm hz₁ hz₂ hφ

/-- Pairwise phasor cancellation for equal-modulus complex numbers written in polar form
$z_1 = \|z_1\| e^{i\varphi_1}$ and $z_2 = \|z_2\| e^{i\varphi_2}$ ($\|z_1\| = \|z_2\|$) with
$\varphi_1 - \varphi_2 = \pi$. -/
theorem add_eq_zero_of_norm_eq_of_eq_norm_mul_exp_I_of_sub_eq_pi
    {z₁ z₂ : ℂ} {φ₁ φ₂ : ℝ} (hnorm : ‖z₁‖ = ‖z₂‖)
    (hz₁ : z₁ = (‖z₁‖ : ℂ) * exp (I * φ₁))
    (hz₂ : z₂ = (‖z₂‖ : ℂ) * exp (I * φ₂))
    (hφ : φ₁ - φ₂ = Real.pi) :
    z₁ + z₂ = 0 :=
  add_eq_zero_of_norm_eq_of_eq_norm_mul_exp_I_of_sub_eq_odd_mul_pi
    hnorm hz₁ hz₂ ⟨0, by simpa using hφ⟩

/-- Cyclic root-of-unity sum cancellation for any non-trivial harmonic $m \in \mathbb{Z}$ with
$q \nmid m$ ($q \ge 2$):
$\sum_{j=0}^{q-1} \exp(2\pi i m j / q) = 0$. -/
theorem sum_exp_two_pi_mul_int_div_eq_zero {q : ℕ} (hq : 2 ≤ q) {m : ℤ}
    (hm : ¬ (q : ℤ) ∣ m) :
    ∑ j : Fin q, exp (2 * Real.pi * I * (m : ℂ) * (j : ℂ) / q) = 0 := by
  let ζ : ℂ := exp (2 * Real.pi * I * (m : ℂ) / (q : ℂ))
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ j : Fin q,
      exp (2 * Real.pi * I * (m : ℂ) * (j : ℂ) / (q : ℂ)) = ζ ^ (j : ℕ) := by
    intro j
    dsimp [ζ]
    rw [← exp_natCast_mul]
    congr 1
    ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range]
  have hpow : ζ ^ q = 1 := by
    dsimp [ζ]
    rw [← exp_natCast_mul]
    have harg : (q : ℂ) * (2 * Real.pi * I * (m : ℂ) / (q : ℂ)) =
        (m : ℂ) * (2 * Real.pi * I) := by
      field_simp [hq_ne]
    rw [harg, exp_int_mul_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    have hre1 : ζ.re = 1 := by rw [h1, one_re]
    have hζ_eq : ζ = exp (((2 * Real.pi * (m : ℝ) / (q : ℝ) : ℝ) : ℂ) * I) := by
      dsimp [ζ]
      congr 1
      push_cast
      ring
    rw [hζ_eq, exp_ofReal_mul_I_re, Real.cos_eq_one_iff] at hre1
    obtain ⟨k, hk⟩ := hre1
    have hq_real_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    have hmulR : (k : ℝ) * (q : ℝ) = (m : ℝ) := by
      have hk' : ((k : ℝ) * (q : ℝ)) * (2 * Real.pi) = (m : ℝ) * (2 * Real.pi) := by
        have hk'' : ((k : ℝ) * (2 * Real.pi)) * (q : ℝ) =
            (2 * Real.pi * (m : ℝ) / (q : ℝ)) * (q : ℝ) :=
          congr_arg (· * (q : ℝ)) hk
        rw [div_mul_cancel₀ _ hq_real_ne] at hk''
        linarith
      exact mul_right_cancel₀ h2pi_ne hk'
    have hmulZ : k * (q : ℤ) = m := by
      exact_mod_cast hmulR
    exact hm ⟨k, by rw [← hmulZ, mul_comm]⟩
  have hgeom : (ζ - 1) * ∑ j ∈ Finset.range q, ζ ^ j = 0 := by
    rw [mul_geom_sum, hpow, sub_self]
  exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)

/-- Root-of-unity sum cancellation for any integer $q \ge 2$:
$\sum_{j=0}^{q-1} \exp(2\pi i j / q) = 0$. -/
theorem sum_exp_two_pi_mul_div_eq_zero {q : ℕ} (hq : 2 ≤ q) :
    ∑ j : Fin q, exp (2 * Real.pi * I * (j : ℂ) / q) = 0 := by
  have hm : ¬ (q : ℤ) ∣ (1 : ℤ) := by
    rintro ⟨k, hk⟩
    have hq1 : (q : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by omega) hk.symm
    omega
  simpa using sum_exp_two_pi_mul_int_div_eq_zero hq hm

end PhasorCancellation

end Complex
