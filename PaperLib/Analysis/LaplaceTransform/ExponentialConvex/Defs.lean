module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Exponentially Convex Functions on $(0, \infty)$ and Two-Sided Laplace Transforms

This module introduces complex- and real-valued exponentially convex functions on the open positive
half-line $(0, \infty)$, establishes their Hermitian reality, nonnegativity, midpoint logarithmic
convexity, zero-propagation, and convex-cone closure, and defines complex two-sided Laplace
transforms together with representing locally finite Borel measures on $\mathbb{R}$, proving that
every function represented by a two-sided Laplace measure is continuous and exponentially convex on
$(0, \infty)$.

## Main declarations

- `IsExponentiallyConvexOnIoi`, `IsRealExponentiallyConvexOnIoi`,
  `isExponentiallyConvexOnIoi_ofReal_iff`,
  `IsExponentiallyConvexOnIoi.sq_re_midpoint_le`,
  `IsExponentiallyConvexOnIoi.eq_zero_of_re_eq_zero`: discrete exponential convexity on
  $(0, \infty)$, equivalence with real exponential convexity, midpoint Cauchy–Schwarz inequality,
  and global vanishing from a single zero.
- `complexTwoSidedLaplace`, `IsTwoSidedLaplaceRepresentingMeasure`,
  `IsRealTwoSidedLaplaceRepresentingMeasure`,
  `continuousOn_Ioi_of_eq_twoSidedLaplace`,
  `isExponentiallyConvexOnIoi_of_eq_twoSidedLaplace`: complex two-sided Laplace transform,
  representing locally finite Borel measures on $\mathbb{R}$, and continuity and exponential
  convexity of represented functions.

## References

* João Fontinha, Jorge Buescu, Jaouen Ramalho, *Laplace measure transitions and ghosts for
  meromorphic functions*, arXiv:2604.04162 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

section DiscreteExponentialConvexity

open Set

/-- A complex-valued function $f : \mathbb{R} \to \mathbb{C}$ is *exponentially convex* on
$(0, \infty)$ if for every $N \in \mathbb{N}$, every tuple $t : \mathrm{Fin}\,N \to \mathbb{R}$
with $t_j > 0$, and every complex vector $c : \mathrm{Fin}\,N \to \mathbb{C}$, the Hankel sum
$\sum_{j, k} f(t_j + t_k) c_j \overline{c_k}$ is real and nonnegative. -/
def IsExponentiallyConvexOnIoi (f : ℝ → ℂ) : Prop :=
  ∀ (N : ℕ) (t : Fin N → ℝ), (∀ j, 0 < t j) → ∀ c : Fin N → ℂ,
    (∑ j, ∑ k, f (t j + t k) * c j * star (c k)).im = 0 ∧
      0 ≤ (∑ j, ∑ k, f (t j + t k) * c j * star (c k)).re

/-- Definitional unfolding of `IsExponentiallyConvexOnIoi`. -/
@[simp, grind =]
theorem isExponentiallyConvexOnIoi_iff (f : ℝ → ℂ) :
    IsExponentiallyConvexOnIoi f ↔
      ∀ (N : ℕ) (t : Fin N → ℝ), (∀ j, 0 < t j) → ∀ c : Fin N → ℂ,
        (∑ j, ∑ k, f (t j + t k) * c j * star (c k)).im = 0 ∧
          0 ≤ (∑ j, ∑ k, f (t j + t k) * c j * star (c k)).re :=
  Iff.rfl

/-- A real-valued function $g : \mathbb{R} \to \mathbb{R}$ is *exponentially convex* on
$(0, \infty)$ if for every $N \in \mathbb{N}$, every tuple $t : \mathrm{Fin}\,N \to \mathbb{R}$
with $t_j > 0$, and every real vector $c : \mathrm{Fin}\,N \to \mathbb{R}$, the Hankel quadratic
form $\sum_{j, k} g(t_j + t_k) c_j c_k$ is nonnegative. -/
def IsRealExponentiallyConvexOnIoi (g : ℝ → ℝ) : Prop :=
  ∀ (N : ℕ) (t : Fin N → ℝ), (∀ j, 0 < t j) → ∀ c : Fin N → ℝ,
    0 ≤ ∑ j, ∑ k, g (t j + t k) * c j * c k

/-- Definitional unfolding of `IsRealExponentiallyConvexOnIoi`. -/
@[simp, grind =]
theorem isRealExponentiallyConvexOnIoi_iff (g : ℝ → ℝ) :
    IsRealExponentiallyConvexOnIoi g ↔
      ∀ (N : ℕ) (t : Fin N → ℝ), (∀ j, 0 < t j) → ∀ c : Fin N → ℝ,
        0 ≤ ∑ j, ∑ k, g (t j + t k) * c j * c k :=
  Iff.rfl

/-- Every exponentially convex function $f : \mathbb{R} \to \mathbb{C}$ on $(0, \infty)$ has zero
imaginary part at every $s > 0$. -/
theorem IsExponentiallyConvexOnIoi.apply_im_eq_zero {f : ℝ → ℂ}
    (hf : IsExponentiallyConvexOnIoi f) {s : ℝ} (hs : 0 < s) :
    (f s).im = 0 := by
  have h1 := (hf 1 (fun _ ↦ s / 2) (fun _ ↦ half_pos hs) (fun _ ↦ 1)).1
  simpa [add_halves] using h1

/-- Every exponentially convex function $f : \mathbb{R} \to \mathbb{C}$ on $(0, \infty)$ equals the
complex coercion of its real part at every $s > 0$. -/
theorem IsExponentiallyConvexOnIoi.apply_eq_ofReal_re {f : ℝ → ℂ}
    (hf : IsExponentiallyConvexOnIoi f) {s : ℝ} (hs : 0 < s) :
    f s = ((f s).re : ℂ) := by
  apply Complex.ext <;> simp [hf.apply_im_eq_zero hs]

/-- Every exponentially convex function $f : \mathbb{R} \to \mathbb{C}$ on $(0, \infty)$ has
nonnegative real part at every $s > 0$. -/
theorem IsExponentiallyConvexOnIoi.apply_re_nonneg {f : ℝ → ℂ}
    (hf : IsExponentiallyConvexOnIoi f) {s : ℝ} (hs : 0 < s) :
    0 ≤ (f s).re := by
  have h2 := (hf 1 (fun _ ↦ s / 2) (fun _ ↦ half_pos hs) (fun _ ↦ 1)).2
  simpa [add_halves] using h2

/-- If $f : \mathbb{R} \to \mathbb{C}$ is exponentially convex on $(0, \infty)$, then its real-part
function $t \mapsto \mathrm{Re}\, f(t)$ satisfies `IsRealExponentiallyConvexOnIoi`. -/
theorem IsExponentiallyConvexOnIoi.isRealExponentiallyConvexOnIoi_re {f : ℝ → ℂ}
    (hf : IsExponentiallyConvexOnIoi f) :
    IsRealExponentiallyConvexOnIoi (fun t ↦ (f t).re) := by
  intro N t ht c
  have hre := (hf N t ht (fun j ↦ (c j : ℂ))).2
  have heq : (∑ j, ∑ k, f (t j + t k) * (c j : ℂ) * star (c k : ℂ)).re =
      ∑ j, ∑ k, (f (t j + t k)).re * c j * c k := by
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hf.apply_eq_ofReal_re (add_pos (ht j) (ht k))]
    simp [mul_assoc]
  rwa [← heq]

/-- Every real exponentially convex function $g : \mathbb{R} \to \mathbb{R}$ on $(0, \infty)$ is
nonnegative at every $s > 0$. -/
theorem IsRealExponentiallyConvexOnIoi.apply_nonneg {g : ℝ → ℝ}
    (hg : IsRealExponentiallyConvexOnIoi g) {s : ℝ} (hs : 0 < s) :
    0 ≤ g s := by
  have h := hg 1 (fun _ ↦ s / 2) (fun _ ↦ half_pos hs) (fun _ ↦ 1)
  simpa [add_halves] using h

/-- Promoting a real exponentially convex function $g : \mathbb{R} \to \mathbb{R}$ to
$\mathbb{R} \to \mathbb{C}$ yields a complex exponentially convex function on $(0, \infty)$. -/
theorem IsRealExponentiallyConvexOnIoi.isExponentiallyConvexOnIoi_ofReal {g : ℝ → ℝ}
    (hg : IsRealExponentiallyConvexOnIoi g) :
    IsExponentiallyConvexOnIoi (fun t ↦ (g t : ℂ)) := by
  intro N t ht c
  let a : Fin N → ℝ := fun j ↦ (c j).re
  let b : Fin N → ℝ := fun j ↦ (c j).im
  have hskew : ∑ j : Fin N, ∑ k : Fin N, g (t j + t k) * (b j * a k - a j * b k) = 0 := by
    have hswap : ∑ j : Fin N, ∑ k : Fin N, g (t j + t k) * (a j * b k) =
        ∑ j : Fin N, ∑ k : Fin N, g (t j + t k) * (b j * a k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_comm (t k) (t j)]
      ring
    simp_rw [mul_sub, Finset.sum_sub_distrib, hswap, sub_self]
  constructor
  · simp only [Complex.im_sum]
    have him : ∑ x : Fin N, ∑ x_1 : Fin N, (↑(g (t x + t x_1)) * c x * star (c x_1)).im =
        ∑ j : Fin N, ∑ k : Fin N, g (t j + t k) * (b j * a k - a j * b k) := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im, a, b]
      ring
    rw [him, hskew]
  · simp only [Complex.re_sum]
    have hre : ∑ x : Fin N, ∑ x_1 : Fin N, (↑(g (t x + t x_1)) * c x * star (c x_1)).re =
        (∑ j : Fin N, ∑ k : Fin N, g (t j + t k) * a j * a k) +
          ∑ j : Fin N, ∑ k : Fin N, g (t j + t k) * b j * b k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im, a, b]
      ring
    rw [hre]
    exact add_nonneg (hg N t ht a) (hg N t ht b)

/-- A real-valued function $g : \mathbb{R} \to \mathbb{R}$ is exponentially convex on $(0, \infty)$
if and only if its complex coercion $t \mapsto (g(t) : \mathbb{C})$ satisfies
`IsExponentiallyConvexOnIoi`. -/
theorem isExponentiallyConvexOnIoi_ofReal_iff (g : ℝ → ℝ) :
    IsExponentiallyConvexOnIoi (fun t ↦ (g t : ℂ)) ↔ IsRealExponentiallyConvexOnIoi g :=
  ⟨fun h ↦ by simpa using h.isRealExponentiallyConvexOnIoi_re,
    IsRealExponentiallyConvexOnIoi.isExponentiallyConvexOnIoi_ofReal⟩

/-- Exponential convexity on $(0, \infty)$ depends only on values on $(0, \infty)$. -/
theorem IsExponentiallyConvexOnIoi.congr {f₁ f₂ : ℝ → ℂ}
    (hf₁ : IsExponentiallyConvexOnIoi f₁) (heq : EqOn f₁ f₂ (Ioi 0)) :
    IsExponentiallyConvexOnIoi f₂ := by
  intro N t ht c
  have hsum : ∑ j, ∑ k, f₂ (t j + t k) * c j * star (c k) =
      ∑ j, ∑ k, f₁ (t j + t k) * c j * star (c k) :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [heq (add_pos (ht j) (ht k))]
  rw [hsum]
  exact hf₁ N t ht c

/-- Real exponential convexity on $(0, \infty)$ depends only on values on $(0, \infty)$. -/
theorem IsRealExponentiallyConvexOnIoi.congr {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IsRealExponentiallyConvexOnIoi g₁) (heq : EqOn g₁ g₂ (Ioi 0)) :
    IsRealExponentiallyConvexOnIoi g₂ := by
  rw [← isExponentiallyConvexOnIoi_ofReal_iff] at hg₁ ⊢
  exact hg₁.congr fun t ht ↦ by simp [heq ht]

/-- Pointwise sums of exponentially convex functions on $(0, \infty)$ are exponentially convex. -/
theorem IsExponentiallyConvexOnIoi.add {f₁ f₂ : ℝ → ℂ}
    (hf₁ : IsExponentiallyConvexOnIoi f₁) (hf₂ : IsExponentiallyConvexOnIoi f₂) :
    IsExponentiallyConvexOnIoi (fun t ↦ f₁ t + f₂ t) := by
  intro N t ht c
  have hsplit : ∑ j, ∑ k, (f₁ (t j + t k) + f₂ (t j + t k)) * c j * star (c k) =
      (∑ j, ∑ k, f₁ (t j + t k) * c j * star (c k)) +
        ∑ j, ∑ k, f₂ (t j + t k) * c j * star (c k) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hsplit, Complex.add_im, Complex.add_re, (hf₁ N t ht c).1, (hf₂ N t ht c).1, add_zero]
  exact ⟨rfl, add_nonneg (hf₁ N t ht c).2 (hf₂ N t ht c).2⟩

/-- Pointwise sums of real exponentially convex functions on $(0, \infty)$ are exponentially
convex. -/
theorem IsRealExponentiallyConvexOnIoi.add {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IsRealExponentiallyConvexOnIoi g₁) (hg₂ : IsRealExponentiallyConvexOnIoi g₂) :
    IsRealExponentiallyConvexOnIoi (fun t ↦ g₁ t + g₂ t) := by
  intro N t ht c
  simp_rw [add_mul, Finset.sum_add_distrib]
  exact add_nonneg (hg₁ N t ht c) (hg₂ N t ht c)

/-- Nonnegative real scalar multiples of exponentially convex functions on $(0, \infty)$ are
exponentially convex. -/
theorem IsExponentiallyConvexOnIoi.smul_of_nonneg {f : ℝ → ℂ}
    (hf : IsExponentiallyConvexOnIoi f) {r : ℝ} (hr : 0 ≤ r) :
    IsExponentiallyConvexOnIoi (fun t ↦ (r : ℂ) * f t) := by
  intro N t ht c
  have hmul : ∑ j, ∑ k, ((r : ℂ) * f (t j + t k)) * c j * star (c k) =
      (r : ℂ) * ∑ j, ∑ k, f (t j + t k) * c j * star (c k) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hmul, Complex.mul_im, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero, (hf N t ht c).1,
    mul_zero, true_and]
  exact mul_nonneg hr (hf N t ht c).2

/-- Nonnegative scalar multiples of real exponentially convex functions on $(0, \infty)$ are
exponentially convex. -/
theorem IsRealExponentiallyConvexOnIoi.mul_of_nonneg {g : ℝ → ℝ}
    (hg : IsRealExponentiallyConvexOnIoi g) {r : ℝ} (hr : 0 ≤ r) :
    IsRealExponentiallyConvexOnIoi (fun t ↦ r * g t) := by
  intro N t ht c
  have hmul : ∑ j, ∑ k, (r * g (t j + t k)) * c j * c k =
      r * ∑ j, ∑ k, g (t j + t k) * c j * c k := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hmul]
  exact mul_nonneg hr (hg N t ht c)

/-- Midpoint Cauchy–Schwarz inequality (midpoint log-convexity) for real exponentially convex
functions on $(0, \infty)$: $g((t_1 + t_2)/2)^2 \le g(t_1) g(t_2)$ for all $t_1, t_2 > 0$. -/
theorem IsRealExponentiallyConvexOnIoi.sq_midpoint_le {g : ℝ → ℝ}
    (hg : IsRealExponentiallyConvexOnIoi g) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    g ((t₁ + t₂) / 2) ^ 2 ≤ g t₁ * g t₂ := by
  have hquad : ∀ x y : ℝ, 0 ≤ g t₁ * x ^ 2 + 2 * g ((t₁ + t₂) / 2) * x * y + g t₂ * y ^ 2 := by
    intro x y
    have h := hg 2 ![t₁ / 2, t₂ / 2]
      (fun i ↦ by fin_cases i <;> simp [half_pos ht₁, half_pos ht₂]) ![x, y]
    have hexpand : (∑ j : Fin 2, ∑ k : Fin 2,
        g (![t₁ / 2, t₂ / 2] j + ![t₁ / 2, t₂ / 2] k) * ![x, y] j * ![x, y] k) =
        g t₁ * x ^ 2 + 2 * g ((t₁ + t₂) / 2) * x * y + g t₂ * y ^ 2 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_halves]
      have hcomm : t₂ / 2 + t₁ / 2 = (t₁ + t₂) / 2 := by ring
      have h12 : t₁ / 2 + t₂ / 2 = (t₁ + t₂) / 2 := by ring
      rw [h12, hcomm]
      ring
    rwa [hexpand] at h
  rcases eq_or_lt_of_le (hg.apply_nonneg ht₁) with h0 | hpos
  · rw [← h0, zero_mul]
    by_contra hlt
    push Not at hlt
    have hm_ne : g ((t₁ + t₂) / 2) ≠ 0 := fun hm0 ↦ by simp [hm0] at hlt
    have hspec := hquad (-(g t₂ + 1) / (2 * g ((t₁ + t₂) / 2))) 1
    rw [← h0] at hspec
    have hcalc : (0 : ℝ) * (-(g t₂ + 1) / (2 * g ((t₁ + t₂) / 2))) ^ 2 +
        2 * g ((t₁ + t₂) / 2) * (-(g t₂ + 1) / (2 * g ((t₁ + t₂) / 2))) * 1 + g t₂ * 1 ^ 2 =
        -1 := by
      field_simp [hm_ne]
      ring
    linarith
  · have hspec := hquad (g ((t₁ + t₂) / 2)) (-g t₁)
    have hcalc : g t₁ * g ((t₁ + t₂) / 2) ^ 2 +
        2 * g ((t₁ + t₂) / 2) * g ((t₁ + t₂) / 2) * (-g t₁) + g t₂ * (-g t₁) ^ 2 =
        g t₁ * (g t₁ * g t₂ - g ((t₁ + t₂) / 2) ^ 2) := by ring
    rw [hcalc] at hspec
    have hsub : 0 ≤ g t₁ * g t₂ - g ((t₁ + t₂) / 2) ^ 2 :=
      nonneg_of_mul_nonneg_right hspec hpos
    linarith

/-- Midpoint Cauchy–Schwarz inequality for complex exponentially convex functions on $(0, \infty)$:
$(\mathrm{Re}\, f((t_1 + t_2)/2))^2 \le (\mathrm{Re}\, f(t_1))(\mathrm{Re}\, f(t_2))$
for all $t_1, t_2 > 0$. -/
theorem IsExponentiallyConvexOnIoi.sq_re_midpoint_le {f : ℝ → ℂ}
    (hf : IsExponentiallyConvexOnIoi f) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    (f ((t₁ + t₂) / 2)).re ^ 2 ≤ (f t₁).re * (f t₂).re :=
  hf.isRealExponentiallyConvexOnIoi_re.sq_midpoint_le ht₁ ht₂

/-- Zero-propagation for exponentially convex functions on $(0, \infty)$: if
$\mathrm{Re}\, f(t_0) = 0$ at some $t_0 > 0$, then $f(t) = 0$ for every $t > 0$. -/
theorem IsExponentiallyConvexOnIoi.eq_zero_of_re_eq_zero {f : ℝ → ℂ}
    (hf : IsExponentiallyConvexOnIoi f) {t₀ : ℝ} (ht₀ : 0 < t₀) (hzero : (f t₀).re = 0)
    {t : ℝ} (ht : 0 < t) :
    f t = 0 := by
  have hstep : ∀ {a : ℝ}, 0 < a → (f a).re = 0 → ∀ {u : ℝ}, a / 2 < u → (f u).re = 0 := by
    intro a ha ha0 u hu
    have hpos_2u : 0 < 2 * u - a := by linarith
    have hmid : (a + (2 * u - a)) / 2 = u := by ring
    have hsq := hf.sq_re_midpoint_le ha hpos_2u
    rw [hmid, ha0, zero_mul] at hsq
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  have hiter : ∀ k : ℕ, (f (t₀ * (3 / 4 : ℝ) ^ k)).re = 0 := by
    intro k
    induction k with
    | zero => simpa using hzero
    | succ k ih =>
      have hk_pos : 0 < t₀ * (3 / 4 : ℝ) ^ k := by positivity
      apply hstep hk_pos ih
      rw [pow_succ]
      linarith
  have htend : Filter.Tendsto (fun k : ℕ ↦ t₀ * (3 / 4 : ℝ) ^ k / 2)
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul
      t₀).div_const (2 : ℝ)
  obtain ⟨k, hk⟩ := ((tendsto_order.mp htend).2 t ht).exists
  have hk_pos : 0 < t₀ * (3 / 4 : ℝ) ^ k := by positivity
  rw [hf.apply_eq_ofReal_re ht, hstep hk_pos (hiter k) hk, Complex.ofReal_zero]

/-- Zero-propagation for real exponentially convex functions on $(0, \infty)$: if
$g(t_0) = 0$ at some $t_0 > 0$, then $g(t) = 0$ for every $t > 0$. -/
theorem IsRealExponentiallyConvexOnIoi.eq_zero_of_eq_zero {g : ℝ → ℝ}
    (hg : IsRealExponentiallyConvexOnIoi g) {t₀ : ℝ} (ht₀ : 0 < t₀) (hzero : g t₀ = 0)
    {t : ℝ} (ht : 0 < t) :
    g t = 0 := by
  have hc := hg.isExponentiallyConvexOnIoi_ofReal.eq_zero_of_re_eq_zero ht₀
    (by simp [hzero]) ht
  exact Complex.ofReal_eq_zero.mp hc

/-- For every real rate $a \in \mathbb{R}$, the exponential $t \mapsto e^{-a t}$ is exponentially
convex on $(0, \infty)$. -/
theorem isRealExponentiallyConvexOnIoi_exp_neg_mul (a : ℝ) :
    IsRealExponentiallyConvexOnIoi (fun t ↦ Real.exp (-a * t)) := by
  intro N t _ c
  have hsq : (∑ j : Fin N, ∑ k : Fin N, Real.exp (-a * (t j + t k)) * c j * c k) =
      (∑ j : Fin N, Real.exp (-a * t j) * c j) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_add, Real.exp_add]
    ring
  rw [hsq]
  exact sq_nonneg _

/-- For every real rate $a \in \mathbb{R}$, the complex-valued exponential
$t \mapsto (e^{-a t} : \mathbb{C})$ is exponentially convex on $(0, \infty)$. -/
theorem isExponentiallyConvexOnIoi_exp_neg_mul (a : ℝ) :
    IsExponentiallyConvexOnIoi (fun t ↦ (Real.exp (-a * t) : ℂ)) :=
  (isRealExponentiallyConvexOnIoi_exp_neg_mul a).isExponentiallyConvexOnIoi_ofReal

/-- The constant function $1$ is exponentially convex on $(0, \infty)$. -/
theorem isExponentiallyConvexOnIoi_const_one :
    IsExponentiallyConvexOnIoi (fun _ : ℝ ↦ (1 : ℂ)) := by
  simpa using isExponentiallyConvexOnIoi_exp_neg_mul 0

/-- Positive witness: there exists a function $f : \mathbb{R} \to \mathbb{C}$ satisfying
`IsExponentiallyConvexOnIoi`. -/
theorem exists_isExponentiallyConvexOnIoi :
    ∃ f : ℝ → ℂ, IsExponentiallyConvexOnIoi f :=
  ⟨_, isExponentiallyConvexOnIoi_const_one⟩

/-- Positive witness: there exists a function $g : \mathbb{R} \to \mathbb{R}$ satisfying
`IsRealExponentiallyConvexOnIoi`. -/
theorem exists_isRealExponentiallyConvexOnIoi :
    ∃ g : ℝ → ℝ, IsRealExponentiallyConvexOnIoi g :=
  ⟨_, isRealExponentiallyConvexOnIoi_exp_neg_mul 0⟩

/-- Negative witness: the constant function $-1$ is not exponentially convex on $(0, \infty)$. -/
theorem not_isExponentiallyConvexOnIoi_const_neg_one :
    ¬ IsExponentiallyConvexOnIoi (fun _ : ℝ ↦ (-1 : ℂ)) := by
  intro h
  have h1 := h.apply_re_nonneg zero_lt_one
  norm_num at h1

/-- Negative witness: the constant imaginary unit $i$ is not exponentially convex on
$(0, \infty)$. -/
theorem not_isExponentiallyConvexOnIoi_const_I :
    ¬ IsExponentiallyConvexOnIoi (fun _ : ℝ ↦ Complex.I) := by
  intro h
  have h1 := h.apply_im_eq_zero zero_lt_one
  norm_num at h1

/-- Negative witness: the strictly positive identity function $t \mapsto t$ is not exponentially
convex on $(0, \infty)$ because it violates midpoint logarithmic convexity. -/
theorem not_isRealExponentiallyConvexOnIoi_id :
    ¬ IsRealExponentiallyConvexOnIoi (fun t : ℝ ↦ t) := by
  intro h
  have hmid := h.sq_midpoint_le (t₁ := 1) (t₂ := 3) (by norm_num) (by norm_num)
  norm_num at hmid

/-- Negative witness: there exists a function $f : \mathbb{R} \to \mathbb{C}$ failing
`IsExponentiallyConvexOnIoi`. -/
theorem exists_not_isExponentiallyConvexOnIoi :
    ∃ f : ℝ → ℂ, ¬ IsExponentiallyConvexOnIoi f :=
  ⟨_, not_isExponentiallyConvexOnIoi_const_I⟩

/-- Negative witness: there exists a function $g : \mathbb{R} \to \mathbb{R}$ failing
`IsRealExponentiallyConvexOnIoi`. -/
theorem exists_not_isRealExponentiallyConvexOnIoi :
    ∃ g : ℝ → ℝ, ¬ IsRealExponentiallyConvexOnIoi g :=
  ⟨_, not_isRealExponentiallyConvexOnIoi_id⟩

end DiscreteExponentialConvexity

section TwoSidedLaplaceDefs

open Set Filter MeasureTheory

/-- The complex two-sided Laplace transform $\mathcal{L}M(z) = \int_{\mathbb{R}} e^{-z x}\,dM(x)$
of a Borel measure $M$ on $\mathbb{R}$ at $z \in \mathbb{C}$ (well-defined as a convergent Bochner
integral whenever $x \mapsto e^{-(\mathrm{Re}\,z) x}$ is $M$-integrable). -/
noncomputable def complexTwoSidedLaplace (M : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-z * x) ∂M

/-- Unfolding lemma for `complexTwoSidedLaplace`. -/
lemma complexTwoSidedLaplace_def (M : Measure ℝ) :
    complexTwoSidedLaplace M = fun z : ℂ ↦ ∫ x : ℝ, Complex.exp (-z * x) ∂M :=
  rfl

/-- Pointwise evaluation of `complexTwoSidedLaplace`. -/
@[simp, grind =]
theorem complexTwoSidedLaplace_apply (M : Measure ℝ) (z : ℂ) :
    complexTwoSidedLaplace M z = ∫ x : ℝ, Complex.exp (-z * x) ∂M :=
  rfl

/-- At real arguments $t \in \mathbb{R}$, `complexTwoSidedLaplace` coincides with the complex
coercion of the real two-sided Laplace integral $\int_{\mathbb{R}} e^{-t x}\,dM(x)$. -/
theorem complexTwoSidedLaplace_ofReal (M : Measure ℝ) (t : ℝ) :
    complexTwoSidedLaplace M (t : ℂ) = ((∫ x : ℝ, Real.exp (-t * x) ∂M : ℝ) : ℂ) := by
  rw [complexTwoSidedLaplace_apply]
  norm_cast

/-- Predicate stating that a Borel measure $M$ on $\mathbb{R}$ is a locally finite representing
two-sided Laplace measure for $f : \mathbb{R} \to \mathbb{C}$ on $(0, \infty)$: $M$ is locally
finite, $x \mapsto e^{-t x}$ is $M$-integrable for every $t > 0$, and
$f(t) = \int_{\mathbb{R}} e^{-t x}\,dM(x)$ for every $t > 0$. -/
def IsTwoSidedLaplaceRepresentingMeasure (f : ℝ → ℂ) (M : Measure ℝ) : Prop :=
  IsLocallyFiniteMeasure M ∧
    ∀ t > 0, Integrable (fun x : ℝ ↦ Real.exp (-t * x)) M ∧
      f t = ((∫ x : ℝ, Real.exp (-t * x) ∂M : ℝ) : ℂ)

/-- Definitional unfolding of `IsTwoSidedLaplaceRepresentingMeasure`. -/
@[simp, grind =]
theorem isTwoSidedLaplaceRepresentingMeasure_iff (f : ℝ → ℂ) (M : Measure ℝ) :
    IsTwoSidedLaplaceRepresentingMeasure f M ↔
      IsLocallyFiniteMeasure M ∧
        ∀ t > 0, Integrable (fun x : ℝ ↦ Real.exp (-t * x)) M ∧
          f t = ((∫ x : ℝ, Real.exp (-t * x) ∂M : ℝ) : ℂ) :=
  Iff.rfl

/-- Local finiteness projection from `IsTwoSidedLaplaceRepresentingMeasure`. -/
theorem IsTwoSidedLaplaceRepresentingMeasure.isLocallyFiniteMeasure {f : ℝ → ℂ} {M : Measure ℝ}
    (h : IsTwoSidedLaplaceRepresentingMeasure f M) :
    IsLocallyFiniteMeasure M :=
  h.1

/-- Exponential integrability projection from `IsTwoSidedLaplaceRepresentingMeasure`. -/
theorem IsTwoSidedLaplaceRepresentingMeasure.integrable {f : ℝ → ℂ} {M : Measure ℝ}
    (h : IsTwoSidedLaplaceRepresentingMeasure f M) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ ↦ Real.exp (-t * x)) M :=
  (h.2 t ht).1

/-- Integral representation projection from `IsTwoSidedLaplaceRepresentingMeasure`. -/
theorem IsTwoSidedLaplaceRepresentingMeasure.apply_eq {f : ℝ → ℂ} {M : Measure ℝ}
    (h : IsTwoSidedLaplaceRepresentingMeasure f M) {t : ℝ} (ht : 0 < t) :
    f t = ((∫ x : ℝ, Real.exp (-t * x) ∂M : ℝ) : ℂ) :=
  (h.2 t ht).2

/-- Real-valued counterpart of `IsTwoSidedLaplaceRepresentingMeasure`: $M$ is locally finite on
$\mathbb{R}$, integrates $x \mapsto e^{-t x}$ for every $t > 0$, and satisfies
$g(t) = \int_{\mathbb{R}} e^{-t x}\,dM(x)$ for every $t > 0$. -/
def IsRealTwoSidedLaplaceRepresentingMeasure (g : ℝ → ℝ) (M : Measure ℝ) : Prop :=
  IsLocallyFiniteMeasure M ∧
    ∀ t > 0, Integrable (fun x : ℝ ↦ Real.exp (-t * x)) M ∧
      g t = ∫ x : ℝ, Real.exp (-t * x) ∂M

/-- Definitional unfolding of `IsRealTwoSidedLaplaceRepresentingMeasure`. -/
@[simp, grind =]
theorem isRealTwoSidedLaplaceRepresentingMeasure_iff (g : ℝ → ℝ) (M : Measure ℝ) :
    IsRealTwoSidedLaplaceRepresentingMeasure g M ↔
      IsLocallyFiniteMeasure M ∧
        ∀ t > 0, Integrable (fun x : ℝ ↦ Real.exp (-t * x)) M ∧
          g t = ∫ x : ℝ, Real.exp (-t * x) ∂M :=
  Iff.rfl

/-- Local finiteness projection from `IsRealTwoSidedLaplaceRepresentingMeasure`. -/
theorem IsRealTwoSidedLaplaceRepresentingMeasure.isLocallyFiniteMeasure {g : ℝ → ℝ}
    {M : Measure ℝ} (h : IsRealTwoSidedLaplaceRepresentingMeasure g M) :
    IsLocallyFiniteMeasure M :=
  h.1

/-- Exponential integrability projection from `IsRealTwoSidedLaplaceRepresentingMeasure`. -/
theorem IsRealTwoSidedLaplaceRepresentingMeasure.integrable {g : ℝ → ℝ} {M : Measure ℝ}
    (h : IsRealTwoSidedLaplaceRepresentingMeasure g M) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ ↦ Real.exp (-t * x)) M :=
  (h.2 t ht).1

/-- Integral representation projection from `IsRealTwoSidedLaplaceRepresentingMeasure`. -/
theorem IsRealTwoSidedLaplaceRepresentingMeasure.apply_eq {g : ℝ → ℝ} {M : Measure ℝ}
    (h : IsRealTwoSidedLaplaceRepresentingMeasure g M) {t : ℝ} (ht : 0 < t) :
    g t = ∫ x : ℝ, Real.exp (-t * x) ∂M :=
  (h.2 t ht).2

/-- Promoting $g : \mathbb{R} \to \mathbb{R}$ to $\mathbb{R} \to \mathbb{C}$ intertwines
`IsRealTwoSidedLaplaceRepresentingMeasure` with `IsTwoSidedLaplaceRepresentingMeasure`. -/
theorem isTwoSidedLaplaceRepresentingMeasure_ofReal_iff (g : ℝ → ℝ) (M : Measure ℝ) :
    IsTwoSidedLaplaceRepresentingMeasure (fun t ↦ (g t : ℂ)) M ↔
      IsRealTwoSidedLaplaceRepresentingMeasure g M := by
  simp [IsTwoSidedLaplaceRepresentingMeasure, IsRealTwoSidedLaplaceRepresentingMeasure]

/-- If $M$ represents $f : \mathbb{R} \to \mathbb{C}$, then $M$ represents
$t \mapsto \mathrm{Re}\, f(t)$ in the real sense. -/
theorem IsTwoSidedLaplaceRepresentingMeasure.isRealTwoSidedLaplaceRepresentingMeasure_re
    {f : ℝ → ℂ} {M : Measure ℝ} (h : IsTwoSidedLaplaceRepresentingMeasure f M) :
    IsRealTwoSidedLaplaceRepresentingMeasure (fun t ↦ (f t).re) M :=
  ⟨h.1, fun t ht ↦ ⟨h.integrable ht, by simp [h.apply_eq ht]⟩⟩

/-- Any function agreeing on $(0, \infty)$ with the two-sided Laplace integral of a Borel measure
$M$ on $\mathbb{R}$ (assumed integrable on $(0, \infty)$) is continuous on $(0, \infty)$. -/
theorem continuousOn_Ioi_of_eq_twoSidedLaplace {f : ℝ → ℂ} {M : Measure ℝ}
    (hint : ∀ t > 0, Integrable (fun x : ℝ ↦ Real.exp (-t * x)) M)
    (heq : ∀ t > 0, f t = ((∫ x : ℝ, Real.exp (-t * x) ∂M : ℝ) : ℂ)) :
    ContinuousOn f (Ioi 0) := by
  have hreal_cont : ContinuousOn (fun t : ℝ ↦ ∫ x : ℝ, Real.exp (-t * x) ∂M) (Ioi 0) := by
    intro t₀ ht₀
    have ht₀' : 0 < t₀ := ht₀
    refine (continuousAt_of_dominated
      (bound := fun x : ℝ ↦ Real.exp (-(t₀ / 2) * x) + Real.exp (-(2 * t₀) * x)) ?_ ?_
      ((hint (t₀ / 2) (half_pos ht₀')).add (hint (2 * t₀) (by positivity))) ?_).continuousWithinAt
    · exact Eventually.of_forall fun t ↦ (Continuous.aestronglyMeasurable (by fun_prop))
    · filter_upwards [Ioo_mem_nhds (half_lt_self ht₀') (lt_two_mul_self ht₀')] with t ht
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      rcases le_total 0 x with hx | hx
      · have h1 : Real.exp (-t * x) ≤ Real.exp (-(t₀ / 2) * x) :=
          Real.exp_le_exp.mpr (by nlinarith [ht.1])
        linarith [Real.exp_pos (-(2 * t₀) * x)]
      · have h2 : Real.exp (-t * x) ≤ Real.exp (-(2 * t₀) * x) :=
          Real.exp_le_exp.mpr (by nlinarith [ht.2])
        linarith [Real.exp_pos (-(t₀ / 2) * x)]
    · exact ae_of_all _ fun x ↦ by fun_prop
  exact (Complex.continuous_ofReal.comp_continuousOn hreal_cont).congr fun t ht ↦ heq t ht

/-- Any function agreeing on $(0, \infty)$ with the two-sided Laplace integral of a Borel measure
$M$ on $\mathbb{R}$ (assumed integrable on $(0, \infty)$) is exponentially convex on
$(0, \infty)$. -/
theorem isExponentiallyConvexOnIoi_of_eq_twoSidedLaplace {f : ℝ → ℂ} {M : Measure ℝ}
    (hint : ∀ t > 0, Integrable (fun x : ℝ ↦ Real.exp (-t * x)) M)
    (heq : ∀ t > 0, f t = ((∫ x : ℝ, Real.exp (-t * x) ∂M : ℝ) : ℂ)) :
    IsExponentiallyConvexOnIoi f := by
  intro N t ht c
  have hterm_int : ∀ j k : Fin N,
      Integrable (fun x : ℝ ↦ ((Real.exp (-(t j + t k) * x) : ℝ) : ℂ) * c j * star (c k)) M :=
    fun j k ↦ (((hint (t j + t k) (add_pos (ht j) (ht k))).ofReal).mul_const (c j)).mul_const
      (star (c k))
  have hsum_eq : (∑ j : Fin N, ∑ k : Fin N, f (t j + t k) * c j * star (c k)) =
      ((∫ x : ℝ, ‖∑ j : Fin N, (Real.exp (-t j * x) : ℂ) * c j‖ ^ 2 ∂M : ℝ) : ℂ) := by
    have h1 : (∑ j : Fin N, ∑ k : Fin N, f (t j + t k) * c j * star (c k)) =
        ∑ j : Fin N, ∑ k : Fin N,
          ∫ x : ℝ, ((Real.exp (-(t j + t k) * x) : ℝ) : ℂ) * c j * star (c k) ∂M := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hcast : ((∫ x : ℝ, Real.exp (-(t j + t k) * x) ∂M : ℝ) : ℂ) =
          ∫ x : ℝ, ((Real.exp (-(t j + t k) * x) : ℝ) : ℂ) ∂M := by norm_cast
      rw [heq (t j + t k) (add_pos (ht j) (ht k)), hcast, ← integral_mul_const,
        ← integral_mul_const]
    rw [h1]
    have h2 : (∑ j : Fin N, ∑ k : Fin N,
        ∫ x : ℝ, ((Real.exp (-(t j + t k) * x) : ℝ) : ℂ) * c j * star (c k) ∂M) =
        ∫ x : ℝ, ∑ j : Fin N, ∑ k : Fin N,
          ((Real.exp (-(t j + t k) * x) : ℝ) : ℂ) * c j * star (c k) ∂M := by
      rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hterm_int j k]
      exact Finset.sum_congr rfl fun j _ ↦ (integral_finsetSum _ fun k _ ↦ hterm_int j k).symm
    have hcast2 : ((∫ x : ℝ, ‖∑ j : Fin N, (Real.exp (-t j * x) : ℂ) * c j‖ ^ 2 ∂M : ℝ) : ℂ) =
        ∫ x : ℝ, ((‖∑ j : Fin N, (Real.exp (-t j * x) : ℂ) * c j‖ ^ 2 : ℝ) : ℂ) ∂M := by
      norm_cast
    rw [h2, hcast2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    let z : ℂ := ∑ j : Fin N, (Real.exp (-t j * x) : ℂ) * c j
    have hz : (∑ j : Fin N, ∑ k : Fin N,
        ((Real.exp (-(t j + t k) * x) : ℝ) : ℂ) * c j * star (c k)) = z * star z := by
      simp only [z, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : Real.exp (-(t j + t k) * x) = Real.exp (-t j * x) * Real.exp (-t k * x) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp, Complex.ofReal_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    dsimp only
    rw [hz, Complex.star_def, Complex.mul_conj']
    norm_cast
  rw [hsum_eq]
  exact ⟨Complex.ofReal_im _, by
    rw [Complex.ofReal_re]
    exact integral_nonneg fun _ ↦ sq_nonneg _⟩

/-- Every function represented by a two-sided Laplace measure is continuous on $(0, \infty)$. -/
theorem IsTwoSidedLaplaceRepresentingMeasure.continuousOn {f : ℝ → ℂ} {M : Measure ℝ}
    (h : IsTwoSidedLaplaceRepresentingMeasure f M) :
    ContinuousOn f (Ioi 0) :=
  continuousOn_Ioi_of_eq_twoSidedLaplace (fun _ ht ↦ h.integrable ht) (fun _ ht ↦ h.apply_eq ht)

/-- Every function represented by a two-sided Laplace measure is exponentially convex on
$(0, \infty)$. -/
theorem IsTwoSidedLaplaceRepresentingMeasure.isExponentiallyConvexOnIoi {f : ℝ → ℂ}
    {M : Measure ℝ} (h : IsTwoSidedLaplaceRepresentingMeasure f M) :
    IsExponentiallyConvexOnIoi f :=
  isExponentiallyConvexOnIoi_of_eq_twoSidedLaplace
    (fun _ ht ↦ h.integrable ht) (fun _ ht ↦ h.apply_eq ht)

/-- Every real function represented by a two-sided Laplace measure is continuous on
$(0, \infty)$. -/
theorem IsRealTwoSidedLaplaceRepresentingMeasure.continuousOn {g : ℝ → ℝ} {M : Measure ℝ}
    (h : IsRealTwoSidedLaplaceRepresentingMeasure g M) :
    ContinuousOn g (Ioi 0) := by
  have hc := ((isTwoSidedLaplaceRepresentingMeasure_ofReal_iff g M).mpr h).continuousOn
  exact (Complex.continuous_re.comp_continuousOn hc).congr fun t _ ↦ by simp

/-- Every real function represented by a two-sided Laplace measure satisfies
`IsRealExponentiallyConvexOnIoi`. -/
theorem IsRealTwoSidedLaplaceRepresentingMeasure.isRealExponentiallyConvexOnIoi {g : ℝ → ℝ}
    {M : Measure ℝ} (h : IsRealTwoSidedLaplaceRepresentingMeasure g M) :
    IsRealExponentiallyConvexOnIoi g :=
  (isExponentiallyConvexOnIoi_ofReal_iff g).mp
    ((isTwoSidedLaplaceRepresentingMeasure_ofReal_iff g M).mpr h).isExponentiallyConvexOnIoi

/-- The Dirac measure $\delta_0$ represents the constant function $1$ as a two-sided Laplace
transform on $(0, \infty)$. -/
theorem isTwoSidedLaplaceRepresentingMeasure_dirac_zero :
    IsTwoSidedLaplaceRepresentingMeasure (fun _ : ℝ ↦ (1 : ℂ)) (Measure.dirac 0) := by
  refine ⟨inferInstance, fun t _ ↦ ⟨integrable_dirac (by simp), ?_⟩⟩
  simp

/-- The Dirac measure $\delta_0$ represents the real constant function $1$ as a two-sided Laplace
transform on $(0, \infty)$. -/
theorem isRealTwoSidedLaplaceRepresentingMeasure_dirac_zero :
    IsRealTwoSidedLaplaceRepresentingMeasure (fun _ : ℝ ↦ (1 : ℝ)) (Measure.dirac 0) :=
  (isTwoSidedLaplaceRepresentingMeasure_ofReal_iff _ _).mp
    isTwoSidedLaplaceRepresentingMeasure_dirac_zero

/-- Positive witness for `IsTwoSidedLaplaceRepresentingMeasure`. -/
theorem exists_isTwoSidedLaplaceRepresentingMeasure_witness :
    ∃ (f : ℝ → ℂ) (M : Measure ℝ), IsTwoSidedLaplaceRepresentingMeasure f M :=
  ⟨_, _, isTwoSidedLaplaceRepresentingMeasure_dirac_zero⟩

/-- Positive witness for `IsRealTwoSidedLaplaceRepresentingMeasure`. -/
theorem exists_isRealTwoSidedLaplaceRepresentingMeasure_witness :
    ∃ (g : ℝ → ℝ) (M : Measure ℝ), IsRealTwoSidedLaplaceRepresentingMeasure g M :=
  ⟨_, _, isRealTwoSidedLaplaceRepresentingMeasure_dirac_zero⟩

/-- Negative witness: no measure represents the constant function $-1$ as a two-sided Laplace
transform on $(0, \infty)$. -/
theorem not_isTwoSidedLaplaceRepresentingMeasure_const_neg_one (M : Measure ℝ) :
    ¬ IsTwoSidedLaplaceRepresentingMeasure (fun _ : ℝ ↦ (-1 : ℂ)) M :=
  fun h ↦ not_isExponentiallyConvexOnIoi_const_neg_one h.isExponentiallyConvexOnIoi

/-- Negative witness: no measure represents the real constant function $-1$ as a two-sided Laplace
transform on $(0, \infty)$. -/
theorem not_isRealTwoSidedLaplaceRepresentingMeasure_const_neg_one (M : Measure ℝ) :
    ¬ IsRealTwoSidedLaplaceRepresentingMeasure (fun _ : ℝ ↦ (-1 : ℝ)) M :=
  fun h ↦ not_isTwoSidedLaplaceRepresentingMeasure_const_neg_one M (by
    simpa using
      (isTwoSidedLaplaceRepresentingMeasure_ofReal_iff (fun _ : ℝ ↦ (-1 : ℝ)) M).mpr h)

/-- Existential negative witness for `IsTwoSidedLaplaceRepresentingMeasure`. -/
theorem exists_not_isTwoSidedLaplaceRepresentingMeasure :
    ∃ (f : ℝ → ℂ) (M : Measure ℝ), ¬ IsTwoSidedLaplaceRepresentingMeasure f M :=
  ⟨_, Measure.dirac 0,
    not_isTwoSidedLaplaceRepresentingMeasure_const_neg_one (Measure.dirac 0)⟩

/-- Existential negative witness for `IsRealTwoSidedLaplaceRepresentingMeasure`. -/
theorem exists_not_isRealTwoSidedLaplaceRepresentingMeasure :
    ∃ (g : ℝ → ℝ) (M : Measure ℝ), ¬ IsRealTwoSidedLaplaceRepresentingMeasure g M :=
  ⟨_, Measure.dirac 0,
    not_isRealTwoSidedLaplaceRepresentingMeasure_const_neg_one (Measure.dirac 0)⟩

end TwoSidedLaplaceDefs
