module

public import PaperLib.Analysis.Complex.LogarithmicPotential.NodalAsymptotics
public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.SqrtDeriv
import TauCeti.Analysis.Complex.Sqrt

/-!
# Conformal Outer Inverse of the Joukowsky Map

Constructs the conformal outer inverse $\varphi(z) = z + (z - 1)\sqrt{(z + 1)/(z - 1)}$ of the
Joukowsky map $J(w) = \frac{1}{2}(w + w^{-1})$, mapping $\mathbb{C} \setminus [-1, 1]$
biholomorphically onto $\{w \in \mathbb{C} : \|w\| > 1\}$, together with its quadratic relation,
outer-radius agreement, holomorphicity, analyticity, differential equation, and behavior at
$+\infty$.

## Main declarations

* `Complex.joukowskyOuterInv`, `Complex.joukowskyOuterInv_def`: explicit formula and definition.
* `Complex.joukowskyOuterInv_one`, `Complex.joukowskyOuterInv_neg_one`,
  `Complex.joukowskyOuterInv_two`: special-point evaluations.
* `Complex.joukowskyOuterInv_sub_sq`, `Complex.one_le_norm_joukowskyOuterInv`,
  `Complex.joukowskyOuterInv_ne_zero`, `Complex.joukowsky_joukowskyOuterInv`,
  `Complex.norm_joukowskyOuterInv_eq_joukowskyOuterRadius`,
  `Complex.one_lt_norm_joukowskyOuterInv_iff`, `Complex.norm_joukowskyOuterInv_of_mem_ofReal_Icc`,
  `Complex.joukowskyOuterInv_joukowsky_of_one_lt_norm`, `Complex.bijOn_joukowsky_outer`,
  `Complex.bijOn_joukowskyOuterInv`, `Complex.joukowskyOuterInv_neg`:
  algebraic, symmetry, and conformal outer-inverse properties.
* `Complex.isOpen_compl_ofReal_Icc`, `Complex.differentiableAt_joukowskyOuterInv`,
  `Complex.differentiableOn_joukowskyOuterInv`, `Complex.analyticAt_joukowskyOuterInv`,
  `Complex.hasDerivAt_joukowskyOuterInv`, `Complex.deriv_joukowskyOuterInv_div_sq`: holomorphicity,
  analyticity, and derivative identities on $\mathbb{C} \setminus [-1, 1]$.
* `Complex.tendsto_joukowskyOuterInv_div_id`, `Complex.tendsto_joukowskyOuterInv_div_two_mul`:
  asymptotic normalization at infinity.

* Following G. Szegő, *Orthogonal Polynomials*, 4th ed.,
  AMS Colloquium Publications 23 (1975), Ch. I & VIII.

## References

* Roberto S. Costas-Santos, *On Polar Jacobi Polynomials*, arXiv:2409.04502 (2024) (source
  licensed under CC0 1.0).
-/

public section

open Filter Topology

namespace Complex

/-- The conformal outer inverse $\varphi(z) = z + (z - 1)\sqrt{(z + 1)/(z - 1)}$ of the
Joukowsky map, mapping $\mathbb{C} \setminus [-1, 1]$ biholomorphically onto $\{w : \|w\| > 1\}$. -/
noncomputable def joukowskyOuterInv (z : ℂ) : ℂ :=
  z + (z - 1) * Complex.sqrt ((z + 1) / (z - 1))

/-- Explicit formula for `Complex.joukowskyOuterInv`. -/
theorem joukowskyOuterInv_def (z : ℂ) :
    joukowskyOuterInv z = z + (z - 1) * Complex.sqrt ((z + 1) / (z - 1)) := by
  unfold joukowskyOuterInv; rfl

/-- At $z = 1$, `Complex.joukowskyOuterInv` evaluates to $1$. -/
@[simp, grind =]
theorem joukowskyOuterInv_one : joukowskyOuterInv 1 = 1 := by simp [joukowskyOuterInv_def]

/-- At $z = -1$, `Complex.joukowskyOuterInv` evaluates to $-1$. -/
@[simp, grind =]
theorem joukowskyOuterInv_neg_one : joukowskyOuterInv (-1) = -1 := by
  rw [joukowskyOuterInv_def]; norm_num [Complex.sqrt]

private lemma joukowskyOuterInv_eq_mobius {z : ℂ} (hz : z ≠ 1) :
    let s := Complex.sqrt ((z + 1) / (z - 1))
    s ≠ 1 ∧ joukowskyOuterInv z = (s + 1) / (s - 1) := by
  intro s; have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hs2 : s ^ 2 = (z + 1) / (z - 1) := Complex.sq_sqrt _
  have hs_ne1 : s ≠ 1 := fun h ↦ by
    have : (z + 1) / (z - 1) = 1 := by rw [← hs2, h, one_pow]
    rw [div_eq_one_iff_eq hz1] at this
    have : (2 : ℂ) = 0 := by linear_combination this
    norm_num at this
  have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
  have hrel : (z - 1) * (s + 1) * (s - 1) = 2 := by
    have : (z - 1) * (s ^ 2 - 1) = 2 := by rw [hs2]; field_simp [hz1]; ring
    linear_combination this
  refine ⟨hs_ne1, ?_⟩
  rw [joukowskyOuterInv_def]; change z + (z - 1) * s = (s + 1) / (s - 1)
  rw [show z + (z - 1) * s = 1 + (z - 1) * (s + 1) by ring, (eq_div_iff hs_sub).mpr hrel]
  field_simp [hs_sub]; ring

private lemma norm_add_one_sq_sub_norm_sub_one_sq (s : ℂ) :
    ‖s + 1‖ ^ 2 - ‖s - 1‖ ^ 2 = 4 * s.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; ring

private lemma div_mem_slitPlane_iff {z : ℂ} (hz : z ≠ 1) :
    (z + 1) / (z - 1) ∈ Complex.slitPlane ↔ z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
  have hpos : 0 < Complex.normSq (z - 1) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hz)
  have hre : ((z + 1) / (z - 1)).re = (z.re ^ 2 + z.im ^ 2 - 1) / Complex.normSq (z - 1) := by
    rw [Complex.div_re]; simp; ring
  have him : ((z + 1) / (z - 1)).im = (-2 * z.im) / Complex.normSq (z - 1) := by
    rw [Complex.div_im]; simp; ring
  rw [Complex.mem_slitPlane_iff, hre, him, div_pos_iff_of_pos_right hpos, div_ne_zero_iff]
  constructor
  · rintro (h | ⟨him0, _⟩) ⟨x, hx, rfl⟩
    · simp only [Complex.ofReal_re, Complex.ofReal_im] at h; nlinarith [hx.1, hx.2]
    · simp at him0
  · intro hnot; by_cases him0 : z.im = 0
    · left; by_contra hle; push Not at hle
      exact hnot ⟨z.re, ⟨by nlinarith, by nlinarith⟩, Complex.ext rfl him0.symm⟩
    · exact Or.inr ⟨mul_ne_zero (by norm_num) him0, ne_of_gt hpos⟩

/-- Quadratic relation $(\varphi(z) - z)^2 = z^2 - 1$ on all of $\mathbb{C}$. -/
theorem joukowskyOuterInv_sub_sq (z : ℂ) : (joukowskyOuterInv z - z) ^ 2 = z ^ 2 - 1 := by
  by_cases hz : z = 1
  · subst hz; simp
  · rw [joukowskyOuterInv_def, add_sub_cancel_left, mul_pow, Complex.sq_sqrt]
    field_simp [sub_ne_zero.mpr hz]; ring

/-- Everywhere on $\mathbb{C}$, $1 \le \|\varphi(z)\|$. -/
theorem one_le_norm_joukowskyOuterInv (z : ℂ) : 1 ≤ ‖joukowskyOuterInv z‖ := by
  by_cases hz : z = 1
  · subst hz; simp
  · obtain ⟨hs1, hmob⟩ := joukowskyOuterInv_eq_mobius hz
    set s := Complex.sqrt ((z + 1) / (z - 1))
    rw [hmob, norm_div, one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))]
    have hre : 0 ≤ s.re := Complex.sqrt_re_nonneg _
    have hdiff := norm_add_one_sq_sub_norm_sub_one_sq s
    nlinarith [norm_nonneg (s + 1), norm_nonneg (s - 1)]

/-- The outer Joukowsky inverse never vanishes on $\mathbb{C}$. -/
theorem joukowskyOuterInv_ne_zero (z : ℂ) : joukowskyOuterInv z ≠ 0 := fun h ↦ by
  have := one_le_norm_joukowskyOuterInv z; rw [h, norm_zero] at this; norm_num at this

/-- Right-inverse identity $J(\varphi(z)) = z$ for all $z \in \mathbb{C}$. -/
@[simp, grind =]
theorem joukowsky_joukowskyOuterInv (z : ℂ) : joukowsky (joukowskyOuterInv z) = z := by
  rw [joukowsky_def]; field_simp [joukowskyOuterInv_ne_zero z]
  linear_combination joukowskyOuterInv_sub_sq z

/-- The norm of `Complex.joukowskyOuterInv z` equals `Complex.joukowskyOuterRadius z`. -/
theorem norm_joukowskyOuterInv_eq_joukowskyOuterRadius (z : ℂ) :
    ‖joukowskyOuterInv z‖ = joukowskyOuterRadius z :=
  (joukowskyOuterRadius_eq_norm_of_one_le (one_le_norm_joukowskyOuterInv z)
    (joukowsky_joukowskyOuterInv z)).symm

/-- Strict exterior characterization: $1 < \|\varphi(z)\|$ iff $z \notin [-1, 1]$. -/
theorem one_lt_norm_joukowskyOuterInv_iff (z : ℂ) :
    1 < ‖joukowskyOuterInv z‖ ↔ z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
  by_cases hz : z = 1
  · subst hz; simp only [joukowskyOuterInv_one, norm_one, lt_self_iff_false, false_iff, not_not]
    exact ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩
  · obtain ⟨hs1, hmob⟩ := joukowskyOuterInv_eq_mobius hz
    set s := Complex.sqrt ((z + 1) / (z - 1))
    rw [hmob, norm_div, one_lt_div (norm_pos_iff.mpr (sub_ne_zero.mpr hs1)),
      ← div_mem_slitPlane_iff hz, ← Complex.sqrt_re_pos_iff]
    change ‖s - 1‖ < ‖s + 1‖ ↔ 0 < s.re; have hdiff := norm_add_one_sq_sub_norm_sub_one_sq s
    constructor <;> intro h <;> nlinarith [norm_nonneg (s - 1), norm_nonneg (s + 1)]

/-- Left-inverse identity $\varphi(J(w)) = w$ on $\{w \in \mathbb{C} : 1 < \|w\|\}$. -/
theorem joukowskyOuterInv_joukowsky_of_one_lt_norm {w : ℂ} (hw : 1 < ‖w‖) :
    joukowskyOuterInv (joukowsky w) = w := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hw; linarith
  rcases (joukowsky_eq_joukowsky_iff (joukowskyOuterInv_ne_zero _) hw0).mp
      (joukowsky_joukowskyOuterInv _) with heq | hmul
  · exact heq
  · have h1 := one_le_norm_joukowskyOuterInv (joukowsky w)
    have hprod : ‖joukowskyOuterInv (joukowsky w)‖ * ‖w‖ = 1 := by rw [← norm_mul, hmul, norm_one]
    nlinarith

/-- On $[-1, 1] \subset \mathbb{C}$, `Complex.joukowskyOuterInv` has unit modulus. -/
theorem norm_joukowskyOuterInv_of_mem_ofReal_Icc {z : ℂ}
    (hz : z ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    ‖joukowskyOuterInv z‖ = 1 := by
  refine le_antisymm ?_ (one_le_norm_joukowskyOuterInv z)
  by_contra! hlt
  exact ((one_lt_norm_joukowskyOuterInv_iff z).mp hlt) hz

/-- The Joukowsky map restricts to a bijection from `{w : ℂ | 1 < ‖w‖}` onto
$\mathbb{C} \setminus [-1, 1]$. -/
theorem bijOn_joukowsky_outer :
    Set.BijOn joukowsky (Metric.closedBall (0 : ℂ) 1)ᶜ
      (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ := by
  refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun z hz ↦ ?_⟩
  · have hw1 : 1 < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    rw [Set.mem_compl_iff, ← one_lt_norm_joukowskyOuterInv_iff,
      joukowskyOuterInv_joukowsky_of_one_lt_norm hw1]
    exact hw1
  · have hw₁' : 1 < ‖w₁‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw₁
    have hw₂' : 1 < ‖w₂‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw₂
    rw [← joukowskyOuterInv_joukowsky_of_one_lt_norm hw₁',
      ← joukowskyOuterInv_joukowsky_of_one_lt_norm hw₂', heq]
  · refine ⟨joukowskyOuterInv z, ?_, joukowsky_joukowskyOuterInv z⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using
      (one_lt_norm_joukowskyOuterInv_iff z).mpr hz

/-- `Complex.joukowskyOuterInv` maps $\mathbb{C} \setminus [-1, 1]$ bijectively onto
`{w : ℂ | 1 < ‖w‖}`. -/
theorem bijOn_joukowskyOuterInv :
    Set.BijOn joukowskyOuterInv (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ
      (Metric.closedBall (0 : ℂ) 1)ᶜ := by
  refine ⟨fun z hz ↦ ?_, fun z₁ _ z₂ _ heq ↦ ?_, fun w hw ↦ ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using
      (one_lt_norm_joukowskyOuterInv_iff z).mpr hz
  · rw [← joukowsky_joukowskyOuterInv z₁, ← joukowsky_joukowskyOuterInv z₂, heq]
  · have hw1 : 1 < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    exact ⟨joukowsky w, bijOn_joukowsky_outer.mapsTo hw,
      joukowskyOuterInv_joukowsky_of_one_lt_norm hw1⟩

/-- Odd symmetry $\varphi(-z) = -\varphi(z)$ on $\mathbb{C} \setminus [-1, 1]$. -/
theorem joukowskyOuterInv_neg {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    joukowskyOuterInv (-z) = -joukowskyOuterInv z := by
  have hw : 1 < ‖-joukowskyOuterInv z‖ := by
    rw [norm_neg]; exact (one_lt_norm_joukowskyOuterInv_iff z).mpr hz
  have hJ : joukowsky (-joukowskyOuterInv z) = -z := by
    rw [joukowsky_neg, joukowsky_joukowskyOuterInv]
  rw [← hJ]
  exact joukowskyOuterInv_joukowsky_of_one_lt_norm hw

/-- The complement $\mathbb{C} \setminus [-1, 1]$ is open in $\mathbb{C}$. -/
theorem isOpen_compl_ofReal_Icc : IsOpen (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ :=
  (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl

private lemma joukowskyOuterInv_sub_inv_ne_zero {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    joukowskyOuterInv z - (joukowskyOuterInv z)⁻¹ ≠ 0 := fun h ↦ by
  set w := joukowskyOuterInv z; have hw1 : 1 < ‖w‖ := (one_lt_norm_joukowskyOuterInv_iff z).mpr hz
  have hsq : w ^ 2 = 1 := by
    have hm := congrArg (· * w) h
    rwa [sub_mul, inv_mul_cancel₀ (joukowskyOuterInv_ne_zero z), zero_mul, sub_eq_zero, ← sq] at hm
  have hn : ‖w‖ ^ 2 = 1 := by rw [← norm_pow, hsq, norm_one]
  nlinarith

/-- `Complex.joukowskyOuterInv` is complex differentiable at every point outside $[-1, 1]$. -/
theorem differentiableAt_joukowskyOuterInv {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    DifferentiableAt ℂ joukowskyOuterInv z := by
  have hz1 : z ≠ 1 := fun h ↦ hz (h ▸ ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩)
  have hrat : DifferentiableAt ℂ (fun ζ : ℂ ↦ (ζ + 1) / (ζ - 1)) z :=
    (differentiableAt_id.add (differentiableAt_const 1)).div
      (differentiableAt_id.sub (differentiableAt_const 1)) (sub_ne_zero.mpr hz1)
  have hsqrt : DifferentiableAt ℂ (fun ζ : ℂ ↦ Complex.sqrt ((ζ + 1) / (ζ - 1))) z := by
    simpa [Function.comp_def] using
      (Complex.differentiableAt_sqrt ((div_mem_slitPlane_iff hz1).mpr hz)).comp z hrat
  rw [show joukowskyOuterInv = fun ζ : ℂ ↦ ζ + (ζ - 1) * Complex.sqrt ((ζ + 1) / (ζ - 1)) by
    ext ζ; exact joukowskyOuterInv_def ζ]
  exact differentiableAt_id.add ((differentiableAt_id.sub (differentiableAt_const 1)).mul hsqrt)

/-- `Complex.joukowskyOuterInv` is holomorphic on $\mathbb{C} \setminus [-1, 1]$. -/
theorem differentiableOn_joukowskyOuterInv :
    DifferentiableOn ℂ joukowskyOuterInv (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ :=
  fun _ hz ↦ (differentiableAt_joukowskyOuterInv hz).differentiableWithinAt

/-- `Complex.joukowskyOuterInv` is complex analytic at every point outside $[-1, 1]$. -/
theorem analyticAt_joukowskyOuterInv {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) : AnalyticAt ℂ joukowskyOuterInv z :=
  differentiableOn_joukowskyOuterInv.analyticOnNhd isOpen_compl_ofReal_Icc z hz

/-- Explicit derivative $\varphi'(z) = 2\varphi(z) / (\varphi(z) - \varphi(z)^{-1})$ on
$\mathbb{C} \setminus [-1, 1]$. -/
theorem hasDerivAt_joukowskyOuterInv {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    HasDerivAt joukowskyOuterInv
      (2 * joukowskyOuterInv z / (joukowskyOuterInv z - (joukowskyOuterInv z)⁻¹)) z := by
  set w := joukowskyOuterInv z; have hw0 : w ≠ 0 := joukowskyOuterInv_ne_zero z
  have hdiff := (differentiableAt_joukowskyOuterInv hz).hasDerivAt
  have hJ : HasDerivAt joukowsky ((1 - w⁻¹ ^ 2) / 2) w := by
    rw [show joukowsky = fun ζ : ℂ ↦ (ζ + ζ⁻¹) / 2 by ext ζ; exact joukowsky_def ζ]
    exact (((hasDerivAt_id w).fun_add (hasDerivAt_inv hw0)).div_const 2).congr_deriv
      (by rw [inv_pow]; ring)
  have hcomp := hJ.comp z hdiff
  rw [show joukowsky ∘ joukowskyOuterInv = id by
    ext ζ; exact joukowsky_joukowskyOuterInv ζ] at hcomp
  have heq : ((1 - w⁻¹ ^ 2) / 2) * deriv joukowskyOuterInv z = 1 := hcomp.unique (hasDerivAt_id z)
  have hd : deriv joukowskyOuterInv z = 2 * w / (w - w⁻¹) := by
    rw [show (1 - w⁻¹ ^ 2) / 2 = (w - w⁻¹) / (2 * w) by field_simp [hw0]] at heq
    rw [eq_div_iff (joukowskyOuterInv_sub_inv_ne_zero hz)]
    have hm := congrArg (2 * w * ·) heq
    rwa [mul_one, ← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hw0), mul_comm] at hm
  rwa [hd] at hdiff

/-- Algebraic differential identity $(z^2 - 1)(\varphi'(z)/\varphi(z))^2 = 1$ for
$z \notin [-1, 1]$. -/
theorem deriv_joukowskyOuterInv_div_sq {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    (z ^ 2 - 1) * (deriv joukowskyOuterInv z / joukowskyOuterInv z) ^ 2 = 1 := by
  set w := joukowskyOuterInv z; have hw0 : w ≠ 0 := joukowskyOuterInv_ne_zero z
  have hz2 : z ^ 2 - 1 = (w - w⁻¹) ^ 2 / 4 := by
    rw [show z = (w + w⁻¹) / 2 by rw [← joukowsky_def, joukowsky_joukowskyOuterInv]]
    linear_combination mul_inv_cancel₀ hw0
  have hratio : deriv joukowskyOuterInv z / w = 2 / (w - w⁻¹) := by
    rw [(hasDerivAt_joukowskyOuterInv hz).deriv, div_div, mul_div_mul_right _ _ hw0]
  rw [hz2, hratio, div_pow, div_mul_div_comm]
  calc (w - w⁻¹) ^ 2 * 2 ^ 2 / (4 * (w - w⁻¹) ^ 2) =
        (4 * (w - w⁻¹) ^ 2) / (4 * (w - w⁻¹) ^ 2) := by ring
    _ = 1 := div_self
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 (joukowskyOuterInv_sub_inv_ne_zero hz)))

/-- Asymptotic normalization at infinity: $\varphi(z) / z \to 2$ along `Bornology.cobounded ℂ`. -/
theorem tendsto_joukowskyOuterInv_div_id :
    Tendsto (fun z : ℂ ↦ joukowskyOuterInv z / z) (Bornology.cobounded ℂ) (𝓝 (2 : ℂ)) := by
  have hdiff : Tendsto (fun z : ℂ ↦ joukowskyOuterInv z / z - 2)
      (Bornology.cobounded ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_norm_cobounded_atTop.inv_tendsto_atTop (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with
      z hz
    have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz; linarith
    have hJ : (joukowskyOuterInv z + (joukowskyOuterInv z)⁻¹) / 2 = z := by
      rw [← joukowsky_def, joukowsky_joukowskyOuterInv]
    have hid : joukowskyOuterInv z / z - 2 = -((joukowskyOuterInv z)⁻¹ / z) := by
      have h1 : joukowskyOuterInv z + (joukowskyOuterInv z)⁻¹ = 2 * z := by
        linear_combination 2 * hJ
      field_simp [hz0]; linear_combination h1
    rw [hid, norm_neg, norm_div, norm_inv]
    have hinv : (‖joukowskyOuterInv z‖)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_norm_joukowskyOuterInv z)
    simpa [one_div] using div_le_div_of_nonneg_right hinv (norm_nonneg z)
  have h2 := hdiff.add_const (2 : ℂ)
  simpa using h2

/-- Behavior at infinity: $\varphi(R)/(2R) \to 1$ as $R \to +\infty$ along $\mathbb{R}$. -/
theorem tendsto_joukowskyOuterInv_div_two_mul :
    Tendsto (fun R : ℝ ↦ joukowskyOuterInv (R : ℂ) / (2 * (R : ℂ))) atTop (𝓝 1) := by
  have hinvR : Tendsto (fun R : ℝ ↦ ((R : ℂ))⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def, Complex.ofReal_inv] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have hnum : Tendsto (fun R : ℝ ↦ (1 : ℂ) + ((R : ℂ))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).add hinvR
  have hden : Tendsto (fun R : ℝ ↦ (1 : ℂ) - ((R : ℂ))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hinvR
  have hrat : Tendsto (fun R : ℝ ↦ ((R : ℂ) + 1) / ((R : ℂ) - 1)) atTop (𝓝 1) := by
    have hq := hnum.div hden one_ne_zero; rw [div_one] at hq; refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hR1 : (R : ℂ) - 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
    change ((1 : ℂ) + (R : ℂ)⁻¹) / ((1 : ℂ) - (R : ℂ)⁻¹) = ((R : ℂ) + 1) / ((R : ℂ) - 1)
    field_simp [hR0, hR1]
  have hsqrt : Tendsto (fun R : ℝ ↦ Complex.sqrt (((R : ℂ) + 1) / ((R : ℂ) - 1))) atTop (𝓝 1) := by
    simpa [Function.comp_def, show Complex.sqrt 1 = 1 by simp [Complex.sqrt]] using
      (Complex.continuousAt_sqrt (Or.inl (by norm_num))).tendsto.comp hrat
  have hcoeff : Tendsto (fun R : ℝ ↦ ((R : ℂ) - 1) / (2 * (R : ℂ))) atTop (𝓝 (1 / 2 : ℂ)) := by
    refine (hden.div_const 2).congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hR)]
  have hsum : Tendsto (fun R : ℝ ↦ (1 / 2 : ℂ) + (((R : ℂ) - 1) / (2 * (R : ℂ))) *
      Complex.sqrt (((R : ℂ) + 1) / ((R : ℂ) - 1))) atTop (𝓝 1) := by
    convert (tendsto_const_nhds (x := (1 / 2 : ℂ))).add (hcoeff.mul hsqrt) using 1; norm_num
  refine hsum.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [joukowskyOuterInv_def]; field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hR)]

/-- Concrete evaluation $\varphi(2) = 2 + \sqrt{3}$. -/
theorem joukowskyOuterInv_two : joukowskyOuterInv 2 = ((2 + Real.sqrt 3 : ℝ) : ℂ) := by
  rw [joukowskyOuterInv_def, show ((2 : ℂ) + 1) / ((2 : ℂ) - 1) = ((3 : ℝ) : ℂ) by norm_num,
    show Complex.sqrt ((3 : ℝ) : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) by
      rw [Complex.sqrt, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_eq_rpow]; norm_num]
  push_cast; ring

end Complex
