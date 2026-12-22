module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complex Quadratic Transform for Fractional Programming

Single-ratio complex fractional programs of the form
$$\max_{x \in S} \frac{\|f(x)\|^2}{g(x)} \qquad (g(x) > 0)$$
admit an equivalent variational reformulation via the Shen--Yu quadratic transform
$$\Phi(v, x) := \|v\|^2 g(x) - 2\,\Re(\overline{v}\,f(x)), \qquad (v, x) \in \mathbb{C} \times S.$$
Completing the square in the complex auxiliary variable $v \in \mathbb{C}$ yields
$$\Phi(v, x) = g(x)\,\left\|v - \frac{f(x)}{g(x)}\right\|^2 - \frac{\|f(x)\|^2}{g(x)},$$
so $\min_{v \in \mathbb{C}} \Phi(v, x) = -\|f(x)\|^2 / g(x)$ is uniquely attained at
$v^*(x) = f(x) / g(x)$. Consequently, maximizing $\|f(x)\|^2 / g(x)$ over $S$ is equivalent to
minimizing $\Phi(v, x)$ over $\mathbb{C} \times S$, and the optimal values are negatives of one
another.

## Main declarations

- `Optimization.complexQuadraticTransform`: the transformed objective
  $\|v\|^2 g(x) - 2\,\Re(\overline{v}\,f(x))$.
- `Optimization.complexQuadraticTransform_eq_sub_sq`: square-completion identity for `g x ≠ 0`.
- `Optimization.neg_norm_sq_div_le_complexQuadraticTransform`: global lower bound in `v`.
- `Optimization.complexQuadraticTransform_minimizer`,
  `Optimization.isMinOn_complexQuadraticTransform_univ`,
  `Optimization.eq_div_of_complexQuadraticTransform_le`: exact value and uniqueness of the
  optimal auxiliary variable $v^*(x) = f(x) / g(x)$.
- `Optimization.isMaxOn_norm_sq_div_iff_isMinOn_complexQuadraticTransform`: equivalence of
  global maximizers of $\|f(x)\|^2 / g(x)$ on $S$ and global minimizers of $\Phi(v, x)$ on
  $\mathbb{C} \times S$.
- `Optimization.sSup_norm_sq_div_eq_neg_sInf_complexQuadraticTransform`: optimal-value duality.
- `Optimization.exists_real_restriction_fails_complex_qt`: sharpness counterexample showing why
  $v \in \mathbb{C}$ cannot be restricted to $v \in \mathbb{R}$.

## References

* K. Shen and W. Yu, "Fractional Programming for Communication Systems—Part I: Power Control and
  Beamforming," *IEEE Transactions on Signal Processing*, vol. 66, no. 10, pp. 2616–2630, 2018,
  Theorem 1.
* Yunlong Cai, Ming-Min Zhao, Kaidi Xu, Rui Zhang, *Intelligent Reflecting Surface Aided
  Full-Duplex Communication: Passive Beamforming and Deployment Design*, arXiv:2012.07218 (2020)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Optimization

section Core

variable {α : Type*}

/-- The complex quadratic transform objective
$\Phi(v, x) = \|v\|^2 g(x) - 2\,\Re(\overline{v}\,f(x))$ associated to a complex numerator
$f : \alpha \to \mathbb{C}$ and real denominator $g : \alpha \to \mathbb{R}$. -/
noncomputable def complexQuadraticTransform (f : α → ℂ) (g : α → ℝ) (v : ℂ) (x : α) : ℝ :=
  ‖v‖ ^ 2 * g x - 2 * (star v * f x).re

/-- Definitional unfolding of `complexQuadraticTransform`. -/
theorem complexQuadraticTransform_def (f : α → ℂ) (g : α → ℝ) (v : ℂ) (x : α) :
    complexQuadraticTransform f g v x = ‖v‖ ^ 2 * g x - 2 * (star v * f x).re :=
  rfl

/-- Evaluating the quadratic transform at `v = 0` yields `0`. -/
@[simp, grind =]
theorem complexQuadraticTransform_zero (f : α → ℂ) (g : α → ℝ) (x : α) :
    complexQuadraticTransform f g 0 x = 0 := by
  simp [complexQuadraticTransform_def]

/-- Evaluating the quadratic transform with zero numerator `f = 0` yields `‖v‖ ^ 2 * g x`. -/
@[simp, grind =]
theorem complexQuadraticTransform_zero_num (g : α → ℝ) (v : ℂ) (x : α) :
    complexQuadraticTransform (fun _ : α ↦ (0 : ℂ)) g v x = ‖v‖ ^ 2 * g x := by
  simp [complexQuadraticTransform_def]

/-- Square-completion identity for `complexQuadraticTransform` when `g x ≠ 0`:
$\|v\|^2 g(x) - 2\Re(\overline{v} f(x)) = g(x)\|v - f(x)/g(x)\|^2 - \|f(x)\|^2 / g(x)$. -/
theorem complexQuadraticTransform_eq_sub_sq (f : α → ℂ) (g : α → ℝ) (v : ℂ) {x : α}
    (hg : g x ≠ 0) :
    complexQuadraticTransform f g v x =
      g x * ‖v - f x / (g x : ℂ)‖ ^ 2 - ‖f x‖ ^ 2 / g x := by
  simp only [complexQuadraticTransform_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.ofReal_re,
    Complex.ofReal_im]
  field_simp [hg]
  ring

/-- Global lower bound in the auxiliary variable `v` when `0 < g x`:
$- \|f(x)\|^2 / g(x) \le \Phi(v, x)$ for all $v \in \mathbb{C}$. -/
theorem neg_norm_sq_div_le_complexQuadraticTransform (f : α → ℂ) (g : α → ℝ) (v : ℂ) {x : α}
    (hg : 0 < g x) :
    -(‖f x‖ ^ 2 / g x) ≤ complexQuadraticTransform f g v x := by
  rw [complexQuadraticTransform_eq_sub_sq f g v hg.ne']
  have hnonneg : 0 ≤ g x * ‖v - f x / (g x : ℂ)‖ ^ 2 := by positivity
  linarith

/-- Evaluating `complexQuadraticTransform` at the optimal multiplier $v^*(x) = f(x) / g(x)$
recovers $- \|f(x)\|^2 / g(x)$ whenever $g(x) \ne 0$. -/
@[simp]
theorem complexQuadraticTransform_minimizer (f : α → ℂ) (g : α → ℝ) {x : α} (hg : g x ≠ 0) :
    complexQuadraticTransform f g (f x / (g x : ℂ)) x = -(‖f x‖ ^ 2 / g x) := by
  rw [complexQuadraticTransform_eq_sub_sq f g _ hg]
  simp

/-- For fixed $x$ with $g(x) > 0$, $v^*(x) = f(x) / g(x)$ is a global minimizer of
$v \mapsto \Phi(v, x)$ over $\mathbb{C}$. -/
theorem isMinOn_complexQuadraticTransform_univ (f : α → ℂ) (g : α → ℝ) {x : α} (hg : 0 < g x) :
    IsMinOn (fun v ↦ complexQuadraticTransform f g v x) univ (f x / (g x : ℂ)) := by
  rw [isMinOn_univ_iff]
  intro v
  rw [complexQuadraticTransform_minimizer f g hg.ne']
  exact neg_norm_sq_div_le_complexQuadraticTransform f g v hg

/-- Uniqueness of the inner minimizer when $g(x) > 0$: any $v \in \mathbb{C}$ achieving
$\Phi(v, x) \le -\|f(x)\|^2 / g(x)$ equals $f(x) / g(x)$. -/
theorem eq_div_of_complexQuadraticTransform_le (f : α → ℂ) (g : α → ℝ) {v : ℂ} {x : α}
    (hg : 0 < g x) (hle : complexQuadraticTransform f g v x ≤ -(‖f x‖ ^ 2 / g x)) :
    v = f x / (g x : ℂ) := by
  rw [complexQuadraticTransform_eq_sub_sq f g v hg.ne'] at hle
  have hle0 : g x * ‖v - f x / (g x : ℂ)‖ ^ 2 ≤ 0 := by linarith
  have hsq0 : ‖v - f x / (g x : ℂ)‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hle0 hg
  have hnorm0 : ‖v - f x / (g x : ℂ)‖ = 0 := by
    nlinarith [norm_nonneg (v - f x / (g x : ℂ))]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- **Global optimality equivalence for the complex quadratic transform.**
If $g(x) > 0$ on $S \subseteq \alpha$ and $x_0 \in S$, then $x_0$ maximizes $\|f(x)\|^2 / g(x)$
over $S$ if and only if $(f(x_0) / g(x_0), x_0)$ minimizes $\Phi(v, x)$ over
$\mathbb{C} \times S$. -/
theorem isMaxOn_norm_sq_div_iff_isMinOn_complexQuadraticTransform (f : α → ℂ) (g : α → ℝ)
    {S : Set α} (hg : ∀ x ∈ S, 0 < g x) {x₀ : α} (hx₀ : x₀ ∈ S) :
    IsMaxOn (fun x ↦ ‖f x‖ ^ 2 / g x) S x₀ ↔
      IsMinOn (fun p : ℂ × α ↦ complexQuadraticTransform f g p.1 p.2)
        (univ ×ˢ S) (f x₀ / (g x₀ : ℂ), x₀) := by
  constructor
  · intro hmax p hp
    have hx : p.2 ∈ S := hp.2
    have hgx₀ : 0 < g x₀ := hg x₀ hx₀
    have hgx : 0 < g p.2 := hg p.2 hx
    have h1 : ‖f p.2‖ ^ 2 / g p.2 ≤ ‖f x₀‖ ^ 2 / g x₀ := hmax hx
    have h2 : -(‖f x₀‖ ^ 2 / g x₀) ≤ -(‖f p.2‖ ^ 2 / g p.2) := neg_le_neg h1
    have h3 : -(‖f p.2‖ ^ 2 / g p.2) ≤ complexQuadraticTransform f g p.1 p.2 :=
      neg_norm_sq_div_le_complexQuadraticTransform f g p.1 hgx
    have hmin_val := complexQuadraticTransform_minimizer f g hgx₀.ne'
    change complexQuadraticTransform f g (f x₀ / (g x₀ : ℂ)) x₀ ≤
      complexQuadraticTransform f g p.1 p.2
    linarith
  · intro hmin x hx
    have hgx₀ : 0 < g x₀ := hg x₀ hx₀
    have hgx : 0 < g x := hg x hx
    have hstep :
        complexQuadraticTransform f g (f x₀ / (g x₀ : ℂ)) x₀ ≤
          complexQuadraticTransform f g (f x / (g x : ℂ)) x :=
      hmin (a := (f x / (g x : ℂ), x)) ⟨mem_univ _, hx⟩
    rw [complexQuadraticTransform_minimizer f g hgx₀.ne',
      complexQuadraticTransform_minimizer f g hgx.ne'] at hstep
    change ‖f x‖ ^ 2 / g x ≤ ‖f x₀‖ ^ 2 / g x₀
    linarith

/-- **Optimal-value duality.** When $S$ is nonempty, $g > 0$ on $S$, and the ratio image is
bounded above on $S$, the supremum of $\|f(x)\|^2 / g(x)$ on $S$ equals the negative infimum of
$\Phi(v, x)$ on $\mathbb{C} \times S$. -/
theorem sSup_norm_sq_div_eq_neg_sInf_complexQuadraticTransform (f : α → ℂ) (g : α → ℝ)
    {S : Set α} (hne : S.Nonempty) (hg : ∀ x ∈ S, 0 < g x)
    (hbdd : BddAbove ((fun x ↦ ‖f x‖ ^ 2 / g x) '' S)) :
    sSup ((fun x ↦ ‖f x‖ ^ 2 / g x) '' S) =
      -sInf ((fun p : ℂ × α ↦ complexQuadraticTransform f g p.1 p.2) '' (univ ×ˢ S)) := by
  have hne_prod :
      ((fun p : ℂ × α ↦ complexQuadraticTransform f g p.1 p.2) '' (univ ×ˢ S)).Nonempty := by
    rcases hne with ⟨x₀, hx₀⟩
    exact ⟨_, ⟨(0, x₀), ⟨mem_univ _, hx₀⟩, rfl⟩⟩
  rcases hbdd with ⟨M, hM⟩
  have hbdd_below :
      BddBelow ((fun p : ℂ × α ↦ complexQuadraticTransform f g p.1 p.2) '' (univ ×ˢ S)) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨⟨v, x⟩, ⟨_, hx⟩, rfl⟩
    have hleM : ‖f x‖ ^ 2 / g x ≤ M := hM ⟨x, hx, rfl⟩
    linarith [neg_norm_sq_div_le_complexQuadraticTransform f g v (hg x hx)]
  apply le_antisymm
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hinf_le :
        sInf ((fun p : ℂ × α ↦ complexQuadraticTransform f g p.1 p.2) '' (univ ×ˢ S)) ≤
          complexQuadraticTransform f g (f x / (g x : ℂ)) x :=
      csInf_le hbdd_below ⟨(f x / (g x : ℂ), x), ⟨mem_univ _, hx⟩, rfl⟩
    rw [complexQuadraticTransform_minimizer f g (hg x hx).ne'] at hinf_le
    linarith
  · rw [neg_le]
    refine le_csInf hne_prod ?_
    rintro _ ⟨⟨v, x⟩, ⟨_, hx⟩, rfl⟩
    have hle_sup : ‖f x‖ ^ 2 / g x ≤ sSup ((fun y ↦ ‖f y‖ ^ 2 / g y) '' S) :=
      le_csSup ⟨M, hM⟩ ⟨x, hx, rfl⟩
    linarith [neg_norm_sq_div_le_complexQuadraticTransform f g v (hg x hx)]

end Core

/-! ### Sharpness Counterexample -/

section Sharpness

/-- **Sharpness counterexample: real restriction fails for non-real numerator.**
For $f(()) = i$ and $g(()) = 1$, $\|f(())\|^2 / g(()) = 1$, so the true complex minimum is
$-1$ (attained at $v^* = i$), whereas restricting the auxiliary variable to $v \in \mathbb{R}$
gives $\Phi(t, ()) = t^2 \ge 0 > -1$ for every $t \in \mathbb{R}$. -/
theorem exists_real_restriction_fails_complex_qt :
    ∃ (f : Unit → ℂ) (g : Unit → ℝ),
      0 < g () ∧
      complexQuadraticTransform f g (f () / (g () : ℂ)) () = -1 ∧
      ∀ t : ℝ, 0 ≤ complexQuadraticTransform f g (t : ℂ) () := by
  refine ⟨fun _ ↦ Complex.I, fun _ ↦ 1, zero_lt_one, ?_, ?_⟩
  · simp [complexQuadraticTransform_def]
    norm_num
  · intro t
    simp only [complexQuadraticTransform_def, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      mul_one, Complex.star_def, Complex.conj_ofReal, sub_nonneg]
    have hre : ((t : ℂ) * Complex.I).re = 0 := by simp
    rw [hre]
    nlinarith

end Sharpness

end Optimization
