module

public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Schwarzian Derivatives, Negative Schwarzian Closure, and Singer's Theorem

This module develops the totalized Schwarzian derivative over nontrivially normed fields, bridges
its complex specialization to `TauCeti.schwarzian`, proves the $C^3$ cocycle chain rule, Möbius
vanishing and postcomposition invariance, and composition/iterate closure of negative and
nonpositive Schwarzian predicates on $\mathbb{R}$, establishes Singer's derivative minimum
principle, branch fixed-point bounds, and attracting periodic basin obstruction on compact
intervals, and exhibits quadratic negative-Schwarzian families and a positive-Schwarzian cubic
sharpness witness.

## Main declarations

- `Dynamics.schwarzian`, `Dynamics.schwarzian_def`, `Dynamics.schwarzian_of_deriv_eq_zero`,
  `Dynamics.schwarzian_congr_nhds`, `Dynamics.schwarzian_eq_common_denom`: totalized Schwarzian
  derivative over a nontrivially normed field, critical vanishing, germ congruence, and common
  denominator formula.
- `Dynamics.HasNegSchwarzianOn`, `Dynamics.HasNonposSchwarzianOn`: $C^3$ negative and nonpositive
  Schwarzian predicates on subsets of $\mathbb{R}$, with monotonicity, composition, and iterate
  closure.
- `Dynamics.schwarzian_complex_eq`, `Dynamics.schwarzian_comp`, `Dynamics.schwarzian_moebius`,
  `Dynamics.schwarzian_moebius_comp`: complex bridge to `TauCeti.schwarzian`, $C^3$ cocycle chain
  rule, and Möbius invariance on $\mathbb{R}$.
- `Dynamics.HasNegSchwarzianOn.not_isLocalMin_abs_deriv`,
  `Dynamics.HasNegSchwarzianOn.min_abs_deriv_lt`,
  `Dynamics.HasNegSchwarzianOn.ncard_fixedPoints_inter_Icc_le_three`,
  `Dynamics.HasNegSchwarzianOn.ncard_fixedPoints_inter_Icc_le_one`,
  `Dynamics.HasNegSchwarzianOn.exists_critical_pt_of_periodic_attracting`: Singer's derivative
  minimum principle, branch fixed-point bounds, and attracting periodic point obstruction.
- `Dynamics.schwarzian_quadratic`, `Dynamics.hasNegSchwarzianOn_quadratic`,
  `Dynamics.cubicPosSchwarzianWitness`, `Dynamics.exists_hasNegSchwarzianOn_univ`,
  `Dynamics.exists_not_hasNegSchwarzianOn_Icc`, `Dynamics.exists_not_hasNonposSchwarzianOn_Icc`:
  quadratic negative-Schwarzian family, positive Schwarzian cubic sharpness witness, and
  non-vacuity/non-tautology witnesses.

## Source correspondence

- Section `sec:schwarzian-singer`: `Dynamics.schwarzian`, `Dynamics.HasNegSchwarzianOn`,
  `Dynamics.HasNonposSchwarzianOn`
- Definition `def:schwarzian`: `Dynamics.schwarzian`, `Dynamics.schwarzian_def`,
  `Dynamics.schwarzian_of_deriv_eq_zero`, `Dynamics.schwarzian_congr_nhds`,
  `Dynamics.schwarzian_eq_common_denom`, `Dynamics.HasNegSchwarzianOn`,
  `Dynamics.hasNegSchwarzianOn_def`, `Dynamics.hasNegSchwarzianOn_iff`,
  `Dynamics.HasNonposSchwarzianOn`, `Dynamics.hasNonposSchwarzianOn_def`,
  `Dynamics.hasNonposSchwarzianOn_iff`, `Dynamics.HasNegSchwarzianOn.contDiffAt`,
  `Dynamics.HasNegSchwarzianOn.schwarzian_lt_zero`,
  `Dynamics.HasNegSchwarzianOn.hasNonposSchwarzianOn`, `Dynamics.HasNegSchwarzianOn.mono`,
  `Dynamics.HasNonposSchwarzianOn.mono`
- Proposition `prop:schwarzian-cocycle-closure`: `Dynamics.schwarzian_complex_eq`,
  `Dynamics.schwarzian_complex_eq_div`, `Dynamics.deriv_comp_eq_zero_of_deriv_eq_zero`,
  `Dynamics.schwarzian_comp_eq_zero_of_deriv_eq_zero`, `Dynamics.schwarzian_comp`,
  `Dynamics.contDiffAt_moebius`, `Dynamics.contDiffAt_three_moebius`, `Dynamics.deriv_moebius`,
  `Dynamics.deriv_moebius_ne_zero`, `Dynamics.schwarzian_moebius`,
  `Dynamics.schwarzian_moebius_comp`, `Dynamics.HasNegSchwarzianOn.comp`,
  `Dynamics.HasNonposSchwarzianOn.comp`, `Dynamics.schwarzian_id`,
  `Dynamics.hasNonposSchwarzianOn_id`, `Dynamics.HasNegSchwarzianOn.iterate`,
  `Dynamics.HasNonposSchwarzianOn.iterate`
- Theorem `thm:singer-minimum-principle`:
  `Dynamics.HasNegSchwarzianOn.not_isLocalMin_abs_deriv`,
  `Dynamics.HasNegSchwarzianOn.min_abs_deriv_lt`,
  `Dynamics.HasNegSchwarzianOn.min_abs_deriv_le`,
  `Dynamics.HasNegSchwarzianOn.not_exists_four_fixedPoints_Icc`,
  `Dynamics.HasNegSchwarzianOn.ncard_fixedPoints_inter_Icc_le_three`,
  `Dynamics.HasNegSchwarzianOn.subsingleton_fixedPoints_inter_Icc`,
  `Dynamics.HasNegSchwarzianOn.ncard_fixedPoints_inter_Icc_le_one`,
  `Dynamics.HasNegSchwarzianOn.exists_critical_pt_of_periodic_attracting`
- Proposition `prop:schwarzian-witnesses`: `Dynamics.schwarzian_quadratic`,
  `Dynamics.hasNegSchwarzianOn_quadratic`, `Dynamics.cubicPosSchwarzianWitness`,
  `Dynamics.cubicPosSchwarzianWitness_def`, `Dynamics.cubicPosSchwarzianWitness_apply`,
  `Dynamics.one_le_deriv_cubicPosSchwarzianWitness`,
  `Dynamics.deriv_cubicPosSchwarzianWitness_pos`,
  `Dynamics.schwarzian_cubicPosSchwarzianWitness_zero`,
  `Dynamics.abs_deriv_cubicPosSchwarzianWitness_zero_lt_min`,
  `Dynamics.exists_hasNegSchwarzianOn_univ`, `Dynamics.exists_not_hasNegSchwarzianOn_Icc`,
  `Dynamics.exists_not_hasNonposSchwarzianOn_Icc`

## References

* J. -F. Pommaret, *How Many Structure Constants Do Exist in Riemannian Geometry*,
  arXiv:2105.15126 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology Set

namespace Dynamics

section Field

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The totalized Schwarzian derivative
$S(f)(x) = f'''(x) / f'(x) - \frac{3}{2} (f''(x) / f'(x))^2$ of $f : \mathbb{K} \to \mathbb{K}$ at
$x \in \mathbb{K}$, vanishing at critical points $f'(x) = 0$ by field division totalization. -/
noncomputable def schwarzian (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  iteratedDeriv 3 f x / deriv f x - (3 / 2 : 𝕜) * (iteratedDeriv 2 f x / deriv f x) ^ 2

/-- Defining formula for `Dynamics.schwarzian`. -/
theorem schwarzian_def (f : 𝕜 → 𝕜) (x : 𝕜) :
    schwarzian f x =
      iteratedDeriv 3 f x / deriv f x - (3 / 2 : 𝕜) * (iteratedDeriv 2 f x / deriv f x) ^ 2 :=
  rfl

/-- At a critical point $f'(x) = 0$, the totalized Schwarzian derivative vanishes. -/
theorem schwarzian_of_deriv_eq_zero {f : 𝕜 → 𝕜} {x : 𝕜} (h : deriv f x = 0) :
    schwarzian f x = 0 := by simp [schwarzian_def, h]

/-- The Schwarzian derivative at $x$ depends only on the germ of $f$ at $x$. -/
theorem schwarzian_congr_nhds {f g : 𝕜 → 𝕜} {x : 𝕜} (h : f =ᶠ[nhds x] g) :
    schwarzian f x = schwarzian g x := by
  rw [schwarzian_def, schwarzian_def, h.deriv_eq, h.iteratedDeriv_eq 2, h.iteratedDeriv_eq 3]

/-- Over a characteristic-zero nontrivially normed field, the Schwarzian derivative equals
$(2 f'''(x) f'(x) - 3 f''(x)^2) / (2 f'(x)^2)$ everywhere (including at critical points). -/
theorem schwarzian_eq_common_denom [CharZero 𝕜] (f : 𝕜 → 𝕜) (x : 𝕜) :
    schwarzian f x =
      (2 * iteratedDeriv 3 f x * deriv f x - 3 * iteratedDeriv 2 f x ^ 2) /
        (2 * deriv f x ^ 2) := by
  rw [schwarzian_def]
  by_cases h : deriv f x = 0
  · simp [h]
  · field_simp

/-- The Schwarzian derivative of the identity map vanishes everywhere. -/
@[simp]
theorem schwarzian_id (x : 𝕜) : schwarzian id x = 0 := by
  rw [schwarzian_def]; simp [iteratedDeriv_id]

end Field

section ComplexBridge

/-- For $f : \mathbb{C} \to \mathbb{C}$, `Dynamics.schwarzian` coincides with
`TauCeti.schwarzian`. -/
@[simp]
theorem schwarzian_complex_eq (f : ℂ → ℂ) (z : ℂ) :
    schwarzian f z = TauCeti.schwarzian f z :=
  (TauCeti.schwarzian_eq_div_sub_sq f z).symm

/-- For $f : \mathbb{C} \to \mathbb{C}$, `Dynamics.schwarzian` coincides with the common-denominator
conformal Schwarzian quotient $(2 f'''(z) f'(z) - 3 f''(z)^2) / (2 f'(z)^2)$. -/
theorem schwarzian_complex_eq_div (f : ℂ → ℂ) (z : ℂ) :
    schwarzian f z =
      (2 * iteratedDeriv 3 f z * deriv f z - 3 * iteratedDeriv 2 f z ^ 2) / (2 * deriv f z ^ 2) :=
  schwarzian_eq_common_denom f z

end ComplexBridge

section RealPredicates

/-- A map $f : \mathbb{R} \to \mathbb{R}$ has negative Schwarzian on $U \subseteq \mathbb{R}$ if $f$
is $C^3$ at every point of $U$ and $S(f)(x) < 0$ whenever $x \in U$ and $f'(x) \ne 0$. -/
def HasNegSchwarzianOn (f : ℝ → ℝ) (U : Set ℝ) : Prop :=
  (∀ x ∈ U, ContDiffAt ℝ 3 f x) ∧ ∀ x ∈ U, deriv f x ≠ 0 → schwarzian f x < 0

/-- A map $f : \mathbb{R} \to \mathbb{R}$ has nonpositive Schwarzian on $U \subseteq \mathbb{R}$ if
$f$ is $C^3$ at every point of $U$ and $S(f)(x) \le 0$ whenever $x \in U$ and $f'(x) \ne 0$. -/
def HasNonposSchwarzianOn (f : ℝ → ℝ) (U : Set ℝ) : Prop :=
  (∀ x ∈ U, ContDiffAt ℝ 3 f x) ∧ ∀ x ∈ U, deriv f x ≠ 0 → schwarzian f x ≤ 0

/-- Defining proposition for `Dynamics.HasNegSchwarzianOn`. -/
theorem hasNegSchwarzianOn_def (f : ℝ → ℝ) (U : Set ℝ) :
    HasNegSchwarzianOn f U =
      ((∀ x ∈ U, ContDiffAt ℝ 3 f x) ∧ ∀ x ∈ U, deriv f x ≠ 0 → schwarzian f x < 0) := rfl

/-- Characterization of `Dynamics.HasNegSchwarzianOn`. -/
@[simp, grind =]
theorem hasNegSchwarzianOn_iff {f : ℝ → ℝ} {U : Set ℝ} :
    HasNegSchwarzianOn f U ↔
      (∀ x ∈ U, ContDiffAt ℝ 3 f x) ∧ ∀ x ∈ U, deriv f x ≠ 0 → schwarzian f x < 0 := Iff.rfl

/-- Defining proposition for `Dynamics.HasNonposSchwarzianOn`. -/
theorem hasNonposSchwarzianOn_def (f : ℝ → ℝ) (U : Set ℝ) :
    HasNonposSchwarzianOn f U =
      ((∀ x ∈ U, ContDiffAt ℝ 3 f x) ∧ ∀ x ∈ U, deriv f x ≠ 0 → schwarzian f x ≤ 0) := rfl

/-- Characterization of `Dynamics.HasNonposSchwarzianOn`. -/
@[simp, grind =]
theorem hasNonposSchwarzianOn_iff {f : ℝ → ℝ} {U : Set ℝ} :
    HasNonposSchwarzianOn f U ↔
      (∀ x ∈ U, ContDiffAt ℝ 3 f x) ∧ ∀ x ∈ U, deriv f x ≠ 0 → schwarzian f x ≤ 0 := Iff.rfl

/-- Pointwise $C^3$ regularity extracted from `Dynamics.HasNegSchwarzianOn`. -/
theorem HasNegSchwarzianOn.contDiffAt {f : ℝ → ℝ} {U : Set ℝ}
    (hf : HasNegSchwarzianOn f U) {x : ℝ} (hx : x ∈ U) : ContDiffAt ℝ 3 f x := hf.1 x hx

/-- Strict negativity of the Schwarzian derivative at noncritical points of $U$. -/
theorem HasNegSchwarzianOn.schwarzian_lt_zero {f : ℝ → ℝ} {U : Set ℝ}
    (hf : HasNegSchwarzianOn f U) {x : ℝ} (hx : x ∈ U) (hderiv : deriv f x ≠ 0) :
    schwarzian f x < 0 := hf.2 x hx hderiv

/-- Every map with negative Schwarzian on $U$ also has nonpositive Schwarzian on $U$. -/
theorem HasNegSchwarzianOn.hasNonposSchwarzianOn {f : ℝ → ℝ} {U : Set ℝ}
    (hf : HasNegSchwarzianOn f U) : HasNonposSchwarzianOn f U :=
  ⟨hf.1, fun x hx hderiv ↦ (hf.2 x hx hderiv).le⟩

/-- Monotonicity of `Dynamics.HasNegSchwarzianOn` under domain restriction $V \subseteq U$. -/
theorem HasNegSchwarzianOn.mono {f : ℝ → ℝ} {U V : Set ℝ} (hVU : V ⊆ U)
    (hf : HasNegSchwarzianOn f U) : HasNegSchwarzianOn f V :=
  ⟨fun x hx ↦ hf.1 x (hVU hx), fun x hx ↦ hf.2 x (hVU hx)⟩

/-- Monotonicity of `Dynamics.HasNonposSchwarzianOn` under domain restriction $V \subseteq U$. -/
theorem HasNonposSchwarzianOn.mono {f : ℝ → ℝ} {U V : Set ℝ} (hVU : V ⊆ U)
    (hf : HasNonposSchwarzianOn f U) : HasNonposSchwarzianOn f V :=
  ⟨fun x hx ↦ hf.1 x (hVU hx), fun x hx ↦ hf.2 x (hVU hx)⟩

end RealPredicates

section CocycleAndMoebius

/-- If $g$ is $C^3$ at $x$, $f$ is $C^3$ at $g(x)$, and $g'(x) = 0$, then $(f \circ g)'(x) = 0$. -/
theorem deriv_comp_eq_zero_of_deriv_eq_zero {f g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ 3 g x) (hf : ContDiffAt ℝ 3 f (g x)) (hg' : deriv g x = 0) :
    deriv (f ∘ g) x = 0 := by
  rw [deriv_comp x (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)), hg',
    mul_zero]

/-- If $g$ is $C^3$ at $x$, $f$ is $C^3$ at $g(x)$, and $g'(x) = 0$, then $S(f \circ g)(x) = 0$. -/
theorem schwarzian_comp_eq_zero_of_deriv_eq_zero {f g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ 3 g x) (hf : ContDiffAt ℝ 3 f (g x)) (hg' : deriv g x = 0) :
    schwarzian (f ∘ g) x = 0 :=
  schwarzian_of_deriv_eq_zero (deriv_comp_eq_zero_of_deriv_eq_zero hg hf hg')

/-- **Cocycle chain rule for the Schwarzian derivative on $\mathbb{R}$**: if $g$ is $C^3$ at $x$ and
$f$ is $C^3$ at $g(x)$ with $f'(g(x)) \ne 0$, then
$S(f \circ g)(x) = S(f)(g(x)) \cdot (g'(x))^2 + S(g)(x)$ (holding both when $g'(x) \ne 0$ and when
$g'(x) = 0$). -/
theorem schwarzian_comp {f g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ 3 g x) (hf : ContDiffAt ℝ 3 f (g x)) (hf' : deriv f (g x) ≠ 0) :
    schwarzian (f ∘ g) x = schwarzian f (g x) * deriv g x ^ 2 + schwarzian g x := by
  by_cases hg' : deriv g x = 0
  · rw [schwarzian_comp_eq_zero_of_deriv_eq_zero hg hf hg', schwarzian_of_deriv_eq_zero hg', hg']
    ring
  · have hfg1 : deriv (f ∘ g) =ᶠ[𝓝 x] fun y ↦ deriv f (g y) * deriv g y := by
      filter_upwards [hg.eventually (by norm_num),
        hg.continuousAt.eventually (hf.eventually (by norm_num))] with y hgy hfy
      exact deriv_comp y (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
    have hdf : ContDiffAt ℝ 2 (deriv f) (g x) := hf.derivWithin (by norm_num)
    have hdd_f : ContDiffAt ℝ 1 (deriv (deriv f)) (g x) := hdf.derivWithin (by norm_num)
    have hdg : ContDiffAt ℝ 2 (deriv g) x := hg.derivWithin (by norm_num)
    have hdd_g : ContDiffAt ℝ 1 (deriv (deriv g)) x := hdg.derivWithin (by norm_num)
    have hfg2_ev : deriv (deriv (f ∘ g)) =ᶠ[𝓝 x] fun y ↦
        deriv (deriv f) (g y) * deriv g y ^ 2 + deriv f (g y) * deriv (deriv g) y := by
      refine hfg1.deriv.trans ?_
      filter_upwards [hg.eventually (by norm_num), hdg.eventually (by norm_num),
        hg.continuousAt.eventually (hdf.eventually (by norm_num))] with y hgy hdgy hdfy
      have h1 : HasDerivAt (fun z ↦ deriv f (g z)) (deriv (deriv f) (g y) * deriv g y) y :=
        HasDerivAt.comp y (hdfy.differentiableAt (by norm_num)).hasDerivAt
          (hgy.differentiableAt (by norm_num)).hasDerivAt
      simpa only [sq, mul_assoc] using
        (h1.fun_mul (hdgy.differentiableAt (by norm_num)).hasDerivAt).deriv
    have hfg2 : iteratedDeriv 2 (f ∘ g) x =
        iteratedDeriv 2 f (g x) * deriv g x ^ 2 + deriv f (g x) * iteratedDeriv 2 g x := by
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]; exact hfg2_ev.eq_of_nhds
    have hfg3 : iteratedDeriv 3 (f ∘ g) x =
        iteratedDeriv 3 f (g x) * deriv g x ^ 3 +
          3 * iteratedDeriv 2 f (g x) * deriv g x * iteratedDeriv 2 g x +
          deriv f (g x) * iteratedDeriv 3 g x := by
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]
      rw [hfg2_ev.deriv_eq]
      have h1 : HasDerivAt (fun y ↦ deriv (deriv f) (g y))
          (deriv (deriv (deriv f)) (g x) * deriv g x) x :=
        HasDerivAt.comp x (hdd_f.differentiableAt (by norm_num)).hasDerivAt
          (hg.differentiableAt (by norm_num)).hasDerivAt
      have h2 := HasDerivAt.fun_pow (hdg.differentiableAt (by norm_num)).hasDerivAt 2
      have h3 : HasDerivAt (fun y ↦ deriv f (g y)) (deriv (deriv f) (g x) * deriv g x) x :=
        HasDerivAt.comp x (hdf.differentiableAt (by norm_num)).hasDerivAt
          (hg.differentiableAt (by norm_num)).hasDerivAt
      have h4 := (hdd_g.differentiableAt (by norm_num)).hasDerivAt
      have h5 : HasDerivAt
          (fun y ↦ deriv (deriv f) (g y) * deriv g y ^ 2 + deriv f (g y) * deriv (deriv g) y)
          ((deriv (deriv (deriv f)) (g x) * deriv g x * deriv g x ^ 2 +
            deriv (deriv f) (g x) * ((2 : ℕ) * deriv g x ^ (2 - 1) * deriv (deriv g) x)) +
            (deriv (deriv f) (g x) * deriv g x * deriv (deriv g) x +
              deriv f (g x) * deriv (deriv (deriv g)) x)) x :=
        (h1.fun_mul h2).add (h3.fun_mul h4)
      rw [h5.deriv]; push_cast; ring
    rw [schwarzian_def, schwarzian_def, schwarzian_def, hfg1.eq_of_nhds, hfg2, hfg3]
    field_simp; ring

/-- A real Möbius map $y \mapsto (a y + b) / (c y + d)$ is $C^\infty$ at every point where
$c x + d \ne 0$. -/
theorem contDiffAt_moebius {a b c d x : ℝ} (hden : c * x + d ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ (a * y + b) / (c * y + d)) x := by
  fun_prop (disch := exact hden)

/-- A real Möbius map $y \mapsto (a y + b) / (c y + d)$ is $C^3$ at every point where
$c x + d \ne 0$. -/
theorem contDiffAt_three_moebius {a b c d x : ℝ} (hden : c * x + d ≠ 0) :
    ContDiffAt ℝ 3 (fun y : ℝ ↦ (a * y + b) / (c * y + d)) x := by
  fun_prop (disch := exact hden)

/-- First derivative of a real Möbius transformation $y \mapsto (a y + b) / (c y + d)$ away from its
pole. -/
theorem deriv_moebius {a b c d x : ℝ} (hden : c * x + d ≠ 0) :
    deriv (fun y : ℝ ↦ (a * y + b) / (c * y + d)) x = (a * d - b * c) / (c * x + d) ^ 2 := by
  have h1 : HasDerivAt (fun y : ℝ ↦ a * y + b) a x := by
    simpa using (hasDerivAt_id x).const_mul a |>.add_const b
  have h2 : HasDerivAt (fun y : ℝ ↦ c * y + d) c x := by
    simpa using (hasDerivAt_id x).const_mul c |>.add_const d
  rw [(h1.fun_div h2 hden).deriv]; ring

/-- A nondegenerate real Möbius transformation ($a d - b c \ne 0$) has nonvanishing derivative at
every regular point $c x + d \ne 0$. -/
theorem deriv_moebius_ne_zero {a b c d x : ℝ} (hdet : a * d - b * c ≠ 0) (hden : c * x + d ≠ 0) :
    deriv (fun y : ℝ ↦ (a * y + b) / (c * y + d)) x ≠ 0 := by
  rw [deriv_moebius hden]; exact div_ne_zero hdet (pow_ne_zero 2 hden)

/-- The Schwarzian derivative of a real Möbius transformation $y \mapsto (a y + b) / (c y + d)$
vanishes at every regular point $c x + d \ne 0$ (both in the nondegenerate case $a d - b c \ne 0$
and in the constant degenerate case $a d - b c = 0$). -/
theorem schwarzian_moebius {a b c d x : ℝ} (hden : c * x + d ≠ 0) :
    schwarzian (fun y : ℝ ↦ (a * y + b) / (c * y + d)) x = 0 := by
  by_cases hdet : a * d - b * c = 0
  · refine schwarzian_of_deriv_eq_zero ?_
    rw [deriv_moebius hden, hdet, zero_div]
  · have hopen : ∀ᶠ y in 𝓝 x, c * y + d ≠ 0 :=
      ((continuousAt_id.const_mul c).add continuousAt_const).eventually_ne hden
    have hd1_ev : deriv (fun y : ℝ ↦ (a * y + b) / (c * y + d)) =ᶠ[𝓝 x]
        fun y ↦ (a * d - b * c) / (c * y + d) ^ 2 := hopen.mono fun y hy ↦ deriv_moebius hy
    have hd2_ev : deriv (deriv (fun y : ℝ ↦ (a * y + b) / (c * y + d))) =ᶠ[𝓝 x]
        fun y ↦ -2 * c * (a * d - b * c) / (c * y + d) ^ 3 := by
      refine hd1_ev.deriv.trans (hopen.mono fun y hy ↦ ?_)
      have hlin : HasDerivAt (fun z : ℝ ↦ c * z + d) c y := by
        simpa using (hasDerivAt_id y).const_mul c |>.add_const d
      rw [((hasDerivAt_const y (a * d - b * c)).fun_div
        (HasDerivAt.fun_pow hlin 2) (pow_ne_zero 2 hy)).deriv]
      push_cast; field_simp; ring
    have hd3 : deriv (deriv (deriv (fun y : ℝ ↦ (a * y + b) / (c * y + d)))) x =
        6 * c ^ 2 * (a * d - b * c) / (c * x + d) ^ 4 := by
      rw [hd2_ev.deriv_eq]
      have hlin : HasDerivAt (fun z : ℝ ↦ c * z + d) c x := by
        simpa using (hasDerivAt_id x).const_mul c |>.add_const d
      rw [((hasDerivAt_const x (-2 * c * (a * d - b * c))).fun_div
        (HasDerivAt.fun_pow hlin 3) (pow_ne_zero 3 hden)).deriv]
      push_cast; field_simp; ring
    have h2 : iteratedDeriv 2 (fun y : ℝ ↦ (a * y + b) / (c * y + d)) x =
        -2 * c * (a * d - b * c) / (c * x + d) ^ 3 := by
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]; exact hd2_ev.eq_of_nhds
    have h3 : iteratedDeriv 3 (fun y : ℝ ↦ (a * y + b) / (c * y + d)) x =
        6 * c ^ 2 * (a * d - b * c) / (c * x + d) ^ 4 := by
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]; exact hd3
    rw [schwarzian_def, hd1_ev.eq_of_nhds, h2, h3]; field_simp; ring

/-- Postcomposing a $C^3$ map $g : \mathbb{R} \to \mathbb{R}$ with a nondegenerate Möbius
transformation leaves its Schwarzian derivative unchanged at every point where $c g(x) + d \ne 0$.
-/
theorem schwarzian_moebius_comp {a b c d x : ℝ} {g : ℝ → ℝ}
    (hdet : a * d - b * c ≠ 0) (hg : ContDiffAt ℝ 3 g x) (hden : c * g x + d ≠ 0) :
    schwarzian (fun y ↦ (a * g y + b) / (c * g y + d)) x = schwarzian g x := by
  change schwarzian ((fun w : ℝ ↦ (a * w + b) / (c * w + d)) ∘ g) x = schwarzian g x
  rw [schwarzian_comp hg (contDiffAt_three_moebius hden) (deriv_moebius_ne_zero hdet hden),
    schwarzian_moebius hden, zero_mul, zero_add]

/-- Composition closure for `Dynamics.HasNegSchwarzianOn`: if $f$ has negative Schwarzian on $U$,
$g$ has negative Schwarzian on $V$, and $g(V) \subseteq U$, then $f \circ g$ has negative
Schwarzian on $V$. -/
theorem HasNegSchwarzianOn.comp {f g : ℝ → ℝ} {U V : Set ℝ}
    (hf : HasNegSchwarzianOn f U) (hg : HasNegSchwarzianOn g V) (hmaps : Set.MapsTo g V U) :
    HasNegSchwarzianOn (f ∘ g) V := by
  refine ⟨fun x hx ↦ (hf.1 (g x) (hmaps hx)).comp x (hg.1 x hx), fun x hx hderiv ↦ ?_⟩
  have hgx : ContDiffAt ℝ 3 g x := hg.1 x hx
  have hfx : ContDiffAt ℝ 3 f (g x) := hf.1 (g x) (hmaps hx)
  rw [deriv_comp x (hfx.differentiableAt (by norm_num)) (hgx.differentiableAt (by norm_num))]
    at hderiv
  have hf'_ne : deriv f (g x) ≠ 0 := left_ne_zero_of_mul hderiv
  have hg'_ne : deriv g x ≠ 0 := right_ne_zero_of_mul hderiv
  rw [schwarzian_comp hgx hfx hf'_ne]
  nlinarith [hf.2 (g x) (hmaps hx) hf'_ne, hg.2 x hx hg'_ne, sq_pos_of_ne_zero hg'_ne]

/-- Composition closure for `Dynamics.HasNonposSchwarzianOn`: if $f$ has nonpositive Schwarzian on
$U$, $g$ has nonpositive Schwarzian on $V$, and $g(V) \subseteq U$, then $f \circ g$ has
nonpositive Schwarzian on $V$. -/
theorem HasNonposSchwarzianOn.comp {f g : ℝ → ℝ} {U V : Set ℝ}
    (hf : HasNonposSchwarzianOn f U) (hg : HasNonposSchwarzianOn g V) (hmaps : Set.MapsTo g V U) :
    HasNonposSchwarzianOn (f ∘ g) V := by
  refine ⟨fun x hx ↦ (hf.1 (g x) (hmaps hx)).comp x (hg.1 x hx), fun x hx hderiv ↦ ?_⟩
  have hgx : ContDiffAt ℝ 3 g x := hg.1 x hx
  have hfx : ContDiffAt ℝ 3 f (g x) := hf.1 (g x) (hmaps hx)
  rw [deriv_comp x (hfx.differentiableAt (by norm_num)) (hgx.differentiableAt (by norm_num))]
    at hderiv
  have hf'_ne : deriv f (g x) ≠ 0 := left_ne_zero_of_mul hderiv
  have hg'_ne : deriv g x ≠ 0 := right_ne_zero_of_mul hderiv
  rw [schwarzian_comp hgx hfx hf'_ne]
  nlinarith [hf.2 (g x) (hmaps hx) hf'_ne, hg.2 x hx hg'_ne, sq_nonneg (deriv g x)]

/-- The identity map on $\mathbb{R}$ has nonpositive Schwarzian on every set $U \subseteq
\mathbb{R}$. -/
theorem hasNonposSchwarzianOn_id (U : Set ℝ) : HasNonposSchwarzianOn id U := by
  refine ⟨fun x _ ↦ contDiffAt_id, fun x _ _ ↦ ?_⟩; rw [schwarzian_id]

/-- Iterate closure for `Dynamics.HasNegSchwarzianOn`: if $f$ has negative Schwarzian on an
$f$-invariant set $U$, then every positive iterate $f^{[n]}$ ($n \ge 1$) has negative Schwarzian on
$U$. -/
theorem HasNegSchwarzianOn.iterate {f : ℝ → ℝ} {U : Set ℝ}
    (hf : HasNegSchwarzianOn f U) (hmaps : Set.MapsTo f U U) {n : ℕ} (hn : 1 ≤ n) :
    HasNegSchwarzianOn (f^[n]) U := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Nat.succ_add, Function.iterate_succ]
    exact (ih (Nat.le_add_left 1 k)).comp hf hmaps

/-- Iterate closure for `Dynamics.HasNonposSchwarzianOn`: if $f$ has nonpositive Schwarzian on an
$f$-invariant set $U$, then every iterate $f^{[n]}$ ($n \in \mathbb{N}$) has nonpositive Schwarzian
on $U$. -/
theorem HasNonposSchwarzianOn.iterate {f : ℝ → ℝ} {U : Set ℝ}
    (hf : HasNonposSchwarzianOn f U) (hmaps : Set.MapsTo f U U) (n : ℕ) :
    HasNonposSchwarzianOn (f^[n]) U := by
  induction n with
  | zero => exact hasNonposSchwarzianOn_id U
  | succ n ih => rw [Function.iterate_succ]; exact ih.comp hf hmaps

end CocycleAndMoebius

section Singer

/-- **Singer's derivative minimum principle (local form)**: if $f$ has negative Schwarzian on
$[a, b]$ and no critical point on $[a, b]$, then $|f'|$ attains no local minimum at any interior
point $x_0 \in (a, b)$. -/
theorem HasNegSchwarzianOn.not_isLocalMin_abs_deriv {f : ℝ → ℝ} {a b : ℝ}
    (hf : HasNegSchwarzianOn f (Set.Icc a b)) (hcrit : ∀ x ∈ Set.Icc a b, deriv f x ≠ 0) :
    ∀ x₀ ∈ Set.Ioo a b, ¬ IsLocalMin (fun x ↦ |deriv f x|) x₀ := by
  intro x₀ hx₀ hmin
  have hx₀_Icc : x₀ ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hx₀
  have hdf2 : ContDiffAt ℝ 2 (deriv f) x₀ := (hf.contDiffAt hx₀_Icc).derivWithin (by norm_num)
  have hddf1 : ContDiffAt ℝ 1 (deriv (deriv f)) x₀ := hdf2.derivWithin (by norm_num)
  have hmin_sq : IsLocalMin (fun x ↦ deriv f x ^ 2) x₀ :=
    hmin.mono fun x (hx : |deriv f x₀| ≤ |deriv f x|) ↦ by
      nlinarith [abs_nonneg (deriv f x₀), sq_abs (deriv f x₀), sq_abs (deriv f x)]
  have hd_sq : ∀ᶠ x in 𝓝 x₀,
      HasDerivAt (fun y ↦ deriv f y ^ 2) (2 * deriv f x * deriv (deriv f) x) x := by
    filter_upwards [hdf2.eventually (by norm_num)] with x hx
    convert HasDerivAt.fun_pow (hx.differentiableAt (by norm_num)).hasDerivAt 2 using 1; ring
  have hfermat : 2 * deriv f x₀ * deriv (deriv f) x₀ = 0 :=
    IsLocalMin.hasDerivAt_eq_zero hmin_sq hd_sq.self_of_nhds
  have hf'₀ : deriv f x₀ ≠ 0 := hcrit x₀ hx₀_Icc
  have hf''₀ : deriv (deriv f) x₀ = 0 :=
    (mul_eq_zero.mp hfermat).resolve_left (mul_ne_zero two_ne_zero hf'₀)
  have hS : schwarzian f x₀ < 0 := hf.schwarzian_lt_zero hx₀_Icc hf'₀
  rw [schwarzian_def] at hS
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, hf''₀, zero_div, zero_pow two_ne_zero,
    mul_zero, sub_zero] at hS
  have hdd_sq : HasDerivAt (fun x ↦ 2 * deriv f x * deriv (deriv f) x)
      (2 * deriv (deriv f) x₀ * deriv (deriv f) x₀ +
        2 * deriv f x₀ * deriv (deriv (deriv f)) x₀) x₀ :=
    ((hdf2.differentiableAt (by norm_num)).hasDerivAt.const_mul 2).fun_mul
      (hddf1.differentiableAt (by norm_num)).hasDerivAt
  have hdd_neg : deriv (fun x ↦ 2 * deriv f x * deriv (deriv f) x) x₀ < 0 := by
    rw [hdd_sq.deriv, hf''₀, mul_zero, zero_add]
    have hmul := mul_lt_mul_of_pos_right hS (mul_pos two_pos (sq_pos_of_ne_zero hf'₀))
    have heq : deriv (deriv (deriv f)) x₀ / deriv f x₀ * (2 * deriv f x₀ ^ 2) =
        2 * deriv f x₀ * deriv (deriv (deriv f)) x₀ := by field_simp
    linarith
  have hd_eq : deriv (fun y ↦ deriv f y ^ 2) =ᶠ[𝓝 x₀]
      fun x ↦ 2 * deriv f x * deriv (deriv f) x := hd_sq.mono fun x hx ↦ hx.deriv
  have hneg_right : ∀ᶠ x in 𝓝[>] x₀, deriv (fun y ↦ deriv f y ^ 2) x < 0 := by
    refine deriv_neg_right_of_sign_deriv ?_
    filter_upwards [nhdsWithin_le_nhds hd_eq,
      nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_neg hdd_neg hfermat)]
      with x hde hs
    rw [hde, hs]
  obtain ⟨r, hr₀, hr⟩ := (nhdsGT_basis x₀).eventually_iff.mp
    (hneg_right.and (nhdsWithin_le_nhds ((hdf2.eventually (by norm_num)).and hmin_sq)))
  have hmid_mem : (x₀ + r) / 2 ∈ Set.Ioo x₀ r := ⟨by linarith, by linarith⟩
  have hcont : ContinuousOn (fun y ↦ deriv f y ^ 2) (Set.Icc x₀ ((x₀ + r) / 2)) := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.1 with rfl | hy1
    · exact ((hdf2.differentiableAt (by norm_num)).continuousAt.pow 2).continuousWithinAt
    · exact (((hr ⟨hy1, hy.2.trans_lt hmid_mem.2⟩).2.1.differentiableAt
        (by norm_num)).continuousAt.pow 2).continuousWithinAt
  have hanti : StrictAntiOn (fun y ↦ deriv f y ^ 2) (Set.Icc x₀ ((x₀ + r) / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc x₀ ((x₀ + r) / 2)) hcont fun y hy ↦ by
      rw [interior_Icc] at hy; exact (hr ⟨hy.1, hy.2.trans hmid_mem.2⟩).1
  exact not_le_of_gt
    (hanti (Set.left_mem_Icc.mpr hmid_mem.1.le) (Set.right_mem_Icc.mpr hmid_mem.1.le) hmid_mem.1)
    (hr hmid_mem).2.2

/-- **Singer's derivative minimum principle (strict interior bound)**: for $a < b$, if $f$ has
negative Schwarzian on $[a, b]$ and $f'(x) \ne 0$ for all $x \in [a, b]$, then
$\min(|f'(a)|, |f'(b)|) < |f'(x)|$ for every $x \in (a, b)$. -/
theorem HasNegSchwarzianOn.min_abs_deriv_lt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : HasNegSchwarzianOn f (Set.Icc a b)) (hcrit : ∀ x ∈ Set.Icc a b, deriv f x ≠ 0) :
    ∀ x ∈ Set.Ioo a b, min |deriv f a| |deriv f b| < |deriv f x| := by
  intro x hx
  have hcont : ContinuousOn (fun y ↦ |deriv f y|) (Set.Icc a b) :=
    continuous_abs.comp_continuousOn fun y hy ↦
      (((hf.contDiffAt hy).derivWithin (m := 2) (by norm_num)).differentiableAt
        (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) hcont
  have hx_min_not_Ioo : x_min ∉ Set.Ioo a b := fun hmem ↦
    hf.not_isLocalMin_abs_deriv hcrit x_min hmem (hx_min.isLocalMin (Icc_mem_nhds hmem.1 hmem.2))
  have hmin_le : min |deriv f a| |deriv f b| ≤ |deriv f x_min| := by
    rcases eq_or_lt_of_le hx_min_mem.1 with rfl | ha
    · exact min_le_left _ _
    · rcases eq_or_lt_of_le hx_min_mem.2 with rfl | hb
      · exact min_le_right _ _
      · exact (hx_min_not_Ioo ⟨ha, hb⟩).elim
  rcases lt_or_eq_of_le (hx_min (Set.Ioo_subset_Icc_self hx)) with hlt | heq
  · exact hmin_le.trans_lt hlt
  · exfalso
    have hx_isMin : IsMinOn (fun y ↦ |deriv f y|) (Set.Icc a b) x :=
      fun y hy ↦ heq.symm.trans_le (hx_min hy)
    exact hf.not_isLocalMin_abs_deriv hcrit x hx (hx_isMin.isLocalMin (Icc_mem_nhds hx.1 hx.2))

/-- **Singer's derivative minimum principle on $[a, b]$**: for $a < b$, if $f$ has negative
Schwarzian on $[a, b]$ and $f'(x) \ne 0$ for all $x \in [a, b]$, then
$\min(|f'(a)|, |f'(b)|) \le |f'(x)|$ for all $x \in [a, b]$. -/
theorem HasNegSchwarzianOn.min_abs_deriv_le {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : HasNegSchwarzianOn f (Set.Icc a b)) (hcrit : ∀ x ∈ Set.Icc a b, deriv f x ≠ 0) :
    ∀ x ∈ Set.Icc a b, min |deriv f a| |deriv f b| ≤ |deriv f x| := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | ha
  · exact min_le_left _ _
  · rcases eq_or_lt_of_le hx.2 with rfl | hb
    · exact min_le_right _ _
    · exact (hf.min_abs_deriv_lt hab hcrit x ⟨ha, hb⟩).le

/-- On a compact interval $[a, b]$ where $f$ has negative Schwarzian and $f' > 0$, there do not
exist four strictly ordered fixed points $x_1 < x_2 < x_3 < x_4$ of $f$ in $[a, b]$. -/
theorem HasNegSchwarzianOn.not_exists_four_fixedPoints_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : HasNegSchwarzianOn f (Set.Icc a b)) (hpos : ∀ x ∈ Set.Icc a b, 0 < deriv f x) :
    ¬ ∃ x₁ x₂ x₃ x₄, x₁ ∈ Function.fixedPoints f ∩ Set.Icc a b ∧
      x₂ ∈ Function.fixedPoints f ∩ Set.Icc a b ∧
      x₃ ∈ Function.fixedPoints f ∩ Set.Icc a b ∧
      x₄ ∈ Function.fixedPoints f ∩ Set.Icc a b ∧
      x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < x₄ := by
  rintro ⟨x₁, x₂, x₃, x₄, ⟨hx₁f, hx₁I⟩, ⟨hx₂f, hx₂I⟩, ⟨hx₃f, hx₃I⟩, ⟨hx₄f, hx₄I⟩,
    h12, h23, h34⟩
  have hcont : ContinuousOn f (Set.Icc a b) :=
    fun x hx ↦ ((hf.contDiffAt hx).differentiableAt (by norm_num)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Set.Icc a b) :=
    fun x hx ↦ ((hf.contDiffAt hx).differentiableAt (by norm_num)).differentiableWithinAt
  have hmvt : ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u < v →
      f u = u → f v = v → ∃ c ∈ Set.Ioo u v, deriv f c = 1 := by
    intro u v hu hv huv hfu hfv
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 hv.2
    obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope f huv (hcont.mono hsub)
      (hdiff.mono (Set.Ioo_subset_Icc_self.trans hsub))
    rw [hfv, hfu, div_self (sub_ne_zero.mpr huv.ne')] at hcd
    exact ⟨c, hc, hcd⟩
  obtain ⟨c₁, hc₁, hc₁d⟩ := hmvt x₁ x₂ hx₁I hx₂I h12 hx₁f hx₂f
  obtain ⟨c₂, hc₂, hc₂d⟩ := hmvt x₂ x₃ hx₂I hx₃I h23 hx₂f hx₃f
  obtain ⟨c₃, hc₃, hc₃d⟩ := hmvt x₃ x₄ hx₃I hx₄I h34 hx₃f hx₄f
  have hc12 : c₁ < c₂ := hc₁.2.trans hc₂.1
  have hc23 : c₂ < c₃ := hc₂.2.trans hc₃.1
  have hsub : Set.Icc c₁ c₃ ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc (hx₁I.1.trans hc₁.1.le) (hc₃.2.le.trans hx₄I.2)
  have hmin := (hf.mono hsub).min_abs_deriv_lt (hc12.trans hc23)
    (fun x hx ↦ (hpos x (hsub hx)).ne') c₂ ⟨hc12, hc23⟩
  rw [hc₁d, hc₂d, hc₃d, abs_one, min_self] at hmin
  exact lt_irrefl (1 : ℝ) hmin

private lemma not_subset_ncard_eq_four_fixedPoints_Icc {f : ℝ → ℝ} {a b : ℝ} {T : Set ℝ}
    (hf : HasNegSchwarzianOn f (Set.Icc a b)) (hpos : ∀ x ∈ Set.Icc a b, 0 < deriv f x)
    (hTS : T ⊆ Function.fixedPoints f ∩ Set.Icc a b) (hcard : T.ncard = 4) : False := by
  obtain ⟨x₁, x₂, x₃, x₄, h12, h13, h14, h23, h24, h34, rfl⟩ := Set.ncard_eq_four.mp hcard
  let U : Finset ℝ := {x₁, x₂, x₃, x₄}
  have hUcard : U.card = 4 := by
    rw [← Set.ncard_coe_finset]
    simpa [U] using Set.ncard_eq_four.mpr ⟨x₁, x₂, x₃, x₄, h12, h13, h14, h23, h24, h34, rfl⟩
  let e := U.orderEmbOfFin hUcard
  have hmem : ∀ i : Fin 4, e i ∈ Function.fixedPoints f ∩ Set.Icc a b := fun i ↦ by
    have hi : e i ∈ (U : Set ℝ) := U.orderEmbOfFin_mem hUcard i
    exact hTS (by simpa [U] using hi)
  exact hf.not_exists_four_fixedPoints_Icc hpos
    ⟨e 0, e 1, e 2, e 3, hmem 0, hmem 1, hmem 2, hmem 3,
      e.strictMono (by decide), e.strictMono (by decide), e.strictMono (by decide)⟩

/-- On a compact interval $[a, b]$ where $f$ has negative Schwarzian and $f' > 0$, the fixed-point
set $\mathrm{Fix}(f) \cap [a, b]$ is finite of cardinality at most $3$. -/
theorem HasNegSchwarzianOn.ncard_fixedPoints_inter_Icc_le_three {f : ℝ → ℝ} {a b : ℝ}
    (hf : HasNegSchwarzianOn f (Set.Icc a b)) (hpos : ∀ x ∈ Set.Icc a b, 0 < deriv f x) :
    (Function.fixedPoints f ∩ Set.Icc a b).Finite ∧
      Set.ncard (Function.fixedPoints f ∩ Set.Icc a b) ≤ 3 := by
  have hfin : (Function.fixedPoints f ∩ Set.Icc a b).Finite := by
    by_contra hinf
    obtain ⟨T, hTS, _, hcard⟩ := Set.Infinite.exists_subset_ncard_eq hinf 4
    exact not_subset_ncard_eq_four_fixedPoints_Icc hf hpos hTS hcard
  refine ⟨hfin, ?_⟩
  by_contra! hgt
  obtain ⟨T, hTS, hcard⟩ := Set.exists_subset_card_eq (n := 4) hgt
  exact not_subset_ncard_eq_four_fixedPoints_Icc hf hpos hTS hcard

/-- On a compact interval $[a, b]$ where $f$ has negative Schwarzian and $f' < 0$, the fixed-point
set $\mathrm{Fix}(f) \cap [a, b]$ contains at most one point. -/
theorem HasNegSchwarzianOn.subsingleton_fixedPoints_inter_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : HasNegSchwarzianOn f (Set.Icc a b)) (hneg : ∀ x ∈ Set.Icc a b, deriv f x < 0) :
    (Function.fixedPoints f ∩ Set.Icc a b).Subsingleton := by
  intro x ⟨hxf, hxI⟩ y ⟨hyf, hyI⟩
  have hanti : StrictAntiOn (fun z ↦ f z - z) (Set.Icc a b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a b)
      (fun z hz ↦ (((hf.contDiffAt hz).differentiableAt (by norm_num)).continuousAt.sub
        continuousAt_id).continuousWithinAt) fun z hz ↦ ?_
    have hzI : z ∈ Set.Icc a b := interior_subset hz
    have hd : deriv (fun w ↦ f w - w) z = deriv f z - 1 :=
      (((hf.contDiffAt hzI).differentiableAt (by norm_num)).hasDerivAt.sub (hasDerivAt_id z)).deriv
    linarith [hneg z hzI]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hlt : f y - y < f x - x := hanti hxI hyI hxy
    rw [hxf.eq, hyf.eq, sub_self, sub_self] at hlt; exact (lt_irrefl (0 : ℝ) hlt).elim
  · rfl
  · have hlt : f x - x < f y - y := hanti hyI hxI hyx
    rw [hxf.eq, hyf.eq, sub_self, sub_self] at hlt; exact (lt_irrefl (0 : ℝ) hlt).elim

/-- On a compact interval $[a, b]$ where $f$ has negative Schwarzian and $f' < 0$,
$|\mathrm{Fix}(f) \cap [a, b]| \le 1$. -/
theorem HasNegSchwarzianOn.ncard_fixedPoints_inter_Icc_le_one {f : ℝ → ℝ} {a b : ℝ}
    (hf : HasNegSchwarzianOn f (Set.Icc a b)) (hneg : ∀ x ∈ Set.Icc a b, deriv f x < 0) :
    Set.ncard (Function.fixedPoints f ∩ Set.Icc a b) ≤ 1 := by
  have hsub := hf.subsingleton_fixedPoints_inter_Icc hneg
  exact (Set.ncard_le_one hsub.finite).mpr fun x hx y hy ↦ hsub hx hy

private lemma no_attracting_fixed_between_fixed {g : ℝ → ℝ} {u p v : ℝ}
    (hup : u < p) (hpv : p < v) (hg : HasNegSchwarzianOn g (Set.Icc u v))
    (hcrit : ∀ x ∈ Set.Icc u v, deriv g x ≠ 0)
    (hu : g u = u) (hp : g p = p) (hv : g v = v) (hmult : |deriv g p| ≤ 1) : False := by
  have hcont : ContinuousOn g (Set.Icc u v) :=
    fun x hx ↦ ((hg.contDiffAt hx).differentiableAt (by norm_num)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Set.Icc u v) :=
    fun x hx ↦ ((hg.contDiffAt hx).differentiableAt (by norm_num)).differentiableWithinAt
  have hsub1 : Set.Icc u p ⊆ Set.Icc u v := Set.Icc_subset_Icc le_rfl hpv.le
  obtain ⟨c₁, hc₁, hc₁d⟩ := exists_deriv_eq_slope g hup (hcont.mono hsub1)
    (hdiff.mono (Set.Ioo_subset_Icc_self.trans hsub1))
  rw [hp, hu, div_self (sub_ne_zero.mpr hup.ne')] at hc₁d
  have hsub2 : Set.Icc p v ⊆ Set.Icc u v := Set.Icc_subset_Icc hup.le le_rfl
  obtain ⟨c₂, hc₂, hc₂d⟩ := exists_deriv_eq_slope g hpv (hcont.mono hsub2)
    (hdiff.mono (Set.Ioo_subset_Icc_self.trans hsub2))
  rw [hv, hp, div_self (sub_ne_zero.mpr hpv.ne')] at hc₂d
  have hsub12 : Set.Icc c₁ c₂ ⊆ Set.Icc u v := Set.Icc_subset_Icc hc₁.1.le hc₂.2.le
  have hmin := (hg.mono hsub12).min_abs_deriv_lt (hc₁.2.trans hc₂.1)
    (fun x hx ↦ hcrit x (hsub12 hx)) p ⟨hc₁.2, hc₂.1⟩
  rw [hc₁d, hc₂d, abs_one, min_self] at hmin
  linarith

private lemma exists_iterate_deriv_eq_zero {f : ℝ → ℝ} {U : Set ℝ} {c : ℝ}
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x) (hmaps : Set.MapsTo f U U) (hc : c ∈ U) :
    ∀ {n : ℕ}, deriv (f^[n]) c = 0 → ∃ k < n, deriv f (f^[k] c) = 0
  | 0, hd => by rw [Function.iterate_zero, deriv_id] at hd; exact absurd hd one_ne_zero
  | n + 1, hd => by
    have hdiff_iter : ∀ k : ℕ, ∀ x ∈ U, DifferentiableAt ℝ (f^[k]) x := fun k ↦ by
      induction k with
      | zero => exact fun _ _ ↦ differentiableAt_id
      | succ k ih =>
        exact fun x hx ↦ Function.iterate_succ' f k ▸
          (hf (f^[k] x) ((hmaps.iterate k) hx)).comp x (ih x hx)
    rw [Function.iterate_succ',
      deriv_comp c (hf (f^[n] c) ((hmaps.iterate n) hc)) (hdiff_iter n c hc)] at hd
    rcases mul_eq_zero.mp hd with hfn | hiter
    · exact ⟨n, Nat.lt_succ_self n, hfn⟩
    · obtain ⟨k, hk, hfk⟩ := exists_iterate_deriv_eq_zero hf hmaps hc hiter
      exact ⟨k, Nat.lt_succ_of_lt hk, hfk⟩

/-- **Singer's attracting periodic point obstruction**: let $f$ have negative Schwarzian on
$[a, b]$ with $f([a, b]) \subseteq [a, b]$, and let $p \in \mathbb{R}$ satisfy $f^{[n]}(p) = p$ and
$|(f^{[n]})'(p)| \le 1$ for some $n \ge 1$. If $u, v \in [a, b]$ satisfy $u < p < v$ and $f^{[n]}$
either fixes both $u$ and $v$ or swaps $u$ and $v$, then there exists $c \in [u, v]$ with
$(f^{[n]})'(c) = 0$ and $0 \le k < n$ with $f'(f^{[k]}(c)) = 0$. -/
theorem HasNegSchwarzianOn.exists_critical_pt_of_periodic_attracting
    {f : ℝ → ℝ} {a b p u v : ℝ} {n : ℕ}
    (hf : HasNegSchwarzianOn f (Set.Icc a b)) (hn : 1 ≤ n)
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hp_fix : f^[n] p = p) (hp_mult : |deriv (f^[n]) p| ≤ 1)
    (hu_mem : u ∈ Set.Icc a b) (hv_mem : v ∈ Set.Icc a b) (hup : u < p) (hpv : p < v)
    (huv : (f^[n] u = u ∧ f^[n] v = v) ∨ (f^[n] u = v ∧ f^[n] v = u)) :
    ∃ c ∈ Set.Icc u v, deriv (f^[n]) c = 0 ∧ ∃ k < n, deriv f (f^[k] c) = 0 := by
  have hsub_uv : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu_mem.1 hv_mem.2
  have hg_uv : HasNegSchwarzianOn (f^[n]) (Set.Icc u v) := (hf.iterate hmaps hn).mono hsub_uv
  have hcrit_ex : ∃ c ∈ Set.Icc u v, deriv (f^[n]) c = 0 := by
    by_contra! hcrit
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact no_attracting_fixed_between_fixed hup hpv hg_uv hcrit hu hp_fix hv hp_mult
    · have hcont : ContinuousOn (f^[n]) (Set.Icc u v) := fun x hx ↦
        ((hg_uv.contDiffAt hx).differentiableAt (by norm_num)).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ (f^[n]) (Set.Icc u v) :=
        fun x hx ↦ ((hg_uv.contDiffAt hx).differentiableAt (by norm_num)).differentiableWithinAt
      have huv_lt : u < v := hup.trans hpv
      obtain ⟨c₀, hc₀, hc₀d⟩ := exists_deriv_eq_slope (f^[n]) huv_lt hcont
        (hdiff.mono Set.Ioo_subset_Icc_self)
      have hc₀_neg : deriv (f^[n]) c₀ < 0 := by
        rw [hc₀d, hv, hu]
        exact div_neg_of_neg_of_pos (sub_neg.mpr huv_lt) (sub_pos.mpr huv_lt)
      have hcont_deriv : ContinuousOn (deriv (f^[n])) (Set.Icc u v) := fun x hx ↦
        (((hg_uv.contDiffAt hx).derivWithin (m := 2) (by norm_num)).differentiableAt
          (by norm_num)).continuousAt.continuousWithinAt
      have hneg_all : ∀ x ∈ Set.Icc u v, deriv (f^[n]) x < 0 := fun x hx ↦ by
        rcases lt_trichotomy (deriv (f^[n]) x) 0 with hlt | heq | hgt
        · exact hlt
        · exact (hcrit x hx heq).elim
        · obtain ⟨z, hz, hzd⟩ := isPreconnected_Icc.intermediate_value₂
            (Set.Ioo_subset_Icc_self hc₀) hx hcont_deriv continuousOn_const hc₀_neg.le hgt.le
          exact (hcrit z hz hzd).elim
      have hanti : StrictAntiOn (f^[n]) (Set.Icc u v) :=
        strictAntiOn_of_deriv_neg (convex_Icc u v) hcont fun x hx ↦ hneg_all x (interior_subset hx)
      have hmaps_uv : Set.MapsTo (f^[n]) (Set.Icc u v) (Set.Icc u v) := fun x hx ↦
        ⟨hv ▸ hanti.antitoneOn hx (Set.right_mem_Icc.mpr huv_lt.le) hx.2,
          hu ▸ hanti.antitoneOn (Set.left_mem_Icc.mpr huv_lt.le) hx hx.1⟩
      have hh_crit : ∀ x ∈ Set.Icc u v, deriv (f^[n] ∘ f^[n]) x ≠ 0 := fun x hx ↦ by
        rw [deriv_comp x ((hg_uv.contDiffAt (hmaps_uv hx)).differentiableAt (by norm_num))
          ((hg_uv.contDiffAt hx).differentiableAt (by norm_num))]
        exact mul_ne_zero (hcrit (f^[n] x) (hmaps_uv hx)) (hcrit x hx)
      have hh_mult : |deriv (f^[n] ∘ f^[n]) p| ≤ 1 := by
        have hp_uv : p ∈ Set.Icc u v := ⟨hup.le, hpv.le⟩
        have hgp_uv : f^[n] p ∈ Set.Icc u v := by rw [hp_fix]; exact hp_uv
        rw [deriv_comp p ((hg_uv.contDiffAt hgp_uv).differentiableAt (by norm_num))
          ((hg_uv.contDiffAt hp_uv).differentiableAt (by norm_num)), hp_fix, abs_mul]
        nlinarith [abs_nonneg (deriv (f^[n]) p)]
      exact no_attracting_fixed_between_fixed hup hpv (hg_uv.comp hg_uv hmaps_uv) hh_crit
        (by simp [Function.comp_apply, hu, hv]) (by simp [Function.comp_apply, hp_fix])
        (by simp [Function.comp_apply, hu, hv]) hh_mult
  obtain ⟨c, hc_uv, hcd⟩ := hcrit_ex
  exact ⟨c, hc_uv, hcd, exists_iterate_deriv_eq_zero
    (fun x hx ↦ (hf.contDiffAt hx).differentiableAt (by norm_num)) hmaps (hsub_uv hc_uv) hcd⟩

end Singer

section Witnesses

private lemma hasDerivAt_quadratic (α β γ y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ α * z ^ 2 + β * z + γ) (2 * α * y + β) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ α * z ^ 2) (α * ((2 : ℕ) * y ^ (2 - 1) * 1)) y :=
    (HasDerivAt.fun_pow (hasDerivAt_id y) 2).const_mul α
  have h2 : HasDerivAt (fun z : ℝ ↦ β * z) (β * 1) y := (hasDerivAt_id y).const_mul β
  have h3 : HasDerivAt (fun z : ℝ ↦ α * z ^ 2 + β * z + γ)
      (α * ((2 : ℕ) * y ^ (2 - 1) * 1) + β * 1) y := (h1.add h2).add_const γ
  exact h3.congr_deriv (by push_cast; ring)

/-- At every noncritical point $2 \alpha x + \beta \ne 0$, the Schwarzian derivative of the
quadratic polynomial $y \mapsto \alpha y^2 + \beta y + \gamma$ equals
$-6 \alpha^2 / (2 \alpha x + \beta)^2$. -/
theorem schwarzian_quadratic {α β γ x : ℝ} (hx : 2 * α * x + β ≠ 0) :
    schwarzian (fun y : ℝ ↦ α * y ^ 2 + β * y + γ) x =
      -6 * α ^ 2 / (2 * α * x + β) ^ 2 := by
  let q := fun y : ℝ ↦ α * y ^ 2 + β * y + γ
  have hd1_eq : deriv q = fun y : ℝ ↦ 2 * α * y + β :=
    funext fun y ↦ (hasDerivAt_quadratic α β γ y).deriv
  have hd2_eq : deriv (deriv q) = fun _ : ℝ ↦ 2 * α := funext fun y ↦ by
    rw [hd1_eq]
    have h1 : HasDerivAt (fun z : ℝ ↦ 2 * α * z + β) (2 * α * 1) y :=
      ((hasDerivAt_id y).const_mul (2 * α)).add_const β
    exact (h1.congr_deriv (by ring)).deriv
  have hq3 : iteratedDeriv 3 q x = 0 := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd2_eq, deriv_const]
  have hq2 : iteratedDeriv 2 q x = 2 * α := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd2_eq]
  change schwarzian q x = -6 * α ^ 2 / (2 * α * x + β) ^ 2
  rw [schwarzian_def, hq3, hq2, hd1_eq]; field_simp; ring

/-- Every nondegenerate real quadratic polynomial $y \mapsto \alpha y^2 + \beta y + \gamma$
($\alpha \ne 0$) has negative Schwarzian on every subset $U \subseteq \mathbb{R}$. -/
theorem hasNegSchwarzianOn_quadratic {α β γ : ℝ} (hα : α ≠ 0) (U : Set ℝ) :
    HasNegSchwarzianOn (fun y : ℝ ↦ α * y ^ 2 + β * y + γ) U := by
  refine ⟨fun x _ ↦ by fun_prop, fun x _ hx ↦ ?_⟩
  have hx' : 2 * α * x + β ≠ 0 := (hasDerivAt_quadratic α β γ x).deriv ▸ hx
  rw [schwarzian_quadratic hx']
  exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_ne_zero hα]) (sq_pos_of_ne_zero hx')

/-- The smooth cubic witness $g(x) = x + x^3$, which is critical-free on $\mathbb{R}$ yet has
positive Schwarzian $S(g)(0) = 6$ and an interior strict minimum of $|g'|$ at $0 \in (-1, 1)$. -/
def cubicPosSchwarzianWitness (x : ℝ) : ℝ := x + x ^ 3

/-- Defining equation for `Dynamics.cubicPosSchwarzianWitness`. -/
theorem cubicPosSchwarzianWitness_def :
    cubicPosSchwarzianWitness = fun x : ℝ ↦ x + x ^ 3 := rfl

/-- Pointwise evaluation formula for `Dynamics.cubicPosSchwarzianWitness`. -/
@[simp, grind =]
theorem cubicPosSchwarzianWitness_apply (x : ℝ) :
    cubicPosSchwarzianWitness x = x + x ^ 3 := rfl

private lemma deriv_cubicPosSchwarzianWitness (x : ℝ) :
    deriv cubicPosSchwarzianWitness x = 1 + 3 * x ^ 2 := by
  have h : HasDerivAt cubicPosSchwarzianWitness (1 + (3 : ℕ) * x ^ (3 - 1) * 1) x :=
    (hasDerivAt_id x).add (HasDerivAt.fun_pow (hasDerivAt_id x) 3)
  rw [h.deriv]; push_cast; ring

/-- For every $x \in \mathbb{R}$, the derivative of `Dynamics.cubicPosSchwarzianWitness` satisfies
$1 \le g'(x)$. -/
theorem one_le_deriv_cubicPosSchwarzianWitness (x : ℝ) :
    1 ≤ deriv cubicPosSchwarzianWitness x := by
  rw [deriv_cubicPosSchwarzianWitness]; nlinarith [sq_nonneg x]

/-- For every $x \in \mathbb{R}$, `Dynamics.cubicPosSchwarzianWitness` has strictly positive
derivative $g'(x) > 0$. -/
theorem deriv_cubicPosSchwarzianWitness_pos (x : ℝ) :
    0 < deriv cubicPosSchwarzianWitness x :=
  lt_of_lt_of_le zero_lt_one (one_le_deriv_cubicPosSchwarzianWitness x)

/-- At $0 \in \mathbb{R}$, `Dynamics.cubicPosSchwarzianWitness` has positive Schwarzian derivative
$S(g)(0) = 6$. -/
theorem schwarzian_cubicPosSchwarzianWitness_zero :
    schwarzian cubicPosSchwarzianWitness 0 = 6 := by
  have hd1 : deriv cubicPosSchwarzianWitness = fun x : ℝ ↦ 1 + 3 * x ^ 2 :=
    funext deriv_cubicPosSchwarzianWitness
  have hd2 : deriv (deriv cubicPosSchwarzianWitness) = fun x : ℝ ↦ 6 * x := funext fun x ↦ by
    rw [hd1]
    have h : HasDerivAt (fun y : ℝ ↦ 1 + 3 * y ^ 2) (3 * ((2 : ℕ) * x ^ (2 - 1) * 1)) x :=
      ((HasDerivAt.fun_pow (hasDerivAt_id x) 2).const_mul 3).const_add 1
    exact (h.congr_deriv (by push_cast; ring)).deriv
  have hg3 : iteratedDeriv 3 cubicPosSchwarzianWitness 0 = 6 := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd2]
    have h : HasDerivAt (fun x : ℝ ↦ 6 * x) (6 * 1) 0 := (hasDerivAt_id 0).const_mul 6
    rw [h.deriv]; ring
  have hg2 : iteratedDeriv 2 cubicPosSchwarzianWitness 0 = 0 := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd2, mul_zero]
  rw [schwarzian_def, hg3, hg2, deriv_cubicPosSchwarzianWitness]; norm_num

/-- On $[-1, 1]$, `Dynamics.cubicPosSchwarzianWitness` satisfies $|g'(0)| = 1$ while
$\min(|g'(-1)|, |g'(1)|) = 4$, witnessing that negative Schwarzian cannot be omitted from Singer's
minimum principle. -/
theorem abs_deriv_cubicPosSchwarzianWitness_zero_lt_min :
    |deriv cubicPosSchwarzianWitness 0| = 1 ∧
      min |deriv cubicPosSchwarzianWitness (-1)| |deriv cubicPosSchwarzianWitness 1| = 4 := by
  rw [deriv_cubicPosSchwarzianWitness 0, deriv_cubicPosSchwarzianWitness (-1),
    deriv_cubicPosSchwarzianWitness 1]; norm_num

/-- Non-vacuity witness: there exists a smooth map $f : \mathbb{R} \to \mathbb{R}$ with negative
Schwarzian on $\mathbb{R}$. -/
theorem exists_hasNegSchwarzianOn_univ :
    ∃ f : ℝ → ℝ, HasNegSchwarzianOn f Set.univ :=
  ⟨fun x ↦ x ^ 2,
    by simpa using hasNegSchwarzianOn_quadratic one_ne_zero (β := 0) (γ := 0) Set.univ⟩

/-- Non-tautology witness: there exists a smooth critical-free map $f : \mathbb{R} \to \mathbb{R}$
that does not have negative Schwarzian on $[-1, 1]$. -/
theorem exists_not_hasNegSchwarzianOn_Icc :
    ∃ f : ℝ → ℝ, ¬ HasNegSchwarzianOn f (Set.Icc (-1) 1) := by
  refine ⟨cubicPosSchwarzianWitness, fun h ↦ ?_⟩
  have hlt := h.schwarzian_lt_zero (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (-1) 1)
    (deriv_cubicPosSchwarzianWitness_pos 0).ne'
  rw [schwarzian_cubicPosSchwarzianWitness_zero] at hlt
  norm_num at hlt

/-- Non-tautology witness: there exists a smooth critical-free map $f : \mathbb{R} \to \mathbb{R}$
(`Dynamics.cubicPosSchwarzianWitness`) that does not have nonpositive Schwarzian on $[-1, 1]$. -/
theorem exists_not_hasNonposSchwarzianOn_Icc :
    ∃ f : ℝ → ℝ, ¬ HasNonposSchwarzianOn f (Set.Icc (-1) 1) := by
  refine ⟨cubicPosSchwarzianWitness, fun h ↦ ?_⟩
  have hle := (hasNonposSchwarzianOn_iff.mp h).2 0
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (-1) 1)
    (deriv_cubicPosSchwarzianWitness_pos 0).ne'
  rw [schwarzian_cubicPosSchwarzianWitness_zero] at hle
  norm_num at hle

end Witnesses

end Dynamics
