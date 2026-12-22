module

public import PaperLib.Analysis.Bifurcation.ScalarNormalForm
public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Cusp Bifurcations, Depressed Cubic Potentials, and Codimension-Two Fold Pleats
Codimension-two cusp catastrophe normal form $f_{h, r}(w) = h + r w - w^3$, quartic catastrophe
potential $V_{h, r}(w) = \frac{1}{4} w^4 - \frac{1}{2} r w^2 - h w$, Tschirnhaus cubic depression,
depressed cubic discriminant $\Delta(h, r) = 4 r^3 - 27 h^2$, complete real equilibrium, stability,
and potential classification, and the general codimension-two cusp singularity predicate
`Bifurcation.IsCuspSingularityAt` with its local $C^2$ cuspidal fold-locus curve and sharpness.

## Main declarations
- `cuspNormalForm`, `cuspPotential`, `scaledDepressedCubic`, `tschirnhausShift`, together with
  their `_def`/`_apply` unfolding APIs, reflection symmetries, smoothness, spatial jets, rescaling
  equivalences (`scaledDepressedCubic_eq_mul_cuspNormalForm`, `sqrt_mul_scaledDepressedCubic`),
  and Tschirnhaus depression (`coeff_two_cubic_comp_add_eq_zero_iff`,
  `cubic_add_tschirnhausShift_eq_scaledDepressedCubic`).
- `cuspDiscriminant`, `scaledCuspDiscriminant`, `cuspDiscriminant_eq_cubic_discr`,
  `cuspNormalForm_factor_of_eq_zero`, `cuspPotential_sub_of_cuspNormalForm_eq_zero`, and the
  root-discriminant syzygy `cuspDiscriminant_eq_of_cuspNormalForm_eq_zero`.
- `exists_cuspNormalForm_eq_zero`, `existsUnique_cuspNormalForm_eq_zero_of_neg`,
  `cuspPotential_lt_of_neg`, `exists_three_cuspNormalForm_eq_zero_of_pos`,
  `cuspFold_saddleNode_and_stable`, `exists_cuspFold_saddleNode_branch`,
  `cuspOrigin_of_eq_zero_of_nonpos`, exact `ncard` trichotomy (`1`, `2`, `3`), and positive-scale
  `scaledDepressedCubic` classification transfers.
- `IsCuspSingularityAt`, `isCuspSingularityAt_iff_iteratedDeriv`, `exists_cusp_fold_curve`,
  `isCuspSingularityAt_cuspNormalForm`, `isCuspSingularityAt_scaledDepressedCubic`,
  `not_isCuspSingularityAt_quartic`, and `not_isCuspSingularityAt_degenerateParam`.

## References

* Jasmine Noory, *Cusp Bifurcation in Conceptual Thermohaline Circulation Model*,
  arXiv:2602.11542 (2026) (source licensed under CC BY 4.0).
-/

public section
open Filter Polynomial Set
open scoped ContDiff Topology
namespace Bifurcation

section NormalFormAndPotential
/-- The **canonical cusp normal form** (imperfect pitchfork map) `h + r * w - w ^ 3`. -/
def cuspNormalForm (h r w : ℝ) : ℝ := h + r * w - w ^ 3

/-- Function-level definitional formula for `Bifurcation.cuspNormalForm`. -/
theorem cuspNormalForm_def (h r : ℝ) : cuspNormalForm h r = fun w ↦ h + r * w - w ^ 3 := by rfl

@[simp, grind =] theorem cuspNormalForm_apply (h r w : ℝ) :
    cuspNormalForm h r w = h + r * w - w ^ 3 := by rfl

/-- Joint reflection symmetry `f_{-h, r}(-w) = -f_{h, r}(w)` of `Bifurcation.cuspNormalForm`. -/
theorem cuspNormalForm_neg (h r w : ℝ) : cuspNormalForm (-h) r (-w) = -cuspNormalForm h r w := by
  simp [cuspNormalForm]; ring

/-- `cuspNormalForm h r` is smooth of arbitrary order `n`. -/
theorem contDiff_cuspNormalForm {n : ℕ∞ω} (h r : ℝ) : ContDiff ℝ n (cuspNormalForm h r) := by
  rw [cuspNormalForm_def]; fun_prop

/-- The uncurried three-variable cusp normal form `((h, r), w) ↦ h + r * w - w ^ 3` is smooth. -/
theorem contDiff_cuspNormalForm_uncurry {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : (ℝ × ℝ) × ℝ ↦ cuspNormalForm p.1.1 p.1.2 p.2) := by
  change ContDiff ℝ n fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 + p.1.2 * p.2 - p.2 ^ 3; fun_prop

/-- Pointwise spatial derivative `HasDerivAt` of `Bifurcation.cuspNormalForm`. -/
theorem hasDerivAt_cuspNormalForm (h r w : ℝ) :
    HasDerivAt (cuspNormalForm h r) (r - 3 * w ^ 2) w := by
  rw [cuspNormalForm_def]
  have hd : HasDerivAt (fun y : ℝ ↦ h + r * y - y ^ 3)
      (0 + r * 1 - (3 : ℕ) * w ^ (3 - 1)) w :=
    ((hasDerivAt_const w h).add ((hasDerivAt_id w).const_mul r)).sub (hasDerivAt_pow 3 w)
  exact hd.congr_deriv (by norm_num)

/-- First spatial derivative of `Bifurcation.cuspNormalForm`: `r - 3 * w ^ 2`. -/
@[simp] theorem deriv_cuspNormalForm (h r w : ℝ) :
    deriv (cuspNormalForm h r) w = r - 3 * w ^ 2 := (hasDerivAt_cuspNormalForm h r w).deriv

/-- Second spatial derivative of `Bifurcation.cuspNormalForm`: `-6 * w`. -/
@[simp] theorem deriv_deriv_cuspNormalForm (h r w : ℝ) :
    deriv (deriv (cuspNormalForm h r)) w = -6 * w := by
  rw [funext (deriv_cuspNormalForm h r)]
  have hd : HasDerivAt (fun y : ℝ ↦ r - 3 * y ^ 2) (0 - 3 * ((2 : ℕ) * w ^ (2 - 1))) w :=
    (hasDerivAt_const w r).sub ((hasDerivAt_pow 2 w).const_mul 3)
  exact (hd.congr_deriv (by ring)).deriv

/-- Third spatial derivative of `Bifurcation.cuspNormalForm`: `-6`. -/
@[simp] theorem deriv_deriv_deriv_cuspNormalForm (h r w : ℝ) :
    deriv (deriv (deriv (cuspNormalForm h r))) w = -6 := by
  rw [funext (deriv_deriv_cuspNormalForm h r)]
  exact (((hasDerivAt_id w).const_mul (-6)).congr_deriv (by ring)).deriv

/-- The **quartic catastrophe potential** `w ^ 4 / 4 - r * w ^ 2 / 2 - h * w`. -/
noncomputable def cuspPotential (h r w : ℝ) : ℝ := w ^ 4 / 4 - r * w ^ 2 / 2 - h * w

/-- Function-level definitional formula for `Bifurcation.cuspPotential`. -/
theorem cuspPotential_def (h r : ℝ) :
    cuspPotential h r = fun w ↦ w ^ 4 / 4 - r * w ^ 2 / 2 - h * w := by rfl

@[simp, grind =] theorem cuspPotential_apply (h r w : ℝ) :
    cuspPotential h r w = w ^ 4 / 4 - r * w ^ 2 / 2 - h * w := by rfl

/-- Joint reflection invariance `V_{-h, r}(-w) = V_{h, r}(w)` of `Bifurcation.cuspPotential`. -/
theorem cuspPotential_neg (h r w : ℝ) : cuspPotential (-h) r (-w) = cuspPotential h r w := by
  simp [cuspPotential]; ring

/-- `cuspPotential h r` is smooth of arbitrary order `n`. -/
theorem contDiff_cuspPotential {n : ℕ∞ω} (h r : ℝ) : ContDiff ℝ n (cuspPotential h r) := by
  rw [cuspPotential_def]; fun_prop

/-- Gradient-flow identity: `V_{h, r}'(w) = -f_{h, r}(w)`. -/
theorem hasDerivAt_cuspPotential (h r w : ℝ) :
    HasDerivAt (cuspPotential h r) (-cuspNormalForm h r w) w := by
  rw [cuspPotential_def, cuspNormalForm_apply]
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 4 - r * y ^ 2 / 2 - h * y)
      (((4 : ℕ) * w ^ (4 - 1)) / 4 - r * ((2 : ℕ) * w ^ (2 - 1)) / 2 - h * 1) w :=
    (((hasDerivAt_pow 4 w).div_const 4).sub
      (((hasDerivAt_pow 2 w).const_mul r).div_const 2)).sub ((hasDerivAt_id w).const_mul h)
  exact hd.congr_deriv (by ring)

/-- First derivative of `Bifurcation.cuspPotential`: `-cuspNormalForm h r w`. -/
theorem deriv_cuspPotential (h r w : ℝ) : deriv (cuspPotential h r) w = -cuspNormalForm h r w :=
  (hasDerivAt_cuspPotential h r w).deriv

/-- Second derivative of `Bifurcation.cuspPotential`: `3 * w ^ 2 - r`. -/
@[simp] theorem deriv_deriv_cuspPotential (h r w : ℝ) :
    deriv (deriv (cuspPotential h r)) w = 3 * w ^ 2 - r := by
  rw [funext (deriv_cuspPotential h r), deriv.fun_neg, deriv_cuspNormalForm]; ring

/-- The **scaled depressed cubic** `g_{c; h, r}(s) = h + r * s - c * s ^ 3`. -/
def scaledDepressedCubic (c h r s : ℝ) : ℝ := h + r * s - c * s ^ 3

/-- Function-level definitional formula for `Bifurcation.scaledDepressedCubic`. -/
theorem scaledDepressedCubic_def (c h r : ℝ) :
    scaledDepressedCubic c h r = fun s ↦ h + r * s - c * s ^ 3 := by rfl

@[simp, grind =] theorem scaledDepressedCubic_apply (c h r s : ℝ) :
    scaledDepressedCubic c h r s = h + r * s - c * s ^ 3 := by rfl

/-- Pointwise spatial derivative `HasDerivAt` of `Bifurcation.scaledDepressedCubic`. -/
theorem hasDerivAt_scaledDepressedCubic (c h r s : ℝ) :
    HasDerivAt (scaledDepressedCubic c h r) (r - 3 * c * s ^ 2) s := by
  rw [scaledDepressedCubic_def]
  exact (((hasDerivAt_const s h).add ((hasDerivAt_id s).const_mul r)).sub
    ((hasDerivAt_pow 3 s).const_mul c)).congr_deriv (by ring)

/-- First spatial derivative of `Bifurcation.scaledDepressedCubic`: `r - 3 * c * s ^ 2`. -/
@[simp] theorem deriv_scaledDepressedCubic (c h r s : ℝ) :
    deriv (scaledDepressedCubic c h r) s = r - 3 * c * s ^ 2 :=
  (hasDerivAt_scaledDepressedCubic c h r s).deriv

/-- Second spatial derivative of `Bifurcation.scaledDepressedCubic`: `-6 * c * s`. -/
@[simp] theorem deriv_deriv_scaledDepressedCubic (c h r s : ℝ) :
    deriv (deriv (scaledDepressedCubic c h r)) s = -6 * c * s := by
  rw [funext (deriv_scaledDepressedCubic c h r)]
  exact (((hasDerivAt_const s r).sub ((hasDerivAt_pow 2 s).const_mul (3 * c))).congr_deriv
    (by ring)).deriv

/-- Third spatial derivative of `Bifurcation.scaledDepressedCubic`: `-6 * c`. -/
@[simp] theorem deriv_deriv_deriv_scaledDepressedCubic (c h r s : ℝ) :
    deriv (deriv (deriv (scaledDepressedCubic c h r))) s = -6 * c := by
  rw [funext (deriv_deriv_scaledDepressedCubic c h r)]
  exact (((hasDerivAt_id s).const_mul (-6 * c)).congr_deriv (by ring)).deriv

/-- Exact parameter-division rescaling `g_{c; h, r}(s) = c * f_{h / c, r / c}(s)` for `c ≠ 0`. -/
theorem scaledDepressedCubic_eq_mul_cuspNormalForm {c : ℝ} (hc : c ≠ 0) (h r s : ℝ) :
    scaledDepressedCubic c h r s = c * cuspNormalForm (h / c) (r / c) s := by
  simp only [scaledDepressedCubic_apply, cuspNormalForm_apply]; field_simp

/-- Spatial normalization `√c * g_{c; h, r}(s) = f_{√c * h, r}(√c * s)` for `0 < c`. -/
theorem sqrt_mul_scaledDepressedCubic {c : ℝ} (hc : 0 < c) (h r s : ℝ) :
    √c * scaledDepressedCubic c h r s = cuspNormalForm (√c * h) r (√c * s) := by
  simp only [scaledDepressedCubic_apply, cuspNormalForm_apply]
  have hsq : √c ^ 2 = c := Real.sq_sqrt hc.le
  calc √c * (h + r * s - c * s ^ 3) = √c * h + r * (√c * s) - √c * √c ^ 2 * s ^ 3 := by
        rw [hsq]; ring
    _ = √c * h + r * (√c * s) - (√c * s) ^ 3 := by ring

/-- Zero-set equivalence between `scaledDepressedCubic c h r` and `cuspNormalForm (h / c) (r / c)`
for `0 < c`. -/
theorem scaledDepressedCubic_eq_zero_iff_cuspNormalForm_eq_zero {c : ℝ} (hc : 0 < c) (h r s : ℝ) :
    scaledDepressedCubic c h r s = 0 ↔ cuspNormalForm (h / c) (r / c) s = 0 := by
  rw [scaledDepressedCubic_eq_mul_cuspNormalForm hc.ne', mul_eq_zero]; exact or_iff_right hc.ne'

/-- The **Tschirnhaus translation shift** `-b / (3 * a)` eliminating the `s ^ 2` term. -/
noncomputable def tschirnhausShift (a b : ℝ) : ℝ := -b / (3 * a)

/-- Definitional formula for `Bifurcation.tschirnhausShift`. -/
theorem tschirnhausShift_def (a b : ℝ) : tschirnhausShift a b = -b / (3 * a) := by rfl

@[simp, grind =] theorem tschirnhausShift_apply (a b : ℝ) :
    tschirnhausShift a b = -b / (3 * a) := by rfl

/-- Expansion of `a * (s + k) ^ 3 + b * (s + k) ^ 2 + c₀ * (s + k) + d₀` in powers of `s`. -/
theorem cubic_add_shift_expansion (a b c₀ d₀ k s : ℝ) :
    a * (s + k) ^ 3 + b * (s + k) ^ 2 + c₀ * (s + k) + d₀ =
      a * s ^ 3 + (3 * a * k + b) * s ^ 2 + (3 * a * k ^ 2 + 2 * b * k + c₀) * s +
        (a * k ^ 3 + b * k ^ 2 + c₀ * k + d₀) := by ring

/-- Degree-`2` polynomial coefficient of `a * (X + k) ^ 3 + b * (X + k) ^ 2 + c₀ * (X + k) + d₀`. -/
theorem coeff_two_cubic_comp_add (a b c₀ d₀ k : ℝ) :
    (C a * (X + C k) ^ 3 + C b * (X + C k) ^ 2 + C c₀ * (X + C k) + C d₀ : ℝ[X]).coeff 2 =
      3 * a * k + b := by
  have hexp : (C a * (X + C k) ^ 3 + C b * (X + C k) ^ 2 + C c₀ * (X + C k) + C d₀ : ℝ[X]) =
      (⟨a, 3 * a * k + b, 3 * a * k ^ 2 + 2 * b * k + c₀,
        a * k ^ 3 + b * k ^ 2 + c₀ * k + d₀⟩ : Cubic ℝ).toPoly := by
    simp only [Cubic.toPoly, C_add, C_mul, C_pow, C_ofNat]; ring
  rw [hexp, Cubic.coeff_eq_b]

/-- **Uniqueness of the Tschirnhaus shift:** for `a ≠ 0`, `x = s + k` eliminates the `s ^ 2`
term of `a * x ^ 3 + b * x ^ 2 + c₀ * x + d₀` if and only if `k = tschirnhausShift a b`. -/
theorem coeff_two_cubic_comp_add_eq_zero_iff {a : ℝ} (ha : a ≠ 0) (b c₀ d₀ k : ℝ) :
    (C a * (X + C k) ^ 3 + C b * (X + C k) ^ 2 + C c₀ * (X + C k) + C d₀ : ℝ[X]).coeff 2 = 0 ↔
      k = tschirnhausShift a b := by
  rw [coeff_two_cubic_comp_add, tschirnhausShift_apply]
  have h3a : 3 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  exact ⟨fun hk ↦ by rw [eq_div_iff h3a]; linarith, fun h ↦ by rw [h]; field_simp; ring⟩

/-- Substituting `x = s + tschirnhausShift a b` (`a ≠ 0`) reduces any general real cubic directly
to `Bifurcation.scaledDepressedCubic`. -/
theorem cubic_add_tschirnhausShift_eq_scaledDepressedCubic {a : ℝ} (ha : a ≠ 0) (b c₀ d₀ s : ℝ) :
    a * (s + tschirnhausShift a b) ^ 3 + b * (s + tschirnhausShift a b) ^ 2 +
        c₀ * (s + tschirnhausShift a b) + d₀ =
      scaledDepressedCubic (-a)
        ((2 * b ^ 3 - 9 * a * b * c₀ + 27 * a ^ 2 * d₀) / (27 * a ^ 2))
        ((3 * a * c₀ - b ^ 2) / (3 * a)) s := by
  simp only [tschirnhausShift_apply, scaledDepressedCubic_apply]; field_simp; ring
end NormalFormAndPotential

section DiscriminantAndSyzygy
/-- The **depressed cubic discriminant** `Δ(h, r) = 4 * r ^ 3 - 27 * h ^ 2`. -/
def cuspDiscriminant (h r : ℝ) : ℝ := 4 * r ^ 3 - 27 * h ^ 2

/-- Definitional formula for `Bifurcation.cuspDiscriminant`. -/
theorem cuspDiscriminant_def (h r : ℝ) : cuspDiscriminant h r = 4 * r ^ 3 - 27 * h ^ 2 := by rfl

@[simp, grind =] theorem cuspDiscriminant_apply (h r : ℝ) :
    cuspDiscriminant h r = 4 * r ^ 3 - 27 * h ^ 2 := by rfl

/-- Evenness of `Bifurcation.cuspDiscriminant` in the asymmetry parameter `h`. -/
theorem cuspDiscriminant_neg_left (h r : ℝ) : cuspDiscriminant (-h) r = cuspDiscriminant h r := by
  simp [cuspDiscriminant]

/-- Bridge between `Bifurcation.cuspDiscriminant` and `Cubic.discr` on `w ^ 3 - r * w - h`. -/
theorem cuspDiscriminant_eq_cubic_discr (h r : ℝ) :
    cuspDiscriminant h r = Cubic.discr ⟨1, 0, -r, -h⟩ := by
  simp only [cuspDiscriminant_apply, Cubic.discr]; ring

/-- Linear-quadratic factorization of `cuspNormalForm h r w` around any root `w₀`. -/
theorem cuspNormalForm_factor_of_eq_zero {h r w₀ : ℝ} (hw₀ : cuspNormalForm h r w₀ = 0) (w : ℝ) :
    cuspNormalForm h r w = -(w - w₀) * (w ^ 2 + w₀ * w + (w₀ ^ 2 - r)) := by
  simp only [cuspNormalForm_apply] at hw₀ ⊢; linear_combination hw₀

/-- Exact potential-increment identity around any equilibrium `w₀` of `cuspNormalForm h r`. -/
theorem cuspPotential_sub_of_cuspNormalForm_eq_zero {h r w₀ : ℝ}
    (hw₀ : cuspNormalForm h r w₀ = 0) (w : ℝ) :
    cuspPotential h r w - cuspPotential h r w₀ =
      (w - w₀) ^ 2 / 4 * ((w + w₀) ^ 2 + 2 * (w₀ ^ 2 - r)) := by
  simp only [cuspNormalForm_apply] at hw₀; simp only [cuspPotential_apply]
  linear_combination -(w - w₀) * hw₀

/-- **Root-discriminant polynomial syzygy:** at any equilibrium `cuspNormalForm h r w₀ = 0`,
`cuspDiscriminant h r = (r - 3 * w₀ ^ 2) ^ 2 * (4 * r - 3 * w₀ ^ 2)`. -/
theorem cuspDiscriminant_eq_of_cuspNormalForm_eq_zero {h r w₀ : ℝ}
    (hw₀ : cuspNormalForm h r w₀ = 0) :
    cuspDiscriminant h r = (r - 3 * w₀ ^ 2) ^ 2 * (4 * r - 3 * w₀ ^ 2) := by
  simp only [cuspNormalForm_apply] at hw₀; simp only [cuspDiscriminant_apply]
  linear_combination -27 * (h + r * w₀ - w₀ ^ 3 - 2 * r * w₀ + 2 * w₀ ^ 3) * hw₀

/-- The **scaled cusp discriminant** `4 * (r / c) ^ 3 - 27 * (h / c) ^ 2`. -/
noncomputable def scaledCuspDiscriminant (c h r : ℝ) : ℝ := 4 * (r / c) ^ 3 - 27 * (h / c) ^ 2

/-- Definitional formula for `Bifurcation.scaledCuspDiscriminant`. -/
theorem scaledCuspDiscriminant_def (c h r : ℝ) :
    scaledCuspDiscriminant c h r = 4 * (r / c) ^ 3 - 27 * (h / c) ^ 2 := by rfl

@[simp, grind =] theorem scaledCuspDiscriminant_apply (c h r : ℝ) :
    scaledCuspDiscriminant c h r = 4 * (r / c) ^ 3 - 27 * (h / c) ^ 2 := by rfl

/-- Parameter-division formula `scaledCuspDiscriminant c h r = cuspDiscriminant (h / c) (r / c)`. -/
theorem scaledCuspDiscriminant_eq_cuspDiscriminant (c h r : ℝ) :
    scaledCuspDiscriminant c h r = cuspDiscriminant (h / c) (r / c) := by rfl

/-- Spatial-normalization discriminant relation for `0 < c`:
`cuspDiscriminant (√c * h) r = c ^ 3 * scaledCuspDiscriminant c h r`. -/
theorem cuspDiscriminant_sqrt_eq_pow_mul_scaledCuspDiscriminant {c : ℝ} (hc : 0 < c) (h r : ℝ) :
    cuspDiscriminant (√c * h) r = c ^ 3 * scaledCuspDiscriminant c h r := by
  simp only [cuspDiscriminant_apply, scaledCuspDiscriminant_apply]
  have hsq : √c ^ 2 = c := Real.sq_sqrt hc.le
  have hc0 : c ≠ 0 := hc.ne'; field_simp; rw [hsq]; ring
end DiscriminantAndSyzygy

section Classification
/-- Every parameter pair `(h, r)` of `cuspNormalForm` admits at least one real equilibrium `w`. -/
theorem exists_cuspNormalForm_eq_zero (h r : ℝ) : ∃ w : ℝ, cuspNormalForm h r w = 0 := by
  set M : ℝ := |h| + |r| + 1
  have hM1 : 1 ≤ M := by dsimp only [M]; linarith [abs_nonneg h, abs_nonneg r]
  have hM_sq : |h| + |r| * M + 1 ≤ M ^ 2 := by
    dsimp only [M]; nlinarith [abs_nonneg h, abs_nonneg r]
  have hM_cube : M ^ 2 ≤ M ^ 3 := by nlinarith [sq_nonneg M, hM1]
  have hrM_pos : r * M ≤ |r| * M := mul_le_mul_of_nonneg_right (le_abs_self r) (by linarith)
  have hrM_neg : -(|r| * M) ≤ r * M := by
    linarith [mul_le_mul_of_nonneg_right (neg_abs_le r) (by linarith : 0 ≤ M)]
  have hneg : 0 ≤ cuspNormalForm h r (-M) := by
    rw [show cuspNormalForm h r (-M) = h - r * M + M ^ 3 by simp [cuspNormalForm]; ring]
    linarith [neg_abs_le h]
  have hpos : cuspNormalForm h r M ≤ 0 := by rw [cuspNormalForm_apply]; linarith [le_abs_self h]
  obtain ⟨w, -, hw⟩ := intermediate_value_Icc' (by linarith : -M ≤ M)
    (contDiff_cuspNormalForm (n := 0) h r).continuous.continuousOn ⟨hpos, hneg⟩
  exact ⟨w, hw⟩

private lemma cuspPotential_taylor_at_root {h r w₀ : ℝ} (hw₀ : cuspNormalForm h r w₀ = 0) (w : ℝ) :
    cuspPotential h r w - cuspPotential h r w₀ =
      (w - w₀) ^ 2 * (-deriv (cuspNormalForm h r) w₀ / 2 + w₀ * (w - w₀) + (w - w₀) ^ 2 / 4) := by
  rw [cuspPotential_sub_of_cuspNormalForm_eq_zero hw₀, deriv_cuspNormalForm]; ring

/-- Any linearly stable equilibrium (`deriv < 0`) of `cuspNormalForm h r` is a local minimum of
`cuspPotential h r`. -/
theorem isLocalMin_cuspPotential_of_deriv_neg {h r w₀ : ℝ}
    (hw₀ : cuspNormalForm h r w₀ = 0) (hd : deriv (cuspNormalForm h r) w₀ < 0) :
    IsLocalMin (cuspPotential h r) w₀ := by
  set q : ℝ → ℝ := fun w ↦ -deriv (cuspNormalForm h r) w₀ / 2 + w₀ * (w - w₀) + (w - w₀) ^ 2 / 4
  have hq0 : 0 < q w₀ := by dsimp only [q]; linarith
  have hq_cont : Continuous q := by dsimp only [q]; fun_prop
  filter_upwards [hq_cont.continuousAt.eventually (lt_mem_nhds hq0)] with w hw
  have hdiff : cuspPotential h r w - cuspPotential h r w₀ = (w - w₀) ^ 2 * q w :=
    cuspPotential_taylor_at_root hw₀ w
  linarith [mul_nonneg (sq_nonneg (w - w₀)) hw.le]

/-- Any linearly unstable equilibrium (`0 < deriv`) of `cuspNormalForm h r` is a local maximum of
`cuspPotential h r`. -/
theorem isLocalMax_cuspPotential_of_deriv_pos {h r w₀ : ℝ}
    (hw₀ : cuspNormalForm h r w₀ = 0) (hd : 0 < deriv (cuspNormalForm h r) w₀) :
    IsLocalMax (cuspPotential h r) w₀ := by
  set q : ℝ → ℝ := fun w ↦ -deriv (cuspNormalForm h r) w₀ / 2 + w₀ * (w - w₀) + (w - w₀) ^ 2 / 4
  have hq0 : q w₀ < 0 := by dsimp only [q]; linarith
  have hq_cont : Continuous q := by dsimp only [q]; fun_prop
  filter_upwards [hq_cont.continuousAt.eventually (gt_mem_nhds hq0)] with w hw
  have hdiff : cuspPotential h r w - cuspPotential h r w₀ = (w - w₀) ^ 2 * q w :=
    cuspPotential_taylor_at_root hw₀ w
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (w - w₀)) hw.le]

private lemma four_mul_sub_three_sq_neg_of_neg {h r w₀ : ℝ} (hΔ : cuspDiscriminant h r < 0)
    (hw₀ : cuspNormalForm h r w₀ = 0) : 4 * r - 3 * w₀ ^ 2 < 0 := by
  rw [cuspDiscriminant_eq_of_cuspNormalForm_eq_zero hw₀] at hΔ
  by_contra hge; push Not at hge; linarith [mul_nonneg (sq_nonneg (r - 3 * w₀ ^ 2)) hge]

/-- **Monostable linear stability (`cuspDiscriminant h r < 0`):** `deriv < 0` at `w₀`. -/
theorem deriv_cuspNormalForm_neg_of_neg {h r w₀ : ℝ} (hΔ : cuspDiscriminant h r < 0)
    (hw₀ : cuspNormalForm h r w₀ = 0) : deriv (cuspNormalForm h r) w₀ < 0 := by
  have h4r := four_mul_sub_three_sq_neg_of_neg hΔ hw₀
  rw [deriv_cuspNormalForm]; nlinarith [sq_nonneg w₀]

/-- **Monostable global restoring sign (`cuspDiscriminant h r < 0`):** `(w - w₀) * f_{h, r}(w) < 0`
for all `w ≠ w₀`. -/
theorem mul_cuspNormalForm_neg_of_neg {h r w₀ w : ℝ} (hΔ : cuspDiscriminant h r < 0)
    (hw₀ : cuspNormalForm h r w₀ = 0) (hne : w ≠ w₀) :
    (w - w₀) * cuspNormalForm h r w < 0 := by
  have h4r := four_mul_sub_three_sq_neg_of_neg hΔ hw₀
  have hQ : 0 < w ^ 2 + w₀ * w + (w₀ ^ 2 - r) := by nlinarith [sq_nonneg (w + w₀ / 2)]
  rw [cuspNormalForm_factor_of_eq_zero hw₀ w]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]

/-- **Monostable uniqueness (`cuspDiscriminant h r < 0`):** unique real equilibrium. -/
theorem existsUnique_cuspNormalForm_eq_zero_of_neg {h r : ℝ} (hΔ : cuspDiscriminant h r < 0) :
    ∃! w₀ : ℝ, cuspNormalForm h r w₀ = 0 := by
  obtain ⟨w₀, hw₀⟩ := exists_cuspNormalForm_eq_zero h r
  refine ⟨w₀, hw₀, fun w hw ↦ ?_⟩; dsimp only at hw; by_contra hne
  have hlt := mul_cuspNormalForm_neg_of_neg hΔ hw₀ hne
  rw [hw, mul_zero] at hlt; exact lt_irrefl 0 hlt

/-- **Monostable strict global potential minimum (`cuspDiscriminant h r < 0`):**
`cuspPotential h r w₀ < cuspPotential h r w` for all `w ≠ w₀`. -/
theorem cuspPotential_lt_of_neg {h r w₀ w : ℝ} (hΔ : cuspDiscriminant h r < 0)
    (hw₀ : cuspNormalForm h r w₀ = 0) (hne : w ≠ w₀) :
    cuspPotential h r w₀ < cuspPotential h r w := by
  have h4r := four_mul_sub_three_sq_neg_of_neg hΔ hw₀
  have hw2r : 0 < w₀ ^ 2 - r := by nlinarith [sq_nonneg w₀]
  have hdiff := cuspPotential_sub_of_cuspNormalForm_eq_zero hw₀ w
  have hpos1 : 0 < (w - w₀) ^ 2 / 4 :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by norm_num)
  have hpos2 : 0 < (w + w₀) ^ 2 + 2 * (w₀ ^ 2 - r) := by nlinarith [sq_nonneg (w + w₀)]
  linarith [mul_pos hpos1 hpos2]

/-- In the monostable regime `cuspDiscriminant h r < 0`, the equilibrium set has cardinality `1`. -/
theorem ncard_cuspNormalForm_eq_zero_of_neg {h r : ℝ} (hΔ : cuspDiscriminant h r < 0) :
    {w : ℝ | cuspNormalForm h r w = 0}.ncard = 1 := by
  obtain ⟨w₀, hw₀, huniq⟩ := existsUnique_cuspNormalForm_eq_zero_of_neg hΔ
  rw [show {w : ℝ | cuspNormalForm h r w = 0} = {w₀} from
    Set.ext fun w ↦ ⟨fun hw ↦ huniq w hw, fun hw ↦ hw ▸ hw₀⟩, ncard_singleton]

private lemma deriv_cubic_three_roots {h r w₁ w₂ w₃ : ℝ}
    (hfac : ∀ w : ℝ, cuspNormalForm h r w = -(w - w₁) * (w - w₂) * (w - w₃)) :
    deriv (cuspNormalForm h r) w₁ = -(w₁ - w₂) * (w₁ - w₃) ∧
      deriv (cuspNormalForm h r) w₂ = -(w₂ - w₁) * (w₂ - w₃) ∧
      deriv (cuspNormalForm h r) w₃ = -(w₃ - w₁) * (w₃ - w₂) := by
  have hr_eq : r = -(w₁ * w₂ + w₁ * w₃ + w₂ * w₃) ∧ w₁ + w₂ + w₃ = 0 := by
    have h0 := hfac 0; have h1 := hfac 1; have hm1 := hfac (-1); have h2 := hfac 2
    simp only [cuspNormalForm_apply] at h0 h1 hm1 h2; constructor <;> linarith
  have hw₃ : w₃ = -(w₁ + w₂) := by linarith [hr_eq.2]
  simp only [deriv_cuspNormalForm, hr_eq.1, hw₃]; exact ⟨by ring, by ring, by ring⟩

/-- **Bistable classification (`0 < cuspDiscriminant h r`):** three ordered real equilibria
`w₁ < w₂ < w₃` with alternating linearized stabilities (`< 0`, `> 0`, `< 0`) and local potential
minima at `w₁, w₃` separated by a local potential maximum at `w₂`. -/
theorem exists_three_cuspNormalForm_eq_zero_of_pos {h r : ℝ} (hΔ : 0 < cuspDiscriminant h r) :
    ∃ w₁ w₂ w₃ : ℝ, w₁ < w₂ ∧ w₂ < w₃ ∧
      {w : ℝ | cuspNormalForm h r w = 0} = {w₁, w₂, w₃} ∧
      deriv (cuspNormalForm h r) w₁ < 0 ∧ 0 < deriv (cuspNormalForm h r) w₂ ∧
      deriv (cuspNormalForm h r) w₃ < 0 ∧ IsLocalMin (cuspPotential h r) w₁ ∧
      IsLocalMax (cuspPotential h r) w₂ ∧ IsLocalMin (cuspPotential h r) w₃ := by
  obtain ⟨w₀, hw₀⟩ := exists_cuspNormalForm_eq_zero h r
  rw [cuspDiscriminant_eq_of_cuspNormalForm_eq_zero hw₀] at hΔ
  have hsq_ne : r - 3 * w₀ ^ 2 ≠ 0 := fun hz ↦ by simp [hz] at hΔ
  have h4r : 0 < 4 * r - 3 * w₀ ^ 2 := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (r - 3 * w₀ ^ 2)) hle]
  set d : ℝ := √(4 * r - 3 * w₀ ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr h4r
  have hd_sq : d ^ 2 = 4 * r - 3 * w₀ ^ 2 := Real.sq_sqrt h4r.le
  set α : ℝ := (-w₀ - d) / 2; set β : ℝ := (-w₀ + d) / 2
  have hαβ : α < β := by dsimp only [α, β]; linarith
  have hQ_fac (w : ℝ) : w ^ 2 + w₀ * w + (w₀ ^ 2 - r) = (w - α) * (w - β) := by
    dsimp only [α, β]; linear_combination hd_sq / 4
  have hw₀_ne : (w₀ - α) * (w₀ - β) ≠ 0 := by rw [← hQ_fac w₀]; intro hz; apply hsq_ne; linarith
  have hw₀_ne_α : w₀ ≠ α := fun heq ↦ hw₀_ne (by simp [heq])
  have hw₀_ne_β : w₀ ≠ β := fun heq ↦ hw₀_ne (by simp [heq])
  have hfac_raw (w : ℝ) : cuspNormalForm h r w = -(w - w₀) * (w - α) * (w - β) := by
    rw [cuspNormalForm_factor_of_eq_zero hw₀ w, hQ_fac w]; ring
  have hsort : ∃ w₁ w₂ w₃ : ℝ, w₁ < w₂ ∧ w₂ < w₃ ∧
      ∀ w : ℝ, cuspNormalForm h r w = -(w - w₁) * (w - w₂) * (w - w₃) := by
    rcases lt_or_gt_of_ne hw₀_ne_α with hlt₁ | hgt₁
    · exact ⟨w₀, α, β, hlt₁, hαβ, hfac_raw⟩
    · rcases lt_or_gt_of_ne hw₀_ne_β with hlt₂ | hgt₂
      · exact ⟨α, w₀, β, hgt₁, hlt₂, fun w ↦ by rw [hfac_raw w]; ring⟩
      · exact ⟨α, β, w₀, hαβ, hgt₂, fun w ↦ by rw [hfac_raw w]; ring⟩
  obtain ⟨w₁, w₂, w₃, hw₁₂, hw₂₃, hfac⟩ := hsort
  have hset : {w : ℝ | cuspNormalForm h r w = 0} = {w₁, w₂, w₃} := by
    ext w; simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, hfac w, mul_eq_zero,
      neg_eq_zero, sub_eq_zero]; tauto
  obtain ⟨hd₁_eq, hd₂_eq, hd₃_eq⟩ := deriv_cubic_three_roots hfac
  have hd₁ : deriv (cuspNormalForm h r) w₁ < 0 := by rw [hd₁_eq]; nlinarith
  have hd₂ : 0 < deriv (cuspNormalForm h r) w₂ := by rw [hd₂_eq]; nlinarith
  have hd₃ : deriv (cuspNormalForm h r) w₃ < 0 := by rw [hd₃_eq]; nlinarith
  exact ⟨w₁, w₂, w₃, hw₁₂, hw₂₃, hset, hd₁, hd₂, hd₃,
    isLocalMin_cuspPotential_of_deriv_neg (by rw [hfac]; ring) hd₁,
    isLocalMax_cuspPotential_of_deriv_pos (by rw [hfac]; ring) hd₂,
    isLocalMin_cuspPotential_of_deriv_neg (by rw [hfac]; ring) hd₃⟩

/-- In the bistable regime `0 < cuspDiscriminant h r`, the equilibrium set has cardinality `3`. -/
theorem ncard_cuspNormalForm_eq_zero_of_pos {h r : ℝ} (hΔ : 0 < cuspDiscriminant h r) :
    {w : ℝ | cuspNormalForm h r w = 0}.ncard = 3 := by
  obtain ⟨w₁, w₂, w₃, hw₁₂, hw₂₃, hset, -⟩ := exists_three_cuspNormalForm_eq_zero_of_pos hΔ
  rw [hset, ncard_insert_of_notMem, ncard_pair hw₂₃.ne]; simp [hw₁₂.ne, (hw₁₂.trans hw₂₃).ne]

/-- **Fold pleat curves (`cuspDiscriminant h r = 0` and `0 < r`):** explicit double saddle-node
equilibrium `w_sn = -3 * h / (2 * r) ≠ 0` and simple stable equilibrium `-2 * w_sn`. -/
theorem cuspFold_saddleNode_and_stable {h r : ℝ} (hΔ : cuspDiscriminant h r = 0) (hr : 0 < r) :
    let w_sn : ℝ := -3 * h / (2 * r)
    w_sn ≠ 0 ∧ cuspNormalForm h r w_sn = 0 ∧ deriv (cuspNormalForm h r) w_sn = 0 ∧
      deriv (deriv (cuspNormalForm h r)) w_sn = -6 * w_sn ∧
      deriv (deriv (cuspNormalForm h r)) w_sn ≠ 0 ∧
      deriv (fun h' ↦ cuspNormalForm h' r w_sn) h = 1 ∧
      deriv (fun h' ↦ cuspNormalForm h' r w_sn) h ≠ 0 ∧
      cuspNormalForm h r (-2 * w_sn) = 0 ∧ deriv (cuspNormalForm h r) (-2 * w_sn) < 0 ∧
      {w : ℝ | cuspNormalForm h r w = 0} = {w_sn, -2 * w_sn} := by
  intro w_sn; simp only [cuspDiscriminant_apply] at hΔ
  have hh_ne : h ≠ 0 := fun hh0 ↦ by rw [hh0] at hΔ; nlinarith [pow_pos hr 3]
  have hwsn_ne : w_sn ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hh_ne) (mul_ne_zero two_ne_zero hr.ne')
  have h3w_sq : 3 * w_sn ^ 2 = r := by
    have hmul : 4 * r ^ 2 * (3 * w_sn ^ 2 - r) = 0 := by dsimp only [w_sn]; field_simp; linarith
    exact (mul_eq_zero.mp hmul).elim (fun hr0 ↦ by exfalso; nlinarith [sq_pos_of_pos hr])
      fun hdiff ↦ by linarith
  have hh_eq : h = -2 * w_sn ^ 3 := by
    have h1 : 2 * r * w_sn = -3 * h := by dsimp only [w_sn]; field_simp
    rw [← h3w_sq] at h1; linarith [show 2 * (3 * w_sn ^ 2) * w_sn = 6 * w_sn ^ 3 by ring]
  have hfac (w : ℝ) : cuspNormalForm h r w = -(w - w_sn) ^ 2 * (w + 2 * w_sn) := by
    rw [cuspNormalForm_apply, hh_eq, ← h3w_sq]; ring
  have hdh : deriv (fun h' ↦ cuspNormalForm h' r w_sn) h = 1 := by
    rw [show (fun h' ↦ cuspNormalForm h' r w_sn) =
      fun h' ↦ h' + (r * w_sn - w_sn ^ 3) by ext h'; simp [cuspNormalForm]; ring]
    exact ((hasDerivAt_id' h).add_const (r * w_sn - w_sn ^ 3)).deriv
  refine ⟨hwsn_ne, by rw [hfac]; ring, by rw [deriv_cuspNormalForm, h3w_sq]; ring,
    deriv_deriv_cuspNormalForm h r w_sn, ?_, hdh, hdh ▸ one_ne_zero, by rw [hfac]; ring, ?_, ?_⟩
  · rw [deriv_deriv_cuspNormalForm]; exact mul_ne_zero (by norm_num) hwsn_ne
  · rw [deriv_cuspNormalForm]; linarith [show 3 * (-2 * w_sn) ^ 2 = 4 * r by
      linear_combination 4 * h3w_sq]
  · ext w; simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, hfac w, mul_eq_zero,
      neg_eq_zero, sq_eq_zero_iff, sub_eq_zero]
    exact ⟨fun h ↦ h.elim Or.inl fun hw2 ↦ Or.inr (by linarith), by rintro (rfl | rfl) <;> simp⟩

/-- Along the fold pleat curves (`cuspDiscriminant h r = 0` and `0 < r`), `ncard = 2`. -/
theorem ncard_cuspNormalForm_eq_zero_of_eq_zero_of_pos {h r : ℝ}
    (hΔ : cuspDiscriminant h r = 0) (hr : 0 < r) :
    {w : ℝ | cuspNormalForm h r w = 0}.ncard = 2 := by
  obtain ⟨hwsn_ne, -, -, -, -, -, -, -, -, hset⟩ := cuspFold_saddleNode_and_stable hΔ hr
  rw [hset, ncard_pair]; intro heq; apply hwsn_ne; linarith

/-- Local smooth saddle-node turning-point curve `h' = hCurve w` at `w_sn = -3 * h / (2 * r)` along
either fold pleat (`cuspDiscriminant h r = 0`, `0 < r`), via `exists_saddleNode_branch`. -/
theorem exists_cuspFold_saddleNode_branch {h r : ℝ}
    (hΔ : cuspDiscriminant h r = 0) (hr : 0 < r) :
    let w_sn : ℝ := -3 * h / (2 * r)
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ hCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) hCurve (Ioo (w_sn - ε) (w_sn + ε)) ∧ hCurve w_sn = h ∧
      (∀ h' ∈ Ioo (h - η) (h + η), ∀ w ∈ Ioo (w_sn - ε) (w_sn + ε),
        cuspNormalForm h' r w = 0 ↔ h' = hCurve w) ∧
      deriv hCurve w_sn = 0 ∧ deriv (deriv hCurve) w_sn = 6 * w_sn ∧
      deriv (deriv hCurve) w_sn ≠ 0 := by
  intro w_sn
  obtain ⟨-, hf0, hx0, hxx_val, hxx_ne, hμ_val, hμ_ne, -⟩ := cuspFold_saddleNode_and_stable hΔ hr
  set f : ℝ × ℝ → ℝ := fun p ↦ cuspNormalForm p.1 r p.2
  have hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f univ := by
    change ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ p.1 + r * p.2 - p.2 ^ 3) univ; fun_prop
  obtain ⟨ε, hε, η, hη, -, hCurve, hhC, hhC0, -, hiff, hd1, hd2, hd2_ne, -⟩ :=
    exists_saddleNode_branch (f := f) (Ω := univ) (μ₀ := h) (x₀ := w_sn) (k := ⊤)
      isOpen_univ (mem_univ _) (by decide) hf_smooth hf0 hx0 hμ_ne hxx_ne
  have hd2_eq : deriv (deriv hCurve) w_sn = 6 * w_sn := by
    rw [hd2]; change -deriv (deriv (cuspNormalForm h r)) w_sn /
      deriv (fun h' ↦ cuspNormalForm h' r w_sn) h = 6 * w_sn
    rw [hxx_val, hμ_val]; ring
  exact ⟨ε, hε, η, hη, hCurve, hhC, hhC0, hiff, hd1, hd2_eq, hd2_ne⟩

/-- **Cusp origin (`cuspDiscriminant h r = 0` and `r ≤ 0`):** `h = 0 ∧ r = 0` and root set `{0}`. -/
theorem cuspOrigin_of_eq_zero_of_nonpos {h r : ℝ} (hΔ : cuspDiscriminant h r = 0) (hr : r ≤ 0) :
    h = 0 ∧ r = 0 ∧ {w : ℝ | cuspNormalForm h r w = 0} = {0} := by
  simp only [cuspDiscriminant_apply] at hΔ
  have hr3_nonpos : r ^ 3 ≤ 0 := by nlinarith [sq_nonneg r]
  have hh2 : h ^ 2 = 0 := by nlinarith [sq_nonneg h]
  have hh0 : h = 0 := (pow_eq_zero_iff two_ne_zero).mp hh2
  have hr0 : r = 0 := (pow_eq_zero_iff (by norm_num)).mp (by linarith : r ^ 3 = 0)
  refine ⟨hh0, hr0, ?_⟩; subst hh0 hr0; ext w; simp [cuspNormalForm]

/-- For every `(h, r) ∈ ℝ × ℝ`, `{w | cuspNormalForm h r w = 0}` is finite. -/
theorem finite_cuspNormalForm_eq_zero (h r : ℝ) : {w : ℝ | cuspNormalForm h r w = 0}.Finite := by
  rcases lt_trichotomy (cuspDiscriminant h r) 0 with hneg | hzero | hpos
  · obtain ⟨w₀, hw₀, huniq⟩ := existsUnique_cuspNormalForm_eq_zero_of_neg hneg
    rw [show {w : ℝ | cuspNormalForm h r w = 0} = {w₀} from
      Set.ext fun w ↦ ⟨fun hw ↦ huniq w hw, fun hw ↦ hw ▸ hw₀⟩]; exact finite_singleton w₀
  · rcases le_or_gt r 0 with hr | hr
    · rw [(cuspOrigin_of_eq_zero_of_nonpos hzero hr).2.2]; exact finite_singleton 0
    · rw [(cuspFold_saddleNode_and_stable hzero hr).2.2.2.2.2.2.2.2.2]
      exact (finite_singleton _).insert _
  · obtain ⟨w₁, w₂, w₃, -, -, hset, -⟩ := exists_three_cuspNormalForm_eq_zero_of_pos hpos
    rw [hset]; exact ((finite_singleton _).insert _).insert _

/-- Exact characterization of cardinality `1` for `{w | cuspNormalForm h r w = 0}`. -/
theorem ncard_cuspNormalForm_eq_zero_eq_one_iff (h r : ℝ) :
    {w : ℝ | cuspNormalForm h r w = 0}.ncard = 1 ↔ cuspDiscriminant h r < 0 ∨ (h = 0 ∧ r = 0) := by
  rcases lt_trichotomy (cuspDiscriminant h r) 0 with hneg | hzero | hpos
  · rw [ncard_cuspNormalForm_eq_zero_of_neg hneg]; exact ⟨fun _ ↦ Or.inl hneg, fun _ ↦ rfl⟩
  · rcases le_or_gt r 0 with hr | hr
    · obtain ⟨hh0, hr0, hset⟩ := cuspOrigin_of_eq_zero_of_nonpos hzero hr
      rw [hset, ncard_singleton]; exact ⟨fun _ ↦ Or.inr ⟨hh0, hr0⟩, fun _ ↦ rfl⟩
    · rw [ncard_cuspNormalForm_eq_zero_of_eq_zero_of_pos hzero hr]
      exact ⟨fun h2 ↦ by norm_num at h2,
        fun hd ↦ hd.elim (fun hlt ↦ by linarith) fun ⟨_, hr0⟩ ↦ absurd hr0 hr.ne'⟩
  · rw [ncard_cuspNormalForm_eq_zero_of_pos hpos]
    exact ⟨fun h3 ↦ by norm_num at h3,
      fun hd ↦ hd.elim (fun hlt ↦ by linarith) fun ⟨hh0, hr0⟩ ↦ by subst hh0 hr0; simp at hpos⟩

/-- Exact characterization of cardinality `2` for `{w | cuspNormalForm h r w = 0}`. -/
theorem ncard_cuspNormalForm_eq_zero_eq_two_iff (h r : ℝ) :
    {w : ℝ | cuspNormalForm h r w = 0}.ncard = 2 ↔ cuspDiscriminant h r = 0 ∧ 0 < r := by
  rcases lt_trichotomy (cuspDiscriminant h r) 0 with hneg | hzero | hpos
  · rw [ncard_cuspNormalForm_eq_zero_of_neg hneg]
    exact ⟨fun h1 ↦ by norm_num at h1, fun ⟨hz, _⟩ ↦ absurd hz hneg.ne⟩
  · rcases le_or_gt r 0 with hr | hr
    · rw [(cuspOrigin_of_eq_zero_of_nonpos hzero hr).2.2, ncard_singleton]
      exact ⟨fun h1 ↦ by norm_num at h1, fun ⟨_, hr'⟩ ↦ by linarith⟩
    · rw [ncard_cuspNormalForm_eq_zero_of_eq_zero_of_pos hzero hr]
      exact ⟨fun _ ↦ ⟨hzero, hr⟩, fun _ ↦ rfl⟩
  · rw [ncard_cuspNormalForm_eq_zero_of_pos hpos]
    exact ⟨fun h3 ↦ by norm_num at h3, fun ⟨hz, _⟩ ↦ absurd hz hpos.ne'⟩

/-- Exact characterization of cardinality `3` for `{w | cuspNormalForm h r w = 0}`. -/
theorem ncard_cuspNormalForm_eq_zero_eq_three_iff (h r : ℝ) :
    {w : ℝ | cuspNormalForm h r w = 0}.ncard = 3 ↔ 0 < cuspDiscriminant h r := by
  rcases lt_trichotomy (cuspDiscriminant h r) 0 with hneg | hzero | hpos
  · rw [ncard_cuspNormalForm_eq_zero_of_neg hneg]
    exact ⟨fun h1 ↦ by norm_num at h1, fun hp ↦ by linarith⟩
  · rcases le_or_gt r 0 with hr | hr
    · rw [(cuspOrigin_of_eq_zero_of_nonpos hzero hr).2.2, ncard_singleton]
      exact ⟨fun h1 ↦ by norm_num at h1, fun hp ↦ by linarith⟩
    · rw [ncard_cuspNormalForm_eq_zero_of_eq_zero_of_pos hzero hr]
      exact ⟨fun h2 ↦ by norm_num at h2, fun hp ↦ by linarith⟩
  · rw [ncard_cuspNormalForm_eq_zero_of_pos hpos]; exact ⟨fun _ ↦ hpos, fun _ ↦ rfl⟩

private lemma deriv_scaledDepressedCubic_eq_mul {c : ℝ} (hc : c ≠ 0) (h r s : ℝ) :
    deriv (scaledDepressedCubic c h r) s = c * deriv (cuspNormalForm (h / c) (r / c)) s := by
  rw [deriv_scaledDepressedCubic, deriv_cuspNormalForm]; field_simp

private lemma zeroSet_scaledDepressedCubic_eq {c : ℝ} (hc : 0 < c) (h r : ℝ) :
    {s : ℝ | scaledDepressedCubic c h r s = 0} =
      {s : ℝ | cuspNormalForm (h / c) (r / c) s = 0} := by
  ext s; exact scaledDepressedCubic_eq_zero_iff_cuspNormalForm_eq_zero hc h r s

/-- Existence of at least one real root for `scaledDepressedCubic c h r` when `0 < c`. -/
theorem exists_scaledDepressedCubic_eq_zero {c : ℝ} (hc : 0 < c) (h r : ℝ) :
    ∃ s : ℝ, scaledDepressedCubic c h r s = 0 := by
  obtain ⟨s, hs⟩ := exists_cuspNormalForm_eq_zero (h / c) (r / c)
  exact ⟨s, (scaledDepressedCubic_eq_zero_iff_cuspNormalForm_eq_zero hc h r s).mpr hs⟩

/-- Monostable uniqueness for `scaledDepressedCubic c h r` (`0 < c`, `Δ_c < 0`). -/
theorem existsUnique_scaledDepressedCubic_eq_zero_of_neg {c h r : ℝ} (hc : 0 < c)
    (hΔ : scaledCuspDiscriminant c h r < 0) :
    ∃! s₀ : ℝ, scaledDepressedCubic c h r s₀ = 0 := by
  rw [scaledCuspDiscriminant_eq_cuspDiscriminant] at hΔ
  simpa only [scaledDepressedCubic_eq_zero_iff_cuspNormalForm_eq_zero hc h r] using
    existsUnique_cuspNormalForm_eq_zero_of_neg hΔ

/-- Complete monostable properties for `scaledDepressedCubic c h r` (`0 < c`, `Δ_c < 0`). -/
theorem scaledDepressedCubic_monostable_of_neg {c h r s₀ : ℝ} (hc : 0 < c)
    (hΔ : scaledCuspDiscriminant c h r < 0) (hs₀ : scaledDepressedCubic c h r s₀ = 0) :
    deriv (scaledDepressedCubic c h r) s₀ < 0 ∧
      (∀ s : ℝ, s ≠ s₀ → (s - s₀) * scaledDepressedCubic c h r s < 0) ∧
      {s : ℝ | scaledDepressedCubic c h r s = 0}.ncard = 1 := by
  rw [scaledCuspDiscriminant_eq_cuspDiscriminant] at hΔ
  have hs₀' := (scaledDepressedCubic_eq_zero_iff_cuspNormalForm_eq_zero hc h r s₀).mp hs₀
  refine ⟨?_, fun s hne ↦ ?_, ?_⟩
  · rw [deriv_scaledDepressedCubic_eq_mul hc.ne']
    exact mul_neg_of_pos_of_neg hc (deriv_cuspNormalForm_neg_of_neg hΔ hs₀')
  · rw [scaledDepressedCubic_eq_mul_cuspNormalForm hc.ne']
    nlinarith [mul_cuspNormalForm_neg_of_neg hΔ hs₀' hne]
  · rw [zeroSet_scaledDepressedCubic_eq hc, ncard_cuspNormalForm_eq_zero_of_neg hΔ]

/-- Bistable classification for `scaledDepressedCubic c h r` (`0 < c`, `0 < Δ_c`). -/
theorem exists_three_scaledDepressedCubic_eq_zero_of_pos {c h r : ℝ} (hc : 0 < c)
    (hΔ : 0 < scaledCuspDiscriminant c h r) :
    ∃ s₁ s₂ s₃ : ℝ, s₁ < s₂ ∧ s₂ < s₃ ∧
      {s : ℝ | scaledDepressedCubic c h r s = 0} = {s₁, s₂, s₃} ∧
      deriv (scaledDepressedCubic c h r) s₁ < 0 ∧ 0 < deriv (scaledDepressedCubic c h r) s₂ ∧
      deriv (scaledDepressedCubic c h r) s₃ < 0 := by
  rw [scaledCuspDiscriminant_eq_cuspDiscriminant] at hΔ
  obtain ⟨s₁, s₂, s₃, hs₁₂, hs₂₃, hset, hd₁, hd₂, hd₃, -⟩ :=
    exists_three_cuspNormalForm_eq_zero_of_pos hΔ
  refine ⟨s₁, s₂, s₃, hs₁₂, hs₂₃, by rwa [zeroSet_scaledDepressedCubic_eq hc], ?_, ?_, ?_⟩
  · rw [deriv_scaledDepressedCubic_eq_mul hc.ne']; exact mul_neg_of_pos_of_neg hc hd₁
  · rw [deriv_scaledDepressedCubic_eq_mul hc.ne']; exact mul_pos hc hd₂
  · rw [deriv_scaledDepressedCubic_eq_mul hc.ne']; exact mul_neg_of_pos_of_neg hc hd₃

/-- Fold-pleat classification for `scaledDepressedCubic c h r` (`0 < c`, `Δ_c = 0`, `0 < r`). -/
theorem scaledDepressedCubic_fold_of_eq_zero_of_pos {c h r : ℝ} (hc : 0 < c)
    (hΔ : scaledCuspDiscriminant c h r = 0) (hr : 0 < r) :
    let s_sn : ℝ := -3 * h / (2 * r)
    s_sn ≠ 0 ∧ scaledDepressedCubic c h r s_sn = 0 ∧ deriv (scaledDepressedCubic c h r) s_sn = 0 ∧
      deriv (deriv (scaledDepressedCubic c h r)) s_sn ≠ 0 ∧
      scaledDepressedCubic c h r (-2 * s_sn) = 0 ∧
      deriv (scaledDepressedCubic c h r) (-2 * s_sn) < 0 ∧
      {s : ℝ | scaledDepressedCubic c h r s = 0} = {s_sn, -2 * s_sn} ∧
      {s : ℝ | scaledDepressedCubic c h r s = 0}.ncard = 2 := by
  intro s_sn; rw [scaledCuspDiscriminant_eq_cuspDiscriminant] at hΔ
  have hrc : 0 < r / c := div_pos hr hc
  have hssn_eq : -3 * (h / c) / (2 * (r / c)) = s_sn := by
    dsimp only [s_sn]; have hc0 := hc.ne'; have hr0 := hr.ne'; field_simp
  obtain ⟨hneq, hz1, hd1, -, hdd_ne, -, -, hz2, hd2, hset⟩ := cuspFold_saddleNode_and_stable hΔ hrc
  rw [hssn_eq] at hneq hz1 hd1 hdd_ne hz2 hd2 hset
  refine ⟨hneq, (scaledDepressedCubic_eq_zero_iff_cuspNormalForm_eq_zero hc h r s_sn).mpr hz1,
    by rw [deriv_scaledDepressedCubic_eq_mul hc.ne', hd1, mul_zero],
    by rw [deriv_deriv_scaledDepressedCubic]; exact
      mul_ne_zero (mul_ne_zero (by norm_num) hc.ne') hneq,
    (scaledDepressedCubic_eq_zero_iff_cuspNormalForm_eq_zero hc h r (-2 * s_sn)).mpr hz2,
    by rw [deriv_scaledDepressedCubic_eq_mul hc.ne']; exact mul_neg_of_pos_of_neg hc hd2,
    by rwa [zeroSet_scaledDepressedCubic_eq hc],
    by rw [zeroSet_scaledDepressedCubic_eq hc,
      ncard_cuspNormalForm_eq_zero_of_eq_zero_of_pos hΔ hrc]⟩

/-- Cusp-origin classification for `scaledDepressedCubic c h r` (`0 < c`, `Δ_c = 0`, `r ≤ 0`). -/
theorem scaledDepressedCubic_origin_of_eq_zero_of_nonpos {c h r : ℝ} (hc : 0 < c)
    (hΔ : scaledCuspDiscriminant c h r = 0) (hr : r ≤ 0) :
    h = 0 ∧ r = 0 ∧ {s : ℝ | scaledDepressedCubic c h r s = 0} = {0} := by
  rw [scaledCuspDiscriminant_eq_cuspDiscriminant] at hΔ
  obtain ⟨hhc, hrc, hset⟩ :=
    cuspOrigin_of_eq_zero_of_nonpos hΔ (div_nonpos_of_nonpos_of_nonneg hr hc.le)
  exact ⟨(div_eq_zero_iff.mp hhc).resolve_right hc.ne',
    (div_eq_zero_iff.mp hrc).resolve_right hc.ne', by rwa [zeroSet_scaledDepressedCubic_eq hc]⟩

/-- Exact cardinality-`1` characterization for `scaledDepressedCubic c h r` (`0 < c`). -/
theorem ncard_scaledDepressedCubic_eq_zero_eq_one_iff {c : ℝ} (hc : 0 < c) (h r : ℝ) :
    {s : ℝ | scaledDepressedCubic c h r s = 0}.ncard = 1 ↔
      scaledCuspDiscriminant c h r < 0 ∨ (h = 0 ∧ r = 0) := by
  rw [zeroSet_scaledDepressedCubic_eq hc, ncard_cuspNormalForm_eq_zero_eq_one_iff,
    scaledCuspDiscriminant_eq_cuspDiscriminant, div_eq_zero_iff, div_eq_zero_iff]; simp [hc.ne']

/-- Exact cardinality-`2` characterization for `scaledDepressedCubic c h r` (`0 < c`). -/
theorem ncard_scaledDepressedCubic_eq_zero_eq_two_iff {c : ℝ} (hc : 0 < c) (h r : ℝ) :
    {s : ℝ | scaledDepressedCubic c h r s = 0}.ncard = 2 ↔
      scaledCuspDiscriminant c h r = 0 ∧ 0 < r := by
  rw [zeroSet_scaledDepressedCubic_eq hc, ncard_cuspNormalForm_eq_zero_eq_two_iff,
    scaledCuspDiscriminant_eq_cuspDiscriminant, div_pos_iff_of_pos_right hc]

/-- Exact cardinality-`3` characterization for `scaledDepressedCubic c h r` (`0 < c`). -/
theorem ncard_scaledDepressedCubic_eq_zero_eq_three_iff {c : ℝ} (hc : 0 < c) (h r : ℝ) :
    {s : ℝ | scaledDepressedCubic c h r s = 0}.ncard = 3 ↔ 0 < scaledCuspDiscriminant c h r := by
  rw [zeroSet_scaledDepressedCubic_eq hc, ncard_cuspNormalForm_eq_zero_eq_three_iff,
    scaledCuspDiscriminant_eq_cuspDiscriminant]
end Classification

section CuspSingularity
/-- **Codimension-two cusp singularity** of `F : (ℝ × ℝ) × ℝ → ℝ` at `(p₀, x₀)`:
degenerate cubic equilibrium (`F = 0`, `∂_x F = 0`, `∂_x^2 F = 0`, `∂_x^3 F ≠ 0`) together with
nonzero `2 × 2` parameter-unfolding Jacobian determinant. -/
def IsCuspSingularityAt (F : (ℝ × ℝ) × ℝ → ℝ) (p₀ : ℝ × ℝ) (x₀ : ℝ) : Prop :=
  F (p₀, x₀) = 0 ∧ deriv (fun x ↦ F (p₀, x)) x₀ = 0 ∧ deriv (deriv (fun x ↦ F (p₀, x))) x₀ = 0 ∧
    deriv (deriv (deriv (fun x ↦ F (p₀, x)))) x₀ ≠ 0 ∧
    deriv (fun μ₁ ↦ F ((μ₁, p₀.2), x₀)) p₀.1 *
        deriv (fun μ₂ ↦ deriv (fun x ↦ F ((p₀.1, μ₂), x)) x₀) p₀.2 -
      deriv (fun μ₂ ↦ F ((p₀.1, μ₂), x₀)) p₀.2 *
        deriv (fun μ₁ ↦ deriv (fun x ↦ F ((μ₁, p₀.2), x)) x₀) p₀.1 ≠ 0

/-- Definitional unfolding of `Bifurcation.IsCuspSingularityAt`. -/
theorem isCuspSingularityAt_def (F : (ℝ × ℝ) × ℝ → ℝ) (p₀ : ℝ × ℝ) (x₀ : ℝ) :
    IsCuspSingularityAt F p₀ x₀ = (F (p₀, x₀) = 0 ∧ deriv (fun x ↦ F (p₀, x)) x₀ = 0 ∧
      deriv (deriv (fun x ↦ F (p₀, x))) x₀ = 0 ∧ deriv (deriv (deriv (fun x ↦ F (p₀, x)))) x₀ ≠ 0 ∧
      deriv (fun μ₁ ↦ F ((μ₁, p₀.2), x₀)) p₀.1 *
          deriv (fun μ₂ ↦ deriv (fun x ↦ F ((p₀.1, μ₂), x)) x₀) p₀.2 -
        deriv (fun μ₂ ↦ F ((p₀.1, μ₂), x₀)) p₀.2 *
          deriv (fun μ₁ ↦ deriv (fun x ↦ F ((μ₁, p₀.2), x)) x₀) p₀.1 ≠ 0) := by rfl

@[simp, grind =] theorem isCuspSingularityAt_iff (F : (ℝ × ℝ) × ℝ → ℝ) (p₀ : ℝ × ℝ) (x₀ : ℝ) :
    IsCuspSingularityAt F p₀ x₀ ↔ F (p₀, x₀) = 0 ∧ deriv (fun x ↦ F (p₀, x)) x₀ = 0 ∧
      deriv (deriv (fun x ↦ F (p₀, x))) x₀ = 0 ∧ deriv (deriv (deriv (fun x ↦ F (p₀, x)))) x₀ ≠ 0 ∧
      deriv (fun μ₁ ↦ F ((μ₁, p₀.2), x₀)) p₀.1 *
          deriv (fun μ₂ ↦ deriv (fun x ↦ F ((p₀.1, μ₂), x)) x₀) p₀.2 -
        deriv (fun μ₂ ↦ F ((p₀.1, μ₂), x₀)) p₀.2 *
          deriv (fun μ₁ ↦ deriv (fun x ↦ F ((μ₁, p₀.2), x)) x₀) p₀.1 ≠ 0 := by rfl

/-- Equivalent formulation of `Bifurcation.IsCuspSingularityAt` via `iteratedDeriv`. -/
theorem isCuspSingularityAt_iff_iteratedDeriv (F : (ℝ × ℝ) × ℝ → ℝ) (p₀ : ℝ × ℝ) (x₀ : ℝ) :
    IsCuspSingularityAt F p₀ x₀ ↔ F (p₀, x₀) = 0 ∧ iteratedDeriv 1 (fun x ↦ F (p₀, x)) x₀ = 0 ∧
      iteratedDeriv 2 (fun x ↦ F (p₀, x)) x₀ = 0 ∧ iteratedDeriv 3 (fun x ↦ F (p₀, x)) x₀ ≠ 0 ∧
      deriv (fun μ₁ ↦ F ((μ₁, p₀.2), x₀)) p₀.1 *
          deriv (fun μ₂ ↦ deriv (fun x ↦ F ((p₀.1, μ₂), x)) x₀) p₀.2 -
        deriv (fun μ₂ ↦ F ((p₀.1, μ₂), x₀)) p₀.2 *
          deriv (fun μ₁ ↦ deriv (fun x ↦ F ((μ₁, p₀.2), x)) x₀) p₀.1 ≠ 0 := by
  simp only [isCuspSingularityAt_iff, iteratedDeriv_succ, iteratedDeriv_zero]

private lemma fderiv_planar_apply_eq {g : ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g p₀) (u : ℝ × ℝ) : fderiv ℝ g p₀ u =
      deriv (fun μ₁ ↦ g (μ₁, p₀.2)) p₀.1 * u.1 + deriv (fun μ₂ ↦ g (p₀.1, μ₂)) p₀.2 * u.2 := by
  have hg₁ : fderiv ℝ g p₀ (1, 0) = deriv (fun μ₁ ↦ g (μ₁, p₀.2)) p₀.1 :=
    (TauCeti.hasDerivAt_parameterCurve_uncurry (u := fun μ₁ μ₂ ↦ g (μ₁, μ₂)) hg).deriv.symm
  have hg₂ : fderiv ℝ g p₀ (0, 1) = deriv (fun μ₂ ↦ g (p₀.1, μ₂)) p₀.2 :=
    (TauCeti.hasDerivAt_timeSlice_uncurry (u := fun μ₁ μ₂ ↦ g (μ₁, μ₂)) hg).deriv.symm
  conv_lhs => rw [show u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
  rw [map_add, map_smul, map_smul, hg₁, hg₂]; simp [mul_comm]

private lemma isInvertible_planar_clm {L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ} {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hL : ∀ u : ℝ × ℝ, L u = (a₁₁ * u.1 + a₁₂ * u.2, a₂₁ * u.1 + a₂₂ * u.2))
    (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0) : L.IsInvertible := by
  set det := a₁₁ * a₂₂ - a₁₂ * a₂₁
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ; let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  let invL : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    ((a₂₂ / det) • fstL - (a₁₂ / det) • sndL).prod ((-(a₂₁ / det)) • fstL + (a₁₁ / det) • sndL)
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap L invL
    (ContinuousLinearMap.ext fun v ↦ ?_) (ContinuousLinearMap.ext fun u ↦ ?_), rfl⟩ <;>
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hL]
  · ext <;> simp only [invL, fstL, sndL, ContinuousLinearMap.prod_apply, sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] <;>
      (field_simp; dsimp only [det]; ring)
  · ext <;> simp only [invL, fstL, sndL, ContinuousLinearMap.prod_apply, sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] <;>
      (field_simp; dsimp only [det]; ring)

private lemma cusp_fold_curve_jets {Ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ} {pCurve : ℝ → ℝ × ℝ}
    {x₀ : ℝ} {p₀ : ℝ × ℝ} {d₃ : ℝ} (hΨAt : ContDiffAt ℝ 2 Ψ (x₀, p₀))
    (hpCAt : ContDiffAt ℝ 2 pCurve x₀) (hpC0 : pCurve x₀ = p₀)
    (hinv : (fderiv ℝ Ψ (x₀, p₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible)
    (hzero_curve : ∀ᶠ x in 𝓝 x₀, Ψ (x, pCurve x) = (0, 0))
    (hd_γ₀ : HasDerivAt (fun x ↦ Ψ (x, p₀)) (0, 0) x₀)
    (hd2_γ₀ : iteratedDeriv 2 (fun x ↦ Ψ (x, p₀)) x₀ = (0, d₃)) (hd₃ : d₃ ≠ 0) :
    deriv pCurve x₀ = (0, 0) ∧ deriv (deriv pCurve) x₀ ≠ (0, 0) := by
  set γ₀ : ℝ → ℝ × (ℝ × ℝ) := fun x ↦ (x, p₀); set γ : ℝ → ℝ × (ℝ × ℝ) := fun x ↦ (x, pCurve x)
  have hγ0 : γ x₀ = (x₀, p₀) := Prod.ext rfl hpC0
  have hfderiv_inl : fderiv ℝ Ψ (x₀, p₀) (1, (0, 0)) = (0, 0) :=
    ((hΨAt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x₀
      ((hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ p₀))).unique hd_γ₀
  have hd1_pC : deriv pCurve x₀ = (0, 0) := by
    have hΨ_γ : HasFDerivAt Ψ (fderiv ℝ Ψ (x₀, p₀)) (γ x₀) :=
      hγ0.symm ▸ (hΨAt.differentiableAt (by norm_num)).hasFDerivAt
    have hc := hΨ_γ.comp_hasDerivAt x₀
      ((hasDerivAt_id x₀).prodMk (hpCAt.differentiableAt (by norm_num)).hasDerivAt)
    have heq := hc.unique
      ((hasDerivAt_const x₀ ((0 : ℝ), (0 : ℝ))).congr_of_eventuallyEq hzero_curve)
    rw [show ((1 : ℝ), deriv pCurve x₀) = (1, (0, 0)) + (0, deriv pCurve x₀) by simp,
      map_add, hfderiv_inl, Prod.mk_zero_zero, zero_add] at heq
    obtain ⟨e, he⟩ := hinv
    have hLe : e (deriv pCurve x₀) = 0 := by
      have h_eq := DFunLike.congr_fun he (deriv pCurve x₀)
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using h_eq.trans heq
    exact e.injective (hLe.trans (map_zero e).symm)
  refine ⟨hd1_pC, ?_⟩
  have hcomp_γ := TauCeti.iteratedDeriv_two_comp (γ := γ) (hγ0 ▸ hΨAt) (contDiffAt_id.prodMk hpCAt)
  have hcomp_γ₀ := TauCeti.iteratedDeriv_two_comp (γ := γ₀) hΨAt
    (contDiffAt_id.prodMk contDiffAt_const)
  have hzero_eq : (Ψ ∘ γ) =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ × ℝ) := hzero_curve
  rw [iteratedDeriv_succ, iteratedDeriv_one, hzero_eq.deriv.deriv_eq, deriv_const', deriv_const,
    hγ0] at hcomp_γ
  have hd_γ_val : deriv γ x₀ = (1, (0, 0)) := by
    rw [← hd1_pC]
    exact ((hasDerivAt_id' x₀).prodMk (hpCAt.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hd_γ₀_val : deriv γ₀ x₀ = (1, (0, 0)) :=
    ((hasDerivAt_id' x₀).prodMk (hasDerivAt_const x₀ p₀)).deriv
  have hd2_γ_val : iteratedDeriv 2 γ x₀ = (0, deriv (deriv pCurve) x₀) := by
    have hev_dγ : deriv γ =ᶠ[𝓝 x₀] fun x ↦ ((1 : ℝ), deriv pCurve x) := by
      filter_upwards [(hpCAt.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)] with x hx
      exact ((hasDerivAt_id' x).prodMk (hx.differentiableAt one_ne_zero).hasDerivAt).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_dγ.deriv_eq]
    exact ((hasDerivAt_const x₀ (1 : ℝ)).prodMk
      (((hpCAt.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt)).deriv
  have hd2_γ₀_val : iteratedDeriv 2 γ₀ x₀ = 0 := by
    have hev_dγ₀ : deriv γ₀ = fun _ ↦ ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) := funext fun x ↦
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x p₀)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_dγ₀, deriv_const]
  rw [hd_γ_val, hd2_γ_val] at hcomp_γ
  rw [hd_γ₀_val, hd2_γ₀_val, map_zero, add_zero, show Ψ ∘ γ₀ = fun x ↦ Ψ (x, p₀) from rfl,
    hd2_γ₀] at hcomp_γ₀
  change (0, 0) = _ at hcomp_γ
  change (0, d₃) = (fderiv ℝ (fderiv ℝ Ψ) (x₀, p₀) (1, (0, 0))) (1, (0, 0)) at hcomp_γ₀
  rw [← hcomp_γ₀] at hcomp_γ
  intro hz_dd; rw [hz_dd, Prod.mk_zero_zero, Prod.mk_zero_zero, map_zero, add_zero] at hcomp_γ
  exact hd₃ (Prod.mk.inj hcomp_γ).2.symm

/-- **Local cuspidal fold-locus curve (`C^3` family):** if `F` is `C^3` on an open neighborhood `Ω`
of `(p₀, x₀)` and satisfies `IsCuspSingularityAt F p₀ x₀`, the local fold locus
`{F = 0 ∧ ∂_x F = 0}` is uniquely parametrized by a `C^2` curve `pCurve : (x₀ - ε, x₀ + ε) → ℝ × ℝ`
with `pCurve x₀ = p₀`, `deriv pCurve x₀ = (0, 0)`, and `deriv (deriv pCurve) x₀ ≠ (0, 0)`. -/
theorem exists_cusp_fold_curve {F : (ℝ × ℝ) × ℝ → ℝ} {Ω : Set ((ℝ × ℝ) × ℝ)}
    {p₀ : ℝ × ℝ} {x₀ : ℝ} (hΩ : IsOpen Ω) (hmem : (p₀, x₀) ∈ Ω)
    (hF : ContDiffOn ℝ 3 F Ω) (hcusp : IsCuspSingularityAt F p₀ x₀) :
    ∃ ε > (0 : ℝ), ∃ U_P : Set (ℝ × ℝ), IsOpen U_P ∧ p₀ ∈ U_P ∧ U_P ×ˢ Ioo (x₀ - ε) (x₀ + ε) ⊆ Ω ∧
      ∃ pCurve : ℝ → ℝ × ℝ, ContDiffOn ℝ 2 pCurve (Ioo (x₀ - ε) (x₀ + ε)) ∧
        pCurve x₀ = p₀ ∧ (∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), pCurve x ∈ U_P) ∧
        (∀ p ∈ U_P, ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε),
          (F (p, x) = 0 ∧ deriv (fun y ↦ F (p, y)) x = 0) ↔ p = pCurve x) ∧
        deriv pCurve x₀ = (0, 0) ∧ deriv (deriv pCurve) x₀ ≠ (0, 0) := by
  obtain ⟨hF0, hx1, hx2, hx3, hdet⟩ := (isCuspSingularityAt_iff F p₀ x₀).mp hcusp
  set Fx : (ℝ × ℝ) × ℝ → ℝ := fun z ↦ fderiv ℝ F z ((0, 0), 1)
  have hFx_c2 : ContDiffOn ℝ 2 Fx Ω :=
    (hF.fderiv_of_isOpen hΩ (by norm_num)).clm_apply contDiffOn_const
  have hFx_eq : ∀ z ∈ Ω, Fx z = deriv (fun y ↦ F (z.1, y)) z.2 := fun z hz ↦
    (TauCeti.hasDerivAt_timeSlice_uncurry (u := fun p y ↦ F (p, y))
      ((hF.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num))).deriv.symm
  set S : Set (ℝ × (ℝ × ℝ)) := Prod.swap ⁻¹' Ω; have hS : IsOpen S := hΩ.preimage continuous_swap
  have hmemS : (x₀, p₀) ∈ S := hmem
  set Ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ (F (q.2, q.1), Fx (q.2, q.1))
  have hswap_c2 : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ (q.2, q.1)) :=
    contDiff_snd.prodMk contDiff_fst
  have hΨ : ContDiffOn ℝ 2 Ψ S :=
    ((hF.of_le (by norm_num)).comp hswap_c2.contDiffOn fun _ hq ↦ hq).prodMk
      (hFx_c2.comp hswap_c2.contDiffOn fun _ hq ↦ hq)
  have hΨ0 : Ψ (x₀, p₀) = (0, 0) := Prod.ext hF0 ((hFx_eq (p₀, x₀) hmem).trans hx1)
  have hΨAt : ContDiffAt ℝ 2 Ψ (x₀, p₀) := hΨ.contDiffAt (hS.mem_nhds hmemS)
  set L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ := fderiv ℝ Ψ (x₀, p₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have hL_apply : ∀ u : ℝ × ℝ, L u =
      (deriv (fun μ₁ ↦ F ((μ₁, p₀.2), x₀)) p₀.1 * u.1 +
        deriv (fun μ₂ ↦ F ((p₀.1, μ₂), x₀)) p₀.2 * u.2,
      deriv (fun μ₁ ↦ deriv (fun x ↦ F ((μ₁, p₀.2), x)) x₀) p₀.1 * u.1 +
        deriv (fun μ₂ ↦ deriv (fun x ↦ F ((p₀.1, μ₂), x)) x₀) p₀.2 * u.2) := by
    have hinr := (hasFDerivAt_const (𝕜 := ℝ) x₀ p₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) p₀)
    have hcompL : fderiv ℝ (fun p ↦ Ψ (x₀, p)) p₀ = L :=
      ((hΨAt.differentiableAt (by norm_num)).hasFDerivAt.comp p₀ hinr).fderiv
    have hF_p : DifferentiableAt ℝ (fun p ↦ F (p, x₀)) p₀ := by
      simpa [Function.comp_def] using ((hF.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt
        (by norm_num)).comp p₀ (differentiableAt_id.prodMk (differentiableAt_const x₀))
    have hFx_p : DifferentiableAt ℝ (fun p ↦ Fx (p, x₀)) p₀ := by
      simpa [Function.comp_def] using ((hFx_c2.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt
        (by norm_num)).comp p₀ (differentiableAt_id.prodMk (differentiableAt_const x₀))
    have hev₁ : (fun μ₁ ↦ Fx ((μ₁, p₀.2), x₀)) =ᶠ[𝓝 p₀.1]
        fun μ₁ ↦ deriv (fun x ↦ F ((μ₁, p₀.2), x)) x₀ := by
      filter_upwards [((continuousAt_id.prodMk continuousAt_const).prodMk
        continuousAt_const).preimage_mem_nhds (hΩ.mem_nhds hmem)] with μ₁ hμ₁ using
        hFx_eq ((μ₁, p₀.2), x₀) hμ₁
    have hev₂ : (fun μ₂ ↦ Fx ((p₀.1, μ₂), x₀)) =ᶠ[𝓝 p₀.2]
        fun μ₂ ↦ deriv (fun x ↦ F ((p₀.1, μ₂), x)) x₀ := by
      filter_upwards [((continuousAt_const.prodMk continuousAt_id).prodMk
        continuousAt_const).preimage_mem_nhds (hΩ.mem_nhds hmem)] with μ₂ hμ₂ using
        hFx_eq ((p₀.1, μ₂), x₀) hμ₂
    intro u; rw [← hcompL]
    have hprod := (hF_p.hasFDerivAt.prodMk hFx_p.hasFDerivAt).fderiv
    change fderiv ℝ (fun p ↦ (F (p, x₀), Fx (p, x₀))) p₀ u = _
    rw [hprod, ContinuousLinearMap.prod_apply, fderiv_planar_apply_eq hF_p u,
      fderiv_planar_apply_eq hFx_p u, hev₁.deriv_eq, hev₂.deriv_eq]
  have hinv : L.IsInvertible := isInvertible_planar_clm hL_apply hdet
  have hn : ((2 : ℕ∞) : ℕ∞ω) ≠ 0 := by decide
  obtain ⟨U_x, hU_x, hxU_x, hpC⟩ := hΨ.exists_isOpen_contDiffOn_implicitFunction hS hmemS hn hinv
  set pCurve := hΨAt.implicitFunction hn hinv
  have hpC0 : pCurve x₀ = p₀ := hΨAt.implicitFunction_apply_self hn hinv
  have hev_iff : ∀ᶠ v : ℝ × (ℝ × ℝ) in 𝓝 (x₀, p₀), Ψ v = (0, 0) ↔ pCurve v.1 = v.2 := by
    simpa [hΨ0] using hΨAt.eventually_apply_eq_iff_implicitFunction hn hinv
  have hnhds : S ∩ {v : ℝ × (ℝ × ℝ) | Ψ v = (0, 0) ↔ pCurve v.1 = v.2} ∈ 𝓝 (x₀, p₀) :=
    Filter.inter_mem (hS.mem_nhds hmemS) hev_iff
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds; obtain ⟨A, hA, B, hB, hAB⟩ := hnhds
  obtain ⟨r_p, hr_p, hB_sub⟩ := Metric.mem_nhds_iff.mp hB
  set U_P : Set (ℝ × ℝ) := Metric.ball p₀ r_p
  have hpCAt : ContDiffAt ℝ 2 pCurve x₀ := hΨAt.contDiffAt_implicitFunction hn hinv
  have hpre : pCurve ⁻¹' U_P ∈ 𝓝 x₀ :=
    hpCAt.continuousAt.preimage_mem_nhds (by rw [hpC0]; exact Metric.ball_mem_nhds p₀ hr_p)
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem (hU_x.mem_nhds hxU_x) hA) hpre)
  have hIoo : Ioo (x₀ - ε) (x₀ + ε) = Metric.ball x₀ ε := (Real.ball_eq_Ioo x₀ ε).symm
  have hzero_curve : ∀ᶠ x in 𝓝 x₀, Ψ (x, pCurve x) = (0, 0) := by
    filter_upwards [Ioo_mem_nhds (sub_lt_self x₀ hε) (lt_add_of_pos_right x₀ hε)] with x hx
    rw [hIoo] at hx; exact (@hAB (x, pCurve x) ⟨(hε_sub hx).1.2, hB_sub (hε_sub hx).2⟩).2.mpr rfl
  have hγ₀_ev : (fun x ↦ Ψ (x, p₀)) =ᶠ[𝓝 x₀] fun x ↦ (F (p₀, x), deriv (fun y ↦ F (p₀, y)) x) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
      (hΩ.mem_nhds hmem)] with x hx using Prod.ext rfl (hFx_eq (p₀, x) hx)
  have hF_slice_c3 : ContDiffOn ℝ 3 (fun x ↦ F (p₀, x)) ((fun x ↦ (p₀, x)) ⁻¹' Ω) :=
    hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hx ↦ hx
  have hslice_open : IsOpen ((fun x : ℝ ↦ (p₀, x)) ⁻¹' Ω) :=
    hΩ.preimage (continuous_const.prodMk continuous_id)
  have hF_d1_c2 : ContDiffOn ℝ 2 (deriv fun x ↦ F (p₀, x)) ((fun x ↦ (p₀, x)) ⁻¹' Ω) :=
    hF_slice_c3.deriv_of_isOpen hslice_open (by norm_num)
  have hF_d2_c1 : ContDiffOn ℝ 1 (deriv (deriv fun x ↦ F (p₀, x))) ((fun x ↦ (p₀, x)) ⁻¹' Ω) :=
    hF_d1_c2.deriv_of_isOpen hslice_open (by norm_num)
  have hd1_slice := (hF_slice_c3.contDiffAt (hslice_open.mem_nhds hmem)).differentiableAt
    (by norm_num)
  have hd2_slice := (hF_d1_c2.contDiffAt (hslice_open.mem_nhds hmem)).differentiableAt (by norm_num)
  have hd3_slice := (hF_d2_c1.contDiffAt (hslice_open.mem_nhds hmem)).differentiableAt one_ne_zero
  have hd_γ₀ : HasDerivAt (fun x ↦ Ψ (x, p₀)) (0, 0) x₀ := by
    have hp := hd1_slice.hasDerivAt.prodMk hd2_slice.hasDerivAt
    rw [hx1, hx2] at hp; exact hp.congr_of_eventuallyEq hγ₀_ev
  have hd2_γ₀ : iteratedDeriv 2 (fun x ↦ Ψ (x, p₀)) x₀ =
      (0, deriv (deriv (deriv fun y ↦ F (p₀, y))) x₀) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hγ₀_ev.deriv.deriv_eq]
    have hev_d1 : deriv (fun x ↦ (F (p₀, x), deriv (fun y ↦ F (p₀, y)) x)) =ᶠ[𝓝 x₀]
        fun x ↦ (deriv (fun y ↦ F (p₀, y)) x, deriv (deriv fun y ↦ F (p₀, y)) x) := by
      filter_upwards [hslice_open.mem_nhds hmem] with x hx
      have h1x := ((hF_slice_c3.contDiffAt (hslice_open.mem_nhds hx)).differentiableAt
        (by norm_num)).hasDerivAt
      have h2x := ((hF_d1_c2.contDiffAt (hslice_open.mem_nhds hx)).differentiableAt
        (by norm_num)).hasDerivAt
      exact (h1x.prodMk h2x).deriv
    rw [hev_d1.deriv_eq]; have hp2 := (hd2_slice.hasDerivAt.prodMk hd3_slice.hasDerivAt).deriv
    rwa [hx2] at hp2
  obtain ⟨hd1_pC, hd2_pC_ne⟩ :=
    cusp_fold_curve_jets hΨAt hpCAt hpC0 hinv hzero_curve hd_γ₀ hd2_γ₀ hx3
  refine ⟨ε, hε, U_P, Metric.isOpen_ball, Metric.mem_ball_self hr_p, ?_,
    pCurve, hIoo ▸ hpC.mono fun x hx ↦ (hε_sub hx).1.1, hpC0,
    fun x hx ↦ by rw [hIoo] at hx; exact (hε_sub hx).2,
    fun p hp x hx ↦ ?_, hd1_pC, hd2_pC_ne⟩
  · rintro ⟨p, x⟩ ⟨hp, hx⟩; dsimp only at hp hx; rw [hIoo] at hx
    exact (@hAB (x, p) ⟨(hε_sub hx).1.2, hB_sub hp⟩).1
  · rw [hIoo] at hx; have hmem_pair := @hAB (x, p) ⟨(hε_sub hx).1.2, hB_sub hp⟩
    have hFx_px : Fx (p, x) = deriv (fun y ↦ F (p, y)) x := hFx_eq (p, x) hmem_pair.1
    simpa [Ψ, hFx_px, Prod.ext_iff, eq_comm] using hmem_pair.2

/-- For every `c ≠ 0`, `((h, r), s) ↦ scaledDepressedCubic c h r s` has a codimension-two cusp
singularity at `((0, 0), 0)`. -/
theorem isCuspSingularityAt_scaledDepressedCubic {c : ℝ} (hc : c ≠ 0) :
    IsCuspSingularityAt (fun p ↦ scaledDepressedCubic c p.1.1 p.1.2 p.2) (0, 0) 0 := by
  rw [isCuspSingularityAt_iff]; dsimp only
  have hd_h : deriv (fun μ₁ : ℝ ↦ scaledDepressedCubic c μ₁ 0 0) 0 = 1 := by
    rw [show (fun μ₁ : ℝ ↦ scaledDepressedCubic c μ₁ 0 0) = id by ext μ₁; simp]; exact deriv_id 0
  have hd_rx : deriv (fun μ₂ : ℝ ↦ deriv (scaledDepressedCubic c 0 μ₂) 0) 0 = 1 := by
    rw [show (fun μ₂ : ℝ ↦ deriv (scaledDepressedCubic c 0 μ₂) 0) = id by
      ext μ₂; rw [deriv_scaledDepressedCubic]; dsimp only [id]; ring]; exact deriv_id 0
  have hd_r : deriv (fun μ₂ : ℝ ↦ scaledDepressedCubic c 0 μ₂ 0) 0 = 0 := by
    rw [show (fun μ₂ : ℝ ↦ scaledDepressedCubic c 0 μ₂ 0) = fun _ ↦ (0 : ℝ) by ext μ₂; simp]
    exact deriv_const 0 0
  have hd_hx : deriv (fun μ₁ : ℝ ↦ deriv (scaledDepressedCubic c μ₁ 0) 0) 0 = 0 := by
    rw [show (fun μ₁ : ℝ ↦ deriv (scaledDepressedCubic c μ₁ 0) 0) = fun _ ↦ (0 : ℝ) by
      ext μ₁; rw [deriv_scaledDepressedCubic]; ring]; exact deriv_const 0 0
  change _ ∧ deriv (scaledDepressedCubic c 0 0) 0 = 0 ∧
    deriv (deriv (scaledDepressedCubic c 0 0)) 0 = 0 ∧
    deriv (deriv (deriv (scaledDepressedCubic c 0 0))) 0 ≠ 0 ∧
    _ * deriv (fun μ₂ ↦ deriv (scaledDepressedCubic c 0 μ₂) 0) 0 -
      _ * deriv (fun μ₁ ↦ deriv (scaledDepressedCubic c μ₁ 0) 0) 0 ≠ 0
  rw [hd_h, hd_rx, hd_r, hd_hx]; simp [hc]

/-- **Canonical cusp normal-form verification:** `((h, r), w) ↦ cuspNormalForm h r w` has a
codimension-two cusp singularity at `((0, 0), 0)`. -/
theorem isCuspSingularityAt_cuspNormalForm :
    IsCuspSingularityAt (fun p ↦ cuspNormalForm p.1.1 p.1.2 p.2) (0, 0) 0 := by
  have h1 := isCuspSingularityAt_scaledDepressedCubic one_ne_zero
  rwa [show (fun p : (ℝ × ℝ) × ℝ ↦ scaledDepressedCubic 1 p.1.1 p.1.2 p.2) =
    fun p ↦ cuspNormalForm p.1.1 p.1.2 p.2 by ext p; simp] at h1

/-- Jet calculation on the quartic unfolding `h + r * w - w ^ 4` at `((0, 0), 0)`. -/
theorem quartic_unfolding_jets_at_zero :
    let F : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ p.1.1 + p.1.2 * p.2 - p.2 ^ 4
    F ((0, 0), 0) = 0 ∧ deriv (fun w ↦ F ((0, 0), w)) 0 = 0 ∧
      deriv (deriv (fun w ↦ F ((0, 0), w))) 0 = 0 ∧
      deriv (deriv (deriv (fun w ↦ F ((0, 0), w)))) 0 = 0 ∧
      deriv (fun μ₁ ↦ F ((μ₁, 0), 0)) 0 *
          deriv (fun μ₂ ↦ deriv (fun w ↦ F ((0, μ₂), w)) 0) 0 -
        deriv (fun μ₂ ↦ F ((0, μ₂), 0)) 0 *
          deriv (fun μ₁ ↦ deriv (fun w ↦ F ((μ₁, 0), w)) 0) 0 = 1 := by
  intro F
  have hd1 (r : ℝ) : deriv (fun w ↦ F ((0, r), w)) = fun w ↦ r - 4 * w ^ 3 := funext fun w ↦
    ((((hasDerivAt_const w (0 : ℝ)).add ((hasDerivAt_id w).const_mul r)).sub
      (hasDerivAt_pow 4 w)).congr_deriv (by ring)).deriv
  have hd2 : deriv (deriv (fun w ↦ F ((0, 0), w))) = fun w ↦ -12 * w ^ 2 := by
    rw [hd1 0]; exact funext fun w ↦
      (((hasDerivAt_const w (0 : ℝ)).sub ((hasDerivAt_pow 3 w).const_mul 4)).congr_deriv
        (by ring)).deriv
  have hd3 : deriv (deriv (deriv (fun w ↦ F ((0, 0), w)))) = fun w ↦ -24 * w := by
    rw [hd2]; ext w; exact (((hasDerivAt_pow 2 w).const_mul (-12)).congr_deriv (by ring)).deriv
  have hd_h : deriv (fun μ₁ : ℝ ↦ F ((μ₁, 0), 0)) 0 = 1 := by
    rw [show (fun μ₁ : ℝ ↦ F ((μ₁, 0), 0)) = id by ext μ₁; simp [F]]; exact deriv_id 0
  have hd_rx : deriv (fun μ₂ : ℝ ↦ deriv (fun w ↦ F ((0, μ₂), w)) 0) 0 = 1 := by
    rw [show (fun μ₂ : ℝ ↦ deriv (fun w ↦ F ((0, μ₂), w)) 0) = id by
      ext μ₂; rw [hd1 μ₂]; dsimp only [id]; ring]; exact deriv_id 0
  have hd_r : deriv (fun μ₂ : ℝ ↦ F ((0, μ₂), 0)) 0 = 0 := by
    rw [show (fun μ₂ : ℝ ↦ F ((0, μ₂), 0)) = fun _ ↦ (0 : ℝ) by ext μ₂; simp [F]]
    exact deriv_const 0 0
  refine ⟨by simp [F], by rw [hd1 0]; ring, by rw [hd2]; ring, by rw [hd3]; ring, ?_⟩
  rw [hd_h, hd_rx, hd_r]; ring

/-- **Sharpness counterexample (cubic non-degeneracy):** `h + r * w - w ^ 4` at `((0, 0), 0)`. -/
theorem not_isCuspSingularityAt_quartic :
    ¬ IsCuspSingularityAt (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 + p.1.2 * p.2 - p.2 ^ 4) (0, 0) 0 := by
  rw [isCuspSingularityAt_iff]; obtain ⟨-, -, -, hd3, -⟩ := quartic_unfolding_jets_at_zero
  exact fun ⟨_, _, _, hne, _⟩ ↦ hne hd3

/-- Jet calculation and fold-locus obstruction on `h ^ 2 + r * w - w ^ 3` at `((0, 0), 0)`. -/
theorem degenerateParam_unfolding_jets_at_zero :
    let F : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ p.1.1 ^ 2 + p.1.2 * p.2 - p.2 ^ 3
    F ((0, 0), 0) = 0 ∧ deriv (fun w ↦ F ((0, 0), w)) 0 = 0 ∧
      deriv (deriv (fun w ↦ F ((0, 0), w))) 0 = 0 ∧
      deriv (deriv (deriv (fun w ↦ F ((0, 0), w)))) 0 = -6 ∧
      deriv (fun μ₁ ↦ F ((μ₁, 0), 0)) 0 *
          deriv (fun μ₂ ↦ deriv (fun w ↦ F ((0, μ₂), w)) 0) 0 -
        deriv (fun μ₂ ↦ F ((0, μ₂), 0)) 0 *
          deriv (fun μ₁ ↦ deriv (fun w ↦ F ((μ₁, 0), w)) 0) 0 = 0 ∧
      ∀ w > (0 : ℝ), ¬ ∃ p : ℝ × ℝ, F (p, w) = 0 ∧ deriv (fun y ↦ F (p, y)) w = 0 := by
  intro F
  have h_eq (p : ℝ × ℝ) : (fun w ↦ F (p, w)) = cuspNormalForm (p.1 ^ 2) p.2 := by ext w; simp [F]
  have hd_h : deriv (fun μ₁ : ℝ ↦ F ((μ₁, 0), 0)) 0 = 0 := by
    have hd : HasDerivAt (fun μ₁ : ℝ ↦ μ₁ ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
      hasDerivAt_pow 2 0
    rw [show (fun μ₁ : ℝ ↦ F ((μ₁, 0), 0)) = fun μ₁ ↦ μ₁ ^ 2 by ext μ₁; simp [F], hd.deriv]; simp
  have hd_r : deriv (fun μ₂ : ℝ ↦ F ((0, μ₂), 0)) 0 = 0 := by
    rw [show (fun μ₂ : ℝ ↦ F ((0, μ₂), 0)) = fun _ ↦ (0 : ℝ) by ext μ₂; simp [F]]
    exact deriv_const 0 0
  refine ⟨by simp [F], by simp [h_eq], by simp [h_eq], by simp [h_eq], ?_, ?_⟩
  · rw [hd_h, hd_r]; ring
  · rintro w hw ⟨⟨h, r⟩, hF0, hd0⟩
    rw [h_eq (h, r), deriv_cuspNormalForm] at hd0; simp only [F] at hF0
    nlinarith [pow_pos hw 3, sq_nonneg h]

/-- **Sharpness counterexample (parameter transversality):** `h ^ 2 + r * w - w ^ 3` at
`((0, 0), 0)`. -/
theorem not_isCuspSingularityAt_degenerateParam :
    ¬ IsCuspSingularityAt
      (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 ^ 2 + p.1.2 * p.2 - p.2 ^ 3) (0, 0) 0 := by
  rw [isCuspSingularityAt_iff]
  obtain ⟨-, -, -, -, hdet0, -⟩ := degenerateParam_unfolding_jets_at_zero
  exact fun ⟨_, _, _, _, hne⟩ ↦ hne hdet0
end CuspSingularity
end Bifurcation
end
