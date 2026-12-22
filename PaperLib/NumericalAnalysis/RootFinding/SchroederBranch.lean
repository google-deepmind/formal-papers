module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Analytic.ExtractZeros

/-!
# Schröder Root Branches and Multiple-Zero Cofactor Calculus

This module develops the local analytic theory of multiple roots and the canonical Schröder $m$-th
root branch underlying multipoint root-finding methods for roots of known multiplicity $m \ge 1$:

1. **Simple and multiple zero predicates and normalized Taylor ratios**: `IsSimpleZero`,
   `IsMultipleZero`, holomorphic neighborhood criteria over $\mathbb{C}$, and the normalized Taylor
   coefficient ratios `simpleTaylorRatio` ($d_r = f^{(r+1)}(\alpha) / ((r+1)!\,f'(\alpha))$) and
   `multipleTaylorRatio` ($c_r = (m! / (m+r)!) \, f^{(m+r)}(\alpha) / f^{(m)}(\alpha)$).
2. **Choice-free cofactor factorization via iterated `dslope`**: `multipleZeroCofactor` defined as
   the $m$-fold divided difference $(\mathrm{swap}\;\mathrm{dslope}\;\alpha)^{[m]} f$, yielding the
   global identity $f(x) = (x - \alpha)^m g(x)$ with $g(\alpha) = f^{(m)}(\alpha) / m! \neq 0$,
   normalized cofactor derivatives $g^{(r)}(\alpha) / (r!\,g(\alpha)) = c_r$, factored derivative
   representation, and punctured-neighborhood nonvanishing of $f$ and $f'$.
3. **Schröder algebraic bridge, exact Taylor ratios $(d_1, d_2, d_3)$, and the canonical complex
   branch `schroederRoot`**: field-level algebraic bridge identities relating Newton steps and
   two- and three-point function ratios of an $m$-th root branch $F$ ($F^m = f$) to those of $f$,
   closed-form expressions for $(d_1, d_2, d_3)$ of $F$ in terms of $(c_1, c_2, c_3)$ of $f$, and
   the slit-plane normalized branch `schroederRoot` on $\mathbb{C}$ with root-of-unity uniqueness
   and branch-independent function ratios $F(y) / F(x)$.
4. **Principal complex $m$-th root and real odd $m$-th root**: `principalRoot` on $\mathbb{C}$
   with polar representation and principal-sector inversion on $(-\pi/m, \pi/m]$, together with
   `oddRealRoot` on $\mathbb{R}$ and its order isomorphism for odd $m$.

## Main declarations

- **Zero predicates and Taylor ratios**: `IsSimpleZero`, `isSimpleZero_iff`, `IsMultipleZero`,
  `isMultipleZero_iff`, `isMultipleZero_one_iff_isSimpleZero`,
  `IsMultipleZero.of_eventually_differentiableAt`, `simpleTaylorRatio`, `simpleTaylorRatio_def`,
  `simpleTaylorRatio_zero`, `multipleTaylorRatio`, `multipleTaylorRatio_def`,
  `multipleTaylorRatio_zero`, `multipleTaylorRatio_one_eq_simpleTaylorRatio`.
- **Iterated `dslope` cofactor**: `multipleZeroCofactor`, `multipleZeroCofactor_def`,
  `IsMultipleZero.analyticAt_cofactor`, `IsMultipleZero.eq_pow_mul_cofactor`,
  `IsMultipleZero.cofactor_apply_self`, `IsMultipleZero.cofactor_ne_zero`,
  `IsMultipleZero.analyticOrderAt_eq`, `IsMultipleZero.iteratedDeriv_cofactor_div`,
  `IsMultipleZero.deriv_eq_pow_mul_of_differentiableAt`, `IsMultipleZero.deriv_eq_pow_mul`,
  `IsMultipleZero.eventually_ne_zero_nhdsNE`, `IsMultipleZero.eventually_deriv_ne_zero_nhdsNE`.
- **Schröder branch, algebraic bridge, and Taylor ratios**: `deriv_eq_of_eventually_pow_eq`,
  `deriv_ne_zero_of_eventually_pow_eq`, `schroeder_div_deriv_eq`,
  `schroeder_two_point_div_deriv_eq`, `schroeder_three_point_div_deriv_eq`, `schroeder_div_pow_eq`,
  `schroeder_three_point_div_eq`, `IsMultipleZero.isSimpleZero_of_pow_eq`,
  `IsMultipleZero.simpleTaylorRatio_one_of_pow_eq`,
  `IsMultipleZero.simpleTaylorRatio_two_of_pow_eq`,
  `IsMultipleZero.simpleTaylorRatio_three_of_pow_eq`, `schroederRoot`, `schroederRoot_def`,
  `schroederRoot_self`, `IsMultipleZero.isSimpleZero_schroederRoot`,
  `IsMultipleZero.deriv_schroederRoot`, `IsMultipleZero.schroederRoot_pow_eq_apply`,
  `IsMultipleZero.schroederRoot_pow_eq`, `IsMultipleZero.exists_root_of_unity_eq_mul_schroederRoot`,
  `IsMultipleZero.exists_nhds_div_eq_div_schroederRoot`,
  `IsMultipleZero.eventually_div_eq_div_schroederRoot`.
- **Principal complex root and real odd root**: `principalRoot`, `principalRoot_def`,
  `principalRoot_eq_polar`, `norm_principalRoot`, `arg_principalRoot`, `pow_principalRoot`,
  `principalRoot_pow_of_mem_sector`, `principalRoot_pow_of_abs_arg_lt`, `oddRealRoot`,
  `oddRealRoot_def`, `pow_oddRealRoot`, `oddRealRoot_pow`, `oddRealRootOrderIso`,
  `continuous_oddRealRoot`, `oddRealRoot_mul`, `isMultipleZero_cube_mul_exp`,
  `principalRoot_sq_neg_one_ne`, `oddRealRoot_sq_neg_one_ne`.

## References

* Miodrag S. Petkovic, Ljiljana D. Petkovic, *On root-ratio multipoint methods for finding
  multiple zeros of univariate functions*, arXiv:1809.09518 (2018) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.NumericalAnalysis

open Filter Function Set Topology

/-! ### 1. Simple and Multiple Zero Predicates and Normalized Taylor Ratios -/

section ZeroPredicates

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Predicate asserting that `α` is a simple analytic zero of `f : 𝕜 → 𝕜`, meaning that `f` is
analytic at `α` with `f α = 0` and `deriv f α ≠ 0`. -/
structure IsSimpleZero (f : 𝕜 → 𝕜) (α : 𝕜) : Prop where
  /-- Analyticity of `f` at the root `α`. -/
  analyticAt : AnalyticAt 𝕜 f α
  /-- Vanishing `f α = 0` at the root. -/
  map_eq_zero : f α = 0
  /-- Nonvanishing first derivative `deriv f α ≠ 0`. -/
  deriv_ne_zero : deriv f α ≠ 0

@[grind =]
theorem isSimpleZero_iff {f : 𝕜 → 𝕜} {α : 𝕜} :
    IsSimpleZero f α ↔ AnalyticAt 𝕜 f α ∧ f α = 0 ∧ deriv f α ≠ 0 :=
  ⟨fun h ↦ ⟨h.analyticAt, h.map_eq_zero, h.deriv_ne_zero⟩, fun ⟨ha, h0, hd⟩ ↦ ⟨ha, h0, hd⟩⟩

/-- A function at a simple analytic zero is differentiable there. -/
theorem IsSimpleZero.differentiableAt {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α) :
    DifferentiableAt 𝕜 f α := h.analyticAt.differentiableAt

/-- Near a simple analytic zero `α`, `f` is nonzero on a punctured neighborhood of `α`. -/
theorem IsSimpleZero.eventually_ne_zero_nhdsNE {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α) :
    ∀ᶠ x in 𝓝[≠] α, f x ≠ 0 := by
  refine h.analyticAt.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hzero ↦ ?_
  have hd : deriv f α = 0 := by rw [EventuallyEq.deriv_eq hzero, deriv_const]
  exact h.deriv_ne_zero hd

/-- Predicate asserting that `α` is an analytic zero of `f : 𝕜 → 𝕜` of exact multiplicity
`m ≥ 1`, meaning that `f` is analytic at `α`, all iterated derivatives of order `< m` vanish at
`α`, and `iteratedDeriv m f α ≠ 0`. -/
structure IsMultipleZero (f : 𝕜 → 𝕜) (α : 𝕜) (m : ℕ) : Prop where
  /-- Positivity `1 ≤ m` of the root multiplicity. -/
  one_le : 1 ≤ m
  /-- Analyticity of `f` at the root `α`. -/
  analyticAt : AnalyticAt 𝕜 f α
  /-- Vanishing of `iteratedDeriv j f α` for every order `j < m`. -/
  iteratedDeriv_eq_zero : ∀ j < m, iteratedDeriv j f α = 0
  /-- Nonvanishing of the `m`-th derivative `iteratedDeriv m f α ≠ 0`. -/
  iteratedDeriv_ne_zero : iteratedDeriv m f α ≠ 0

@[grind =]
theorem isMultipleZero_iff {f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ} :
    IsMultipleZero f α m ↔
      1 ≤ m ∧ AnalyticAt 𝕜 f α ∧ (∀ j < m, iteratedDeriv j f α = 0) ∧ iteratedDeriv m f α ≠ 0 :=
  ⟨fun h ↦ ⟨h.one_le, h.analyticAt, h.iteratedDeriv_eq_zero, h.iteratedDeriv_ne_zero⟩,
    fun ⟨hm, ha, hz, hne⟩ ↦ ⟨hm, ha, hz, hne⟩⟩

/-- The multiplicity `m` of an `IsMultipleZero` witness is nonzero. -/
theorem IsMultipleZero.ne_zero {f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ} (h : IsMultipleZero f α m) : m ≠ 0 :=
  Nat.ne_of_gt h.one_le

/-- Evaluation at a multiple zero vanishes: `f α = 0`. -/
theorem IsMultipleZero.map_eq_zero {f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ} (h : IsMultipleZero f α m) :
    f α = 0 := by simpa using h.iteratedDeriv_eq_zero 0 h.one_le

/-- Multiplicity `m = 1` in `IsMultipleZero` coincides with `IsSimpleZero`. -/
@[grind =]
theorem isMultipleZero_one_iff_isSimpleZero {f : 𝕜 → 𝕜} {α : 𝕜} :
    IsMultipleZero f α 1 ↔ IsSimpleZero f α := by
  refine ⟨fun h ↦ ⟨h.analyticAt, h.map_eq_zero, by simpa using h.iteratedDeriv_ne_zero⟩, fun h ↦ ?_⟩
  refine ⟨le_rfl, h.analyticAt, fun j hj ↦ ?_, by simpa using h.deriv_ne_zero⟩
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  simpa using h.map_eq_zero

/-- A simple zero is a multiple zero of multiplicity `1`. -/
theorem IsSimpleZero.isMultipleZero_one {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α) :
    IsMultipleZero f α 1 := isMultipleZero_one_iff_isSimpleZero.mpr h

/-- Normalized Taylor ratio $d_r = f^{(r+1)}(\alpha) / ((r + 1)!\,f'(\alpha))$ at a simple root. -/
noncomputable def simpleTaylorRatio (f : 𝕜 → 𝕜) (α : 𝕜) (r : ℕ) : 𝕜 :=
  iteratedDeriv (r + 1) f α / (((r + 1).factorial : 𝕜) * deriv f α)

/-- Unfolding equation for `simpleTaylorRatio`. -/
theorem simpleTaylorRatio_def (f : 𝕜 → 𝕜) (α : 𝕜) (r : ℕ) :
    simpleTaylorRatio f α r = iteratedDeriv (r + 1) f α / (((r + 1).factorial : 𝕜) * deriv f α) :=
  by rfl

@[simp, grind =]
theorem simpleTaylorRatio_zero {f : 𝕜 → 𝕜} {α : 𝕜} (hdf : deriv f α ≠ 0) :
    simpleTaylorRatio f α 0 = 1 := by simp [simpleTaylorRatio, hdf]

/-- Normalized Taylor ratio $c_r = \frac{m!}{(m + r)!} \frac{f^{(m+r)}(\alpha)}{f^{(m)}(\alpha)}$
at a multiple root. -/
noncomputable def multipleTaylorRatio (f : 𝕜 → 𝕜) (α : 𝕜) (m r : ℕ) : 𝕜 :=
  ((m.factorial : 𝕜) / ((m + r).factorial : 𝕜)) * (iteratedDeriv (m + r) f α / iteratedDeriv m f α)

/-- Unfolding equation for `multipleTaylorRatio`. -/
theorem multipleTaylorRatio_def (f : 𝕜 → 𝕜) (α : 𝕜) (m r : ℕ) :
    multipleTaylorRatio f α m r = ((m.factorial : 𝕜) / ((m + r).factorial : 𝕜)) *
      (iteratedDeriv (m + r) f α / iteratedDeriv m f α) := by rfl

@[simp, grind =]
theorem multipleTaylorRatio_zero [CharZero 𝕜] {f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (hf : iteratedDeriv m f α ≠ 0) : multipleTaylorRatio f α m 0 = 1 := by
  have hm_fact : (m.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  simp [multipleTaylorRatio, hf, hm_fact]

/-- At multiplicity $m = 1$, `multipleTaylorRatio` reduces identically to `simpleTaylorRatio`. -/
@[simp, grind =]
theorem multipleTaylorRatio_one_eq_simpleTaylorRatio (f : 𝕜 → 𝕜) (α : 𝕜) (r : ℕ) :
    multipleTaylorRatio f α 1 r = simpleTaylorRatio f α r := by
  rw [multipleTaylorRatio, simpleTaylorRatio, Nat.add_comm 1 r, Nat.factorial_one, Nat.cast_one,
    iteratedDeriv_one, div_mul_div_comm, one_mul]

end ZeroPredicates

section ComplexHolomorphicCriterion

/-- Over $\mathbb{C}$, any function complex-differentiable on a neighborhood of $\alpha$ with
vanishing derivatives below order $m \ge 1$ and $f^{(m)}(\alpha) \neq 0$ satisfies
`IsMultipleZero f α m`. -/
theorem IsMultipleZero.of_eventually_differentiableAt {f : ℂ → ℂ} {α : ℂ} {m : ℕ}
    (hm : 1 ≤ m) (hd : ∀ᶠ z in 𝓝 α, DifferentiableAt ℂ f z)
    (hzero : ∀ j < m, iteratedDeriv j f α = 0) (hne : iteratedDeriv m f α ≠ 0) :
    IsMultipleZero f α m :=
  ⟨hm, Complex.analyticAt_iff_eventually_differentiableAt.mpr hd, hzero, hne⟩

/-- Over $\mathbb{C}$, any function complex-differentiable on a neighborhood of $\alpha$ with
$f(\alpha) = 0$ and $f'(\alpha) \neq 0$ satisfies `IsSimpleZero f α`. -/
theorem IsSimpleZero.of_eventually_differentiableAt {f : ℂ → ℂ} {α : ℂ}
    (hd : ∀ᶠ z in 𝓝 α, DifferentiableAt ℂ f z) (hzero : f α = 0) (hne : deriv f α ≠ 0) :
    IsSimpleZero f α :=
  ⟨Complex.analyticAt_iff_eventually_differentiableAt.mpr hd, hzero, hne⟩

end ComplexHolomorphicCriterion

/-! ### 2. Choice-Free Cofactor Factorization via `dslope` -/

section CofactorBasic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Choice-free cofactor $g = (\mathrm{swap}\;\mathrm{dslope}\;\alpha)^{[m]} f$ obtained by
dividing out $(x - \alpha)^m$ via $m$-fold iterated divided differences at $\alpha$. -/
noncomputable def multipleZeroCofactor (f : 𝕜 → 𝕜) (α : 𝕜) (m : ℕ) : 𝕜 → 𝕜 :=
  (swap dslope α)^[m] f

/-- Unfolding equation for `multipleZeroCofactor`. -/
theorem multipleZeroCofactor_def (f : 𝕜 → 𝕜) (α : 𝕜) (m : ℕ) :
    multipleZeroCofactor f α m = (swap dslope α)^[m] f := by rfl

@[simp, grind =]
theorem multipleZeroCofactor_zero (f : 𝕜 → 𝕜) (α : 𝕜) : multipleZeroCofactor f α 0 = f := by rfl

/-- Step recurrence `multipleZeroCofactor f α (m + 1) = dslope (multipleZeroCofactor f α m) α`. -/
theorem multipleZeroCofactor_succ (f : 𝕜 → 𝕜) (α : 𝕜) (m : ℕ) :
    multipleZeroCofactor f α (m + 1) = dslope (multipleZeroCofactor f α m) α :=
  iterate_succ_apply' (swap dslope α) m f

/-- Iterating `multipleZeroCofactor` composes multiplicities additively. -/
theorem multipleZeroCofactor_add (f : 𝕜 → 𝕜) (α : 𝕜) (r m : ℕ) :
    multipleZeroCofactor (multipleZeroCofactor f α m) α r = multipleZeroCofactor f α (m + r) := by
  rw [multipleZeroCofactor, multipleZeroCofactor, multipleZeroCofactor, Nat.add_comm m r,
    iterate_add_apply]

/-- Iterated divided differences preserve analyticity at every point where `f` is analytic. -/
theorem analyticAt_multipleZeroCofactor {f : 𝕜 → 𝕜} {z : 𝕜} (hf : AnalyticAt 𝕜 f z)
    (α : 𝕜) (m : ℕ) : AnalyticAt 𝕜 (multipleZeroCofactor f α m) z := hf.iterate_dslope α m

/-- The cofactor `multipleZeroCofactor f α m` of a multiple analytic zero is analytic at `α`. -/
theorem IsMultipleZero.analyticAt_cofactor {f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (h : IsMultipleZero f α m) : AnalyticAt 𝕜 (multipleZeroCofactor f α m) α :=
  h.analyticAt.iterate_dslope α m

private lemma differentiableAt_multipleZeroCofactor_of_ne {f : 𝕜 → 𝕜} {α x : 𝕜}
    (hx : x ≠ α) (hfx : DifferentiableAt 𝕜 f x) (m : ℕ) :
    DifferentiableAt 𝕜 (multipleZeroCofactor f α m) x := by
  induction m with
  | zero => exact hfx
  | succ m ih => rw [multipleZeroCofactor_succ]; exact (differentiableAt_dslope_of_ne hx).mpr ih

end CofactorBasic

section CofactorCharZero

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

/-- At a point `α` where `f` is analytic, the `k`-th iterated divided difference evaluates to the
Taylor coefficient `iteratedDeriv k f α / k!`. -/
theorem multipleZeroCofactor_apply_self_of_analyticAt {f : 𝕜 → 𝕜} {α : 𝕜}
    (hf : AnalyticAt 𝕜 f α) (k : ℕ) :
    multipleZeroCofactor f α k α = iteratedDeriv k f α / (k.factorial : 𝕜) := by
  have hp := hf.hasFPowerSeriesAt.iterate_dslope_apply_eq_coeff k
  rwa [FormalMultilinearSeries.coeff_ofScalars] at hp

/-- Global choice-free cofactor factorization $f(x) = (x - \alpha)^m \, g(x)$ for a root $\alpha$
of multiplicity $m$. -/
theorem IsMultipleZero.eq_pow_mul_cofactor {f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (h : IsMultipleZero f α m) (x : 𝕜) :
    f x = (x - α) ^ m * multipleZeroCofactor f α m x := by
  have hvanish : ∀ k < m, (swap dslope α)^[k] f α = 0 := fun k hk ↦ by
    change multipleZeroCofactor f α k α = 0
    rw [multipleZeroCofactor_apply_self_of_analyticAt h.analyticAt k,
      h.iteratedDeriv_eq_zero k hk, zero_div]
  simpa [multipleZeroCofactor, smul_eq_mul] using
    (pow_sub_smul_iterate_dslope_of_zero m hvanish x).symm

/-- Value of the multiple-zero cofactor at the root: $g(\alpha) = f^{(m)}(\alpha) / m!$. -/
theorem IsMultipleZero.cofactor_apply_self {f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (h : IsMultipleZero f α m) :
    multipleZeroCofactor f α m α = iteratedDeriv m f α / (m.factorial : 𝕜) :=
  multipleZeroCofactor_apply_self_of_analyticAt h.analyticAt m

/-- The multiple-zero cofactor is nonzero at the root $\alpha$. -/
theorem IsMultipleZero.cofactor_ne_zero {f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (h : IsMultipleZero f α m) : multipleZeroCofactor f α m α ≠ 0 := by
  rw [h.cofactor_apply_self]
  exact div_ne_zero h.iteratedDeriv_ne_zero (Nat.cast_ne_zero.mpr m.factorial_ne_zero)

/-- Exact analytic order `analyticOrderAt f α = m` at an `IsMultipleZero` witness. -/
theorem IsMultipleZero.analyticOrderAt_eq {f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (h : IsMultipleZero f α m) : analyticOrderAt f α = m := by
  rw [h.analyticAt.analyticOrderAt_eq_natCast]
  exact ⟨multipleZeroCofactor f α m, h.analyticAt_cofactor, h.cofactor_ne_zero,
    .of_forall fun z ↦ by simpa [smul_eq_mul] using h.eq_pow_mul_cofactor z⟩

/-- Exact $r$-th iterated derivative of `multipleZeroCofactor f α m` at $\alpha$. -/
theorem IsMultipleZero.iteratedDeriv_cofactor_eq {f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (h : IsMultipleZero f α m) (r : ℕ) :
    iteratedDeriv r (multipleZeroCofactor f α m) α =
      ((r.factorial : 𝕜) / ((m + r).factorial : 𝕜)) * iteratedDeriv (m + r) f α := by
  have h1 := multipleZeroCofactor_apply_self_of_analyticAt h.analyticAt_cofactor r
  have h2 := multipleZeroCofactor_apply_self_of_analyticAt h.analyticAt (m + r)
  rw [multipleZeroCofactor_add, h2] at h1
  have hr_ne : (r.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  rw [eq_comm, div_eq_iff hr_ne] at h1; rw [h1]; ring

/-- Normalized cofactor derivatives equal the multiple-root Taylor ratios:
$g^{(r)}(\alpha) / (r!\,g(\alpha)) = c_r$. -/
theorem IsMultipleZero.iteratedDeriv_cofactor_div {f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (h : IsMultipleZero f α m) (r : ℕ) :
    iteratedDeriv r (multipleZeroCofactor f α m) α /
        ((r.factorial : 𝕜) * multipleZeroCofactor f α m α) = multipleTaylorRatio f α m r := by
  have hr_ne : (r.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  rw [h.iteratedDeriv_cofactor_eq r, h.cofactor_apply_self, multipleTaylorRatio]
  field_simp [hr_ne]

/-- Pointwise factored derivative identity
$f'(x) = (x - \alpha)^{m-1}(m\,g(x) + (x - \alpha)\,g'(x))$ at every point where $f$ is
differentiable. -/
theorem IsMultipleZero.deriv_eq_pow_mul_of_differentiableAt {f : 𝕜 → 𝕜} {α x : 𝕜} {m : ℕ}
    (h : IsMultipleZero f α m) (hfx : DifferentiableAt 𝕜 f x) :
    deriv f x = (x - α) ^ (m - 1) * ((m : 𝕜) * multipleZeroCofactor f α m x +
      (x - α) * deriv (multipleZeroCofactor f α m) x) := by
  have hg : DifferentiableAt 𝕜 (multipleZeroCofactor f α m) x := by
    rcases eq_or_ne x α with rfl | hx
    · exact h.analyticAt_cofactor.differentiableAt
    · exact differentiableAt_multipleZeroCofactor_of_ne hx hfx m
  have hd := (((hasDerivAt_id' x).sub_const α).fun_pow m).fun_mul hg.hasDerivAt
    |>.congr_of_eventuallyEq (.of_forall h.eq_pow_mul_cofactor)
  have hxm : (x - α) ^ m = (x - α) ^ (m - 1) * (x - α) := by
    rw [← pow_succ, Nat.sub_add_cancel h.one_le]
  rw [hd.deriv, hxm]; ring

/-- Neighborhood factored derivative identity
$f'(x) = (x - \alpha)^{m-1}(m\,g(x) + (x - \alpha)\,g'(x))$ near $\alpha$. -/
theorem IsMultipleZero.deriv_eq_pow_mul {f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (h : IsMultipleZero f α m) :
    ∀ᶠ x in 𝓝 α, deriv f x = (x - α) ^ (m - 1) *
      ((m : 𝕜) * multipleZeroCofactor f α m x +
        (x - α) * deriv (multipleZeroCofactor f α m) x) := by
  filter_upwards [h.analyticAt.eventually_analyticAt] with x hx
  exact h.deriv_eq_pow_mul_of_differentiableAt hx.differentiableAt

/-- Near a multiple zero $\alpha$, $f$ is nonzero on a punctured neighborhood of $\alpha$. -/
theorem IsMultipleZero.eventually_ne_zero_nhdsNE {f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (h : IsMultipleZero f α m) : ∀ᶠ x in 𝓝[≠] α, f x ≠ 0 := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h.analyticAt_cofactor.continuousAt.eventually_ne h.cofactor_ne_zero] with x hgx hx
  rw [h.eq_pow_mul_cofactor x]
  exact mul_ne_zero (pow_ne_zero m (sub_ne_zero.mpr hx)) hgx

/-- Near a multiple zero $\alpha$, $f'$ is nonzero on a punctured neighborhood of $\alpha$. -/
theorem IsMultipleZero.eventually_deriv_ne_zero_nhdsNE {f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (h : IsMultipleZero f α m) : ∀ᶠ x in 𝓝[≠] α, deriv f x ≠ 0 := by
  set g := multipleZeroCofactor f α m
  set k : 𝕜 → 𝕜 := fun x ↦ (m : 𝕜) * g x + (x - α) * deriv g x
  have hk_cont : ContinuousAt k α :=
    (continuousAt_const.mul h.analyticAt_cofactor.continuousAt).add
      ((continuousAt_id.sub continuousAt_const).mul h.analyticAt_cofactor.deriv.continuousAt)
  have hk_ne : k α ≠ 0 := by
    simpa [k, g] using mul_ne_zero (Nat.cast_ne_zero.mpr h.ne_zero) h.cofactor_ne_zero
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h.deriv_eq_pow_mul, hk_cont.eventually_ne hk_ne] with x hdx hkx hx
  rw [hdx]; exact mul_ne_zero (pow_ne_zero (m - 1) (sub_ne_zero.mpr hx)) hkx

end CofactorCharZero

/-! ### 3. Schröder Algebraic Bridge, Exact Taylor Ratios, and Complex Schröder Root -/

section SchroederBridge

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- If $F$ is differentiable at $x$ and $F^m = f$ near $x$, then
$f'(x) = m \, F(x)^{m-1} \, F'(x)$. -/
theorem deriv_eq_of_eventually_pow_eq {F f : 𝕜 → 𝕜} {x : 𝕜} {m : ℕ}
    (hFd : DifferentiableAt 𝕜 F x) (hpow : ∀ᶠ w in 𝓝 x, F w ^ m = f w) :
    deriv f x = (m : 𝕜) * F x ^ (m - 1) * deriv F x :=
  ((hFd.hasDerivAt.fun_pow m).congr_of_eventuallyEq (EventuallyEq.symm hpow)).deriv

/-- Three-point quotient telescoping identity $F(z) / F(x) = (F(y) / F(x)) (F(z) / F(y))$ when
$F(y) \neq 0$. -/
theorem schroeder_three_point_div_eq {α : Type*} (F : α → 𝕜) (x z : α) {y : α} (hFy : F y ≠ 0) :
    F z / F x = (F y / F x) * (F z / F y) := by rw [mul_comm, div_mul_div_cancel₀ hFy]

/-- Two-point $m$-th power ratio identity $(F(y) / F(x))^m = f(y) / f(x)$ whenever $F(y)^m = f(y)$
and $F(x)^m = f(x)$. -/
theorem schroeder_div_pow_eq {α : Type*} {F f : α → 𝕜} {x y : α} {m : ℕ}
    (hFy : F y ^ m = f y) (hFx : F x ^ m = f x) :
    (F y / F x) ^ m = f y / f x := by rw [div_pow, hFy, hFx]

section CharZero

variable [CharZero 𝕜]

/-- If $1 \le m$, $F$ is differentiable at $x$ with $F^m = f$ near $x$, and $F(x) \neq 0$,
$F'(x) \neq 0$, then $f'(x) \neq 0$. -/
theorem deriv_ne_zero_of_eventually_pow_eq {F f : 𝕜 → 𝕜} {x : 𝕜} {m : ℕ}
    (hm : 1 ≤ m) (hFd : DifferentiableAt 𝕜 F x) (hpow : ∀ᶠ w in 𝓝 x, F w ^ m = f w)
    (hFx : F x ≠ 0) (hdFx : deriv F x ≠ 0) : deriv f x ≠ 0 := by
  rw [deriv_eq_of_eventually_pow_eq hFd hpow]
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))
    (pow_ne_zero (m - 1) hFx)) hdFx

/-- Schröder single-point Newton-step identity $F(x) / F'(x) = m \, f(x) / f'(x)$ on the regular
locus $\{x \mid F(x) \neq 0 \land F'(x) \neq 0\}$. -/
theorem schroeder_div_deriv_eq {F f : 𝕜 → 𝕜} {x : 𝕜} {m : ℕ}
    (hm : 1 ≤ m) (hFd : DifferentiableAt 𝕜 F x) (hpow : ∀ᶠ w in 𝓝 x, F w ^ m = f w)
    (hFx : F x ≠ 0) (hdFx : deriv F x ≠ 0) :
    F x / deriv F x = (m : 𝕜) * f x / deriv f x := by
  have hdfx_ne := deriv_ne_zero_of_eventually_pow_eq hm hFd hpow hFx hdFx
  have hpow_succ : F x ^ m = F x ^ (m - 1) * F x := by rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [div_eq_div_iff hdFx hdfx_ne, ← hpow.self_of_nhds,
    deriv_eq_of_eventually_pow_eq hFd hpow, hpow_succ]; ring

/-- Schröder two-point mixed-quotient identity
$F(y) / F'(x) = m \, (F(y) / F(x)) \, (f(x) / f'(x))$. -/
theorem schroeder_two_point_div_deriv_eq {F f : 𝕜 → 𝕜} {x : 𝕜} (y : 𝕜) {m : ℕ}
    (hm : 1 ≤ m) (hFd : DifferentiableAt 𝕜 F x) (hpow : ∀ᶠ w in 𝓝 x, F w ^ m = f w)
    (hFx : F x ≠ 0) (hdFx : deriv F x ≠ 0) :
    F y / deriv F x = (m : 𝕜) * (F y / F x) * (f x / deriv f x) := by
  have hsplit : F y / deriv F x = (F y / F x) * (F x / deriv F x) := by
    rw [div_mul_div_cancel₀ hFx]
  rw [hsplit, schroeder_div_deriv_eq hm hFd hpow hFx hdFx]; ring

/-- Schröder three-point mixed-quotient identity
$F(z) / F'(x) = m \, (F(y) / F(x)) \, (F(z) / F(y)) \, (f(x) / f'(x))$ when $F(y) \neq 0$. -/
theorem schroeder_three_point_div_deriv_eq {F f : 𝕜 → 𝕜} {x y : 𝕜} (z : 𝕜) {m : ℕ}
    (hm : 1 ≤ m) (hFd : DifferentiableAt 𝕜 F x) (hpow : ∀ᶠ w in 𝓝 x, F w ^ m = f w)
    (hFx : F x ≠ 0) (hdFx : deriv F x ≠ 0) (hFy : F y ≠ 0) :
    F z / deriv F x = (m : 𝕜) * (F y / F x) * (F z / F y) * (f x / deriv f x) := by
  rw [schroeder_two_point_div_deriv_eq z hm hFd hpow hFx hdFx,
    schroeder_three_point_div_eq F x z hFy]; ring

end CharZero

end SchroederBridge

section SchroederTaylorRatios

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

private lemma eventually_dslope_pow_eq_cofactor {F f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (hF_an : AnalyticAt 𝕜 F α) (hf : IsMultipleZero f α m)
    (hpow : ∀ᶠ z in 𝓝 α, F z ^ m = f z) :
    ∀ᶠ z in 𝓝 α, dslope F α z ^ m = multipleZeroCofactor f α m z := by
  have hF0 : F α = 0 := (pow_eq_zero_iff'.mp (hpow.self_of_nhds.trans hf.map_eq_zero)).1
  have hpunct : ∀ᶠ z in 𝓝[≠] α, dslope F α z ^ m = multipleZeroCofactor f α m z := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hpow] with z hz hne
    have hF_fac : F z = (z - α) * dslope F α z := by
      simpa [smul_eq_mul] using (sub_smul_dslope_of_zero hF0 z).symm
    have heq : (z - α) ^ m * dslope F α z ^ m = (z - α) ^ m * multipleZeroCofactor f α m z := by
      rw [← mul_pow, ← hF_fac, hz, hf.eq_pow_mul_cofactor z]
    exact mul_left_cancel₀ (pow_ne_zero m (sub_ne_zero.mpr hne)) heq
  exact ((hF_an.dslope α).pow m).frequently_eq_iff_eventually_eq hf.analyticAt_cofactor
    |>.mp hpunct.frequently

/-- Any analytic $m$-th root germ $F$ ($F^m = f$ near $\alpha$) at a root $\alpha$ of multiplicity
$m$ is automatically a simple zero of $F$. -/
theorem IsMultipleZero.isSimpleZero_of_pow_eq {F f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (hf : IsMultipleZero f α m) (hF_an : AnalyticAt 𝕜 F α)
    (hpow : ∀ᶠ z in 𝓝 α, F z ^ m = f z) : IsSimpleZero F α := by
  have hF0 : F α = 0 := (pow_eq_zero_iff'.mp (hpow.self_of_nhds.trans hf.map_eq_zero)).1
  have hd_pow : deriv F α ^ m = multipleZeroCofactor f α m α := by
    simpa [dslope_same] using (eventually_dslope_pow_eq_cofactor hF_an hf hpow).self_of_nhds
  refine ⟨hF_an, hF0, fun hd0 ↦ hf.cofactor_ne_zero ?_⟩
  rw [← hd_pow, hd0, zero_pow hf.ne_zero]

omit [CharZero 𝕜] in
private lemma deriv_pow_unit_one_two_three {q : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (hm : 1 ≤ m) (hq : AnalyticAt 𝕜 q α) (hq0 : q α = 1) :
    deriv (fun z ↦ q z ^ m) α = (m : 𝕜) * deriv q α ∧
      iteratedDeriv 2 (fun z ↦ q z ^ m) α =
        (m : 𝕜) * (((m : 𝕜) - 1) * deriv q α ^ 2 + iteratedDeriv 2 q α) ∧
      iteratedDeriv 3 (fun z ↦ q z ^ m) α =
        (m : 𝕜) * (((m : 𝕜) - 1) * ((m : 𝕜) - 2) * deriv q α ^ 3 +
          3 * ((m : 𝕜) - 1) * deriv q α * iteratedDeriv 2 q α + iteratedDeriv 3 q α) := by
  have hq_ev : ∀ᶠ z in 𝓝 α, AnalyticAt 𝕜 q z := hq.eventually_analyticAt
  have hd1_ev : ∀ᶠ z in 𝓝 α,
      deriv (fun w ↦ q w ^ m) z = (m : 𝕜) * (q z ^ (m - 1) * deriv q z) := by
    filter_upwards [hq_ev] with z hz
    rw [((hz.differentiableAt.hasDerivAt).fun_pow m).deriv, mul_assoc]
  have hd1_at : deriv (fun z ↦ q z ^ m) α = (m : 𝕜) * deriv q α := by
    simpa [hq0] using hd1_ev.self_of_nhds
  have hd2_ev : ∀ᶠ z in 𝓝 α, deriv (deriv fun w ↦ q w ^ m) z = (m : 𝕜) *
      (((m - 1 : ℕ) : 𝕜) * (q z ^ (m - 2) * deriv q z ^ 2) +
        q z ^ (m - 1) * deriv (deriv q) z) := by
    filter_upwards [hq_ev, hq.deriv.eventually_analyticAt, hd1_ev.eventually_nhds] with z hz hdz h1
    rw [EventuallyEq.deriv_eq h1]
    have hp1 := (hz.differentiableAt.hasDerivAt).fun_pow (m - 1)
    have hmul := (hp1.fun_mul hdz.differentiableAt.hasDerivAt).const_mul (m : 𝕜)
    rw [hmul.deriv, show m - 1 - 1 = m - 2 by omega]; ring
  have hm_sub1 : ((m - 1 : ℕ) : 𝕜) = (m : 𝕜) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have hit2_eq (g : 𝕜 → 𝕜) : iteratedDeriv 2 g α = deriv (deriv g) α := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
  have hit3_eq (g : 𝕜 → 𝕜) : iteratedDeriv 3 g α = deriv (deriv (deriv g)) α := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', hit2_eq]
  have hd2_at : iteratedDeriv 2 (fun z ↦ q z ^ m) α =
      (m : 𝕜) * (((m : 𝕜) - 1) * deriv q α ^ 2 + iteratedDeriv 2 q α) := by
    rw [hit2_eq, hd2_ev.self_of_nhds, hq0, one_pow, one_pow, hm_sub1, ← hit2_eq]; ring
  have hd3_at : iteratedDeriv 3 (fun z ↦ q z ^ m) α =
      (m : 𝕜) * (((m : 𝕜) - 1) * ((m : 𝕜) - 2) * deriv q α ^ 3 +
        3 * ((m : 𝕜) - 1) * deriv q α * iteratedDeriv 2 q α + iteratedDeriv 3 q α) := by
    have hp2 := (hq.differentiableAt.hasDerivAt).fun_pow (m - 2)
    have hsq := (hq.deriv.differentiableAt.hasDerivAt).fun_pow 2
    have hterm1 := (hp2.fun_mul hsq).const_mul (((m - 1 : ℕ) : 𝕜))
    have hterm2 := ((hq.differentiableAt.hasDerivAt).fun_pow (m - 1)).fun_mul
      hq.deriv.deriv.differentiableAt.hasDerivAt
    have h3 :=
      (EventuallyEq.deriv_eq hd2_ev).trans ((hterm1.fun_add hterm2).const_mul (m : 𝕜)).deriv
    have hm_sub12 : ((m - 1 : ℕ) : 𝕜) * ((m - 2 : ℕ) : 𝕜) = ((m : 𝕜) - 1) * ((m : 𝕜) - 2) := by
      rcases eq_or_lt_of_le hm with rfl | hm2
      · simp
      · have hm2' : 2 ≤ m := hm2
        rw [hm_sub1, Nat.cast_sub hm2']; push_cast; rfl
    rw [← hit3_eq, hq0, one_pow, one_pow, ← hit2_eq, ← hit3_eq, hm_sub1] at h3
    calc iteratedDeriv 3 (fun z ↦ q z ^ m) α
        = (m : 𝕜) * ((((m : 𝕜) - 1) * ((m - 2 : ℕ) : 𝕜)) * deriv q α ^ 3 +
            3 * ((m : 𝕜) - 1) * deriv q α * iteratedDeriv 2 q α + iteratedDeriv 3 q α) := by
          rw [h3]; push_cast; ring
      _ = _ := by rw [← hm_sub1, hm_sub12, hm_sub1]
  exact ⟨hd1_at, hd2_at, hd3_at⟩

private lemma taylorRatio_unit_cofactor_eqs {F f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (hF : IsSimpleZero F α) (hf : IsMultipleZero f α m) (hpow : ∀ᶠ z in 𝓝 α, F z ^ m = f z) :
    ∃ q : 𝕜 → 𝕜, AnalyticAt 𝕜 q α ∧ q α = 1 ∧
      (∀ r : ℕ, iteratedDeriv r q α = (r.factorial : 𝕜) * simpleTaylorRatio F α r) ∧
      (∀ r : ℕ,
        iteratedDeriv r (fun z ↦ q z ^ m) α = (r.factorial : 𝕜) * multipleTaylorRatio f α m r) := by
  have hF1 : IsMultipleZero F α 1 := hF.isMultipleZero_one
  have hdF := fun r ↦ hF1.iteratedDeriv_cofactor_div r
  have hdf := fun r ↦ hf.iteratedDeriv_cofactor_div r
  set g₁ := multipleZeroCofactor F α 1; set gm := multipleZeroCofactor f α m
  set q : 𝕜 → 𝕜 := fun z ↦ g₁ z / g₁ α; set h₁ : 𝕜 → 𝕜 := fun z ↦ gm z / gm α
  have hg₁_ne : g₁ α ≠ 0 := hF1.cofactor_ne_zero; have hgm_ne : gm α ≠ 0 := hf.cofactor_ne_zero
  have hqm_eq : (fun z ↦ q z ^ m) =ᶠ[𝓝 α] h₁ := by
    have hd := eventually_dslope_pow_eq_cofactor hF.analyticAt hf hpow
    have hd0 : g₁ α ^ m = gm α := by simpa [g₁, gm, multipleZeroCofactor] using hd.self_of_nhds
    filter_upwards [hd] with z hz
    simp only [q, h₁, div_pow, hd0]; rw [show g₁ z = dslope F α z from rfl, hz]
  refine ⟨q, hF1.analyticAt_cofactor.div analyticAt_const hg₁_ne, div_self hg₁_ne,
    fun r ↦ ?_, fun r ↦ ?_⟩
  · have hd := (hdF r).trans (multipleTaylorRatio_one_eq_simpleTaylorRatio F α r)
    have hr_ne : (r.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    rw [iteratedDeriv_div_const g₁ (g₁ α), ← hd]; field_simp [hr_ne, hg₁_ne]
  · rw [EventuallyEq.iteratedDeriv_eq r hqm_eq, iteratedDeriv_div_const gm (gm α), ← hdf r]
    have hr_ne : (r.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    field_simp [hr_ne, hgm_ne]

/-- First normalized Taylor ratio $d_1 = c_1 / m$ of any analytic $m$-th root branch $F$
($F^m = f$ near $\alpha$). -/
theorem IsMultipleZero.simpleTaylorRatio_one_of_pow_eq {F f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (hf : IsMultipleZero f α m) (hF : IsSimpleZero F α) (hpow : ∀ᶠ z in 𝓝 α, F z ^ m = f z) :
    simpleTaylorRatio F α 1 = multipleTaylorRatio f α m 1 / (m : 𝕜) := by
  obtain ⟨q, hq_an, hq0, hq_r, hP_r⟩ := taylorRatio_unit_cofactor_eqs hF hf hpow
  obtain ⟨h1, -, -⟩ := deriv_pow_unit_one_two_three hf.one_le hq_an hq0
  have hq1 := hq_r 1; have hP1 := hP_r 1
  simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul] at hq1 hP1
  rw [hq1, hP1] at h1
  rw [h1, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hf.ne_zero)]

/-- Second normalized Taylor ratio $d_2 = (2 m c_2 - (m - 1) c_1^2) / (2 m^2)$ of any analytic
$m$-th root branch $F$ ($F^m = f$ near $\alpha$). -/
theorem IsMultipleZero.simpleTaylorRatio_two_of_pow_eq {F f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (hf : IsMultipleZero f α m) (hF : IsSimpleZero F α) (hpow : ∀ᶠ z in 𝓝 α, F z ^ m = f z) :
    simpleTaylorRatio F α 2 =
      (2 * (m : 𝕜) * multipleTaylorRatio f α m 2 -
        ((m : 𝕜) - 1) * multipleTaylorRatio f α m 1 ^ 2) / (2 * (m : 𝕜) ^ 2) := by
  obtain ⟨q, hq_an, hq0, hq_r, hP_r⟩ := taylorRatio_unit_cofactor_eqs hF hf hpow
  obtain ⟨-, h2, -⟩ := deriv_pow_unit_one_two_three hf.one_le hq_an hq0
  have hq1 := hq_r 1; have hq2 := hq_r 2; have hP2 := hP_r 2
  simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul] at hq1
  rw [show (2 : ℕ).factorial = 2 from rfl, Nat.cast_ofNat] at hq2 hP2
  have hm0 : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne_zero
  rw [hq1, hq2, hP2, hf.simpleTaylorRatio_one_of_pow_eq hF hpow] at h2
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (pow_ne_zero 2 hm0))
  field_simp [hm0, two_ne_zero] at h2 ⊢; linear_combination -h2

/-- Third normalized Taylor ratio
$d_3 = (6 m^2 c_3 - 6 m (m - 1) c_1 c_2 + (m - 1)(2 m - 1) c_1^3) / (6 m^3)$ of any analytic
$m$-th root branch $F$ ($F^m = f$ near $\alpha$). -/
theorem IsMultipleZero.simpleTaylorRatio_three_of_pow_eq {F f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (hf : IsMultipleZero f α m) (hF : IsSimpleZero F α) (hpow : ∀ᶠ z in 𝓝 α, F z ^ m = f z) :
    simpleTaylorRatio F α 3 =
      (6 * (m : 𝕜) ^ 2 * multipleTaylorRatio f α m 3 -
        6 * (m : 𝕜) * ((m : 𝕜) - 1) * multipleTaylorRatio f α m 1 * multipleTaylorRatio f α m 2 +
        ((m : 𝕜) - 1) * (2 * (m : 𝕜) - 1) * multipleTaylorRatio f α m 1 ^ 3) /
        (6 * (m : 𝕜) ^ 3) := by
  obtain ⟨q, hq_an, hq0, hq_r, hP_r⟩ := taylorRatio_unit_cofactor_eqs hF hf hpow
  obtain ⟨-, -, h3⟩ := deriv_pow_unit_one_two_three hf.one_le hq_an hq0
  have hq1 := hq_r 1; have hq2 := hq_r 2; have hq3 := hq_r 3; have hP3 := hP_r 3
  simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul] at hq1
  rw [show (2 : ℕ).factorial = 2 from rfl, Nat.cast_ofNat] at hq2
  rw [show (3 : ℕ).factorial = 6 from rfl, Nat.cast_ofNat] at hq3 hP3
  have hm0 : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne_zero
  have hsix : (6 : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  rw [hq1, hq2, hq3, hP3, hf.simpleTaylorRatio_one_of_pow_eq hF hpow,
    hf.simpleTaylorRatio_two_of_pow_eq hF hpow] at h3
  apply mul_left_cancel₀ (mul_ne_zero hsix (pow_ne_zero 3 hm0))
  field_simp [hm0, two_ne_zero, hsix] at h3 ⊢; linear_combination -h3

end SchroederTaylorRatios

section ComplexSchroederRoot

/-- Canonical choice-free complex Schröder $m$-th root
$F(z) = (z - \alpha) \, g(\alpha)^{1/m} \, (g(z) / g(\alpha))^{1/m}$, where
$g = \mathrm{multipleZeroCofactor}\;f\;\alpha\;m$ and $w^{1/m}$ is the principal complex power. -/
noncomputable def schroederRoot (f : ℂ → ℂ) (α : ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  (z - α) * (multipleZeroCofactor f α m α) ^ ((1 : ℂ) / (m : ℂ)) *
    (multipleZeroCofactor f α m z / multipleZeroCofactor f α m α) ^ ((1 : ℂ) / (m : ℂ))

/-- Unfolding equation for `schroederRoot`. -/
theorem schroederRoot_def (f : ℂ → ℂ) (α : ℂ) (m : ℕ) (z : ℂ) :
    schroederRoot f α m z = (z - α) * (multipleZeroCofactor f α m α) ^ ((1 : ℂ) / (m : ℂ)) *
      (multipleZeroCofactor f α m z / multipleZeroCofactor f α m α) ^ ((1 : ℂ) / (m : ℂ)) := by
  rfl

@[simp, grind =]
theorem schroederRoot_self (f : ℂ → ℂ) (α : ℂ) (m : ℕ) : schroederRoot f α m α = 0 := by
  simp [schroederRoot]

private lemma analyticAt_schroederCofactorFactor {f : ℂ → ℂ} {α : ℂ} {m : ℕ}
    (h : IsMultipleZero f α m) :
    AnalyticAt ℂ
      (fun z ↦ (multipleZeroCofactor f α m α) ^ ((1 : ℂ) / (m : ℂ)) *
        (multipleZeroCofactor f α m z / multipleZeroCofactor f α m α) ^ ((1 : ℂ) / (m : ℂ))) α := by
  have hq_an := h.analyticAt_cofactor.div analyticAt_const h.cofactor_ne_zero
  have hq_slit :
      multipleZeroCofactor f α m α / multipleZeroCofactor f α m α ∈ Complex.slitPlane := by
    rw [div_self h.cofactor_ne_zero]; exact Complex.one_mem_slitPlane
  exact analyticAt_const.mul (hq_an.cpow analyticAt_const hq_slit)

/-- The canonical complex Schröder $m$-th root is analytic at a multiple zero $\alpha$. -/
theorem IsMultipleZero.analyticAt_schroederRoot {f : ℂ → ℂ} {α : ℂ} {m : ℕ}
    (h : IsMultipleZero f α m) : AnalyticAt ℂ (schroederRoot f α m) α := by
  have heq : schroederRoot f α m = fun z ↦ (z - α) *
      ((multipleZeroCofactor f α m α) ^ ((1 : ℂ) / (m : ℂ)) *
        (multipleZeroCofactor f α m z / multipleZeroCofactor f α m α) ^ ((1 : ℂ) / (m : ℂ))) :=
    funext fun z ↦ by simp [schroederRoot, mul_assoc]
  exact heq ▸ (analyticAt_id.sub analyticAt_const).mul (analyticAt_schroederCofactorFactor h)

/-- Exact `HasDerivAt` of `schroederRoot f α m` at $\alpha$: $F'(\alpha) = g(\alpha)^{1/m}$. -/
theorem IsMultipleZero.hasDerivAt_schroederRoot {f : ℂ → ℂ} {α : ℂ} {m : ℕ}
    (h : IsMultipleZero f α m) :
    HasDerivAt (schroederRoot f α m) ((multipleZeroCofactor f α m α) ^ ((1 : ℂ) / (m : ℂ))) α := by
  set u : ℂ → ℂ := fun z ↦ (multipleZeroCofactor f α m α) ^ ((1 : ℂ) / (m : ℂ)) *
    (multipleZeroCofactor f α m z / multipleZeroCofactor f α m α) ^ ((1 : ℂ) / (m : ℂ))
  have hu_an : AnalyticAt ℂ u α := analyticAt_schroederCofactorFactor h
  have hu_self : u α = (multipleZeroCofactor f α m α) ^ ((1 : ℂ) / (m : ℂ)) := by
    simp [u, div_self h.cofactor_ne_zero]
  have heq : schroederRoot f α m = fun z ↦ (z - α) * u z :=
    funext fun z ↦ by simp [schroederRoot, u, mul_assoc]
  have hd := ((hasDerivAt_id' α).sub_const α).fun_mul hu_an.differentiableAt.hasDerivAt
  rw [sub_self, zero_mul, add_zero, one_mul, hu_self, ← heq] at hd; exact hd

/-- Derivative of `schroederRoot f α m` at $\alpha$: $F'(\alpha) = g(\alpha)^{1/m}$. -/
theorem IsMultipleZero.deriv_schroederRoot {f : ℂ → ℂ} {α : ℂ} {m : ℕ}
    (h : IsMultipleZero f α m) :
    deriv (schroederRoot f α m) α = (multipleZeroCofactor f α m α) ^ ((1 : ℂ) / (m : ℂ)) :=
  h.hasDerivAt_schroederRoot.deriv

/-- At a root $\alpha$ of multiplicity $m$, `schroederRoot f α m` has a simple analytic zero at
$\alpha$. -/
theorem IsMultipleZero.isSimpleZero_schroederRoot {f : ℂ → ℂ} {α : ℂ} {m : ℕ}
    (h : IsMultipleZero f α m) : IsSimpleZero (schroederRoot f α m) α := by
  refine ⟨h.analyticAt_schroederRoot, schroederRoot_self f α m, ?_⟩
  rw [h.deriv_schroederRoot]
  exact Complex.cpow_ne_zero_iff.mpr (.inl h.cofactor_ne_zero)

/-- Global $m$-th power identity $(\mathrm{schroederRoot}\;f\;\alpha\;m\;z)^m = f(z)$ for all
$z \in \mathbb{C}$ when $\alpha$ is a root of $f$ of multiplicity $m$. -/
theorem IsMultipleZero.schroederRoot_pow_eq_apply {f : ℂ → ℂ} {α : ℂ} {m : ℕ}
    (h : IsMultipleZero f α m) (z : ℂ) : (schroederRoot f α m z) ^ m = f z := by
  rw [schroederRoot, one_div, mul_pow, mul_pow, Complex.cpow_nat_inv_pow _ h.ne_zero,
    Complex.cpow_nat_inv_pow _ h.ne_zero, mul_assoc, mul_div_cancel₀ _ h.cofactor_ne_zero,
    ← h.eq_pow_mul_cofactor z]

/-- Neighborhood $m$-th power identity $(\mathrm{schroederRoot}\;f\;\alpha\;m\;z)^m = f(z)$ near
$\alpha$. -/
theorem IsMultipleZero.schroederRoot_pow_eq {f : ℂ → ℂ} {α : ℂ} {m : ℕ}
    (h : IsMultipleZero f α m) : ∀ᶠ z in 𝓝 α, (schroederRoot f α m z) ^ m = f z :=
  .of_forall h.schroederRoot_pow_eq_apply

/-- First normalized Taylor ratio $d_1 = c_1 / m$ of `schroederRoot f α m`. -/
theorem IsMultipleZero.simpleTaylorRatio_schroederRoot_one {f : ℂ → ℂ} {α : ℂ} {m : ℕ}
    (h : IsMultipleZero f α m) :
    simpleTaylorRatio (schroederRoot f α m) α 1 = multipleTaylorRatio f α m 1 / (m : ℂ) :=
  h.simpleTaylorRatio_one_of_pow_eq h.isSimpleZero_schroederRoot h.schroederRoot_pow_eq

/-- Second normalized Taylor ratio $d_2 = (2 m c_2 - (m - 1) c_1^2) / (2 m^2)$ of
`schroederRoot f α m`. -/
theorem IsMultipleZero.simpleTaylorRatio_schroederRoot_two {f : ℂ → ℂ} {α : ℂ} {m : ℕ}
    (h : IsMultipleZero f α m) :
    simpleTaylorRatio (schroederRoot f α m) α 2 =
      (2 * (m : ℂ) * multipleTaylorRatio f α m 2 -
        ((m : ℂ) - 1) * multipleTaylorRatio f α m 1 ^ 2) / (2 * (m : ℂ) ^ 2) :=
  h.simpleTaylorRatio_two_of_pow_eq h.isSimpleZero_schroederRoot h.schroederRoot_pow_eq

/-- Third normalized Taylor ratio
$d_3 = (6 m^2 c_3 - 6 m (m - 1) c_1 c_2 + (m - 1)(2 m - 1) c_1^3) / (6 m^3)$ of
`schroederRoot f α m`. -/
theorem IsMultipleZero.simpleTaylorRatio_schroederRoot_three {f : ℂ → ℂ} {α : ℂ} {m : ℕ}
    (h : IsMultipleZero f α m) :
    simpleTaylorRatio (schroederRoot f α m) α 3 =
      (6 * (m : ℂ) ^ 2 * multipleTaylorRatio f α m 3 -
        6 * (m : ℂ) * ((m : ℂ) - 1) * multipleTaylorRatio f α m 1 * multipleTaylorRatio f α m 2 +
        ((m : ℂ) - 1) * (2 * (m : ℂ) - 1) * multipleTaylorRatio f α m 1 ^ 3) /
        (6 * (m : ℂ) ^ 3) :=
  h.simpleTaylorRatio_three_of_pow_eq h.isSimpleZero_schroederRoot h.schroederRoot_pow_eq

/-- **Uniqueness up to an $m$-th root of unity**: every analytic germ $F$ at $\alpha$ satisfying
$F(z)^m = f(z)$ near $\alpha$ agrees near $\alpha$ with
$\zeta \cdot \mathrm{schroederRoot}\;f\;\alpha\;m$ for some $m$-th root of unity $\zeta^m = 1$. -/
theorem IsMultipleZero.exists_root_of_unity_eq_mul_schroederRoot {F f : ℂ → ℂ} {α : ℂ} {m : ℕ}
    (h : IsMultipleZero f α m) (hF_an : AnalyticAt ℂ F α)
    (hpow : ∀ᶠ z in 𝓝 α, F z ^ m = f z) :
    ∃ ζ : ℂ, ζ ^ m = 1 ∧ ∀ᶠ z in 𝓝 α, F z = ζ * schroederRoot f α m z := by
  set S := schroederRoot f α m
  have hS : IsSimpleZero S α := h.isSimpleZero_schroederRoot
  have hdS_ne : dslope S α α ≠ 0 := by simpa [dslope_same] using hS.deriv_ne_zero
  have hdF_pow := eventually_dslope_pow_eq_cofactor hF_an h hpow
  have hdS_pow := eventually_dslope_pow_eq_cofactor hS.analyticAt h h.schroederRoot_pow_eq
  set Q : ℂ → ℂ := fun z ↦ dslope F α z / dslope S α z
  have hQ_an : AnalyticAt ℂ Q α := (hF_an.dslope α).div (hS.analyticAt.dslope α) hdS_ne
  have hQ_pow : ∀ᶠ z in 𝓝 α, Q z ^ m = 1 := by
    filter_upwards [hdF_pow, hdS_pow,
      (hS.analyticAt.dslope α).continuousAt.eventually_ne hdS_ne] with z hzF hzS hz_ne
    simp only [Q, div_pow, hzF, ← hzS, div_self (pow_ne_zero m hz_ne)]
  set ζ := Q α
  obtain ⟨r₁, hr₁, hQ_ball⟩ := hQ_an.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hpow_ball⟩ := Metric.eventually_nhds_iff.mp hQ_pow
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hQd : DifferentiableOn ℂ Q (Metric.ball α r) :=
    (hQ_ball.mono (Metric.ball_subset_ball (min_le_left r₁ r₂))).differentiableOn
  have hQ_eqOn : EqOn Q (fun _ ↦ ζ) (Metric.ball α r) := by
    refine Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball α r).isPreconnected
      hQd (differentiableOn_const ζ) (fun w hw ↦ ?_) (Metric.mem_ball_self hr) rfl
    have hQw_an := hQ_ball w (Metric.ball_subset_ball (min_le_left r₁ r₂) hw)
    have hQw_ev : ∀ᶠ z in 𝓝 w, Q z ^ m = 1 :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun z hz ↦
        hpow_ball (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right r₁ r₂))
    have hQw_ne : Q w ≠ 0 := fun h0 ↦
      zero_ne_one ((zero_pow h.ne_zero).symm.trans (h0 ▸ hQw_ev.self_of_nhds))
    have hd_zero : deriv (fun z ↦ Q z ^ m) w = 0 := by
      rw [EventuallyEq.deriv_eq hQw_ev, deriv_const]
    rw [((hQw_an.differentiableAt.hasDerivAt).fun_pow m).deriv] at hd_zero
    have hcoef_ne : (m : ℂ) * Q w ^ (m - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr h.ne_zero) (pow_ne_zero (m - 1) hQw_ne)
    simpa [deriv_const] using (mul_eq_zero.mp hd_zero).resolve_left hcoef_ne
  have hF0 : F α = 0 := (pow_eq_zero_iff'.mp (hpow.self_of_nhds.trans h.map_eq_zero)).1
  refine ⟨ζ, hQ_pow.self_of_nhds, ?_⟩
  filter_upwards [Metric.ball_mem_nhds α hr,
    (hS.analyticAt.dslope α).continuousAt.eventually_ne hdS_ne] with z hzU hdSz
  have hFz : F z = (z - α) * dslope F α z := by
    simpa [smul_eq_mul] using (sub_smul_dslope_of_zero hF0 z).symm
  have hSz : S z = (z - α) * dslope S α z := by
    simpa [smul_eq_mul] using (sub_smul_dslope_of_zero hS.map_eq_zero z).symm
  rw [hFz, (div_eq_iff hdSz).mp (hQ_eqOn hzU), hSz]; ring

/-- **Branch-independence of function ratios**: for any analytic $m$-th root branch $F$
($F^m = f$ near $\alpha$), there is a neighborhood $U \in \mathcal{N}(\alpha)$ on which
$F(y) / F(x) = \mathrm{schroederRoot}\;f\;\alpha\;m\;y / \mathrm{schroederRoot}\;f\;\alpha\;m\;x$
for all $x, y \in U$. -/
theorem IsMultipleZero.exists_nhds_div_eq_div_schroederRoot {F f : ℂ → ℂ} {α : ℂ} {m : ℕ}
    (h : IsMultipleZero f α m) (hF_an : AnalyticAt ℂ F α)
    (hpow : ∀ᶠ z in 𝓝 α, F z ^ m = f z) :
    ∃ U ∈ 𝓝 α, ∀ x ∈ U, ∀ y ∈ U, F y / F x = schroederRoot f α m y / schroederRoot f α m x := by
  obtain ⟨ζ, hζ_pow, hF_eq⟩ := h.exists_root_of_unity_eq_mul_schroederRoot hF_an hpow
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ zero_ne_one ((zero_pow h.ne_zero).symm.trans (h0 ▸ hζ_pow))
  obtain ⟨U, hU_nhds, hU_eq⟩ := eventually_iff_exists_mem.mp hF_eq
  refine ⟨U, hU_nhds, fun x hx y hy ↦ ?_⟩
  rw [hU_eq y hy, hU_eq x hx, mul_div_mul_left _ _ hζ_ne]

/-- Product-filter form of branch-independence of function ratios near $(\alpha, \alpha)$. -/
theorem IsMultipleZero.eventually_div_eq_div_schroederRoot {F f : ℂ → ℂ} {α : ℂ} {m : ℕ}
    (h : IsMultipleZero f α m) (hF_an : AnalyticAt ℂ F α)
    (hpow : ∀ᶠ z in 𝓝 α, F z ^ m = f z) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (α, α),
      F p.2 / F p.1 = schroederRoot f α m p.2 / schroederRoot f α m p.1 := by
  obtain ⟨U, hU, hdiv⟩ := h.exists_nhds_div_eq_div_schroederRoot hF_an hpow
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod hU hU] with p hp using hdiv p.1 hp.1 p.2 hp.2

end ComplexSchroederRoot

/-! ### 4. Principal Complex $m$-th Root and Real Odd $m$-th Root -/

section PrincipalRoot

/-- Principal complex $m$-th root $\mathrm{Root}_m(z) = z^{1/m}$ (returning $1$ at $m = 0$). -/
noncomputable def principalRoot (m : ℕ) (z : ℂ) : ℂ :=
  if m = 0 then 1 else z ^ ((1 : ℂ) / (m : ℂ))

/-- Unfolding equation for `principalRoot`. -/
theorem principalRoot_def (m : ℕ) (z : ℂ) :
    principalRoot m z = if m = 0 then 1 else z ^ ((1 : ℂ) / (m : ℂ)) := by rfl

@[simp, grind =]
theorem principalRoot_zero_left (z : ℂ) : principalRoot 0 z = 1 := by rfl

/-- For `m ≠ 0`, `principalRoot m z` equals the complex power `z ^ (1 / m)`. -/
theorem principalRoot_of_ne_zero {m : ℕ} (hm : m ≠ 0) (z : ℂ) :
    principalRoot m z = z ^ ((1 : ℂ) / (m : ℂ)) := by simp [principalRoot, hm]

@[simp, grind =]
theorem principalRoot_one (z : ℂ) : principalRoot 1 z = z := by simp [principalRoot]

@[simp, grind =]
theorem principalRoot_zero_right {m : ℕ} (hm : 1 ≤ m) : principalRoot m 0 = 0 := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  rw [principalRoot_of_ne_zero hm0, Complex.zero_cpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hm0))]

@[simp, grind =]
theorem principalRoot_one_right (m : ℕ) : principalRoot m 1 = 1 := by
  by_cases hm : m = 0 <;> simp [principalRoot, hm]

/-- Polar representation of the principal complex $m$-th root:
$\mathrm{Root}_m(z) = |z|^{1/m} (\cos(\arg(z)/m) + i \sin(\arg(z)/m))$ for $m \ge 1$. -/
theorem principalRoot_eq_polar {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    principalRoot m z = ((‖z‖ ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
      (Complex.cos ((Complex.arg z : ℂ) / (m : ℂ)) +
        Complex.I * Complex.sin ((Complex.arg z : ℂ) / (m : ℂ))) := by
  rw [principalRoot_of_ne_zero (Nat.ne_of_gt hm)]
  have hexp : ((1 : ℂ) / (m : ℂ)) = ((1 / (m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  have harg : (Complex.arg z : ℂ) / (m : ℂ) = ((Complex.arg z * (1 / (m : ℝ)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hexp, Complex.cpow_ofReal, harg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    mul_comm _ Complex.I]

/-- Norm of `principalRoot`: $\|\mathrm{Root}_m(z)\| = \|z\|^{1/m}$ for $m \ge 1$. -/
@[simp, grind =]
theorem norm_principalRoot {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    ‖principalRoot m z‖ = ‖z‖ ^ (1 / (m : ℝ)) := by
  rw [principalRoot_of_ne_zero (Nat.ne_of_gt hm), one_div, Complex.norm_cpow_inv_nat, one_div]

/-- Argument of the principal complex $m$-th root: $\arg(\mathrm{Root}_m(z)) = \arg(z) / m$ for
$m \ge 1$. -/
theorem arg_principalRoot {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    Complex.arg (principalRoot m z) = Complex.arg z / (m : ℝ) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [principalRoot_zero_right hm]
  · rw [principalRoot_eq_polar hm z]
    have hr_pos : 0 < ‖z‖ ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _
    have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one hm_ge1
    have hθ_mem : Complex.arg z / (m : ℝ) ∈ Ioc (-Real.pi) Real.pi :=
      ⟨lt_of_le_of_lt ((le_div_iff₀ hm_pos).mpr (by nlinarith [Real.pi_pos]))
        (div_lt_div_of_pos_right (Complex.neg_pi_lt_arg z) hm_pos),
        (div_le_iff₀ hm_pos).mpr ((Complex.arg_le_pi z).trans (by nlinarith [Real.pi_pos]))⟩
    have hcast : (Complex.arg z : ℂ) / (m : ℂ) = ((Complex.arg z / (m : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, mul_comm Complex.I _, Complex.arg_mul_cos_add_sin_mul_I hr_pos hθ_mem]

/-- Right-inverse identity $(\mathrm{Root}_m(z))^m = z$ for $m \ge 1$ and all $z \in \mathbb{C}$. -/
@[simp, grind =]
theorem pow_principalRoot {m : ℕ} (hm : 1 ≤ m) (z : ℂ) : (principalRoot m z) ^ m = z := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  rw [principalRoot_of_ne_zero hm0, one_div, Complex.cpow_nat_inv_pow z hm0]

/-- Principal-sector left-inverse identity $\mathrm{Root}_m(w^m) = w$ on the half-open sector
$-\pi / m < \arg w \le \pi / m$ for $m \ge 1$. -/
theorem principalRoot_pow_of_mem_sector {m : ℕ} {w : ℂ} (hm : 1 ≤ m)
    (hlo : -Real.pi / (m : ℝ) < Complex.arg w) (hhi : Complex.arg w ≤ Real.pi / (m : ℝ)) :
    principalRoot m (w ^ m) = w := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  rw [principalRoot_of_ne_zero hm0, one_div]
  exact Complex.pow_cpow_nat_inv (by rwa [neg_div] at hlo) hhi

/-- Open principal-sector left-inverse identity $\mathrm{Root}_m(w^m) = w$ whenever
$|\arg w| < \pi / m$ and $m \ge 1$. -/
theorem principalRoot_pow_of_abs_arg_lt {m : ℕ} {w : ℂ} (hm : 1 ≤ m)
    (harg : |Complex.arg w| < Real.pi / (m : ℝ)) : principalRoot m (w ^ m) = w := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp harg
  exact principalRoot_pow_of_mem_sector hm (by rwa [neg_div]) hhi.le

end PrincipalRoot

section OddRealRoot

/-- Sign-preserving real $m$-th root $\mathrm{oddRealRoot}\;m\;r = \mathrm{sgn}(r)\,|r|^{1/m}$. -/
noncomputable def oddRealRoot (m : ℕ) (r : ℝ) : ℝ :=
  if 0 ≤ r then r ^ (1 / (m : ℝ)) else -((-r) ^ (1 / (m : ℝ)))

/-- Unfolding equation for `oddRealRoot`. -/
theorem oddRealRoot_def (m : ℕ) (r : ℝ) :
    oddRealRoot m r = if 0 ≤ r then r ^ (1 / (m : ℝ)) else -((-r) ^ (1 / (m : ℝ))) := by rfl

/-- Evaluation of `oddRealRoot m r` for nonnegative `r ≥ 0`. -/
theorem oddRealRoot_of_nonneg {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    oddRealRoot m r = r ^ (1 / (m : ℝ)) := by simp [oddRealRoot, hr]

/-- Evaluation of `oddRealRoot m r` for negative `r < 0`. -/
theorem oddRealRoot_of_neg {r : ℝ} (hr : r < 0) (m : ℕ) :
    oddRealRoot m r = -((-r) ^ (1 / (m : ℝ))) := by simp [oddRealRoot, not_le.mpr hr]

@[simp, grind =]
theorem oddRealRoot_zero {m : ℕ} (hm : 1 ≤ m) : oddRealRoot m 0 = 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  rw [oddRealRoot_of_nonneg le_rfl, Real.zero_rpow (one_div_ne_zero hm0)]

@[simp, grind =]
theorem oddRealRoot_one (r : ℝ) : oddRealRoot 1 r = r := by
  by_cases hr : 0 ≤ r <;> simp [oddRealRoot, hr]

@[simp, grind =]
theorem oddRealRoot_neg {m : ℕ} (hm : 1 ≤ m) (r : ℝ) : oddRealRoot m (-r) = -oddRealRoot m r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [oddRealRoot_of_nonneg (neg_nonneg.mpr hr.le), oddRealRoot_of_neg hr, neg_neg]
  · simp [oddRealRoot_zero hm]
  · rw [oddRealRoot_of_neg (neg_lt_zero.mpr hr), oddRealRoot_of_nonneg hr.le, neg_neg]

/-- For odd $m$, $(\mathrm{oddRealRoot}\;m\;r)^m = r$ for all $r \in \mathbb{R}$. -/
@[simp, grind =]
theorem pow_oddRealRoot {m : ℕ} (hm : Odd m) (r : ℝ) : (oddRealRoot m r) ^ m = r := by
  have hm0 : m ≠ 0 := fun h0 ↦ Nat.not_odd_zero (h0 ▸ hm)
  by_cases hr : 0 ≤ r
  · rw [oddRealRoot_of_nonneg hr, one_div, Real.rpow_inv_natCast_pow hr hm0]
  · have hlt : r < 0 := lt_of_not_ge hr
    rw [oddRealRoot_of_neg hlt, hm.neg_pow, one_div,
      Real.rpow_inv_natCast_pow (neg_nonneg.mpr hlt.le) hm0, neg_neg]

/-- For odd $m$, $\mathrm{oddRealRoot}\;m\;(u^m) = u$ for all $u \in \mathbb{R}$. -/
@[simp, grind =]
theorem oddRealRoot_pow {m : ℕ} (hm : Odd m) (u : ℝ) : oddRealRoot m (u ^ m) = u :=
  (hm.strictMono_pow (R := ℝ)).injective (pow_oddRealRoot hm (u ^ m))

/-- Bundled order isomorphism $\mathbb{R} \simeq_o \mathbb{R}$ given by `oddRealRoot m` with
inverse $u \mapsto u^m$ for odd $m$. -/
noncomputable def oddRealRootOrderIso {m : ℕ} (hm : Odd m) : ℝ ≃o ℝ where
  toFun := oddRealRoot m
  invFun u := u ^ m
  left_inv := pow_oddRealRoot hm
  right_inv := oddRealRoot_pow hm
  map_rel_iff' {a b} := by
    change oddRealRoot m a ≤ oddRealRoot m b ↔ a ≤ b
    rw [← (hm.strictMono_pow (R := ℝ)).le_iff_le, pow_oddRealRoot hm, pow_oddRealRoot hm]

@[simp, grind =]
theorem oddRealRootOrderIso_apply {m : ℕ} (hm : Odd m) (r : ℝ) :
    oddRealRootOrderIso hm r = oddRealRoot m r := by rfl

@[simp, grind =]
theorem oddRealRootOrderIso_symm_apply {m : ℕ} (hm : Odd m) (u : ℝ) :
    (oddRealRootOrderIso hm).symm u = u ^ m := by rfl

/-- `oddRealRoot m` is strictly monotone on $\mathbb{R}$ for odd $m$. -/
theorem strictMono_oddRealRoot {m : ℕ} (hm : Odd m) : StrictMono (oddRealRoot m) :=
  (oddRealRootOrderIso hm).strictMono

/-- `oddRealRoot m` is continuous on $\mathbb{R}$ for odd $m$. -/
theorem continuous_oddRealRoot {m : ℕ} (hm : Odd m) : Continuous (oddRealRoot m) :=
  (oddRealRootOrderIso hm).toHomeomorph.continuous

/-- `oddRealRoot m` is multiplicative on $\mathbb{R}$ for odd $m$. -/
@[simp, grind =]
theorem oddRealRoot_mul {m : ℕ} (hm : Odd m) (x y : ℝ) :
    oddRealRoot m (x * y) = oddRealRoot m x * oddRealRoot m y :=
  (hm.strictMono_pow (R := ℝ)).injective <| by
    change oddRealRoot m (x * y) ^ m = (oddRealRoot m x * oddRealRoot m y) ^ m
    rw [pow_oddRealRoot hm, mul_pow, pow_oddRealRoot hm, pow_oddRealRoot hm]

end OddRealRoot

/-! ### 5. Non-Degenerate Benchmarks and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Non-monomial cubic multiple-zero benchmark $f(z) = z^3 e^z$ at $\alpha = 0$ on $\mathbb{C}$:
`IsMultipleZero` holds with multiplicity $m = 3$. -/
theorem isMultipleZero_cube_mul_exp :
    IsMultipleZero (fun z : ℂ ↦ z ^ 3 * Complex.exp z) 0 3 := by
  set f : ℂ → ℂ := fun z ↦ z ^ 3 * Complex.exp z
  have hf_an : AnalyticAt ℂ f 0 := (analyticAt_id.pow 3).mul analyticAt_cexp
  have hord : analyticOrderAt f 0 = (3 : ℕ) := hf_an.analyticOrderAt_eq_natCast.mpr
    ⟨Complex.exp, analyticAt_cexp, Complex.exp_ne_zero 0, .of_forall fun z ↦ by simp [f]⟩
  have hzero : ∀ j < 3, iteratedDeriv j f 0 = 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf_an).mp (hord ▸ le_rfl)
  refine ⟨by decide, hf_an, hzero, fun h3 ↦ ?_⟩
  have hle4 : ((4 : ℕ) : ℕ∞) ≤ analyticOrderAt f 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf_an).mpr fun i hi ↦
      (lt_or_eq_of_le (Nat.lt_succ_iff.mp hi)).elim (hzero i) fun h ↦ h ▸ h3
  rw [hord] at hle4; exact absurd (Nat.cast_le.mp hle4) (by decide)

/-- Outside the principal sector $(-\pi/2, \pi/2]$, `principalRoot 2 (w ^ 2) = w` fails at
$w = -1$ ($\arg(-1) = \pi$). -/
theorem principalRoot_sq_neg_one_ne : principalRoot 2 ((-1 : ℂ) ^ 2) ≠ (-1 : ℂ) := by
  norm_num [principalRoot_one_right]

/-- For even $m = 2$, `oddRealRoot 2 (u ^ 2) = u` fails at $u = -1$. -/
theorem oddRealRoot_sq_neg_one_ne : oddRealRoot 2 ((-1 : ℝ) ^ 2) ≠ (-1 : ℝ) := by
  rw [neg_one_sq, oddRealRoot_of_nonneg zero_le_one]; norm_num

end Witnesses

end PaperLib.NumericalAnalysis
