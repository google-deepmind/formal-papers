module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Field.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import PaperLib.NumericalAnalysis.Approximation.BarycentricLagrange
import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse

/-!
# Barycentric Lagrange Interpolation and Closed-Form Chebyshev Weights

This module develops the Berrut--Trefethen first and second barycentric forms of univariate
Lagrange interpolation on distinct nodes over an arbitrary field, proves scale invariance,
exact equivalence with `Lagrange.interpolate`, and removable continuity at the interpolation
nodes over any normed field, and derives explicit closed-form barycentric weights for three
classical node families: equidistant nodes, Chebyshev nodes of the first kind (zeros of
$T_{n+1}$), and Chebyshev nodes of the second kind (extrema of $T_n$, Salzer's formula).

## Main declarations

- `NumericalAnalysis.BarycentricChebyshev.barycentricWeight`: true barycentric weights
  $w_j = (\prod_{k \ne j} (x_j - x_k))^{-1}$.
- `NumericalAnalysis.BarycentricChebyshev.firstBarycentric`: first barycentric formula
  $\ell(t) \sum_j (w_j / (t - x_j)) f_j$.
- `NumericalAnalysis.BarycentricChebyshev.secondBarycentricRatio` and
  `NumericalAnalysis.BarycentricChebyshev.secondBarycentric`: second (true) barycentric formula.
- `NumericalAnalysis.BarycentricChebyshev.firstBarycentric_eq_lagrangeInterpolate` and
  `NumericalAnalysis.BarycentricChebyshev.secondBarycentric_eq_lagrangeInterpolate`: exact
  equivalence with `Lagrange.interpolate`.
- `NumericalAnalysis.BarycentricChebyshev.tendsto_secondBarycentricRatio_nhdsWithin`: removable
  continuity limit $f_j$ as $t \to x_j$ for arbitrary nonzero weights.
- `NumericalAnalysis.BarycentricChebyshev.equidistantNode`,
  `NumericalAnalysis.BarycentricChebyshev.equidistantWeight`, and
  `NumericalAnalysis.BarycentricChebyshev.barycentricWeight_equidistant_closed`: closed-form
  weights $(-1)^j \binom{n}{j}$ for equidistant nodes.
- `NumericalAnalysis.BarycentricChebyshev.chebyshevNodeFirst`,
  `NumericalAnalysis.BarycentricChebyshev.chebyshevFirstWeight`, and
  `NumericalAnalysis.BarycentricChebyshev.barycentricWeight_chebyshevFirst_closed`: closed-form
  weights $(-1)^j \sin((2j+1)\pi/(2n+2))$ for Chebyshev first-kind zeros.
- `NumericalAnalysis.BarycentricChebyshev.chebyshevNodeSecond`,
  `NumericalAnalysis.BarycentricChebyshev.chebyshevEndpointWeight`,
  `NumericalAnalysis.BarycentricChebyshev.chebyshevSecondWeight`, and
  `NumericalAnalysis.BarycentricChebyshev.barycentricWeight_chebyshevSecond_salzer`: Salzer's
  closed-form weights $(-1)^j \delta_j$ for Chebyshev second-kind extrema.

## References

* Patrice Koehl, Stephan Tillmann, *An Edge-Based Formulation for the Exact Computation of
  High-Order Zernike Moments of 2D Shapes and Images*, arXiv:2607.11158 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace NumericalAnalysis.BarycentricChebyshev

open scoped BigOperators
open Polynomial

/-! ### Barycentric weights and first/second barycentric formulas -/

section FieldTheory

variable {K : Type*} [Field K]

/-- The true barycentric weight $w_j = \left(\prod_{k \ne j} (x_j - x_k)\right)^{-1}$ associated
to node $x_j$ of a family $x : \mathrm{Fin}(n+1) \to K$. -/
noncomputable def barycentricWeight {n : ℕ} (x : Fin (n + 1) → K) (j : Fin (n + 1)) : K :=
  (∏ k ∈ Finset.univ.erase j, (x j - x k))⁻¹

/-- Definitional unfolding of `barycentricWeight`. -/
theorem barycentricWeight_def {n : ℕ} (x : Fin (n + 1) → K) (j : Fin (n + 1)) :
    barycentricWeight x j = (∏ k ∈ Finset.univ.erase j, (x j - x k))⁻¹ := by
  rfl

/-- `barycentricWeight` coincides with Mathlib's `Lagrange.nodalWeight` on `Finset.univ`. -/
theorem barycentricWeight_eq_nodalWeight {n : ℕ} (x : Fin (n + 1) → K) (j : Fin (n + 1)) :
    barycentricWeight x j = Lagrange.nodalWeight Finset.univ x j := by
  rw [barycentricWeight_def, Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal]

/-- Barycentric weights of pairwise distinct nodes are nonzero. -/
theorem barycentricWeight_ne_zero {n : ℕ} {x : Fin (n + 1) → K}
    (hx : Function.Injective x) (j : Fin (n + 1)) :
    barycentricWeight x j ≠ 0 := by
  rw [barycentricWeight_eq_nodalWeight]
  exact Lagrange.nodalWeight_ne_zero (hx.injOn) (Finset.mem_univ j)

/-- Derivative characterization: $w_j = (\ell'(x_j))^{-1}$ where $\ell(X) = \prod_k (X - x_k)$. -/
theorem barycentricWeight_eq_inv_eval_derivative_nodal {n : ℕ} (x : Fin (n + 1) → K)
    (j : Fin (n + 1)) :
    barycentricWeight x j =
      ((Lagrange.nodal Finset.univ x).derivative.eval (x j))⁻¹ := by
  rw [barycentricWeight_eq_nodalWeight,
    Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ j)]

/-- Affine node transformation $x_k \mapsto a + b x_k$ scales every barycentric weight
uniformly by $b^{-n}$. -/
theorem barycentricWeight_affine {n : ℕ} (x : Fin (n + 1) → K) (a b : K)
    (j : Fin (n + 1)) :
    barycentricWeight (fun k ↦ a + b * x k) j = (b ^ n)⁻¹ * barycentricWeight x j := by
  rw [barycentricWeight_def, barycentricWeight_def]
  have hprod : ∏ k ∈ Finset.univ.erase j, (a + b * x j - (a + b * x k)) =
      b ^ n * ∏ k ∈ Finset.univ.erase j, (x j - x k) := by
    have hterm : ∀ k ∈ Finset.univ.erase j,
        a + b * x j - (a + b * x k) = b * (x j - x k) := fun k _ ↦ by ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, Nat.add_sub_cancel]
  rw [hprod, mul_inv]

/-- First barycentric form $\ell(t) \sum_{j=0}^n \frac{w_j}{t - x_j} f_j$ of the Lagrange
interpolant at nodes $x$ with values $f$. -/
noncomputable def firstBarycentric {n : ℕ} (x f : Fin (n + 1) → K) (t : K) : K :=
  (Lagrange.nodal Finset.univ x).eval t *
    ∑ j : Fin (n + 1), (barycentricWeight x j / (t - x j)) * f j

/-- Definitional unfolding of `firstBarycentric`. -/
theorem firstBarycentric_def {n : ℕ} (x f : Fin (n + 1) → K) (t : K) :
    firstBarycentric x f t =
      (Lagrange.nodal Finset.univ x).eval t *
        ∑ j : Fin (n + 1), (barycentricWeight x j / (t - x j)) * f j := by
  rfl

/-- Exact equivalence of the first barycentric formula with `Lagrange.interpolate` at every
non-nodal point $t \notin \{x_0, \dots, x_n\}$. -/
theorem firstBarycentric_eq_lagrangeInterpolate {n : ℕ} {x : Fin (n + 1) → K}
    (f : Fin (n + 1) → K) {t : K} (ht : ∀ j : Fin (n + 1), t ≠ x j) :
    firstBarycentric x f t = (Lagrange.interpolate Finset.univ x f).eval t := by
  rw [firstBarycentric_def,
    Lagrange.eval_interpolate_not_at_node (s := Finset.univ) (v := x) (r := f) (fun j _ ↦ ht j)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [barycentricWeight_eq_nodalWeight, div_eq_mul_inv]

/-- The raw quotient $\left(\sum_j \frac{w_j}{t - x_j} f_j\right) /
\left(\sum_j \frac{w_j}{t - x_j}\right)$ appearing in the second (true) barycentric formula. -/
noncomputable def secondBarycentricRatio {n : ℕ} (x w f : Fin (n + 1) → K) (t : K) : K :=
  (∑ j : Fin (n + 1), (w j / (t - x j)) * f j) /
    (∑ j : Fin (n + 1), w j / (t - x j))

/-- Definitional unfolding of `secondBarycentricRatio`. -/
theorem secondBarycentricRatio_def {n : ℕ} (x w f : Fin (n + 1) → K) (t : K) :
    secondBarycentricRatio x w f t =
      (∑ j : Fin (n + 1), (w j / (t - x j)) * f j) /
        (∑ j : Fin (n + 1), w j / (t - x j)) := by
  rfl

/-- Scale invariance of `secondBarycentricRatio`: multiplying all weights by a nonzero scalar
$c \ne 0$ leaves the quotient unchanged. -/
theorem secondBarycentricRatio_const_mul {n : ℕ} (x w f : Fin (n + 1) → K)
    {c : K} (hc : c ≠ 0) (t : K) :
    secondBarycentricRatio x (fun j ↦ c * w j) f t = secondBarycentricRatio x w f t := by
  rw [secondBarycentricRatio_def, secondBarycentricRatio_def]
  have hnum : ∑ j : Fin (n + 1), (c * w j / (t - x j)) * f j =
      c * ∑ j : Fin (n + 1), (w j / (t - x j)) * f j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hden : ∑ j : Fin (n + 1), c * w j / (t - x j) =
      c * ∑ j : Fin (n + 1), w j / (t - x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hnum, hden, mul_div_mul_left _ _ hc]

/-- Denominator identity: for pairwise distinct nodes and non-nodal $t$,
$\sum_{j=0}^n \frac{w_j}{t - x_j} = (\ell(t))^{-1}$. -/
theorem sum_barycentricWeight_div_eq_inv_eval_nodal {n : ℕ} {x : Fin (n + 1) → K}
    (hx : Function.Injective x) {t : K} (ht : ∀ j : Fin (n + 1), t ≠ x j) :
    ∑ j : Fin (n + 1), barycentricWeight x j / (t - x j) =
      ((Lagrange.nodal Finset.univ x).eval t)⁻¹ := by
  have h1 : firstBarycentric x (1 : Fin (n + 1) → K) t = 1 := by
    rw [firstBarycentric_eq_lagrangeInterpolate _ ht,
      Lagrange.interpolate_one hx.injOn Finset.univ_nonempty, Polynomial.eval_one]
  rw [firstBarycentric_def] at h1
  simp only [Pi.one_apply, mul_one] at h1
  exact eq_inv_of_mul_eq_one_right h1

/-- Exact equivalence of the raw second barycentric quotient with `Lagrange.interpolate` at
every non-nodal point $t \notin \{x_0, \dots, x_n\}$ for any nonzero scalar multiple of the
true barycentric weights. -/
theorem secondBarycentricRatio_eq_lagrangeInterpolate_of_scaled {n : ℕ} {x w : Fin (n + 1) → K}
    (hx : Function.Injective x) {c : K} (hc : c ≠ 0)
    (hw : ∀ j : Fin (n + 1), w j = c * barycentricWeight x j)
    (f : Fin (n + 1) → K) {t : K} (ht : ∀ j : Fin (n + 1), t ≠ x j) :
    secondBarycentricRatio x w f t = (Lagrange.interpolate Finset.univ x f).eval t := by
  have hw_eq : w = fun j ↦ c * barycentricWeight x j := funext hw
  rw [hw_eq, secondBarycentricRatio_const_mul _ _ _ hc, secondBarycentricRatio_def,
    sum_barycentricWeight_div_eq_inv_eval_nodal hx ht, div_inv_eq_mul, mul_comm,
    ← firstBarycentric_def, firstBarycentric_eq_lagrangeInterpolate f ht]

/-- The second (true) barycentric interpolant extended across the nodes by $f_j$ at $t = x_j$. -/
noncomputable def secondBarycentric {n : ℕ} (x w f : Fin (n + 1) → K) (t : K) : K := by
  classical
  exact if h : ∃ j : Fin (n + 1), t = x j then f h.choose else secondBarycentricRatio x w f t

/-- Definitional unfolding of `secondBarycentric`. -/
theorem secondBarycentric_def {n : ℕ} (x w f : Fin (n + 1) → K) (t : K) :
    secondBarycentric x w f t = by
      classical
      exact if h : ∃ j : Fin (n + 1), t = x j then f h.choose
        else secondBarycentricRatio x w f t := by
  rfl

/-- At any node $x_j$ of an injective node family, `secondBarycentric` returns $f_j$. -/
@[simp]
theorem secondBarycentric_node {n : ℕ} {x : Fin (n + 1) → K} (hx : Function.Injective x)
    (w f : Fin (n + 1) → K) (j : Fin (n + 1)) :
    secondBarycentric x w f (x j) = f j := by
  classical
  rw [secondBarycentric_def]
  have hex : ∃ k : Fin (n + 1), x j = x k := ⟨j, rfl⟩
  simp only [hex, ↓reduceDIte]
  congr 1
  exact hx hex.choose_spec.symm

/-- Off the nodes, `secondBarycentric` reduces to `secondBarycentricRatio`. -/
theorem secondBarycentric_of_ne {n : ℕ} (x w f : Fin (n + 1) → K) {t : K}
    (ht : ∀ j : Fin (n + 1), t ≠ x j) :
    secondBarycentric x w f t = secondBarycentricRatio x w f t := by
  classical
  have hnex : ¬ ∃ j : Fin (n + 1), t = x j := fun ⟨j, hj⟩ ↦ ht j hj
  rw [secondBarycentric_def]
  simp only [hnex, ↓reduceDIte]

/-- Scale invariance of `secondBarycentric` under multiplication of weights by $c \ne 0$. -/
theorem secondBarycentric_const_mul {n : ℕ} (x w f : Fin (n + 1) → K)
    {c : K} (hc : c ≠ 0) (t : K) :
    secondBarycentric x (fun j ↦ c * w j) f t = secondBarycentric x w f t := by
  classical
  by_cases h : ∃ j : Fin (n + 1), t = x j
  · simp [secondBarycentric_def, h]
  · push Not at h
    rw [secondBarycentric_of_ne _ _ _ h, secondBarycentric_of_ne _ _ _ h,
      secondBarycentricRatio_const_mul _ _ _ hc]

/-- Exact equivalence of the second barycentric formula with `Lagrange.interpolate` at every
point $t \in K$ for any nonzero scalar multiple of the true barycentric weights. -/
theorem secondBarycentric_eq_lagrangeInterpolate_of_scaled {n : ℕ} {x w : Fin (n + 1) → K}
    (hx : Function.Injective x) {c : K} (hc : c ≠ 0)
    (hw : ∀ j : Fin (n + 1), w j = c * barycentricWeight x j)
    (f : Fin (n + 1) → K) (t : K) :
    secondBarycentric x w f t = (Lagrange.interpolate Finset.univ x f).eval t := by
  by_cases h : ∃ j : Fin (n + 1), t = x j
  · obtain ⟨j, rfl⟩ := h
    rw [secondBarycentric_node hx,
      Lagrange.eval_interpolate_at_node f hx.injOn (Finset.mem_univ j)]
  · push Not at h
    rw [secondBarycentric_of_ne _ _ _ h,
      secondBarycentricRatio_eq_lagrangeInterpolate_of_scaled hx hc hw f h]

/-- Exact equivalence of the second barycentric formula with `Lagrange.interpolate` for the
true barycentric weights at every point $t \in K$. -/
theorem secondBarycentric_eq_lagrangeInterpolate {n : ℕ} {x : Fin (n + 1) → K}
    (hx : Function.Injective x) (f : Fin (n + 1) → K) (t : K) :
    secondBarycentric x (barycentricWeight x) f t =
      (Lagrange.interpolate Finset.univ x f).eval t :=
  secondBarycentric_eq_lagrangeInterpolate_of_scaled hx one_ne_zero (fun _ ↦ (one_mul _).symm) f t

end FieldTheory

/-! ### Removable continuity at interpolation nodes over any normed field -/

section RemovableContinuity

variable {K : Type*} [NormedField K]

private lemma tendsto_finset_sum_local {ι : Type*} {s : Finset ι}
    {f : ι → K → K} {l : Filter K} {b : ι → K}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (b i))) :
    Filter.Tendsto (fun t ↦ ∑ i ∈ s, f i t) l (nhds (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Removable singularity at every node: for pairwise distinct nodes $x_j$ in a normed field $K$
and *any* nonzero weights $w_k \ne 0$, the second barycentric quotient converges to $f_j$ as
$t \to x_j$ ($t \ne x_j$). -/
theorem tendsto_secondBarycentricRatio_nhdsWithin {n : ℕ} {x w : Fin (n + 1) → K}
    (hx : Function.Injective x) (hw : ∀ k : Fin (n + 1), w k ≠ 0)
    (f : Fin (n + 1) → K) (j : Fin (n + 1)) :
    Filter.Tendsto (secondBarycentricRatio x w f) (nhdsWithin (x j) {x j}ᶜ) (nhds (f j)) := by
  let num : K → K := fun t ↦
    w j * f j + ∑ k ∈ Finset.univ.erase j, w k * ((t - x j) / (t - x k)) * f k
  let den : K → K := fun t ↦
    w j + ∑ k ∈ Finset.univ.erase j, w k * ((t - x j) / (t - x k))
  have hnum_lim : Filter.Tendsto num (nhdsWithin (x j) {x j}ᶜ) (nhds (w j * f j)) := by
    have hsum : Filter.Tendsto
        (fun t ↦ ∑ k ∈ Finset.univ.erase j, w k * ((t - x j) / (t - x k)) * f k)
        (nhdsWithin (x j) {x j}ᶜ) (nhds (∑ _k ∈ Finset.univ.erase j, (0 : K))) := by
      refine tendsto_finset_sum_local fun k hk ↦ ?_
      have hkj : x j - x k ≠ 0 := sub_ne_zero.mpr (hx.ne (Finset.ne_of_mem_erase hk).symm)
      have hdiv : Filter.Tendsto (fun t ↦ (t - x j) / (t - x k))
          (nhdsWithin (x j) {x j}ᶜ) (nhds ((x j - x j) / (x j - x k))) :=
        ((continuous_id.sub continuous_const).tendsto _ |>.mono_left nhdsWithin_le_nhds).div
          ((continuous_id.sub continuous_const).tendsto _ |>.mono_left nhdsWithin_le_nhds) hkj
      rw [sub_self, zero_div] at hdiv
      have hterm := ((tendsto_const_nhds (x := w k)).mul hdiv).mul (tendsto_const_nhds (x := f k))
      simpa using hterm
    simpa [num] using (tendsto_const_nhds (x := w j * f j)).add hsum
  have hden_lim : Filter.Tendsto den (nhdsWithin (x j) {x j}ᶜ) (nhds (w j)) := by
    have hsum : Filter.Tendsto
        (fun t ↦ ∑ k ∈ Finset.univ.erase j, w k * ((t - x j) / (t - x k)))
        (nhdsWithin (x j) {x j}ᶜ) (nhds (∑ _k ∈ Finset.univ.erase j, (0 : K))) := by
      refine tendsto_finset_sum_local fun k hk ↦ ?_
      have hkj : x j - x k ≠ 0 := sub_ne_zero.mpr (hx.ne (Finset.ne_of_mem_erase hk).symm)
      have hdiv : Filter.Tendsto (fun t ↦ (t - x j) / (t - x k))
          (nhdsWithin (x j) {x j}ᶜ) (nhds ((x j - x j) / (x j - x k))) :=
        ((continuous_id.sub continuous_const).tendsto _ |>.mono_left nhdsWithin_le_nhds).div
          ((continuous_id.sub continuous_const).tendsto _ |>.mono_left nhdsWithin_le_nhds) hkj
      rw [sub_self, zero_div] at hdiv
      simpa using tendsto_const_nhds.mul hdiv
    simpa [den] using (tendsto_const_nhds (x := w j)).add hsum
  have hquot : Filter.Tendsto (fun t ↦ num t / den t)
      (nhdsWithin (x j) {x j}ᶜ) (nhds (f j)) := by
    have h := hnum_lim.div hden_lim (hw j)
    rw [mul_div_cancel_left₀ _ (hw j)] at h
    exact h
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : t - x j ≠ 0 := sub_ne_zero.mpr ht
  rw [secondBarycentricRatio_def]
  have hnum_eq : (t - x j) * ∑ k : Fin (n + 1), (w k / (t - x k)) * f k = num t := by
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    dsimp [num]
    congr 1
    · field_simp [hne]
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hden_eq : (t - x j) * ∑ k : Fin (n + 1), w k / (t - x k) = den t := by
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    dsimp [den]
    congr 1
    · field_simp [hne]
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← hnum_eq, ← hden_eq, mul_div_mul_left _ _ hne]

/-- Over a normed field, `secondBarycentric` with any nonzero scalar multiple of the true
barycentric weights is globally continuous. -/
theorem continuous_secondBarycentric_of_scaled {n : ℕ} {x w : Fin (n + 1) → K}
    (hx : Function.Injective x) {c : K} (hc : c ≠ 0)
    (hw : ∀ j : Fin (n + 1), w j = c * barycentricWeight x j)
    (f : Fin (n + 1) → K) :
    Continuous (secondBarycentric x w f) := by
  have heq : secondBarycentric x w f =
      fun t ↦ (Lagrange.interpolate Finset.univ x f).eval t :=
    funext fun t ↦ secondBarycentric_eq_lagrangeInterpolate_of_scaled hx hc hw f t
  rw [heq]
  exact (Lagrange.interpolate Finset.univ x f).continuous

end RemovableContinuity

/-! ### Closed-form weights for equidistant nodes -/

section EquidistantNodes

/-- Equidistant nodes $x_j = a + j \frac{b - a}{n}$ ($j = 0, \dots, n$) on $[a, b]$. -/
noncomputable def equidistantNode {K : Type*} [Field K] (a b : K) (n : ℕ)
    (j : Fin (n + 1)) : K :=
  a + (j : K) * ((b - a) / (n : K))

/-- Definitional unfolding of `equidistantNode`. -/
theorem equidistantNode_def {K : Type*} [Field K] (a b : K) (n : ℕ) (j : Fin (n + 1)) :
    equidistantNode a b n j = a + (j : K) * ((b - a) / (n : K)) := by
  rfl

/-- The first equidistant node is the left endpoint $a$. -/
@[simp]
theorem equidistantNode_zero {K : Type*} [Field K] (a b : K) (n : ℕ) :
    equidistantNode a b n 0 = a := by
  simp [equidistantNode_def]

/-- For $n \ge 1$ in characteristic zero, the last equidistant node is the right endpoint $b$. -/
@[simp]
theorem equidistantNode_last {K : Type*} [Field K] [CharZero K] (a b : K) {n : ℕ} (hn : 1 ≤ n) :
    equidistantNode a b n (Fin.last n) = b := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [equidistantNode_def, Fin.val_last]
  field_simp [hn0]
  ring

/-- For $n \ge 1$ and $a \ne b$ in characteristic zero, equidistant nodes are pairwise distinct. -/
theorem injective_equidistantNode {K : Type*} [Field K] [CharZero K] {a b : K} (hab : a ≠ b)
    {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (equidistantNode a b n) := by
  intro i j hij
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstep : (b - a) / (n : K) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab.symm) hn0
  simp only [equidistantNode_def] at hij
  have hmul : (i : K) * ((b - a) / (n : K)) = (j : K) * ((b - a) / (n : K)) :=
    add_left_cancel hij
  have hcast : (i : K) = (j : K) := mul_right_cancel₀ hstep hmul
  exact Fin.ext (Nat.cast_injective hcast)

/-- Simplified scaled barycentric weights $(-1)^j \binom{n}{j}$ for equidistant nodes. -/
def equidistantWeight {K : Type*} [CommRing K] (n : ℕ) (j : Fin (n + 1)) : K :=
  (-1 : K) ^ (j : ℕ) * (Nat.choose n j : K)

/-- Definitional unfolding of `equidistantWeight`. -/
theorem equidistantWeight_def {K : Type*} [CommRing K] (n : ℕ) (j : Fin (n + 1)) :
    equidistantWeight (K := K) n j = (-1 : K) ^ (j : ℕ) * (Nat.choose n j : K) := by
  rfl

/-- Product of integer differences $\prod_{k \ne j} (j - k) = (-1)^{n - j} j! (n - j)!$. -/
private lemma prod_fin_sub_nat {K : Type*} [CommRing K] (n : ℕ) (j : Fin (n + 1)) :
    ∏ k ∈ Finset.univ.erase j, ((j : K) - (k : K)) =
      (-1 : K) ^ (n - (j : ℕ)) * ((j : ℕ).factorial : K) * ((n - (j : ℕ)).factorial : K) := by
  let sLt : Finset (Fin (n + 1)) := Finset.univ.filter (fun k ↦ k < j)
  let sGt : Finset (Fin (n + 1)) := Finset.univ.filter (fun k ↦ j < k)
  have hdisj : Disjoint sLt sGt := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [sLt, sGt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hunion : Finset.univ.erase j = sLt ∪ sGt := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, sLt, sGt,
      Finset.mem_filter, true_and]
    exact ne_iff_lt_or_gt
  rw [hunion, Finset.prod_union hdisj]
  have hleft : ∏ k ∈ sLt, ((j : K) - (k : K)) = ((j : ℕ).factorial : K) := by
    have hbij : ∏ k ∈ sLt, ((j : K) - (k : K)) =
        ∏ m ∈ Finset.range (j : ℕ), ((m + 1 : ℕ) : K) := by
      refine Finset.prod_bij (fun k _ ↦ (j : ℕ) - 1 - (k : ℕ)) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk
        simp only [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk₁ hk₂
        exact Fin.ext (by omega)
      · intro m hm
        simp only [Finset.mem_range] at hm
        refine ⟨⟨(j : ℕ) - 1 - m, by omega⟩, ?_, by simp; omega⟩
        simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        omega
      · intro k hk
        simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk
        have hnat : (j : ℕ) - 1 - (k : ℕ) + 1 = (j : ℕ) - (k : ℕ) := by omega
        rw [hnat, Nat.cast_sub (le_of_lt hk)]
    rw [hbij, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have hright : ∏ k ∈ sGt, ((j : K) - (k : K)) =
      (-1 : K) ^ (n - (j : ℕ)) * ((n - (j : ℕ)).factorial : K) := by
    have hneg : ∏ k ∈ sGt, ((j : K) - (k : K)) =
        ∏ k ∈ sGt, ((-1 : K) * ((k : K) - (j : K))) :=
      Finset.prod_congr rfl fun k _ ↦ by ring
    rw [hneg, Finset.prod_mul_distrib, Finset.prod_const]
    have hbij : ∏ k ∈ sGt, ((k : K) - (j : K)) =
        ∏ m ∈ Finset.range (n - (j : ℕ)), ((m + 1 : ℕ) : K) := by
      refine Finset.prod_bij (fun k _ ↦ (k : ℕ) - (j : ℕ) - 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [sGt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk
        simp only [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [sGt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk₁ hk₂
        exact Fin.ext (by omega)
      · intro m hm
        simp only [Finset.mem_range] at hm
        refine ⟨⟨(j : ℕ) + m + 1, by omega⟩, ?_, by simp; omega⟩
        simp only [sGt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        omega
      · intro k hk
        simp only [sGt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk
        have hnat : (k : ℕ) - (j : ℕ) - 1 + 1 = (k : ℕ) - (j : ℕ) := by omega
        rw [hnat, Nat.cast_sub (le_of_lt hk)]
    have hcard : sGt.card = n - (j : ℕ) := by
      have hcard_eq : sGt.card = (Finset.range (n - (j : ℕ))).card := by
        refine Finset.card_bij (fun k _ ↦ (k : ℕ) - (j : ℕ) - 1) ?_ ?_ ?_
        · intro k hk
          simp only [sGt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk
          simp only [Finset.mem_range]
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [sGt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk₁ hk₂
          exact Fin.ext (by omega)
        · intro m hm
          simp only [Finset.mem_range] at hm
          refine ⟨⟨(j : ℕ) + m + 1, by omega⟩, ?_, by simp; omega⟩
          simp only [sGt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
          omega
      simpa using hcard_eq
    rw [hcard, hbij, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  rw [hleft, hright]
  ring

/-- Closed-form barycentric weights for equidistant nodes on $[a, b]$ ($a \ne b$, $n \ge 1$):
$w_j = \frac{(-1)^n}{h^n n!} (-1)^j \binom{n}{j}$ where $h = (b - a)/n$. -/
theorem barycentricWeight_equidistant_closed {K : Type*} [Field K] [CharZero K]
    {a b : K} (hab : a ≠ b) {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    barycentricWeight (equidistantNode a b n) j =
      ((-1 : K) ^ n / (((b - a) / (n : K)) ^ n * (n.factorial : K))) *
        equidistantWeight n j := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hh : (b - a) / (n : K) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab.symm) hn0
  have haff : equidistantNode a b n = fun k : Fin (n + 1) ↦
      a + ((b - a) / (n : K)) * (k : K) := by
    funext k
    simp only [equidistantNode_def, mul_comm]
  rw [haff, barycentricWeight_affine (fun k : Fin (n + 1) ↦ (k : K)) a ((b - a) / (n : K)) j,
    barycentricWeight_def, prod_fin_sub_nat, equidistantWeight_def]
  have hjle : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
  have hchoose : ((Nat.choose n j : ℕ) : K) * ((j : ℕ).factorial : K) *
      ((n - (j : ℕ)).factorial : K) = (n.factorial : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjle
  have hfac_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hjfac_ne : ((j : ℕ).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnjfac_ne : ((n - (j : ℕ)).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsign : (-1 : K) ^ (n - (j : ℕ)) * (-1 : K) ^ (j : ℕ) = (-1 : K) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hjle]
  have hsign_sq : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hsign_ne : (-1 : K) ^ (n - (j : ℕ)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow_ne : ((b - a) / (n : K)) ^ n ≠ 0 := pow_ne_zero _ hh
  have hdenL : (((b - a) / (n : K)) ^ n *
      ((-1 : K) ^ (n - (j : ℕ)) * ((j : ℕ).factorial : K) *
        ((n - (j : ℕ)).factorial : K))) ≠ 0 :=
    mul_ne_zero hpow_ne (mul_ne_zero (mul_ne_zero hsign_ne hjfac_ne) hnjfac_ne)
  have hdenR : ((b - a) / (n : K)) ^ n * (n.factorial : K) ≠ 0 := mul_ne_zero hpow_ne hfac_ne
  rw [← mul_inv, inv_eq_one_div, div_mul_eq_mul_div, div_eq_div_iff hdenL hdenR]
  calc
    1 * (((b - a) / (n : K)) ^ n * (n.factorial : K))
      = ((b - a) / (n : K)) ^ n *
          (((Nat.choose n j : ℕ) : K) * ((j : ℕ).factorial : K) *
            ((n - (j : ℕ)).factorial : K)) := by rw [one_mul, hchoose]
    _ = ((b - a) / (n : K)) ^ n * ((-1 : K) ^ n * (-1 : K) ^ n) *
          (((Nat.choose n j : ℕ) : K) * ((j : ℕ).factorial : K) *
            ((n - (j : ℕ)).factorial : K)) := by rw [hsign_sq, mul_one]
    _ = ((b - a) / (n : K)) ^ n *
          ((-1 : K) ^ n * ((-1 : K) ^ (n - (j : ℕ)) * (-1 : K) ^ (j : ℕ))) *
          (((Nat.choose n j : ℕ) : K) * ((j : ℕ).factorial : K) *
            ((n - (j : ℕ)).factorial : K)) := by rw [hsign]
    _ = (-1 : K) ^ n * ((-1 : K) ^ (j : ℕ) * (Nat.choose n j : K)) *
          (((b - a) / (n : K)) ^ n *
            ((-1 : K) ^ (n - (j : ℕ)) * ((j : ℕ).factorial : K) *
              ((n - (j : ℕ)).factorial : K))) := by ring

/-- The second barycentric formula with simplified binomial weights $(-1)^j \binom{n}{j}$
reproduces the exact Lagrange interpolant on equidistant nodes. -/
theorem secondBarycentric_equidistant_eq_lagrangeInterpolate {K : Type*} [Field K] [CharZero K]
    {a b : K} (hab : a ≠ b) {n : ℕ} (hn : 1 ≤ n) (f : Fin (n + 1) → K) (t : K) :
    secondBarycentric (equidistantNode a b n) (equidistantWeight n) f t =
      (Lagrange.interpolate Finset.univ (equidistantNode a b n) f).eval t := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hh : (b - a) / (n : K) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab.symm) hn0
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  let c : K := ((-1 : K) ^ n / (((b - a) / (n : K)) ^ n * (n.factorial : K)))⁻¹
  have hc : c ≠ 0 := inv_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num))
    (mul_ne_zero (pow_ne_zero _ hh) hfac))
  refine secondBarycentric_eq_lagrangeInterpolate_of_scaled
    (injective_equidistantNode hab hn) hc ?_ f t
  intro j
  rw [barycentricWeight_equidistant_closed hab hn j]
  dsimp only [c]
  rw [← mul_assoc, inv_mul_cancel₀ (div_ne_zero (pow_ne_zero _ (by norm_num))
    (mul_ne_zero (pow_ne_zero _ hh) hfac)), one_mul]

end EquidistantNodes

/-! ### Chebyshev nodes of the first kind (zeros of $T_{n+1}$) -/

section ChebyshevFirst

/-- Chebyshev nodes of the first kind (zeros of $T_{n+1}$):
$x_j = \cos\left(\frac{(2j+1)\pi}{2(n+1)}\right)$ for $j \in \mathrm{Fin}(n+1)$. -/
noncomputable def chebyshevNodeFirst (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  Real.cos (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ)))

/-- Definitional unfolding of `chebyshevNodeFirst`. -/
theorem chebyshevNodeFirst_def (n : ℕ) (j : Fin (n + 1)) :
    chebyshevNodeFirst n j =
      Real.cos (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ))) := by
  rfl

/-- `chebyshevNodeFirst` coincides with `Polynomial.Chebyshev.chebyshevZeroNode`. -/
private lemma chebyshevNodeFirst_eq_chebyshevZeroNode (n : ℕ) :
    chebyshevNodeFirst n = Polynomial.Chebyshev.chebyshevZeroNode n := by
  funext j
  rw [chebyshevNodeFirst_def, Polynomial.Chebyshev.chebyshevZeroNode_def]

/-- Every Chebyshev first-kind node lies in $[-1, 1]$. -/
theorem chebyshevNodeFirst_mem_Icc (n : ℕ) (j : Fin (n + 1)) :
    chebyshevNodeFirst n j ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- Chebyshev first-kind nodes are strictly decreasing in the index $j$. -/
theorem strictAnti_chebyshevNodeFirst (n : ℕ) : StrictAnti (chebyshevNodeFirst n) := by
  rw [chebyshevNodeFirst_eq_chebyshevZeroNode]
  exact Polynomial.Chebyshev.strictAnti_chebyshevZeroNode n

/-- Chebyshev first-kind nodes are pairwise distinct. -/
theorem injective_chebyshevNodeFirst (n : ℕ) : Function.Injective (chebyshevNodeFirst n) :=
  (strictAnti_chebyshevNodeFirst n).injective

/-- Every Chebyshev first-kind node is a root of $T_{n+1}$. -/
@[simp]
theorem eval_T_chebyshevNodeFirst (n : ℕ) (j : Fin (n + 1)) :
    (Polynomial.Chebyshev.T ℝ ((n : ℤ) + 1)).eval (chebyshevNodeFirst n j) = 0 := by
  rw [chebyshevNodeFirst_eq_chebyshevZeroNode]
  simp [Polynomial.Chebyshev.eval_T_chebyshevZeroNode]

/-- Simplified scaled barycentric weights $(-1)^j \sin\left(\frac{(2j+1)\pi}{2(n+1)}\right)$ for
Chebyshev nodes of the first kind. -/
noncomputable def chebyshevFirstWeight (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  (-1 : ℝ) ^ (j : ℕ) * Real.sin (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ)))

/-- Definitional unfolding of `chebyshevFirstWeight`. -/
theorem chebyshevFirstWeight_def (n : ℕ) (j : Fin (n + 1)) :
    chebyshevFirstWeight n j =
      (-1 : ℝ) ^ (j : ℕ) *
        Real.sin (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ))) := by
  rfl

/-- The sine factor $\sin\left(\frac{(2j+1)\pi}{2(n+1)}\right)$ is strictly positive. -/
theorem sin_chebyshevFirst_angle_pos (n : ℕ) (j : Fin (n + 1)) :
    0 < Real.sin (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ))) := by
  refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
  · positivity
  · have hj : (j : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast j.isLt
    have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    rw [div_lt_iff₀ hden]
    nlinarith [Real.pi_pos]

/-- Simplified Chebyshev first-kind weights are nonzero. -/
theorem chebyshevFirstWeight_ne_zero (n : ℕ) (j : Fin (n + 1)) :
    chebyshevFirstWeight n j ≠ 0 := by
  rw [chebyshevFirstWeight_def]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (sin_chebyshevFirst_angle_pos n j).ne'

/-- The nodal polynomial of the Chebyshev first-kind nodes equals $2^{-n} T_{n+1}$. -/
theorem nodal_chebyshevNodeFirst (n : ℕ) :
    Lagrange.nodal Finset.univ (chebyshevNodeFirst n) =
      Polynomial.C (((2 : ℝ) ^ n)⁻¹) * Polynomial.Chebyshev.T ℝ (n + 1 : ℕ) := by
  have hT_deg : (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).degree = (n + 1 : ℕ) := by
    rw [Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]
  have hT_lc : (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).leadingCoeff = (2 : ℝ) ^ n := by
    rw [Polynomial.Chebyshev.leadingCoeff_T, Int.natAbs_natCast, Nat.add_sub_cancel]
  have h2_ne : (((2 : ℝ) ^ n)⁻¹ : ℝ) ≠ 0 := inv_ne_zero (pow_ne_zero n two_ne_zero)
  have hR_deg :
      (Polynomial.C (((2 : ℝ) ^ n)⁻¹) * Polynomial.Chebyshev.T ℝ (n + 1 : ℕ)).degree =
        (n + 1 : ℕ) := by
    rw [Polynomial.degree_C_mul h2_ne]
    exact hT_deg
  have hR_lc :
      (Polynomial.C (((2 : ℝ) ^ n)⁻¹) * Polynomial.Chebyshev.T ℝ (n + 1 : ℕ)).leadingCoeff =
        1 := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hT_lc,
      inv_mul_cancel₀ (pow_ne_zero n two_ne_zero)]
  refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ
    (injective_chebyshevNodeFirst n).injOn ?_ ?_ ?_ ?_
  · simp [Lagrange.degree_nodal]
  · rw [Lagrange.degree_nodal, hR_deg]
    simp
  · rw [Lagrange.nodal_monic.leadingCoeff, hR_lc]
  · intro j _
    rw [Lagrange.eval_nodal_at_node (Finset.mem_univ j), Polynomial.eval_mul]
    simp [eval_T_chebyshevNodeFirst]

/-- Closed-form barycentric weights for Chebyshev nodes of the first kind:
$w_j = \frac{2^n}{n + 1} (-1)^j \sin\left(\frac{(2j+1)\pi}{2(n+1)}\right)$ for all
$n \in \mathbb{N}$ and $j \in \mathrm{Fin}(n+1)$. -/
theorem barycentricWeight_chebyshevFirst_closed (n : ℕ) (j : Fin (n + 1)) :
    barycentricWeight (chebyshevNodeFirst n) j =
      ((2 : ℝ) ^ n / ((n : ℝ) + 1)) * chebyshevFirstWeight n j := by
  let θ : ℝ := ((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ))
  have hsin_pos : 0 < Real.sin θ := sin_chebyshevFirst_angle_pos n j
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  have hderiv :
      (Lagrange.nodal Finset.univ (chebyshevNodeFirst n)).derivative.eval
          (chebyshevNodeFirst n j) =
        ((2 : ℝ) ^ n)⁻¹ * (((n : ℝ) + 1) * (-1 : ℝ) ^ (j : ℕ) / Real.sin θ) := by
    rw [nodal_chebyshevNodeFirst, Polynomial.derivative_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C]
    congr 1
    have hT' : (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).derivative =
        ((n + 1 : ℕ) : ℝ[X]) * Polynomial.Chebyshev.U ℝ (n : ℤ) := by
      have h := Polynomial.Chebyshev.T_derivative_eq_U (R := ℝ) ((n + 1 : ℕ) : ℤ)
      simpa using h
    rw [hT', Polynomial.eval_mul, Polynomial.eval_natCast, chebyshevNodeFirst_def]
    have hU : (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (Real.cos θ) * Real.sin θ =
        Real.sin ((((n : ℤ) : ℝ) + 1) * θ) := Polynomial.Chebyshev.U_real_cos θ (n : ℤ)
    have hangle : ((((n : ℤ) : ℝ) + 1) * θ) = (j : ℕ) * Real.pi + Real.pi / 2 := by
      dsimp only [θ]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hn1]
    have hsin_mul : Real.sin ((((n : ℤ) : ℝ) + 1) * θ) = (-1 : ℝ) ^ (j : ℕ) := by
      rw [hangle, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    have hUeval : (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (Real.cos θ) =
        (-1 : ℝ) ^ (j : ℕ) / Real.sin θ := by
      rw [eq_div_iff hsin_ne, hU, hsin_mul]
    rw [hUeval]
    push_cast
    ring
  rw [barycentricWeight_eq_inv_eval_derivative_nodal, hderiv, chebyshevFirstWeight_def]
  have hsign_sq : (-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (j : ℕ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hsign_ne : (-1 : ℝ) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  dsimp only [θ]
  field_simp [h2_ne, hn1, hsin_ne, hsign_ne]
  rw [sq, hsign_sq, one_mul]

/-- The second barycentric formula with simplified weights
$(-1)^j \sin\left(\frac{(2j+1)\pi}{2(n+1)}\right)$ reproduces the exact Lagrange interpolant on
Chebyshev first-kind nodes. -/
theorem secondBarycentric_chebyshevFirst_eq_lagrangeInterpolate (n : ℕ)
    (f : Fin (n + 1) → ℝ) (t : ℝ) :
    secondBarycentric (chebyshevNodeFirst n) (chebyshevFirstWeight n) f t =
      (Lagrange.interpolate Finset.univ (chebyshevNodeFirst n) f).eval t := by
  have hc : (((2 : ℝ) ^ n / ((n : ℝ) + 1))⁻¹) ≠ 0 := by positivity
  refine secondBarycentric_eq_lagrangeInterpolate_of_scaled
    (injective_chebyshevNodeFirst n) hc ?_ f t
  intro j
  rw [barycentricWeight_chebyshevFirst_closed n j, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

end ChebyshevFirst

/-! ### Chebyshev nodes of the second kind (extrema of $T_n$, Salzer weights) -/

section ChebyshevSecond

/-- Chebyshev nodes of the second kind (Chebyshev--Lobatto / Clenshaw--Curtis nodes):
$x_j = \cos(j\pi / n)$ for $j \in \mathrm{Fin}(n+1)$. -/
noncomputable def chebyshevNodeSecond (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  Real.cos ((j : ℝ) * Real.pi / (n : ℝ))

/-- Definitional unfolding of `chebyshevNodeSecond`. -/
theorem chebyshevNodeSecond_def (n : ℕ) (j : Fin (n + 1)) :
    chebyshevNodeSecond n j = Real.cos ((j : ℝ) * Real.pi / (n : ℝ)) := by
  rfl

/-- `chebyshevNodeSecond` coincides with `Polynomial.Chebyshev.clenshawCurtisNode`. -/
private lemma chebyshevNodeSecond_eq_clenshawCurtisNode (n : ℕ) :
    chebyshevNodeSecond n = Polynomial.Chebyshev.clenshawCurtisNode n := by
  funext j
  rw [chebyshevNodeSecond_def, Polynomial.Chebyshev.clenshawCurtisNode_eq_cos]

/-- Every Chebyshev second-kind node lies in $[-1, 1]$. -/
theorem chebyshevNodeSecond_mem_Icc (n : ℕ) (j : Fin (n + 1)) :
    chebyshevNodeSecond n j ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- The first Chebyshev second-kind node is $1$. -/
@[simp]
theorem chebyshevNodeSecond_zero (n : ℕ) : chebyshevNodeSecond n 0 = 1 := by
  simp [chebyshevNodeSecond_def]

/-- For $n \ge 1$, the last Chebyshev second-kind node is $-1$. -/
@[simp]
theorem chebyshevNodeSecond_last {n : ℕ} (hn : 1 ≤ n) :
    chebyshevNodeSecond n (Fin.last n) = -1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [chebyshevNodeSecond_def, Fin.val_last, mul_div_cancel_left₀ _ hn0, Real.cos_pi]

/-- Antisymmetry of Chebyshev second-kind nodes: $x_{n - j} = -x_j$ for $n \ge 1$. -/
theorem chebyshevNodeSecond_rev {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    chebyshevNodeSecond n j.rev = -chebyshevNodeSecond n j := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hjle : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
  have hrev : (j.rev : ℕ) = n - (j : ℕ) := by simp [Fin.val_rev]
  rw [chebyshevNodeSecond_def, chebyshevNodeSecond_def, hrev, Nat.cast_sub hjle]
  have harg : ((n : ℝ) - (j : ℝ)) * Real.pi / (n : ℝ) =
      Real.pi - (j : ℝ) * Real.pi / (n : ℝ) := by
    field_simp [hn0]
  rw [harg, Real.cos_pi_sub]

/-- Chebyshev second-kind nodes are strictly decreasing in $j$. -/
theorem strictAnti_chebyshevNodeSecond (n : ℕ) : StrictAnti (chebyshevNodeSecond n) := by
  rw [chebyshevNodeSecond_eq_clenshawCurtisNode]
  exact Polynomial.Chebyshev.strictAnti_clenshawCurtisNode n

/-- Chebyshev second-kind nodes are pairwise distinct. -/
theorem injective_chebyshevNodeSecond (n : ℕ) : Function.Injective (chebyshevNodeSecond n) :=
  (strictAnti_chebyshevNodeSecond n).injective

/-- Evaluation of $T_n$ at the Chebyshev second-kind nodes: $T_n(x_j) = (-1)^j$ for $n \ge 1$. -/
theorem eval_T_chebyshevNodeSecond {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    (Polynomial.Chebyshev.T ℝ n).eval (chebyshevNodeSecond n j) = (-1 : ℝ) ^ (j : ℕ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [chebyshevNodeSecond_def, Polynomial.Chebyshev.T_real_cos]
  have harg : (n : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)) = (j : ℕ) * Real.pi := by
    field_simp [hn0]
  push_cast
  rw [harg, Real.cos_nat_mul_pi]

/-- Trapezoidal endpoint weight $\delta_j^{(n)} = 1/2$ for $j \in \{0, n\}$ and $1$ for
$0 < j < n$. -/
noncomputable def chebyshevEndpointWeight (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  if (j : ℕ) = 0 ∨ (j : ℕ) = n then (1 / 2 : ℝ) else 1

/-- Definitional unfolding of `chebyshevEndpointWeight`. -/
theorem chebyshevEndpointWeight_def (n : ℕ) (j : Fin (n + 1)) :
    chebyshevEndpointWeight n j =
      if (j : ℕ) = 0 ∨ (j : ℕ) = n then (1 / 2 : ℝ) else 1 := by
  rfl

/-- `chebyshevEndpointWeight` is strictly positive. -/
theorem chebyshevEndpointWeight_pos (n : ℕ) (j : Fin (n + 1)) :
    0 < chebyshevEndpointWeight n j := by
  rw [chebyshevEndpointWeight_def]
  split_ifs <;> norm_num

/-- `chebyshevEndpointWeight` is at most $1$. -/
theorem chebyshevEndpointWeight_le_one (n : ℕ) (j : Fin (n + 1)) :
    chebyshevEndpointWeight n j ≤ 1 := by
  rw [chebyshevEndpointWeight_def]
  split_ifs <;> norm_num

/-- Symmetry of the trapezoidal endpoint weight: $\delta_{n-j}^{(n)} = \delta_j^{(n)}$. -/
theorem chebyshevEndpointWeight_rev (n : ℕ) (j : Fin (n + 1)) :
    chebyshevEndpointWeight n j.rev = chebyshevEndpointWeight n j := by
  rw [chebyshevEndpointWeight_def, chebyshevEndpointWeight_def]
  have hj : (j.rev : ℕ) = n - (j : ℕ) := by simp [Fin.val_rev]
  have hle : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
  have hiff : ((j.rev : ℕ) = 0 ∨ (j.rev : ℕ) = n) ↔ ((j : ℕ) = 0 ∨ (j : ℕ) = n) := by
    rw [hj]; omega
  simp only [hiff]

/-- Salzer's simplified barycentric weights $(-1)^j \delta_j^{(n)}$ for Chebyshev nodes of the
second kind. -/
noncomputable def chebyshevSecondWeight (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  (-1 : ℝ) ^ (j : ℕ) * chebyshevEndpointWeight n j

/-- Definitional unfolding of `chebyshevSecondWeight`. -/
theorem chebyshevSecondWeight_def (n : ℕ) (j : Fin (n + 1)) :
    chebyshevSecondWeight n j = (-1 : ℝ) ^ (j : ℕ) * chebyshevEndpointWeight n j := by
  rfl

/-- Salzer's simplified weights are nonzero. -/
theorem chebyshevSecondWeight_ne_zero (n : ℕ) (j : Fin (n + 1)) :
    chebyshevSecondWeight n j ≠ 0 := by
  rw [chebyshevSecondWeight_def]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (chebyshevEndpointWeight_pos n j).ne'

/-- **Salzer's formula**: for every $n \ge 1$ and $j \in \mathrm{Fin}(n+1)$, the true barycentric
weight of the Chebyshev second-kind node $\cos(j\pi/n)$ is
$w_j = \frac{2^{n-1}}{n} (-1)^j \delta_j^{(n)}$. -/
theorem barycentricWeight_chebyshevSecond_salzer {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    barycentricWeight (chebyshevNodeSecond n) j =
      ((2 : ℝ) ^ (n - 1) / (n : ℝ)) * chebyshevSecondWeight n j := by
  have h := Polynomial.Chebyshev.barycentricWeight_clenshawCurtisNode hn j
  rw [Lagrange.barycentricWeight_def,
    Polynomial.Chebyshev.clenshawCurtisBarycentricWeight_def] at h
  rw [barycentricWeight_def, chebyshevNodeSecond_eq_clenshawCurtisNode, h,
    chebyshevSecondWeight_def, chebyshevEndpointWeight_def]

/-- The second barycentric formula with Salzer's weights $(-1)^j \delta_j^{(n)}$ reproduces the
exact Lagrange interpolant on Chebyshev second-kind nodes. -/
theorem secondBarycentric_chebyshevSecond_eq_lagrangeInterpolate {n : ℕ} (hn : 1 ≤ n)
    (f : Fin (n + 1) → ℝ) (t : ℝ) :
    secondBarycentric (chebyshevNodeSecond n) (chebyshevSecondWeight n) f t =
      (Lagrange.interpolate Finset.univ (chebyshevNodeSecond n) f).eval t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc : (((2 : ℝ) ^ (n - 1) / (n : ℝ))⁻¹) ≠ 0 := by positivity
  refine secondBarycentric_eq_lagrangeInterpolate_of_scaled
    (injective_chebyshevNodeSecond n) hc ?_ f t
  intro j
  rw [barycentricWeight_chebyshevSecond_salzer hn j, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

end ChebyshevSecond

/-! ### Non-degenerate concrete witnesses -/

section Witnesses

/-- Concrete witness ($n = 2$, equidistant nodes $\{0, 1, 2\}$): closed-form binomial weights
equal $(1, -2, 1)$ and the second barycentric formula reproduces $x^2$ at $x = 1/2$. -/
theorem equidistant_two_witness :
    equidistantWeight (K := ℝ) 2 0 = 1 ∧
      equidistantWeight (K := ℝ) 2 1 = -2 ∧
      equidistantWeight (K := ℝ) 2 2 = 1 ∧
      secondBarycentric (equidistantNode (0 : ℝ) 2 2) (equidistantWeight 2)
        (fun j ↦ (equidistantNode (0 : ℝ) 2 2 j) ^ 2) (1 / 2) = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [equidistantWeight_def]
  · simp [equidistantWeight_def]
  · simp [equidistantWeight_def]
  · rw [secondBarycentric_equidistant_eq_lagrangeInterpolate (by norm_num) (by omega)]
    have hpoly : (Polynomial.X : ℝ[X]) ^ 2 =
        Lagrange.interpolate Finset.univ (equidistantNode (0 : ℝ) 2 2)
          (fun j ↦ (equidistantNode (0 : ℝ) 2 2 j) ^ 2) := by
      refine Lagrange.eq_interpolate_of_eval_eq (fun j ↦ (equidistantNode (0 : ℝ) 2 2 j) ^ 2)
        (injective_equidistantNode (by norm_num) (by omega)).injOn ?_ ?_
      · simp; norm_num
      · intro j _; simp
    rw [← hpoly]
    norm_num

/-- Concrete witness ($n = 2$, Chebyshev first-kind nodes): closed-form weights at $j = 1$ give
$w_1 = -4/3$ and the second barycentric formula reproduces $x^2$ at $x = 1/3$. -/
theorem chebyshevFirst_two_witness :
    barycentricWeight (chebyshevNodeFirst 2) 1 = -(4 / 3 : ℝ) ∧
      secondBarycentric (chebyshevNodeFirst 2) (chebyshevFirstWeight 2)
        (fun j ↦ (chebyshevNodeFirst 2 j) ^ 2) (1 / 3) = 1 / 9 := by
  constructor
  · rw [barycentricWeight_chebyshevFirst_closed, chebyshevFirstWeight_def]
    have hangle : ((2 * ((1 : Fin 3) : ℕ) + 1 : ℝ) * Real.pi) / (2 * ((2 : ℕ) + 1 : ℝ)) =
        Real.pi / 2 := by
      norm_num; ring
    rw [hangle, Real.sin_pi_div_two]
    norm_num
  · rw [secondBarycentric_chebyshevFirst_eq_lagrangeInterpolate]
    have hpoly : (Polynomial.X : ℝ[X]) ^ 2 =
        Lagrange.interpolate Finset.univ (chebyshevNodeFirst 2)
          (fun j ↦ (chebyshevNodeFirst 2 j) ^ 2) := by
      refine Lagrange.eq_interpolate_of_eval_eq (fun j ↦ (chebyshevNodeFirst 2 j) ^ 2)
        (injective_chebyshevNodeFirst 2).injOn ?_ ?_
      · simp; norm_num
      · intro j _; simp
    rw [← hpoly]
    norm_num

/-- Concrete witness ($n = 2$, Chebyshev second-kind nodes $\{1, 0, -1\}$): Salzer weights equal
$(1/2, -1, 1/2)$ and the second barycentric formula reproduces $x^2$ at $x = 1/2$. -/
theorem chebyshevSecond_two_witness :
    barycentricWeight (chebyshevNodeSecond 2) 0 = (1 / 2 : ℝ) ∧
      barycentricWeight (chebyshevNodeSecond 2) 1 = -1 ∧
      barycentricWeight (chebyshevNodeSecond 2) 2 = (1 / 2 : ℝ) ∧
      secondBarycentric (chebyshevNodeSecond 2) (chebyshevSecondWeight 2)
        (fun j ↦ (chebyshevNodeSecond 2 j) ^ 2) (1 / 2) = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [barycentricWeight_chebyshevSecond_salzer (by omega), chebyshevSecondWeight_def,
      chebyshevEndpointWeight_def]
    norm_num
  · rw [barycentricWeight_chebyshevSecond_salzer (by omega), chebyshevSecondWeight_def,
      chebyshevEndpointWeight_def]
    norm_num
  · rw [barycentricWeight_chebyshevSecond_salzer (by omega), chebyshevSecondWeight_def,
      chebyshevEndpointWeight_def]
    norm_num
  · rw [secondBarycentric_chebyshevSecond_eq_lagrangeInterpolate (by omega)]
    have hpoly : (Polynomial.X : ℝ[X]) ^ 2 =
        Lagrange.interpolate Finset.univ (chebyshevNodeSecond 2)
          (fun j ↦ (chebyshevNodeSecond 2 j) ^ 2) := by
      refine Lagrange.eq_interpolate_of_eval_eq (fun j ↦ (chebyshevNodeSecond 2 j) ^ 2)
        (injective_chebyshevNodeSecond 2).injOn ?_ ?_
      · simp; norm_num
      · intro j _; simp
    rw [← hpoly]
    norm_num

end Witnesses

end NumericalAnalysis.BarycentricChebyshev

end
