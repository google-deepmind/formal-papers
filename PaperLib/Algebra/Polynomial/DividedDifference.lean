module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Divided Differences, Vandermonde Cofactors, and Serre Polynomiality

This module develops iterated forward differences, Lagrange divided differences and their
identification with top Lagrange interpolation coefficients, Rolle's theorem for divided
differences, Vandermonde cofactor factorizations, Vandermonde integer denominator clearing, and
Serre-type integer-valued polynomiality and derivative-vanishing criteria.

## Main declarations

* `Lagrange.dividedDiff`, `Lagrange.dividedDiff_eq_coeff_interpolate`: Lagrange divided difference
  of a function at a node tuple and its identification with the `(m - 1)`-st coefficient of
  `Lagrange.interpolate` when the nodes are pairwise distinct.
* `Lagrange.vandermondeProd`, `Lagrange.vandermondeProd_eq_det_vandermonde`,
  `Lagrange.vandermondeCofactor`: Vandermonde product, its bridge to `Matrix.vandermonde`, and
  the signed Vandermonde cofactor at a distinguished node index.
* `Lagrange.exists_polynomial_eval_eq_of_fwdDiff_iter_eq_zero`,
  `Lagrange.exists_fwdDiff_iter_eq_iteratedDeriv`,
  `Lagrange.eventually_fwdDiff_iter_int_eq_zero`,
  `Lagrange.exists_polynomial_eventually_eval_eq`: polynomial interpolation of sequences with
  vanishing iterated forward differences, the mean-value identity for iterated forward differences,
  and Serre's polynomiality criterion for integer-valued $C^{k+1}$ functions.
* `Lagrange.exists_iteratedDeriv_eq_zero_of_strictMono_eq_zero`,
  `Lagrange.exists_iteratedDeriv_eq_factorial_mul_dividedDiff`,
  `Lagrange.vandermondeProd_eq_vandermondeCofactor_mul`,
  `Lagrange.vandermondeProd_mul_dividedDiff_eq_sum`,
  `Lagrange.abs_vandermondeProd_le_pow`,
  `Lagrange.dividedDiff_eq_zero_of_iteratedDeriv_lt`,
  `Lagrange.exists_iteratedDeriv_eq_zero_of_iteratedDeriv_lt`: discrete iterated Rolle's theorem,
  Rolle's theorem for divided differences, Vandermonde cofactor factorization and denominator
  clearing, and vanishing of divided differences under archimedean derivative bounds.

## References

* Amir Kalev, Itay Hen, *Quantum Algorithm for Simulating Hamiltonian Dynamics with an
  Off-diagonal Series Expansion*, arXiv:2006.02539 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Lagrange

section ForwardDifferencePolynomiality

open Finset Filter Set
open scoped Topology

/-- Compatibility of iterated unit-step forward differences with restriction along `Nat.cast`. -/
theorem fwdDiff_iter_comp_natCast {R G : Type*} [AddCommMonoidWithOne R] [AddCommGroup G]
    (g : R → G) (j n : ℕ) :
    (fwdDiff 1)^[j] (fun m : ℕ ↦ g ↑m) n = (fwdDiff 1)^[j] g ↑n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, fwdDiff,
      ih (n + 1), ih n, Nat.cast_add, Nat.cast_one]

/-- If `d : ℕ → G` vanishes at `N₀` and satisfies `fwdDiff 1 d r = 0` for all `r ≥ N₀`, then
`d r = 0` for all `r ≥ N₀`. -/
theorem eq_zero_of_fwdDiff_eq_zero {G : Type*} [AddCommGroup G] {N₀ : ℕ} {d : ℕ → G}
    (h0 : d N₀ = 0) (h1 : ∀ r ≥ N₀, fwdDiff 1 d r = 0) : ∀ r ≥ N₀, d r = 0 := by
  intro r hr
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    have hstep := h1 (N₀ + t) (Nat.le_add_right N₀ t)
    rw [fwdDiff, sub_eq_zero] at hstep
    rw [← add_assoc, hstep, ih (Nat.le_add_right N₀ t)]

/-- If `d : ℕ → G` vanishes at `N₀, ..., N₀ + j` and satisfies `(fwdDiff 1)^[j + 1] d r = 0` for
all `r ≥ N₀`, then `d r = 0` for all `r ≥ N₀`. -/
theorem eq_zero_of_fwdDiff_iter_eq_zero {G : Type*} [AddCommGroup G] {N₀ : ℕ} :
    ∀ (j : ℕ) {d : ℕ → G}, (∀ i ≤ j, d (N₀ + i) = 0) →
      (∀ r ≥ N₀, (fwdDiff 1)^[j + 1] d r = 0) → ∀ r ≥ N₀, d r = 0 := by
  intro j
  induction j with
  | zero =>
    intro d h0 h1
    exact eq_zero_of_fwdDiff_eq_zero (by simpa using h0 0 le_rfl) (by simpa using h1)
  | succ j ih =>
    intro d h0 h1
    have hfd_zero : ∀ i ≤ j, fwdDiff 1 d (N₀ + i) = 0 := fun i hi ↦ by
      rw [fwdDiff, add_assoc, h0 (i + 1) (Nat.add_le_add_right hi 1),
        h0 i (hi.trans (Nat.le_succ j)), sub_self]
    have hfd_iter : ∀ r ≥ N₀, (fwdDiff 1)^[j + 1] (fwdDiff 1 d) r = 0 := fun r hr ↦ by
      rw [← Function.iterate_succ_apply]
      exact h1 r hr
    exact eq_zero_of_fwdDiff_eq_zero (by simpa using h0 0 (Nat.zero_le _)) (ih hfd_zero hfd_iter)

/-- If `(fwdDiff 1)^[k + 1] m n = 0` for all `n ≥ N₀` over a characteristic-zero field `F`, then
there exists a polynomial `Q : F[X]` of degree at most `k` with `Q.eval n = m n` for `n ≥ N₀`. -/
theorem exists_polynomial_eval_eq_of_fwdDiff_iter_eq_zero {F : Type*} [Field F] [CharZero F]
    {m : ℕ → F} {k N₀ : ℕ} (hk : ∀ n ≥ N₀, (fwdDiff 1)^[k + 1] m n = 0) :
    ∃ Q : Polynomial F, Q.natDegree ≤ k ∧ ∀ n ≥ N₀, Q.eval (n : F) = m n := by
  classical
  let s : Finset ℕ := Finset.range (k + 1)
  let v : ℕ → F := fun i ↦ ((N₀ + i : ℕ) : F)
  have hvs : Set.InjOn v s := fun i _ j _ hij ↦ Nat.add_left_cancel (Nat.cast_injective hij)
  let Q : Polynomial F := interpolate s v (fun i ↦ m (N₀ + i))
  have hQdeg_lt : Q.degree < ↑(#s) := degree_interpolate_lt _ hvs
  have hQdeg : Q.natDegree ≤ k := by
    rcases eq_or_ne Q 0 with hQ0 | hQ0
    · rw [hQ0]; simp
    · rw [Polynomial.degree_eq_natDegree hQ0, Finset.card_range, Nat.cast_lt] at hQdeg_lt
      exact Nat.le_of_lt_succ hQdeg_lt
  refine ⟨Q, hQdeg, fun n hn ↦ ?_⟩
  have hd_zero : ∀ i ≤ k, (m (N₀ + i) - Q.eval ((N₀ + i : ℕ) : F)) = 0 := fun i hi ↦ by
    rw [eval_interpolate_at_node _ hvs (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)), sub_self]
  have hQ_fwd : ∀ r : ℕ, (fwdDiff 1)^[k + 1] (fun r : ℕ ↦ Q.eval (r : F)) r = 0 := fun r ↦ by
    rw [fwdDiff_iter_comp_natCast Q.eval (k + 1) r,
      Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le hQdeg), Pi.zero_apply]
  have hd_iter : ∀ r ≥ N₀, (fwdDiff 1)^[k + 1] (fun t : ℕ ↦ m t - Q.eval (t : F)) r = 0 := by
    intro r hr
    have hsub : (fun t : ℕ ↦ m t - Q.eval (t : F)) =
        m + (-1 : ℤ) • (fun t : ℕ ↦ Q.eval (t : F)) := by ext t; simp [sub_eq_add_neg]
    rw [hsub, fwdDiff_iter_add, fwdDiff_iter_const_smul, Pi.add_apply, Pi.smul_apply,
      hk r hr, hQ_fwd r, smul_zero, add_zero]
  exact (sub_eq_zero.mp (eq_zero_of_fwdDiff_iter_eq_zero k hd_zero hd_iter n hn)).symm

/-- Iterated unit-step forward differences commute with differentiation on differentiable real
functions. -/
theorem hasDerivAt_fwdDiff_iter {g : ℝ → ℝ} (hg : Differentiable ℝ g) (m : ℕ) (t : ℝ) :
    HasDerivAt ((fwdDiff 1)^[m] g) ((fwdDiff 1)^[m] (deriv g) t) t := by
  induction m generalizing t with
  | zero => exact (hg t).hasDerivAt
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ((ih (t + 1)).comp_add_const t 1).sub (ih t)

/-- Mean-value identity for iterated forward differences: if `θ : ℝ → ℝ` is of class $C^{k+1}$,
then for every `x : ℝ` there exists `ξ ∈ [x, x + k + 1]` such that
`(fwdDiff 1)^[k + 1] θ x = iteratedDeriv (k + 1) θ ξ`. -/
theorem exists_fwdDiff_iter_eq_iteratedDeriv {θ : ℝ → ℝ} {k : ℕ}
    (hθ : ContDiff ℝ (k + 1 : ℕ) θ) (x : ℝ) :
    ∃ ξ ∈ Icc x (x + (k + 1 : ℝ)), (fwdDiff 1)^[k + 1] θ x = iteratedDeriv (k + 1) θ ξ := by
  have h_aux : ∀ (m : ℕ) {g : ℝ → ℝ}, (∀ j ≤ m, Differentiable ℝ (iteratedDeriv j g)) →
      ∀ t : ℝ, ∃ ξ ∈ Icc t (t + (m + 1 : ℝ)),
        (fwdDiff 1)^[m + 1] g t = iteratedDeriv (m + 1) g ξ := by
    intro m; induction m with
    | zero =>
      intro g hg t; have hdiff : Differentiable ℝ g := by simpa using hg 0 le_rfl
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g (lt_add_one t)
        hdiff.continuous.continuousOn hdiff.differentiableOn
      refine ⟨ξ, by rw [Nat.cast_zero, zero_add]; exact Ioo_subset_Icc_self hξ, ?_⟩
      rw [Function.iterate_one, fwdDiff, iteratedDeriv_one, hslope, add_sub_cancel_left, div_one]
    | succ m ih =>
      intro g hg t; have hdiff0 : Differentiable ℝ g := by simpa using hg 0 (Nat.zero_le _)
      have hfm : Differentiable ℝ ((fwdDiff 1)^[m + 1] g) :=
        fun s ↦ (hasDerivAt_fwdDiff_iter hdiff0 (m + 1) s).differentiableAt
      obtain ⟨η, hη, hslope⟩ := exists_deriv_eq_slope ((fwdDiff 1)^[m + 1] g) (lt_add_one t)
        hfm.continuous.continuousOn hfm.differentiableOn
      rw [add_sub_cancel_left, div_one] at hslope
      have hstep : (fwdDiff 1)^[m + 2] g t = (fwdDiff 1)^[m + 1] (deriv g) η := by
        rw [Function.iterate_succ_apply' (fwdDiff 1) (m + 1) g, fwdDiff, ← hslope,
          (hasDerivAt_fwdDiff_iter hdiff0 (m + 1) η).deriv]
      have hg' : ∀ j ≤ m, Differentiable ℝ (iteratedDeriv j (deriv g)) := fun j hj ↦ by
        rw [← iteratedDeriv_succ']; exact hg (j + 1) (Nat.add_le_add_right hj 1)
      obtain ⟨ξ, hξ, hξ_eq⟩ := ih hg' η
      refine ⟨ξ, ⟨hη.1.le.trans hξ.1, ?_⟩, by rw [hstep, hξ_eq, ← iteratedDeriv_succ']⟩
      calc ξ ≤ η + (m + 1 : ℝ) := hξ.2
        _ ≤ (t + 1) + (m + 1 : ℝ) := by linarith [hη.2]
        _ = t + ((m + 1 : ℕ) + 1 : ℝ) := by push_cast; ring
  exact h_aux k
    (fun j hj ↦ hθ.differentiable_iteratedDeriv j (by exact_mod_cast Nat.lt_succ_of_le hj)) x

/-- If `θ : ℝ → ℝ` is $C^{k+1}$ with `iteratedDeriv (k + 1) θ x → 0` as `x → ∞` and
`θ n = m n` (`m : ℕ → ℤ`) for `n ≥ N₀`, then `(fwdDiff 1)^[k + 1] m n = 0` for all sufficiently
large `n`. -/
theorem eventually_fwdDiff_iter_int_eq_zero {θ : ℝ → ℝ} {m : ℕ → ℤ} {k N₀ : ℕ}
    (hθ : ContDiff ℝ (k + 1 : ℕ) θ) (htend : Tendsto (iteratedDeriv (k + 1) θ) atTop (𝓝 0))
    (hm : ∀ n ≥ N₀, θ n = m n) :
    ∃ N₁ ≥ N₀, ∀ n ≥ N₁, (fwdDiff 1)^[k + 1] (fun r : ℕ ↦ (m r : ℝ)) n = 0 := by
  rw [Metric.tendsto_atTop] at htend; obtain ⟨B, hB⟩ := htend (1 / 2 : ℝ) (by norm_num)
  refine ⟨max N₀ ⌈B⌉₊, le_max_left N₀ ⌈B⌉₊, fun n hn ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left N₀ ⌈B⌉₊).trans hn
  have hnB : B ≤ (n : ℝ) :=
    (Nat.le_ceil B).trans (by exact_mod_cast (le_max_right N₀ ⌈B⌉₊).trans hn)
  have heq_shift : (fwdDiff 1)^[k + 1] (fun r : ℕ ↦ (m r : ℝ)) n =
      (fwdDiff 1)^[k + 1] θ (n : ℝ) := by
    rw [← fwdDiff_iter_comp_natCast θ (k + 1) n, fwdDiff_iter_eq_sum_shift,
      fwdDiff_iter_eq_sum_shift]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hm (n + j • 1) (hn0.trans (Nat.le_add_right n _))]
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_fwdDiff_iter_eq_iteratedDeriv hθ (n : ℝ)
  have hdist := hB ξ (hnB.trans hξ.1); rw [Real.dist_eq, sub_zero] at hdist
  have hint : (fwdDiff 1)^[k + 1] (fun r : ℕ ↦ (m r : ℝ)) n =
      (((fwdDiff 1)^[k + 1] m n : ℤ) : ℝ) := by
    rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]; simp [zsmul_eq_mul]
  have habs : |(((fwdDiff 1)^[k + 1] m n : ℤ) : ℝ)| < 1 := by
    rw [← hint, heq_shift, hξ_eq]; linarith
  have hz : (fwdDiff 1)^[k + 1] m n = 0 := by
    exact_mod_cast Int.abs_lt_one_iff.mp (by exact_mod_cast habs)
  rw [hint, hz, Int.cast_zero]

/-- If `θ : ℝ → ℝ` is $C^{k+1}$ with `iteratedDeriv (k + 1) θ x → 0` as `x → ∞` and
`θ n = m n` (`m : ℕ → ℤ`) for `n ≥ N₀`, then there exist `N₁ ≥ N₀` and `Q : ℝ[X]` of degree at
most `k` with `Q.eval n = m n` for all `n ≥ N₁`. -/
theorem exists_polynomial_eventually_eval_eq {θ : ℝ → ℝ} {m : ℕ → ℤ} {k N₀ : ℕ}
    (hθ : ContDiff ℝ (k + 1 : ℕ) θ) (htend : Tendsto (iteratedDeriv (k + 1) θ) atTop (𝓝 0))
    (hm : ∀ n ≥ N₀, θ n = m n) :
    ∃ (N₁ : ℕ) (Q : Polynomial ℝ), N₀ ≤ N₁ ∧ Q.natDegree ≤ k ∧
      ∀ n ≥ N₁, Q.eval (n : ℝ) = m n := by
  obtain ⟨N₁, hN₁, hfd⟩ := eventually_fwdDiff_iter_int_eq_zero hθ htend hm
  obtain ⟨Q, hQdeg, hQeval⟩ := exists_polynomial_eval_eq_of_fwdDiff_iter_eq_zero hfd
  exact ⟨N₁, Q, hN₁, hQdeg, hQeval⟩

end ForwardDifferencePolynomiality

section VandermondeDividedDifference

open Finset Polynomial Set

/-- The Lagrange divided difference of `f : F → F` at the `m`-tuple of nodes `x : Fin m → F`.
Outside injective node tuples, repeated-node factors `(x i - x j)⁻¹` are totalized via `0⁻¹ = 0`
in `Field`. -/
noncomputable def dividedDiff {F : Type*} [Field F] {m : ℕ} (x : Fin m → F) (f : F → F) : F :=
  ∑ i : Fin m, f (x i) * ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹

/-- Unapplied unfolding equation for `Lagrange.dividedDiff`. -/
theorem dividedDiff_def {F : Type*} [Field F] {m : ℕ} :
    dividedDiff (F := F) (m := m) =
      fun x f ↦ ∑ i : Fin m, f (x i) * ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ :=
  rfl

/-- Evaluates `Lagrange.dividedDiff` as `∑ i, f (x i) * ∏ j ≠ i, (x i - x j)⁻¹`. -/
@[simp, grind =]
theorem dividedDiff_apply {F : Type*} [Field F] {m : ℕ} (x : Fin m → F) (f : F → F) :
    dividedDiff x f = ∑ i : Fin m, f (x i) * ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ :=
  rfl

/-- When the node tuple `x : Fin m → F` is injective, `Lagrange.dividedDiff` coincides with the
`(m - 1)`-st coefficient of `Lagrange.interpolate`. -/
theorem dividedDiff_eq_coeff_interpolate {F : Type*} [Field F] {m : ℕ}
    {x : Fin m → F} (hx : Function.Injective x) (f : F → F) :
    dividedDiff x f = (interpolate Finset.univ x (f ∘ x)).coeff (m - 1) := by
  classical
  have hvs : Set.InjOn x (Finset.univ : Finset (Fin m)) := hx.injOn
  let L : Polynomial F := interpolate Finset.univ x (f ∘ x)
  have hL_deg_lt : L.degree < ↑(#(Finset.univ : Finset (Fin m))) :=
    degree_interpolate_lt _ hvs
  have hcoeff := coeff_eq_sum hvs hL_deg_lt
  simp only [Finset.card_univ, Fintype.card_fin] at hcoeff
  rw [hcoeff, dividedDiff_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [eval_interpolate_at_node _ hvs hi, Function.comp_apply, div_eq_mul_inv,
    Finset.prod_inv_distrib]

/-- The Vandermonde product `∏ r < s, (n s - n r)` of `n : Fin m → R`. -/
def vandermondeProd {R : Type*} [CommRing R] {m : ℕ} (n : Fin m → R) : R :=
  ∏ r : Fin m, ∏ s ∈ Finset.filter (r < ·) Finset.univ, (n s - n r)

/-- Unapplied unfolding equation for `Lagrange.vandermondeProd`. -/
theorem vandermondeProd_def {R : Type*} [CommRing R] {m : ℕ} :
    vandermondeProd (R := R) (m := m) =
      fun n ↦ ∏ r : Fin m, ∏ s ∈ Finset.filter (r < ·) Finset.univ, (n s - n r) :=
  rfl

/-- Evaluates `Lagrange.vandermondeProd` as `∏ r < s, (n s - n r)`. -/
@[simp, grind =]
theorem vandermondeProd_apply {R : Type*} [CommRing R] {m : ℕ} (n : Fin m → R) :
    vandermondeProd n = ∏ r : Fin m, ∏ s ∈ Finset.filter (r < ·) Finset.univ, (n s - n r) :=
  rfl

/-- Bridge identifying `Lagrange.vandermondeProd` with the determinant of the Vandermonde matrix
`Matrix.vandermonde`. -/
theorem vandermondeProd_eq_det_vandermonde {R : Type*} [CommRing R] {m : ℕ} (n : Fin m → R) :
    vandermondeProd n = (Matrix.vandermonde n).det := by
  rw [vandermondeProd_apply, Matrix.det_vandermonde]
  refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr ?_ fun s _ ↦ rfl
  ext s; simp

/-- The Vandermonde cofactor of `n : Fin m → R` at index `i : Fin m`. -/
def vandermondeCofactor {R : Type*} [CommRing R] {m : ℕ} (n : Fin m → R) (i : Fin m) : R :=
  (-1 : R) ^ #(Finset.filter (i < ·) Finset.univ) *
    ∏ r ∈ Finset.univ.erase i, ∏ s ∈ (Finset.filter (r < ·) Finset.univ).erase i, (n s - n r)

/-- Unapplied unfolding equation for `Lagrange.vandermondeCofactor`. -/
theorem vandermondeCofactor_def {R : Type*} [CommRing R] {m : ℕ} :
    vandermondeCofactor (R := R) (m := m) =
      fun n i ↦ (-1 : R) ^ #(Finset.filter (i < ·) Finset.univ) *
        ∏ r ∈ Finset.univ.erase i,
          ∏ s ∈ (Finset.filter (r < ·) Finset.univ).erase i, (n s - n r) :=
  rfl

/-- Evaluates `Lagrange.vandermondeCofactor` as the signed subproduct of `n s - n r` for
`r, s ≠ i` with `r < s`. -/
@[simp, grind =]
theorem vandermondeCofactor_apply {R : Type*} [CommRing R] {m : ℕ} (n : Fin m → R) (i : Fin m) :
    vandermondeCofactor n i =
      (-1 : R) ^ #(Finset.filter (i < ·) Finset.univ) *
        ∏ r ∈ Finset.univ.erase i,
          ∏ s ∈ (Finset.filter (r < ·) Finset.univ).erase i, (n s - n r) :=
  rfl

/-- The `k`-th iterated derivative of real polynomial evaluation `t ↦ P.eval t` agrees with
evaluation of the `k`-fold formal derivative `Polynomial.derivative`. -/
theorem iteratedDeriv_polynomial_eval (P : Polynomial ℝ) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ P.eval t) =
      fun t : ℝ ↦ (Polynomial.derivative^[k] P).eval t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext t
    rw [iteratedDeriv_succ, ih, Polynomial.deriv, Function.iterate_succ_apply']

/-- Evaluation of any real polynomial `P : ℝ[X]` is $C^n$ on `ℝ` for every smoothness order `n`. -/
theorem contDiff_polynomial_eval (P : Polynomial ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun t : ℝ ↦ P.eval t) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | monomial k a =>
    simp only [eval_monomial]
    exact contDiff_const.mul (contDiff_id.pow k)

/-- Discrete iterated Rolle's theorem: if `y : Fin (m + 2) → ℝ` is strictly increasing,
`h : ℝ → ℝ` has differentiable iterated derivatives up to order `m` on `ℝ`, and `h (y i) = 0` for
all `i`, then there exists `ξ ∈ (y 0, y (Fin.last (m + 1)))` with
`iteratedDeriv (m + 1) h ξ = 0`. -/
theorem exists_iteratedDeriv_eq_zero_of_strictMono_eq_zero {m : ℕ} {h : ℝ → ℝ}
    {y : Fin (m + 2) → ℝ} (hy : StrictMono y)
    (hh : ∀ j ≤ m, Differentiable ℝ (iteratedDeriv j h))
    (hroots : ∀ i : Fin (m + 2), h (y i) = 0) :
    ∃ ξ ∈ Ioo (y 0) (y (Fin.last (m + 1))), iteratedDeriv (m + 1) h ξ = 0 := by
  induction m generalizing h with
  | zero =>
    have hdiff : Differentiable ℝ h := by simpa using hh 0 le_rfl
    have h01 : (0 : Fin 2) < Fin.last 1 := by decide
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope h (hy h01)
      hdiff.continuous.continuousOn hdiff.differentiableOn
    rw [hroots (Fin.last 1), hroots 0, sub_self, zero_div] at hslope
    exact ⟨ξ, hξ, by simpa [iteratedDeriv_one] using hslope⟩
  | succ m ih =>
    have hdiff0 : Differentiable ℝ h := by simpa using hh 0 (Nat.zero_le _)
    have hstep : ∀ i : Fin (m + 2),
        ∃ c ∈ Ioo (y i.castSucc) (y i.succ), deriv h c = 0 := fun i ↦ by
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope h (hy Fin.castSucc_lt_succ)
        hdiff0.continuous.continuousOn hdiff0.differentiableOn
      rw [hroots i.succ, hroots i.castSucc, sub_self, zero_div] at hslope
      exact ⟨c, hc, hslope⟩
    choose y' hy' using hstep
    have hy'_mono : StrictMono y' := fun i j hij ↦
      ((hy' i).1.2.trans_le (hy.monotone (Fin.succ_le_castSucc_iff.mpr hij))).trans (hy' j).1.1
    have hh' : ∀ j ≤ m, Differentiable ℝ (iteratedDeriv j (deriv h)) := fun j hj ↦ by
      rw [← iteratedDeriv_succ']
      exact hh (j + 1) (Nat.add_le_add_right hj 1)
    obtain ⟨ξ, hξ, hξ_zero⟩ := ih hy'_mono hh' fun i ↦ (hy' i).2
    refine ⟨ξ, ⟨(hy' 0).1.1.trans hξ.1, ?_⟩, by rwa [iteratedDeriv_succ']⟩
    exact hξ.2.trans (by simpa only [Fin.succ_last] using (hy' (Fin.last (m + 1))).1.2)

/-- Rolle's theorem for divided differences: if `x : Fin (K + 2) → ℝ` is strictly increasing and
`f : ℝ → ℝ` is $C^{K+1}$, then there exists `ξ ∈ [x 0, x (Fin.last (K + 1))]` with
`dividedDiff x f * (K + 1)! = iteratedDeriv (K + 1) f ξ`. -/
theorem exists_iteratedDeriv_eq_factorial_mul_dividedDiff {K : ℕ} {x : Fin (K + 2) → ℝ}
    (hx : StrictMono x) {f : ℝ → ℝ} (hf : ContDiff ℝ (K + 1 : ℕ) f) :
    ∃ ξ ∈ Icc (x 0) (x (Fin.last (K + 1))),
      dividedDiff x f * ((K + 1).factorial : ℝ) = iteratedDeriv (K + 1) f ξ := by
  classical
  have hvs : Set.InjOn x (Finset.univ : Finset (Fin (K + 2))) := hx.injective.injOn
  let L : Polynomial ℝ := interpolate Finset.univ x (f ∘ x)
  have hL_deg_lt : L.degree < ↑(#(Finset.univ : Finset (Fin (K + 2)))) :=
    degree_interpolate_lt _ hvs
  have hL_natDeg : L.natDegree ≤ K + 1 := by
    rcases eq_or_ne L 0 with hL0 | hL0
    · rw [hL0]; simp
    · rw [Polynomial.degree_eq_natDegree hL0, Finset.card_univ, Fintype.card_fin,
        Nat.cast_lt] at hL_deg_lt
      exact Nat.le_of_lt_succ hL_deg_lt
  have hL_coeff : L.coeff (K + 1) = dividedDiff x f :=
    (dividedDiff_eq_coeff_interpolate hx.injective f).symm
  have h_iter_C : Polynomial.derivative^[K + 1] L =
      C (((K + 1).factorial : ℝ) * L.coeff (K + 1)) := by
    have hsub : L.natDegree - (K + 1) = 0 := Nat.sub_eq_zero_of_le hL_natDeg
    have hdeg : (Polynomial.derivative^[K + 1] L).natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((Polynomial.natDegree_iterate_derivative L (K + 1)).trans hsub.le)
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul]
  let g : ℝ → ℝ := fun t ↦ f t - L.eval t
  have hL_contDiff : ContDiff ℝ (K + 1 : ℕ) (fun t : ℝ ↦ L.eval t) :=
    contDiff_polynomial_eval L (K + 1 : ℕ)
  have hg_diff : ∀ j ≤ K, Differentiable ℝ (iteratedDeriv j g) := fun j hj ↦
    (hf.sub hL_contDiff).differentiable_iteratedDeriv j
      (by exact_mod_cast Nat.lt_succ_of_le hj)
  have hg_roots : ∀ i : Fin (K + 2), g (x i) = 0 := fun i ↦ by
    dsimp only [g, L]
    rw [eval_interpolate_at_node (f ∘ x) hvs (Finset.mem_univ i), Function.comp_apply, sub_self]
  obtain ⟨ξ, hξ, hξ_zero⟩ :=
    exists_iteratedDeriv_eq_zero_of_strictMono_eq_zero hx hg_diff hg_roots
  refine ⟨ξ, Ioo_subset_Icc_self hξ, ?_⟩
  have hsub_deriv : iteratedDeriv (K + 1) g ξ =
      iteratedDeriv (K + 1) f ξ - iteratedDeriv (K + 1) (fun s : ℝ ↦ L.eval s) ξ :=
    iteratedDeriv_fun_sub hf.contDiffAt hL_contDiff.contDiffAt
  rw [hsub_deriv, congrFun (iteratedDeriv_polynomial_eval L (K + 1)) ξ, h_iter_C, eval_C,
    hL_coeff, sub_eq_zero] at hξ_zero
  linarith

/-- For any `n : Fin m → R` and `i : Fin m`, `Lagrange.vandermondeProd` factors as
`Lagrange.vandermondeCofactor` multiplied by `∏ j ≠ i, (n i - n j)`. -/
theorem vandermondeProd_eq_vandermondeCofactor_mul {R : Type*} [CommRing R] {m : ℕ}
    (n : Fin m → R) (i : Fin m) :
    vandermondeProd n =
      vandermondeCofactor n i * ∏ j ∈ Finset.univ.erase i, (n i - n j) := by
  rw [vandermondeProd_apply, vandermondeCofactor_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hsub : ∀ s : Fin m, n s - n i = (-1 : R) * (n i - n s) := fun s ↦ by ring
  have h1 : ∏ s ∈ Finset.filter (i < ·) Finset.univ, (n s - n i) =
      (-1 : R) ^ #(Finset.filter (i < ·) Finset.univ) *
        ∏ s ∈ Finset.filter (i < ·) Finset.univ, (n i - n s) := by
    simp_rw [hsub, Finset.prod_mul_distrib, Finset.prod_const]
  have h2 : ∏ r ∈ Finset.univ.erase i, ∏ s ∈ Finset.filter (r < ·) Finset.univ, (n s - n r) =
      (∏ r ∈ Finset.filter (· < i) Finset.univ, (n i - n r)) *
        ∏ r ∈ Finset.univ.erase i,
          ∏ s ∈ (Finset.filter (r < ·) Finset.univ).erase i, (n s - n r) := by
    have hsplit : ∀ r ∈ Finset.univ.erase i,
        ∏ s ∈ Finset.filter (r < ·) Finset.univ, (n s - n r) =
          (if r < i then n i - n r else 1) *
            ∏ s ∈ (Finset.filter (r < ·) Finset.univ).erase i, (n s - n r) := by
      intro r _; by_cases hri : r < i
      · simp only [hri, ↓reduceIte]
        exact (Finset.mul_prod_erase (Finset.filter (r < ·) Finset.univ) _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hri⟩)).symm
      · simp only [hri, ↓reduceIte, one_mul]; rw [Finset.erase_eq_of_notMem]; simp [hri]
    rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, ← Finset.prod_filter]
    have hfilt : Finset.filter (· < i) (Finset.univ.erase i) =
        Finset.filter (· < i) Finset.univ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
        and_iff_right_iff_imp]; exact ne_of_lt
    rw [hfilt]
  have h3 : (∏ s ∈ Finset.filter (i < ·) Finset.univ, (n i - n s)) *
      (∏ r ∈ Finset.filter (· < i) Finset.univ, (n i - n r)) =
      ∏ j ∈ Finset.univ.erase i, (n i - n j) := by
    rw [← Finset.prod_union]
    · congr 1; ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      exact ⟨by rintro (h | h); exacts [ne_of_gt h, ne_of_lt h],
        fun hne ↦ (lt_or_gt_of_ne hne).symm⟩
    · rw [Finset.disjoint_filter]; exact fun j _ h1 h2 ↦ lt_asymm h1 h2
  rw [h1, h2, ← h3]; ring

/-- If `n : Fin m → ℤ` is strictly increasing and `f (n i) = y i` (`y : Fin m → ℤ`), then
`vandermondeProd n * dividedDiff n f = ∑ i, y i * vandermondeCofactor n i`. -/
theorem vandermondeProd_mul_dividedDiff_eq_sum {m : ℕ} {n : Fin m → ℤ} (hn : StrictMono n)
    {f : ℝ → ℝ} {y : Fin m → ℤ} (hy : ∀ i : Fin m, f (n i) = y i) :
    ((vandermondeProd n : ℤ) : ℝ) * dividedDiff (fun i ↦ (n i : ℝ)) f =
      ((∑ i : Fin m, y i * vandermondeCofactor n i : ℤ) : ℝ) := by
  let x : Fin m → ℝ := fun i ↦ (n i : ℝ)
  have hx : Function.Injective x := Int.cast_injective.comp hn.injective
  have hcast_prod : ((vandermondeProd n : ℤ) : ℝ) = vandermondeProd x := by
    simp [vandermondeProd, x]
  have hcast_cof : ∀ i : Fin m,
      ((vandermondeCofactor n i : ℤ) : ℝ) = vandermondeCofactor x i := fun i ↦ by
    simp [vandermondeCofactor, x]
  rw [hcast_prod, dividedDiff, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod_ne : (∏ j ∈ Finset.univ.erase i, (x i - x j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (hx.ne (Finset.mem_erase.mp hj).1.symm)
  have hinv : (∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹) =
      (∏ j ∈ Finset.univ.erase i, (x i - x j))⁻¹ :=
    Finset.prod_inv_distrib (s := Finset.univ.erase i) (f := fun j ↦ x i - x j)
  rw [vandermondeProd_eq_vandermondeCofactor_mul x i, hinv, Int.cast_mul, ← hy i, hcast_cof i]
  calc (vandermondeCofactor x i * ∏ j ∈ Finset.univ.erase i, (x i - x j)) *
        (f (x i) * (∏ j ∈ Finset.univ.erase i, (x i - x j))⁻¹)
    _ = f (x i) * vandermondeCofactor x i *
          ((∏ j ∈ Finset.univ.erase i, (x i - x j)) *
            (∏ j ∈ Finset.univ.erase i, (x i - x j))⁻¹) := by ring
    _ = f (x i) * vandermondeCofactor x i := by rw [mul_inv_cancel₀ hprod_ne, mul_one]

/-- If `n : Fin (K + 2) → ℤ` is monotone and `n (Fin.last (K + 1)) - n 0 ≤ H`, then
`|vandermondeProd n| ≤ H ^ ((K + 2) * (K + 1) / 2)`. -/
theorem abs_vandermondeProd_le_pow {K : ℕ} {n : Fin (K + 2) → ℤ} (hn : Monotone n) {H : ℝ}
    (hH : (n (Fin.last (K + 1)) : ℝ) - (n 0 : ℝ) ≤ H) :
    |((vandermondeProd n : ℤ) : ℝ)| ≤ H ^ ((K + 2) * (K + 1) / 2) := by
  have hcast : ((vandermondeProd n : ℤ) : ℝ) =
      ∏ r : Fin (K + 2), ∏ s ∈ Finset.filter (r < ·) Finset.univ, ((n s : ℝ) - (n r : ℝ)) := by
    simp [vandermondeProd]
  have hsum_card :
      (∑ r : Fin (K + 2), #(Finset.filter (r < ·) Finset.univ)) = (K + 2) * (K + 1) / 2 := by
    have h1 : (∑ r : Fin (K + 2), #(Finset.filter (r < ·) Finset.univ)) =
        ∑ s : Fin (K + 2), #(Finset.filter (· < s) Finset.univ) := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]; exact Finset.sum_comm
    have h2 : ∀ s : Fin (K + 2), #(Finset.filter (· < s) Finset.univ) = (s : ℕ) := fun s ↦ by
      have hset : Finset.filter (· < s) Finset.univ = Finset.Iio s := by ext r; simp
      rw [hset, Fin.card_Iio]
    rw [h1, Finset.sum_congr rfl fun s _ ↦ h2 s,
      Fin.sum_univ_eq_sum_range (fun i ↦ i) (K + 2), Finset.sum_range_id]; rfl
  rw [hcast, Finset.abs_prod]
  calc ∏ r : Fin (K + 2), |∏ s ∈ Finset.filter (r < ·) Finset.univ, ((n s : ℝ) - (n r : ℝ))|
    _ ≤ ∏ r : Fin (K + 2), H ^ #(Finset.filter (r < ·) Finset.univ) := by
      refine Finset.prod_le_prod₀ (fun r _ ↦ abs_nonneg _) fun r _ ↦ ?_
      rw [Finset.abs_prod, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun s _ ↦ abs_nonneg _) fun s hs ↦ ?_
      have hrs : r ≤ s := le_of_lt (Finset.mem_filter.mp hs).2
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hn hrs))]
      have hs_last : (n s : ℝ) ≤ (n (Fin.last (K + 1)) : ℝ) := by exact_mod_cast hn (Fin.le_last s)
      have hr_zero : (n 0 : ℝ) ≤ (n r : ℝ) := by exact_mod_cast hn (Fin.zero_le r)
      linarith
    _ = H ^ ((K + 2) * (K + 1) / 2) := by rw [Finset.prod_pow_eq_pow_sum, hsum_card]

/-- If `n : Fin (K + 2) → ℤ` is strictly increasing with `n (Fin.last (K + 1)) - n 0 ≤ H`,
`f : ℝ → ℝ` is $C^{K+1}$ taking integer values `f (n i) = y i`, and
`|iteratedDeriv (K + 1) f t| * H ^ ((K + 2) * (K + 1) / 2) < (K + 1)!` on
`[n 0, n (Fin.last (K + 1))]`, then `dividedDiff n f = 0`. -/
theorem dividedDiff_eq_zero_of_iteratedDeriv_lt {K : ℕ} {n : Fin (K + 2) → ℤ} (hn : StrictMono n)
    {H : ℝ} (hH : (n (Fin.last (K + 1)) : ℝ) - (n 0 : ℝ) ≤ H)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (K + 1 : ℕ) f)
    {y : Fin (K + 2) → ℤ} (hy : ∀ i : Fin (K + 2), f (n i) = y i)
    (hderiv : ∀ t ∈ Icc (n 0 : ℝ) (n (Fin.last (K + 1)) : ℝ),
      |iteratedDeriv (K + 1) f t| * H ^ ((K + 2) * (K + 1) / 2) < ((K + 1).factorial : ℝ)) :
    dividedDiff (fun i ↦ (n i : ℝ)) f = 0 := by
  have hn_real : StrictMono (fun i ↦ (n i : ℝ)) := Int.cast_strictMono.comp hn
  obtain ⟨ξ, hξ, hrolle⟩ := exists_iteratedDeriv_eq_factorial_mul_dividedDiff hn_real hf
  let N_int : ℤ := ∑ i : Fin (K + 2), y i * vandermondeCofactor n i
  have hclear : ((vandermondeProd n : ℤ) : ℝ) * dividedDiff (fun i ↦ (n i : ℝ)) f =
      (N_int : ℝ) := vandermondeProd_mul_dividedDiff_eq_sum hn hy
  have hfac_pos : (0 : ℝ) < ((K + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (K + 1))
  have hvand_le := abs_vandermondeProd_le_pow hn.monotone hH
  have habs_N : |(N_int : ℝ)| * ((K + 1).factorial : ℝ) < ((K + 1).factorial : ℝ) := by
    calc |(N_int : ℝ)| * ((K + 1).factorial : ℝ)
      _ = |((vandermondeProd n : ℤ) : ℝ)| *
            |dividedDiff (fun i ↦ (n i : ℝ)) f * ((K + 1).factorial : ℝ)| := by
          rw [← hclear, abs_mul, mul_assoc, abs_mul, abs_of_pos hfac_pos]
      _ = |((vandermondeProd n : ℤ) : ℝ)| * |iteratedDeriv (K + 1) f ξ| := by rw [hrolle]
      _ ≤ H ^ ((K + 2) * (K + 1) / 2) * |iteratedDeriv (K + 1) f ξ| :=
          mul_le_mul_of_nonneg_right hvand_le (abs_nonneg _)
      _ = |iteratedDeriv (K + 1) f ξ| * H ^ ((K + 2) * (K + 1) / 2) := mul_comm _ _
      _ < ((K + 1).factorial : ℝ) := hderiv ξ hξ
  have habs_lt_one : |(N_int : ℝ)| < 1 := lt_of_mul_lt_mul_right (by linarith) hfac_pos.le
  have hN_zero : N_int = 0 := by
    exact_mod_cast Int.abs_lt_one_iff.mp (by exact_mod_cast habs_lt_one)
  have hvand_ne : ((vandermondeProd n : ℤ) : ℝ) ≠ 0 := by
    simp only [vandermondeProd, Int.cast_prod, Int.cast_sub]
    refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ Finset.prod_ne_zero_iff.mpr fun s hs ↦ ?_
    exact sub_ne_zero.mpr (ne_of_gt (hn_real (Finset.mem_filter.mp hs).2))
  rw [hN_zero, Int.cast_zero] at hclear
  exact (mul_eq_zero.mp hclear).resolve_left hvand_ne

/-- If `n : Fin (K + 2) → ℤ` is strictly increasing with `n (Fin.last (K + 1)) - n 0 ≤ H`,
`f : ℝ → ℝ` is $C^{K+1}$ taking integer values `f (n i) = y i`, and
`|iteratedDeriv (K + 1) f t| * H ^ ((K + 2) * (K + 1) / 2) < (K + 1)!` on
`[n 0, n (Fin.last (K + 1))]`, then `iteratedDeriv (K + 1) f` has a zero in
`[n 0, n (Fin.last (K + 1))]`. -/
theorem exists_iteratedDeriv_eq_zero_of_iteratedDeriv_lt {K : ℕ} {n : Fin (K + 2) → ℤ}
    (hn : StrictMono n) {H : ℝ} (hH : (n (Fin.last (K + 1)) : ℝ) - (n 0 : ℝ) ≤ H)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (K + 1 : ℕ) f)
    {y : Fin (K + 2) → ℤ} (hy : ∀ i : Fin (K + 2), f (n i) = y i)
    (hderiv : ∀ t ∈ Icc (n 0 : ℝ) (n (Fin.last (K + 1)) : ℝ),
      |iteratedDeriv (K + 1) f t| * H ^ ((K + 2) * (K + 1) / 2) < ((K + 1).factorial : ℝ)) :
    ∃ ξ ∈ Icc (n 0 : ℝ) (n (Fin.last (K + 1)) : ℝ), iteratedDeriv (K + 1) f ξ = 0 := by
  have hn_real : StrictMono (fun i ↦ (n i : ℝ)) := Int.cast_strictMono.comp hn
  obtain ⟨ξ, hξ, hrolle⟩ := exists_iteratedDeriv_eq_factorial_mul_dividedDiff hn_real hf
  rw [dividedDiff_eq_zero_of_iteratedDeriv_lt hn hH hf hy hderiv, zero_mul] at hrolle
  exact ⟨ξ, hξ, hrolle.symm⟩


end VandermondeDividedDifference

end Lagrange
