module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
public import PaperLib.Analysis.OrthogonalPolynomials.LegendreTriple
public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import TauCeti.Analysis.InnerProductSpace.L2.Product

import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Higher-Order Derivatives and Tensor `L²` Bases for Orthonormal Legendre Polynomials

Builds on the $L^2([-1, 1])$-orthonormal Legendre polynomials `Polynomial.orthonormalLegendre`
(`PaperLib.Analysis.OrthogonalPolynomials.LegendreTriple`) to construct the univariate and
bivariate Hilbert bases `Polynomial.orthonormalLegendreHilbertBasis` and
`Polynomial.bivariateLegendreHilbertBasis` by transporting `Polynomial.jacobiHilbertBasis` and
taking the tensor product via `HilbertBasis.prod`, prove Müller's first-derivative expansion and
its higher-order iterate `Polynomial.iterate_derivative_orthonormalLegendre_eq_sum` with explicit
connection coefficients `Polynomial.legendreDerivCoeff`, derive sharp upper and lower bounds on
`legendreDerivCoeff`, and establish exact self-derivatives, endpoint values at `1`, the uniform
supremum bound on `[-1, 1]`, and the `iteratedDeriv` bridge.

## Main declarations

* $L^2$ Hilbert bases for orthonormal Legendre polynomials:
  `Polynomial.jacobiMeasure_zero_zero_eq`, `Polynomial.orthonormalLegendreHilbertBasis`,
  `Polynomial.coeFn_orthonormalLegendreHilbertBasis`, `Polynomial.volume_restrict_unitSquare_eq`,
  `Polynomial.bivariateLegendreHilbertBasis`, `Polynomial.coeFn_bivariateLegendreHilbertBasis`,
  `Polynomial.bivariateLegendreHilbertBasis_repr_eq_integral`.
* Müller's first-derivative formula:
  `Polynomial.derivative_legendre_eq_sum`, `Polynomial.derivative_orthonormalLegendre_eq_sum`.
* Higher-order iterated derivative expansion & connection coefficients:
  `Polynomial.legendreDerivCoeff`, `Polynomial.legendreDerivCoeff_def`,
  `Polynomial.legendreDerivCoeff_nonneg`, `Polynomial.legendreDerivCoeff_zero_left`,
  `Polynomial.legendreDerivCoeff_eq_zero_of_lt`,
  `Polynomial.legendreDerivCoeff_eq_zero_of_odd`, `Polynomial.legendreDerivCoeff_one`,
  `Polynomial.legendreDerivCoeff_succ`,
  `Polynomial.iterate_derivative_orthonormalLegendre_eq_sum`,
  `Polynomial.eval_iterate_derivative_orthonormalLegendre_eq_sum`,
  `Polynomial.legendreDerivCoeff_le`, `Polynomial.legendreDerivCoeff_le_pow`,
  `Polynomial.legendreDerivCoeff_ge`, `Polynomial.legendreDerivCoeff_ge_of_le_half`.
* Endpoint values, self-derivatives, uniform bounds, & analytic bridge:
  `Polynomial.iterate_derivative_orthonormalLegendre_self`,
  `Polynomial.eval_iterate_derivative_orthonormalLegendre_self`,
  `Polynomial.iterate_derivative_orthonormalLegendre_eval_one`,
  `Polynomial.iterate_derivative_orthonormalLegendre_eval_one_pos`,
  `Polynomial.abs_eval_iterate_derivative_orthonormalLegendre_le_eval_one`,
  `Polynomial.iteratedDeriv_eval_orthonormalLegendre`,
  `Polynomial.legendreDerivCoeff_two_two_zero`,
  `Polynomial.legendreDerivCoeff_two_three_zero`,
  `Polynomial.iterate_derivative_orthonormalLegendre_two_self`.

## Formalization notes

None.

## References

* Y. V. Semenova, S. G. Solodky, *About optimization of methods for mixed derivatives of
  bivariate functions*, arXiv:2309.09710 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open PaperLib.Polynomial

open Finset MeasureTheory Set
open scoped Nat

namespace Polynomial

section Helpers

private lemma legendre_map_eq_gegenbauerPoly (k : ℕ) :
    (legendre k).map (algebraMap ℚ ℝ) = gegenbauerPoly ℝ (1 / 2) k := by
  have h := gegenbauerPoly_eq_C_mul_jacobiPoly (by norm_num : (0 : ℝ) < 1 / 2) k
  rw [show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num,
    show (k : ℝ) + 2 * (1 / 2 : ℝ) - 1 = (k : ℝ) by ring,
    show (k : ℝ) + (1 / 2 : ℝ) - 1 / 2 = (k : ℝ) by ring,
    Ring.choose_natCast, Nat.choose_self, Nat.cast_one, div_one, map_one, one_mul] at h
  rw [legendre_map_eq_jacobiPoly ℝ k, h]

private lemma ascPochhammer_eval_half (r : ℕ) :
    (ascPochhammer ℝ r).eval (1 / 2 : ℝ) =
      ((2 * r).factorial : ℝ) / ((4 : ℝ) ^ r * (r.factorial : ℝ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, ih]
    have h4 : (4 : ℝ) ^ (r + 1) = (4 : ℝ) ^ r * 4 := pow_succ 4 r
    have hfac : ((r + 1).factorial : ℝ) = (r.factorial : ℝ) * ((r : ℝ) + 1) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    have h2r : ((2 * (r + 1)).factorial : ℝ) =
        ((2 * r).factorial : ℝ) * ((2 * (r : ℝ) + 1) * (2 * (r : ℝ) + 2)) := by
      have hnat : (2 * (r + 1)).factorial = (2 * r).factorial * ((2 * r + 1) * (2 * r + 2)) := by
        rw [show 2 * (r + 1) = (2 * r + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
        ring
      exact_mod_cast hnat
    have h4r : (4 : ℝ) ^ r ≠ 0 := by positivity
    have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    rw [h4, hfac, h2r]
    field_simp [h4r, hrf, hr1]
    ring

private lemma orthonormalLegendre_eq_add_half (k : ℕ) :
    orthonormalLegendre k =
      C (Real.sqrt ((k : ℝ) + 1 / 2)) * (legendre k).map (algebraMap ℚ ℝ) := by
  rw [orthonormalLegendre_def, show (2 * (k : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 by ring]

private lemma eval_one_orthonormalLegendre_add_half (k : ℕ) :
    (orthonormalLegendre k).eval 1 = Real.sqrt ((k : ℝ) + 1 / 2) := by
  rw [eval_one_orthonormalLegendre, show (2 * (k : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 by ring]

private lemma abs_eval_orthonormalLegendre_le_add_half (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(orthonormalLegendre k).eval t| ≤ Real.sqrt ((k : ℝ) + 1 / 2) := by
  simpa [show (2 * (k : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 by ring] using
    abs_eval_orthonormalLegendre_le k ht

end Helpers

section HilbertBases

/-- The `(0, 0)` Jacobi measure equals Lebesgue measure restricted to `[-1, 1]`. -/
theorem jacobiMeasure_zero_zero_eq :
    jacobiMeasure 0 0 = MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1) := by
  rw [jacobiMeasure_def]
  have hw : (fun x : ℝ ↦ ENNReal.ofReal (jacobiWeight 0 0 x)) = 1 := by
    ext x
    simp [jacobiWeight_def]
  rw [hw, withDensity_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- The Hilbert basis of `L²([-1, 1])` formed by `Polynomial.orthonormalLegendre`. -/
noncomputable def orthonormalLegendreHilbertBasis :
    HilbertBasis ℕ ℝ (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))) :=
  jacobiMeasure_zero_zero_eq ▸
    jacobiHilbertBasis ℝ (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 0)

private theorem coeFn_orthonormalLegendreHilbertBasis_aux {μ : Measure ℝ}
    (hμ : jacobiMeasure 0 0 = μ) (k : ℕ) :
    ⇑((hμ ▸ jacobiHilbertBasis ℝ (by norm_num : (-1 : ℝ) < 0)
        (by norm_num : (-1 : ℝ) < 0) : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) k) =ᵐ[μ]
      fun t ↦ (orthonormalLegendre k).eval t := by
  subst hμ
  filter_upwards [coeFn_jacobiHilbertBasis ℝ (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (-1 : ℝ) < 0) k] with t ht
  rw [ht, orthonormalLegendre_eq_orthonormalJacobiPoly]
  simp

/-- Almost-everywhere polynomial representative of `orthonormalLegendreHilbertBasis k`. -/
theorem coeFn_orthonormalLegendreHilbertBasis (k : ℕ) :
    ⇑(orthonormalLegendreHilbertBasis k) =ᵐ[MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)]
      fun t ↦ (orthonormalLegendre k).eval t :=
  coeFn_orthonormalLegendreHilbertBasis_aux jacobiMeasure_zero_zero_eq k

/-- The product of Lebesgue measures restricted to `[-1, 1]` equals Lebesgue measure restricted
to the unit square `[-1, 1] × [-1, 1]`. -/
theorem volume_restrict_unitSquare_eq :
    (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)) =
      MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
  rw [Measure.prod_restrict, Measure.volume_eq_prod]

/-- The bivariate tensor-product Legendre Hilbert basis of `L²([-1, 1] × [-1, 1])`. -/
noncomputable def bivariateLegendreHilbertBasis :
    HilbertBasis (ℕ × ℕ) ℝ
      (MeasureTheory.Lp ℝ 2
        (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))) :=
  volume_restrict_unitSquare_eq ▸
    HilbertBasis.prod orthonormalLegendreHilbertBasis orthonormalLegendreHilbertBasis

private theorem coeFn_bivariateLegendreHilbertBasis_aux {ρ : Measure (ℝ × ℝ)}
    (hρ : (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)) = ρ) (k j : ℕ) :
    ⇑((hρ ▸ HilbertBasis.prod orthonormalLegendreHilbertBasis orthonormalLegendreHilbertBasis :
        HilbertBasis (ℕ × ℕ) ℝ (Lp ℝ 2 ρ)) (k, j)) =ᵐ[ρ]
      fun p : ℝ × ℝ ↦
        (orthonormalLegendre k).eval p.1 * (orthonormalLegendre j).eval p.2 := by
  subst hρ
  have hfst := TauCeti.ae_of_ae_fst (ν := volume.restrict (Icc (-1 : ℝ) 1))
    (coeFn_orthonormalLegendreHilbertBasis k)
  have hsnd := TauCeti.ae_of_ae_snd (μ := volume.restrict (Icc (-1 : ℝ) 1))
    (coeFn_orthonormalLegendreHilbertBasis j)
  filter_upwards [HilbertBasis.coeFn_prod orthonormalLegendreHilbertBasis
    orthonormalLegendreHilbertBasis (k, j), hfst, hsnd] with p hp h1 h2
  rw [hp, h1, h2]

/-- Almost-everywhere tensor-product representative of `bivariateLegendreHilbertBasis (k, j)`. -/
theorem coeFn_bivariateLegendreHilbertBasis (k j : ℕ) :
    ⇑(bivariateLegendreHilbertBasis (k, j)) =ᵐ[
        MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)]
      fun p : ℝ × ℝ ↦ (orthonormalLegendre k).eval p.1 * (orthonormalLegendre j).eval p.2 :=
  coeFn_bivariateLegendreHilbertBasis_aux volume_restrict_unitSquare_eq k j

/-- Integral representation of the `(k, j)` Fourier–Legendre coefficient of
`f ∈ L²([-1, 1] × [-1, 1])`. -/
theorem bivariateLegendreHilbertBasis_repr_eq_integral
    (f : MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)))
    (k j : ℕ) :
    bivariateLegendreHilbertBasis.repr f (k, j) =
      ∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
        f p * ((orthonormalLegendre k).eval p.1 * (orthonormalLegendre j).eval p.2) := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_bivariateLegendreHilbertBasis k j] with p hp
  rw [hp, RCLike.inner_apply, RCLike.conj_to_real]

end HilbertBases

section MullerFirstDerivative

/-- **Müller's first-derivative formula** for classical Legendre polynomials over `ℚ`:
`P_k'(X) = ∑_{l < k, k + l odd} (2l + 1) P_l(X)`. -/
theorem derivative_legendre_eq_sum (k : ℕ) :
    derivative (legendre k) =
      ∑ l ∈ Finset.range k,
        if Odd (k + l) then C (2 * (l : ℚ) + 1) * legendre l else 0 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · simp
    · have hstep := derivative_legendre_add_two_sub_derivative_legendre k
      have hk := ih k (by omega)
      have hderiv : derivative (legendre (k + 2)) =
          derivative (legendre k) + C (2 * (k : ℚ) + 3) * legendre (k + 1) := by
        linear_combination hstep
      rw [hderiv, hk, Finset.sum_range_succ, Finset.sum_range_succ]
      have heven : ¬Odd ((k + 2) + k) := by
        rw [show (k + 2) + k = 2 * (k + 1) by ring]
        exact Nat.not_odd_iff_even.mpr ⟨k + 1, by ring⟩
      have hodd : Odd ((k + 2) + (k + 1)) := by
        refine ⟨k + 1, by ring⟩
      have hcongr : ∑ l ∈ Finset.range k,
            (if Odd (k + l) then C (2 * (l : ℚ) + 1) * legendre l else 0) =
          ∑ l ∈ Finset.range k,
            (if Odd ((k + 2) + l) then C (2 * (l : ℚ) + 1) * legendre l else 0) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hpar : Odd ((k + 2) + l) ↔ Odd (k + l) := by
          rw [show (k + 2) + l = (k + l) + 2 * 1 by ring, Nat.odd_add]
          simp
        simp only [hpar]
      rw [hcongr, ite_eq_right_iff.mpr (fun h ↦ absurd h heven), ite_eq_left_iff.mpr
        (fun h ↦ absurd hodd h), add_zero]
      push_cast; ring_nf

/-- **Müller's first-derivative formula** for orthonormal Legendre polynomials:
`p_k'(X) = 2 √(k + 1/2) ∑_{l < k, k + l odd} √(l + 1/2) p_l(X)`. -/
theorem derivative_orthonormalLegendre_eq_sum (k : ℕ) :
    derivative (orthonormalLegendre k) =
      C (2 * Real.sqrt ((k : ℝ) + 1 / 2)) *
        ∑ l ∈ Finset.range k,
          if Odd (k + l) then
            C (Real.sqrt ((l : ℝ) + 1 / 2)) * orthonormalLegendre l
          else 0 := by
  rw [orthonormalLegendre_eq_add_half, derivative_C_mul, derivative_map,
    derivative_legendre_eq_sum, Polynomial.map_sum, mul_sum, mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs
  · have hpos : 0 ≤ (l : ℝ) + 1 / 2 := by positivity
    rw [orthonormalLegendre_eq_add_half, Polynomial.map_mul, Polynomial.map_C, map_add, map_mul,
      map_ofNat, map_natCast, map_one, ← mul_assoc (C (Real.sqrt ((l : ℝ) + 1 / 2))),
      ← C_mul, Real.mul_self_sqrt hpos, ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul]
    congr 2; ring
  · simp

end MullerFirstDerivative

section IteratedDerivativeExpansion

/-- Exact connection coefficient `c(r, k, l)` appearing in the expansion of `p_k^{(r)}`:
nonzero only when `1 ≤ r`, `l + r ≤ k`, and `k - l - r` is even, where it equals
`(∏_{i = 0}^{r - 2} ((k - l - r)/2 + 1 + i)(l + (k - l - r)/2 + i + 3/2)) / (r - 1)!`. -/
noncomputable def legendreDerivCoeff (r k l : ℕ) : ℝ :=
  if 1 ≤ r ∧ l + r ≤ k ∧ Even (k - l - r) then
    (∏ i ∈ Finset.range (r - 1),
      ((((k - l - r) / 2 + 1 + i : ℕ) : ℝ) *
        (((l + (k - l - r) / 2 + i : ℕ) : ℝ) + 3 / 2))) /
      ((r - 1).factorial : ℝ)
  else 0

/-- Definitional expansion of `Polynomial.legendreDerivCoeff`. -/
theorem legendreDerivCoeff_def (r k l : ℕ) :
    legendreDerivCoeff r k l =
      if 1 ≤ r ∧ l + r ≤ k ∧ Even (k - l - r) then
        (∏ i ∈ Finset.range (r - 1),
          ((((k - l - r) / 2 + 1 + i : ℕ) : ℝ) *
            (((l + (k - l - r) / 2 + i : ℕ) : ℝ) + 3 / 2))) /
          ((r - 1).factorial : ℝ)
      else 0 :=
  rfl

/-- Nonnegativity of `legendreDerivCoeff r k l`. -/
theorem legendreDerivCoeff_nonneg (r k l : ℕ) : 0 ≤ legendreDerivCoeff r k l := by
  rw [legendreDerivCoeff_def]
  split_ifs
  · exact div_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
  · exact le_rfl

/-- Vanishing of `legendreDerivCoeff 0 k l`. -/
@[simp]
theorem legendreDerivCoeff_zero_left (k l : ℕ) : legendreDerivCoeff 0 k l = 0 := by
  simp [legendreDerivCoeff_def]

/-- Vanishing of `legendreDerivCoeff r k l` when `k < l + r`. -/
theorem legendreDerivCoeff_eq_zero_of_lt {r k l : ℕ} (h : k < l + r) :
    legendreDerivCoeff r k l = 0 := by
  rw [legendreDerivCoeff_def]
  exact ite_eq_right_iff.mpr fun hc ↦ absurd hc.2.1 (not_le.mpr h)

/-- Vanishing of `legendreDerivCoeff r k l` when `k - l - r` is odd. -/
theorem legendreDerivCoeff_eq_zero_of_odd {r k l : ℕ} (h : Odd (k - l - r)) :
    legendreDerivCoeff r k l = 0 := by
  rw [legendreDerivCoeff_def]
  exact ite_eq_right_iff.mpr fun hc ↦ absurd hc.2.2 (Nat.not_even_iff_odd.mpr h)

/-- First-derivative connection coefficient `legendreDerivCoeff 1 k l = 1` when `l + 1 ≤ k`
and `k - l - 1` is even. -/
theorem legendreDerivCoeff_one {k l : ℕ} (hkl : l + 1 ≤ k) (he : Even (k - l - 1)) :
    legendreDerivCoeff 1 k l = 1 := by
  rw [legendreDerivCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨le_rfl, hkl, he⟩ h)]
  simp

private lemma odd_add_iff_even_sub {a b : ℕ} (h : b < a) :
    Odd (a + b) ↔ Even (a - b - 1) := by
  rw [show a + b = (a - b - 1) + 2 * b + 1 by omega, Nat.odd_add_one, Nat.not_odd_iff_even,
    Nat.even_add]
  simp

private lemma odd_add_of_even_sub_succ {a b : ℕ} (h : b + 1 ≤ a) (he : Even (a - b - 1)) :
    Odd (a + b) := by
  rcases he with ⟨m, hm⟩
  refine ⟨b + m, by omega⟩

private lemma odd_add_and_even_sub_iff {k j l r : ℕ} (hjr : l + r ≤ j) (hjk : j < k) :
    (Odd (k + j) ∧ Even (j - l - r)) ↔
      (l + (r + 1) ≤ k ∧ Even (k - l - (r + 1)) ∧
        ∃ u < (k - l - (r + 1)) / 2 + 1, j = l + r + 2 * u) := by
  constructor
  · rintro ⟨hodd, ⟨u, hu⟩⟩
    have hkj : Odd (k - j) := by
      rcases (odd_add_iff_even_sub hjk).mp hodd with ⟨m, hm⟩
      exact ⟨m, by omega⟩
    rcases hkj with ⟨v, hv⟩
    have hkl : l + (r + 1) ≤ k := by omega
    have hke : Even (k - l - (r + 1)) := ⟨u + v, by omega⟩
    refine ⟨hkl, hke, u, ?_, by omega⟩
    have hdiv : (k - l - (r + 1)) / 2 = u + v := by omega
    omega
  · rintro ⟨hkl, ⟨m, hm⟩, u, hu, rfl⟩
    have h2m : k - l - (r + 1) = 2 * m := by omega
    have hu_le : u ≤ m := by omega
    refine ⟨⟨l + r + m + u, by omega⟩, ⟨u, by omega⟩⟩

/-- **Exact step recurrence** for the higher-order Legendre derivative connection coefficients:
for `1 ≤ r` and all `k, l : ℕ`,
`c(r + 1, k, l) = ∑_{l + r ≤ j < k, k + j odd} (j + 1 / 2) * c(r, j, l)`. -/
theorem legendreDerivCoeff_succ {r k l : ℕ} (hr : 1 ≤ r) :
    legendreDerivCoeff (r + 1) k l =
      ∑ j ∈ (Finset.Ico (l + r) k).filter (fun j ↦ Odd (k + j)),
        ((j : ℝ) + 1 / 2) * legendreDerivCoeff r j l := by
  by_cases hcond : l + (r + 1) ≤ k ∧ Even (k - l - (r + 1))
  · rcases hcond with ⟨hkl, he⟩
    set M : ℕ := (k - l - (r + 1)) / 2
    have hM2 : k - l - (r + 1) = 2 * M := by
      rcases he with ⟨m, hm⟩
      dsimp only [M]
      omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
    let Q : ℕ → ℝ := fun t ↦
      ∏ i ∈ Finset.range (m + 1), (((t + i : ℕ) : ℝ) * (((l + t + i : ℕ) : ℝ) + 1 / 2))
    have hQ0 : Q 0 = 0 := by
      dsimp only [Q]
      rw [Finset.prod_range_succ']
      simp
    have hQ_step : ∀ u : ℕ,
        Q (u + 1) / ((m + 1).factorial : ℝ) - Q u / ((m + 1).factorial : ℝ) =
          (((l + r + 2 * u : ℕ) : ℝ) + 1 / 2) * legendreDerivCoeff r (l + r + 2 * u) l := by
      intro u
      let A : ℝ := ∏ i ∈ Finset.range m,
        (((u + 1 + i : ℕ) : ℝ) * (((l + u + i : ℕ) : ℝ) + 3 / 2))
      have hQu1 : Q (u + 1) =
          A * (((u + 1 + m : ℕ) : ℝ) * (((l + (u + 1) + m : ℕ) : ℝ) + 3 / 2 - 1)) := by
        dsimp only [Q, A]
        rw [Finset.prod_range_succ]
        congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          push_cast; ring
        · push_cast; ring
      have hQu : Q u = A * (((u : ℕ) : ℝ) * (((l + u : ℕ) : ℝ) + 1 / 2)) := by
        dsimp only [Q, A]
        rw [Finset.prod_range_succ']
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        push_cast; ring
      have hcoeff : legendreDerivCoeff r (l + r + 2 * u) l = A / (m.factorial : ℝ) := by
        have heu : Even ((l + r + 2 * u) - l - r) := ⟨u, by omega⟩
        have hdivu : ((l + r + 2 * u) - l - r) / 2 = u := by omega
        rw [legendreDerivCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hr, by omega, heu⟩ h),
          hdivu, hm, Nat.add_sub_cancel]
      have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hmf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      rw [← sub_div, hQu1, hQu, hcoeff, Nat.factorial_succ, hm]
      push_cast
      field_simp [hm1_ne, hmf_ne]
      ring
    have htele : ∑ u ∈ Finset.range (M + 1),
        (((l + r + 2 * u : ℕ) : ℝ) + 1 / 2) * legendreDerivCoeff r (l + r + 2 * u) l =
        legendreDerivCoeff (r + 1) k l := by
      simp_rw [← hQ_step, Finset.sum_range_sub (fun u ↦ Q u / ((m + 1).factorial : ℝ)) (M + 1),
        hQ0, zero_div, sub_zero]
      rw [legendreDerivCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, hkl, he⟩ h),
        Nat.add_sub_cancel, hm]
      have hM_eq : (k - l - (m + 1 + 1)) / 2 = M := by rw [← hm]
      rw [hM_eq]
      dsimp only [Q]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      push_cast; ring
    rw [← htele]
    refine Finset.sum_nbij' (fun u ↦ l + r + 2 * u) (fun j ↦ (j - l - r) / 2)
      ?_ ?_ ?_ ?_ ?_
    · intro u hu
      have huM : u ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      exact ⟨l + r + M + u, by omega⟩
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hj_ico, hodd⟩
      rcases Finset.mem_Ico.mp hj_ico with ⟨hjr, hjk⟩
      have hev : Even (j - l - r) := by
        rcases (odd_add_iff_even_sub hjk).mp hodd with ⟨a, ha⟩
        exact ⟨M - a, by omega⟩
      rcases hev with ⟨u, hu⟩
      exact Finset.mem_range.mpr (by omega)
    · intro u _
      omega
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hj_ico, hodd⟩
      rcases Finset.mem_Ico.mp hj_ico with ⟨hjr, hjk⟩
      have hev : Even (j - l - r) := by
        rcases (odd_add_iff_even_sub hjk).mp hodd with ⟨a, ha⟩
        exact ⟨M - a, by omega⟩
      rcases hev with ⟨u, hu⟩
      omega
    · intro _ _
      rfl
  · have hnot : ¬(1 ≤ r + 1 ∧ l + (r + 1) ≤ k ∧ Even (k - l - (r + 1))) := fun h ↦
      hcond ⟨h.2.1, h.2.2⟩
    rw [legendreDerivCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rcases Finset.mem_filter.mp hj with ⟨hj_ico, hodd⟩
    rcases Finset.mem_Ico.mp hj_ico with ⟨hjr, hjk⟩
    have hj_odd : Odd (j - l - r) := by
      by_contra hnot_odd
      have hj_even : Even (j - l - r) := Nat.not_odd_iff_even.mp hnot_odd
      obtain ⟨hkl, hke, _⟩ := (odd_add_and_even_sub_iff hjr hjk).mp ⟨hodd, hj_even⟩
      exact hcond ⟨hkl, hke⟩
    rw [legendreDerivCoeff_eq_zero_of_odd hj_odd, mul_zero]

/-- **Higher-order iterated derivative expansion** for orthonormal Legendre polynomials: for
`1 ≤ r`, `derivative^[r] (orthonormalLegendre k)` expands in
`{orthonormalLegendre l | l ≤ k - r}` with explicit weights
`Real.sqrt (l + 1 / 2) * legendreDerivCoeff r k l`. -/
theorem iterate_derivative_orthonormalLegendre_eq_sum {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    derivative^[r] (orthonormalLegendre k) =
      C ((2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2)) *
        ∑ l ∈ Finset.range (k + 1 - r),
          C (Real.sqrt ((l : ℝ) + 1 / 2) * legendreDerivCoeff r k l) *
            orthonormalLegendre l := by
  induction r, hr using Nat.le_induction generalizing k with
  | base =>
    rw [Function.iterate_one, derivative_orthonormalLegendre_eq_sum,
      pow_one, Nat.add_sub_cancel]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l + 1 ≤ k := Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hl)
    split_ifs with hodd
    · have he := (odd_add_iff_even_sub (Nat.lt_of_add_one_le hlk)).mp hodd
      rw [legendreDerivCoeff_one hlk he, mul_one]
    · have hj_odd : Odd (k - l - 1) := by
        by_contra hnot
        exact hodd (odd_add_of_even_sub_succ hlk (Nat.not_odd_iff_even.mp hnot))
      rw [legendreDerivCoeff_eq_zero_of_odd hj_odd, mul_zero, map_zero, zero_mul]
  | @succ r hr ih =>
    rw [Function.iterate_succ_apply, derivative_orthonormalLegendre_eq_sum,
      iterate_derivative_C_mul, iterate_derivative_sum]
    have hpow : (2 * Real.sqrt ((k : ℝ) + 1 / 2)) * (2 : ℝ) ^ r =
        (2 : ℝ) ^ (r + 1) * Real.sqrt ((k : ℝ) + 1 / 2) := by
      rw [pow_succ]; ring
    have hfilter :
        ∑ j ∈ Finset.range k, derivative^[r]
            (if Odd (k + j) then C (Real.sqrt ((j : ℝ) + 1 / 2)) * orthonormalLegendre j
             else 0) =
          C ((2 : ℝ) ^ r) *
            ∑ j ∈ (Finset.range k).filter (fun j ↦ Odd (k + j)),
              ∑ l ∈ Finset.range (j + 1 - r),
                C (Real.sqrt ((l : ℝ) + 1 / 2) *
                  (((j : ℝ) + 1 / 2) * legendreDerivCoeff r j l)) * orthonormalLegendre l := by
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · rw [iterate_derivative_C_mul, ih j, ← mul_assoc, ← C_mul,
          mul_left_comm (Real.sqrt ((j : ℝ) + 1 / 2)) ((2 : ℝ) ^ r),
          Real.mul_self_sqrt (by positivity), C_mul, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← mul_assoc, ← C_mul]
        congr 2; ring
      · simp
    have hswap :
        ∑ j ∈ (Finset.range k).filter (fun j ↦ Odd (k + j)),
          ∑ l ∈ Finset.range (j + 1 - r),
            C (Real.sqrt ((l : ℝ) + 1 / 2) * (((j : ℝ) + 1 / 2) * legendreDerivCoeff r j l)) *
              orthonormalLegendre l =
          ∑ l ∈ Finset.range (k + 1 - (r + 1)),
            C (Real.sqrt ((l : ℝ) + 1 / 2) * legendreDerivCoeff (r + 1) k l) *
              orthonormalLegendre l := by
      have hext :
          ∑ j ∈ (Finset.range k).filter (fun j ↦ Odd (k + j)),
            ∑ l ∈ Finset.range (j + 1 - r),
              C (Real.sqrt ((l : ℝ) + 1 / 2) *
                (((j : ℝ) + 1 / 2) * legendreDerivCoeff r j l)) * orthonormalLegendre l =
            ∑ j ∈ (Finset.range k).filter (fun j ↦ Odd (k + j)),
              ∑ l ∈ Finset.range (k + 1 - (r + 1)),
                C (Real.sqrt ((l : ℝ) + 1 / 2) *
                  (((j : ℝ) + 1 / 2) * legendreDerivCoeff r j l)) * orthonormalLegendre l := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hlnot ↦ ?_
        have hlt : j < l + r := by
          rw [Finset.mem_range] at hlnot; omega
        rw [legendreDerivCoeff_eq_zero_of_lt hlt, mul_zero, mul_zero, map_zero, zero_mul]
      rw [hext, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [legendreDerivCoeff_succ hr]
      have hico :
          ∑ j ∈ (Finset.range k).filter (fun j ↦ Odd (k + j)),
            C (Real.sqrt ((l : ℝ) + 1 / 2) * (((j : ℝ) + 1 / 2) * legendreDerivCoeff r j l)) *
              orthonormalLegendre l =
            ∑ j ∈ (Finset.Ico (l + r) k).filter (fun j ↦ Odd (k + j)),
              C (Real.sqrt ((l : ℝ) + 1 / 2) * (((j : ℝ) + 1 / 2) * legendreDerivCoeff r j l)) *
                orthonormalLegendre l := by
        refine (Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)).symm
        · rcases Finset.mem_filter.mp hj with ⟨hj_ico, hodd⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hj_ico).2, hodd⟩
        · rcases Finset.mem_filter.mp hj with ⟨hj_rng, hodd⟩
          have hlt : j < l + r := by
            by_contra hle
            exact hnot (Finset.mem_filter.mpr
              ⟨Finset.mem_Ico.mpr ⟨not_lt.mp hle, Finset.mem_range.mp hj_rng⟩, hodd⟩)
          rw [legendreDerivCoeff_eq_zero_of_lt hlt, mul_zero, mul_zero, map_zero, zero_mul]
      rw [hico, ← Finset.sum_mul, ← map_sum, ← Finset.mul_sum]
    rw [hfilter, ← mul_assoc, ← C_mul, hpow, hswap]

/-- Pointwise evaluation form of `iterate_derivative_orthonormalLegendre_eq_sum`. -/
theorem eval_iterate_derivative_orthonormalLegendre_eq_sum
    {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (t : ℝ) :
    (derivative^[r] (orthonormalLegendre k)).eval t =
      (2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) *
        ∑ l ∈ Finset.range (k + 1 - r),
          Real.sqrt ((l : ℝ) + 1 / 2) * legendreDerivCoeff r k l *
            (orthonormalLegendre l).eval t := by
  have h := congrArg (eval t) (iterate_derivative_orthonormalLegendre_eq_sum hr k)
  simpa only [eval_mul, eval_C, eval_finsetSum] using h

/-- Sharp upper bound `legendreDerivCoeff r k l ≤ k ^ (2 * (r - 1)) / (r - 1)!` for `1 ≤ r`. -/
theorem legendreDerivCoeff_le {r : ℕ} (hr : 1 ≤ r) (k l : ℕ) :
    legendreDerivCoeff r k l ≤ (k : ℝ) ^ (2 * (r - 1)) / ((r - 1).factorial : ℝ) := by
  rw [legendreDerivCoeff_def]
  simp only [hr, true_and]
  split_ifs with hcond
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    rcases hcond with ⟨hkl, he⟩
    have hm2 : 2 * ((k - l - r) / 2) = k - l - r := by
      rcases he with ⟨m, hm⟩; omega
    have hprod : ∏ i ∈ Finset.range (r - 1),
        ((((k - l - r) / 2 + 1 + i : ℕ) : ℝ) *
          (((l + (k - l - r) / 2 + i : ℕ) : ℝ) + 3 / 2)) ≤
        ∏ _i ∈ Finset.range (r - 1), ((k : ℝ) ^ 2) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
      have hir : i < r - 1 := Finset.mem_range.mp hi
      have hf1 : (((k - l - r) / 2 + 1 + i : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (by omega : (k - l - r) / 2 + 1 + i ≤ k)
      have hf2 : (((l + (k - l - r) / 2 + i : ℕ) : ℝ) + 3 / 2) ≤ (k : ℝ) := by
        have hnat : 2 * (l + (k - l - r) / 2 + i) + 3 ≤ 2 * k := by omega
        have hreal : (2 : ℝ) * ((l + (k - l - r) / 2 + i : ℕ) : ℝ) + 3 ≤ 2 * (k : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hsq : (k : ℝ) * (k : ℝ) = (k : ℝ) ^ 2 := by ring
      rw [← hsq]
      exact mul_le_mul hf1 hf2 (by positivity) (by positivity)
    refine hprod.trans_eq ?_
    rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
  · positivity

/-- Coarser power bound `legendreDerivCoeff r k l ≤ k ^ (2 * (r - 1))` for `1 ≤ r`. -/
theorem legendreDerivCoeff_le_pow {r : ℕ} (hr : 1 ≤ r) (k l : ℕ) :
    legendreDerivCoeff r k l ≤ (k : ℝ) ^ (2 * (r - 1)) :=
  (legendreDerivCoeff_le hr k l).trans
    (div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos _)))

/-- Sharp lower bound on `legendreDerivCoeff r k l` when `1 ≤ r`, `l + r ≤ k`, and
`Even (k - l - r)`. -/
theorem legendreDerivCoeff_ge {r k l : ℕ} (hr : 1 ≤ r) (hkl : l + r ≤ k)
    (he : Even (k - l - r)) :
    ((((k - l - r) / 2 + 1 : ℕ) : ℝ) * (((l + (k - l - r) / 2 : ℕ) : ℝ) + 3 / 2)) ^ (r - 1) /
        ((r - 1).factorial : ℝ) ≤
      legendreDerivCoeff r k l := by
  rw [legendreDerivCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hr, hkl, he⟩ h)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hconst : ((((k - l - r) / 2 + 1 : ℕ) : ℝ) *
      (((l + (k - l - r) / 2 : ℕ) : ℝ) + 3 / 2)) ^ (r - 1) =
      ∏ _i ∈ Finset.range (r - 1),
        ((((k - l - r) / 2 + 1 : ℕ) : ℝ) * (((l + (k - l - r) / 2 : ℕ) : ℝ) + 3 / 2)) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hconst]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
  have hf1 : (((k - l - r) / 2 + 1 : ℕ) : ℝ) ≤ (((k - l - r) / 2 + 1 + i : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right _ i
  have hf2 : (((l + (k - l - r) / 2 : ℕ) : ℝ) + 3 / 2) ≤
      (((l + (k - l - r) / 2 + i : ℕ) : ℝ) + 3 / 2) := by
    have hle : l + (k - l - r) / 2 ≤ l + (k - l - r) / 2 + i := Nat.le_add_right _ i
    linarith [show ((l + (k - l - r) / 2 : ℕ) : ℝ) ≤ (l + (k - l - r) / 2 + i : ℕ) by
      exact_mod_cast hle]
  exact mul_le_mul hf1 hf2 (by positivity) (by positivity)

/-- Concrete lower bound `((N^2 / 8) ^ (r - 1)) / (r - 1)! ≤ legendreDerivCoeff r k l` for
`1 ≤ r`, `1 ≤ N`, `N + r ≤ k`, `l ≤ min N (N / 2 + 1)`, and `Even (k - l - r)`. -/
theorem legendreDerivCoeff_ge_of_le_half {r k l N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    (hk : N + r ≤ k) (hl : l ≤ min N (N / 2 + 1)) (he : Even (k - l - r)) :
    ((N : ℝ) ^ 2 / 8) ^ (r - 1) / ((r - 1).factorial : ℝ) ≤ legendreDerivCoeff r k l := by
  have hlN : l ≤ N := hl.trans (min_le_left _ _)
  have hlhalf : l ≤ N / 2 + 1 := hl.trans (min_le_right _ _)
  have hkl : l + r ≤ k := by omega
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity))
    (legendreDerivCoeff_ge hr hkl he)
  have hm2 : 2 * ((k - l - r) / 2) = k - l - r := by
    rcases he with ⟨m, hm⟩; omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hf1 : (N : ℝ) / 4 ≤ (((k - l - r) / 2 + 1 : ℕ) : ℝ) := by
    have hnat : N ≤ 4 * ((k - l - r) / 2 + 1) := by omega
    have hcast : (N : ℝ) ≤ 4 * (((k - l - r) / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hf2 : (N : ℝ) / 2 ≤ (((l + (k - l - r) / 2 : ℕ) : ℝ) + 3 / 2) := by
    have hnat : N ≤ 2 * (l + (k - l - r) / 2) + 3 := by omega
    have hcast : (N : ℝ) ≤ 2 * (((l + (k - l - r) / 2 : ℕ) : ℝ) + 3 / 2) := by
      have hcast' : (N : ℝ) ≤ 2 * ((l + (k - l - r) / 2 : ℕ) : ℝ) + 3 := by exact_mod_cast hnat
      linarith
    linarith
  have hprod : (N : ℝ) ^ 2 / 8 ≤
      (((k - l - r) / 2 + 1 : ℕ) : ℝ) * (((l + (k - l - r) / 2 : ℕ) : ℝ) + 3 / 2) := by
    have hmul := mul_le_mul hf1 hf2 (div_pos hN_pos two_pos).le (by positivity)
    linarith [show (N : ℝ) / 4 * ((N : ℝ) / 2) = (N : ℝ) ^ 2 / 8 by ring]
  exact pow_le_pow_left₀ (div_pos (pow_pos hN_pos 2) (by norm_num)).le hprod (r - 1)

end IteratedDerivativeExpansion

section EndpointBoundsAndAnalyticBridge

/-- Exact `r`-th derivative of the degree-`r` orthonormal Legendre polynomial. -/
theorem iterate_derivative_orthonormalLegendre_self (r : ℕ) :
    derivative^[r] (orthonormalLegendre r) =
      C (Real.sqrt ((r : ℝ) + 1 / 2) / (2 : ℝ) ^ r * ((2 * r).factorial : ℝ) /
        (r.factorial : ℝ)) := by
  rw [orthonormalLegendre_eq_add_half, iterate_derivative_C_mul, legendre_map_eq_gegenbauerPoly r,
    iterate_derivative_gegenbauerPoly (1 / 2) le_rfl, Nat.sub_self, gegenbauerPoly_zero,
    mul_one, ← C_mul, ascPochhammer_eval_half r]
  have h2 : (2 : ℝ) ^ r ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ r = (2 : ℝ) ^ r * (2 : ℝ) ^ r := by rw [← mul_pow]; norm_num
  have hrf : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  congr 1
  rw [h4]
  field_simp [h2, hrf]

/-- Pointwise evaluation of `derivative^[r] (orthonormalLegendre r)`. -/
theorem eval_iterate_derivative_orthonormalLegendre_self (r : ℕ) (t : ℝ) :
    (derivative^[r] (orthonormalLegendre r)).eval t =
      Real.sqrt ((r : ℝ) + 1 / 2) / (2 : ℝ) ^ r * ((2 * r).factorial : ℝ) /
        (r.factorial : ℝ) := by
  rw [iterate_derivative_orthonormalLegendre_self, eval_C]

private lemma iterate_derivative_legendre_map_eval_one {r k : ℕ} (h : r ≤ k) :
    (derivative^[r] ((legendre k).map (algebraMap ℚ ℝ))).eval 1 =
      ((k + r).factorial : ℝ) /
        ((2 : ℝ) ^ r * (r.factorial : ℝ) * ((k - r).factorial : ℝ)) := by
  rw [legendre_map_eq_gegenbauerPoly k, iterate_derivative_gegenbauerPoly (1 / 2) h, eval_mul,
    eval_C, eval_one_gegenbauerPoly, ascPochhammer_eval_half r]
  have harg : ((k - r : ℕ) : ℝ) + 2 * (1 / 2 + (r : ℝ)) - 1 = ((k + r : ℕ) : ℝ) := by
    rw [Nat.cast_sub h, Nat.cast_add]; ring
  rw [harg, Ring.choose_natCast]
  have hchoose : ((k + r).choose (k - r) : ℝ) * ((k - r)! : ℝ) * ((2 * r)! : ℝ) =
      ((k + r)! : ℝ) := by
    have hnat : (k + r).choose (k - r) * (k - r)! * (2 * r)! = (k + r)! := by
      have hle : k - r ≤ k + r := by omega
      have hsub : k + r - (k - r) = 2 * r := by omega
      rw [← hsub]
      exact Nat.choose_mul_factorial_mul_factorial hle
    exact_mod_cast hnat
  have h2r : ((2 * r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkr : ((k - r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2p : (2 : ℝ) ^ r ≠ 0 := by positivity
  have h4p : (4 : ℝ) ^ r = (2 : ℝ) ^ r * (2 : ℝ) ^ r := by rw [← mul_pow]; norm_num
  rw [h4p]
  field_simp [h2r, hkr, hrf, h2p]
  linear_combination hchoose

/-- Exact right-endpoint value at `1` of the `r`-th derivative of `orthonormalLegendre k` for
`r ≤ k`. -/
theorem iterate_derivative_orthonormalLegendre_eval_one {r k : ℕ} (h : r ≤ k) :
    (derivative^[r] (orthonormalLegendre k)).eval 1 =
      Real.sqrt ((k : ℝ) + 1 / 2) * ((k + r).factorial : ℝ) /
        ((2 : ℝ) ^ r * (r.factorial : ℝ) * ((k - r).factorial : ℝ)) := by
  rw [orthonormalLegendre_eq_add_half, iterate_derivative_C_mul, eval_mul, eval_C,
    iterate_derivative_legendre_map_eval_one h]
  ring

/-- Strict positivity of `(derivative^[r] (orthonormalLegendre k)).eval 1` for `r ≤ k`. -/
theorem iterate_derivative_orthonormalLegendre_eval_one_pos {r k : ℕ} (h : r ≤ k) :
    0 < (derivative^[r] (orthonormalLegendre k)).eval 1 := by
  rw [iterate_derivative_orthonormalLegendre_eval_one h]
  positivity

/-- Uniform supremum bound on `[-1, 1]` for every `r`-th derivative (`1 ≤ r`) of
`orthonormalLegendre k`, attained at the right endpoint `t = 1`. -/
theorem abs_eval_iterate_derivative_orthonormalLegendre_le_eval_one {r : ℕ} (hr : 1 ≤ r) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(derivative^[r] (orthonormalLegendre k)).eval t| ≤
      (derivative^[r] (orthonormalLegendre k)).eval 1 := by
  rw [eval_iterate_derivative_orthonormalLegendre_eq_sum hr k t,
    eval_iterate_derivative_orthonormalLegendre_eq_sum hr k 1, abs_mul,
    abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (legendreDerivCoeff_nonneg r k l), mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (legendreDerivCoeff_nonneg r k l)) (Real.sqrt_nonneg _)
  simpa only [eval_one_orthonormalLegendre_add_half] using
    abs_eval_orthonormalLegendre_le_add_half l ht

/-- Analytic `iteratedDeriv` bridge for `orthonormalLegendre k`. -/
theorem iteratedDeriv_eval_orthonormalLegendre (r k : ℕ) (t : ℝ) :
    iteratedDeriv r (fun x ↦ (orthonormalLegendre k).eval x) t =
      (derivative^[r] (orthonormalLegendre k)).eval t :=
  congrFun ((orthonormalLegendre k).iteratedDeriv r) t

end EndpointBoundsAndAnalyticBridge

section Witnesses

/-- Concrete nonzero connection coefficient witness: `legendreDerivCoeff 2 2 0 = 3 / 2`. -/
theorem legendreDerivCoeff_two_two_zero : legendreDerivCoeff 2 2 0 = 3 / 2 := by
  rw [legendreDerivCoeff_def]
  norm_num

/-- Concrete parity-vanishing witness: `legendreDerivCoeff 2 3 0 = 0`. -/
theorem legendreDerivCoeff_two_three_zero : legendreDerivCoeff 2 3 0 = 0 := by
  exact legendreDerivCoeff_eq_zero_of_odd ⟨0, by norm_num⟩

/-- Concrete second-derivative witness:
`derivative^[2] (orthonormalLegendre 2) = C (3 * Real.sqrt (5 / 2))`. -/
theorem iterate_derivative_orthonormalLegendre_two_self :
    derivative^[2] (orthonormalLegendre 2) = C (3 * Real.sqrt (5 / 2)) := by
  rw [iterate_derivative_orthonormalLegendre_self]
  norm_num
  rw [← C_mul]
  congr 1
  ring

end Witnesses

end Polynomial
