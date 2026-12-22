module

public import PaperLib.NumericalAnalysis.Approximation.CardinalBSpline.Basis
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Lagrange

import PaperLib.NumericalAnalysis.Approximation.BSplineRiesz.Marsden
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Speleers Symmetric Quasi-Interpolation and Cell-Average Cardinal B-Spline Identities

Develops centered Marsden polynomials (`BSpline.centeredMarsdenPoly`), centered de Boor--Fix dual
functionals (`BSpline.centeredDeBoorFix`), symmetric Speleers stencil weights and
quasi-interpolation operators (`BSpline.speleersNodes`, `BSpline.speleersWeight`,
`BSpline.speleersQuasiInterp`),
exact degree-$p$ polynomial reproduction, and cell-average B-spline and coefficient preservation
identities (`BSpline.cellAverage`, `BSpline.cellAveragePoly`).

## Main declarations

* `BSpline.centeredMarsdenPoly`, `BSpline.centeredDeBoorFix`, `BSpline.speleersNodes`,
  `BSpline.speleersWeight`, `BSpline.speleersLinear`, `BSpline.speleersFunctional`,
  `BSpline.speleersQuasiInterp`, `BSpline.speleersWeight_neg`, `BSpline.speleersWeight_low_deg`,
  `BSpline.speleersWeight_deg_four_five`, `BSpline.speleersQuasiInterp_poly_eq`,
  `BSpline.exists_not_speleersQuasiInterp_poly_eq_of_odd`
* `BSpline.cellAverage`, `BSpline.cellAveragePoly`,
  `BSpline.speleersQuasiInterp_succ_cellAverage_eq`,
  `BSpline.speleersFunctional_succ_cellAverage_eq_of_deg_le`,
  `BSpline.speleersFunctional_succ_cellAverage_eq_of_even`,
  `BSpline.exists_speleersFunctional_succ_cellAverage_ne_of_odd`

## References

* Dionisio F. Yáñez, *Numerical integration rules based on B-spline bases*, arXiv:2405.11469
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial Finset
open scoped Polynomial
open MeasureTheory hiding integral_add integral_sub integral_const_mul integral_finsetSum
  integral_zero

namespace BSpline

/-! ### 3. Centered Marsden Polynomial, Speleers Weights, and Polynomial Reproduction -/

/-- Centered Marsden polynomial `∏_{r=1}^p ((r - (p + 1) / 2) - X)`. -/
noncomputable def centeredMarsdenPoly (p : ℕ) : ℝ[X] :=
  ∏ r ∈ Finset.Icc 1 p, (C ((r : ℝ) - ((p : ℝ) + 1) / 2) - X)

theorem centeredMarsdenPoly_def (p : ℕ) :
    centeredMarsdenPoly p = ∏ r ∈ Finset.Icc 1 p, (C ((r : ℝ) - ((p : ℝ) + 1) / 2) - X) := rfl

@[simp, grind =] theorem centeredMarsdenPoly_zero : centeredMarsdenPoly 0 = 1 := by
  simp [centeredMarsdenPoly_def]

theorem centeredMarsdenPoly_eval (p : ℕ) (y : ℝ) :
    (centeredMarsdenPoly p).eval y = ∏ r ∈ Finset.Icc 1 p, ((r : ℝ) - ((p : ℝ) + 1) / 2 - y) := by
  rw [centeredMarsdenPoly_def, eval_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by simp

private lemma poly_eq_of_eval {f g : ℝ[X]} (h : ∀ x : ℝ, f.eval x = g.eval x) : f = g :=
  eq_of_infinite_eval_eq f g (Set.infinite_univ.mono fun x _ ↦ h x)

theorem centeredMarsdenPoly_comp_neg (p : ℕ) :
    (centeredMarsdenPoly p).comp (-X) = (-1 : ℝ[X]) ^ p * centeredMarsdenPoly p := by
  rw [centeredMarsdenPoly_def, Polynomial.prod_comp]
  have hflip : ∏ r ∈ Finset.Icc 1 p, (C ((r : ℝ) - ((p : ℝ) + 1) / 2) - X).comp (-X) =
      ∏ r ∈ Finset.Icc 1 p, (-(C ((r : ℝ) - ((p : ℝ) + 1) / 2) - X)) := by
    refine Finset.prod_bij (fun r _ ↦ p + 1 - r)
      (fun r hr ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).2; omega,
        by have := (Finset.mem_Icc.mp hr).1; omega⟩)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by
        have := (Finset.mem_Icc.mp hr₁).2; have := (Finset.mem_Icc.mp hr₂).2; omega)
      (fun r hr ↦ ⟨p + 1 - r, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).2; omega,
        by have := (Finset.mem_Icc.mp hr).1; omega⟩, by
        have := (Finset.mem_Icc.mp hr).2; omega⟩)
      (fun r hr ↦ poly_eq_of_eval fun x ↦ by
        have hr2 := (Finset.mem_Icc.mp hr).2
        have hc : ((p + 1 - r : ℕ) : ℝ) = (p : ℝ) + 1 - (r : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        simp only [eval_comp, eval_sub, eval_C, eval_X, eval_neg, hc]; ring)
  rw [hflip, Finset.prod_neg, Nat.card_Icc, Nat.add_sub_cancel]

private lemma centeredMarsdenPoly_coeff_top (p : ℕ) :
    (centeredMarsdenPoly p).coeff p = (-1 : ℝ) ^ p := by
  let Q : ℝ[X] := ∏ r ∈ Finset.Icc 1 p, (X - C ((r : ℝ) - ((p : ℝ) + 1) / 2))
  have hdeg : Q.natDegree = p := by
    dsimp [Q]; rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc,
      Nat.add_sub_cancel]
  have hQ : Q.coeff p = 1 :=
    hdeg ▸ (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _).coeff_natDegree
  rw [show centeredMarsdenPoly p = C ((-1 : ℝ) ^ p) * Q from by
      rw [centeredMarsdenPoly_def, show ∏ r ∈ Finset.Icc 1 p, (C ((r : ℝ) - ((p : ℝ) + 1) / 2) - X)
          = ∏ r ∈ Finset.Icc 1 p, -(X - C ((r : ℝ) - ((p : ℝ) + 1) / 2)) from
          Finset.prod_congr rfl fun _ _ ↦ by ring,
        Finset.prod_neg, Nat.card_Icc, Nat.add_sub_cancel, C_pow, C_neg, C_1],
    coeff_C_mul, hQ, mul_one]

private lemma iterate_derivative_comp_neg_X (P : ℝ[X]) (m : ℕ) :
    derivative^[m] (P.comp (-X)) = (-1 : ℝ[X]) ^ m * (derivative^[m] P).comp (-X) := by
  induction m generalizing P with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, show (-1 : ℝ[X]) ^ m = C ((-1 : ℝ) ^ m) by simp,
      derivative_C_mul, derivative_comp, derivative_neg, derivative_X,
      Function.iterate_succ_apply']
    exact poly_eq_of_eval fun x ↦ by
      simp only [eval_mul, eval_C, eval_pow, eval_neg, eval_one, eval_comp, eval_X]; ring

private lemma iterate_derivative_eval_zero (P : ℝ[X]) (m : ℕ) :
    (derivative^[m] P).eval 0 = (m.factorial : ℝ) * P.coeff m := by
  have h := congrArg (fun g : ℝ[X] ↦ g.coeff 0)
    (congrFun (factorial_smul_hasseDeriv (R := ℝ) (k := m)) P)
  rw [← Polynomial.coeff_zero_eq_eval_zero]; simpa [hasseDeriv_coeff] using h.symm

/-- Vanishing of opposite-parity derivatives of `BSpline.centeredMarsdenPoly p` at `0`. -/
theorem iterate_derivative_centeredMarsdenPoly_eval_zero_eq_zero {p m : ℕ}
    (hpar : p % 2 ≠ m % 2) : (derivative^[m] (centeredMarsdenPoly p)).eval 0 = 0 := by
  have h := congrArg (fun g : ℝ[X] ↦ (derivative^[m] g).eval 0) (centeredMarsdenPoly_comp_neg p)
  rw [iterate_derivative_comp_neg_X, show derivative^[m] ((-1 : ℝ[X]) ^ p * centeredMarsdenPoly p) =
      (-1 : ℝ[X]) ^ p * derivative^[m] (centeredMarsdenPoly p) from by
      rw [show (-1 : ℝ[X]) ^ p = C ((-1 : ℝ) ^ p) by simp, iterate_derivative_C_mul]] at h
  simp only [eval_mul, eval_pow, eval_neg, eval_one, eval_comp, eval_X, neg_zero] at h
  have hsign : (-1 : ℝ) ^ m = -(-1 : ℝ) ^ p := by
    rcases Nat.even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
      rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact absurd (by omega) hpar
    · rw [← two_mul, pow_mul]; simp [pow_add, pow_mul]
    · rw [← two_mul, pow_mul]; simp [pow_add, pow_mul]
    · exact absurd (by omega) hpar
  rw [hsign] at h
  exact (mul_eq_zero.mp (by linarith : (-1 : ℝ) ^ p *
    (derivative^[m] (centeredMarsdenPoly p)).eval 0 = 0)).resolve_left (pow_ne_zero p (by norm_num))

/-- Centered de Boor–Fix dual functional at `0` for `BSpline.cardinalBasis p`. -/
noncomputable def centeredDeBoorFix (p : ℕ) (f : ℝ[X]) : ℝ :=
  ∑ ν ∈ Finset.range (p + 1), ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ)) *
    ((derivative^[p - ν] (centeredMarsdenPoly p)).eval 0) * ((derivative^[ν] f).eval 0)

theorem centeredDeBoorFix_def (p : ℕ) (f : ℝ[X]) :
    centeredDeBoorFix p f = ∑ ν ∈ Finset.range (p + 1), ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ)) *
      ((derivative^[p - ν] (centeredMarsdenPoly p)).eval 0) * ((derivative^[ν] f).eval 0) := rfl

@[simp, grind =] theorem centeredDeBoorFix_zero (p : ℕ) : centeredDeBoorFix p 0 = 0 := by
  simp [centeredDeBoorFix_def]

theorem centeredDeBoorFix_add (p : ℕ) (f g : ℝ[X]) :
    centeredDeBoorFix p (f + g) = centeredDeBoorFix p f + centeredDeBoorFix p g := by
  simp only [centeredDeBoorFix_def, iterate_map_add, eval_add, mul_add, Finset.sum_add_distrib]

theorem centeredDeBoorFix_smul (p : ℕ) (c : ℝ) (f : ℝ[X]) :
    centeredDeBoorFix p (c • f) = c * centeredDeBoorFix p f := by
  simp only [centeredDeBoorFix_def, iterate_derivative_smul, eval_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem centeredDeBoorFix_sum {ι : Type*} (s : Finset ι) (p : ℕ) (g : ι → ℝ[X]) :
    centeredDeBoorFix p (∑ a ∈ s, g a) = ∑ a ∈ s, centeredDeBoorFix p (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, centeredDeBoorFix_add, ih, Finset.sum_insert ha]

theorem centeredDeBoorFix_eq_coeff_sum (p : ℕ) (f : ℝ[X]) :
    centeredDeBoorFix p f = ∑ ν ∈ Finset.range (p + 1),
      ((-1 : ℝ) ^ (p - ν) / ((p.choose ν : ℕ) : ℝ)) *
        (centeredMarsdenPoly p).coeff (p - ν) * f.coeff ν := by
  rw [centeredDeBoorFix_def]; refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hνle : ν ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
  rw [iterate_derivative_eval_zero, iterate_derivative_eval_zero]
  have hchoose : ((p - ν).factorial : ℝ) * (ν.factorial : ℝ) =
      (p.factorial : ℝ) / ((p.choose ν : ℕ) : ℝ) := by
    have hcr : ((p.choose ν : ℕ) : ℝ) * ((ν.factorial : ℝ) * ((p - ν).factorial : ℝ)) =
        (p.factorial : ℝ) := by
      exact_mod_cast (by simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hνle)
    have hne : ((p.choose ν : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hνle).ne'
    field_simp [hne]; linarith
  have hp0 : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hc0 : ((p.choose ν : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hνle).ne'
  rw [show (-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ) *
      (((p - ν).factorial : ℝ) * (centeredMarsdenPoly p).coeff (p - ν)) *
      ((ν.factorial : ℝ) * f.coeff ν) =
      (-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ) * (((p - ν).factorial : ℝ) * (ν.factorial : ℝ)) *
      (centeredMarsdenPoly p).coeff (p - ν) * f.coeff ν by ring, hchoose]
  field_simp [hp0, hc0]

theorem centeredDeBoorFix_comp_neg (p : ℕ) (f : ℝ[X]) :
    centeredDeBoorFix p (f.comp (-X)) = centeredDeBoorFix p f := by
  simp only [centeredDeBoorFix_def, iterate_derivative_comp_neg_X, eval_mul, eval_pow, eval_neg,
    eval_one, eval_comp, eval_X, neg_zero]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hνle : ν ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
  by_cases hpar : p % 2 = (p - ν) % 2
  · have hνeven : ν % 2 = 0 := by omega
    rw [← Nat.div_add_mod ν 2, hνeven, add_zero, pow_mul]; norm_num
  · rw [iterate_derivative_centeredMarsdenPoly_eval_zero_eq_zero hpar]; simp

theorem centeredDeBoorFix_eq_zero_of_odd (p : ℕ) {f : ℝ[X]} (hodd : f.comp (-X) = -f) :
    centeredDeBoorFix p f = 0 := by
  have h := centeredDeBoorFix_comp_neg p f
  rw [hodd, show (-f : ℝ[X]) = (-1 : ℝ) • f by simp, centeredDeBoorFix_smul] at h; linarith

/-- Symmetric integer interpolation stencil `{-⌊p/2⌋, ..., ⌊p/2⌋}`. -/
def speleersNodes (p : ℕ) : Finset ℤ := Finset.Icc (-((p / 2 : ℕ) : ℤ)) ((p / 2 : ℕ) : ℤ)

theorem speleersNodes_def (p : ℕ) :
    speleersNodes p = Finset.Icc (-((p / 2 : ℕ) : ℤ)) ((p / 2 : ℕ) : ℤ) := rfl

@[simp, grind =] theorem mem_speleersNodes (p : ℕ) (j : ℤ) :
    j ∈ speleersNodes p ↔ -((p / 2 : ℕ) : ℤ) ≤ j ∧ j ≤ ((p / 2 : ℕ) : ℤ) := Finset.mem_Icc

theorem neg_mem_speleersNodes_iff (p : ℕ) (j : ℤ) :
    -j ∈ speleersNodes p ↔ j ∈ speleersNodes p := by simp only [mem_speleersNodes]; omega

theorem card_speleersNodes (p : ℕ) : (speleersNodes p).card = 2 * (p / 2) + 1 := by
  rw [speleersNodes_def, Int.card_Icc]; omega

/-- Symmetric Speleers de Boor–Fix stencil weights `c_{p, j}` for `j : ℤ`. -/
noncomputable def speleersWeight (p : ℕ) (j : ℤ) : ℝ :=
  if j ∈ speleersNodes p then
    centeredDeBoorFix p (Lagrange.basis (speleersNodes p) (Int.cast : ℤ → ℝ) j)
  else 0

theorem speleersWeight_def (p : ℕ) :
    speleersWeight p = fun j ↦ if j ∈ speleersNodes p then
      centeredDeBoorFix p (Lagrange.basis (speleersNodes p) (Int.cast : ℤ → ℝ) j) else 0 := rfl

@[simp, grind =] theorem speleersWeight_apply (p : ℕ) (j : ℤ) :
    speleersWeight p j = if j ∈ speleersNodes p then
      centeredDeBoorFix p (Lagrange.basis (speleersNodes p) (Int.cast : ℤ → ℝ) j) else 0 := rfl

private lemma lagrange_basis_speleersNodes_comp_neg (p : ℕ) (j : ℤ) :
    (Lagrange.basis (speleersNodes p) (Int.cast : ℤ → ℝ) j).comp (-X) =
      Lagrange.basis (speleersNodes p) (Int.cast : ℤ → ℝ) (-j) := by
  rw [Lagrange.basis, Lagrange.basis, Polynomial.prod_comp]
  refine Finset.prod_bij (fun m _ ↦ -m) (fun m hm ↦ by
      rw [Finset.mem_erase] at hm ⊢; exact ⟨by omega, (neg_mem_speleersNodes_iff p m).mpr hm.2⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun m hm ↦ by
      rw [Finset.mem_erase] at hm
      exact ⟨-m, Finset.mem_erase.mpr ⟨by omega, (neg_mem_speleersNodes_iff p m).mpr hm.2⟩,
        neg_neg m⟩)
    (fun m hm ↦ poly_eq_of_eval fun x ↦ ?_)
  have hmj : (m : ℝ) ≠ (j : ℝ) := Int.cast_injective.ne (Finset.mem_erase.mp hm).1
  simp only [Lagrange.basisDivisor, eval_comp, eval_mul, eval_C, eval_sub, eval_X, eval_neg,
    Int.cast_neg]
  field_simp [sub_ne_zero.mpr hmj, show (-j : ℝ) - (-m : ℝ) = -((j : ℝ) - (m : ℝ)) by ring]; ring

/-- **Weight reflection symmetry**: `BSpline.speleersWeight p (-j) = BSpline.speleersWeight p j`. -/
theorem speleersWeight_neg (p : ℕ) (j : ℤ) : speleersWeight p (-j) = speleersWeight p j := by
  rw [speleersWeight_apply, speleersWeight_apply]
  by_cases hj : j ∈ speleersNodes p
  · rw [ite_eq_left ((neg_mem_speleersNodes_iff p j).mpr hj), ite_eq_left hj,
      ← lagrange_basis_speleersNodes_comp_neg, centeredDeBoorFix_comp_neg]
  · rw [ite_eq_right (fun h ↦ hj ((neg_mem_speleersNodes_iff p j).mp h)), ite_eq_right hj]

/-- Linear Speleers stencil functional `L_p(v) = ∑_{j ∈ speleersNodes p} c_{p, j} v(j)`. -/
noncomputable def speleersLinear (p : ℕ) (v : ℤ → ℝ) : ℝ :=
  ∑ j ∈ speleersNodes p, speleersWeight p j * v j

theorem speleersLinear_def (p : ℕ) :
    speleersLinear p = fun v ↦ ∑ j ∈ speleersNodes p, speleersWeight p j * v j := rfl

@[simp, grind =] theorem speleersLinear_apply (p : ℕ) (v : ℤ → ℝ) :
    speleersLinear p v = ∑ j ∈ speleersNodes p, speleersWeight p j * v j := rfl

theorem speleersLinear_add (p : ℕ) (v w : ℤ → ℝ) :
    speleersLinear p (v + w) = speleersLinear p v + speleersLinear p w := by
  simp only [speleersLinear_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem speleersLinear_smul (p : ℕ) (c : ℝ) (v : ℤ → ℝ) :
    speleersLinear p (c • v) = c * speleersLinear p v := by
  simp only [speleersLinear_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem speleersLinear_eq_centeredDeBoorFix_interpolate (p : ℕ) (v : ℤ → ℝ) :
    speleersLinear p v =
      centeredDeBoorFix p (Lagrange.interpolate (speleersNodes p) Int.cast v) := by
  rw [speleersLinear_apply, Lagrange.interpolate_apply, centeredDeBoorFix_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [speleersWeight_apply, ite_eq_left hj, ← smul_eq_C_mul, centeredDeBoorFix_smul, mul_comm]

private lemma nodal_speleersNodes_comp_neg (p : ℕ) :
    (Lagrange.nodal (speleersNodes p) (Int.cast : ℤ → ℝ)).comp (-X) =
      -Lagrange.nodal (speleersNodes p) (Int.cast : ℤ → ℝ) := by
  rw [Lagrange.nodal, Polynomial.prod_comp]
  have hflip : ∏ j ∈ speleersNodes p, (X - C (j : ℝ)).comp (-X) =
      ∏ j ∈ speleersNodes p, (-(X - C (j : ℝ))) := by
    refine Finset.prod_bij (fun j _ ↦ -j) (fun j hj ↦ (neg_mem_speleersNodes_iff p j).mpr hj)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨-j, (neg_mem_speleersNodes_iff p j).mpr hj, neg_neg j⟩)
      (fun j _ ↦ poly_eq_of_eval fun x ↦ by
        simp only [eval_comp, eval_sub, eval_X, eval_C, eval_neg, Int.cast_neg]; ring)
  rw [hflip, Finset.prod_neg, card_speleersNodes, pow_add, pow_mul]; norm_num

/-- On every polynomial `P` with `P.natDegree ≤ p`, `BSpline.speleersLinear p` evaluates to
`BSpline.centeredDeBoorFix p P`. -/
theorem speleersLinear_eval_eq_centeredDeBoorFix (p : ℕ) {P : ℝ[X]} (hP : P.natDegree ≤ p) :
    speleersLinear p (fun j : ℤ ↦ P.eval (j : ℝ)) = centeredDeBoorFix p P := by
  rw [speleersLinear_eq_centeredDeBoorFix_interpolate]
  have hinj : Set.InjOn (Int.cast : ℤ → ℝ) (speleersNodes p) := Int.cast_injective.injOn
  rcases Nat.mod_two_eq_zero_or_one p with hp | _
  · rw [← Lagrange.eq_interpolate hinj (by
      rw [card_speleersNodes, show 2 * (p / 2) + 1 = p + 1 by omega]
      exact (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hP)).trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self p)))]
  · let N : ℝ[X] := Lagrange.nodal (speleersNodes p) Int.cast
    let Q : ℝ[X] := P - C (P.coeff p) * N
    have hNdeg : N.natDegree = p := by
      dsimp [N]; rw [Lagrange.natDegree_nodal, card_speleersNodes]; omega
    have hQdeg_lt : Q.degree < (speleersNodes p).card := by
      rw [card_speleersNodes, show 2 * (p / 2) + 1 = p by omega]
      have hQdeg_le : Q.natDegree ≤ p :=
        (natDegree_sub_le _ _).trans (max_le hP ((natDegree_C_mul_le _ _).trans hNdeg.le))
      by_cases hQ0 : Q = 0
      · rw [hQ0, degree_zero]; exact WithBot.bot_lt_coe p
      · have hlt : Q.natDegree < p := lt_of_le_of_ne hQdeg_le fun heq ↦
          (by rw [← heq]; exact leadingCoeff_ne_zero.mpr hQ0 : Q.coeff p ≠ 0) (by
            dsimp only [Q]; rw [coeff_sub, coeff_C_mul, show N.coeff p = 1 from by
              rw [← hNdeg]; exact Lagrange.nodal_monic.coeff_natDegree, mul_one, sub_self])
        rw [degree_eq_natDegree hQ0]; exact WithBot.coe_lt_coe.mpr hlt
    rw [← Lagrange.eq_interpolate_of_eval_eq _ hinj hQdeg_lt fun j hj ↦ by
      dsimp [Q]
      rw [eval_sub, eval_mul, eval_C, Lagrange.eval_nodal_at_node hj, mul_zero, sub_zero]]
    dsimp [Q]; rw [sub_eq_add_neg, centeredDeBoorFix_add,
      show -(C (P.coeff p) * N) = (-P.coeff p) • N by simp [smul_eq_C_mul],
      centeredDeBoorFix_smul, centeredDeBoorFix_eq_zero_of_odd p
        (nodal_speleersNodes_comp_neg p), mul_zero, add_zero]

theorem sum_speleersWeight_eq_one (p : ℕ) : ∑ j ∈ speleersNodes p, speleersWeight p j = 1 := by
  have h := speleersLinear_eval_eq_centeredDeBoorFix p (P := (1 : ℝ[X])) (by simp)
  simp only [speleersLinear_apply, eval_one, mul_one] at h
  rw [h, centeredDeBoorFix_eq_coeff_sum, Finset.sum_eq_single 0]
  · simp only [tsub_zero, Nat.choose_zero_right, Nat.cast_one, div_one,
      centeredMarsdenPoly_coeff_top, AddMonoidAlgebra.coeff_one_zero (M := ℕ), mul_one]
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  · intro ν _ hν0; simp [coeff_one, hν0]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos p)) h0

private lemma speleersWeight_of_eq {p : ℕ} {j : ℤ} {S : Finset ℤ} {L M : ℝ[X]}
    (hj : j ∈ speleersNodes p) (hS : speleersNodes p = S)
    (hL : Lagrange.basis S Int.cast j = L) (hM : centeredMarsdenPoly p = M) :
    speleersWeight p j = ∑ ν ∈ Finset.range (p + 1),
      ((-1 : ℝ) ^ (p - ν) / ((p.choose ν : ℕ) : ℝ)) * M.coeff (p - ν) * L.coeff ν := by
  rw [speleersWeight_apply, ite_eq_left hj, hS, hL, centeredDeBoorFix_eq_coeff_sum, hM]

/-- Exact rational Speleers weights for degrees `p = 1, 2, 3`. -/
theorem speleersWeight_low_deg :
    speleersWeight 1 0 = 1 ∧
      speleersWeight 2 0 = 5 / 4 ∧ speleersWeight 2 1 = -1 / 8 ∧
      speleersWeight 3 0 = 4 / 3 ∧ speleersWeight 3 1 = -1 / 6 := by
  have hm2 : centeredMarsdenPoly 2 = X ^ 2 - C (1 / 4 : ℝ) := poly_eq_of_eval fun x ↦ by
    rw [centeredMarsdenPoly_eval, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.prod_pair (by decide)]; simp; ring
  have hm3 : centeredMarsdenPoly 3 = X - X ^ 3 := poly_eq_of_eval fun x ↦ by
    rw [centeredMarsdenPoly_eval, show Finset.Icc 1 3 = {1, 2, 3} by decide,
      Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; simp; ring
  have hw10 : speleersWeight 1 0 = 1 := by
    have h := sum_speleersWeight_eq_one 1
    rwa [show speleersNodes 1 = {0} by decide, Finset.sum_singleton] at h
  have hS2 : speleersNodes 2 = {-1, 0, 1} := by decide
  have hS3 : speleersNodes 3 = {-1, 0, 1} := by decide
  have hL1 : Lagrange.basis ({-1, 0, 1} : Finset ℤ) Int.cast 1 = C (1 / 2 : ℝ) * (X ^ 2 + X) :=
    poly_eq_of_eval fun x ↦ by
      rw [Lagrange.basis, show ({-1, 0, 1} : Finset ℤ).erase 1 = {-1, 0} by decide,
        Finset.prod_pair (by decide)]; simp [Lagrange.basisDivisor]; ring
  have hL0 : Lagrange.basis ({-1, 0, 1} : Finset ℤ) Int.cast 0 = 1 - X ^ 2 :=
    poly_eq_of_eval fun x ↦ by
      rw [Lagrange.basis, show ({-1, 0, 1} : Finset ℤ).erase 0 = {-1, 1} by decide,
        Finset.prod_pair (by decide)]; simp [Lagrange.basisDivisor]; ring
  refine ⟨hw10, ?_, ?_, ?_, ?_⟩ <;> [rw [speleersWeight_of_eq (by decide) hS2 hL0 hm2];
    rw [speleersWeight_of_eq (by decide) hS2 hL1 hm2];
    rw [speleersWeight_of_eq (by decide) hS3 hL0 hm3];
    rw [speleersWeight_of_eq (by decide) hS3 hL1 hm3]] <;>
    (simp [Finset.sum_range_succ, Nat.choose, coeff_X_pow, coeff_X, coeff_one]; norm_num)

/-- Exact rational Speleers weights for degrees `p = 4, 5`. -/
theorem speleersWeight_deg_four_five :
    speleersWeight 4 0 = 319 / 192 ∧ speleersWeight 4 1 = -107 / 288 ∧
      speleersWeight 4 2 = 47 / 1152 ∧ speleersWeight 5 0 = 73 / 40 ∧
      speleersWeight 5 1 = -7 / 15 ∧ speleersWeight 5 2 = 13 / 240 := by
  have hm4 : centeredMarsdenPoly 4 = X ^ 4 - C (5 / 2 : ℝ) * X ^ 2 + C (9 / 16 : ℝ) :=
    poly_eq_of_eval fun x ↦ by
      rw [centeredMarsdenPoly_eval, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_pair (by decide)]; simp; ring
  have hm5 : centeredMarsdenPoly 5 = -X ^ 5 + C (5 : ℝ) * X ^ 3 - C (4 : ℝ) * X :=
    poly_eq_of_eval fun x ↦ by
      rw [centeredMarsdenPoly_eval, show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide,
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; simp; ring
  have hS4 : speleersNodes 4 = {-2, -1, 0, 1, 2} := by decide
  have hS5 : speleersNodes 5 = {-2, -1, 0, 1, 2} := by decide
  have hL2 : Lagrange.basis ({-2, -1, 0, 1, 2} : Finset ℤ) Int.cast 2 =
      C (1 / 24 : ℝ) * (X ^ 4 + C 2 * X ^ 3 - X ^ 2 - C 2 * X) := poly_eq_of_eval fun x ↦ by
    rw [Lagrange.basis, show ({-2, -1, 0, 1, 2} : Finset ℤ).erase 2 = {-2, -1, 0, 1} by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    simp [Lagrange.basisDivisor]; ring
  have hL1 : Lagrange.basis ({-2, -1, 0, 1, 2} : Finset ℤ) Int.cast 1 =
      C (1 / 6 : ℝ) * (-X ^ 4 - X ^ 3 + C 4 * X ^ 2 + C 4 * X) := poly_eq_of_eval fun x ↦ by
    rw [Lagrange.basis, show ({-2, -1, 0, 1, 2} : Finset ℤ).erase 1 = {-2, -1, 0, 2} by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    simp [Lagrange.basisDivisor]; ring
  have hL0 : Lagrange.basis ({-2, -1, 0, 1, 2} : Finset ℤ) Int.cast 0 =
      C (1 / 4 : ℝ) * (X ^ 4 - C 5 * X ^ 2 + C 4) := poly_eq_of_eval fun x ↦ by
    rw [Lagrange.basis, show ({-2, -1, 0, 1, 2} : Finset ℤ).erase 0 = {-2, -1, 1, 2} by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    simp [Lagrange.basisDivisor]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> [rw [speleersWeight_of_eq (by decide) hS4 hL0 hm4];
    rw [speleersWeight_of_eq (by decide) hS4 hL1 hm4];
    rw [speleersWeight_of_eq (by decide) hS4 hL2 hm4];
    rw [speleersWeight_of_eq (by decide) hS5 hL0 hm5];
    rw [speleersWeight_of_eq (by decide) hS5 hL1 hm5];
    rw [speleersWeight_of_eq (by decide) hS5 hL2 hm5]] <;>
    (simp [Finset.sum_range_succ, Nat.choose, coeff_X_pow, coeff_X]; norm_num)

/-- Point-sampled Speleers coefficient functional `L_p(f((n + ·) h))`. -/
noncomputable def speleersFunctional (p : ℕ) (f : ℝ → ℝ) (h : ℝ) (n : ℤ) : ℝ :=
  speleersLinear p (fun j ↦ f (((n + j : ℤ) : ℝ) * h))

theorem speleersFunctional_def (p : ℕ) (f : ℝ → ℝ) (h : ℝ) :
    speleersFunctional p f h = fun n ↦ speleersLinear p (fun j ↦ f (((n + j : ℤ) : ℝ) * h)) := rfl

@[simp, grind =] theorem speleersFunctional_apply (p : ℕ) (f : ℝ → ℝ) (h : ℝ) (n : ℤ) :
    speleersFunctional p f h n = speleersLinear p (fun j ↦ f (((n + j : ℤ) : ℝ) * h)) := rfl

theorem speleersFunctional_add (p : ℕ) (f g : ℝ → ℝ) (h : ℝ) (n : ℤ) :
    speleersFunctional p (f + g) h n = speleersFunctional p f h n + speleersFunctional p g h n := by
  simpa [speleersFunctional_apply] using speleersLinear_add p _ _

theorem speleersFunctional_smul (p : ℕ) (c : ℝ) (f : ℝ → ℝ) (h : ℝ) (n : ℤ) :
    speleersFunctional p (c • f) h n = c * speleersFunctional p f h n := by
  simpa [speleersFunctional_apply] using speleersLinear_smul p c _

/-- Speleers centered cardinal B-spline quasi-interpolant `Q_p(f)(x)`. -/
noncomputable def speleersQuasiInterp (p : ℕ) (f : ℝ → ℝ) (h x : ℝ) : ℝ :=
  ∑' n : ℤ, speleersFunctional p f h n * cardinalBasis p (x / h - (n : ℝ))

theorem speleersQuasiInterp_def (p : ℕ) (f : ℝ → ℝ) (h : ℝ) :
    speleersQuasiInterp p f h = fun x ↦
      ∑' n : ℤ, speleersFunctional p f h n * cardinalBasis p (x / h - (n : ℝ)) := rfl

@[simp, grind =] theorem speleersQuasiInterp_apply (p : ℕ) (f : ℝ → ℝ) (h x : ℝ) :
    speleersQuasiInterp p f h x =
      ∑' n : ℤ, speleersFunctional p f h n * cardinalBasis p (x / h - (n : ℝ)) := rfl

theorem speleersQuasiInterp_eq_sum_active (p : ℕ) (f : ℝ → ℝ) (h x : ℝ) :
    speleersQuasiInterp p f h x = ∑ n ∈ activeCardinalIndices p (x / h),
      speleersFunctional p f h n * cardinalBasis p (x / h - (n : ℝ)) := by
  rw [speleersQuasiInterp_apply]; exact tsum_eq_sum fun n hn ↦ by
    by_contra hne; exact hn (mem_activeCardinalIndices_of_ne_zero (right_ne_zero_of_mul hne))

theorem speleersQuasiInterp_eq_sum_Icc (p : ℕ) (f : ℝ → ℝ) (h x : ℝ) {l u : ℤ}
    (hsub : activeCardinalIndices p (x / h) ⊆ Finset.Icc l u) :
    speleersQuasiInterp p f h x =
      ∑ n ∈ Finset.Icc l u, speleersFunctional p f h n * cardinalBasis p (x / h - (n : ℝ)) := by
  rw [speleersQuasiInterp_apply]; exact tsum_eq_sum fun n hn ↦ by
    by_contra hne; exact hn (hsub (mem_activeCardinalIndices_of_ne_zero (right_ne_zero_of_mul hne)))

private lemma iterate_derivative_comp_X_add_C (f : ℝ[X]) (a : ℝ) (m : ℕ) :
    derivative^[m] (f.comp (X + C a)) = (derivative^[m] f).comp (X + C a) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', derivative_comp,
      derivative_add, derivative_X, derivative_C, add_zero, one_mul]

private lemma iterate_derivative_C_sub_X_pow (x : ℝ) (m p : ℕ) :
    derivative^[m] ((C x - X) ^ p) =
      C ((-1 : ℝ) ^ m * (p.descFactorial m : ℝ)) * (C x - X) ^ (p - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_pow, derivative_sub,
      derivative_C, derivative_X, zero_sub]
    rcases le_or_gt (p - m) 0 with _ | _
    · simp [Nat.sub_eq_zero_of_le (by omega : p ≤ m)]
    · rw [show p - m - 1 = p - (m + 1) by omega, Nat.descFactorial_succ]
      push_cast; rw [pow_succ]; simp only [C_mul, C_neg, C_1]; ring

private lemma eval_taylor_eq_sum_iterate_derivative {f : ℝ[X]} {p : ℕ} (hf : f.natDegree ≤ p)
    (τ x : ℝ) : f.eval x = ∑ ν ∈ Finset.range (p + 1),
      ((derivative^[ν] f).eval τ / (ν.factorial : ℝ)) * (x - τ) ^ ν := by
  rw [show f.eval x = (∑ ν ∈ Finset.range (p + 1),
      C ((taylor τ f).coeff ν) * (X - C τ) ^ ν).eval x from congrArg (eval x) (by
      have h0 := (sum_taylor_eq f τ).symm
      rwa [sum_over_range' (taylor τ f) (fun _ ↦ by simp) (p + 1)
        (by rw [natDegree_taylor]; omega)] at h0), eval_finsetSum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, taylor_coeff]
  have hhasse : (ν.factorial : ℝ) * (hasseDeriv ν f).eval τ = (derivative^[ν] f).eval τ := by
    simpa [LinearMap.smul_apply, nsmul_eq_mul] using
      congrArg (eval τ) (congrFun (factorial_smul_hasseDeriv (R := ℝ) (k := ν)) f)
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ν)]
  linear_combination (x - τ) ^ ν * hhasse

private lemma cardinalDeBoorFix_const_tau (p : ℕ) (n : ℤ) {f : ℝ[X]} (hf : f.natDegree ≤ p)
    (τ₁ τ₂ : ℝ) :
    (∑ ν ∈ Finset.range (p + 1), ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ)) *
      ((derivative^[p - ν] ((centeredMarsdenPoly p).comp (X - C (n : ℝ)))).eval τ₁) *
      ((derivative^[ν] f).eval τ₁)) =
    (∑ ν ∈ Finset.range (p + 1), ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ)) *
      ((derivative^[p - ν] ((centeredMarsdenPoly p).comp (X - C (n : ℝ)))).eval τ₂) *
      ((derivative^[ν] f).eval τ₂)) := by
  let ψ : ℝ[X] := (centeredMarsdenPoly p).comp (X - C (n : ℝ))
  let Q : ℝ[X] := ∑ ν ∈ Finset.range (p + 1),
    C ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ)) * (derivative^[p - ν] ψ) * (derivative^[ν] f)
  have hψdeg : ψ.natDegree ≤ p := by
    dsimp [ψ]; rw [natDegree_comp, natDegree_X_sub_C, mul_one, centeredMarsdenPoly_def]
    refine (natDegree_prod_le _ _).trans ?_
    simp only [show ∀ r : ℕ, (C ((r : ℝ) - ((p : ℝ) + 1) / 2) - X).natDegree = 1 from fun r ↦ by
      rw [← neg_sub X, natDegree_neg, natDegree_X_sub_C], Finset.sum_const, smul_eq_mul, mul_one,
      Nat.card_Icc, Nat.add_sub_cancel, le_rfl]
  have hQderiv : derivative Q = 0 := by
    dsimp [Q]; rw [derivative_sum]
    have hterm : ∀ ν ∈ Finset.range (p + 1),
        derivative (C ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ)) *
          derivative^[p - ν] ψ * derivative^[ν] f) =
        C ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ)) * derivative^[p - ν + 1] ψ * derivative^[ν] f +
        C ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ)) * derivative^[p - ν] ψ *
          derivative^[ν + 1] f := fun ν _ ↦ by
      rw [derivative_mul, derivative_C_mul]; simp only [← Function.iterate_succ_apply']
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_range_succ' _ p,
      Nat.sub_zero, iterate_derivative_eq_zero (Nat.lt_succ_of_le hψdeg), mul_zero, zero_mul,
      add_zero, Finset.sum_range_succ _ p, Nat.sub_self,
      iterate_derivative_eq_zero (Nat.lt_succ_of_le hf), mul_zero, add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    have hνlt : ν < p := Finset.mem_range.mp hν
    rw [show p - (ν + 1) + 1 = p - ν by omega, show p - ν = (p - (ν + 1)) + 1 by omega,
      pow_succ, ← add_mul, ← add_mul, show C ((-1 : ℝ) ^ (p - (ν + 1)) / (p.factorial : ℝ)) +
          C ((-1 : ℝ) ^ (p - (ν + 1)) * (-1) / (p.factorial : ℝ)) = 0 by
        rw [← C_add, ← add_div, show (-1 : ℝ) ^ (p - (ν + 1)) +
          (-1 : ℝ) ^ (p - (ν + 1)) * (-1) = 0 by ring, zero_div, C_0], zero_mul, zero_mul]
  have hQconst : Q = C (Q.coeff 0) := by
    ext k; cases k with
    | zero => simp
    | succ k =>
      have hk := congrArg (fun g : ℝ[X] ↦ g.coeff k) hQderiv
      rw [coeff_derivative, coeff_zero] at hk; rw [coeff_C, ite_eq_right (Nat.succ_ne_zero k)]
      exact (mul_eq_zero.mp hk).resolve_right (by positivity)
  simpa [Q, ψ, eval_finsetSum, eval_mul, eval_C] using
    (by rw [congrArg (eval τ₁) hQconst, congrArg (eval τ₂) hQconst, eval_C, eval_C] :
      Q.eval τ₁ = Q.eval τ₂)

private lemma centeredMarsdenPoly_shift_eq (p : ℕ) (m₀ : ℤ) (r : ℕ) :
    (centeredMarsdenPoly p).comp (X - C ((m₀ + (r : ℤ) : ℤ) : ℝ)) =
      marsdenPoly (fun j : ℕ ↦ cardinalKnot p (m₀ + (j : ℤ) - 1)) p r := by
  rw [centeredMarsdenPoly_def, Polynomial.prod_comp, marsdenPoly_def]
  refine Finset.prod_congr rfl fun j _ ↦ poly_eq_of_eval fun x ↦ ?_
  simp only [eval_comp, eval_sub, eval_C, eval_X, cardinalKnot_apply]; push_cast; ring

/-- **Exact polynomial reproduction** for `BSpline.speleersQuasiInterp p`. -/
theorem speleersQuasiInterp_poly_eq (p : ℕ) {h : ℝ} (hh : h ≠ 0) {P : ℝ[X]}
    (hP : P.natDegree ≤ p) (x : ℝ) :
    speleersQuasiInterp p (fun t ↦ P.eval t) h x = P.eval x := by
  let Ph : ℝ[X] := P.comp (C h * X)
  have hPh_deg : Ph.natDegree ≤ p :=
    (natDegree_comp_le).trans (by simpa [natDegree_C_mul_X _ hh] using hP)
  let y : ℝ := x / h; let m : ℤ := ⌊y + ((p : ℝ) + 1) / 2⌋; let m₀ : ℤ := m - (p : ℤ)
  let k : ℕ → ℝ := fun j ↦ cardinalKnot p (m₀ + (j : ℤ) - 1)
  have hk_mono : Monotone k := fun _ _ hab ↦ cardinalKnot_mono p (by omega)
  have hy_mem : y ∈ Set.Ico (k p) (k (p + 1)) := by
    rw [show k p = cardinalKnot p (m - 1) by dsimp [k, m₀]; rw [sub_add_cancel],
      show k (p + 1) = cardinalKnot p m by dsimp [k, m₀]; congr 1; push_cast; ring]
    exact mem_Ico_cardinalKnot_floor p y
  rw [speleersQuasiInterp_eq_sum_active]
  change ∑ n ∈ Finset.Icc m₀ m,
      speleersFunctional p (fun t ↦ P.eval t) h n * cardinalBasis p (y - (n : ℝ)) = P.eval x
  rw [show ∑ n ∈ Finset.Icc m₀ m,
        speleersFunctional p (fun t ↦ P.eval t) h n * cardinalBasis p (y - (n : ℝ)) =
      ∑ r ∈ Finset.range (p + 1),
        speleersFunctional p (fun t ↦ P.eval t) h (m₀ + (r : ℤ)) * basis k p r y from by
    symm; refine Finset.sum_bij (fun r _ ↦ m₀ + (r : ℤ)) (fun r hr ↦ by
        have := Finset.mem_range.mp hr; dsimp [m₀]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ heq ↦ by omega)
      (fun n hn ↦ by
        have hn' := Finset.mem_Icc.mp hn
        refine ⟨(n - m₀).toNat, Finset.mem_range.mpr ?_,
          by rw [Int.toNat_of_nonneg (by omega)]; omega⟩; dsimp [m₀] at hn' ⊢; omega)
      (fun r _ ↦ by
        congr 1; rw [← zBasis_cardinalKnot_eq_cardinalBasis_sub, zBasis_eq_basis_shift])]
  have hcoeff : ∀ r : ℕ, speleersFunctional p (fun t ↦ P.eval t) h (m₀ + (r : ℤ)) =
      deBoorFixDual k p r 0 Ph := fun r ↦ by
    rw [speleersFunctional_apply,
      show (fun j : ℤ ↦ P.eval ((((m₀ + (r : ℤ)) + j : ℤ) : ℝ) * h)) =
        fun j : ℤ ↦ (Ph.comp (X + C ((m₀ + (r : ℤ) : ℤ) : ℝ))).eval (j : ℝ) from
        funext fun j ↦ by dsimp [Ph]; simp [eval_comp]; ring_nf,
      speleersLinear_eval_eq_centeredDeBoorFix p
        (natDegree_comp_le.trans (by rw [natDegree_X_add_C, mul_one]; exact hPh_deg)),
      centeredDeBoorFix_def]
    simp_rw [fun ν : ℕ ↦ show (derivative^[ν] (Ph.comp (X + C ((m₀ + (r : ℤ) : ℤ) : ℝ)))).eval 0 =
        (derivative^[ν] Ph).eval ((m₀ + (r : ℤ) : ℤ) : ℝ) by
        rw [iterate_derivative_comp_X_add_C, eval_comp]; simp,
      fun m₁ : ℕ ↦ show (derivative^[m₁] (centeredMarsdenPoly p)).eval 0 =
        (derivative^[m₁] ((centeredMarsdenPoly p).comp
          (X - C ((m₀ + (r : ℤ) : ℤ) : ℝ)))).eval ((m₀ + (r : ℤ) : ℤ) : ℝ) by
        rw [show X - C ((m₀ + (r : ℤ) : ℤ) : ℝ) = X + C (-((m₀ + (r : ℤ) : ℤ) : ℝ)) by
          simp [sub_eq_add_neg], iterate_derivative_comp_X_add_C, eval_comp]; simp]
    rw [cardinalDeBoorFix_const_tau p (m₀ + (r : ℤ)) hPh_deg ((m₀ + (r : ℤ) : ℤ) : ℝ) 0,
      deBoorFixDual_def]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_; rw [← centeredMarsdenPoly_shift_eq p m₀ r]
  simp_rw [hcoeff]
  have hm := poly_eq_of_eval
    (f := ∑ r ∈ Finset.range (p + 1), C (basis k p r y) * marsdenPoly k p r)
    (g := (C y - X) ^ p) fun z ↦ by
      simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
      rw [Finset.sum_congr rfl fun r _ ↦ mul_comm _ _]
      exact sum_marsdenPoly_mul_basis hk_mono le_rfl hy_mem z
  have hpow : ∀ ν ∈ Finset.range (p + 1), (y - 0) ^ ν / (ν.factorial : ℝ) =
      ∑ r ∈ Finset.range (p + 1), ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ) *
        (derivative^[p - ν] (marsdenPoly k p r)).eval 0) * basis k p r y := fun ν hν ↦ by
    have hνle : ν ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
    have hd := congrArg (fun g : ℝ[X] ↦ (derivative^[p - ν] g).eval 0) hm
    rw [iterate_derivative_sum, iterate_derivative_C_sub_X_pow] at hd
    simp only [eval_finsetSum, ← smul_eq_C_mul, iterate_derivative_smul, eval_smul, smul_eq_mul,
      eval_C, eval_pow, eval_sub, eval_X, Nat.sub_sub_self hνle] at hd
    have hsign : (-1 : ℝ) ^ (p - ν) * (-1 : ℝ) ^ (p - ν) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hfac : (ν.factorial : ℝ) * (p.descFactorial (p - ν) : ℝ) = (p.factorial : ℝ) := by
      have h0 := Nat.factorial_mul_descFactorial (show p - ν ≤ p by omega)
      rw [Nat.sub_sub_self hνle] at h0; exact_mod_cast h0
    rw [show ∑ r ∈ Finset.range (p + 1), ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ) *
          (derivative^[p - ν] (marsdenPoly k p r)).eval 0) * basis k p r y =
        ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ)) * ∑ r ∈ Finset.range (p + 1),
          basis k p r y * (derivative^[p - ν] (marsdenPoly k p r)).eval 0 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hd]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ν)]
    linear_combination (y - 0) ^ ν * (-hfac) +
      (p.descFactorial (p - ν) : ℝ) * (y - 0) ^ ν * (ν.factorial : ℝ) * (-hsign)
  simp_rw [deBoorFixDual_def, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun ν hν ↦ show _ = (derivative^[ν] Ph).eval 0 *
        ((y - 0) ^ ν / (ν.factorial : ℝ))
      by rw [hpow ν hν, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    ← show Ph.eval y = _ from (eval_taylor_eq_sum_iterate_derivative hPh_deg 0 y).trans
      (Finset.sum_congr rfl fun _ _ ↦ by ring)]
  dsimp [Ph, y]; simp [eval_comp, mul_div_cancel₀ _ hh]

theorem exists_not_speleersQuasiInterp_poly_eq_of_odd :
    ∃ x : ℝ, speleersQuasiInterp 1 (fun t ↦ (X ^ 2 : ℝ[X]).eval t) 1 x ≠
      (X ^ 2 : ℝ[X]).eval x := by
  refine ⟨1 / 2, ?_⟩
  rw [speleersQuasiInterp_eq_sum_Icc 1 _ 1 (1 / 2) (l := 0) (u := 1) (by
      intro n hn; rw [activeCardinalIndices_def] at hn
      simp only [Nat.cast_one, div_one, Finset.mem_Icc] at hn ⊢
      rw [show ⌊(1 / 2 : ℝ) + (1 + 1) / 2⌋ = 1 by norm_num] at hn; omega),
    show Finset.Icc (0 : ℤ) 1 = {0, 1} by decide, Finset.sum_pair (by decide)]
  simp only [speleersFunctional_apply, speleersLinear_apply, show speleersNodes 1 = {0} by decide,
    Finset.sum_singleton, speleersWeight_low_deg.1, one_mul, eval_pow, eval_X, Int.cast_zero,
    Int.cast_one, add_zero, mul_one, div_one]
  rw [show (1 / 2 : ℝ) - 0 = 1 / 2 by ring, show (1 / 2 : ℝ) - 1 = -1 / 2 by ring,
    cardinalBasis_one_apply, cardinalBasis_one_apply]; norm_num

/-! ### 4. Cell Averages, Spline Identity, and Even-Degree Coefficient Theorem -/

/-- Cell average of `f : ℝ → ℝ` over `[x - h / 2, x + h / 2]`. -/
noncomputable def cellAverage (f : ℝ → ℝ) (h x : ℝ) : ℝ :=
  h⁻¹ * ∫ t in (x - h / 2)..(x + h / 2), f t

theorem cellAverage_def (f : ℝ → ℝ) (h : ℝ) :
    cellAverage f h = fun x ↦ h⁻¹ * ∫ t in (x - h / 2)..(x + h / 2), f t := rfl

@[simp, grind =] theorem cellAverage_apply (f : ℝ → ℝ) (h x : ℝ) :
    cellAverage f h x = h⁻¹ * ∫ t in (x - h / 2)..(x + h / 2), f t := rfl

theorem cellAverage_eq_integral_unit (f : ℝ → ℝ) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    cellAverage f h x = ∫ s in (-1 / 2 : ℝ)..(1 / 2), f (x - h * s) := by
  rw [cellAverage_apply]
  have hmul := intervalIntegral.integral_comp_mul_left (fun u ↦ f (x - u)) (a := (-1 / 2 : ℝ))
    (b := 1 / 2) hh
  have hsub := intervalIntegral.integral_comp_sub_left (fun u ↦ f u) x (a := h * (-1 / 2 : ℝ))
    (b := h * (1 / 2 : ℝ))
  simp only [smul_eq_mul] at hmul
  rw [hmul, hsub, show x - h * (1 / 2 : ℝ) = x - h / 2 by ring,
    show x - h * (-1 / 2 : ℝ) = x + h / 2 by ring]

/-- Polynomial cell-average operator `cellAveragePoly P h : ℝ[X]` preserving `natDegree`. -/
noncomputable def cellAveragePoly (P : ℝ[X]) (h : ℝ) : ℝ[X] :=
  ∑ d ∈ P.support, C (P.coeff d) * ∑ k ∈ Finset.range (d + 1),
    if Even (d - k) then
      C (((((d + 1).choose k : ℕ) : ℝ) / ((d : ℝ) + 1)) * (h / 2) ^ (d - k)) * X ^ k
    else 0

theorem cellAveragePoly_def (P : ℝ[X]) (h : ℝ) :
    cellAveragePoly P h = ∑ d ∈ P.support, C (P.coeff d) * ∑ k ∈ Finset.range (d + 1),
      if Even (d - k) then
        C (((((d + 1).choose k : ℕ) : ℝ) / ((d : ℝ) + 1)) * (h / 2) ^ (d - k)) * X ^ k
      else 0 := rfl

theorem natDegree_cellAveragePoly_le (P : ℝ[X]) (h : ℝ) :
    (cellAveragePoly P h).natDegree ≤ P.natDegree := by
  rw [cellAveragePoly_def]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  refine (natDegree_C_mul_le _ _).trans ((natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_))
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  dsimp only [Function.comp_apply]; split_ifs
  · exact ((natDegree_C_mul_le _ _).trans (by simp)).trans
      (hkd.trans (le_natDegree_of_mem_supp d hd))
  · simp

private lemma integral_pow_cellAverage (d : ℕ) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    h⁻¹ * ∫ t in (x - h / 2)..(x + h / 2), t ^ d =
      ∑ k ∈ Finset.range (d + 1), if Even (d - k) then
        (((((d + 1).choose k : ℕ) : ℝ) / ((d : ℝ) + 1)) * (h / 2) ^ (d - k)) * x ^ k
      else 0 := by
  rw [integral_pow, add_pow, show x - h / 2 = x + (-(h / 2)) from sub_eq_add_neg _ _, add_pow]
  have hsub : (∑ m ∈ Finset.range (d + 2),
        x ^ m * (h / 2) ^ (d + 1 - m) * (((d + 1).choose m : ℕ) : ℝ)) -
      (∑ m ∈ Finset.range (d + 2),
        x ^ m * (-(h / 2)) ^ (d + 1 - m) * (((d + 1).choose m : ℕ) : ℝ)) =
      ∑ k ∈ Finset.range (d + 1), if Even (d - k) then
        2 * (h / 2) * ((((d + 1).choose k : ℕ) : ℝ) * (h / 2) ^ (d - k)) * x ^ k else 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, sub_self, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [neg_pow (h / 2) (d + 1 - k)]
    by_cases he : Even (d - k)
    · rw [ite_eq_left he, show (-1 : ℝ) ^ (d + 1 - k) = -1 from by
          obtain ⟨m, _⟩ := he
          rw [show d + 1 - k = 2 * m + 1 by omega, pow_add, pow_mul]; norm_num,
        show d + 1 - k = (d - k) + 1 by omega, pow_succ]; ring
    · rw [ite_eq_right he, show (-1 : ℝ) ^ (d + 1 - k) = 1 from by
          have := Nat.not_even_iff.mp he
          rw [show d + 1 - k = 2 * ((d - k + 1) / 2) by omega, pow_mul]; norm_num]; ring
  rw [hsub, ← mul_div_assoc, div_eq_mul_inv, mul_right_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with he
  · field_simp [hh, show (d : ℝ) + 1 ≠ 0 by positivity]
  · ring

theorem eval_cellAveragePoly (P : ℝ[X]) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    (cellAveragePoly P h).eval x = cellAverage (fun t ↦ P.eval t) h x := by
  rw [cellAveragePoly_def, eval_finsetSum, cellAverage_apply,
    show (fun t : ℝ ↦ P.eval t) = fun t ↦ ∑ d ∈ P.support, P.coeff d * t ^ d from
      funext fun t ↦ by conv_lhs => rw [P.as_sum_support_C_mul_X_pow]; simp [eval_finsetSum],
    intervalIntegral.integral_finsetSum (fun d _ ↦
      ((continuous_pow d).const_mul _).intervalIntegrable _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [eval_mul, eval_C, eval_finsetSum, intervalIntegral.integral_const_mul,
    show h⁻¹ * (P.coeff d * ∫ t in (x - h / 2)..(x + h / 2), t ^ d) =
      P.coeff d * (h⁻¹ * ∫ t in (x - h / 2)..(x + h / 2), t ^ d) by ring,
    integral_pow_cellAverage d hh x]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp

theorem cellAveragePoly_comp_neg (P : ℝ[X]) (h : ℝ) :
    (cellAveragePoly P h).comp (-X) = cellAveragePoly (P.comp (-X)) h := by
  by_cases hh : h = 0
  · subst hh
    have h0 : ∀ Q : ℝ[X], cellAveragePoly Q 0 = Q := fun Q ↦ by
      rw [cellAveragePoly_def]; conv_rhs => rw [Q.as_sum_support_C_mul_X_pow]
      refine Finset.sum_congr rfl fun d _ ↦ ?_; congr 1; rw [Finset.sum_eq_single d]
      · rw [Nat.sub_self, ite_eq_left ⟨0, rfl⟩, Nat.choose_succ_self_right]
        simp [div_self (by positivity : (d : ℝ) + 1 ≠ 0)]
      · intro k hk hkd
        have hklt : k < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkd
        split_ifs <;> simp [zero_pow (Nat.sub_ne_zero_of_lt hklt)]
      · intro hnd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnd
    rw [h0 P, h0 (P.comp (-X))]
  · refine poly_eq_of_eval fun x ↦ ?_
    simp only [eval_comp, eval_neg, eval_X, eval_cellAveragePoly _ hh,
      cellAverage_eq_integral_unit _ hh]
    have hneg := intervalIntegral.integral_comp_neg (fun s ↦ P.eval (-x + h * s))
      (a := (-1 / 2 : ℝ)) (b := 1 / 2)
    rw [show -(1 / 2 : ℝ) = -1 / 2 by ring, show -(-1 / 2 : ℝ) = 1 / 2 by ring] at hneg
    rw [show (fun s : ℝ ↦ P.eval (-x - h * s)) = fun s ↦ P.eval (-x + h * (-s)) from
      funext fun s ↦ by congr 1; ring, hneg]
    exact intervalIntegral.integral_congr fun s _ ↦ by congr 1; ring

/-- **Cell-average cardinal B-spline relation**:
`Q_{p+1}(cellAverage P h) = ∑' n, L_p(P)_n M_{p+2}(x/h - n)`. -/
theorem speleersQuasiInterp_succ_cellAverage_eq (p : ℕ) {h : ℝ} (hh : h ≠ 0) {P : ℝ[X]}
    (hP : P.natDegree ≤ p) (x : ℝ) :
    speleersQuasiInterp (p + 1) (cellAverage (fun t ↦ P.eval t) h) h x =
      ∑' n : ℤ, speleersFunctional p (fun t ↦ P.eval t) h n *
        cardinalBasis (p + 1) (x / h - (n : ℝ)) := by
  have hLHS : speleersQuasiInterp (p + 1) (cellAverage (fun t ↦ P.eval t) h) h x =
      cellAverage (fun t ↦ P.eval t) h x := by
    rw [show cellAverage (fun t ↦ P.eval t) h = fun t ↦ (cellAveragePoly P h).eval t from
        funext fun t ↦ (eval_cellAveragePoly P hh t).symm,
      speleersQuasiInterp_poly_eq (p + 1) hh ((natDegree_cellAveragePoly_le P h).trans
        (hP.trans (Nat.le_succ p))) x]
  rw [hLHS, cellAverage_eq_integral_unit _ hh]
  let L : ℤ := ⌊x / h - 1 / 2 - ((p : ℝ) + 2) / 2⌋ - 1
  let U : ℤ := ⌈x / h + 1 / 2 + ((p : ℝ) + 2) / 2⌉ + 1
  have hcover : ∀ (q : ℕ) (hq : q ≤ p + 1) (u : ℝ) (hu : |u - x / h| ≤ 1 / 2)
      (n : ℤ), n ∈ activeCardinalIndices q u → n ∈ Finset.Icc L U := fun q hq u hu n hn ↦ by
    rw [activeCardinalIndices_def, Finset.mem_Icc] at hn
    have hfl := Int.floor_le (u + ((q : ℝ) + 1) / 2)
    have hfl2 := Int.lt_floor_add_one (u + ((q : ℝ) + 1) / 2)
    have hn1 : (⌊u + ((q : ℝ) + 1) / 2⌋ : ℝ) - (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hn2 : (n : ℝ) ≤ (⌊u + ((q : ℝ) + 1) / 2⌋ : ℝ) := by exact_mod_cast hn.2
    have hq' : (q : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast hq
    have hu' := abs_le.mp hu
    have hflL := Int.floor_le (x / h - 1 / 2 - ((p : ℝ) + 2) / 2)
    have hceU := Int.le_ceil (x / h + 1 / 2 + ((p : ℝ) + 2) / 2)
    exact Finset.mem_Icc.mpr ⟨Int.cast_le (R := ℝ).mp (by dsimp [L]; push_cast; linarith [hu'.1]),
      Int.cast_le (R := ℝ).mp (by dsimp [U]; push_cast; linarith [hu'.2])⟩
  have hintegrand : ∀ s ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), P.eval (x - h * s) = ∑ n ∈ Finset.Icc L U,
      speleersFunctional p (fun t ↦ P.eval t) h n * cardinalBasis p ((x / h - (n : ℝ)) - s) := by
    intro s hs; rw [Set.uIcc_of_le (by norm_num)] at hs
    have hrepro := (speleersQuasiInterp_poly_eq p hh hP (x - h * s)).symm
    have hsub : activeCardinalIndices p ((x - h * s) / h) ⊆ Finset.Icc L U := fun n hn ↦
      hcover p (Nat.le_succ p) ((x - h * s) / h) (by
        rw [show (x - h * s) / h - x / h = -s by field_simp [hh]; ring, abs_neg, abs_le]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩) n hn
    rw [speleersQuasiInterp_eq_sum_Icc p _ h (x - h * s) hsub] at hrepro
    rw [hrepro]; exact Finset.sum_congr rfl fun n _ ↦ by congr 2; field_simp [hh]; ring
  rw [intervalIntegral.integral_congr hintegrand,
    show (fun s : ℝ ↦ ∑ n ∈ Finset.Icc L U,
        speleersFunctional p (fun t ↦ P.eval t) h n * cardinalBasis p ((x / h - (n : ℝ)) - s)) =
      ∑ n ∈ Finset.Icc L U, fun s ↦ speleersFunctional p (fun t ↦ P.eval t) h n *
        cardinalBasis p ((x / h - (n : ℝ)) - s) from funext fun s ↦ by simp, Finset.sum_fn,
    intervalIntegral.integral_finsetSum fun n _ ↦ (by
      simpa using ((intervalIntegrable_cardinalBasis p ((x / h - (n : ℝ)) - (1 / 2))
        ((x / h - (n : ℝ)) - (-1 / 2))).comp_sub_left (x / h - (n : ℝ))).symm.const_mul _)]
  simp_rw [intervalIntegral.integral_const_mul, ← cardinalBasis_succ_eq_integral p]; symm
  exact tsum_eq_sum fun n hn ↦ by
    by_contra hne; exact hn (hcover (p + 1) le_rfl (x / h) (by simp) n
      (mem_activeCardinalIndices_of_ne_zero (right_ne_zero_of_mul hne)))

private lemma speleersFunctional_shift_scale_deg (q : ℕ) {h : ℝ} (hh : h ≠ 0) (n : ℤ)
    (P : ℝ[X]) : let Ph : ℝ[X] := P.comp (C h * X + C ((n : ℝ) * h))
    Ph.natDegree ≤ P.natDegree ∧
      speleersFunctional q (fun t ↦ P.eval t) h n = speleersFunctional q (fun t ↦ Ph.eval t) 1 0 ∧
      speleersFunctional (q + 1) (cellAverage (fun t ↦ P.eval t) h) h n =
        speleersFunctional (q + 1) (cellAverage (fun t ↦ Ph.eval t) 1) 1 0 := by
  intro Ph; refine ⟨natDegree_comp_le.trans
    (by rw [natDegree_add_C, natDegree_C_mul_X _ hh, mul_one]), ?_, ?_⟩
  · simp only [speleersFunctional_apply, speleersLinear_apply, Ph, eval_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2; simp; ring
  · simp only [speleersFunctional_apply, speleersLinear_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    rw [cellAverage_eq_integral_unit _ hh, cellAverage_eq_integral_unit _ one_ne_zero]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [Ph]; simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X]; congr 1; push_cast; ring

/-- Preservation of degree-`p` Speleers coefficients under cell averaging. -/
theorem speleersFunctional_succ_cellAverage_eq_of_deg_le (p : ℕ) {h : ℝ} (hh : h ≠ 0) (n : ℤ)
    {P : ℝ[X]} (hP : P.natDegree ≤ p) :
    speleersFunctional (p + 1) (cellAverage (fun t ↦ P.eval t) h) h n =
      speleersFunctional p (fun t ↦ P.eval t) h n := by
  let Ph : ℝ[X] := P.comp (C h * X + C ((n : ℝ) * h))
  obtain ⟨hPh_deg0, hred1, hred2⟩ := speleersFunctional_shift_scale_deg p hh n P; rw [hred1, hred2]
  let c : ℤ → ℝ := fun m ↦ speleersFunctional (p + 1)
    (cellAverage (fun t ↦ Ph.eval t) 1) 1 m - speleersFunctional p (fun t ↦ Ph.eval t) 1 m
  have hvanish : ∀ x ∈ Set.Ioo (cardinalKnot (p + 1) (-1)) (cardinalKnot (p + 1) 0),
      ∑ m ∈ Finset.Icc (0 - ((p + 1 : ℕ) : ℤ)) 0,
        c m * zBasis (cardinalKnot (p + 1)) (p + 1) m x = 0 := fun x hx ↦ by
    have h0 := speleersQuasiInterp_succ_cellAverage_eq p one_ne_zero (hPh_deg0.trans hP) x
    rw [speleersQuasiInterp_apply] at h0
    have hsub : activeCardinalIndices (p + 1) (x / 1) ⊆
        Finset.Icc (0 - ((p + 1 : ℕ) : ℤ)) 0 := fun m hm ↦ by
      rw [div_one, activeCardinalIndices_def, Finset.mem_Icc] at hm
      rw [show ⌊x + ((p + 1 : ℕ) + 1 : ℝ) / 2⌋ = 0 from Int.floor_eq_iff.mpr (by
        simp only [cardinalKnot_apply, Int.cast_neg, Int.cast_one, Int.cast_zero, Nat.cast_add,
          Nat.cast_one] at hx; push_cast; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)] at hm
      exact Finset.mem_Icc.mpr hm
    have hsum_eq : ∀ g : ℤ → ℝ, ∑' m : ℤ, g m * cardinalBasis (p + 1) (x / 1 - (m : ℝ)) =
        ∑ m ∈ Finset.Icc (0 - ((p + 1 : ℕ) : ℤ)) 0,
          g m * zBasis (cardinalKnot (p + 1)) (p + 1) m x := fun g ↦ by
      rw [tsum_eq_sum fun m hm ↦ by
        by_contra hne
        exact hm (hsub (mem_activeCardinalIndices_of_ne_zero (right_ne_zero_of_mul hne)))]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [div_one, zBasis_cardinalKnot_eq_cardinalBasis_sub]
    rw [hsum_eq, hsum_eq] at h0; simp_rw [c, sub_mul, Finset.sum_sub_distrib]; rw [h0, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_sum_zBasis_eq_zero_on_Ioo (cardinalKnot_mono (p + 1)) (p + 1) 0
    (cardinalKnot_strictMono (p + 1) (by omega)) c hvanish 0
    (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))

private lemma speleersLinear_eq_zero_of_odd_fn (q : ℕ) (v : ℤ → ℝ) (hv : ∀ j : ℤ, v (-j) = -v j) :
    speleersLinear q v = 0 := by
  rw [speleersLinear_apply]
  have hneg : ∑ j ∈ speleersNodes q, speleersWeight q j * v j =
      -∑ j ∈ speleersNodes q, speleersWeight q j * v j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ -j) (fun j hj ↦ (neg_mem_speleersNodes_iff q j).mpr hj)
      (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ ⟨-j, (neg_mem_speleersNodes_iff q j).mpr hj,
      neg_neg j⟩) (fun j _ ↦ by rw [speleersWeight_neg, hv]; ring)
  linarith

private lemma continuous_poly_eval (Q : ℝ[X]) : Continuous fun t : ℝ ↦ Q.eval t := by
  induction Q using Polynomial.induction_on' with
  | add f g hf hg => simp only [eval_add]; exact hf.add hg
  | monomial n a => simp only [eval_monomial]; exact continuous_const.mul (continuous_pow n)

/-- **Even-degree cell-average Speleers coefficient identity**: for even `p`, `h ≠ 0`, `n : ℤ`,
and `P.natDegree ≤ p + 1`, `L_{p+1,h}(cellAverage P h)_n = L_{p,h}(P)_n`. -/
theorem speleersFunctional_succ_cellAverage_eq_of_even {p : ℕ} (hp : Even p) {h : ℝ}
    (hh : h ≠ 0) (n : ℤ) {P : ℝ[X]} (hP : P.natDegree ≤ p + 1) :
    speleersFunctional (p + 1) (cellAverage (fun t ↦ P.eval t) h) h n =
      speleersFunctional p (fun t ↦ P.eval t) h n := by
  let Ph : ℝ[X] := P.comp (C h * X + C ((n : ℝ) * h))
  obtain ⟨hPh_deg0, hred1, hred2⟩ := speleersFunctional_shift_scale_deg p hh n P; rw [hred1, hred2]
  have hPh_deg : Ph.natDegree ≤ p + 1 := hPh_deg0.trans hP
  let c : ℝ := Ph.coeff (p + 1); let Q : ℝ[X] := Ph - C c * X ^ (p + 1)
  have hQ_deg : Q.natDegree ≤ p := by
    have hle : Q.natDegree ≤ p + 1 :=
      (natDegree_sub_le _ _).trans (max_le hPh_deg ((natDegree_C_mul_le _ _).trans (by simp)))
    by_cases hQ0 : Q = 0
    · rw [hQ0, natDegree_zero]; exact Nat.zero_le p
    · exact Nat.lt_succ_iff.mp (lt_of_le_of_ne hle fun heq ↦
        (by rw [← Nat.succ_eq_add_one, ← heq]; exact leadingCoeff_ne_zero.mpr hQ0 :
          Q.coeff (p + 1) ≠ 0) (by dsimp [Q, c]; simp [coeff_X_pow]))
  have hPh_split : Ph = Q + C c * X ^ (p + 1) := by dsimp [Q]; ring
  have hodd_pow : Odd (p + 1) := hp.add_odd odd_one
  have h1 : speleersFunctional (p + 1) (fun t ↦ cellAverage (fun s ↦ s ^ (p + 1)) 1 t) 1 0 = 0 := by
    rw [speleersFunctional_apply]; refine speleersLinear_eq_zero_of_odd_fn (p + 1) _ fun j ↦ ?_
    simp only [zero_add, Int.cast_neg, mul_one]
    have hcomp := congrArg (fun g : ℝ[X] ↦ g.eval (j : ℝ))
      (cellAveragePoly_comp_neg (X ^ (p + 1)) 1)
    rw [show (X ^ (p + 1) : ℝ[X]).comp (-X) = -(X ^ (p + 1)) from by
        rw [pow_comp, X_comp, hodd_pow.neg_pow],
      show cellAveragePoly (-(X ^ (p + 1) : ℝ[X])) 1 = -cellAveragePoly (X ^ (p + 1)) 1 from
        poly_eq_of_eval fun x ↦ by
          simp only [eval_neg, eval_cellAveragePoly _ one_ne_zero, cellAverage_apply, eval_pow,
            eval_X, intervalIntegral.integral_neg]; ring,
      eval_neg, eval_comp, eval_neg, eval_X,
      eval_cellAveragePoly _ one_ne_zero, eval_cellAveragePoly _ one_ne_zero] at hcomp
    simpa [eval_pow, eval_X] using hcomp
  have h2 : speleersFunctional p (fun t ↦ t ^ (p + 1)) 1 0 = 0 := by
    rw [speleersFunctional_apply]; refine speleersLinear_eq_zero_of_odd_fn p _ fun j ↦ ?_
    simp only [zero_add, Int.cast_neg, mul_one]; exact hodd_pow.neg_pow (j : ℝ)
  rw [show cellAverage (fun t ↦ Ph.eval t) 1 = (fun t ↦ cellAverage (fun s ↦ Q.eval s) 1 t) +
        c • (fun t ↦ cellAverage (fun s ↦ s ^ (p + 1)) 1 t) from by
      ext t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cellAverage_apply, inv_one, one_mul]
      rw [show (fun s : ℝ ↦ Ph.eval s) = fun s ↦ Q.eval s + c * s ^ (p + 1) from
          funext fun s ↦ by conv_lhs => rw [hPh_split]; simp,
        intervalIntegral.integral_add ((continuous_poly_eval Q).intervalIntegrable _ _)
          (((continuous_pow (p + 1)).const_mul c).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul],
    speleersFunctional_add, speleersFunctional_smul, h1, mul_zero, add_zero,
    show (fun t ↦ Ph.eval t) = (fun t ↦ Q.eval t) + c • (fun t ↦ t ^ (p + 1)) from
      funext fun t ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; conv_lhs =>
        rw [hPh_split]; simp,
    speleersFunctional_add, speleersFunctional_smul, h2, mul_zero, add_zero]
  exact speleersFunctional_succ_cellAverage_eq_of_deg_le p one_ne_zero 0 hQ_deg

theorem exists_speleersFunctional_succ_cellAverage_ne_of_odd :
    speleersFunctional 2 (cellAverage (fun t ↦ (X ^ 2 : ℝ[X]).eval t) 1) 1 0 ≠
      speleersFunctional 1 (fun t ↦ (X ^ 2 : ℝ[X]).eval t) 1 0 := by
  have hR : speleersFunctional 1 (fun t ↦ (X ^ 2 : ℝ[X]).eval t) 1 0 = 0 := by
    rw [speleersFunctional_apply, speleersLinear_apply, show speleersNodes 1 = {0} by decide]
    simp only [Finset.sum_singleton, zero_add, Int.cast_zero, mul_one, eval_pow, eval_X]; norm_num
  have hL : speleersFunctional 2 (cellAverage (fun t ↦ (X ^ 2 : ℝ[X]).eval t) 1) 1 0 = -1 / 6 := by
    rw [show cellAverage (fun t ↦ (X ^ 2 : ℝ[X]).eval t) 1 = fun t ↦ t ^ 2 + 1 / 12 from
        funext fun t ↦ by
          rw [cellAverage_apply, inv_one, one_mul]
          simp only [eval_pow, eval_X, integral_pow]; ring,
      speleersFunctional_apply, speleersLinear_apply, show speleersNodes 2 = {-1, 0, 1} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      speleersWeight_neg, speleersWeight_low_deg.2.1, speleersWeight_low_deg.2.2.1]
    norm_num
  rw [hL, hR]; norm_num

end BSpline
