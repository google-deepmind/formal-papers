/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.MvPolynomial.Sphere

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
import PaperLib.Analysis.PDE.SphericalAverage
import TauCeti.RingTheory.MvPolynomial.Harmonic

/-!
# Spherical Averages of Multivariate Polynomials and Pizzetti's Identity

This module defines the normalized spherical average `PaperLib.MvPolynomial.sphereAvg` of a real
multivariate polynomial on the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1` with
respect to Mathlib's canonical spherical surface measure `volume.toSphere`, and proves its basic
analytic and algebraic properties under standard Lean axioms.

## Main definitions

* `PaperLib.MvPolynomial.sphereAvg`: normalized spherical average of `Q : MvPolynomial (Fin r) ℝ`
  with respect to `(volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere`.

## Main results

* `PaperLib.MvPolynomial.sphereAvg_def`, `PaperLib.MvPolynomial.integrable_sphereEval`,
  `PaperLib.MvPolynomial.sphereAvg_zero`, `PaperLib.MvPolynomial.sphereAvg_add`,
  `PaperLib.MvPolynomial.sphereAvg_smul`, `PaperLib.MvPolynomial.sphereAvg_sum`: definitional
  unfolding, integrability of polynomial restrictions, and $\mathbb{R}$-linearity.
* `PaperLib.MvPolynomial.sphereAvg_monomial`: closed-form monomial moment formula on $S^{r-1}$
  ($r \ge 1$) in terms of ascending Pochhammer symbols.
* `PaperLib.MvPolynomial.sphereAvg_eq_zero_of_odd`: vanishing of the spherical average of any
  odd-degree homogeneous polynomial in every dimension $r \in \mathbb{N}$.
* `PaperLib.MvPolynomial.sphereAvg_normSq_pow_mul`: invariance under multiplication by powers of
  `MvPolynomial.normSq`.
* `PaperLib.MvPolynomial.sphereAvg_laplacian`: Pizzetti's Laplacian identity
  `sphereAvg (laplacian Q) = n * (n + r - 2) * sphereAvg Q` for every $n$-homogeneous
  polynomial in every dimension $r \in \mathbb{N}$.
* `PaperLib.MvPolynomial.sphereAvg_rename_embed`: dimension-embedding scaling law under
  `MvPolynomial.rename (Fin.castLE hpr)` for even-degree homogeneous polynomials.

## References

* F. Dai and Y. Xu, *Approximation Theory and Harmonic Analysis on Spheres and Balls*,
  Springer Monographs in Mathematics, Springer, 2013.
* C. F. Dunkl and Y. Xu, *Orthogonal Polynomials of Several Variables*, 2nd ed.,
  Cambridge University Press, 2014.
* S. Axler, P. Bourdon, and W. Ramey, *Harmonic Function Theory*, 2nd ed.,
  Graduate Texts in Mathematics 137, Springer, 2001.
* Yuan Xu, *Fourier orthogonal series on a paraboloid*, arXiv:2108.00247 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped Topology ENNReal Polynomial Pointwise

namespace PaperLib.MvPolynomial

section SphericalPolynomialAverage

open _root_.MvPolynomial

/-- Normalized spherical average of a real multivariate polynomial on the unit sphere in
`EuclideanSpace ℝ (Fin r)` with respect to `volume.toSphere`. -/
noncomputable def sphereAvg {r : ℕ} (Q : MvPolynomial (Fin r) ℝ) : ℝ :=
  ⨍ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1, MvPolynomial.sphereEval Q η
    ∂(volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere

/-- Definitional unfolding of `sphereAvg`. -/
theorem sphereAvg_def {r : ℕ} (Q : MvPolynomial (Fin r) ℝ) :
    sphereAvg Q =
      ⨍ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1, MvPolynomial.sphereEval Q η
        ∂(volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere := by
  rfl

/-- Every polynomial restriction `MvPolynomial.sphereEval Q` is integrable on the unit sphere
with respect to `volume.toSphere`. -/
theorem integrable_sphereEval {r : ℕ} (Q : MvPolynomial (Fin r) ℝ) :
    Integrable
      (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 ↦ MvPolynomial.sphereEval Q η)
      (volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere :=
  (MvPolynomial.sphereEval Q).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The spherical average of the zero polynomial is `0`. -/
@[simp]
theorem sphereAvg_zero (r : ℕ) : sphereAvg (0 : MvPolynomial (Fin r) ℝ) = 0 := by
  simp [sphereAvg_def]

/-- Additivity of `sphereAvg`. -/
theorem sphereAvg_add {r : ℕ} (P Q : MvPolynomial (Fin r) ℝ) :
    sphereAvg (P + Q) = sphereAvg P + sphereAvg Q := by
  simp only [sphereAvg_def, map_add, add_apply]
  exact average_add (integrable_sphereEval P) (integrable_sphereEval Q)

/-- Scalar homogeneity of `sphereAvg`. -/
theorem sphereAvg_smul {r : ℕ} (c : ℝ) (Q : MvPolynomial (Fin r) ℝ) :
    sphereAvg (c • Q) = c * sphereAvg Q := by
  simp only [sphereAvg_def, map_smul, smul_apply, smul_eq_mul, average_const_mul]

/-- Finite-sum linearity of `sphereAvg`. -/
theorem sphereAvg_sum {ι : Type*} {r : ℕ} (s : Finset ι) (f : ι → MvPolynomial (Fin r) ℝ) :
    sphereAvg (∑ i ∈ s, f i) = ∑ i ∈ s, sphereAvg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sphereAvg_add, ih, sum_insert ha]

private lemma sphereAvg_eq_zero_of_fin_zero (Q : MvPolynomial (Fin 0) ℝ) : sphereAvg Q = 0 := by
  have : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := ⟨fun η ↦ by
    simpa [Subsingleton.elim (η : EuclideanSpace ℝ (Fin 0)) 0] using norm_eq_of_mem_sphere η⟩
  simp [sphereAvg_def, average_eq, integral_of_isEmpty]

private lemma ascPochhammer_eval_pos {x : ℝ} (hx : 0 < x) :
    ∀ n : ℕ, 0 < (ascPochhammer ℝ n).eval x
  | 0 => by simp
  | n + 1 => by
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]
    exact mul_pos (ascPochhammer_eval_pos hx n) (by positivity)

private lemma Gamma_add_nat_eq_mul_ascPochhammer {x : ℝ} (hx : 0 < x) :
    ∀ n : ℕ, Real.Gamma (x + (n : ℝ)) = Real.Gamma x * (ascPochhammer ℝ n).eval x
  | 0 => by simp
  | n + 1 => by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one (by positivity),
      Gamma_add_nat_eq_mul_ascPochhammer hx n, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
    ring

private lemma even_sum_univ {ι : Type*} [Fintype ι] {f : ι → ℕ} (hf : ∀ i, Even (f i)) :
    Even (∑ i : ι, f i) := by
  classical
  have h (s : Finset ι) : Even (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [sum_insert ha]; exact (hf a).add ih
  exact h univ

private lemma integral_pow_mul_exp_neg_sq (n : ℕ) :
    ∫ t : ℝ, t ^ n * Real.exp (-t ^ 2) =
      if Even n then Real.sqrt Real.pi * (ascPochhammer ℝ (n / 2)).eval (1 / 2) else 0 := by
  split_ifs with heven
  · set k := n / 2
    have hn : n = 2 * k := by obtain ⟨m, hm⟩ := heven; omega
    have h1 : ∫ x in Set.Ioi (0 : ℝ), x ^ (n : ℝ) * Real.exp (-x ^ (2 : ℝ)) =
        (1 / 2) * Real.Gamma (((n : ℝ) + 1) / 2) :=
      integral_rpow_mul_exp_neg_rpow two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hint_pos : IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-t ^ 2)) (Set.Ioi 0) volume := by
      have hint' : IntegrableOn (fun t : ℝ ↦ t ^ (n : ℝ) * Real.exp (-t ^ (2 : ℝ)))
          (Set.Ioi 0) volume := by
        by_contra hnot
        have hpos : (1 / 2 : ℝ) * Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 :=
          mul_ne_zero (by norm_num) (Real.Gamma_pos_of_pos (by positivity)).ne'
        exact hpos (h1.symm.trans (integral_undef hnot))
      exact hint'.congr_fun (fun t _ ↦ by
        change t ^ (n : ℝ) * Real.exp (-t ^ (2 : ℝ)) = t ^ n * Real.exp (-t ^ 2)
        rw [Real.rpow_natCast, Real.rpow_two]) measurableSet_Ioi
    have hneg_eq : ∫ t in Set.Iic (0 : ℝ), t ^ n * Real.exp (-t ^ 2) =
        ∫ t in Set.Ioi (0 : ℝ), t ^ n * Real.exp (-t ^ 2) := by
      have h := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := fun t : ℝ ↦ t ^ n * Real.exp (-t ^ 2))
      simp only [neg_zero, heven.neg_pow, neg_sq] at h
      exact h.symm
    have hint_neg : IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-t ^ 2)) (Set.Iic 0) volume := by
      rw [integrableOn_Iic_iff_integrableOn_Iio]
      have hcomp := hint_pos.comp_neg
      rw [show -Set.Ioi (0 : ℝ) = Set.Iio 0 by ext x; simp] at hcomp
      exact hcomp.congr_fun (fun t _ ↦ by
        change (-t) ^ n * Real.exp (-(-t) ^ 2) = t ^ n * Real.exp (-t ^ 2)
        rw [heven.neg_pow, neg_sq]) measurableSet_Iio
    have htot : ∫ t : ℝ, t ^ n * Real.exp (-t ^ 2) =
        (∫ t in Set.Ioi (0 : ℝ), t ^ n * Real.exp (-t ^ 2)) +
        (∫ t in Set.Iic (0 : ℝ), t ^ n * Real.exp (-t ^ 2)) := by
      rw [← integral_add_compl measurableSet_Ioi
        (by
          rw [← integrableOn_univ, ← Set.union_compl_self (Set.Ioi (0 : ℝ)), Set.compl_Ioi]
          exact hint_pos.union hint_neg), Set.compl_Ioi]
    rw [htot, hneg_eq, ← two_mul,
      show (∫ t in Set.Ioi (0 : ℝ), t ^ n * Real.exp (-t ^ 2)) =
          ∫ x in Set.Ioi (0 : ℝ), x ^ (n : ℝ) * Real.exp (-x ^ (2 : ℝ)) from
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [Real.rpow_natCast, Real.rpow_two],
      h1, show ((n : ℝ) + 1) / 2 = 1 / 2 + (k : ℝ) by rw [hn]; push_cast; ring,
      Gamma_add_nat_eq_mul_ascPochhammer (by norm_num) k, Real.Gamma_one_half_eq]
    ring
  · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    have h := integral_neg_eq_self (f := fun t : ℝ ↦ t ^ n * Real.exp (-t ^ 2)) volume
    simp only [hodd.neg_pow, neg_sq, neg_mul, integral_neg] at h
    linarith

/-- Closed-form monomial moment formula on the unit sphere `S^{r - 1}` for `1 ≤ r`. -/
theorem sphereAvg_monomial {r : ℕ} (hr : 1 ≤ r) (α : Fin r →₀ ℕ) :
    sphereAvg (monomial α (1 : ℝ)) =
      if ∀ i : Fin r, Even (α i) then
        (∏ i : Fin r, (ascPochhammer ℝ (α i / 2)).eval (1 / 2)) /
          (ascPochhammer ℝ ((∑ i : Fin r, α i) / 2)).eval ((r : ℝ) / 2)
      else 0 := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  set d := ∑ i : Fin r, α i
  have hhom : (monomial α (1 : ℝ)).IsHomogeneous d :=
    isHomogeneous_monomial (1 : ℝ) (by
      change α.sum (fun _ e ↦ e) = d
      exact Finsupp.sum_fintype α (fun _ e ↦ e) (fun _ ↦ rfl))
  have hgauss := integral_eval_mul_eval_mul_exp_neg_norm_sq (σ := Fin r) (P := 1)
    (Q := monomial α 1) (a := 0) (b := d) (isHomogeneous_one _ _) hhom
  simp only [map_one, one_mul, one_apply, Fintype.card_fin, Nat.cast_zero,
    add_zero] at hgauss
  have hlhs : (∫ x : EuclideanSpace ℝ (Fin r), eval x (monomial α 1) * Real.exp (-‖x‖ ^ 2)) =
      ∏ i : Fin r, ∫ t : ℝ, t ^ (α i) * Real.exp (-t ^ 2) := by
    have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι :=
      Fin r)).symm.integral_comp'
      (g := fun x : EuclideanSpace ℝ (Fin r) ↦ eval x (monomial α 1) * Real.exp (-‖x‖ ^ 2))
    rw [← hmp]
    have hfn : (fun x : Fin r → ℝ ↦
        eval (((MeasurableEquiv.toLp 2 (Fin r → ℝ)).symm.symm x : EuclideanSpace ℝ (Fin r)))
          (monomial α 1) * Real.exp (-‖((MeasurableEquiv.toLp 2 (Fin r → ℝ)).symm.symm x :
            EuclideanSpace ℝ (Fin r))‖ ^ 2)) =
        fun x : Fin r → ℝ ↦ ∏ i : Fin r, (x i ^ (α i) * Real.exp (-(x i) ^ 2)) := by
      ext x
      simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp, eval_monomial, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
        sq_abs, ← Real.exp_sum, ← sum_neg_distrib, prod_mul_distrib]
    rw [hfn, MeasureTheory.volume_pi]
    convert integral_fintype_prod_eq_prod (μ := fun _ : Fin r ↦ (volume : Measure ℝ))
      (fun i (t : ℝ) ↦ t ^ (α i) * Real.exp (-t ^ 2))
  have hrhs : (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
      sphereEval (monomial α 1) u ∂(volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere) =
      (2 * Real.pi ^ ((r : ℝ) / 2) / Real.Gamma ((r : ℝ) / 2)) *
        sphereAvg (monomial α (1 : ℝ)) := by
    rw [← EuclideanSpace.sphereSurfaceArea_eq_two_mul_pi_pow_div_gamma hr,
      EuclideanSpace.sphereSurfaceArea_def, sphereAvg_def, ← smul_eq_mul,
      measure_smul_average]
  rw [hlhs, hrhs] at hgauss
  have hpi_pos : 0 < Real.pi ^ ((r : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hG_pos : 0 < Real.Gamma ((r : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hGd_pos : 0 < Real.Gamma (((r : ℝ) + (d : ℝ)) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hgauss' : ∏ i : Fin r, ∫ t : ℝ, t ^ (α i) * Real.exp (-t ^ 2) =
      (Real.pi ^ ((r : ℝ) / 2) * (Real.Gamma (((r : ℝ) +
        (d : ℝ)) / 2) / Real.Gamma ((r : ℝ) / 2))) *
        sphereAvg (monomial α (1 : ℝ)) := by
    rw [hgauss]; ring
  simp_rw [integral_pow_mul_exp_neg_sq] at hgauss'
  split_ifs with hall
  · have hd_even : d = 2 * (d / 2) := by
      obtain ⟨k, hk⟩ := even_sum_univ hall; omega
    have hprod : (∏ i : Fin r,
          if Even (α i) then Real.sqrt Real.pi * (ascPochhammer ℝ (α i / 2)).eval (1 / 2) else 0) =
        Real.pi ^ ((r : ℝ) / 2) * ∏ i : Fin r, (ascPochhammer ℝ (α i / 2)).eval (1 / 2) := by
      simp_rw [show ∀ i : Fin r, (if Even (α i) then Real.sqrt Real.pi *
          (ascPochhammer ℝ (α i / 2)).eval (1 / 2) else 0) =
          Real.sqrt Real.pi * (ascPochhammer ℝ (α i / 2)).eval (1 / 2) from
          fun i ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hall i) h,
        prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
      ring_nf
    have hGr : Real.Gamma (((r : ℝ) + (d : ℝ)) / 2) / Real.Gamma ((r : ℝ) / 2) =
        (ascPochhammer ℝ (d / 2)).eval ((r : ℝ) / 2) := by
      have hd_cast : ((r : ℝ) + (d : ℝ)) / 2 = (r : ℝ) / 2 + ((d / 2 : ℕ) : ℝ) := by
        have h2 : (d : ℝ) = 2 * ((d / 2 : ℕ) : ℝ) := by exact_mod_cast hd_even
        linarith
      rw [hd_cast, Gamma_add_nat_eq_mul_ascPochhammer (by positivity) (d / 2),
        mul_div_cancel_left₀ _ hG_pos.ne']
    rw [hprod, hGr] at hgauss'
    have hcancel := mul_left_cancel₀ hpi_pos.ne' (by linarith :
      Real.pi ^ ((r : ℝ) / 2) * (∏ i : Fin r, (ascPochhammer ℝ (α i / 2)).eval (1 / 2)) =
      Real.pi ^ ((r : ℝ) / 2) * ((ascPochhammer ℝ (d / 2)).eval ((r : ℝ) / 2) *
        sphereAvg (monomial α (1 : ℝ))))
    exact (eq_div_iff (ascPochhammer_eval_pos (by positivity) _).ne').mpr (by linarith)
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hne_ev : ¬ Even (α i₀) := Nat.not_even_iff_odd.mpr hi₀
    rw [prod_eq_zero (mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hne_ev)] at hgauss'
    exact (mul_eq_zero.mp hgauss'.symm).resolve_left (by positivity)

/-- The spherical average of any odd-degree homogeneous polynomial vanishes. -/
theorem sphereAvg_eq_zero_of_odd {r n : ℕ} (hn : Odd n)
    {Q : MvPolynomial (Fin r) ℝ} (hQ : Q.IsHomogeneous n) : sphereAvg Q = 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact sphereAvg_eq_zero_of_fin_zero Q
  · have hQ_eq : Q = ∑ α ∈ Q.support, Q.coeff α • monomial α (1 : ℝ) := by
      conv_lhs => rw [Q.as_sum]
      exact sum_congr rfl fun _ _ ↦ by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hQ_eq, sphereAvg_sum]
    refine sum_eq_zero fun α hα ↦ ?_
    rw [sphereAvg_smul, sphereAvg_monomial hr α, ite_eq_right_iff.mpr]
    · ring
    · intro hall
      have hdeg : ∑ i : Fin r, α i = n := by
        have h1 := hQ (mem_support_iff.mp hα)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h1
        simpa using h1
      exact absurd (hdeg ▸ even_sum_univ hall) (Nat.not_even_iff_odd.mpr hn)

/-- Multiplying by a power of `MvPolynomial.normSq` does not change the spherical average. -/
theorem sphereAvg_normSq_pow_mul {r : ℕ} (k : ℕ) (h : MvPolynomial (Fin r) ℝ) :
    sphereAvg (normSq (Fin r) ℝ ^ k * h) = sphereAvg h := by
  simp only [sphereAvg_def, map_mul, map_pow, sphereEval_normSq, one_pow, one_mul]

/-- Pizzetti's identity relating the spherical average of `laplacian Q` to that of `Q` for any
homogeneous polynomial `Q` of degree `n` in `ℝ^r`. -/
theorem sphereAvg_laplacian {r n : ℕ} {Q : MvPolynomial (Fin r) ℝ} (hQ : Q.IsHomogeneous n) :
    sphereAvg (laplacian Q) = (n : ℝ) * ((n : ℝ) + (r : ℝ) - 2) * sphereAvg Q := by
  let S : Submodule ℝ (MvPolynomial (Fin r) ℝ) :=
    { carrier := {P | sphereAvg (laplacian P) = (n : ℝ) * ((n : ℝ) + (r : ℝ) - 2) * sphereAvg P}
      add_mem' := fun {a b} ha hb ↦ by
        change sphereAvg (laplacian a) = _ at ha
        change sphereAvg (laplacian b) = _ at hb
        change sphereAvg (laplacian (a + b)) = _
        rw [map_add, sphereAvg_add, sphereAvg_add]; linarith
      zero_mem' := by change sphereAvg (laplacian 0) = _; simp
      smul_mem' := fun c {P} hP ↦ by
        change sphereAvg (laplacian P) = _ at hP
        change sphereAvg (laplacian (c • P)) = _
        rw [map_smul, sphereAvg_smul, sphereAvg_smul, hP]; ring }
  have hmem : Q ∈ homogeneousSubmodule (Fin r) ℝ n := hQ
  rw [homogeneousSubmodule_eq_iSup_map_mulLeft_normSq_pow] at hmem
  have hle : (⨆ k ≤ n / 2, (harmonicSubmodule (Fin r) ℝ (n - 2 * k)).map
      (LinearMap.mulLeft ℝ (normSq (Fin r) ℝ ^ k))) ≤ S := by
    refine iSup₂_le fun k hk ↦ Submodule.map_le_iff_le_comap.mpr fun h hh ↦ ?_
    rw [mem_harmonicSubmodule_iff] at hh
    change sphereAvg (laplacian (normSq (Fin r) ℝ ^ k * h)) =
      (n : ℝ) * ((n : ℝ) + (r : ℝ) - 2) * sphereAvg (normSq (Fin r) ℝ ^ k * h)
    by_cases hl : n - 2 * k = 0
    · have hn : n = 2 * k := by omega
      rcases k with _ | k'
      · simp [hn, hh.2]
      · rw [laplacian_normSq_pow_mul hh.1 hh.2 k', ← Nat.cast_smul_eq_nsmul ℝ, sphereAvg_smul,
          sphereAvg_normSq_pow_mul, sphereAvg_normSq_pow_mul]
        simp only [hl, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
          Nat.cast_one, mul_zero, zero_add]
        rw [hn]; push_cast; ring
    · have hzero : sphereAvg h = 0 := by
        have h1 : (1 : MvPolynomial (Fin r) ℝ) ∈ harmonicSubmodule (Fin r) ℝ 0 :=
          mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_one _ _, by simpa using laplacian_C (1 : ℝ)⟩
        have hint : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
            sphereEval h u ∂(volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere = 0 := by
          simpa using integral_sphereEval_mul_toSphere_eq_zero_of_ne
            h1 (mem_harmonicSubmodule_iff.mpr hh) (Ne.symm hl)
        rw [sphereAvg_def, average_eq, hint, smul_zero]
      rw [sphereAvg_normSq_pow_mul, hzero, mul_zero]
      rcases k with _ | k'
      · simp [hh.2]
      · rw [laplacian_normSq_pow_mul hh.1 hh.2 k', ← Nat.cast_smul_eq_nsmul ℝ, sphereAvg_smul,
          sphereAvg_normSq_pow_mul, hzero, mul_zero]
  exact hle hmem

/-- Scaling law for the spherical average of a polynomial embedded from `ℝ^p` into `ℝ^r`. -/
theorem sphereAvg_rename_embed {p r : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r) {d : ℕ}
    {P : MvPolynomial (Fin p) ℝ} (hP : P.IsHomogeneous (2 * d)) :
    sphereAvg (rename (Fin.castLE hpr) P) =
      ((ascPochhammer ℝ d).eval ((p : ℝ) / 2) / (ascPochhammer ℝ d).eval ((r : ℝ) / 2)) *
        sphereAvg P := by
  have hP_eq : P = ∑ α ∈ P.support, P.coeff α • monomial α (1 : ℝ) := by
    conv_lhs => rw [P.as_sum]
    exact sum_congr rfl fun _ _ ↦ by rw [smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hP_eq]
  conv_rhs => rw [hP_eq]
  simp only [map_sum, map_smul, rename_monomial, sphereAvg_sum, sphereAvg_smul, mul_sum]
  refine sum_congr rfl fun α hα ↦ ?_
  have hdeg : ∑ i : Fin p, α i = 2 * d := by
    have h1 := hP (mem_support_iff.mp hα)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h1
    simpa using h1
  set β : Fin r →₀ ℕ := Finsupp.mapDomain (Fin.castLE hpr) α
  have hβ (j : Fin r) : β j = if h : j.val < p then α ⟨j.val, h⟩ else 0 := by
    dsimp only [β]
    split_ifs with hj
    · have hj_eq : j = Fin.castLE hpr ⟨j.val, hj⟩ := rfl
      conv_lhs => rw [hj_eq]
      rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        sum_eq_single ⟨j.val, hj⟩]
      · simp
      · intro i _ hi
        exact Finsupp.single_eq_of_ne fun h ↦ hi (Fin.castLE_injective hpr h.symm)
      · intro h; exact absurd (mem_univ _) h
    · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ ↦ hj (hi ▸ i.isLt)
  have hsum_β : ∑ j : Fin r, β j = 2 * d := by
    rw [← hdeg]
    rw [show (∑ j : Fin r, β j) = ∑ j ∈ univ.filter (fun j : Fin r ↦ j.val < p), β j from
      (sum_subset (filter_subset _ _) fun j _ hj ↦ by
        have hnot : ¬ j.val < p := fun h ↦ hj (mem_filter.mpr ⟨mem_univ _, h⟩)
        rw [hβ j, dite_eq_right_iff.mpr fun h ↦ absurd h hnot]).symm]
    refine sum_bij (fun j hj ↦ ⟨j.val, (mem_filter.mp hj).2⟩) (fun _ _ ↦ mem_univ _)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun i _ ↦ ⟨Fin.castLE hpr i, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, rfl⟩)
      fun j hj ↦ ?_
    rw [hβ j]
    split_ifs with h
    · rfl
    · exact absurd (mem_filter.mp hj).2 h
  have hev : (∀ j : Fin r, Even (β j)) ↔ (∀ i : Fin p, Even (α i)) :=
    ⟨fun h i ↦ by simpa [hβ (Fin.castLE hpr i), i.isLt] using h (Fin.castLE hpr i),
     fun h j ↦ by
       rw [hβ]
       split_ifs with hj
       · exact h ⟨j.val, hj⟩
       · exact ⟨0, rfl⟩⟩
  rw [sphereAvg_monomial (by omega : 1 ≤ r) β, sphereAvg_monomial hp α, hsum_β, hdeg]
  by_cases hall : ∀ i : Fin p, Even (α i)
  · have hall' : ∀ j : Fin r, Even (β j) := hev.mpr hall
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hall' h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hall h)]
    have hpr_eq : (∏ j : Fin r, (ascPochhammer ℝ (β j / 2)).eval (1 / 2)) =
        ∏ i : Fin p, (ascPochhammer ℝ (α i / 2)).eval (1 / 2) := by
      rw [show (∏ j : Fin r, (ascPochhammer ℝ (β j / 2)).eval (1 / 2)) =
            ∏ j ∈ univ.filter (fun j : Fin r ↦ j.val < p),
              (ascPochhammer ℝ (β j / 2)).eval (1 / 2) from
        (prod_subset (filter_subset _ _) fun j _ hj ↦ by
          have : ¬ j.val < p := fun h ↦ hj (mem_filter.mpr ⟨mem_univ _, h⟩)
          simp [hβ j, this]).symm]
      refine prod_bij (fun j hj ↦ ⟨j.val, (mem_filter.mp hj).2⟩) (fun _ _ ↦ mem_univ _)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ ↦ ⟨Fin.castLE hpr i, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, rfl⟩)
        (fun j hj ↦ by simp [hβ j, (mem_filter.mp hj).2])
    have hp_pos : (0 : ℝ) < (p : ℝ) / 2 := by
      have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    have hr_pos : (0 : ℝ) < (r : ℝ) / 2 := by
      have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    rw [Nat.mul_div_cancel_left _ two_pos, hpr_eq]
    field_simp [(ascPochhammer_eval_pos hp_pos d).ne', (ascPochhammer_eval_pos hr_pos d).ne']
  · have hall' : ¬ ∀ j : Fin r, Even (β j) := fun h ↦ hall (hev.mp h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hall'),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hall)]
    ring

end SphericalPolynomialAverage

end PaperLib.MvPolynomial
