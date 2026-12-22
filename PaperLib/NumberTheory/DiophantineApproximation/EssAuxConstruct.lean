/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.NumberTheory.Height.MvPolynomial
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.BlockSubst

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.SiegelsLemma
import TauCeti.Algebra.Order.Antidiag.Moments
import TauCeti.NumberTheory.Height.NumberField

/-!
# Auxiliary polynomial construction over `ℤ` via Hoeffding's lemma and Siegel's lemma

This file constructs the multihomogeneous integer auxiliary polynomial `P ∈ ℤ[X_{h,k}]` used in
the Evertse–Schlickewei–Schmidt quantitative subspace theorem, with height bounds independent of
`[K : ℚ]` and `|S|`.

## Main definitions and results

* `TauCeti.aeval_blockSubst` and `TauCeti.hasseDeriv_blockSubst_support`: algebra-evaluation and
  Hasse-derivative support propagation lemmas for `MvPolynomial.blockSubst`.
* `TauCeti.card_simplex_filter_abs_sub_gt_le`: Hoeffding tail bound on the product of `m`
  `N`-simplices `MvPolynomial.multiMons (Fin N) d`: the fraction of exponent vectors whose
  normalized coordinate sum `∑ h, s (h, k) / d h` deviates from `m / N` by more than `m * η` is
  at most `2 * exp (-2 * m * η ^ 2)`.
* `TauCeti.exists_auxPoly_int`: Siegel's lemma constructs a nonzero multihomogeneous polynomial
  `P : MvPolynomial (Fin m × Fin N) ℤ` of multidegree `d` with coefficient bound
  `((2 ^ N) * N * H) ^ (∑ h, d h)` whose `MvPolynomial.blockSubst (A τ)` transforms all have
  support concentrated within `m * η` of `m / N` in every coordinate.
* `TauCeti.logHeight_map_auxPoly_le`: mapping `P` into any number field `K` preserves
  nonvanishing and multihomogeneity and bounds `logHeight` by
  `[K : ℚ] * (∑ h, d h) * log (2 ^ N * N * H)`.
-/

public section

namespace TauCeti

open Finset MvPolynomial
open scoped Matrix.Norms.Elementwise

/-! ### Part 1: Additional `MvPolynomial.blockSubst` corollaries -/

section BlockSubstExtras

theorem aeval_blockSubst {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {κ ι : Type*} [Fintype ι] (A : Matrix ι ι R) (y : κ × ι → S)
    (P : MvPolynomial (κ × ι) R) :
    aeval y (MvPolynomial.blockSubst A P) =
      aeval (fun p ↦ ∑ j : ι, algebraMap R S (A p.2 j) * y (p.1, j)) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p q hp =>
    rcases q with ⟨h, i⟩
    simp [hp, MvPolynomial.blockSubst_X, map_sum]

/-- Support propagation for Hasse derivatives under an invertible block-linear substitution: every
monomial `J` in `MvPolynomial.blockSubst A⁻¹ (hasseDeriv I P)` comes from a monomial `J + e` in
`MvPolynomial.blockSubst A⁻¹ P` whose shift `e` has the same block degrees as `I`. -/
theorem hasseDeriv_blockSubst_support {R : Type*} [CommRing R] {κ ι : Type*}
    [Finite κ] [Fintype ι] [DecidableEq ι] {A : Matrix ι ι R} (hA : IsUnit A.det)
    {P : MvPolynomial (κ × ι) R} {I J : κ × ι →₀ ℕ}
    (hJ : J ∈ (MvPolynomial.blockSubst A⁻¹ (hasseDeriv I P)).support) :
    ∃ e : κ × ι →₀ ℕ,
      (∀ h : κ, ∑ j : ι, e (h, j) = ∑ j : ι, I (h, j)) ∧
      J + e ∈ (MvPolynomial.blockSubst A⁻¹ P).support := by
  by_contra hnone
  push Not at hnone
  have hzero : (MvPolynomial.blockSubst A⁻¹ (hasseDeriv I P)).coeff J = 0 :=
    MvPolynomial.coeff_blockSubst_hasseDeriv_eq_zero_of_forall_coeff_add hA fun e he ↦
      notMem_support_iff.mp (hnone e he)
  exact mem_support_iff.mp hJ hzero

end BlockSubstExtras

/-! ### Part 2: Hoeffding's lemma on the product of `m` simplices -/

section Hoeffding

/-- Elementary 1D Hoeffding MGF bound: for `μ ∈ [0, 1]` and any `t : ℝ`,
`exp (-t * μ) * (1 - μ + μ * exp t) ≤ exp (t ^ 2 / 8)`. -/
private theorem hoeffding_bernoulli_mgf {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (t : ℝ) :
    Real.exp (-t * μ) * (1 - μ + μ * Real.exp t) ≤ Real.exp (t ^ 2 / 8) := by
  rcases hμ0.eq_or_lt with rfl | hμpos
  · simp only [mul_zero, Real.exp_zero, sub_zero, zero_mul, add_zero, one_mul]
    exact Real.one_le_exp (by positivity)
  rcases hμ1.eq_or_lt with rfl | hμlt
  · rw [sub_self, zero_add, one_mul, mul_one, ← Real.exp_add, neg_add_cancel]
    exact Real.exp_le_exp.mpr (by positivity)
  set φ : ℝ → ℝ := fun x ↦ 1 - μ + μ * Real.exp x
  have hφ_pos : ∀ x : ℝ, 0 < φ x := fun x ↦ by
    have : 0 < Real.exp x := Real.exp_pos x
    nlinarith
  set g : ℝ → ℝ := fun x ↦ -x * μ + Real.log (φ x)
  set h : ℝ → ℝ := fun x ↦ x ^ 2 / 8 - g x
  set p : ℝ → ℝ := fun x ↦ μ * Real.exp x / φ x
  set h' : ℝ → ℝ := fun x ↦ x / 4 + μ - p x
  have hφ' : ∀ x : ℝ, HasDerivAt φ (μ * Real.exp x) x := fun x ↦ by
    simpa only [zero_add] using
      (hasDerivAt_const x (1 - μ)).fun_add ((Real.hasDerivAt_exp x).const_mul μ)
  have hh' : ∀ x : ℝ, HasDerivAt h (h' x) x := fun x ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 8) (x / 4) x := by
      convert ((hasDerivAt_pow 2 x).div_const (8 : ℝ)) using 1
      ring
    have hg : HasDerivAt g (-μ + p x) x := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x * μ) (-μ) x := by
        simpa using (hasDerivAt_id x).neg.mul_const μ
      exact h1.fun_add ((hφ' x).log (hφ_pos x).ne')
    convert hsq.fun_sub hg using 1
    simp only [h']
    ring
  have hh'' : ∀ x : ℝ, HasDerivAt h' (1 / 4 - p x * (1 - p x)) x := fun x ↦ by
    have hp : HasDerivAt p (p x * (1 - p x)) x := by
      have hd := ((Real.hasDerivAt_exp x).const_mul μ).div (hφ' x) (hφ_pos x).ne'
      convert hd using 1
      have hne : φ x ≠ 0 := (hφ_pos x).ne'
      simp only [p, φ] at hne ⊢
      field_simp [hne]
    have hlin : HasDerivAt (fun x : ℝ ↦ x / 4 + μ) (1 / 4) x := by
      simpa only [add_zero] using
        ((hasDerivAt_id' x).div_const (4 : ℝ)).fun_add (hasDerivAt_const x μ)
    exact hlin.fun_sub hp
  have hh'_mono : Monotone h' := monotone_of_deriv_nonneg (fun x ↦ (hh'' x).differentiableAt)
    fun x ↦ by
      rw [(hh'' x).deriv]
      nlinarith [sq_nonneg (p x - 1 / 2)]
  have hh'0 : h' 0 = 0 := by
    simp [h', p, φ]
  have hh0 : h 0 = 0 := by
    simp [h, g, φ]
  have hht : 0 ≤ h t := by
    rcases le_total 0 t with ht | ht
    · have hmono : MonotoneOn h (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ ↦ (hh' x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hh' x).differentiableAt.differentiableWithinAt)
          fun x hx ↦ by
            rw [(hh' x).deriv, ← hh'0]
            exact hh'_mono (interior_subset hx)
      rw [← hh0]
      exact hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
    · have hanti : AntitoneOn h (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun x _ ↦ (hh' x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hh' x).differentiableAt.differentiableWithinAt)
          fun x hx ↦ by
            rw [(hh' x).deriv, ← hh'0]
            exact hh'_mono (interior_subset hx)
      rw [← hh0]
      exact hanti ht (show (0 : ℝ) ∈ Set.Iic 0 from le_rfl) ht
  have hgt : g t ≤ t ^ 2 / 8 := by linarith [show h t = t ^ 2 / 8 - g t from rfl]
  calc Real.exp (-t * μ) * φ t
      = Real.exp (-t * μ) * Real.exp (Real.log (φ t)) := by rw [Real.exp_log (hφ_pos t)]
    _ = Real.exp (g t) := by rw [← Real.exp_add]
    _ ≤ Real.exp (t ^ 2 / 8) := Real.exp_le_exp.mpr hgt

/-- Finite-sum Hoeffding MGF bound: if `f` takes values in `[0, 1]` on a nonempty finset `S` with
mean `μ`, then `∑ a ∈ S, exp (t * (f a - μ)) ≤ #S * exp (t ^ 2 / 8)`. -/
private theorem sum_exp_sub_mean_le {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {f : α → ℝ} (hf0 : ∀ a ∈ S, 0 ≤ f a) (hf1 : ∀ a ∈ S, f a ≤ 1)
    {μ : ℝ} (hμ : ∑ a ∈ S, f a = (S.card : ℝ) * μ) (t : ℝ) :
    ∑ a ∈ S, Real.exp (t * (f a - μ)) ≤ (S.card : ℝ) * Real.exp (t ^ 2 / 8) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hμ0 : 0 ≤ μ := by
    have hsum0 : 0 ≤ ∑ a ∈ S, f a := Finset.sum_nonneg hf0
    nlinarith
  have hμ1 : μ ≤ 1 := by
    have hsum1 : ∑ a ∈ S, f a ≤ (S.card : ℝ) := by
      calc ∑ a ∈ S, f a ≤ ∑ _a ∈ S, (1 : ℝ) := Finset.sum_le_sum hf1
        _ = (S.card : ℝ) := by simp
    nlinarith
  have hconv : ∀ a ∈ S, Real.exp (t * f a) ≤ 1 - f a + f a * Real.exp t := fun a ha ↦ by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
      (sub_nonneg.mpr (hf1 a ha)) (hf0 a ha) (sub_add_cancel 1 (f a))
    simpa [smul_eq_mul, mul_comm] using h
  calc ∑ a ∈ S, Real.exp (t * (f a - μ))
      = Real.exp (-t * μ) * ∑ a ∈ S, Real.exp (t * f a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-t * μ) * ∑ a ∈ S, (1 - f a + f a * Real.exp t) := by
        gcongr with a ha
        exact hconv a ha
    _ = (S.card : ℝ) * (Real.exp (-t * μ) * (1 - μ + μ * Real.exp t)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one, ← Finset.sum_mul, hμ]
        ring
    _ ≤ (S.card : ℝ) * Real.exp (t ^ 2 / 8) := by
        gcongr
        exact hoeffding_bernoulli_mgf hμ0 hμ1 t

/-- **Product-simplex Hoeffding tail bound**: on the multidegree-`d` exponent set
`MvPolynomial.multiMons (Fin N) d` (`2 ≤ N`, `∀ h, 0 < d h`), for any fixed coordinate `k : Fin N`
and `η > 0`, at most a `2 * exp (-2 * m * η ^ 2)` fraction of exponent vectors have
`|(∑ h, s (h, k) / d h) - m / N| > m * η`. -/
theorem card_simplex_filter_abs_sub_gt_le {m N : ℕ} (hN : 2 ≤ N)
    {d : Fin m → ℕ} (hd : ∀ h, 0 < d h) {η : ℝ} (hη : 0 < η) (k : Fin N) :
    (((multiMons (Fin N) d).filter fun s ↦
        |(∑ h : Fin m, (s (h, k) : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ)| >
          (m : ℝ) * η).card : ℝ) ≤
      2 * Real.exp (-2 * (m : ℝ) * η ^ 2) * ((multiMons (Fin N) d).card : ℝ) := by
  classical
  set S : Fin m → Finset (Fin N →₀ ℕ) := fun h ↦ (univ : Finset (Fin N)).finsuppAntidiag (d h)
  set Pset := Fintype.piFinset S
  -- Bijection between `multiMons (Fin N) d` and `Pset = Fintype.piFinset S`.
  have hS_ne (h : Fin m) : (S h).Nonempty := ⟨Finsupp.single k (d h), by
    simp [S, Finset.mem_finsuppAntidiag]⟩
  have hblock_mgf (h : Fin m) (t : ℝ) :
      ∑ a ∈ S h, Real.exp (t * ((a k : ℝ) / (d h : ℝ) - (1 : ℝ) / (N : ℝ))) ≤
        ((S h).card : ℝ) * Real.exp (t ^ 2 / 8) := by
    have hmean : ∑ a ∈ S h, (a k : ℝ) / (d h : ℝ) = ((S h).card : ℝ) * ((1 : ℝ) / (N : ℝ)) := by
      have hm := Finset.card_mul_sum_finsuppAntidiag_apply (mem_univ k) (d h)
      have hmR : (N : ℝ) * (∑ a ∈ S h, (a k : ℝ)) = (d h : ℝ) * ((S h).card : ℝ) := by
        simpa [S, Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) hm
      have hdpos : (d h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd h).ne'
      have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← Finset.sum_div]
      field_simp [hdpos, hNpos]
      linarith
    refine sum_exp_sub_mean_le (hS_ne h) (fun a _ ↦ by positivity) (fun a ha ↦ ?_) hmean t
    have hle : a k ≤ d h := by
      have hsum : ∑ j : Fin N, a j = d h := (Finset.mem_finsuppAntidiag.mp ha).1
      calc a k ≤ ∑ j : Fin N, a j :=
            Finset.single_le_sum (f := fun j ↦ a j) (fun _ _ ↦ Nat.zero_le _) (mem_univ k)
        _ = d h := hsum
    exact (div_le_one (Nat.cast_pos.mpr (hd h))).mpr (Nat.cast_le.mpr hle)
  -- Product MGF bound on `Pset`.
  have hprod_mgf (t : ℝ) :
      ∑ g ∈ Pset, Real.exp (t * ((∑ h : Fin m, (g h k : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ))) ≤
        (Pset.card : ℝ) * Real.exp ((m : ℝ) * (t ^ 2 / 8)) := by
    have hrewrite (g : Fin m → (Fin N →₀ ℕ)) :
        Real.exp (t * ((∑ h : Fin m, (g h k : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ))) =
          ∏ h : Fin m, Real.exp (t * ((g h k : ℝ) / (d h : ℝ) - (1 : ℝ) / (N : ℝ))) := by
      rw [← Real.exp_sum]
      congr 1
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    simp_rw [hrewrite]
    dsimp only [Pset]
    rw [← Finset.prod_univ_sum (t := S)
      (f := fun h a ↦ Real.exp (t * ((a k : ℝ) / (d h : ℝ) - (1 : ℝ) / (N : ℝ))))]
    calc ∏ h : Fin m, ∑ a ∈ S h, Real.exp (t * ((a k : ℝ) / (d h : ℝ) - (1 : ℝ) / (N : ℝ)))
        ≤ ∏ h : Fin m, (((S h).card : ℝ) * Real.exp (t ^ 2 / 8)) :=
          Finset.prod_le_prod₀ (fun h _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
            fun h _ ↦ hblock_mgf h t
      _ = (∏ h : Fin m, ((S h).card : ℝ)) * ∏ _h : Fin m, Real.exp (t ^ 2 / 8) :=
          Finset.prod_mul_distrib
      _ = (Pset.card : ℝ) * Real.exp ((m : ℝ) * (t ^ 2 / 8)) := by
          rw [Fintype.card_piFinset, Nat.cast_prod, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, ← Real.exp_natCast_mul]
  -- One-sided Chernoff tail bound on `Pset` for `±(∑ h, g h k / d h - m / N) > m * η`.
  have htail (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
      ((Pset.filter fun g ↦
          sgn * ((∑ h : Fin m, (g h k : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ)) >
            (m : ℝ) * η).card : ℝ) ≤
        Real.exp (-2 * (m : ℝ) * η ^ 2) * (Pset.card : ℝ) := by
    set F := Pset.filter fun g ↦
      sgn * ((∑ h : Fin m, (g h k : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ)) > (m : ℝ) * η
    have hsq : (sgn * (4 * η)) ^ 2 = 16 * η ^ 2 := by
      rcases hsgn with rfl | rfl <;> ring
    have hmarkov : (F.card : ℝ) * Real.exp (4 * (m : ℝ) * η ^ 2) ≤
        (Pset.card : ℝ) * Real.exp (2 * (m : ℝ) * η ^ 2) := by
      calc (F.card : ℝ) * Real.exp (4 * (m : ℝ) * η ^ 2)
          = ∑ _g ∈ F, Real.exp (4 * (m : ℝ) * η ^ 2) := by simp [nsmul_eq_mul]
        _ ≤ ∑ g ∈ F, Real.exp ((sgn * (4 * η)) *
              ((∑ h : Fin m, (g h k : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ))) := by
            refine Finset.sum_le_sum fun g hg ↦ Real.exp_le_exp.mpr ?_
            have hgt : (m : ℝ) * η <
                sgn * ((∑ h : Fin m, (g h k : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ)) :=
              (Finset.mem_filter.mp hg).2
            nlinarith
        _ ≤ ∑ g ∈ Pset, Real.exp ((sgn * (4 * η)) *
              ((∑ h : Fin m, (g h k : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ (Real.exp_pos _).le
        _ ≤ (Pset.card : ℝ) * Real.exp ((m : ℝ) * ((sgn * (4 * η)) ^ 2 / 8)) :=
            hprod_mgf (sgn * (4 * η))
        _ = (Pset.card : ℝ) * Real.exp (2 * (m : ℝ) * η ^ 2) := by
            rw [hsq]; congr 2; ring
    have hexp_pos : 0 < Real.exp (4 * (m : ℝ) * η ^ 2) := Real.exp_pos _
    have hdiv : (F.card : ℝ) ≤
        (Pset.card : ℝ) * Real.exp (2 * (m : ℝ) * η ^ 2) / Real.exp (4 * (m : ℝ) * η ^ 2) :=
      (le_div_iff₀ hexp_pos).mpr hmarkov
    refine hdiv.trans_eq ?_
    rw [mul_div_assoc, ← Real.exp_sub, mul_comm]
    congr 2; ring
  -- Combine both tails on `Pset` and transport along the bijection `multiMons (Fin N) d ≃ Pset`.
  have hPi_two :
      ((Pset.filter fun g ↦
          |(∑ h : Fin m, (g h k : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ)| >
            (m : ℝ) * η).card : ℝ) ≤
        2 * Real.exp (-2 * (m : ℝ) * η ^ 2) * (Pset.card : ℝ) := by
    have hsub :
        (Pset.filter fun g ↦
            |(∑ h : Fin m, (g h k : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ)| > (m : ℝ) * η) ⊆
          (Pset.filter fun g ↦
              (1 : ℝ) * ((∑ h : Fin m, (g h k : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ)) >
                (m : ℝ) * η) ∪
          (Pset.filter fun g ↦
              (-1 : ℝ) * ((∑ h : Fin m, (g h k : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ)) >
                (m : ℝ) * η) := by
      intro g hg
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      obtain ⟨hgP, hgt⟩ := Finset.mem_filter.mp hg
      rcases lt_or_gt_of_ne
        (a := (∑ h : Fin m, (g h k : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ)) (b := 0) (by
        intro h0
        have : |(∑ h : Fin m, (g h k : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ)| = 0 := by
          rw [h0, abs_zero]
        have : 0 ≤ (m : ℝ) * η := by positivity
        linarith) with hneg | hpos
      · right; refine ⟨hgP, ?_⟩
        rw [abs_of_neg hneg] at hgt; linarith
      · left; refine ⟨hgP, ?_⟩
        rw [abs_of_pos hpos] at hgt; linarith
    have hcard_le :
        ((Pset.filter fun g ↦
            |(∑ h : Fin m, (g h k : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ)| >
              (m : ℝ) * η).card : ℝ) ≤
          ((Pset.filter fun g ↦
              (1 : ℝ) * ((∑ h : Fin m, (g h k : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ)) >
                (m : ℝ) * η).card : ℝ) +
          ((Pset.filter fun g ↦
              (-1 : ℝ) * ((∑ h : Fin m, (g h k : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ)) >
                (m : ℝ) * η).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    linarith [htail 1 (Or.inl rfl), htail (-1) (Or.inr rfl)]
  have hcard_eq : (multiMons (Fin N) d).card = Pset.card := by
    rw [card_multiMons, Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun h _ ↦ by
      simp [S, Finset.card_finsuppAntidiag_nat_eq_choose]
  have hfilt_eq :
      ((multiMons (Fin N) d).filter fun s ↦
          |(∑ h : Fin m, (s (h, k) : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ)| > (m : ℝ) * η).card =
      (Pset.filter fun g ↦
          |(∑ h : Fin m, (g h k : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ)| > (m : ℝ) * η).card := by
    refine Finset.card_bij (fun s _ h ↦ s.curry h) ?_ ?_ ?_
    · intro s hs
      obtain ⟨hsM, hgt⟩ := Finset.mem_filter.mp hs
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun h ↦ Finset.mem_finsuppAntidiag.mpr ⟨?_, subset_univ _⟩, ?_⟩
      · change ∑ j : Fin N, s.curry h j = d h
        simpa [Finsupp.curry_apply] using (mem_multiMons.mp hsM) h
      · simpa [Finsupp.curry_apply] using hgt
    · intro s₁ _ s₂ _ hcur
      ext ⟨h, j⟩
      simpa [Finsupp.curry_apply] using DFunLike.congr_fun (congrFun hcur h) j
    · intro g hg
      obtain ⟨hgP, hgt⟩ := Finset.mem_filter.mp hg
      refine ⟨Finsupp.uncurry (Finsupp.equivFunOnFinite.symm g), ?_, ?_⟩
      · rw [Finset.mem_filter, mem_multiMons]
        refine ⟨fun h ↦ ?_, ?_⟩
        · simpa [Finsupp.uncurry_apply] using
            (Finset.mem_finsuppAntidiag.mp (Fintype.mem_piFinset.mp hgP h)).1
        · simpa [Finsupp.uncurry_apply] using hgt
      · funext h; ext j; simp
  rw [hfilt_eq, hcard_eq]
  exact hPi_two

end Hoeffding

/-! ### Part 3: Coefficient `ℓ¹`-norm and Siegel's lemma auxiliary polynomial -/

section AuxPoly

/-- The `ℓ¹`-norm `∑ u ∈ F.support, |(F.coeff u : ℝ)|` of an integer multivariate polynomial. -/
private noncomputable def l1Norm {σ : Type*} (F : MvPolynomial σ ℤ) : ℝ :=
  ∑ u ∈ F.support, |(F.coeff u : ℝ)|

private theorem l1Norm_nonneg {σ : Type*} (F : MvPolynomial σ ℤ) : 0 ≤ l1Norm F :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem abs_coeff_le_l1Norm {σ : Type*} (F : MvPolynomial σ ℤ) (u : σ →₀ ℕ) :
    |(F.coeff u : ℝ)| ≤ l1Norm F := by
  by_cases hu : u ∈ F.support
  · exact Finset.single_le_sum (f := fun v ↦ |(F.coeff v : ℝ)|) (fun _ _ ↦ abs_nonneg _) hu
  · rw [notMem_support_iff.mp hu, Int.cast_zero, abs_zero]
    exact l1Norm_nonneg F

private theorem l1Norm_monomial {σ : Type*} (u : σ →₀ ℕ) (r : ℤ) :
    l1Norm (monomial u r) = |(r : ℝ)| := by
  classical
  by_cases hr : r = 0
  · simp [hr, l1Norm]
  · simp [l1Norm, support_monomial, hr, coeff_monomial]

private theorem l1Norm_add_le {σ : Type*} (F G : MvPolynomial σ ℤ) :
    l1Norm (F + G) ≤ l1Norm F + l1Norm G := by
  classical
  have hsub (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
      l1Norm P = ∑ u ∈ s, |(P.coeff u : ℝ)| :=
    Finset.sum_subset hs fun u _ hu ↦ by rw [notMem_support_iff.mp hu, Int.cast_zero, abs_zero]
  rw [hsub (F + G) MvPolynomial.support_add, hsub F Finset.subset_union_left,
    hsub G Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_add, add_apply, Int.cast_add]
  exact abs_add_le _ _

private theorem l1Norm_sum_le {α σ : Type*} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    l1Norm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, l1Norm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Norm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1Norm_add_le _ _).trans (by gcongr)

private theorem l1Norm_mul_le {σ : Type*} (F G : MvPolynomial σ ℤ) :
    l1Norm (F * G) ≤ l1Norm F * l1Norm G := by
  have hmul : F * G =
      ∑ a ∈ F.support, ∑ b ∈ G.support, monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [F.as_sum, G.as_sum]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [monomial_mul_monomial]
  rw [hmul]
  calc l1Norm (∑ a ∈ F.support, ∑ b ∈ G.support, monomial (a + b) (F.coeff a * G.coeff b))
      ≤ ∑ a ∈ F.support, l1Norm (∑ b ∈ G.support, monomial (a + b) (F.coeff a * G.coeff b)) :=
        l1Norm_sum_le _ _
    _ ≤ ∑ a ∈ F.support, ∑ b ∈ G.support, l1Norm (monomial (a + b) (F.coeff a * G.coeff b)) :=
        Finset.sum_le_sum fun a _ ↦ l1Norm_sum_le _ _
    _ = ∑ a ∈ F.support, ∑ b ∈ G.support, |(F.coeff a : ℝ)| * |(G.coeff b : ℝ)| := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [l1Norm_monomial, Int.cast_mul, abs_mul]
    _ = l1Norm F * l1Norm G := by
        rw [l1Norm, l1Norm, Finset.sum_mul_sum]

private theorem l1Norm_pow_le {σ : Type*} (F : MvPolynomial σ ℤ) (k : ℕ) :
    l1Norm (F ^ k) ≤ l1Norm F ^ k := by
  induction k with
  | zero =>
    have h1 : (1 : MvPolynomial σ ℤ) = monomial 0 1 := rfl
    rw [pow_zero, pow_zero, h1, l1Norm_monomial]; simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (l1Norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (l1Norm_nonneg F))

private theorem l1Norm_prod_le {α σ : Type*} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    l1Norm (∏ a ∈ s, f a) ≤ ∏ a ∈ s, l1Norm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (1 : MvPolynomial σ ℤ) = monomial 0 1 := rfl
    rw [Finset.prod_empty, Finset.prod_empty, h1, l1Norm_monomial]; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (l1Norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (l1Norm_nonneg _))

/-- Entry bound for the linear system of `MvPolynomial.blockSubst A`: every coefficient of
`MvPolynomial.blockSubst A (monomial t 1)` for `t ∈ multiMons (Fin N) d` has absolute value at
most `(N * H) ^ (∑ h, d h)`. -/
private theorem abs_coeff_blockSubst_monomial_le {m N : ℕ} {d : Fin m → ℕ}
    {A : Matrix (Fin N) (Fin N) ℤ} {H : ℕ} (hA : ∀ i j, |(A i j : ℝ)| ≤ H)
    {t : Fin m × Fin N →₀ ℕ} (ht : t ∈ multiMons (Fin N) d) (s : Fin m × Fin N →₀ ℕ) :
    |((MvPolynomial.blockSubst A (monomial t (1 : ℤ))).coeff s : ℝ)| ≤
      ((N : ℝ) * (H : ℝ)) ^ (∑ h : Fin m, d h) := by
  have hX (p : Fin m × Fin N) :
      l1Norm (MvPolynomial.blockSubst A (X p)) ≤ (N : ℝ) * (H : ℝ) := by
    rcases p with ⟨h, i⟩
    rw [MvPolynomial.blockSubst_X]
    calc l1Norm (∑ j : Fin N, C (A i j) * X (h, j))
        ≤ ∑ j : Fin N, l1Norm (C (A i j) * X (h, j)) := l1Norm_sum_le _ _
      _ = ∑ j : Fin N, |(A i j : ℝ)| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [X, C_mul_monomial, mul_one, l1Norm_monomial]
      _ ≤ ∑ _j : Fin N, (H : ℝ) := Finset.sum_le_sum fun j _ ↦ hA i j
      _ = (N : ℝ) * (H : ℝ) := by simp
  have hmon : MvPolynomial.blockSubst A (monomial t (1 : ℤ)) =
      ∏ p : Fin m × Fin N, (MvPolynomial.blockSubst A (X p)) ^ t p := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
    exact Finset.prod_congr rfl fun p _ ↦ map_pow _ _ _
  have hdeg : ∑ p : Fin m × Fin N, t p = ∑ h : Fin m, d h := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun h _ ↦ (mem_multiMons.mp ht) h
  refine (abs_coeff_le_l1Norm _ s).trans ?_
  rw [hmon]
  calc l1Norm (∏ p : Fin m × Fin N, (MvPolynomial.blockSubst A (X p)) ^ t p)
      ≤ ∏ p : Fin m × Fin N, l1Norm ((MvPolynomial.blockSubst A (X p)) ^ t p) := l1Norm_prod_le _ _
    _ ≤ ∏ p : Fin m × Fin N, ((N : ℝ) * (H : ℝ)) ^ t p :=
        Finset.prod_le_prod₀ (fun p _ ↦ l1Norm_nonneg _) fun p _ ↦
          (l1Norm_pow_le _ _).trans (pow_le_pow_left₀ (l1Norm_nonneg _) (hX p) _)
    _ = ((N : ℝ) * (H : ℝ)) ^ (∑ p : Fin m × Fin N, t p) := Finset.prod_pow_eq_pow_sum _ _ _
    _ = ((N : ℝ) * (H : ℝ)) ^ (∑ h : Fin m, d h) := by rw [hdeg]

/-- **Auxiliary polynomial construction over `ℤ`** (combining Hoeffding's lemma on the product of
simplices with Siegel's lemma): given `T ≥ 1` integer matrices `A τ` with entries bounded by `H ≥ 1`
and `2 T N exp (-2 m η^2) ≤ 1/2`, there exists a nonzero multihomogeneous polynomial
`P : MvPolynomial (Fin m × Fin N) ℤ` of multidegree `d` whose coefficients satisfy
`|P.coeff s| ≤ (2 ^ N * N * H) ^ (∑ h, d h)` and whose transforms `MvPolynomial.blockSubst (A τ) P`
all have support concentrated within `m * η` of `m / N` in every coordinate. -/
theorem exists_auxPoly_int {m N T : ℕ} (hm : 0 < m) (hN : 2 ≤ N) (hT : 0 < T)
    {d : Fin m → ℕ} (hd : ∀ h, 0 < d h) {η : ℝ} (hη : 0 < η)
    (hprob : 2 * (T : ℝ) * (N : ℝ) * Real.exp (-2 * (m : ℝ) * η ^ 2) ≤ 1 / 2)
    (A : Fin T → Matrix (Fin N) (Fin N) ℤ) {H : ℕ} (hH : 1 ≤ H)
    (hA : ∀ τ i j, |(A τ i j : ℝ)| ≤ H) :
    ∃ P : MvPolynomial (Fin m × Fin N) ℤ,
      P ≠ 0 ∧
      (∀ s ∈ P.support, ∀ h : Fin m, ∑ k : Fin N, s (h, k) = d h) ∧
      (∀ s, |(P.coeff s : ℝ)| ≤
        ((2 : ℝ) ^ N * (N : ℝ) * (H : ℝ)) ^ (∑ h : Fin m, d h)) ∧
      (∀ τ : Fin T, ∀ s ∈ (MvPolynomial.blockSubst (A τ) P).support, ∀ k : Fin N,
        |(∑ h : Fin m, (s (h, k) : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ)| ≤
          (m : ℝ) * η) := by
  classical
  let _ := hm
  set Ω : Finset (Fin m × Fin N →₀ ℕ) := multiMons (Fin N) d
  set bad : Fin N → Finset (Fin m × Fin N →₀ ℕ) := fun k ↦
    Ω.filter fun s ↦
      |(∑ h : Fin m, (s (h, k) : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ)| > (m : ℝ) * η
  set badAll : Finset (Fin m × Fin N →₀ ℕ) := univ.biUnion bad
  have hΩ_pos : 0 < Ω.card := by
    rw [card_multiMons]
    refine Finset.prod_pos fun h _ ↦ Nat.choose_pos ?_
    simp only [Fintype.card_fin]
    omega
  have hΩ_le : (Ω.card : ℝ) ≤ ((2 : ℝ) ^ N) ^ (∑ h : Fin m, d h) := by
    have hnat : Ω.card ≤ (2 ^ N) ^ (∑ h : Fin m, d h) := by
      rw [card_multiMons, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod fun h _ ↦ ?_
      simp only [Fintype.card_fin]
      calc (N + d h - 1).choose (d h) ≤ 2 ^ (N + d h - 1) := Nat.choose_le_two_pow _ _
        _ ≤ 2 ^ (N * d h) := Nat.pow_le_pow_right (by norm_num) (by
            have h1 : N + (d h - 1) ≤ N + N * (d h - 1) :=
              Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) N
            have h2 : N + N * (d h - 1) = N * d h := by
              rw [add_comm, ← Nat.mul_add_one, Nat.sub_add_cancel (hd h)]
            have h3 : N + d h - 1 = N + (d h - 1) := by have := hd h; omega
            omega)
        _ = (2 ^ N) ^ d h := by rw [pow_mul]
    exact_mod_cast hnat
  have hbase_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ N * (N : ℝ) * (H : ℝ) := by
    have h2N : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hHR : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2N hNR) hHR
  have hNH_ge_one : (1 : ℝ) ≤ (N : ℝ) * (H : ℝ) := by
    have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hHR : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    nlinarith
  -- Bound the number of linear equations: `2 * (T * badAll.card) ≤ Ω.card`.
  have hrows_le : 2 * (T * badAll.card) ≤ Ω.card := by
    have hbad_le : (badAll.card : ℝ) ≤
        (N : ℝ) * (2 * Real.exp (-2 * (m : ℝ) * η ^ 2) * (Ω.card : ℝ)) := by
      calc (badAll.card : ℝ)
          ≤ ∑ k : Fin N, ((bad k).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _k : Fin N, (2 * Real.exp (-2 * (m : ℝ) * η ^ 2) * (Ω.card : ℝ)) :=
            Finset.sum_le_sum fun k _ ↦ card_simplex_filter_abs_sub_gt_le hN hd hη k
        _ = (N : ℝ) * (2 * Real.exp (-2 * (m : ℝ) * η ^ 2) * (Ω.card : ℝ)) := by simp
    have hR : (2 : ℝ) * ((T : ℝ) * (badAll.card : ℝ)) ≤ (Ω.card : ℝ) := by
      have h1 : (T : ℝ) * (badAll.card : ℝ) ≤
          (2 * (T : ℝ) * (N : ℝ) * Real.exp (-2 * (m : ℝ) * η ^ 2)) * (Ω.card : ℝ) := by
        calc (T : ℝ) * (badAll.card : ℝ)
            ≤ (T : ℝ) * ((N : ℝ) * (2 * Real.exp (-2 * (m : ℝ) * η ^ 2) * (Ω.card : ℝ))) :=
              mul_le_mul_of_nonneg_left hbad_le (Nat.cast_nonneg T)
          _ = (2 * (T : ℝ) * (N : ℝ) * Real.exp (-2 * (m : ℝ) * η ^ 2)) * (Ω.card : ℝ) := by ring
      have h2 : (2 * (T : ℝ) * (N : ℝ) * Real.exp (-2 * (m : ℝ) * η ^ 2)) * (Ω.card : ℝ) ≤
          (1 / 2) * (Ω.card : ℝ) :=
        mul_le_mul_of_nonneg_right hprob (Nat.cast_nonneg _)
      linarith
    exact_mod_cast hR
  -- Helper: vanishing on `badAll` gives the concentration bound on `blockSubst (A τ) P`.
  have hconc (P : MvPolynomial (Fin m × Fin N) ℤ) (hPhom : IsMultiHomogeneous d P)
      (hvan : ∀ τ : Fin T, ∀ s ∈ badAll, (MvPolynomial.blockSubst (A τ) P).coeff s = 0) :
      ∀ τ : Fin T, ∀ s ∈ (MvPolynomial.blockSubst (A τ) P).support, ∀ k : Fin N,
        |(∑ h : Fin m, (s (h, k) : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ)| ≤ (m : ℝ) * η := by
    intro τ s hs k
    by_contra hgt
    push Not at hgt
    have hsΩ : s ∈ Ω :=
      isMultiHomogeneous_iff_support_subset.mp (hPhom.blockSubst (A τ)) hs
    have hsbad : s ∈ badAll :=
      Finset.mem_biUnion.mpr ⟨k, mem_univ k, Finset.mem_filter.mpr ⟨hsΩ, hgt⟩⟩
    exact mem_support_iff.mp hs (hvan τ s hsbad)
  -- Case split on whether there are any bad equations (`badAll = ∅` vs `badAll.Nonempty`).
  rcases Nat.eq_zero_or_pos badAll.card with hbad0 | hbad_pos
  · have hbad_empty : badAll = ∅ := Finset.card_eq_zero.mp hbad0
    obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp hΩ_pos
    refine ⟨monomial s₀ (1 : ℤ), monomial_eq_zero.not.mpr one_ne_zero, ?_, ?_, ?_⟩
    · intro s hs h
      rcases Finset.mem_singleton.mp (support_monomial_subset hs) with rfl
      exact (mem_multiMons.mp hs₀) h
    · intro s
      rw [coeff_monomial]
      split_ifs
      · simpa using one_le_pow₀ hbase_ge_one (n := ∑ h : Fin m, d h)
      · simp only [Int.cast_zero, abs_zero]; positivity
    · refine hconc _ (isMultiHomogeneous_iff_support_subset.mpr fun s hs ↦ ?_) fun _ s hs ↦ by
        simp [hbad_empty] at hs
      rcases Finset.mem_singleton.mp (support_monomial_subset hs) with rfl
      exact hs₀
  · -- Apply Siegel's lemma (`Int.Matrix.exists_ne_zero_int_vec_norm_le`) to the integer system.
    let Emat : Matrix (Fin T × badAll) Ω ℤ :=
      fun p t ↦ (MvPolynomial.blockSubst (A p.1) (monomial t.val (1 : ℤ))).coeff p.2.val
    have hcard_rows : Fintype.card (Fin T × badAll) = T * badAll.card := by simp
    have hcard_cols : Fintype.card Ω = Ω.card := by simp
    have hlt : Fintype.card (Fin T × badAll) < Fintype.card Ω := by
      rw [hcard_rows, hcard_cols]; omega
    have hpos : 0 < Fintype.card (Fin T × badAll) := by
      rw [hcard_rows]; exact Nat.mul_pos hT hbad_pos
    obtain ⟨c, hc0, hEc, hc_norm⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le Emat hlt hpos
    set P : MvPolynomial (Fin m × Fin N) ℤ := ∑ t : Ω, monomial t.val (c t)
    have hPcoeff (s : Fin m × Fin N →₀ ℕ) :
        P.coeff s = if hs : s ∈ Ω then c ⟨s, hs⟩ else 0 := by
      rw [coeff_sum]
      simp only [coeff_monomial]
      split_ifs with hs
      · rw [Finset.sum_eq_single ⟨s, hs⟩]
        · simp
        · intro t _ htne
          exact ite_eq_right fun heq ↦ htne (Subtype.ext heq.symm)
        · intro hnot; exact (hnot (mem_univ _)).elim
      · exact Finset.sum_eq_zero fun t _ ↦
          ite_eq_right fun (heq : s = t.val) ↦ hs (heq.symm ▸ t.property)
    have hPne : P ≠ 0 := by
      obtain ⟨t, ht⟩ := Function.ne_iff.mp hc0
      intro h0
      have hct : P.coeff t.val = 0 := by rw [h0]; simp
      rw [hPcoeff, dite_eq_left t.property] at hct
      exact ht hct
    have hPhom_supp : ∀ s ∈ P.support, ∀ h : Fin m, ∑ k : Fin N, s (h, k) = d h := by
      intro s hs
      have hsΩ : s ∈ Ω := by
        by_contra hnot
        exact mem_support_iff.mp hs (by rw [hPcoeff, dite_eq_right hnot])
      exact mem_multiMons.mp hsΩ
    have hPhom : IsMultiHomogeneous d P :=
      isMultiHomogeneous_iff.mpr fun s hs ↦ hPhom_supp s (mem_support_iff.mpr hs)
    have hE_norm : ‖Emat‖ ≤ ((N : ℝ) * (H : ℝ)) ^ (∑ h : Fin m, d h) := by
      refine (Matrix.norm_le_iff (by positivity)).mpr fun p t ↦ ?_
      simpa only [Int.norm_eq_abs, ← Int.cast_abs] using
        abs_coeff_blockSubst_monomial_le (hA p.1) t.property p.2.val
    have hmax_le : max 1 ‖Emat‖ ≤ ((N : ℝ) * (H : ℝ)) ^ (∑ h : Fin m, d h) :=
      max_le (one_le_pow₀ hNH_ge_one) hE_norm
    have hexp_le :
        ((Fintype.card (Fin T × badAll) : ℝ) /
          ((Fintype.card Ω : ℝ) - (Fintype.card (Fin T × badAll) : ℝ))) ≤ 1 := by
      rw [hcard_rows, hcard_cols]
      have hsub_pos : (0 : ℝ) < (Ω.card : ℝ) - ((T * badAll.card : ℕ) : ℝ) := by
        have : T * badAll.card < Ω.card := by omega
        exact sub_pos.mpr (by exact_mod_cast this)
      rw [div_le_one hsub_pos]
      have : (2 : ℝ) * ((T * badAll.card : ℕ) : ℝ) ≤ (Ω.card : ℝ) := by exact_mod_cast hrows_le
      linarith
    have hnorm_bound : ‖c‖ ≤ ((2 : ℝ) ^ N * (N : ℝ) * (H : ℝ)) ^ (∑ h : Fin m, d h) := by
      have hge1 : (1 : ℝ) ≤ (Fintype.card Ω : ℝ) * max 1 ‖Emat‖ := by
        have h1 : (1 : ℝ) ≤ (Fintype.card Ω : ℝ) := by rw [hcard_cols]; exact_mod_cast hΩ_pos
        exact one_le_mul_of_one_le_of_one_le h1 (le_max_left _ _)
      calc ‖c‖
          ≤ ((Fintype.card Ω : ℝ) * max 1 ‖Emat‖) ^
              ((Fintype.card (Fin T × badAll) : ℝ) /
                ((Fintype.card Ω : ℝ) - (Fintype.card (Fin T × badAll) : ℝ))) := hc_norm
        _ ≤ ((Fintype.card Ω : ℝ) * max 1 ‖Emat‖) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hge1 hexp_le
        _ = (Ω.card : ℝ) * max 1 ‖Emat‖ := by rw [Real.rpow_one, hcard_cols]
        _ ≤ ((2 : ℝ) ^ N) ^ (∑ h : Fin m, d h) * ((N : ℝ) * (H : ℝ)) ^ (∑ h : Fin m, d h) :=
            mul_le_mul hΩ_le hmax_le (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ N * (N : ℝ) * (H : ℝ)) ^ (∑ h : Fin m, d h) := by
            rw [← mul_pow, mul_assoc]
    have hPbound : ∀ s, |(P.coeff s : ℝ)| ≤
        ((2 : ℝ) ^ N * (N : ℝ) * (H : ℝ)) ^ (∑ h : Fin m, d h) := by
      intro s
      rw [hPcoeff]
      split_ifs with hs
      · have hci : |(c ⟨s, hs⟩ : ℝ)| ≤ ‖c‖ := by
          simpa only [Int.norm_eq_abs, ← Int.cast_abs] using norm_le_pi_norm c ⟨s, hs⟩
        exact hci.trans hnorm_bound
      · simp only [Int.cast_zero, abs_zero]; positivity
    have hvan : ∀ τ : Fin T, ∀ s ∈ badAll, (MvPolynomial.blockSubst (A τ) P).coeff s = 0 := by
      intro τ s hs
      have hrow := congrFun hEc (τ, ⟨s, hs⟩)
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct] at hrow
      rw [map_sum, coeff_sum]
      calc ∑ t : Ω, (MvPolynomial.blockSubst (A τ) (monomial t.val (c t))).coeff s
          = ∑ t : Ω, Emat (τ, ⟨s, hs⟩) t * c t := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have hmc : monomial t.val (c t) = C (c t) * monomial t.val 1 := by
              rw [C_mul_monomial, mul_one]
            rw [hmc, map_mul, algHom_C, algebraMap_eq, coeff_C_mul, mul_comm]
        _ = 0 := hrow
    exact ⟨P, hPne, hPhom_supp, hPbound, hconc P hPhom hvan⟩

end AuxPoly

/-! ### Part 4: Height bound over an arbitrary number field `K` -/

section HeightBound

/-- Mapping an integer auxiliary polynomial `P` into any number field `K` preserves nonvanishing
and multihomogeneity and bounds its relative logarithmic height by
`[K : ℚ] * (∑ h, d h) * log (2 ^ N * N * H)`. -/
theorem logHeight_map_auxPoly_le (K : Type*) [Field K] [NumberField K]
    {m N : ℕ} {d : Fin m → ℕ} {H : ℕ}
    {P : MvPolynomial (Fin m × Fin N) ℤ} (hP : P ≠ 0)
    (hPhom : ∀ s ∈ P.support, ∀ h : Fin m, ∑ k : Fin N, s (h, k) = d h)
    (hB : ∀ s, |(P.coeff s : ℝ)| ≤
      ((2 : ℝ) ^ N * (N : ℝ) * (H : ℝ)) ^ (∑ h : Fin m, d h)) :
    MvPolynomial.map (Int.castRingHom K) P ≠ 0 ∧
    (∀ s ∈ (MvPolynomial.map (Int.castRingHom K) P).support,
      ∀ h : Fin m, ∑ k : Fin N, s (h, k) = d h) ∧
    (MvPolynomial.map (Int.castRingHom K) P).logHeight ≤
      (Module.finrank ℚ K : ℝ) *
        ((∑ h : Fin m, (d h : ℝ)) * Real.log ((2 : ℝ) ^ N * (N : ℝ) * (H : ℝ))) := by
  set PK : MvPolynomial (Fin m × Fin N) K := MvPolynomial.map (Int.castRingHom K) P
  have hPK_ne : PK ≠ 0 := by
    intro h0
    apply hP
    exact MvPolynomial.map_injective (Int.castRingHom K) Int.cast_injective (by simpa [PK] using h0)
  have hPK_hom : ∀ s ∈ PK.support, ∀ h : Fin m, ∑ k : Fin N, s (h, k) = d h := fun s hs ↦
    hPhom s (MvPolynomial.support_map_subset (Int.castRingHom K) P hs)
  refine ⟨hPK_ne, hPK_hom, ?_⟩
  set B : ℝ := ((2 : ℝ) ^ N * (N : ℝ) * (H : ℝ)) ^ (∑ h : Fin m, d h)
  let y : P.support → NumberField.RingOfIntegers K := fun s ↦ (P.coeff s.val : ℤ)
  have hy_ne : y ≠ 0 := by
    obtain ⟨s₀, hs₀⟩ := support_nonempty.mpr hP
    intro h0
    have hz : ((P.coeff s₀ : ℤ) : NumberField.RingOfIntegers K) = 0 := congrFun h0 ⟨s₀, hs₀⟩
    exact mem_support_iff.mp hs₀ (Int.cast_eq_zero.mp hz)
  have hcoe : (fun s : P.support ↦ ((y s : NumberField.RingOfIntegers K) : K)) =
      fun s : P.support ↦ PK.coeff s.val := by
    funext s
    simp [y, PK, coeff_map]
  have hmul_le : PK.mulHeight ≤ B ^ Module.finrank ℚ K := by
    rw [mulHeight_eq_coeff PK P.support (MvPolynomial.support_map_subset (Int.castRingHom K) P),
      ← hcoe]
    refine NumberField.mulHeight_le_pow_finrank_of_forall_le hy_ne fun s w ↦ ?_
    have hw : w ((y s : NumberField.RingOfIntegers K) : K) = |(P.coeff s.val : ℝ)| := by
      change w ((P.coeff s.val : ℤ) : K) = |(P.coeff s.val : ℝ)|
      rw [NumberField.InfinitePlace.map_intCast, Int.norm_eq_abs]
    rw [hw]
    exact hB s.val
  calc PK.logHeight
      = Real.log PK.mulHeight := logHeight_eq_log_mulHeight PK
    _ ≤ Real.log (B ^ Module.finrank ℚ K) := Real.log_le_log (mulHeight_pos PK) hmul_le
    _ = (Module.finrank ℚ K : ℝ) * Real.log B := Real.log_pow B _
    _ = (Module.finrank ℚ K : ℝ) *
          ((∑ h : Fin m, (d h : ℝ)) * Real.log ((2 : ℝ) ^ N * (N : ℝ) * (H : ℝ))) := by
        simp only [B, Real.log_pow, Nat.cast_sum]

end HeightBound

end TauCeti
