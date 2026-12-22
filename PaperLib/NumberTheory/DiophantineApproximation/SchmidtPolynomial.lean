/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TauCeti.NumberTheory.Height.MvPolynomial
public import TauCeti.NumberTheory.NumberField.SiegelsLemma
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.BlockSubst

import TauCeti.NumberTheory.Height.Basic

/-!
# Auxiliary Multihomogeneous Polynomial for Schmidt's Subspace Theorem

This file supplies the auxiliary polynomial construction of Bombieri–Gubler §7.5 for Schmidt's
Subspace Theorem:

1. **Discrete simplex Hoeffding bound** (`card_filter_multiSimplex_lt_le`): on the product of
   discrete simplices `multiSimplex m n d`, the fraction of points `a` with
   `∑ h, a h i / d h < (1 / n - η) * m` is at most `exp (-2 * η ^ 2 * m)`.
2. **Auxiliary multihomogeneous polynomial** (`exists_auxiliary_multihomogeneous_poly`): given a
   finite family of invertible `n × n` matrices `A u` over a number field `K` and `η > 0`, for
   large `m` and positive multidegree `d : Fin m → ℕ`, Siegel's lemma produces a nonzero
   multihomogeneous `P ∈ ℤ[X_{h,i}]` of multidegree `d` with bounded coefficients and
   `(blockSubst (A u)⁻¹ P).coeff N = 0` whenever `∑ h, N (h, i) / d h < (1 / n - η) * m`.
-/

public section

namespace NumberField.SchmidtPolynomial

open Finset Module MvPolynomial Real
open scoped Matrix

/-! ### Part 1: Elementary Hoeffding Bound on `[0, 1]` and Discrete Simplices -/

section Hoeffding

/-- **Hoeffding's moment-generating bound on `[0, 1]`**: for `μ ∈ [0, 1]` and any `t : ℝ`,
`exp (-t * μ) * (1 - μ + μ * exp t) ≤ exp (t ^ 2 / 8)`. -/
private lemma exp_neg_mul_one_sub_add_mul_exp_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (t : ℝ) :
    exp (-t * μ) * (1 - μ + μ * exp t) ≤ exp (t ^ 2 / 8) := by
  have hpos (x : ℝ) : 0 < 1 - μ + μ * exp x := by
    by_cases h0 : μ = 0
    · simp [h0]
    · have hμpos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm h0)
      have := mul_pos hμpos (exp_pos x)
      linarith
  let h : ℝ → ℝ := fun x ↦ x ^ 2 / 8 - (-x * μ + log (1 - μ + μ * exp x))
  let ψ : ℝ → ℝ := fun x ↦ x / 4 - (-μ + μ * exp x / (1 - μ + μ * exp x))
  have hh_deriv (x : ℝ) : HasDerivAt h (ψ x) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 8) (x / 4) x := by
      convert (hasDerivAt_pow 2 x).div_const 8 using 1
      ring
    have h2 : HasDerivAt (fun y : ℝ ↦ -y * μ) (-μ) x := by
      have h2' := (hasDerivAt_id' x).const_mul (-μ)
      have hfun : (fun y : ℝ ↦ -μ * y) = fun y : ℝ ↦ -y * μ := funext fun y ↦ by ring
      rw [hfun, mul_one] at h2'
      exact h2'
    have h3 : HasDerivAt (fun y : ℝ ↦ 1 - μ + μ * exp y) (μ * exp x) x :=
      ((hasDerivAt_exp x).const_mul μ).const_add (1 - μ)
    have h4 : HasDerivAt (fun y : ℝ ↦ log (1 - μ + μ * exp y))
        (μ * exp x / (1 - μ + μ * exp x)) x :=
      h3.log (hpos x).ne'
    exact h1.sub (h2.add h4)
  have hψ_deriv (x : ℝ) :
      HasDerivAt ψ (1 / 4 - (1 - μ) * (μ * exp x) / (1 - μ + μ * exp x) ^ 2) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y / 4) (1 / 4) x := (hasDerivAt_id' x).div_const 4
    have hnum : HasDerivAt (fun y : ℝ ↦ μ * exp y) (μ * exp x) x :=
      (hasDerivAt_exp x).const_mul μ
    have hden : HasDerivAt (fun y : ℝ ↦ 1 - μ + μ * exp y) (μ * exp x) x :=
      hnum.const_add (1 - μ)
    have hq : HasDerivAt (fun y : ℝ ↦ μ * exp y / (1 - μ + μ * exp y))
        (((1 - μ) * (μ * exp x)) / (1 - μ + μ * exp x) ^ 2) x := by
      convert hnum.div hden (hpos x).ne' using 1
      ring
    have h2 : HasDerivAt (fun y : ℝ ↦ -μ + μ * exp y / (1 - μ + μ * exp y))
        (((1 - μ) * (μ * exp x)) / (1 - μ + μ * exp x) ^ 2) x :=
      hq.const_add (-μ)
    exact h1.sub h2
  have hψ_mono : Monotone ψ := by
    refine monotone_of_deriv_nonneg (fun x ↦ (hψ_deriv x).differentiableAt) fun x ↦ ?_
    rw [(hψ_deriv x).deriv]
    have hsq : 4 * ((1 - μ) * (μ * exp x)) ≤ (1 - μ + μ * exp x) ^ 2 := by
      nlinarith [sq_nonneg ((1 - μ) - μ * exp x)]
    have hden : 0 < (1 - μ + μ * exp x) ^ 2 := sq_pos_of_pos (hpos x)
    rw [sub_nonneg, div_le_iff₀ hden]
    linarith
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hh0 : h 0 = 0 := by simp [h]
  have hh_nonneg : 0 ≤ h t := by
    rcases le_total 0 t with ht | ht
    · have hmono : MonotoneOn h (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ ↦ (hh_deriv x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hh_deriv x).differentiableAt.differentiableWithinAt)
          fun x hx ↦ by
            rw [(hh_deriv x).deriv, ← hψ0]
            exact hψ_mono (interior_subset hx)
      rw [← hh0]
      exact hmono (le_rfl : (0 : ℝ) ≤ 0) ht ht
    · have hanti : AntitoneOn h (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun x _ ↦ (hh_deriv x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hh_deriv x).differentiableAt.differentiableWithinAt)
          fun x hx ↦ by
            rw [(hh_deriv x).deriv, ← hψ0]
            exact hψ_mono (interior_subset hx)
      rw [← hh0]
      exact hanti ht (le_rfl : (0 : ℝ) ≤ 0) ht
  have hlog : -t * μ + log (1 - μ + μ * exp t) ≤ t ^ 2 / 8 := sub_nonneg.mp hh_nonneg
  calc exp (-t * μ) * (1 - μ + μ * exp t)
      = exp (-t * μ) * exp (log (1 - μ + μ * exp t)) := by rw [exp_log (hpos t)]
    _ = exp (-t * μ + log (1 - μ + μ * exp t)) := (exp_add _ _).symm
    _ ≤ exp (t ^ 2 / 8) := exp_le_exp.mpr hlog

/-- Finite-set Hoeffding lemma: for `f : α → ℝ` taking values in `[0, 1]` on a nonempty finset `S`
with average `μ = (#S)⁻¹ * ∑ x ∈ S, f x`, we have
`∑ x ∈ S, exp (t * (f x - μ)) ≤ #S * exp (t ^ 2 / 8)`. -/
private lemma sum_exp_mul_sub_avg_le {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {f : α → ℝ} (hf0 : ∀ x ∈ S, 0 ≤ f x) (hf1 : ∀ x ∈ S, f x ≤ 1)
    {μ : ℝ} (hμ : ∑ x ∈ S, f x = #S * μ) (t : ℝ) :
    ∑ x ∈ S, exp (t * (f x - μ)) ≤ #S * exp (t ^ 2 / 8) := by
  have hScard : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  have hμ0 : 0 ≤ μ := by
    have : 0 ≤ ∑ x ∈ S, f x := sum_nonneg hf0
    nlinarith
  have hμ1 : μ ≤ 1 := by
    have : ∑ x ∈ S, f x ≤ #S := by
      calc ∑ x ∈ S, f x ≤ ∑ _x ∈ S, (1 : ℝ) := sum_le_sum hf1
        _ = #S := by simp
    nlinarith
  have hconv (x : α) (hx : x ∈ S) : exp (t * f x) ≤ (1 - f x) + f x * exp t := by
    have h1 := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
      (sub_nonneg.mpr (hf1 x hx)) (hf0 x hx) (by ring)
    simpa [smul_eq_mul, mul_comm] using h1
  have hsum : ∑ x ∈ S, exp (t * f x) ≤ #S * (1 - μ + μ * exp t) := by
    calc ∑ x ∈ S, exp (t * f x)
        ≤ ∑ x ∈ S, ((1 - f x) + f x * exp t) := sum_le_sum hconv
      _ = ∑ _x ∈ S, (1 : ℝ) - ∑ x ∈ S, f x + (∑ x ∈ S, f x) * exp t := by
          simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul]
      _ = #S * (1 - μ + μ * exp t) := by rw [sum_const, nsmul_eq_mul, mul_one, hμ]; ring
  calc ∑ x ∈ S, exp (t * (f x - μ))
      = exp (-t * μ) * ∑ x ∈ S, exp (t * f x) := by
          rw [mul_sum]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [← exp_add]
          congr 1
          ring
    _ ≤ exp (-t * μ) * (#S * (1 - μ + μ * exp t)) :=
          mul_le_mul_of_nonneg_left hsum (exp_pos _).le
    _ = #S * (exp (-t * μ) * (1 - μ + μ * exp t)) := by ring
    _ ≤ #S * exp (t ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left (exp_neg_mul_one_sub_add_mul_exp_le hμ0 hμ1 t) hScard.le

/-- The discrete simplex of tuples `a : Fin n → ℕ` summing to `d`. -/
def simplex (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ range (d + 1)).filter fun a ↦ ∑ i, a i = d

lemma mem_simplex {n d : ℕ} {a : Fin n → ℕ} : a ∈ simplex n d ↔ ∑ i, a i = d := by
  simp only [simplex, mem_filter, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff,
    and_iff_right_iff_imp]
  intro h i
  rw [← h]
  exact single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)

lemma simplex_nonempty {n d : ℕ} (hn : 0 < n) : (simplex n d).Nonempty := by
  refine ⟨Pi.single ⟨0, hn⟩ d, mem_simplex.mpr ?_⟩
  simp

lemma card_simplex_le_two_pow {n d : ℕ} : #(simplex n d) ≤ 2 ^ (n * d) := by
  calc #(simplex n d)
      ≤ #(Fintype.piFinset fun _ : Fin n ↦ range (d + 1)) := card_filter_le _ _
    _ = (d + 1) ^ n := by simp [Fintype.card_piFinset]
    _ ≤ (2 ^ d) ^ n := Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := d))) n
    _ = 2 ^ (n * d) := by rw [← pow_mul, mul_comm]

lemma sum_simplex_coord {n d : ℕ} (hn : 0 < n) (i : Fin n) :
    ∑ a ∈ simplex n d, (a i : ℝ) = #(simplex n d) * ((d : ℝ) / n) := by
  have heq (j : Fin n) : ∑ a ∈ simplex n d, (a j : ℝ) = ∑ a ∈ simplex n d, (a i : ℝ) := by
    let σ := Equiv.swap i j
    refine sum_bij (fun a _ ↦ a ∘ σ) (fun a ha ↦ ?_) (fun a₁ _ a₂ _ h ↦ ?_)
      (fun b hb ↦ ⟨b ∘ σ, ?_, ?_⟩) (fun a _ ↦ by simp [σ])
    · rw [mem_simplex] at ha ⊢
      simpa only [Function.comp_apply] using (Equiv.sum_comp σ a).trans ha
    · ext k
      have hk := congrFun h (σ.symm k)
      simpa [σ] using hk
    · rw [mem_simplex] at hb ⊢
      simpa only [Function.comp_apply] using (Equiv.sum_comp σ b).trans hb
    · ext k
      simp [σ]
  have hsum : (n : ℝ) * ∑ a ∈ simplex n d, (a i : ℝ) = #(simplex n d) * d := by
    calc (n : ℝ) * ∑ a ∈ simplex n d, (a i : ℝ)
        = ∑ j : Fin n, ∑ a ∈ simplex n d, (a j : ℝ) := by
            rw [sum_congr rfl fun j _ ↦ heq j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ a ∈ simplex n d, ∑ j : Fin n, (a j : ℝ) := sum_comm
      _ = ∑ _a ∈ simplex n d, (d : ℝ) :=
            sum_congr rfl fun a ha ↦ by exact_mod_cast mem_simplex.mp ha
      _ = #(simplex n d) * d := by simp
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [mul_div_assoc', eq_div_iff hn0, mul_comm _ (n : ℝ), hsum]

/-- The product of discrete simplices `∏ h, simplex n (d h)`. -/
def multiSimplex (m n : ℕ) (d : Fin m → ℕ) : Finset (Fin m → Fin n → ℕ) :=
  Fintype.piFinset fun h ↦ simplex n (d h)

lemma mem_multiSimplex {m n : ℕ} {d : Fin m → ℕ} {a : Fin m → Fin n → ℕ} :
    a ∈ multiSimplex m n d ↔ ∀ h, ∑ i, a h i = d h := by
  simp [multiSimplex, mem_simplex]

lemma card_multiSimplex {m n : ℕ} (d : Fin m → ℕ) :
    #(multiSimplex m n d) = ∏ h : Fin m, #(simplex n (d h)) := by
  simp [multiSimplex, Fintype.card_piFinset]

lemma card_multiSimplex_le_two_pow {m n : ℕ} (d : Fin m → ℕ) :
    #(multiSimplex m n d) ≤ 2 ^ (n * ∑ h : Fin m, d h) := by
  rw [card_multiSimplex, mul_sum, ← prod_pow_eq_pow_sum]
  exact prod_le_prod fun h _ ↦ card_simplex_le_two_pow

/-- **Discrete simplex Chernoff-Hoeffding bound**: among all points `a ∈ multiSimplex m n d`, the
number satisfying `∑ h, a h i / d h < (1 / n - η) * m` for a fixed coordinate `i : Fin n` is at
most `#(multiSimplex m n d) * exp (-2 * η ^ 2 * m)`. -/
theorem card_filter_multiSimplex_lt_le {m n : ℕ} (hn : 0 < n) {d : Fin m → ℕ}
    (hd : ∀ h, 0 < d h) {η : ℝ} (hη : 0 ≤ η) (i : Fin n) :
    (#((multiSimplex m n d).filter fun a ↦
        ∑ h : Fin m, (a h i : ℝ) / d h < ((1 : ℝ) / n - η) * m) : ℝ) ≤
      #(multiSimplex m n d) * exp (-(2 * η ^ 2 * m)) := by
  let E : (Fin m → Fin n → ℕ) → ℝ := fun a ↦
    exp (4 * η * (((1 : ℝ) / n - η) * m - ∑ h : Fin m, (a h i : ℝ) / d h))
  have hfactor (a : Fin m → Fin n → ℕ) :
      E a = exp (-(4 * η ^ 2 * m)) *
        ∏ h : Fin m, exp (-4 * η * ((a h i : ℝ) / d h - 1 / n)) := by
    simp only [E, ← exp_sum, ← exp_add, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    congr 1
    ring
  have hstep (h : Fin m) :
      ∑ b ∈ simplex n (d h), exp (-4 * η * ((b i : ℝ) / d h - 1 / n)) ≤
        #(simplex n (d h)) * exp ((-4 * η) ^ 2 / 8) := by
    have hdh : (0 : ℝ) < d h := Nat.cast_pos.mpr (hd h)
    refine sum_exp_mul_sub_avg_le (simplex_nonempty hn)
      (fun b _ ↦ by positivity)
      (fun b hb ↦ div_le_one_of_le₀ ?_ hdh.le) ?_ (-4 * η)
    · have : b i ≤ d h := by
        rw [← mem_simplex.mp hb]
        exact single_le_sum (f := b) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
      exact_mod_cast this
    · rw [← sum_div, sum_simplex_coord hn i]
      field_simp [hdh.ne']
  calc (#((multiSimplex m n d).filter fun a ↦
          ∑ h : Fin m, (a h i : ℝ) / d h < ((1 : ℝ) / n - η) * m) : ℝ)
      = ∑ _a ∈ (multiSimplex m n d).filter (fun a ↦
          ∑ h : Fin m, (a h i : ℝ) / d h < ((1 : ℝ) / n - η) * m), (1 : ℝ) := by simp
    _ ≤ ∑ a ∈ (multiSimplex m n d).filter (fun a ↦
          ∑ h : Fin m, (a h i : ℝ) / d h < ((1 : ℝ) / n - η) * m), E a :=
        sum_le_sum fun a ha ↦ one_le_exp (mul_nonneg (by positivity)
          (sub_nonneg.mpr (mem_filter.mp ha).2.le))
    _ ≤ ∑ a ∈ multiSimplex m n d, E a :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ (exp_pos _).le
    _ = exp (-(4 * η ^ 2 * m)) *
          ∏ h : Fin m, ∑ b ∈ simplex n (d h), exp (-4 * η * ((b i : ℝ) / d h - 1 / n)) := by
        simp_rw [hfactor, ← mul_sum, multiSimplex, prod_univ_sum]
    _ ≤ exp (-(4 * η ^ 2 * m)) *
          ∏ h : Fin m, (#(simplex n (d h)) * exp ((-4 * η) ^ 2 / 8)) := by
        gcongr with h
        exact hstep h
    _ = #(multiSimplex m n d) * exp (-(2 * η ^ 2 * m)) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← exp_natCast_mul,
          ← Nat.cast_prod, ← card_multiSimplex, mul_left_comm, ← exp_add]
        congr 2
        ring

end Hoeffding

/-! ### Part 2: Auxiliary Multihomogeneous Polynomial via Siegel's Lemma -/

section AuxiliaryPolynomial

/-- Convert a finite-domain exponent table `Fin m → Fin n → ℕ` to a `Finsupp`. -/
noncomputable def toExp {m n : ℕ} (a : Fin m → Fin n → ℕ) : Fin m × Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Function.uncurry a)

@[simp]
lemma toExp_apply {m n : ℕ} (a : Fin m → Fin n → ℕ) (p : Fin m × Fin n) :
    toExp a p = a p.1 p.2 := by
  simp [toExp, Function.uncurry]

lemma toExp_injective {m n : ℕ} : Function.Injective (@toExp m n) := fun a b hab ↦ by
  ext h i
  simpa using DFunLike.congr_fun hab (h, i)

/-- The `ℓ¹` coefficient norm of a complex multivariate polynomial. -/
private noncomputable def l1Norm {σ : Type*} (P : MvPolynomial σ ℂ) : ℝ :=
  ∑ e ∈ P.support, ‖P.coeff e‖

private lemma l1Norm_nonneg {σ : Type*} (P : MvPolynomial σ ℂ) : 0 ≤ l1Norm P :=
  sum_nonneg fun _ _ ↦ norm_nonneg _

private lemma norm_coeff_le_l1Norm {σ : Type*} (P : MvPolynomial σ ℂ) (e : σ →₀ ℕ) :
    ‖P.coeff e‖ ≤ l1Norm P := by
  by_cases he : e ∈ P.support
  · exact single_le_sum (f := fun μ ↦ ‖P.coeff μ‖) (fun _ _ ↦ norm_nonneg _) he
  · rw [notMem_support_iff.mp he, norm_zero]
    exact l1Norm_nonneg P

private lemma l1Norm_one {σ : Type*} : l1Norm (1 : MvPolynomial σ ℂ) = 1 := by
  simp [l1Norm, support_one]

private lemma l1Norm_add_le {σ : Type*} (P Q : MvPolynomial σ ℂ) :
    l1Norm (P + Q) ≤ l1Norm P + l1Norm Q := by
  classical
  have hP : l1Norm P = ∑ e ∈ P.support ∪ Q.support, ‖P.coeff e‖ :=
    sum_subset subset_union_left fun e _ he ↦ by simp [notMem_support_iff.mp he]
  have hQ : l1Norm Q = ∑ e ∈ P.support ∪ Q.support, ‖Q.coeff e‖ :=
    sum_subset subset_union_right fun e _ he ↦ by simp [notMem_support_iff.mp he]
  have hPQ : l1Norm (P + Q) ≤ ∑ e ∈ P.support ∪ Q.support, ‖(P + Q).coeff e‖ :=
    sum_le_sum_of_subset_of_nonneg (support_add) fun _ _ _ ↦ norm_nonneg _
  rw [hP, hQ, ← sum_add_distrib]
  refine hPQ.trans (sum_le_sum fun e _ ↦ ?_)
  rw [AddMonoidAlgebra.coeff_add, add_apply]
  exact norm_add_le _ _

private lemma l1Norm_sum_le {σ α : Type*} (s : Finset α) (f : α → MvPolynomial σ ℂ) :
    l1Norm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, l1Norm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Norm]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (l1Norm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma l1Norm_mul_le {σ : Type*} (P Q : MvPolynomial σ ℂ) :
    l1Norm (P * Q) ≤ l1Norm P * l1Norm Q := by
  classical
  calc l1Norm (P * Q)
      = ∑ e ∈ (P * Q).support, ‖∑ x ∈ (P.support ×ˢ Q.support).filter (fun x ↦ x.1 + x.2 = e),
          P.coeff x.1 * Q.coeff x.2‖ := by
          refine sum_congr rfl fun e _ ↦ ?_
          rw [coeff_mul]
          congr 1
          symm
          refine sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ ↦ rfl)
          · intro x hx
            rw [mem_filter] at hx
            exact mem_antidiagonal.mpr hx.2
          · intro x hx
            rw [mem_sdiff, mem_antidiagonal, mem_filter, mem_product] at hx
            by_cases h1 : x.1 ∈ P.support
            · have h2 : x.2 ∉ Q.support := fun h2 ↦ hx.2 ⟨⟨h1, h2⟩, hx.1⟩
              rw [notMem_support_iff.mp h2, mul_zero]
            · rw [notMem_support_iff.mp h1, zero_mul]
    _ ≤ ∑ e ∈ (P * Q).support, ∑ x ∈ (P.support ×ˢ Q.support).filter (fun x ↦ x.1 + x.2 = e),
          ‖P.coeff x.1‖ * ‖Q.coeff x.2‖ :=
        sum_le_sum fun e _ ↦ (norm_sum_le _ _).trans (by simp_rw [norm_mul]; rfl)
    _ ≤ ∑ e ∈ (P.support ×ˢ Q.support).image (fun x ↦ x.1 + x.2),
          ∑ x ∈ (P.support ×ˢ Q.support).filter (fun x ↦ x.1 + x.2 = e),
            ‖P.coeff x.1‖ * ‖Q.coeff x.2‖ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦
          sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
        intro e he
        have hmem := support_mul P Q he
        rw [Finset.mem_add] at hmem
        obtain ⟨a, ha, b, hb, rfl⟩ := hmem
        exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩
    _ = ∑ x ∈ P.support ×ˢ Q.support, ‖P.coeff x.1‖ * ‖Q.coeff x.2‖ :=
        sum_fiberwise_of_maps_to (fun x hx ↦ mem_image_of_mem _ hx) _
    _ = l1Norm P * l1Norm Q := by
        rw [sum_product, l1Norm, l1Norm, sum_mul]
        refine sum_congr rfl fun a _ ↦
          (mul_sum Q.support (fun b ↦ ‖Q.coeff b‖) ‖P.coeff a‖).symm

private lemma l1Norm_pow_le {σ : Type*} (P : MvPolynomial σ ℂ) (k : ℕ) :
    l1Norm (P ^ k) ≤ l1Norm P ^ k := by
  induction k with
  | zero => simp [l1Norm_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (l1Norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (l1Norm_nonneg P))

private lemma l1Norm_prod_le {σ α : Type*} (s : Finset α) (f : α → MvPolynomial σ ℂ) :
    l1Norm (∏ a ∈ s, f a) ≤ ∏ a ∈ s, l1Norm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Norm_one]
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (l1Norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (l1Norm_nonneg _))

/-- Clear denominators of any element of a number field by a positive natural number. -/
private lemma exists_pos_natCast_mul_isIntegral {K : Type*} [Field K] [NumberField K] (x : K) :
    ∃ q : ℕ, 0 < q ∧ IsIntegral ℤ ((q : K) * x) := by
  have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let p : Polynomial ℚ := minpoly ℚ x
  set d := p.natDegree
  have hmon : p.Monic := minpoly.monic hint
  have hp0 : Polynomial.aeval x p = 0 := minpoly.aeval ℚ x
  let q : ℕ := ∏ i ∈ range d, (p.coeff i).den
  have hqpos : 0 < q := prod_pos fun i _ ↦ (p.coeff i).den_pos
  let a : ℕ → ℤ := fun i ↦ ((q / (p.coeff i).den : ℕ) : ℤ) * (p.coeff i).num
  have ha_rat {i : ℕ} (hi : i < d) : ((a i : ℤ) : ℚ) = (q : ℚ) * p.coeff i := by
    have hdvd : (p.coeff i).den ∣ q := dvd_prod_of_mem (fun j ↦ (p.coeff j).den) (mem_range.mpr hi)
    have hdiv : ((q / (p.coeff i).den : ℕ) : ℚ) * (p.coeff i).den = q := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
    calc ((a i : ℤ) : ℚ)
        = ((q / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).num : ℚ) := by
          simp only [a, Int.cast_mul, Int.cast_natCast]
      _ = ((q / (p.coeff i).den : ℕ) : ℚ) * (p.coeff i * (p.coeff i).den) := by
            rw [Rat.mul_den_eq_num]
      _ = (((q / (p.coeff i).den : ℕ) : ℚ) * (p.coeff i).den) * p.coeff i := by ring
      _ = (q : ℚ) * p.coeff i := by rw [hdiv]
  let Q : Polynomial ℤ := Polynomial.X ^ d +
    ∑ i ∈ range d, Polynomial.C ((q : ℤ) ^ (d - 1 - i) * a i) * Polynomial.X ^ i
  refine ⟨q, hqpos, Q, ?_, ?_⟩
  · -- `Q` is monic of degree `d`.
    have hsum_deg :
        (∑ i ∈ range d, Polynomial.C ((q : ℤ) ^ (d - 1 - i) * a i) * Polynomial.X ^ i).degree <
          (Polynomial.X ^ d : Polynomial ℤ).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i hi ↦ ?_
      calc (Polynomial.C ((q : ℤ) ^ (d - 1 - i) * a i) * Polynomial.X ^ i).degree
          ≤ (Polynomial.C ((q : ℤ) ^ (d - 1 - i) * a i)).degree + (Polynomial.X ^ i).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + (i : WithBot ℕ) := by
            rw [Polynomial.degree_X_pow]
            exact add_le_add Polynomial.degree_C_le le_rfl
        _ = (i : WithBot ℕ) := zero_add _
        _ < (d : WithBot ℕ) := WithBot.coe_lt_coe.mpr (mem_range.mp hi)
    exact (Polynomial.monic_X_pow d).add_of_left hsum_deg
  · -- `aeval ((q : K) * x) Q = (q : K) ^ d * aeval x p = 0`.
    have hp_decomp : p = Polynomial.X ^ d +
        ∑ i ∈ range d, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
      conv_lhs => rw [p.as_sum_range_C_mul_X_pow, sum_range_succ, add_comm]
      congr 1
      have hlead : p.coeff p.natDegree = 1 := hmon.leadingCoeff
      simp [d, hlead]
    have heval : Polynomial.aeval ((q : K) * x) Q = (q : K) ^ d * Polynomial.aeval x p := by
      conv_rhs => rw [hp_decomp]
      simp only [Q, map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C,
        mul_pow, mul_add, mul_sum]
      congr 1
      refine sum_congr rfl fun i hi ↦ ?_
      have hi' : i < d := mem_range.mp hi
      have haK : ((a i : ℤ) : K) = (q : K) * algebraMap ℚ K (p.coeff i) := by
        have := congrArg (algebraMap ℚ K) (ha_rat hi')
        simpa using this
      simp only [eq_intCast, Int.cast_natCast, haK]
      have hexp : d - 1 - i + 1 + i = d := by omega
      calc (q : K) ^ (d - 1 - i) * ((q : K) * algebraMap ℚ K (p.coeff i)) *
            ((q : K) ^ i * x ^ i)
          = (q : K) ^ (d - 1 - i + 1 + i) * (algebraMap ℚ K (p.coeff i) * x ^ i) := by
              rw [pow_add, pow_add, pow_one]; ring
        _ = (q : K) ^ d * (algebraMap ℚ K (p.coeff i) * x ^ i) := by rw [hexp]
    rw [← Polynomial.aeval_def, heval, hp0, mul_zero]

/-- Common positive integer denominator for a finite family of elements of a number field. -/
private lemma exists_pos_natCast_mul_isIntegral_forall {K ι : Type*} [Field K] [NumberField K]
    [Finite ι] (f : ι → K) :
    ∃ q : ℕ, 0 < q ∧ ∀ i, IsIntegral ℤ ((q : K) * f i) := by
  classical
  let _ := Fintype.ofFinite ι
  choose q hqpos hqint using fun i ↦ exists_pos_natCast_mul_isIntegral (f i)
  refine ⟨∏ i : ι, q i, prod_pos fun i _ ↦ hqpos i, fun i ↦ ?_⟩
  have hsplit : ((∏ j : ι, q j : ℕ) : K) * f i =
      ((∏ j ∈ univ.erase i, q j : ℕ) : K) * ((q i : K) * f i) := by
    rw [← mul_assoc, ← Nat.cast_mul, mul_comm (∏ j ∈ univ.erase i, q j) (q i),
      mul_prod_erase univ q (mem_univ i)]
  rw [hsplit]
  exact (isIntegral_natCast _).mul (hqint i)

/-- **Auxiliary multihomogeneous polynomial** (Bombieri–Gubler §7.5.14–15).
Given a finite family of invertible `n × n` matrices `A u` over a number field `K`, there exists a
constant `C_P ≥ 2` (depending only on `K, n, A`) such that for every `η > 0`, every `m ≥ 1` with
`2 * [K : ℚ] * #κ * n * exp (-2 * η ^ 2 * m) ≤ 1 / 2`, and every positive multidegree
`d : Fin m → ℕ`, there is a nonzero multihomogeneous polynomial `P ∈ ℤ[X_{h,i}]` of multidegree `d`
whose coefficients satisfy `|P.coeff μ| ≤ C_P ^ (∑ h, d h)` and whose transform
`blockSubst (A u)⁻¹ P` vanishes at every exponent `N` with `∑ h, N (h, i) / d h < (1 / n - η) * m`
for some `i : Fin n`. -/
theorem exists_auxiliary_multihomogeneous_poly {K κ : Type*} [Field K] [NumberField K]
    [Fintype κ] {n : ℕ} (hn : 0 < n) (A : κ → Matrix (Fin n) (Fin n) K)
    (_hA : ∀ u, IsUnit (A u).det) :
    ∃ C_P : ℝ, 2 ≤ C_P ∧
      ∀ {m : ℕ} (_ : 0 < m) {η : ℝ} (_ : 0 ≤ η),
        2 * (finrank ℚ K : ℝ) * Fintype.card κ * n * exp (-(2 * η ^ 2 * m)) ≤ 1 / 2 →
        ∀ {d : Fin m → ℕ}, (∀ h, 0 < d h) →
          ∃ P : MvPolynomial (Fin m × Fin n) ℤ,
            P ≠ 0 ∧
            P.IsMultiHomogeneous d ∧
            (∀ μ, |(P.coeff μ : ℝ)| ≤ C_P ^ (∑ h : Fin m, d h)) ∧
            (P.map (Int.castRingHom K)).logHeight ≤
              (finrank ℚ K : ℝ) * Real.log C_P * (∑ h : Fin m, (d h : ℝ)) ∧
            ∀ (u : κ) (N : Fin m × Fin n →₀ ℕ) (i : Fin n),
              ∑ h : Fin m, (N (h, i) : ℝ) / d h < ((1 : ℝ) / n - η) * m →
              (blockSubst (A u)⁻¹ (P.map (Int.castRingHom K))).coeff N = 0 := by
  classical
  let B : κ → Matrix (Fin n) (Fin n) K := fun u ↦ (A u)⁻¹
  obtain ⟨q, hqpos, hqint⟩ := exists_pos_natCast_mul_isIntegral_forall
    (fun p : κ × Fin n × Fin n ↦ B p.1 p.2.1 p.2.2)
  let qB : κ → Matrix (Fin n) (Fin n) (𝓞 K) :=
    fun u j i ↦ ⟨(q : K) * B u j i, hqint (u, j, i)⟩
  let H_B : ℝ := max 1 (∑ u : κ, ∑ j : Fin n, ∑ i : Fin n,
    NumberField.house ((qB u j i : 𝓞 K) : K))
  have hHB1 : 1 ≤ H_B := le_max_left _ _
  have hqB_house (u : κ) (j i : Fin n) :
      NumberField.house ((qB u j i : 𝓞 K) : K) ≤ H_B := by
    refine le_trans ?_ (le_max_right _ _)
    refine (single_le_sum (f := fun i' ↦ NumberField.house ((qB u j i' : 𝓞 K) : K))
      (fun _ _ ↦ NumberField.house_nonneg _) (mem_univ i)).trans ?_
    refine (single_le_sum (f := fun j' ↦ ∑ i', NumberField.house ((qB u j' i' : 𝓞 K) : K))
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ NumberField.house_nonneg _) (mem_univ j)).trans ?_
    exact single_le_sum (f := fun u' ↦ ∑ j', ∑ i', NumberField.house ((qB u' j' i' : 𝓞 K) : K))
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ NumberField.house_nonneg _) (mem_univ u)
  let C_P : ℝ := 3 * (2 : ℝ) ^ n * n * H_B
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h2n1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hCP2 : 2 ≤ C_P := by
    have : 3 * 1 * 1 * 1 ≤ C_P := by
      simp only [C_P]
      gcongr
    linarith
  refine ⟨C_P, hCP2, fun {m} hm {η} hη hcount {d} hd ↦ ?_⟩
  set R := ∑ h : Fin m, d h with hR_def
  have hRpos : 1 ≤ R := by
    have h0 : 0 < d ⟨0, hm⟩ := hd ⟨0, hm⟩
    have := single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _) (mem_univ (⟨0, hm⟩ : Fin m))
    omega
  -- Unknowns: the subtype `S` of `multiSimplex m n d`.
  let S := {a // a ∈ multiSimplex m n d}
  -- Equations: pairs `(u, N)` where `N ∈ multiSimplex m n d` has some bad coordinate `i`.
  let bad : Finset (Fin m → Fin n → ℕ) :=
    (multiSimplex m n d).filter fun a ↦
      ∃ i : Fin n, ∑ h : Fin m, (a h i : ℝ) / d h < ((1 : ℝ) / n - η) * m
  let Rows := κ × {a // a ∈ bad}
  -- Count rows via union bound over `κ` and `Fin n`.
  have hbad_card : (#bad : ℝ) ≤ n * (#(multiSimplex m n d) * exp (-(2 * η ^ 2 * m))) := by
    have hsub : bad ⊆ univ.biUnion fun i : Fin n ↦
        (multiSimplex m n d).filter fun a ↦
          ∑ h : Fin m, (a h i : ℝ) / d h < ((1 : ℝ) / n - η) * m := by
      intro a ha
      rw [mem_filter] at ha
      obtain ⟨haS, i, hi⟩ := ha
      exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨haS, hi⟩⟩
    calc (#bad : ℝ)
        ≤ #(univ.biUnion fun i : Fin n ↦ (multiSimplex m n d).filter fun a ↦
            ∑ h : Fin m, (a h i : ℝ) / d h < ((1 : ℝ) / n - η) * m) :=
          Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ ∑ i : Fin n, (#((multiSimplex m n d).filter fun a ↦
            ∑ h : Fin m, (a h i : ℝ) / d h < ((1 : ℝ) / n - η) * m) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _i : Fin n, (#(multiSimplex m n d) * exp (-(2 * η ^ 2 * m))) :=
          sum_le_sum fun i _ ↦ card_filter_multiSimplex_lt_le hn hd hη i
      _ = n * (#(multiSimplex m n d) * exp (-(2 * η ^ 2 * m))) := by simp
  have hcardS : Fintype.card S = #(multiSimplex m n d) := Fintype.card_coe _
  have hcardS_pos : 0 < Fintype.card S := by
    rw [hcardS, card_multiSimplex]
    exact prod_pos fun h _ ↦ (simplex_nonempty hn).card_pos
  have hcardRows : Fintype.card Rows = Fintype.card κ * #bad := by
    rw [Fintype.card_prod, Fintype.card_coe]
  have h2DM_le : 2 * (finrank ℚ K * Fintype.card Rows) ≤ Fintype.card S := by
    rw [← Nat.cast_le (α := ℝ), hcardS, hcardRows]
    push_cast
    calc 2 * ((finrank ℚ K : ℝ) * (Fintype.card κ * #bad))
        ≤ 2 * ((finrank ℚ K : ℝ) * (Fintype.card κ *
            (n * (#(multiSimplex m n d) * exp (-(2 * η ^ 2 * m)))))) := by
          gcongr
      _ = (2 * (finrank ℚ K : ℝ) * Fintype.card κ * n * exp (-(2 * η ^ 2 * m))) *
            #(multiSimplex m n d) := by ring
      _ ≤ (1 / 2) * #(multiSimplex m n d) := by gcongr
      _ ≤ #(multiSimplex m n d) := by linarith [Nat.cast_nonneg (α := ℝ) #(multiSimplex m n d)]
  have hDM_lt : finrank ℚ K * Fintype.card Rows < Fintype.card S := by omega
  -- Matrix `mat` over `𝓞 K` for the scaled block-substituted coefficients.
  let mat : Matrix Rows S (𝓞 K) := fun r μ ↦
    (blockSubst (qB r.1) (monomial (toExp μ.val) (1 : 𝓞 K))).coeff (toExp r.2.val)
  have hmat_house (r : Rows) (μ : S) :
      NumberField.house ((mat r μ : 𝓞 K) : K) ≤ ((n : ℝ) * H_B) ^ R := by
    obtain ⟨φ, -, hφ⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty fun φ : K →+* ℂ ↦ ‖φ ((mat r μ : 𝓞 K) : K)‖₊
    rw [NumberField.house_eq_sup', hφ, coe_nnNorm]
    let φO : 𝓞 K →+* ℂ := φ.comp (algebraMap (𝓞 K) K)
    have hmap : map φO (blockSubst (qB r.1) (monomial (toExp μ.val) (1 : 𝓞 K))) =
        ∏ h : Fin m, ∏ j : Fin n,
          (∑ i : Fin n, C (φ ((qB r.1 j i : 𝓞 K) : K)) * X (h, i)) ^ μ.val h j := by
      rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fintype.prod_prod_type, map_prod, map_prod]
      refine prod_congr rfl fun h _ ↦ ?_
      rw [map_prod, map_prod]
      refine prod_congr rfl fun j _ ↦ ?_
      rw [map_pow, map_pow, blockSubst_X, toExp_apply, map_sum]
      refine congrArg (· ^ μ.val h j) (sum_congr rfl fun i _ ↦ ?_)
      simp [φO]
    have hcoeff : ‖φ ((mat r μ : 𝓞 K) : K)‖ ≤
        l1Norm (map φO (blockSubst (qB r.1) (monomial (toExp μ.val) (1 : 𝓞 K)))) := by
      have hc : (map φO (blockSubst (qB r.1) (monomial (toExp μ.val) (1 : 𝓞 K)))).coeff
          (toExp r.2.val) = φ ((mat r μ : 𝓞 K) : K) := by
        rw [coeff_map]
        rfl
      rw [← hc]
      exact norm_coeff_le_l1Norm _ _
    have hl1_lin (h : Fin m) (j : Fin n) :
        l1Norm (∑ i : Fin n, C (φ ((qB r.1 j i : 𝓞 K) : K)) *
          (X (h, i) : MvPolynomial (Fin m × Fin n) ℂ)) ≤ n * H_B := by
      refine (l1Norm_sum_le _ _).trans ?_
      calc ∑ i : Fin n, l1Norm (C (φ ((qB r.1 j i : 𝓞 K) : K)) *
              (X (h, i) : MvPolynomial (Fin m × Fin n) ℂ))
          ≤ ∑ i : Fin n, H_B := by
            refine sum_le_sum fun i _ ↦ ?_
            rw [C_mul_X_eq_monomial]
            by_cases hz : φ ((qB r.1 j i : 𝓞 K) : K) = 0
            · simp [l1Norm, hz]
              linarith
            · rw [l1Norm, support_monomial]
              simp only [hz, ↓reduceIte, sum_singleton, coeff_monomial]
              exact (NumberField.norm_embedding_le_house _ φ).trans (hqB_house r.1 j i)
        _ = n * H_B := by simp
    have hl1_prod :
        l1Norm (map φO (blockSubst (qB r.1) (monomial (toExp μ.val) (1 : 𝓞 K)))) ≤
          ((n : ℝ) * H_B) ^ R := by
      rw [hmap]
      calc l1Norm (∏ h : Fin m, ∏ j : Fin n,
              (∑ i : Fin n, C (φ ((qB r.1 j i : 𝓞 K) : K)) * X (h, i)) ^ μ.val h j)
          ≤ ∏ h : Fin m, ∏ j : Fin n,
              l1Norm ((∑ i : Fin n, C (φ ((qB r.1 j i : 𝓞 K) : K)) * X (h, i)) ^ μ.val h j) :=
            (l1Norm_prod_le _ _).trans (prod_le_prod₀ (fun _ _ ↦ l1Norm_nonneg _)
              fun _ _ ↦ l1Norm_prod_le _ _)
        _ ≤ ∏ h : Fin m, ∏ j : Fin n, ((n : ℝ) * H_B) ^ μ.val h j := by
            refine prod_le_prod₀ (fun _ _ ↦ prod_nonneg fun _ _ ↦ l1Norm_nonneg _) fun h _ ↦
              prod_le_prod₀ (fun _ _ ↦ l1Norm_nonneg _) fun j _ ↦
                (l1Norm_pow_le _ _).trans (pow_le_pow_left₀ (l1Norm_nonneg _) (hl1_lin h j) _)
        _ = ((n : ℝ) * H_B) ^ R := by
            simp_rw [prod_pow_eq_pow_sum, mem_multiSimplex.mp μ.property, hR_def]
    exact hcoeff.trans hl1_prod
  have hA1 : (1 : ℝ) ≤ ((n : ℝ) * H_B) ^ R := one_le_pow₀ (by nlinarith)
  obtain ⟨x, hx0, hmatx, hxle⟩ :=
    NumberField.exists_ne_zero_int_vec_abs_le_of_house_le mat hA1 hDM_lt hmat_house
  -- Bound the Siegel solution by `C_P ^ R`.
  have hx_CP (μ : S) : |(x μ : ℝ)| ≤ C_P ^ R := by
    have hD_le : ((finrank ℚ K * Fintype.card Rows : ℝ) /
        (Fintype.card S - finrank ℚ K * Fintype.card Rows)) ≤ 1 := by
      have h2' : 2 * ((finrank ℚ K : ℝ) * Fintype.card Rows) ≤ Fintype.card S := by
        exact_mod_cast h2DM_le
      have hsub_pos : (0 : ℝ) < Fintype.card S - finrank ℚ K * Fintype.card Rows := by
        have hlt' : (finrank ℚ K : ℝ) * Fintype.card Rows < Fintype.card S := by
          exact_mod_cast hDM_lt
        linarith
      rw [div_le_one hsub_pos]
      linarith
    have hbase1 : (1 : ℝ) ≤ 3 * Fintype.card S * ((n : ℝ) * H_B) ^ R := by
      have hS1 : (1 : ℝ) ≤ Fintype.card S := Nat.one_le_cast.mpr hcardS_pos
      nlinarith
    have hS_le : (Fintype.card S : ℝ) ≤ ((2 : ℝ) ^ n) ^ R := by
      rw [hcardS, ← pow_mul]
      exact_mod_cast card_multiSimplex_le_two_pow d
    calc |(x μ : ℝ)|
        ≤ (3 * Fintype.card S * ((n : ℝ) * H_B) ^ R) ^
            ((finrank ℚ K * Fintype.card Rows : ℝ) /
              (Fintype.card S - finrank ℚ K * Fintype.card Rows)) := hxle μ
      _ ≤ (3 * Fintype.card S * ((n : ℝ) * H_B) ^ R) ^ (1 : ℝ) :=
            rpow_le_rpow_of_exponent_le hbase1 hD_le
      _ = 3 * Fintype.card S * ((n : ℝ) * H_B) ^ R := rpow_one _
      _ ≤ 3 ^ R * ((2 : ℝ) ^ n) ^ R * ((n : ℝ) * H_B) ^ R := by
            gcongr
            exact le_self_pow₀ (by norm_num) (by omega)
      _ = C_P ^ R := by
            rw [← mul_pow, ← mul_pow]
            congr 1
            simp only [C_P]
            ring
  -- Assemble the integer polynomial `P`.
  let P : MvPolynomial (Fin m × Fin n) ℤ := ∑ μ : S, monomial (toExp μ.val) (x μ)
  have hP_coeff (e : Fin m × Fin n →₀ ℕ) :
      P.coeff e = if h : (fun h i ↦ e (h, i)) ∈ multiSimplex m n d then
        x ⟨fun h i ↦ e (h, i), h⟩ else 0 := by
    simp only [P, coeff_sum, coeff_monomial]
    split_ifs with he
    · rw [sum_eq_single ⟨fun h i ↦ e (h, i), he⟩]
      · have heq : toExp (fun h i ↦ e (h, i)) = e := by ext ⟨h, i⟩; simp
        simp [heq]
      · intro μ _ hne
        have hne' : toExp μ.val ≠ e := fun heq ↦ hne (by
          ext h i
          simpa using DFunLike.congr_fun heq (h, i))
        simp only [hne'.symm, ↓reduceIte]
      · intro h; exact (h (mem_univ _)).elim
    · refine sum_eq_zero fun μ _ ↦ ?_
      have hne' : toExp μ.val ≠ e := fun heq ↦ he (by
        convert μ.property using 1
        ext h i
        simpa using (DFunLike.congr_fun heq (h, i)).symm)
      simp only [hne'.symm, ↓reduceIte]
  have hP0 : P ≠ 0 := by
    intro h0
    apply hx0
    ext μ
    have := congrArg (fun f : MvPolynomial (Fin m × Fin n) ℤ ↦ f.coeff (toExp μ.val)) h0
    rw [hP_coeff, AddMonoidAlgebra.coeff_zero, zero_apply] at this
    simpa [μ.property] using this
  have hP_hom : P.IsMultiHomogeneous d := by
    rw [isMultiHomogeneous_iff]
    intro e he h
    rw [hP_coeff] at he
    split_ifs at he with hmem
    · exact mem_multiSimplex.mp hmem h
    · exact (he rfl).elim
  have hP_bdd (e : Fin m × Fin n →₀ ℕ) : |(P.coeff e : ℝ)| ≤ C_P ^ R := by
    rw [hP_coeff]
    split_ifs with he
    · exact hx_CP ⟨_, he⟩
    · simp only [Int.cast_zero, abs_zero]; positivity
  have hP_height :
      (P.map (Int.castRingHom K)).logHeight ≤
        (finrank ℚ K : ℝ) * Real.log C_P * (∑ h : Fin m, (d h : ℝ)) := by
    set PK := P.map (Int.castRingHom K)
    have hvz (v : AbsoluteValue K ℝ) (z : ℤ) : v (z : K) = v (z.natAbs : K) := by
      rcases Int.natAbs_eq z with h | h
      · conv_lhs => rw [h]
        simp
      · conv_lhs => rw [h]
        simp
    have hmul : PK.mulHeight ≤ (C_P ^ R) ^ (finrank ℚ K) := by
      rw [MvPolynomial.mulHeight_eq_support, ← NumberField.totalWeight_eq_finrank]
      refine Height.mulHeight_le_pow_totalWeight (one_le_pow₀ (by linarith)) ?_ ?_
      · intro v _
        refine Real.iSup_le (fun e ↦ ?_) (by positivity)
        rw [coeff_map, eq_intCast, hvz]
        calc v ((P.coeff e.val).natAbs : K)
            ≤ ((P.coeff e.val).natAbs : ℝ) := v.apply_nat_le_self _
          _ = |(P.coeff e.val : ℝ)| := by rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
          _ ≤ C_P ^ R := hP_bdd e.val
      · intro v hv
        refine Real.iSup_le (fun e ↦ ?_) zero_le_one
        rw [coeff_map, eq_intCast, hvz]
        exact (Height.AdmissibleAbsValues.isNonarchimedean v hv).apply_natCast_le_one
          (by simp) (by simp)
    rw [MvPolynomial.logHeight_eq_log_mulHeight]
    calc Real.log PK.mulHeight
        ≤ Real.log ((C_P ^ R) ^ finrank ℚ K) := Real.log_le_log (MvPolynomial.mulHeight_pos _) hmul
      _ = (finrank ℚ K : ℝ) * Real.log C_P * (∑ h : Fin m, (d h : ℝ)) := by
          rw [Real.log_pow, Real.log_pow, hR_def, Nat.cast_sum]
          ring
  refine ⟨P, hP0, hP_hom, hP_bdd, hP_height, fun u N i hNi ↦ ?_⟩
  set PK := P.map (Int.castRingHom K)
  by_cases hN_hom : ∀ h : Fin m, ∑ j : Fin n, N (h, j) = d h
  · -- `N` has multidegree `d`, so `(u, N)` is a row of our linear system.
    let N' : Fin m → Fin n → ℕ := fun h j ↦ N (h, j)
    have hN'_mem : N' ∈ multiSimplex m n d := mem_multiSimplex.mpr hN_hom
    have hN'_bad : N' ∈ bad := mem_filter.mpr ⟨hN'_mem, i, hNi⟩
    have hN_eq : toExp N' = N := by ext ⟨h, j⟩; simp [N']
    have hrow : ∑ μ : S, ((mat (u, ⟨N', hN'_bad⟩) μ : 𝓞 K) : K) * (x μ : K) = 0 :=
      NumberField.sum_mul_intCast_eq_zero_of_mulVec_eq_zero hmatx (u, ⟨N', hN'_bad⟩)
    have hscale (μ : S) :
        ((mat (u, ⟨N', hN'_bad⟩) μ : 𝓞 K) : K) =
          (q : K) ^ R * (blockSubst (B u) (monomial (toExp μ.val) (1 : K))).coeff N := by
      have hpoly :
          map (algebraMap (𝓞 K) K) (blockSubst (qB u) (monomial (toExp μ.val) (1 : 𝓞 K))) =
            C ((q : K) ^ R) * blockSubst (B u) (monomial (toExp μ.val) (1 : K)) := by
        rw [monomial_eq, monomial_eq, C_1, C_1, one_mul, one_mul,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fintype.prod_prod_type, Fintype.prod_prod_type, map_prod, map_prod, map_prod]
        have hqR : C ((q : K) ^ R) =
            ∏ h : Fin m, ∏ j : Fin n, (C (q : K) : MvPolynomial (Fin m × Fin n) K) ^ μ.val h j := by
          simp_rw [prod_pow_eq_pow_sum, mem_multiSimplex.mp μ.property, hR_def, map_pow]
        rw [hqR, ← prod_mul_distrib]
        refine prod_congr rfl fun h _ ↦ ?_
        rw [map_prod, map_prod, map_prod, ← prod_mul_distrib]
        refine prod_congr rfl fun j _ ↦ ?_
        rw [map_pow, map_pow, map_pow, blockSubst_X, blockSubst_X, toExp_apply]
        dsimp only
        rw [← mul_pow, map_sum, mul_sum]
        refine congrArg (· ^ μ.val h j) (sum_congr rfl fun l _ ↦ ?_)
        rw [map_mul, map_C, map_X]
        simp only [qB, ← mul_assoc, ← C_mul]
        rfl
      have := congrArg (fun f : MvPolynomial (Fin m × Fin n) K ↦ f.coeff N) hpoly
      rw [coeff_map, coeff_C_mul] at this
      simpa only [mat, hN_eq] using this
    have hPK_eq : PK = ∑ μ : S, monomial (toExp μ.val) (x μ : K) := by
      simp [PK, P, map_sum, map_monomial]
    have hcoeff_PK : (blockSubst (B u) PK).coeff N =
        ∑ μ : S, (blockSubst (B u) (monomial (toExp μ.val) (1 : K))).coeff N * (x μ : K) := by
      rw [hPK_eq, map_sum, coeff_sum]
      refine sum_congr rfl fun μ _ ↦ ?_
      have hsmul : monomial (toExp μ.val) (x μ : K) =
        (x μ : K) • monomial (toExp μ.val) (1 : K) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hsmul, map_smul, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, mul_comm]
    have hqR_ne : (q : K) ^ R ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hqpos.ne')
    refine (mul_eq_zero.mp ?_).resolve_left hqR_ne
    rw [hcoeff_PK, mul_sum]
    convert hrow using 1
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [hscale μ, mul_assoc]
  · -- Outside multidegree `d`, every coefficient vanishes by multihomogeneity.
    have hPK_hom : PK.IsMultiHomogeneous d :=
      isMultiHomogeneous_iff.mpr fun e he h ↦ by
        rw [coeff_map] at he
        exact isMultiHomogeneous_iff.mp hP_hom e (fun h0 ↦ he (by simp [h0])) h
    have hhom' : (blockSubst (B u) PK).IsMultiHomogeneous d := hPK_hom.blockSubst (B u)
    by_contra hne
    exact hN_hom fun h ↦ isMultiHomogeneous_iff.mp hhom' N hne h

end AuxiliaryPolynomial

end NumberField.SchmidtPolynomial
