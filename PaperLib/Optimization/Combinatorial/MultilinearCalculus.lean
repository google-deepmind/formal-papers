/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Combinatorial.MultilinearExtension
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Partial Derivatives and Differential Characterizations of the Multilinear Extension

This module develops explicit subset-sum formulas, coordinate-wise affine decompositions,
Bernoulli expectation representations, and differential characterizations of monotonicity and
submodularity for the multilinear extension `Optimization.multilinearExtension` (built on the
product Bernoulli subset distribution `Optimization.bernoulliSetDist` from
`PaperLib.Optimization.Combinatorial.MultilinearExtension`):

1. **Expectation form and first partial derivatives**:
   `Optimization.multilinearExtension_eq_expectation`, `Optimization.multilinearPartialDeriv`,
   `Optimization.multilinearExtension_update_eq_affine`,
   `Optimization.multilinearPartialDeriv_eq_update_sub`,
   `Optimization.hasDerivAt_multilinearExtension_update`,
   `Optimization.multilinearPartialDeriv_update_self`,
   `Optimization.multilinearPartialDeriv_eq_expectation`,
   `Optimization.multilinearPartialDeriv_nonneg_of_monotone`,
   `Optimization.monotone_iff_forall_multilinearPartialDeriv_nonneg`, and
   `Optimization.multilinearExtension_monotone_of_monotone`.
2. **Second partial derivatives and submodularity characterization**:
   `Optimization.multilinearSecondPartialDeriv`, `Optimization.multilinearSecondPartialDeriv_comm`,
   `Optimization.multilinearPartialDeriv_update_eq_affine`,
   `Optimization.hasDerivAt_multilinearPartialDeriv_update`,
   `Optimization.multilinearSecondPartialDeriv_eq_expectation`,
   `Optimization.multilinearSecondPartialDeriv_nonpos_of_isSubmodular`,
   `Optimization.isSubmodular_iff_forall_multilinearSecondPartialDeriv_nonpos`, and
   `Optimization.multilinearPartialDeriv_antitone_of_isSubmodular`.
3. **Total Fréchet derivative**: `Optimization.hasFDerivAt_multilinearExtension`, expressing the
   total derivative of `multilinearExtension f` explicitly as
   `h ↦ ∑ e : E, h e * multilinearPartialDeriv f e y`.

## Main declarations

* `Optimization.multilinearExtension_eq_expectation`,
  `Optimization.multilinearPartialDeriv`, `Optimization.multilinearExtension_update_eq_affine`,
  `Optimization.multilinearPartialDeriv_eq_update_sub`,
  `Optimization.hasDerivAt_multilinearExtension_update`,
  `Optimization.multilinearPartialDeriv_update_self`,
  `Optimization.multilinearPartialDeriv_eq_expectation`,
  `Optimization.monotone_iff_forall_multilinearPartialDeriv_nonneg`,
  `Optimization.multilinearExtension_monotone_of_monotone`.
* `Optimization.multilinearSecondPartialDeriv`, `Optimization.multilinearSecondPartialDeriv_comm`,
  `Optimization.multilinearPartialDeriv_update_eq_affine`,
  `Optimization.hasDerivAt_multilinearPartialDeriv_update`,
  `Optimization.multilinearSecondPartialDeriv_eq_expectation`,
  `Optimization.isSubmodular_iff_forall_multilinearSecondPartialDeriv_nonpos`,
  `Optimization.multilinearPartialDeriv_antitone_of_isSubmodular`.
* `Optimization.hasFDerivAt_multilinearExtension`.

## References

* Mohamad H. Kazma, Ahmad F. Taha, *Multilinear Extensions in Submodular Optimization for
  Optimal Sensor Scheduling in Nonlinear Networks*, arXiv:2408.03833 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace Optimization

/-! ### Expectation representation and first partial derivatives -/

section FirstPartialDeriv

variable {E : Type*} [Fintype E]

/-- Expectation form `F(x) = ∑ S, bernoulliSetDist x S * f S` of the multilinear extension. -/
theorem multilinearExtension_eq_expectation (f : Finset E → ℝ) (x : E → ℝ) :
    multilinearExtension f x = ∑ S : Finset E, bernoulliSetDist x S * f S := by
  rw [multilinearExtension_apply]
  exact Finset.sum_congr rfl fun S _ ↦ mul_comm _ _

variable [DecidableEq E]

/-- First partial derivative `∂ F / ∂ x_s` of the multilinear extension of `f`, defined by
summing `(f (insert s S) - f S)` over subsets `S` not containing `s` weighted by the remaining
coordinates. -/
@[expose] def multilinearPartialDeriv (f : Finset E → ℝ) (s : E) (x : E → ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun T : Finset E ↦ s ∉ T),
    (f (insert s S) - f S) * (∏ u ∈ S, x u) * ∏ u ∈ (Finset.univ.erase s) \ S, (1 - x u)

/-- Definitional formula for `multilinearPartialDeriv`. -/
theorem multilinearPartialDeriv_def (f : Finset E → ℝ) (s : E) (x : E → ℝ) :
    multilinearPartialDeriv f s x =
      ∑ S ∈ Finset.univ.filter (fun T : Finset E ↦ s ∉ T),
        (f (insert s S) - f S) * (∏ u ∈ S, x u) * ∏ u ∈ (Finset.univ.erase s) \ S, (1 - x u) :=
  rfl

private def offCoordWeight (x : E → ℝ) (s : E) (S : Finset E) : ℝ :=
  (∏ u ∈ S, x u) * ∏ u ∈ (Finset.univ.erase s) \ S, (1 - x u)

private lemma offCoordWeight_update_same (x : E → ℝ) {s : E} (t : ℝ) {S : Finset E} (hs : s ∉ S) :
    offCoordWeight (Function.update x s t) s S = offCoordWeight x s S := by
  rw [offCoordWeight, offCoordWeight]
  congr 1
  · exact Finset.prod_congr rfl fun u hu ↦ Function.update_of_ne (ne_of_mem_of_not_mem hu hs) _ _
  · exact Finset.prod_congr rfl fun u hu ↦ congrArg (1 - ·)
      (Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu).1).1 _ _)

private lemma bernoulliSetDist_update_of_notMem {x : E → ℝ} {s : E} (t : ℝ)
    {S : Finset E} (hs : s ∉ S) :
    bernoulliSetDist (Function.update x s t) S = (1 - t) * offCoordWeight x s S := by
  have h1 : ∏ u ∈ S, Function.update x s t u = ∏ u ∈ S, x u :=
    Finset.prod_congr rfl fun u hu ↦ Function.update_of_ne (ne_of_mem_of_not_mem hu hs) _ _
  have hsdiff : Sᶜ = insert s ((Finset.univ.erase s) \ S) := by
    ext u; by_cases h : u = s <;> simp [h, hs]
  have h2 : ∏ u ∈ Sᶜ, (1 - Function.update x s t u) =
      (1 - t) * ∏ u ∈ (Finset.univ.erase s) \ S, (1 - x u) := by
    rw [hsdiff, Finset.prod_insert (by simp), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun u hu ↦ congrArg (1 - ·)
      (Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu).1).1 _ _)
  rw [bernoulliSetDist_apply, offCoordWeight, h1, h2]; ring

private lemma bernoulliSetDist_update_insert_of_notMem {x : E → ℝ} {s : E} (t : ℝ)
    {S : Finset E} (hs : s ∉ S) :
    bernoulliSetDist (Function.update x s t) (insert s S) = t * offCoordWeight x s S := by
  have h1 : ∏ u ∈ insert s S, Function.update x s t u = t * ∏ u ∈ S, x u := by
    rw [Finset.prod_insert hs, Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun u hu ↦ Function.update_of_ne (ne_of_mem_of_not_mem hu hs) _ _
  have hsdiff : (insert s S)ᶜ = (Finset.univ.erase s) \ S := by
    ext u; by_cases h : u = s <;> simp [h]
  have h2 : ∏ u ∈ (insert s S)ᶜ, (1 - Function.update x s t u) =
      ∏ u ∈ (Finset.univ.erase s) \ S, (1 - x u) := by
    rw [hsdiff]
    exact Finset.prod_congr rfl fun u hu ↦ congrArg (1 - ·)
      (Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu).1).1 _ _)
  rw [bernoulliSetDist_apply, offCoordWeight, h1, h2]; ring

private lemma sum_finset_split_mem (s : E) (g : Finset E → ℝ) :
    ∑ S : Finset E, g S =
      ∑ S ∈ Finset.univ.filter (fun T : Finset E ↦ s ∉ T), (g (insert s S) + g S) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset E ↦ s ∈ T) g]
  have hbij : ∑ T ∈ Finset.univ.filter (fun T : Finset E ↦ s ∈ T), g T =
      ∑ S ∈ Finset.univ.filter (fun T : Finset E ↦ s ∉ T), g (insert s S) := by
    symm
    refine Finset.sum_nbij (s := Finset.univ.filter (fun T : Finset E ↦ s ∉ T))
      (t := Finset.univ.filter (fun T : Finset E ↦ s ∈ T))
      (fun S ↦ insert s S) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact Finset.mem_insert_self s S
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      have := congrArg (fun T ↦ T.erase s) heq
      simpa only [Finset.erase_insert hS₁, Finset.erase_insert hS₂] using this
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      exact ⟨T.erase s, by simp, Finset.insert_erase hT⟩
  rw [hbij, Finset.sum_add_distrib]

/-- **Coordinate-wise affine decomposition**: along coordinate `s`, the multilinear extension
`t ↦ multilinearExtension f (Function.update x s t)` is affine with slope
`multilinearPartialDeriv f s x`. -/
theorem multilinearExtension_update_eq_affine (f : Finset E → ℝ) (x : E → ℝ) (s : E) (t : ℝ) :
    multilinearExtension f (Function.update x s t) =
      multilinearExtension f (Function.update x s 0) + t * multilinearPartialDeriv f s x := by
  have hformula : ∀ u : ℝ, multilinearExtension f (Function.update x s u) =
      (∑ S ∈ Finset.univ.filter (fun T : Finset E ↦ s ∉ T), f S * offCoordWeight x s S) +
        u * multilinearPartialDeriv f s x := by
    intro u
    rw [multilinearExtension_apply, sum_finset_split_mem s, multilinearPartialDeriv_def,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hs : s ∉ S := (Finset.mem_filter.mp hS).2
    rw [bernoulliSetDist_update_insert_of_notMem u hs,
      bernoulliSetDist_update_of_notMem u hs, offCoordWeight]
    ring
  rw [hformula t, hformula 0]; ring

/-- The first partial derivative equals the finite difference between setting coordinate `s` to `1`
and setting coordinate `s` to `0`. -/
theorem multilinearPartialDeriv_eq_update_sub (f : Finset E → ℝ) (s : E) (x : E → ℝ) :
    multilinearPartialDeriv f s x =
      multilinearExtension f (Function.update x s 1) -
        multilinearExtension f (Function.update x s 0) := by
  rw [multilinearExtension_update_eq_affine f x s 1]; ring

/-- Along coordinate `s`, the multilinear extension has derivative `multilinearPartialDeriv f s x`
at `x s`. -/
theorem hasDerivAt_multilinearExtension_update (f : Finset E → ℝ) (x : E → ℝ) (s : E) :
    HasDerivAt (fun t : ℝ ↦ multilinearExtension f (Function.update x s t))
      (multilinearPartialDeriv f s x) (x s) := by
  have hfun : (fun t : ℝ ↦ multilinearExtension f (Function.update x s t)) =
      fun t : ℝ ↦
        multilinearExtension f (Function.update x s 0) + t * multilinearPartialDeriv f s x :=
    funext (multilinearExtension_update_eq_affine f x s)
  rw [hfun]
  simpa using ((hasDerivAt_id (x s)).mul_const (multilinearPartialDeriv f s x)).const_add
    (multilinearExtension f (Function.update x s 0))

/-- `multilinearPartialDeriv f s x` does not depend on the `s`-th coordinate of `x`. -/
@[simp] theorem multilinearPartialDeriv_update_self (f : Finset E → ℝ) (s : E) (x : E → ℝ)
    (t : ℝ) :
    multilinearPartialDeriv f s (Function.update x s t) = multilinearPartialDeriv f s x := by
  simp only [multilinearPartialDeriv_def]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hs : s ∉ S := (Finset.mem_filter.mp hS).2
  have h := offCoordWeight_update_same x t hs
  rw [offCoordWeight, offCoordWeight] at h
  simp only [mul_assoc, h]

/-- Expectation representation of the first partial derivative `multilinearPartialDeriv f s x`. -/
theorem multilinearPartialDeriv_eq_expectation (f : Finset E → ℝ) (s : E) (x : E → ℝ) :
    multilinearPartialDeriv f s x =
      ∑ S : Finset E, bernoulliSetDist x S * (f (insert s S) - f (S.erase s)) := by
  rw [sum_finset_split_mem s, multilinearPartialDeriv_def]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hs : s ∉ S := (Finset.mem_filter.mp hS).2
  have hw0 : bernoulliSetDist x S = (1 - x s) * offCoordWeight x s S := by
    simpa [Function.update_eq_self] using bernoulliSetDist_update_of_notMem (x := x) (x s) hs
  have hw1 : bernoulliSetDist x (insert s S) = x s * offCoordWeight x s S := by
    simpa [Function.update_eq_self] using
      bernoulliSetDist_update_insert_of_notMem (x := x) (x s) hs
  rw [hw1, hw0, Finset.insert_idem, Finset.erase_insert hs, Finset.erase_eq_of_notMem hs,
    offCoordWeight]
  ring

/-- If `f` is monotone and `x ∈ [0, 1]^E`, then all first partial derivatives of the multilinear
extension are nonnegative. -/
theorem multilinearPartialDeriv_nonneg_of_monotone {f : Finset E → ℝ} (hf : Monotone f)
    {x : E → ℝ} (hx : ∀ e, x e ∈ Set.Icc 0 1) (s : E) :
    0 ≤ multilinearPartialDeriv f s x := by
  rw [multilinearPartialDeriv_eq_expectation]
  refine Finset.sum_nonneg fun S _ ↦ mul_nonneg (bernoulliSetDist_nonneg ⟨fun e ↦ (hx e).1,
    fun e ↦ (hx e).2⟩ S) ?_
  exact sub_nonneg.mpr (hf ((Finset.erase_subset s S).trans (Finset.subset_insert s S)))

/-- A set function `f : Finset E → ℝ` is monotone if and only if all first partial derivatives of
its multilinear extension are nonnegative on `[0, 1]^E`. -/
theorem monotone_iff_forall_multilinearPartialDeriv_nonneg {f : Finset E → ℝ} :
    Monotone f ↔
      ∀ x : E → ℝ, (∀ e, x e ∈ Set.Icc 0 1) → ∀ s : E, 0 ≤ multilinearPartialDeriv f s x := by
  refine ⟨fun hf _ hx s ↦ multilinearPartialDeriv_nonneg_of_monotone hf hx s, fun h ↦ ?_⟩
  rw [monotone_iff_marginalReturn_nonneg]
  intro S s hs
  let ind : E → ℝ := fun e ↦ if e ∈ S then 1 else 0
  have hind : ∀ e, ind e ∈ Set.Icc 0 1 := fun e ↦ by
    by_cases he : e ∈ S <;> simp [ind, he]
  have hderiv := h ind hind s
  rw [multilinearPartialDeriv_eq_expectation, Finset.sum_eq_single S] at hderiv
  · rw [bernoulliSetDist_indicator, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul,
      Finset.erase_eq_of_notMem hs] at hderiv
    simpa only [marginalReturn_def] using hderiv
  · intro T _ hTS
    rw [bernoulliSetDist_indicator, ite_eq_right_iff.mpr fun h ↦ absurd h hTS, zero_mul]
  · intro hS; exact absurd (Finset.mem_univ S) hS

end FirstPartialDeriv

section MonotoneExtension

variable {E : Type*} [Fintype E]

/-- If `f` is monotone, then `multilinearExtension f` is coordinatewise monotone on `[0, 1]^E`. -/
theorem multilinearExtension_monotone_of_monotone {f : Finset E → ℝ} (hf : Monotone f)
    {x y : E → ℝ} (hx : ∀ e, x e ∈ Set.Icc 0 1) (hy : ∀ e, y e ∈ Set.Icc 0 1) (hxy : x ≤ y) :
    multilinearExtension f x ≤ multilinearExtension f y := by
  classical
  have hstep : ∀ S : Finset E, ∀ z : E → ℝ, (∀ e, z e ∈ Set.Icc 0 1) → z ≤ y →
      multilinearExtension f z ≤
        multilinearExtension f (fun e ↦ if e ∈ S then y e else z e) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro z _ _; simp
    | @insert s S' hs ih =>
      intro z hz hzy
      let z' : E → ℝ := fun e ↦ if e ∈ S' then y e else z e
      have hz' : ∀ e, z' e ∈ Set.Icc 0 1 := fun e ↦ by
        by_cases he : e ∈ S' <;> simp [z', he, hy e, hz e]
      have hz'y : z' ≤ y := fun e ↦ by
        by_cases he : e ∈ S' <;> simp [z', he, hzy e]
      have hupd : (fun e ↦ if e ∈ insert s S' then y e else z e) = Function.update z' s (y s) := by
        ext e; by_cases hes : e = s
        · subst hes; simp
        · simp [z', hes]
      calc
        multilinearExtension f z ≤ multilinearExtension f z' := ih z hz hzy
        _ = multilinearExtension f (Function.update z' s 0) +
              z' s * multilinearPartialDeriv f s z' := by
            rw [← multilinearExtension_update_eq_affine, Function.update_eq_self]
        _ ≤ multilinearExtension f (Function.update z' s 0) +
              y s * multilinearPartialDeriv f s z' :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right (hz'y s)
              (multilinearPartialDeriv_nonneg_of_monotone hf hz' s))
        _ = multilinearExtension f (fun e ↦ if e ∈ insert s S' then y e else z e) := by
            rw [hupd, multilinearExtension_update_eq_affine f z' s (y s)]
  have huniv : (fun e ↦ if e ∈ (Finset.univ : Finset E) then y e else x e) = y := by
    ext e; simp
  simpa only [huniv] using hstep Finset.univ x hx hxy

end MonotoneExtension

/-! ### Second partial derivatives and submodularity characterization -/

section SecondPartialDeriv

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Second partial derivative `∂² F / (∂ x_a ∂ x_b)` (for `a ≠ b`) of the multilinear extension
of `f`. -/
@[expose] def multilinearSecondPartialDeriv (f : Finset E → ℝ) (a b : E) (x : E → ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun T : Finset E ↦ a ∉ T ∧ b ∉ T),
    (f (insert a (insert b S)) - f (insert b S) - f (insert a S) + f S) *
      (∏ u ∈ S, x u) * ∏ u ∈ ((Finset.univ.erase a).erase b) \ S, (1 - x u)

/-- Definitional formula for `multilinearSecondPartialDeriv`. -/
theorem multilinearSecondPartialDeriv_def (f : Finset E → ℝ) (a b : E) (x : E → ℝ) :
    multilinearSecondPartialDeriv f a b x =
      ∑ S ∈ Finset.univ.filter (fun T : Finset E ↦ a ∉ T ∧ b ∉ T),
        (f (insert a (insert b S)) - f (insert b S) - f (insert a S) + f S) *
          (∏ u ∈ S, x u) * ∏ u ∈ ((Finset.univ.erase a).erase b) \ S, (1 - x u) :=
  rfl

/-- Mixed second partial derivatives of the multilinear extension commute (`∂²F/∂x_a∂x_b =
∂²F/∂x_b∂x_a`). -/
theorem multilinearSecondPartialDeriv_comm (f : Finset E → ℝ) (a b : E) (x : E → ℝ) :
    multilinearSecondPartialDeriv f a b x = multilinearSecondPartialDeriv f b a x := by
  simp only [multilinearSecondPartialDeriv_def]
  have herase : (Finset.univ.erase a).erase b = (Finset.univ.erase b).erase a := by
    ext u; simp [and_comm]
  refine Finset.sum_congr (by ext T; simp [and_comm]) fun S _ ↦ ?_
  rw [Finset.insert_comm a b S, herase]
  ring

private def offTwoCoordWeight (x : E → ℝ) (a b : E) (S : Finset E) : ℝ :=
  (∏ u ∈ S, x u) * ∏ u ∈ ((Finset.univ.erase a).erase b) \ S, (1 - x u)

private lemma offCoordWeight_update_of_notMem {x : E → ℝ} {a b : E} (hab : a ≠ b) (t : ℝ)
    {S : Finset E} (_ha : a ∉ S) (hb : b ∉ S) :
    offCoordWeight (Function.update x b t) a S = (1 - t) * offTwoCoordWeight x a b S := by
  have h1 : ∏ u ∈ S, Function.update x b t u = ∏ u ∈ S, x u :=
    Finset.prod_congr rfl fun u hu ↦ Function.update_of_ne (ne_of_mem_of_not_mem hu hb) _ _
  have hsdiff : (Finset.univ.erase a) \ S = insert b (((Finset.univ.erase a).erase b) \ S) := by
    ext u; by_cases hub : u = b <;> simp [hub, hab.symm, hb]
  have h2 : ∏ u ∈ (Finset.univ.erase a) \ S, (1 - Function.update x b t u) =
      (1 - t) * ∏ u ∈ ((Finset.univ.erase a).erase b) \ S, (1 - x u) := by
    rw [hsdiff, Finset.prod_insert (by simp), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun u hu ↦ congrArg (1 - ·)
      (Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu).1).1 _ _)
  rw [offCoordWeight, offTwoCoordWeight, h1, h2]; ring

private lemma offCoordWeight_update_insert_of_notMem {x : E → ℝ} {a b : E} (_hab : a ≠ b) (t : ℝ)
    {S : Finset E} (_ha : a ∉ S) (hb : b ∉ S) :
    offCoordWeight (Function.update x b t) a (insert b S) = t * offTwoCoordWeight x a b S := by
  have h1 : ∏ u ∈ insert b S, Function.update x b t u = t * ∏ u ∈ S, x u := by
    rw [Finset.prod_insert hb, Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun u hu ↦ Function.update_of_ne (ne_of_mem_of_not_mem hu hb) _ _
  have hsdiff : (Finset.univ.erase a) \ insert b S = ((Finset.univ.erase a).erase b) \ S := by
    ext u; by_cases hub : u = b <;> simp [hub]
  have h2 : ∏ u ∈ (Finset.univ.erase a) \ insert b S, (1 - Function.update x b t u) =
      ∏ u ∈ ((Finset.univ.erase a).erase b) \ S, (1 - x u) := by
    rw [hsdiff]
    exact Finset.prod_congr rfl fun u hu ↦ congrArg (1 - ·)
      (Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu).1).1 _ _)
  rw [offCoordWeight, offTwoCoordWeight, h1, h2]; ring

private lemma sum_filter_notMem_split {a b : E} (hab : a ≠ b) (g : Finset E → ℝ) :
    ∑ S ∈ Finset.univ.filter (fun T : Finset E ↦ a ∉ T), g S =
      ∑ S ∈ Finset.univ.filter (fun T : Finset E ↦ a ∉ T ∧ b ∉ T), (g (insert b S) + g S) := by
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun T : Finset E ↦ a ∉ T)) (fun T : Finset E ↦ b ∈ T) g]
  have hfilter_not : (Finset.univ.filter (fun T : Finset E ↦ a ∉ T)).filter
      (fun T : Finset E ↦ ¬ b ∈ T) =
      Finset.univ.filter (fun T : Finset E ↦ a ∉ T ∧ b ∉ T) := by
    ext T; simp
  rw [hfilter_not]
  have hbij : ∑ T ∈ (Finset.univ.filter (fun T : Finset E ↦ a ∉ T)).filter
      (fun T : Finset E ↦ b ∈ T), g T =
      ∑ S ∈ Finset.univ.filter (fun T : Finset E ↦ a ∉ T ∧ b ∉ T), g (insert b S) := by
    symm
    refine Finset.sum_nbij
      (s := Finset.univ.filter (fun T : Finset E ↦ a ∉ T ∧ b ∉ T))
      (t := (Finset.univ.filter (fun T : Finset E ↦ a ∉ T)).filter (fun T : Finset E ↦ b ∈ T))
      (fun S ↦ insert b S) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hS ⊢
      exact ⟨by push Not; exact ⟨hab, hS.1⟩, Or.inl trivial⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      have := congrArg (fun T ↦ T.erase b) heq
      simpa only [Finset.erase_insert hS₁.2, Finset.erase_insert hS₂.2] using this
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      refine ⟨T.erase b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun ha ↦ hT.1 (Finset.mem_of_mem_erase ha), Finset.notMem_erase b T⟩),
        Finset.insert_erase hT.2⟩
  rw [hbij, Finset.sum_add_distrib]

/-- For `a ≠ b`, `t ↦ multilinearPartialDeriv f a (Function.update x b t)` is affine with slope
`multilinearSecondPartialDeriv f a b x`. -/
theorem multilinearPartialDeriv_update_eq_affine (f : Finset E → ℝ) {a b : E} (hab : a ≠ b)
    (x : E → ℝ) (t : ℝ) :
    multilinearPartialDeriv f a (Function.update x b t) =
      multilinearPartialDeriv f a (Function.update x b 0) +
        t * multilinearSecondPartialDeriv f a b x := by
  have hformula : ∀ u : ℝ, multilinearPartialDeriv f a (Function.update x b u) =
      (∑ S ∈ Finset.univ.filter (fun T : Finset E ↦ a ∉ T ∧ b ∉ T),
        (f (insert a S) - f S) * offTwoCoordWeight x a b S) +
        u * multilinearSecondPartialDeriv f a b x := by
    intro u
    simp only [multilinearPartialDeriv_def]
    rw [sum_filter_notMem_split hab, multilinearSecondPartialDeriv_def, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hS).2
    have h1 := offCoordWeight_update_insert_of_notMem (x := x) hab u ha hb
    have h2 := offCoordWeight_update_of_notMem (x := x) hab u ha hb
    rw [offCoordWeight] at h1 h2
    simp only [mul_assoc] at h1 h2 ⊢
    rw [h1, h2, offTwoCoordWeight]
    ring
  rw [hformula t, hformula 0]; ring

/-- For `a ≠ b`, `t ↦ multilinearPartialDeriv f a (Function.update x b t)` has derivative
`multilinearSecondPartialDeriv f a b x` at `x b`. -/
theorem hasDerivAt_multilinearPartialDeriv_update (f : Finset E → ℝ) {a b : E} (hab : a ≠ b)
    (x : E → ℝ) :
    HasDerivAt (fun t : ℝ ↦ multilinearPartialDeriv f a (Function.update x b t))
      (multilinearSecondPartialDeriv f a b x) (x b) := by
  have hfun : (fun t : ℝ ↦ multilinearPartialDeriv f a (Function.update x b t)) =
      fun t : ℝ ↦ multilinearPartialDeriv f a (Function.update x b 0) +
        t * multilinearSecondPartialDeriv f a b x :=
    funext (multilinearPartialDeriv_update_eq_affine f hab x)
  rw [hfun]
  simpa using ((hasDerivAt_id (x b)).mul_const (multilinearSecondPartialDeriv f a b x)).const_add
    (multilinearPartialDeriv f a (Function.update x b 0))

/-- Expectation representation of the second partial derivative for `a ≠ b`. -/
theorem multilinearSecondPartialDeriv_eq_expectation (f : Finset E → ℝ) {a b : E} (hab : a ≠ b)
    (x : E → ℝ) :
    multilinearSecondPartialDeriv f a b x =
      ∑ S : Finset E, bernoulliSetDist x S *
        (f (insert a (insert b S)) - f (insert b (S.erase a)) -
          f (insert a (S.erase b)) + f ((S.erase a).erase b)) := by
  rw [sum_finset_split_mem a, sum_filter_notMem_split hab, multilinearSecondPartialDeriv_def]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hS).2
  have ha_ib : a ∉ insert b S := by simp [hab, ha]
  have hb_ia : b ∉ insert a S := by simp [hab.symm, hb]
  have hw00 : bernoulliSetDist x S = (1 - x a) * (1 - x b) * offTwoCoordWeight x a b S := by
    have h0 : bernoulliSetDist x S = (1 - x a) * offCoordWeight x a S := by
      simpa [Function.update_eq_self] using
        bernoulliSetDist_update_of_notMem (x := x) (x a) ha
    have h1 : offCoordWeight x a S = (1 - x b) * offTwoCoordWeight x a b S := by
      simpa [Function.update_eq_self] using
        offCoordWeight_update_of_notMem (x := x) hab (x b) ha hb
    rw [h0, h1]; ring
  have hw10 : bernoulliSetDist x (insert a S) =
      x a * (1 - x b) * offTwoCoordWeight x a b S := by
    have h0 : bernoulliSetDist x (insert a S) = x a * offCoordWeight x a S := by
      simpa [Function.update_eq_self] using
        bernoulliSetDist_update_insert_of_notMem (x := x) (x a) ha
    have h1 : offCoordWeight x a S = (1 - x b) * offTwoCoordWeight x a b S := by
      simpa [Function.update_eq_self] using
        offCoordWeight_update_of_notMem (x := x) hab (x b) ha hb
    rw [h0, h1]; ring
  have hw01 : bernoulliSetDist x (insert b S) =
      (1 - x a) * x b * offTwoCoordWeight x a b S := by
    have h0 : bernoulliSetDist x (insert b S) =
        (1 - x a) * offCoordWeight x a (insert b S) := by
      simpa [Function.update_eq_self] using
        bernoulliSetDist_update_of_notMem (x := x) (x a) ha_ib
    have h1 : offCoordWeight x a (insert b S) = x b * offTwoCoordWeight x a b S := by
      simpa [Function.update_eq_self] using
        offCoordWeight_update_insert_of_notMem (x := x) hab (x b) ha hb
    rw [h0, h1]; ring
  have hw11 : bernoulliSetDist x (insert a (insert b S)) =
      x a * x b * offTwoCoordWeight x a b S := by
    have h0 : bernoulliSetDist x (insert a (insert b S)) =
        x a * offCoordWeight x a (insert b S) := by
      simpa [Function.update_eq_self] using
        bernoulliSetDist_update_insert_of_notMem (x := x) (x a) ha_ib
    have h1 : offCoordWeight x a (insert b S) = x b * offTwoCoordWeight x a b S := by
      simpa [Function.update_eq_self] using
        offCoordWeight_update_insert_of_notMem (x := x) hab (x b) ha hb
    rw [h0, h1]; ring
  have he11 : (insert a (insert b S)).erase a = insert b S := Finset.erase_insert ha_ib
  have he11b : (insert a (insert b S)).erase b = insert a S := by
    rw [Finset.insert_comm, Finset.erase_insert hb_ia]
  have hi11 : insert a (insert b (insert a (insert b S))) = insert a (insert b S) := by
    ext u; simp [or_comm]
  have hi10 : insert a (insert b (insert a S)) = insert a (insert b S) := by
    ext u; simp [or_left_comm, or_comm]
  have hi01 : insert a (insert b (insert b S)) = insert a (insert b S) := by
    ext u; simp
  have he10 : (insert a S).erase a = S := Finset.erase_insert ha
  have he10b : (insert a S).erase b = insert a S := Finset.erase_eq_of_notMem hb_ia
  have he01 : (insert b S).erase a = insert b S := Finset.erase_eq_of_notMem ha_ib
  have he01b : (insert b S).erase b = S := Finset.erase_insert hb
  rw [hw11, hw01, hw10, hw00, hi11, hi10, hi01,
    he11, he11b, he10, he10b, he01, he01b,
    Finset.erase_eq_of_notMem ha, Finset.erase_eq_of_notMem hb,
    Finset.insert_idem a S, Finset.insert_idem b S, offTwoCoordWeight]
  ring

/-- If `f` is submodular and `x ∈ [0, 1]^E`, then all off-diagonal second partial derivatives
`multilinearSecondPartialDeriv f a b x` (`a ≠ b`) are nonpositive. -/
theorem multilinearSecondPartialDeriv_nonpos_of_isSubmodular {f : Finset E → ℝ}
    (hf : TauCeti.IsSubmodular f) {x : E → ℝ} (hx : ∀ e, x e ∈ Set.Icc 0 1)
    {a b : E} (hab : a ≠ b) :
    multilinearSecondPartialDeriv f a b x ≤ 0 := by
  rw [multilinearSecondPartialDeriv_def]
  refine Finset.sum_nonpos fun S hS ↦ ?_
  obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hS).2
  have hb_ia : b ∉ insert a S := by simp [hab.symm, hb]
  have hdim := hf.marginalReturn_le_of_subset (Finset.subset_insert a S) hb_ia
  rw [marginalReturn_def, marginalReturn_def, Finset.insert_comm b a S] at hdim
  have hdelta : f (insert a (insert b S)) - f (insert b S) - f (insert a S) + f S ≤ 0 := by
    linarith
  have hw1 : 0 ≤ ∏ u ∈ S, x u := Finset.prod_nonneg fun u _ ↦ (hx u).1
  have hw2 : 0 ≤ ∏ u ∈ ((Finset.univ.erase a).erase b) \ S, (1 - x u) :=
    Finset.prod_nonneg fun u _ ↦ sub_nonneg.mpr (hx u).2
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hdelta hw1) hw2

/-- **Submodularity via Second Partial Derivatives**: a set function `f : Finset E → ℝ` is
submodular if and only if `multilinearSecondPartialDeriv f a b x ≤ 0` for all `x ∈ [0, 1]^E`
and all `a ≠ b`. -/
theorem isSubmodular_iff_forall_multilinearSecondPartialDeriv_nonpos {f : Finset E → ℝ} :
    TauCeti.IsSubmodular f ↔
      ∀ x : E → ℝ, (∀ e, x e ∈ Set.Icc 0 1) →
        ∀ a b : E, a ≠ b → multilinearSecondPartialDeriv f a b x ≤ 0 := by
  refine ⟨fun hf _ hx _ _ hab ↦ multilinearSecondPartialDeriv_nonpos_of_isSubmodular hf hx hab,
    fun h ↦ ?_⟩
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro S T hST a ha
  have haS : a ∉ S := fun hmem ↦ ha (hST hmem)
  have hstep : ∀ D : Finset E, Disjoint S D → a ∉ D →
      marginalReturn f a (S ∪ D) ≤ marginalReturn f a S := fun D ↦ by
    induction D using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert b D' hbD ih =>
      intro hdisj haD
      rw [Finset.disjoint_insert_right] at hdisj
      rw [Finset.mem_insert, not_or] at haD
      have hbSD : b ∉ S ∪ D' := by simp [hdisj.1, hbD]
      have haSD : a ∉ S ∪ D' := by simp [haS, haD.2]
      let U : Finset E := S ∪ D'
      let ind : E → ℝ := fun e ↦ if e ∈ U then 1 else 0
      have hind : ∀ e, ind e ∈ Set.Icc 0 1 := fun e ↦ by
        by_cases he : e ∈ U <;> simp [ind, he]
      have hsec := h ind hind a b haD.1
      rw [multilinearSecondPartialDeriv_eq_expectation f haD.1, Finset.sum_eq_single U] at hsec
      · rw [bernoulliSetDist_indicator, ite_eq_left_iff.mpr fun hneq ↦ absurd rfl hneq,
          one_mul, Finset.erase_eq_of_notMem haSD, Finset.erase_eq_of_notMem hbSD] at hsec
        have hloc : marginalReturn f a (insert b U) ≤ marginalReturn f a U := by
          rw [marginalReturn_def, marginalReturn_def]
          dsimp only [U] at hsec ⊢
          linarith
        rw [Finset.union_insert]
        exact hloc.trans (ih hdisj.2 haD.2)
      · intro W _ hWU
        rw [bernoulliSetDist_indicator,
          ite_eq_right_iff.mpr fun heq ↦ absurd heq hWU, zero_mul]
      · intro hU; exact absurd (Finset.mem_univ U) hU
  have hdisj : Disjoint S (T \ S) := Finset.disjoint_sdiff
  have haTS : a ∉ T \ S := fun hmem ↦ ha (Finset.mem_sdiff.mp hmem).1
  simpa only [Finset.union_sdiff_of_subset hST] using hstep (T \ S) hdisj haTS

/-- For a submodular set function `f`, each first partial derivative `multilinearPartialDeriv f a`
is coordinatewise antitone on `[0, 1]^E`. -/
theorem multilinearPartialDeriv_antitone_of_isSubmodular {f : Finset E → ℝ}
    (hf : TauCeti.IsSubmodular f) (a : E) {x y : E → ℝ}
    (hx : ∀ e, x e ∈ Set.Icc 0 1) (hy : ∀ e, y e ∈ Set.Icc 0 1) (hxy : x ≤ y) :
    multilinearPartialDeriv f a y ≤ multilinearPartialDeriv f a x := by
  have hstep : ∀ S : Finset E, ∀ z : E → ℝ, (∀ e, z e ∈ Set.Icc 0 1) → z ≤ y →
      multilinearPartialDeriv f a (fun e ↦ if e ∈ S then y e else z e) ≤
        multilinearPartialDeriv f a z := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro z _ _; simp
    | @insert b S' hb ih =>
      intro z hz hzy
      let z' : E → ℝ := fun e ↦ if e ∈ S' then y e else z e
      have hz' : ∀ e, z' e ∈ Set.Icc 0 1 := fun e ↦ by
        by_cases he : e ∈ S' <;> simp [z', he, hy e, hz e]
      have hz'y : z' ≤ y := fun e ↦ by
        by_cases he : e ∈ S' <;> simp [z', he, hzy e]
      have hupd :
          (fun e ↦ if e ∈ insert b S' then y e else z e) = Function.update z' b (y b) := by
        ext e; by_cases heb : e = b
        · subst heb; simp
        · simp [z', heb]
      by_cases hab : a = b
      · subst hab
        rw [hupd, multilinearPartialDeriv_update_self]
        exact ih z hz hzy
      · calc
          multilinearPartialDeriv f a (fun e ↦ if e ∈ insert b S' then y e else z e) =
              multilinearPartialDeriv f a (Function.update z' b 0) +
                y b * multilinearSecondPartialDeriv f a b z' := by
              rw [hupd, multilinearPartialDeriv_update_eq_affine f hab]
          _ ≤ multilinearPartialDeriv f a (Function.update z' b 0) +
                z' b * multilinearSecondPartialDeriv f a b z' :=
              add_le_add le_rfl (mul_le_mul_of_nonpos_right (hz'y b)
                (multilinearSecondPartialDeriv_nonpos_of_isSubmodular hf hz' hab))
          _ = multilinearPartialDeriv f a z' := by
              rw [← multilinearPartialDeriv_update_eq_affine f hab, Function.update_eq_self]
          _ ≤ multilinearPartialDeriv f a z := ih z hz hzy
  have huniv : (fun e ↦ if e ∈ (Finset.univ : Finset E) then y e else x e) = y := by
    ext e; simp
  simpa only [huniv] using hstep Finset.univ x hx hxy

end SecondPartialDeriv

/-! ### Total Fréchet derivative of the multilinear extension -/

section TotalFrechetDeriv

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The multilinear extension `multilinearExtension f : (E → ℝ) → ℝ` is Fréchet differentiable
everywhere with derivative `h ↦ ∑ e : E, h e * multilinearPartialDeriv f e y`. -/
theorem hasFDerivAt_multilinearExtension (f : Finset E → ℝ) (y : E → ℝ) :
    HasFDerivAt (multilinearExtension f)
      (∑ e : E, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).smulRight
        (multilinearPartialDeriv f e y)) y := by
  let Ltot := fderiv ℝ (multilinearExtension f) y
  have hLtot : HasFDerivAt (multilinearExtension f) Ltot y :=
    (differentiable_multilinearExtension f y).hasFDerivAt
  have hLtot_eq : Ltot = ∑ e : E,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).smulRight
        (multilinearPartialDeriv f e y) := by
    ext h
    have hsingle : ∀ e : E, Ltot (Pi.single e 1) = multilinearPartialDeriv f e y := by
      intro e
      rw [fderiv_multilinearExtension_single, multilinearPartialDeriv_eq_update_sub]
    have hdecomp : h = ∑ e : E, h e • Pi.single e 1 := by
      ext u
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      Ltot h = Ltot (∑ e : E, h e • Pi.single e 1) := by rw [← hdecomp]
      _ = ∑ e : E, h e * Ltot (Pi.single e 1) := by
          simp [map_sum, map_smul, smul_eq_mul]
      _ = ∑ e : E, h e * multilinearPartialDeriv f e y := by
          simp only [hsingle]
      _ = (∑ e : E, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).smulRight
            (multilinearPartialDeriv f e y)) h := by
          simp [sum_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rwa [← hLtot_eq]

end TotalFrechetDeriv

end Optimization
