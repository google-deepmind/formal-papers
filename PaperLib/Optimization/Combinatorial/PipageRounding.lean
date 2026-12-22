/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Combinatorial.MultilinearCalculus
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Deterministic Pipage Rounding and Continuous-Time Greedy Approximation

This module develops deterministic pipage rounding and the continuous-time greedy `(1 - 1/e)`
approximation theorem for the multilinear extension `Optimization.multilinearExtension`
(Calinescu–Chekuri–Pál–Vondrák, 2011):

1. **Swap-direction quadratic expansion and convexity**: exact expansion
   `Optimization.multilinearExtension_add_single_sub_single` along `e_a - e_b` (`a ≠ b`) and global
   convexity `TauCeti.IsSubmodular.convexOn_multilinearExtension_swap`.
2. **Deterministic pipage rounding**: `TauCeti.IsSubmodular.exists_card_eq_ge_multilinearExtension`
   for exact cardinality constraints `∑ e, x e = r`, and
   `IsPolymatroidFn.exists_card_le_ge_multilinearExtension` for downward-closed cardinality
   constraints `∑ e, x e ≤ r`.
3. **Gradient domination and continuous greedy ODE bound**:
   `IsPolymatroidFn.sub_multilinearExtension_le_sum_partialDeriv` and
   `IsPolymatroidFn.continuousGreedy_ode_approx`, together with explicit `Fin 2` witnesses.

## Main declarations

* `Optimization.multilinearExtension_add_single_sub_single`,
  `TauCeti.IsSubmodular.convexOn_multilinearExtension_swap`,
  `TauCeti.IsSubmodular.exists_card_eq_ge_multilinearExtension`,
  `IsPolymatroidFn.exists_card_le_ge_multilinearExtension`.
* `IsPolymatroidFn.sub_multilinearExtension_le_sum_partialDeriv`,
  `IsPolymatroidFn.continuousGreedy_ode_approx`.
* `Optimization.uniformCapOneRealFinTwo`, `Optimization.uniformCapOneRealFinTwo_apply`,
  `Optimization.isPolymatroidFn_uniformCapOneRealFinTwo`,
  `Optimization.multilinearExtension_uniformCapOneRealFinTwo`,
  `Optimization.multilinearPartialDeriv_uniformCapOneRealFinTwo`,
  `Optimization.multilinearSecondPartialDeriv_uniformCapOneRealFinTwo`,
  `Optimization.pipage_rounding_uniformCapOneRealFinTwo`.

## References

* Mohamad H. Kazma, Ahmad F. Taha, *Multilinear Extensions in Submodular Optimization for
  Optimal Sensor Scheduling in Nonlinear Networks*, arXiv:2408.03833 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open scoped BigOperators

/-! ### Swap-direction quadratic expansion -/

namespace Optimization

section SwapExpansion

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **Swap-direction quadratic expansion**: for `a ≠ b`, moving along
`Pi.single a 1 - Pi.single b 1` expands the multilinear extension as an exact quadratic
polynomial whose leading coefficient is `- multilinearSecondPartialDeriv f a b x`. -/
theorem multilinearExtension_add_single_sub_single (f : Finset E → ℝ) (x : E → ℝ)
    {a b : E} (hab : a ≠ b) (t : ℝ) :
    multilinearExtension f (x + t • (Pi.single a 1 - Pi.single b 1)) =
      multilinearExtension f x +
        t * (multilinearPartialDeriv f a x - multilinearPartialDeriv f b x) -
        t ^ 2 * multilinearSecondPartialDeriv f a b x := by
  have hvec : x + t • (Pi.single a 1 - Pi.single b 1) =
      Function.update (Function.update x b (x b - t)) a (x a + t) := by
    ext e
    by_cases hea : e = a
    · subst hea; simp [hab, sub_eq_add_neg]
    · by_cases heb : e = b
      · subst heb; simp [hea, sub_eq_add_neg]
      · simp [hea, heb]
  have hupd0 : Function.update (Function.update x b (x b - t)) a 0 =
      Function.update (Function.update x a 0) b (x b - t) :=
    Function.update_comm hab.symm _ _ x
  have h0 : multilinearExtension f (Function.update x a 0) =
      multilinearExtension f x - x a * multilinearPartialDeriv f a x := by
    have h := multilinearExtension_update_eq_affine f x a (x a)
    rw [Function.update_eq_self] at h
    linarith
  have hda : multilinearPartialDeriv f a (Function.update x b 0) =
      multilinearPartialDeriv f a x - x b * multilinearSecondPartialDeriv f a b x := by
    have h := multilinearPartialDeriv_update_eq_affine f hab x (x b)
    rw [Function.update_eq_self] at h
    linarith
  have hdb : multilinearPartialDeriv f b (Function.update x a 0) =
      multilinearPartialDeriv f b x - x a * multilinearSecondPartialDeriv f a b x := by
    have h := multilinearPartialDeriv_update_eq_affine f hab.symm x (x a)
    rw [Function.update_eq_self, multilinearSecondPartialDeriv_comm] at h
    linarith
  have hxb : multilinearExtension f (Function.update (Function.update x a 0) b 0) +
      x b * (multilinearPartialDeriv f b x - x a * multilinearSecondPartialDeriv f a b x) =
      multilinearExtension f x - x a * multilinearPartialDeriv f a x := by
    have h := multilinearExtension_update_eq_affine f (Function.update x a 0) b (x b)
    rw [← Function.update_of_ne hab.symm 0 x, Function.update_eq_self, h0, hdb,
      Function.update_of_ne hab.symm] at h
    linarith
  rw [hvec, multilinearExtension_update_eq_affine, hupd0,
    multilinearExtension_update_eq_affine (x := Function.update x a 0),
    multilinearPartialDeriv_update_eq_affine f hab, hda, hdb]
  have hring :
      (x b - t) * (multilinearPartialDeriv f b x - x a * multilinearSecondPartialDeriv f a b x) +
        (x a + t) * (multilinearPartialDeriv f a x - t * multilinearSecondPartialDeriv f a b x) =
      x b * (multilinearPartialDeriv f b x - x a * multilinearSecondPartialDeriv f a b x) +
        x a * multilinearPartialDeriv f a x +
        t * (multilinearPartialDeriv f a x - multilinearPartialDeriv f b x) -
        t ^ 2 * multilinearSecondPartialDeriv f a b x := by
    ring
  linarith

end SwapExpansion

end Optimization

/-! ### Convexity along swap directions and deterministic pipage rounding -/

namespace TauCeti.IsSubmodular

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **Swap-direction convexity (Calinescu–Chekuri–Pál–Vondrák, Lemma 3.2)**: for a submodular
function `f`, `x ∈ [0, 1]^E`, and `a ≠ b`, the restriction of `multilinearExtension f` along the
swap direction `Pi.single a 1 - Pi.single b 1` is convex on `ℝ`. -/
theorem convexOn_multilinearExtension_swap {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    {x : E → ℝ} (hx : ∀ e, x e ∈ Set.Icc 0 1) {a b : E} (hab : a ≠ b) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦
      Optimization.multilinearExtension f (x + t • (Pi.single a 1 - Pi.single b 1))) := by
  have hfun : (fun t : ℝ ↦
      Optimization.multilinearExtension f (x + t • (Pi.single a 1 - Pi.single b 1))) =
      fun t : ℝ ↦ Optimization.multilinearExtension f x +
        t * (Optimization.multilinearPartialDeriv f a x -
          Optimization.multilinearPartialDeriv f b x) +
        (-Optimization.multilinearSecondPartialDeriv f a b x) * t ^ 2 := by
    ext t
    rw [Optimization.multilinearExtension_add_single_sub_single f x hab t]
    ring
  rw [hfun]
  have hconst : ConvexOn ℝ Set.univ (fun _ : ℝ ↦ Optimization.multilinearExtension f x) :=
    convexOn_const _ convex_univ
  have hlin : ConvexOn ℝ Set.univ (fun t : ℝ ↦
      t * (Optimization.multilinearPartialDeriv f a x -
        Optimization.multilinearPartialDeriv f b x)) :=
    (LinearMap.mulRight ℝ (Optimization.multilinearPartialDeriv f a x -
      Optimization.multilinearPartialDeriv f b x)).convexOn convex_univ
  have hc_nonneg : 0 ≤ -Optimization.multilinearSecondPartialDeriv f a b x :=
    neg_nonneg.mpr (Optimization.multilinearSecondPartialDeriv_nonpos_of_isSubmodular hf hx hab)
  have hquad : ConvexOn ℝ Set.univ (fun t : ℝ ↦
      (-Optimization.multilinearSecondPartialDeriv f a b x) * t ^ 2) := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
    simp only [smul_eq_mul]
    set c : ℝ := -Optimization.multilinearSecondPartialDeriv f a b x
    have hsq : 0 ≤ c * c₁ * c₂ * (t₁ - t₂) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hc_nonneg hc₁) hc₂) (sq_nonneg _)
    have hid : c * (c₁ * t₁ + c₂ * t₂) ^ 2 + c * c₁ * c₂ * (t₁ - t₂) ^ 2 =
        c₁ * (c * t₁ ^ 2) + c₂ * (c * t₂ ^ 2) := by
      calc
        c * (c₁ * t₁ + c₂ * t₂) ^ 2 + c * c₁ * c₂ * (t₁ - t₂) ^ 2 =
            (c₁ + c₂) * (c₁ * (c * t₁ ^ 2) + c₂ * (c * t₂ ^ 2)) := by ring
        _ = 1 * (c₁ * (c * t₁ ^ 2) + c₂ * (c * t₂ ^ 2)) := by rw [hsum]
        _ = c₁ * (c * t₁ ^ 2) + c₂ * (c * t₂ ^ 2) := one_mul _
    linarith
  exact (hconst.add hlin).add hquad

private lemma convexOn_ge_endpoint {q : ℝ → ℝ} (hq : ConvexOn ℝ Set.univ q)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    q 0 ≤ q δ₁ ∨ q 0 ≤ q (-δ₂) := by
  by_contra hlt
  push Not at hlt
  have hsum : 0 < δ₁ + δ₂ := add_pos hδ₁ hδ₂
  have hw₁ : 0 ≤ δ₂ / (δ₁ + δ₂) := div_nonneg hδ₂.le hsum.le
  have hw₂ : 0 ≤ δ₁ / (δ₁ + δ₂) := div_nonneg hδ₁.le hsum.le
  have hwsum : δ₂ / (δ₁ + δ₂) + δ₁ / (δ₁ + δ₂) = 1 := by field_simp [hsum.ne']; ring
  have hcomb : δ₂ / (δ₁ + δ₂) * δ₁ + δ₁ / (δ₁ + δ₂) * (-δ₂) = 0 := by
    field_simp [hsum.ne']; ring
  have hconv := hq.2 (Set.mem_univ δ₁) (Set.mem_univ (-δ₂)) hw₁ hw₂ hwsum
  simp only [smul_eq_mul] at hconv
  rw [hcomb] at hconv
  have hlt1 : δ₂ / (δ₁ + δ₂) * q δ₁ < δ₂ / (δ₁ + δ₂) * q 0 :=
    mul_lt_mul_of_pos_left hlt.1 (div_pos hδ₂ hsum)
  have hlt2 : δ₁ / (δ₁ + δ₂) * q (-δ₂) < δ₁ / (δ₁ + δ₂) * q 0 :=
    mul_lt_mul_of_pos_left hlt.2 (div_pos hδ₁ hsum)
  have htot : δ₂ / (δ₁ + δ₂) * q δ₁ + δ₁ / (δ₁ + δ₂) * q (-δ₂) < q 0 := by
    calc
      δ₂ / (δ₁ + δ₂) * q δ₁ + δ₁ / (δ₁ + δ₂) * q (-δ₂) <
          δ₂ / (δ₁ + δ₂) * q 0 + δ₁ / (δ₁ + δ₂) * q 0 := add_lt_add hlt1 hlt2
      _ = (δ₂ / (δ₁ + δ₂) + δ₁ / (δ₁ + δ₂)) * q 0 := by ring
      _ = q 0 := by rw [hwsum, one_mul]
  linarith

private lemma exists_two_frac_of_sum_eq_nat {F : Type*} [Fintype F] {x : F → ℝ}
    (hx : ∀ e, x e ∈ Set.Icc 0 1) {r : ℕ} (hr : ∑ e : F, x e = (r : ℝ))
    {a : F} (ha0 : 0 < x a) (ha1 : x a < 1) :
    ∃ b : F, b ≠ a ∧ 0 < x b ∧ x b < 1 := by
  classical
  by_contra hno
  push Not at hno
  have hint : ∀ e : F, e ≠ a → ∃ k : ℤ, x e = (k : ℝ) := fun e hea ↦ by
    rcases eq_or_lt_of_le (hx e).1 with h0 | hpos
    · exact ⟨0, by simp [← h0]⟩
    · have hge := hno e hea hpos
      exact ⟨1, by simp [le_antisymm (hx e).2 hge]⟩
  choose k hk using hint
  let m : ℤ := ∑ e ∈ Finset.univ.erase a, if he : e = a then 0 else k e he
  have hsum_erase : ∑ e ∈ Finset.univ.erase a, x e = (m : ℝ) := by
    simp only [m, Int.cast_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hea : e ≠ a := (Finset.mem_erase.mp he).1
    rw [dite_eq_right fun h ↦ absurd h hea, hk e hea]
  have hsplit : ∑ e : F, x e = x a + ∑ e ∈ Finset.univ.erase a, x e :=
    (Finset.add_sum_erase Finset.univ x (Finset.mem_univ a)).symm
  have hxa_int : x a = (((r : ℤ) - m : ℤ) : ℝ) := by
    rw [Int.cast_sub, Int.cast_natCast]
    linarith
  have hpos_int : (0 : ℤ) < (r : ℤ) - m := by
    have : ((0 : ℤ) : ℝ) < (((r : ℤ) - m : ℤ) : ℝ) := by simpa [hxa_int] using ha0
    exact Int.cast_lt.mp this
  have hlt_int : (r : ℤ) - m < 1 := by
    have : (((r : ℤ) - m : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by simpa [hxa_int] using ha1
    exact Int.cast_lt.mp this
  omega

/-- **Deterministic Pipage Rounding**: for a submodular set function `f : Finset E → ℝ` and any
fractional vector `x ∈ [0, 1]^E` whose coordinates sum to an integer `r : ℕ`, there exists a
subset `S : Finset E` of cardinality `r` with `multilinearExtension f x ≤ f S`. -/
theorem exists_card_eq_ge_multilinearExtension {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    {x : E → ℝ} (hx : ∀ e, x e ∈ Set.Icc 0 1) {r : ℕ} (hr : ∑ e : E, x e = (r : ℝ)) :
    ∃ S : Finset E, S.card = r ∧ Optimization.multilinearExtension f x ≤ f S := by
  let fracSet : (E → ℝ) → Finset E := fun y ↦ Finset.univ.filter (fun e ↦ 0 < y e ∧ y e < 1)
  have hmain : ∀ n : ℕ, ∀ y : E → ℝ, (fracSet y).card ≤ n →
      (∀ e, y e ∈ Set.Icc 0 1) → ∑ e : E, y e = (r : ℝ) →
      ∃ S : Finset E, S.card = r ∧ Optimization.multilinearExtension f y ≤ f S := by
    intro n
    induction n with
    | zero =>
      intro y hcard hy hyr
      have hempty : fracSet y = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      have h01 : ∀ e : E, y e = 0 ∨ y e = 1 := fun e ↦ by
        have hnot : ¬ (0 < y e ∧ y e < 1) := by
          intro hmem
          have : e ∈ fracSet y := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hmem⟩
          rw [hempty] at this
          exact Finset.notMem_empty e this
        rcases eq_or_lt_of_le (hy e).1 with h0 | hpos
        · exact Or.inl h0.symm
        · exact Or.inr (le_antisymm (hy e).2 (not_lt.mp fun hlt ↦ hnot ⟨hpos, hlt⟩))
      let S : Finset E := Finset.univ.filter (fun e ↦ y e = 1)
      have hy_ind : y = fun e ↦ if e ∈ S then 1 else 0 := by
        ext e
        by_cases he : y e = 1
        · have : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩
          simp [this, he]
        · have : e ∉ S := fun hmem ↦ he (Finset.mem_filter.mp hmem).2
          simp [this, (h01 e).resolve_right he]
      have hcardS : (S.card : ℝ) = (r : ℝ) := by
        calc
          (S.card : ℝ) = ∑ e : E, (if e ∈ S then (1 : ℝ) else 0) := by simp
          _ = ∑ e : E, y e := by simp only [← hy_ind]
          _ = (r : ℝ) := hyr
      refine ⟨S, Nat.cast_injective hcardS, ?_⟩
      rw [hy_ind, Optimization.multilinearExtension_indicator]
    | succ n ih =>
      intro y hcard hy hyr
      by_cases hempty : fracSet y = ∅
      · exact ih y (by simp [hempty]) hy hyr
      · obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp hempty
        obtain ⟨ha0, ha1⟩ := (Finset.mem_filter.mp ha).2
        obtain ⟨b, hba, hb0, hb1⟩ := exists_two_frac_of_sum_eq_nat hy hyr ha0 ha1
        have hab : a ≠ b := hba.symm
        let δ₁ : ℝ := min (1 - y a) (y b)
        let δ₂ : ℝ := min (y a) (1 - y b)
        have hδ₁ : 0 < δ₁ := lt_min (sub_pos.mpr ha1) hb0
        have hδ₂ : 0 < δ₂ := lt_min ha0 (sub_pos.mpr hb1)
        let dir : E → ℝ := Pi.single a 1 - Pi.single b 1
        have hdir_a : dir a = 1 := by simp [dir, hab]
        have hdir_b : dir b = -1 := by simp [dir, hab.symm]
        have hbox : ∀ t : ℝ, -δ₂ ≤ t → t ≤ δ₁ → ∀ e, (y + t • dir) e ∈ Set.Icc 0 1 := by
          intro t ht_lo ht_hi e
          by_cases hea : e = a
          · subst hea
            simp only [Pi.add_apply, Pi.smul_apply, hdir_a, smul_eq_mul, mul_one, Set.mem_Icc]
            have hle1 : t ≤ 1 - y e := ht_hi.trans (min_le_left _ _)
            have hge0 : -y e ≤ t := (neg_le_neg (min_le_left _ _)).trans ht_lo
            exact ⟨by linarith, by linarith⟩
          · by_cases heb : e = b
            · subst heb
              simp only [Pi.add_apply, Pi.smul_apply, hdir_b, smul_eq_mul, mul_neg, mul_one,
                Set.mem_Icc]
              have hle1 : t ≤ y e := ht_hi.trans (min_le_right _ _)
              have hge0 : -(1 - y e) ≤ t := (neg_le_neg (min_le_right _ _)).trans ht_lo
              exact ⟨by linarith, by linarith⟩
            · simp [dir, hea, heb, hy e]
        have hsum_dir : ∀ t : ℝ, ∑ e : E, (y + t • dir) e = (r : ℝ) := fun t ↦ by
          simp only [dir, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Finset.sum_add_distrib,
            ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ,
            ↓reduceIte, sub_self, smul_zero, add_zero, hyr]
        have hsub_frac : ∀ t : ℝ, fracSet (y + t • dir) ⊆ fracSet y := by
          intro t e he
          simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          by_cases hea : e = a
          · subst hea; exact ⟨ha0, ha1⟩
          · by_cases heb : e = b
            · subst heb; exact ⟨hb0, hb1⟩
            · simpa [dir, hea, heb] using he
        have hconv := hf.convexOn_multilinearExtension_swap hy hab
        rcases convexOn_ge_endpoint hconv hδ₁ hδ₂ with hge₁ | hge₂
        · let y₁ : E → ℝ := y + δ₁ • dir
          have hnot_mem₁ : a ∉ fracSet y₁ ∨ b ∉ fracSet y₁ := by
            rcases min_cases (1 - y a) (y b) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · left
              simp only [fracSet, y₁, Pi.add_apply, Pi.smul_apply, hdir_a, smul_eq_mul, mul_one,
                Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [δ₁]
              rw [hmin]
              rintro ⟨_, hlt⟩
              linarith
            · right
              simp only [fracSet, y₁, Pi.add_apply, Pi.smul_apply, hdir_b, smul_eq_mul, mul_neg,
                mul_one, Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [δ₁]
              rw [hmin]
              rintro ⟨hgt, _⟩
              linarith
          have hlt_card : (fracSet y₁).card < (fracSet y).card := by
            refine Finset.card_lt_card ⟨hsub_frac δ₁, fun hsup ↦ ?_⟩
            rcases hnot_mem₁ with ha' | hb'
            · exact ha' (hsup ha)
            · exact hb' (hsup (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb0, hb1⟩))
          obtain ⟨S, hSr, hSf⟩ := ih y₁ (Nat.le_of_lt_succ (lt_of_lt_of_le hlt_card hcard))
            (hbox δ₁ (by linarith) le_rfl) (hsum_dir δ₁)
          refine ⟨S, hSr, ?_⟩
          have h0 : y + (0 : ℝ) • dir = y := by simp
          rw [h0] at hge₁
          exact hge₁.trans hSf
        · let y₂ : E → ℝ := y + (-δ₂) • dir
          have hnot_mem₂ : a ∉ fracSet y₂ ∨ b ∉ fracSet y₂ := by
            rcases min_cases (y a) (1 - y b) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · left
              simp only [fracSet, y₂, Pi.add_apply, Pi.smul_apply, hdir_a, smul_eq_mul, mul_one,
                Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [δ₂]
              rw [hmin]
              rintro ⟨hgt, _⟩
              linarith
            · right
              simp only [fracSet, y₂, Pi.add_apply, Pi.smul_apply, hdir_b, smul_eq_mul, mul_neg,
                mul_one, Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [δ₂]
              rw [hmin]
              rintro ⟨_, hlt⟩
              linarith
          have hlt_card : (fracSet y₂).card < (fracSet y).card := by
            refine Finset.card_lt_card ⟨hsub_frac (-δ₂), fun hsup ↦ ?_⟩
            rcases hnot_mem₂ with ha' | hb'
            · exact ha' (hsup ha)
            · exact hb' (hsup (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb0, hb1⟩))
          obtain ⟨S, hSr, hSf⟩ := ih y₂ (Nat.le_of_lt_succ (lt_of_lt_of_le hlt_card hcard))
            (hbox (-δ₂) le_rfl (by linarith)) (hsum_dir (-δ₂))
          refine ⟨S, hSr, ?_⟩
          have h0 : y + (0 : ℝ) • dir = y := by simp
          rw [h0] at hge₂
          exact hge₂.trans hSf
  exact hmain (fracSet x).card x le_rfl hx hr

end TauCeti.IsSubmodular

/-! ### Downward-closed rounding, gradient domination, and continuous greedy ODE -/

namespace IsPolymatroidFn

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **Uniform-matroid / cardinality-knapsack pipage rounding**: for a polymatroid rank function
`f : Finset E → ℝ` and `x ∈ [0, 1]^E` with `∑ e : E, x e ≤ (r : ℝ)`, there exists a subset
`S : Finset E` of cardinality at most `r` with `multilinearExtension f x ≤ f S`. -/
theorem exists_card_le_ge_multilinearExtension {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    {x : E → ℝ} (hx : ∀ e, x e ∈ Set.Icc 0 1) {r : ℕ} (hr : ∑ e : E, x e ≤ (r : ℝ)) :
    ∃ S : Finset E, S.card ≤ r ∧ Optimization.multilinearExtension f x ≤ f S := by
  let m : ℕ := min r (Fintype.card E)
  have hm_le_r : m ≤ r := Nat.min_le_left r (Fintype.card E)
  have hm_le_card : m ≤ Fintype.card E := Nat.min_le_right r (Fintype.card E)
  have hsum_le_card : ∑ e : E, x e ≤ (Fintype.card E : ℝ) := by
    calc
      ∑ e : E, x e ≤ ∑ _ : E, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ (hx e).2
      _ = (Fintype.card E : ℝ) := by simp
  have hsum_le_m : ∑ e : E, x e ≤ (m : ℝ) := by
    simp only [m, Nat.cast_min]
    exact le_min hr hsum_le_card
  let lessOne : (E → ℝ) → Finset E := fun y ↦ Finset.univ.filter (fun e ↦ y e < 1)
  have hraise : ∀ n : ℕ, ∀ y : E → ℝ, (lessOne y).card ≤ n →
      (∀ e, y e ∈ Set.Icc 0 1) → ∑ e : E, y e ≤ (m : ℝ) →
      ∃ z : E → ℝ, (∀ e, z e ∈ Set.Icc 0 1) ∧ ∑ e : E, z e = (m : ℝ) ∧
        Optimization.multilinearExtension f y ≤ Optimization.multilinearExtension f z := by
    intro n
    induction n with
    | zero =>
      intro y hcard hy hym
      have hempty : lessOne y = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      have hall1 : ∀ e : E, y e = 1 := fun e ↦ by
        have hnot : ¬ y e < 1 := by
          intro hlt
          have : e ∈ lessOne y := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hlt⟩
          rw [hempty] at this
          exact Finset.notMem_empty e this
        exact le_antisymm (hy e).2 (not_lt.mp hnot)
      have hsum_eq : ∑ e : E, y e = (Fintype.card E : ℝ) := by simp [hall1]
      have hcard_le_m : (Fintype.card E : ℝ) ≤ (m : ℝ) := hsum_eq ▸ hym
      have hm_le_card_r : (m : ℝ) ≤ (Fintype.card E : ℝ) := Nat.cast_le.mpr hm_le_card
      have hm_le_sum : (m : ℝ) ≤ ∑ e : E, y e := by linarith
      exact ⟨y, hy, le_antisymm hym hm_le_sum, le_rfl⟩
    | succ n ih =>
      intro y hcard hy hym
      rcases eq_or_lt_of_le hym with heq | hlt
      · exact ⟨y, hy, heq, le_rfl⟩
      · have hnot_all1 : ¬ ∀ e : E, y e = 1 := by
          intro hall
          have hsum_eq : ∑ e : E, y e = (Fintype.card E : ℝ) := by simp [hall]
          have : (m : ℝ) ≤ (Fintype.card E : ℝ) := Nat.cast_le.mpr hm_le_card
          linarith
        push Not at hnot_all1
        obtain ⟨a, ha_ne⟩ := hnot_all1
        have ha1 : y a < 1 := lt_of_le_of_ne (hy a).2 ha_ne
        let gap : ℝ := (m : ℝ) - ∑ e : E, y e
        have hgap : 0 < gap := sub_pos.mpr hlt
        let newVal : ℝ := min 1 (y a + gap)
        let y' : E → ℝ := Function.update y a newVal
        have hy' : ∀ e, y' e ∈ Set.Icc 0 1 := fun e ↦ by
          by_cases hea : e = a
          · subst hea
            simp only [y', Function.update_self, newVal, Set.mem_Icc]
            exact ⟨le_min zero_le_one (add_nonneg (hy e).1 hgap.le), min_le_left _ _⟩
          · simp [y', hea, hy e]
        have hya_le : y a ≤ newVal := le_min ha1.le (le_add_of_nonneg_right hgap.le)
        have hyle : y ≤ y' := fun e ↦ by
          by_cases hea : e = a
          · subst hea; simp [y', hya_le]
          · simp [y', hea]
        have hy'_sum : ∑ e : E, y' e ≤ (m : ℝ) := by
          have hsplit : ∑ e : E, y' e = newVal + ∑ e ∈ Finset.univ.erase a, y' e := by
            rw [← Finset.add_sum_erase Finset.univ y' (Finset.mem_univ a)]
            simp [y']
          have hsplit0 : ∑ e : E, y e = y a + ∑ e ∈ Finset.univ.erase a, y e :=
            (Finset.add_sum_erase Finset.univ y (Finset.mem_univ a)).symm
          have herase : ∑ e ∈ Finset.univ.erase a, y' e = ∑ e ∈ Finset.univ.erase a, y e :=
            Finset.sum_congr rfl fun e he ↦
              Function.update_of_ne (Finset.mem_erase.mp he).1 _ _
          have hnew_le : newVal ≤ y a + gap := min_le_right _ _
          linarith
        have hmono_ext : Optimization.multilinearExtension f y ≤
            Optimization.multilinearExtension f y' :=
          Optimization.multilinearExtension_monotone_of_monotone hf.monotone hy hy' hyle
        rcases eq_or_lt_of_le hy'_sum with hy'_eq | hy'_lt
        · exact ⟨y', hy', hy'_eq, hmono_ext⟩
        · have hnew_eq1 : newVal = 1 := by
            rcases min_cases 1 (y a + gap) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · exact hmin
            · exfalso
              have hsplit : ∑ e : E, y' e = newVal + ∑ e ∈ Finset.univ.erase a, y' e := by
                rw [← Finset.add_sum_erase Finset.univ y' (Finset.mem_univ a)]
                simp [y']
              have hsplit0 : ∑ e : E, y e = y a + ∑ e ∈ Finset.univ.erase a, y e :=
                (Finset.add_sum_erase Finset.univ y (Finset.mem_univ a)).symm
              have herase : ∑ e ∈ Finset.univ.erase a, y' e = ∑ e ∈ Finset.univ.erase a, y e :=
                Finset.sum_congr rfl fun e he ↦
                  Function.update_of_ne (Finset.mem_erase.mp he).1 _ _
              linarith
          have hlt_card : (lessOne y').card < (lessOne y).card := by
            refine Finset.card_lt_card ⟨fun e he ↦ ?_, fun hsup ↦ ?_⟩
            · simp only [lessOne, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
              exact lt_of_le_of_lt (hyle e) he
            · have ha_mem : a ∈ lessOne y := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha1⟩
              have ha_mem' := hsup ha_mem
              simp only [lessOne, y', Function.update_self, hnew_eq1, Finset.mem_filter,
                Finset.mem_univ, true_and, lt_self_iff_false] at ha_mem'
          obtain ⟨z, hz, hzm, hfz⟩ := ih y'
            (Nat.le_of_lt_succ (lt_of_lt_of_le hlt_card hcard)) hy' hy'_sum
          exact ⟨z, hz, hzm, hmono_ext.trans hfz⟩
  obtain ⟨z, hz, hzm, hfz⟩ := hraise (lessOne x).card x le_rfl hx hsum_le_m
  obtain ⟨S, hSm, hSf⟩ := hf.submodular.exists_card_eq_ge_multilinearExtension hz hzm
  exact ⟨S, hSm ▸ hm_le_r, hfz.trans hSf⟩

/-- **Gradient domination for polymatroid rank functions**: for `IsPolymatroidFn f`,
`x ∈ [0, 1]^E`, and any target subset `O : Finset E`,
`f O - multilinearExtension f x ≤ ∑ s ∈ O, multilinearPartialDeriv f s x`. -/
theorem sub_multilinearExtension_le_sum_partialDeriv {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    {x : E → ℝ} (hx : ∀ e, x e ∈ Set.Icc 0 1) (O : Finset E) :
    f O - Optimization.multilinearExtension f x ≤
      ∑ s ∈ O, Optimization.multilinearPartialDeriv f s x := by
  let indO : E → ℝ := fun e ↦ if e ∈ O then 1 else 0
  have hindO : ∀ e, indO e ∈ Set.Icc 0 1 := fun e ↦ by
    by_cases he : e ∈ O <;> simp [indO, he]
  let y : E → ℝ := fun e ↦ if e ∈ O then 1 else x e
  have hy : ∀ e, y e ∈ Set.Icc 0 1 := fun e ↦ by
    by_cases he : e ∈ O <;> simp [y, he, hx e]
  have hindO_le_y : indO ≤ y := fun e ↦ by
    by_cases he : e ∈ O <;> simp [indO, y, he, (hx e).1]
  have hfO_le : f O ≤ Optimization.multilinearExtension f y := by
    rw [← Optimization.multilinearExtension_indicator f O]
    exact Optimization.multilinearExtension_monotone_of_monotone hf.monotone hindO hy hindO_le_y
  have htel : ∀ S : Finset E, S ⊆ O →
      Optimization.multilinearExtension f (fun e ↦ if e ∈ S then 1 else x e) -
        Optimization.multilinearExtension f x ≤
        ∑ s ∈ S, Optimization.multilinearPartialDeriv f s x := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert s S' hs ih =>
      intro hsub
      let z : E → ℝ := fun e ↦ if e ∈ S' then 1 else x e
      have hz : ∀ e, z e ∈ Set.Icc 0 1 := fun e ↦ by
        by_cases he : e ∈ S' <;> simp [z, he, hx e]
      have hxz : x ≤ z := fun e ↦ by
        by_cases he : e ∈ S' <;> simp [z, he, (hx e).2]
      have hupd : (fun e ↦ if e ∈ insert s S' then 1 else x e) = Function.update z s 1 := by
        ext e; by_cases hes : e = s
        · subst hes; simp
        · simp [z, hes]
      have hzs : z s = x s := ite_eq_right_iff.mpr fun h ↦ absurd h hs
      have hdiff : Optimization.multilinearExtension f (Function.update z s 1) -
          Optimization.multilinearExtension f z =
          (1 - x s) * Optimization.multilinearPartialDeriv f s z := by
        have h1 := Optimization.multilinearExtension_update_eq_affine f z s 1
        have h0 := Optimization.multilinearExtension_update_eq_affine f z s (z s)
        rw [Function.update_eq_self, hzs] at h0
        linarith
      have h1_sub_le : (1 - x s) * Optimization.multilinearPartialDeriv f s z ≤
          Optimization.multilinearPartialDeriv f s z := by
        nlinarith [(hx s).1,
          Optimization.multilinearPartialDeriv_nonneg_of_monotone hf.monotone hz s]
      have hantitone :=
        Optimization.multilinearPartialDeriv_antitone_of_isSubmodular hf.submodular s hx hz hxz
      rw [Finset.sum_insert hs, hupd]
      linarith [ih ((Finset.subset_insert s S').trans hsub)]
  have hO := htel O (Finset.Subset.refl O)
  dsimp only [y] at hfO_le
  linarith

/-- **Continuous Greedy `(1 - 1/e)` Approximation Bound (Calinescu–Chekuri–Pál–Vondrák,
Theorem 3.1)**: for a polymatroid rank function `f : Finset E → ℝ`, a family `ℐ : Set (Finset E)`,
and any continuous trajectory `x : ℝ → E → ℝ` on `[0, 1]` starting at `x 0 = 0` inside `[0, 1]^E`
whose velocity on `(0, 1)` is the indicator of a greedily maximizing subset `I t`, the endpoint
`x 1` achieves `(1 - Real.exp (-1)) * (f O - f ∅) ≤ multilinearExtension f (x 1) - f ∅` for every
`O ∈ ℐ`. -/
theorem continuousGreedy_ode_approx {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    (ℐ : Set (Finset E)) {x : ℝ → E → ℝ} (hx_cont : ContinuousOn x (Set.Icc 0 1))
    (hx0 : x 0 = 0) (hx_box : ∀ t ∈ Set.Icc 0 1, ∀ e, x t e ∈ Set.Icc 0 1)
    {I : ℝ → Finset E}
    (hx_deriv : ∀ t ∈ Set.Ioo 0 1, HasDerivAt x (fun e ↦ if e ∈ I t then 1 else 0) t)
    (hgreedy : ∀ t ∈ Set.Ioo 0 1, ∀ O ∈ ℐ,
      ∑ s ∈ O, Optimization.multilinearPartialDeriv f s (x t) ≤
        ∑ s ∈ I t, Optimization.multilinearPartialDeriv f s (x t))
    {O : Finset E} (hO : O ∈ ℐ) :
    (1 - Real.exp (-1)) * (f O - f ∅) ≤ Optimization.multilinearExtension f (x 1) - f ∅ := by
  let F : (E → ℝ) → ℝ := Optimization.multilinearExtension f
  let g : ℝ → ℝ := fun t ↦ Real.exp t * (F (x t) - f O)
  have hF_cont : Continuous F := Optimization.continuous_multilinearExtension f
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    Real.continuous_exp.continuousOn.mul
      ((hF_cont.comp_continuousOn hx_cont).sub continuousOn_const)
  have hFt : ∀ t ∈ Set.Ioo 0 1, HasDerivAt (fun s ↦ F (x s))
      (∑ s ∈ I t, Optimization.multilinearPartialDeriv f s (x t)) t := by
    intro t ht
    have hcomp := (Optimization.hasFDerivAt_multilinearExtension f (x t)).comp_hasDerivAt t
      (hx_deriv t ht)
    have hval : (∑ e : E, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).smulRight
        (Optimization.multilinearPartialDeriv f e (x t)))
        (fun e ↦ if e ∈ I t then 1 else 0) =
        ∑ s ∈ I t, Optimization.multilinearPartialDeriv f s (x t) := by
      simp [sum_apply, ContinuousLinearMap.smulRight_apply, Finset.sum_ite_mem]
    rwa [hval] at hcomp
  have hg_deriv : ∀ t ∈ Set.Ioo 0 1, 0 ≤ deriv g t := by
    intro t ht
    have hgt : HasDerivAt g (Real.exp t * (F (x t) - f O) +
        Real.exp t * (∑ s ∈ I t, Optimization.multilinearPartialDeriv f s (x t))) t :=
      (Real.hasDerivAt_exp t).mul ((hFt t ht).sub_const (f O))
    rw [hgt.deriv]
    have hdom := hf.sub_multilinearExtension_le_sum_partialDeriv
      (hx_box t (Set.Ioo_subset_Icc_self ht)) O
    have hgr := hgreedy t ht O hO
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    nlinarith
  have hg_mono : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont ?_ ?_
    · rw [interior_Icc]
      intro t ht
      exact ((Real.hasDerivAt_exp t).mul
        ((hFt t ht).sub_const (f O))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact hg_deriv
  have h01 : g 0 ≤ g 1 := hg_mono (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hg0 : g 0 = f ∅ - f O := by
    simp [g, F, hx0, Optimization.multilinearExtension_zero_vec]
  have hg1 : g 1 = Real.exp 1 * (F (x 1) - f O) := rfl
  rw [hg0, hg1] at h01
  have hexp_neg_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hmul := mul_le_mul_of_nonneg_left h01 hexp_neg_pos.le
  have hexp_cancel : Real.exp (-1) * (Real.exp 1 * (F (x 1) - f O)) = F (x 1) - f O := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hexp_cancel] at hmul
  dsimp only [F] at hmul
  linarith [show (1 - Real.exp (-1)) * (f O - f ∅) =
    (f O - f ∅) + Real.exp (-1) * (f ∅ - f O) by ring]

end IsPolymatroidFn

/-! ### Explicit `Fin 2` computational and pipage-rounding witnesses -/

namespace Optimization

/-- Real-valued rank-one uniform cap function `S ↦ min (S.card : ℝ) 1` on `Finset (Fin 2)`. -/
@[expose] def uniformCapOneRealFinTwo (S : Finset (Fin 2)) : ℝ := min (S.card : ℝ) 1

/-- Pointwise evaluation of `uniformCapOneRealFinTwo`. -/
@[simp, grind =] theorem uniformCapOneRealFinTwo_apply (S : Finset (Fin 2)) :
    uniformCapOneRealFinTwo S = min (S.card : ℝ) 1 := rfl

/-- `uniformCapOneRealFinTwo` is a real-valued polymatroid rank function on `Fin 2`. -/
theorem isPolymatroidFn_uniformCapOneRealFinTwo : IsPolymatroidFn uniformCapOneRealFinTwo := by
  refine ⟨by norm_num [uniformCapOneRealFinTwo],
    fun _ _ hST ↦ min_le_min_right 1 (Nat.cast_le.mpr (Finset.card_le_card hST)), ?_⟩
  rw [TauCeti.isSubmodular_def]
  intro S T
  fin_cases S <;> fin_cases T <;> simp [uniformCapOneRealFinTwo]

/-- Explicit closed form `x 0 + x 1 - x 0 * x 1` of the multilinear extension of
`uniformCapOneRealFinTwo` on `Fin 2 → ℝ`. -/
theorem multilinearExtension_uniformCapOneRealFinTwo (x : Fin 2 → ℝ) :
    multilinearExtension uniformCapOneRealFinTwo x = x 0 + x 1 - x 0 * x 1 := by
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [multilinearExtension_eq_sum, huniv,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [uniformCapOneRealFinTwo_apply,
    show (∅ : Finset (Fin 2))ᶜ = {0, 1} by decide,
    show ({0} : Finset (Fin 2))ᶜ = {1} by decide,
    show ({1} : Finset (Fin 2))ᶜ = {0} by decide,
    show ({0, 1} : Finset (Fin 2))ᶜ = ∅ by decide]
  ring

/-- Explicit first partial derivatives of the multilinear extension of `uniformCapOneRealFinTwo`. -/
theorem multilinearPartialDeriv_uniformCapOneRealFinTwo (x : Fin 2 → ℝ) :
    multilinearPartialDeriv uniformCapOneRealFinTwo 0 x = 1 - x 1 ∧
      multilinearPartialDeriv uniformCapOneRealFinTwo 1 x = 1 - x 0 := by
  constructor
  · rw [multilinearPartialDeriv_eq_update_sub,
      multilinearExtension_uniformCapOneRealFinTwo, multilinearExtension_uniformCapOneRealFinTwo]
    simp
  · rw [multilinearPartialDeriv_eq_update_sub,
      multilinearExtension_uniformCapOneRealFinTwo, multilinearExtension_uniformCapOneRealFinTwo]
    simp

/-- Explicit off-diagonal second partial derivative `-1` of the multilinear extension of
`uniformCapOneRealFinTwo`, witnessing strict submodular concavity in swap directions. -/
theorem multilinearSecondPartialDeriv_uniformCapOneRealFinTwo (x : Fin 2 → ℝ) :
    multilinearSecondPartialDeriv uniformCapOneRealFinTwo 0 1 x = -1 := by
  simp [multilinearSecondPartialDeriv_def, uniformCapOneRealFinTwo_apply,
    show (Finset.univ.filter (fun T : Finset (Fin 2) ↦ (0 : Fin 2) ∉ T ∧ (1 : Fin 2) ∉ T)) =
      {∅} by decide,
    show ((Finset.univ.erase (0 : Fin 2)).erase 1) \ ∅ = ∅ by decide]

/-- Concrete pipage-rounding witness on `Fin 2`: for `x = ![1/2, 1/2]` with `x 0 + x 1 = 1`,
`multilinearExtension uniformCapOneRealFinTwo x = 3/4 < 1 = uniformCapOneRealFinTwo {0}`. -/
theorem pipage_rounding_uniformCapOneRealFinTwo :
    ∃ S : Finset (Fin 2), S.card = 1 ∧
      multilinearExtension uniformCapOneRealFinTwo (![1 / 2, 1 / 2] : Fin 2 → ℝ) ≤
        uniformCapOneRealFinTwo S :=
  ⟨{0}, by decide, by
    rw [multilinearExtension_uniformCapOneRealFinTwo]
    norm_num [uniformCapOneRealFinTwo_apply]⟩

end Optimization
