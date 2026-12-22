/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Analytic.Complexification.Weierstrass
public import TauCeti.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Analytic.SingularDirection

/-!
# Real-Analytic Łojasiewicz Distance and Comparison Inequalities

This module establishes the real-analytic Łojasiewicz inequalities via Hankel power-sum
determinants and real Weierstrass preparation:

1. **Power sums and Hankel determinants** of monic real polynomials `monicOfCoeff c`, together
   with Newton's identities and the exact Vandermonde factorization controlling the number of
   distinct complex roots and the distance to non-real roots.
2. **Real-analytic Łojasiewicz distance inequality** (`exists_lojasiewicz_dist_bound_pi`) on
   `Fin n → ℝ`, proved by elementary double induction on the dimension `n` and the number of
   distinct complex roots `r`.
3. **Real-analytic Łojasiewicz comparison inequality** (`exists_lojasiewicz_comparison`) and
   isolated-zero corollary (`exists_lojasiewicz_zero_at_origin`) on any finite-dimensional real
   normed space `E`.
-/

public section

open Filter Metric Polynomial Set Topology
open scoped Matrix

namespace Complex

/-! ### Section 1: Newton Power Sums and Hankel Matrices -/

/-- Recursive power sums `s_k(c)` of a monic polynomial `X ^ d + ∑ i : Fin d, c i * X ^ i`
defined by Newton's identities. -/
noncomputable def powerSum (d : ℕ) : ℕ → (Fin d → ℝ) → ℝ
  | 0, _ => (d : ℝ)
  | k + 1, c =>
      -(if h : k + 1 ≤ d then ((k + 1 : ℕ) : ℝ) * c ⟨d - (k + 1), by omega⟩ else 0)
      - ∑ m ∈ Finset.range (min k d),
          (if hm : m + 1 ≤ d then c ⟨d - (m + 1), by omega⟩ else 0) * powerSum d (k - m) c
termination_by k => k
decreasing_by
  omega

/-- Each power sum `x ↦ powerSum d k (fun i ↦ c i x)` is real-analytic whenever the
coefficients `c i` are real-analytic. -/
theorem analyticAt_powerSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {d : ℕ} {c : Fin d → E → ℝ} (hc : ∀ i, AnalyticAt ℝ (c i) x₀) :
    ∀ k : ℕ, AnalyticAt ℝ (fun x ↦ powerSum d k (fun i ↦ c i x)) x₀ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      simp only [powerSum]
      exact analyticAt_const
    | succ k =>
      have heq : (fun x ↦ powerSum d (k + 1) (fun i ↦ c i x)) =
          fun x ↦
            -(if h : k + 1 ≤ d then ((k + 1 : ℕ) : ℝ) * c ⟨d - (k + 1), by omega⟩ x else 0)
            - ∑ m ∈ Finset.range (min k d),
                (if hm : m + 1 ≤ d then c ⟨d - (m + 1), by omega⟩ x else 0) *
                  powerSum d (k - m) (fun i ↦ c i x) := by
        funext x
        rw [powerSum]
      rw [heq]
      have h1 : AnalyticAt ℝ (fun x ↦
          -(if h : k + 1 ≤ d then ((k + 1 : ℕ) : ℝ) * c ⟨d - (k + 1), by omega⟩ x else 0)) x₀ := by
        split_ifs with h
        · exact (analyticAt_const.mul (hc _)).neg
        · exact analyticAt_const
      have h2 : AnalyticAt ℝ (fun x ↦ ∑ m ∈ Finset.range (min k d),
          (if hm : m + 1 ≤ d then c ⟨d - (m + 1), by omega⟩ x else 0) *
            powerSum d (k - m) (fun i ↦ c i x)) x₀ := by
        refine Finset.analyticAt_fun_sum _ fun m hm ↦ ?_
        have hlt : k - m < k + 1 := by omega
        have hterm : AnalyticAt ℝ
            (fun x ↦ if hm' : m + 1 ≤ d then c ⟨d - (m + 1), by omega⟩ x else 0) x₀ := by
          split_ifs with hm'
          · exact hc _
          · exact analyticAt_const
        exact hterm.mul (ih (k - m) hlt)
      exact h1.sub h2

/-- Newton's identity for a split monic complex polynomial `P(R) = ∏_{r ∈ R} (X - C r)`:
for every `k ≥ 1`,
`∑ m < min k (d + 1), coeff(d - m) * s_{k - m} + (if k ≤ d then k * coeff(d - k) else 0) = 0`. -/
private theorem newton_identity_multiset (R : Multiset ℂ) :
    ∀ k : ℕ, 1 ≤ k →
      let P : ℂ[X] := (R.map fun r ↦ X - C r).prod
      let d : ℕ := R.card
      (∑ m ∈ Finset.range (min k (d + 1)),
          P.coeff (d - m) * (R.map fun r ↦ r ^ (k - m)).sum) +
        (if k ≤ d then (k : ℂ) * P.coeff (d - k) else 0) = 0 := by
  have hswap : ∀ (N : ℕ) (T : Multiset ℂ) (g : ℕ → ℂ → ℂ),
      ∑ m ∈ Finset.range N, (T.map fun r ↦ g m r).sum =
        (T.map fun r ↦ ∑ m ∈ Finset.range N, g m r).sum := by
    intro N T g
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a T ih => simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]
  -- Helper: the high-degree case `d < k` follows immediately from `P.eval r = 0`.
  have hgt : ∀ (S : Multiset ℂ) (k : ℕ), S.card < k →
      let P : ℂ[X] := (S.map fun r ↦ X - C r).prod
      let d : ℕ := S.card
      ∑ m ∈ Finset.range (d + 1), P.coeff (d - m) * (S.map fun r ↦ r ^ (k - m)).sum = 0 := by
    intro S k hk P d
    have hdeg : P.natDegree = d := by
      have h1 : P.natDegree = (S.map fun r : ℂ ↦ (X - C r : ℂ[X]).natDegree).sum :=
        (Polynomial.natDegree_multiset_prod_of_monic _ fun p hp ↦ by
          rcases Multiset.mem_map.mp hp with ⟨r, -, rfl⟩
          exact Polynomial.monic_X_sub_C (R := ℂ) r).trans (by rw [Multiset.map_map]; rfl)
      simpa [Polynomial.natDegree_X_sub_C, d] using h1
    have heval : ∀ r ∈ S, ∑ m ∈ Finset.range (d + 1), P.coeff (d - m) * r ^ (k - m) = 0 := by
      intro r hr
      have hroot : P.eval r = 0 := by
        rw [Polynomial.eval_multiset_prod]
        exact Multiset.prod_eq_zero (Multiset.mem_map.mpr
          ⟨X - C r, Multiset.mem_map.mpr ⟨r, hr, rfl⟩, by simp⟩)
      have hsum : ∑ m ∈ Finset.range (d + 1), P.coeff (d - m) * r ^ (k - m) =
          r ^ (k - d) * P.eval r := by
        rw [Polynomial.eval_eq_sum_range, hdeg, Finset.mul_sum]
        have href := Finset.sum_range_reflect (fun m ↦ r ^ (k - d) * (P.coeff m * r ^ m)) (d + 1)
        simp only [Nat.add_sub_cancel] at href
        rw [← href]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hexp : k - m = (k - d) + (d - m) := by omega
        rw [hexp, pow_add]
        ring
      rw [hsum, hroot, mul_zero]
    calc ∑ m ∈ Finset.range (d + 1), P.coeff (d - m) * (S.map fun r ↦ r ^ (k - m)).sum
        = ∑ m ∈ Finset.range (d + 1), (S.map fun r ↦ P.coeff (d - m) * r ^ (k - m)).sum := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← Multiset.sum_map_mul_left]
      _ = (S.map fun r ↦ ∑ m ∈ Finset.range (d + 1), P.coeff (d - m) * r ^ (k - m)).sum :=
          hswap (d + 1) S (fun m r ↦ P.coeff (d - m) * r ^ (k - m))
      _ = (S.map fun _ ↦ (0 : ℂ)).sum := by
          congr 1
          exact Multiset.map_congr rfl fun r hr ↦ heval r hr
      _ = 0 := by simp
  induction R using Multiset.induction_on with
  | empty =>
    intro k hk
    simp [Nat.not_le.mpr hk]
  | cons z R ih =>
    intro k hk
    dsimp only
    by_cases hkd : (z ::ₘ R).card < k
    · have hmin : min k ((z ::ₘ R).card + 1) = (z ::ₘ R).card + 1 := by omega
      have hnotle : ¬ k ≤ (z ::ₘ R).card := by omega
      rw [hmin]
      simp only [hnotle, ↓reduceIte, add_zero]
      exact hgt (z ::ₘ R) k hkd
    · push Not at hkd
      set P : ℂ[X] := (R.map fun r ↦ X - C r).prod
      set d : ℕ := R.card
      have hcard : (z ::ₘ R).card = d + 1 := Multiset.card_cons z R
      have hP' : ((z ::ₘ R).map fun r ↦ X - C r).prod = (X - C z) * P := by
        simp [P]
      have hP_deg : P.natDegree = d := by
        have h1 : P.natDegree = (R.map fun r : ℂ ↦ (X - C r : ℂ[X]).natDegree).sum :=
          (Polynomial.natDegree_multiset_prod_of_monic _ fun p hp ↦ by
            rcases Multiset.mem_map.mp hp with ⟨r, -, rfl⟩
            exact Polynomial.monic_X_sub_C (R := ℂ) r).trans (by rw [Multiset.map_map]; rfl)
        simpa [Polynomial.natDegree_X_sub_C, d] using h1
      have hcoeff : ∀ j : ℕ, ((X - C z) * P).coeff j =
          (if j = 0 then 0 else P.coeff (j - 1)) - z * P.coeff j := by
        intro j
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        cases j with
        | zero => simp
        | succ j' => simp [Polynomial.coeff_X_mul]
      have hmin : min k (d + 1 + 1) = k := by omega
      have hkd' : k ≤ d + 1 := by omega
      rw [hcard, hP', hmin]
      simp only [hkd', ↓reduceIte]
      have hS' : ∀ t : ℕ, ((z ::ₘ R).map fun r ↦ r ^ t).sum =
          z ^ t + (R.map fun r ↦ r ^ t).sum := fun t ↦ by
        simp
      have hsum_split :
          ∑ m ∈ Finset.range k,
            ((X - C z) * P).coeff (d + 1 - m) * ((z ::ₘ R).map fun r ↦ r ^ (k - m)).sum =
          (∑ m ∈ Finset.range k, P.coeff (d - m) * (R.map fun r ↦ r ^ (k - m)).sum)
          - z * (∑ m ∈ Finset.range k, P.coeff (d + 1 - m) * (R.map fun r ↦ r ^ (k - m)).sum)
          + (∑ m ∈ Finset.range k, P.coeff (d - m) * z ^ (k - m))
          - (∑ m ∈ Finset.range k, P.coeff (d + 1 - m) * z ^ (k + 1 - m)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmk : m < k := Finset.mem_range.mp hm
        have hpos : d + 1 - m ≠ 0 := by omega
        have hsub : d + 1 - m - 1 = d - m := by omega
        rw [hcoeff]
        simp only [hpos, ↓reduceIte, hsub, hS']
        have hpow : z * z ^ (k - m) = z ^ (k + 1 - m) := by
          have hexp : k + 1 - m = (k - m) + 1 := by omega
          rw [hexp, pow_succ']
        linear_combination -(P.coeff (d + 1 - m)) * hpow
      have hP_top : P.coeff (d + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have htele : (∑ m ∈ Finset.range k, P.coeff (d - m) * z ^ (k - m)) -
          (∑ m ∈ Finset.range k, P.coeff (d + 1 - m) * z ^ (k + 1 - m)) =
          P.coeff (d + 1 - k) * z := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.sub_zero, hP_top, zero_mul, add_zero]
        have heq_sums : ∑ m ∈ Finset.range k', P.coeff (d - m) * z ^ (k' + 1 - m) =
            ∑ m ∈ Finset.range k', P.coeff (d + 1 - (m + 1)) * z ^ (k' + 1 + 1 - (m + 1)) := by
          refine Finset.sum_congr rfl fun m _ ↦ by
            have h1 : d + 1 - (m + 1) = d - m := by omega
            have h2 : k' + 1 + 1 - (m + 1) = k' + 1 - m := by omega
            rw [h1, h2]
        rw [heq_sums]
        have h1 : d - k' = d + 1 - (k' + 1) := by omega
        have h2 : k' + 1 - k' = 1 := by omega
        rw [h1, h2, pow_one]
        ring
      have hshift : ∑ m ∈ Finset.range k,
            P.coeff (d + 1 - m) * (R.map fun r ↦ r ^ (k - m)).sum =
          ∑ m ∈ Finset.range (k - 1),
            P.coeff (d - m) * (R.map fun r ↦ r ^ (k - 1 - m)).sum := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, hP_top, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun m _ ↦ by
          have h1 : d + 1 - (m + 1) = d - m := by omega
          have h2 : k'.succ - (m + 1) = k'.succ - 1 - m := by omega
          rw [h1, h2]
      have hterm1 : (∑ m ∈ Finset.range k, P.coeff (d - m) * (R.map fun r ↦ r ^ (k - m)).sum) +
          (k : ℂ) * (if d + 1 - k = 0 then 0 else P.coeff (d + 1 - k - 1)) = 0 := by
        by_cases hkle : k ≤ d
        · have hne : d + 1 - k ≠ 0 := by omega
          have hsub : d + 1 - k - 1 = d - k := by omega
          simp only [hne, ↓reduceIte, hsub]
          have hih := ih k hk
          dsimp only at hih
          have hm1 : min k (d + 1) = k := by omega
          rw [hm1] at hih
          simpa only [hkle, ↓reduceIte] using hih
        · have hkeq : k = d + 1 := by omega
          rw [hkeq, Nat.sub_self]
          simp only [↓reduceIte, mul_zero, add_zero]
          exact hgt R (d + 1) (by omega)
      have hterm2 : (∑ m ∈ Finset.range (k - 1),
            P.coeff (d - m) * (R.map fun r ↦ r ^ (k - 1 - m)).sum) +
          ((k - 1 : ℕ) : ℂ) * P.coeff (d + 1 - k) = 0 := by
        by_cases hk1 : k = 1
        · subst hk1
          simp
        · have hk1' : 1 ≤ k - 1 := by omega
          have hih := ih (k - 1) hk1'
          dsimp only at hih
          have hle1 : k - 1 ≤ d := by omega
          have hm1 : min (k - 1) (d + 1) = k - 1 := by omega
          have hsub1 : d - (k - 1) = d + 1 - k := by omega
          rw [hm1, hsub1] at hih
          simpa only [hle1, ↓reduceIte] using hih
      have hkcast : ((k - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by
        have h1 : k - 1 + 1 = k := by omega
        exact_mod_cast h1
      have hcoeff_k := hcoeff (d + 1 - k)
      linear_combination hsum_split + htele - z * hshift + (k : ℂ) * hcoeff_k +
        hterm1 - z * hterm2 + z * P.coeff (d + 1 - k) * hkcast

/-- Root count and splitting identity for `monicOfCoeff c` mapped into `ℂ[X]`. -/
private theorem roots_spec_monicOfCoeff {d : ℕ} (c : Fin d → ℝ) :
    let P : ℂ[X] := (TauCeti.Polynomial.monicOfCoeff c).map (algebraMap ℝ ℂ)
    P.Monic ∧ P.natDegree = d ∧ P.roots.card = d ∧ (P.roots.map fun r ↦ X - C r).prod = P := by
  intro P
  have hM : P.Monic := (TauCeti.Polynomial.monic_monicOfCoeff c).map (algebraMap ℝ ℂ)
  have hdeg : P.natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      TauCeti.Polynomial.natDegree_monicOfCoeff]
  have hcard : P.roots.card = d := by rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hprod : (P.roots.map fun r ↦ X - C r).prod = P :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hM (by rw [hcard, hdeg])
  exact ⟨hM, hdeg, hcard, hprod⟩

/-- Complex roots of a real monic polynomial `monicOfCoeff c` are closed under conjugation. -/
private theorem conj_mem_roots_monicOfCoeff {d : ℕ} {c : Fin d → ℝ} {ζ : ℂ}
    (hζ : ζ ∈ ((TauCeti.Polynomial.monicOfCoeff c).map (algebraMap ℝ ℂ)).roots) :
    star ζ ∈ ((TauCeti.Polynomial.monicOfCoeff c).map (algebraMap ℝ ℂ)).roots := by
  set P : ℂ[X] := (TauCeti.Polynomial.monicOfCoeff c).map (algebraMap ℝ ℂ)
  have hM : P.Monic := (roots_spec_monicOfCoeff c).1
  rw [Polynomial.mem_roots hM.ne_zero, Polynomial.IsRoot.def]
  have h0 : P.eval ζ = 0 := (Polynomial.mem_roots hM.ne_zero).mp hζ
  have hstar : star (P.eval ζ) = P.eval (star ζ) := by
    simp only [P, TauCeti.Polynomial.map_monicOfCoeff, TauCeti.Polynomial.star_eval_monicOfCoeff]
    congr 1; ext i; simp
  rw [← hstar, h0, star_zero]

/-- If `ζ₀` minimizes `‖(t : ℂ) - z‖` over complex roots of `monicOfCoeff c`, then
`‖(t : ℂ) - ζ₀‖ ^ d ≤ |(monicOfCoeff c).eval t|`. -/
private theorem min_root_dist_pow_le_abs_eval_monicOfCoeff {d : ℕ} {c : Fin d → ℝ} (t : ℝ)
    {ζ₀ : ℂ} (hζ₀_min : ∀ z ∈ ((TauCeti.Polynomial.monicOfCoeff c).map (algebraMap ℝ ℂ)).roots,
      ‖(t : ℂ) - ζ₀‖ ≤ ‖(t : ℂ) - z‖) :
    ‖(t : ℂ) - ζ₀‖ ^ d ≤ |(TauCeti.Polynomial.monicOfCoeff c).eval t| := by
  let P : ℂ[X] := (TauCeti.Polynomial.monicOfCoeff c).map (algebraMap ℝ ℂ)
  obtain ⟨_, _, hcard, hprod⟩ := roots_spec_monicOfCoeff c
  change P.roots.card = d at hcard
  change (P.roots.map fun r ↦ X - C r).prod = P at hprod
  have heval_c : P.eval (t : ℂ) = (((TauCeti.Polynomial.monicOfCoeff c).eval t : ℝ) : ℂ) := by
    simp [P, TauCeti.Polynomial.map_monicOfCoeff, TauCeti.Polynomial.eval_monicOfCoeff]
  have heval : |(TauCeti.Polynomial.monicOfCoeff c).eval t| =
      (P.roots.map fun z ↦ ‖(t : ℂ) - z‖).prod := by
    calc |(TauCeti.Polynomial.monicOfCoeff c).eval t|
        = ‖(((TauCeti.Polynomial.monicOfCoeff c).eval t : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖P.eval (t : ℂ)‖ := by rw [heval_c]
      _ = ‖(P.roots.map fun z ↦ (t : ℂ) - z).prod‖ := by
            conv_lhs => rw [← hprod]
            rw [Polynomial.eval_multiset_prod, Multiset.map_map]
            congr 2
            exact Multiset.map_congr rfl fun z _ ↦ by simp [Function.comp_apply]
      _ = (P.roots.map fun z ↦ ‖(t : ℂ) - z‖).prod := Multiset.norm_prod_map _ _
  rw [heval]
  have hle_prod : ∀ T : Multiset ℂ,
      (∀ z ∈ T, ‖(t : ℂ) - ζ₀‖ ≤ ‖(t : ℂ) - z‖) →
      (T.map fun _ ↦ ‖(t : ℂ) - ζ₀‖).prod ≤ (T.map fun z ↦ ‖(t : ℂ) - z‖).prod := by
    intro T
    induction T using Multiset.induction_on with
    | empty => intro _; simp
    | cons w T ih =>
      intro hmin
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact mul_le_mul (hmin w (Multiset.mem_cons_self w T))
        (ih fun z hz ↦ hmin z (Multiset.mem_cons_of_mem hz))
        (Multiset.prod_nonneg fun x hx ↦ by
          rcases Multiset.mem_map.mp hx with ⟨_, -, rfl⟩; exact norm_nonneg _)
        (norm_nonneg _)
  simpa [hcard] using hle_prod P.roots hζ₀_min

/-- For any real monic polynomial `monicOfCoeff c`, `powerSum d k c` cast to `ℂ` equals the
`k`-th power sum of its complex root multiset. -/
theorem powerSum_eq_sum_roots (d : ℕ) (c : Fin d → ℝ) :
    let P : ℂ[X] := (TauCeti.Polynomial.monicOfCoeff c).map (algebraMap ℝ ℂ)
    ∀ k : ℕ, ((powerSum d k c : ℝ) : ℂ) = (P.roots.map fun r ↦ r ^ k).sum := by
  intro P
  obtain ⟨hP_monic, hP_deg, hroots_card, hP_prod⟩ := roots_spec_monicOfCoeff c
  change P.Monic at hP_monic
  change P.natDegree = d at hP_deg
  change P.roots.card = d at hroots_card
  change (P.roots.map fun r ↦ X - C r).prod = P at hP_prod
  have hP_coeff : ∀ i : Fin d, P.coeff (i : ℕ) = (c i : ℂ) := fun i ↦ by
    simp [P, TauCeti.Polynomial.coeff_monicOfCoeff]
  have hP_lead : P.coeff d = 1 := by
    rw [← hP_deg]; exact hP_monic.coeff_natDegree
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      simp [powerSum, hroots_card]
    | succ k =>
      have hnewt := newton_identity_multiset P.roots (k + 1) (Nat.succ_pos k)
      dsimp only at hnewt
      rw [hP_prod, hroots_card] at hnewt
      have hmin : min (k + 1) (d + 1) = min k d + 1 := by omega
      rw [hmin, Finset.sum_range_succ'] at hnewt
      simp only [Nat.sub_zero, hP_lead, one_mul] at hnewt
      rw [powerSum, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_sum]
      have hsum_eq : ∑ m ∈ Finset.range (min k d),
          (((if hm : m + 1 ≤ d then c ⟨d - (m + 1), by omega⟩ else 0) *
            powerSum d (k - m) c : ℝ) : ℂ) =
          ∑ m ∈ Finset.range (min k d),
            P.coeff (d - (m + 1)) * (P.roots.map fun r ↦ r ^ (k + 1 - (m + 1))).sum := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmd : m + 1 ≤ d := by
          have := Finset.mem_range.mp hm
          omega
        rw [Complex.ofReal_mul]
        simp only [hmd, ↓reduceDIte]
        rw [← hP_coeff ⟨d - (m + 1), by omega⟩, ih (k - m) (by omega)]
        have hsub : k + 1 - (m + 1) = k - m := by omega
        rw [hsub]
      rw [hsum_eq]
      have hite_eq :
          ((if h : k + 1 ≤ d then ((k + 1 : ℕ) : ℝ) * c ⟨d - (k + 1), by omega⟩ else 0 : ℝ) : ℂ) =
          (if k + 1 ≤ d then ((k + 1 : ℕ) : ℂ) * P.coeff (d - (k + 1)) else 0) := by
        split_ifs with h
        · rw [Complex.ofReal_mul, Complex.ofReal_natCast, ← hP_coeff ⟨d - (k + 1), by omega⟩]
        · exact Complex.ofReal_zero
      rw [hite_eq]
      linear_combination -hnewt

/-- The `m × m` Hankel power-sum matrix `H_m(c)_{i, j} = s_{i + j}(c)`. -/
@[expose] noncomputable def hankelMatrix (d m : ℕ) (c : Fin d → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ powerSum d (i.val + j.val) c

/-- Entrywise unfolding of `Complex.hankelMatrix`. -/
@[simp] theorem hankelMatrix_apply (d m : ℕ) (c : Fin d → ℝ) (i j : Fin m) :
    hankelMatrix d m c i j = powerSum d (i.val + j.val) c := rfl

/-- Determinant of the `m × m` Hankel power-sum matrix `H_m(c)`. -/
@[expose] noncomputable def hankelDet (d m : ℕ) (c : Fin d → ℝ) : ℝ :=
  (hankelMatrix d m c).det

/-- Unfolding of `Complex.hankelDet`. -/
@[simp] theorem hankelDet_eq (d m : ℕ) (c : Fin d → ℝ) :
    hankelDet d m c = (hankelMatrix d m c).det := rfl

/-- The Hankel determinant `x ↦ hankelDet d m (fun i ↦ c i x)` is real-analytic whenever the
coefficients `c i` are real-analytic. -/
theorem analyticAt_hankelDet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {d m : ℕ} {c : Fin d → E → ℝ} (hc : ∀ i, AnalyticAt ℝ (c i) x₀) :
    AnalyticAt ℝ (fun x ↦ hankelDet d m (fun i ↦ c i x)) x₀ := by
  have heq : (fun x ↦ hankelDet d m (fun i ↦ c i x)) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, powerSum d ((σ i).val + i.val) (fun j ↦ c j x) := by
    funext x
    simp [hankelDet, hankelMatrix, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine Finset.analyticAt_fun_sum _ fun σ _ ↦ analyticAt_const.mul ?_
  exact Finset.analyticAt_fun_prod _ fun i _ ↦ analyticAt_powerSum hc _

/-- Complex factorization of the `m × m` Hankel matrix via the distinct complex roots `ζ` with
multiplicities `μ`. -/
private theorem hankelMatrix_map_eq_mul {d m : ℕ} (c : Fin d → ℝ) :
    let P : ℂ[X] := (TauCeti.Polynomial.monicOfCoeff c).map (algebraMap ℝ ℂ)
    let S : Finset ℂ := P.roots.toFinset
    let r : ℕ := S.card
    let e : Fin r ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let ζ : Fin r → ℂ := fun a ↦ (e a : ℂ)
    let μ : Fin r → ℕ := fun a ↦ P.roots.count (ζ a)
    (hankelMatrix d m c).map (algebraMap ℝ ℂ) =
      (Matrix.of fun (i : Fin m) (a : Fin r) ↦ (ζ a) ^ i.val) *
      (Matrix.of fun (a : Fin r) (j : Fin m) ↦ (μ a : ℂ) * (ζ a) ^ j.val) := by
  intro P S r e ζ μ
  ext i j
  simp only [Matrix.map_apply, hankelMatrix, Matrix.of_apply, Matrix.mul_apply]
  change ((powerSum d (i.val + j.val) c : ℝ) : ℂ) = _
  rw [powerSum_eq_sum_roots d c (i.val + j.val)]
  have hcount : ∀ (k : ℕ) (T : Multiset ℂ), (T.map fun z ↦ z ^ k).sum =
      ∑ z ∈ T.toFinset, (T.count z : ℂ) * z ^ k := by
    intro k T
    induction T using Multiset.induction_on with
    | empty => simp
    | cons w T ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.toFinset_cons]
      by_cases hw : w ∈ T.toFinset
      · rw [Finset.insert_eq_of_mem hw, ih]
        rw [← Finset.add_sum_erase _ _ hw, ← Finset.add_sum_erase _ _ hw]
        have h1 : (w ::ₘ T).count w = T.count w + 1 := Multiset.count_cons_self w T
        have h2 : ∀ x ∈ T.toFinset.erase w, (w ::ₘ T).count x = T.count x := fun x hx ↦
          Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx) T
        have hsum_er : ∑ x ∈ T.toFinset.erase w, ((w ::ₘ T).count x : ℂ) * x ^ k =
            ∑ x ∈ T.toFinset.erase w, (T.count x : ℂ) * x ^ k :=
          Finset.sum_congr rfl fun x hx ↦ by rw [h2 x hx]
        rw [hsum_er, h1]
        push_cast; ring
      · rw [Finset.sum_insert hw, ih]
        have h0 : T.count w = 0 := Multiset.count_eq_zero.mpr (by simpa using hw)
        have h1 : (w ::ₘ T).count w = 1 := by rw [Multiset.count_cons_self, h0]
        have h2 : ∀ x ∈ T.toFinset, (w ::ₘ T).count x = T.count x := fun x hx ↦
          Multiset.count_cons_of_ne (fun hxw ↦ by rw [hxw] at hx; exact hw hx) T
        have hsum_T : ∑ x ∈ T.toFinset, ((w ::ₘ T).count x : ℂ) * x ^ k =
            ∑ x ∈ T.toFinset, (T.count x : ℂ) * x ^ k :=
          Finset.sum_congr rfl fun x hx ↦ by rw [h2 x hx]
        rw [hsum_T, h1]
        push_cast; ring
  rw [hcount (i.val + j.val) P.roots]
  rw [← Finset.sum_coe_sort S (fun z ↦ (P.roots.count (z : ℂ) : ℂ) * (z : ℂ) ^ (i.val + j.val))]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [ζ, μ, pow_add]
  ring

/-- If `P` has strictly fewer than `m` distinct complex roots, then `hankelDet d m c = 0`. -/
theorem hankelDet_eq_zero_of_card_roots_lt {d m : ℕ} (c : Fin d → ℝ)
    (hlt : ((TauCeti.Polynomial.monicOfCoeff c).map (algebraMap ℝ ℂ)).roots.toFinset.card < m) :
    hankelDet d m c = 0 := by
  set P : ℂ[X] := (TauCeti.Polynomial.monicOfCoeff c).map (algebraMap ℝ ℂ)
  set S : Finset ℂ := P.roots.toFinset
  set r : ℕ := S.card
  let e : Fin r ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let ζ : Fin r → ℂ := fun a ↦ (e a : ℂ)
  let μ : Fin r → ℕ := fun a ↦ P.roots.count (ζ a)
  let V : Matrix (Fin m) (Fin r) ℂ := Matrix.of fun i a ↦ (ζ a) ^ i.val
  let W : Matrix (Fin r) (Fin m) ℂ := Matrix.of fun a j ↦ (μ a : ℂ) * (ζ a) ^ j.val
  have hfac : (hankelMatrix d m c).map (algebraMap ℝ ℂ) = V * W :=
    hankelMatrix_map_eq_mul c
  have hnotinj : ¬ Function.Injective W.mulVecLin := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  obtain ⟨v, hv0, hvne⟩ := hnotinj
  have hmul0 : ((hankelMatrix d m c).map (algebraMap ℝ ℂ)) *ᵥ v = 0 := by
    rw [hfac, ← Matrix.mulVec_mulVec]
    change V *ᵥ (W.mulVecLin v) = 0
    rw [hv0, Matrix.mulVec_zero]
  have hdet0 : ((hankelMatrix d m c).map (algebraMap ℝ ℂ)).det = 0 :=
    (Matrix.exists_mulVec_eq_zero_iff).mp ⟨v, hvne, hmul0⟩
  have hmap : ((hankelDet d m c : ℝ) : ℂ) = ((hankelMatrix d m c).map (algebraMap ℝ ℂ)).det :=
    RingHom.map_det (algebraMap ℝ ℂ) (hankelMatrix d m c)
  exact Complex.ofReal_eq_zero.mp (hmap.trans hdet0)

/-- When `m` equals the exact number `r` of distinct complex roots of `P`, `hankelDet d r c`
equals `(∏ μ_a) * (∏_{a < b} (ζ_b - ζ_a)) ^ 2`, which is nonzero. -/
theorem hankelDet_eq_prod_roots {d : ℕ} (c : Fin d → ℝ) :
    let P : ℂ[X] := (TauCeti.Polynomial.monicOfCoeff c).map (algebraMap ℝ ℂ)
    let S : Finset ℂ := P.roots.toFinset
    let r : ℕ := S.card
    let e : Fin r ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let ζ : Fin r → ℂ := fun a ↦ (e a : ℂ)
    let μ : Fin r → ℕ := fun a ↦ P.roots.count (ζ a)
    ((hankelDet d r c : ℝ) : ℂ) =
      (∏ a : Fin r, (μ a : ℂ)) * (∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (ζ j - ζ i)) ^ 2 := by
  intro P S r e ζ μ
  let V : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i a ↦ (ζ a) ^ i.val
  let W : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun a j ↦ (μ a : ℂ) * (ζ a) ^ j.val
  have hfac : (hankelMatrix d r c).map (algebraMap ℝ ℂ) = V * W :=
    hankelMatrix_map_eq_mul c
  have hV : V = (Matrix.vandermonde ζ)ᵀ := by
    ext i a; simp [V, Matrix.vandermonde]
  have hW : W = Matrix.diagonal (fun a ↦ (μ a : ℂ)) * Matrix.vandermonde ζ := by
    ext a j; simp [W, Matrix.diagonal_mul, Matrix.vandermonde]
  have hdet : ((hankelDet d r c : ℝ) : ℂ) = ((hankelMatrix d r c).map (algebraMap ℝ ℂ)).det :=
    RingHom.map_det (algebraMap ℝ ℂ) (hankelMatrix d r c)
  rw [hdet, hfac, hV, hW, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal, Matrix.det_vandermonde]
  ring

/-- At `r = P.roots.toFinset.card`, the Hankel determinant is strictly nonzero. -/
theorem hankelDet_ne_zero_at_card_roots {d : ℕ} (c : Fin d → ℝ) :
    hankelDet d
      ((TauCeti.Polynomial.monicOfCoeff c).map (algebraMap ℝ ℂ)).roots.toFinset.card c ≠ 0 := by
  intro h0
  set P : ℂ[X] := (TauCeti.Polynomial.monicOfCoeff c).map (algebraMap ℝ ℂ)
  set S : Finset ℂ := P.roots.toFinset
  set r : ℕ := S.card
  let e : Fin r ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let ζ : Fin r → ℂ := fun a ↦ (e a : ℂ)
  let μ : Fin r → ℕ := fun a ↦ P.roots.count (ζ a)
  have hprod : ((hankelDet d r c : ℝ) : ℂ) =
      (∏ a : Fin r, (μ a : ℂ)) * (∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (ζ j - ζ i)) ^ 2 :=
    hankelDet_eq_prod_roots c
  rw [h0, Complex.ofReal_zero] at hprod
  have hne : (∏ a : Fin r, (μ a : ℂ)) *
      (∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (ζ j - ζ i)) ^ 2 ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_)
      (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_))
    · have hpos : 0 < μ a := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (e a).property)
      exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos)
    · refine sub_ne_zero.mpr fun heq ↦ (Finset.mem_Ioi.mp hj).ne' ?_
      exact e.injective (Subtype.ext heq)
  exact hne hprod.symm

/-- Cauchy root bound: if `0 < ρ ≤ 1` and `∑ i, |c i| < ρ ^ d`, then every complex root `z` of
`monicOfCoeff c` satisfies `‖z‖ < ρ`. -/
private theorem norm_root_lt_of_sum_abs_lt {d : ℕ} {c : Fin d → ℝ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hc : ∑ i : Fin d, |c i| < ρ ^ d)
    {z : ℂ} (hz : z ∈ ((TauCeti.Polynomial.monicOfCoeff c).map (algebraMap ℝ ℂ)).roots) :
    ‖z‖ < ρ := by
  by_contra hge
  push Not at hge
  have hroot : ((TauCeti.Polynomial.monicOfCoeff c).map (algebraMap ℝ ℂ)).eval z = 0 :=
    (Polynomial.mem_roots ((TauCeti.Polynomial.monic_monicOfCoeff c).map _).ne_zero).mp hz
  rw [TauCeti.Polynomial.map_monicOfCoeff, TauCeti.Polynomial.eval_monicOfCoeff] at hroot
  have hzd : z ^ d = -(∑ i : Fin d, (c i : ℂ) * z ^ (i : ℕ)) := eq_neg_of_add_eq_zero_left hroot
  have hnorm : ‖z‖ ^ d ≤ ∑ i : Fin d, |c i| * ‖z‖ ^ (i : ℕ) := by
    calc ‖z‖ ^ d = ‖z ^ d‖ := (norm_pow z d).symm
      _ = ‖∑ i : Fin d, (c i : ℂ) * z ^ (i : ℕ)‖ := by rw [hzd, norm_neg]
      _ ≤ ∑ i : Fin d, ‖(c i : ℂ) * z ^ (i : ℕ)‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, |c i| * ‖z‖ ^ (i : ℕ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  by_cases hz1 : ‖z‖ ≤ 1
  · have hsum_le : ∑ i : Fin d, |c i| * ‖z‖ ^ (i : ℕ) ≤ ∑ i : Fin d, |c i| :=
      Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hz1)
    have hpow : ρ ^ d ≤ ‖z‖ ^ d := pow_le_pow_left₀ hρ0.le hge d
    linarith
  · push Not at hz1
    have hd1 : 1 ≤ d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      simp at hroot
    have hsum_le : ∑ i : Fin d, |c i| * ‖z‖ ^ (i : ℕ) ≤
        (∑ i : Fin d, |c i|) * ‖z‖ ^ (d - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hz1.le (by omega)) (abs_nonneg _)
    have hρd1 : ρ ^ d ≤ 1 := pow_le_one₀ hρ0.le hρ1
    have hstrict : (∑ i : Fin d, |c i|) * ‖z‖ ^ (d - 1) < ‖z‖ ^ d := by
      have hpos : 0 < ‖z‖ ^ (d - 1) := pow_pos (by linarith) _
      calc (∑ i : Fin d, |c i|) * ‖z‖ ^ (d - 1)
          < 1 * ‖z‖ ^ (d - 1) := mul_lt_mul_of_pos_right (hc.trans_le hρd1) hpos
        _ = ‖z‖ ^ (d - 1) := one_mul _
        _ < ‖z‖ ^ d := by
            have : ‖z‖ ^ d = ‖z‖ ^ (d - 1) * ‖z‖ := by
              rw [← pow_succ, Nat.sub_add_cancel hd1]
            rw [this]
            exact lt_mul_of_one_lt_right hpos hz1
    linarith

/-- Key non-real root bound: if every complex root of `monicOfCoeff c` (`d ≥ 1`) has norm `≤ 1/2`,
`r = P.roots.toFinset.card`, and a root `ζ₀` minimizing `‖(t : ℂ) - z‖` is non-real (`ζ₀.im ≠ 0`),
then `|hankelDet d r c| ^ d ≤ (4 * d ^ d) ^ d * |(monicOfCoeff c).eval t| ^ 2`. -/
private theorem hankelDet_pow_le_eval_sq {d : ℕ} (hd : 1 ≤ d) {c : Fin d → ℝ}
    (hsmall : ∀ z ∈ ((TauCeti.Polynomial.monicOfCoeff c).map (algebraMap ℝ ℂ)).roots,
      ‖z‖ ≤ 1 / 2)
    (t : ℝ) {ζ₀ : ℂ}
    (hζ₀_mem : ζ₀ ∈ ((TauCeti.Polynomial.monicOfCoeff c).map (algebraMap ℝ ℂ)).roots)
    (hζ₀_min : ∀ z ∈ ((TauCeti.Polynomial.monicOfCoeff c).map (algebraMap ℝ ℂ)).roots,
      ‖(t : ℂ) - ζ₀‖ ≤ ‖(t : ℂ) - z‖)
    (hζ₀_im : ζ₀.im ≠ 0) :
    let r := ((TauCeti.Polynomial.monicOfCoeff c).map (algebraMap ℝ ℂ)).roots.toFinset.card
    |hankelDet d r c| ^ d ≤
      (4 * (d : ℝ) ^ d) ^ d * |(TauCeti.Polynomial.monicOfCoeff c).eval t| ^ 2 := by
  intro r
  set P : ℂ[X] := (TauCeti.Polynomial.monicOfCoeff c).map (algebraMap ℝ ℂ)
  set S : Finset ℂ := P.roots.toFinset
  let e : Fin r ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let ζ : Fin r → ℂ := fun a ↦ (e a : ℂ)
  let μ : Fin r → ℕ := fun a ↦ P.roots.count (ζ a)
  obtain ⟨_, _, hroots_card, _⟩ := roots_spec_monicOfCoeff c
  have hr_le : r ≤ d := (Multiset.toFinset_card_le _).trans_eq hroots_card
  have hconj_mem : star ζ₀ ∈ P.roots := conj_mem_roots_monicOfCoeff hζ₀_mem
  let a₀ : Fin r := e.symm ⟨ζ₀, Multiset.mem_toFinset.mpr hζ₀_mem⟩
  let b₀ : Fin r := e.symm ⟨star ζ₀, Multiset.mem_toFinset.mpr hconj_mem⟩
  have hζ_a₀ : ζ a₀ = ζ₀ := by simp [ζ, a₀]
  have hζ_b₀ : ζ b₀ = star ζ₀ := by simp [ζ, b₀]
  have hab_ne : a₀ ≠ b₀ := by
    intro h
    have h1 : ζ₀ = star ζ₀ := hζ_a₀.symm.trans ((congrArg ζ h).trans hζ_b₀)
    have him := congrArg Complex.im h1
    simp at him
    exact hζ₀_im (by linarith)
  -- Bound `∏ μ_a ≤ d ^ d`.
  have hμ_prod : ‖∏ a : Fin r, (μ a : ℂ)‖ ≤ (d : ℝ) ^ d := by
    rw [norm_prod]
    calc ∏ a : Fin r, ‖(μ a : ℂ)‖
        = ∏ a : Fin r, (μ a : ℝ) := Finset.prod_congr rfl fun a _ ↦ by
            rw [Complex.norm_natCast]
      _ ≤ ∏ _a : Fin r, (d : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun a _ ↦ by
            exact_mod_cast (Multiset.count_le_card (ζ a) P.roots).trans_eq hroots_card
      _ = (d : ℝ) ^ r := by simp
      _ ≤ (d : ℝ) ^ d := pow_le_pow_right₀ (by exact_mod_cast hd) hr_le
  -- Bound the Vandermonde product by `‖ζ₀ - star ζ₀‖ = 2 * |ζ₀.im|`.
  have hpair_le : ∀ i j : Fin r, ‖ζ j - ζ i‖ ≤ 1 := fun i j ↦ by
    have hi : ‖ζ i‖ ≤ 1 / 2 := hsmall _ (Multiset.mem_toFinset.mp (e i).property)
    have hj : ‖ζ j‖ ≤ 1 / 2 := hsmall _ (Multiset.mem_toFinset.mp (e j).property)
    calc ‖ζ j - ζ i‖ ≤ ‖ζ j‖ + ‖ζ i‖ := norm_sub_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hj hi
      _ = 1 := by norm_num
  have hvand_le : ‖∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (ζ j - ζ i)‖ ≤ 2 * |ζ₀.im| := by
    rw [norm_prod]
    have hord : ∃ u v : Fin r, u < v ∧ ‖ζ v - ζ u‖ = 2 * |ζ₀.im| := by
      rcases lt_or_gt_of_ne hab_ne with hlt | hgt
      · refine ⟨a₀, b₀, hlt, ?_⟩
        rw [hζ_a₀, hζ_b₀, Complex.star_def]
        have hdiff : (starRingEnd ℂ) ζ₀ - ζ₀ = ((-2 * ζ₀.im : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext
          · simp
          · simp; ring
        rw [hdiff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
          abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      · refine ⟨b₀, a₀, hgt, ?_⟩
        rw [hζ_a₀, hζ_b₀, Complex.star_def]
        have hdiff : ζ₀ - (starRingEnd ℂ) ζ₀ = ((2 * ζ₀.im : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext
          · simp
          · simp; ring
        rw [hdiff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    obtain ⟨u, v, huv, hnorm_uv⟩ := hord
    have hinner_le1 : ∀ i : Fin r, ‖∏ j ∈ Finset.Ioi i, (ζ j - ζ i)‖ ≤ 1 := fun i ↦ by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hpair_le i j)
    have hinner_u : ‖∏ j ∈ Finset.Ioi u, (ζ j - ζ u)‖ ≤ ‖ζ v - ζ u‖ := by
      rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_Ioi.mpr huv)]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hpair_le u j))
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
    calc ‖∏ j ∈ Finset.Ioi u, (ζ j - ζ u)‖ *
          ∏ i ∈ Finset.univ.erase u, ‖∏ j ∈ Finset.Ioi i, (ζ j - ζ i)‖
        ≤ ‖∏ j ∈ Finset.Ioi u, (ζ j - ζ u)‖ :=
          mul_le_of_le_one_right (norm_nonneg _)
            (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hinner_le1 i))
      _ ≤ ‖ζ v - ζ u‖ := hinner_u
      _ = 2 * |ζ₀.im| := hnorm_uv
  have him_le : |ζ₀.im| ≤ ‖(t : ℂ) - ζ₀‖ := by
    have : |ζ₀.im| = |((t : ℂ) - ζ₀).im| := by simp
    rw [this]
    exact Complex.abs_im_le_norm _
  have hdet_le : |hankelDet d r c| ≤ 4 * (d : ℝ) ^ d * ‖(t : ℂ) - ζ₀‖ ^ 2 := by
    have h1 : |hankelDet d r c| = ‖((hankelDet d r c : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h1, hankelDet_eq_prod_roots c, norm_mul, norm_pow]
    calc ‖∏ a : Fin r, (μ a : ℂ)‖ * ‖∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (ζ j - ζ i)‖ ^ 2
        ≤ (d : ℝ) ^ d * (2 * |ζ₀.im|) ^ 2 :=
          mul_le_mul hμ_prod (pow_le_pow_left₀ (norm_nonneg _) hvand_le 2)
            (sq_nonneg _) (by positivity)
      _ ≤ (d : ℝ) ^ d * (2 * ‖(t : ℂ) - ζ₀‖) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)
      _ = 4 * (d : ℝ) ^ d * ‖(t : ℂ) - ζ₀‖ ^ 2 := by ring
  have hmin_pow : ‖(t : ℂ) - ζ₀‖ ^ d ≤ |(TauCeti.Polynomial.monicOfCoeff c).eval t| :=
    min_root_dist_pow_le_abs_eval_monicOfCoeff t hζ₀_min
  calc |hankelDet d r c| ^ d
      ≤ (4 * (d : ℝ) ^ d * ‖(t : ℂ) - ζ₀‖ ^ 2) ^ d :=
        pow_le_pow_left₀ (abs_nonneg _) hdet_le d
    _ = (4 * (d : ℝ) ^ d) ^ d * (‖(t : ℂ) - ζ₀‖ ^ d) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm 2 d, pow_mul]
    _ ≤ (4 * (d : ℝ) ^ d) ^ d * |(TauCeti.Polynomial.monicOfCoeff c).eval t| ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hmin_pow 2) (by positivity)

/-! ### Section 2: Elementary Helpers for Metric / Normed Transfers -/

/-- `(a + b) ^ N ≤ 2 ^ N * (a ^ N + b ^ N)` for nonnegative reals `a, b`. -/
private theorem add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (N : ℕ) :
    (a + b) ^ N ≤ 2 ^ N * (a ^ N + b ^ N) := by
  have hmax : a + b ≤ 2 * max a b := by
    linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ N
      ≤ (2 * max a b) ^ N := pow_le_pow_left₀ (add_nonneg ha hb) hmax N
    _ = 2 ^ N * (max a b) ^ N := mul_pow _ _ _
    _ ≤ 2 ^ N * (a ^ N + b ^ N) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg ha N]
        · rw [max_eq_left h]; linarith [pow_nonneg hb N]

/-- A real-analytic function at `x₀` is locally Lipschitz on some ball around `x₀`. -/
private theorem analyticAt_exists_lipschitz_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x₀ : E} (hf : AnalyticAt ℝ f x₀) :
    ∃ (r K : ℝ), 0 < r ∧ 0 ≤ K ∧
      ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, |f x - f y| ≤ K * ‖x - y‖ := by
  obtain ⟨K, s, hs, hlip⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨r, (K : ℝ), hr, K.val_nonneg, fun x hx y hy ↦ ?_⟩
  have h1 := hlip.dist_le_mul x (hsub hx) y (hsub hy)
  simpa [Real.dist_eq, dist_eq_norm] using h1

/-- Transferring a Łojasiewicz distance bound across a continuous linear equivalence `e`. -/
private theorem lojasiewicz_dist_bound_of_equiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)
    (f : F → ℝ) {δ C : ℝ} {N : ℕ} (hδ : 0 < δ) (hC : 0 < C)
    (hbnd : ∀ y ∈ ball (0 : E) δ, Metric.infDist y {w | f (e w) = 0} ^ N ≤ C * |f (e y)|) :
    ∃ (δ' C' : ℝ), 0 < δ' ∧ 0 < C' ∧
      ∀ x ∈ ball (0 : F) δ', Metric.infDist x {z | f z = 0} ^ N ≤ C' * |f x| := by
  set M₁ : ℝ := ‖(e : E →L[ℝ] F)‖ + 1
  set M₂ : ℝ := ‖(e.symm : F →L[ℝ] E)‖ + 1
  have hM₁ : 0 < M₁ := by positivity
  have hM₂ : 0 < M₂ := by positivity
  refine ⟨δ / M₂, M₁ ^ N * C, div_pos hδ hM₂, by positivity, fun x hx ↦ ?_⟩
  have hy_ball : e.symm x ∈ ball (0 : E) δ := by
    rw [mem_ball_zero_iff] at hx ⊢
    calc ‖e.symm x‖ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖x‖ := e.symm.toContinuousLinearMap.le_opNorm x
      _ ≤ M₂ * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < M₂ * (δ / M₂) := mul_lt_mul_of_pos_left hx hM₂
      _ = δ := mul_div_cancel₀ _ hM₂.ne'
  have hinf : Metric.infDist x {z | f z = 0} ≤
      M₁ * Metric.infDist (e.symm x) {w | f (e w) = 0} := by
    by_cases hne : ({w : E | f (e w) = 0}).Nonempty
    · have : Nonempty {w : E | f (e w) = 0} := hne.to_subtype
      conv_rhs => rw [Metric.infDist_eq_iInf, Real.mul_iInf_of_nonneg hM₁.le]
      refine le_ciInf fun ⟨w, hw⟩ ↦ ?_
      have hmem : e w ∈ {z : F | f z = 0} := hw
      calc Metric.infDist x {z | f z = 0}
          ≤ dist x (e w) := Metric.infDist_le_dist_of_mem hmem
        _ = ‖e (e.symm x - w)‖ := by rw [dist_eq_norm, map_sub, e.apply_symm_apply]
        _ ≤ ‖(e : E →L[ℝ] F)‖ * ‖e.symm x - w‖ := e.toContinuousLinearMap.le_opNorm _
        _ ≤ M₁ * dist (e.symm x) w := by
            rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · have hempty : {z : F | f z = 0} = ∅ := by
        ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hz; exact hne ⟨e.symm z, by simpa using hz⟩
      rw [hempty, Metric.infDist_empty]
      exact mul_nonneg hM₁.le Metric.infDist_nonneg
  calc Metric.infDist x {z | f z = 0} ^ N
      ≤ (M₁ * Metric.infDist (e.symm x) {w | f (e w) = 0}) ^ N :=
        pow_le_pow_left₀ Metric.infDist_nonneg hinf N
    _ = M₁ ^ N * Metric.infDist (e.symm x) {w | f (e w) = 0} ^ N := mul_pow _ _ _
    _ ≤ M₁ ^ N * (C * |f (e (e.symm x))|) :=
        mul_le_mul_of_nonneg_left (hbnd (e.symm x) hy_ball) (by positivity)
    _ = (M₁ ^ N * C) * |f x| := by rw [e.apply_symm_apply]; ring

/-- Splitting `Fin (n + 1) → ℝ` as `(Fin n → ℝ) × ℝ` via a continuous linear equivalence. -/
private noncomputable def piSuccCLE (n : ℕ) :
    ((Fin n → ℝ) × ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- Inner Hankel-stratum induction for a Weierstrass polynomial `P x' t` whose real roots lie in `Z`
and whose ambient `n`-dimensional Łojasiewicz distance bound is supplied by `ih_n`. -/
private theorem lojasiewicz_weierstrass_stratum {n d : ℕ} (hd : 1 ≤ d)
    (ih_n : ∀ f : (Fin n → ℝ) → ℝ, AnalyticAt ℝ f 0 → f 0 = 0 →
      ∃ (δ C : ℝ) (N : ℕ), 0 < δ ∧ 0 < C ∧ 1 ≤ N ∧
        ∀ x ∈ ball (0 : Fin n → ℝ) δ, Metric.infDist x {z | f z = 0} ^ N ≤ C * |f x|)
    {c : Fin d → (Fin n → ℝ) → ℝ} (hc_an : ∀ i, AnalyticAt ℝ (c i) 0) (hc0 : ∀ i, c i 0 = 0)
    {Z : Set ((Fin n → ℝ) × ℝ)} (h0Z : (0 : (Fin n → ℝ) × ℝ) ∈ Z)
    {r₁ K_P : ℝ} (hr₁_pos : 0 < r₁) (hr₁_le1 : r₁ ≤ 1 / 2) (hK_P_nn : 0 ≤ K_P)
    (hsmall_all : ∀ x' ∈ ball (0 : Fin n → ℝ) r₁,
      ∀ z ∈ ((TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).map (algebraMap ℝ ℂ)).roots,
        ‖z‖ ≤ 1 / 2)
    (hP_le1_all : ∀ x' ∈ ball (0 : Fin n → ℝ) r₁, ∀ t : ℝ, |t| < r₁ →
      |(TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).eval t| ≤ 1)
    (hP_lip : ∀ x' ∈ ball (0 : Fin n → ℝ) r₁, ∀ y' ∈ ball (0 : Fin n → ℝ) r₁,
      ∀ t : ℝ, |t| ≤ 1 →
        |(TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).eval t -
          (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i y')).eval t| ≤ K_P * ‖x' - y'‖)
    (hreal_root_bnd : ∀ x' ∈ ball (0 : Fin n → ℝ) r₁, ∀ t : ℝ, ∀ ζ₀ : ℂ,
      ζ₀ ∈ ((TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).map (algebraMap ℝ ℂ)).roots →
      (∀ z ∈ ((TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).map (algebraMap ℝ ℂ)).roots,
        ‖(t : ℂ) - ζ₀‖ ≤ ‖(t : ℂ) - z‖) →
      ζ₀.im = 0 →
      Metric.infDist (x', t) Z ^ d ≤ |(TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).eval t|) :
    ∀ r : ℕ, 1 ≤ r → r ≤ d →
      ∃ (δ C : ℝ) (N : ℕ), 0 < δ ∧ δ ≤ r₁ ∧ 0 < C ∧ 1 ≤ N ∧
        ∀ x' ∈ ball (0 : Fin n → ℝ) δ,
          (∀ m : ℕ, r < m → m ≤ d → hankelDet d m (fun i ↦ c i x') = 0) →
          ∀ t : ℝ, |t| < δ →
            Metric.infDist (x', t) Z ^ N ≤
              C * |(TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).eval t| := by
  let P : (Fin n → ℝ) → ℝ → ℝ := fun x' t ↦
    (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).eval t
  intro r hr1 hrd
  induction r with
  | zero => omega
  | succ r' ih_r =>
    by_cases hr'0 : r' = 0
    · subst hr'0
      refine ⟨r₁, 1, d, hr₁_pos, le_rfl, zero_lt_one, hd, fun x' hx' hvan t _ ↦ ?_⟩
      let Pc := (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).map (algebraMap ℝ ℂ)
      have hPc_card : Pc.roots.card = d := (roots_spec_monicOfCoeff (fun i ↦ c i x')).2.2.1
      have hcard_le1 : Pc.roots.toFinset.card ≤ 1 := by
        by_contra hgt; push Not at hgt
        exact hankelDet_ne_zero_at_card_roots (fun i ↦ c i x')
          (hvan _ hgt ((Multiset.toFinset_card_le _).trans_eq hPc_card))
      have hne_roots : Pc.roots.toFinset.Nonempty := by
        rw [Multiset.toFinset_nonempty, ← Multiset.card_pos, hPc_card]; omega
      obtain ⟨ζ₀, hζ₀_eq⟩ := Finset.card_eq_one.mp
        (le_antisymm hcard_le1 (Finset.one_le_card.mpr hne_roots))
      have hζ₀_mem : ζ₀ ∈ Pc.roots :=
        Multiset.mem_toFinset.mp (by rw [hζ₀_eq]; exact Finset.mem_singleton_self _)
      have hconj_eq : star ζ₀ = ζ₀ := Finset.mem_singleton.mp (by
        rw [← hζ₀_eq]
        exact Multiset.mem_toFinset.mpr (conj_mem_roots_monicOfCoeff hζ₀_mem))
      have hζ₀_im : ζ₀.im = 0 := by
        have him := congrArg Complex.im hconj_eq; simp at him; linarith
      have hζ₀_min : ∀ z ∈ Pc.roots, ‖(t : ℂ) - ζ₀‖ ≤ ‖(t : ℂ) - z‖ := fun z hz ↦ by
        have hz_eq : z = ζ₀ :=
          Finset.mem_singleton.mp (by rw [← hζ₀_eq]; exact Multiset.mem_toFinset.mpr hz)
        rw [hz_eq]
      rw [one_mul]; exact hreal_root_bnd x' hx' t ζ₀ hζ₀_mem hζ₀_min hζ₀_im
    · obtain ⟨δ_r, C_r, N_r, hδ_r_pos, hδ_r_le, hC_r_pos, hN_r_pos, hbnd_r⟩ :=
        ih_r (by omega) (by omega)
      let F : (Fin n → ℝ) → ℝ := fun x' ↦
        ∑ m ∈ Finset.Icc (r' + 1) d, (hankelDet d m (fun i ↦ c i x')) ^ 2
      have hF_an : AnalyticAt ℝ F 0 :=
        Finset.analyticAt_fun_sum _ fun m _ ↦ (analyticAt_hankelDet hc_an).pow 2
      have hF_nn : ∀ x', 0 ≤ F x' := fun x' ↦ Finset.sum_nonneg fun m _ ↦ sq_nonneg _
      have hF0 : F 0 = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hm_ge : r' + 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hP0 : (TauCeti.Polynomial.monicOfCoeff (fun i : Fin d ↦ c i 0)).map
            (algebraMap ℝ ℂ) = X ^ d := by
          rw [TauCeti.Polynomial.map_monicOfCoeff]
          have hzc : (fun i : Fin d ↦ algebraMap ℝ ℂ (c i 0)) =
              fun i : Fin d ↦ (X ^ d : ℂ[X]).coeff (i : ℕ) := funext fun i ↦ by
            simp [hc0 i, Polynomial.coeff_X_pow, i.isLt.ne]
          rw [hzc]
          exact TauCeti.Polynomial.monicOfCoeff_coeff (Polynomial.monic_X_pow d)
            (Polynomial.natDegree_X_pow d)
        have hcard1 : ((TauCeti.Polynomial.monicOfCoeff (fun i : Fin d ↦ c i 0)).map
            (algebraMap ℝ ℂ)).roots.toFinset.card ≤ 1 := by
          rw [hP0, Polynomial.roots_X_pow]
          calc (d • {(0 : ℂ)} : Multiset ℂ).toFinset.card
              ≤ ({(0 : ℂ)} : Finset ℂ).card := Finset.card_le_card fun z hz ↦ by
                  have hz' := Multiset.mem_toFinset.mp hz
                  rw [Multiset.mem_nsmul] at hz'
                  exact Finset.mem_singleton.mpr (Multiset.mem_singleton.mp hz'.2)
            _ = 1 := Finset.card_singleton _
        rw [hankelDet_eq_zero_of_card_roots_lt _ (by omega), zero_pow (by norm_num)]
      obtain ⟨δ_F, C_F, N_F, hδ_F_pos, hC_F_pos, hN_F_pos, hbnd_F⟩ := ih_n F hF_an hF0
      obtain ⟨r_Fc, hr_Fc_pos, hF_cont⟩ :=
        Metric.eventually_nhds_iff_ball.mp hF_an.eventually_analyticAt
      let δ : ℝ := min (min δ_F δ_r) (min r₁ r_Fc) / 3
      have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
      have h3δ_le_r1 : 3 * δ ≤ r₁ := by
        dsimp only [δ]
        linarith [(min_le_right (min δ_F δ_r) (min r₁ r_Fc)).trans (min_le_left _ _)]
      have h2δ_lt_r : 2 * δ < δ_r := by
        dsimp only [δ]
        linarith [(min_le_left (min δ_F δ_r) (min r₁ r_Fc)).trans (min_le_right _ _)]
      have h2δ_lt_Fc : 2 * δ < r_Fc := by
        dsimp only [δ]
        linarith [(min_le_right (min δ_F δ_r) (min r₁ r_Fc)).trans (min_le_right _ _)]
      have hδ_lt_F : δ < δ_F := by
        dsimp only [δ]
        linarith [(min_le_left (min δ_F δ_r) (min r₁ r_Fc)).trans (min_le_left _ _)]
      have hδ_le_r1 : δ ≤ r₁ := by linarith
      have h2δ_le1 : 2 * δ ≤ 1 := by linarith
      set E₁ : ℕ := d * N_F
      set E₂ : ℕ := N_r * E₁
      set N : ℕ := max d E₂
      have hE₁_pos : 1 ≤ E₁ := Nat.mul_pos hd hN_F_pos
      have hN_pos : 1 ≤ N := le_trans hd (le_max_left _ _)
      set B₁ : ℝ := (4 * (d : ℝ) ^ d) ^ d
      set A₁ : ℝ := C_F ^ d * B₁ ^ 2
      set A₂ : ℝ := 2 ^ E₁ * (1 + K_P ^ E₁ * A₁)
      set C : ℝ := max (max C_r 1) (2 ^ N * (A₁ + C_r ^ E₁ * A₂))
      have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_left _ _))
      refine ⟨δ, C, N, hδ_pos, hδ_le_r1, hC_pos, hN_pos, fun x' hx' hvan t ht ↦ ?_⟩
      have hinf_le1 : Metric.infDist (x', t) Z ≤ 1 := by
        calc Metric.infDist (x', t) Z
            ≤ dist (x', t) 0 := Metric.infDist_le_dist_of_mem h0Z
          _ = max ‖x'‖ |t| := by simp [dist_eq_norm, Prod.norm_def]
          _ ≤ 1 := max_le ((mem_ball_zero_iff.mp hx').le.trans (by linarith))
              (ht.le.trans (by linarith))
      have hx_r1 : x' ∈ ball (0 : Fin n → ℝ) r₁ := Metric.ball_subset_ball hδ_le_r1 hx'
      have hP_le1 : |P x' t| ≤ 1 := hP_le1_all x' hx_r1 t (ht.trans_le hδ_le_r1)
      by_cases hdet_r1 : hankelDet d (r' + 1) (fun i ↦ c i x') = 0
      · have hvan' : ∀ m : ℕ, r' < m → m ≤ d → hankelDet d m (fun i ↦ c i x') = 0 := by
          intro m hm hmd
          rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hgt
          · exact hdet_r1
          · exact hvan m hgt hmd
        have hNr_le_N : N_r ≤ N := (Nat.le_mul_of_pos_right N_r hE₁_pos).trans (le_max_right _ _)
        calc Metric.infDist (x', t) Z ^ N
            ≤ Metric.infDist (x', t) Z ^ N_r :=
              pow_le_pow_of_le_one Metric.infDist_nonneg hinf_le1 hNr_le_N
          _ ≤ C_r * |P x' t| :=
              hbnd_r x' (Metric.ball_subset_ball (by linarith) hx') hvan' t (ht.trans (by linarith))
          _ ≤ C * |P x' t| := mul_le_mul_of_nonneg_right
              ((le_max_left _ _).trans (le_max_left _ _)) (abs_nonneg _)
      · let Pc := (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).map (algebraMap ℝ ℂ)
        have hPc_card : Pc.roots.card = d := (roots_spec_monicOfCoeff (fun i ↦ c i x')).2.2.1
        have hcard_eq : Pc.roots.toFinset.card = r' + 1 := by
          have hle : Pc.roots.toFinset.card ≤ r' + 1 := by
            by_contra hgt; push Not at hgt
            exact hankelDet_ne_zero_at_card_roots (fun i ↦ c i x')
              (hvan _ hgt ((Multiset.toFinset_card_le _).trans_eq hPc_card))
          have hge : r' + 1 ≤ Pc.roots.toFinset.card := by
            by_contra hlt; push Not at hlt
            exact hdet_r1 (hankelDet_eq_zero_of_card_roots_lt _ hlt)
          omega
        have hne_roots : Pc.roots.toFinset.Nonempty := by
          rw [Multiset.toFinset_nonempty, ← Multiset.card_pos, hPc_card]; omega
        obtain ⟨ζ₀, hζ₀_fin, hζ₀_min'⟩ :=
          Pc.roots.toFinset.exists_min_image (fun z ↦ ‖(t : ℂ) - z‖) hne_roots
        have hζ₀_mem : ζ₀ ∈ Pc.roots := Multiset.mem_toFinset.mp hζ₀_fin
        have hζ₀_min : ∀ z ∈ Pc.roots, ‖(t : ℂ) - ζ₀‖ ≤ ‖(t : ℂ) - z‖ := fun z hz ↦
          hζ₀_min' z (Multiset.mem_toFinset.mpr hz)
        by_cases hζ₀_im : ζ₀.im = 0
        · calc Metric.infDist (x', t) Z ^ N
              ≤ Metric.infDist (x', t) Z ^ d :=
                pow_le_pow_of_le_one Metric.infDist_nonneg hinf_le1 (le_max_left _ _)
            _ ≤ |P x' t| := hreal_root_bnd x' hx_r1 t ζ₀ hζ₀_mem hζ₀_min hζ₀_im
            _ = 1 * |P x' t| := (one_mul _).symm
            _ ≤ C * |P x' t| := mul_le_mul_of_nonneg_right
                ((le_max_right _ _).trans (le_max_left _ _)) (abs_nonneg _)
        · have hdet_pow : |hankelDet d (r' + 1) (fun i ↦ c i x')| ^ d ≤ B₁ * |P x' t| ^ 2 := by
            have h := hankelDet_pow_le_eval_sq hd (hsmall_all x' hx_r1) t hζ₀_mem hζ₀_min hζ₀_im
            dsimp only at h
            rwa [hcard_eq] at h
          have hFx'_eq : F x' = (hankelDet d (r' + 1) (fun i ↦ c i x')) ^ 2 := by
            dsimp only [F]
            rw [← Finset.add_sum_erase _ _ (Finset.left_mem_Icc.mpr hrd)]
            have hrest : ∑ m ∈ (Finset.Icc (r' + 1) d).erase (r' + 1),
                (hankelDet d m (fun i ↦ c i x')) ^ 2 = 0 :=
              Finset.sum_eq_zero fun m hm ↦ by
                have hm' := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hm)
                have hne := Finset.ne_of_mem_erase hm
                rw [hvan m (by omega) hm'.2, zero_pow (by norm_num)]
            rw [hrest, add_zero]
          have hF_pow : F x' ^ d ≤ B₁ ^ 2 * |P x' t| := by
            have hP4 : |P x' t| ^ 4 ≤ |P x' t| :=
              (pow_le_pow_of_le_one (abs_nonneg _) hP_le1 (by omega)).trans_eq (pow_one _)
            calc F x' ^ d
                = ((|hankelDet d (r' + 1) (fun i ↦ c i x')|) ^ 2) ^ d := by rw [hFx'_eq, sq_abs]
              _ = (|hankelDet d (r' + 1) (fun i ↦ c i x')| ^ d) ^ 2 := by
                    rw [← pow_mul, mul_comm 2 d, pow_mul]
              _ ≤ (B₁ * |P x' t| ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hdet_pow 2
              _ = B₁ ^ 2 * |P x' t| ^ 4 := by ring
              _ ≤ B₁ ^ 2 * |P x' t| := mul_le_mul_of_nonneg_left hP4 (sq_nonneg _)
          let S_loc : Set (Fin n → ℝ) := {y' | F y' = 0} ∩ closedBall 0 (2 * δ)
          have hS_ne : S_loc.Nonempty := ⟨0, hF0, mem_closedBall_self (by linarith)⟩
          have hF_contOn : ContinuousOn F (closedBall 0 (2 * δ)) := fun y' hy' ↦
            (hF_cont y'
              (Metric.closedBall_subset_ball h2δ_lt_Fc hy')).continuousAt.continuousWithinAt
          have hS_comp : IsCompact S_loc := by
            have hcl : IsClosed S_loc := by
              have : S_loc = closedBall (0 : Fin n → ℝ) (2 * δ) ∩ F ⁻¹' {0} :=
                Set.inter_comm _ _
              rw [this]
              exact hF_contOn.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
            exact (isCompact_closedBall (0 : Fin n → ℝ) (2 * δ)).of_isClosed_subset hcl
              inter_subset_right
          obtain ⟨y', hy'_mem, hy'_dist⟩ := hS_comp.exists_infDist_eq_dist hS_ne x'
          have hinf_eq : Metric.infDist x' S_loc = Metric.infDist x' {y' | F y' = 0} := by
            refine le_antisymm ?_ (Metric.infDist_le_infDist_of_subset inter_subset_left hS_ne)
            have : Nonempty {y' : Fin n → ℝ | F y' = 0} := ⟨⟨0, hF0⟩⟩
            conv_rhs => rw [Metric.infDist_eq_iInf]
            refine le_ciInf fun ⟨z', hz'⟩ ↦ ?_
            by_cases hz_ball : z' ∈ closedBall (0 : Fin n → ℝ) (2 * δ)
            · exact Metric.infDist_le_dist_of_mem ⟨hz', hz_ball⟩
            · have hx_lt : ‖x'‖ < δ := mem_ball_zero_iff.mp hx'
              have hz_gt : 2 * δ < ‖z'‖ := by simpa [mem_closedBall_zero_iff] using hz_ball
              have hdist_gt : δ < dist x' z' := by
                rw [dist_eq_norm]
                have := norm_sub_norm_le z' x'
                rw [norm_sub_rev] at this; linarith
              calc Metric.infDist x' S_loc
                  ≤ dist x' 0 :=
                    Metric.infDist_le_dist_of_mem ⟨hF0, mem_closedBall_self (by linarith)⟩
                _ = ‖x'‖ := dist_zero_right _
                _ ≤ dist x' z' := by linarith
          have hxy_pow : ‖x' - y'‖ ^ E₁ ≤ A₁ * |P x' t| := by
            have h1 : ‖x' - y'‖ ^ N_F ≤ C_F * F x' := by
              rw [← dist_eq_norm, ← hy'_dist, hinf_eq]
              have := hbnd_F x' (Metric.ball_subset_ball hδ_lt_F.le hx')
              rwa [abs_of_nonneg (hF_nn x')] at this
            calc ‖x' - y'‖ ^ E₁
                = (‖x' - y'‖ ^ N_F) ^ d := by rw [← pow_mul, mul_comm]
              _ ≤ (C_F * F x') ^ d := pow_le_pow_left₀ (by positivity) h1 d
              _ = C_F ^ d * F x' ^ d := mul_pow _ _ _
              _ ≤ C_F ^ d * (B₁ ^ 2 * |P x' t|) :=
                  mul_le_mul_of_nonneg_left hF_pow (by positivity)
              _ = A₁ * |P x' t| := by ring
          have hy_ball_r : y' ∈ ball (0 : Fin n → ℝ) δ_r :=
            Metric.closedBall_subset_ball h2δ_lt_r hy'_mem.2
          have ht_le1 : |t| ≤ 1 := ht.le.trans (by linarith)
          have hPy_le : |P y' t| ≤ |P x' t| + K_P * ‖x' - y'‖ := by
            have hlip := hP_lip x' hx_r1 y' (Metric.ball_subset_ball hδ_r_le hy_ball_r) t ht_le1
            have h1 := abs_sub_abs_le_abs_sub (P y' t) (P x' t)
            rw [abs_sub_comm] at h1; linarith
          have hPy_pow : |P y' t| ^ E₁ ≤ A₂ * |P x' t| := by
            have hP_E1 : |P x' t| ^ E₁ ≤ |P x' t| :=
              (pow_le_pow_of_le_one (abs_nonneg _) hP_le1 hE₁_pos).trans_eq (pow_one _)
            calc |P y' t| ^ E₁
                ≤ (|P x' t| + K_P * ‖x' - y'‖) ^ E₁ :=
                  pow_le_pow_left₀ (abs_nonneg _) hPy_le E₁
              _ ≤ 2 ^ E₁ * (|P x' t| ^ E₁ + (K_P * ‖x' - y'‖) ^ E₁) :=
                  add_pow_le_two_pow_mul (abs_nonneg _) (by positivity) E₁
              _ = 2 ^ E₁ * (|P x' t| ^ E₁ + K_P ^ E₁ * ‖x' - y'‖ ^ E₁) := by rw [mul_pow]
              _ ≤ 2 ^ E₁ * (|P x' t| + K_P ^ E₁ * (A₁ * |P x' t|)) :=
                  mul_le_mul_of_nonneg_left
                    (add_le_add hP_E1 (mul_le_mul_of_nonneg_left hxy_pow (by positivity)))
                    (by positivity)
              _ = A₂ * |P x' t| := by ring
          have hy_van : ∀ m : ℕ, r' < m → m ≤ d → hankelDet d m (fun i ↦ c i y') = 0 := by
            intro m hm hmd
            have hm_mem : m ∈ Finset.Icc (r' + 1) d := Finset.mem_Icc.mpr ⟨by omega, hmd⟩
            exact sq_eq_zero_iff.mp
              ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hy'_mem.1 m hm_mem)
          have hy_inf_pow : Metric.infDist (y', t) Z ^ E₂ ≤ (C_r ^ E₁ * A₂) * |P x' t| := by
            have h1 := hbnd_r y' hy_ball_r hy_van t (ht.trans (by linarith))
            calc Metric.infDist (y', t) Z ^ E₂
                = (Metric.infDist (y', t) Z ^ N_r) ^ E₁ := by rw [← pow_mul]
              _ ≤ (C_r * |P y' t|) ^ E₁ :=
                  pow_le_pow_left₀ (pow_nonneg Metric.infDist_nonneg _) h1 E₁
              _ = C_r ^ E₁ * |P y' t| ^ E₁ := mul_pow _ _ _
              _ ≤ C_r ^ E₁ * (A₂ * |P x' t|) := mul_le_mul_of_nonneg_left hPy_pow (by positivity)
              _ = (C_r ^ E₁ * A₂) * |P x' t| := by ring
          have hxy_le1 : ‖x' - y'‖ ≤ 1 := by
            have hx1 : ‖x'‖ < δ := mem_ball_zero_iff.mp hx'
            have hy1 : ‖y'‖ ≤ 2 * δ := mem_closedBall_zero_iff.mp hy'_mem.2
            have := norm_sub_le x' y'; linarith
          have hy_inf_le1 : Metric.infDist (y', t) Z ≤ 1 := by
            calc Metric.infDist (y', t) Z
                ≤ dist (y', t) 0 := Metric.infDist_le_dist_of_mem h0Z
              _ = max ‖y'‖ |t| := by simp [dist_eq_norm, Prod.norm_def]
              _ ≤ 1 := max_le ((mem_closedBall_zero_iff.mp hy'_mem.2).trans h2δ_le1) ht_le1
          have htri : Metric.infDist (x', t) Z ≤ ‖x' - y'‖ + Metric.infDist (y', t) Z := by
            have h1 := Metric.infDist_le_infDist_add_dist (x := (x', t)) (y := (y', t)) (s := Z)
            have hdist : dist (x', t) (y', t) = ‖x' - y'‖ := by simp [dist_eq_norm]
            linarith
          have hE1_le_N : E₁ ≤ N :=
            (Nat.le_mul_of_pos_left E₁ hN_r_pos).trans (le_max_right _ _)
          calc Metric.infDist (x', t) Z ^ N
              ≤ (‖x' - y'‖ + Metric.infDist (y', t) Z) ^ N :=
                pow_le_pow_left₀ Metric.infDist_nonneg htri N
            _ ≤ 2 ^ N * (‖x' - y'‖ ^ N + Metric.infDist (y', t) Z ^ N) :=
                add_pow_le_two_pow_mul (norm_nonneg _) Metric.infDist_nonneg N
            _ ≤ 2 ^ N * (‖x' - y'‖ ^ E₁ + Metric.infDist (y', t) Z ^ E₂) :=
                mul_le_mul_of_nonneg_left
                  (add_le_add (pow_le_pow_of_le_one (norm_nonneg _) hxy_le1 hE1_le_N)
                    (pow_le_pow_of_le_one Metric.infDist_nonneg hy_inf_le1 (le_max_right _ _)))
                  (by positivity)
            _ ≤ 2 ^ N * (A₁ * |P x' t| + (C_r ^ E₁ * A₂) * |P x' t|) :=
                mul_le_mul_of_nonneg_left (add_le_add hxy_pow hy_inf_pow) (by positivity)
            _ = (2 ^ N * (A₁ + C_r ^ E₁ * A₂)) * |P x' t| := by ring
            _ ≤ C * |P x' t| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

/-! ### Section 3: Real-Analytic Łojasiewicz Distance and Comparison Inequalities -/

/-- **Real-analytic Łojasiewicz distance inequality** on `Fin n → ℝ`: if `f` is real-analytic at
`0` with `f 0 = 0`, then `infDist x {f = 0} ^ N ≤ C * |f x|` on a ball around `0`. -/
theorem exists_lojasiewicz_dist_bound_pi : ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ),
    AnalyticAt ℝ f 0 → f 0 = 0 →
    ∃ (δ C : ℝ) (N : ℕ), 0 < δ ∧ 0 < C ∧ 1 ≤ N ∧
      ∀ x ∈ ball (0 : Fin n → ℝ) δ,
        Metric.infDist x {z | f z = 0} ^ N ≤ C * |f x|
  | 0, f, _, hf0 => by
    refine ⟨1, 1, 1, zero_lt_one, zero_lt_one, le_rfl, fun x _ ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    have hmem : x ∈ {z | f z = 0} := by simpa [hx0] using hf0
    rw [Metric.infDist_zero_of_mem hmem, zero_pow (by omega)]
    exact mul_nonneg zero_le_one (abs_nonneg _)
  | n + 1, f, hf, hf0 => by
    -- Move to `(Fin n → ℝ) × ℝ`.
    let e₀ := piSuccCLE n
    set g : (Fin n → ℝ) × ℝ → ℝ := f ∘ e₀
    have hg : AnalyticAt ℝ g 0 :=
      hf.comp_of_eq (e₀.toContinuousLinearMap.analyticAt 0) (map_zero e₀)
    have hg0 : g 0 = 0 := by simp [g, hf0]
    suffices hgoal : ∃ (δ C : ℝ) (N : ℕ), 0 < δ ∧ 0 < C ∧ 1 ≤ N ∧
        ∀ p ∈ ball (0 : (Fin n → ℝ) × ℝ) δ,
          Metric.infDist p {q | g q = 0} ^ N ≤ C * |g p| by
      obtain ⟨δ, C, N, hδ, hC, hN, hbnd⟩ := hgoal
      obtain ⟨δ', C', hδ', hC', hbnd'⟩ := lojasiewicz_dist_bound_of_equiv e₀ f hδ hC hbnd
      exact ⟨δ', C', N, hδ', hC', hN, hbnd'⟩
    -- Trivial case: `g` vanishes identically near `0`.
    by_cases hzero : g =ᶠ[𝓝 (0 : (Fin n → ℝ) × ℝ)] 0
    · obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff_ball.mp hzero
      refine ⟨δ, 1, 1, hδ, zero_lt_one, le_rfl, fun p hp ↦ ?_⟩
      have hmem : p ∈ {q | g q = 0} := hsub p hp
      rw [Metric.infDist_zero_of_mem hmem, pow_one]
      exact mul_nonneg zero_le_one (abs_nonneg _)
    -- General position via `exists_continuousLinearEquiv_analyticOrderAt_ne_top`.
    obtain ⟨L, q₀, hLq₀, hslice⟩ := hg.exists_continuousLinearEquiv_analyticOrderAt_ne_top hzero
    have hq₀ : q₀ = 0 := L.injective (hLq₀.trans (map_zero L).symm)
    subst hq₀
    set h : (Fin n → ℝ) × ℝ → ℝ := g ∘ L
    have hh : AnalyticAt ℝ h 0 :=
      hg.comp_of_eq (L.toContinuousLinearMap.analyticAt 0) (map_zero L)
    have hh0 : h 0 = 0 := by simp [h, hg0]
    suffices hhgoal : ∃ (δ C : ℝ) (N : ℕ), 0 < δ ∧ 0 < C ∧ 1 ≤ N ∧
        ∀ p ∈ ball (0 : (Fin n → ℝ) × ℝ) δ,
          Metric.infDist p {q | h q = 0} ^ N ≤ C * |h p| by
      obtain ⟨δ, C, N, hδ, hC, hN, hbnd⟩ := hhgoal
      obtain ⟨δ', C', hδ', hC', hbnd'⟩ := lojasiewicz_dist_bound_of_equiv L g hδ hC hbnd
      exact ⟨δ', C', N, hδ', hC', hN, hbnd'⟩
    -- Apply Real Weierstrass Preparation to `h`.
    set d : ℕ := (analyticOrderAt (fun t : ℝ ↦ h (0, t)) 0).toNat
    have hd_eq : analyticOrderAt (fun t : ℝ ↦ h (0, t)) 0 = (d : ℕ∞) :=
      (ENat.natCast_toNat hslice).symm
    have hd_pos : 1 ≤ d := by
      by_contra hd0
      have hdeq0 : d = 0 := by omega
      rw [hdeq0, ENat.natCast_zero] at hd_eq
      have hne0 : h (0, 0) ≠ 0 := by
        have h1 : AnalyticAt ℝ (fun t : ℝ ↦ h (0, t)) 0 :=
          hh.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
        exact (h1.analyticOrderAt_eq_zero).mp hd_eq
      exact hne0 hh0
    obtain ⟨c, u, hc_an, hc0, hu_an, hu0, hfac⟩ :=
      hh.exists_weierstrassPreparation_real hd_eq
    let P : (Fin n → ℝ) → ℝ → ℝ := fun x' t ↦
      (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).eval t
    -- Pick uniform ball `r₀` where `h = P * u` and `|u| ≥ c₀ > 0`.
    have hu_lb : ∀ᶠ p in 𝓝 (0 : (Fin n → ℝ) × ℝ), |u 0| / 2 ≤ |u p| := by
      have hcont : ContinuousAt (fun p ↦ |u p|) 0 :=
        continuous_abs.continuousAt.comp hu_an.continuousAt
      have hlt : |u 0| / 2 < (fun p ↦ |u p|) 0 := by
        have hu0' : u 0 ≠ 0 := hu0
        dsimp only
        linarith [abs_pos.mpr hu0']
      exact hcont.eventually (Ici_mem_nhds hlt)
    obtain ⟨r₀', hr₀'_pos, hr₀'_prop⟩ := Metric.eventually_nhds_iff_ball.mp (hfac.and hu_lb)
    -- Pick Lipschitz constants for each `c i`.
    choose rc Kc hrc_pos hKc_nn hlip_c using
      fun i : Fin d ↦ analyticAt_exists_lipschitz_ball (hc_an i)
    have hne_d : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let r_lip : ℝ := (Finset.univ.image rc).min' (hne_d.image rc)
    have hr_lip_pos : 0 < r_lip := by
      obtain ⟨i, -, hi⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image rc) (hne_d.image rc))
      dsimp only [r_lip]; rw [← hi]; exact hrc_pos i
    have hr_lip_le : ∀ i : Fin d, r_lip ≤ rc i := fun i ↦
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    let K_P : ℝ := ∑ i : Fin d, Kc i
    have hK_P_nn : 0 ≤ K_P := Finset.sum_nonneg fun i _ ↦ hKc_nn i
    set r₀ : ℝ := min (min r₀' r_lip) 1
    have hr₀_pos : 0 < r₀ := lt_min (lt_min hr₀'_pos hr_lip_pos) zero_lt_one
    have hr₀_le1 : r₀ ≤ 1 := min_le_right _ _
    set ρ_root : ℝ := min (r₀ / 2) (1 / 2)
    have hρ_root_pos : 0 < ρ_root := lt_min (by linarith) (by norm_num)
    have hρ_root_le1 : ρ_root ≤ 1 := (min_le_right _ _).trans (by norm_num)
    -- Shrink `r₁` so roots have norm `< ρ_root` and `|P x' t| ≤ 1`.
    have hsum_cont : ContinuousAt (fun x' ↦ ∑ i : Fin d, |c i x'|) 0 := by
      have h : ∀ S : Finset (Fin d), ContinuousAt (fun x' ↦ ∑ i ∈ S, |c i x'|) 0 := fun S ↦ by
        classical
        induction S using Finset.induction_on with
        | empty =>
          have heq2 : (fun x' : Fin n → ℝ ↦ ∑ i ∈ (∅ : Finset (Fin d)), |c i x'|) = fun _ ↦ 0 :=
            funext fun _ ↦ Finset.sum_empty
          rw [heq2]; exact continuousAt_const
        | @insert i T hi ih =>
          have heq : (fun x' ↦ ∑ j ∈ insert i T, |c j x'|) =
              fun x' ↦ |c i x'| + ∑ j ∈ T, |c j x'| := funext fun x' ↦ Finset.sum_insert hi
          rw [heq]
          exact (continuous_abs.continuousAt.comp (hc_an i).continuousAt).add ih
      exact h Finset.univ
    have hsum0 : ∑ i : Fin d, |c i 0| = 0 := by simp [hc0]
    obtain ⟨r_sm, hr_sm_pos, hr_sm_prop⟩ := Metric.eventually_nhds_iff_ball.mp
      (hsum_cont.eventually (Iio_mem_nhds (by dsimp only; rw [hsum0]; exact pow_pos hρ_root_pos d)))
    have hP_cont : ContinuousAt (fun p : (Fin n → ℝ) × ℝ ↦ |P p.1 p.2|) 0 := by
      have hP_an : AnalyticAt ℝ (fun p : (Fin n → ℝ) × ℝ ↦ P p.1 p.2) 0 := by
        have heq : (fun p : (Fin n → ℝ) × ℝ ↦ P p.1 p.2) =
            fun p ↦ p.2 ^ d + ∑ i : Fin d, c i p.1 * p.2 ^ (i : ℕ) := by
          funext p; exact TauCeti.Polynomial.eval_monicOfCoeff _ _
        rw [heq]
        refine (analyticAt_snd.pow d).add (Finset.analyticAt_fun_sum _ fun i _ ↦ ?_)
        exact ((hc_an i).comp_of_eq analyticAt_fst rfl).mul (analyticAt_snd.pow i.val)
      exact continuous_abs.continuousAt.comp hP_an.continuousAt
    have hP00 : |P 0 0| = 0 := by
      simp [P, TauCeti.Polynomial.eval_monicOfCoeff, hc0, zero_pow (by omega : d ≠ 0)]
    obtain ⟨r_P1, hr_P1_pos, hr_P1_prop⟩ := Metric.eventually_nhds_iff_ball.mp
      (hP_cont.eventually (Iic_mem_nhds (by change |P 0 0| < 1; rw [hP00]; exact zero_lt_one)))
    set r₁ : ℝ := min (min (r₀ / 2) r_sm) r_P1
    have hr₁_pos : 0 < r₁ := lt_min (lt_min (by linarith) hr_sm_pos) hr_P1_pos
    have hr₁_le_r0 : r₁ ≤ r₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hr₁_le1 : r₁ ≤ 1 / 2 := hr₁_le_r0.trans (by linarith)
    set Z : Set ((Fin n → ℝ) × ℝ) := {q | h q = 0}
    have hsmall_all : ∀ x' ∈ ball (0 : Fin n → ℝ) r₁,
        ∀ z ∈ ((TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).map (algebraMap ℝ ℂ)).roots,
          ‖z‖ ≤ 1 / 2 := fun x' hx' z hz ↦ by
      have hx_sm := hr_sm_prop x'
        (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx')
      exact (norm_root_lt_of_sum_abs_lt hρ_root_pos hρ_root_le1 hx_sm hz).le.trans
        (min_le_right _ _)
    have hP_le1_all : ∀ x' ∈ ball (0 : Fin n → ℝ) r₁, ∀ t : ℝ, |t| < r₁ → |P x' t| ≤ 1 := by
      intro x' hx' t ht
      have hp_ball : (x', t) ∈ ball (0 : (Fin n → ℝ) × ℝ) r_P1 := by
        rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
        have hr1_le : r₁ ≤ r_P1 := min_le_right _ _
        exact ⟨(mem_ball_zero_iff.mp hx').trans_le hr1_le,
          by rw [Real.norm_eq_abs]; exact ht.trans_le hr1_le⟩
      exact hr_P1_prop (x', t) hp_ball
    -- Helper: Lipschitz bound for `P` in `x'` on `ball 0 r₁`.
    have hP_lip : ∀ x' ∈ ball (0 : Fin n → ℝ) r₁, ∀ y' ∈ ball (0 : Fin n → ℝ) r₁,
        ∀ t : ℝ, |t| ≤ 1 → |P x' t - P y' t| ≤ K_P * ‖x' - y'‖ := by
      intro x' hx' y' hy' t ht
      have hx_rc : ∀ i, x' ∈ ball 0 (rc i) := fun i ↦
        Metric.ball_subset_ball (hr₁_le_r0.trans ((by linarith : r₀ / 2 ≤ r₀).trans
          ((min_le_left _ _).trans ((min_le_right _ _).trans (hr_lip_le i))))) hx'
      have hy_rc : ∀ i, y' ∈ ball 0 (rc i) := fun i ↦
        Metric.ball_subset_ball (hr₁_le_r0.trans ((by linarith : r₀ / 2 ≤ r₀).trans
          ((min_le_left _ _).trans ((min_le_right _ _).trans (hr_lip_le i))))) hy'
      have hdiff : P x' t - P y' t = ∑ i : Fin d, (c i x' - c i y') * t ^ (i : ℕ) := by
        simp only [P, TauCeti.Polynomial.eval_monicOfCoeff, add_sub_add_left_eq_sub,
          ← Finset.sum_sub_distrib, sub_mul]
      rw [hdiff]
      calc |∑ i : Fin d, (c i x' - c i y') * t ^ (i : ℕ)|
          ≤ ∑ i : Fin d, |(c i x' - c i y') * t ^ (i : ℕ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, Kc i * ‖x' - y'‖ := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_pow]
            calc |c i x' - c i y'| * |t| ^ (i : ℕ)
                ≤ |c i x' - c i y'| * 1 := mul_le_mul_of_nonneg_left
                    (pow_le_one₀ (abs_nonneg _) ht) (abs_nonneg _)
              _ = |c i x' - c i y'| := mul_one _
              _ ≤ Kc i * ‖x' - y'‖ := hlip_c i x' (hx_rc i) y' (hy_rc i)
        _ = K_P * ‖x' - y'‖ := (Finset.sum_mul _ _ _).symm
    -- Helper: any real root of `P x'` gives a point in `Z` and the `d`-th power distance bound.
    have hreal_root_bnd : ∀ x' ∈ ball (0 : Fin n → ℝ) r₁, ∀ t : ℝ, ∀ ζ₀ : ℂ,
        ζ₀ ∈ ((TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).map (algebraMap ℝ ℂ)).roots →
        (∀ z ∈ ((TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).map (algebraMap ℝ ℂ)).roots,
          ‖(t : ℂ) - ζ₀‖ ≤ ‖(t : ℂ) - z‖) →
        ζ₀.im = 0 → Metric.infDist (x', t) Z ^ d ≤ |P x' t| := by
      intro x' hx' t ζ₀ hζ₀_mem hζ₀_min hζ₀_im
      have hx_sm : ∑ i : Fin d, |c i x'| < ρ_root ^ d :=
        hr_sm_prop x' (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx')
      have hζ₀_norm : ‖ζ₀‖ < ρ_root :=
        norm_root_lt_of_sum_abs_lt hρ_root_pos hρ_root_le1 hx_sm hζ₀_mem
      have hζ₀_real : (ζ₀.re : ℂ) = ζ₀ := Complex.ext rfl (by simp [hζ₀_im])
      have hre_lt : |ζ₀.re| < r₀ / 2 := by
        have h1 : |ζ₀.re| = ‖ζ₀‖ := by
          conv_rhs => rw [← hζ₀_real]
          rw [Complex.norm_real, Real.norm_eq_abs]
        exact h1.trans_lt (hζ₀_norm.trans_le (min_le_left _ _))
      have hmem_r0 : (x', ζ₀.re) ∈ ball (0 : (Fin n → ℝ) × ℝ) r₀' := by
        rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
        have hx_norm : ‖x'‖ < r₀ / 2 := (mem_ball_zero_iff.mp hx').trans_le hr₁_le_r0
        have hr0_le : r₀ ≤ r₀' := (min_le_left _ _).trans (min_le_left _ _)
        refine ⟨by linarith, by rw [Real.norm_eq_abs]; linarith⟩
      have hP_re0 : P x' ζ₀.re = 0 := by
        have h0 : ((TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).map
            (algebraMap ℝ ℂ)).eval ζ₀ = 0 :=
          (Polynomial.mem_roots
            ((TauCeti.Polynomial.monic_monicOfCoeff _).map _).ne_zero).mp hζ₀_mem
        have heq : ((TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).map
            (algebraMap ℝ ℂ)).eval (ζ₀.re : ℂ) = ((P x' ζ₀.re : ℝ) : ℂ) := by
          simp [P, TauCeti.Polynomial.map_monicOfCoeff, TauCeti.Polynomial.eval_monicOfCoeff]
        rw [← hζ₀_real, heq] at h0
        exact Complex.ofReal_eq_zero.mp h0
      have hZ_mem : (x', ζ₀.re) ∈ Z := by
        have hfac_pt := (hr₀'_prop (x', ζ₀.re) hmem_r0).1
        change h (x', ζ₀.re) = 0
        rw [hfac_pt]; simp [P, hP_re0]
      have hdist_le : Metric.infDist (x', t) Z ≤ ‖(t : ℂ) - ζ₀‖ := by
        calc Metric.infDist (x', t) Z
            ≤ dist (x', t) (x', ζ₀.re) := Metric.infDist_le_dist_of_mem hZ_mem
          _ = |t - ζ₀.re| := by simp [Prod.dist_eq, Real.dist_eq]
          _ = ‖(t : ℂ) - ζ₀‖ := by
              conv_rhs => rw [← hζ₀_real]
              rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (pow_le_pow_left₀ Metric.infDist_nonneg hdist_le d).trans
        (min_root_dist_pow_le_abs_eval_monicOfCoeff t hζ₀_min)
    obtain ⟨δ_d, C_d, N_d, hδ_d_pos, hδ_d_le, hC_d_pos, hN_d_pos, hbnd_d⟩ :=
      lojasiewicz_weierstrass_stratum hd_pos (exists_lojasiewicz_dist_bound_pi n) hc_an hc0 hh0
        hr₁_pos hr₁_le1 hK_P_nn hsmall_all hP_le1_all hP_lip hreal_root_bnd d hd_pos le_rfl
    have hc₀_pos : 0 < |u 0| / 2 := by
      have hu0' : u 0 ≠ 0 := hu0
      linarith [abs_pos.mpr hu0']
    refine ⟨δ_d, C_d / (|u 0| / 2), N_d, hδ_d_pos, div_pos hC_d_pos hc₀_pos, hN_d_pos, ?_⟩
    intro p hp
    have hp_lt : ‖p.1‖ < δ_d ∧ |p.2| < δ_d := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs] at hp
      exact hp
    have hp_r0 : p ∈ ball (0 : (Fin n → ℝ) × ℝ) r₀' := by
      have hδ_le_r0' : δ_d ≤ r₀' :=
        hδ_d_le.trans (hr₁_le_r0.trans ((by linarith : r₀ / 2 ≤ r₀).trans
          ((min_le_left _ _).trans (min_le_left _ _))))
      exact Metric.ball_subset_ball hδ_le_r0' hp
    have h1 := hbnd_d p.1 (mem_ball_zero_iff.mpr hp_lt.1) (fun m hm1 hm2 ↦ by omega) p.2 hp_lt.2
    have hfac_p : h p = P p.1 p.2 * u p := by simpa [P] using (hr₀'_prop p hp_r0).1
    have hu_p : |u 0| / 2 ≤ |u p| := (hr₀'_prop p hp_r0).2
    have hP_le_h : |P p.1 p.2| ≤ |h p| / (|u 0| / 2) := by
      rw [le_div_iff₀ hc₀_pos, hfac_p, abs_mul]
      exact mul_le_mul_of_nonneg_left hu_p (abs_nonneg _)
    calc Metric.infDist p Z ^ N_d
        ≤ C_d * |P p.1 p.2| := h1
      _ ≤ C_d * (|h p| / (|u 0| / 2)) := mul_le_mul_of_nonneg_left hP_le_h hC_d_pos.le
      _ = C_d / (|u 0| / 2) * |h p| := by ring

/-- **Real-analytic Łojasiewicz comparison inequality** on any finite-dimensional real normed space
`E`: if `f, g ≥ 0` are real-analytic near `x₀` and `{f = 0} ⊆ {g = 0}` near `x₀`, then
`g ^ N ≤ C * f` near `x₀`. -/
theorem exists_lojasiewicz_comparison {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f g : E → ℝ} {x₀ : E}
    (hf : AnalyticAt ℝ f x₀) (hg : AnalyticAt ℝ g x₀)
    (hf_nn : ∀ᶠ x in 𝓝 x₀, 0 ≤ f x) (hg_nn : ∀ᶠ x in 𝓝 x₀, 0 ≤ g x)
    (hzero : ∀ᶠ x in 𝓝 x₀, f x = 0 → g x = 0) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 1 ≤ N ∧ ∀ᶠ x in 𝓝 x₀, g x ^ N ≤ C * f x := by
  by_cases hf0 : f x₀ = 0
  · let e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] E :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    let f₀ : (Fin (Module.finrank ℝ E) → ℝ) → ℝ := fun y ↦ f (x₀ + e y)
    have hf₀_an : AnalyticAt ℝ f₀ 0 :=
      hf.comp_of_eq (analyticAt_const.add (e.toContinuousLinearMap.analyticAt 0)) (by simp)
    have hf₀0 : f₀ 0 = 0 := by simp [f₀, hf0]
    obtain ⟨δ₀, C₀, N, hδ₀, hC₀, hN, hbnd₀⟩ :=
      exists_lojasiewicz_dist_bound_pi (Module.finrank ℝ E) f₀ hf₀_an hf₀0
    obtain ⟨δ₁, C₁, hδ₁, hC₁, hbnd₁⟩ :=
      lojasiewicz_dist_bound_of_equiv e (fun w ↦ f (x₀ + w)) hδ₀ hC₀ hbnd₀
    obtain ⟨r_lip, K_g, hr_lip, hKg_nn, hlip_g⟩ := analyticAt_exists_lipschitz_ball hg
    obtain ⟨r_ev, hr_ev, h_ev⟩ := Metric.eventually_nhds_iff_ball.mp
      ((hf_nn.and hg_nn).and (hzero.and hf.eventually_analyticAt))
    let r : ℝ := min (min δ₁ r_lip) r_ev / 3
    have hr_pos : 0 < r := by dsimp only [r]; positivity
    have h2r_lt_lip : 2 * r < r_lip := by
      dsimp only [r]; linarith [(min_le_left (min δ₁ r_lip) r_ev).trans (min_le_right _ _)]
    have h2r_lt_ev : 2 * r < r_ev := by
      dsimp only [r]; linarith [min_le_right (min δ₁ r_lip) r_ev]
    have hr_lt_δ1 : r < δ₁ := by
      dsimp only [r]; linarith [(min_le_left (min δ₁ r_lip) r_ev).trans (min_le_left _ _)]
    refine ⟨(K_g + 1) ^ N * C₁, N, by positivity, hN, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x₀ hr_pos] with x hx
    let S_loc : Set E := {z | f z = 0} ∩ closedBall x₀ (2 * r)
    have hS_ne : S_loc.Nonempty := ⟨x₀, hf0, mem_closedBall_self (by linarith)⟩
    have hf_cont : ContinuousOn f (closedBall x₀ (2 * r)) := fun z hz ↦
      (h_ev z (Metric.closedBall_subset_ball h2r_lt_ev hz)).2.2.continuousAt.continuousWithinAt
    have hS_comp : IsCompact S_loc := by
      have hcl : IsClosed S_loc := by
        have : S_loc = closedBall x₀ (2 * r) ∩ f ⁻¹' {0} := Set.inter_comm _ _
        rw [this]
        exact hf_cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
      exact (isCompact_closedBall x₀ (2 * r)).of_isClosed_subset hcl inter_subset_right
    obtain ⟨z, hz_mem, hz_dist⟩ := hS_comp.exists_infDist_eq_dist hS_ne x
    have hne_f : Nonempty {w : E | f w = 0} := ⟨⟨x₀, hf0⟩⟩
    have hne_f0 : Nonempty {w : E | f (x₀ + w) = 0} := ⟨⟨0, by simpa using hf0⟩⟩
    have hinf_eq : Metric.infDist x S_loc = Metric.infDist x {w | f w = 0} := by
      refine le_antisymm ?_ (Metric.infDist_le_infDist_of_subset inter_subset_left hS_ne)
      conv_rhs => rw [Metric.infDist_eq_iInf]
      refine le_ciInf fun ⟨w, hw⟩ ↦ ?_
      by_cases hw_ball : w ∈ closedBall x₀ (2 * r)
      · exact Metric.infDist_le_dist_of_mem ⟨hw, hw_ball⟩
      · have hx_lt : dist x x₀ < r := mem_ball.mp hx
        have hw_gt : 2 * r < dist w x₀ := by simpa [mem_closedBall] using hw_ball
        have htri := dist_triangle w x x₀
        rw [dist_comm w x] at htri
        calc Metric.infDist x S_loc
            ≤ dist x x₀ := Metric.infDist_le_dist_of_mem ⟨hf0, mem_closedBall_self (by linarith)⟩
          _ ≤ dist x w := by linarith
    have hz_ev := h_ev z (Metric.closedBall_subset_ball h2r_lt_ev hz_mem.2)
    have hgz : g z = 0 := hz_ev.2.1 hz_mem.1
    have hx_ev := h_ev x (Metric.ball_subset_ball (by linarith) hx)
    have hgx_le : g x ≤ (K_g + 1) * Metric.infDist (x - x₀) {w | f (x₀ + w) = 0} := by
      have hshift_inf : Metric.infDist (x - x₀) {w | f (x₀ + w) = 0} =
          Metric.infDist x {w | f w = 0} := by
        refine le_antisymm ?_ ?_
        · conv_rhs => rw [Metric.infDist_eq_iInf]
          refine le_ciInf fun ⟨w, hw⟩ ↦ ?_
          have hmem : w - x₀ ∈ {u | f (x₀ + u) = 0} := by simpa using hw
          calc Metric.infDist (x - x₀) {u | f (x₀ + u) = 0}
              ≤ dist (x - x₀) (w - x₀) := Metric.infDist_le_dist_of_mem hmem
            _ = dist x w := by simp [dist_eq_norm]
        · conv_rhs => rw [Metric.infDist_eq_iInf]
          refine le_ciInf fun ⟨w, hw⟩ ↦ ?_
          have hmem : x₀ + w ∈ {u | f u = 0} := hw
          calc Metric.infDist x {u | f u = 0}
              ≤ dist x (x₀ + w) := Metric.infDist_le_dist_of_mem hmem
            _ = dist (x - x₀) w := by simp [dist_eq_norm, sub_sub]
      rw [hshift_inf, ← hinf_eq, hz_dist, dist_eq_norm]
      calc g x = |g x - g z| := by rw [hgz, sub_zero, abs_of_nonneg hx_ev.1.2]
        _ ≤ K_g * ‖x - z‖ := hlip_g x (Metric.ball_subset_ball (by linarith) hx) z
            (Metric.closedBall_subset_ball h2r_lt_lip hz_mem.2)
        _ ≤ (K_g + 1) * ‖x - z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hx_sub : x - x₀ ∈ ball (0 : E) δ₁ := by
      rw [mem_ball_zero_iff, ← dist_eq_norm]; exact (mem_ball.mp hx).trans hr_lt_δ1
    have hinf_pow := hbnd₁ (x - x₀) hx_sub
    rw [show |f (x₀ + (x - x₀))| = f x by rw [add_sub_cancel, abs_of_nonneg hx_ev.1.1]] at hinf_pow
    calc g x ^ N ≤ ((K_g + 1) * Metric.infDist (x - x₀) {w | f (x₀ + w) = 0}) ^ N :=
          pow_le_pow_left₀ hx_ev.1.2 hgx_le N
      _ = (K_g + 1) ^ N * Metric.infDist (x - x₀) {w | f (x₀ + w) = 0} ^ N := mul_pow _ _ _
      _ ≤ (K_g + 1) ^ N * (C₁ * f x) := mul_le_mul_of_nonneg_left hinf_pow (by positivity)
      _ = ((K_g + 1) ^ N * C₁) * f x := by ring
  · have hf0_pos : 0 < f x₀ := lt_of_le_of_ne hf_nn.self_of_nhds (Ne.symm hf0)
    have hf_ge := hf.continuousAt.eventually (Ici_mem_nhds (show f x₀ / 2 < f x₀ by linarith))
    have hg_le := hg.continuousAt.eventually (Iic_mem_nhds (show g x₀ < g x₀ + 1 by linarith))
    set C : ℝ := (max (g x₀ + 1) 1) / (f x₀ / 2)
    refine ⟨C, 1, div_pos (by positivity) (by linarith), le_rfl, ?_⟩
    filter_upwards [hf_ge, hg_le] with x hfx hgx
    rw [pow_one]
    calc g x ≤ max (g x₀ + 1) 1 := hgx.trans (le_max_left _ _)
      _ = C * (f x₀ / 2) := (div_mul_cancel₀ _ (by linarith)).symm
      _ ≤ C * f x := mul_le_mul_of_nonneg_left hfx (div_nonneg (by positivity) (by linarith))

/-- Corollary: if `f ≥ 0` is real-analytic at `0` on a finite-dimensional real normed space `E`
and vanishes only at `0` near `0`, then `‖x‖ ^ (2 * N) ≤ C * f x` near `0`. -/
theorem exists_lojasiewicz_zero_at_origin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : AnalyticAt ℝ f 0)
    (hf_nn : ∀ᶠ x in 𝓝 (0 : E), 0 ≤ f x)
    (hzero : ∀ᶠ x in 𝓝 (0 : E), f x = 0 → x = 0) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 1 ≤ N ∧ ∀ᶠ x in 𝓝 (0 : E), ‖x‖ ^ (2 * N) ≤ C * f x := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let g : E → ℝ := fun x ↦ ∑ i, (e x i) ^ 2
  have hg_an : AnalyticAt ℝ g 0 := Finset.analyticAt_fun_sum _ fun i _ ↦
    (((ContinuousLinearMap.proj (R := ℝ) i).comp e.toContinuousLinearMap).analyticAt 0).pow 2
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hg_zero : ∀ᶠ x in 𝓝 (0 : E), f x = 0 → g x = 0 :=
    hzero.mono fun x hx hfx ↦ by simp [g, hx hfx]
  obtain ⟨C₀, N, hC₀, hN, hbnd⟩ :=
    exists_lojasiewicz_comparison hf hg_an hf_nn (.of_forall hg_nn) hg_zero
  set M : ℝ := ‖(e.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)‖ + 1
  have hnorm_le : ∀ x : E, ‖x‖ ^ 2 ≤ M ^ 2 * g x := fun x ↦ by
    have he_norm : ‖e x‖ ^ 2 ≤ g x := by
      by_cases h0 : ‖e x‖ = 0
      · rw [h0, zero_pow (by norm_num)]; exact hg_nn x
      · have hfin : (Finset.univ : Finset (Fin (Module.finrank ℝ E))).Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hsub : Subsingleton (Fin (Module.finrank ℝ E) → ℝ) :=
            ⟨fun _ _ ↦ funext fun i ↦ (Finset.notMem_empty i (hemp ▸ Finset.mem_univ i)).elim⟩
          exact h0 (by rw [Subsingleton.elim (e x) 0, norm_zero])
        obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' hfin (fun i ↦ ‖e x i‖₊)
        have hni : ‖e x‖ = |e x i| := by
          rw [Pi.norm_def, ← Finset.sup'_eq_sup hfin, hi]; simp [Real.norm_eq_abs]
        rw [hni, sq_abs]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (e x j)) (Finset.mem_univ i)
    calc ‖x‖ ^ 2 = ‖e.symm (e x)‖ ^ 2 := by rw [e.symm_apply_apply]
      _ ≤ (M * ‖e x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
            ((e.symm.toContinuousLinearMap.le_opNorm (e x)).trans
              (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) 2
      _ = M ^ 2 * ‖e x‖ ^ 2 := mul_pow _ _ _
      _ ≤ M ^ 2 * g x := mul_le_mul_of_nonneg_left he_norm (sq_nonneg _)
  refine ⟨M ^ (2 * N) * C₀, N, by positivity, hN, ?_⟩
  filter_upwards [hbnd] with x hx
  calc ‖x‖ ^ (2 * N) = (‖x‖ ^ 2) ^ N := by rw [pow_mul]
    _ ≤ (M ^ 2 * g x) ^ N := pow_le_pow_left₀ (sq_nonneg _) (hnorm_le x) N
    _ = M ^ (2 * N) * g x ^ N := by rw [mul_pow, ← pow_mul]
    _ ≤ M ^ (2 * N) * (C₀ * f x) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = (M ^ (2 * N) * C₀) * f x := by ring

end Complex
