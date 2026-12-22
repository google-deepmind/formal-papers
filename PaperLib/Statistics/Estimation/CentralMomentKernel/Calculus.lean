module

public import PaperLib.Statistics.Estimation.CentralMomentKernel.Basic

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Partial Derivatives, Euler Homogeneity, and Two-Point Boundary Values of Heffernan's Kernel

This module develops the differential calculus and two-value boundary evaluations of Heffernan's
central moment kernel `PaperLib.ProbabilityTheory.heffernanKernel`:

- Continuity and everywhere Fréchet differentiability (`continuous_heffernanKernel`,
  `differentiable_heffernanKernel`).
- Exact partial-derivative recurrence (`hasDerivAt_heffernanKernel_update`):
  $\partial_{x_j} \psi_{k+1}(x) = \prod_{m \ne j} (x_j - x_m) - \psi_k(x_{-j})$ (`1 ≤ k`).
- Euler homogeneity (`euler_heffernanKernel_eq`, `euler_heffernanKernel_sub_one`).
- Exact two-value Beta-integral boundary evaluation (`heffernanKernel_twoPoint`,
  `heffernanKernel_twoPoint_prefix`):
  $\psi_k(a^i, b^{k-i}) = (-1)^{1+i} \binom{k}{i}^{-1} (a - b)^k$ (`1 ≤ i < k`).
- Explicit degree-`3` middle-coordinate partial derivative identity and bounds
  (`hasDerivAt_heffernanKernel_three_mid`, `heffernanKernel_three_mid_deriv_bounds`).

## Main results

- `PaperLib.ProbabilityTheory.continuous_heffernanKernel`,
  `PaperLib.ProbabilityTheory.differentiable_heffernanKernel`,
  `PaperLib.ProbabilityTheory.hasDerivAt_heffernanKernel_update`,
  `PaperLib.ProbabilityTheory.euler_heffernanKernel_eq`,
  `PaperLib.ProbabilityTheory.euler_heffernanKernel_sub_one`.
- `PaperLib.ProbabilityTheory.heffernanKernel_twoPoint`,
  `PaperLib.ProbabilityTheory.heffernanKernel_twoPoint_prefix`.
- `PaperLib.ProbabilityTheory.hasDerivAt_heffernanKernel_three_mid`,
  `PaperLib.ProbabilityTheory.heffernanKernel_three_mid_deriv_bounds`.

## References

- P. M. Heffernan, *Unbiased Estimation of Central Moments by using U-statistics*,
  J. R. Statist. Soc. B **59** (1997), no. 4, 861–863, DOI: `10.1111/1467-9868.00102`.
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998,
  ISBN `978-0-521-78450-4`, DOI: `10.1017/cbo9780511802256`.
* Li Tuobang, *Robust estimations from distribution structures: II. Central Moments*,
  arXiv:2403.14570 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Finset
open scoped BigOperators Interval

namespace PaperLib.ProbabilityTheory

/-! ### 1. Continuity, Differentiability, Partial Derivatives, and Euler Homogeneity -/

section PartialDerivative

/-- For every `k : ℕ`, `heffernanKernel k` is continuous on `Fin k → ℝ`. -/
theorem continuous_heffernanKernel (k : ℕ) : Continuous (heffernanKernel k) := by
  have hfun : heffernanKernel k = fun x ↦
      ∑ j ∈ Finset.range (k - 1),
          ((-1 : ℝ) ^ j / ((k - j : ℕ) : ℝ)) *
            ∑ i₁ : Fin k, ∑ s ∈ (Finset.univ.erase i₁).powersetCard j,
              x i₁ ^ (k - j) * ∏ m ∈ s, x m
        + (-1 : ℝ) ^ (k - 1) * ((k : ℝ) - 1) * ∏ i : Fin k, x i :=
    funext (heffernanKernel_def k)
  rw [hfun]
  fun_prop

/-- For every `k : ℕ`, `heffernanKernel k` is everywhere Fréchet differentiable over `ℝ`. -/
theorem differentiable_heffernanKernel (k : ℕ) : Differentiable ℝ (heffernanKernel k) := by
  have hfun : heffernanKernel k = fun x ↦
      ∑ j ∈ Finset.range (k - 1),
          ((-1 : ℝ) ^ j / ((k - j : ℕ) : ℝ)) *
            ∑ i₁ : Fin k, ∑ s ∈ (Finset.univ.erase i₁).powersetCard j,
              x i₁ ^ (k - j) * ∏ m ∈ s, x m
        + (-1 : ℝ) ^ (k - 1) * ((k : ℝ) - 1) * ∏ i : Fin k, x i :=
    funext (heffernanKernel_def k)
  rw [hfun]
  fun_prop

private lemma heffernanKernel_update_affine {k : ℕ} (j : Fin (k + 1)) (c : ℝ)
    (x : Fin (k + 1) → ℝ) (t : ℝ) :
    heffernanKernel (k + 1) (Function.update x j t) =
      (∫ u in c..t, ∏ m ∈ Finset.univ.erase j, (u - x m))
        + (∑ i ∈ Finset.univ.erase j,
            (∫ u in c..x i, u * ∏ m ∈ (Finset.univ.erase i).erase j, (u - x m)))
        + (∑ i ∈ Finset.univ.erase j,
            (-(∫ u in c..x i, ∏ m ∈ (Finset.univ.erase i).erase j, (u - x m)))) * t
        + (c * ∏ m ∈ Finset.univ.erase j, (c - x m))
        - (∏ m ∈ Finset.univ.erase j, (c - x m)) * t := by
  rw [heffernanKernel_eq_sum_intervalIntegral (Nat.le_add_left 1 k) c (Function.update x j t),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hj_term :
      ∫ u in c..Function.update x j t j,
        ∏ m ∈ Finset.univ.erase j, (u - Function.update x j t m) =
      ∫ u in c..t, ∏ m ∈ Finset.univ.erase j, (u - x m) := by
    rw [Function.update_self]
    refine intervalIntegral.integral_congr fun u _ ↦ Finset.prod_congr rfl fun m hm ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hm).1]
  have hi_term : ∀ i ∈ Finset.univ.erase j,
      ∫ u in c..Function.update x j t i,
        ∏ m ∈ Finset.univ.erase i, (u - Function.update x j t m) =
      (∫ u in c..x i, u * ∏ m ∈ (Finset.univ.erase i).erase j, (u - x m)) -
        t * ∫ u in c..x i, ∏ m ∈ (Finset.univ.erase i).erase j, (u - x m) := by
    intro i hi
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have hji : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Function.update_of_ne hij]
    have hc1 : Continuous (fun u : ℝ ↦ u * ∏ m ∈ (Finset.univ.erase i).erase j, (u - x m)) := by
      fun_prop
    have hc2 : Continuous (fun u : ℝ ↦ t * ∏ m ∈ (Finset.univ.erase i).erase j, (u - x m)) := by
      fun_prop
    have hint1 := hc1.intervalIntegrable (μ := volume) c (x i)
    have hint2 := hc2.intervalIntegrable (μ := volume) c (x i)
    have hcongr : ∫ u in c..x i, ∏ m ∈ Finset.univ.erase i, (u - Function.update x j t m) =
        ∫ u in c..x i,
          (u * ∏ m ∈ (Finset.univ.erase i).erase j, (u - x m) -
            t * ∏ m ∈ (Finset.univ.erase i).erase j, (u - x m)) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun m ↦ u - Function.update x j t m) hji,
        Function.update_self]
      have hrest : ∏ m ∈ (Finset.univ.erase i).erase j, (u - Function.update x j t m) =
          ∏ m ∈ (Finset.univ.erase i).erase j, (u - x m) :=
        Finset.prod_congr rfl fun m hm ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hm).1]
      rw [hrest]
      ring
    rw [hcongr, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
  have hprod_c : ∏ m ∈ Finset.univ.erase j, (c - Function.update x j t m) =
      ∏ m ∈ Finset.univ.erase j, (c - x m) :=
    Finset.prod_congr rfl fun m hm ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hm).1]
  rw [hj_term, Finset.sum_congr rfl hi_term, Finset.sum_sub_distrib, Function.update_self, hprod_c,
    Finset.sum_neg_distrib]
  simp_rw [← Finset.mul_sum]
  ring

private lemma heffernanKernel_succAbove_eq {k : ℕ} (hk : 1 ≤ k) (j : Fin (k + 1)) (c : ℝ)
    (x : Fin (k + 1) → ℝ) :
    heffernanKernel k (x ∘ j.succAbove) =
      (∑ i ∈ Finset.univ.erase j,
          ∫ u in c..x i, ∏ m ∈ (Finset.univ.erase i).erase j, (u - x m)) +
        ∏ m ∈ Finset.univ.erase j, (c - x m) := by
  rw [heffernanKernel_eq_sum_intervalIntegral hk c (x ∘ j.succAbove)]
  have hsum : ∑ r : Fin k,
      ∫ u in c..(x ∘ j.succAbove) r, ∏ s ∈ Finset.univ.erase r, (u - (x ∘ j.succAbove) s) =
      ∑ i ∈ Finset.univ.erase j,
        ∫ u in c..x i, ∏ m ∈ (Finset.univ.erase i).erase j, (u - x m) := by
    refine Finset.sum_bij (fun r _ ↦ j.succAbove r) ?_ ?_ ?_ ?_
    · intro r _
      exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne j r, Finset.mem_univ _⟩
    · intro r₁ _ r₂ _ h
      exact j.succAbove_right_injective h
    · intro i hi
      rcases Fin.exists_succAbove_eq (Finset.mem_erase.mp hi).1 with ⟨r, hr⟩
      exact ⟨r, Finset.mem_univ r, hr⟩
    · intro r _
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      refine Finset.prod_bij (fun s _ ↦ j.succAbove s) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_erase] at hs ⊢
        exact ⟨Fin.succAbove_ne j s, Finset.mem_erase.mpr
          ⟨j.succAbove_right_injective.ne hs.1, Finset.mem_univ _⟩⟩
      · intro s₁ _ s₂ _ h
        exact j.succAbove_right_injective h
      · intro m hm
        rw [Finset.mem_erase, Finset.mem_erase] at hm
        rcases Fin.exists_succAbove_eq hm.1 with ⟨s, hs⟩
        refine ⟨s, Finset.mem_erase.mpr ⟨fun hsr ↦ hm.2.1 (by rw [← hs, hsr]),
          Finset.mem_univ _⟩, hs⟩
      · intro s _
        rfl
  have hprod : ∏ r : Fin k, (c - (x ∘ j.succAbove) r) =
      ∏ m ∈ Finset.univ.erase j, (c - x m) := by
    refine Finset.prod_bij (fun r _ ↦ j.succAbove r) ?_ ?_ ?_ ?_
    · intro r _
      exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne j r, Finset.mem_univ _⟩
    · intro r₁ _ r₂ _ h
      exact j.succAbove_right_injective h
    · intro m hm
      rcases Fin.exists_succAbove_eq (Finset.mem_erase.mp hm).1 with ⟨r, hr⟩
      exact ⟨r, Finset.mem_univ r, hr⟩
    · intro r _
      rfl
  rw [hsum, hprod]

/-- **Partial derivative formula for `heffernanKernel`**: for `1 ≤ k`,
$\partial_{x_j} \psi_{k+1}(x) = \prod_{m \ne j} (x_j - x_m) - \psi_k(x_{-j})$. -/
theorem hasDerivAt_heffernanKernel_update {k : ℕ} (hk : 1 ≤ k) (x : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) :
    HasDerivAt (fun t ↦ heffernanKernel (k + 1) (Function.update x j t))
      ((∏ m ∈ Finset.univ.erase j, (x j - x m)) - heffernanKernel k (x ∘ j.succAbove))
      (x j) := by
  let C₀ : ℝ := ∑ i ∈ Finset.univ.erase j,
    ∫ u in (0 : ℝ)..x i, u * ∏ m ∈ (Finset.univ.erase i).erase j, (u - x m)
  have hfn : (fun t ↦ heffernanKernel (k + 1) (Function.update x j t)) = fun t ↦
      ((∫ u in (0 : ℝ)..t, ∏ m ∈ Finset.univ.erase j, (u - x m)) + C₀) -
        heffernanKernel k (x ∘ j.succAbove) * t := by
    ext t
    rw [heffernanKernel_update_affine j 0 x t, heffernanKernel_succAbove_eq hk j 0 x,
      Finset.sum_neg_distrib]
    dsimp [C₀]
    ring
  rw [hfn]
  have hcont_p : Continuous (fun u : ℝ ↦ ∏ m ∈ Finset.univ.erase j, (u - x m)) := by fun_prop
  have hd_int : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, ∏ m ∈ Finset.univ.erase j, (u - x m))
      (∏ m ∈ Finset.univ.erase j, (x j - x m)) (x j) :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont_p.intervalIntegrable (μ := volume) 0 (x j))
      hcont_p.stronglyMeasurable.stronglyMeasurableAtFilter
      hcont_p.continuousAt
  have hd_lin : HasDerivAt (fun t ↦ heffernanKernel k (x ∘ j.succAbove) * t)
      (heffernanKernel k (x ∘ j.succAbove) * 1) (x j) :=
    (hasDerivAt_id (x j)).const_mul (heffernanKernel k (x ∘ j.succAbove))
  have hd_tot := (hd_int.add_const C₀).sub hd_lin
  convert hd_tot using 1
  ring

/-- **Euler homogeneity identity** for `heffernanKernel`: for `1 ≤ k`,
`(k + 1) * ψ_{k+1}(x) = ∑ j, x_j * ∂_{x_j} ψ_{k+1}(x)`. -/
theorem euler_heffernanKernel_eq {k : ℕ} (hk : 1 ≤ k) (x : Fin (k + 1) → ℝ) :
    ((k + 1 : ℕ) : ℝ) * heffernanKernel (k + 1) x =
      ∑ j : Fin (k + 1), x j *
        ((∏ m ∈ Finset.univ.erase j, (x j - x m)) - heffernanKernel k (x ∘ j.succAbove)) := by
  let D := fderiv ℝ (heffernanKernel (k + 1)) x
  have hfderiv : HasFDerivAt (heffernanKernel (k + 1)) D x :=
    (differentiable_heffernanKernel (k + 1) x).hasFDerivAt
  have hD_single : ∀ j : Fin (k + 1), D (Pi.single j (1 : ℝ)) =
      (∏ m ∈ Finset.univ.erase j, (x j - x m)) - heffernanKernel k (x ∘ j.succAbove) := by
    intro j
    have hcomp : HasDerivAt (fun t ↦ heffernanKernel (k + 1) (Function.update x j t))
        (D (Pi.single j (1 : ℝ))) (x j) :=
      hfderiv.comp_hasDerivAt_of_eq (x j) (hasDerivAt_update x j (x j))
        (Function.update_eq_self j x).symm
    exact hcomp.unique (hasDerivAt_heffernanKernel_update hk x j)
  have hray : HasDerivAt (fun s : ℝ ↦ (fun i : Fin (k + 1) ↦ s * x i)) x 1 := by
    rw [hasDerivAt_pi]
    intro i
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (x i)
  have hd_lhs : HasDerivAt (fun s : ℝ ↦ heffernanKernel (k + 1) (fun i ↦ s * x i)) (D x) 1 :=
    hfderiv.comp_hasDerivAt_of_eq 1 hray (funext fun i ↦ (one_mul (x i)).symm)
  have hfn_eq : (fun s : ℝ ↦ heffernanKernel (k + 1) (fun i ↦ s * x i)) =
      fun s : ℝ ↦ s ^ (k + 1) * heffernanKernel (k + 1) x :=
    funext fun s ↦ heffernanKernel_const_mul (Nat.le_add_left 1 k) s x
  have hd_rhs : HasDerivAt (fun s : ℝ ↦ heffernanKernel (k + 1) (fun i ↦ s * x i))
      (((k + 1 : ℕ) : ℝ) * heffernanKernel (k + 1) x) 1 := by
    rw [hfn_eq]
    simpa using (hasDerivAt_pow (k + 1) (1 : ℝ)).mul_const (heffernanKernel (k + 1) x)
  rw [hd_rhs.unique hd_lhs]
  conv_lhs => rw [pi_eq_sum_univ' x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [D.map_smul, smul_eq_mul, hD_single j]

/-- Shifted Euler identity anchored at `1`: for `1 ≤ k`,
`(k + 1) * ψ_{k+1}(x) = ∑ j, (x_j - 1) * ∂_{x_j} ψ_{k+1}(x)`. -/
theorem euler_heffernanKernel_sub_one {k : ℕ} (hk : 1 ≤ k) (x : Fin (k + 1) → ℝ) :
    ((k + 1 : ℕ) : ℝ) * heffernanKernel (k + 1) x =
      ∑ j : Fin (k + 1), (x j - 1) *
        ((∏ m ∈ Finset.univ.erase j, (x j - x m)) - heffernanKernel k (x ∘ j.succAbove)) := by
  have h := euler_heffernanKernel_eq hk (fun i ↦ x i + (-1))
  rw [heffernanKernel_add_const (Nat.le_add_left 1 k) (-1) x] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (fun i ↦ x i + (-1)) ∘ j.succAbove = fun r ↦ (x ∘ j.succAbove) r + (-1) := rfl
  rw [hsub, heffernanKernel_add_const hk (-1) (x ∘ j.succAbove)]
  have hp : ∏ m ∈ Finset.univ.erase j, ((x j + -1) - (x m + -1)) =
      ∏ m ∈ Finset.univ.erase j, (x j - x m) :=
    Finset.prod_congr rfl fun m _ ↦ by ring
  rw [hp]
  ring

end PartialDerivative

/-! ### 2. Exact Two-Point Boundary Evaluation -/

section TwoPoint

private lemma beta_poly_integral_eq (i q : ℕ) :
    ((i + q + 1 : ℕ) : ℝ) * (((i + q).choose i : ℕ) : ℝ) *
      (∫ t in (0 : ℝ)..1, t ^ i * (1 - t) ^ q) = 1 := by
  induction q generalizing i with
  | zero =>
    simp only [Nat.add_zero, Nat.choose_self, Nat.cast_one, mul_one, pow_zero]
    rw [integral_pow]
    have hpos : (i : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.cast_add, Nat.cast_one, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    exact mul_div_cancel₀ 1 hpos
  | succ q ih =>
    have hderiv : ∀ t : ℝ, HasDerivAt
        (fun u : ℝ ↦ -(u ^ (i + 1) / ((i + 1 : ℕ) : ℝ)) * (1 - u) ^ (q + 1))
        (-(t ^ i * (1 - t) ^ (q + 1)) +
          (((q + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) * (t ^ (i + 1) * (1 - t) ^ q)) t := by
      intro t
      have h1 : HasDerivAt (fun u : ℝ ↦ -(u ^ (i + 1) / ((i + 1 : ℕ) : ℝ))) (-(t ^ i)) t := by
        have hp := (hasDerivAt_pow (i + 1) t).div_const ((i + 1 : ℕ) : ℝ)
        have hne : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hval : ((i + 1 : ℕ) : ℝ) * t ^ (i + 1 - 1) / ((i + 1 : ℕ) : ℝ) = t ^ i := by
          rw [Nat.add_sub_cancel, mul_div_cancel_left₀ _ hne]
        rw [hval] at hp
        exact hp.neg
      have h2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ (q + 1))
          (-(((q + 1 : ℕ) : ℝ) * (1 - t) ^ q)) t := by
        have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (0 - 1) t :=
          (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        have hp := hsub.pow (q + 1)
        convert hp using 1
        simp only [Nat.add_sub_cancel]
        ring
      have hmul := h1.mul h2
      convert hmul using 1
      ring
    have hcont : Continuous (fun t : ℝ ↦
        -(t ^ i * (1 - t) ^ (q + 1)) +
          (((q + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) * (t ^ (i + 1) * (1 - t) ^ q)) := by
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ ↦ hderiv t) (hcont.intervalIntegrable (μ := volume) 0 1)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero _), zero_div, neg_zero, zero_mul] at hftc
    have hc1 : Continuous (fun t : ℝ ↦ -(t ^ i * (1 - t) ^ (q + 1))) := by fun_prop
    have hc2 : Continuous (fun t : ℝ ↦
        (((q + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) * (t ^ (i + 1) * (1 - t) ^ q)) := by fun_prop
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable (μ := volume) 0 1)
      (hc2.intervalIntegrable (μ := volume) 0 1),
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hftc
    have hstep : ∫ t in (0 : ℝ)..1, t ^ i * (1 - t) ^ (q + 1) =
        (((q + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) *
          ∫ t in (0 : ℝ)..1, t ^ (i + 1) * (1 - t) ^ q := by
      linarith
    have hch : (i + 1) * (i + q + 1).choose (i + 1) = (q + 1) * (i + q + 1).choose i := by
      have h2 := Nat.choose_succ_right_eq (i + q + 1) i
      have hsub : i + q + 1 - i = q + 1 := by omega
      rw [hsub] at h2
      linarith
    have hch_r : ((i + q + 1).choose i : ℝ) * (((q + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) =
        ((i + q + 1).choose (i + 1) : ℝ) := by
      have hi1 : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hr : ((i + 1 : ℕ) : ℝ) * ((i + q + 1).choose (i + 1) : ℝ) =
          ((q + 1 : ℕ) : ℝ) * ((i + q + 1).choose i : ℝ) := by exact_mod_cast hch
      field_simp [hi1]
      linarith
    have hidx : i + (q + 1) + 1 = (i + 1) + q + 1 := by omega
    have hidx2 : i + (q + 1) = i + q + 1 := by omega
    have hidx3 : i + q + 1 = (i + 1) + q := by omega
    rw [hstep, hidx, hidx2]
    calc
      (((i + 1) + q + 1 : ℕ) : ℝ) * (((i + q + 1).choose i : ℕ) : ℝ) *
          ((((q + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) *
            ∫ t in (0 : ℝ)..1, t ^ (i + 1) * (1 - t) ^ q)
        = (((i + 1) + q + 1 : ℕ) : ℝ) *
            ((((i + q + 1).choose i : ℝ) * (((q + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ))) *
              ∫ t in (0 : ℝ)..1, t ^ (i + 1) * (1 - t) ^ q) := by ring
      _ = (((i + 1) + q + 1 : ℕ) : ℝ) * ((((i + 1) + q).choose (i + 1) : ℕ) : ℝ) *
            ∫ t in (0 : ℝ)..1, t ^ (i + 1) * (1 - t) ^ q := by
          rw [hch_r, hidx3]
          ring
      _ = 1 := ih (i + 1)

/-- **Two-point boundary formula**: if `2 ≤ k` and `x : Fin k → ℝ` takes the value `a` on a
subset `s` with `1 ≤ s.card < k` and `b` on `sᶜ`, then
`heffernanKernel k x = (-1) ^ (1 + s.card) * (k.choose s.card)⁻¹ * (a - b) ^ k`. -/
theorem heffernanKernel_twoPoint {k : ℕ} (hk : 2 ≤ k) (s : Finset (Fin k))
    (hs_pos : 1 ≤ s.card) (hs_lt : s.card < k) (a b : ℝ) (x : Fin k → ℝ)
    (ha : ∀ m ∈ s, x m = a) (hb : ∀ m, m ∉ s → x m = b) :
    heffernanKernel k x = (-1 : ℝ) ^ (1 + s.card) * (k.choose s.card : ℝ)⁻¹ * (a - b) ^ k := by
  let x₀ : Fin k → ℝ := fun m ↦ if m ∈ s then 0 else 1
  have hx_aff : x = fun m ↦ (b - a) * x₀ m + a := by
    ext m
    by_cases hm : m ∈ s
    · simp [x₀, hm, ha m hm]
    · simp [x₀, hm, hb m hm]
  have hk1 : 1 ≤ k := by omega
  rw [hx_aff, heffernanKernel_affine hk1 (b - a) a x₀]
  obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp hs_pos
  rw [heffernanKernel_eq_sum_intervalIntegral hk1 0 x₀]
  have hprod0 : ∏ m : Fin k, (0 - x₀ m) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp [x₀, hm₀])
  rw [hprod0, add_zero, ← Finset.sum_add_sum_compl s]
  have hsum_s : ∑ m ∈ s, ∫ u in (0 : ℝ)..x₀ m, ∏ r ∈ Finset.univ.erase m, (u - x₀ r) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    simp [x₀, hm, intervalIntegral.integral_same]
  rw [hsum_s, zero_add]
  let i := s.card
  let q := k - 1 - i
  have hiq : i + q + 1 = k := by omega
  have hiq_m1 : i + q = k - 1 := by omega
  have hterm_sc : ∀ m ∈ sᶜ,
      ∫ u in (0 : ℝ)..x₀ m, ∏ r ∈ Finset.univ.erase m, (u - x₀ r) =
        (-1 : ℝ) ^ q * ∫ u in (0 : ℝ)..1, u ^ i * (1 - u) ^ q := by
    intro m hm
    have hms : m ∉ s := Finset.mem_compl.mp hm
    have hx0m : x₀ m = 1 := by simp [x₀, hms]
    rw [hx0m]
    have hintegrand : ∀ u : ℝ,
        ∏ r ∈ Finset.univ.erase m, (u - x₀ r) = (-1 : ℝ) ^ q * (u ^ i * (1 - u) ^ q) := by
      intro u
      have hsub_s : s ⊆ Finset.univ.erase m := fun r hr ↦
        Finset.mem_erase.mpr ⟨fun hrm ↦ hms (hrm ▸ hr), Finset.mem_univ r⟩
      have hunion : Finset.univ.erase m = s ∪ ((Finset.univ.erase m) \ s) :=
        (Finset.union_sdiff_of_subset hsub_s).symm
      rw [hunion, Finset.prod_union Finset.disjoint_sdiff]
      have hp1 : ∏ r ∈ s, (u - x₀ r) = u ^ i := by
        have hc : ∏ r ∈ s, (u - x₀ r) = ∏ _r ∈ s, u :=
          Finset.prod_congr rfl fun r hr ↦ by simp [x₀, hr]
        rw [hc, Finset.prod_const]
      have hcard_sd : ((Finset.univ.erase m) \ s).card = q := by
        rw [Finset.card_sdiff_of_subset hsub_s, Finset.card_erase_of_mem (Finset.mem_univ m),
          Finset.card_univ, Fintype.card_fin]
      have hp2 : ∏ r ∈ (Finset.univ.erase m) \ s, (u - x₀ r) = (-1 : ℝ) ^ q * (1 - u) ^ q := by
        have hc : ∏ r ∈ (Finset.univ.erase m) \ s, (u - x₀ r) =
            ∏ _r ∈ (Finset.univ.erase m) \ s, ((-1 : ℝ) * (1 - u)) := by
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hrs : r ∉ s := (Finset.mem_sdiff.mp hr).2
          simp only [x₀, hrs, ↓reduceIte]
          ring
        rw [hc, Finset.prod_const, hcard_sd, mul_pow]
      rw [hp1, hp2]
      ring
    simp_rw [hintegrand, intervalIntegral.integral_const_mul]
  rw [Finset.sum_congr rfl hterm_sc, Finset.sum_const, Finset.card_compl, Fintype.card_fin,
    nsmul_eq_mul]
  have hbeta := beta_poly_integral_eq i q
  rw [hiq, hiq_m1] at hbeta
  have hchoose : k * (k - 1).choose i = (k - i) * k.choose i := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
    have h := Nat.add_one_mul_choose_eq m (m - i)
    have h1 : m.choose (m - i) = m.choose i := Nat.choose_symm (by omega)
    have h2 : (m + 1).choose (m - i + 1) = (m + 1).choose i := by
      conv_rhs => rw [← Nat.choose_symm (by omega : i ≤ m + 1)]
      congr 1; omega
    have h3 : m - i + 1 = m + 1 - i := by omega
    rw [h1, h2, h3, Nat.mul_comm ((m + 1).choose i)] at h
    exact h
  have hchoose_r : (k : ℝ) * ((k - 1).choose i : ℝ) = ((k - i : ℕ) : ℝ) * (k.choose i : ℝ) := by
    exact_mod_cast hchoose
  rw [hchoose_r] at hbeta
  have hch_ne : (k.choose i : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : i ≤ k)).ne'
  have hint_val : ((k - i : ℕ) : ℝ) * (∫ u in (0 : ℝ)..1, u ^ i * (1 - u) ^ q) =
      (k.choose i : ℝ)⁻¹ := by
    field_simp [hch_ne]
    linarith
  have hx0_val : ((k - i : ℕ) : ℝ) * ((-1 : ℝ) ^ q * ∫ u in (0 : ℝ)..1, u ^ i * (1 - u) ^ q) =
      (-1 : ℝ) ^ q * (k.choose i : ℝ)⁻¹ := by
    calc
      ((k - i : ℕ) : ℝ) * ((-1 : ℝ) ^ q * ∫ u in (0 : ℝ)..1, u ^ i * (1 - u) ^ q) =
          (-1 : ℝ) ^ q * (((k - i : ℕ) : ℝ) * ∫ u in (0 : ℝ)..1, u ^ i * (1 - u) ^ q) := by ring
      _ = (-1 : ℝ) ^ q * (k.choose i : ℝ)⁻¹ := by rw [hint_val]
  rw [hx0_val]
  have hba : (b - a) ^ k = (-1 : ℝ) ^ k * (a - b) ^ k := by
    rw [show b - a = (-1 : ℝ) * (a - b) by ring, mul_pow]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ q = (-1 : ℝ) ^ (1 + i) := by
    rw [← pow_add]
    have hexp : k + q + (1 + i) = 2 * k := by omega
    have hmul1 : (-1 : ℝ) ^ (k + q) * (-1 : ℝ) ^ (1 + i) = 1 := by
      rw [← pow_add, hexp, pow_mul]
      norm_num
    have hpm : (-1 : ℝ) ^ (1 + i) * (-1 : ℝ) ^ (1 + i) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    linear_combination (-1 : ℝ) ^ (1 + i) * hmul1 - (-1 : ℝ) ^ (k + q) * hpm
  rw [hba]
  calc
    ((-1 : ℝ) ^ k * (a - b) ^ k) * ((-1 : ℝ) ^ q * (k.choose i : ℝ)⁻¹) =
        ((-1 : ℝ) ^ k * (-1 : ℝ) ^ q) * (k.choose i : ℝ)⁻¹ * (a - b) ^ k := by ring
    _ = (-1 : ℝ) ^ (1 + i) * (k.choose i : ℝ)⁻¹ * (a - b) ^ k := by rw [hsign]

/-- Prefix specialization of `heffernanKernel_twoPoint` for the canonical ordered two-value tuple
`(a, ..., a, b, ..., b)` with `i` copies of `a` (`1 ≤ i < k`). -/
theorem heffernanKernel_twoPoint_prefix {k i : ℕ} (hk : 2 ≤ k) (hi : 1 ≤ i) (hik : i < k)
    (a b : ℝ) :
    heffernanKernel k (fun m : Fin k ↦ if (m : ℕ) < i then a else b) =
      (-1 : ℝ) ^ (1 + i) * (k.choose i : ℝ)⁻¹ * (a - b) ^ k := by
  let s : Finset (Fin k) := Finset.univ.filter fun m : Fin k ↦ (m : ℕ) < i
  have hcard : s.card = i := by
    have hbij : s.card = (Finset.range i).card := by
      refine Finset.card_bij (fun m _ ↦ (m : ℕ)) ?_ ?_ ?_
      · intro m hm; exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
      · intro m₁ _ m₂ _ h; exact Fin.ext h
      · intro r hr
        have hr_lt : r < i := Finset.mem_range.mp hr
        exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_lt⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have h := heffernanKernel_twoPoint hk s (by omega) (by omega) a b
    (fun m : Fin k ↦ if (m : ℕ) < i then a else b)
    (fun m hm ↦ by simp [(Finset.mem_filter.mp hm).2])
    (fun m hm ↦ by
      have hnot : ¬ (m : ℕ) < i := fun hlt ↦ hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      simp [hnot])
  rwa [hcard] at h

end TwoPoint

/-! ### 3. Degree-`3` Middle-Coordinate Derivative Identity and Bounds -/

section DegreeThree

/-- **Middle-coordinate partial derivative of `heffernanKernel 3`**:
$\partial_{x_1} \psi_3(x_0, x_1, x_2) =
-x_0^2 / 2 - x_0 x_1 + 2 x_0 x_2 + x_1^2 - x_1 x_2 - x_2^2 / 2$. -/
theorem hasDerivAt_heffernanKernel_three_mid (x : Fin 3 → ℝ) :
    HasDerivAt (fun t ↦ heffernanKernel 3 (Function.update x 1 t))
      (-(x 0 ^ 2) / 2 - x 0 * x 1 + 2 * x 0 * x 2 + x 1 ^ 2 - x 1 * x 2 - x 2 ^ 2 / 2)
      (x 1) := by
  have hd := hasDerivAt_heffernanKernel_update (by decide : 1 ≤ 2) x 1
  have herase : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have hval : (∏ m ∈ Finset.univ.erase (1 : Fin 3), (x 1 - x m)) -
      heffernanKernel 2 (x ∘ (1 : Fin 3).succAbove) =
      -(x 0 ^ 2) / 2 - x 0 * x 1 + 2 * x 0 * x 2 + x 1 ^ 2 - x 1 * x 2 - x 2 ^ 2 / 2 := by
    rw [herase, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), heffernanKernel_two]
    have hs0 : (x ∘ (1 : Fin 3).succAbove) 0 = x 0 := rfl
    have hs1 : (x ∘ (1 : Fin 3).succAbove) 1 = x 2 := rfl
    rw [hs0, hs1]
    ring
  rwa [hval] at hd

/-- **Middle-coordinate derivative bounds for `heffernanKernel 3`**: whenever `x 0 ≤ x 1 ≤ x 2`,
$-(3 / 4) (x 0 - x 2)^2 \le \partial_{x_1} \psi_3(x) \le -(1 / 2) (x 0 - x 2)^2 \le 0$. -/
theorem heffernanKernel_three_mid_deriv_bounds {x : Fin 3 → ℝ}
    (h01 : x 0 ≤ x 1) (h12 : x 1 ≤ x 2) :
    -(3 / 4 : ℝ) * (x 0 - x 2) ^ 2 ≤
        -(x 0 ^ 2) / 2 - x 0 * x 1 + 2 * x 0 * x 2 + x 1 ^ 2 - x 1 * x 2 - x 2 ^ 2 / 2 ∧
      -(x 0 ^ 2) / 2 - x 0 * x 1 + 2 * x 0 * x 2 + x 1 ^ 2 - x 1 * x 2 - x 2 ^ 2 / 2 ≤
        -(1 / 2 : ℝ) * (x 0 - x 2) ^ 2 ∧
      -(1 / 2 : ℝ) * (x 0 - x 2) ^ 2 ≤ 0 := by
  have hid1 : (-(x 0 ^ 2) / 2 - x 0 * x 1 + 2 * x 0 * x 2 + x 1 ^ 2 - x 1 * x 2 - x 2 ^ 2 / 2) -
      (-(3 / 4 : ℝ) * (x 0 - x 2) ^ 2) = (x 1 - (x 0 + x 2) / 2) ^ 2 := by ring
  have hid2 : (-(1 / 2 : ℝ) * (x 0 - x 2) ^ 2) -
      (-(x 0 ^ 2) / 2 - x 0 * x 1 + 2 * x 0 * x 2 + x 1 ^ 2 - x 1 * x 2 - x 2 ^ 2 / 2) =
      (x 1 - x 0) * (x 2 - x 1) := by ring
  refine ⟨?_, ?_, ?_⟩
  · linarith [hid1, sq_nonneg (x 1 - (x 0 + x 2) / 2)]
  · linarith [hid2, mul_nonneg (sub_nonneg.mpr h01) (sub_nonneg.mpr h12)]
  · linarith [sq_nonneg (x 0 - x 2)]

end DegreeThree

end PaperLib.ProbabilityTheory
