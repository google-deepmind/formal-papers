module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import PaperLib.Probability.RandomMatrixUniversality.HermiteContour
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Cramér's Uniform Upper Bound for Hermite Polynomials and Hermite Functions

This module establishes Cramér's uniform upper bound for the probabilists' Hermite polynomials
`Polynomial.hermite n` and the orthonormal Hermite functions `TauCeti.hermiteFunction n`:
- `|TauCeti.hermiteFunction n x| ≤ 8` uniformly in `n : ℕ` and `x : ℝ`;
- `|Polynomial.aeval x (Polynomial.hermite n)| ≤ 12 * √(n!) * exp (x ^ 2 / 4)` uniformly in
  `n : ℕ` and `x : ℝ`;
together with existential versions and non-vacuity / sharpness witnesses showing that neither the
Gaussian factor `exp (x ^ 2 / 4)` nor the factorial scaling `√(n!)` can be dropped.

## Main declarations

* `ProbabilityTheory.abs_hermiteFunction_le`: explicit uniform Cramér bound
  `|TauCeti.hermiteFunction n x| ≤ 8` for all `n : ℕ` and `x : ℝ`.
* `ProbabilityTheory.exists_uniform_bound_hermiteFunction`: existential uniform bound
  `∃ C > 0, ∀ n x, |TauCeti.hermiteFunction n x| ≤ C`.
* `Polynomial.abs_aeval_hermite_le`: explicit Cramér inequality
  `|Polynomial.aeval x (Polynomial.hermite n)| ≤ 12 * √(n!) * exp (x ^ 2 / 4)` for all `n : ℕ`
  and `x : ℝ`.
* `Polynomial.exists_cramer_bound_hermite`: existential Cramér inequality for `Polynomial.hermite`.
* `ProbabilityTheory.hermiteFunction_zero_zero_pos`: non-vacuity witness
  `0 < TauCeti.hermiteFunction 0 0`.
* `Polynomial.hermite_two_unbounded`: sharpness witness showing `|aeval x (hermite 2)|` is
  unbounded in `x : ℝ` without the Gaussian factor `exp (x ^ 2 / 4)`.
* `Polynomial.hermite_even_zero_unbounded`: sharpness witness showing `|aeval 0 (hermite (2 * k))|`
  is unbounded in `k : ℕ` without the factorial scaling `√((2 * k)!)`.

## References

* Arlene K. H. Kim, Adityanand Guntuboyina, *Minimax bounds for estimating multivariate Gaussian
  location mixtures*, arXiv:2012.00444 (2020) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex MeasureTheory Polynomial ProbabilityTheory Real Set

/-! ### Elementary logarithmic inequalities -/

private lemma sub_one_sub_log_ge_sq_div_four {z : ℝ} (hz0 : 0 < z) (hz2 : z ≤ 2) :
    (z - 1) ^ 2 / 4 ≤ z - 1 - Real.log z := by
  let g : ℝ → ℝ := fun u ↦ u - 1 - Real.log u - (u - 1) ^ 2 / 4
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt g ((u - 1) * (2 - u) / (2 * u)) u := by
    intro u hu
    have hu0 : u ≠ 0 := (mem_Ioi.mp hu).ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 u := (hasDerivAt_id u).sub_const 1
    have h2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu0
    have h3 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2 / 4) ((u - 1) / 2) u := by
      have hp := ((hasDerivAt_id u).sub_const 1).pow 2
      exact (hp.div_const 4).congr_deriv (by simp only [id_eq]; ring)
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    field_simp [hu0]
  have hg1 : g 1 = 0 := by simp [g]
  rcases le_total z 1 with hz1 | hz1
  · have hanti : AntitoneOn g (Ioc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        (fun u hu ↦ (hderiv u hu.1).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hderiv u (interior_subset hu).1).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          have hu' : u ∈ Ioc (0 : ℝ) 1 := interior_subset hu
          rw [(hderiv u hu'.1).deriv]
          have hnum : (u - 1) * (2 - u) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith [hu'.2]) (by linarith [hu'.2])
          exact div_nonpos_of_nonpos_of_nonneg hnum (by linarith [hu'.1]))
    have hge : g 1 ≤ g z := hanti ⟨hz0, hz1⟩ ⟨zero_lt_one, le_rfl⟩ hz1
    rw [hg1] at hge
    dsimp only [g] at hge
    linarith
  · have hmono : MonotoneOn g (Icc 1 2) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 1 2)
        (fun u hu ↦
          (hderiv u (mem_Ioi.mpr (by linarith [hu.1]))).continuousAt.continuousWithinAt)
        (fun u hu ↦
          (hderiv u (mem_Ioi.mpr (by linarith [(interior_subset hu).1]))).differentiableAt
            |>.differentiableWithinAt)
        (fun u hu ↦ by
          have hu' : u ∈ Icc (1 : ℝ) 2 := interior_subset hu
          rw [(hderiv u (mem_Ioi.mpr (by linarith [hu'.1]))).deriv]
          have hnum : 0 ≤ (u - 1) * (2 - u) :=
            mul_nonneg (by linarith [hu'.1]) (by linarith [hu'.2])
          exact div_nonneg hnum (by linarith [hu'.1]))
    have hge : g 1 ≤ g z := hmono ⟨le_rfl, by norm_num⟩ ⟨hz1, hz2⟩ hz1
    rw [hg1] at hge
    dsimp only [g] at hge
    linarith

private lemma sub_one_sub_log_ge_div_eight {z : ℝ} (hz2 : 2 ≤ z) :
    z / 8 ≤ z - 1 - Real.log z := by
  let g : ℝ → ℝ := fun u ↦ (7 / 8 : ℝ) * u - 1 - Real.log u
  have hderiv : ∀ u ∈ Ici (2 : ℝ), HasDerivAt g ((7 / 8 : ℝ) - u⁻¹) u := by
    intro u hu
    have hu0 : u ≠ 0 := by linarith [mem_Ici.mp hu]
    have h1 : HasDerivAt (fun t : ℝ ↦ (7 / 8 : ℝ) * t - 1) (7 / 8 : ℝ) u := by
      simpa using ((hasDerivAt_id u).const_mul (7 / 8 : ℝ)).sub_const 1
    exact h1.sub (Real.hasDerivAt_log hu0)
  have hmono : MonotoneOn g (Ici 2) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 2)
      (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        have hu2 : (2 : ℝ) ≤ u := mem_Ici.mp (interior_subset hu)
        rw [(hderiv u hu2).deriv]
        have hinv : u⁻¹ ≤ (1 / 2 : ℝ) := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          norm_num
          linarith
        linarith)
  have hg2 : 0 ≤ g 2 := by
    dsimp only [g]
    have hlog2 : Real.log 2 ≤ 3 / 4 := by
      have hsq : (2 : ℝ) ≤ Real.exp (3 / 4) := by
        have h1 : (1 + (3 / 4 : ℝ)) + (3 / 4 : ℝ) ^ 2 / 2 ≤ Real.exp (3 / 4) := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        linarith
      rw [Real.log_le_iff_le_exp (by norm_num)]
      exact hsq
    linarith
  have hge : 0 ≤ g z := hg2.trans (hmono (mem_Ici.mpr le_rfl) hz2 hz2)
  dsimp only [g] at hge
  linarith

/-! ### Pointwise envelope and integral estimates -/

private lemma rpow_mul_exp_le_quartic {n : ℕ} (hn : 1 ≤ n) {a t : ℝ} (ht : 0 < t) :
    let c₀ : ℝ := if a ^ 2 < (n : ℝ) then Real.sqrt ((n : ℝ) - a ^ 2) else 0
    (a ^ 2 + t ^ 2) ^ ((n : ℝ) / 2) * Real.exp (-((a ^ 2 + t ^ 2) / 2)) ≤
      (n : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-((n : ℝ) / 2)) *
        (Real.exp (-((t - c₀) ^ 4 / (8 * (n : ℝ)))) + Real.exp (-(t ^ 2 / 16))) := by
  intro c₀
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set r : ℝ := a ^ 2 + t ^ 2
  have hr0 : 0 < r := by positivity
  set z : ℝ := r / (n : ℝ)
  have hz0 : 0 < z := div_pos hr0 hn0
  have hrew : r ^ ((n : ℝ) / 2) * Real.exp (-(r / 2)) =
      (n : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-((n : ℝ) / 2)) *
        Real.exp (-((n : ℝ) / 2) * (z - 1 - Real.log z)) := by
    have hr_eq : r = (n : ℝ) * z := by
      dsimp only [z]
      field_simp [hn0.ne']
    have hrpow : r ^ ((n : ℝ) / 2) =
        (n : ℝ) ^ ((n : ℝ) / 2) * Real.exp (((n : ℝ) / 2) * Real.log z) := by
      rw [hr_eq, Real.mul_rpow hn0.le hz0.le, Real.rpow_def_of_pos hz0]
      ring_nf
    rw [hrpow, mul_assoc, mul_assoc]
    congr 1
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hzn : (n : ℝ) * z = r := by linarith [hr_eq]
    calc ((n : ℝ) / 2) * Real.log z + -(r / 2)
        = ((n : ℝ) / 2) * Real.log z - ((n : ℝ) * z) / 2 := by rw [hzn]; ring
      _ = -((n : ℝ) / 2) + -((n : ℝ) / 2) * (z - 1 - Real.log z) := by ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hle : z ≤ 2
  · have h1 : (z - 1) ^ 2 / 4 ≤ z - 1 - Real.log z := sub_one_sub_log_ge_sq_div_four hz0 hle
    have hdiff : (t - c₀) ^ 4 ≤ (r - (n : ℝ)) ^ 2 := by
      by_cases ha : a ^ 2 < (n : ℝ)
      · have hc₀ : c₀ = Real.sqrt ((n : ℝ) - a ^ 2) := ite_eq_left_iff.mpr fun h ↦ absurd ha h
        have hc₀_nonneg : 0 ≤ c₀ := by rw [hc₀]; exact Real.sqrt_nonneg _
        have hc₀_sq : c₀ ^ 2 = (n : ℝ) - a ^ 2 := by
          rw [hc₀, Real.sq_sqrt (by linarith)]
        have hrn : r - (n : ℝ) = (t - c₀) * (t + c₀) := by
          dsimp only [r]
          linear_combination hc₀_sq
        have habs : |t - c₀| ≤ t + c₀ := by
          rw [abs_le]
          constructor <;> linarith
        have hsq : (t - c₀) ^ 2 ≤ (t + c₀) ^ 2 := by
          rw [← sq_abs (t - c₀)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        calc (t - c₀) ^ 4 = (t - c₀) ^ 2 * (t - c₀) ^ 2 := by ring
          _ ≤ (t - c₀) ^ 2 * (t + c₀) ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
          _ = ((t - c₀) * (t + c₀)) ^ 2 := by ring
          _ = (r - (n : ℝ)) ^ 2 := by rw [hrn]
      · have hc₀ : c₀ = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h ha
        rw [hc₀, sub_zero]
        have hge : (n : ℝ) ≤ a ^ 2 := not_lt.mp ha
        have htr : t ^ 2 ≤ r - (n : ℝ) := by
          dsimp only [r]
          linarith
        calc t ^ 4 = (t ^ 2) ^ 2 := by ring
          _ ≤ (r - (n : ℝ)) ^ 2 := pow_le_pow_left₀ (sq_nonneg t) htr 2
    have hexp_le : -((n : ℝ) / 2) * (z - 1 - Real.log z) ≤ -((t - c₀) ^ 4 / (8 * (n : ℝ))) := by
      have hzsub : (z - 1) ^ 2 = (r - (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
        dsimp only [z]
        field_simp [hn0.ne']
      have h2 : (t - c₀) ^ 4 / (8 * (n : ℝ)) ≤ ((n : ℝ) / 2) * ((z - 1) ^ 2 / 4) := by
        rw [hzsub]
        have heq : ((n : ℝ) / 2) * ((r - (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 / 4) =
            (r - (n : ℝ)) ^ 2 / (8 * (n : ℝ)) := by
          field_simp [hn0.ne']
          ring
        rw [heq]
        exact div_le_div_of_nonneg_right hdiff (by positivity)
      have h3 : ((n : ℝ) / 2) * ((z - 1) ^ 2 / 4) ≤ ((n : ℝ) / 2) * (z - 1 - Real.log z) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    exact (Real.exp_le_exp.mpr hexp_le).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · have hz2 : 2 ≤ z := le_of_not_ge hle
    have h1 : z / 8 ≤ z - 1 - Real.log z := sub_one_sub_log_ge_div_eight hz2
    have hexp_le : -((n : ℝ) / 2) * (z - 1 - Real.log z) ≤ -(t ^ 2 / 16) := by
      have h2 : ((n : ℝ) / 2) * (z / 8) = r / 16 := by
        dsimp only [z]
        field_simp [hn0.ne']
        ring
      have h3 : t ^ 2 / 16 ≤ r / 16 := by
        dsimp only [r]
        linarith [sq_nonneg a]
      have h4 : ((n : ℝ) / 2) * (z / 8) ≤ ((n : ℝ) / 2) * (z - 1 - Real.log z) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    exact (Real.exp_le_exp.mpr hexp_le).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

private lemma integrable_exp_neg_quartic :
    Integrable (fun s : ℝ ↦ Real.exp (-(s ^ 4 / 8))) := by
  have h1 : Integrable (fun s : ℝ ↦ Real.exp (1 / 8 : ℝ) * Real.exp (-(1 / 8 : ℝ) * s ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _
  refine h1.mono' (by fun_prop) (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ (s ^ 2 - 1) ^ 2 := sq_nonneg _
  nlinarith

private lemma integral_exp_neg_quartic_le :
    ∫ s : ℝ, Real.exp (-(s ^ 4 / 8)) ≤ 2 + Real.sqrt (8 * Real.pi) := by
  have hgauss : Integrable (fun s : ℝ ↦ Real.exp (-(1 / 8 : ℝ) * s ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)
  have hind : Integrable (Set.indicator (Icc (-1 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ))) :=
    (integrableOn_const (by simp : volume (Icc (-1 : ℝ) 1) ≠ ⊤)).integrable_indicator
      measurableSet_Icc
  have hdom : Integrable (fun s : ℝ ↦
      Set.indicator (Icc (-1 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ)) s +
        Real.exp (-(1 / 8 : ℝ) * s ^ 2)) :=
    hind.add hgauss
  have hpt : ∀ s : ℝ, Real.exp (-(s ^ 4 / 8)) ≤
      Set.indicator (Icc (-1 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ)) s +
        Real.exp (-(1 / 8 : ℝ) * s ^ 2) := by
    intro s
    by_cases hs : s ∈ Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
      have hle1 : Real.exp (-(s ^ 4 / 8)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) ≤ s ^ 4 / 8 by positivity])
      linarith [Real.exp_pos (-(1 / 8 : ℝ) * s ^ 2)]
    · rw [Set.indicator_of_notMem hs, zero_add]
      have hs2 : 1 ≤ s ^ 2 := by
        rcases lt_or_ge s (-1) with h | h
        · nlinarith
        · have hgt : 1 < s := by
            by_contra hle
            exact hs ⟨h, not_lt.mp hle⟩
          nlinarith
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg s]
  calc ∫ s : ℝ, Real.exp (-(s ^ 4 / 8))
      ≤ ∫ s : ℝ, (Set.indicator (Icc (-1 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ)) s +
          Real.exp (-(1 / 8 : ℝ) * s ^ 2)) :=
        integral_mono integrable_exp_neg_quartic hdom hpt
    _ = (∫ s : ℝ, Set.indicator (Icc (-1 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ)) s) +
          ∫ s : ℝ, Real.exp (-(1 / 8 : ℝ) * s ^ 2) :=
        integral_add hind hgauss
    _ = 2 + Real.sqrt (8 * Real.pi) := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Icc, integral_gaussian]
        congr 1
        · norm_num
        · congr 1
          ring

private lemma integral_exp_neg_shifted_quartic {n : ℕ} (hn : 1 ≤ n) (c₀ : ℝ) :
    ∫ t : ℝ, Real.exp (-((t - c₀) ^ 4 / (8 * (n : ℝ)))) =
      (n : ℝ) ^ ((1 : ℝ) / 4) * ∫ s : ℝ, Real.exp (-(s ^ 4 / 8)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set lam : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
  have hlam : 0 < lam := Real.rpow_pos_of_pos hn0 _
  have hlam4 : lam ^ 4 = (n : ℝ) := by
    dsimp only [lam]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have htrans : ∫ t : ℝ, Real.exp (-((t - c₀) ^ 4 / (8 * (n : ℝ)))) =
      ∫ t : ℝ, Real.exp (-(t ^ 4 / (8 * (n : ℝ)))) :=
    MeasureTheory.integral_sub_right_eq_self
      (fun t : ℝ ↦ Real.exp (-(t ^ 4 / (8 * (n : ℝ))))) c₀
  rw [htrans]
  have hrew : (fun t : ℝ ↦ Real.exp (-(t ^ 4 / (8 * (n : ℝ))))) =
      fun t : ℝ ↦ Real.exp (-((t / lam) ^ 4 / 8)) := by
    ext t
    congr 2
    rw [div_pow, hlam4]
    ring
  rw [hrew, Measure.integral_comp_div (fun s : ℝ ↦ Real.exp (-(s ^ 4 / 8))) lam, smul_eq_mul,
    abs_of_pos hlam]

private lemma integrable_exp_neg_shifted_quartic {n : ℕ} (hn : 1 ≤ n) (c₀ : ℝ) :
    Integrable (fun t : ℝ ↦ Real.exp (-((t - c₀) ^ 4 / (8 * (n : ℝ))))) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set lam : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
  have hlam : 0 < lam := Real.rpow_pos_of_pos hn0 _
  have hlam4 : lam ^ 4 = (n : ℝ) := by
    dsimp only [lam]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have hscale : Integrable (fun t : ℝ ↦ Real.exp (-(t ^ 4 / (8 * (n : ℝ))))) := by
    have h1 := (integrable_comp_smul_iff volume (fun s : ℝ ↦ Real.exp (-(s ^ 4 / 8)))
      (inv_ne_zero hlam.ne')).mpr integrable_exp_neg_quartic
    refine h1.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [smul_eq_mul, inv_mul_eq_div, div_pow, hlam4]
    congr 2
    ring
  exact hscale.comp_sub_right c₀

private lemma integral_Ioi_exp_neg_sq_div_sixteen :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2 / 16)) = 2 * Real.sqrt Real.pi := by
  have hgauss : Integrable (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 16))) := by
    have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 16)
    refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    congr 1
    ring
  have hsplit : ∫ t : ℝ, Real.exp (-(t ^ 2 / 16)) =
      (∫ t in Iic (0 : ℝ), Real.exp (-(t ^ 2 / 16))) +
        ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2 / 16)) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hgauss.integrableOn
      hgauss.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hneg : ∫ t in Iic (0 : ℝ), Real.exp (-(t ^ 2 / 16)) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2 / 16)) := by
    have h1 := integral_comp_neg_Ioi (c := (0 : ℝ))
      (f := fun t : ℝ ↦ Real.exp (-(t ^ 2 / 16)))
    rw [neg_zero] at h1
    rw [← h1]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp
  have hfull : ∫ t : ℝ, Real.exp (-(t ^ 2 / 16)) = 4 * Real.sqrt Real.pi := by
    have hrew : (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 16))) =
        fun t : ℝ ↦ Real.exp (-(1 / 16 : ℝ) * t ^ 2) := by
      ext t
      congr 1
      ring
    rw [hrew, integral_gaussian, show Real.pi / (1 / 16 : ℝ) = 16 * Real.pi by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
    have h16 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h16]
  linarith

private lemma stirling_denom_bound {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt Real.pi * (n : ℝ) ^ ((1 : ℝ) / 4) *
        ((n : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-((n : ℝ) / 2))) ≤
      Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : Real.sqrt (Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
      Real.sqrt Real.pi) ≤ Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (Stirling.le_factorial_stirling n)
      (Real.sqrt_nonneg _))
  refine le_trans (le_of_eq ?_) h1
  have he : (n : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-((n : ℝ) / 2)) =
      Real.sqrt (((n : ℝ) / Real.exp 1) ^ n) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (n : ℝ) * (1 / 2 : ℝ) = (n : ℝ) / 2 by ring,
      Real.div_rpow hn0.le (Real.exp_pos 1).le, ← Real.exp_mul, one_mul,
      Real.exp_neg, ← div_eq_mul_inv]
  have h2n : Real.sqrt (Real.sqrt (2 * Real.pi * (n : ℝ)) * Real.sqrt Real.pi) =
      (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt Real.pi * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have hsq : Real.sqrt (2 * Real.pi * (n : ℝ)) * Real.sqrt Real.pi =
        Real.sqrt (2 * (n : ℝ)) * Real.pi := by
      rw [show 2 * Real.pi * (n : ℝ) = (2 * (n : ℝ)) * Real.pi by ring,
        Real.sqrt_mul (by positivity), mul_assoc, Real.mul_self_sqrt Real.pi_pos.le]
    rw [hsq, Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) hn0.le]
    norm_num
    ring
  have hprod : Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
      Real.sqrt Real.pi =
      (Real.sqrt (2 * Real.pi * (n : ℝ)) * Real.sqrt Real.pi) * ((n : ℝ) / Real.exp 1) ^ n := by
    ring
  rw [hprod, Real.sqrt_mul (by positivity), h2n, ← he]

private lemma integrable_contour_modulus (n : ℕ) (a : ℝ) :
    Integrable (fun t : ℝ ↦
      (a ^ 2 + t ^ 2) ^ ((n : ℝ) / 2) * Real.exp (-((a ^ 2 + t ^ 2) / 2))) := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hpow : Integrable (fun t : ℝ ↦ |t| ^ n * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq hhalf (s := (n : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
    refine h.norm.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_natCast, abs_pow]
  have hdom : Integrable (fun t : ℝ ↦
      Real.exp (-(a ^ 2 / 2)) * (2 ^ n * (|a| ^ n + |t| ^ n) * Real.exp (-(1 / 2 : ℝ) * t ^ 2))) :=
    ((((integrable_exp_neg_mul_sq hhalf).const_mul (|a| ^ n)).add hpow).const_mul (2 ^ n)).const_mul
      (Real.exp (-(a ^ 2 / 2))) |>.congr (Filter.Eventually.of_forall fun t ↦ by
        simp only [Pi.add_apply]
        ring)
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hbase : (a ^ 2 + t ^ 2) ^ ((n : ℝ) / 2) ≤ (|a| + |t|) ^ n := by
    have hsq : a ^ 2 + t ^ 2 ≤ (|a| + |t|) ^ 2 := by
      have : (|a| + |t|) ^ 2 = a ^ 2 + t ^ 2 + 2 * |a| * |t| := by
        rw [add_sq, sq_abs, sq_abs]
        ring
      linarith [mul_nonneg (abs_nonneg a) (abs_nonneg t)]
    have hsqrt : Real.sqrt (a ^ 2 + t ^ 2) ≤ |a| + |t| := by
      calc Real.sqrt (a ^ 2 + t ^ 2)
          ≤ Real.sqrt ((|a| + |t|) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = |a| + |t| := Real.sqrt_sq (by positivity)
    have hrew : (a ^ 2 + t ^ 2) ^ ((n : ℝ) / 2) = Real.sqrt (a ^ 2 + t ^ 2) ^ n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((a ^ 2 + t ^ 2) ^ (1 / 2 : ℝ)) n,
        ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    rw [hrew]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt n
  have h2pow : (|a| + |t|) ^ n ≤ 2 ^ n * (|a| ^ n + |t| ^ n) := by
    have hm : |a| + |t| ≤ 2 * max |a| |t| := by linarith [le_max_left |a| |t|, le_max_right |a| |t|]
    calc (|a| + |t|) ^ n ≤ (2 * max |a| |t|) ^ n := pow_le_pow_left₀ (by positivity) hm n
      _ = 2 ^ n * (max |a| |t|) ^ n := mul_pow _ _ _
      _ ≤ 2 ^ n * (|a| ^ n + |t| ^ n) := by
          gcongr
          rcases le_total |a| |t| with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg a) n]
          · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg t) n]
  have hexp : Real.exp (-((a ^ 2 + t ^ 2) / 2)) =
      Real.exp (-(a ^ 2 / 2)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  calc (a ^ 2 + t ^ 2) ^ ((n : ℝ) / 2) *
        (Real.exp (-(a ^ 2 / 2)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2))
      ≤ 2 ^ n * (|a| ^ n + |t| ^ n) *
          (Real.exp (-(a ^ 2 / 2)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
        mul_le_mul_of_nonneg_right (hbase.trans h2pow) (by positivity)
    _ = Real.exp (-(a ^ 2 / 2)) *
          (2 ^ n * (|a| ^ n + |t| ^ n) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by ring

private lemma abs_hermiteFunction_le_of_pos {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    |TauCeti.hermiteFunction n x| ≤ 8 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  set a : ℝ := x / Real.sqrt 2
  have ha2 : a ^ 2 = x ^ 2 / 2 := by
    dsimp only [a]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hxa : x * Real.sqrt 2 = 2 * a := by
    dsimp only [a]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    field_simp [(Real.sqrt_pos.mpr two_pos).ne']
    rw [hs2]
  have hrep := ProbabilityTheory.hermiteFunction_eq_contourIntegral n a x
  rw [hrep, abs_mul, abs_of_pos (by positivity)]
  have hnorm_eq : ∀ t : ℝ,
      Real.exp (x ^ 2 / 2) * ‖ProbabilityTheory.hermiteContourIntegrand n a (x * Real.sqrt 2) t‖ =
        (a ^ 2 + t ^ 2) ^ ((n : ℝ) / 2) * Real.exp (-((a ^ 2 + t ^ 2) / 2)) := by
    intro t
    rw [ProbabilityTheory.norm_hermiteContourIntegrand]
    have hnorm_sq : ‖(a : ℂ) - Complex.I * (t : ℂ)‖ ^ 2 = a ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      ring
    have hpow : ‖(a : ℂ) - Complex.I * (t : ℂ)‖ ^ n = (a ^ 2 + t ^ 2) ^ ((n : ℝ) / 2) := by
      rw [← hnorm_sq, ← Real.rpow_natCast ‖(a : ℂ) - Complex.I * (t : ℂ)‖ 2,
        ← Real.rpow_mul (norm_nonneg _),
        show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by norm_num; ring, Real.rpow_natCast]
    rw [hpow, ← mul_assoc, mul_comm (Real.exp (x ^ 2 / 2)), mul_assoc, ← Real.exp_add]
    congr 2
    rw [hxa]
    have hx2 : x ^ 2 = 2 * a ^ 2 := by linarith [ha2]
    rw [hx2]
    ring
  have hre_le : Real.exp (x ^ 2 / 2) *
      |(∫ t : ℝ, ProbabilityTheory.hermiteContourIntegrand n a (x * Real.sqrt 2) t).re| ≤
      ∫ t : ℝ, (a ^ 2 + t ^ 2) ^ ((n : ℝ) / 2) * Real.exp (-((a ^ 2 + t ^ 2) / 2)) := by
    calc Real.exp (x ^ 2 / 2) *
          |(∫ t : ℝ, ProbabilityTheory.hermiteContourIntegrand n a (x * Real.sqrt 2) t).re|
        ≤ Real.exp (x ^ 2 / 2) *
            ‖∫ t : ℝ, ProbabilityTheory.hermiteContourIntegrand n a (x * Real.sqrt 2) t‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Real.exp_pos _).le
      _ ≤ Real.exp (x ^ 2 / 2) *
            ∫ t : ℝ, ‖ProbabilityTheory.hermiteContourIntegrand n a (x * Real.sqrt 2) t‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Real.exp_pos _).le
      _ = ∫ t : ℝ, Real.exp (x ^ 2 / 2) *
            ‖ProbabilityTheory.hermiteContourIntegrand n a (x * Real.sqrt 2) t‖ :=
          (integral_const_mul _ _).symm
      _ = ∫ t : ℝ, (a ^ 2 + t ^ 2) ^ ((n : ℝ) / 2) * Real.exp (-((a ^ 2 + t ^ 2) / 2)) :=
          integral_congr_ae (Filter.Eventually.of_forall hnorm_eq)
  set f : ℝ → ℝ := fun t ↦ (a ^ 2 + t ^ 2) ^ ((n : ℝ) / 2) * Real.exp (-((a ^ 2 + t ^ 2) / 2))
  have hf_int : Integrable f := integrable_contour_modulus n a
  have hf_even : ∫ t : ℝ, f t = 2 * ∫ t in Ioi (0 : ℝ), f t := by
    have hsplit : ∫ t : ℝ, f t = (∫ t in Iic (0 : ℝ), f t) + ∫ t in Ioi (0 : ℝ), f t := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf_int.integrableOn
        hf_int.integrableOn, Iic_union_Ioi, setIntegral_univ]
    have hneg : ∫ t in Iic (0 : ℝ), f t = ∫ t in Ioi (0 : ℝ), f t := by
      have h1 := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := f)
      rw [neg_zero] at h1
      rw [← h1]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only [f]; simp
    linarith
  set c₀ : ℝ := if a ^ 2 < (n : ℝ) then Real.sqrt ((n : ℝ) - a ^ 2) else 0
  set K : ℝ := (n : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-((n : ℝ) / 2))
  have hq_int : Integrable (fun t : ℝ ↦ Real.exp (-((t - c₀) ^ 4 / (8 * (n : ℝ))))) :=
    integrable_exp_neg_shifted_quartic hn c₀
  have hg_int : Integrable (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 16))) := by
    have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 16)
    refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    congr 1
    ring
  have hIoi_le : ∫ t in Ioi (0 : ℝ), f t ≤
      K * ((n : ℝ) ^ ((1 : ℝ) / 4) * (2 + Real.sqrt (8 * Real.pi)) + 2 * Real.sqrt Real.pi) := by
    have hdom_int : IntegrableOn
        (fun t : ℝ ↦ K * (Real.exp (-((t - c₀) ^ 4 / (8 * (n : ℝ)))) +
          Real.exp (-(t ^ 2 / 16)))) (Ioi 0) :=
      ((hq_int.add hg_int).const_mul K).integrableOn
    have hmono : ∫ t in Ioi (0 : ℝ), f t ≤
        ∫ t in Ioi (0 : ℝ), K * (Real.exp (-((t - c₀) ^ 4 / (8 * (n : ℝ)))) +
          Real.exp (-(t ^ 2 / 16))) :=
      setIntegral_mono_on hf_int.integrableOn hdom_int measurableSet_Ioi fun t ht ↦
        rpow_mul_exp_le_quartic hn ht
    have hquartic_Ioi :
        ∫ t in Ioi (0 : ℝ), Real.exp (-((t - c₀) ^ 4 / (8 * (n : ℝ)))) ≤
          (n : ℝ) ^ ((1 : ℝ) / 4) * (2 + Real.sqrt (8 * Real.pi)) := by
      calc ∫ t in Ioi (0 : ℝ), Real.exp (-((t - c₀) ^ 4 / (8 * (n : ℝ))))
          ≤ ∫ t : ℝ, Real.exp (-((t - c₀) ^ 4 / (8 * (n : ℝ)))) :=
            setIntegral_le_integral hq_int (Filter.Eventually.of_forall fun t ↦ (Real.exp_pos _).le)
        _ = (n : ℝ) ^ ((1 : ℝ) / 4) * ∫ s : ℝ, Real.exp (-(s ^ 4 / 8)) :=
            integral_exp_neg_shifted_quartic hn c₀
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (2 + Real.sqrt (8 * Real.pi)) :=
            mul_le_mul_of_nonneg_left integral_exp_neg_quartic_le (by positivity)
    calc ∫ t in Ioi (0 : ℝ), f t
        ≤ ∫ t in Ioi (0 : ℝ), K * (Real.exp (-((t - c₀) ^ 4 / (8 * (n : ℝ)))) +
            Real.exp (-(t ^ 2 / 16))) := hmono
      _ = K * ((∫ t in Ioi (0 : ℝ), Real.exp (-((t - c₀) ^ 4 / (8 * (n : ℝ))))) +
            ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2 / 16))) := by
          rw [integral_const_mul, integral_add hq_int.integrableOn hg_int.integrableOn]
      _ ≤ K * ((n : ℝ) ^ ((1 : ℝ) / 4) * (2 + Real.sqrt (8 * Real.pi)) +
            2 * Real.sqrt Real.pi) := by
          rw [integral_Ioi_exp_neg_sq_div_sixteen]
          exact mul_le_mul_of_nonneg_left (by linarith [hquartic_Ioi]) (by positivity)
  have hn_rpow : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow hn1 (by norm_num)
  have hfull_le : ∫ t : ℝ, f t ≤
      2 * (n : ℝ) ^ ((1 : ℝ) / 4) * K *
        (2 + Real.sqrt (8 * Real.pi) + 2 * Real.sqrt Real.pi) := by
    rw [hf_even]
    have hbr : (n : ℝ) ^ ((1 : ℝ) / 4) * (2 + Real.sqrt (8 * Real.pi)) + 2 * Real.sqrt Real.pi ≤
        (n : ℝ) ^ ((1 : ℝ) / 4) * (2 + Real.sqrt (8 * Real.pi) + 2 * Real.sqrt Real.pi) := by
      have h2pi : 2 * Real.sqrt Real.pi ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (2 * Real.sqrt Real.pi) := by
        simpa using mul_le_mul_of_nonneg_right hn_rpow (by positivity : 0 ≤ 2 * Real.sqrt Real.pi)
      linarith
    calc 2 * ∫ t in Ioi (0 : ℝ), f t
        ≤ 2 * (K * ((n : ℝ) ^ ((1 : ℝ) / 4) * (2 + Real.sqrt (8 * Real.pi)) +
            2 * Real.sqrt Real.pi)) :=
          mul_le_mul_of_nonneg_left hIoi_le (by norm_num)
      _ ≤ 2 * (K * ((n : ℝ) ^ ((1 : ℝ) / 4) *
            (2 + Real.sqrt (8 * Real.pi) + 2 * Real.sqrt Real.pi))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbr (by positivity)) (by norm_num)
      _ = 2 * (n : ℝ) ^ ((1 : ℝ) / 4) * K *
            (2 + Real.sqrt (8 * Real.pi) + 2 * Real.sqrt Real.pi) := by ring
  have hdenom := stirling_denom_bound hn
  have hconst_le : 2 * (2 + Real.sqrt (8 * Real.pi) + 2 * Real.sqrt Real.pi) /
      (Real.sqrt (2 * Real.pi) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt Real.pi)) ≤ 8 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi4 : Real.pi < (4 : ℝ) := Real.pi_lt_four
    have hsqrt_pi_le : Real.sqrt Real.pi ≤ 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith⟩
    have hsqrt_8pi_le : Real.sqrt (8 * Real.pi) ≤ 6 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith⟩
    have hsqrt_2pi_ge : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    have hsqrt_pi_ge : (3 / 2 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
      linarith
    have h2_quarter_ge : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    have hnum_le : 2 * (2 + Real.sqrt (8 * Real.pi) + 2 * Real.sqrt Real.pi) ≤ 24 := by linarith
    have hden_ge : (3 : ℝ) ≤ Real.sqrt (2 * Real.pi) *
        ((2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt Real.pi) := by
      have h1 : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt Real.pi := by
        calc (3 / 2 : ℝ) = 1 * (3 / 2 : ℝ) := by ring
          _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt Real.pi :=
            mul_le_mul h2_quarter_ge hsqrt_pi_ge (by norm_num) (by positivity)
      calc (3 : ℝ) = 2 * (3 / 2 : ℝ) := by ring
        _ ≤ Real.sqrt (2 * Real.pi) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt Real.pi) :=
          mul_le_mul hsqrt_2pi_ge h1 (by norm_num) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hstep : Real.exp (x ^ 2 / 2) /
      (Real.sqrt (2 * Real.pi) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
      |(∫ t : ℝ, ProbabilityTheory.hermiteContourIntegrand n a (x * Real.sqrt 2) t).re| =
      (Real.exp (x ^ 2 / 2) *
        |(∫ t : ℝ, ProbabilityTheory.hermiteContourIntegrand n a (x * Real.sqrt 2) t).re|) /
      (Real.sqrt (2 * Real.pi) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) := by
    ring
  rw [hstep]
  calc (Real.exp (x ^ 2 / 2) *
        |(∫ t : ℝ, ProbabilityTheory.hermiteContourIntegrand n a (x * Real.sqrt 2) t).re|) /
        (Real.sqrt (2 * Real.pi) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi))
      ≤ (∫ t : ℝ, f t) /
          (Real.sqrt (2 * Real.pi) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) :=
        div_le_div_of_nonneg_right hre_le (by positivity)
    _ ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 4) * K *
          (2 + Real.sqrt (8 * Real.pi) + 2 * Real.sqrt Real.pi)) /
          (Real.sqrt (2 * Real.pi) *
            ((2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt Real.pi * (n : ℝ) ^ ((1 : ℝ) / 4) * K)) := by
        exact div_le_div₀ (by positivity) hfull_le (by positivity)
          (mul_le_mul_of_nonneg_left hdenom (by positivity))
    _ = 2 * (2 + Real.sqrt (8 * Real.pi) + 2 * Real.sqrt Real.pi) /
          (Real.sqrt (2 * Real.pi) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt Real.pi)) := by
        have hK_ne : K ≠ 0 := by positivity
        have hn_ne : (n : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := by positivity
        field_simp [hK_ne, hn_ne]
    _ ≤ 8 := hconst_le

/-! ### Main theorems for orthonormal Hermite functions -/

namespace ProbabilityTheory

/-- **Cramér's uniform upper bound for orthonormal Hermite functions**: for every `n : ℕ` and
`x : ℝ`, `|TauCeti.hermiteFunction n x| ≤ 8`. -/
theorem abs_hermiteFunction_le (n : ℕ) (x : ℝ) :
    |TauCeti.hermiteFunction n x| ≤ 8 := by
  cases n with
  | zero =>
    rw [TauCeti.hermiteFunction_zero, abs_of_pos (by positivity)]
    have hexp : Real.exp (-(x ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    have hden : (1 : ℝ) ≤ Real.sqrt (Real.sqrt Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _),
        Real.le_sqrt (by norm_num) Real.pi_pos.le]
      linarith [Real.pi_gt_three]
    calc Real.exp (-(x ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi)
        ≤ 1 / 1 := div_le_div₀ zero_le_one hexp zero_lt_one hden
      _ ≤ 8 := by norm_num
  | succ m =>
    exact abs_hermiteFunction_le_of_pos (Nat.succ_pos m) x

/-- Existential form of Cramér's uniform upper bound for `TauCeti.hermiteFunction`. -/
theorem exists_uniform_bound_hermiteFunction :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : ℝ), |TauCeti.hermiteFunction n x| ≤ C :=
  ⟨8, by norm_num, abs_hermiteFunction_le⟩

/-- Non-vacuity witness: the zeroth Hermite function is strictly positive at the origin. -/
theorem hermiteFunction_zero_zero_pos :
    0 < TauCeti.hermiteFunction 0 0 := by
  rw [TauCeti.hermiteFunction_zero]
  positivity

end ProbabilityTheory

/-! ### Main theorems for probabilists' Hermite polynomials -/

namespace Polynomial

/-- **Cramér's inequality for probabilists' Hermite polynomials**: for all `n : ℕ` and `x : ℝ`,
`|aeval x (Polynomial.hermite n)| ≤ 12 * √(n!) * exp (x ^ 2 / 4)`. -/
theorem abs_aeval_hermite_le (n : ℕ) (x : ℝ) :
    |aeval x (Polynomial.hermite n)| ≤
      12 * Real.sqrt (n.factorial : ℝ) * Real.exp (x ^ 2 / 4) := by
  have hbound := ProbabilityTheory.abs_hermiteFunction_le n (x / Real.sqrt 2)
  rw [TauCeti.hermiteFunction_def] at hbound
  have harg : x / Real.sqrt 2 * Real.sqrt 2 = x :=
    div_mul_cancel₀ x (Real.sqrt_pos.mpr two_pos).ne'
  have hsq : (x / Real.sqrt 2) ^ 2 / 2 = x ^ 2 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [harg, hsq, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.sqrt_pos.mpr (by positivity))] at hbound
  have hden_pos : 0 < Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) :=
    Real.sqrt_pos.mpr (by positivity)
  have hmul : |aeval x (Polynomial.hermite n)| * Real.exp (-(x ^ 2 / 4)) ≤
      8 * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) :=
    (div_le_iff₀ hden_pos).mp hbound
  have hscale : |aeval x (Polynomial.hermite n)| ≤
      8 * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) * Real.exp (x ^ 2 / 4) := by
    calc |aeval x (Polynomial.hermite n)|
        = |aeval x (Polynomial.hermite n)| * Real.exp (-(x ^ 2 / 4)) * Real.exp (x ^ 2 / 4) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 8 * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) * Real.exp (x ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
  have hpi_fourth : Real.sqrt (Real.sqrt Real.pi) ≤ 3 / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    linarith [Real.pi_lt_four]
  have hroot : Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) ≤
      (3 / 2 : ℝ) * Real.sqrt (n.factorial : ℝ) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right hpi_fourth (Real.sqrt_nonneg _)
  calc |aeval x (Polynomial.hermite n)|
      ≤ 8 * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) * Real.exp (x ^ 2 / 4) := hscale
    _ ≤ 8 * ((3 / 2 : ℝ) * Real.sqrt (n.factorial : ℝ)) * Real.exp (x ^ 2 / 4) := by
        gcongr
    _ = 12 * Real.sqrt (n.factorial : ℝ) * Real.exp (x ^ 2 / 4) := by ring

/-- Existential form of Cramér's inequality for probabilists' Hermite polynomials. -/
theorem exists_cramer_bound_hermite :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (n : ℕ) (x : ℝ),
      |aeval x (Polynomial.hermite n)| ≤
        κ * Real.sqrt (n.factorial : ℝ) * Real.exp (x ^ 2 / 4) :=
  ⟨12, by norm_num, abs_aeval_hermite_le⟩

/-- Sharpness witness: without the Gaussian factor `exp (x ^ 2 / 4)`, the polynomial
`aeval x (Polynomial.hermite 2) = x ^ 2 - 1` is unbounded in `x : ℝ`. -/
theorem hermite_two_unbounded (M : ℝ) :
    ∃ x : ℝ, M < |aeval x (Polynomial.hermite 2)| := by
  have h2 : Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
    rw [Polynomial.hermite_succ, Polynomial.hermite_one, Polynomial.derivative_X]
    ring
  refine ⟨max 0 M + 2, ?_⟩
  rw [h2, map_sub, map_pow, Polynomial.aeval_X, map_one]
  have hpos : 0 ≤ (max 0 M + 2) ^ 2 - 1 := by nlinarith [le_max_left (0 : ℝ) M]
  rw [abs_of_nonneg hpos]
  nlinarith [le_max_left (0 : ℝ) M, le_max_right (0 : ℝ) M]

/-- Sharpness witness: even at `x = 0`, `|aeval 0 (Polynomial.hermite (2 * k))| = (2 * k - 1)‼`
is unbounded in `k : ℕ`, so the factorial scaling `√((2 * k)!)` cannot be dropped. -/
theorem hermite_even_zero_unbounded (M : ℝ) :
    ∃ k : ℕ, M < |aeval (0 : ℝ) (Polynomial.hermite (2 * k))| := by
  have hval : ∀ k : ℕ, |aeval (0 : ℝ) (Polynomial.hermite (2 * k))| =
      (((2 * k - 1).doubleFactorial : ℕ) : ℝ) := by
    intro k
    have h0 : aeval (0 : ℝ) (Polynomial.hermite (2 * k)) =
        (((Polynomial.hermite (2 * k)).coeff 0 : ℤ) : ℝ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero]
      simp
    have hcoeff : (Polynomial.hermite (2 * k)).coeff 0 =
        (-1 : ℤ) ^ k * (((2 * k - 1).doubleFactorial : ℕ) : ℤ) := by
      simpa using Polynomial.coeff_hermite_explicit k 0
    rw [h0, hcoeff, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hge : ∀ k : ℕ, k ≤ (2 * k - 1).doubleFactorial := by
    intro k
    cases k with
    | zero => simp
    | succ m =>
      have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h1]
      have hstep : 2 * m + 1 ≤ (2 * m + 1).doubleFactorial := by
        cases m with
        | zero => decide
        | succ r =>
          have hpos : 0 < (2 * r + 1).doubleFactorial := Nat.doubleFactorial_pos _
          have heq : (2 * (r + 1) + 1).doubleFactorial =
              (2 * (r + 1) + 1) * (2 * r + 1).doubleFactorial := by
            rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, Nat.doubleFactorial_add_two]
          rw [heq]
          exact Nat.le_mul_of_pos_right _ hpos
      omega
  obtain ⟨k, hk⟩ := exists_nat_gt M
  refine ⟨k, ?_⟩
  rw [hval k]
  exact hk.trans_le (Nat.cast_le.mpr (hge k))

end Polynomial
