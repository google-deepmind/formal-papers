module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# One-Dimensional Self-Concordant Functions and Damped Newton Convergence

This module develops the one-dimensional analytic theory of standard self-concordant functions and
Nesterov's auxiliary functions `Conic.nesterovOmega` and `Conic.nesterovOmegaStar`:

1. **Nesterov auxiliary functions**: `Conic.nesterovOmega` (`t ↦ t - log (1 + t)`) and its Fenchel
   conjugate `Conic.nesterovOmegaStar` (`t ↦ -t - log (1 - t)`), with derivative, nonnegativity,
   positivity, strict monotonicity, and damped-Newton conjugate identity
   `Conic.nesterovOmegaStar_div_one_add`.
2. **Nesterov logarithmic sum bound**: `Conic.neg_sum_log_one_add_le_nesterovOmegaStar`, showing
   `-∑ i, log (1 + b i) ≤ nesterovOmegaStar √(∑ i, (b i)^2)` whenever `∑ i, (b i)^2 < 1` and
   `∑ i, b i = 0`.
3. **One-dimensional standard self-concordant functions**: `Conic.IsSelfConcordant1DOn`, its
   equivalent absolute-value formulation `Conic.isSelfConcordant1DOn_iff_abs_le`, domain
   restriction `Conic.IsSelfConcordant1DOn.mono`, constant functions, and closure under binary and
   finite sums (`Conic.IsSelfConcordant1DOn.add`, `Conic.IsSelfConcordant1DOn.sum`).
4. **Canonical barriers**: logarithmic barriers of concave quadratics
   (`Conic.isSelfConcordant1DOn_neg_log_concave_quad`) and hyperbolic `X * S - v^2` cones
   (`Conic.isSelfConcordant1DOn_neg_log_prod_sub_sq`).
5. **Damped Newton domain inclusion and decrease theorem**:
   `Conic.IsSelfConcordant1DOn.secondDeriv_pos_and_le`,
   `Conic.IsSelfConcordant1DOn.upper_bound_on_Icc`,
   `Conic.IsSelfConcordant1DOn.dampedNewton_decrease_of_Icc_subset`, and
   `Conic.IsSelfConcordant1DOn.Icc_subset_and_dampedNewton_decrease_of_boundary_atTop`.
6. **Nontrivial witnesses**: `Conic.isSelfConcordant1DOn_neg_log_one_sub` and sharpness witness
   `Conic.not_isSelfConcordant1DOn_half_neg_log_one_sub`.

## Main declarations

- `Conic.nesterovOmega`, `Conic.nesterovOmega_def`, `Conic.nesterovOmega_zero`,
  `Conic.hasDerivAt_nesterovOmega`, `Conic.nesterovOmega_nonneg`, `Conic.nesterovOmega_pos`,
  `Conic.strictMonoOn_nesterovOmega`, `Conic.nesterovOmega_mono`.
- `Conic.nesterovOmegaStar`, `Conic.nesterovOmegaStar_def`, `Conic.nesterovOmegaStar_zero`,
  `Conic.hasDerivAt_nesterovOmegaStar`, `Conic.nesterovOmegaStar_nonneg`,
  `Conic.nesterovOmegaStar_pos`, `Conic.strictMonoOn_nesterovOmegaStar`,
  `Conic.nesterovOmegaStar_mono`, `Conic.nesterovOmegaStar_div_one_add`.
- `Conic.neg_sum_log_one_add_le_nesterovOmegaStar`.
- `Conic.IsSelfConcordant1DOn`, `Conic.isSelfConcordant1DOn_def`,
  `Conic.isSelfConcordant1DOn_iff_abs_le`, `Conic.IsSelfConcordant1DOn.mono`,
  `Conic.isSelfConcordant1DOn_const_iff`, `Conic.isSelfConcordant1DOn_const`,
  `Conic.IsSelfConcordant1DOn.add`, `Conic.IsSelfConcordant1DOn.sum`.
- `Conic.isSelfConcordant1DOn_neg_log_concave_quad`,
  `Conic.isSelfConcordant1DOn_neg_log_prod_sub_sq`.
- `Conic.IsSelfConcordant1DOn.secondDeriv_pos_and_le`,
  `Conic.IsSelfConcordant1DOn.upper_bound_on_Icc`,
  `Conic.IsSelfConcordant1DOn.dampedNewton_decrease_of_Icc_subset`,
  `Conic.IsSelfConcordant1DOn.Icc_subset_and_dampedNewton_decrease_of_boundary_atTop`.
- `Conic.isSelfConcordant1DOn_neg_log_one_sub`,
  `Conic.not_isSelfConcordant1DOn_half_neg_log_one_sub`.

## References

* Yurii Nesterov, *Local and Global Convergence of Greedy Parabolic Target-Following Methods for
  Linear Programming*, arXiv:2412.14934 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Conic

/-! ### Private calculus helpers -/

private lemma strictMonoOn_Ico_zero_one {g g' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < g' t) : StrictMonoOn g (Set.Ico 0 1) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 1)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by rw [interior_Ico] at ht; exact (hderiv t ⟨ht.1.le, ht.2⟩).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Ico] at ht; exact hpos t ht)

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {a b : ℝ} {g g' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hnonneg : ∀ t ∈ Set.Ioo a b, 0 ≤ g' t) : MonotoneOn g (Set.Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; exact (hderiv t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; exact hnonneg t ht)

private lemma deriv2_deriv3_of_hasDerivAt {f g₁ g₂ g₃ : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf1 : ∀ u ∈ s, HasDerivAt f (g₁ u) u) (hf2 : ∀ u ∈ s, HasDerivAt g₁ (g₂ u) u)
    (hf3 : ∀ u ∈ s, HasDerivAt g₂ (g₃ u) u) {t : ℝ} (ht : t ∈ s) :
    deriv (deriv f) t = g₂ t ∧ deriv (deriv (deriv f)) t = g₃ t := by
  have hnhds : s ∈ nhds t := hs.mem_nhds ht
  have hd1 : deriv f =ᶠ[nhds t] g₁ := by
    filter_upwards [hnhds] with u hu; exact (hf1 u hu).deriv
  have hd2 : deriv (deriv f) =ᶠ[nhds t] g₂ := by
    filter_upwards [hnhds, hd1.eventuallyEq_nhds] with u hu h1u
    rw [h1u.deriv_eq]; exact (hf2 u hu).deriv
  refine ⟨hd2.eq_of_nhds, ?_⟩
  rw [hd2.deriv_eq]; exact (hf3 t ht).deriv

/-! ### 1. Nesterov auxiliary functions -/

/-- Nesterov's auxiliary function `ω(t) = t - log (1 + t)`. -/
noncomputable def nesterovOmega (t : ℝ) : ℝ := t - Real.log (1 + t)

lemma nesterovOmega_def (t : ℝ) : nesterovOmega t = t - Real.log (1 + t) := rfl

@[simp, grind =]
theorem nesterovOmega_zero : nesterovOmega 0 = 0 := by simp [nesterovOmega_def]

/-- Derivative of `Conic.nesterovOmega` at `t > -1` is `t / (1 + t)`. -/
theorem hasDerivAt_nesterovOmega {t : ℝ} (ht : -1 < t) :
    HasDerivAt nesterovOmega (t / (1 + t)) t := by
  have h1t : 1 + t ≠ 0 := by linarith
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
    simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log h1t
  have hfun : (fun x : ℝ ↦ x - Real.log (1 + x)) = nesterovOmega := rfl
  have hsub : HasDerivAt nesterovOmega (1 - 1 / (1 + t)) t := by
    rw [← hfun]; exact (hasDerivAt_id t).fun_sub hlog
  convert hsub using 1; field_simp [h1t]; ring

/-- `Conic.nesterovOmega` is nonnegative for all `t > -1`. -/
theorem nesterovOmega_nonneg {t : ℝ} (ht : -1 < t) : 0 ≤ nesterovOmega t := by
  have hle := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)
  rw [nesterovOmega_def]; linarith

/-- `Conic.nesterovOmega` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_nesterovOmega : StrictMonoOn nesterovOmega (Set.Ici 0) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
  · intro t ht
    exact (hasDerivAt_nesterovOmega
      (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt
  · intro t ht; rw [interior_Ici] at ht
    exact (hasDerivAt_nesterovOmega (by linarith [Set.mem_Ioi.mp ht])).hasDerivWithinAt
  · intro t ht; rw [interior_Ici] at ht; have ht0 : 0 < t := ht; positivity

/-- `Conic.nesterovOmega` is strictly positive for `t > 0`. -/
theorem nesterovOmega_pos {t : ℝ} (ht : 0 < t) : 0 < nesterovOmega t := by
  simpa [nesterovOmega_zero] using
    strictMonoOn_nesterovOmega (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht.le ht

/-- `Conic.nesterovOmega` is monotone on `[0, ∞)`. -/
theorem nesterovOmega_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    nesterovOmega s ≤ nesterovOmega t :=
  strictMonoOn_nesterovOmega.monotoneOn hs (hs.trans hst) hst

/-- Nesterov's dual auxiliary function `ω_*(t) = -t - log (1 - t)`. -/
noncomputable def nesterovOmegaStar (t : ℝ) : ℝ := -t - Real.log (1 - t)

lemma nesterovOmegaStar_def (t : ℝ) : nesterovOmegaStar t = -t - Real.log (1 - t) := rfl

@[simp, grind =]
theorem nesterovOmegaStar_zero : nesterovOmegaStar 0 = 0 := by simp [nesterovOmegaStar_def]

/-- Derivative of `Conic.nesterovOmegaStar` at `t < 1` is `t / (1 - t)`. -/
theorem hasDerivAt_nesterovOmegaStar {t : ℝ} (ht : t < 1) :
    HasDerivAt nesterovOmegaStar (t / (1 - t)) t := by
  have h1t : 1 - t ≠ 0 := by linarith
  have hsub1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have hlog := hsub1.log h1t
  have hfun : (fun x : ℝ ↦ -x - Real.log (1 - x)) = nesterovOmegaStar := rfl
  have hdiff : HasDerivAt nesterovOmegaStar (-1 - -1 / (1 - t)) t := by
    rw [← hfun]; exact (hasDerivAt_id t).fun_neg.fun_sub hlog
  convert hdiff using 1; field_simp [h1t]; ring

/-- `Conic.nesterovOmegaStar` is nonnegative for all `t < 1`. -/
theorem nesterovOmegaStar_nonneg {t : ℝ} (ht : t < 1) : 0 ≤ nesterovOmegaStar t := by
  have hle := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - t)
  rw [nesterovOmegaStar_def]; linarith

/-- `Conic.nesterovOmegaStar` is strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_nesterovOmegaStar : StrictMonoOn nesterovOmegaStar (Set.Ico 0 1) :=
  strictMonoOn_Ico_zero_one
    (fun _ ht ↦ hasDerivAt_nesterovOmegaStar ht.2) (fun t ht ↦ div_pos ht.1 (by linarith [ht.2]))

/-- `Conic.nesterovOmegaStar` is strictly positive for `0 < t < 1`. -/
theorem nesterovOmegaStar_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < nesterovOmegaStar t := by
  simpa [nesterovOmegaStar_zero] using
    strictMonoOn_nesterovOmegaStar ⟨le_rfl, zero_lt_one⟩ ⟨ht0.le, ht1⟩ ht0

/-- `Conic.nesterovOmegaStar` is monotone on `[0, 1)`. -/
theorem nesterovOmegaStar_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) :
    nesterovOmegaStar s ≤ nesterovOmegaStar t :=
  strictMonoOn_nesterovOmegaStar.monotoneOn ⟨hs, hst.trans_lt ht⟩ ⟨hs.trans hst, ht⟩ hst

/-- Conjugate damped-Newton identity `ω_*(t / (1 + t)) = t^2 / (1 + t) - ω(t)` for `t ≥ 0`. -/
theorem nesterovOmegaStar_div_one_add {t : ℝ} (ht : 0 ≤ t) :
    nesterovOmegaStar (t / (1 + t)) = t ^ 2 / (1 + t) - nesterovOmega t := by
  have h1t : 0 < 1 + t := by linarith
  have h1sub : 1 - t / (1 + t) = (1 + t)⁻¹ := by field_simp [h1t.ne']; ring
  rw [nesterovOmegaStar_def, nesterovOmega_def, h1sub, Real.log_inv]
  field_simp [h1t.ne']; ring

/-! ### 2. Nesterov logarithmic sum bound -/

private lemma half_sq_lt_nesterovOmegaStar {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    r ^ 2 / 2 < nesterovOmegaStar r := by
  let g : ℝ → ℝ := fun t ↦ nesterovOmegaStar t - t ^ 2 / 2
  have hg_mono : StrictMonoOn g (Set.Ico 0 1) := by
    refine strictMonoOn_Ico_zero_one (g' := fun t ↦ t ^ 2 / (1 - t)) (fun t ht ↦ ?_)
      fun t ht ↦ div_pos (sq_pos_of_pos ht.1) (by linarith [ht.2])
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    convert (hasDerivAt_nesterovOmegaStar ht.2).fun_sub hpow using 1; field_simp [h1t]; ring
  have hgr := hg_mono ⟨le_rfl, zero_lt_one⟩ ⟨hr0.le, hr1⟩ hr0
  dsimp [g] at hgr; norm_num at hgr; linarith

private lemma two_nesterovOmegaStar_lt_sq_div {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    2 * nesterovOmegaStar r < r ^ 2 / (1 - r) := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 / (1 - t) - 2 * nesterovOmegaStar t
  have hg_mono : StrictMonoOn g (Set.Ico 0 1) := by
    refine strictMonoOn_Ico_zero_one (g' := fun t ↦ t ^ 2 / (1 - t) ^ 2) (fun t ht ↦ ?_)
      fun t ht ↦ div_pos (sq_pos_of_pos ht.1) (sq_pos_of_pos (by linarith [ht.2]))
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hsub1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    convert ((hasDerivAt_pow 2 t).fun_div hsub1 h1t).fun_sub
      ((hasDerivAt_nesterovOmegaStar ht.2).const_mul 2) using 1
    field_simp [h1t]; ring
  have hgr := hg_mono ⟨le_rfl, zero_lt_one⟩ ⟨hr0.le, hr1⟩ hr0
  dsimp [g] at hgr; norm_num at hgr; linarith

private lemma nesterovOmega_le_div_sq_mul_sq {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hx : x ∈ Set.Icc (-r) r) :
    nesterovOmega x ≤ (nesterovOmegaStar r / r ^ 2) * x ^ 2 := by
  let c : ℝ := nesterovOmegaStar r / r ^ 2
  let h : ℝ → ℝ := fun t ↦ c * t ^ 2 - nesterovOmega t
  have hc_low : 1 < 2 * c := by
    have hlt := half_sq_lt_nesterovOmegaStar hr0 hr1
    rw [show 2 * c = 2 * nesterovOmegaStar r / r ^ 2 by dsimp [c]; ring,
      lt_div_iff₀ (sq_pos_of_pos hr0)]
    linarith
  have hc_high : 2 * c < (1 - r)⁻¹ := by
    have hlt := two_nesterovOmegaStar_lt_sq_div hr0 hr1
    rw [show 2 * c = 2 * nesterovOmegaStar r / r ^ 2 by dsimp [c]; ring,
      div_lt_iff₀ (sq_pos_of_pos hr0)]
    calc 2 * nesterovOmegaStar r < r ^ 2 / (1 - r) := hlt
      _ = (1 - r)⁻¹ * r ^ 2 := by ring
  have hh_deriv : ∀ t, -1 < t → HasDerivAt h (t * (2 * c - 1 / (1 + t))) t := by
    intro t ht; have h1t : 1 + t ≠ 0 := by linarith
    have hquad : HasDerivAt (fun u : ℝ ↦ c * u ^ 2) (2 * c * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul c using 1; ring
    convert hquad.fun_sub (hasDerivAt_nesterovOmega ht) using 1; field_simp [h1t]
  have hh0 : h 0 = 0 := by simp [h]
  have hh_neg : h (-r) = 0 := by
    simp only [h, c, nesterovOmega_def, neg_sq]
    rw [show 1 + -r = 1 - r by ring, nesterovOmegaStar_def]
    field_simp [hr0.ne']; ring
  have hh_nonneg : ∀ y ∈ Set.Icc (-r) r, 0 ≤ h y := by
    intro y hy
    rcases le_or_gt 0 y with hy0 | hy0
    · have hmono := monotoneOn_Icc_of_hasDerivAt_nonneg (a := (0 : ℝ)) (b := r)
        (g' := fun t ↦ t * (2 * c - 1 / (1 + t)))
        (fun t ht ↦ hh_deriv t (by linarith [ht.1])) fun t ht ↦ by
          have hinv : 1 / (1 + t) < 1 := (div_lt_one (by linarith [ht.1])).mpr (by linarith [ht.1])
          exact mul_nonneg ht.1.le (by linarith)
      simpa [hh0] using hmono ⟨le_rfl, hr0.le⟩ ⟨hy0, hy.2⟩ hy0
    · let x₀ : ℝ := (2 * c)⁻¹ - 1
      have h2c_pos : 0 < 2 * c := by linarith
      have hx₀_gt : -r < x₀ := by
        have hinv := inv_strictAnti₀ h2c_pos hc_high; rw [inv_inv] at hinv; dsimp [x₀]; linarith
      have hx₀_lt : x₀ < 0 := by
        have hinv := inv_strictAnti₀ zero_lt_one hc_low; rw [inv_one] at hinv; dsimp [x₀]; linarith
      rcases le_or_gt y x₀ with hyx₀ | hyx₀
      · have hmono := monotoneOn_Icc_of_hasDerivAt_nonneg (a := -r) (b := x₀)
          (g' := fun t ↦ t * (2 * c - 1 / (1 + t)))
          (fun t ht ↦ hh_deriv t (by linarith [ht.1])) fun t ht ↦ by
            have h1t_pos : 0 < 1 + t := by linarith [ht.1]
            have hinv : 2 * c < 1 / (1 + t) := by
              rw [one_div]; exact (lt_inv_comm₀ h1t_pos h2c_pos).mp (by linarith [ht.2])
            exact mul_nonneg_of_nonpos_of_nonpos (by linarith [ht.2]) (by linarith)
        simpa [hh_neg] using hmono ⟨le_rfl, hx₀_gt.le⟩ ⟨hy.1, hyx₀⟩ hy.1
      · have hanti : AntitoneOn h (Set.Icc x₀ 0) := by
          apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x₀ 0)
          · intro t ht; exact (hh_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt
          · intro t ht; rw [interior_Icc] at ht
            exact (hh_deriv t (by linarith [ht.1])).hasDerivWithinAt
          · intro t ht; rw [interior_Icc] at ht
            have h1t_pos : 0 < 1 + t := by linarith [ht.1]
            have hinv : 1 / (1 + t) < 2 * c := by
              rw [one_div]; exact (inv_lt_comm₀ h2c_pos h1t_pos).mp (by linarith [ht.1])
            exact mul_nonpos_of_nonpos_of_nonneg ht.2.le (by linarith)
        simpa [hh0] using hanti ⟨hyx₀.le, hy0.le⟩ ⟨hx₀_lt.le, le_rfl⟩ hy0.le
  have hhy := hh_nonneg x hx; dsimp [h, c] at hhy; linarith

/-- Nesterov's logarithmic sum bound: for a zero-sum vector `b` with `∑ i, (b i)^2 < 1`,
`-∑ i, log (1 + b i) ≤ nesterovOmegaStar √(∑ i, (b i)^2)`. -/
theorem neg_sum_log_one_add_le_nesterovOmegaStar {ι : Type*} [Fintype ι] {b : ι → ℝ}
    (hb_sq : ∑ i, b i ^ 2 < 1) (hb_sum : ∑ i, b i = 0) :
    -∑ i, Real.log (1 + b i) ≤ nesterovOmegaStar (Real.sqrt (∑ i, b i ^ 2)) := by
  have hsum_nonneg : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (b i)
  rcases eq_or_lt_of_le hsum_nonneg with hzero | hpos
  · have hb0 : ∀ i, b i = 0 := fun i ↦ sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (b j)).mp hzero.symm i
        (Finset.mem_univ i)
    rw [← hzero]; simp [hb0]
  · set r : ℝ := Real.sqrt (∑ i, b i ^ 2)
    have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = ∑ i, b i ^ 2 := Real.sq_sqrt hsum_nonneg
    have hr1 : r < 1 := by nlinarith [sq_nonneg (r - 1), hr_sq, hb_sq]
    have hmem : ∀ i, b i ∈ Set.Icc (-r) r := fun i ↦ by
      have hle : b i ^ 2 ≤ r ^ 2 :=
        hr_sq ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg (b j)) (Finset.mem_univ i)
      exact abs_le.mp <|
        (sq_le_sq.mp (by simpa [Real.norm_eq_abs, sq_abs] using hle)).trans_eq (abs_of_pos hr0)
    calc
      -∑ i, Real.log (1 + b i) = ∑ i, nesterovOmega (b i) := by
        simp only [nesterovOmega_def, Finset.sum_sub_distrib, hb_sum, zero_sub]
      _ ≤ ∑ i, (nesterovOmegaStar r / r ^ 2) * b i ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ nesterovOmega_le_div_sq_mul_sq hr0 hr1 (hmem i)
      _ = (nesterovOmegaStar r / r ^ 2) * ∑ i, b i ^ 2 := by rw [Finset.mul_sum]
      _ = nesterovOmegaStar r := by rw [← hr_sq]; field_simp [hr0.ne']

/-! ### 3. One-dimensional standard self-concordant functions -/

/-- A function `f : ℝ → ℝ` is standard self-concordant on an open set `s ⊆ ℝ` if `f` is `C^3`
on `s`, convex on `s` (`0 ≤ f'' t`), and satisfies `(f''' t)^2 ≤ 4 (f'' t)^3` for all `t ∈ s`. -/
def IsSelfConcordant1DOn (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 3 f s ∧
    ∀ t ∈ s, 0 ≤ deriv (deriv f) t ∧
      deriv (deriv (deriv f)) t ^ 2 ≤ 4 * deriv (deriv f) t ^ 3

lemma isSelfConcordant1DOn_def (f : ℝ → ℝ) (s : Set ℝ) :
    IsSelfConcordant1DOn f s ↔
      IsOpen s ∧ ContDiffOn ℝ 3 f s ∧
        ∀ t ∈ s, 0 ≤ deriv (deriv f) t ∧
          deriv (deriv (deriv f)) t ^ 2 ≤ 4 * deriv (deriv f) t ^ 3 :=
  Iff.rfl

/-- Equivalent absolute-value characterization of `Conic.IsSelfConcordant1DOn`:
`|f''' t| ≤ 2 * (f'' t) ^ (3 / 2)` for all `t ∈ s`. -/
theorem isSelfConcordant1DOn_iff_abs_le {f : ℝ → ℝ} {s : Set ℝ} :
    IsSelfConcordant1DOn f s ↔
      IsOpen s ∧ ContDiffOn ℝ 3 f s ∧
        ∀ t ∈ s, 0 ≤ deriv (deriv f) t ∧
          |deriv (deriv (deriv f)) t| ≤ 2 * deriv (deriv f) t ^ ((3 : ℝ) / 2) := by
  simp only [isSelfConcordant1DOn_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦
    and_congr_right fun h2 ↦ ?_
  have hrhs : 0 ≤ 2 * deriv (deriv f) t ^ ((3 : ℝ) / 2) := by positivity
  have hsq : (2 * deriv (deriv f) t ^ ((3 : ℝ) / 2)) ^ 2 = 4 * deriv (deriv f) t ^ 3 := by
    calc (2 * deriv (deriv f) t ^ ((3 : ℝ) / 2)) ^ 2
        = 4 * (deriv (deriv f) t ^ ((3 : ℝ) / 2) * deriv (deriv f) t ^ ((3 : ℝ) / 2)) := by ring
      _ = 4 * deriv (deriv f) t ^ (((3 : ℝ) / 2) + ((3 : ℝ) / 2)) := by
        rw [← Real.rpow_add' h2 (by norm_num)]
      _ = 4 * deriv (deriv f) t ^ (3 : ℕ) := by norm_num
  rw [← sq_abs (deriv (deriv (deriv f)) t), ← hsq]
  exact ⟨fun h ↦ (sq_le_sq₀ (abs_nonneg _) hrhs).mp h,
    fun h ↦ (sq_le_sq₀ (abs_nonneg _) hrhs).mpr h⟩

/-- Restriction of `Conic.IsSelfConcordant1DOn` to an open subset. -/
theorem IsSelfConcordant1DOn.mono {f : ℝ → ℝ} {s t : Set ℝ}
    (hf : IsSelfConcordant1DOn f s) (hts : t ⊆ s) (ht : IsOpen t) :
    IsSelfConcordant1DOn f t :=
  ⟨ht, hf.2.1.mono hts, fun x hx ↦ hf.2.2 x (hts hx)⟩

@[simp]
theorem isSelfConcordant1DOn_const_iff (c : ℝ) (s : Set ℝ) :
    IsSelfConcordant1DOn (fun _ ↦ c) s ↔ IsOpen s :=
  ⟨fun h ↦ h.1, fun hs ↦ ⟨hs, contDiffOn_const, fun _ _ ↦ by simp⟩⟩

/-- Constant functions are self-concordant on any open set. -/
theorem isSelfConcordant1DOn_const (c : ℝ) {s : Set ℝ} (hs : IsOpen s) :
    IsSelfConcordant1DOn (fun _ ↦ c) s :=
  (isSelfConcordant1DOn_const_iff c s).mpr hs

private lemma contDiffOn_deriv_three_derivs {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 3 f s) :
    DifferentiableOn ℝ f s ∧ DifferentiableOn ℝ (deriv f) s ∧
      DifferentiableOn ℝ (deriv (deriv f)) s ∧ ContinuousOn (deriv (deriv f)) s := by
  have hd0 : DifferentiableOn ℝ f s := hf.differentiableOn (by decide)
  have hc1 : ContDiffOn ℝ 2 (deriv f) s := hf.deriv_of_isOpen hs (by decide)
  have hc2 : ContDiffOn ℝ 1 (deriv (deriv f)) s := hc1.deriv_of_isOpen hs (by decide)
  exact ⟨hd0, hc1.differentiableOn (by decide), hc2.differentiableOn (by decide), hc2.continuousOn⟩

private lemma abs_le_two_mul_sqrt_of_sq_le {a x : ℝ} (ha : 0 ≤ a) (hx : x ^ 2 ≤ 4 * a ^ 3) :
    |x| ≤ 2 * a * Real.sqrt a := by
  have hsq : |x| ^ 2 ≤ (2 * a * Real.sqrt a) ^ 2 := by
    rw [sq_abs]
    calc x ^ 2 ≤ 4 * a ^ 3 := hx
      _ = (2 * a * Real.sqrt a) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt ha]; ring
  exact (sq_le_sq₀ (abs_nonneg x) (by positivity)).mp hsq

/-- Binary sum of standard self-concordant functions on the same open set is self-concordant. -/
theorem IsSelfConcordant1DOn.add {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : IsSelfConcordant1DOn f s) (hg : IsSelfConcordant1DOn g s) :
    IsSelfConcordant1DOn (fun t ↦ f t + g t) s := by
  have hs := hf.1
  obtain ⟨hf0, hf1, hf2, _⟩ := contDiffOn_deriv_three_derivs hs hf.2.1
  obtain ⟨hg0, hg1, hg2, _⟩ := contDiffOn_deriv_three_derivs hs hg.2.1
  refine ⟨hs, hf.2.1.add hg.2.1, fun t ht ↦ ?_⟩
  have hder := deriv2_deriv3_of_hasDerivAt hs
    (fun u hu ↦ ((hf0.differentiableAt (hs.mem_nhds hu)).hasDerivAt).fun_add
      ((hg0.differentiableAt (hs.mem_nhds hu)).hasDerivAt))
    (fun u hu ↦ ((hf1.differentiableAt (hs.mem_nhds hu)).hasDerivAt).fun_add
      ((hg1.differentiableAt (hs.mem_nhds hu)).hasDerivAt))
    (fun u hu ↦ ((hf2.differentiableAt (hs.mem_nhds hu)).hasDerivAt).fun_add
      ((hg2.differentiableAt (hs.mem_nhds hu)).hasDerivAt)) ht
  obtain ⟨ha0, ha3⟩ := hf.2.2 t ht
  obtain ⟨hb0, hb3⟩ := hg.2.2 t ht
  rw [hder.1, hder.2]
  refine ⟨add_nonneg ha0 hb0, ?_⟩
  set a := deriv (deriv f) t; set b := deriv (deriv g) t
  set x := deriv (deriv (deriv f)) t; set y := deriv (deriv (deriv g)) t
  have hax := abs_le_two_mul_sqrt_of_sq_le ha0 ha3
  have hby := abs_le_two_mul_sqrt_of_sq_le hb0 hb3
  have hsqrt_a : Real.sqrt a ≤ Real.sqrt (a + b) := Real.sqrt_le_sqrt (by linarith)
  have hsqrt_b : Real.sqrt b ≤ Real.sqrt (a + b) := Real.sqrt_le_sqrt (by linarith)
  have hsum : |x + y| ≤ 2 * (a + b) * Real.sqrt (a + b) := calc
    |x + y| ≤ |x| + |y| := abs_add_le x y
    _ ≤ 2 * a * Real.sqrt a + 2 * b * Real.sqrt b := add_le_add hax hby
    _ ≤ 2 * a * Real.sqrt (a + b) + 2 * b * Real.sqrt (a + b) := by gcongr
    _ = 2 * (a + b) * Real.sqrt (a + b) := by ring
  have hsq_sum := pow_le_pow_left₀ (abs_nonneg _) hsum 2
  rw [sq_abs] at hsq_sum
  calc (x + y) ^ 2 ≤ (2 * (a + b) * Real.sqrt (a + b)) ^ 2 := hsq_sum
    _ = 4 * (a + b) ^ 2 * (Real.sqrt (a + b)) ^ 2 := by ring
    _ = 4 * (a + b) ^ 3 := by rw [Real.sq_sqrt (add_nonneg ha0 hb0)]; ring

/-- Finite sum of standard self-concordant functions on an open set is self-concordant. -/
theorem IsSelfConcordant1DOn.sum {ι : Type*} {F : ι → ℝ → ℝ} {u : Finset ι} {s : Set ℝ}
    (hs : IsOpen s) (hF : ∀ i ∈ u, IsSelfConcordant1DOn (F i) s) :
    IsSelfConcordant1DOn (fun t ↦ ∑ i ∈ u, F i t) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using isSelfConcordant1DOn_const 0 hs
  | @insert a u ha ih =>
    simpa [Finset.sum_insert ha] using
      (hF a (Finset.mem_insert_self a u)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-! ### 4. Canonical quadratic and hyperbolic logarithmic barriers -/

/-- The negative logarithm of a concave quadratic `t ↦ c₀ + c₁ * t - c₂ * t ^ 2` (`c₂ ≥ 0`) is
standard self-concordant on `{t | 0 < c₀ + c₁ * t - c₂ * t ^ 2}`. -/
theorem isSelfConcordant1DOn_neg_log_concave_quad {c₀ c₁ c₂ : ℝ} (hc₂ : 0 ≤ c₂) :
    IsSelfConcordant1DOn (fun t ↦ -Real.log (c₀ + c₁ * t - c₂ * t ^ 2))
      {t : ℝ | 0 < c₀ + c₁ * t - c₂ * t ^ 2} := by
  let q : ℝ → ℝ := fun t ↦ c₀ + c₁ * t - c₂ * t ^ 2
  let q' : ℝ → ℝ := fun t ↦ c₁ - 2 * c₂ * t
  let f : ℝ → ℝ := fun t ↦ -Real.log (q t)
  let s : Set ℝ := {t : ℝ | 0 < q t}
  have hs : IsOpen s := isOpen_lt continuous_const (by fun_prop : Continuous q)
  have hcont : ContDiffOn ℝ 3 f s :=
    ((by fun_prop : ContDiff ℝ 3 q).contDiffOn.log fun t ht ↦ ne_of_gt ht).neg
  have hq_deriv : ∀ t, HasDerivAt q (q' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ c₀ + c₁ * u) c₁ t := by
      simpa using (hasDerivAt_const t c₀).fun_add ((hasDerivAt_id t).const_mul c₁)
    have hquad : HasDerivAt (fun u : ℝ ↦ c₂ * u ^ 2) (2 * c₂ * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul c₂ using 1; ring
    simpa [q, q'] using hlin.fun_sub hquad
  have hq'_deriv : ∀ t, HasDerivAt q' (-2 * c₂) t := fun t ↦ by
    have hmul : HasDerivAt (fun u : ℝ ↦ 2 * c₂ * u) (2 * c₂) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * c₂)
    simpa [q', neg_mul] using (hasDerivAt_const t c₁).fun_sub hmul
  refine ⟨hs, hcont, fun t ht ↦ ?_⟩
  have hder := deriv2_deriv3_of_hasDerivAt hs
    (g₁ := fun u ↦ -(q' u) / q u)
    (g₂ := fun u ↦ (q' u ^ 2 + 2 * c₂ * q u) / q u ^ 2)
    (g₃ := fun u ↦ (-2 * q' u ^ 3 - 6 * c₂ * q u * q' u) / q u ^ 3)
    (fun u hu ↦ by
      have hne : q u ≠ 0 := ne_of_gt hu
      convert ((hq_deriv u).log hne).fun_neg using 1; ring)
    (fun u hu ↦ by
      have hne : q u ≠ 0 := ne_of_gt hu
      convert ((hq'_deriv u).fun_neg.fun_div (hq_deriv u) hne) using 1; field_simp [hne]; ring)
    (fun u hu ↦ by
      have hne : q u ≠ 0 := ne_of_gt hu
      have hsq1 : HasDerivAt (fun x ↦ q' x ^ 2) (2 * q' u * (-2 * c₂)) u := by
        simpa [mul_assoc] using (hq'_deriv u).fun_pow 2
      have hnum : HasDerivAt (fun x ↦ q' x ^ 2 + 2 * c₂ * q x) (-2 * c₂ * q' u) u := by
        convert hsq1.fun_add ((hq_deriv u).const_mul (2 * c₂)) using 1; ring
      have hden : HasDerivAt (fun x ↦ q x ^ 2) (2 * q u * q' u) u := by
        simpa [mul_assoc] using (hq_deriv u).fun_pow 2
      convert hnum.fun_div hden (pow_ne_zero 2 hne) using 1; field_simp [hne]; ring) ht
  have hqt : 0 < q t := ht
  have h_gap :
      4 * deriv (deriv f) t ^ 3 - deriv (deriv (deriv f)) t ^ 2 =
        4 * c₂ ^ 2 * q t ^ 2 * (3 * q' t ^ 2 + 8 * c₂ * q t) / q t ^ 6 := by
    rw [hder.1, hder.2]; field_simp [hqt.ne']; ring
  refine ⟨by rw [hder.1]; positivity, ?_⟩
  rw [← sub_nonneg, h_gap]; positivity

/-- The hyperbolic cone barrier `t ↦ -log ((x + a * t) * (s + b * t) - v ^ 2)` is standard
self-concordant on `{t | 0 < x + a * t ∧ 0 < s + b * t ∧ v ^ 2 < (x + a * t) * (s + b * t)}`. -/
theorem isSelfConcordant1DOn_neg_log_prod_sub_sq (x s a b v : ℝ) :
    IsSelfConcordant1DOn (fun t ↦ -Real.log ((x + a * t) * (s + b * t) - v ^ 2))
      {t : ℝ | 0 < x + a * t ∧ 0 < s + b * t ∧ v ^ 2 < (x + a * t) * (s + b * t)} := by
  let X : ℝ → ℝ := fun t ↦ x + a * t
  let S : ℝ → ℝ := fun t ↦ s + b * t
  let p : ℝ → ℝ := fun t ↦ X t * S t - v ^ 2
  let p' : ℝ → ℝ := fun t ↦ a * S t + b * X t
  let p'' : ℝ := 2 * a * b
  let f : ℝ → ℝ := fun t ↦ -Real.log (p t)
  let D : Set ℝ := {t : ℝ | 0 < X t ∧ 0 < S t ∧ v ^ 2 < X t * S t}
  have hD : IsOpen D :=
    (isOpen_lt continuous_const (by fun_prop : Continuous X)).inter
      ((isOpen_lt continuous_const (by fun_prop : Continuous S)).inter
        (isOpen_lt continuous_const (by fun_prop : Continuous fun t ↦ X t * S t)))
  have hcont : ContDiffOn ℝ 3 f D :=
    ((by fun_prop : ContDiff ℝ 3 p).contDiffOn.log fun t ht ↦ by
      dsimp [p]; linarith [ht.2.2]).neg
  have hX_deriv : ∀ t, HasDerivAt X a t := fun t ↦ by
    simpa [X] using ((hasDerivAt_id t).const_mul a).const_add x
  have hS_deriv : ∀ t, HasDerivAt S b t := fun t ↦ by
    simpa [S] using ((hasDerivAt_id t).const_mul b).const_add s
  have hp_deriv : ∀ t, HasDerivAt p (p' t) t := fun t ↦ by
    convert ((hX_deriv t).fun_mul (hS_deriv t)).fun_sub (hasDerivAt_const t (v ^ 2)) using 1
    dsimp [p']; ring
  have hp'_deriv : ∀ t, HasDerivAt p' p'' t := fun t ↦ by
    convert ((hS_deriv t).const_mul a).fun_add ((hX_deriv t).const_mul b) using 1
    dsimp [p'']; ring
  refine ⟨hD, hcont, fun t ht ↦ ?_⟩
  have hder := deriv2_deriv3_of_hasDerivAt hD
    (g₁ := fun u ↦ -(p' u) / p u)
    (g₂ := fun u ↦ (p' u ^ 2 - p'' * p u) / p u ^ 2)
    (g₃ := fun u ↦ p' u * (3 * p'' * p u - 2 * p' u ^ 2) / p u ^ 3)
    (fun u hu ↦ by
      have hne : p u ≠ 0 := by dsimp [p]; linarith [hu.2.2]
      convert ((hp_deriv u).log hne).fun_neg using 1; ring)
    (fun u hu ↦ by
      have hne : p u ≠ 0 := by dsimp [p]; linarith [hu.2.2]
      convert ((hp'_deriv u).fun_neg.fun_div (hp_deriv u) hne) using 1; field_simp [hne]; ring)
    (fun u hu ↦ by
      have hne : p u ≠ 0 := by dsimp [p]; linarith [hu.2.2]
      have hsq1 : HasDerivAt (fun y ↦ p' y ^ 2) (2 * p' u * p'') u := by
        simpa [mul_assoc] using (hp'_deriv u).fun_pow 2
      have hnum : HasDerivAt (fun y ↦ p' y ^ 2 - p'' * p y) (p' u * p'') u := by
        convert hsq1.fun_sub ((hp_deriv u).const_mul p'') using 1; ring
      have hden : HasDerivAt (fun y ↦ p y ^ 2) (2 * p u * p' u) u := by
        simpa [mul_assoc] using (hp_deriv u).fun_pow 2
      convert hnum.fun_div hden (pow_ne_zero 2 hne) using 1; field_simp [hne]; ring) ht
  have hX : 0 < X t := ht.1; have hS : 0 < S t := ht.2.1
  set u : ℝ := a / X t; set w : ℝ := b / S t; set r : ℝ := v ^ 2 / (X t * S t)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one (mul_pos hX hS)).mpr ht.2.2
  have h1r : 0 < 1 - r := by linarith
  have hp_eq : p t = X t * S t * (1 - r) := by
    dsimp [p, r]; field_simp [hX.ne', hS.ne']
  have hp'_eq : p' t = X t * S t * (u + w) := by
    dsimp [p', u, w]; field_simp [hX.ne', hS.ne']
  have hp''_eq : p'' = 2 * (X t * S t) * (u * w) := by
    dsimp [p'', u, w]; field_simp [hX.ne', hS.ne']
  have h2_id : deriv (deriv f) t =
      ((1 - r) * (u ^ 2 + w ^ 2) + r * (u + w) ^ 2) / (1 - r) ^ 2 := by
    rw [hder.1, hp_eq, hp'_eq, hp''_eq]; field_simp [hX.ne', hS.ne', h1r.ne']; ring
  have h_gap_id :
      4 * deriv (deriv f) t ^ 3 - deriv (deriv (deriv f)) t ^ 2 =
        4 * (u * w) ^ 2 *
          ((1 - r) * (2 * (u ^ 2 + w ^ 2) + (u - w) ^ 2) + 3 * r * (u + w) ^ 2) /
          (1 - r) ^ 4 := by
    rw [hder.1, hder.2, hp_eq, hp'_eq, hp''_eq]; field_simp [hX.ne', hS.ne', h1r.ne']; ring
  refine ⟨by rw [h2_id]; positivity, ?_⟩
  rw [← sub_nonneg, h_gap_id]; positivity

/-! ### 5. Damped Newton domain inclusion and decrease theorem -/

private lemma abs_deriv_inv_sqrt_le_one {f : ℝ → ℝ} {s : Set ℝ}
    (hf : IsSelfConcordant1DOn f s) {t : ℝ} (ht : t ∈ s) (hpos : 0 < deriv (deriv f) t)
    (hd2 : DifferentiableOn ℝ (deriv (deriv f)) s) :
    HasDerivAt (fun x ↦ (Real.sqrt (deriv (deriv f) x))⁻¹)
      (-(deriv (deriv (deriv f)) t / (2 * Real.sqrt (deriv (deriv f) t))) /
        (Real.sqrt (deriv (deriv f) t)) ^ 2) t ∧
      |-(deriv (deriv (deriv f)) t / (2 * Real.sqrt (deriv (deriv f) t))) /
        (Real.sqrt (deriv (deriv f) t)) ^ 2| ≤ 1 := by
  have hdiff := (hd2.differentiableAt (hf.1.mem_nhds ht)).hasDerivAt
  have hsqrt_pos : 0 < Real.sqrt (deriv (deriv f) t) := Real.sqrt_pos.mpr hpos
  refine ⟨(hdiff.sqrt hpos.ne').inv hsqrt_pos.ne', ?_⟩
  have habs3 := abs_le_two_mul_sqrt_of_sq_le hpos.le (hf.2.2 t ht).2
  have hden_pos : 0 < 2 * Real.sqrt (deriv (deriv f) t) * (Real.sqrt (deriv (deriv f) t)) ^ 2 :=
    by positivity
  have hden_eq : 2 * Real.sqrt (deriv (deriv f) t) * (Real.sqrt (deriv (deriv f) t)) ^ 2 =
      2 * deriv (deriv f) t * Real.sqrt (deriv (deriv f) t) := by
    rw [Real.sq_sqrt hpos.le]; ring
  rw [neg_div, abs_neg, div_div, abs_div, abs_of_pos hden_pos, div_le_one hden_pos, hden_eq]
  exact habs3

/-- On `[0, b] ⊆ s`, if `f'' 0 > 0` and `b * √(f'' 0) < 1`, then `f'' t > 0` and
`f'' t ≤ f'' 0 / (1 - t * √(f'' 0)) ^ 2` for all `t ∈ [0, b]`. -/
theorem IsSelfConcordant1DOn.secondDeriv_pos_and_le {f : ℝ → ℝ} {s : Set ℝ} {b : ℝ}
    (hf : IsSelfConcordant1DOn f s) (hbs : Set.Icc 0 b ⊆ s)
    (hf''0 : 0 < deriv (deriv f) 0) (hb : b * Real.sqrt (deriv (deriv f) 0) < 1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 b) :
    0 < deriv (deriv f) t ∧
      deriv (deriv f) t ≤ deriv (deriv f) 0 / (1 - t * Real.sqrt (deriv (deriv f) 0)) ^ 2 := by
  obtain ⟨_, _, hd2, hc2⟩ := contDiffOn_deriv_three_derivs hf.1 hf.2.1
  let g : ℝ → ℝ := deriv (deriv f)
  let ψ : ℝ → ℝ := fun x ↦ (Real.sqrt (g x))⁻¹
  have hpos_all : ∀ x ∈ Set.Icc 0 b, 0 < g x := by
    by_contra hnot; push Not at hnot
    let A : Set ℝ := Set.Icc 0 b ∩ g ⁻¹' Set.Iic 0
    have hA_ne : A.Nonempty := by obtain ⟨x, hx, hgx⟩ := hnot; exact ⟨x, hx, hgx⟩
    have hA_bdd : BddBelow A := ⟨0, fun x hx ↦ hx.1.1⟩
    have hA_closed : IsClosed A :=
      (hc2.mono hbs).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let t₀ : ℝ := sInf A
    have ht₀_mem : t₀ ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
    have ht₀_le_b : t₀ ≤ b := ht₀_mem.1.2
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ by
      have hg0 : g 0 ≤ 0 := by simpa [← h0] using ht₀_mem.2
      linarith
    have hpos_ico : ∀ x ∈ Set.Ico 0 t₀, 0 < g x := fun x hx ↦ by
      by_contra hle; push Not at hle
      exact (csInf_le hA_bdd ⟨⟨hx.1, hx.2.le.trans ht₀_le_b⟩, hle⟩).not_gt hx.2
    have hmono : MonotoneOn (fun x ↦ x - ψ x) (Set.Ico 0 t₀) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 t₀)
      · intro x hx
        have hψ := (abs_deriv_inv_sqrt_le_one hf (hbs ⟨hx.1, hx.2.le.trans ht₀_le_b⟩)
          (hpos_ico x hx) hd2).1
        exact ((hasDerivAt_id x).fun_sub hψ).continuousAt.continuousWithinAt
      · intro x hx; rw [interior_Ico] at hx
        have hψ := (abs_deriv_inv_sqrt_le_one hf (hbs ⟨hx.1.le, hx.2.le.trans ht₀_le_b⟩)
          (hpos_ico x ⟨hx.1.le, hx.2⟩) hd2).1
        exact ((hasDerivAt_id x).fun_sub hψ).hasDerivWithinAt
      · intro x hx; rw [interior_Ico] at hx
        have habs := (abs_deriv_inv_sqrt_le_one hf (hbs ⟨hx.1.le, hx.2.le.trans ht₀_le_b⟩)
          (hpos_ico x ⟨hx.1.le, hx.2⟩) hd2).2
        linarith [abs_le.mp habs]
    have hbound : ∀ x ∈ Set.Ico 0 t₀, (ψ 0 + t₀)⁻¹ ^ 2 ≤ g x := fun x hx ↦ by
      have h0x := hmono ⟨le_rfl, ht₀_pos⟩ hx hx.1
      have hψx_pos : 0 < ψ x := inv_pos.mpr (Real.sqrt_pos.mpr (hpos_ico x hx))
      have hsqrt_ge : (ψ 0 + t₀)⁻¹ ≤ Real.sqrt (g x) := by
        simpa [ψ] using inv_anti₀ hψx_pos (by linarith [hx.2] : ψ x ≤ ψ 0 + t₀)
      simpa [Real.sq_sqrt (hpos_ico x hx).le] using pow_le_pow_left₀ (by positivity) hsqrt_ge 2
    have hle_t₀ : (ψ 0 + t₀)⁻¹ ^ 2 ≤ g t₀ := ge_of_tendsto
      ((hc2.continuousAt (hf.1.mem_nhds (hbs ht₀_mem.1))).tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ico_mem_nhdsLT ht₀_pos) hbound)
    have hψ0_pos : 0 < ψ 0 + t₀ := by linarith [inv_pos.mpr (Real.sqrt_pos.mpr hf''0)]
    have hpos_t₀ : 0 < (ψ 0 + t₀)⁻¹ ^ 2 := by positivity
    have hgt₀ : g t₀ ≤ 0 := ht₀_mem.2
    linarith
  refine ⟨hpos_all t ht, ?_⟩
  have hmono2 : MonotoneOn (fun x ↦ ψ x + x) (Set.Icc 0 b) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg
      (g' := fun x ↦ -(deriv (deriv (deriv f)) x / (2 * Real.sqrt (deriv (deriv f) x))) /
        (Real.sqrt (deriv (deriv f) x)) ^ 2 + 1)
      (fun x hx ↦ (abs_deriv_inv_sqrt_le_one hf (hbs hx) (hpos_all x hx) hd2).1.fun_add
        (hasDerivAt_id x))
      fun x hx ↦ by
        have hx' : x ∈ Set.Icc 0 b := ⟨hx.1.le, hx.2.le⟩
        linarith [abs_le.mp (abs_deriv_inv_sqrt_le_one hf (hbs hx') (hpos_all x hx') hd2).2]
  have h0t := hmono2 ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have hr0 : 0 < Real.sqrt (g 0) := Real.sqrt_pos.mpr hf''0
  have hrt : 0 < Real.sqrt (g t) := Real.sqrt_pos.mpr (hpos_all t ht)
  have hdenom : 0 < 1 - t * Real.sqrt (g 0) := by
    have : t * Real.sqrt (g 0) ≤ b * Real.sqrt (g 0) := mul_le_mul_of_nonneg_right ht.2 hr0.le
    linarith
  have hinv_le : (1 - t * Real.sqrt (g 0)) / Real.sqrt (g 0) ≤ (Real.sqrt (g t))⁻¹ := by
    have hψ_ge : ψ 0 - t ≤ ψ t := by linarith
    dsimp [ψ] at hψ_ge
    calc (1 - t * Real.sqrt (g 0)) / Real.sqrt (g 0) = (Real.sqrt (g 0))⁻¹ - t := by
          field_simp [hr0.ne']
      _ ≤ (Real.sqrt (g t))⁻¹ := hψ_ge
  have hsqrt_le : Real.sqrt (g t) ≤ Real.sqrt (g 0) / (1 - t * Real.sqrt (g 0)) := by
    simpa [inv_div] using inv_anti₀ (by positivity) hinv_le
  have hsq := pow_le_pow_left₀ hrt.le hsqrt_le 2
  rw [Real.sq_sqrt (hpos_all t ht).le, div_pow, Real.sq_sqrt hf''0.le] at hsq
  exact hsq

/-- Nesterov quadratic-exponential upper bound on `[0, b] ⊆ s`:
`f t ≤ f 0 + t * f' 0 + ω_*(t * √(f'' 0))` whenever `f'' 0 > 0` and `b * √(f'' 0) < 1`. -/
theorem IsSelfConcordant1DOn.upper_bound_on_Icc {f : ℝ → ℝ} {s : Set ℝ} {b : ℝ}
    (hf : IsSelfConcordant1DOn f s) (hbs : Set.Icc 0 b ⊆ s)
    (hf''0 : 0 < deriv (deriv f) 0) (hb : b * Real.sqrt (deriv (deriv f) 0) < 1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 b) :
    f t ≤ f 0 + t * deriv f 0 + nesterovOmegaStar (t * Real.sqrt (deriv (deriv f) 0)) := by
  obtain ⟨hd0, hd1, _, _⟩ := contDiffOn_deriv_three_derivs hf.1 hf.2.1
  let r : ℝ := Real.sqrt (deriv (deriv f) 0)
  have hr0 : 0 < r := Real.sqrt_pos.mpr hf''0
  have hr_sq : r ^ 2 = deriv (deriv f) 0 := Real.sq_sqrt hf''0.le
  have hdenom : ∀ x ∈ Set.Icc 0 b, 0 < 1 - x * r := fun x hx ↦ by
    have : x * r ≤ b * r := mul_le_mul_of_nonneg_right hx.2 hr0.le; linarith
  have h1r_deriv : ∀ x ∈ Set.Icc 0 b,
      HasDerivAt (fun u ↦ r / (1 - u * r)) (deriv (deriv f) 0 / (1 - x * r) ^ 2) x := by
    intro x hx; have hne : 1 - x * r ≠ 0 := (hdenom x hx).ne'
    have hden : HasDerivAt (fun u : ℝ ↦ 1 - u * r) (-r) x := by
      have hmul : HasDerivAt (fun u : ℝ ↦ u * r) r x := by
        simpa using (hasDerivAt_id x).mul_const r
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub hmul
    convert (hasDerivAt_const x r).fun_div hden hne using 1
    rw [← hr_sq]; field_simp [hne]; ring
  let h₁ : ℝ → ℝ := fun x ↦ deriv f 0 + (r / (1 - x * r) - r) - deriv f x
  have hh₁_mono : MonotoneOn h₁ (Set.Icc 0 b) :=
    monotoneOn_Icc_of_hasDerivAt_nonneg
      (g' := fun x ↦ deriv (deriv f) 0 / (1 - x * r) ^ 2 - deriv (deriv f) x)
      (fun x hx ↦ (((h1r_deriv x hx).sub_const r).const_add (deriv f 0)).fun_sub
        (hd1.differentiableAt (hf.1.mem_nhds (hbs hx))).hasDerivAt)
      (fun x hx ↦ by
        linarith [(hf.secondDeriv_pos_and_le hbs hf''0 hb ⟨hx.1.le, hx.2.le⟩).2])
  have hh₁_nonneg : ∀ x ∈ Set.Icc 0 b, 0 ≤ h₁ x := fun x hx ↦ by
    simpa [show h₁ 0 = 0 by simp [h₁]] using hh₁_mono ⟨le_rfl, ht.1.trans ht.2⟩ hx hx.1
  let h₂ : ℝ → ℝ := fun x ↦ f 0 + x * deriv f 0 + nesterovOmegaStar (x * r) - f x
  have hh₂_mono : MonotoneOn h₂ (Set.Icc 0 b) :=
    monotoneOn_Icc_of_hasDerivAt_nonneg (g' := h₁)
      (fun x hx ↦ by
        have hxr : x * r < 1 := by linarith [hdenom x hx]
        have hne : 1 - x * r ≠ 0 := (hdenom x hx).ne'
        have hmul : HasDerivAt (fun u : ℝ ↦ u * r) r x := by
          simpa using (hasDerivAt_id x).mul_const r
        have hω : HasDerivAt (nesterovOmegaStar ∘ fun u : ℝ ↦ u * r)
            ((x * r / (1 - x * r)) * r) x := (hasDerivAt_nesterovOmegaStar hxr).comp x hmul
        rw [show (x * r / (1 - x * r)) * r = r / (1 - x * r) - r by field_simp [hne]; ring]
          at hω
        have hlin : HasDerivAt (fun u ↦ f 0 + u * deriv f 0) (deriv f 0) x := by
          simpa using (hasDerivAt_const x (f 0)).fun_add ((hasDerivAt_id x).mul_const (deriv f 0))
        exact (hlin.fun_add hω).fun_sub (hd0.differentiableAt (hf.1.mem_nhds (hbs hx))).hasDerivAt)
      (fun x hx ↦ hh₁_nonneg x ⟨hx.1.le, hx.2.le⟩)
  have hh₂_t := hh₂_mono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  rw [show h₂ 0 = 0 by simp [h₂]] at hh₂_t
  dsimp [h₂, r] at hh₂_t; linarith

/-- Damped Newton decrease on `[0, α] ⊆ s` where `lam = (-f' 0) / √(f'' 0)` and
`α = (-f' 0) / ((1 + lam) * f'' 0)`: `ω(lam) ≤ f 0 - f α`. -/
theorem IsSelfConcordant1DOn.dampedNewton_decrease_of_Icc_subset {f : ℝ → ℝ} {s : Set ℝ}
    (hf : IsSelfConcordant1DOn f s) (hf''0 : 0 < deriv (deriv f) 0) (hf'0 : deriv f 0 < 0)
    (hs : Set.Icc 0 ((-deriv f 0) /
      ((1 + (-deriv f 0) / Real.sqrt (deriv (deriv f) 0)) * deriv (deriv f) 0)) ⊆ s) :
    nesterovOmega ((-deriv f 0) / Real.sqrt (deriv (deriv f) 0)) ≤
      f 0 - f ((-deriv f 0) /
        ((1 + (-deriv f 0) / Real.sqrt (deriv (deriv f) 0)) * deriv (deriv f) 0)) := by
  let r : ℝ := Real.sqrt (deriv (deriv f) 0)
  let lam : ℝ := (-deriv f 0) / r
  let α : ℝ := (-deriv f 0) / ((1 + lam) * deriv (deriv f) 0)
  have hneg : 0 < -deriv f 0 := neg_pos.mpr hf'0
  have hr0 : 0 < r := Real.sqrt_pos.mpr hf''0
  have hr_sq : r ^ 2 = deriv (deriv f) 0 := Real.sq_sqrt hf''0.le
  have hlam0 : 0 < lam := by dsimp [lam]; positivity
  have hα0 : 0 < α := by dsimp [α]; positivity
  have hαr : α * r = lam / (1 + lam) := by
    dsimp [α, lam]; rw [← hr_sq]; field_simp [hr0.ne']
  have hαr_lt : α * r < 1 := by rw [hαr, div_lt_one (by linarith)]; linarith
  have hub := hf.upper_bound_on_Icc hs hf''0 hαr_lt ⟨hα0.le, le_rfl⟩
  change f α ≤ f 0 + α * deriv f 0 + nesterovOmegaStar (α * r) at hub
  rw [hαr, nesterovOmegaStar_div_one_add hlam0.le] at hub
  have hcancel : α * deriv f 0 + lam ^ 2 / (1 + lam) = 0 := by
    dsimp [α, lam]; rw [← hr_sq]; field_simp [hr0.ne']; ring
  linarith

/-- If `0 ∈ s`, `f'' 0 > 0`, `f' 0 < 0`, and `f` blows up to `+∞` at any left boundary point of
`s` in `(0, α]`, then `[0, α] ⊆ s` and `ω(lam) ≤ f 0 - f α`. -/
theorem IsSelfConcordant1DOn.Icc_subset_and_dampedNewton_decrease_of_boundary_atTop
    {f : ℝ → ℝ} {s : Set ℝ} (hf : IsSelfConcordant1DOn f s) (h0s : 0 ∈ s)
    (hf''0 : 0 < deriv (deriv f) 0) (hf'0 : deriv f 0 < 0)
    (hbdry : ∀ t₀ ∈ Set.Ioc 0 ((-deriv f 0) /
      ((1 + (-deriv f 0) / Real.sqrt (deriv (deriv f) 0)) * deriv (deriv f) 0)),
      Set.Ico 0 t₀ ⊆ s → t₀ ∉ s → Filter.Tendsto f (nhdsWithin t₀ (Set.Iio t₀)) Filter.atTop) :
    Set.Icc 0 ((-deriv f 0) /
      ((1 + (-deriv f 0) / Real.sqrt (deriv (deriv f) 0)) * deriv (deriv f) 0)) ⊆ s ∧
      nesterovOmega ((-deriv f 0) / Real.sqrt (deriv (deriv f) 0)) ≤
        f 0 - f ((-deriv f 0) /
          ((1 + (-deriv f 0) / Real.sqrt (deriv (deriv f) 0)) * deriv (deriv f) 0)) := by
  let r : ℝ := Real.sqrt (deriv (deriv f) 0)
  let lam : ℝ := (-deriv f 0) / r
  let α : ℝ := (-deriv f 0) / ((1 + lam) * deriv (deriv f) 0)
  have hneg : 0 < -deriv f 0 := neg_pos.mpr hf'0
  have hr0 : 0 < r := Real.sqrt_pos.mpr hf''0
  have hr_sq : r ^ 2 = deriv (deriv f) 0 := Real.sq_sqrt hf''0.le
  have hlam0 : 0 < lam := by dsimp [lam]; positivity
  have hαr : α * r = lam / (1 + lam) := by
    dsimp [α, lam]; rw [← hr_sq]; field_simp [hr0.ne']
  have hαr_lt : α * r < 1 := by rw [hαr, div_lt_one (by linarith)]; linarith
  have hIcc_sub : Set.Icc 0 α ⊆ s := by
    by_contra hnot
    let B : Set ℝ := Set.Icc 0 α ∩ sᶜ
    have hB_ne : B.Nonempty := Set.not_subset.mp hnot
    have hB_bdd : BddBelow B := ⟨0, fun x hx ↦ hx.1.1⟩
    let t₀ : ℝ := sInf B
    have ht₀_mem : t₀ ∈ B := (isClosed_Icc.inter hf.1.isClosed_compl).csInf_mem hB_ne hB_bdd
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ ht₀_mem.2 (h0 ▸ h0s)
    have hIco_sub : Set.Ico 0 t₀ ⊆ s := fun x hx ↦ by
      by_contra hxns
      exact (csInf_le hB_bdd ⟨⟨hx.1, hx.2.le.trans ht₀_mem.1.2⟩, hxns⟩).not_gt hx.2
    have h_upper : ∀ b ∈ Set.Ico 0 t₀, f b ≤ f 0 + nesterovOmegaStar (α * r) := by
      intro b hb
      have hbr : b * r < 1 := by
        have : b * r ≤ α * r := mul_le_mul_of_nonneg_right (hb.2.le.trans ht₀_mem.1.2) hr0.le
        linarith
      have hub := hf.upper_bound_on_Icc (fun x hx ↦ hIco_sub ⟨hx.1, hx.2.trans_lt hb.2⟩)
        hf''0 hbr ⟨hb.1, le_rfl⟩
      have hω_le := nesterovOmegaStar_mono (mul_nonneg hb.1 hr0.le)
        (mul_le_mul_of_nonneg_right (hb.2.le.trans ht₀_mem.1.2) hr0.le) hαr_lt
      have hlin := mul_nonpos_of_nonneg_of_nonpos hb.1 hf'0.le
      linarith
    have hev_le : ∀ᶠ b in nhdsWithin t₀ (Set.Iio t₀), f b ≤ f 0 + nesterovOmegaStar (α * r) :=
      Filter.eventually_of_mem (Ico_mem_nhdsLT ht₀_pos) h_upper
    have hev_gt : ∀ᶠ b in nhdsWithin t₀ (Set.Iio t₀), f 0 + nesterovOmegaStar (α * r) < f b :=
      hbdry t₀ ⟨ht₀_pos, ht₀_mem.1.2⟩ hIco_sub ht₀_mem.2 (Filter.Ioi_mem_atTop _)
    obtain ⟨b, hle, hgt⟩ := (hev_le.and hev_gt).exists
    linarith
  exact ⟨hIcc_sub, hf.dampedNewton_decrease_of_Icc_subset hf''0 hf'0 hIcc_sub⟩

/-! ### 6. Nontrivial witnesses -/

/-- The canonical 1D logarithmic barrier `t ↦ -log (1 - t)` is standard self-concordant on
`Set.Iio 1`. -/
theorem isSelfConcordant1DOn_neg_log_one_sub :
    IsSelfConcordant1DOn (fun t ↦ -Real.log (1 - t)) (Set.Iio 1) := by
  have h := isSelfConcordant1DOn_neg_log_concave_quad (c₀ := 1) (c₁ := -1) (c₂ := 0) le_rfl
  convert h using 1
  · ext t; ring_nf
  · ext t; simp only [Set.mem_Iio, Set.mem_ofPred_eq]; constructor <;> intro ht <;> linarith

/-- Sharpness witness: scaling `-log (1 - t)` by `1 / 2` violates standard self-concordance on
`Set.Iio 1` (at `t = 0`, `(f''' 0)^2 = 1 > 1 / 2 = 4 * (f'' 0)^3`). -/
theorem not_isSelfConcordant1DOn_half_neg_log_one_sub :
    ¬ IsSelfConcordant1DOn (fun t ↦ -(1 / 2 : ℝ) * Real.log (1 - t)) (Set.Iio 1) := by
  intro hsc
  have hsub1 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := fun t ↦ by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have hder := deriv2_deriv3_of_hasDerivAt isOpen_Iio
    (g₁ := fun t ↦ (1 : ℝ) / 2 / (1 - t))
    (g₂ := fun t ↦ (1 : ℝ) / 2 / (1 - t) ^ 2)
    (g₃ := fun t ↦ 1 / (1 - t) ^ 3)
    (fun t (ht : t < 1) ↦ by
      have h1t : 1 - t ≠ 0 := by linarith
      have h := ((hsub1 t).log h1t).const_mul (-(1 / 2 : ℝ))
      rw [show -(1 / 2 : ℝ) * (-1 / (1 - t)) = (1 : ℝ) / 2 / (1 - t) by field_simp [h1t]] at h
      exact h)
    (fun t (ht : t < 1) ↦ by
      have h1t : 1 - t ≠ 0 := by linarith
      have h := (hasDerivAt_const t ((1 : ℝ) / 2)).fun_div (hsub1 t) h1t
      rw [show (0 * (1 - t) - 1 / 2 * -1) / (1 - t) ^ 2 = (1 : ℝ) / 2 / (1 - t) ^ 2 by
        field_simp [h1t]; ring] at h
      exact h)
    (fun t (ht : t < 1) ↦ by
      have h1t : 1 - t ≠ 0 := by linarith
      have hsq : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (-2 * (1 - t)) t := by
        simpa [mul_assoc] using (hsub1 t).fun_pow 2
      have h := (hasDerivAt_const t ((1 : ℝ) / 2)).fun_div hsq (pow_ne_zero 2 h1t)
      rw [show (0 * (1 - t) ^ 2 - 1 / 2 * (-2 * (1 - t))) / ((1 - t) ^ 2) ^ 2 =
        1 / (1 - t) ^ 3 by field_simp [h1t]; ring] at h
      exact h)
    (by norm_num : (0 : ℝ) ∈ Set.Iio 1)
  have hbad := (hsc.2.2 0 (by norm_num)).2
  rw [hder.1, hder.2] at hbad; norm_num at hbad

end Conic
