module

public import PaperLib.Analysis.Complex.CasoratiWeierstrass
public import PaperLib.Analysis.Nevanlinna.Counting

import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.Mohonko
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.SecondMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Nevanlinna's Second Main Theorem, Picard's Little Theorem, and Totally Ramified Values

This module establishes the Nevanlinna characterization of transcendental entire functions,
Nevanlinna's Second Main Theorem for entire functions, Picard's Little Theorem, and Nevanlinna's
bound of at most two totally ramified values for non-constant entire functions, together with
canonical elementary and sharpness benchmarks:

1. **Nevanlinna characterization of transcendental entire functions**:
   `ValueDistribution.not_isTranscendental_of_isBigO_log`,
   `ValueDistribution.not_isTranscendental_polynomial_eval`,
   `ValueDistribution.exists_eq_polynomial_eval_or_isTranscendental`,
   `ValueDistribution.isTranscendental_iff_isTranscendentalEntire`, and
   `Complex.IsTranscendentalEntire.isTranscendental`.
2. **Nevanlinna's Second Main Theorem (entire form)**:
   `ValueDistribution.characteristic_deriv_le_add_proximity_of_differentiable`,
   `ValueDistribution.second_main_theorem_entire`, and
   `ValueDistribution.second_main_theorem_entire_coe`.
3. **Picard's Little Theorem and odd entire surjectivity**:
   `Complex.subsingleton_compl_range_of_differentiable`,
   `Complex.range_eq_univ_or_exists_eq_compl_singleton`, and
   `Complex.surjective_of_differentiable_of_odd`.
4. **Totally ramified values of entire functions**:
   `Complex.IsTotallyRamifiedValue`, `Complex.totallyRamifiedValues`,
   `Complex.subsingleton_totallyRamifiedValues_polynomial`,
   `Complex.finite_totallyRamifiedValues_of_differentiable`,
   `Complex.ncard_totallyRamifiedValues_le_two_of_differentiable`, and exact evaluations for
   `Complex.exp`, `Complex.sin`, `Complex.cos`, and constant functions.

## Main declarations

* `ValueDistribution.exists_eq_polynomial_eval_or_isTranscendental`,
  `ValueDistribution.isTranscendental_iff_isTranscendentalEntire`,
  `Complex.IsTranscendentalEntire.isTranscendental`
* `ValueDistribution.characteristic_deriv_le_add_proximity_of_differentiable`,
  `ValueDistribution.second_main_theorem_entire`,
  `ValueDistribution.second_main_theorem_entire_coe`
* `Complex.subsingleton_compl_range_of_differentiable`,
  `Complex.range_eq_univ_or_exists_eq_compl_singleton`,
  `Complex.surjective_of_differentiable_of_odd`
* `Complex.IsTotallyRamifiedValue`, `Complex.totallyRamifiedValues`,
  `Complex.subsingleton_totallyRamifiedValues_polynomial`,
  `Complex.finite_totallyRamifiedValues_of_differentiable`,
  `Complex.ncard_totallyRamifiedValues_le_two_of_differentiable`,
  `Complex.totallyRamifiedValues_exp`, `Complex.ncard_totallyRamifiedValues_exp`,
  `Complex.totallyRamifiedValues_sin`, `Complex.ncard_totallyRamifiedValues_sin`,
  `Complex.totallyRamifiedValues_cos`, `Complex.ncard_totallyRamifiedValues_cos`,
  `Complex.totallyRamifiedValues_const`, `Complex.infinite_totallyRamifiedValues_const`

## References

* Shubhodip Mondal, *Surjectivity of maps induced on matrices by polynomials and entire
  functions*, arXiv:1503.04209 (2015) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter Function MeromorphicOn Metric Polynomial Real Set Topology

/-! ### Section 1: Nevanlinna Characterization of Transcendental Entire Functions -/

open PaperLib.ValueDistribution

namespace ValueDistribution

section TranscendentalEntire

private lemma meromorphic_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Meromorphic f :=
  fun z ↦ (hf.analyticAt z).meromorphicAt

private lemma differentiable_deriv_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (deriv f) :=
  fun z ↦ (hf.analyticAt z).deriv.differentiableAt

private lemma exists_antideriv_polynomial (q : ℂ[X]) :
    ∃ Q : ℂ[X], deriv Q.eval = q.eval := by
  let Q : ℂ[X] :=
    ∑ i ∈ Finset.range (q.natDegree + 1), C (q.coeff i / ((i : ℂ) + 1)) * X ^ (i + 1)
  have hQ_der : Q.derivative = q := by
    conv_rhs => rw [q.as_sum_range_C_mul_X_pow]
    dsimp only [Q]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    rw [derivative_C_mul_X_pow, Nat.add_sub_cancel]
    push_cast
    rw [div_mul_cancel₀ _ hi1]
  exact ⟨Q, funext fun z ↦ Q.deriv.trans (by rw [hQ_der])⟩

private lemma exists_eq_polynomial_eval_of_iteratedDeriv_eq_zero :
    ∀ (k : ℕ) {f : ℂ → ℂ}, Differentiable ℂ f → (∀ z : ℂ, iteratedDeriv k f z = 0) →
      ∃ p : ℂ[X], f = p.eval
  | 0, f, _, h0 => ⟨0, funext fun z ↦ by simpa [iteratedDeriv_zero] using h0 z⟩
  | k + 1, f, hf, hk => by
    have hdf : Differentiable ℂ (deriv f) := differentiable_deriv_of_differentiable hf
    have hk' : ∀ z : ℂ, iteratedDeriv k (deriv f) z = 0 := fun z ↦ by
      simpa [iteratedDeriv_succ'] using hk z
    obtain ⟨q, hq⟩ := exists_eq_polynomial_eval_of_iteratedDeriv_eq_zero k hdf hk'
    obtain ⟨Q, hQ⟩ := exists_antideriv_polynomial q
    have hQ_diff : Differentiable ℂ Q.eval := Q.differentiable
    have hsub_deriv : ∀ z : ℂ, deriv (fun w ↦ f w - Q.eval w) z = 0 := fun z ↦ by
      rw [deriv_fun_sub (hf z) (hQ_diff z), hq, hQ, sub_self]
    have hconst : ∀ z : ℂ, f z - Q.eval z = f 0 - Q.eval 0 := fun z ↦
      is_const_of_deriv_eq_zero (hf.sub hQ_diff) hsub_deriv z 0
    refine ⟨Q + C (f 0 - Q.eval 0), funext fun z ↦ ?_⟩
    simp only [eval_add, eval_C]
    linear_combination hconst z

private lemma exists_eq_polynomial_eval_of_frequently_characteristic_le_mul_log {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {M : ℝ}
    (hfreq : ∀ R₀ : ℝ, ∃ R ≥ R₀, characteristic f ⊤ R ≤ M * log R) :
    ∃ p : ℂ[X], f = p.eval := by
  obtain ⟨n, hn⟩ := exists_nat_ge (3 * M)
  refine exists_eq_polynomial_eval_of_iteratedDeriv_eq_zero (n + 1) hf fun c ↦ ?_
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let K : ℝ := ((n + 1).factorial : ℝ) * (3 : ℝ) ^ (n + 1)
  have hK_pos : 0 < K := by positivity
  obtain ⟨R, hR_ge, hTR⟩ := hfreq (max 2 (max (6 * ‖c‖) (K / ε)))
  have hR2 : 2 ≤ R := (le_max_left _ _).trans hR_ge
  have hRc : 6 * ‖c‖ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR_ge
  have hRK : K / ε ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR_ge
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hR3_pos : 0 < R / 3 := by linarith
  have hsphere : ∀ z ∈ sphere c (R / 3), ‖f z‖ ≤ R ^ n := by
    intro z hz
    have hzc : ‖z - c‖ = R / 3 := mem_sphere_iff_norm.mp hz
    have hz_half : ‖z‖ ≤ R / 2 := by
      have htri' : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
        calc ‖z‖ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
          _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
      linarith
    have hz_lt : ‖z‖ < R := by linarith
    have hpl := posLog_norm_le_characteristic_of_differentiable hf z hz_lt
    have hsub_pos : 0 < R - ‖z‖ := sub_pos.mpr hz_lt
    have hratio : (R + ‖z‖) / (R - ‖z‖) ≤ 3 := by
      rw [div_le_iff₀ hsub_pos]
      linarith
    have hT_nn : 0 ≤ characteristic f ⊤ R := characteristic_nonneg hR1
    have hlog_nn : 0 ≤ log R := log_nonneg hR1
    have hpl_le : posLog ‖f z‖ ≤ log (R ^ n) := by
      calc posLog ‖f z‖
          ≤ (R + ‖z‖) / (R - ‖z‖) * characteristic f ⊤ R := hpl
        _ ≤ 3 * characteristic f ⊤ R := mul_le_mul_of_nonneg_right hratio hT_nn
        _ ≤ 3 * (M * log R) := mul_le_mul_of_nonneg_left hTR (by norm_num)
        _ = (3 * M) * log R := by ring
        _ ≤ (n : ℝ) * log R := mul_le_mul_of_nonneg_right hn hlog_nn
        _ = log (R ^ n) := (log_pow R n).symm
    rcases le_or_gt ‖f z‖ 1 with hle1 | hgt1
    · exact hle1.trans (one_le_pow₀ hR1)
    · rw [posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact hgt1.le)] at hpl_le
      exact (log_le_log_iff (zero_lt_one.trans hgt1) (pow_pos hR_pos n)).mp hpl_le
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n + 1) hR3_pos
    hf.diffContOnCl hsphere
  have hsimp : ((n + 1).factorial : ℝ) * R ^ n / (R / 3) ^ (n + 1) = K / R := by
    dsimp only [K]
    rw [div_pow, pow_succ R n]
    field_simp [hR_pos.ne']
  rw [hsimp] at hcauchy
  exact hcauchy.trans ((div_le_iff₀ hR_pos).mpr
    ((div_le_iff₀ hε).mp hRK |>.trans_eq (mul_comm R ε)))

/-- Any function `f : ℂ → ℂ` whose Nevanlinna characteristic satisfies
`characteristic f ⊤ =O[atTop] Real.log` is not transcendental meromorphic. -/
theorem not_isTranscendental_of_isBigO_log {f : ℂ → ℂ}
    (h : characteristic f ⊤ =O[atTop] Real.log) : ¬ IsTranscendental f :=
  fun ht ↦ ht.not_isSmallError_characteristic (IsSmallError.of_isBigO_log ht h)

/-- No complex polynomial evaluation map is transcendental meromorphic in the Nevanlinna sense. -/
theorem not_isTranscendental_polynomial_eval (p : ℂ[X]) :
    ¬ IsTranscendental p.eval := by
  have heq : p.eval = evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) p) :=
    funext fun z ↦ (evalRatFunc_algebraMap p z).symm
  rw [heq]
  exact not_isTranscendental_of_isBigO_log
    (isBigO_characteristic_evalRatFunc_log (algebraMap ℂ[X] (RatFunc ℂ) p))

/-- **Nevanlinna dichotomy for entire functions**: every entire function `f : ℂ → ℂ` is either
equal to the evaluation map of a complex polynomial or transcendental meromorphic in the
Nevanlinna sense (`ValueDistribution.IsTranscendental f`). -/
theorem exists_eq_polynomial_eval_or_isTranscendental {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    (∃ p : ℂ[X], f = p.eval) ∨ IsTranscendental f := by
  by_cases ht : IsTranscendental f
  · exact Or.inr ht
  · left
    have hmero : Meromorphic f := meromorphic_of_differentiable hf
    rw [isTranscendental_def] at ht
    by_cases hpos : ∀ᶠ r in atTop, 0 < characteristic f ⊤ r
    · have hnot_lim : ¬ Tendsto (fun r : ℝ ↦ log r / characteristic f ⊤ r) atTop (𝓝 0) :=
        fun hlim ↦ ht ⟨hmero, hpos, hlim⟩
      rw [Metric.tendsto_atTop] at hnot_lim
      push Not at hnot_lim
      obtain ⟨ε, hε, hfreq⟩ := hnot_lim
      obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hpos
      refine exists_eq_polynomial_eval_of_frequently_characteristic_le_mul_log (M := ε⁻¹) hf
        fun R₀ ↦ ?_
      obtain ⟨R, hR_ge, hdist⟩ := hfreq (max R₀ (max R₁ 2))
      have hR₀ : R₀ ≤ R := (le_max_left _ _).trans hR_ge
      have hRR₁ : R₁ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR_ge
      have hR2 : 2 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR_ge
      have hT_pos : 0 < characteristic f ⊤ R := hR₁ R hRR₁
      have hlog_nn : 0 ≤ log R := log_nonneg (by linarith)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hT_pos.le),
        le_div_iff₀ hT_pos] at hdist
      exact ⟨R, hR₀, (le_inv_mul_iff₀ hε).mpr (by linarith)⟩
    · rw [eventually_atTop] at hpos
      push Not at hpos
      refine exists_eq_polynomial_eval_of_frequently_characteristic_le_mul_log (M := 1) hf
        fun R₀ ↦ ?_
      obtain ⟨R, hR_ge, hle0⟩ := hpos (max R₀ 2)
      have hR₀ : R₀ ≤ R := (le_max_left _ _).trans hR_ge
      have hR2 : 2 ≤ R := (le_max_right _ _).trans hR_ge
      exact ⟨R, hR₀, hle0.trans (by simpa using log_nonneg (by linarith : 1 ≤ R))⟩

/-- **Equivalence of Nevanlinna transcendence and entire transcendence**: for an entire function
`f : ℂ → ℂ`, `ValueDistribution.IsTranscendental f` holds if and only if
`Complex.IsTranscendentalEntire f`. -/
theorem isTranscendental_iff_isTranscendentalEntire {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    IsTranscendental f ↔ Complex.IsTranscendentalEntire f := by
  rw [Complex.isTranscendentalEntire_iff]
  refine ⟨fun ht ↦ ⟨hf, fun p hp ↦ not_isTranscendental_polynomial_eval p (hp ▸ ht)⟩, fun hte ↦ ?_⟩
  rcases exists_eq_polynomial_eval_or_isTranscendental hf with ⟨p, hp⟩ | ht
  · exact absurd hp (hte.2 p)
  · exact ht

end TranscendentalEntire

end ValueDistribution

namespace Complex

/-- Every transcendental entire function is transcendental meromorphic in the Nevanlinna sense. -/
theorem IsTranscendentalEntire.isTranscendental {f : ℂ → ℂ} (hf : IsTranscendentalEntire f) :
    ValueDistribution.IsTranscendental f :=
  (ValueDistribution.isTranscendental_iff_isTranscendentalEntire hf.differentiable).mpr hf

end Complex

/-! ### Section 2: Nevanlinna's Second Main Theorem for Entire Functions -/

namespace ValueDistribution

section SecondMainTheoremEntire

private lemma deriv_ne_zero_codiscrete_of_isTranscendental {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (ht : IsTranscendental f) :
    ∀ᶠ z in codiscrete ℂ, deriv f z ≠ 0 := by
  have hdf : Differentiable ℂ (deriv f) := differentiable_deriv_of_differentiable hf
  have hdf_mero : Meromorphic (deriv f) := meromorphic_of_differentiable hdf
  have hntop : ∀ z : ℂ, meromorphicOrderAt (deriv f) z ≠ ⊤ := by
    intro z htop
    have hcod0 : deriv f =ᶠ[codiscrete ℂ] 0 :=
      hdf_mero.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩
    have hall0 : ∀ w : ℂ, deriv f w = 0 := fun w ↦ by
      have hnhds : deriv f =ᶠ[𝓝[≠] w] 0 := mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod0 w
      have htend1 : Tendsto (deriv f) (𝓝[≠] w) (𝓝 (deriv f w)) :=
        hdf.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have htend0 : Tendsto (deriv f) (𝓝[≠] w) (𝓝 0) :=
        tendsto_const_nhds.congr' hnhds.symm
      exact tendsto_nhds_unique htend1 htend0
    have hconst : f = fun _ ↦ f 0 := funext fun w ↦ is_const_of_deriv_eq_zero hf hall0 w 0
    exact not_isTranscendental_const (f 0) (hconst ▸ ht)
  exact hdf_mero.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun u _ ↦ hntop u

/-- **Entire derivative characteristic bound**: for any entire function `f : ℂ → ℂ` and `1 ≤ r`,
`characteristic (deriv f) ⊤ r ≤ characteristic f ⊤ r + proximity (deriv f / f) ⊤ r`. -/
theorem characteristic_deriv_le_add_proximity_of_differentiable {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {r : ℝ} (hr : 1 ≤ r) :
    characteristic (deriv f) ⊤ r ≤
      characteristic f ⊤ r + proximity (fun z ↦ deriv f z / f z) ⊤ r := by
  have hf_mero : Meromorphic f := meromorphic_of_differentiable hf
  have hdf : Differentiable ℂ (deriv f) := differentiable_deriv_of_differentiable hf
  have hdf_mero : Meromorphic (deriv f) := meromorphic_of_differentiable hdf
  rw [characteristic_top_eq_proximity_of_differentiable hdf r,
    characteristic_top_eq_proximity_of_differentiable hf r]
  by_cases hntop : ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤
  · have hfac : deriv f =ᶠ[codiscrete ℂ] (fun z ↦ deriv f z / f z) * f :=
      (hf_mero.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun u _ ↦ hntop u).mono
        fun _ hz ↦ by simp [Pi.mul_apply, div_mul_cancel₀ _ hz]
    rw [proximity_congr_codiscrete hfac (by linarith)]
    have hmul := proximity_mul_top_le (hdf_mero.fun_div hf_mero) hf_mero r
    simp only [Pi.add_apply] at hmul
    linarith
  · push Not at hntop
    have hcod0 : f =ᶠ[codiscrete ℂ] 0 :=
      hf_mero.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp hntop
    have hd_cod0 : deriv f =ᶠ[codiscrete ℂ] fun _ ↦ (0 : ℂ) :=
      (hf_mero.meromorphicOn.deriv_eventuallyEq_codiscreteWithin
        (Meromorphic.const (0 : ℂ)).meromorphicOn hcod0).mono
        fun _ hz ↦ by simpa [deriv_const] using hz
    rw [proximity_congr_codiscrete hd_cod0 (by linarith), proximity_const]
    simp only [norm_zero, posLog_zero]
    exact add_nonneg (proximity_nonneg r) (proximity_nonneg r)

private lemma proximity_deriv_div_sub_const_isSmallError {f : ℂ → ℂ} (ht : IsTranscendental f)
    (a : ℂ) :
    IsSmallError f (fun r ↦ proximity (fun z ↦ deriv f z / (f z - a)) ⊤ r) := by
  have htr_sub : IsTranscendental (fun z ↦ f z - evalRatFunc (RatFunc.C a) z) :=
    isTranscendental_sub_evalRatFunc ht (RatFunc.C a)
  have hsm := (isSmallError_sub_evalRatFunc_iff ht (RatFunc.C a) _).mp
    (proximity_deriv_div_isSmallError htr_sub)
  refine hsm.congr_eventually (Eventually.of_forall fun r ↦ ?_)
  have hfun : (fun z ↦ deriv (fun w ↦ f w - evalRatFunc (RatFunc.C a) w) z /
      (f z - evalRatFunc (RatFunc.C a) z)) = fun z ↦ deriv f z / (f z - a) := by
    ext z
    simp [evalRatFunc_C]
  rw [hfun]

/-- **Nevanlinna's Second Main Theorem (entire form)**: for every transcendental entire function
`f : ℂ → ℂ` and every finite target set `s : Finset ℂ`, there exists a small error term `S`
(`ValueDistribution.IsSmallError f S`) such that for all `1 ≤ r`,
`((s.card : ℝ) - 1) * T(r, f) ≤ (∑ a ∈ s, N(r, 1 / (f - a)) - N(r, 1 / f')) + S r`. -/
theorem second_main_theorem_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ht : IsTranscendental f) (s : Finset ℂ) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧
      ∀ r : ℝ, 1 ≤ r →
        ((s.card : ℝ) - 1) * characteristic f ⊤ r ≤
          (∑ a ∈ s, logCounting (fun z ↦ (f z - a)⁻¹) ⊤ r -
            logCounting (fun z ↦ (deriv f z)⁻¹) ⊤ r) + S r := by
  have hf_mero : Meromorphic f := meromorphic_of_differentiable hf
  have hdf : Differentiable ℂ (deriv f) := differentiable_deriv_of_differentiable hf
  have hdf_mero : Meromorphic (deriv f) := meromorphic_of_differentiable hdf
  obtain ⟨C_sep, hsep⟩ := Real.exists_sum_posLog_inv_norm_sub_le s
  let g (a : ℂ) : ℂ → ℂ := fun z ↦ f z - a
  have hg_mero (a : ℂ) : Meromorphic (g a) := hf_mero.fun_sub (Meromorphic.const a)
  let C_inv (a : ℂ) : ℝ :=
    max |log ‖g a 0‖| |log ‖meromorphicTrailingCoeffAt (g a) 0‖|
  let C_1 : ℝ := ∑ a ∈ s, (posLog ‖a‖ + log 2 + C_inv a)
  let C_d : ℝ := max |log ‖deriv f 0‖| |log ‖meromorphicTrailingCoeffAt (deriv f) 0‖|
  let S (r : ℝ) : ℝ :=
    proximity (fun z ↦ deriv f z / f z) ⊤ r +
      ∑ a ∈ s, proximity (fun z ↦ deriv f z / (f z - a)) ⊤ r +
      (C_1 + C_sep + C_d + log (s.card : ℝ))
  have hS : IsSmallError f S :=
    ((proximity_deriv_div_isSmallError ht).add
      (IsSmallError.sum s fun a _ ↦ proximity_deriv_div_sub_const_isSmallError ht a)).add
      (IsSmallError.of_const ht (C_1 + C_sep + C_d + log (s.card : ℝ)))
  refine ⟨S, hS, fun r hr ↦ ?_⟩
  let F : ℂ → ℂ := ∑ a ∈ s, (g a)⁻¹
  let G : ℂ → ℂ := ∑ a ∈ s, fun z ↦ deriv f z / (f z - a)
  have hF_mero : Meromorphic F := Meromorphic.sum fun a _ ↦ (hg_mero a).inv
  have hG_mero : Meromorphic G := Meromorphic.sum fun a _ ↦ hdf_mero.div (hg_mero a)
  have hfmt_sum : (s.card : ℝ) * characteristic f ⊤ r ≤
      ∑ a ∈ s, proximity (g a)⁻¹ ⊤ r + ∑ a ∈ s, logCounting (g a)⁻¹ ⊤ r + C_1 := by
    have hterm : ∀ a ∈ s, characteristic f ⊤ r ≤
        (proximity (g a)⁻¹ ⊤ r + logCounting (g a)⁻¹ ⊤ r) +
          (posLog ‖a‖ + log 2 + C_inv a) := fun a _ ↦ by
      have hsh : characteristic f ⊤ r ≤ characteristic (g a) ⊤ r + (posLog ‖a‖ + log 2) := by
        linarith [(abs_le.mp (abs_characteristic_sub_characteristic_shift_le
          (a₀ := a) (r := r) hf_mero)).2]
      have hinv : characteristic (g a) ⊤ r ≤ characteristic (g a)⁻¹ ⊤ r + C_inv a := by
        linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le
          (hg_mero a) (R := r))).2]
      change _ ≤ _ at hinv
      have hdef : characteristic (g a)⁻¹ ⊤ r =
          proximity (g a)⁻¹ ⊤ r + logCounting (g a)⁻¹ ⊤ r := rfl
      linarith
    have hsum := Finset.sum_le_sum hterm
    dsimp only [C_1]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at hsum ⊢
    linarith
  have hsep_prox : ∑ a ∈ s, proximity (g a)⁻¹ ⊤ r ≤ proximity F ⊤ r + C_sep := by
    have hint_a : ∀ a ∈ s, CircleIntegrable (fun z ↦ posLog ‖(g a)⁻¹ z‖) 0 r :=
      fun a _ ↦ (hg_mero a).inv.meromorphicOn.circleIntegrable_posLog_norm
    have hint_lhs : CircleIntegrable (fun z ↦ ∑ a ∈ s, posLog ‖(g a)⁻¹ z‖) 0 r := by
      have hfun : (fun z ↦ ∑ a ∈ s, posLog ‖(g a)⁻¹ z‖) =
          ∑ a ∈ s, fun z ↦ posLog ‖(g a)⁻¹ z‖ := by ext z; simp
      rw [hfun]
      exact CircleIntegrable.sum s hint_a
    have hint_rhs : CircleIntegrable (fun z ↦ posLog ‖F z‖ + C_sep) 0 r :=
      hF_mero.meromorphicOn.circleIntegrable_posLog_norm.add (circleIntegrable_const C_sep 0 r)
    have hpt : ∀ z ∈ sphere (0 : ℂ) |r|,
        (∑ a ∈ s, posLog ‖(g a)⁻¹ z‖) ≤ posLog ‖F z‖ + C_sep := fun z _ ↦ by
      simpa [F, g, Finset.sum_apply, norm_inv] using hsep (f z)
    have havg := circleAverage_mono hint_lhs hint_rhs hpt
    have hlhs_eq : circleAverage (fun z ↦ ∑ a ∈ s, posLog ‖(g a)⁻¹ z‖) 0 r =
        ∑ a ∈ s, proximity (g a)⁻¹ ⊤ r := by
      simp only [proximity_top]
      exact circleAverage_fun_sum hint_a
    have hrhs_eq : circleAverage (fun z ↦ posLog ‖F z‖ + C_sep) 0 r =
        proximity F ⊤ r + C_sep := by
      rw [circleAverage_fun_add hF_mero.meromorphicOn.circleIntegrable_posLog_norm
        (circleIntegrable_const C_sep 0 r), circleAverage_const, proximity_top]
    linarith
  have hF_fac : F =ᶠ[codiscrete ℂ] (deriv f)⁻¹ * G :=
    (deriv_ne_zero_codiscrete_of_isTranscendental hf ht).mono fun z hz ↦ by
      simp only [F, G, g, Pi.mul_apply, Pi.inv_apply, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [div_eq_mul_inv, inv_mul_cancel_left₀ hz]
  have hF_prox : proximity F ⊤ r ≤ proximity (deriv f)⁻¹ ⊤ r + proximity G ⊤ r := by
    rw [proximity_congr_codiscrete hF_fac (by linarith)]
    exact proximity_mul_top_le hdf_mero.inv hG_mero r
  have hG_prox : proximity G ⊤ r ≤
      ∑ a ∈ s, proximity (fun z ↦ deriv f z / (f z - a)) ⊤ r + log (s.card : ℝ) := by
    simpa [G, Finset.sum_apply] using
      proximity_sum_top_le s (fun a z ↦ deriv f z / (f z - a))
        (fun a _ ↦ hdf_mero.div (hg_mero a)) r
  have hdf_inv : proximity (deriv f)⁻¹ ⊤ r + logCounting (deriv f)⁻¹ ⊤ r ≤
      characteristic f ⊤ r + proximity (fun z ↦ deriv f z / f z) ⊤ r + C_d := by
    have hinv : characteristic (deriv f)⁻¹ ⊤ r ≤ characteristic (deriv f) ⊤ r + C_d := by
      linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hdf_mero (R := r))).1]
    have hder := characteristic_deriv_le_add_proximity_of_differentiable hf hr
    have hdef : characteristic (deriv f)⁻¹ ⊤ r =
        proximity (deriv f)⁻¹ ⊤ r + logCounting (deriv f)⁻¹ ⊤ r := rfl
    linarith
  have hg_inv_eq : ∀ a : ℂ, (fun z ↦ (f z - a)⁻¹) = (g a)⁻¹ := fun a ↦ by ext z; rfl
  have hd_inv_eq : (fun z ↦ (deriv f z)⁻¹) = (deriv f)⁻¹ := by ext z; rfl
  simp_rw [hg_inv_eq, hd_inv_eq]
  dsimp only [S]
  linarith

/-- **Nevanlinna's Second Main Theorem (entire `WithTop ℂ` counting form)**: for every
transcendental entire function `f : ℂ → ℂ` and every finite set `s : Finset ℂ`, there exists a
small error term `S` (`ValueDistribution.IsSmallError f S`) such that for all `1 ≤ r`,
`((s.card : ℝ) - 1) * characteristic f ⊤ r ≤
  (∑ a ∈ s, logCounting f (a : WithTop ℂ) r - logCounting (deriv f) 0 r) + S r`. -/
theorem second_main_theorem_entire_coe {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ht : IsTranscendental f) (s : Finset ℂ) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧
      ∀ r : ℝ, 1 ≤ r →
        ((s.card : ℝ) - 1) * characteristic f ⊤ r ≤
          (∑ a ∈ s, logCounting f (a : WithTop ℂ) r - logCounting (deriv f) 0 r) + S r := by
  obtain ⟨S, hS, hbound⟩ := second_main_theorem_entire hf ht s
  refine ⟨S, hS, fun r hr ↦ ?_⟩
  have h_a : ∀ a : ℂ, logCounting (fun z ↦ (f z - a)⁻¹) ⊤ r =
      logCounting f (a : WithTop ℂ) r := fun a ↦ by
    have hfun : (fun z ↦ (f z - a)⁻¹) = (f - fun _ ↦ a)⁻¹ := by ext z; rfl
    rw [hfun, logCounting_inv, ← logCounting_coe_eq_logCounting_sub_const_zero]
  have h_d : logCounting (fun z ↦ (deriv f z)⁻¹) ⊤ r = logCounting (deriv f) 0 r := by
    have hfun : (fun z ↦ (deriv f z)⁻¹) = (deriv f)⁻¹ := by ext z; rfl
    rw [hfun, logCounting_inv]
  simpa only [h_a, h_d] using hbound r hr

end SecondMainTheoremEntire

end ValueDistribution

/-! ### Section 3: Picard's Little Theorem and Surjectivity of Odd Entire Functions -/

namespace Complex

section PicardLittle

private lemma surjective_polynomial_eval_of_nonconst {p : ℂ[X]}
    (hnc : ∃ z w : ℂ, p.eval z ≠ p.eval w) : Function.Surjective p.eval := by
  have hdeg : 0 < p.degree := by
    by_contra hle
    push Not at hle
    rw [Polynomial.degree_le_zero_iff] at hle
    obtain ⟨z, w, hzw⟩ := hnc
    rw [hle] at hzw
    simp at hzw
  intro y
  have hdeg_sub : 0 < (p - C y).degree := by
    rwa [degree_sub_C hdeg]
  obtain ⟨z, hz⟩ := Complex.exists_root hdeg_sub
  refine ⟨z, ?_⟩
  rw [IsRoot.def, eval_sub, eval_C, sub_eq_zero] at hz
  exact hz

/-- **Picard's Little Theorem (complement-subsingleton form)**: for every non-constant entire
function `f : ℂ → ℂ`, the set `(Set.range f)ᶜ` of omitted complex values contains at most one
point. -/
theorem subsingleton_compl_range_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ∃ z w : ℂ, f z ≠ f w) : (Set.range f)ᶜ.Subsingleton := by
  rcases ValueDistribution.exists_eq_polynomial_eval_or_isTranscendental hf with ⟨p, rfl⟩ | ht
  · have hsurj := surjective_polynomial_eval_of_nonconst hnc
    rw [hsurj.range_eq, compl_univ]
    exact subsingleton_empty
  · classical
    intro a ha b hb
    by_contra hab
    let s : Finset ℂ := {a, b}
    have hcard : s.card = 2 := Finset.card_pair hab
    obtain ⟨S, hS, hsmt⟩ := ValueDistribution.second_main_theorem_entire hf ht s
    have hcount_zero : ∀ c ∈ s, ∀ r : ℝ,
        ValueDistribution.logCounting (fun z ↦ (f z - c)⁻¹) ⊤ r = 0 := by
      intro c hc r
      have hc_om : c ∉ Set.range f := by
        rcases Finset.mem_insert.mp hc with rfl | hcb
        · exact ha
        · rw [Finset.mem_singleton.mp hcb]; exact hb
      have hdiff_inv : Differentiable ℂ (fun z ↦ (f z - c)⁻¹) :=
        (hf.sub_const c).inv fun z hz ↦ hc_om ⟨z, sub_eq_zero.mp hz⟩
      exact ValueDistribution.logCounting_top_of_differentiable hdiff_inv r
    have hchar_small : ValueDistribution.IsSmallError f
        (ValueDistribution.characteristic f ⊤) := by
      refine ValueDistribution.IsSmallError.of_abs_le ?_ hS
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have hbound := hsmt r hr
      rw [hcard, Nat.cast_ofNat, Finset.sum_eq_zero fun c hc ↦ hcount_zero c hc r] at hbound
      have hN_nn : 0 ≤ ValueDistribution.logCounting (fun z ↦ (deriv f z)⁻¹) ⊤ r :=
        ValueDistribution.logCounting_nonneg hr
      have hT_nn : 0 ≤ ValueDistribution.characteristic f ⊤ r :=
        ValueDistribution.characteristic_nonneg hr
      rw [abs_of_nonneg hT_nn]
      linarith [le_abs_self (S r)]
    exact ht.not_isSmallError_characteristic hchar_small

/-- **Picard's Little Theorem (range dichotomy)**: for every non-constant entire function
`f : ℂ → ℂ`, either `Set.range f = Set.univ` or `Set.range f = {p}ᶜ` for some `p : ℂ`. -/
theorem range_eq_univ_or_exists_eq_compl_singleton {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ∃ z w : ℂ, f z ≠ f w) :
    Set.range f = Set.univ ∨ ∃ p : ℂ, Set.range f = {p}ᶜ := by
  have hsub := subsingleton_compl_range_of_differentiable hf hnc
  rcases hsub.eq_empty_or_singleton with hemp | ⟨p, hp⟩
  · exact Or.inl (compl_empty_iff.mp hemp)
  · exact Or.inr ⟨p, compl_inj_iff.mp (by rw [hp, compl_compl])⟩

/-- Every non-identically-zero odd entire function `f : ℂ → ℂ` is surjective on `ℂ`. -/
theorem surjective_of_differentiable_of_odd {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hodd : ∀ z : ℂ, f (-z) = -f z) (hne : ∃ z : ℂ, f z ≠ 0) :
    Function.Surjective f := by
  have hf0 : f 0 = 0 := by
    have h0 := hodd 0
    rw [neg_zero] at h0
    linear_combination h0 / 2
  obtain ⟨z₀, hz₀⟩ := hne
  have hnc : ∃ z w : ℂ, f z ≠ f w := ⟨z₀, 0, by rwa [hf0]⟩
  rw [← range_eq_univ]
  rcases range_eq_univ_or_exists_eq_compl_singleton hf hnc with huniv | ⟨p, hp⟩
  · exact huniv
  · exfalso
    have hp0 : p ≠ 0 := by
      rintro rfl
      have hmem : (0 : ℂ) ∈ Set.range f := ⟨0, hf0⟩
      rw [hp] at hmem
      exact hmem rfl
    have hneg_ne : -p ≠ p := fun h ↦ hp0 (by linear_combination -h / 2)
    have hneg_mem : -p ∈ Set.range f := by
      rw [hp]
      exact hneg_ne
    obtain ⟨w, hw⟩ := hneg_mem
    have hp_mem : p ∈ Set.range f := ⟨-w, by rw [hodd, hw, neg_neg]⟩
    rw [hp] at hp_mem
    exact hp_mem rfl

end PicardLittle

/-! ### Section 4: Totally Ramified Values of Entire Functions -/

section TotallyRamifiedValues

/-- A complex value `t : ℂ` is a *totally ramified value* of `f : ℂ → ℂ` if every preimage of `t`
under `f` is a critical point of `f` (`f ⁻¹' {t} ⊆ {z : ℂ | deriv f z = 0}`). Note that any
omitted value `t ∉ Set.range f` satisfies this condition vacuously. -/
def IsTotallyRamifiedValue (f : ℂ → ℂ) (t : ℂ) : Prop :=
  f ⁻¹' {t} ⊆ {z : ℂ | deriv f z = 0}

/-- Definitional characterization of `Complex.IsTotallyRamifiedValue`. -/
theorem isTotallyRamifiedValue_def (f : ℂ → ℂ) (t : ℂ) :
    IsTotallyRamifiedValue f t ↔ f ⁻¹' {t} ⊆ {z : ℂ | deriv f z = 0} := by
  unfold IsTotallyRamifiedValue
  rfl

@[simp, grind =]
theorem isTotallyRamifiedValue_iff {f : ℂ → ℂ} {t : ℂ} :
    IsTotallyRamifiedValue f t ↔ ∀ z : ℂ, f z = t → deriv f z = 0 := by
  rw [isTotallyRamifiedValue_def]
  exact ⟨fun h z hz ↦ @h z hz, fun h ⦃z⦄ hz ↦ h z hz⟩

/-- The set of all totally ramified values of `f : ℂ → ℂ`. -/
def totallyRamifiedValues (f : ℂ → ℂ) : Set ℂ :=
  {t : ℂ | IsTotallyRamifiedValue f t}

/-- Definitional formula for `Complex.totallyRamifiedValues`. -/
theorem totallyRamifiedValues_def (f : ℂ → ℂ) :
    totallyRamifiedValues f = {t : ℂ | IsTotallyRamifiedValue f t} := by
  unfold totallyRamifiedValues
  rfl

@[simp, grind =]
theorem mem_totallyRamifiedValues {f : ℂ → ℂ} {t : ℂ} :
    t ∈ totallyRamifiedValues f ↔ ∀ z : ℂ, f z = t → deriv f z = 0 := by
  rw [totallyRamifiedValues_def, Set.mem_ofPred_eq, isTotallyRamifiedValue_iff]

/-- Every omitted value `t ∉ Set.range f` is vacuously a totally ramified value of `f`. -/
theorem isTotallyRamifiedValue_of_notMem_range {f : ℂ → ℂ} {t : ℂ} (ht : t ∉ Set.range f) :
    IsTotallyRamifiedValue f t :=
  isTotallyRamifiedValue_iff.mpr fun z hz ↦ absurd ⟨z, hz⟩ ht

/-- The set of omitted values `(Set.range f)ᶜ` is contained in `totallyRamifiedValues f`. -/
theorem compl_range_subset_totallyRamifiedValues (f : ℂ → ℂ) :
    (Set.range f)ᶜ ⊆ totallyRamifiedValues f :=
  fun _ ht ↦ isTotallyRamifiedValue_of_notMem_range ht

private lemma two_le_rootMultiplicity_of_isRoot_of_deriv_zero {q : ℂ[X]} {z : ℂ}
    (hq0 : q ≠ 0) (hroot : q.IsRoot z) (hdroot : q.derivative.IsRoot z) :
    2 ≤ q.rootMultiplicity z := by
  have hm_pos : 0 < q.rootMultiplicity z := (Polynomial.rootMultiplicity_pos hq0).mpr hroot
  by_contra hlt
  have hm1 : q.rootMultiplicity z = 1 := by omega
  have hcast_nzd : ((q.rootMultiplicity z : ℂ)) ∈ nonZeroDivisors ℂ := by
    rw [hm1, Nat.cast_one]; exact Submonoid.one_mem _
  have hdmult := Polynomial.derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors
    hroot hcast_nzd
  rw [hm1, Nat.sub_self] at hdmult
  by_cases hd0 : q.derivative = 0
  · have hc := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hd0)
    rw [hc] at hq0 hroot; simp only [IsRoot.def, eval_C] at hroot; exact hq0 (by simp [hroot])
  · have hdpos : 0 < q.derivative.rootMultiplicity z :=
      (Polynomial.rootMultiplicity_pos hd0).mpr hdroot
    omega

/-- **Polynomial totally ramified values bound**: every non-constant complex polynomial
`p : ℂ[X]` (`1 ≤ p.natDegree`) has at most one totally ramified value in `ℂ`. -/
theorem subsingleton_totallyRamifiedValues_polynomial {p : ℂ[X]} (hp : 1 ≤ p.natDegree) :
    (totallyRamifiedValues p.eval).Subsingleton := by
  classical
  intro t₁ ht₁ t₂ ht₂
  by_contra hne
  set d := p.natDegree
  set q₁ : ℂ[X] := p - C t₁
  set q₂ : ℂ[X] := p - C t₂
  have hq₁_deg : q₁.natDegree = d := natDegree_sub_C
  have hq₂_deg : q₂.natDegree = d := natDegree_sub_C
  have hq₁_ne : q₁ ≠ 0 := fun h ↦ by simp [h] at hq₁_deg; omega
  have hq₂_ne : q₂ ≠ 0 := fun h ↦ by simp [h] at hq₂_deg; omega
  have hq₁_cards : q₁.roots.card = d := IsAlgClosed.card_roots_eq_natDegree.trans hq₁_deg
  have hq₂_cards : q₂.roots.card = d := IsAlgClosed.card_roots_eq_natDegree.trans hq₂_deg
  have hd_ge2 : 2 ≤ d := by
    obtain ⟨z, hz_mem⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < q₁.roots.card)
    have hz_root : q₁.IsRoot z := (Polynomial.mem_roots hq₁_ne).mp hz_mem
    have hpz : p.eval z = t₁ := sub_eq_zero.mp (by simpa [q₁] using hz_root)
    have hdz0 : p.derivative.eval z = 0 := by
      have h := mem_totallyRamifiedValues.mp ht₁ z hpz
      rwa [p.deriv] at h
    have hmult2 : 2 ≤ q₁.rootMultiplicity z :=
      two_le_rootMultiplicity_of_isRoot_of_deriv_zero hq₁_ne hz_root
        (by simpa [q₁, derivative_sub] using hdz0)
    have hle_d : q₁.rootMultiplicity z ≤ d := by
      rw [← hq₁_cards, ← Polynomial.count_roots]
      exact Multiset.count_le_card z q₁.roots
    omega
  have hp'_ne : p.derivative ≠ 0 := by
    intro h0
    have hd0 := Polynomial.derivative_eq_zero.mp h0
    omega
  have hp'_cards_le : p.derivative.roots.card ≤ d - 1 :=
    (Polynomial.card_roots' p.derivative).trans (Polynomial.natDegree_derivative_le p)
  let R₁ : Finset ℂ := q₁.roots.toFinset
  let R₂ : Finset ℂ := q₂.roots.toFinset
  let R' : Finset ℂ := p.derivative.roots.toFinset
  have hdisj : Disjoint R₁ R₂ := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have hr₁ : p.eval z = t₁ := sub_eq_zero.mp (by
      simpa [q₁] using (Polynomial.mem_roots hq₁_ne).mp (Multiset.mem_toFinset.mp hz₁))
    have hr₂ : p.eval z = t₂ := sub_eq_zero.mp (by
      simpa [q₂] using (Polynomial.mem_roots hq₂_ne).mp (Multiset.mem_toFinset.mp hz₂))
    exact hne (hr₁.symm.trans hr₂)
  have hbound_q : ∀ (q : ℂ[X]) (t : ℂ), q = p - C t → q ≠ 0 → q.roots.card = d →
      t ∈ totallyRamifiedValues p.eval →
      q.roots.toFinset ⊆ R' ∧
        d ≤ 2 * (∑ z ∈ q.roots.toFinset, p.derivative.rootMultiplicity z) := by
    intro q t hqt hq0 hqcard ht
    have hsub : q.roots.toFinset ⊆ R' := by
      intro z hz
      have hrz : q.IsRoot z := (Polynomial.mem_roots hq0).mp (Multiset.mem_toFinset.mp hz)
      have hpz : p.eval z = t := sub_eq_zero.mp (by simpa [hqt] using hrz)
      have hdz : p.derivative.eval z = 0 := by
        have h := mem_totallyRamifiedValues.mp ht z hpz; rwa [p.deriv] at h
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp'_ne).mpr hdz)
    refine ⟨hsub, ?_⟩
    have hsum_q : ∑ z ∈ q.roots.toFinset, q.rootMultiplicity z = d := by
      simpa [Polynomial.count_roots, hqcard] using Multiset.toFinset_sum_count_eq q.roots
    have hle_term : ∀ z ∈ q.roots.toFinset,
        q.rootMultiplicity z ≤ 2 * p.derivative.rootMultiplicity z := by
      intro z hz
      have hrz : q.IsRoot z := (Polynomial.mem_roots hq0).mp (Multiset.mem_toFinset.mp hz)
      have hpz : p.eval z = t := sub_eq_zero.mp (by simpa [hqt] using hrz)
      have hdz : q.derivative.IsRoot z := by
        have h := mem_totallyRamifiedValues.mp ht z hpz; rw [p.deriv] at h
        simpa [hqt, derivative_sub] using h
      have hm2 := two_le_rootMultiplicity_of_isRoot_of_deriv_zero hq0 hrz hdz
      have hq'_eq : q.derivative = p.derivative := by simp [hqt, derivative_sub]
      have hsub1 : q.rootMultiplicity z - 1 ≤ p.derivative.rootMultiplicity z := by
        rw [← hq'_eq]
        exact Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero q z
          (hq'_eq ▸ hp'_ne)
      omega
    calc d = ∑ z ∈ q.roots.toFinset, q.rootMultiplicity z := hsum_q.symm
      _ ≤ ∑ z ∈ q.roots.toFinset, 2 * p.derivative.rootMultiplicity z :=
          Finset.sum_le_sum hle_term
      _ = 2 * ∑ z ∈ q.roots.toFinset, p.derivative.rootMultiplicity z :=
          (Finset.mul_sum _ _ _).symm
  obtain ⟨hsub₁, hsum₁⟩ := hbound_q q₁ t₁ rfl hq₁_ne hq₁_cards ht₁
  obtain ⟨hsub₂, hsum₂⟩ := hbound_q q₂ t₂ rfl hq₂_ne hq₂_cards ht₂
  have hunion_le : (∑ z ∈ R₁, p.derivative.rootMultiplicity z) +
      (∑ z ∈ R₂, p.derivative.rootMultiplicity z) ≤ d - 1 := by
    rw [← Finset.sum_union hdisj]
    have hsum_R' : ∑ z ∈ R', p.derivative.rootMultiplicity z = p.derivative.roots.card := by
      simpa [R', Polynomial.count_roots] using Multiset.toFinset_sum_count_eq p.derivative.roots
    exact (Finset.sum_le_sum_of_subset (Finset.union_subset hsub₁ hsub₂)).trans
      (hsum_R'.trans_le hp'_cards_le)
  dsimp only [R₁, R₂] at hunion_le
  omega

private lemma sum_logCounting_le_two_mul_deriv_of_totallyRamified {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (ht : ValueDistribution.IsTranscendental f) (s : Finset ℂ)
    (hs : ∀ a ∈ s, IsTotallyRamifiedValue f a) {r : ℝ} (hr : 1 ≤ r) :
    ∑ a ∈ s, ValueDistribution.logCounting (fun z ↦ (f z - a)⁻¹) ⊤ r ≤
      2 * ValueDistribution.logCounting (fun z ↦ (deriv f z)⁻¹) ⊤ r := by
  classical
  have hdf : Differentiable ℂ (deriv f) :=
    ValueDistribution.differentiable_deriv_of_differentiable hf
  have hdf_mero : Meromorphic (deriv f) := ValueDistribution.meromorphic_of_differentiable hdf
  let D (a : ℂ) := (MeromorphicOn.divisor (fun w ↦ f w - a) univ)⁺
  let D' := (MeromorphicOn.divisor (deriv f) univ)⁺
  have hdiv_le : ∑ a ∈ s, D a ≤ D' + D' := fun z ↦ by
    simp only [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply,
      Function.locallyFinsuppWithin.coe_add, Pi.add_apply]
    have hzero_of_ne : ∀ a : ℂ, f z ≠ a → D a z = 0 := fun a hne ↦ by
      have han : AnalyticAt ℂ (fun w ↦ f w - a) z := (hf.analyticAt z).sub analyticAt_const
      have hmero_a : MeromorphicOn (fun w ↦ f w - a) univ :=
        fun w _ ↦ ((hf.analyticAt w).sub analyticAt_const).meromorphicAt
      have hord0 : meromorphicOrderAt (fun w ↦ f w - a) z = 0 := by
        rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hne)]; simp
      change max (MeromorphicOn.divisor (fun w ↦ f w - a) univ z) 0 = 0
      rw [MeromorphicOn.divisor_apply hmero_a (mem_univ z), hord0]; simp
    by_cases hfz : f z ∈ s
    · rw [Finset.sum_eq_single (f z) (fun a _ ha ↦ hzero_of_ne a ha.symm)
        (fun hnot ↦ absurd hfz hnot)]
      set a₀ := f z
      let g : ℂ → ℂ := fun w ↦ f w - a₀
      have hg_diff : Differentiable ℂ g := hf.sub_const a₀
      have hg_mero : Meromorphic g := ValueDistribution.meromorphic_of_differentiable hg_diff
      have hg_an : AnalyticAt ℂ g z := hg_diff.analyticAt z
      have hg_ntop : meromorphicOrderAt g z ≠ ⊤ := fun htop ↦
        ht.not_eventuallyEq_codiscrete_const ⟨a₀,
          (hg_mero.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩).mono
            fun w hw ↦ sub_eq_zero.mp hw⟩
      have hg_pos : 0 < meromorphicOrderAt g z := by
        refine lt_of_le_of_ne hg_an.meromorphicOrderAt_nonneg fun h0 ↦ ?_
        have han0 : analyticOrderAt g z = 0 := by
          have h := hg_an.meromorphicOrderAt_eq; rw [← h0] at h
          exact ENat.map_natCast_eq_zero.mp h.symm
        exact (hg_an.analyticOrderAt_eq_zero.mp han0) (sub_self (f z))
      lift meromorphicOrderAt g z to ℤ using hg_ntop with m hm
      have hm_pos : 1 ≤ m := by
        have hlt : 0 < m := WithTop.coe_lt_coe.mp (hm ▸ hg_pos); omega
      have hm_ne0 : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hd_ord : meromorphicOrderAt (deriv f) z = ((m - 1 : ℤ) : WithTop ℤ) := by
        have h1 := meromorphicOrderAt_deriv_eq_sub_one hm_ne0 hm.symm
        rwa [show deriv g = deriv f from funext fun w ↦ deriv_sub_const (f := f) a₀] at h1
      have hdz0 : deriv f z = 0 := isTotallyRamifiedValue_iff.mp (hs a₀ hfz) z rfl
      have hdf_an : AnalyticAt ℂ (deriv f) z := hdf.analyticAt z
      have hdf_pos : 0 < meromorphicOrderAt (deriv f) z := by
        refine lt_of_le_of_ne hdf_an.meromorphicOrderAt_nonneg fun h0 ↦ ?_
        have han0 : analyticOrderAt (deriv f) z = 0 := by
          have h := hdf_an.meromorphicOrderAt_eq; rw [← h0] at h
          exact ENat.map_natCast_eq_zero.mp h.symm
        exact (hdf_an.analyticOrderAt_eq_zero.mp han0) hdz0
      have hm_ge2 : 2 ≤ m := by
        rw [hd_ord] at hdf_pos; have hlt : 0 < m - 1 := WithTop.coe_lt_coe.mp hdf_pos; omega
      have hDa_val : D a₀ z = m := by
        change max (MeromorphicOn.divisor g univ z) 0 = m
        rw [MeromorphicOn.divisor_apply hg_mero.meromorphicOn (mem_univ z), ← hm]
        simp only [WithTop.untop₀_coe]; omega
      have hD'_val : D' z = m - 1 := by
        change max (MeromorphicOn.divisor (deriv f) univ z) 0 = m - 1
        rw [MeromorphicOn.divisor_apply hdf_mero.meromorphicOn (mem_univ z), hd_ord]
        simp only [WithTop.untop₀_coe]; omega
      rw [hDa_val, hD'_val]; omega
    · rw [Finset.sum_eq_zero fun a ha ↦ hzero_of_ne a fun heq ↦ hfz (heq ▸ ha)]
      have hnn : 0 ≤ D' z := le_max_right (MeromorphicOn.divisor (deriv f) univ z) 0; omega
  have hlc := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr
  rw [map_sum, map_add] at hlc; simp only [Finset.sum_apply, Pi.add_apply] at hlc
  have hlhs : ∀ a : ℂ, (D a).logCounting r =
      ValueDistribution.logCounting (fun z ↦ (f z - a)⁻¹) ⊤ r := fun a ↦ by
    have hfun : (fun z ↦ (f z - a)⁻¹) = (f - fun _ ↦ a)⁻¹ := by ext z; rfl
    rw [hfun, ValueDistribution.logCounting_inv,
      ← ValueDistribution.logCounting_coe_eq_logCounting_sub_const_zero,
      ValueDistribution.logCounting_coe]
  have hrhs : D'.logCounting r =
      ValueDistribution.logCounting (fun z ↦ (deriv f z)⁻¹) ⊤ r := by
    have hfun : (fun z ↦ (deriv f z)⁻¹) = (deriv f)⁻¹ := by ext z; rfl
    rw [hfun, ValueDistribution.logCounting_inv, ValueDistribution.logCounting_zero]
  simp only [hlhs, hrhs] at hlc; linarith

private lemma card_le_two_of_subset_totallyRamifiedValues {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ∃ z w : ℂ, f z ≠ f w) (s : Finset ℂ) (hs : (↑s : Set ℂ) ⊆ totallyRamifiedValues f) :
    s.card ≤ 2 := by
  rcases ValueDistribution.exists_eq_polynomial_eval_or_isTranscendental hf with ⟨p, rfl⟩ | ht
  · have hp_deg : 1 ≤ p.natDegree := by
      by_contra hlt; have h0 : p.natDegree = 0 := by omega
      have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
      obtain ⟨z, w, hzw⟩ := hnc; rw [hc] at hzw; simp at hzw
    have hsub : (↑s : Set ℂ).Subsingleton :=
      (subsingleton_totallyRamifiedValues_polynomial hp_deg).anti hs
    have hle1 : s.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ hsub ha hb
    omega
  · by_contra! hgt2
    have hcard3 : (3 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hgt2
    have hf_mero : Meromorphic f := ValueDistribution.meromorphic_of_differentiable hf
    obtain ⟨S, hS, hsmt⟩ := ValueDistribution.second_main_theorem_entire hf ht s
    let g (a : ℂ) : ℂ → ℂ := fun z ↦ f z - a
    have hg_mero (a : ℂ) : Meromorphic (g a) := hf_mero.fun_sub (Meromorphic.const a)
    let C_a (a : ℂ) : ℝ :=
      Real.posLog ‖a‖ + Real.log 2 +
        max |Real.log ‖g a 0‖| |Real.log ‖meromorphicTrailingCoeffAt (g a) 0‖|
    let C_tot : ℝ := (∑ a ∈ s, C_a a) / 2
    let S' (r : ℝ) : ℝ := 2 * (C_tot + S r)
    have hS' : ValueDistribution.IsSmallError f S' :=
      ((ValueDistribution.IsSmallError.of_const ht C_tot).add hS).const_mul 2
    have hchar_small : ValueDistribution.IsSmallError f
        (ValueDistribution.characteristic f ⊤) := by
      refine ValueDistribution.IsSmallError.of_abs_le ?_ hS'
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have hdiv := sum_logCounting_le_two_mul_deriv_of_totallyRamified hf ht s
        (fun a ha ↦ hs ha) hr
      have hsum_T : ∑ a ∈ s, ValueDistribution.logCounting (fun z ↦ (f z - a)⁻¹) ⊤ r ≤
          (s.card : ℝ) * ValueDistribution.characteristic f ⊤ r + ∑ a ∈ s, C_a a := by
        have hterm : ∀ a ∈ s, ValueDistribution.logCounting (fun z ↦ (f z - a)⁻¹) ⊤ r ≤
            ValueDistribution.characteristic f ⊤ r + C_a a := fun a _ ↦ by
          have hsh : ValueDistribution.characteristic (g a) ⊤ r ≤
              ValueDistribution.characteristic f ⊤ r + (Real.posLog ‖a‖ + Real.log 2) := by
            linarith [(abs_le.mp (ValueDistribution.abs_characteristic_sub_characteristic_shift_le
              (a₀ := a) (r := r) hf_mero)).1]
          have hinv : ValueDistribution.characteristic (g a)⁻¹ ⊤ r ≤
              ValueDistribution.characteristic (g a) ⊤ r +
                max |Real.log ‖g a 0‖| |Real.log ‖meromorphicTrailingCoeffAt (g a) 0‖| := by
            linarith [(abs_le.mp (ValueDistribution.characteristic_sub_characteristic_inv_le
              (hg_mero a) (R := r))).1]
          have hprox_nn : 0 ≤ ValueDistribution.proximity (g a)⁻¹ ⊤ r :=
            ValueDistribution.proximity_nonneg r
          have hdef : ValueDistribution.characteristic (g a)⁻¹ ⊤ r =
              ValueDistribution.proximity (g a)⁻¹ ⊤ r +
                ValueDistribution.logCounting (g a)⁻¹ ⊤ r := rfl
          rw [show (fun z ↦ (f z - a)⁻¹) = (g a)⁻¹ by ext z; rfl]
          dsimp only [C_a]; linarith
        simpa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_le_sum hterm
      have hbound := hsmt r hr
      have hT_nn : 0 ≤ ValueDistribution.characteristic f ⊤ r :=
        ValueDistribution.characteristic_nonneg hr
      have half_le : ValueDistribution.characteristic f ⊤ r / 2 ≤
          ((s.card : ℝ) / 2 - 1) * ValueDistribution.characteristic f ⊤ r := by nlinarith
      rw [abs_of_nonneg hT_nn]
      have hle_S' : ValueDistribution.characteristic f ⊤ r ≤ S' r := by
        dsimp only [S', C_tot]; linarith
      exact hle_S'.trans (le_abs_self (S' r))
    exact ht.not_isSmallError_characteristic hchar_small

/-- **Nevanlinna's Totally Ramified Values Theorem (finiteness)**: for every non-constant entire
function `f : ℂ → ℂ`, the set `Complex.totallyRamifiedValues f` of totally ramified values is
finite. -/
theorem finite_totallyRamifiedValues_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ∃ z w : ℂ, f z ≠ f w) : (totallyRamifiedValues f).Finite := by
  rw [← Set.not_infinite]; intro hinf
  obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq 3
  have hle := card_le_two_of_subset_totallyRamifiedValues hf hnc s hs_sub; omega

/-- **Nevanlinna's Totally Ramified Values Theorem (sharp cardinality bound)**: every non-constant
entire function `f : ℂ → ℂ` has at most `2` totally ramified values in `ℂ`. -/
theorem ncard_totallyRamifiedValues_le_two_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ∃ z w : ℂ, f z ≠ f w) : (totallyRamifiedValues f).ncard ≤ 2 := by
  have hfin := finite_totallyRamifiedValues_of_differentiable hf hnc
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact card_le_two_of_subset_totallyRamifiedValues hf hnc hfin.toFinset (by simp)

/-! ### Section 5: Canonical Benchmarks and Hypothesis-Sharpness Witnesses -/

/-- The unique totally ramified value of `Complex.exp` is `0` (its unique omitted value). -/
@[simp]
theorem totallyRamifiedValues_exp : totallyRamifiedValues Complex.exp = {0} := by
  ext t
  simp only [mem_totallyRamifiedValues, Complex.deriv_exp, mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun ht z hz ↦ by subst ht; exact absurd hz (Complex.exp_ne_zero z)⟩
  by_contra ht0
  exact ht0 (by simpa [Complex.exp_log ht0] using h (Complex.log t) (Complex.exp_log ht0))

/-- `Complex.exp` has `1` totally ramified value. -/
theorem ncard_totallyRamifiedValues_exp : (totallyRamifiedValues Complex.exp).ncard = 1 := by
  rw [totallyRamifiedValues_exp, Set.ncard_singleton]

/-- The totally ramified values of `Complex.sin` are `1` and `-1`, showing sharpness of the upper
bound `2` in `Complex.ncard_totallyRamifiedValues_le_two_of_differentiable`. -/
@[simp]
theorem totallyRamifiedValues_sin : totallyRamifiedValues Complex.sin = {1, -1} := by
  ext t
  simp only [mem_totallyRamifiedValues, Complex.deriv_sin, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro h
    obtain ⟨z, rfl⟩ := Complex.sin_surjective t
    have hcos : Complex.cos z = 0 := h z rfl
    have hsq : Complex.sin z ^ 2 = 1 := by
      have hid := Complex.sin_sq_add_cos_sq z
      rw [hcos] at hid
      linear_combination hid
    exact mul_eq_zero.mp (show (Complex.sin z - 1) * (Complex.sin z + 1) = 0 by
      linear_combination hsq) |>.imp sub_eq_zero.mp add_eq_zero_iff_eq_neg.mp
  · rintro (rfl | rfl) z hz <;> {
      have hsq : Complex.cos z ^ 2 = 0 := by
        have hid := Complex.sin_sq_add_cos_sq z
        rw [hz] at hid
        linear_combination hid
      exact sq_eq_zero_iff.mp hsq }

/-- `Complex.sin` has `2` totally ramified values. -/
theorem ncard_totallyRamifiedValues_sin : (totallyRamifiedValues Complex.sin).ncard = 2 := by
  rw [totallyRamifiedValues_sin, Set.ncard_pair (by norm_num)]

/-- The totally ramified values of `Complex.cos` are `1` and `-1`, showing sharpness of the upper
bound `2` in `Complex.ncard_totallyRamifiedValues_le_two_of_differentiable`. -/
@[simp]
theorem totallyRamifiedValues_cos : totallyRamifiedValues Complex.cos = {1, -1} := by
  ext t
  simp only [mem_totallyRamifiedValues, Complex.deriv_cos, neg_eq_zero, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · intro h
    obtain ⟨z, rfl⟩ := Complex.cos_surjective t
    have hsin : Complex.sin z = 0 := h z rfl
    have hsq : Complex.cos z ^ 2 = 1 := by
      have hid := Complex.sin_sq_add_cos_sq z
      rw [hsin] at hid
      linear_combination hid
    exact mul_eq_zero.mp (show (Complex.cos z - 1) * (Complex.cos z + 1) = 0 by
      linear_combination hsq) |>.imp sub_eq_zero.mp add_eq_zero_iff_eq_neg.mp
  · rintro (rfl | rfl) z hz <;> {
      have hsq : Complex.sin z ^ 2 = 0 := by
        have hid := Complex.sin_sq_add_cos_sq z
        rw [hz] at hid
        linear_combination hid
      exact sq_eq_zero_iff.mp hsq }

/-- `Complex.cos` has `2` totally ramified values. -/
theorem ncard_totallyRamifiedValues_cos : (totallyRamifiedValues Complex.cos).ncard = 2 := by
  rw [totallyRamifiedValues_cos, Set.ncard_pair (by norm_num)]

/-- Every complex number is a totally ramified value of a constant map `fun _ ↦ c`, showing
sharpness of the non-constancy hypothesis in `finite_totallyRamifiedValues_of_differentiable`. -/
@[simp]
theorem totallyRamifiedValues_const (c : ℂ) :
    totallyRamifiedValues (fun _ ↦ c) = Set.univ := by
  ext t
  simp

/-- The set of totally ramified values of any constant map `fun _ ↦ c` is infinite. -/
theorem infinite_totallyRamifiedValues_const (c : ℂ) :
    (totallyRamifiedValues (fun _ ↦ c)).Infinite := by
  rw [totallyRamifiedValues_const]
  exact Set.infinite_univ

end TotallyRamifiedValues

end Complex

