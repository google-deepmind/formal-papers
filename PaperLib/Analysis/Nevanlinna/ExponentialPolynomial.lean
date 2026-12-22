module

public import PaperLib.Analysis.Nevanlinna.AttainedRamification
public import TauCeti.Analysis.Complex.GrowthOrder

import PaperLib.Analysis.Nevanlinna.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Meromorphic.Order

/-!
# Exponential-Polynomial Normal Form and Ramification Polynomials

This module establishes the canonical representation `f(z) = a + P(z) * exp(g(z))` for
transcendental entire functions with a finite `a`-fiber, characterizes attained totally ramified
values of such exponential polynomials, and constructs a non-zero polynomial `P` satisfying
`P(z) * (f(z) - a) * (f(z) - b) = (f'(z))^2` when `f` has order at most `1` (`TauCeti.OrderLE f 1`)
and two distinct attained totally ramified values `a ≠ b`.

## Main declarations

* `Complex.exists_poly_mul_exp_of_finite_fiber`
* `Complex.isAttainedTotallyRamified_add_poly_mul_exp_iff`
* `Complex.exists_poly_mul_sub_eq_deriv_sq_of_orderLE_one`

## References

* Oleg Mushkarov, Nikolai Nikolov, *A Picard little theorem for entire functions of matrices*,
  arXiv:2412.08678 (2024) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Bornology Filter MeasureTheory MeromorphicOn Metric Polynomial Real Set Topology

namespace Complex

section ExponentialPolynomial

private lemma meromorphic_of_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Meromorphic f :=
  fun z ↦ (hf.analyticAt z).meromorphicAt

private lemma poly_attains_every_value {P : ℂ[X]} (hP : 1 ≤ P.natDegree) (a : ℂ) :
    ∃ z : ℂ, P.eval z = a := by
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree)
  have hP_deg : 0 < P.degree := by rw [Polynomial.degree_eq_natDegree hP_ne]; exact_mod_cast hP
  have hdeg_pos : 0 < (P - Polynomial.C a).degree := by rwa [Polynomial.degree_sub_C hP_deg]
  obtain ⟨z₀, hz₀⟩ := Complex.exists_root hdeg_pos
  exact ⟨z₀, sub_eq_zero.mp (by simpa using hz₀)⟩

/-- If a transcendental entire function `f : ℂ → ℂ` attains `a : ℂ` at most finitely many times,
then `f z = a + P.eval z * Complex.exp (g z)` for a monic polynomial `P : ℂ[X]` and a
non-constant entire function `g : ℂ → ℂ`. -/
theorem exists_poly_mul_exp_of_finite_fiber {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (htrans : ValueDistribution.IsTranscendental f) {a : ℂ}
    (hfin : {z : ℂ | f z = a}.Finite) :
    ∃ (P : ℂ[X]) (g : ℂ → ℂ),
      P.Monic ∧ Differentiable ℂ g ∧ (¬ ∃ c, ∀ z, g z = c) ∧
      ∀ z, f z = a + P.eval z * Complex.exp (g z) := by
  classical
  have hnc : ¬ ∃ c : ℂ, ∀ z, f z = c := fun ⟨c, hc⟩ ↦
    htrans.not_eventuallyEq_codiscrete_const ⟨c, Eventually.of_forall hc⟩
  let h : ℂ → ℂ := fun z ↦ f z - a
  have hh_diff : Differentiable ℂ h := hf.sub_const a
  have hh_ne : ∃ z : ℂ, h z ≠ 0 := by
    by_contra! hall; exact hnc ⟨a, fun z ↦ sub_eq_zero.mp (hall z)⟩
  set S : Finset ℂ := hfin.toFinset
  let P : ℂ[X] := ∏ z₀ ∈ S, (Polynomial.X - Polynomial.C z₀) ^ analyticOrderNatAt h z₀
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic S _ fun z₀ _ ↦ (Polynomial.monic_X_sub_C z₀).pow _
  have hP_ne : P ≠ 0 := Polynomial.Monic.ne_zero hP_monic
  have hP_eval :
      (fun w ↦ P.eval w) = ∏ z₀ ∈ S, (fun x ↦ x - z₀) ^ analyticOrderNatAt h z₀ :=
    funext fun z ↦ by simp [P, Polynomial.eval_prod]
  have hdiv_eq :
      MeromorphicOn.divisor h univ = MeromorphicOn.divisor (fun w ↦ P.eval w) univ := by
    ext z
    rw [hh_diff.divisor_univ_eq_analyticOrderNatAt z,
      P.differentiable.divisor_univ_eq_analyticOrderNatAt z,
      show analyticOrderNatAt (fun w ↦ P.eval w) z =
        (analyticOrderAt (∏ z₀ ∈ S, (fun x ↦ x - z₀) ^ analyticOrderNatAt h z₀) z).toNat from
        congr_arg (fun F ↦ (analyticOrderAt F z).toNat) hP_eval,
      TauCeti.analyticOrderAt_prod_sub_pow]
    split_ifs with hzS
    · simp
    · have hfz_ne : f z ≠ a := fun hfa ↦ hzS (hfin.mem_toFinset.mpr hfa)
      simp [analyticOrderNatAt,
        (hh_diff.analyticAt z).analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hfz_ne)]
  have hP_exists_ne : ∃ z : ℂ, P.eval z ≠ 0 := by
    by_contra! hall
    exact hP_ne (Polynomial.funext fun z ↦ by simpa using hall z)
  obtain ⟨g, hg_diff, hfac, _⟩ := hh_diff.exists_differentiable_eq_exp_mul_of_divisor_eq
    P.differentiable hh_ne hP_exists_ne hdiv_eq
  have hg_nc : ¬ ∃ c : ℂ, ∀ z, g z = c := by
    rintro ⟨c, hc⟩
    let Q : ℂ[X] := Polynomial.C a + Polynomial.C (Complex.exp c) * P
    have hfQ : f = fun z ↦ Q.eval z := funext fun z ↦ by
      have h1 := hfac z; dsimp only [h] at h1
      simp only [Q, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul]
      rw [hc z] at h1; linear_combination h1
    exact ValueDistribution.not_isTranscendental_polynomial_eval Q (hfQ ▸ htrans)
  refine ⟨P, g, hP_monic, hg_diff, hg_nc, fun z ↦ ?_⟩
  have h1 := hfac z; dsimp only [h] at h1; linear_combination h1

private lemma isTranscendental_add_poly_mul_exp (a : ℂ) {P : ℂ[X]} (hP0 : P ≠ 0)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hg_nc : ¬ ∃ c, ∀ z, g z = c) :
    ValueDistribution.IsTranscendental (fun z ↦ a + P.eval z * Complex.exp (g z)) := by
  let f : ℂ → ℂ := fun z ↦ a + P.eval z * Complex.exp (g z)
  have hf_diff : Differentiable ℂ f :=
    (differentiable_const a).add (P.differentiable.mul hg.cexp)
  rcases ValueDistribution.exists_eq_polynomial_eval_or_isTranscendental hf_diff with
      ⟨Q, hfQ⟩ | ht
  · exfalso
    have hQ_sub : ∀ z : ℂ, P.eval z * Complex.exp (g z) = (Q - Polynomial.C a).eval z :=
      fun z ↦ by
      have hz := congr_fun hfQ z; dsimp only [f] at hz
      simp only [Polynomial.eval_sub, Polynomial.eval_C]; linear_combination hz
    have hlead_ne : P.leadingCoeff ≠ 0 := P.leadingCoeff_ne_zero.mpr hP0
    have hlead_pos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr hlead_ne
    have hlead_bigO : (fun z ↦ P.leadingCoeff * z ^ P.natDegree) =O[cobounded ℂ] P.eval := by
      simpa [Polynomial.eval_monomial] using
        P.isEquivalent_cobounded_leading_monomial.symm.isBigO
    obtain ⟨C₁, hC₁⟩ := (Q - Polynomial.C a).isBigO_cobounded_pow_natDegree.bound
    obtain ⟨C₂, hC₂⟩ := hlead_bigO.bound
    have hexp_poly : (fun z ↦ Complex.exp (g z)) =O[cobounded ℂ]
        (· ^ (Q - Polynomial.C a).natDegree) := by
      refine IsBigO.of_bound ((max C₁ 0 * max C₂ 0) / ‖P.leadingCoeff‖) ?_
      filter_upwards [hC₁, hC₂, eventually_cobounded_le_norm (1 : ℝ)] with z h1 h2 hz1
      have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
      have hpow_ge1 : (1 : ℝ) ≤ ‖z‖ ^ P.natDegree := one_le_pow₀ hz1
      have h2' : ‖P.leadingCoeff‖ * ‖z‖ ^ P.natDegree ≤ max C₂ 0 * ‖P.eval z‖ :=
        (by simpa [norm_mul, norm_pow] using h2 :
          ‖P.leadingCoeff‖ * ‖z‖ ^ P.natDegree ≤ C₂ * ‖P.eval z‖).trans
          (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (norm_nonneg _))
      have hPz_ne : P.eval z ≠ 0 := fun hPz0 ↦ by
        rw [hPz0, norm_zero, mul_zero] at h2'
        linarith [mul_pos hlead_pos (pow_pos hz_pos P.natDegree)]
      have heq_div : Complex.exp (g z) = (Q - Polynomial.C a).eval z / P.eval z :=
        eq_div_of_mul_eq hPz_ne ((mul_comm _ _).trans (hQ_sub z))
      rw [heq_div, norm_div, norm_pow, div_le_iff₀ (norm_pos_iff.mpr hPz_ne)]
      have h1' : ‖(Q - Polynomial.C a).eval z‖ ≤
          max C₁ 0 * ‖z‖ ^ (Q - Polynomial.C a).natDegree :=
        (by simpa [norm_pow] using h1 :
          ‖(Q - Polynomial.C a).eval z‖ ≤ C₁ * ‖z‖ ^ (Q - Polynomial.C a).natDegree).trans
          (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (by positivity))
      have hlead_le : ‖P.leadingCoeff‖ ≤ max C₂ 0 * ‖P.eval z‖ := by nlinarith
      have hpow_nn : 0 ≤ ‖z‖ ^ (Q - Polynomial.C a).natDegree := by positivity
      have hdiv_le : max C₁ 0 * ‖z‖ ^ (Q - Polynomial.C a).natDegree ≤
          ((max C₁ 0 * max C₂ 0) / ‖P.leadingCoeff‖) *
            ‖z‖ ^ (Q - Polynomial.C a).natDegree * ‖P.eval z‖ := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hlead_pos]
        have hmul := mul_le_mul_of_nonneg_left hlead_le (mul_nonneg (le_max_right C₁ 0) hpow_nn)
        linarith [show max C₁ 0 * ‖z‖ ^ (Q - Polynomial.C a).natDegree *
            (max C₂ 0 * ‖P.eval z‖) =
            max C₁ 0 * max C₂ 0 * ‖z‖ ^ (Q - Polynomial.C a).natDegree * ‖P.eval z‖ by ring]
      exact h1'.trans hdiv_le
    obtain ⟨E, _, hE⟩ := hg.cexp.exists_eq_polynomial_eval_of_isBigO_pow hexp_poly
    have hE_deg0 : E.natDegree = 0 := by
      by_contra! hpos
      obtain ⟨z₀, hz₀⟩ := poly_attains_every_value (by omega : 1 ≤ E.natDegree) 0
      exact Complex.exp_ne_zero (g z₀) ((congr_fun hE z₀).trans hz₀)
    have hE_const : ∀ z : ℂ, Complex.exp (g z) = E.coeff 0 := fun z ↦ by
      rw [congr_fun hE z, Polynomial.eq_C_of_natDegree_eq_zero hE_deg0]; simp
    have hdg0 : ∀ z : ℂ, deriv g z = 0 := fun z ↦ by
      have hd : deriv (fun w ↦ Complex.exp (g w)) z = 0 := by
        rw [show (fun w ↦ Complex.exp (g w)) = fun _ ↦ E.coeff 0 from funext hE_const]; simp
      rw [deriv_cexp (hg z), mul_eq_zero] at hd
      exact hd.resolve_left (Complex.exp_ne_zero _)
    exact hg_nc ⟨g 0, fun z ↦ is_const_of_deriv_eq_zero hg hdg0 z 0⟩
  · exact ht

/-- Characterization of attained totally ramified values of `z ↦ a + P.eval z * Complex.exp (g z)`
for monic `P : ℂ[X]` and non-constant entire `g : ℂ → ℂ`. -/
theorem isAttainedTotallyRamified_add_poly_mul_exp_iff {a : ℂ} {P : ℂ[X]} (hP : P.Monic)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hg_nc : ¬ ∃ c, ∀ z, g z = c) (b : ℂ) :
    IsAttainedTotallyRamified (fun z ↦ a + P.eval z * Complex.exp (g z)) b ↔
      b = a ∧ 1 ≤ P.natDegree ∧ ∀ z, P.eval z = 0 → 2 ≤ P.rootMultiplicity z := by
  classical
  let f : ℂ → ℂ := fun z ↦ a + P.eval z * Complex.exp (g z)
  have hf_diff : Differentiable ℂ f :=
    (differentiable_const a).add (P.differentiable.mul hg.cexp)
  have hP0 : P ≠ 0 := Polynomial.Monic.ne_zero hP
  have hf_nc : ¬ ∃ c : ℂ, ∀ z, f z = c := by
    rintro ⟨c, hc⟩
    by_cases hca : c = a
    · subst hca
      exact hP0 (Polynomial.funext fun z ↦ by
        have hz := hc z; dsimp only [f] at hz
        simpa using (mul_eq_zero.mp (sub_eq_zero.mp (by linear_combination hz))).resolve_right
          (Complex.exp_ne_zero _))
    · have hP_deg0 : P.natDegree = 0 := by
        by_contra! hpos
        obtain ⟨z₀, hz₀⟩ := poly_attains_every_value (by omega : 1 ≤ P.natDegree) 0
        have hz := hc z₀; dsimp only [f] at hz
        rw [hz₀, zero_mul, add_zero] at hz
        exact hca hz.symm
      have hP1 : P = 1 := eq_one_of_monic_natDegree_zero hP hP_deg0
      have hexp_const : ∀ z : ℂ, Complex.exp (g z) = c - a := fun z ↦ by
        have hz := hc z; dsimp only [f] at hz
        rw [hP1, Polynomial.eval_one, one_mul] at hz; linear_combination hz
      have hdg0 : ∀ z : ℂ, deriv g z = 0 := fun z ↦ by
        have hd : deriv (fun w ↦ Complex.exp (g w)) z = 0 := by
          rw [show (fun w ↦ Complex.exp (g w)) = fun _ ↦ c - a from funext hexp_const]; simp
        rw [deriv_cexp (hg z), mul_eq_zero] at hd
        exact hd.resolve_left (Complex.exp_ne_zero _)
      exact hg_nc ⟨g 0, fun z ↦ is_const_of_deriv_eq_zero hg hdg0 z 0⟩
  have hderiv_f : ∀ z : ℂ, deriv f z =
      ((Polynomial.derivative P).eval z + P.eval z * deriv g z) * Complex.exp (g z) := fun z ↦ by
    have hd : HasDerivAt (fun w ↦ a + P.eval w * Complex.exp (g w))
        (0 + ((Polynomial.derivative P).eval z * Complex.exp (g z) +
          P.eval z * (Complex.exp (g z) * deriv g z))) z :=
      (hasDerivAt_const z a).fun_add
        ((P.hasDerivAt z).fun_mul (hg.differentiableAt.hasDerivAt.cexp))
    change deriv (fun w ↦ a + P.eval w * Complex.exp (g w)) z = _
    rw [hd.deriv]; ring
  constructor
  · intro hb
    have hba : b = a := by
      by_contra hba
      rcases eq_or_ne P.natDegree 0 with hdeg0 | hdeg_ne0
      · have hP1 : P = 1 := eq_one_of_monic_natDegree_zero hP hdeg0
        have homits_a : ∀ z : ℂ, f z ≠ a := fun z hfa ↦ by
          dsimp only [f] at hfa
          rw [hP1, Polynomial.eval_one, one_mul] at hfa
          exact Complex.exp_ne_zero _ (sub_eq_zero.mp (by linear_combination hfa))
        exact not_isAttainedTotallyRamified_of_omits hf_diff hf_nc homits_a b hb
      · have htrans := isTranscendental_add_poly_mul_exp a hP0 hg hg_nc
        have hfin_a : {z : ℂ | f z = a}.Finite := by
          refine (P.roots.toFinset.finite_toSet).subset fun z hfa ↦ ?_
          change a + P.eval z * Complex.exp (g z) = a at hfa
          have hPz : P.eval z = 0 :=
            (mul_eq_zero.mp (sub_eq_zero.mp (by linear_combination hfa))).resolve_right
              (Complex.exp_ne_zero _)
          exact Finset.mem_coe.mpr
            (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr hPz))
        have hNa := ValueDistribution.truncatedLogCounting_isSmallError_of_finite
          hf_diff.continuous htrans hfin_a
        have hmult_b : ∀ z : ℂ, f z = b →
            2 ≤ ValueDistribution.zeroMultiplicity (fun w ↦ f w - b) z :=
          ((isAttainedTotallyRamified_iff_zeroMultiplicity hf_diff
            (fun heq ↦ hf_nc ⟨b, fun w ↦ congr_fun heq w⟩)).mp hb).2
        obtain ⟨Cb, hCb⟩ := ValueDistribution.mul_truncatedLogCounting_le_characteristic_add
          hf_diff (by norm_num) hmult_b
        obtain ⟨S, hS_small, hsmt⟩ :=
          ValueDistribution.second_main_theorem_entire_truncated hf_diff htrans {a, b}
        refine htrans.not_isSmallError_characteristic (ValueDistribution.IsSmallError.of_abs_le ?_
          (((hNa.add hS_small).const_mul 2).add
            (ValueDistribution.IsSmallError.of_const htrans Cb)))
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
        have hle := hsmt r hr1
        rw [Finset.card_pair (Ne.symm hba), Finset.sum_pair (Ne.symm hba), Nat.cast_ofNat] at hle
        have h2 := hCb r hr1; norm_num at h2
        rw [abs_of_nonneg (ValueDistribution.characteristic_nonneg (f := f) (a := ⊤) hr1)]
        exact (by linarith : ValueDistribution.characteristic f ⊤ r ≤
          2 * (ValueDistribution.truncatedLogCounting f a r + S r) + Cb).trans (le_abs_self _)
    subst hba
    have hb_iff := isAttainedTotallyRamified_iff.mp hb
    obtain ⟨z₀, hz₀⟩ := hb_iff.1
    change b + P.eval z₀ * Complex.exp (g z₀) = b at hz₀
    have hPz₀ : P.eval z₀ = 0 :=
      (mul_eq_zero.mp (sub_eq_zero.mp (by linear_combination hz₀))).resolve_right
        (Complex.exp_ne_zero _)
    have hdeg1 : 1 ≤ P.natDegree := by
      by_contra! hdeg0
      have hP1 : P = 1 := eq_one_of_monic_natDegree_zero hP (by omega)
      simp [hP1] at hPz₀
    refine ⟨rfl, hdeg1, fun z hPz ↦ ?_⟩
    have hfz : f z = b := by dsimp only [f]; rw [hPz, zero_mul, add_zero]
    have hdfz : deriv f z = 0 := hb_iff.2 z hfz
    rw [hderiv_f z, hPz, zero_mul, add_zero, mul_eq_zero] at hdfz
    have hdPz : (Polynomial.derivative P).eval z = 0 := hdfz.resolve_right (Complex.exp_ne_zero _)
    exact (Polynomial.one_lt_rootMultiplicity_iff_isRoot hP0).mpr ⟨hPz, hdPz⟩
  · rintro ⟨rfl, hdeg1, hmult⟩
    obtain ⟨z₀, hz₀⟩ := poly_attains_every_value hdeg1 0
    refine isAttainedTotallyRamified_iff.mpr
      ⟨⟨z₀, by rw [hz₀, zero_mul, add_zero]⟩, fun z hfz ↦ ?_⟩
    have hPz : P.eval z = 0 :=
      (mul_eq_zero.mp (sub_eq_zero.mp (by linear_combination hfz))).resolve_right
        (Complex.exp_ne_zero _)
    have hm2 := hmult z hPz
    have hdPz : (Polynomial.derivative P).eval z = 0 :=
      ((Polynomial.one_lt_rootMultiplicity_iff_isRoot hP0).mp (by omega)).2
    rw [hderiv_f z, hPz, hdPz, zero_mul, add_zero, zero_mul]

private lemma meromorphicOrderAt_num_ge_den_at_ramified {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ¬ ∃ c : ℂ, ∀ z, f z = c) {a b : ℂ} (hab : a ≠ b)
    (ha : IsAttainedTotallyRamified f a) {z : ℂ} (hfa : f z = a) :
    meromorphicOrderAt (fun w ↦ (f w - a) * (f w - b)) z ≤
      meromorphicOrderAt (fun w ↦ (deriv f w) ^ 2) z := by
  have hfb : f z ≠ b := fun hfb ↦ hab (hfa.symm.trans hfb)
  have hord_b : meromorphicOrderAt (fun w ↦ f w - b) z = 0 := by
    rw [((hf.sub_const b).analyticAt z).meromorphicOrderAt_eq,
      ((hf.sub_const b).analyticAt z).analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hfb)]
    simp
  have hga_ord_ne : analyticOrderAt (fun w ↦ f w - a) z ≠ ⊤ :=
    (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z
      fun w ↦ (hf.sub_const a).analyticAt w).not.mpr fun h0 ↦
      hnc ⟨a, fun w ↦ sub_eq_zero.mp (congr_fun h0 w)⟩
  set m := analyticOrderNatAt (fun w ↦ f w - a) z
  have hm2 : 2 ≤ m := by
    have h2 := ((isAttainedTotallyRamified_iff_analyticOrderAt hf a).mp ha).2 z hfa
    rw [← Nat.cast_analyticOrderNatAt hga_ord_ne] at h2
    exact_mod_cast h2
  have hord_a : meromorphicOrderAt (fun w ↦ f w - a) z = (m : ℤ) := by
    rw [((hf.sub_const a).analyticAt z).meromorphicOrderAt_eq, ← ENat.natCast_toNat hga_ord_ne]
    simp [m, analyticOrderNatAt]
  have hdg_ord : meromorphicOrderAt (deriv f) z = ((m - 1 : ℕ) : ℤ) := by
    have hdg_eq : deriv (fun w ↦ f w - a) = deriv f := funext fun w ↦ deriv_sub_const a
    have hga_cast : analyticOrderAt (fun w ↦ f w - a) z = ((m - 1 : ℕ) : ENat) + 1 := by
      rw [← Nat.cast_analyticOrderNatAt hga_ord_ne]
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm
    have hdg1 := analyticOrderAt_deriv_of_pos ((hf.sub_const a).analyticAt z) hga_cast
    rw [hdg_eq] at hdg1
    rw [(hf.deriv.analyticAt z).meromorphicOrderAt_eq, hdg1, ENat.map_natCast]
  rw [fun_meromorphicOrderAt_mul ((hf.sub_const a).analyticAt z).meromorphicAt
      ((hf.sub_const b).analyticAt z).meromorphicAt,
    fun_meromorphicOrderAt_pow (hf.deriv.analyticAt z).meromorphicAt,
    hord_a, hord_b, add_zero, hdg_ord]
  change ((m : ℤ) : WithTop ℤ) ≤ ((2 : ℤ) : WithTop ℤ) * (((m - 1 : ℕ) : ℤ) : WithTop ℤ)
  rw [← WithTop.coe_mul]
  exact WithTop.coe_le_coe.mpr (by omega)

private lemma exists_entire_mul_sub_eq_deriv_sq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {a b : ℂ} (hab : a ≠ b) (ha : IsAttainedTotallyRamified f a)
    (hb : IsAttainedTotallyRamified f b) :
    ∃ φ : ℂ → ℂ, Differentiable ℂ φ ∧
      (∀ z : ℂ, φ z * ((f z - a) * (f z - b)) = (deriv f z) ^ 2) ∧
      (∃ z : ℂ, φ z ≠ 0) ∧
      (φ =ᶠ[codiscrete ℂ] fun z ↦
        (deriv (fun w ↦ f w - a) z / (f z - a)) * (deriv (fun w ↦ f w - b) z / (f z - b))) := by
  have hnc := nonconst_of_two_attainedTotallyRamified hab ha hb
  let num : ℂ → ℂ := fun z ↦ (deriv f z) ^ 2
  let den : ℂ → ℂ := fun z ↦ (f z - a) * (f z - b)
  have hnum_diff : Differentiable ℂ num := hf.deriv.pow 2
  have hden_diff : Differentiable ℂ den := (hf.sub_const a).mul (hf.sub_const b)
  have hnum_mer : Meromorphic num := meromorphic_of_diff hnum_diff
  have hden_mer : Meromorphic den := meromorphic_of_diff hden_diff
  have hqm : MeromorphicOn (fun z ↦ num z / den z) univ :=
    hnum_mer.meromorphicOn.div hden_mer.meromorphicOn
  let φ : ℂ → ℂ := toMeromorphicNFOn (fun z ↦ num z / den z) univ
  have hφ_nf : MeromorphicNFOn φ univ := meromorphicNFOn_toMeromorphicNFOn _ _
  have hden_ne : ∃ z : ℂ, den z ≠ 0 := by
    by_contra! hall
    have h0 : ∀ w, f w = a ∨ f w = b := fun w ↦ by
      rcases mul_eq_zero.mp (hall w) with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (sub_eq_zero.mp h2)
    obtain ⟨z₁, hz₁⟩ := (isAttainedTotallyRamified_iff.mp ha).1
    obtain ⟨z₂, hz₂⟩ := (isAttainedTotallyRamified_iff.mp hb).1
    have hcl : IsClopen (f ⁻¹' {a}) := by
      refine ⟨isClosed_singleton.preimage hf.continuous, ?_⟩
      have hcompl : (f ⁻¹' {a})ᶜ = f ⁻¹' {b} := by
        ext w; simp only [mem_compl_iff, mem_preimage, mem_singleton_iff]
        exact ⟨fun hne ↦ (h0 w).resolve_left hne, fun hfb hfa ↦ hab (hfa.symm.trans hfb)⟩
      rw [← isClosed_compl_iff, hcompl]; exact isClosed_singleton.preimage hf.continuous
    have huniv := (isClopen_iff.mp hcl).resolve_left (Set.ne_empty_iff_nonempty.mpr ⟨z₁, hz₁⟩)
    have hz₂a : f z₂ = a := by
      have : z₂ ∈ f ⁻¹' {a} := huniv ▸ mem_univ z₂
      simpa using this
    exact hab (hz₂a.symm.trans hz₂)
  have hden_ne_top : ∀ z : ℂ, meromorphicOrderAt den z ≠ ⊤ := fun z ↦
    (hden_diff.differentiableOn.analyticOnNhd
      isOpen_univ).meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
      (let ⟨w, hw⟩ := hden_ne; ⟨w, mem_univ w, hw⟩) (mem_univ z)
  have hφ_ord : ∀ z : ℂ, 0 ≤ meromorphicOrderAt φ z := fun z ↦ by
    dsimp only [φ]
    rw [meromorphicOrderAt_toMeromorphicNFOn hqm (mem_univ z),
      fun_meromorphicOrderAt_div (hnum_mer z) (hden_mer z)]
    have hden_le : meromorphicOrderAt den z ≤ meromorphicOrderAt num z := by
      by_cases hfa : f z = a
      · exact meromorphicOrderAt_num_ge_den_at_ramified hf hnc hab ha hfa
      · by_cases hfb : f z = b
        · have hcomm : den = fun w ↦ (f w - b) * (f w - a) := funext fun w ↦ mul_comm _ _
          rw [hcomm]
          exact meromorphicOrderAt_num_ge_den_at_ramified hf hnc hab.symm hb hfb
        · have hord_a : meromorphicOrderAt (fun w ↦ f w - a) z = 0 := by
            rw [((hf.sub_const a).analyticAt z).meromorphicOrderAt_eq,
              ((hf.sub_const a).analyticAt z).analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hfa)]
            simp
          have hord_b : meromorphicOrderAt (fun w ↦ f w - b) z = 0 := by
            rw [((hf.sub_const b).analyticAt z).meromorphicOrderAt_eq,
              ((hf.sub_const b).analyticAt z).analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hfb)]
            simp
          dsimp only [den]
          rw [fun_meromorphicOrderAt_mul ((hf.sub_const a).analyticAt z).meromorphicAt
            ((hf.sub_const b).analyticAt z).meromorphicAt, hord_a, hord_b, add_zero]
          exact (hnum_diff.analyticAt z).meromorphicOrderAt_nonneg
    cases hden_c : meromorphicOrderAt den z with
    | top => exact absurd hden_c (hden_ne_top z)
    | coe k =>
      rw [hden_c] at hden_le
      cases hnum_c : meromorphicOrderAt num z with
      | top => simp
      | coe n =>
        rw [hnum_c] at hden_le
        have hkn : k ≤ n := WithTop.coe_le_coe.mp hden_le
        exact WithTop.coe_le_coe.mpr (by omega)
  have hφ_diff : Differentiable ℂ φ := fun z ↦
    ((hφ_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp (hφ_ord z)).differentiableAt
  have hφ_cod : φ =ᶠ[codiscrete ℂ] fun z ↦ num z / den z :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mpr fun z ↦
      hqm.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)
  have hden_ne_cod : ∀ᶠ z : ℂ in codiscrete ℂ, den z ≠ 0 :=
    hden_mer.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun z _ ↦ hden_ne_top z
  have hφ_eq : ∀ z : ℂ, φ z * ((f z - a) * (f z - b)) = (deriv f z) ^ 2 := fun z ↦ by
    have hnhds : (fun w ↦ φ w * den w) =ᶠ[𝓝[≠] z] num := by
      filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.mp hφ_cod z,
        mem_codiscrete_iff_forall_mem_nhdsNE.mp hden_ne_cod z] with w hφw hdenw
      rw [hφw, div_mul_cancel₀ _ hdenw]
    have hcont : ContinuousAt (fun w ↦ φ w * den w) z :=
      DifferentiableAt.continuousAt ((hφ_diff.mul hden_diff) z)
    exact (hcont.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (DifferentiableAt.continuousAt (hnum_diff z))).mp hnhds |>.eq_of_nhds
  have hφ_ne : ∃ z : ℂ, φ z ≠ 0 := by
    by_contra! hall
    have hdf0 : ∀ z : ℂ, deriv f z = 0 := fun z ↦ by
      have hsq := hφ_eq z; rw [hall z, zero_mul] at hsq
      exact sq_eq_zero_iff.mp hsq.symm
    exact hnc ⟨f 0, fun z ↦ is_const_of_deriv_eq_zero hf hdf0 z 0⟩
  refine ⟨φ, hφ_diff, hφ_eq, hφ_ne, ?_⟩
  filter_upwards [hφ_cod, hden_ne_cod] with z hφz hdenz
  rw [hφz]
  have hfa : f z - a ≠ 0 := left_ne_zero_of_mul hdenz
  have hfb : f z - b ≠ 0 := right_ne_zero_of_mul hdenz
  have hda : deriv (fun w ↦ f w - a) z = deriv f z := deriv_sub_const a
  have hdb : deriv (fun w ↦ f w - b) z = deriv f z := deriv_sub_const b
  dsimp only [num, den]; rw [hda, hdb]; field_simp [hfa, hfb]

/-- If `f : ℂ → ℂ` is entire of order at most `1` (`TauCeti.OrderLE f 1`) and admits two distinct
attained totally ramified values `a ≠ b`, then there exists a non-zero polynomial `P : ℂ[X]` such
that `P.eval z * ((f z - a) * (f z - b)) = (deriv f z) ^ 2` for all `z : ℂ`. -/
theorem exists_poly_mul_sub_eq_deriv_sq_of_orderLE_one {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hord : TauCeti.OrderLE f 1) {a b : ℂ} (hab : a ≠ b)
    (ha : IsAttainedTotallyRamified f a) (hb : IsAttainedTotallyRamified f b) :
    ∃ P : ℂ[X], P ≠ 0 ∧ ∀ z : ℂ, P.eval z * ((f z - a) * (f z - b)) = (deriv f z) ^ 2 := by
  obtain ⟨φ, hφ_diff, hφ_eq, hφ_ne, hφ_cod⟩ := exists_entire_mul_sub_eq_deriv_sq hf hab ha hb
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    hord.exists_norm_le_mul_exp_rpow hf.continuous (by norm_num : (1 : ℝ) < 2)
  set C₁ := max C₀ 1
  have hC₁_ge1 : 1 ≤ C₁ := le_max_right C₀ 1
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁_ge1
  have hf_char :
      ∀ ρ : ℝ, 1 ≤ ρ → ValueDistribution.characteristic f ⊤ ρ ≤ Real.log C₁ + ρ ^ 2 := by
    intro ρ hρ1
    rw [ValueDistribution.characteristic_top_eq_proximity_of_differentiable hf ρ,
      ValueDistribution.proximity_top]
    have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ1
    have hpt : ∀ z ∈ sphere (0 : ℂ) |ρ|, posLog ‖f z‖ ≤ Real.log C₁ + ρ ^ 2 := fun z hz ↦ by
      have hz_norm : ‖z‖ = ρ := by
        simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos hρ_pos] using hz
      have hfz : ‖f z‖ ≤ C₁ * Real.exp (ρ ^ 2) := by
        calc ‖f z‖ ≤ C₀ * Real.exp (‖z‖ ^ (2 : ℝ)) := hC₀ z
          _ = C₀ * Real.exp (ρ ^ 2) := by rw [hz_norm, Real.rpow_two]
          _ ≤ C₁ * Real.exp (ρ ^ 2) := mul_le_mul_of_nonneg_right (le_max_left C₀ 1)
              (Real.exp_nonneg _)
      have hprod_ge1 : 1 ≤ C₁ * Real.exp (ρ ^ 2) :=
        one_le_mul_of_one_le_of_one_le hC₁_ge1 (Real.one_le_exp (sq_nonneg ρ))
      calc posLog ‖f z‖ ≤ posLog (C₁ * Real.exp (ρ ^ 2)) :=
            posLog_le_posLog (by linarith [norm_nonneg (f z)]) hfz
        _ = Real.log (C₁ * Real.exp (ρ ^ 2)) :=
            posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hprod_ge1)
        _ = Real.log C₁ + ρ ^ 2 := by
            rw [Real.log_mul hC₁_pos.ne' (Real.exp_ne_zero _), Real.log_exp]
    have havg := circleAverage_mono
      (meromorphic_of_diff hf).meromorphicOn.circleIntegrable_posLog_norm
      (circleIntegrable_const _ _ _) hpt
    rwa [circleAverage_const] at havg
  have hga_mer : Meromorphic (fun w ↦ f w - a) := meromorphic_of_diff (hf.sub_const a)
  have hgb_mer : Meromorphic (fun w ↦ f w - b) := meromorphic_of_diff (hf.sub_const b)
  obtain ⟨Ca, hCa_nn, hgg_a⟩ := PaperLib.ValueDistribution.proximity_deriv_div_le hga_mer
  obtain ⟨Cb, hCb_nn, hgg_b⟩ := PaperLib.ValueDistribution.proximity_deriv_div_le hgb_mer
  set M : ℝ := Real.log C₁ + 4 + posLog ‖a‖ + posLog ‖b‖ + Real.log 2
  have hM_ge1 : 1 ≤ M := by
    have hlogC : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁_ge1
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    dsimp [M]; linarith [posLog_nonneg (x := ‖a‖), posLog_nonneg (x := ‖b‖)]
  set K_φ : ℝ := Ca + Cb + 4 * posLog 2 + 4 * Real.log M
  have hKφ_nn : 0 ≤ K_φ := by
    have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM_ge1
    dsimp [K_φ]; linarith [posLog_nonneg (x := (2 : ℝ))]
  have hshift_bound : ∀ v : ℂ, v ∈ ({a, b} : Set ℂ) → ∀ r : ℝ, 1 ≤ r →
      posLog (ValueDistribution.characteristic (fun w ↦ f w - v) ⊤ (2 * r)) ≤
        Real.log M + 2 * Real.log r := by
    intro v hv r hr1
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have h2r1 : 1 ≤ 2 * r := by linarith
    set T_v := ValueDistribution.characteristic (fun w ↦ f w - v) ⊤ (2 * r)
    have hshift := (abs_le.mp (ValueDistribution.abs_characteristic_sub_characteristic_shift_le
      (meromorphic_of_diff hf) (a₀ := v) (r := 2 * r))).1
    have hshift' : -(posLog ‖v‖ + Real.log 2) ≤
        ValueDistribution.characteristic f ⊤ (2 * r) - T_v := hshift
    have h1 := hf_char (2 * r) h2r1
    have hr_sq : 1 ≤ r ^ 2 := one_le_pow₀ hr1
    have hlogC : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁_ge1
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have ha_nn : 0 ≤ posLog ‖a‖ := posLog_nonneg
    have hb_nn : 0 ≤ posLog ‖b‖ := posLog_nonneg
    have hv_le : posLog ‖v‖ ≤ posLog ‖a‖ + posLog ‖b‖ := by
      rcases hv with rfl | rfl <;> linarith
    have h2r_sq : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
    rw [h2r_sq] at h1
    have hrem_nn : 0 ≤ Real.log C₁ + posLog ‖a‖ + posLog ‖b‖ + Real.log 2 := by linarith
    have hT_le : T_v ≤ M * r ^ 2 := by
      calc T_v ≤ Real.log C₁ + 4 * r ^ 2 + posLog ‖a‖ + posLog ‖b‖ + Real.log 2 := by linarith
        _ ≤ (Real.log C₁ + 4 + posLog ‖a‖ + posLog ‖b‖ + Real.log 2) * r ^ 2 := by
            nlinarith [mul_nonneg hrem_nn (by linarith : 0 ≤ r ^ 2 - 1)]
        _ = M * r ^ 2 := rfl
    have hnn : 0 ≤ T_v := ValueDistribution.characteristic_nonneg h2r1
    have hprod_ge1 : 1 ≤ M * r ^ 2 := one_le_mul_of_one_le_of_one_le hM_ge1 hr_sq
    calc posLog T_v ≤ posLog (M * r ^ 2) := posLog_le_posLog (by linarith) hT_le
      _ = Real.log (M * r ^ 2) :=
          posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hprod_ge1)
      _ = Real.log M + 2 * Real.log r := by
          rw [Real.log_mul (zero_lt_one.trans_le hM_ge1).ne' (pow_ne_zero 2 hr_pos.ne'),
            Real.log_pow]; norm_num
  have hφ_char : ∀ r : ℝ, 1 ≤ r →
      ValueDistribution.characteristic φ ⊤ r ≤ K_φ + 8 * Real.log r := by
    intro r hr1
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hr2 : r < 2 * r := by linarith
    have hratio : (2 * r) / (2 * r - r) = 2 := by
      rw [show 2 * r - r = r by ring]; field_simp [hr_pos.ne']
    have hpa := hgg_a hr1 hr2; have hpb := hgg_b hr1 hr2
    rw [hratio] at hpa hpb
    have hpl_a := hshift_bound a (Or.inl rfl) r hr1
    have hpl_b := hshift_bound b (Or.inr rfl) r hr1
    rw [ValueDistribution.characteristic_top_eq_proximity_of_differentiable hφ_diff r,
      ValueDistribution.proximity_congr_codiscrete hφ_cod hr_pos.ne']
    have hmul : ValueDistribution.proximity
        (fun z ↦ (deriv (fun w ↦ f w - a) z / (f z - a)) *
          (deriv (fun w ↦ f w - b) z / (f z - b))) ⊤ r ≤
        ValueDistribution.proximity (fun z ↦ deriv (fun w ↦ f w - a) z / (f z - a)) ⊤ r +
          ValueDistribution.proximity (fun z ↦ deriv (fun w ↦ f w - b) z / (f z - b)) ⊤ r :=
      ValueDistribution.proximity_mul_top_le
        (hga_mer.deriv.div hga_mer) (hgb_mer.deriv.div hgb_mer) r
    dsimp [K_φ]; linarith
  have hφ_bigO : φ =O[cobounded ℂ] (· ^ 24) := by
    refine IsBigO.of_bound (Real.exp (3 * K_φ) * (2 : ℝ) ^ 24) ?_
    filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with w hw1
    set r := ‖w‖
    have hr_pos : 0 < r := zero_lt_one.trans_le hw1
    have hbd := ValueDistribution.posLog_norm_le_characteristic_of_differentiable hφ_diff w
      (R := 2 * r) (by linarith)
    have hratio : (2 * r + r) / (2 * r - r) = 3 := by
      field_simp [hr_pos.ne']; ring
    rw [hratio] at hbd
    have h2r1 : 1 ≤ 2 * r := by linarith
    have h2r_ne : 2 * r ≠ 0 := mul_ne_zero two_ne_zero hr_pos.ne'
    have hT2r := hφ_char (2 * r) h2r1
    have hpl_le : posLog ‖φ w‖ ≤ Real.log (Real.exp (3 * K_φ) * (2 * r) ^ 24) := by
      calc posLog ‖φ w‖ ≤ 3 * ValueDistribution.characteristic φ ⊤ (2 * r) := hbd
        _ ≤ 3 * (K_φ + 8 * Real.log (2 * r)) := by linarith
        _ = 3 * K_φ + 24 * Real.log (2 * r) := by ring
        _ = Real.log (Real.exp (3 * K_φ) * (2 * r) ^ 24) := by
            rw [Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero 24 h2r_ne),
              Real.log_exp, Real.log_pow]; norm_num
    have hnorm_le : ‖φ w‖ ≤ Real.exp (3 * K_φ) * (2 * r) ^ 24 := by
      rcases le_or_gt ‖φ w‖ 1 with h1 | hgt1
      · exact h1.trans (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
          (one_le_pow₀ h2r1))
      · rw [posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact hgt1.le)] at hpl_le
        have hexp := Real.exp_le_exp.mpr hpl_le
        have hpos_prod : 0 < Real.exp (3 * K_φ) * (2 * r) ^ 24 :=
          mul_pos (Real.exp_pos _) (pow_pos (mul_pos two_pos hr_pos) 24)
        rwa [Real.exp_log (zero_lt_one.trans hgt1), Real.exp_log hpos_prod] at hexp
    rw [norm_pow]
    calc ‖φ w‖ ≤ Real.exp (3 * K_φ) * (2 * r) ^ 24 := hnorm_le
      _ = Real.exp (3 * K_φ) * (2 : ℝ) ^ 24 * r ^ 24 := by rw [mul_pow]; ring
  obtain ⟨P, _, hP⟩ := hφ_diff.exists_eq_polynomial_eval_of_isBigO_pow hφ_bigO
  have hP0 : P ≠ 0 := fun h0 ↦ by
    obtain ⟨z, hz⟩ := hφ_ne
    exact hz (by rw [congr_fun hP z, h0, Polynomial.eval_zero])
  exact ⟨P, hP0, fun z ↦ by rw [← congr_fun hP z]; exact hφ_eq z⟩

end ExponentialPolynomial

end Complex
