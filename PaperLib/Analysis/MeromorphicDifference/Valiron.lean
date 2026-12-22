module

public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.Polynomial.Basic
import TauCeti.Analysis.Meromorphic.Multiset

/-!
# Liouville Constancy and Valiron--Mohon'ko Rational Characteristic Identities

This file formalizes Liouville's boundedness characterization of codiscrete constancy for the
Nevanlinna characteristic together with Valiron's polynomial and rational characteristic theorems
for meromorphic functions on the complex plane.

## Main declarations

* `ValueDistribution.exists_log_sub_le_characteristic_top`: every meromorphic function on `ℂ` that
  is not codiscretely constant satisfies `Real.log r - C ≤ characteristic f ⊤ r` for all `1 ≤ r`.
* `ValueDistribution.tendsto_characteristic_top_atTop`: for every meromorphic function on `ℂ` that
  is not codiscretely constant, `characteristic f ⊤` tends to `+∞` as `r → +∞`.
* `ValueDistribution.isBigO_characteristic_top_one_iff`: for a meromorphic function `f : ℂ → ℂ`,
  `characteristic f ⊤ =O[Filter.atTop] (1 : ℝ → ℝ)` if and only if `f` agrees with a constant
  outside a discrete subset of `ℂ`.
* `ValueDistribution.meromorphic_polynomial_comp`: postcomposing a meromorphic function `f : ℂ → ℂ`
  with a complex polynomial `P` preserves global meromorphy.
* `ValueDistribution.logCounting_polynomial_comp_top`: for `P ≠ 0` and meromorphic `f`,
  `logCounting (fun z ↦ P.eval (f z)) ⊤ r = (P.natDegree : ℝ) * logCounting f ⊤ r`.
* `ValueDistribution.exists_abs_posLog_polynomial_eval_sub_le`: for `P ≠ 0`, there exists `C ≥ 0`
  depending only on `P` such that `|log⁺ ‖P.eval w‖ - P.natDegree * log⁺ ‖w‖| ≤ C` for all `w : ℂ`.
* `ValueDistribution.exists_abs_proximity_and_characteristic_polynomial_comp_sub_le`: uniform `O(1)`
  bounds depending only on `P ≠ 0` for both `proximity (fun z ↦ P.eval (f z)) ⊤ r` and
  `characteristic (fun z ↦ P.eval (f z)) ⊤ r`.
* `ValueDistribution.meromorphicOrderAt_polynomial_comp_ne_top` and
  `ValueDistribution.codiscrete_polynomial_comp_ne_zero`: when `f` is meromorphic and not
  codiscretely constant and `Q ≠ 0`, `Q ∘ f` has finite meromorphic order everywhere and is
  nonzero on a codiscrete subset of `ℂ`.
* `ValueDistribution.meromorphic_polynomial_div_comp`,
  `ValueDistribution.isBigO_characteristic_polynomial_div_comp_sub`, and
  `ValueDistribution.isBigO_characteristic_polynomial_div_comp_sub_of_coprime`: Valiron--Mohon'ko
  rational characteristic theorem `T(r, (P ∘ f)/(Q ∘ f)) - max (deg P) (deg Q) * T(r, f) = O(1)`
  for nonzero coprime polynomials `P, Q`.

## References

* Molla Basir Ahamed, *On uniqueness of two meromorphic functions sharing three sets with finite
  weights*, arXiv:2005.05780 (2020) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter MeromorphicOn Metric Polynomial Real Set Topology

namespace ValueDistribution

/-! ### Section 1: Logarithmic Lower Bound and Liouville Characterization -/

private lemma log_le_logCounting_of_origin_pos {D : Function.locallyFinsupp ℂ ℤ} {r : ℝ}
    (hD : 0 ≤ D) (h0 : 1 ≤ D 0) (hr : 1 ≤ r) :
    Real.log r ≤ D.logCounting r := by
  classical
  have hle : Function.locallyFinsuppWithin.single (0 : ℂ) 1 ≤ D := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; simpa using h0
    · simpa [hz] using hD z
  calc Real.log r
      = (Function.locallyFinsuppWithin.single (0 : ℂ) 1).logCounting r := by
          rw [Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const
            (by simpa using zero_le_one.trans hr)]
          simp
    _ ≤ D.logCounting r := Function.locallyFinsuppWithin.logCounting_le hle hr

/-- Logarithmic lower bound for the Nevanlinna characteristic of a meromorphic function on `ℂ`
that is not codiscretely constant: there exists `C : ℝ` such that
`Real.log r - C ≤ characteristic f ⊤ r` for every `1 ≤ r`. -/
theorem exists_log_sub_le_characteristic_top {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r → Real.log r - C ≤ characteristic f ⊤ r := by
  rcases lt_or_ge (meromorphicOrderAt f 0) 0 with hneg | hnonneg
  · refine ⟨0, fun r hr ↦ ?_⟩
    rw [sub_zero]
    have hD0 : 1 ≤ (divisor f univ)⁻ 0 := by
      have hdiv : divisor f univ 0 < 0 := by
        rw [divisor_apply hf.meromorphicOn (mem_univ 0)]
        lift meromorphicOrderAt f 0 to ℤ using hneg.ne_top with n hn; simpa [← hn] using hneg
      rw [Function.locallyFinsuppWithin.negPart_apply, negPart_def]; omega
    have hN : Real.log r ≤ logCounting f ⊤ r := by
      rw [logCounting_top]
      exact log_le_logCounting_of_origin_pos (negPart_nonneg _) hD0 hr
    have hm : 0 ≤ proximity f ⊤ r := proximity_nonneg (f := f) (a := ⊤) r
    simp only [characteristic, Pi.add_apply]
    linarith
  · set f₀ := toMeromorphicNFOn f univ
    have hf₀_nf : MeromorphicNFOn f₀ univ := meromorphicNFOn_toMeromorphicNFOn f univ
    have hf_eq : f =ᶠ[codiscrete ℂ] f₀ := toMeromorphicNFOn_eqOn_codiscrete hf.meromorphicOn
    have hf₀ : Meromorphic f₀ := hf.congr_codiscrete hf_eq
    have hf₀_an : AnalyticAt ℂ f₀ 0 := by
      rw [← (hf₀_nf (mem_univ 0)).meromorphicOrderAt_nonneg_iff_analyticAt,
        meromorphicOrderAt_toMeromorphicNFOn hf.meromorphicOn (mem_univ 0)]
      exact hnonneg
    set a₀ := f₀ 0
    set g : ℂ → ℂ := fun z ↦ f₀ z - a₀
    have hg : Meromorphic g := by fun_prop
    have hg_an : AnalyticAt ℂ g 0 := hf₀_an.sub analyticAt_const
    have hg_ord_ne_top : meromorphicOrderAt g 0 ≠ ⊤ := fun htop ↦ by
      have hgeq : g =ᶠ[codiscrete ℂ] 0 :=
        hg.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨0, htop⟩
      exact hne ⟨a₀, hf_eq.trans (hgeq.mono fun _ hz ↦ sub_eq_zero.mp hz)⟩
    have hg_pos : 0 < meromorphicOrderAt g 0 := by
      rw [← tendsto_zero_iff_meromorphicOrderAt_pos (hg 0)]
      have hg0 : g 0 = 0 := sub_self (f₀ 0)
      simpa [hg0] using hg_an.continuousAt.continuousWithinAt.tendsto
    have hDg0 : 1 ≤ (divisor g univ)⁺ 0 := by
      have hdiv : 0 < divisor g univ 0 := by
        rw [divisor_apply hg.meromorphicOn (mem_univ 0)]
        lift meromorphicOrderAt g 0 to ℤ using hg_ord_ne_top with n hn; simpa [← hn] using hg_pos
      rw [Function.locallyFinsuppWithin.posPart_apply, posPart_def]; omega
    set C₁ := max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|
    set C₂ := Real.posLog ‖a₀‖ + Real.log 2
    refine ⟨C₁ + C₂, fun r hr ↦ ?_⟩
    have hN : Real.log r ≤ characteristic g⁻¹ ⊤ r := by
      have hc : Real.log r ≤ logCounting g 0 r := by
        rw [logCounting_zero]
        exact log_le_logCounting_of_origin_pos (posPart_nonneg _) hDg0 hr
      have hm : 0 ≤ proximity g⁻¹ ⊤ r := proximity_nonneg (f := g⁻¹) (a := ⊤) r
      rw [characteristic, Pi.add_apply, logCounting_inv]; linarith
    rw [← characteristic_congr_codiscrete hf_eq.symm (by linarith)]
    linarith [characteristic_sub_characteristic_inv_le hg (R := r),
      abs_characteristic_sub_characteristic_shift_le (a₀ := a₀) (r := r) hf₀,
      neg_abs_le (characteristic g ⊤ r - characteristic g⁻¹ ⊤ r),
      neg_abs_le (characteristic f₀ ⊤ r - characteristic g ⊤ r)]

/-- For every meromorphic function `f : ℂ → ℂ` that is not codiscretely constant, the Nevanlinna
characteristic `characteristic f ⊤` tends to `+∞` as `r → +∞`. -/
theorem tendsto_characteristic_top_atTop {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    Tendsto (characteristic f ⊤) atTop atTop := by
  obtain ⟨C, hC⟩ := exists_log_sub_le_characteristic_top hf hne
  have hlog : Tendsto (fun r : ℝ ↦ Real.log r + (-C)) atTop atTop :=
    Real.tendsto_log_atTop.atTop_add (tendsto_const_nhds (x := -C))
  refine tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [eventually_ge_atTop 1] with r hr
  simpa [sub_eq_add_neg] using hC r hr

/-- Liouville characterization for the Nevanlinna characteristic: for a meromorphic function
`f : ℂ → ℂ`, `characteristic f ⊤ =O[Filter.atTop] (1 : ℝ → ℝ)` if and only if `f` agrees with a
constant outside a discrete subset of `ℂ`. -/
theorem isBigO_characteristic_top_one_iff {f : ℂ → ℂ} (hf : Meromorphic f) :
    characteristic f ⊤ =O[atTop] (1 : ℝ → ℝ) ↔ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w := by
  constructor
  · intro hO
    by_contra hne
    obtain ⟨M, hM⟩ := hO.bound
    have hlim := tendsto_characteristic_top_atTop hf hne
    obtain ⟨r, hr1, hgt, hle⟩ := ((eventually_ge_atTop 1).and
      ((hlim.eventually_gt_atTop M).and hM)).exists
    rw [Real.norm_of_nonneg (characteristic_nonneg hr1), Pi.one_apply, norm_one, mul_one] at hle
    linarith
  · rintro ⟨w, hw⟩
    refine Asymptotics.isBigO_iff.mpr ⟨Real.posLog ‖w‖, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with r hr
    rw [characteristic_congr_codiscrete hw (by linarith), characteristic_const,
      Real.norm_of_nonneg Real.posLog_nonneg, Pi.one_apply, norm_one, mul_one]

/-- Non-vacuity witness: the coordinate map `id : ℂ → ℂ` is meromorphic and its Nevanlinna
characteristic is not `O(1)` as `r → +∞`. -/
theorem not_isBigO_characteristic_id_top_one :
    ¬ characteristic (id : ℂ → ℂ) ⊤ =O[atTop] (1 : ℝ → ℝ) := by
  rw [isBigO_characteristic_top_one_iff Meromorphic.id]
  rintro ⟨w, hw⟩
  have h1 : ∀ᶠ z : ℂ in 𝓝[≠] (w + 1), z = w :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mp hw (w + 1)
  have h2 : ∀ᶠ z : ℂ in 𝓝[≠] (w + 1), z ≠ w :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds (by simp))
  obtain ⟨z, hz1, hz2⟩ := (h1.and h2).exists
  exact hz2 hz1

/-! ### Section 2: Valiron's Polynomial Characteristic Identity -/

/-- Postcomposing a meromorphic function `f : ℂ → ℂ` with any complex polynomial `P` yields a
meromorphic function on `ℂ`. -/
@[fun_prop]
theorem meromorphic_polynomial_comp (P : ℂ[X]) {f : ℂ → ℂ} (hf : Meromorphic f) :
    Meromorphic (fun z ↦ P.eval (f z)) := by
  have hEq : (fun z ↦ P.eval (f z)) =
      fun z ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * f z ^ i := by
    ext z; exact P.eval_eq_sum_range (f z)
  rw [hEq]; fun_prop

private lemma polynomial_comp_eq_smul_roots_prod (P : ℂ[X]) (f : ℂ → ℂ) :
    (fun w ↦ P.eval (f w)) =
      P.leadingCoeff • (P.roots.map fun α : ℂ ↦ fun w ↦ f w - α).prod := by
  ext w
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots, Pi.smul_apply, smul_eq_mul,
    Pi.multiset_prod_apply, Multiset.map_map]
  rfl

private lemma meromorphicOrderAt_sub_const_of_lt_zero {f : ℂ → ℂ} {z : ℂ}
    (hord : meromorphicOrderAt f z < 0) (α : ℂ) :
    meromorphicOrderAt (fun w ↦ f w - α) z = meromorphicOrderAt f z := by
  have hsub : (fun w ↦ f w - α) = f + fun _ ↦ -α := by ext w; simp [sub_eq_add_neg]
  rw [hsub]
  apply meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-α) z)
  exact hord.trans_le analyticAt_const.meromorphicOrderAt_nonneg

private lemma meromorphicOrderAt_polynomial_comp_of_lt_zero {P : ℂ[X]} (hP : P ≠ 0)
    {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z) (hord : meromorphicOrderAt f z < 0) :
    meromorphicOrderAt (fun w ↦ P.eval (f w)) z = P.natDegree • meromorphicOrderAt f z := by
  have hcard : P.roots.card = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  rw [polynomial_comp_eq_smul_roots_prod P f,
    meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (Polynomial.leadingCoeff_ne_zero.mpr hP),
    meromorphicOrderAt_multisetProd (fun α _ ↦ hf.fun_sub (MeromorphicAt.const α z))]
  have hmap : P.roots.map (fun α : ℂ ↦ meromorphicOrderAt (fun w ↦ f w - α) z) =
      Multiset.replicate P.natDegree (meromorphicOrderAt f z) := by
    rw [← hcard, ← Multiset.map_const]
    exact Multiset.map_congr rfl fun α _ ↦ meromorphicOrderAt_sub_const_of_lt_zero hord α
  rw [hmap, Multiset.sum_replicate]

private lemma meromorphicOrderAt_polynomial_comp_nonneg (P : ℂ[X]) {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) (hord : 0 ≤ meromorphicOrderAt f z) :
    0 ≤ meromorphicOrderAt (fun w ↦ P.eval (f w)) z := by
  obtain ⟨g, hg_an, hfg⟩ := hf.meromorphicOrderAt_nonneg_iff.mp hord
  rw [meromorphicOrderAt_congr (hfg.mono fun _ hw ↦ congr_arg P.eval hw)]
  exact (hg_an.aeval_polynomial P).meromorphicOrderAt_nonneg

private lemma negPart_divisor_polynomial_comp {P : ℂ[X]} (hP : P ≠ 0) {f : ℂ → ℂ}
    (hf : Meromorphic f) :
    (divisor (fun z ↦ P.eval (f z)) univ)⁻ = P.natDegree • (divisor f univ)⁻ := by
  have hPf : Meromorphic (fun z ↦ P.eval (f z)) := meromorphic_polynomial_comp P hf
  ext z
  have hz : z ∈ (univ : Set ℂ) := mem_univ z
  simp only [Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply,
    Function.locallyFinsuppWithin.negPart_apply]
  rcases lt_or_ge (meromorphicOrderAt f z) 0 with hneg | hnonneg
  · have hPord := meromorphicOrderAt_polynomial_comp_of_lt_zero hP (hf z) hneg
    lift meromorphicOrderAt f z to ℤ using hneg.ne_top with n hn
    have hn_neg : n < 0 := by simpa [← hn] using hneg
    have hPord' : meromorphicOrderAt (fun w ↦ P.eval (f w)) z =
        ((P.natDegree * n : ℤ) : WithTop ℤ) := by rw [hPord]; norm_cast
    have huntop_n : ((n : WithTop ℤ)).untop₀ = n := rfl
    have huntop_Pf : (meromorphicOrderAt (fun w ↦ P.eval (f w)) z).untop₀ = P.natDegree * n := by
      rw [hPord']; rfl
    rw [divisor_apply hPf.meromorphicOn hz, divisor_apply hf.meromorphicOn hz, huntop_Pf,
      ← hn, huntop_n, nsmul_eq_mul, negPart_def, negPart_def]
    have h1 : 0 ≤ -n := by omega
    have h2 : 0 ≤ (P.natDegree : ℤ) * (-n) := by positivity
    rw [(by ring : -((P.natDegree : ℤ) * n) = (P.natDegree : ℤ) * (-n)),
      max_eq_left h2, max_eq_left h1]
  · have hPnn := meromorphicOrderAt_polynomial_comp_nonneg P (hf z) hnonneg
    have hdiv_f : 0 ≤ divisor f univ z := by
      rw [divisor_apply hf.meromorphicOn hz]; exact WithTop.untop₀_nonneg.mpr hnonneg
    have hdiv_Pf : 0 ≤ divisor (fun w ↦ P.eval (f w)) univ z := by
      rw [divisor_apply hPf.meromorphicOn hz]; exact WithTop.untop₀_nonneg.mpr hPnn
    rw [negPart_eq_zero.mpr hdiv_Pf, negPart_eq_zero.mpr hdiv_f, nsmul_zero]

/-- Exact pole counting identity for polynomial compositions: for every nonzero complex polynomial
`P`, every meromorphic function `f : ℂ → ℂ`, and every radius `r : ℝ`,
`logCounting (fun z ↦ P.eval (f z)) ⊤ r = (P.natDegree : ℝ) * logCounting f ⊤ r`. -/
theorem logCounting_polynomial_comp_top {P : ℂ[X]} (hP : P ≠ 0) {f : ℂ → ℂ} (hf : Meromorphic f)
    (r : ℝ) :
    logCounting (fun z ↦ P.eval (f z)) ⊤ r = (P.natDegree : ℝ) * logCounting f ⊤ r := by
  rw [logCounting_top, logCounting_top, negPart_divisor_polynomial_comp hP hf, map_nsmul,
    Pi.smul_apply, nsmul_eq_mul]

/-- Uniform pointwise `log⁺` bound for a nonzero complex polynomial `P`: there exists `C ≥ 0`
depending only on `P` such that `|log⁺ ‖P.eval w‖ - P.natDegree * log⁺ ‖w‖| ≤ C` for all `w : ℂ`. -/
theorem exists_abs_posLog_polynomial_eval_sub_le {P : ℂ[X]} (hP : P ≠ 0) :
    ∃ C ≥ 0, ∀ w : ℂ, |Real.posLog ‖P.eval w‖ - (P.natDegree : ℝ) * Real.posLog ‖w‖| ≤ C := by
  set d := P.natDegree
  set a := P.leadingCoeff
  have ha0 : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  by_cases hd : d = 0
  · refine ⟨Real.posLog ‖P.coeff 0‖, Real.posLog_nonneg, fun w ↦ ?_⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hd]
    simp [abs_of_nonneg Real.posLog_nonneg]
  · have hequiv : P.eval ~[Bornology.cobounded ℂ] fun w : ℂ ↦ a * w ^ d :=
      Polynomial.isEquivalent_cobounded_leading_monomial
    obtain ⟨R₁, -, hR₁⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp
      (hequiv.isLittleO.bound (by norm_num : (0 : ℝ) < 2⁻¹))
    set R₀ := max 1 (max R₁ ((2 / ‖a‖) + 1))
    have hR₀_one : 1 ≤ R₀ := le_max_left _ _
    have hR₀_R₁ : R₁ ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
    have hR₀_a : 2 / ‖a‖ ≤ R₀ :=
      (by linarith : 2 / ‖a‖ ≤ 2 / ‖a‖ + 1).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hfar : ∀ w : ℂ, R₀ ≤ ‖w‖ →
        |Real.posLog ‖P.eval w‖ - (d : ℝ) * Real.posLog ‖w‖| ≤
          max |Real.log (2⁻¹ * ‖a‖)| |Real.log (2 * ‖a‖)| := fun w hw ↦ by
      have hw1 : 1 ≤ ‖w‖ := hR₀_one.trans hw
      have hw_pos : 0 < ‖w‖ := zero_lt_one.trans_le hw1
      have hdiff : ‖P.eval w - a * w ^ d‖ ≤ 2⁻¹ * ‖a * w ^ d‖ := hR₁ (hR₀_R₁.trans hw)
      have haw : ‖a * w ^ d‖ = ‖a‖ * ‖w‖ ^ d := by rw [norm_mul, norm_pow]
      have hlow : 2⁻¹ * ‖a‖ * ‖w‖ ^ d ≤ ‖P.eval w‖ := by
        have htri := norm_add_le (P.eval w) (a * w ^ d - P.eval w)
        rw [add_sub_cancel, norm_sub_rev] at htri; linarith
      have hhigh : ‖P.eval w‖ ≤ 2 * ‖a‖ * ‖w‖ ^ d := by
        have htri := norm_add_le (P.eval w - a * w ^ d) (a * w ^ d)
        rw [sub_add_cancel] at htri; linarith
      have hP1 : 1 ≤ ‖P.eval w‖ := by
        have h2a : 2 / ‖a‖ ≤ ‖w‖ ^ d := (hR₀_a.trans hw).trans (le_self_pow₀ hw1 hd)
        have h1a : 1 ≤ 2⁻¹ * ‖a‖ * ‖w‖ ^ d := by linarith [(div_le_iff₀ ha_pos).mp h2a]
        exact h1a.trans hlow
      rw [Real.posLog_eq_log (by rwa [abs_of_nonneg (norm_nonneg _)]),
        Real.posLog_eq_log (by rwa [abs_of_nonneg (norm_nonneg _)]),
        ← Real.log_pow, ← Real.log_div (by positivity) (by positivity)]
      have hlog_low : Real.log (2⁻¹ * ‖a‖) ≤ Real.log (‖P.eval w‖ / ‖w‖ ^ d) :=
        Real.log_le_log (by positivity) ((le_div_iff₀ (pow_pos hw_pos d)).mpr hlow)
      have hlog_high : Real.log (‖P.eval w‖ / ‖w‖ ^ d) ≤ Real.log (2 * ‖a‖) :=
        Real.log_le_log (by positivity) ((div_le_iff₀ (pow_pos hw_pos d)).mpr hhigh)
      exact abs_le.mpr
        ⟨by linarith [neg_abs_le (Real.log (2⁻¹ * ‖a‖)),
            le_max_left |Real.log (2⁻¹ * ‖a‖)| |Real.log (2 * ‖a‖)|],
         by linarith [le_abs_self (Real.log (2 * ‖a‖)),
            le_max_right |Real.log (2⁻¹ * ‖a‖)| |Real.log (2 * ‖a‖)|]⟩
    have hcont : Continuous fun w : ℂ ↦ |Real.posLog ‖P.eval w‖ - (d : ℝ) * Real.posLog ‖w‖| := by
      have hPcont : Continuous (fun w : ℂ ↦ P.eval w) := P.continuous
      fun_prop
    obtain ⟨C₁, hC₁⟩ :=
      (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max (max C₁ 0) (max |Real.log (2⁻¹ * ‖a‖)| |Real.log (2 * ‖a‖)|),
      (le_max_right C₁ 0).trans (le_max_left _ _), fun w ↦ ?_⟩
    rcases le_or_gt ‖w‖ R₀ with hw | hw
    · have hb := hC₁ w (by simpa using hw)
      rw [Real.norm_of_nonneg (abs_nonneg _)] at hb
      exact hb.trans ((le_max_left C₁ 0).trans (le_max_left _ _))
    · exact (hfar w hw.le).trans (le_max_right _ _)

/-- Valiron's polynomial proximity and characteristic bounds with a constant depending only on the
nonzero polynomial `P`: there exists `C ≥ 0` such that for every meromorphic `f : ℂ → ℂ` and every
`r : ℝ`, both `|proximity (fun z ↦ P.eval (f z)) ⊤ r - P.natDegree * proximity f ⊤ r| ≤ C` and
`|characteristic (fun z ↦ P.eval (f z)) ⊤ r - P.natDegree * characteristic f ⊤ r| ≤ C`. -/
theorem exists_abs_proximity_and_characteristic_polynomial_comp_sub_le {P : ℂ[X]} (hP : P ≠ 0) :
    ∃ C ≥ 0, ∀ f : ℂ → ℂ, Meromorphic f → ∀ r : ℝ,
      |proximity (fun z ↦ P.eval (f z)) ⊤ r - (P.natDegree : ℝ) * proximity f ⊤ r| ≤ C ∧
        |characteristic (fun z ↦ P.eval (f z)) ⊤ r -
          (P.natDegree : ℝ) * characteristic f ⊤ r| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_posLog_polynomial_eval_sub_le hP
  refine ⟨C, hC0, fun f hf r ↦ ?_⟩
  have hPf : Meromorphic (fun z ↦ P.eval (f z)) := meromorphic_polynomial_comp P hf
  have h₁ : CircleIntegrable (fun z ↦ Real.posLog ‖P.eval (f z)‖) 0 r :=
    hPf.meromorphicOn.circleIntegrable_posLog_norm
  have h₂ : CircleIntegrable (fun z ↦ (P.natDegree : ℝ) * Real.posLog ‖f z‖) 0 r :=
    hf.meromorphicOn.circleIntegrable_posLog_norm.const_mul _
  have h₂_avg : circleAverage (fun z ↦ (P.natDegree : ℝ) * Real.posLog ‖f z‖) 0 r =
      (P.natDegree : ℝ) * proximity f ⊤ r := by
    rw [proximity_top]
    simpa [smul_eq_mul] using
      circleAverage_fun_smul (a := (P.natDegree : ℝ)) (f := fun z ↦ Real.posLog ‖f z‖)
        (c := 0) (R := r)
  have hprox :
      |proximity (fun z ↦ P.eval (f z)) ⊤ r - (P.natDegree : ℝ) * proximity f ⊤ r| ≤ C := by
    rw [proximity_top, ← h₂_avg, ← circleAverage_fun_sub h₁ h₂]
    exact abs_circleAverage_le_circleAverage_abs.trans
      (circleAverage_mono_on_of_le_circle (h₁.sub h₂).abs fun z _ ↦ hC (f z))
  refine ⟨hprox, ?_⟩
  have hchar : characteristic (fun z ↦ P.eval (f z)) ⊤ r -
      (P.natDegree : ℝ) * characteristic f ⊤ r =
      proximity (fun z ↦ P.eval (f z)) ⊤ r - (P.natDegree : ℝ) * proximity f ⊤ r := by
    simp only [characteristic, Pi.add_apply, logCounting_polynomial_comp_top hP hf r]; ring
  rwa [hchar]

/-- Uniform proximity bound for a fixed meromorphic function `f : ℂ → ℂ` composed with a nonzero
polynomial `P`. -/
theorem exists_abs_proximity_polynomial_comp_sub_le {P : ℂ[X]} (hP : P ≠ 0) {f : ℂ → ℂ}
    (hf : Meromorphic f) :
    ∃ C ≥ 0, ∀ r : ℝ,
      |proximity (fun z ↦ P.eval (f z)) ⊤ r - (P.natDegree : ℝ) * proximity f ⊤ r| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_proximity_and_characteristic_polynomial_comp_sub_le hP
  exact ⟨C, hC0, fun r ↦ (hC f hf r).1⟩

/-- Uniform characteristic bound for a fixed meromorphic function `f : ℂ → ℂ` composed with a
nonzero polynomial `P`. -/
theorem exists_abs_characteristic_polynomial_comp_sub_le {P : ℂ[X]} (hP : P ≠ 0) {f : ℂ → ℂ}
    (hf : Meromorphic f) :
    ∃ C ≥ 0, ∀ r : ℝ,
      |characteristic (fun z ↦ P.eval (f z)) ⊤ r -
        (P.natDegree : ℝ) * characteristic f ⊤ r| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_proximity_and_characteristic_polynomial_comp_sub_le hP
  exact ⟨C, hC0, fun r ↦ (hC f hf r).2⟩

/-- Asymptotic `O(1)` form of Valiron's polynomial characteristic identity. -/
theorem isBigO_characteristic_polynomial_comp_sub {P : ℂ[X]} (hP : P ≠ 0) {f : ℂ → ℂ}
    (hf : Meromorphic f) :
    (fun r ↦ characteristic (fun z ↦ P.eval (f z)) ⊤ r -
      (P.natDegree : ℝ) * characteristic f ⊤ r) =O[atTop] (1 : ℝ → ℝ) := by
  obtain ⟨C, _, hC⟩ := exists_abs_characteristic_polynomial_comp_sub_le hP hf
  exact isBigO_of_le' (c := C) atTop fun r ↦ by simpa using hC r

/-! ### Section 3: Valiron--Mohon'ko Rational Characteristic Theorem -/

/-- If `f : ℂ → ℂ` is meromorphic and not codiscretely constant and `Q` is a nonzero polynomial,
then `Q ∘ f` has finite meromorphic order at every point of `ℂ`. -/
theorem meromorphicOrderAt_polynomial_comp_ne_top {Q : ℂ[X]} (hQ : Q ≠ 0) {f : ℂ → ℂ}
    (hf : Meromorphic f) (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (z : ℂ) :
    meromorphicOrderAt (fun w ↦ Q.eval (f w)) z ≠ ⊤ := by
  intro htop
  rw [polynomial_comp_eq_smul_roots_prod Q f,
    meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (Polynomial.leadingCoeff_ne_zero.mpr hQ),
    meromorphicOrderAt_multisetProd (fun β _ ↦ (hf z).fun_sub (MeromorphicAt.const β z))] at htop
  have hex : ∃ β ∈ Q.roots, meromorphicOrderAt (fun w ↦ f w - β) z = ⊤ := by
    by_contra! hall
    refine (Multiset.sum_induction (· ≠ ⊤) _
      (fun _ _ ha hb ↦ WithTop.add_ne_top.mpr ⟨ha, hb⟩) WithTop.zero_ne_top
      fun x hx ↦ ?_) htop
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hx
    exact hall β hβ
  obtain ⟨β, _, hβtop⟩ := hex
  have heq0 : (fun w ↦ f w - β) =ᶠ[codiscrete ℂ] 0 :=
    ((hf.fun_sub (Meromorphic.const β)).exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp
      ⟨z, hβtop⟩
  exact hne ⟨β, heq0.mono fun _ hw ↦ sub_eq_zero.mp hw⟩

/-- If `f : ℂ → ℂ` is meromorphic and not codiscretely constant and `Q` is a nonzero polynomial,
then `{z : ℂ | Q.eval (f z) ≠ 0}` belongs to the codiscrete filter on `ℂ`. -/
theorem codiscrete_polynomial_comp_ne_zero {Q : ℂ[X]} (hQ : Q ≠ 0) {f : ℂ → ℂ}
    (hf : Meromorphic f) (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    {z : ℂ | Q.eval (f z) ≠ 0} ∈ codiscrete ℂ :=
  MeromorphicOn.codiscreteWithin_setOfPred_ne_zero (meromorphic_polynomial_comp Q hf).meromorphicOn
    fun z _ ↦ meromorphicOrderAt_polynomial_comp_ne_top hQ hf hne z

/-- Postcomposing a meromorphic function `f : ℂ → ℂ` with a rational function `P / Q` yields a
meromorphic function on `ℂ`. -/
@[fun_prop]
theorem meromorphic_polynomial_div_comp (P Q : ℂ[X]) {f : ℂ → ℂ} (hf : Meromorphic f) :
    Meromorphic (fun z ↦ P.eval (f z) / Q.eval (f z)) :=
  (meromorphic_polynomial_comp P hf).fun_div (meromorphic_polynomial_comp Q hf)

private lemma posLog_div_eq_log_max_sub_log {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    Real.posLog (u / v) = Real.log (max u v) - Real.log v := by
  have hvinv : 0 ≤ v⁻¹ := inv_nonneg.mpr hv.le
  rw [Real.posLog_eq_log_max_one (div_nonneg hu hv.le)]
  have h1 : max 1 (u / v) = max u v / v := by
    have hmul := max_mul_of_nonneg v u hvinv
    rw [mul_inv_cancel₀ hv.ne', max_comm v u] at hmul
    simpa [div_eq_mul_inv] using hmul.symm
  rw [h1, Real.log_div (hv.trans_le (le_max_right u v)).ne' hv.ne']

private lemma log_norm_eval_eq_add_sum_roots {Q : ℂ[X]} (w : ℂ) (hw : Q.eval w ≠ 0) :
    Real.log ‖Q.eval w‖ =
      Real.log ‖Q.leadingCoeff‖ + (Q.roots.map fun β : ℂ ↦ Real.log ‖w - β‖).sum := by
  have hQ : Q ≠ 0 := fun h ↦ hw (by simp [h])
  have hsplit : Q.Splits := IsAlgClosed.splits Q
  have hb : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  have hprod_ne : (Q.roots.map (w - ·)).prod ≠ 0 := fun h0 ↦
    hw (by rw [hsplit.eval_eq_prod_roots, h0, mul_zero])
  have hmem_ne : ∀ β ∈ Q.roots, w - β ≠ 0 := fun β hβ h0 ↦
    hprod_ne (Multiset.prod_eq_zero (h0 ▸ Multiset.mem_map_of_mem (w - ·) hβ))
  rw [hsplit.eval_eq_prod_roots, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hb) (norm_ne_zero_iff.mpr hprod_ne),
    Multiset.norm_prod_map, Real.log_multiset_prod, Multiset.map_map]
  · rfl
  · intro x hx
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hx
    exact norm_ne_zero_iff.mpr (hmem_ne β hβ)

private lemma exists_abs_log_max_eval_sub_le {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hcop : IsCoprime P Q) :
    ∃ C ≥ 0, ∀ w : ℂ,
      |Real.log (max ‖P.eval w‖ ‖Q.eval w‖) -
        ((max P.natDegree Q.natDegree : ℕ) : ℝ) * Real.posLog ‖w‖| ≤ C := by
  obtain ⟨U, V, hUV⟩ := hcop
  have hmax_pos : ∀ w : ℂ, 0 < max ‖P.eval w‖ ‖Q.eval w‖ := fun w ↦ by
    by_contra! hle
    have hP0 : P.eval w = 0 := norm_le_zero_iff.mp ((le_max_left _ _).trans hle)
    have hQ0 : Q.eval w = 0 := norm_le_zero_iff.mp ((le_max_right _ _).trans hle)
    have h1 := congr_arg (Polynomial.eval w) hUV; simp [hP0, hQ0] at h1
  obtain ⟨CP, hCP0, hCP⟩ := exists_abs_posLog_polynomial_eval_sub_le hP
  obtain ⟨CQ, _, hCQ⟩ := exists_abs_posLog_polynomial_eval_sub_le hQ
  have hmax_posLog : ∀ w : ℂ,
      |Real.posLog (max ‖P.eval w‖ ‖Q.eval w‖) -
        ((max P.natDegree Q.natDegree : ℕ) : ℝ) * Real.posLog ‖w‖| ≤ max CP CQ := fun w ↦ by
    have h1 : Real.posLog (max ‖P.eval w‖ ‖Q.eval w‖) =
        max (Real.posLog ‖P.eval w‖) (Real.posLog ‖Q.eval w‖) := by
      rcases le_total ‖P.eval w‖ ‖Q.eval w‖ with h | h
      · rw [max_eq_right h,
          max_eq_right (Real.posLog_le_posLog (by linarith [norm_nonneg (P.eval w)]) h)]
      · rw [max_eq_left h,
          max_eq_left (Real.posLog_le_posLog (by linarith [norm_nonneg (Q.eval w)]) h)]
    have h2 : ((max P.natDegree Q.natDegree : ℕ) : ℝ) * Real.posLog ‖w‖ =
        max ((P.natDegree : ℝ) * Real.posLog ‖w‖) ((Q.natDegree : ℝ) * Real.posLog ‖w‖) := by
      rw [Nat.cast_max, max_mul_of_nonneg _ _ Real.posLog_nonneg]
    rw [h1, h2]
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le_max (hCP w) (hCQ w))
  set R₀ := Real.exp (max CP CQ + 1)
  have hcont : Continuous (fun w : ℂ ↦
      |Real.log (max ‖P.eval w‖ ‖Q.eval w‖) - Real.posLog (max ‖P.eval w‖ ‖Q.eval w‖)|) := by
    have hPQ_cont : Continuous (fun w : ℂ ↦ max ‖P.eval w‖ ‖Q.eval w‖) :=
      P.continuous.norm.max Q.continuous.norm
    exact ((hPQ_cont.log fun w ↦ (hmax_pos w).ne').sub
      (Real.continuous_posLog.comp hPQ_cont)).abs
  obtain ⟨C₁, hC₁⟩ :=
    (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn hcont.continuousOn
  by_cases hd : max P.natDegree Q.natDegree = 0
  · refine ⟨|Real.log (max ‖P.coeff 0‖ ‖Q.coeff 0‖)|, abs_nonneg _, fun w ↦ ?_⟩
    have hd_cast : ((max P.natDegree Q.natDegree : ℕ) : ℝ) = 0 := by exact_mod_cast hd
    rw [hd_cast, zero_mul, sub_zero,
      Polynomial.eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0),
      Polynomial.eq_C_of_natDegree_eq_zero (by omega : Q.natDegree = 0)]
    simp
  · have hd1 : (1 : ℝ) ≤ ((max P.natDegree Q.natDegree : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
    refine ⟨max C₁ 0 + max CP CQ,
      add_nonneg (le_max_right _ _) (hCP0.trans (le_max_left _ _)), fun w ↦ ?_⟩
    rcases le_or_gt ‖w‖ R₀ with hw | hw
    · have hb1 := hC₁ w (by simpa using hw)
      rw [Real.norm_of_nonneg (abs_nonneg _)] at hb1
      have htri := abs_sub_le (Real.log (max ‖P.eval w‖ ‖Q.eval w‖))
        (Real.posLog (max ‖P.eval w‖ ‖Q.eval w‖))
        (((max P.natDegree Q.natDegree : ℕ) : ℝ) * Real.posLog ‖w‖)
      linarith [hmax_posLog w, le_max_left C₁ 0]
    · have hlogw : max CP CQ + 1 < Real.posLog ‖w‖ := by
        have hw1 : 1 ≤ ‖w‖ :=
          (Real.one_le_exp (by linarith [hCP0, le_max_left CP CQ])).trans hw.le
        rw [Real.posLog_eq_log (by rwa [abs_of_nonneg (norm_nonneg _)])]
        simpa [R₀] using Real.log_lt_log (Real.exp_pos _) hw
      have hprod_gt : max CP CQ + 1 ≤ ((max P.natDegree Q.natDegree : ℕ) : ℝ) * Real.posLog ‖w‖ :=
        (by linarith : max CP CQ + 1 ≤ 1 * Real.posLog ‖w‖).trans
          (mul_le_mul_of_nonneg_right hd1 Real.posLog_nonneg)
      have hpos_gt : 0 < Real.posLog (max ‖P.eval w‖ ‖Q.eval w‖) := by
        linarith [(abs_le.mp (hmax_posLog w)).1]
      have hmax_gt_one : 1 ≤ max ‖P.eval w‖ ‖Q.eval w‖ := by
        by_contra! hlt
        have hzero : Real.posLog (max ‖P.eval w‖ ‖Q.eval w‖) = 0 :=
          (Real.posLog_eq_zero_iff _).mpr (by rw [abs_of_pos (hmax_pos w)]; exact hlt.le)
        linarith
      rw [← Real.posLog_eq_log (by rwa [abs_of_pos (hmax_pos w)])]
      linarith [hmax_posLog w, le_max_right C₁ 0]

private lemma exists_abs_posLog_polynomial_div_sub_le {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hcop : IsCoprime P Q) :
    ∃ C ≥ 0, ∀ w : ℂ, Q.eval w ≠ 0 →
      |Real.posLog ‖P.eval w / Q.eval w‖ -
        ((P.natDegree - Q.natDegree : ℕ) : ℝ) * Real.posLog ‖w‖ -
        (Q.roots.map fun β : ℂ ↦ Real.posLog ‖w - β‖⁻¹).sum| ≤ C := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_abs_log_max_eval_sub_le hP hQ hcop
  have hQcard : Q.roots.card = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  set C₂ : ℝ := (Q.roots.map fun β : ℂ ↦ Real.posLog ‖β‖ + Real.log 2).sum
  have hC₂0 : 0 ≤ C₂ := Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨β, _, rfl⟩ := Multiset.mem_map.mp hx
    linarith [Real.posLog_nonneg (x := ‖β‖), Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  refine ⟨C₁ + |Real.log ‖Q.leadingCoeff‖| + C₂, by positivity, fun w hw ↦ ?_⟩
  have hid1 : Real.posLog ‖P.eval w / Q.eval w‖ =
      Real.log (max ‖P.eval w‖ ‖Q.eval w‖) - Real.log ‖Q.eval w‖ := by
    rw [norm_div]; exact posLog_div_eq_log_max_sub_log (norm_nonneg _) (norm_pos_iff.mpr hw)
  have hid2 : Real.log ‖Q.eval w‖ + (Q.roots.map fun β : ℂ ↦ Real.posLog ‖w - β‖⁻¹).sum =
      Real.log ‖Q.leadingCoeff‖ + (Q.roots.map fun β : ℂ ↦ Real.posLog ‖w - β‖).sum := by
    rw [log_norm_eval_eq_add_sum_roots w hw, add_assoc]
    congr 1; rw [← Multiset.sum_map_add]
    exact congr_arg Multiset.sum (Multiset.map_congr rfl fun β _ ↦ by
      linarith [Real.posLog_sub_posLog_inv (x := ‖w - β‖)])
  have hsum_diff : |(Q.roots.map fun β : ℂ ↦ Real.posLog ‖w - β‖).sum -
      (Q.natDegree : ℝ) * Real.posLog ‖w‖| ≤ C₂ := by
    rw [← hQcard]; dsimp only [C₂]; clear hQcard hid2
    induction Q.roots using Multiset.induction_on with
    | empty => simp
    | cons α s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one]
      have h1 := Real.posLog_norm_add_le w (-α)
      rw [← sub_eq_add_neg, norm_neg] at h1
      have h2 := Real.posLog_norm_add_le (w - α) α
      rw [sub_add_cancel] at h2
      have hα : |Real.posLog ‖w - α‖ - Real.posLog ‖w‖| ≤ Real.posLog ‖α‖ + Real.log 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have htri := abs_add_le (Real.posLog ‖w - α‖ - Real.posLog ‖w‖)
        ((s.map fun β : ℂ ↦ Real.posLog ‖w - β‖).sum - (s.card : ℝ) * Real.posLog ‖w‖)
      rw [(by ring : Real.posLog ‖w - α‖ + (s.map fun β : ℂ ↦ Real.posLog ‖w - β‖).sum -
        ((s.card : ℝ) + 1) * Real.posLog ‖w‖ = (Real.posLog ‖w - α‖ - Real.posLog ‖w‖) +
        ((s.map fun β : ℂ ↦ Real.posLog ‖w - β‖).sum - (s.card : ℝ) * Real.posLog ‖w‖))]
      linarith
  have hdeg_add : ((P.natDegree - Q.natDegree : ℕ) : ℝ) + (Q.natDegree : ℝ) =
      ((max P.natDegree Q.natDegree : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_add_eq_max P.natDegree Q.natDegree
  have hdecomp : Real.posLog ‖P.eval w / Q.eval w‖ -
      ((P.natDegree - Q.natDegree : ℕ) : ℝ) * Real.posLog ‖w‖ -
      (Q.roots.map fun β : ℂ ↦ Real.posLog ‖w - β‖⁻¹).sum =
      (Real.log (max ‖P.eval w‖ ‖Q.eval w‖) -
        ((max P.natDegree Q.natDegree : ℕ) : ℝ) * Real.posLog ‖w‖) -
      Real.log ‖Q.leadingCoeff‖ -
      ((Q.roots.map fun β : ℂ ↦ Real.posLog ‖w - β‖).sum -
        (Q.natDegree : ℝ) * Real.posLog ‖w‖) := by
    rw [hid1, ← hdeg_add]; linarith [hid2]
  rw [hdecomp]
  linarith [hC₁ w, abs_sub
    (Real.log (max ‖P.eval w‖ ‖Q.eval w‖) -
      ((max P.natDegree Q.natDegree : ℕ) : ℝ) * Real.posLog ‖w‖)
    (Real.log ‖Q.leadingCoeff‖),
    abs_sub
      ((Real.log (max ‖P.eval w‖ ‖Q.eval w‖) -
        ((max P.natDegree Q.natDegree : ℕ) : ℝ) * Real.posLog ‖w‖) - Real.log ‖Q.leadingCoeff‖)
      ((Q.roots.map fun β : ℂ ↦ Real.posLog ‖w - β‖).sum - (Q.natDegree : ℝ) * Real.posLog ‖w‖)]

private lemma negPart_divisor_polynomial_div_comp {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hcop : IsCoprime P Q) {f₁ : ℂ → ℂ} (hf₁ : MeromorphicNFOn f₁ univ)
    (hQord₁ : ∀ z : ℂ, meromorphicOrderAt (fun w ↦ Q.eval (f₁ w)) z ≠ ⊤) :
    (divisor (fun z ↦ P.eval (f₁ z) / Q.eval (f₁ z)) univ)⁻ =
      (P.natDegree - Q.natDegree) • (divisor f₁ univ)⁻ +
        (Q.roots.map fun β : ℂ ↦ (divisor (fun z ↦ f₁ z - β) univ)⁺).sum := by
  have hf₁m : Meromorphic f₁ := meromorphicOn_univ.mp hf₁.meromorphicOn
  have hPm : Meromorphic (fun z ↦ P.eval (f₁ z)) := meromorphic_polynomial_comp P hf₁m
  have hQm : Meromorphic (fun z ↦ Q.eval (f₁ z)) := meromorphic_polynomial_comp Q hf₁m
  have hgm : Meromorphic (fun z ↦ P.eval (f₁ z) / Q.eval (f₁ z)) := hPm.fun_div hQm
  obtain ⟨U, V, hUV⟩ := hcop
  ext z
  have hz : z ∈ (univ : Set ℂ) := mem_univ z
  have hsum_apply : ((Q.roots.map fun β : ℂ ↦ (divisor (fun w ↦ f₁ w - β) univ)⁺).sum) z =
      (Q.roots.map fun β : ℂ ↦ ((divisor (fun w ↦ f₁ w - β) univ)⁺ z)).sum := by
    induction Q.roots using Multiset.induction_on with
    | empty => rfl
    | cons α s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Function.locallyFinsuppWithin.coe_add,
        Pi.add_apply, ih]
  simp only [Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_nsmul,
    Pi.add_apply, Pi.smul_apply, hsum_apply]
  rcases lt_or_ge (meromorphicOrderAt f₁ z) 0 with hneg | hnonneg
  · have hPord := meromorphicOrderAt_polynomial_comp_of_lt_zero hP (hf₁m z) hneg
    have hQord := meromorphicOrderAt_polynomial_comp_of_lt_zero hQ (hf₁m z) hneg
    have hsub_ord_all := meromorphicOrderAt_sub_const_of_lt_zero hneg
    lift meromorphicOrderAt f₁ z to ℤ using hneg.ne_top with n hn
    have hn_neg : n < 0 := by simpa [← hn] using hneg
    have hgord : meromorphicOrderAt (fun w ↦ P.eval (f₁ w) / Q.eval (f₁ w)) z =
        (((P.natDegree : ℤ) - Q.natDegree) * n : ℤ) := by
      have hdiv := meromorphicOrderAt_div (hPm z) (hQm z)
      change meromorphicOrderAt (fun w ↦ P.eval (f₁ w) / Q.eval (f₁ w)) z = _ at hdiv
      rw [hdiv, hPord, hQord]
      have hcoe : P.natDegree • (n : WithTop ℤ) - Q.natDegree • (n : WithTop ℤ) =
          (((P.natDegree : ℤ) * n - (Q.natDegree : ℤ) * n : ℤ) : WithTop ℤ) := by norm_cast
      rw [hcoe]; congr 1; ring
    have hroots_zero : (Q.roots.map fun β : ℂ ↦ (divisor (fun w ↦ f₁ w - β) univ)⁺ z).sum = 0 := by
      refine Multiset.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨β, _, rfl⟩ := Multiset.mem_map.mp hx
      have hβm : MeromorphicOn (fun w ↦ f₁ w - β) univ :=
        (hf₁m.fun_sub (Meromorphic.const β)).meromorphicOn
      have huntop_β : (meromorphicOrderAt (fun w ↦ f₁ w - β) z).untop₀ = n := by
        rw [hsub_ord_all β]; rfl
      rw [Function.locallyFinsuppWithin.posPart_apply, divisor_apply hβm hz, huntop_β,
        posPart_eq_zero]
      exact hn_neg.le
    have huntop_n : ((n : WithTop ℤ)).untop₀ = n := rfl
    have huntop_g : (meromorphicOrderAt (fun w ↦ P.eval (f₁ w) / Q.eval (f₁ w)) z).untop₀ =
        ((P.natDegree : ℤ) - Q.natDegree) * n := by rw [hgord]; rfl
    rw [hroots_zero, add_zero, Function.locallyFinsuppWithin.negPart_apply,
      Function.locallyFinsuppWithin.negPart_apply, divisor_apply hgm.meromorphicOn hz,
      divisor_apply hf₁m.meromorphicOn hz, huntop_g, ← hn, huntop_n, nsmul_eq_mul, negPart_def,
      negPart_def]
    rcases le_or_gt Q.natDegree P.natDegree with hpq | hpq
    · rw [← Int.ofNat_sub hpq]
      have h1 : 0 ≤ -n := by omega
      have h2 : 0 ≤ ((P.natDegree - Q.natDegree : ℕ) : ℤ) * (-n) := by positivity
      rw [(by ring : -(((P.natDegree - Q.natDegree : ℕ) : ℤ) * n) =
        ((P.natDegree - Q.natDegree : ℕ) : ℤ) * (-n)), max_eq_left h2, max_eq_left h1]
    · rw [Nat.sub_eq_zero_of_le hpq.le, max_eq_right (by nlinarith)]; simp
  · have hf₁_an : AnalyticAt ℂ f₁ z := (hf₁ hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp hnonneg
    have hdiv_f₁ : (divisor f₁ univ)⁻ z = 0 := by
      rw [Function.locallyFinsuppWithin.negPart_apply, negPart_eq_zero,
        divisor_apply hf₁m.meromorphicOn hz]
      exact WithTop.untop₀_nonneg.mpr hnonneg
    rw [hdiv_f₁, nsmul_zero, zero_add]
    set w₀ := f₁ z
    have hPan : AnalyticAt ℂ (fun w ↦ P.eval (f₁ w)) z := hf₁_an.aeval_polynomial P
    have hQan : AnalyticAt ℂ (fun w ↦ Q.eval (f₁ w)) z := hf₁_an.aeval_polynomial Q
    by_cases hQw : Q.eval w₀ = 0
    · have hPw : P.eval w₀ ≠ 0 := fun hPw ↦ by
        have h1 := congr_arg (Polynomial.eval w₀) hUV; simp [hPw, hQw] at h1
      have hPord0 : meromorphicOrderAt (fun w ↦ P.eval (f₁ w)) z = 0 := by
        rw [hPan.meromorphicOrderAt_eq, hPan.analyticOrderAt_eq_zero.mpr hPw]; simp
      have hb0 : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
      have hprod_eq : meromorphicOrderAt (fun w ↦ Q.eval (f₁ w)) z =
          (Q.roots.map fun β : ℂ ↦ meromorphicOrderAt (fun w ↦ f₁ w - β) z).sum := by
        rw [polynomial_comp_eq_smul_roots_prod Q f₁,
          meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hb0,
          meromorphicOrderAt_multisetProd (fun β _ ↦ (hf₁m z).fun_sub (MeromorphicAt.const β z))]
      have hsub_ne_top : ∀ β ∈ Q.roots, meromorphicOrderAt (fun w ↦ f₁ w - β) z ≠ ⊤ :=
        fun β hβ htop ↦ hQord₁ z <| hprod_eq.trans <| by
          obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hβ
          rw [ht, Multiset.map_cons, Multiset.sum_cons, htop, WithTop.top_add]
      have hQord_eq : meromorphicOrderAt (fun w ↦ Q.eval (f₁ w)) z =
          (((Q.roots.map fun β : ℂ ↦ (divisor (fun w ↦ f₁ w - β) univ)⁺ z).sum : ℤ) :
            WithTop ℤ) := by
        rw [hprod_eq]
        have hterm : ∀ β ∈ Q.roots, meromorphicOrderAt (fun w ↦ f₁ w - β) z =
            (((divisor (fun w ↦ f₁ w - β) univ)⁺ z : ℤ) : WithTop ℤ) := fun β hβ ↦ by
          have hβnn : 0 ≤ meromorphicOrderAt (fun w ↦ f₁ w - β) z :=
            (hf₁_an.sub analyticAt_const).meromorphicOrderAt_nonneg
          lift meromorphicOrderAt (fun w ↦ f₁ w - β) z to ℤ using hsub_ne_top β hβ with m hm
          have hm0 : 0 ≤ m := by simpa [← hm] using hβnn
          have huntop : ((m : WithTop ℤ)).untop₀ = m := rfl
          rw [Function.locallyFinsuppWithin.posPart_apply,
            divisor_apply (hf₁m.fun_sub (Meromorphic.const β)).meromorphicOn hz, ← hm, huntop,
            posPart_eq_self.mpr hm0]
        rw [Multiset.map_congr rfl hterm]
        simpa [Multiset.map_map] using
          (map_multiset_sum (WithTop.addHom : ℤ →+ WithTop ℤ)
            (Q.roots.map fun β : ℂ ↦ (divisor (fun w ↦ f₁ w - β) univ)⁺ z)).symm
      set S : ℤ := (Q.roots.map fun β : ℂ ↦ (divisor (fun w ↦ f₁ w - β) univ)⁺ z).sum
      have hsum_nonneg : 0 ≤ S := Multiset.sum_nonneg fun x hx ↦ by
        obtain ⟨β, _, rfl⟩ := Multiset.mem_map.mp hx; exact posPart_nonneg _
      have hgord : meromorphicOrderAt (fun w ↦ P.eval (f₁ w) / Q.eval (f₁ w)) z =
          ((-S : ℤ) : WithTop ℤ) := by
        have hdiv := meromorphicOrderAt_div (hPm z) (hQm z)
        change meromorphicOrderAt (fun w ↦ P.eval (f₁ w) / Q.eval (f₁ w)) z = _ at hdiv
        rw [hdiv, hPord0, hQord_eq]; norm_cast; simp
      have huntop_g : (meromorphicOrderAt (fun w ↦ P.eval (f₁ w) / Q.eval (f₁ w)) z).untop₀ =
          -S := by rw [hgord]; rfl
      rw [Function.locallyFinsuppWithin.negPart_apply, divisor_apply hgm.meromorphicOn hz,
        huntop_g, negPart_def, neg_neg, max_eq_left hsum_nonneg]
    · have hQord0 : meromorphicOrderAt (fun w ↦ Q.eval (f₁ w)) z = 0 := by
        rw [hQan.meromorphicOrderAt_eq, hQan.analyticOrderAt_eq_zero.mpr hQw]; simp
      have hg_nn : 0 ≤ meromorphicOrderAt (fun w ↦ P.eval (f₁ w) / Q.eval (f₁ w)) z := by
        have hdiv := meromorphicOrderAt_div (hPm z) (hQm z)
        change meromorphicOrderAt (fun w ↦ P.eval (f₁ w) / Q.eval (f₁ w)) z = _ at hdiv
        rw [hdiv, hQord0, sub_zero]; exact hPan.meromorphicOrderAt_nonneg
      rw [Function.locallyFinsuppWithin.negPart_apply, negPart_eq_zero.mpr
        (by rw [divisor_apply hgm.meromorphicOn hz]; exact WithTop.untop₀_nonneg.mpr hg_nn)]
      symm
      refine Multiset.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hx
      have hwβ : w₀ - β ≠ 0 := fun h0 ↦
        hQw (sub_eq_zero.mp h0 ▸ (Polynomial.mem_roots hQ).mp hβ)
      have hβan : AnalyticAt ℂ (fun w ↦ f₁ w - β) z := hf₁_an.sub analyticAt_const
      have hβord0 : meromorphicOrderAt (fun w ↦ f₁ w - β) z = 0 := by
        rw [hβan.meromorphicOrderAt_eq, hβan.analyticOrderAt_eq_zero.mpr hwβ]; simp
      rw [Function.locallyFinsuppWithin.posPart_apply,
        divisor_apply (hf₁m.fun_sub (Meromorphic.const β)).meromorphicOn hz, hβord0,
        WithTop.untop₀_zero, posPart_zero]

private lemma logCounting_polynomial_div_comp {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hcop : IsCoprime P Q) {f₁ : ℂ → ℂ} (hf₁ : MeromorphicNFOn f₁ univ)
    (hQord₁ : ∀ z : ℂ, meromorphicOrderAt (fun w ↦ Q.eval (f₁ w)) z ≠ ⊤) (r : ℝ) :
    logCounting (fun z ↦ P.eval (f₁ z) / Q.eval (f₁ z)) ⊤ r =
      ((P.natDegree - Q.natDegree : ℕ) : ℝ) * logCounting f₁ ⊤ r +
        (Q.roots.map fun β : ℂ ↦ logCounting f₁ β r).sum := by
  rw [logCounting_top, logCounting_top,
    negPart_divisor_polynomial_div_comp hP hQ hcop hf₁ hQord₁,
    map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
  congr 1
  rw [map_multiset_sum (Function.locallyFinsuppWithin.logCounting (E := ℂ)),
    Pi.multiset_sum_apply, Multiset.map_map, Multiset.map_map]
  rfl

private lemma circleIntegrable_multiset_sum_posLog_inv {s : Multiset ℂ} {f₁ : ℂ → ℂ}
    (hf₁ : Meromorphic f₁) (r : ℝ) :
    CircleIntegrable (fun z ↦ (s.map fun β : ℂ ↦ Real.posLog ‖f₁ z - β‖⁻¹).sum) 0 r := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hα : CircleIntegrable (fun z ↦ Real.posLog ‖f₁ z - α‖⁻¹) 0 r := by
      simpa [norm_inv] using
        ((hf₁.fun_sub (Meromorphic.const α)).fun_inv).meromorphicOn.circleIntegrable_posLog_norm
    exact hα.add ih

private lemma proximity_polynomial_div_comp_sub_le {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hcop : IsCoprime P Q) {f₁ : ℂ → ℂ} (hf₁ : Meromorphic f₁)
    (hQord : ∀ z : ℂ, meromorphicOrderAt (fun w ↦ Q.eval (f₁ w)) z ≠ ⊤) :
    ∃ C ≥ 0, ∀ r : ℝ, r ≠ 0 →
      |proximity (fun z ↦ P.eval (f₁ z) / Q.eval (f₁ z)) ⊤ r -
        ((P.natDegree - Q.natDegree : ℕ) : ℝ) * proximity f₁ ⊤ r -
        (Q.roots.map fun β : ℂ ↦ proximity f₁ β r).sum| ≤ C := by
  obtain ⟨C, hC0, hpt⟩ := exists_abs_posLog_polynomial_div_sub_le hP hQ hcop
  refine ⟨C, hC0, fun r hr ↦ ?_⟩
  have hQm : Meromorphic (fun z ↦ Q.eval (f₁ z)) := meromorphic_polynomial_comp Q hf₁
  have hgm : Meromorphic (fun z ↦ P.eval (f₁ z) / Q.eval (f₁ z)) :=
    (meromorphic_polynomial_comp P hf₁).fun_div hQm
  set Fg : ℂ → ℝ := fun z ↦ Real.posLog ‖P.eval (f₁ z) / Q.eval (f₁ z)‖
  set Ff : ℂ → ℝ := fun z ↦ ((P.natDegree - Q.natDegree : ℕ) : ℝ) * Real.posLog ‖f₁ z‖
  set Fr : ℂ → ℝ := fun z ↦ (Q.roots.map fun β : ℂ ↦ Real.posLog ‖f₁ z - β‖⁻¹).sum
  have hFg_int : CircleIntegrable Fg 0 r := hgm.meromorphicOn.circleIntegrable_posLog_norm
  have hFf_int : CircleIntegrable Ff 0 r :=
    hf₁.meromorphicOn.circleIntegrable_posLog_norm.const_mul _
  have hFr_int : CircleIntegrable Fr 0 r := circleIntegrable_multiset_sum_posLog_inv hf₁ r
  have hFr_avg : circleAverage Fr 0 r = (Q.roots.map fun β : ℂ ↦ proximity f₁ β r).sum := by
    dsimp only [Fr]
    induction Q.roots using Multiset.induction_on with
    | empty => simp [circleAverage_const]
    | cons α s ih =>
      have hα : Meromorphic (fun z ↦ (f₁ z - α)⁻¹) := (hf₁.fun_sub (Meromorphic.const α)).fun_inv
      have hα_int : CircleIntegrable (fun z ↦ Real.posLog ‖f₁ z - α‖⁻¹) 0 r := by
        simpa [norm_inv] using hα.meromorphicOn.circleIntegrable_posLog_norm
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [circleAverage_fun_add hα_int (circleIntegrable_multiset_sum_posLog_inv hf₁ r), ih,
        proximity_coe]
  have hFf_avg : circleAverage Ff 0 r =
      ((P.natDegree - Q.natDegree : ℕ) : ℝ) * proximity f₁ ⊤ r := by
    dsimp only [Ff]; rw [proximity_top, ← smul_eq_mul]
    simpa [smul_eq_mul] using circleAverage_fun_smul (a := ((P.natDegree - Q.natDegree : ℕ) : ℝ))
      (f := fun z ↦ Real.posLog ‖f₁ z‖) (c := 0) (R := r)
  rw [← (rfl : circleAverage Fg 0 r = proximity _ ⊤ r), ← hFf_avg, ← hFr_avg,
    ← circleAverage_sub hFg_int hFf_int, ← circleAverage_sub (hFg_int.sub hFf_int) hFr_int]
  set Diff : ℂ → ℝ := Fg - Ff - Fr
  have hDiff_int : CircleIntegrable Diff 0 r := (hFg_int.sub hFf_int).sub hFr_int
  have hcod_abs : ((fun _ : ℂ ↦ C) - |Diff|) =ᶠ[codiscreteWithin (sphere (0 : ℂ) |r|)]
      fun z ↦ abs (C - |Diff z|) := by
    filter_upwards [MeromorphicOn.codiscreteWithin_setOfPred_ne_zero hQm.meromorphicOn
      fun z _ ↦ hQord z] with z hz
    exact (abs_of_nonneg (sub_nonneg.mpr (hpt (f₁ z) hz))).symm
  have hnonneg_avg : 0 ≤ circleAverage ((fun _ : ℂ ↦ C) - |Diff|) 0 r := by
    rw [circleAverage_congr_codiscreteWithin hcod_abs hr]
    exact circleAverage_nonneg_of_nonneg fun _ _ ↦ abs_nonneg _
  have hsplit_avg : circleAverage ((fun _ : ℂ ↦ C) - |Diff|) 0 r =
      C - circleAverage |Diff| 0 r := by
    rw [circleAverage_sub (circleIntegrable_const C 0 r) hDiff_int.abs, circleAverage_const]
  linarith [abs_circleAverage_le_circleAverage_abs (f := Diff) (c := 0) (R := r)]

private lemma isBigO_characteristic_coe_sub_top {f : ℂ → ℂ} (hf : Meromorphic f) (β : ℂ) :
    (fun r ↦ characteristic f β r - characteristic f ⊤ r) =O[atTop] (1 : ℝ → ℝ) := by
  set h : ℂ → ℂ := fun z ↦ f z - β
  have hh : Meromorphic h := hf.fun_sub (Meromorphic.const β)
  have hchar : characteristic f β = characteristic h⁻¹ ⊤ := by
    simp only [characteristic,
      (by ext r; simp [h, proximity_coe, proximity_top] : proximity f β = proximity h⁻¹ ⊤),
      (by rw [logCounting_coe_eq_logCounting_sub_const_zero, ← logCounting_inv]; rfl :
        logCounting f β = logCounting h⁻¹ ⊤)]
  have hO := ((isBigO_characteristic_sub_characteristic_shift (a₀ := β) hf).add
    (isBigO_characteristic_sub_characteristic_inv hh)).neg_left
  exact hO.congr_left fun r ↦ by simp [hchar, h]

/-- Valiron--Mohon'ko rational characteristic theorem: if `P, Q : ℂ[X]` are nonzero coprime
polynomials, `f : ℂ → ℂ` is meromorphic on `ℂ`, and `Q ∘ f` has finite meromorphic order at every
point of `ℂ`, then `characteristic (fun z ↦ P.eval (f z) / Q.eval (f z)) ⊤ r` differs from
`(max P.natDegree Q.natDegree : ℝ) * characteristic f ⊤ r` by `O(1)` as `r → +∞`. -/
theorem isBigO_characteristic_polynomial_div_comp_sub {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hcop : IsCoprime P Q) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hQord : ∀ z : ℂ, meromorphicOrderAt (fun w ↦ Q.eval (f w)) z ≠ ⊤) :
    (fun r ↦ characteristic (fun z ↦ P.eval (f z) / Q.eval (f z)) ⊤ r -
      (max P.natDegree Q.natDegree : ℝ) * characteristic f ⊤ r) =O[atTop] (1 : ℝ → ℝ) := by
  set f₁ := toMeromorphicNFOn f univ
  have hf₁_nf : MeromorphicNFOn f₁ univ := meromorphicNFOn_toMeromorphicNFOn f univ
  have hf_eq : f =ᶠ[codiscrete ℂ] f₁ := toMeromorphicNFOn_eqOn_codiscrete hf.meromorphicOn
  have hf₁ : Meromorphic f₁ := hf.congr_codiscrete hf_eq
  have hQord₁ : ∀ z : ℂ, meromorphicOrderAt (fun w ↦ Q.eval (f₁ w)) z ≠ ⊤ := fun z ↦ by
    have hnhds : f₁ =ᶠ[𝓝[≠] z] f :=
      hf.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)
    rw [meromorphicOrderAt_congr (hnhds.mono fun _ hw ↦ congr_arg Q.eval hw)]
    exact hQord z
  set g₁ : ℂ → ℂ := fun z ↦ P.eval (f₁ z) / Q.eval (f₁ z)
  have hg_eq : (fun z ↦ P.eval (f z) / Q.eval (f z)) =ᶠ[codiscrete ℂ] g₁ :=
    hf_eq.mono fun _ hz ↦ by simp [g₁, hz]
  obtain ⟨C, _, hprox⟩ := proximity_polynomial_div_comp_sub_le hP hQ hcop hf₁ hQord₁
  have hO_main : (fun r ↦ characteristic g₁ ⊤ r -
      ((P.natDegree - Q.natDegree : ℕ) : ℝ) * characteristic f₁ ⊤ r -
      (Q.roots.map fun β : ℂ ↦ characteristic f₁ β r).sum) =O[atTop] (1 : ℝ → ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hr0 : r ≠ 0 := by linarith
    have hcnt := logCounting_polynomial_div_comp hP hQ hcop hf₁_nf hQord₁ r
    have hsum_char : (Q.roots.map fun β : ℂ ↦ characteristic f₁ β r).sum =
        (Q.roots.map fun β : ℂ ↦ proximity f₁ β r).sum +
          (Q.roots.map fun β : ℂ ↦ logCounting f₁ β r).sum := by
      rw [← Multiset.sum_map_add]; rfl
    have heq_diff : characteristic g₁ ⊤ r -
        ((P.natDegree - Q.natDegree : ℕ) : ℝ) * characteristic f₁ ⊤ r -
        (Q.roots.map fun β : ℂ ↦ characteristic f₁ β r).sum =
        proximity g₁ ⊤ r -
        ((P.natDegree - Q.natDegree : ℕ) : ℝ) * proximity f₁ ⊤ r -
        (Q.roots.map fun β : ℂ ↦ proximity f₁ β r).sum := by
      rw [hsum_char]; simp only [characteristic, Pi.add_apply]; rw [hcnt]; ring
    simpa [heq_diff] using hprox r hr0
  have hO_roots : (fun r ↦ (Q.roots.map fun β : ℂ ↦ characteristic f₁ β r).sum -
      (Q.natDegree : ℝ) * characteristic f₁ ⊤ r) =O[atTop] (1 : ℝ → ℝ) := by
    rw [← (IsAlgClosed.card_roots_eq_natDegree : Q.roots.card = Q.natDegree)]
    induction Q.roots using Multiset.induction_on with
    | empty => simpa using Asymptotics.isBigO_zero (1 : ℝ → ℝ) atTop
    | cons α s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one]
      refine EventuallyEq.trans_isBigO ?_ ((isBigO_characteristic_coe_sub_top hf₁ α).add ih)
      filter_upwards with r
      change _ = (characteristic f₁ α r - characteristic f₁ ⊤ r) +
        ((s.map fun β : ℂ ↦ characteristic f₁ β r).sum - (s.card : ℝ) * characteristic f₁ ⊤ r)
      ring
  have hO_g₁ : (fun r ↦ characteristic g₁ ⊤ r -
      (max P.natDegree Q.natDegree : ℝ) * characteristic f₁ ⊤ r) =O[atTop] (1 : ℝ → ℝ) := by
    have hdeg : ((P.natDegree - Q.natDegree : ℕ) : ℝ) + (Q.natDegree : ℝ) =
        (max P.natDegree Q.natDegree : ℝ) := by
      rw [← Nat.cast_max]; exact_mod_cast Nat.sub_add_eq_max P.natDegree Q.natDegree
    refine EventuallyEq.trans_isBigO ?_ (hO_main.add hO_roots)
    filter_upwards with r
    change _ = (characteristic g₁ ⊤ r -
        ((P.natDegree - Q.natDegree : ℕ) : ℝ) * characteristic f₁ ⊤ r -
        (Q.roots.map fun β : ℂ ↦ characteristic f₁ β r).sum) +
      ((Q.roots.map fun β : ℂ ↦ characteristic f₁ β r).sum -
        (Q.natDegree : ℝ) * characteristic f₁ ⊤ r)
    rw [← hdeg]; ring
  refine EventuallyEq.trans_isBigO ?_ hO_g₁
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr0 : r ≠ 0 := by linarith
  rw [characteristic_congr_codiscrete hg_eq hr0, characteristic_congr_codiscrete hf_eq hr0]

/-- Nonconstant specialization of the Valiron--Mohon'ko rational characteristic theorem: when `f`
is meromorphic on `ℂ` and not codiscretely constant, `Q ∘ f` automatically has finite meromorphic
order everywhere and `characteristic (fun z ↦ P.eval (f z) / Q.eval (f z)) ⊤ r` differs from
`(max P.natDegree Q.natDegree : ℝ) * characteristic f ⊤ r` by `O(1)` as `r → +∞`. -/
theorem isBigO_characteristic_polynomial_div_comp_sub_of_coprime {P Q : ℂ[X]}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hcop : IsCoprime P Q) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    (fun r ↦ characteristic (fun z ↦ P.eval (f z) / Q.eval (f z)) ⊤ r -
      (max P.natDegree Q.natDegree : ℝ) * characteristic f ⊤ r) =O[atTop] (1 : ℝ → ℝ) :=
  isBigO_characteristic_polynomial_div_comp_sub hP hQ hcop hf
    (meromorphicOrderAt_polynomial_comp_ne_top hQ hf hne)

end ValueDistribution
