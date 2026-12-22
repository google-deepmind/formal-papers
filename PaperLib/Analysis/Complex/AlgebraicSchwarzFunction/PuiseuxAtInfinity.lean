/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AlgebraicSchwarzFunction.SlitContinuation
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.Order
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Analysis.Polynomial.Puiseux.Nonmonic.Basic

/-!
# Exterior Puiseux Uniformization at Infinity for Algebraic Slit Branches

This module establishes **exterior Puiseux uniformization at infinity** for an analytic branch of a
complex bivariate algebraic relation `Q(z, w) = 0` on the complement of a slit `γ`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): any
analytic branch `S` of an irreducible bivariate polynomial `Q(z, w) = 0` with
`0 < (toPolyInSecond Q).natDegree` on `(slitRange γ)ᶜ` admits an exterior fractional-power
Puiseux branch `H` on `{ζ : ℂ | R < ‖ζ‖}` satisfying `Q(ζ ^ m, H ζ) = 0`, meromorphy of
`u ↦ H u⁻¹` at `0` (hence convergence in `OnePoint ℂ` at infinity), agreement `H ζ = S (ζ ^ m)` on
an unbounded open subset of `{ζ | R < ‖ζ‖ ∧ ζ ^ m ∉ slitRange γ}`, and preservation of finite
asymptotic limits along `(slitRange γ)ᶜ`.

## Main results

* `Complex.exists_puiseux_exterior_of_algebraic_branch`: Puiseux uniformization at infinity of a
  slit-domain algebraic branch, with `OnePoint ℂ` limit and finite-limit transfer.

## References

* J. B. Conway, *Functions of One Complex Variable I*, Graduate Texts in Mathematics **11**,
  Springer, 1978, `doi:10.1007/978-1-4612-6313-5`.
* J. B. Conway, *Functions of One Complex Variable II*, Graduate Texts in Mathematics **159**,
  Springer, 1995, `doi:10.1007/978-1-4612-0817-4`.
* P. Davis and H. Pollak, *On the analytic continuation of mapping functions*,
  Trans. Amer. Math. Soc. **87** (1958), 198–225, `doi:10.1090/s0002-9947-1958-0095254-8`.
* Tuen-Wai Ng, Xiao Yao, *Rationality of meromorphic functions between real algebraic sets in
  the plane*, arXiv:2204.06753 (2022) (source licensed under CC BY 4.0).

## Tags

Puiseux expansion, algebraic curve, slit complement, meromorphic at infinity, Riemann sphere
-/

public section

namespace Complex

open Bornology Filter Function Metric MvPolynomial Polynomial Set Topology

section PuiseuxAtInfinity

/-- Every meromorphic function `g : ℂ → ℂ` at `0` converges along `𝓝[≠] 0` to a point in the
Riemann sphere `OnePoint ℂ`. -/
private lemma exists_tendsto_onePoint_of_meromorphicAt_zero {g : ℂ → ℂ} (hg : MeromorphicAt g 0) :
    ∃ c : OnePoint ℂ, Tendsto (fun u : ℂ ↦ (g u : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 c) := by
  by_cases hneg : meromorphicOrderAt g 0 < 0
  · refine ⟨OnePoint.infty, ?_⟩
    have hcob : Tendsto g (𝓝[≠] 0) (cobounded ℂ) :=
      tendsto_cobounded_of_meromorphicOrderAt_neg hneg
    have hinf : Tendsto ((↑) : ℂ → OnePoint ℂ) (cobounded ℂ) (𝓝 OnePoint.infty) := by
      rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    exact hinf.comp hcob
  · have hnonneg : 0 ≤ meromorphicOrderAt g 0 := not_lt.mp hneg
    obtain ⟨L, hL⟩ := (tendsto_nhds_iff_meromorphicOrderAt_nonneg hg).mpr hnonneg
    exact ⟨(L : OnePoint ℂ), OnePoint.continuous_coe.continuousAt.tendsto.comp hL⟩

private lemma eval_reflect_eq_mul_eval_inv {p : Polynomial ℂ} {N : ℕ} (hN : p.natDegree ≤ N)
    {t : ℂ} (ht : t ≠ 0) :
    (p.reflect N).eval t = t ^ N * p.eval t⁻¹ := by
  have h1 := p.eval₂_inv_reflect_mul_pow (RingHom.id ℂ) (inv_ne_zero ht) hN
  simp only [inv_inv, Polynomial.eval₂_id] at h1
  calc (p.reflect N).eval t
      = (p.reflect N).eval t * (t⁻¹ ^ N * t ^ N) := by
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero N ht), mul_one]
    _ = ((p.reflect N).eval t * t⁻¹ ^ N) * t ^ N := (mul_assoc _ _ _).symm
    _ = p.eval t⁻¹ * t ^ N := by rw [h1]
    _ = t ^ N * p.eval t⁻¹ := mul_comm _ _

private lemma exists_pow_notMem_slitRange_norm_gt {γ : ℝ → ℂ} (hγ : IsSlit γ)
    {m : ℕ} (hm : 0 < m) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    ∃ ζ : ℂ, (R < ‖ζ‖ ∧ ζ ^ m ∉ slitRange γ) ∧ R + (n : ℝ) + 1 < ‖ζ‖ := by
  set K : ℝ := (R + (n : ℝ) + 1) ^ m
  have hK_nonneg : 0 ≤ K + 2 := by positivity
  let c_pt : ℂ := ((K + 2 : ℝ) : ℂ)
  obtain ⟨z, hz_compl, hz_ball⟩ :=
    Metric.mem_closure_iff.mp (hγ.dense_compl_slitRange c_pt) 1 zero_lt_one
  have hz_norm : K < ‖z‖ := by
    have hc_norm : ‖c_pt‖ = K + 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hK_nonneg]
    have hd : ‖c_pt - z‖ < 1 := by simpa only [dist_eq_norm] using hz_ball
    have htri : ‖c_pt‖ ≤ ‖z‖ + ‖c_pt - z‖ := norm_le_norm_add_norm_sub' c_pt z
    linarith
  obtain ⟨ζ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z hm
  have hζ_gt : R + (n : ℝ) + 1 < ‖ζ‖ := by
    rw [norm_pow] at hz_norm
    by_contra hle
    have hpow_le : ‖ζ‖ ^ m ≤ K := pow_le_pow_left₀ (norm_nonneg ζ) (not_lt.mp hle) m
    linarith
  exact ⟨ζ, ⟨(by linarith : R < R + (n : ℝ) + 1).trans hζ_gt, hz_compl⟩, hζ_gt⟩

private lemma tendsto_cobounded_of_meromorphicAt_zero_of_frequently_tendsto
    {H : ℂ → ℂ} (hmero : MeromorphicAt (fun u : ℂ ↦ H u⁻¹) 0)
    {u : ℕ → ℂ} (hu : Tendsto u atTop (cobounded ℂ))
    {f : ℕ → ℂ} {c : ℂ} (hf : Tendsto f atTop (𝓝 c))
    (hfreq : ∃ᶠ n in atTop, H (u n) = f n) :
    Tendsto H (cobounded ℂ) (𝓝 c) := by
  let g_inv : ℂ → ℂ := fun w ↦ H w⁻¹
  have hord_nonneg : 0 ≤ meromorphicOrderAt g_inv 0 := by
    by_contra hneg
    push Not at hneg
    have hcob : Tendsto g_inv (𝓝[≠] 0) (cobounded ℂ) :=
      tendsto_cobounded_of_meromorphicOrderAt_neg hneg
    have hH_cob : Tendsto (fun ζ : ℂ ↦ ‖H ζ‖) (cobounded ℂ) atTop := by
      rw [tendsto_norm_atTop_iff_cobounded]
      exact (hcob.comp (tendsto_inv₀_cobounded' (α := ℂ))).congr fun ζ ↦ by simp [g_inv]
    have hf_lim : Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 ‖c‖) :=
      continuous_norm.continuousAt.tendsto.comp hf
    have hev_gt : ∀ᶠ n in atTop, ‖c‖ + 2 < ‖H (u n)‖ :=
      (tendsto_atTop.mp (hH_cob.comp hu) (‖c‖ + 3)).mono fun _ hn ↦ lt_of_lt_of_le (by linarith) hn
    have hev_lt : ∀ᶠ n in atTop, ‖f n‖ < ‖c‖ + 1 :=
      (Metric.tendsto_nhds.mp hf_lim 1 zero_lt_one).mono fun n hn ↦ by
        rw [Real.dist_eq] at hn
        linarith [abs_lt.mp hn]
    obtain ⟨n, heq_n, hgt_n, hlt_n⟩ := (hfreq.and_eventually (hev_gt.and hev_lt)).exists
    rw [heq_n] at hgt_n
    linarith
  obtain ⟨L, hL⟩ := (tendsto_nhds_iff_meromorphicOrderAt_nonneg hmero).mpr hord_nonneg
  have hH_lim_L : Tendsto H (cobounded ℂ) (𝓝 L) :=
    (hL.comp (tendsto_inv₀_cobounded' (α := ℂ))).congr fun ζ ↦ by simp
  have hLC : L = c := tendsto_nhds_unique_of_frequently_eq (hH_lim_L.comp hu) hf hfreq
  rwa [← hLC]

/-- **Puiseux uniformization at infinity for a slit-domain algebraic branch**: given an irreducible
`Q ∈ ℂ[z, w]` with `0 < (toPolyInSecond Q).natDegree`, a slit `γ` (`IsSlit γ`), and an analytic
branch `S` on `(slitRange γ)ᶜ` satisfying `Q(z, S z) = 0` on `(slitRange γ)ᶜ`, there exist an
integer `m > 0`, a radius `R > 0`, and an analytic function `H` on `{ζ : ℂ | R < ‖ζ‖}` such that:
1. `Q(ζ ^ m, H ζ) = 0` for all `ζ` with `R < ‖ζ‖`;
2. `u ↦ H u⁻¹` is meromorphic at `0`, and `ζ ↦ (H ζ : OnePoint ℂ)` converges in `OnePoint ℂ` along
   `cobounded ℂ`;
3. `H` agrees with `ζ ↦ S (ζ ^ m)` on an unbounded open subset `U ⊆ {ζ | R < ‖ζ‖ ∧ ζ ^ m ∉
   slitRange γ}`;
4. if `S` tends to a finite limit `c ∈ ℂ` along `cobounded ℂ ⊓ 𝓟 (slitRange γ)ᶜ`, then `H` tends to
   `c` along `cobounded ℂ`. -/
theorem exists_puiseux_exterior_of_algebraic_branch {Q : MvPolynomial (Fin 2) ℂ}
    (hQ : Irreducible Q) (hdeg : 0 < (toPolyInSecond Q).natDegree)
    {γ : ℝ → ℂ} (hγ : IsSlit γ) {S : ℂ → ℂ}
    (hS_an : AnalyticOnNhd ℂ S (slitRange γ)ᶜ)
    (hS_root : ∀ z ∈ (slitRange γ)ᶜ, MvPolynomial.eval ![z, S z] Q = 0) :
    ∃ (m : ℕ) (R : ℝ) (H : ℂ → ℂ),
      0 < m ∧ 0 < R ∧
      AnalyticOnNhd ℂ H {ζ : ℂ | R < ‖ζ‖} ∧
      (∀ ζ : ℂ, R < ‖ζ‖ → MvPolynomial.eval ![ζ ^ m, H ζ] Q = 0) ∧
      MeromorphicAt (fun u : ℂ ↦ H u⁻¹) 0 ∧
      (∃ c_inf : OnePoint ℂ,
        Tendsto (fun ζ : ℂ ↦ (H ζ : OnePoint ℂ)) (cobounded ℂ) (𝓝 c_inf)) ∧
      (∃ U : Set ℂ, IsOpen U ∧ U.Nonempty ∧ ¬ IsBounded U ∧
        U ⊆ {ζ : ℂ | R < ‖ζ‖ ∧ ζ ^ m ∉ slitRange γ} ∧
        ∀ ζ ∈ U, H ζ = S (ζ ^ m)) ∧
      ∀ c : ℂ,
        Tendsto S (cobounded ℂ ⊓ Filter.principal (slitRange γ)ᶜ) (𝓝 c) →
        Tendsto H (cobounded ℂ) (𝓝 c) := by
  classical
  -- Step 1: Invert at infinity via polynomial reflection and isolate a punctured disc of simple
  -- roots.
  let P : Polynomial (Polynomial ℂ) := toPolyInSecond Q
  let d : ℕ := P.natDegree
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hdeg
  have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hdiscr_ne : P.discr ≠ 0 := discr_toPolyInSecond_ne_zero_of_irreducible hQ
  let N : ℕ := (Finset.range (d + 1)).sup (fun i ↦ (P.coeff i).natDegree)
  have hN_le : ∀ i ≤ d, (P.coeff i).natDegree ≤ N := fun i hi ↦
    Finset.le_sup (f := fun j ↦ (P.coeff j).natDegree) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  let a_tilde : ℕ → Polynomial ℂ := fun i ↦ (P.coeff i).reflect N
  have ha_tilde_eval : ∀ i ≤ d, ∀ t : ℂ, t ≠ 0 →
      (a_tilde i).eval t = t ^ N * (P.coeff i).eval t⁻¹ :=
    fun i hi _ ht ↦ eval_reflect_eq_mul_eval_inv (hN_le i hi) ht
  have ha_d_ne : a_tilde d ≠ 0 := by
    intro h0
    obtain ⟨z₁, hz₁_mem, hz₁_not⟩ := Set.Infinite.exists_notMem_finset
      (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))) P.leadingCoeff.roots.toFinset
    have hz₁_ne : z₁ ≠ 0 := hz₁_mem.2
    have hlc_z₁ : P.leadingCoeff.eval z₁ ≠ 0 := by
      simpa only [Multiset.mem_toFinset, Polynomial.mem_roots hlc_ne, Polynomial.IsRoot]
        using hz₁_not
    have hev := ha_tilde_eval d le_rfl z₁⁻¹ (inv_ne_zero hz₁_ne)
    rw [h0, Polynomial.eval_zero, inv_inv, ← Polynomial.leadingCoeff] at hev
    exact mul_ne_zero (pow_ne_zero N (inv_ne_zero hz₁_ne)) hlc_z₁ hev.symm
  let a_ord : ℕ := (a_tilde d).rootMultiplicity 0
  obtain ⟨q_unit, hq_fac, hq_not_dvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (a_tilde d) ha_d_ne 0
  simp only [Polynomial.C_0, sub_zero] at hq_fac hq_not_dvd
  have hq_unit0 : q_unit.eval 0 ≠ 0 := by
    intro h0
    apply hq_not_dvd
    simpa only [Polynomial.C_0, sub_zero] using Polynomial.dvd_iff_isRoot.mpr h0
  have hev_q : ∀ᶠ t : ℂ in 𝓝 0, q_unit.eval t ≠ 0 :=
    q_unit.continuous.continuousAt.eventually_ne hq_unit0
  let B_bad : Polynomial ℂ := P.leadingCoeff * P.discr
  have hB_bad_ne : B_bad ≠ 0 := mul_ne_zero hlc_ne hdiscr_ne
  let S_norms : Finset ℝ := insert 1 (B_bad.roots.toFinset.image (fun z : ℂ ↦ ‖z‖))
  let R₀ : ℝ := S_norms.max' (Finset.insert_nonempty _ _)
  have hR₀_ge_one : 1 ≤ R₀ := Finset.le_max' S_norms 1 (Finset.mem_insert_self _ _)
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le hR₀_ge_one
  have hB_outside : ∀ z : ℂ, R₀ < ‖z‖ → P.leadingCoeff.eval z ≠ 0 ∧ P.discr.eval z ≠ 0 := by
    intro z hz
    have hnot : z ∉ B_bad.roots.toFinset := by
      intro hmem
      have hle : ‖z‖ ≤ R₀ := Finset.le_max' S_norms ‖z‖
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem))
      linarith
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hB_bad_ne, Polynomial.IsRoot, B_bad,
      Polynomial.eval_mul] at hnot
    exact mul_ne_zero_iff.mp hnot
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_q⟩ := Metric.eventually_nhds_iff_ball.mp hev_q
  set ρ : ℝ := min (min ρ₁ (R₀⁻¹)) (1 / 2)
  have hρ_pos : 0 < ρ := lt_min (lt_min hρ₁_pos (inv_pos.mpr hR₀_pos)) (by norm_num)
  have hρ_lt_one : ρ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let U_param : Set ℂ := Metric.ball 0 1
  have hU_param_open : IsOpen U_param := isOpen_ball
  have : ContractibleSpace ↥U_param :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
  have : SimplyConnectedSpace ↥U_param := SimplyConnectedSpace.ofContractible ↥U_param
  let F_tilde : ℂ → Polynomial ℂ := fun t ↦
    ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i ((a_tilde i).eval t)
  have hF_tilde_coeff : ∀ t : ℂ, ∀ i ≤ d, (F_tilde t).coeff i = (a_tilde i).eval t := by
    intro t i hi
    have hmem : i ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    change (Polynomial.lcoeff ℂ i) (∑ j ∈ Finset.range (d + 1),
      Polynomial.monomial j ((a_tilde j).eval t)) = _
    rw [map_sum, Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      simp [Polynomial.coeff_monomial, hbi]
    · intro hnot
      exact absurd hmem hnot
  have hF_tilde_eq_mul : ∀ t : ℂ, t ≠ 0 →
      F_tilde t = Polynomial.C (t ^ N) * P.map (Polynomial.evalRingHom t⁻¹) := by
    intro t ht
    ext j
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
    by_cases hj : j ≤ d
    · rw [hF_tilde_coeff t j hj, ha_tilde_eval j hj t ht]
    · have hj_gt : P.natDegree < j := not_le.mp hj
      have hPj0 : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hj_gt
      have hFj0 : (F_tilde t).coeff j = 0 := by
        change (Polynomial.lcoeff ℂ j) (∑ b ∈ Finset.range (d + 1),
          Polynomial.monomial b ((a_tilde b).eval t)) = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hbj : b ≠ j := by
          have hb_lt : b < d + 1 := Finset.mem_range.mp hb
          change b < P.natDegree + 1 at hb_lt
          omega
        simp [Polynomial.coeff_monomial, hbj]
      rw [hPj0, hFj0, Polynomial.eval_zero, mul_zero]
  let F_fam : ℂ × ℂ → Polynomial ℂ := fun b ↦ F_tilde b.2
  let u_fam : ℂ × ℂ → ℂ := fun b ↦ q_unit.eval b.2
  have hF_fam_an : ∀ i ≤ d, AnalyticOnNhd ℂ (fun b : ℂ × ℂ ↦ (F_fam b).coeff i)
      (U_param ×ˢ Metric.ball 0 ρ) := by
    intro i hi b _
    have hfun : (fun x : ℂ × ℂ ↦ (F_fam x).coeff i) = fun x ↦ (a_tilde i).eval x.2 := by
      ext x; exact hF_tilde_coeff x.2 i hi
    rw [hfun]
    exact (AnalyticOnNhd.eval_polynomial (a_tilde i) b.2 trivial).comp analyticAt_snd
  have hu_fam_an : AnalyticOnNhd ℂ u_fam (U_param ×ˢ Metric.ball 0 ρ) := fun b _ ↦
    (AnalyticOnNhd.eval_polynomial q_unit b.2 trivial).comp analyticAt_snd
  have hu_fam_ne : ∀ b ∈ U_param ×ˢ Metric.ball 0 ρ, u_fam b ≠ 0 := fun b hb ↦
    hρ₁_q b.2 (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hb.2)
  have hlc_fam : ∀ b ∈ U_param ×ˢ (Metric.ball 0 ρ \ {0}),
      (F_fam b).coeff d = b.2 ^ a_ord * u_fam b := by
    intro b _
    change (F_tilde b.2).coeff d = b.2 ^ a_ord * q_unit.eval b.2
    rw [hF_tilde_coeff b.2 d le_rfl]
    have hfac' : a_tilde d = Polynomial.X ^ a_ord * q_unit := hq_fac
    rw [hfac', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have ht_inv_gt : ∀ t : ℂ, t ∈ Metric.ball (0 : ℂ) ρ \ {0} → R₀ < ‖t⁻¹‖ := by
    intro t ⟨ht_ball, ht_ne⟩
    have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht_ne
    have ht_lt : ‖t‖ < R₀⁻¹ :=
      (mem_ball_zero_iff.mp ht_ball).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [norm_inv]
    have hmul : ‖t‖ * R₀ < 1 := by
      calc ‖t‖ * R₀ < R₀⁻¹ * R₀ := mul_lt_mul_of_pos_right ht_lt hR₀_pos
        _ = 1 := inv_mul_cancel₀ hR₀_pos.ne'
    exact (lt_div_iff₀' ht_pos).mpr hmul |>.trans_eq (one_div _)
  have hdeg_fam : ∀ b ∈ U_param ×ˢ (Metric.ball 0 ρ \ {0}), (F_fam b).natDegree = d := by
    intro b hb
    have ht_ne : b.2 ≠ 0 := hb.2.2
    have hgt : R₀ < ‖b.2⁻¹‖ := ht_inv_gt b.2 hb.2
    have hgood := hB_outside b.2⁻¹ hgt
    change (F_tilde b.2).natDegree = d
    rw [hF_tilde_eq_mul b.2 ht_ne, Polynomial.natDegree_C_mul (pow_ne_zero N ht_ne)]
    exact Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Polynomial.evalRingHom b.2⁻¹) hgood.1
  have hdiscr_fam : ∀ b ∈ U_param ×ˢ (Metric.ball 0 ρ \ {0}), (F_fam b).discr ≠ 0 := by
    intro b hb
    have ht_ne : b.2 ≠ 0 := hb.2.2
    have hgt : R₀ < ‖b.2⁻¹‖ := ht_inv_gt b.2 hb.2
    have hgood := hB_outside b.2⁻¹ hgt
    have hsep_inv : (P.map (Polynomial.evalRingHom b.2⁻¹)).Separable :=
      (P.separable_map_iff_map_discr_ne_zero (Polynomial.evalRingHom b.2⁻¹) hgood.1).mpr hgood.2
    have hsep_Ft : (F_tilde b.2).Separable := by
      rw [hF_tilde_eq_mul b.2 ht_ne]
      exact Polynomial.Separable.unit_mul
        (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (pow_ne_zero N ht_ne))) hsep_inv
    have hFt_ne : F_tilde b.2 ≠ 0 := hsep_Ft.ne_zero
    exact (Polynomial.discr_ne_zero_iff hFt_ne).mpr hsep_Ft
  -- Step 2: Apply nonmonic Puiseux power substitution on the punctured disc.
  let m : ℕ := d.factorial
  have hm_pos : 0 < m := Nat.factorial_pos d
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hρ_pow : ρ ^ m ≤ ρ := pow_le_of_le_one hρ_pos.le hρ_lt_one.le hm_ne
  obtain ⟨r_br, g_br, hr_an, hg_an_eq, hr_split⟩ :=
    TauCeti.Polynomial.exists_analyticOnNhd_nonmonic_powerSubstitution
      hU_param_open hm_ne hρ_pow dvd_rfl hF_fam_an hdeg_fam hdiscr_fam hu_fam_an hu_fam_ne hlc_fam
  -- Step 3: Invert back to the exterior domain and verify analyticity, meromorphy, and splitting.
  let R : ℝ := ρ⁻¹
  have hR_pos : 0 < R := inv_pos.mpr hρ_pos
  let H_br : Fin d → ℂ → ℂ := fun i ζ ↦ r_br i (0, ζ⁻¹)
  have hinv_mem : ∀ ζ : ℂ, R < ‖ζ‖ → (0, ζ⁻¹) ∈ U_param ×ˢ (Metric.ball 0 ρ \ {0}) := by
    intro ζ hζ
    have hζ_pos : 0 < ‖ζ‖ := hR_pos.trans hζ
    have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp hζ_pos
    refine ⟨mem_ball_self zero_lt_one, ⟨?_, inv_ne_zero hζ_ne⟩⟩
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_of_inv_lt₀ hρ_pos hζ
  have hH_an : ∀ i : Fin d, AnalyticOnNhd ℂ (H_br i) {ζ : ℂ | R < ‖ζ‖} := by
    intro i ζ hζ
    have h1 : AnalyticAt ℂ (r_br i) (0, ζ⁻¹) := hr_an i (0, ζ⁻¹) (hinv_mem ζ hζ)
    have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp (hR_pos.trans hζ)
    have hinv_an : AnalyticAt ℂ (fun w : ℂ ↦ w⁻¹) ζ := analyticAt_id.inv hζ_ne
    have hc_an : AnalyticAt ℂ (fun _ : ℂ ↦ (0 : ℂ)) ζ := analyticAt_const
    exact AnalyticAt.comp h1 (hc_an.prod hinv_an)
  have hH_mero : ∀ i : Fin d, MeromorphicAt (fun u : ℂ ↦ H_br i u⁻¹) 0 := by
    intro i
    refine ⟨m * a_ord + 1, ?_⟩
    have hg_zero : AnalyticAt ℂ (fun u : ℂ ↦ u * g_br i (0, u)) 0 :=
      analyticAt_id.fun_mul
        (((hg_an_eq i).1 (0, 0) ⟨mem_ball_self zero_lt_one, mem_ball_self hρ_pos⟩).comp
          (analyticAt_const.prod analyticAt_id))
    refine hg_zero.congr ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ_pos] with u hu
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hmem : (0, u) ∈ U_param ×ˢ (Metric.ball 0 ρ \ {0}) :=
        ⟨mem_ball_self zero_lt_one, ⟨hu, hu0⟩⟩
      have hge := (hg_an_eq i).2 hmem
      dsimp only [H_br]
      rw [inv_inv, sub_zero, smul_eq_mul, hge]
      ring
  have hH_split : ∀ ζ : ℂ, R < ‖ζ‖ →
      Injective (fun i ↦ H_br i ζ) ∧
      ∀ w : ℂ, MvPolynomial.eval ![ζ ^ m, w] Q = 0 ↔ ∃ i : Fin d, H_br i ζ = w := by
    intro ζ hζ
    have hb := hinv_mem ζ hζ
    obtain ⟨hinj, hfac⟩ := hr_split (0, ζ⁻¹) hb
    have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp (hR_pos.trans hζ)
    have hzm_ne : (ζ⁻¹) ^ m ≠ 0 := pow_ne_zero m (inv_ne_zero hζ_ne)
    have hlc_zm_ne : (F_fam (0, (ζ⁻¹) ^ m)).coeff d ≠ 0 := by
      have hbm : (0, (ζ⁻¹) ^ m) ∈ U_param ×ˢ (Metric.ball 0 ρ \ {0}) := by
        refine ⟨mem_ball_self zero_lt_one, ⟨?_, hzm_ne⟩⟩
        rw [mem_ball_zero_iff, norm_pow]
        have hlt : ‖ζ⁻¹‖ < ρ := mem_ball_zero_iff.mp hb.2.1
        exact (pow_lt_pow_left₀ hlt (norm_nonneg _) hm_ne).trans_le hρ_pow
      rw [hlc_fam _ hbm]
      exact mul_ne_zero (pow_ne_zero _ hzm_ne)
        (hu_fam_ne _ ⟨hbm.1, hbm.2.1⟩)
    refine ⟨hinj, fun w ↦ ?_⟩
    rw [← eval_map_toPolyInSecond Q (ζ ^ m) w]
    have hrel : F_fam (0, (ζ⁻¹) ^ m) =
        Polynomial.C (((ζ⁻¹) ^ m) ^ N) * P.map (Polynomial.evalRingHom (ζ ^ m)) := by
      change F_tilde ((ζ⁻¹) ^ m) = _
      rw [hF_tilde_eq_mul _ hzm_ne, inv_pow, inv_inv]
    have hev_eq : (F_fam (0, (ζ⁻¹) ^ m)).eval w =
        ((ζ⁻¹) ^ m) ^ N * (P.map (Polynomial.evalRingHom (ζ ^ m))).eval w := by
      rw [hrel, Polynomial.eval_mul, Polynomial.eval_C]
    have hiff1 : (P.map (Polynomial.evalRingHom (ζ ^ m))).eval w = 0 ↔
        (F_fam (0, (ζ⁻¹) ^ m)).eval w = 0 := by
      rw [hev_eq, mul_eq_zero, or_iff_right (pow_ne_zero N hzm_ne)]
    rw [hiff1, hfac, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero,
      or_iff_right hlc_zm_ne, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero, H_br]
    exact exists_congr fun _ ↦ eq_comm
  -- Step 4: Match the slit branch `S (ζ ^ m)` along an unbounded sequence and extract `U`.
  let Ω : Set ℂ := {ζ : ℂ | R < ‖ζ‖ ∧ ζ ^ m ∉ slitRange γ}
  have hΩ_open : IsOpen Ω := by
    have h1 : IsOpen {ζ : ℂ | R < ‖ζ‖} := isOpen_lt continuous_const continuous_norm
    have h2 : IsOpen {ζ : ℂ | ζ ^ m ∉ slitRange γ} :=
      hγ.isOpen_compl_slitRange.preimage (continuous_pow m)
    exact h1.inter h2
  have hex_seq : ∀ n : ℕ, ∃ ζ ∈ Ω, R + (n : ℝ) + 1 < ‖ζ‖ :=
    exists_pow_notMem_slitRange_norm_gt hγ hm_pos hR_pos
  choose ζ_seq hζ_Ω hζ_gt using hex_seq
  have hS_in_H : ∀ ζ ∈ Ω, ∃ i : Fin d, H_br i ζ = S (ζ ^ m) := fun ζ hζ ↦
    ((hH_split ζ hζ.1).2 (S (ζ ^ m))).mp (hS_root (ζ ^ m) hζ.2)
  choose idx_fn hidx_fn using fun n : ℕ ↦ hS_in_H (ζ_seq n) (hζ_Ω n)
  obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber idx_fn
  have hi₀_freq : ∃ᶠ n in atTop, idx_fn n = i₀ := by
    rw [Nat.frequently_atTop_iff_infinite]
    exact Set.infinite_coe_iff.mp hi₀_inf
  let H : ℂ → ℂ := H_br i₀
  let U : Set ℂ := Ω ∩ ⋂ j ∈ (Finset.univ.erase i₀), {ζ : ℂ | S (ζ ^ m) ≠ H_br j ζ}
  have hU_eq_S : ∀ ζ ∈ Ω, H ζ = S (ζ ^ m) ↔ ζ ∈ U := by
    intro ζ hζ
    simp only [U, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_erase, Finset.mem_univ,
      and_true, Set.mem_ofPred_eq, hζ, true_and]
    constructor
    · intro hH j hj hSj
      apply hj
      have heq_br : H_br j ζ = H_br i₀ ζ := hSj.symm.trans hH.symm
      exact (hH_split ζ hζ.1).1 heq_br
    · intro hall
      obtain ⟨j, hj⟩ := hS_in_H ζ hζ
      by_cases hji : j = i₀
      · subst hji; exact hj
      · exact absurd hj.symm (hall j hji)
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro ζ₀ hζ₀
    have hζ₀_Ω : ζ₀ ∈ Ω := hζ₀.1
    have hpow_cont : ContinuousAt (fun ζ : ℂ ↦ ζ ^ m) ζ₀ := (continuous_pow m).continuousAt
    have hS_cont_at : ContinuousAt (fun ζ : ℂ ↦ S (ζ ^ m)) ζ₀ :=
      ContinuousAt.comp (hS_an (ζ₀ ^ m) hζ₀_Ω.2).continuousAt hpow_cont
    have hev_each : ∀ j ∈ Finset.univ.erase i₀,
        ∀ᶠ ζ in 𝓝 ζ₀, S (ζ ^ m) ≠ H_br j ζ := by
      intro j hj
      have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      have hne₀ : S (ζ₀ ^ m) ≠ H_br j ζ₀ := by
        have hall := hζ₀.2
        simp only [Set.mem_iInter, Finset.mem_erase, Finset.mem_univ, and_true,
          Set.mem_ofPred_eq] at hall
        exact hall j hj_ne
      have hHj_cont : ContinuousAt (H_br j) ζ₀ := (hH_an j ζ₀ hζ₀_Ω.1).continuousAt
      refine ((hS_cont_at.sub hHj_cont).eventually_ne (sub_ne_zero.mpr hne₀)).mono ?_
      intro ζ hsub
      exact sub_ne_zero.mp hsub
    have hev_all : ∀ᶠ ζ in 𝓝 ζ₀, ∀ j ∈ Finset.univ.erase i₀, S (ζ ^ m) ≠ H_br j ζ := by
      rw [Filter.eventually_all_finset]
      exact hev_each
    filter_upwards [hΩ_open.mem_nhds hζ₀_Ω, hev_all] with ζ hζΩ hall
    simp only [U, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨hζΩ, hall⟩
  have hU_unbdd : ¬ IsBounded U := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    rintro ⟨B, hB⟩
    obtain ⟨n_B, hn_B⟩ := exists_nat_gt (max B 0)
    obtain ⟨n, hn_ge, hidx_eq⟩ := Filter.frequently_atTop.mp hi₀_freq n_B
    have hmemU : ζ_seq n ∈ U := (hU_eq_S (ζ_seq n) (hζ_Ω n)).mp (by
      change H_br i₀ (ζ_seq n) = S (ζ_seq n ^ m)
      rw [← hidx_eq]
      exact hidx_fn n)
    have hle_B : ‖ζ_seq n‖ ≤ B := by simpa using hB hmemU
    have hgt_n : R + (n : ℝ) + 1 < ‖ζ_seq n‖ := hζ_gt n
    have hn_ge_real : (n_B : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_ge
    have hB_lt : B < (n_B : ℝ) := (le_max_left B 0).trans_lt hn_B
    linarith
  have hU_nonempty : U.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hU_unbdd (hempty ▸ isBounded_empty)
  -- Step 5: Deduce the `OnePoint` limit at infinity and transfer any finite asymptotic limit of
  -- `S`.
  obtain ⟨c_inf, hc_inf_zero⟩ := exists_tendsto_onePoint_of_meromorphicAt_zero (hH_mero i₀)
  have hc_inf : Tendsto (fun ζ : ℂ ↦ (H ζ : OnePoint ℂ)) (cobounded ℂ) (𝓝 c_inf) := by
    have hcomp := hc_inf_zero.comp (tendsto_inv₀_cobounded' (α := ℂ))
    refine hcomp.congr fun ζ ↦ ?_
    simp [H]
  refine ⟨m, R, H, hm_pos, hR_pos, hH_an i₀,
    fun ζ hζ ↦ ((hH_split ζ hζ).2 (H ζ)).mpr ⟨i₀, rfl⟩,
    hH_mero i₀, ⟨c_inf, hc_inf⟩,
    ⟨U, hU_open, hU_nonempty, hU_unbdd, inter_subset_left,
      fun ζ hζ ↦ (hU_eq_S ζ hζ.1).mpr hζ⟩,
    fun c hS_lim ↦ ?_⟩
  have hζ_cob : Tendsto ζ_seq atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
    intro B
    obtain ⟨N_B, hN_B⟩ := exists_nat_gt (max B 0)
    filter_upwards [Filter.eventually_ge_atTop N_B] with n hn
    have hn_real : (N_B : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hB_lt : B < (N_B : ℝ) := (le_max_left B 0).trans_lt hN_B
    linarith [hζ_gt n]
  have hzm_cob : Tendsto (fun n ↦ (ζ_seq n) ^ m) atTop
      (cobounded ℂ ⊓ Filter.principal (slitRange γ)ᶜ) := by
    refine Filter.tendsto_inf.mpr ⟨?_, Filter.tendsto_principal.mpr
      (Eventually.of_forall fun n ↦ (hζ_Ω n).2)⟩
    rw [← tendsto_norm_atTop_iff_cobounded]
    have hnorm_atTop : Tendsto (fun n ↦ ‖ζ_seq n‖) atTop atTop :=
      tendsto_norm_atTop_iff_cobounded.mpr hζ_cob
    have hcomp := (tendsto_pow_atTop hm_ne).comp hnorm_atTop
    exact hcomp.congr fun n ↦ (norm_pow (ζ_seq n) m).symm
  have hHS_freq : ∃ᶠ n in atTop, H (ζ_seq n) = S ((ζ_seq n) ^ m) :=
    hi₀_freq.mono fun n hn ↦ by
      change H_br i₀ (ζ_seq n) = S ((ζ_seq n) ^ m)
      rw [← hn]
      exact hidx_fn n
  exact tendsto_cobounded_of_meromorphicAt_zero_of_frequently_tendsto
    (hH_mero i₀) hζ_cob (hS_lim.comp hzm_cob) hHS_freq

end PuiseuxAtInfinity

end Complex
