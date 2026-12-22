module

public import PaperLib.Analysis.SequenceSpace.LacunaryStatistical.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Inclusion Hierarchy, Comparison Criteria, and Modulus Characterization

This module develops the full inclusion hierarchy and comparison criteria for order-`β`
statistical, lacunary statistical, strong Cesàro, strong lacunary, and Nakano modulus
summability spaces:

1. **Order monotonicity and strong-to-statistical inclusions**: order monotonicity for strong
   lacunary summability (`PaperLib.Filter.IsStrongLacunarySummableTo.mono_order`), Chebyshev
   embeddings (`PaperLib.Filter.IsStrongLacunarySummableTo.isLacunaryStatConvergentTo`,
   `PaperLib.Filter.IsStrongCesaroSummableTo.isOrderStatisticallyConvergentTo`), and four
   strictness counterexamples separating order-`β` vs order-`γ` and strong vs statistical spaces.
2. **Lacunary–Cesàro and statistical comparison criteria**: `EReal` `liminf`/`limsup` bridge
   theorems comparing `S^β` with `S_θ^β`, `w_p^β` with `N_θ^β(p)`, `S` with `S_θ^β`, and
   `N_θ(p)` with `w_p^β`, including common-limit agreement across distinct exponents, dyadic
   equivalences (`PaperLib.Filter.isLacunaryStatConvergentTo_dyadic_iff`,
   `PaperLib.Filter.isStrongLacunarySummableTo_dyadic_iff`), and boundary impossibility results
   for `β ≠ 1`.
3. **Nakano modulus characterizations**: bounded-exponent inclusions
   `PaperLib.Filter.IsModulusLacunarySummableTo.isLacunaryStatConvergentTo` and
   `PaperLib.Filter.IsLacunaryStatConvergentTo.isModulusLacunarySummableTo`, together with
   uniqueness for bounded or convergent positive exponent sequences.

## Main declarations

* `PaperLib.Filter.IsStrongLacunarySummableTo.mono_order`,
  `PaperLib.Filter.IsStrongLacunarySummableTo.isLacunaryStatConvergentTo`,
  `PaperLib.Filter.IsStrongCesaroSummableTo.isOrderStatisticallyConvergentTo`: order monotonicity
  and strong-to-statistical inclusions.
* `PaperLib.Filter.exists_isLacunaryStatConvergentTo_not_order`,
  `PaperLib.Filter.exists_isStrongLacunarySummableTo_not_order`,
  `PaperLib.Filter.exists_isLacunaryStatConvergentTo_not_isStrongLacunarySummableTo_of_lt`,
  `PaperLib.Filter.exists_isLacunaryStatConvergentTo_not_isStrongLacunarySummableTo_of_unbounded`:
  strictness witnesses separating order and strong/statistical convergence spaces.
* `PaperLib.Filter.IsOrderStatisticallyConvergentTo.isLacunaryStatConvergentTo`,
  `PaperLib.Filter.IsStrongCesaroSummableTo.isStrongLacunarySummableTo`,
  `PaperLib.Filter.IsOrderStatisticallyConvergentTo.isLacunaryStatConvergentTo_of_one`,
  `PaperLib.Filter.IsLacunaryStatConvergentTo.isOrderStatisticallyConvergentTo_one`,
  `PaperLib.Filter.IsStrongLacunarySummableTo.isStrongCesaroSummableTo`,
  `PaperLib.Filter.IsStrongCesaroSummableTo.eq_of_isStrongLacunarySummableTo`,
  `PaperLib.Filter.IsStrongCesaroSummableTo.eq_of_isStrongLacunarySummableTo_exponent`:
  lacunary–Cesàro and statistical comparison criteria.
* `PaperLib.Filter.isLacunaryStatConvergentTo_dyadic_iff`,
  `PaperLib.Filter.isStrongLacunarySummableTo_dyadic_iff`: dyadic equivalences for `β ∈ (0, 1]`.
* `PaperLib.Filter.not_liminf_blockLen_rpow_div_pos_of_lt_one`,
  `PaperLib.Filter.not_limsup_div_rpow_lt_top_of_lt_one`,
  `PaperLib.Filter.not_tendsto_blockLen_div_rpow_one_of_ne_one`: boundary impossibility theorems
  at `β ≠ 1`.
* `PaperLib.Filter.IsModulusLacunarySummableTo.isLacunaryStatConvergentTo`,
  `PaperLib.Filter.IsLacunaryStatConvergentTo.isModulusLacunarySummableTo`,
  `PaperLib.Filter.IsModulusLacunarySummableTo.unique_of_bounded`,
  `PaperLib.Filter.IsModulusLacunarySummableTo.unique_of_tendsto_pos`: Nakano modulus inclusions
  and limit uniqueness.

## References

* A. R. Freedman, J. J. Sember, and M. Raphael, *Some Cesàro-Type Summability Spaces*,
  Proc. London Math. Soc. (3) 37 (1978), 508–520, `doi:10.1112/plms/s3-37.3.508`.
* I. J. Maddox, *Sequence Spaces Defined by a Modulus*, Math. Proc. Cambridge Philos. Soc.
  100 (1986), 161–166, `doi:10.1017/s0305004100065968`.
* J. A. Fridy and C. Orhan, *Lacunary Statistical Convergence*, Pacific J. Math. 160 (1993),
  43–51, `doi:10.2140/pjm.1993.160.43`.
* H. Şengül and M. Et, *On Lacunary Statistical Convergence of Order α*, Acta Math. Sci. 34B
  (2014), 473–482, `doi:10.1016/s0252-9602(14)60021-7`.
* J. Boos and P. Cass, *Classical and Modern Methods in Summability*, Oxford University Press,
  Oxford, 2000, `doi:10.1093/oso/9780198501657.001.0001`.
* Hıfsı Altınok, Damla Yağdıran, *Lacunary statistical convergence of order beta in difference
  sequences of fuzzy numbers*, arXiv:1509.04529 (2015) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Filter

open _root_.Filter Set
open scoped Topology

section OrderAndStrongInclusions

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Order monotonicity of strong lacunary summability: `0 < α ≤ β` implies
`N_θ^α(p) ⊆ N_θ^β(p)`. -/
theorem IsStrongLacunarySummableTo.mono_order {θ : LacunaryIndexSeq} {p α β : ℝ}
    {x : ℕ → X} {a : X} (_hα : 0 < α) (hαβ : α ≤ β)
    (hx : IsStrongLacunarySummableTo θ p α x a) :
    IsStrongLacunarySummableTo θ p β x a := by
  rw [isStrongLacunarySummableTo_iff] at hx ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
    (Eventually.of_forall fun _ ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    ((eventually_ge_atTop 1).mono fun r hr ↦ ?_)
  have hlen1 : (1 : ℝ) ≤ (θ.blockLen r : ℝ) := by exact_mod_cast θ.blockLen_pos hr
  have hpow : (θ.blockLen r : ℝ) ^ α ≤ (θ.blockLen r : ℝ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le hlen1 hαβ
  have hpos : 0 < (θ.blockLen r : ℝ) ^ α := Real.rpow_pos_of_pos (by linarith) α
  exact div_le_div_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _) hpos hpow

/-- Strong lacunary summability implies lacunary statistical convergence: for `0 < β ≤ γ` and
`0 < p`, `N_θ^β(p) ⊆ S_θ^γ` with the same limit. -/
theorem IsStrongLacunarySummableTo.isLacunaryStatConvergentTo {θ : LacunaryIndexSeq}
    {p β γ : ℝ} {x : ℕ → X} {a : X} (_hβ : 0 < β) (hβγ : β ≤ γ) (hp : 0 < p)
    (hx : IsStrongLacunarySummableTo θ p β x a) :
    IsLacunaryStatConvergentTo θ γ x a := by
  rw [isStrongLacunarySummableTo_iff] at hx
  rw [isLacunaryStatConvergentTo_iff]
  intro ε hε
  have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  have hlim : Tendsto (fun r : ℕ ↦ (1 / ε ^ p) *
      ((∑ k ∈ θ.block r, dist (x k) a ^ p) / (θ.blockLen r : ℝ) ^ β)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hx.const_mul (1 / ε ^ p)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ by positivity)
    ((eventually_ge_atTop 1).mono fun r hr ↦ ?_)
  classical
  have hlen1 : (1 : ℝ) ≤ (θ.blockLen r : ℝ) := by exact_mod_cast θ.blockLen_pos hr
  have hpow_pos : 0 < (θ.blockLen r : ℝ) ^ β := Real.rpow_pos_of_pos (by linarith) β
  have hcheb :
      (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) * ε ^ p ≤
        ∑ k ∈ θ.block r, dist (x k) a ^ p := by
    rw [lacunaryCount_eq_card_filter]
    calc (((θ.block r).filter (· ∈ {k : ℕ | ε ≤ dist (x k) a})).card : ℝ) * ε ^ p
        = ∑ _ ∈ (θ.block r).filter (· ∈ {k : ℕ | ε ≤ dist (x k) a}), ε ^ p := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ (θ.block r).filter (· ∈ {k : ℕ | ε ≤ dist (x k) a}), dist (x k) a ^ p := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hmem := (Finset.mem_filter.mp hk).2
          rw [Set.mem_ofPred_eq] at hmem
          exact Real.rpow_le_rpow hε.le hmem hp.le
      _ ≤ ∑ k ∈ θ.block r, dist (x k) a ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Real.rpow_nonneg dist_nonneg p
  have hdiv2 :
      (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) / (θ.blockLen r : ℝ) ^ β ≤
        (1 / ε ^ p) * ((∑ k ∈ θ.block r, dist (x k) a ^ p) / (θ.blockLen r : ℝ) ^ β) := by
    rw [one_div, inv_mul_eq_div, div_div, div_le_div_iff₀ hpow_pos (mul_pos hpow_pos hεp)]
    calc (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) * ((θ.blockLen r : ℝ) ^ β * ε ^ p)
        = ((lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) * ε ^ p) *
            (θ.blockLen r : ℝ) ^ β := by ring
      _ ≤ (∑ k ∈ θ.block r, dist (x k) a ^ p) * (θ.blockLen r : ℝ) ^ β :=
          mul_le_mul_of_nonneg_right hcheb hpow_pos.le
  exact (lacunary_density_ratio_mono θ _ hβγ hr).trans hdiv2

/-- Strong Cesàro summability implies order-`γ` statistical convergence: for `0 < β ≤ γ` and
`0 < p`, `w_p^β ⊆ S^γ` with the same limit. -/
theorem IsStrongCesaroSummableTo.isOrderStatisticallyConvergentTo {p β γ : ℝ} {x : ℕ → X} {a : X}
    (_hβ : 0 < β) (hβγ : β ≤ γ) (hp : 0 < p) (hx : IsStrongCesaroSummableTo p β x a) :
    IsOrderStatisticallyConvergentTo γ x a := by
  rw [isStrongCesaroSummableTo_iff] at hx
  rw [isOrderStatisticallyConvergentTo_iff_prefixCardIcc]
  intro ε hε
  have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  have hlim : Tendsto (fun n : ℕ ↦ (1 / ε ^ p) *
      ((∑ k ∈ Finset.Ioc 0 n, dist (x k) a ^ p) / (n : ℝ) ^ β)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hx.const_mul (1 / ε ^ p)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ by positivity)
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  classical
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ β ≤ (n : ℝ) ^ γ := Real.rpow_le_rpow_of_exponent_le hn1 hβγ
  have hpow_pos : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos (by linarith) β
  have hIcc : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hcheb :
      (Dynamics.prefixCardIcc {k : ℕ | ε ≤ dist (x k) a} n : ℝ) * ε ^ p ≤
        ∑ k ∈ Finset.Ioc 0 n, dist (x k) a ^ p := by
    rw [Dynamics.prefixCardIcc_eq_card_filter, hIcc]
    calc (((Finset.Ioc 0 n).filter (· ∈ {k : ℕ | ε ≤ dist (x k) a})).card : ℝ) * ε ^ p
        = ∑ _ ∈ (Finset.Ioc 0 n).filter (· ∈ {k : ℕ | ε ≤ dist (x k) a}), ε ^ p := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ (Finset.Ioc 0 n).filter (· ∈ {k : ℕ | ε ≤ dist (x k) a}),
            dist (x k) a ^ p := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hmem := (Finset.mem_filter.mp hk).2
          rw [Set.mem_ofPred_eq] at hmem
          exact Real.rpow_le_rpow hε.le hmem hp.le
      _ ≤ ∑ k ∈ Finset.Ioc 0 n, dist (x k) a ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Real.rpow_nonneg dist_nonneg p
  have hdiv1 :
      (Dynamics.prefixCardIcc {k : ℕ | ε ≤ dist (x k) a} n : ℝ) / (n : ℝ) ^ γ ≤
        (Dynamics.prefixCardIcc {k : ℕ | ε ≤ dist (x k) a} n : ℝ) / (n : ℝ) ^ β :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpow_pos hpow
  have hdiv2 :
      (Dynamics.prefixCardIcc {k : ℕ | ε ≤ dist (x k) a} n : ℝ) / (n : ℝ) ^ β ≤
        (1 / ε ^ p) * ((∑ k ∈ Finset.Ioc 0 n, dist (x k) a ^ p) / (n : ℝ) ^ β) := by
    rw [one_div, inv_mul_eq_div, div_div, div_le_div_iff₀ hpow_pos (mul_pos hpow_pos hεp)]
    calc (Dynamics.prefixCardIcc {k : ℕ | ε ≤ dist (x k) a} n : ℝ) * ((n : ℝ) ^ β * ε ^ p)
        = ((Dynamics.prefixCardIcc {k : ℕ | ε ≤ dist (x k) a} n : ℝ) * ε ^ p) * (n : ℝ) ^ β := by
          ring
      _ ≤ (∑ k ∈ Finset.Ioc 0 n, dist (x k) a ^ p) * (n : ℝ) ^ β :=
          mul_le_mul_of_nonneg_right hcheb hpow_pos.le
  exact hdiv1.trans hdiv2

end PseudoMetric

section StrictnessWitnesses

variable {X : Type*} [MetricSpace X]

private lemma exists_strong_gamma_not_lacunary_beta {a b : X} (hab : a ≠ b)
    (θ : LacunaryIndexSeq) {β γ p : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ ≤ 1) (hp : 0 < p) :
    ∃ x : ℕ → X, IsStrongLacunarySummableTo θ p γ x a ∧
      ∀ a' : X, ¬ IsLacunaryStatConvergentTo θ β x a' := by
  classical
  let σ : ℝ := (β + γ) / 2
  have hβσ : β < σ := by dsimp [σ]; linarith
  have hσγ : σ < γ := by dsimp [σ]; linarith
  have hσ0 : 0 < σ := hβ.trans hβσ
  have hσ1 : σ ≤ 1 := hσγ.le.trans hγ
  let m : ℕ → ℕ := fun r ↦ min (θ.blockLen r) (Nat.floor ((θ.blockLen r : ℝ) ^ σ))
  have hm_eq : ∀ r : ℕ, 1 ≤ r → m r = Nat.floor ((θ.blockLen r : ℝ) ^ σ) := fun r hr ↦ by
    have hlen1 : (1 : ℝ) ≤ (θ.blockLen r : ℝ) := by exact_mod_cast θ.blockLen_pos hr
    have hpow : (θ.blockLen r : ℝ) ^ σ ≤ (θ.blockLen r : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlen1 hσ1
    exact min_eq_right (Nat.floor_le_of_le hpow)
  have hm_le : ∀ r : ℕ, m r ≤ θ.blockLen r := fun r ↦ min_le_left _ _
  let x : ℕ → X := fun k ↦
    if ∃ r : ℕ, 1 ≤ r ∧ θ (r - 1) < k ∧ k ≤ θ (r - 1) + m r then b else a
  have hx_mem : ∀ {r k : ℕ}, 1 ≤ r → k ∈ θ.block r →
      (k ∈ Finset.Ioc (θ (r - 1)) (θ (r - 1) + m r) ↔ x k = b) := fun {r k} hr hk ↦ by
    have hdisj : ∀ j : ℕ, 1 ≤ j → θ (j - 1) < k → k ≤ θ (j - 1) + m j → j = r := by
      intro j hj hk1 hk2
      by_contra hne
      have hmemj : k ∈ θ.block j := by
        rw [θ.mem_block_iff hj]
        exact ⟨hk1, hk2.trans (by
          calc θ (j - 1) + m j ≤ θ (j - 1) + θ.blockLen j := Nat.add_le_add_left (hm_le j) _
            _ = θ j := θ.add_blockLen_eq hj)⟩
      exact (Finset.disjoint_left.mp (θ.block_disjoint (Ne.symm hne))) hk hmemj
    constructor
    · intro hkIoc
      rw [Finset.mem_Ioc] at hkIoc
      dsimp only [x]
      split_ifs with h
      · rfl
      · exact absurd ⟨r, hr, hkIoc.1, hkIoc.2⟩ h
    · intro hxb
      dsimp only [x] at hxb
      split_ifs at hxb with hex
      · obtain ⟨j, hj, hk1, hk2⟩ := hex
        obtain rfl := hdisj j hj hk1 hk2
        exact Finset.mem_Ioc.mpr ⟨hk1, hk2⟩
      · exact absurd hxb hab
  have hx_not : ∀ {r k : ℕ}, 1 ≤ r → k ∈ θ.block r →
      k ∉ Finset.Ioc (θ (r - 1)) (θ (r - 1) + m r) → x k = a := fun {r k} hr hk hnot ↦ by
    dsimp only [x]
    split_ifs with h
    · obtain ⟨j, hj, hk1, hk2⟩ := h
      by_cases hjr : j = r
      · subst hjr
        exact absurd (Finset.mem_Ioc.mpr ⟨hk1, hk2⟩) hnot
      · have hmemj : k ∈ θ.block j := by
          rw [θ.mem_block_iff hj]
          exact ⟨hk1, hk2.trans (by
            calc θ (j - 1) + m j ≤ θ (j - 1) + θ.blockLen j := Nat.add_le_add_left (hm_le j) _
              _ = θ j := θ.add_blockLen_eq hj)⟩
        exact absurd hmemj (Finset.disjoint_left.mp (θ.block_disjoint (Ne.symm hjr)) hk)
    · rfl
  have hsub : ∀ r : ℕ, 1 ≤ r → Finset.Ioc (θ (r - 1)) (θ (r - 1) + m r) ⊆ θ.block r :=
    fun r hr k hk ↦ by
      rw [Finset.mem_Ioc] at hk
      rw [θ.mem_block_iff hr]
      exact ⟨hk.1, hk.2.trans (by
        calc θ (r - 1) + m r ≤ θ (r - 1) + θ.blockLen r := Nat.add_le_add_left (hm_le r) _
          _ = θ r := θ.add_blockLen_eq hr)⟩
  have hstrong : IsStrongLacunarySummableTo θ p γ x a := by
    rw [isStrongLacunarySummableTo_iff]
    have hneg : Tendsto (fun r : ℕ ↦ dist b a ^ p * (θ.blockLen r : ℝ) ^ (-(γ - σ)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        ((tendsto_rpow_neg_atTop (sub_pos.mpr hσγ)).comp θ.tendsto_blockLen_real).const_mul
          (dist b a ^ p)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hneg
      (Eventually.of_forall fun _ ↦
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      ((eventually_ge_atTop 1).mono fun r hr ↦ ?_)
    have hpos : (0 : ℝ) < (θ.blockLen r : ℝ) := Nat.cast_pos.mpr (θ.blockLen_pos hr)
    have hsum : ∑ k ∈ θ.block r, dist (x k) a ^ p = (m r : ℝ) * dist b a ^ p := by
      rw [← Finset.sum_filter_add_sum_filter_not (θ.block r)
        (fun k ↦ k ∈ Finset.Ioc (θ (r - 1)) (θ (r - 1) + m r))]
      have hflt :
          (θ.block r).filter (fun k ↦ k ∈ Finset.Ioc (θ (r - 1)) (θ (r - 1) + m r)) =
            Finset.Ioc (θ (r - 1)) (θ (r - 1) + m r) := by
        ext k
        simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun hk ↦ ⟨hsub r hr hk, hk⟩⟩
      have h1 :
          ∑ k ∈ (θ.block r).filter (fun k ↦ k ∈ Finset.Ioc (θ (r - 1)) (θ (r - 1) + m r)),
            dist (x k) a ^ p = (m r : ℝ) * dist b a ^ p := by
        rw [hflt]
        calc ∑ k ∈ Finset.Ioc (θ (r - 1)) (θ (r - 1) + m r), dist (x k) a ^ p
            = ∑ _ ∈ Finset.Ioc (θ (r - 1)) (θ (r - 1) + m r), dist b a ^ p :=
              Finset.sum_congr rfl fun k hk ↦ by rw [(hx_mem hr (hsub r hr hk)).mp hk]
          _ = (m r : ℝ) * dist b a ^ p := by
              rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.add_sub_cancel_left]
      have h2 :
          ∑ k ∈ (θ.block r).filter (fun k ↦ k ∉ Finset.Ioc (θ (r - 1)) (θ (r - 1) + m r)),
            dist (x k) a ^ p = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [Finset.mem_filter] at hk
          rw [hx_not hr hk.1 hk.2, dist_self, Real.zero_rpow hp.ne']
      rw [h1, h2, add_zero]
    rw [hsum]
    have hm_real : (m r : ℝ) ≤ (θ.blockLen r : ℝ) ^ σ := by
      rw [hm_eq r hr]
      exact Nat.floor_le (Real.rpow_nonneg hpos.le σ)
    have hpow_eq : (θ.blockLen r : ℝ) ^ σ / (θ.blockLen r : ℝ) ^ γ =
        (θ.blockLen r : ℝ) ^ (-(γ - σ)) := by
      rw [← Real.rpow_sub hpos, show σ - γ = -(γ - σ) by ring]
    calc ((m r : ℝ) * dist b a ^ p) / (θ.blockLen r : ℝ) ^ γ
        ≤ ((θ.blockLen r : ℝ) ^ σ * dist b a ^ p) / (θ.blockLen r : ℝ) ^ γ :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hm_real (Real.rpow_nonneg dist_nonneg p))
            (Real.rpow_nonneg hpos.le γ)
      _ = dist b a ^ p * ((θ.blockLen r : ℝ) ^ σ / (θ.blockLen r : ℝ) ^ γ) := by ring
      _ = dist b a ^ p * (θ.blockLen r : ℝ) ^ (-(γ - σ)) := by rw [hpow_eq]
  refine ⟨x, hstrong, fun a' ha' ↦ ?_⟩
  have hγ_pos : 0 < γ := hβ.trans hβγ
  have hstat_γ : IsLacunaryStatConvergentTo θ γ x a :=
    hstrong.isLacunaryStatConvergentTo hγ_pos le_rfl hp
  have ha'_γ : IsLacunaryStatConvergentTo θ γ x a' := ha'.mono_order hβ hβγ.le
  have ha'_eq : a' = a := ha'_γ.unique hγ_pos hγ hstat_γ
  rw [ha'_eq] at ha'
  let ε : ℝ := dist b a / 2
  have hε : 0 < ε := half_pos (dist_pos.mpr hab.symm)
  have hlim0 := (isLacunaryStatConvergentTo_iff.mp ha') ε hε
  have hdiv_top :
      Tendsto (fun r : ℕ ↦ (1 / 2 : ℝ) * (θ.blockLen r : ℝ) ^ (σ - β)) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr hβσ)).comp θ.tendsto_blockLen_real).const_mul_atTop
      (by positivity)
  have hpow_top : Tendsto (fun r : ℕ ↦ (θ.blockLen r : ℝ) ^ σ) atTop atTop :=
    (tendsto_rpow_atTop hσ0).comp θ.tendsto_blockLen_real
  have hge_ev : ∀ᶠ r in atTop,
      (1 / 2 : ℝ) * (θ.blockLen r : ℝ) ^ (σ - β) ≤
        (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) / (θ.blockLen r : ℝ) ^ β := by
    filter_upwards [eventually_ge_atTop 1, hpow_top.eventually (eventually_ge_atTop (2 : ℝ))] with
      r hr h2
    have hpos : (0 : ℝ) < (θ.blockLen r : ℝ) := Nat.cast_pos.mpr (θ.blockLen_pos hr)
    have hcnt : m r ≤ lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r := by
      rw [lacunaryCount_eq_card_filter]
      have hcard : m r = (Finset.Ioc (θ (r - 1)) (θ (r - 1) + m r)).card := by
        rw [Nat.card_Ioc, Nat.add_sub_cancel_left]
      rw [hcard]
      refine Finset.card_le_card fun k hk ↦ ?_
      refine Finset.mem_filter.mpr ⟨hsub r hr hk, ?_⟩
      rw [Set.mem_ofPred_eq, (hx_mem hr (hsub r hr hk)).mp hk]
      dsimp only [ε]
      linarith [dist_nonneg (x := b) (y := a)]
    have hm_ge : (1 / 2 : ℝ) * (θ.blockLen r : ℝ) ^ σ ≤ (m r : ℝ) := by
      rw [hm_eq r hr]
      have hlt : (θ.blockLen r : ℝ) ^ σ - 1 < (Nat.floor ((θ.blockLen r : ℝ) ^ σ) : ℝ) :=
        Nat.sub_one_lt_floor _
      linarith
    have hpow_eq : (θ.blockLen r : ℝ) ^ σ / (θ.blockLen r : ℝ) ^ β =
        (θ.blockLen r : ℝ) ^ (σ - β) :=
      (Real.rpow_sub hpos σ β).symm
    have hcntR : (m r : ℝ) ≤ (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) := by
      exact_mod_cast hcnt
    calc (1 / 2 : ℝ) * (θ.blockLen r : ℝ) ^ (σ - β)
        = ((1 / 2 : ℝ) * (θ.blockLen r : ℝ) ^ σ) / (θ.blockLen r : ℝ) ^ β := by
          rw [← hpow_eq]; ring
      _ ≤ (m r : ℝ) / (θ.blockLen r : ℝ) ^ β :=
          div_le_div_of_nonneg_right hm_ge (Real.rpow_nonneg hpos.le β)
      _ ≤ (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) / (θ.blockLen r : ℝ) ^ β :=
          div_le_div_of_nonneg_right hcntR (Real.rpow_nonneg hpos.le β)
  have htop : Tendsto (fun r : ℕ ↦
      (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) / (θ.blockLen r : ℝ) ^ β)
      atTop atTop :=
    tendsto_atTop_mono' atTop hge_ev hdiv_top
  exact not_tendsto_nhds_of_tendsto_atTop htop 0 hlim0

/-- Strictness of `S_θ^β ⊊ S_θ^γ` for `0 < β < γ ≤ 1` in any metric space with at least two
distinct points. -/
theorem exists_isLacunaryStatConvergentTo_not_order {a b : X} (hab : a ≠ b)
    (θ : LacunaryIndexSeq) {β γ : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ ≤ 1) :
    ∃ x : ℕ → X, IsLacunaryStatConvergentTo θ γ x a ∧
      ∀ a' : X, ¬ IsLacunaryStatConvergentTo θ β x a' := by
  obtain ⟨x, hstrong, hnot⟩ :=
    exists_strong_gamma_not_lacunary_beta hab θ hβ hβγ hγ one_pos
  exact ⟨x, hstrong.isLacunaryStatConvergentTo (hβ.trans hβγ) le_rfl one_pos, hnot⟩

/-- Strictness of `N_θ^β(p) ⊊ N_θ^γ(p)` for `0 < β < γ ≤ 1` and `0 < p` in any metric space
with at least two distinct points. -/
theorem exists_isStrongLacunarySummableTo_not_order {a b : X} (hab : a ≠ b)
    (θ : LacunaryIndexSeq) {β γ p : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ ≤ 1) (hp : 0 < p) :
    ∃ x : ℕ → X, IsStrongLacunarySummableTo θ p γ x a ∧
      ∀ a' : X, ¬ IsStrongLacunarySummableTo θ p β x a' := by
  obtain ⟨x, hstrong, hnot⟩ :=
    exists_strong_gamma_not_lacunary_beta hab θ hβ hβγ hγ hp
  exact ⟨x, hstrong, fun a' ha' ↦ hnot a' (ha'.isLacunaryStatConvergentTo hβ le_rfl hp)⟩

/-- Strictness of `N_θ^β(p) ⊊ S_θ^γ` for `0 < β < γ ≤ 1` and `0 < p` in any metric space with
at least two distinct points. -/
theorem exists_isLacunaryStatConvergentTo_not_isStrongLacunarySummableTo_of_lt {a b : X}
    (hab : a ≠ b) (θ : LacunaryIndexSeq) {β γ p : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ ≤ 1)
    (hp : 0 < p) :
    ∃ x : ℕ → X, IsLacunaryStatConvergentTo θ γ x a ∧
      ∀ a' : X, ¬ IsStrongLacunarySummableTo θ p β x a' := by
  obtain ⟨x, hstrong, hnot⟩ :=
    exists_strong_gamma_not_lacunary_beta hab θ hβ hβγ hγ hp
  exact ⟨x, hstrong.isLacunaryStatConvergentTo (hβ.trans hβγ) le_rfl hp,
    fun a' ha' ↦ hnot a' (ha'.isLacunaryStatConvergentTo hβ le_rfl hp)⟩

/-- Strictness of `N_θ^β(p) ⊊ S_θ^γ` for `0 < β ≤ γ ≤ 1` and `0 < p` in any unbounded metric
space. -/
theorem exists_isLacunaryStatConvergentTo_not_isStrongLacunarySummableTo_of_unbounded {a : X}
    (hunb : ∀ R : ℝ, ∃ y : X, R ≤ dist y a) (θ : LacunaryIndexSeq) {β γ p : ℝ} (hβ : 0 < β)
    (hβγ : β ≤ γ) (hγ : γ ≤ 1) (hp : 0 < p) :
    ∃ x : ℕ → X, IsLacunaryStatConvergentTo θ γ x a ∧
      ∀ a' : X, ¬ IsStrongLacunarySummableTo θ p β x a' := by
  classical
  choose y hy using fun r : ℕ ↦ hunb ((θ.blockLen r : ℝ) ^ (β / p))
  let x : ℕ → X := fun k ↦
    if h : ∃ r : ℕ, 1 ≤ r ∧ k = θ r then y h.choose else a
  have hx_theta : ∀ r : ℕ, 1 ≤ r → x (θ r) = y r := fun r hr ↦ by
    dsimp only [x]
    split_ifs with h
    · rw [θ.strictMono.injective h.choose_spec.2.symm]
    · exact absurd ⟨r, hr, rfl⟩ h
  have hx_ne : ∀ {r k : ℕ}, 1 ≤ r → k ∈ θ.block r → k ≠ θ r → x k = a :=
    fun {r k} hr hk hne ↦ by
      dsimp only [x]
      split_ifs with h
      · obtain ⟨j, _, hkj⟩ := h
        rw [θ.mem_block_iff hr] at hk
        rw [hkj] at hk
        have h1 : r - 1 < j := θ.strictMono.lt_iff_lt.mp hk.1
        have h2 : j < r := θ.strictMono.lt_iff_lt.mp (lt_of_le_of_ne hk.2 (hkj ▸ hne))
        omega
      · rfl
  have hstat : IsLacunaryStatConvergentTo θ γ x a := by
    rw [isLacunaryStatConvergentTo_iff]
    intro ε hε
    have hγ_pos : 0 < γ := hβ.trans_le hβγ
    have hneg : Tendsto (fun r : ℕ ↦ (θ.blockLen r : ℝ) ^ (-γ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hγ_pos).comp θ.tendsto_blockLen_real
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hneg
      (Eventually.of_forall fun _ ↦ by positivity)
      ((eventually_ge_atTop 1).mono fun r hr ↦ ?_)
    have hpos : (0 : ℝ) < (θ.blockLen r : ℝ) := Nat.cast_pos.mpr (θ.blockLen_pos hr)
    have hcnt : lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r ≤ 1 := by
      rw [lacunaryCount_eq_card_filter]
      refine (Finset.card_le_card (t := {θ r}) fun k hk ↦ ?_).trans (by simp)
      rw [Finset.mem_filter, Set.mem_ofPred_eq] at hk
      rw [Finset.mem_singleton]
      by_contra hne
      have hxa : x k = a := hx_ne hr hk.1 hne
      rw [hxa, dist_self] at hk
      linarith
    have hcntR : (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) ≤ 1 := by
      exact_mod_cast hcnt
    rw [Real.rpow_neg hpos.le, ← one_div]
    exact div_le_div_of_nonneg_right hcntR (Real.rpow_nonneg hpos.le γ)
  refine ⟨x, hstat, fun a' ha' ↦ ?_⟩
  have hγ_pos : 0 < γ := hβ.trans_le hβγ
  have hstat' : IsLacunaryStatConvergentTo θ γ x a' :=
    ha'.isLacunaryStatConvergentTo hβ hβγ hp
  have ha'_eq : a' = a := hstat'.unique hγ_pos hγ hstat
  rw [ha'_eq] at ha'
  rw [isStrongLacunarySummableTo_iff] at ha'
  have hge1 : ∀ r : ℕ, 1 ≤ r →
      (1 : ℝ) ≤ (∑ k ∈ θ.block r, dist (x k) a ^ p) / (θ.blockLen r : ℝ) ^ β := fun r hr ↦ by
    have hlen : (0 : ℝ) < (θ.blockLen r : ℝ) := Nat.cast_pos.mpr (θ.blockLen_pos hr)
    have hpow_pos : 0 < (θ.blockLen r : ℝ) ^ β := Real.rpow_pos_of_pos hlen β
    have hmem : θ r ∈ θ.block r := by
      rw [θ.mem_block_iff hr]
      exact ⟨θ.strictMono (Nat.sub_lt hr Nat.one_pos), le_rfl⟩
    have hterm : (θ.blockLen r : ℝ) ^ β ≤ dist (x (θ r)) a ^ p := by
      rw [hx_theta r hr]
      have hpow_eq : ((θ.blockLen r : ℝ) ^ (β / p)) ^ p = (θ.blockLen r : ℝ) ^ β := by
        rw [← Real.rpow_mul hlen.le, div_mul_cancel₀ _ hp.ne']
      rw [← hpow_eq]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hlen.le _) (hy r) hp.le
    have hsum : (θ.blockLen r : ℝ) ^ β ≤ ∑ k ∈ θ.block r, dist (x k) a ^ p :=
      hterm.trans (Finset.single_le_sum (fun k _ ↦ Real.rpow_nonneg dist_nonneg p) hmem)
    exact (one_le_div hpow_pos).mpr hsum
  have h1 : (1 : ℝ) ≤ 0 := ge_of_tendsto ha' ((eventually_ge_atTop 1).mono hge1)
  linarith

end StrictnessWitnesses

end OrderAndStrongInclusions

section ComparisonCriteria

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

private lemma ratio_div_blockLen_le {θ : LacunaryIndexSeq} {δ : ℝ} (hδ : 0 < δ) {r : ℕ}
    (hr : 2 ≤ r) (hrat : 1 + δ ≤ θ.ratio r) :
    (θ r : ℝ) / (θ.blockLen r : ℝ) ≤ (1 + δ) / δ := by
  have hsub : δ ≤ (θ.blockLen r : ℝ) / (θ (r - 1) : ℝ) := by
    rw [← θ.ratio_sub_one_of_two_le hr]
    linarith
  have hθprev : (0 : ℝ) < (θ (r - 1) : ℝ) := Nat.cast_pos.mpr (θ.pos_of_pos (by omega))
  have hlen : (0 : ℝ) < (θ.blockLen r : ℝ) := Nat.cast_pos.mpr (θ.blockLen_pos (by omega))
  have hmul : δ * (θ (r - 1) : ℝ) ≤ (θ.blockLen r : ℝ) := (le_div_iff₀ hθprev).mp hsub
  have hprev_le : (θ (r - 1) : ℝ) ≤ (θ.blockLen r : ℝ) / δ := (le_div_iff₀' hδ).mpr hmul
  have hadd : (θ (r - 1) : ℝ) + (θ.blockLen r : ℝ) = (θ r : ℝ) := by
    exact_mod_cast θ.add_blockLen_eq (by omega)
  have hθr : (θ r : ℝ) ≤ ((1 + δ) / δ) * (θ.blockLen r : ℝ) := by
    have hle : (θ (r - 1) : ℝ) + (θ.blockLen r : ℝ) ≤
        (θ.blockLen r : ℝ) / δ + (θ.blockLen r : ℝ) := by gcongr
    calc (θ r : ℝ) = (θ (r - 1) : ℝ) + (θ.blockLen r : ℝ) := hadd.symm
      _ ≤ (θ.blockLen r : ℝ) / δ + (θ.blockLen r : ℝ) := hle
      _ = ((1 + δ) / δ) * (θ.blockLen r : ℝ) := by field_simp
  exact (div_le_iff₀ hlen).mpr hθr

/-- Lacunary-ratio criterion for statistical convergence: if `1 < liminf q_r`, then
`S^β ⊆ S_θ^β` with preservation of limits. -/
theorem IsOrderStatisticallyConvergentTo.isLacunaryStatConvergentTo {θ : LacunaryIndexSeq}
    {β : ℝ} {x : ℕ → X} {a : X} (hβ : 0 < β)
    (hlim : (1 : EReal) < _root_.Filter.liminf (fun r ↦ (θ.ratio r : EReal)) _root_.Filter.atTop)
    (hx : IsOrderStatisticallyConvergentTo β x a) :
    IsLacunaryStatConvergentTo θ β x a := by
  rw [← EReal.coe_one, liminf_coe_gt_iff] at hlim
  obtain ⟨δ, hδ, hev⟩ := hlim
  rw [isOrderStatisticallyConvergentTo_iff_prefixCardIcc] at hx
  rw [isLacunaryStatConvergentTo_iff]
  intro ε hε
  let C : ℝ := ((1 + δ) / δ) ^ β
  have hlim_sub : Tendsto (fun r : ℕ ↦
      C * ((Dynamics.prefixCardIcc {k : ℕ | ε ≤ dist (x k) a} (θ r) : ℝ) / (θ r : ℝ) ^ β))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((hx ε hε).comp θ.tendsto_atTop).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_sub
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 2, hev] with r hr hrat
  have hlen : (0 : ℝ) < (θ.blockLen r : ℝ) := Nat.cast_pos.mpr (θ.blockLen_pos (by omega))
  have hθr : (0 : ℝ) < (θ r : ℝ) := Nat.cast_pos.mpr (θ.pos_of_pos (by omega))
  have hcnt : (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) ≤
      (Dynamics.prefixCardIcc {k : ℕ | ε ≤ dist (x k) a} (θ r) : ℝ) := by
    exact_mod_cast lacunaryCount_le_prefixCardIcc θ _ r
  have hC_ge : ((θ r : ℝ) ^ β / (θ.blockLen r : ℝ) ^ β) ≤ C := by
    dsimp only [C]
    rw [← Real.div_rpow hθr.le hlen.le]
    exact Real.rpow_le_rpow (div_nonneg hθr.le hlen.le)
      (ratio_div_blockLen_le hδ hr hrat) hβ.le
  have hpow_len : 0 < (θ.blockLen r : ℝ) ^ β := Real.rpow_pos_of_pos hlen β
  have hpow_θ : 0 < (θ r : ℝ) ^ β := Real.rpow_pos_of_pos hθr β
  calc (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) / (θ.blockLen r : ℝ) ^ β
      ≤ (Dynamics.prefixCardIcc {k : ℕ | ε ≤ dist (x k) a} (θ r) : ℝ) /
          (θ.blockLen r : ℝ) ^ β :=
        div_le_div_of_nonneg_right hcnt hpow_len.le
    _ = ((θ r : ℝ) ^ β / (θ.blockLen r : ℝ) ^ β) *
          ((Dynamics.prefixCardIcc {k : ℕ | ε ≤ dist (x k) a} (θ r) : ℝ) / (θ r : ℝ) ^ β) := by
        field_simp
    _ ≤ C * ((Dynamics.prefixCardIcc {k : ℕ | ε ≤ dist (x k) a} (θ r) : ℝ) / (θ r : ℝ) ^ β) :=
        mul_le_mul_of_nonneg_right hC_ge (div_nonneg (Nat.cast_nonneg _) hpow_θ.le)

/-- Lacunary-ratio criterion for strong summability: if `1 < liminf q_r`, then
`w_p^β ⊆ N_θ^β(p)` with preservation of limits. -/
theorem IsStrongCesaroSummableTo.isStrongLacunarySummableTo {θ : LacunaryIndexSeq} {p β : ℝ}
    {x : ℕ → X} {a : X} (hβ : 0 < β)
    (hlim : (1 : EReal) < _root_.Filter.liminf (fun r ↦ (θ.ratio r : EReal)) _root_.Filter.atTop)
    (hx : IsStrongCesaroSummableTo p β x a) :
    IsStrongLacunarySummableTo θ p β x a := by
  rw [← EReal.coe_one, liminf_coe_gt_iff] at hlim
  obtain ⟨δ, hδ, hev⟩ := hlim
  rw [isStrongCesaroSummableTo_iff] at hx
  rw [isStrongLacunarySummableTo_iff]
  let C : ℝ := ((1 + δ) / δ) ^ β
  have hlim_sub : Tendsto (fun r : ℕ ↦
      C * ((∑ k ∈ Finset.Ioc 0 (θ r), dist (x k) a ^ p) / (θ r : ℝ) ^ β))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (hx.comp θ.tendsto_atTop).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_sub
    (Eventually.of_forall fun _ ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    ?_
  filter_upwards [eventually_ge_atTop 2, hev] with r hr hrat
  have hlen : (0 : ℝ) < (θ.blockLen r : ℝ) := Nat.cast_pos.mpr (θ.blockLen_pos (by omega))
  have hθr : (0 : ℝ) < (θ r : ℝ) := Nat.cast_pos.mpr (θ.pos_of_pos (by omega))
  have hsum_le : ∑ k ∈ θ.block r, dist (x k) a ^ p ≤
      ∑ k ∈ Finset.Ioc 0 (θ r), dist (x k) a ^ p :=
    Finset.sum_le_sum_of_subset_of_nonneg (θ.block_subset_Ioc r)
      fun _ _ _ ↦ Real.rpow_nonneg dist_nonneg p
  have hC_ge : ((θ r : ℝ) ^ β / (θ.blockLen r : ℝ) ^ β) ≤ C := by
    dsimp only [C]
    rw [← Real.div_rpow hθr.le hlen.le]
    exact Real.rpow_le_rpow (div_nonneg hθr.le hlen.le)
      (ratio_div_blockLen_le hδ hr hrat) hβ.le
  have hpow_len : 0 < (θ.blockLen r : ℝ) ^ β := Real.rpow_pos_of_pos hlen β
  have hpow_θ : 0 < (θ r : ℝ) ^ β := Real.rpow_pos_of_pos hθr β
  calc (∑ k ∈ θ.block r, dist (x k) a ^ p) / (θ.blockLen r : ℝ) ^ β
      ≤ (∑ k ∈ Finset.Ioc 0 (θ r), dist (x k) a ^ p) / (θ.blockLen r : ℝ) ^ β :=
        div_le_div_of_nonneg_right hsum_le hpow_len.le
    _ = ((θ r : ℝ) ^ β / (θ.blockLen r : ℝ) ^ β) *
          ((∑ k ∈ Finset.Ioc 0 (θ r), dist (x k) a ^ p) / (θ r : ℝ) ^ β) := by
        field_simp
    _ ≤ C * ((∑ k ∈ Finset.Ioc 0 (θ r), dist (x k) a ^ p) / (θ r : ℝ) ^ β) :=
        mul_le_mul_of_nonneg_right hC_ge
          (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _) hpow_θ.le)

/-- Block-length ratio criterion: if `0 < liminf (h_r^β / θ r)`, then `S ⊆ S_θ^β` with
preservation of limits. -/
theorem IsOrderStatisticallyConvergentTo.isLacunaryStatConvergentTo_of_one {θ : LacunaryIndexSeq}
    {β : ℝ} {x : ℕ → X} {a : X} (_hβ : 0 < β)
    (hlim : (0 : EReal) <
      _root_.Filter.liminf (fun r ↦ (((θ.blockLen r : ℝ) ^ β / (θ r : ℝ) : ℝ) : EReal))
        _root_.Filter.atTop)
    (hx : IsOrderStatisticallyConvergentTo 1 x a) :
    IsLacunaryStatConvergentTo θ β x a := by
  rw [liminf_coe_pos_iff] at hlim
  obtain ⟨c, hc, hev⟩ := hlim
  rw [isOrderStatisticallyConvergentTo_iff_prefixCardIcc] at hx
  rw [isLacunaryStatConvergentTo_iff]
  intro ε hε
  have hlim_sub : Tendsto (fun r : ℕ ↦
      (1 / c) * ((Dynamics.prefixCardIcc {k : ℕ | ε ≤ dist (x k) a} (θ r) : ℝ) /
        (θ r : ℝ) ^ (1 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((hx ε hε).comp θ.tendsto_atTop).const_mul (1 / c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_sub
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1, hev] with r hr hc_le
  have hlen : (0 : ℝ) < (θ.blockLen r : ℝ) := Nat.cast_pos.mpr (θ.blockLen_pos hr)
  have hθr : (0 : ℝ) < (θ r : ℝ) := Nat.cast_pos.mpr (θ.pos_of_pos hr)
  have hpow_len : 0 < (θ.blockLen r : ℝ) ^ β := Real.rpow_pos_of_pos hlen β
  have hcnt : (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) ≤
      (Dynamics.prefixCardIcc {k : ℕ | ε ≤ dist (x k) a} (θ r) : ℝ) := by
    exact_mod_cast lacunaryCount_le_prefixCardIcc θ _ r
  have hinv : (θ r : ℝ) / (θ.blockLen r : ℝ) ^ β ≤ 1 / c := by
    rw [div_le_div_iff₀ hpow_len hc]
    calc (θ r : ℝ) * c = c * (θ r : ℝ) := mul_comm _ _
      _ ≤ ((θ.blockLen r : ℝ) ^ β / (θ r : ℝ)) * (θ r : ℝ) :=
          mul_le_mul_of_nonneg_right hc_le hθr.le
      _ = 1 * (θ.blockLen r : ℝ) ^ β := by field_simp
  calc (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) / (θ.blockLen r : ℝ) ^ β
      ≤ (Dynamics.prefixCardIcc {k : ℕ | ε ≤ dist (x k) a} (θ r) : ℝ) /
          (θ.blockLen r : ℝ) ^ β :=
        div_le_div_of_nonneg_right hcnt hpow_len.le
    _ = ((θ r : ℝ) / (θ.blockLen r : ℝ) ^ β) *
          ((Dynamics.prefixCardIcc {k : ℕ | ε ≤ dist (x k) a} (θ r) : ℝ) /
            (θ r : ℝ) ^ (1 : ℝ)) := by
        rw [Real.rpow_one]
        field_simp
    _ ≤ (1 / c) * ((Dynamics.prefixCardIcc {k : ℕ | ε ≤ dist (x k) a} (θ r) : ℝ) /
          (θ r : ℝ) ^ (1 : ℝ)) :=
        mul_le_mul_of_nonneg_right hinv (by positivity)

private lemma tendsto_cesaro_of_limsup_div_rpow {θ : LacunaryIndexSeq} {f : ℕ → ℝ}
    (hf : ∀ k : ℕ, 0 ≤ f k) {β : ℝ} (hβ0 : 0 < β)
    (hlim :
      _root_.Filter.limsup (fun r ↦ (((θ r : ℝ) / (θ (r - 1) : ℝ) ^ β : ℝ) : EReal))
        _root_.Filter.atTop < ⊤)
    (hx : Tendsto (fun r : ℕ ↦ (∑ k ∈ θ.block r, f k) / (θ.blockLen r : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Ioc 0 n, f k) / (n : ℝ) ^ β) atTop (𝓝 0) := by
  rw [limsup_coe_lt_top_iff] at hlim
  obtain ⟨M₀, hevM⟩ := hlim
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hevM
  let M : ℝ := max 1 M₀
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
  rw [Metric.tendsto_nhds] at hx ⊢
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hx (ε / (2 * M)) (by positivity))
  let R : ℕ := max 1 (max R₀ R₁)
  have hR_pos : 1 ≤ R := le_max_left 1 _
  let C : ℝ := ∑ k ∈ Finset.Ioc 0 (θ R), f k
  have hC : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ hf k
  have hpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ0).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hpow_top.eventually (eventually_gt_atTop (2 * C / ε)))
  let N : ℕ := max (θ R + 1) N₁
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hn_gt_R : θ R < n := lt_of_lt_of_le (Nat.lt_succ_self (θ R)) (le_trans (le_max_left _ _) hn)
  have hn_gt_1 : θ 1 < n := lt_of_le_of_lt (θ.mono hR_pos) hn_gt_R
  obtain ⟨r, hr2, hnr⟩ := θ.exists_mem_block_of_gt hn_gt_1
  rw [θ.mem_block_iff (by omega)] at hnr
  have hRr : R < r := θ.strictMono.lt_iff_lt.mp (lt_of_lt_of_le hn_gt_R hnr.2)
  have hr_R₀ : R₀ ≤ r := le_trans (le_trans (le_max_left R₀ R₁) (le_max_right 1 _)) hRr.le
  have hrat_le : (θ r : ℝ) / (θ (r - 1) : ℝ) ^ β ≤ M := (hR₀ r hr_R₀).trans (le_max_right 1 M₀)
  have hsum_le : ∑ k ∈ Finset.Ioc 0 n, f k ≤ ∑ k ∈ Finset.Ioc 0 (θ r), f k :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hk).1,
        (Finset.mem_Ioc.mp hk).2.trans hnr.2⟩)
      fun k _ _ ↦ hf k
  have hblock_sum :
      ∑ k ∈ Finset.Ioc 0 (θ r), f k = C + ∑ j ∈ Finset.Icc (R + 1) r, ∑ k ∈ θ.block j, f k := by
    rw [← θ.sum_block_eq_sum_Ioc r]
    have heq : Finset.Icc 1 r = Finset.Icc 1 R ∪ Finset.Icc (R + 1) r := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 R) (Finset.Icc (R + 1) r) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Icc] at hj1 hj2
      omega
    rw [heq, Finset.sum_union hdisj, θ.sum_block_eq_sum_Ioc R]
  have htail :
      ∑ j ∈ Finset.Icc (R + 1) r, ∑ k ∈ θ.block j, f k ≤ (ε / (2 * M)) * (θ r : ℝ) := by
    have hterm : ∀ j ∈ Finset.Icc (R + 1) r,
        ∑ k ∈ θ.block j, f k ≤ (ε / (2 * M)) * (θ.blockLen j : ℝ) := fun j hj ↦ by
      have hj_gt : R₁ ≤ j := le_trans (le_trans (le_max_right R₀ R₁) (le_max_right 1 _))
        (by have := (Finset.mem_Icc.mp hj).1; omega)
      have hj1 : 1 ≤ j := le_trans hR_pos (by have := (Finset.mem_Icc.mp hj).1; omega)
      have hlen : (0 : ℝ) < (θ.blockLen j : ℝ) := Nat.cast_pos.mpr (θ.blockLen_pos hj1)
      have hdist := hR₁ j hj_gt
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun k _ ↦ hf k) hlen.le)] at hdist
      exact (div_lt_iff₀ hlen).mp hdist |>.le
    have hsum_len : (∑ j ∈ Finset.Icc 1 r, (θ.blockLen j : ℝ)) = (θ r : ℝ) := by
      exact_mod_cast θ.sum_blockLen_eq r
    calc ∑ j ∈ Finset.Icc (R + 1) r, ∑ k ∈ θ.block j, f k
        ≤ ∑ j ∈ Finset.Icc (R + 1) r, (ε / (2 * M)) * (θ.blockLen j : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (ε / (2 * M)) * ∑ j ∈ Finset.Icc (R + 1) r, (θ.blockLen j : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (ε / (2 * M)) * ∑ j ∈ Finset.Icc 1 r, (θ.blockLen j : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
              (Finset.mem_Icc.mp hj).2⟩)
            fun _ _ _ ↦ Nat.cast_nonneg _
      _ = (ε / (2 * M)) * (θ r : ℝ) := by rw [hsum_len]
  have hprev_pos : (0 : ℝ) < (θ (r - 1) : ℝ) := Nat.cast_pos.mpr (θ.pos_of_pos (by omega))
  have hprev_pow_pos : 0 < (θ (r - 1) : ℝ) ^ β := Real.rpow_pos_of_pos hprev_pos β
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hn_gt_R
  have hn_pow_pos : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
  have hpow_le : (θ (r - 1) : ℝ) ^ β ≤ (n : ℝ) ^ β :=
    Real.rpow_le_rpow hprev_pos.le (by exact_mod_cast hnr.1.le) hβ0.le
  have hhead_div : C / (n : ℝ) ^ β < ε / 2 := by
    have hn_ge : N₁ ≤ n := le_trans (le_max_right _ _) hn
    have hgt := hN₁ n hn_ge
    rw [div_lt_iff₀ hn_pow_pos]
    calc C = (ε / 2) * (2 * C / ε) := by field_simp
      _ < (ε / 2) * (n : ℝ) ^ β := mul_lt_mul_of_pos_left hgt (half_pos hε)
  have hrat_div : (θ r : ℝ) / (n : ℝ) ^ β ≤ M := by
    calc (θ r : ℝ) / (n : ℝ) ^ β ≤ (θ r : ℝ) / (θ (r - 1) : ℝ) ^ β :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hprev_pow_pos hpow_le
      _ ≤ M := hrat_le
  have hsum_tail_le : ∑ k ∈ Finset.Ioc 0 (θ r), f k ≤ C + (ε / (2 * M)) * (θ r : ℝ) := by
    rw [hblock_sum]
    gcongr
  have htot : (∑ k ∈ Finset.Ioc 0 n, f k) / (n : ℝ) ^ β < ε := by
    calc (∑ k ∈ Finset.Ioc 0 n, f k) / (n : ℝ) ^ β
        ≤ (C + (ε / (2 * M)) * (θ r : ℝ)) / (n : ℝ) ^ β :=
          div_le_div_of_nonneg_right (hsum_le.trans hsum_tail_le) hn_pow_pos.le
      _ = C / (n : ℝ) ^ β + (ε / (2 * M)) * ((θ r : ℝ) / (n : ℝ) ^ β) := by ring
      _ ≤ C / (n : ℝ) ^ β + (ε / (2 * M)) * M := by gcongr
      _ = C / (n : ℝ) ^ β + ε / 2 := by field_simp
      _ < ε / 2 + ε / 2 := by gcongr
      _ = ε := add_halves ε
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun k _ ↦ hf k) hn_pow_pos.le)]
  exact htot

/-- Upper-ratio criterion for statistical convergence: if `0 < β ≤ 1` and `limsup q_r < ⊤`,
then `S_θ^β ⊆ S` with preservation of limits. -/
theorem IsLacunaryStatConvergentTo.isOrderStatisticallyConvergentTo_one {θ : LacunaryIndexSeq}
    {β : ℝ} {x : ℕ → X} {a : X} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hlim : _root_.Filter.limsup (fun r ↦ (θ.ratio r : EReal)) _root_.Filter.atTop < ⊤)
    (hx : IsLacunaryStatConvergentTo θ β x a) :
    IsOrderStatisticallyConvergentTo 1 x a := by
  rw [limsup_coe_lt_top_iff] at hlim
  obtain ⟨M₀, hevM⟩ := hlim
  have hlim' :
      _root_.Filter.limsup (fun r ↦ (((θ r : ℝ) / (θ (r - 1) : ℝ) ^ (1 : ℝ) : ℝ) : EReal))
        _root_.Filter.atTop < ⊤ := by
    rw [limsup_coe_lt_top_iff]
    refine ⟨M₀, hevM.mp ((eventually_ge_atTop 2).mono fun r hr hMr ↦ ?_)⟩
    rwa [Real.rpow_one, ← θ.ratio_of_two_le hr]
  have hx1 := isLacunaryStatConvergentTo_iff.mp (hx.mono_order hβ0 hβ1)
  rw [isOrderStatisticallyConvergentTo_iff_prefixCardIcc]
  intro ε hε
  classical
  let f : ℕ → ℝ := fun k ↦ if ε ≤ dist (x k) a then 1 else 0
  have hf : ∀ k : ℕ, 0 ≤ f k := fun k ↦ by dsimp [f]; split_ifs <;> norm_num
  have hx_f : Tendsto (fun r : ℕ ↦ (∑ k ∈ θ.block r, f k) / (θ.blockLen r : ℝ))
      atTop (𝓝 0) := by
    refine (hx1 ε hε).congr fun r ↦ ?_
    rw [Real.rpow_one]
    congr 1
    rw [lacunaryCount_eq_card_filter, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f]
    simp only [Set.mem_ofPred_eq]
  have hces := tendsto_cesaro_of_limsup_div_rpow hf one_pos hlim' hx_f
  refine hces.congr fun n ↦ ?_
  congr 1
  rw [Dynamics.prefixCardIcc_eq_card_filter]
  have hIcc : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hIcc, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [f]
  simp only [Set.mem_ofPred_eq]

/-- Upper-ratio criterion for strong summability: if `0 < β ≤ 1` and
`limsup (θ r / θ (r - 1) ^ β) < ⊤`, then `N_θ(p) ⊆ w_p^β` with preservation of limits. -/
theorem IsStrongLacunarySummableTo.isStrongCesaroSummableTo {θ : LacunaryIndexSeq} {p β : ℝ}
    {x : ℕ → X} {a : X} (hβ0 : 0 < β) (_hβ1 : β ≤ 1)
    (hlim :
      _root_.Filter.limsup (fun r ↦ (((θ r : ℝ) / (θ (r - 1) : ℝ) ^ β : ℝ) : EReal))
        _root_.Filter.atTop < ⊤)
    (hx : IsStrongLacunarySummableTo θ p 1 x a) :
    IsStrongCesaroSummableTo p β x a := by
  rw [isStrongLacunarySummableTo_iff] at hx
  rw [isStrongCesaroSummableTo_iff]
  have hx' : Tendsto (fun r : ℕ ↦ (∑ k ∈ θ.block r, dist (x k) a ^ p) / (θ.blockLen r : ℝ))
      atTop (𝓝 0) :=
    hx.congr fun r ↦ by rw [Real.rpow_one]
  exact tendsto_cesaro_of_limsup_div_rpow (fun _ ↦ Real.rpow_nonneg dist_nonneg p) hβ0 hlim hx'

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X]

/-- Agreement of strong Cesàro and strong lacunary limits across distinct exponents `q, p > 0`
under `limsup (θ r / θ (r - 1) ^ β) < ⊤` for `0 < β ≤ 1`. -/
theorem IsStrongCesaroSummableTo.eq_of_isStrongLacunarySummableTo_exponent
    {θ : LacunaryIndexSeq} {q p β : ℝ} {x : ℕ → X} {a b : X}
    (hq : 0 < q) (hp : 0 < p) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hlim :
      _root_.Filter.limsup (fun r ↦ (((θ r : ℝ) / (θ (r - 1) : ℝ) ^ β : ℝ) : EReal))
        _root_.Filter.atTop < ⊤)
    (ha : IsStrongCesaroSummableTo q β x a) (hb : IsStrongLacunarySummableTo θ p β x b) :
    a = b := by
  have hb1 : IsStrongLacunarySummableTo θ p 1 x b := hb.mono_order hβ0 hβ1
  have hb_ces : IsStrongCesaroSummableTo p β x b := hb1.isStrongCesaroSummableTo hβ0 hβ1 hlim
  have ha_stat : IsOrderStatisticallyConvergentTo β x a :=
    ha.isOrderStatisticallyConvergentTo hβ0 le_rfl hq
  have hb_stat : IsOrderStatisticallyConvergentTo β x b :=
    hb_ces.isOrderStatisticallyConvergentTo hβ0 le_rfl hp
  exact ha_stat.unique hβ0 hβ1 hb_stat

/-- Agreement of strong Cesàro and strong lacunary limits under `limsup (θ r / θ (r - 1) ^ β) < ⊤`
for `0 < β ≤ 1` and `0 < p`. -/
theorem IsStrongCesaroSummableTo.eq_of_isStrongLacunarySummableTo
    {θ : LacunaryIndexSeq} {p β : ℝ} {x : ℕ → X} {a b : X} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hp : 0 < p)
    (hlim :
      _root_.Filter.limsup (fun r ↦ (((θ r : ℝ) / (θ (r - 1) : ℝ) ^ β : ℝ) : EReal))
        _root_.Filter.atTop < ⊤)
    (ha : IsStrongCesaroSummableTo p β x a) (hb : IsStrongLacunarySummableTo θ p β x b) :
    a = b :=
  ha.eq_of_isStrongLacunarySummableTo_exponent hp hp hβ0 hβ1 hlim hb

end Metric

end ComparisonCriteria

section DyadicEquivalence

variable {X : Type*} [PseudoMetricSpace X]

private lemma tendsto_cesaro_of_tendsto_dyadic {f : ℕ → ℝ} (hf : ∀ k : ℕ, 0 ≤ f k) {β : ℝ}
    (hβ : 0 < β)
    (hlim : Tendsto
      (fun r : ℕ ↦ (∑ k ∈ LacunaryIndexSeq.dyadic.block r, f k) /
        (LacunaryIndexSeq.dyadic.blockLen r : ℝ) ^ β)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Ioc 0 n, f k) / (n : ℝ) ^ β) atTop (𝓝 0) := by
  let c : ℕ → ℝ := fun r ↦
    (∑ k ∈ LacunaryIndexSeq.dyadic.block r, f k) / (LacunaryIndexSeq.dyadic.blockLen r : ℝ) ^ β
  have hc_nonneg : ∀ r : ℕ, 0 ≤ c r := fun r ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ hf _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let q : ℝ := (2 : ℝ) ^ (-β)
  have hq0 : 0 < q := Real.rpow_pos_of_pos zero_lt_two (-β)
  have hq1 : q < 1 := by
    dsimp only [q]
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hβ)
  have hgeom : Summable (fun m : ℕ ↦ q ^ m) := summable_geometric_of_lt_one hq0.le hq1
  have htsum : ∑' m : ℕ, q ^ m = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq0.le hq1
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp <|
    Metric.tendsto_nhds.mp hlim (η * (1 - q) / 3)
      (by have : 0 < 1 - q := sub_pos.mpr hq1; positivity)
  let R : ℕ := max 2 R₀
  let C : ℝ := c 1 * (2 : ℝ) ^ β + ∑ j ∈ Finset.Icc 2 R, c j
  have hC : 0 ≤ C := add_nonneg
    (mul_nonneg (hc_nonneg 1) (Real.rpow_nonneg zero_le_two β))
    (Finset.sum_nonneg fun j _ ↦ hc_nonneg j)
  have hq_tend : Tendsto (fun m : ℕ ↦ C * q ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul C
  obtain ⟨M, hM⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hq_tend (η / 3) (by positivity))
  let R₁ : ℕ := R + M + 1
  refine eventually_atTop.mpr ⟨LacunaryIndexSeq.dyadic R₁ + 1, fun n hn ↦ ?_⟩
  have hn_gt_R₁ : LacunaryIndexSeq.dyadic R₁ < n := by omega
  have hn_gt_1 : LacunaryIndexSeq.dyadic 1 < n :=
    lt_of_le_of_lt (LacunaryIndexSeq.dyadic.mono (by omega)) hn_gt_R₁
  obtain ⟨r, hr2, hnr⟩ := LacunaryIndexSeq.dyadic.exists_mem_block_of_gt hn_gt_1
  rw [LacunaryIndexSeq.dyadic.mem_block_iff (by omega)] at hnr
  have hRr : R₁ < r :=
    LacunaryIndexSeq.dyadic.strictMono.lt_iff_lt.mp (lt_of_lt_of_le hn_gt_R₁ hnr.2)
  have hR_lt_r : R < r := by omega
  have hr_sub_ge : M ≤ r - R := by omega
  have hpow_n_ge : ((2 ^ (r - 1) : ℕ) : ℝ) ^ β ≤ (n : ℝ) ^ β := by
    have h2n : (2 ^ (r - 1) : ℕ) < n := by
      simpa only [LacunaryIndexSeq.dyadic_apply_pos (by omega : 0 < r - 1)] using hnr.1
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2n.le) hβ.le
  have hpow_2_pos : 0 < ((2 ^ (r - 1) : ℕ) : ℝ) ^ β := Real.rpow_pos_of_pos (by positivity) β
  have hsum_Ioc :
      ∑ k ∈ Finset.Ioc 0 n, f k ≤
        ∑ j ∈ Finset.Icc 1 r, c j * (LacunaryIndexSeq.dyadic.blockLen j : ℝ) ^ β := by
    calc ∑ k ∈ Finset.Ioc 0 n, f k
        ≤ ∑ k ∈ Finset.Ioc 0 (LacunaryIndexSeq.dyadic r), f k :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk ↦ Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hk).1,
              (Finset.mem_Ioc.mp hk).2.trans hnr.2⟩)
            fun k _ _ ↦ hf k
      _ = ∑ j ∈ Finset.Icc 1 r, ∑ k ∈ LacunaryIndexSeq.dyadic.block j, f k :=
          (LacunaryIndexSeq.dyadic.sum_block_eq_sum_Ioc r f).symm
      _ = ∑ j ∈ Finset.Icc 1 r, c j * (LacunaryIndexSeq.dyadic.blockLen j : ℝ) ^ β := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hlen_pos : 0 < (LacunaryIndexSeq.dyadic.blockLen j : ℝ) ^ β :=
            Real.rpow_pos_of_pos (Nat.cast_pos.mpr (LacunaryIndexSeq.dyadic.blockLen_pos hj1)) β
          dsimp only [c]
          exact (div_mul_cancel₀ _ hlen_pos.ne').symm
  have hpow_div : ∀ {j : ℕ}, 1 ≤ j → j ≤ r →
      ((2 ^ (j - 1) : ℕ) : ℝ) ^ β / ((2 ^ (r - 1) : ℕ) : ℝ) ^ β = q ^ (r - j) := by
    intro j hj1 hjr
    have hsplit_pow :
        ((2 ^ (r - 1) : ℕ) : ℝ) = ((2 ^ (j - 1) : ℕ) : ℝ) * ((2 ^ (r - j) : ℕ) : ℝ) := by
      push_cast
      rw [← pow_add, show (j - 1) + (r - j) = r - 1 by omega]
    rw [hsplit_pow, Real.mul_rpow (by positivity) (by positivity)]
    have hne1 : ((2 ^ (j - 1) : ℕ) : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos (by positivity) β).ne'
    have hne2 : ((2 ^ (r - j) : ℕ) : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos (by positivity) β).ne'
    have hinv :
        ((2 ^ (j - 1) : ℕ) : ℝ) ^ β /
          (((2 ^ (j - 1) : ℕ) : ℝ) ^ β * ((2 ^ (r - j) : ℕ) : ℝ) ^ β) =
        (((2 ^ (r - j) : ℕ) : ℝ) ^ β)⁻¹ := by
      field_simp [hne1, hne2]
    rw [hinv]
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two]
    congr 1
    ring
  have hsplit1 :
      (∑ j ∈ Finset.Icc 1 r,
          c j * (LacunaryIndexSeq.dyadic.blockLen j : ℝ) ^ β / ((2 ^ (r - 1) : ℕ) : ℝ) ^ β) =
        c 1 * (2 : ℝ) ^ β * q ^ (r - 1) +
          ∑ j ∈ Finset.Icc 2 r, c j * q ^ (r - j) := by
    have hIcc1 : Finset.Icc 1 r = insert 1 (Finset.Icc 2 r) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 r := by simp
    rw [hIcc1, Finset.sum_insert hnot1]
    have h1 :
        c 1 * (LacunaryIndexSeq.dyadic.blockLen 1 : ℝ) ^ β / ((2 ^ (r - 1) : ℕ) : ℝ) ^ β =
          c 1 * (2 : ℝ) ^ β * q ^ (r - 1) := by
      have hdiv := hpow_div le_rfl (by omega : 1 ≤ r)
      simp only [Nat.sub_self, pow_zero, Nat.cast_one, Real.one_rpow, one_div] at hdiv
      rw [LacunaryIndexSeq.blockLen_dyadic_one, Nat.cast_ofNat]
      calc c 1 * (2 : ℝ) ^ β / ((2 ^ (r - 1) : ℕ) : ℝ) ^ β
          = c 1 * (2 : ℝ) ^ β * (((2 ^ (r - 1) : ℕ) : ℝ) ^ β)⁻¹ := div_eq_mul_inv _ _
        _ = c 1 * (2 : ℝ) ^ β * q ^ (r - 1) := by rw [hdiv]
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjr : j ≤ r := (Finset.mem_Icc.mp hj).2
    rw [LacunaryIndexSeq.blockLen_dyadic_of_two_le hj2, mul_div_assoc, hpow_div (by omega) hjr]
  have hsplit2 :
      (∑ j ∈ Finset.Icc 2 r, c j * q ^ (r - j)) =
        (∑ j ∈ Finset.Icc 2 R, c j * q ^ (r - j)) +
        (∑ j ∈ Finset.Icc (R + 1) r, c j * q ^ (r - j)) := by
    have hIcc2 : Finset.Icc 2 r = Finset.Icc 2 R ∪ Finset.Icc (R + 1) r := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj2 : Disjoint (Finset.Icc 2 R) (Finset.Icc (R + 1) r) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Icc] at hj1 hj2
      omega
    rw [hIcc2, Finset.sum_union hdisj2]
  have hhead :
      c 1 * (2 : ℝ) ^ β * q ^ (r - 1) + ∑ j ∈ Finset.Icc 2 R, c j * q ^ (r - j) ≤
        C * q ^ (r - R) := by
    have h1 : c 1 * (2 : ℝ) ^ β * q ^ (r - 1) ≤ c 1 * (2 : ℝ) ^ β * q ^ (r - R) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le (by omega))
        (mul_nonneg (hc_nonneg 1) (Real.rpow_nonneg zero_le_two β))
    have h2 : ∑ j ∈ Finset.Icc 2 R, c j * q ^ (r - j) ≤
        (∑ j ∈ Finset.Icc 2 R, c j) * q ^ (r - R) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjR : j ≤ R := (Finset.mem_Icc.mp hj).2
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le (by omega))
        (hc_nonneg j)
    calc c 1 * (2 : ℝ) ^ β * q ^ (r - 1) + ∑ j ∈ Finset.Icc 2 R, c j * q ^ (r - j)
        ≤ c 1 * (2 : ℝ) ^ β * q ^ (r - R) + (∑ j ∈ Finset.Icc 2 R, c j) * q ^ (r - R) :=
          add_le_add h1 h2
      _ = C * q ^ (r - R) := by dsimp only [C]; ring
  have hhead_lt : C * q ^ (r - R) < η / 3 := by
    have hdist := hM (r - R) hr_sub_ge
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC (pow_nonneg hq0.le _))] at hdist
  have htail : ∑ j ∈ Finset.Icc (R + 1) r, c j * q ^ (r - j) ≤ η / 3 := by
    have hterm : ∀ j ∈ Finset.Icc (R + 1) r, c j * q ^ (r - j) ≤ (η * (1 - q) / 3) * q ^ (r - j) :=
      fun j hj ↦ by
        have hjR₀ : R₀ ≤ j := le_trans (le_max_right 2 R₀)
          (by have := (Finset.mem_Icc.mp hj).1; omega)
        have hdist := hR₀ j hjR₀
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc_nonneg j)] at hdist
        exact mul_le_mul_of_nonneg_right hdist.le (pow_nonneg hq0.le _)
    have hgeom_sum : ∑ j ∈ Finset.Icc (R + 1) r, q ^ (r - j) ≤ (1 - q)⁻¹ := by
      have hinj : ∀ j₁ ∈ Finset.Icc (R + 1) r, ∀ j₂ ∈ Finset.Icc (R + 1) r,
          r - j₁ = r - j₂ → j₁ = j₂ := fun j₁ hj₁ j₂ hj₂ heq ↦ by
        have h1 := (Finset.mem_Icc.mp hj₁).2
        have h2 := (Finset.mem_Icc.mp hj₂).2
        omega
      rw [← Finset.sum_image (f := fun m : ℕ ↦ q ^ m) hinj]
      exact (hgeom.sum_le_tsum _ fun _ _ ↦ pow_nonneg hq0.le _).trans_eq htsum
    calc ∑ j ∈ Finset.Icc (R + 1) r, c j * q ^ (r - j)
        ≤ ∑ j ∈ Finset.Icc (R + 1) r, (η * (1 - q) / 3) * q ^ (r - j) :=
          Finset.sum_le_sum hterm
      _ = (η * (1 - q) / 3) * ∑ j ∈ Finset.Icc (R + 1) r, q ^ (r - j) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (η * (1 - q) / 3) * (1 - q)⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
      _ = η / 3 := by field_simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hn_gt_1)
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.Icc 1 r, c j * (LacunaryIndexSeq.dyadic.blockLen j : ℝ) ^ β :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc_nonneg j) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hdiv_le :
      (∑ k ∈ Finset.Ioc 0 n, f k) / (n : ℝ) ^ β ≤
        (∑ j ∈ Finset.Icc 1 r, c j * (LacunaryIndexSeq.dyadic.blockLen j : ℝ) ^ β) /
          ((2 ^ (r - 1) : ℕ) : ℝ) ^ β := by
    calc (∑ k ∈ Finset.Ioc 0 n, f k) / (n : ℝ) ^ β
        ≤ (∑ j ∈ Finset.Icc 1 r, c j * (LacunaryIndexSeq.dyadic.blockLen j : ℝ) ^ β) /
            (n : ℝ) ^ β :=
          div_le_div_of_nonneg_right hsum_Ioc (Real.rpow_nonneg hn_pos.le β)
      _ ≤ (∑ j ∈ Finset.Icc 1 r, c j * (LacunaryIndexSeq.dyadic.blockLen j : ℝ) ^ β) /
            ((2 ^ (r - 1) : ℕ) : ℝ) ^ β :=
          div_le_div_of_nonneg_left hsum_nonneg hpow_2_pos hpow_n_ge
  have htot : (∑ k ∈ Finset.Ioc 0 n, f k) / (n : ℝ) ^ β < η := by
    calc (∑ k ∈ Finset.Ioc 0 n, f k) / (n : ℝ) ^ β
        ≤ (∑ j ∈ Finset.Icc 1 r, c j * (LacunaryIndexSeq.dyadic.blockLen j : ℝ) ^ β) /
            ((2 ^ (r - 1) : ℕ) : ℝ) ^ β := hdiv_le
      _ = ∑ j ∈ Finset.Icc 1 r,
            c j * (LacunaryIndexSeq.dyadic.blockLen j : ℝ) ^ β / ((2 ^ (r - 1) : ℕ) : ℝ) ^ β := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
      _ = c 1 * (2 : ℝ) ^ β * q ^ (r - 1) + ∑ j ∈ Finset.Icc 2 r, c j * q ^ (r - j) := hsplit1
      _ = (c 1 * (2 : ℝ) ^ β * q ^ (r - 1) + ∑ j ∈ Finset.Icc 2 R, c j * q ^ (r - j)) +
            ∑ j ∈ Finset.Icc (R + 1) r, c j * q ^ (r - j) := by rw [hsplit2, add_assoc]
      _ ≤ C * q ^ (r - R) + η / 3 := add_le_add hhead htail
      _ < η / 3 + η / 3 := by gcongr
      _ < η := by linarith
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun k _ ↦ hf k) (Real.rpow_nonneg hn_pos.le β))]
  exact htot

/-- Dyadic equivalence for statistical convergence of order `β ∈ (0, 1]`:
`S_{2^r}^β = S^β`. -/
theorem isLacunaryStatConvergentTo_dyadic_iff {β : ℝ} {x : ℕ → X} {a : X}
    (hβ0 : 0 < β) (_hβ1 : β ≤ 1) :
    IsLacunaryStatConvergentTo LacunaryIndexSeq.dyadic β x a ↔
      IsOrderStatisticallyConvergentTo β x a := by
  constructor
  · intro hx
    rw [isLacunaryStatConvergentTo_iff] at hx
    rw [isOrderStatisticallyConvergentTo_iff_prefixCardIcc]
    intro ε hε
    classical
    let f : ℕ → ℝ := fun k ↦ if ε ≤ dist (x k) a then 1 else 0
    have hf : ∀ k : ℕ, 0 ≤ f k := fun k ↦ by dsimp [f]; split_ifs <;> norm_num
    have hlim_dyadic : Tendsto
        (fun r : ℕ ↦ (∑ k ∈ LacunaryIndexSeq.dyadic.block r, f k) /
          (LacunaryIndexSeq.dyadic.blockLen r : ℝ) ^ β)
        atTop (𝓝 0) := by
      refine (hx ε hε).congr fun r ↦ ?_
      congr 1
      rw [lacunaryCount_eq_card_filter, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [f]
      simp only [Set.mem_ofPred_eq]
    have hces := tendsto_cesaro_of_tendsto_dyadic hf hβ0 hlim_dyadic
    refine hces.congr fun n ↦ ?_
    congr 1
    rw [Dynamics.prefixCardIcc_eq_card_filter]
    have hIcc : Finset.Icc 1 n = Finset.Ioc 0 n := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [hIcc, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f]
    simp only [Set.mem_ofPred_eq]
  · intro hx
    have hlim : (1 : EReal) <
        _root_.Filter.liminf (fun r ↦ (LacunaryIndexSeq.dyadic.ratio r : EReal))
          _root_.Filter.atTop := by
      rw [← EReal.coe_one, liminf_coe_gt_iff]
      refine ⟨1, one_pos, (eventually_ge_atTop 2).mono fun r hr ↦ ?_⟩
      rw [LacunaryIndexSeq.ratio_dyadic_of_two_le hr]
      norm_num
    exact hx.isLacunaryStatConvergentTo hβ0 hlim

/-- Dyadic equivalence for strong summability of order `β ∈ (0, 1]` (`0 < p`):
`N_{2^r}^β(p) = w_p^β`. -/
theorem isStrongLacunarySummableTo_dyadic_iff {p β : ℝ} {x : ℕ → X} {a : X}
    (hβ0 : 0 < β) (_hβ1 : β ≤ 1) (_hp : 0 < p) :
    IsStrongLacunarySummableTo LacunaryIndexSeq.dyadic p β x a ↔
      IsStrongCesaroSummableTo p β x a := by
  constructor
  · intro hx
    rw [isStrongLacunarySummableTo_iff] at hx
    rw [isStrongCesaroSummableTo_iff]
    exact tendsto_cesaro_of_tendsto_dyadic (fun _ ↦ Real.rpow_nonneg dist_nonneg p) hβ0 hx
  · intro hx
    have hlim : (1 : EReal) <
        _root_.Filter.liminf (fun r ↦ (LacunaryIndexSeq.dyadic.ratio r : EReal))
          _root_.Filter.atTop := by
      rw [← EReal.coe_one, liminf_coe_gt_iff]
      refine ⟨1, one_pos, (eventually_ge_atTop 2).mono fun r hr ↦ ?_⟩
      rw [LacunaryIndexSeq.ratio_dyadic_of_two_le hr]
      norm_num
    exact hx.isStrongLacunarySummableTo hβ0 hlim

end DyadicEquivalence

section BoundaryImpossibility

/-- For `0 < β < 1`, the ratio `(θ.blockLen r) ^ β / θ r` cannot have strictly positive
`liminf`. -/
theorem not_liminf_blockLen_rpow_div_pos_of_lt_one (θ : LacunaryIndexSeq) {β : ℝ}
    (_hβ0 : 0 < β) (hβ1 : β < 1) :
    ¬ ((0 : EReal) <
      _root_.Filter.liminf (fun r ↦ (((θ.blockLen r : ℝ) ^ β / (θ r : ℝ) : ℝ) : EReal))
        _root_.Filter.atTop) := by
  intro hpos
  rw [liminf_coe_pos_iff] at hpos
  obtain ⟨c, hc, hev⟩ := hpos
  have hneg : Tendsto (fun r : ℕ ↦ (θ.blockLen r : ℝ) ^ (-(1 - β))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hβ1)).comp θ.tendsto_blockLen_real
  have hle : ∀ᶠ r in atTop, c ≤ (θ.blockLen r : ℝ) ^ (-(1 - β)) := by
    filter_upwards [eventually_ge_atTop 1, hev] with r hr hcr
    have hlen : (0 : ℝ) < (θ.blockLen r : ℝ) := Nat.cast_pos.mpr (θ.blockLen_pos hr)
    have hθr : (θ.blockLen r : ℝ) ≤ (θ r : ℝ) := by exact_mod_cast θ.blockLen_le r
    have hpow_eq : (θ.blockLen r : ℝ) ^ β / (θ.blockLen r : ℝ) =
        (θ.blockLen r : ℝ) ^ (-(1 - β)) := by
      calc (θ.blockLen r : ℝ) ^ β / (θ.blockLen r : ℝ)
          = (θ.blockLen r : ℝ) ^ β / (θ.blockLen r : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (θ.blockLen r : ℝ) ^ (β - 1) := (Real.rpow_sub hlen β 1).symm
        _ = (θ.blockLen r : ℝ) ^ (-(1 - β)) := by congr 1; ring
    calc c ≤ (θ.blockLen r : ℝ) ^ β / (θ r : ℝ) := hcr
      _ ≤ (θ.blockLen r : ℝ) ^ β / (θ.blockLen r : ℝ) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hlen.le β) hlen hθr
      _ = (θ.blockLen r : ℝ) ^ (-(1 - β)) := hpow_eq
  have hc0 : c ≤ 0 := ge_of_tendsto hneg hle
  linarith

/-- For `0 < β < 1`, the ratio `θ r / θ (r - 1) ^ β` diverges to `+∞`, so its `limsup` cannot
be `< ⊤`. -/
theorem not_limsup_div_rpow_lt_top_of_lt_one (θ : LacunaryIndexSeq) {β : ℝ}
    (_hβ0 : 0 < β) (hβ1 : β < 1) :
    ¬ (_root_.Filter.limsup (fun r ↦ (((θ r : ℝ) / (θ (r - 1) : ℝ) ^ β : ℝ) : EReal))
        _root_.Filter.atTop < ⊤) := by
  intro hlt
  rw [limsup_coe_lt_top_iff] at hlt
  obtain ⟨M, hev⟩ := hlt
  have hsub_top : Tendsto (fun r : ℕ ↦ (θ (r - 1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (θ.tendsto_atTop.comp (tendsto_sub_atTop_nat 1))
  have hpow_top : Tendsto (fun r : ℕ ↦ (θ (r - 1) : ℝ) ^ (1 - β)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hβ1)).comp hsub_top
  have hle : ∀ᶠ r in atTop, (θ (r - 1) : ℝ) ^ (1 - β) ≤ M := by
    filter_upwards [eventually_ge_atTop 2, hev] with r hr hMr
    have hprev : (0 : ℝ) < (θ (r - 1) : ℝ) := Nat.cast_pos.mpr (θ.pos_of_pos (by omega))
    have hθ_le : (θ (r - 1) : ℝ) ≤ (θ r : ℝ) :=
      Nat.cast_le.mpr (θ.mono (Nat.sub_le r 1))
    have hpow_eq : (θ (r - 1) : ℝ) ^ (1 - β) = (θ (r - 1) : ℝ) / (θ (r - 1) : ℝ) ^ β := by
      rw [Real.rpow_sub hprev, Real.rpow_one]
    calc (θ (r - 1) : ℝ) ^ (1 - β)
        = (θ (r - 1) : ℝ) / (θ (r - 1) : ℝ) ^ β := hpow_eq
      _ ≤ (θ r : ℝ) / (θ (r - 1) : ℝ) ^ β :=
          div_le_div_of_nonneg_right hθ_le (Real.rpow_nonneg hprev.le β)
      _ ≤ M := hMr
  obtain ⟨r, h1, h2⟩ := (hle.and (hpow_top.eventually (eventually_gt_atTop M))).exists
  exact not_lt_of_ge h1 h2

/-- For `β ≠ 1`, the ratio `θ.blockLen r / (θ.blockLen r) ^ β` cannot converge to `1`. -/
theorem not_tendsto_blockLen_div_rpow_one_of_ne_one (θ : LacunaryIndexSeq) {β : ℝ}
    (hβ : β ≠ 1) :
    ¬ _root_.Filter.Tendsto (fun r ↦ (θ.blockLen r : ℝ) / (θ.blockLen r : ℝ) ^ β)
      _root_.Filter.atTop (𝓝 1) := by
  intro hlim
  rcases lt_or_gt_of_ne hβ with hlt | hgt
  · have htop : Tendsto (fun r ↦ (θ.blockLen r : ℝ) ^ (1 - β)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hlt)).comp θ.tendsto_blockLen_real
    have hcongr : Tendsto (fun r ↦ (θ.blockLen r : ℝ) / (θ.blockLen r : ℝ) ^ β) atTop atTop := by
      refine htop.congr' ((eventually_ge_atTop 1).mono fun r hr ↦ ?_)
      have hlen : (0 : ℝ) < (θ.blockLen r : ℝ) := Nat.cast_pos.mpr (θ.blockLen_pos hr)
      rw [Real.rpow_sub hlen, Real.rpow_one]
    exact not_tendsto_nhds_of_tendsto_atTop hcongr 1 hlim
  · have hzero : Tendsto (fun r ↦ (θ.blockLen r : ℝ) ^ (-(β - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hgt)).comp θ.tendsto_blockLen_real
    have hcongr : Tendsto (fun r ↦ (θ.blockLen r : ℝ) / (θ.blockLen r : ℝ) ^ β) atTop (𝓝 0) := by
      refine hzero.congr' ((eventually_ge_atTop 1).mono fun r hr ↦ ?_)
      have hlen : (0 : ℝ) < (θ.blockLen r : ℝ) := Nat.cast_pos.mpr (θ.blockLen_pos hr)
      calc (θ.blockLen r : ℝ) ^ (-(β - 1))
          = (θ.blockLen r : ℝ) ^ ((1 : ℝ) - β) := by congr 1; ring
        _ = (θ.blockLen r : ℝ) / (θ.blockLen r : ℝ) ^ β := by
          rw [Real.rpow_sub hlen, Real.rpow_one]
    exact zero_ne_one (tendsto_nhds_unique hcongr hlim)

end BoundaryImpossibility

section ModulusTheorems

private lemma min_rpow_le_rpow_of_Icc {u p h H : ℝ} (hu : 0 ≤ u) (hh : 0 < h)
    (hp1 : h ≤ p) (hp2 : p ≤ H) :
    min (u ^ h) (u ^ H) ≤ u ^ p ∧ u ^ p ≤ max (u ^ h) (u ^ H) := by
  have hp0 : 0 < p := hh.trans_le hp1
  have hH0 : 0 < H := hp0.trans_le hp2
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [hh.ne', hH0.ne', hp0.ne']
  · rcases le_total 1 u with hu1 | hu1
    · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_le hu1 hp1),
        (Real.rpow_le_rpow_of_exponent_le hu1 hp2).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 hp2),
        (Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 hp1).trans (le_max_left _ _)⟩

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Bounded-exponent Nakano modulus summability implies lacunary statistical convergence:
for `0 < β ≤ γ` and `0 < h ≤ p k ≤ H`, `w_p^β(θ, f) ⊆ S_θ^γ` with the same limit. -/
theorem IsModulusLacunarySummableTo.isLacunaryStatConvergentTo {θ : LacunaryIndexSeq}
    {f : ModulusFun} {p : ℕ → ℝ} {β γ h H : ℝ} {x : ℕ → X} {a : X}
    (_hβ : 0 < β) (hβγ : β ≤ γ) (hh : 0 < h) (hp : ∀ k : ℕ, h ≤ p k ∧ p k ≤ H)
    (hx : IsModulusLacunarySummableTo θ f p β x a) :
    IsLacunaryStatConvergentTo θ γ x a := by
  rw [isModulusLacunarySummableTo_iff] at hx
  rw [isLacunaryStatConvergentTo_iff]
  intro ε hε
  have hfε : 0 < f ε := f.pos_of_pos hε
  let c : ℝ := min (f ε ^ h) (f ε ^ H)
  have hc : 0 < c := lt_min (Real.rpow_pos_of_pos hfε h) (Real.rpow_pos_of_pos hfε H)
  have hlim : Tendsto (fun r : ℕ ↦ (1 / c) *
      ((∑ k ∈ θ.block r, f (dist (x k) a) ^ p k) / (θ.blockLen r : ℝ) ^ β)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hx.const_mul (1 / c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ by positivity)
    ((eventually_ge_atTop 1).mono fun r hr ↦ ?_)
  classical
  have hlen1 : (1 : ℝ) ≤ (θ.blockLen r : ℝ) := by exact_mod_cast θ.blockLen_pos hr
  have hpow_pos : 0 < (θ.blockLen r : ℝ) ^ β := Real.rpow_pos_of_pos (by linarith) β
  have hcheb :
      (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) * c ≤
        ∑ k ∈ θ.block r, f (dist (x k) a) ^ p k := by
    rw [lacunaryCount_eq_card_filter]
    calc (((θ.block r).filter (· ∈ {k : ℕ | ε ≤ dist (x k) a})).card : ℝ) * c
        = ∑ _ ∈ (θ.block r).filter (· ∈ {k : ℕ | ε ≤ dist (x k) a}), c := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ (θ.block r).filter (· ∈ {k : ℕ | ε ≤ dist (x k) a}),
            f (dist (x k) a) ^ p k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hmem := (Finset.mem_filter.mp hk).2
          rw [Set.mem_ofPred_eq] at hmem
          have hc_le : c ≤ f ε ^ p k :=
            (min_rpow_le_rpow_of_Icc hfε.le hh (hp k).1 (hp k).2).1
          have hmono : f ε ≤ f (dist (x k) a) := f.mono hε.le hmem
          have hp0 : 0 ≤ p k := (hh.trans_le (hp k).1).le
          exact hc_le.trans (Real.rpow_le_rpow hfε.le hmono hp0)
      _ ≤ ∑ k ∈ θ.block r, f (dist (x k) a) ^ p k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun k _ _ ↦ Real.rpow_nonneg (f.nonneg dist_nonneg) _
  have hdiv2 :
      (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) / (θ.blockLen r : ℝ) ^ β ≤
        (1 / c) * ((∑ k ∈ θ.block r, f (dist (x k) a) ^ p k) / (θ.blockLen r : ℝ) ^ β) := by
    rw [one_div, inv_mul_eq_div, div_div, div_le_div_iff₀ hpow_pos (mul_pos hpow_pos hc)]
    calc (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) * ((θ.blockLen r : ℝ) ^ β * c)
        = ((lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) * c) * (θ.blockLen r : ℝ) ^ β := by
          ring
      _ ≤ (∑ k ∈ θ.block r, f (dist (x k) a) ^ p k) * (θ.blockLen r : ℝ) ^ β :=
          mul_le_mul_of_nonneg_right hcheb hpow_pos.le
  exact (lacunary_density_ratio_mono θ _ hβγ hr).trans hdiv2

/-- Reverse Nakano modulus inclusion: for bounded `f`, bounded positive exponents
`0 < h ≤ p k ≤ H`, and `h_r / h_r^β → 1`, `S_θ^β ⊆ w_p^β(θ, f)` with the same limit. -/
theorem IsLacunaryStatConvergentTo.isModulusLacunarySummableTo {θ : LacunaryIndexSeq}
    {f : ModulusFun} {p : ℕ → ℝ} {β h H K : ℝ} {x : ℕ → X} {a : X}
    (hh : 0 < h) (hp : ∀ k : ℕ, h ≤ p k ∧ p k ≤ H) (hf : ∀ t : ℝ, 0 ≤ t → f t ≤ K)
    (hθ : _root_.Filter.Tendsto (fun r ↦ (θ.blockLen r : ℝ) / (θ.blockLen r : ℝ) ^ β)
      _root_.Filter.atTop (𝓝 1))
    (hx : IsLacunaryStatConvergentTo θ β x a) :
    IsModulusLacunarySummableTo θ f p β x a := by
  have hK : 0 < K := lt_of_lt_of_le (f.pos_of_pos one_pos) (hf 1 zero_le_one)
  let M : ℝ := max (K ^ h) (K ^ H)
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hK h) (le_max_left _ _)
  rw [isLacunaryStatConvergentTo_iff] at hx
  rw [isModulusLacunarySummableTo_iff, Metric.tendsto_nhds]
  intro η hη
  let δ₀ : ℝ := min 1 ((η / 3) ^ (1 / h))
  have hδ₀ : 0 < δ₀ := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨ε₀, hε₀, hfε⟩ := Metric.tendsto_nhdsWithin_nhds.mp f.tendsto_zero_nhdsGT δ₀ hδ₀
  let ε : ℝ := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  have hfε_mem : f ε < δ₀ := by
    have hmem := hfε hε (by rw [Real.dist_eq, sub_zero, abs_of_pos hε]; dsimp only [ε]; linarith)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (f.pos_of_pos hε)] at hmem
  have hfε_lt1 : f ε < 1 := hfε_mem.trans_le (min_le_left _ _)
  have hfε_pow : f ε ^ h < η / 3 := by
    have hlt : f ε < (η / 3) ^ (1 / h) := hfε_mem.trans_le (min_le_right _ _)
    have hpow : f ε ^ h < ((η / 3) ^ (1 / h)) ^ h :=
      Real.rpow_lt_rpow (f.nonneg hε.le) hlt hh
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hh.ne', Real.rpow_one] at hpow
  have hlim_stat := Metric.tendsto_nhds.mp (hx ε hε) (η / (3 * M)) (by positivity)
  have hlim_ratio := Metric.tendsto_nhds.mp hθ 1 one_pos
  filter_upwards [eventually_ge_atTop 1, hlim_stat, hlim_ratio] with r hr hstat hrat
  classical
  have hlen : (0 : ℝ) < (θ.blockLen r : ℝ) := Nat.cast_pos.mpr (θ.blockLen_pos hr)
  have hpow_len : 0 < (θ.blockLen r : ℝ) ^ β := Real.rpow_pos_of_pos hlen β
  have hsplit :
      ∑ k ∈ θ.block r, f (dist (x k) a) ^ p k =
        (∑ k ∈ (θ.block r).filter (fun k ↦ ε ≤ dist (x k) a), f (dist (x k) a) ^ p k) +
        (∑ k ∈ (θ.block r).filter (fun k ↦ ¬ (ε ≤ dist (x k) a)), f (dist (x k) a) ^ p k) :=
    (Finset.sum_filter_add_sum_filter_not (θ.block r) (fun k ↦ ε ≤ dist (x k) a) _).symm
  have hsum1 :
      ∑ k ∈ (θ.block r).filter (fun k ↦ ε ≤ dist (x k) a), f (dist (x k) a) ^ p k ≤
        (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) * M := by
    rw [lacunaryCount_eq_card_filter]
    calc ∑ k ∈ (θ.block r).filter (fun k ↦ ε ≤ dist (x k) a), f (dist (x k) a) ^ p k
        ≤ ∑ _ ∈ (θ.block r).filter (fun k ↦ ε ≤ dist (x k) a), M := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hp0 : 0 ≤ p k := (hh.trans_le (hp k).1).le
          have hleK : f (dist (x k) a) ^ p k ≤ K ^ p k :=
            Real.rpow_le_rpow (f.nonneg dist_nonneg) (hf _ dist_nonneg) hp0
          exact hleK.trans (min_rpow_le_rpow_of_Icc hK.le hh (hp k).1 (hp k).2).2
      _ = (((θ.block r).filter (· ∈ {k : ℕ | ε ≤ dist (x k) a})).card : ℝ) * M := by
          rw [Finset.sum_const, nsmul_eq_mul]
          rfl
  have hsum2 :
      ∑ k ∈ (θ.block r).filter (fun k ↦ ¬ (ε ≤ dist (x k) a)), f (dist (x k) a) ^ p k ≤
        (θ.blockLen r : ℝ) * (η / 3) := by
    calc ∑ k ∈ (θ.block r).filter (fun k ↦ ¬ (ε ≤ dist (x k) a)), f (dist (x k) a) ^ p k
        ≤ ∑ _ ∈ (θ.block r).filter (fun k ↦ ¬ (ε ≤ dist (x k) a)), (η / 3) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hnot := (Finset.mem_filter.mp hk).2
          rw [not_le] at hnot
          have hp0 : 0 ≤ p k := (hh.trans_le (hp k).1).le
          have hf_le : f (dist (x k) a) ^ p k ≤ f ε ^ p k :=
            Real.rpow_le_rpow (f.nonneg dist_nonneg) (f.mono dist_nonneg hnot.le) hp0
          have hpow_le : f ε ^ p k ≤ f ε ^ h :=
            Real.rpow_le_rpow_of_exponent_ge (f.pos_of_pos hε) hfε_lt1.le (hp k).1
          exact (hf_le.trans hpow_le).trans hfε_pow.le
      _ ≤ ∑ _ ∈ θ.block r, (η / 3) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = (θ.blockLen r : ℝ) * (η / 3) := by
          rw [Finset.sum_const, nsmul_eq_mul, θ.card_block r]
  have hstat_lt :
      M * ((lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) / (θ.blockLen r : ℝ) ^ β) <
        η / 3 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hstat
    calc M * ((lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) / (θ.blockLen r : ℝ) ^ β)
        < M * (η / (3 * M)) := mul_lt_mul_of_pos_left hstat hM
      _ = η / 3 := by field_simp
  have hrat_lt : (θ.blockLen r : ℝ) / (θ.blockLen r : ℝ) ^ β < 2 := by
    rw [Real.dist_eq, abs_lt] at hrat
    linarith
  have htot :
      (∑ k ∈ θ.block r, f (dist (x k) a) ^ p k) / (θ.blockLen r : ℝ) ^ β < η := by
    calc (∑ k ∈ θ.block r, f (dist (x k) a) ^ p k) / (θ.blockLen r : ℝ) ^ β
        ≤ ((lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) * M +
            (θ.blockLen r : ℝ) * (η / 3)) / (θ.blockLen r : ℝ) ^ β :=
          div_le_div_of_nonneg_right (hsplit ▸ add_le_add hsum1 hsum2) hpow_len.le
      _ = M * ((lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) / (θ.blockLen r : ℝ) ^ β) +
            ((θ.blockLen r : ℝ) / (θ.blockLen r : ℝ) ^ β) * (η / 3) := by ring
      _ < η / 3 + 2 * (η / 3) :=
          add_lt_add hstat_lt (mul_lt_mul_of_pos_right hrat_lt (by positivity))
      _ = η := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (f.nonneg dist_nonneg) _)
      hpow_len.le)]
  exact htot

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X]

/-- Limit uniqueness for bounded-exponent Nakano modulus summability (`0 < β ≤ 1`,
`0 < h ≤ p k ≤ H`). -/
theorem IsModulusLacunarySummableTo.unique_of_bounded {θ : LacunaryIndexSeq} {f : ModulusFun}
    {p : ℕ → ℝ} {β h H : ℝ} {x : ℕ → X} {a b : X} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hh : 0 < h) (hp : ∀ k : ℕ, h ≤ p k ∧ p k ≤ H)
    (ha : IsModulusLacunarySummableTo θ f p β x a)
    (hb : IsModulusLacunarySummableTo θ f p β x b) :
    a = b :=
  (ha.isLacunaryStatConvergentTo hβ0 le_rfl hh hp).unique hβ0 hβ1
    (hb.isLacunaryStatConvergentTo hβ0 le_rfl hh hp)

/-- Limit uniqueness for Nakano modulus summability when `p k > 0` for all `k` and
`p k → s > 0` (`0 < β ≤ 1`). -/
theorem IsModulusLacunarySummableTo.unique_of_tendsto_pos {θ : LacunaryIndexSeq} {f : ModulusFun}
    {p : ℕ → ℝ} {β s : ℝ} {x : ℕ → X} {a b : X} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hp_pos : ∀ k : ℕ, 0 < p k) (hp_lim : _root_.Filter.Tendsto p _root_.Filter.atTop (𝓝 s))
    (hs : 0 < s)
    (ha : IsModulusLacunarySummableTo θ f p β x a)
    (hb : IsModulusLacunarySummableTo θ f p β x b) :
    a = b := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hp_lim (s / 2) (half_pos hs))
  let S := Finset.range (N + 1)
  have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  let h : ℝ := min (s / 2) (S.inf' hS p)
  let H : ℝ := max (s + s / 2) (S.sup' hS p)
  have hh : 0 < h := lt_min (half_pos hs) <|
    (Finset.lt_inf'_iff hS).mpr fun k _ ↦ hp_pos k
  have hp_bdd : ∀ k : ℕ, h ≤ p k ∧ p k ≤ H := fun k ↦ by
    rcases lt_or_ge k (N + 1) with hk | hk
    · have hkS : k ∈ S := Finset.mem_range.mpr hk
      exact ⟨(min_le_right _ _).trans (Finset.inf'_le p hkS),
        (Finset.le_sup' p hkS).trans (le_max_right _ _)⟩
    · have hkN : N ≤ k := by omega
      have hdist := abs_lt.mp (by simpa only [Real.dist_eq] using hN k hkN)
      exact ⟨(min_le_left _ _).trans (by linarith), (by linarith : p k ≤ s + s / 2).trans
        (le_max_left _ _)⟩
  exact ha.unique_of_bounded hβ0 hβ1 hh hp_bdd hb

end Metric

end ModulusTheorems

end Filter

end PaperLib
