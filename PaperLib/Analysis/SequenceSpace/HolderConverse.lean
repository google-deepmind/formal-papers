/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.PNat.Basic

import PaperLib.Analysis.SpecificLimits.AbelDini
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Nat.Nth
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin

/-!
# Landau's Converse to Hölder's Inequality and the Discrete Hardy–Hilbert Inequality

This module establishes Landau's converse to Hölder's inequality for $\ell^p(\iota, \mathbb{K})$
spaces over an arbitrary index type $\iota$ and scalar field $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$, yielding the $\beta$-dual identification $(\ell^q)^\beta = \ell^p$ for Hölder
conjugate exponents $p, q \in (1, \infty)$ without functional-analytic duality black boxes (via
the Abel–Dini theorem from `PaperLib.Analysis.SpecificLimits.AbelDini`). It then proves the
sharp discrete Hardy–Hilbert inequality with optimal constant $\pi / \sin(\pi / p)$ on
$\ell^p(\mathbb{N}_+, \mathbb{K}) \times \ell^q(\mathbb{N}_+, \mathbb{K})$, strict inequality for
nonzero vectors, sharpness of the constant $\pi / \sin(\pi / p)$, and a concrete witness at
$p = q = 2$.

## Main declarations

* **Landau's converse to Hölder's inequality and $\ell^p$ $\beta$-duals**:
  `SequenceSpace.memℓp_of_forall_summable_mul`,
  `SequenceSpace.memℓp_of_forall_summable_norm_mul`,
  `SequenceSpace.memℓp_iff_forall_summable_mul`,
  `SequenceSpace.mem_betaDual_lp_iff`, `SequenceSpace.betaDual_lp_eq`.
* **Hilbert-kernel partial row bounds**:
  `SequenceSpace.summable_pnat_rpow_div_add_mul`,
  `SequenceSpace.tsum_pnat_rpow_div_add_mul_lt`.
* **Discrete Hardy–Hilbert inequality and sharpness**:
  `SequenceSpace.summable_hardyHilbert`, `SequenceSpace.tsum_hardyHilbert_le`,
  `SequenceSpace.tsum_hardyHilbert_lt`, `SequenceSpace.norm_tsum_hardyHilbert_le`,
  `SequenceSpace.tsum_hardyHilbert_constant_sharp`, `SequenceSpace.tsum_hardyHilbert_witness_two`.

## References

* Melvyn B. Nathanson, *Landau's converse to H\" older's inequality*, arXiv:2404.00843 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped ENNReal BigOperators ComplexConjugate

namespace SequenceSpace

/-! ### Section 1: Landau's converse to Hölder's inequality and `ℓ^p` β-duals -/

section LandauConverse

private lemma exists_finset_disjoint_sum_ge_one {ι 𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {p : ℝ} (hp : 0 < p) {x : ι → 𝕜} (hx : ¬ Summable fun i : ι ↦ ‖x i‖ ^ p) (S : Finset ι) :
    ∃ F : Finset ι, (∀ i ∈ F, i ∉ S ∧ x i ≠ 0) ∧ 1 ≤ ∑ i ∈ F, ‖x i‖ ^ p := by
  classical
  by_contra! hlt
  apply hx
  refine summable_of_sum_le (c := ∑ i ∈ S, ‖x i‖ ^ p + 1) (fun _ ↦ by positivity) fun T ↦ ?_
  let T₁ : Finset ι := T.filter (· ∈ S)
  let T₂ : Finset ι := T.filter fun i ↦ i ∉ S ∧ x i ≠ 0
  have hsum_eq :
      ∑ i ∈ T, ‖x i‖ ^ p = ∑ i ∈ T₁, ‖x i‖ ^ p + ∑ i ∈ T₂, ‖x i‖ ^ p := by
    rw [← Finset.sum_union]
    · refine (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)) fun i hiT hiU ↦ ?_).symm
      simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and, not_not] at hiU
      have hxi : x i = 0 := hiU.2 hiT (hiU.1 hiT)
      simp [hxi, hp.ne']
    · rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      exact (Finset.mem_filter.mp hi₂).2.1 (Finset.mem_filter.mp hi₁).2
  have hT₁ : ∑ i ∈ T₁, ‖x i‖ ^ p ≤ ∑ i ∈ S, ‖x i‖ ^ p :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
      fun _ _ _ ↦ by positivity
  have hT₂ : ∑ i ∈ T₂, ‖x i‖ ^ p ≤ 1 :=
    (hlt T₂ fun _ hi ↦ (Finset.mem_filter.mp hi).2).le
  exact hsum_eq.trans_le (add_le_add hT₁ hT₂)

private lemma exists_nat_emb_not_summable_of_not_summable {ι 𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {p : ℝ} (hp : 0 < p) {x : ι → 𝕜} (hx : ¬ Summable fun i : ι ↦ ‖x i‖ ^ p) :
    ∃ e : ℕ ↪ ι, (∀ n : ℕ, x (e n) ≠ 0) ∧ ¬ Summable fun n : ℕ ↦ ‖x (e n)‖ ^ p := by
  classical
  let step (S : Finset ι) : Finset ι :=
    Classical.choose (exists_finset_disjoint_sum_ge_one hp hx S)
  have hstep (S : Finset ι) :
      (∀ i ∈ step S, i ∉ S ∧ x i ≠ 0) ∧ 1 ≤ ∑ i ∈ step S, ‖x i‖ ^ p :=
    Classical.choose_spec (exists_finset_disjoint_sum_ge_one hp hx S)
  let U : ℕ → Finset ι := Nat.rec ∅ fun _ s ↦ s ∪ step s
  let F : ℕ → Finset ι := fun k ↦ step (U k)
  have hU_mono : Monotone U := monotone_nat_of_le_succ fun k ↦ Finset.subset_union_left
  have hF_subset_U (k : ℕ) : F k ⊆ U (k + 1) := Finset.subset_union_right
  have hF_disjoint {j k : ℕ} (hjk : j ≠ k) : Disjoint (F j) (F k) := by
    wlog hlt : j < k generalizing j k
    · exact (this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
    rw [Finset.disjoint_left]
    intro i hij hik
    have hiU : i ∈ U k := hU_mono (Nat.succ_le_of_lt hlt) (hF_subset_U j hij)
    exact (hstep (U k)).1 i hik |>.1 hiU
  have hF_nonempty (k : ℕ) : (F k).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h1 := (hstep (U k)).2
    simp only [F, hempty, Finset.sum_empty] at h1
    linarith
  let S : Set ι := ⋃ k : ℕ, (F k : Set ι)
  have hS_countable : Countable S :=
    (Set.countable_iUnion fun k ↦ (F k).countable_toSet).to_subtype
  let injS : ℕ → S := fun k ↦
    ⟨(hF_nonempty k).choose, Set.mem_iUnion.mpr ⟨k, (hF_nonempty k).choose_spec⟩⟩
  have hinjS : Function.Injective injS := by
    intro j k hjk
    by_contra hne
    have heq : (hF_nonempty j).choose = (hF_nonempty k).choose := congrArg Subtype.val hjk
    have hmem1 : (hF_nonempty j).choose ∈ F j := (hF_nonempty j).choose_spec
    have hmem2 : (hF_nonempty j).choose ∈ F k := heq ▸ (hF_nonempty k).choose_spec
    exact Finset.disjoint_left.mp (hF_disjoint hne) hmem1 hmem2
  have hS_infinite : Infinite S := Infinite.of_injective injS hinjS
  obtain ⟨φ, hφ⟩ := exists_injective_nat S
  have hrange_inf : (Set.range φ).Infinite := (Set.infinite_range_iff hφ).mpr hS_infinite
  let ψ : ℕ → ℕ := Nat.nth (· ∈ Set.range φ)
  have hψ_inj : Function.Injective ψ := Nat.nth_injective hrange_inf
  have hψ_mem (n : ℕ) : ψ n ∈ Set.range φ := Nat.nth_mem_of_infinite hrange_inf n
  let u (n : ℕ) : S := Classical.choose (Set.mem_range.mp (hψ_mem n))
  have hu_spec (n : ℕ) : φ (u n) = ψ n := Classical.choose_spec (Set.mem_range.mp (hψ_mem n))
  have hu_inj : Function.Injective u := fun m n hmn ↦
    hψ_inj (by rw [← hu_spec m, ← hu_spec n, hmn])
  let e : ℕ ↪ ι := ⟨fun n ↦ (u n).val, fun _ _ h ↦ hu_inj (Subtype.ext h)⟩
  have he_surj (s : S) : ∃ n : ℕ, e n = s.val := by
    have hψ_range : Set.range ψ = Set.range φ := Nat.range_nth_of_infinite hrange_inf
    have hmem : φ s ∈ Set.range ψ := by rw [hψ_range]; exact Set.mem_range_self s
    obtain ⟨n, hn⟩ := hmem
    refine ⟨n, congrArg Subtype.val (hφ ?_)⟩
    rw [hu_spec n, hn]
  refine ⟨e, fun n ↦ ?_, fun hsum ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (u n).property
    exact ((hstep (U k)).1 (e n) hk).2
  · obtain ⟨N, hN⟩ := exists_nat_gt (∑' n : ℕ, ‖x (e n)‖ ^ p)
    let G (k : ℕ) : Finset ℕ := (F k).preimage e e.injective.injOn
    have hG_image (k : ℕ) : (G k).image e = F k := by
      refine (Finset.image_preimage e (F k) e.injective.injOn).trans ?_
      rw [Finset.filter_true_of_mem]
      intro i hi
      obtain ⟨n, hn⟩ := he_surj ⟨i, Set.mem_iUnion.mpr ⟨k, hi⟩⟩
      exact ⟨n, hn⟩
    have hG_disjoint : (Finset.range N : Set ℕ).PairwiseDisjoint G := by
      intro j _ k _ hjk
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hnj hnk
      exact Finset.disjoint_left.mp (hF_disjoint hjk)
        (Finset.mem_preimage.mp hnj) (Finset.mem_preimage.mp hnk)
    have hsum_ge : (N : ℝ) ≤ ∑ n ∈ (Finset.range N).biUnion G, ‖x (e n)‖ ^ p := by
      rw [Finset.sum_biUnion hG_disjoint]
      calc (N : ℝ) = ∑ _ ∈ Finset.range N, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.range N, ∑ i ∈ F k, ‖x i‖ ^ p :=
          Finset.sum_le_sum fun k _ ↦ (hstep (U k)).2
        _ = ∑ k ∈ Finset.range N, ∑ n ∈ G k, ‖x (e n)‖ ^ p := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← hG_image k, Finset.sum_image (fun a _ b _ hab ↦ e.injective hab)]
    have hsum_le :
        ∑ n ∈ (Finset.range N).biUnion G, ‖x (e n)‖ ^ p ≤ ∑' n : ℕ, ‖x (e n)‖ ^ p :=
      hsum.sum_le_tsum _ fun _ _ ↦ by positivity
    linarith

/-- **Landau's converse to Hölder's inequality**: if `p` and `q` are Hölder conjugate exponents
and `x : ι → 𝕜` yields a summable product `∑' i, x i * y i` for every `y ∈ ℓ^q(ι, 𝕜)`, then
`x ∈ ℓ^p(ι, 𝕜)`. -/
theorem memℓp_of_forall_summable_mul {ι 𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    (hpq : p.HolderConjugate q) {x : ι → 𝕜}
    (hx : ∀ y : lp (fun _ : ι ↦ 𝕜) (ENNReal.ofReal q), Summable fun i ↦ x i * y i) :
    Memℓp x (ENNReal.ofReal p) := by
  classical
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hpq.nonneg
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hpq.symm.nonneg
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by rw [hp_toReal]; exact hpq.pos
  have hq_pos : 0 < (ENNReal.ofReal q).toReal := by rw [hq_toReal]; exact hpq.symm.pos
  rw [memℓp_gen_iff hp_pos, hp_toReal]
  by_contra hnot
  obtain ⟨e, he_ne, he_nsum⟩ := exists_nat_emb_not_summable_of_not_summable hpq.pos hnot
  let a : ℕ → ℝ := fun n ↦ ‖x (e n)‖ ^ p
  have ha_pos (n : ℕ) : 0 < a n := Real.rpow_pos_of_pos (norm_pos_iff.mpr (he_ne n)) p
  have ha_nonneg (n : ℕ) : 0 ≤ a n := (ha_pos n).le
  let s : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), a k
  have hs_pos (n : ℕ) : 0 < s n :=
    lt_of_lt_of_le (ha_pos n) (Finset.single_le_sum (fun k _ ↦ ha_nonneg k)
      (Finset.mem_range.mpr (Nat.lt_succ_self n)))
  let z : ℕ → ℝ := fun n ↦ (a n) ^ (1 / q) / s n
  have hz_nonneg (n : ℕ) : 0 ≤ z n :=
    div_nonneg (Real.rpow_nonneg (ha_nonneg n) _) (hs_pos n).le
  have hz_rpow (n : ℕ) : (z n) ^ q = a n / (s n) ^ q := by
    dsimp only [z]
    rw [Real.div_rpow (Real.rpow_nonneg (ha_nonneg n) _) (hs_pos n).le,
      ← Real.rpow_mul (ha_nonneg n), one_div_mul_cancel hpq.symm.ne_zero, Real.rpow_one]
  have hz_summable : Summable fun n : ℕ ↦ (z n) ^ q := by
    simp_rw [hz_rpow]
    exact Real.summable_div_sum_range_succ_rpow_of_one_lt ha_nonneg he_nsum hpq.symm.lt
  let yFun : ι → 𝕜 :=
    Function.extend e (fun n ↦ ((z n : ℝ) : 𝕜) * (conj (x (e n)) / (‖x (e n)‖ : 𝕜))) 0
  have hyFun_apply (n : ℕ) :
      yFun (e n) = ((z n : ℝ) : 𝕜) * (conj (x (e n)) / (‖x (e n)‖ : 𝕜)) :=
    e.injective.extend_apply _ _ n
  have hyFun_not_range {i : ι} (hi : i ∉ Set.range e) : yFun i = 0 :=
    Function.extend_apply' _ _ _ hi
  have hy_norm_rpow (i : ι) :
      ‖yFun i‖ ^ q = Function.extend e (fun n ↦ (z n) ^ q) 0 i := by
    by_cases hi : i ∈ Set.range e
    · obtain ⟨n, rfl⟩ := hi
      rw [hyFun_apply n, e.injective.extend_apply]
      have hphase_norm : ‖conj (x (e n)) / (‖x (e n)‖ : 𝕜)‖ = 1 := by
        have hpos : 0 < ‖x (e n)‖ := norm_pos_iff.mpr (he_ne n)
        rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_pos hpos, div_self hpos.ne']
      rw [norm_mul, hphase_norm, mul_one, RCLike.norm_of_nonneg (hz_nonneg n)]
    · rw [hyFun_not_range hi, Function.extend_apply' _ _ _ hi, norm_zero,
        Real.zero_rpow hpq.symm.ne_zero, Pi.zero_apply]
  have hy_mem : Memℓp yFun (ENNReal.ofReal q) := by
    rw [memℓp_gen_iff hq_pos, hq_toReal]
    simp_rw [hy_norm_rpow]
    exact (summable_extend_zero e.injective).mpr hz_summable
  let y : lp (fun _ : ι ↦ 𝕜) (ENNReal.ofReal q) := ⟨yFun, hy_mem⟩
  have hxy_sum : Summable fun n : ℕ ↦ x (e n) * y (e n) :=
    (hx y).comp_injective e.injective
  have hre_sum : Summable fun n : ℕ ↦ RCLike.re (x (e n) * y (e n)) :=
    hxy_sum.map (RCLike.reCLM : StrongDual ℝ 𝕜) RCLike.reCLM.continuous
  have hterm (n : ℕ) : RCLike.re (x (e n) * y (e n)) = a n / s n := by
    change RCLike.re (x (e n) * yFun (e n)) = a n / s n
    have hnorm_ne : (‖x (e n)‖ : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (he_ne n))
    have hmul_conj : x (e n) * (conj (x (e n)) / (‖x (e n)‖ : 𝕜)) = (‖x (e n)‖ : 𝕜) := by
      rw [mul_div_assoc', RCLike.mul_conj]
      field_simp [hnorm_ne]
    have hxz : x (e n) * yFun (e n) = ((z n * ‖x (e n)‖ : ℝ) : 𝕜) := by
      rw [hyFun_apply n, mul_left_comm, hmul_conj, RCLike.ofReal_mul]
    rw [hxz, RCLike.ofReal_re]
    have hnorm_pos : 0 < ‖x (e n)‖ := norm_pos_iff.mpr (he_ne n)
    have hprod : ‖x (e n)‖ * (a n) ^ (1 / q) = a n := by
      dsimp only [a]
      rw [← Real.rpow_mul hnorm_pos.le, mul_one_div, hpq.div_conj_eq_sub_one,
        ← Real.rpow_one_add' hnorm_pos.le (by linarith [hpq.lt]), add_sub_cancel]
    calc z n * ‖x (e n)‖ = (‖x (e n)‖ * (a n) ^ (1 / q)) / s n := by
          dsimp only [z]; ring
      _ = a n / s n := by rw [hprod]
  simp_rw [hterm] at hre_sum
  exact Real.not_summable_div_sum_range_succ ha_nonneg he_nsum hre_sum

/-- Normed variant of Landau's converse to Hölder's inequality: if `∑' i, ‖x i * y i‖`
converges for every `y ∈ ℓ^q(ι, 𝕜)`, then `x ∈ ℓ^p(ι, 𝕜)`. -/
theorem memℓp_of_forall_summable_norm_mul {ι 𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    (hpq : p.HolderConjugate q) {x : ι → 𝕜}
    (hx : ∀ y : lp (fun _ : ι ↦ 𝕜) (ENNReal.ofReal q), Summable fun i ↦ ‖x i * y i‖) :
    Memℓp x (ENNReal.ofReal p) :=
  memℓp_of_forall_summable_mul hpq fun y ↦ (hx y).of_norm

/-- Characterization of `ℓ^p(ι, 𝕜)` via summability of products against `ℓ^q(ι, 𝕜)` for Hölder
conjugate exponents `p, q`. -/
theorem memℓp_iff_forall_summable_mul {ι 𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    (hpq : p.HolderConjugate q) (x : ι → 𝕜) :
    Memℓp x (ENNReal.ofReal p) ↔
      ∀ y : lp (fun _ : ι ↦ 𝕜) (ENNReal.ofReal q), Summable fun i ↦ x i * y i := by
  refine ⟨fun hx y ↦ ?_, memℓp_of_forall_summable_mul hpq⟩
  have hpq' : (ENNReal.ofReal p).toReal.HolderConjugate (ENNReal.ofReal q).toReal := by
    simpa only [ENNReal.toReal_ofReal hpq.nonneg, ENNReal.toReal_ofReal hpq.symm.nonneg] using hpq
  have hnorm : Summable fun i ↦ ‖x i * y i‖ := by
    simpa only [norm_mul, lp.coe_mk] using lp.summable_mul hpq' ⟨x, hx⟩ y
  exact hnorm.of_norm

/-- The $\beta$-dual of $\ell^q(\mathbb{N}, \mathbb{K})$ is $\ell^p(\mathbb{N}, \mathbb{K})$
for Hölder conjugate exponents `p, q`. -/
theorem mem_betaDual_lp_iff {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ} (hpq : p.HolderConjugate q)
    (a : ℕ → 𝕜) :
    a ∈ betaDual {x : ℕ → 𝕜 | Memℓp x (ENNReal.ofReal q)} ↔ Memℓp a (ENNReal.ofReal p) := by
  constructor
  · intro ha
    refine memℓp_of_forall_summable_norm_mul hpq fun y ↦ ?_
    let y' : ℕ → 𝕜 := fun k ↦ (‖y k‖ : 𝕜) * (conj (a k) / (‖a k‖ : 𝕜))
    have hy'_norm (k : ℕ) : ‖y' k‖ ≤ ‖y k‖ := by
      dsimp only [y']
      rw [norm_mul, RCLike.norm_of_nonneg (norm_nonneg _)]
      have hphase : ‖conj (a k) / (‖a k‖ : 𝕜)‖ ≤ 1 := by
        simpa only [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_norm] using
          div_self_le_one ‖a k‖
      exact mul_le_of_le_one_right (norm_nonneg _) hphase
    have hy'_mem : y' ∈ {x : ℕ → 𝕜 | Memℓp x (ENNReal.ofReal q)} :=
      (lp.memℓp y).mono' hy'_norm
    have hcs := mem_betaDual_iff.mp ha y' hy'_mem
    obtain ⟨L, hL⟩ := (memCSSeq_def _).mp hcs
    have hterm (k : ℕ) : a k * y' k = ((‖a k‖ * ‖y k‖ : ℝ) : 𝕜) := by
      dsimp only [y']
      have hmul : a k * (conj (a k) / (‖a k‖ : 𝕜)) = (‖a k‖ : 𝕜) := by
        rw [mul_div_assoc', RCLike.mul_conj]
        rcases eq_or_ne (‖a k‖ : 𝕜) 0 with h0 | hne
        · have ha0 : a k = 0 := by simpa only [RCLike.ofReal_eq_zero, norm_eq_zero] using h0
          simp [ha0]
        · field_simp [hne]
      calc a k * ((‖y k‖ : 𝕜) * (conj (a k) / (‖a k‖ : 𝕜))) =
            (a k * (conj (a k) / (‖a k‖ : 𝕜))) * (‖y k‖ : 𝕜) := by ring
        _ = (‖a k‖ : 𝕜) * (‖y k‖ : 𝕜) := by rw [hmul]
        _ = ((‖a k‖ * ‖y k‖ : ℝ) : 𝕜) := by rw [RCLike.ofReal_mul]
    have hL_re : Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1), ‖a k‖ * ‖y k‖) atTop
        (𝓝 (RCLike.re L)) := by
      have hre := (RCLike.reCLM : StrongDual ℝ 𝕜).continuous.tendsto L |>.comp hL
      refine hre.congr fun N ↦ ?_
      change RCLike.re (∑ k ∈ Finset.range (N + 1), a k * y' k) = _
      simp_rw [hterm, ← RCLike.ofReal_sum, RCLike.ofReal_re]
    have hmono : Monotone fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), ‖a k‖ * ‖y k‖ :=
      fun m n hmn ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.add_le_add_right hmn 1)) fun _ _ _ ↦ by positivity
    have hle_all (N : ℕ) : ∑ k ∈ Finset.range N, ‖a k‖ * ‖y k‖ ≤ RCLike.re L := by
      have h1 : ∑ k ∈ Finset.range N, ‖a k‖ * ‖y k‖ ≤
          ∑ k ∈ Finset.range (N + 1), ‖a k‖ * ‖y k‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
          fun _ _ _ ↦ by positivity
      exact h1.trans (hmono.ge_of_tendsto hL_re N)
    simpa only [norm_mul] using summable_of_sum_range_le (fun _ ↦ by positivity) hle_all
  · intro ha
    refine mem_betaDual_iff.2 fun x hx ↦ ?_
    have hpq' : (ENNReal.ofReal p).toReal.HolderConjugate (ENNReal.ofReal q).toReal := by
      simpa only [ENNReal.toReal_ofReal hpq.nonneg, ENNReal.toReal_ofReal hpq.symm.nonneg] using
        hpq
    have hsum : Summable fun k ↦ ‖a k‖ * ‖x k‖ :=
      lp.summable_mul hpq' ⟨a, ha⟩ ⟨x, hx⟩
    exact ((memL1Seq_def _).2 (by simpa only [norm_mul] using hsum)).memCSSeq

/-- Set-equality form of $(\ell^q(\mathbb{N}, \mathbb{K}))^\beta = \ell^p(\mathbb{N}, \mathbb{K})$
for Hölder conjugate exponents `p, q`. -/
theorem betaDual_lp_eq (𝕜 : Type*) [RCLike 𝕜] {p q : ℝ} (hpq : p.HolderConjugate q) :
    betaDual {x : ℕ → 𝕜 | Memℓp x (ENNReal.ofReal q)} = {a : ℕ → 𝕜 | Memℓp a (ENNReal.ofReal p)} :=
  Set.ext (mem_betaDual_lp_iff hpq)

end LandauConverse

/-! ### Section 2: Hilbert-kernel row sums and discrete Hardy–Hilbert inequality -/

section HardyHilbert

private lemma pnat_coe_pos (n : ℕ+) : (0 : ℝ) < (n : ℝ) :=
  Nat.cast_pos.mpr n.pos

private lemma pnat_one_le_coe (n : ℕ+) : (1 : ℝ) ≤ (n : ℝ) := by
  exact_mod_cast (Nat.succ_le_of_lt n.pos : 1 ≤ (n : ℕ))

private lemma fact_one_le_ofReal {p : ℝ} (hp : 1 ≤ p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩

private lemma kernel_integrableOn_Ioi (m : ℕ+) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ (m : ℝ) ^ s / (((m : ℝ) + x) * x ^ s))
      (Set.Ioi (0 : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := pnat_coe_pos m
  have h1 : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ ((1 - s) - 1) / (x + (m : ℝ)))
      (Set.Ioi (0 : ℝ)) :=
    TauCeti.integrableOn_rpow_div_add (1 - s) (m : ℝ) (by linarith) (by linarith) hm_pos
  refine MeasureTheory.IntegrableOn.congr_fun (h1.const_mul ((m : ℝ) ^ s))
    (fun x hx ↦ ?_) measurableSet_Ioi
  have hx_pos : (0 : ℝ) < x := hx
  rw [show (1 - s) - 1 = -s by ring, Real.rpow_neg hx_pos.le]
  field_simp [(Real.rpow_pos_of_pos hx_pos s).ne', (add_pos hm_pos hx_pos).ne']
  rw [add_comm x (m : ℝ)]

private lemma kernel_integral_Ioi (m : ℕ+) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (∫ x in Set.Ioi (0 : ℝ), (m : ℝ) ^ s / (((m : ℝ) + x) * x ^ s)) =
      Real.pi / Real.sin (Real.pi * s) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := pnat_coe_pos m
  let g : ℝ → ℝ := fun x ↦ x ^ ((1 - s) - 1) / (x + (m : ℝ))
  have heq : Set.EqOn (fun x : ℝ ↦ (m : ℝ) ^ s / (((m : ℝ) + x) * x ^ s))
      (fun x : ℝ ↦ (m : ℝ) ^ s * g x) (Set.Ioi 0) := fun x hx ↦ by
    have hx_pos : (0 : ℝ) < x := hx
    dsimp only [g]
    rw [show (1 - s) - 1 = -s by ring, Real.rpow_neg hx_pos.le]
    field_simp [(Real.rpow_pos_of_pos hx_pos s).ne', (add_pos hm_pos hx_pos).ne']
    rw [add_comm x (m : ℝ)]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq,
    MeasureTheory.integral_const_mul,
    TauCeti.integral_rpow_div_add (1 - s) (m : ℝ) (by linarith) (by linarith) hm_pos,
    show (1 - s) - 1 = -s by ring, ← mul_assoc, ← Real.rpow_add hm_pos, add_neg_cancel,
    Real.rpow_zero, one_mul, show Real.pi * (1 - s) = Real.pi - Real.pi * s by ring,
    Real.sin_pi_sub]

private lemma kernel_strictAntiOn_Ioi (m : ℕ+) {s : ℝ} (hs0 : 0 < s) :
    StrictAntiOn (fun x : ℝ ↦ (m : ℝ) ^ s / (((m : ℝ) + x) * x ^ s)) (Set.Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hm_pos : (0 : ℝ) < (m : ℝ) := pnat_coe_pos m
  have hx_pos : 0 < x := hx
  have hy_pos : 0 < y := hy
  have hden1 : ((m : ℝ) + x) * x ^ s < ((m : ℝ) + y) * y ^ s := by
    have h1 : (m : ℝ) + x < (m : ℝ) + y := by linarith
    have h2 : x ^ s ≤ y ^ s := Real.rpow_le_rpow hx_pos.le hxy.le hs0.le
    calc ((m : ℝ) + x) * x ^ s < ((m : ℝ) + y) * x ^ s :=
          mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hx_pos s)
      _ ≤ ((m : ℝ) + y) * y ^ s :=
          mul_le_mul_of_nonneg_left h2 (add_pos hm_pos hy_pos).le
  exact div_lt_div_of_pos_left (Real.rpow_pos_of_pos hm_pos s)
    (mul_pos (add_pos hm_pos hx_pos) (Real.rpow_pos_of_pos hx_pos s)) hden1

private lemma kernel_summable_nat (m : ℕ+) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Summable fun k : ℕ ↦ (m : ℝ) ^ s / (((m : ℝ) + (k : ℝ)) * (k : ℝ) ^ s) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := pnat_coe_pos m
  have hint : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (m : ℝ) ^ s / (((m : ℝ) + x) * x ^ s)) (Set.Ioi ((1 : ℕ) : ℝ)) := by
    rw [Nat.cast_one]
    exact (kernel_integrableOn_Ioi m hs0 hs1).mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hanti :
      AntitoneOn (fun x : ℝ ↦ (m : ℝ) ^ s / (((m : ℝ) + x) * x ^ s)) (Set.Ici ((1 : ℕ) : ℝ)) := by
    rw [Nat.cast_one]
    exact (kernel_strictAntiOn_Ioi m hs0).antitoneOn.mono (Set.Ici_subset_Ioi.mpr zero_lt_one)
  refine hanti.summable_of_integrableOn_Ioi hint fun t ht ↦ ?_
  rw [Nat.cast_one] at ht
  have ht0 : (0 : ℝ) ≤ t := (zero_lt_one.trans ht).le
  exact div_nonneg (Real.rpow_nonneg hm_pos.le s)
    (mul_nonneg (add_nonneg hm_pos.le ht0) (Real.rpow_nonneg ht0 s))

/-- For every `m : ℕ+` and `0 < s < 1`, the Hilbert-kernel row series
`n ↦ m ^ s / ((m + n) * n ^ s)` is summable over `n : ℕ+`. -/
theorem summable_pnat_rpow_div_add_mul (m : ℕ+) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Summable fun n : ℕ+ ↦ (m : ℝ) ^ s / (((m : ℝ) + (n : ℝ)) * (n : ℝ) ^ s) := by
  have hnat := (summable_nat_add_iff 1).mpr (kernel_summable_nat m hs0 hs1)
  refine (Equiv.pnatEquivNat.symm.summable_iff).mp ?_
  simpa only [Function.comp_def, Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, Nat.cast_succ]
    using hnat

/-- For every `m : ℕ+` and `0 < s < 1`, the Hilbert-kernel row sum satisfies the strict bound
`∑' n : ℕ+, m ^ s / ((m + n) * n ^ s) < π / sin (π * s)`. -/
theorem tsum_pnat_rpow_div_add_mul_lt (m : ℕ+) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (∑' n : ℕ+, (m : ℝ) ^ s / (((m : ℝ) + (n : ℝ)) * (n : ℝ) ^ s)) <
      Real.pi / Real.sin (Real.pi * s) := by
  let f : ℝ → ℝ := fun x ↦ (m : ℝ) ^ s / (((m : ℝ) + x) * x ^ s)
  have hm_pos : (0 : ℝ) < (m : ℝ) := pnat_coe_pos m
  have hf_int : MeasureTheory.IntegrableOn f (Set.Ioi (0 : ℝ)) :=
    kernel_integrableOn_Ioi m hs0 hs1
  have hf_strict : StrictAntiOn f (Set.Ioi (0 : ℝ)) := kernel_strictAntiOn_Ioi m hs0
  have hf_anti1 : AntitoneOn f (Set.Ici ((1 : ℕ) : ℝ)) := by
    rw [Nat.cast_one]
    exact hf_strict.antitoneOn.mono (Set.Ici_subset_Ioi.mpr zero_lt_one)
  have hf_sum_nat : Summable fun k : ℕ ↦ f (k : ℝ) := kernel_summable_nat m hs0 hs1
  have htsum_eq : ∑' n : ℕ+, f (n : ℝ) = f 1 + ∑' k : ℕ, f ((k + 1 + 1 : ℕ) : ℝ) := by
    rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    have hshift : Summable fun k : ℕ ↦ f ((k + 1 : ℕ) : ℝ) :=
      (summable_nat_add_iff 1).mpr hf_sum_nat
    have hleft :
        ∑' k : ℕ, f (((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ) : ℝ) =
          ∑' k : ℕ, f ((k + 1 : ℕ) : ℝ) := by
      refine tsum_congr fun k ↦ ?_
      simp [Equiv.pnatEquivNat_symm_apply]
    change ∑' k : ℕ, f (((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ) : ℝ) = _
    rw [hleft, hshift.tsum_eq_zero_add]
    simp only [zero_add, Nat.cast_one, Nat.cast_add]
  have htail_le : ∑' k : ℕ, f ((k + 1 + 1 : ℕ) : ℝ) ≤ ∫ x in Set.Ioi (1 : ℝ), f x := by
    have hint1 : MeasureTheory.IntegrableOn f (Set.Ioi ((1 : ℕ) : ℝ)) := by
      rw [Nat.cast_one]
      exact hf_int.mono_set (Set.Ioi_subset_Ioi zero_le_one)
    have h := hf_anti1.tsum_comp_add_le_integral 1 hint1 fun t ht ↦ by
      rw [Nat.cast_one] at ht
      have ht0 : (0 : ℝ) ≤ t := (zero_lt_one.trans ht).le
      exact div_nonneg (Real.rpow_nonneg hm_pos.le s)
        (mul_nonneg (add_nonneg hm_pos.le ht0) (Real.rpow_nonneg ht0 s))
    simpa only [Nat.cast_one] using h
  have hhead_lt : f 1 < ∫ x in Set.Ioc (0 : ℝ) 1, f x := by
    have h0h : IntervalIntegrable f MeasureTheory.volume 0 (1 / 2) :=
      intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num) |>.mpr
        (hf_int.mono_set Set.Ioc_subset_Ioi_self)
    have hh1 : IntervalIntegrable f MeasureTheory.volume (1 / 2) 1 :=
      intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num) |>.mpr
        (hf_int.mono_set (fun x hx ↦ lt_trans (by norm_num) hx.1))
    have hleft : (1 / 2 : ℝ) * f (1 / 2) ≤ ∫ x in (0 : ℝ)..(1 / 2), f x := by
      have hc_int :
          MeasureTheory.IntegrableOn (fun _ : ℝ ↦ f (1 / 2)) (Set.Ioc (0 : ℝ) (1 / 2)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp intervalIntegrable_const
      have h := MeasureTheory.setIntegral_mono_on hc_int (hf_int.mono_set Set.Ioc_subset_Ioi_self)
        measurableSet_Ioc fun x hx ↦ hf_strict.antitoneOn hx.1 (by norm_num) hx.2
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
      exact h
    have hright : (1 / 2 : ℝ) * f 1 ≤ ∫ x in (1 / 2 : ℝ)..1, f x := by
      have hc_int :
          MeasureTheory.IntegrableOn (fun _ : ℝ ↦ f 1) (Set.Ioc (1 / 2 : ℝ) 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp intervalIntegrable_const
      have h := MeasureTheory.setIntegral_mono_on hc_int
        (hf_int.mono_set fun x hx ↦ lt_trans (by norm_num) hx.1)
        measurableSet_Ioc fun x hx ↦
          hf_strict.antitoneOn (lt_trans (by norm_num) hx.1) (by norm_num) hx.2
      rw [← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
        ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
        intervalIntegral.integral_const, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        smul_eq_mul] at h
      exact h
    have hsplit : (∫ x in (0 : ℝ)..(1 / 2), f x) + ∫ x in (1 / 2 : ℝ)..1, f x =
        ∫ x in Set.Ioc (0 : ℝ) 1, f x := by
      rw [intervalIntegral.integral_add_adjacent_intervals h0h hh1,
        intervalIntegral.integral_of_le zero_le_one]
    have hlt_mid : f 1 < f (1 / 2) := hf_strict (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hunion :
      (∫ x in Set.Ioc (0 : ℝ) 1, f x) + ∫ x in Set.Ioi (1 : ℝ), f x =
        ∫ x in Set.Ioi (0 : ℝ), f x := by
    rw [← MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hf_int.mono_set Set.Ioc_subset_Ioi_self)
        (hf_int.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
      Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  calc ∑' n : ℕ+, f (n : ℝ) = f 1 + ∑' k : ℕ, f ((k + 1 + 1 : ℕ) : ℝ) := htsum_eq
    _ < (∫ x in Set.Ioc (0 : ℝ) 1, f x) + ∫ x in Set.Ioi (1 : ℝ), f x :=
      add_lt_add_of_lt_of_le hhead_lt htail_le
    _ = ∫ x in Set.Ioi (0 : ℝ), f x := hunion
    _ = Real.pi / Real.sin (Real.pi * s) := kernel_integral_Ioi m hs0 hs1

private lemma sin_pi_div_conj {p q : ℝ} (hpq : p.HolderConjugate q) :
    Real.sin (Real.pi / q) = Real.sin (Real.pi / p) := by
  have hpiq : Real.pi / q = Real.pi - Real.pi / p := by
    calc Real.pi / q = Real.pi * q⁻¹ := div_eq_mul_inv _ _
      _ = Real.pi * (1 - p⁻¹) := by rw [← hpq.one_sub_inv]
      _ = Real.pi - Real.pi / p := by ring
  rw [hpiq, Real.sin_pi_sub]

private lemma sin_pi_div_pos {p q : ℝ} (hpq : p.HolderConjugate q) :
    0 < Real.sin (Real.pi / p) := by
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hpq.pos) ?_
  exact div_lt_self Real.pi_pos hpq.lt

private noncomputable def hardyHilbertLeft {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    (a : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p)) (mn : ℕ+ × ℕ+) : ℝ :=
  (‖a mn.1‖ / ((mn.1 : ℝ) + (mn.2 : ℝ)) ^ (1 / p)) * ((mn.1 : ℝ) / (mn.2 : ℝ)) ^ (1 / (p * q))

private noncomputable def hardyHilbertRight {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    (b : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal q)) (mn : ℕ+ × ℕ+) : ℝ :=
  (‖b mn.2‖ / ((mn.1 : ℝ) + (mn.2 : ℝ)) ^ (1 / q)) * ((mn.2 : ℝ) / (mn.1 : ℝ)) ^ (1 / (p * q))

private lemma hardyHilbertLeft_nonneg {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    (a : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p)) (mn : ℕ+ × ℕ+) :
    0 ≤ hardyHilbertLeft (p := p) (q := q) a mn := by
  dsimp only [hardyHilbertLeft]
  have hmn : 0 ≤ ((mn.1 : ℝ) + (mn.2 : ℝ)) ^ (1 / p) :=
    Real.rpow_nonneg (add_pos (pnat_coe_pos _) (pnat_coe_pos _)).le _
  have hrat : 0 ≤ ((mn.1 : ℝ) / (mn.2 : ℝ)) ^ (1 / (p * q)) :=
    Real.rpow_nonneg (div_nonneg (pnat_coe_pos _).le (pnat_coe_pos _).le) _
  exact mul_nonneg (div_nonneg (norm_nonneg _) hmn) hrat

private lemma hardyHilbertRight_nonneg {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    (b : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal q)) (mn : ℕ+ × ℕ+) :
    0 ≤ hardyHilbertRight (p := p) (q := q) b mn := by
  dsimp only [hardyHilbertRight]
  have hmn : 0 ≤ ((mn.1 : ℝ) + (mn.2 : ℝ)) ^ (1 / q) :=
    Real.rpow_nonneg (add_pos (pnat_coe_pos _) (pnat_coe_pos _)).le _
  have hrat : 0 ≤ ((mn.2 : ℝ) / (mn.1 : ℝ)) ^ (1 / (p * q)) :=
    Real.rpow_nonneg (div_nonneg (pnat_coe_pos _).le (pnat_coe_pos _).le) _
  exact mul_nonneg (div_nonneg (norm_nonneg _) hmn) hrat

private lemma hardyHilbertLeft_mul_right {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    (hpq : p.HolderConjugate q) (a : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p))
    (b : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal q)) (mn : ℕ+ × ℕ+) :
    hardyHilbertLeft (p := p) (q := q) a mn * hardyHilbertRight (p := p) (q := q) b mn =
      ‖a mn.1‖ * ‖b mn.2‖ / ((mn.1 : ℝ) + (mn.2 : ℝ)) := by
  have hm : (0 : ℝ) < (mn.1 : ℝ) := pnat_coe_pos mn.1
  have hn : (0 : ℝ) < (mn.2 : ℝ) := pnat_coe_pos mn.2
  have hmn : (0 : ℝ) < (mn.1 : ℝ) + (mn.2 : ℝ) := add_pos hm hn
  have hratio :
      ((mn.1 : ℝ) / (mn.2 : ℝ)) ^ (1 / (p * q)) * ((mn.2 : ℝ) / (mn.1 : ℝ)) ^ (1 / (p * q)) =
        1 := by
    rw [← Real.mul_rpow (div_nonneg hm.le hn.le) (div_nonneg hn.le hm.le),
      show ((mn.1 : ℝ) / (mn.2 : ℝ)) * ((mn.2 : ℝ) / (mn.1 : ℝ)) = 1 by
        field_simp [hm.ne', hn.ne'], Real.one_rpow]
  have hsum_pow :
      ((mn.1 : ℝ) + (mn.2 : ℝ)) ^ (1 / p) * ((mn.1 : ℝ) + (mn.2 : ℝ)) ^ (1 / q) =
        (mn.1 : ℝ) + (mn.2 : ℝ) := by
    rw [← Real.rpow_add hmn, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
  dsimp only [hardyHilbertLeft, hardyHilbertRight]
  calc (‖a mn.1‖ / ((mn.1 : ℝ) + (mn.2 : ℝ)) ^ (1 / p)) *
          ((mn.1 : ℝ) / (mn.2 : ℝ)) ^ (1 / (p * q)) *
          ((‖b mn.2‖ / ((mn.1 : ℝ) + (mn.2 : ℝ)) ^ (1 / q)) *
            ((mn.2 : ℝ) / (mn.1 : ℝ)) ^ (1 / (p * q)))
      = (‖a mn.1‖ * ‖b mn.2‖ /
          (((mn.1 : ℝ) + (mn.2 : ℝ)) ^ (1 / p) * ((mn.1 : ℝ) + (mn.2 : ℝ)) ^ (1 / q))) *
          (((mn.1 : ℝ) / (mn.2 : ℝ)) ^ (1 / (p * q)) *
            ((mn.2 : ℝ) / (mn.1 : ℝ)) ^ (1 / (p * q))) := by ring
    _ = ‖a mn.1‖ * ‖b mn.2‖ / ((mn.1 : ℝ) + (mn.2 : ℝ)) := by rw [hratio, mul_one, hsum_pow]

private lemma hardyHilbertLeft_rpow_eq {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    (hpq : p.HolderConjugate q) (a : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p)) (m n : ℕ+) :
    (hardyHilbertLeft (p := p) (q := q) a (m, n)) ^ p =
      ‖a m‖ ^ p * ((m : ℝ) ^ (1 / q) / (((m : ℝ) + (n : ℝ)) * (n : ℝ) ^ (1 / q))) := by
  have hm : (0 : ℝ) < (m : ℝ) := pnat_coe_pos m
  have hn : (0 : ℝ) < (n : ℝ) := pnat_coe_pos n
  have hmn : (0 : ℝ) < (m : ℝ) + (n : ℝ) := add_pos hm hn
  dsimp only [hardyHilbertLeft]
  rw [Real.mul_rpow (div_nonneg (norm_nonneg _) (Real.rpow_nonneg hmn.le _))
      (Real.rpow_nonneg (div_nonneg hm.le hn.le) _),
    Real.div_rpow (norm_nonneg _) (Real.rpow_nonneg hmn.le _),
    ← Real.rpow_mul hmn.le, one_div_mul_cancel hpq.ne_zero, Real.rpow_one,
    ← Real.rpow_mul (div_nonneg hm.le hn.le),
    show 1 / (p * q) * p = 1 / q by field_simp [hpq.ne_zero, hpq.symm.ne_zero],
    Real.div_rpow hm.le hn.le]
  field_simp [hmn.ne', (Real.rpow_pos_of_pos hn _).ne']

private lemma hardyHilbertRight_rpow_eq {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    (hpq : p.HolderConjugate q) (b : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal q)) (m n : ℕ+) :
    (hardyHilbertRight (p := p) (q := q) b (m, n)) ^ q =
      ‖b n‖ ^ q * ((n : ℝ) ^ (1 / p) / (((n : ℝ) + (m : ℝ)) * (m : ℝ) ^ (1 / p))) := by
  have hm : (0 : ℝ) < (m : ℝ) := pnat_coe_pos m
  have hn : (0 : ℝ) < (n : ℝ) := pnat_coe_pos n
  have hmn : (0 : ℝ) < (m : ℝ) + (n : ℝ) := add_pos hm hn
  dsimp only [hardyHilbertRight]
  rw [Real.mul_rpow (div_nonneg (norm_nonneg _) (Real.rpow_nonneg hmn.le _))
      (Real.rpow_nonneg (div_nonneg hn.le hm.le) _),
    Real.div_rpow (norm_nonneg _) (Real.rpow_nonneg hmn.le _),
    ← Real.rpow_mul hmn.le, one_div_mul_cancel hpq.symm.ne_zero, Real.rpow_one,
    ← Real.rpow_mul (div_nonneg hn.le hm.le),
    show 1 / (p * q) * q = 1 / p by field_simp [hpq.ne_zero, hpq.symm.ne_zero],
    Real.div_rpow hn.le hm.le, add_comm (m : ℝ) (n : ℝ)]
  field_simp [(add_pos hn hm).ne', (Real.rpow_pos_of_pos hm _).ne']

private lemma summable_hardyHilbertLeft_rpow {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    (hpq : p.HolderConjugate q) (a : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p)) :
    Summable (fun mn : ℕ+ × ℕ+ ↦ (hardyHilbertLeft (p := p) (q := q) a mn) ^ p) ∧
      (∑' mn : ℕ+ × ℕ+, (hardyHilbertLeft (p := p) (q := q) a mn) ^ p) ≤
        (Real.pi / Real.sin (Real.pi / p)) * ‖a‖ ^ p ∧
      (a ≠ 0 →
        (∑' mn : ℕ+ × ℕ+, (hardyHilbertLeft (p := p) (q := q) a mn) ^ p) <
          (Real.pi / Real.sin (Real.pi / p)) * ‖a‖ ^ p) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hpq.lt.le
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hpq.nonneg]; exact hpq.pos
  have ha_sum : Summable fun m : ℕ+ ↦ ‖a m‖ ^ p := by
    simpa only [ENNReal.toReal_ofReal hpq.nonneg] using (lp.memℓp a).summable hp_pos
  have ha_norm : ‖a‖ ^ p = ∑' m : ℕ+, ‖a m‖ ^ p := by
    simpa only [ENNReal.toReal_ofReal hpq.nonneg] using lp.norm_rpow_eq_tsum hp_pos a
  have hq0 : 0 < 1 / q := one_div_pos.mpr hpq.symm.pos
  have hq1 : 1 / q < 1 := div_lt_one hpq.symm.pos |>.mpr hpq.symm.lt
  have hrow_sum (m : ℕ+) :
      Summable fun n : ℕ+ ↦ (hardyHilbertLeft (p := p) (q := q) a (m, n)) ^ p := by
    simp_rw [hardyHilbertLeft_rpow_eq hpq]
    exact (summable_pnat_rpow_div_add_mul m hq0 hq1).mul_left (‖a m‖ ^ p)
  have hrow_le (m : ℕ+) :
      (∑' n : ℕ+, (hardyHilbertLeft (p := p) (q := q) a (m, n)) ^ p) ≤
        (Real.pi / Real.sin (Real.pi / p)) * ‖a m‖ ^ p := by
    simp_rw [hardyHilbertLeft_rpow_eq hpq, tsum_mul_left]
    rw [mul_comm, ← show Real.pi / Real.sin (Real.pi * (1 / q)) = Real.pi / Real.sin (Real.pi / p)
        by rw [mul_one_div, sin_pi_div_conj hpq]]
    exact mul_le_mul_of_nonneg_right (tsum_pnat_rpow_div_add_mul_lt m hq0 hq1).le
      (Real.rpow_nonneg (norm_nonneg (a m)) p)
  have houter_sum :
      Summable fun m : ℕ+ ↦ ∑' n : ℕ+, (hardyHilbertLeft (p := p) (q := q) a (m, n)) ^ p :=
    (ha_sum.mul_left (Real.pi / Real.sin (Real.pi / p))).of_nonneg_of_le
      (fun m ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg (hardyHilbertLeft_nonneg _ _) p) hrow_le
  have hprod_sum : Summable fun mn : ℕ+ × ℕ+ ↦ (hardyHilbertLeft (p := p) (q := q) a mn) ^ p :=
    (summable_prod_of_nonneg fun mn ↦ Real.rpow_nonneg (hardyHilbertLeft_nonneg _ _) p).mpr
      ⟨hrow_sum, houter_sum⟩
  refine ⟨hprod_sum, ?_, ?_⟩
  · rw [hprod_sum.tsum_prod' hrow_sum, ha_norm, ← tsum_mul_left]
    exact houter_sum.tsum_le_tsum hrow_le (ha_sum.mul_left _)
  · intro ha_ne
    obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ+, a m₀ ≠ 0 := by
      by_contra h0
      push Not at h0
      exact ha_ne (lp.ext (funext h0))
    have hm₀_pos : 0 < ‖a m₀‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr hm₀) p
    have hlt_m₀ :
        (∑' n : ℕ+, (hardyHilbertLeft (p := p) (q := q) a (m₀, n)) ^ p) <
          (Real.pi / Real.sin (Real.pi / p)) * ‖a m₀‖ ^ p := by
      simp_rw [hardyHilbertLeft_rpow_eq hpq, tsum_mul_left]
      rw [mul_comm (Real.pi / Real.sin (Real.pi / p)),
        ← show Real.pi / Real.sin (Real.pi * (1 / q)) = Real.pi / Real.sin (Real.pi / p)
          by rw [mul_one_div, sin_pi_div_conj hpq]]
      exact mul_lt_mul_of_pos_left (tsum_pnat_rpow_div_add_mul_lt m₀ hq0 hq1) hm₀_pos
    rw [hprod_sum.tsum_prod' hrow_sum, ha_norm, ← tsum_mul_left]
    exact houter_sum.tsum_lt_tsum hrow_le hlt_m₀ (ha_sum.mul_left _)

private lemma summable_hardyHilbertRight_rpow {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    (hpq : p.HolderConjugate q) (b : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal q)) :
    Summable (fun mn : ℕ+ × ℕ+ ↦ (hardyHilbertRight (p := p) (q := q) b mn) ^ q) ∧
      (∑' mn : ℕ+ × ℕ+, (hardyHilbertRight (p := p) (q := q) b mn) ^ q) ≤
        (Real.pi / Real.sin (Real.pi / p)) * ‖b‖ ^ q ∧
      (b ≠ 0 →
        (∑' mn : ℕ+ × ℕ+, (hardyHilbertRight (p := p) (q := q) b mn) ^ q) <
          (Real.pi / Real.sin (Real.pi / p)) * ‖b‖ ^ q) := by
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hpq.symm.lt.le
  have hq_pos : 0 < (ENNReal.ofReal q).toReal := by
    rw [ENNReal.toReal_ofReal hpq.symm.nonneg]; exact hpq.symm.pos
  have hb_sum : Summable fun n : ℕ+ ↦ ‖b n‖ ^ q := by
    simpa only [ENNReal.toReal_ofReal hpq.symm.nonneg] using (lp.memℓp b).summable hq_pos
  have hb_norm : ‖b‖ ^ q = ∑' n : ℕ+, ‖b n‖ ^ q := by
    simpa only [ENNReal.toReal_ofReal hpq.symm.nonneg] using lp.norm_rpow_eq_tsum hq_pos b
  have hp0 : 0 < 1 / p := one_div_pos.mpr hpq.pos
  have hp1 : 1 / p < 1 := div_lt_one hpq.pos |>.mpr hpq.lt
  have hcol_sum (n : ℕ+) :
      Summable fun m : ℕ+ ↦ (hardyHilbertRight (p := p) (q := q) b (m, n)) ^ q := by
    simp_rw [hardyHilbertRight_rpow_eq hpq]
    exact (summable_pnat_rpow_div_add_mul n hp0 hp1).mul_left (‖b n‖ ^ q)
  have hcol_le (n : ℕ+) :
      (∑' m : ℕ+, (hardyHilbertRight (p := p) (q := q) b (m, n)) ^ q) ≤
        (Real.pi / Real.sin (Real.pi / p)) * ‖b n‖ ^ q := by
    simp_rw [hardyHilbertRight_rpow_eq hpq, tsum_mul_left]
    rw [mul_comm, ← mul_one_div Real.pi p]
    exact mul_le_mul_of_nonneg_right (tsum_pnat_rpow_div_add_mul_lt n hp0 hp1).le
      (Real.rpow_nonneg (norm_nonneg (b n)) q)
  have houter_sum :
      Summable fun n : ℕ+ ↦ ∑' m : ℕ+, (hardyHilbertRight (p := p) (q := q) b (m, n)) ^ q :=
    (hb_sum.mul_left (Real.pi / Real.sin (Real.pi / p))).of_nonneg_of_le
      (fun n ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg (hardyHilbertRight_nonneg _ _) q) hcol_le
  have hswap_sum :
      Summable fun nm : ℕ+ × ℕ+ ↦ (hardyHilbertRight (p := p) (q := q) b nm.swap) ^ q :=
    (summable_prod_of_nonneg fun nm ↦ Real.rpow_nonneg (hardyHilbertRight_nonneg _ _) q).mpr
      ⟨hcol_sum, houter_sum⟩
  have hprod_sum : Summable fun mn : ℕ+ × ℕ+ ↦ (hardyHilbertRight (p := p) (q := q) b mn) ^ q :=
    hswap_sum.prod_symm
  have htsum_swap :
      ∑' mn : ℕ+ × ℕ+, (hardyHilbertRight (p := p) (q := q) b mn) ^ q =
        ∑' n : ℕ+, ∑' m : ℕ+, (hardyHilbertRight (p := p) (q := q) b (m, n)) ^ q := by
    rw [← (Equiv.prodComm ℕ+ ℕ+).tsum_eq
      (fun mn : ℕ+ × ℕ+ ↦ (hardyHilbertRight (p := p) (q := q) b mn) ^ q)]
    exact hswap_sum.tsum_prod' hcol_sum
  refine ⟨hprod_sum, ?_, ?_⟩
  · rw [htsum_swap, hb_norm, ← tsum_mul_left]
    exact houter_sum.tsum_le_tsum hcol_le (hb_sum.mul_left _)
  · intro hb_ne
    obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ+, b n₀ ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hb_ne (lp.ext (funext h0))
    have hn₀_pos : 0 < ‖b n₀‖ ^ q := Real.rpow_pos_of_pos (norm_pos_iff.mpr hn₀) q
    have hlt_n₀ :
        (∑' m : ℕ+, (hardyHilbertRight (p := p) (q := q) b (m, n₀)) ^ q) <
          (Real.pi / Real.sin (Real.pi / p)) * ‖b n₀‖ ^ q := by
      simp_rw [hardyHilbertRight_rpow_eq hpq, tsum_mul_left]
      rw [mul_comm (Real.pi / Real.sin (Real.pi / p)), ← mul_one_div Real.pi p]
      exact mul_lt_mul_of_pos_left (tsum_pnat_rpow_div_add_mul_lt n₀ hp0 hp1) hn₀_pos
    rw [htsum_swap, hb_norm, ← tsum_mul_left]
    exact houter_sum.tsum_lt_tsum hcol_le hlt_n₀ (hb_sum.mul_left _)

/-- **Joint summability in the discrete Hardy–Hilbert inequality**: for Hölder conjugate exponents
`p, q` and `a ∈ ℓ^p(ℕ_+, 𝕜)`, `b ∈ ℓ^q(ℕ_+, 𝕜)`, the double series
`‖a m‖ * ‖b n‖ / (m + n)` is unconditionally summable over `ℕ+ × ℕ+`. -/
theorem summable_hardyHilbert {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ} (hpq : p.HolderConjugate q)
    (a : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p))
    (b : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal q)) :
    Summable fun mn : ℕ+ × ℕ+ ↦ ‖a mn.1‖ * ‖b mn.2‖ / ((mn.1 : ℝ) + (mn.2 : ℝ)) := by
  have hA := (summable_hardyHilbertLeft_rpow hpq a).1
  have hB := (summable_hardyHilbertRight_rpow hpq b).1
  have hholder := Real.summable_mul_of_Lp_Lq_of_nonneg hpq
    (hardyHilbertLeft_nonneg (p := p) (q := q) a)
    (hardyHilbertRight_nonneg (p := p) (q := q) b) hA hB
  simpa only [hardyHilbertLeft_mul_right hpq a b] using hholder

/-- **Discrete Hardy–Hilbert inequality**: for Hölder conjugate exponents `p, q` and
`a ∈ ℓ^p(ℕ_+, 𝕜)`, `b ∈ ℓ^q(ℕ_+, 𝕜)`,
`∑' m, ∑' n, ‖a m‖ * ‖b n‖ / (m + n) ≤ (π / sin (π / p)) * ‖a‖ * ‖b‖`. -/
theorem tsum_hardyHilbert_le {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ} (hpq : p.HolderConjugate q)
    (a : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p))
    (b : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal q)) :
    (∑' m : ℕ+, ∑' n : ℕ+, ‖a m‖ * ‖b n‖ / ((m : ℝ) + (n : ℝ))) ≤
      (Real.pi / Real.sin (Real.pi / p)) * ‖a‖ * ‖b‖ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hpq.lt.le
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hpq.symm.lt.le
  have hA := summable_hardyHilbertLeft_rpow hpq a
  have hB := summable_hardyHilbertRight_rpow hpq b
  have hprod := summable_hardyHilbert hpq a b
  have hholder := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
    (hardyHilbertLeft_nonneg (p := p) (q := q) a)
    (hardyHilbertRight_nonneg (p := p) (q := q) b) hA.1 hB.1
  have hC_pos : 0 < Real.pi / Real.sin (Real.pi / p) :=
    div_pos Real.pi_pos (sin_pi_div_pos hpq)
  have hA_nonneg : 0 ≤ ∑' mn : ℕ+ × ℕ+, (hardyHilbertLeft (p := p) (q := q) a mn) ^ p :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (hardyHilbertLeft_nonneg _ _) p
  have hB_nonneg : 0 ≤ ∑' mn : ℕ+ × ℕ+, (hardyHilbertRight (p := p) (q := q) b mn) ^ q :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (hardyHilbertRight_nonneg _ _) q
  have hL_le :
      (∑' mn : ℕ+ × ℕ+, (hardyHilbertLeft (p := p) (q := q) a mn) ^ p) ^ (1 / p) ≤
        (Real.pi / Real.sin (Real.pi / p)) ^ (1 / p) * ‖a‖ := by
    calc (∑' mn : ℕ+ × ℕ+, (hardyHilbertLeft (p := p) (q := q) a mn) ^ p) ^ (1 / p)
        ≤ ((Real.pi / Real.sin (Real.pi / p)) * ‖a‖ ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow hA_nonneg hA.2.1 hpq.one_div_nonneg
      _ = (Real.pi / Real.sin (Real.pi / p)) ^ (1 / p) * ‖a‖ := by
          rw [Real.mul_rpow hC_pos.le (Real.rpow_nonneg (norm_nonneg a) p),
            ← Real.rpow_mul (norm_nonneg a), mul_one_div_cancel hpq.ne_zero, Real.rpow_one]
  have hR_le :
      (∑' mn : ℕ+ × ℕ+, (hardyHilbertRight (p := p) (q := q) b mn) ^ q) ^ (1 / q) ≤
        (Real.pi / Real.sin (Real.pi / p)) ^ (1 / q) * ‖b‖ := by
    calc (∑' mn : ℕ+ × ℕ+, (hardyHilbertRight (p := p) (q := q) b mn) ^ q) ^ (1 / q)
        ≤ ((Real.pi / Real.sin (Real.pi / p)) * ‖b‖ ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow hB_nonneg hB.2.1 hpq.symm.one_div_nonneg
      _ = (Real.pi / Real.sin (Real.pi / p)) ^ (1 / q) * ‖b‖ := by
          rw [Real.mul_rpow hC_pos.le (Real.rpow_nonneg (norm_nonneg b) q),
            ← Real.rpow_mul (norm_nonneg b), mul_one_div_cancel hpq.symm.ne_zero, Real.rpow_one]
  have hpow_comb :
      ((Real.pi / Real.sin (Real.pi / p)) ^ (1 / p) * ‖a‖) *
          ((Real.pi / Real.sin (Real.pi / p)) ^ (1 / q) * ‖b‖) =
        (Real.pi / Real.sin (Real.pi / p)) * ‖a‖ * ‖b‖ := by
    calc ((Real.pi / Real.sin (Real.pi / p)) ^ (1 / p) * ‖a‖) *
            ((Real.pi / Real.sin (Real.pi / p)) ^ (1 / q) * ‖b‖)
        = ((Real.pi / Real.sin (Real.pi / p)) ^ (1 / p) *
            (Real.pi / Real.sin (Real.pi / p)) ^ (1 / q)) * ‖a‖ * ‖b‖ := by ring
      _ = (Real.pi / Real.sin (Real.pi / p)) * ‖a‖ * ‖b‖ := by
          rw [← Real.rpow_add hC_pos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
  rw [← hprod.tsum_prod]
  simp_rw [← hardyHilbertLeft_mul_right hpq a b]
  refine hholder.trans ((mul_le_mul hL_le hR_le ?_ ?_).trans_eq hpow_comb)
  · exact Real.rpow_nonneg hB_nonneg _
  · exact mul_nonneg (Real.rpow_nonneg hC_pos.le _) (norm_nonneg a)

/-- **Strict discrete Hardy–Hilbert inequality**: when both `a : ℓ^p(ℕ_+, 𝕜)` and
`b : ℓ^q(ℕ_+, 𝕜)` are nonzero,
`∑' m, ∑' n, ‖a m‖ * ‖b n‖ / (m + n) < (π / sin (π / p)) * ‖a‖ * ‖b‖`. -/
theorem tsum_hardyHilbert_lt {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ} (hpq : p.HolderConjugate q)
    {a : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p)}
    {b : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal q)} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∑' m : ℕ+, ∑' n : ℕ+, ‖a m‖ * ‖b n‖ / ((m : ℝ) + (n : ℝ))) <
      (Real.pi / Real.sin (Real.pi / p)) * ‖a‖ * ‖b‖ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hpq.lt.le
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hpq.symm.lt.le
  have hA := summable_hardyHilbertLeft_rpow hpq a
  have hB := summable_hardyHilbertRight_rpow hpq b
  have hprod := summable_hardyHilbert hpq a b
  have hholder := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
    (hardyHilbertLeft_nonneg (p := p) (q := q) a)
    (hardyHilbertRight_nonneg (p := p) (q := q) b) hA.1 hB.1
  have hC_pos : 0 < Real.pi / Real.sin (Real.pi / p) :=
    div_pos Real.pi_pos (sin_pi_div_pos hpq)
  have hA_nonneg : 0 ≤ ∑' mn : ℕ+ × ℕ+, (hardyHilbertLeft (p := p) (q := q) a mn) ^ p :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (hardyHilbertLeft_nonneg _ _) p
  have hB_nonneg : 0 ≤ ∑' mn : ℕ+ × ℕ+, (hardyHilbertRight (p := p) (q := q) b mn) ^ q :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (hardyHilbertRight_nonneg _ _) q
  have hL_lt :
      (∑' mn : ℕ+ × ℕ+, (hardyHilbertLeft (p := p) (q := q) a mn) ^ p) ^ (1 / p) <
        (Real.pi / Real.sin (Real.pi / p)) ^ (1 / p) * ‖a‖ := by
    calc (∑' mn : ℕ+ × ℕ+, (hardyHilbertLeft (p := p) (q := q) a mn) ^ p) ^ (1 / p)
        < ((Real.pi / Real.sin (Real.pi / p)) * ‖a‖ ^ p) ^ (1 / p) :=
          Real.rpow_lt_rpow hA_nonneg (hA.2.2 ha) hpq.one_div_pos
      _ = (Real.pi / Real.sin (Real.pi / p)) ^ (1 / p) * ‖a‖ := by
          rw [Real.mul_rpow hC_pos.le (Real.rpow_nonneg (norm_nonneg a) p),
            ← Real.rpow_mul (norm_nonneg a), mul_one_div_cancel hpq.ne_zero, Real.rpow_one]
  have hR_lt :
      (∑' mn : ℕ+ × ℕ+, (hardyHilbertRight (p := p) (q := q) b mn) ^ q) ^ (1 / q) <
        (Real.pi / Real.sin (Real.pi / p)) ^ (1 / q) * ‖b‖ := by
    calc (∑' mn : ℕ+ × ℕ+, (hardyHilbertRight (p := p) (q := q) b mn) ^ q) ^ (1 / q)
        < ((Real.pi / Real.sin (Real.pi / p)) * ‖b‖ ^ q) ^ (1 / q) :=
          Real.rpow_lt_rpow hB_nonneg (hB.2.2 hb) hpq.symm.one_div_pos
      _ = (Real.pi / Real.sin (Real.pi / p)) ^ (1 / q) * ‖b‖ := by
          rw [Real.mul_rpow hC_pos.le (Real.rpow_nonneg (norm_nonneg b) q),
            ← Real.rpow_mul (norm_nonneg b), mul_one_div_cancel hpq.symm.ne_zero, Real.rpow_one]
  have hpow_comb :
      ((Real.pi / Real.sin (Real.pi / p)) ^ (1 / p) * ‖a‖) *
          ((Real.pi / Real.sin (Real.pi / p)) ^ (1 / q) * ‖b‖) =
        (Real.pi / Real.sin (Real.pi / p)) * ‖a‖ * ‖b‖ := by
    calc ((Real.pi / Real.sin (Real.pi / p)) ^ (1 / p) * ‖a‖) *
            ((Real.pi / Real.sin (Real.pi / p)) ^ (1 / q) * ‖b‖)
        = ((Real.pi / Real.sin (Real.pi / p)) ^ (1 / p) *
            (Real.pi / Real.sin (Real.pi / p)) ^ (1 / q)) * ‖a‖ * ‖b‖ := by ring
      _ = (Real.pi / Real.sin (Real.pi / p)) * ‖a‖ * ‖b‖ := by
          rw [← Real.rpow_add hC_pos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
  rw [← hprod.tsum_prod]
  simp_rw [← hardyHilbertLeft_mul_right hpq a b]
  refine hholder.trans_lt ((mul_lt_mul'' hL_lt hR_lt ?_ ?_).trans_eq hpow_comb)
  · exact Real.rpow_nonneg hA_nonneg _
  · exact Real.rpow_nonneg hB_nonneg _

/-- Scalar-valued bilinear form of the discrete Hardy–Hilbert inequality:
`‖∑' m, ∑' n, a m * b n / (m + n)‖ ≤ (π / sin (π / p)) * ‖a‖ * ‖b‖`. -/
theorem norm_tsum_hardyHilbert_le {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ} (hpq : p.HolderConjugate q)
    (a : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p))
    (b : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal q)) :
    ‖∑' m : ℕ+, ∑' n : ℕ+, a m * b n / (((m : ℝ) + (n : ℝ) : ℝ) : 𝕜)‖ ≤
      (Real.pi / Real.sin (Real.pi / p)) * ‖a‖ * ‖b‖ := by
  have hprod_norm :
      Summable fun mn : ℕ+ × ℕ+ ↦ ‖a mn.1 * b mn.2 / (((mn.1 : ℝ) + (mn.2 : ℝ) : ℝ) : 𝕜)‖ := by
    have hnorm (mn : ℕ+ × ℕ+) :
        ‖a mn.1 * b mn.2 / (((mn.1 : ℝ) + (mn.2 : ℝ) : ℝ) : 𝕜)‖ =
          ‖a mn.1‖ * ‖b mn.2‖ / ((mn.1 : ℝ) + (mn.2 : ℝ)) := by
      rw [norm_div, norm_mul, RCLike.norm_of_nonneg (add_pos (pnat_coe_pos _) (pnat_coe_pos _)).le]
    simp_rw [hnorm]
    exact summable_hardyHilbert hpq a b
  have houter_norm :
      Summable fun m : ℕ+ ↦ ‖∑' n : ℕ+, a m * b n / (((m : ℝ) + (n : ℝ) : ℝ) : 𝕜)‖ := by
    have hnorm_sum : Summable fun m : ℕ+ ↦ ∑' n : ℕ+, ‖a m‖ * ‖b n‖ / ((m : ℝ) + (n : ℝ)) :=
      (summable_hardyHilbert hpq a b).prod
    refine hnorm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    refine (norm_tsum_le_tsum_norm (hprod_norm.prod_factor m)).trans_eq (tsum_congr fun n ↦ ?_)
    rw [norm_div, norm_mul, RCLike.norm_of_nonneg (add_pos (pnat_coe_pos _) (pnat_coe_pos _)).le]
  calc ‖∑' m : ℕ+, ∑' n : ℕ+, a m * b n / (((m : ℝ) + (n : ℝ) : ℝ) : 𝕜)‖
      ≤ ∑' m : ℕ+, ‖∑' n : ℕ+, a m * b n / (((m : ℝ) + (n : ℝ) : ℝ) : 𝕜)‖ :=
        norm_tsum_le_tsum_norm houter_norm
    _ ≤ ∑' m : ℕ+, ∑' n : ℕ+, ‖a m‖ * ‖b n‖ / ((m : ℝ) + (n : ℝ)) := by
        refine houter_norm.tsum_le_tsum (fun m ↦ ?_) (summable_hardyHilbert hpq a b).prod
        refine (norm_tsum_le_tsum_norm (hprod_norm.prod_factor m)).trans_eq (tsum_congr fun n ↦ ?_)
        rw [norm_div, norm_mul,
          RCLike.norm_of_nonneg (add_pos (pnat_coe_pos _) (pnat_coe_pos _)).le]
    _ ≤ (Real.pi / Real.sin (Real.pi / p)) * ‖a‖ * ‖b‖ := tsum_hardyHilbert_le hpq a b

private lemma summable_pnat_rpow_neg {r : ℝ} (hr : 1 < r) :
    Summable fun n : ℕ+ ↦ (n : ℝ) ^ (-r) := by
  have hnat : Summable fun k : ℕ ↦ (k : ℝ) ^ (-r) := by
    simpa only [Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div] using
      (Real.summable_nat_rpow_inv.mpr hr)
  exact hnat.comp_injective PNat.coe_injective

private lemma one_div_le_tsum_pnat_rpow_neg {ε : ℝ} (hε : 0 < ε) :
    1 / ε ≤ ∑' n : ℕ+, (n : ℝ) ^ (-(1 + ε)) := by
  have hnat : Summable fun k : ℕ ↦ (k : ℝ) ^ (-(1 + ε)) := by
    simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using
      (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + ε))
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-(1 + ε))) (Set.Ici ((1 : ℕ) : ℝ)) := by
    rw [Nat.cast_one]
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) hxy (by linarith)
  have hint := hanti.integral_le_tsum_comp_add 1 hnat fun t ht ↦ by
    rw [Nat.cast_one] at ht
    exact Real.rpow_nonneg (zero_le_one.trans ht.le) _
  rw [Nat.cast_one] at hint
  have heval : ∫ x in Set.Ioi (1 : ℝ), x ^ (-(1 + ε)) = 1 / ε := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -(1 + ε) < -1) zero_lt_one, Real.one_rpow]
    ring
  rw [heval] at hint
  refine hint.trans_eq ?_
  rw [← Equiv.pnatEquivNat.symm.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp [Equiv.pnatEquivNat_symm_apply]

private lemma pnat_kernel_row_lower_bound (m : ℕ+) {s c₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hc₀_pos : 0 < c₀) (hc₀ : c₀ < 1 - s) :
    Real.pi / Real.sin (Real.pi * s) - (m : ℝ) ^ (-c₀) / c₀ ≤
      ∑' n : ℕ+, (m : ℝ) ^ s / (((m : ℝ) + (n : ℝ)) * (n : ℝ) ^ s) := by
  let g : ℝ → ℝ := fun x ↦ (m : ℝ) ^ s / (((m : ℝ) + x) * x ^ s)
  have hm_pos : (0 : ℝ) < (m : ℝ) := pnat_coe_pos m
  have hg_int : MeasureTheory.IntegrableOn g (Set.Ioi (0 : ℝ)) :=
    kernel_integrableOn_Ioi m hs0 hs1
  have hg_anti1 : AntitoneOn g (Set.Ici ((1 : ℕ) : ℝ)) := by
    rw [Nat.cast_one]
    exact (kernel_strictAntiOn_Ioi m hs0).antitoneOn.mono (Set.Ici_subset_Ioi.mpr zero_lt_one)
  have hge_int : ∫ x in Set.Ioi (1 : ℝ), g x ≤ ∑' n : ℕ+, g (n : ℝ) := by
    have h := hg_anti1.integral_le_tsum_comp_add 1 (kernel_summable_nat m hs0 hs1)
      fun t ht ↦ by
        rw [Nat.cast_one] at ht
        have ht0 : (0 : ℝ) ≤ t := (zero_lt_one.trans ht).le
        exact div_nonneg (Real.rpow_nonneg hm_pos.le _)
          (mul_nonneg (add_nonneg hm_pos.le ht0) (Real.rpow_nonneg ht0 _))
    rw [Nat.cast_one] at h
    refine h.trans_eq ?_
    rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp [Equiv.pnatEquivNat_symm_apply]
  have hunion :
      (∫ x in Set.Ioc (0 : ℝ) 1, g x) + ∫ x in Set.Ioi (1 : ℝ), g x =
        Real.pi / Real.sin (Real.pi * s) := by
    rw [← MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hg_int.mono_set Set.Ioc_subset_Ioi_self)
        (hg_int.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
      Set.Ioc_union_Ioi_eq_Ioi zero_le_one, kernel_integral_Ioi m hs0 hs1]
  have hIoc_le : ∫ x in Set.Ioc (0 : ℝ) 1, g x ≤ (m : ℝ) ^ (-c₀) / c₀ := by
    have hrpow_int : MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ (m : ℝ) ^ (s - 1) * x ^ (-s)) (Set.Ioc (0 : ℝ) 1) := by
      have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (by linarith : -1 < -s)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
      exact h.const_mul _
    have hrpow_eval :
        ∫ x in Set.Ioc (0 : ℝ) 1, (m : ℝ) ^ (s - 1) * x ^ (-s) =
          (m : ℝ) ^ (s - 1) / (1 - s) := by
      rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith : -1 < -s)), Real.one_rpow,
        Real.zero_rpow (by linarith : -s + 1 ≠ 0), sub_zero, show -s + 1 = 1 - s by ring,
        mul_div_assoc', mul_one]
    have hle_pt :
        ∫ x in Set.Ioc (0 : ℝ) 1, g x ≤
          ∫ x in Set.Ioc (0 : ℝ) 1, (m : ℝ) ^ (s - 1) * x ^ (-s) := by
      refine MeasureTheory.setIntegral_mono_on (hg_int.mono_set Set.Ioc_subset_Ioi_self)
        hrpow_int measurableSet_Ioc fun x hx ↦ ?_
      have hx_pos : 0 < x := hx.1
      have hm_le : (m : ℝ) ≤ (m : ℝ) + x := by linarith
      dsimp only [g]
      calc (m : ℝ) ^ s / (((m : ℝ) + x) * x ^ s)
          ≤ (m : ℝ) ^ s / ((m : ℝ) * x ^ s) := by
            refine div_le_div_of_nonneg_left (Real.rpow_nonneg hm_pos.le _)
              (mul_pos hm_pos (Real.rpow_pos_of_pos hx_pos s)) ?_
            exact mul_le_mul_of_nonneg_right hm_le (Real.rpow_nonneg hx_pos.le _)
        _ = (m : ℝ) ^ (s - 1) * x ^ (-s) := by
            rw [Real.rpow_sub hm_pos, Real.rpow_one, Real.rpow_neg hx_pos.le]
            ring
    have h1 : (m : ℝ) ^ (s - 1) ≤ (m : ℝ) ^ (-c₀) :=
      Real.rpow_le_rpow_of_exponent_le (pnat_one_le_coe m) (by linarith)
    have h2 : (m : ℝ) ^ (s - 1) / (1 - s) ≤ (m : ℝ) ^ (-c₀) / c₀ :=
      div_le_div₀ (Real.rpow_nonneg hm_pos.le _) h1 hc₀_pos (by linarith)
    exact hle_pt.trans (hrpow_eval.le.trans h2)
  linarith

/-- **Sharpness of the discrete Hardy–Hilbert constant**: for every pair of Hölder conjugate
exponents `p, q` and every `C < π / sin (π / p)`, there exist nonzero `a ∈ ℓ^p(ℕ_+, ℝ)` and
`b ∈ ℓ^q(ℕ_+, ℝ)` satisfying
`C * ‖a‖ * ‖b‖ < ∑' m, ∑' n, ‖a m‖ * ‖b n‖ / (m + n)`. -/
theorem tsum_hardyHilbert_constant_sharp {p q C : ℝ} (hpq : p.HolderConjugate q)
    (hC : C < Real.pi / Real.sin (Real.pi / p)) :
    ∃ (a : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal p))
      (b : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal q)),
      a ≠ 0 ∧ b ≠ 0 ∧
        C * ‖a‖ * ‖b‖ < ∑' m : ℕ+, ∑' n : ℕ+, ‖a m‖ * ‖b n‖ / ((m : ℝ) + (n : ℝ)) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hpq.lt.le
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hpq.symm.lt.le
  let L : ℝ := Real.pi / Real.sin (Real.pi / p)
  have hL_pos : 0 < L := div_pos Real.pi_pos (sin_pi_div_pos hpq)
  let C' : ℝ := (max C 0 + L) / 2
  have hmax : max C 0 < L := max_lt hC hL_pos
  have hCC' : C < C' := by
    have hC_le : C ≤ max C 0 := le_max_left C 0
    dsimp only [C']
    linarith
  have hC'L : C' < L := by
    dsimp only [C']
    linarith
  let c₀ : ℝ := 1 / (2 * p)
  have hc₀_pos : 0 < c₀ := by positivity [hpq.pos]
  have hK₀_sum : Summable fun m : ℕ+ ↦ (m : ℝ) ^ (-(1 + c₀)) :=
    summable_pnat_rpow_neg (by linarith)
  let K₀ : ℝ := ∑' m : ℕ+, (m : ℝ) ^ (-(1 + c₀))
  have hK₀_nonneg : 0 ≤ K₀ := tsum_nonneg fun _ ↦ Real.rpow_nonneg (pnat_coe_pos _).le _
  have hsin_q_ne : Real.sin (Real.pi * ((1 + (0 : ℝ)) / q)) ≠ 0 := by
    rw [add_zero, one_div, ← div_eq_mul_inv, sin_pi_div_conj hpq]
    exact (sin_pi_div_pos hpq).ne'
  have hcont : ContinuousAt (fun ε : ℝ ↦ Real.pi / Real.sin (Real.pi * ((1 + ε) / q))) 0 :=
    continuousAt_const.div (Real.continuous_sin.continuousAt.comp (by fun_prop)) hsin_q_ne
  have hlim_val : Real.pi / Real.sin (Real.pi * ((1 + (0 : ℝ)) / q)) = L := by
    rw [add_zero, one_div, ← div_eq_mul_inv, sin_pi_div_conj hpq]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hcont.tendsto (L - C') (sub_pos.mpr hC'L)
  let ε : ℝ := min (δ / 2) (min (q / (4 * p)) ((C' - C) / (2 * ((1 / c₀) * K₀ + 1))))
  have hε_pos : 0 < ε := by
    refine lt_min (half_pos hδ_pos) (lt_min ?_ ?_)
    · positivity [hpq.symm.pos, hpq.pos]
    · exact div_pos (sub_pos.mpr hCC') (by positivity)
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hε_lt_q : ε < q / (2 * p) := by
    have h1 : ε ≤ q / (4 * p) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : q / (4 * p) < q / (2 * p) := by
      have hqp : 0 < q / p := div_pos hpq.symm.pos hpq.pos
      calc q / (4 * p) = (1 / 4) * (q / p) := by ring
        _ < (1 / 2) * (q / p) := by linarith
        _ = q / (2 * p) := by ring
    exact h1.trans_lt h2
  have hε_tail : ε < (C' - C) / ((1 / c₀) * K₀ + 1) := by
    have h1 : ε ≤ (C' - C) / (2 * ((1 / c₀) * K₀ + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hnum : 0 < C' - C := sub_pos.mpr hCC'
    have hden : 0 < (1 / c₀) * K₀ + 1 := by positivity
    calc ε ≤ (C' - C) / (2 * ((1 / c₀) * K₀ + 1)) := h1
      _ = (1 / 2) * ((C' - C) / ((1 / c₀) * K₀ + 1)) := by field_simp
      _ < (C' - C) / ((1 / c₀) * K₀ + 1) := by
          have := div_pos hnum hden
          linarith
  have hL_gt_C' : C' < Real.pi / Real.sin (Real.pi * ((1 + ε) / q)) := by
    have hdist : dist ε 0 < δ := by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_lt_δ
    have hdiff := hδ hdist
    rw [hlim_val, Real.dist_eq, abs_sub_lt_iff] at hdiff
    linarith [hdiff.2]
  let s : ℝ := (1 + ε) / q
  have hs_sub : 1 - s = 1 / p - ε / q := by
    dsimp only [s]
    calc 1 - (1 + ε) / q = (1 - q⁻¹) - ε / q := by ring
      _ = 1 / p - ε / q := by rw [hpq.symm.one_sub_inv, one_div]
  have hc₀_lt_one_sub : c₀ < 1 - s := by
    rw [hs_sub]
    have hlt : ε / q < c₀ := by
      rw [div_lt_iff₀ hpq.symm.pos]
      calc ε < q / (2 * p) := hε_lt_q
        _ = c₀ * q := by dsimp only [c₀]; field_simp [hpq.pos.ne', hpq.symm.pos.ne']
    have hhalf : 1 / p = 2 * c₀ := by dsimp only [c₀]; ring
    linarith
  have hs0 : 0 < s := div_pos (by linarith) hpq.symm.pos
  have hs1 : s < 1 := by linarith
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hpq.nonneg
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hpq.symm.nonneg
  have hp_pos_tr : 0 < (ENNReal.ofReal p).toReal := by rw [hp_toReal]; exact hpq.pos
  have hq_pos_tr : 0 < (ENNReal.ofReal q).toReal := by rw [hq_toReal]; exact hpq.symm.pos
  let aFun : ℕ+ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 + ε) / p)
  let bFun : ℕ+ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 + ε) / q)
  have hζ_sum : Summable fun n : ℕ+ ↦ (n : ℝ) ^ (-(1 + ε)) :=
    summable_pnat_rpow_neg (by linarith)
  have ha_mem : Memℓp aFun (ENNReal.ofReal p) := by
    rw [memℓp_gen_iff hp_pos_tr, hp_toReal]
    have heq (n : ℕ+) : ‖aFun n‖ ^ p = (n : ℝ) ^ (-(1 + ε)) := by
      dsimp only [aFun]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (pnat_coe_pos n).le _),
        ← Real.rpow_mul (pnat_coe_pos n).le,
        show -(1 + ε) / p * p = -(1 + ε) by field_simp [hpq.ne_zero]]
    simpa only [heq] using hζ_sum
  have hb_mem : Memℓp bFun (ENNReal.ofReal q) := by
    rw [memℓp_gen_iff hq_pos_tr, hq_toReal]
    have heq (n : ℕ+) : ‖bFun n‖ ^ q = (n : ℝ) ^ (-(1 + ε)) := by
      dsimp only [bFun]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (pnat_coe_pos n).le _),
        ← Real.rpow_mul (pnat_coe_pos n).le,
        show -(1 + ε) / q * q = -(1 + ε) by field_simp [hpq.symm.ne_zero]]
    simpa only [heq] using hζ_sum
  let a : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal p) := ⟨aFun, ha_mem⟩
  let b : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal q) := ⟨bFun, hb_mem⟩
  have ha_ne : a ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal p) ↦ f 1) h0
    simp [a, aFun] at h1
  have hb_ne : b ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal q) ↦ f 1) h0
    simp [b, bFun] at h1
  let Z : ℝ := ∑' n : ℕ+, (n : ℝ) ^ (-(1 + ε))
  have ha_norm : ‖a‖ = Z ^ (1 / p) := by
    rw [lp.norm_eq_tsum_rpow hp_pos_tr, hp_toReal]
    congr 1
    refine tsum_congr fun n ↦ ?_
    change ‖aFun n‖ ^ p = (n : ℝ) ^ (-(1 + ε))
    dsimp only [aFun]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (pnat_coe_pos n).le _),
      ← Real.rpow_mul (pnat_coe_pos n).le,
      show -(1 + ε) / p * p = -(1 + ε) by field_simp [hpq.ne_zero]]
  have hb_norm : ‖b‖ = Z ^ (1 / q) := by
    rw [lp.norm_eq_tsum_rpow hq_pos_tr, hq_toReal]
    congr 1
    refine tsum_congr fun n ↦ ?_
    change ‖bFun n‖ ^ q = (n : ℝ) ^ (-(1 + ε))
    dsimp only [bFun]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (pnat_coe_pos n).le _),
      ← Real.rpow_mul (pnat_coe_pos n).le,
      show -(1 + ε) / q * q = -(1 + ε) by field_simp [hpq.symm.ne_zero]]
  have hZ_pos : 0 < Z :=
    lt_of_lt_of_le (one_div_pos.mpr hε_pos) (one_div_le_tsum_pnat_rpow_neg hε_pos)
  have hnorm_prod : ‖a‖ * ‖b‖ = Z := by
    rw [ha_norm, hb_norm, ← Real.rpow_add hZ_pos, one_div, one_div,
      hpq.inv_add_inv_eq_one, Real.rpow_one]
  have hfactor (m n : ℕ+) :
      ‖a m‖ * ‖b n‖ / ((m : ℝ) + (n : ℝ)) =
        (m : ℝ) ^ (-(1 + ε)) * ((m : ℝ) ^ s / (((m : ℝ) + (n : ℝ)) * (n : ℝ) ^ s)) := by
    change ‖aFun m‖ * ‖bFun n‖ / ((m : ℝ) + (n : ℝ)) = _
    have hm := pnat_coe_pos m
    have hn := pnat_coe_pos n
    dsimp only [aFun, bFun]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hm.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)]
    have hexp : -(1 + ε) + s = -(1 + ε) / p := by
      dsimp only [s]
      calc -(1 + ε) + (1 + ε) / q = -(1 + ε) * (1 - q⁻¹) := by ring
        _ = -(1 + ε) * p⁻¹ := by rw [hpq.symm.one_sub_inv]
        _ = -(1 + ε) / p := by ring
    have hsplit_m : (m : ℝ) ^ (-(1 + ε)) * (m : ℝ) ^ s = (m : ℝ) ^ (-(1 + ε) / p) := by
      rw [← Real.rpow_add hm, hexp]
    have hneg_n : (n : ℝ) ^ (-(1 + ε) / q) = ((n : ℝ) ^ s)⁻¹ := by
      rw [show -(1 + ε) / q = -s by dsimp only [s]; ring, Real.rpow_neg hn.le]
    calc (m : ℝ) ^ (-(1 + ε) / p) * (n : ℝ) ^ (-(1 + ε) / q) / ((m : ℝ) + (n : ℝ))
        = ((m : ℝ) ^ (-(1 + ε)) * (m : ℝ) ^ s) * ((n : ℝ) ^ s)⁻¹ / ((m : ℝ) + (n : ℝ)) := by
          rw [hsplit_m, hneg_n]
      _ = (m : ℝ) ^ (-(1 + ε)) * ((m : ℝ) ^ s / (((m : ℝ) + (n : ℝ)) * (n : ℝ) ^ s)) := by
          field_simp [(Real.rpow_pos_of_pos hn s).ne', (add_pos hm hn).ne']
  have hrow_mul_ge (m : ℕ+) :
      (Real.pi / Real.sin (Real.pi * s)) * (m : ℝ) ^ (-(1 + ε)) -
          (1 / c₀) * (m : ℝ) ^ (-(1 + ε + c₀)) ≤
        ∑' n : ℕ+, ‖a m‖ * ‖b n‖ / ((m : ℝ) + (n : ℝ)) := by
    have hm := pnat_coe_pos m
    have hrow := pnat_kernel_row_lower_bound m hs0 hs1 hc₀_pos hc₀_lt_one_sub
    have hmul := mul_le_mul_of_nonneg_left hrow (Real.rpow_nonneg hm.le (-(1 + ε)))
    have hexp : -(1 + ε) + -c₀ = -(1 + ε + c₀) := by ring
    have hpow_m : (m : ℝ) ^ (-(1 + ε)) * ((m : ℝ) ^ (-c₀) / c₀) =
        (1 / c₀) * (m : ℝ) ^ (-(1 + ε + c₀)) := by
      calc (m : ℝ) ^ (-(1 + ε)) * ((m : ℝ) ^ (-c₀) / c₀)
          = (1 / c₀) * ((m : ℝ) ^ (-(1 + ε)) * (m : ℝ) ^ (-c₀)) := by ring
        _ = (1 / c₀) * (m : ℝ) ^ (-(1 + ε + c₀)) := by rw [← Real.rpow_add hm, hexp]
    rw [mul_sub, hpow_m,
      mul_comm ((m : ℝ) ^ (-(1 + ε))) (Real.pi / Real.sin (Real.pi * s))] at hmul
    refine hmul.trans_eq ?_
    simp_rw [hfactor, tsum_mul_left]
  have htail_sum : Summable fun m : ℕ+ ↦ (m : ℝ) ^ (-(1 + ε + c₀)) :=
    summable_pnat_rpow_neg (by linarith)
  have htail_le_K₀ : (∑' m : ℕ+, (m : ℝ) ^ (-(1 + ε + c₀))) ≤ K₀ :=
    htail_sum.tsum_le_tsum (fun m ↦ Real.rpow_le_rpow_of_exponent_le (pnat_one_le_coe m)
      (by linarith)) hK₀_sum
  have hLHS_sum :
      Summable fun m : ℕ+ ↦ (Real.pi / Real.sin (Real.pi * s)) * (m : ℝ) ^ (-(1 + ε)) -
        (1 / c₀) * (m : ℝ) ^ (-(1 + ε + c₀)) :=
    (hζ_sum.mul_left _).sub (htail_sum.mul_left _)
  have hRHS_sum : Summable fun m : ℕ+ ↦ ∑' n : ℕ+, ‖a m‖ * ‖b n‖ / ((m : ℝ) + (n : ℝ)) :=
    (summable_hardyHilbert hpq a b).prod
  have hdouble_ge :
      (Real.pi / Real.sin (Real.pi * s)) * Z - (1 / c₀) * K₀ ≤
        ∑' m : ℕ+, ∑' n : ℕ+, ‖a m‖ * ‖b n‖ / ((m : ℝ) + (n : ℝ)) := by
    have htsum_le := hLHS_sum.tsum_le_tsum hrow_mul_ge hRHS_sum
    rw [Summable.tsum_sub (hζ_sum.mul_left _) (htail_sum.mul_left _), tsum_mul_left,
      tsum_mul_left] at htsum_le
    have hsub :
        (Real.pi / Real.sin (Real.pi * s)) * Z - (1 / c₀) * K₀ ≤
          (Real.pi / Real.sin (Real.pi * s)) * Z -
            (1 / c₀) * ∑' m : ℕ+, (m : ℝ) ^ (-(1 + ε + c₀)) := by
      gcongr
    exact hsub.trans htsum_le
  have hfinal_lt : C * Z < (Real.pi / Real.sin (Real.pi * s)) * Z - (1 / c₀) * K₀ := by
    have hstep1 : (1 / c₀) * K₀ < (C' - C) * Z := by
      have h1 : (1 / c₀) * K₀ < ((1 / c₀) * K₀ + 1) := by linarith
      have h2 : ((1 / c₀) * K₀ + 1) * ε < C' - C := by
        rw [mul_comm]
        exact (lt_div_iff₀ (by positivity)).mp hε_tail
      have h3 : (1 / c₀) * K₀ < (C' - C) / ε := by
        rw [lt_div_iff₀ hε_pos]; exact lt_trans (mul_lt_mul_of_pos_right h1 hε_pos) h2
      calc (1 / c₀) * K₀ < (C' - C) / ε := h3
        _ = (C' - C) * (1 / ε) := by ring
        _ ≤ (C' - C) * Z := mul_le_mul_of_nonneg_left
            (one_div_le_tsum_pnat_rpow_neg hε_pos) (sub_nonneg.mpr hCC'.le)
    have hstep2 : C' * Z < (Real.pi / Real.sin (Real.pi * s)) * Z :=
      mul_lt_mul_of_pos_right hL_gt_C' hZ_pos
    linarith
  refine ⟨a, b, ha_ne, hb_ne, ?_⟩
  rw [mul_assoc, hnorm_prod]
  exact hfinal_lt.trans_le hdouble_ge

end HardyHilbert

/-! ### Section 3: Witness at `p = q = 2` -/

section Witness

/-- Concrete nontrivial witness for the discrete Hardy–Hilbert inequality at `p = q = 2` on
`a = b = lp.single 2 1 (1 : ℝ)`: `a ≠ 0`, `b ≠ 0`, `‖a‖ = 1`, `‖b‖ = 1`, the double series
evaluates to `1 / 2`, and `1 / 2 < π / sin (π / 2) = π`. -/
theorem tsum_hardyHilbert_witness_two :
    let a : lp (fun _ : ℕ+ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
    let b : lp (fun _ : ℕ+ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
    a ≠ 0 ∧ b ≠ 0 ∧ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      (∑' m : ℕ+, ∑' n : ℕ+, ‖a m‖ * ‖b n‖ / ((m : ℝ) + (n : ℝ))) = 1 / 2 ∧
      (Real.pi / Real.sin (Real.pi / 2)) * ‖a‖ * ‖b‖ = Real.pi ∧
      (∑' m : ℕ+, ∑' n : ℕ+, ‖a m‖ * ‖b n‖ / ((m : ℝ) + (n : ℝ))) <
        (Real.pi / Real.sin (Real.pi / 2)) * ‖a‖ * ‖b‖ := by
  dsimp only
  let a : lp (fun _ : ℕ+ ↦ ℝ) 2 := lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 1 (1 : ℝ)
  have ha_ne : a ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : lp (fun _ : ℕ+ ↦ ℝ) 2 ↦ f 1) h0
    simp [a] at h1
  have ha_norm : ‖a‖ = 1 := by
    simpa only [a, norm_one] using
      lp.norm_single (E := fun _ : ℕ+ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) (1 : ℕ+) (1 : ℝ)
  have hsum_half : (∑' m : ℕ+, ∑' n : ℕ+, ‖a m‖ * ‖a n‖ / ((m : ℝ) + (n : ℝ))) = 1 / 2 := by
    have hinner (m : ℕ+) :
        (∑' n : ℕ+, ‖a m‖ * ‖a n‖ / ((m : ℝ) + (n : ℝ))) =
          ‖a m‖ * 1 / ((m : ℝ) + 1) := by
      rw [tsum_eq_single (1 : ℕ+)]
      · simp [a]
      · intro n hn
        simp [a, lp.single_apply, hn]
    simp_rw [hinner]
    rw [tsum_eq_single (1 : ℕ+)]
    · simp [a]; norm_num
    · intro m hm
      simp [a, lp.single_apply, hm]
  have hrhs : (Real.pi / Real.sin (Real.pi / 2)) * ‖a‖ * ‖a‖ = Real.pi := by
    rw [ha_norm, Real.sin_pi_div_two]
    ring
  have : Fact (1 ≤ ENNReal.ofReal 2) := fact_one_le_ofReal (by norm_num)
  let a' : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal 2) :=
    lp.single (E := fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal 2) 1 (1 : ℝ)
  have ha'_ne : a' ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal 2) ↦ f 1) h0
    simp [a'] at h1
  have ha'_norm : ‖a'‖ = 1 := by
    simpa only [a', norm_one] using
      lp.norm_single (E := fun _ : ℕ+ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < ENNReal.ofReal 2)
        (1 : ℕ+) (1 : ℝ)
  have ha'_eq (m : ℕ+) : ‖a m‖ = ‖a' m‖ := by
    dsimp only [a, a']
    simp [lp.single_apply]
  have hlt :
      (∑' m : ℕ+, ∑' n : ℕ+, ‖a m‖ * ‖a n‖ / ((m : ℝ) + (n : ℝ))) <
        (Real.pi / Real.sin (Real.pi / 2)) * ‖a‖ * ‖a‖ := by
    have h := tsum_hardyHilbert_lt (𝕜 := ℝ) Real.HolderConjugate.two_two ha'_ne ha'_ne
    simp_rw [ha'_eq]
    rw [ha_norm, ← ha'_norm]
    exact h
  exact ⟨ha_ne, ha_ne, ha_norm, ha_norm, hsum_half, hrhs, hlt⟩

end Witness

end SequenceSpace
