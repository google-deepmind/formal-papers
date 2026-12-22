module

public import PaperLib.Probability.EmpiricalProcess.Chaining
public import PaperLib.Probability.EmpiricalProcess.Shattering

import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Dimension-Linear Empirical Discrepancy for VC Classes and Lower Orthants

Subsampling empirical $L^2(\hat{P}_x)$ packing and covering bounds for Vapnik–Chervonenkis set
families, log-free $O(\sqrt{d / n})$ Dudley dyadic chaining bounds on empirical Rademacher
complexity and expected uniform discrepancy, exact VC dimension and unconditional rational
right-continuity reduction for lower orthants $(-\infty, t_1] \times \cdots \times (-\infty, t_d]$
in $\mathbb{R}^d$ under arbitrary Borel measures (including atomic laws), and non-asymptotic
star discrepancy expectation and McDiarmid tail bounds.

## Main declarations

- `ProbabilityTheory.HasVCDimLe.ncard_le_of_isSeparated_empiricalL2`,
  `ProbabilityTheory.HasVCDimLe.packingNumber_empiricalL2_indicatorClass_le`,
  `ProbabilityTheory.HasVCDimLe.coveringNumber_empiricalL2_indicatorClass_le`:
  probabilistic-method subsampling $(8 e / \varepsilon^2)^{2 d}$ empirical $L^2(\hat{P}_x)$
  packing and covering bounds for VC-$d$ classes ($d \ge 1$, $0 < \varepsilon \le 1$).
- `ProbabilityTheory.vcDudleyConst`,
  `ProbabilityTheory.HasVCDimLe.absEmpiricalRademacherComplexity_indicatorClass_le_vcDudleyConst`,
  `ProbabilityTheory.HasVCDimLe.integral_empiricalSupDiscrepancy_indicatorClass_le_vcDudleyConst`,
  `ProbabilityTheory.HasVCDimLe.measureReal_empiricalSupDiscrepancy_indicatorClass_ge_sqrt_div_le`,
  `ProbabilityTheory.exists_vcDim_zero_discrepancy_sharpness`:
  universal log-free $\sqrt{d / |\kappa|}$ Rademacher, expectation, and tail bounds for VC-$d$
  indicator classes ($d \ge 1$), together with $d = 0$ hypothesis sharpness on Rademacher law.
- `ProbabilityTheory.piLowerOrthant`, `ProbabilityTheory.lowerOrthants`,
  `ProbabilityTheory.ratLowerOrthants`, `ProbabilityTheory.hasVCDimLe_lowerOrthants`,
  `ProbabilityTheory.shattersSet_lowerOrthants_range_single_one`,
  `ProbabilityTheory.not_hasVCDimLe_lowerOrthants_succ`:
  lower orthants in `Fin d → ℝ`, countable rational-corner subclass, and exact VC dimension $d$.
- `ProbabilityTheory.lowerOrthantStarDiscrepancy`,
  `ProbabilityTheory.empiricalSupDiscrepancy_lowerOrthants_eq_rat`,
  `ProbabilityTheory.lowerOrthantStarDiscrepancy_eq_empiricalSupDiscrepancy`,
  `ProbabilityTheory.measurable_lowerOrthantStarDiscrepancy`,
  `ProbabilityTheory.integrable_lowerOrthantStarDiscrepancy`,
  `ProbabilityTheory.integral_lowerOrthantStarDiscrepancy_le`,
  `ProbabilityTheory.integral_empiricalSupDiscrepancy_lowerOrthants_le`:
  unconditional rational right-continuity supremum reduction for arbitrary finite Borel measures
  on `Fin d → ℝ` and log-free $O(\sqrt{d / |\kappa|})$ expected lower-orthant star discrepancy for
  all dimensions $d \in \mathbb{N}$.

## References

* Gleb Smirnov, Roman Vershynin, *Random sets are close to low-discrepancy sets*,
  arXiv:2607.12263 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Subsampling Empirical $L^2$ Packing and Log-Free Dudley Chaining for VC Classes -/

section VCDudleyChaining

private lemma one_le_two_mul_log_two : (1 : ℝ) ≤ 2 * Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := calc
    (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2) := by norm_num
    _ ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) := mul_self_le_mul_self (by norm_num) h1
    _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  have hexp_le : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by
    have hprod : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos 1).le
    rw [hprod] at hmul; linarith
  have hlog := Real.log_le_log (Real.exp_pos 1) hexp_le
  rwa [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog

private lemma nat_le_eight_exp_div_sq_pow {K d : ℕ} {ε : ℝ} (hK : 2 ≤ K) (hd : 1 ≤ d)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hbd : (K : ℝ) ≤
      (Real.exp 1 * ((max d ⌈2 * Real.log (K : ℝ) / ε ^ 2⌉₊ : ℕ) : ℝ) / (d : ℝ)) ^ d) :
    (K : ℝ) ≤ (8 * Real.exp 1 / ε ^ 2) ^ (2 * d) := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε2_le : ε ^ 2 ≤ 1 := (sq_le_one_iff₀ hε0.le).mpr hε1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hK)
  have hbase1 : 1 ≤ 8 / ε ^ 2 := (one_le_div hε2_pos).mpr (by linarith)
  let c : ℕ := ⌈2 * Real.log (K : ℝ) / ε ^ 2⌉₊
  rcases le_or_gt c d with hcd | hdc
  · rw [max_eq_left hcd, mul_div_cancel_right₀ _ hd_pos.ne'] at hbd
    refine hbd.trans ((pow_le_pow_right₀ (Real.one_le_exp zero_le_one) (by omega : d ≤ 2 * d)).trans
      (pow_le_pow_left₀ (by positivity) ?_ (2 * d)))
    rw [show 8 * Real.exp 1 / ε ^ 2 = (8 / ε ^ 2) * Real.exp 1 by ring]
    exact le_mul_of_one_le_left (Real.exp_pos 1).le hbase1
  · rw [max_eq_right hdc.le] at hbd
    have hlogK_ge : 1 ≤ 2 * Real.log (K : ℝ) := one_le_two_mul_log_two.trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two (by exact_mod_cast hK)) zero_le_two)
    have ht_ge_one : 1 ≤ 2 * Real.log (K : ℝ) / ε ^ 2 :=
      (one_le_div hε2_pos).mpr (hε2_le.trans hlogK_ge)
    have hc_le : (c : ℝ) ≤ 4 * Real.log (K : ℝ) / ε ^ 2 := by
      have hlt : (c : ℝ) < 2 * Real.log (K : ℝ) / ε ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      rw [show 4 * Real.log (K : ℝ) / ε ^ 2 = 2 * (2 * Real.log (K : ℝ) / ε ^ 2) by ring]
      linarith
    let s : ℝ := Real.log (K : ℝ) / (2 * (d : ℝ))
    let u : ℝ := Real.exp s
    have hu_pos : 0 < u := Real.exp_pos s
    have hu_pow : u ^ (2 * d) = (K : ℝ) := by
      dsimp only [u, s]
      rw [← exp_natCast_mul, Nat.cast_mul, Nat.cast_ofNat,
        mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hd_pos.ne'), Real.exp_log hK_pos]
    have hu2_pow : (u ^ 2) ^ d ≤ ((8 * Real.exp 1 / ε ^ 2) * u) ^ d := by
      rw [← pow_mul, hu_pow]
      refine hbd.trans (pow_le_pow_left₀ (by positivity) ?_ d)
      have h1 : Real.exp 1 * (c : ℝ) / (d : ℝ) ≤ (8 * Real.exp 1 / ε ^ 2) * s := by
        refine (by gcongr : Real.exp 1 * (c : ℝ) / (d : ℝ) ≤
          Real.exp 1 * (4 * Real.log (K : ℝ) / ε ^ 2) / (d : ℝ)).trans_eq ?_
        dsimp only [s]; field_simp [hd_pos.ne', hε2_pos.ne']; ring
      exact h1.trans (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp s)) (by positivity))
    have hu2_le : u * u ≤ (8 * Real.exp 1 / ε ^ 2) * u :=
      sq u ▸ le_of_pow_le_pow_left₀ (by omega : d ≠ 0) (by positivity) hu2_pow
    exact hu_pow ▸ pow_le_pow_left₀ hu_pos.le (le_of_mul_le_mul_right hu2_le hu_pos) (2 * d)

private lemma sum_dyadic_Icc_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * (1 / 2 : ℝ) ^ k =
      2 - ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp), ih, pow_succ]; push_cast; ring
  linarith [h K, (by positivity : 0 ≤ ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K)]

/-- **Subsampling $L^2(\hat{P}_x)$-packing bound for VC-$d$ classes** ($d \ge 1$,
$0 < \varepsilon \le 1$): every finite $\varepsilon$-separated subset $C$ of the empirical
$L^2(\hat{P}_x)$ indicator image of $\mathcal{C}$ satisfies
$|C| \le (8 e / \varepsilon^2)^{2 d}$. -/
theorem HasVCDimLe.ncard_le_of_isSeparated_empiricalL2 {α κ : Type*} [Fintype κ] [Nonempty κ]
    {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d) (hd : 1 ≤ d) (x : κ → α)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {C : Set (EmpiricalL2 x)} (hCfin : C.Finite)
    (hCsub : C ⊆ (fun A : Set α ↦ toEmpiricalL2 x (A.indicator (1 : α → ℝ))) '' 𝒞)
    (hCsep : Metric.IsSeparated (Real.toNNReal ε) C) :
    (C.ncard : ℝ) ≤ (8 * Real.exp 1 / ε ^ 2) ^ (2 * d) := by
  classical
  let K : ℕ := C.ncard
  rcases le_or_gt K 1 with hK1 | hK2
  · have hbase : 1 ≤ 8 * Real.exp 1 / ε ^ 2 := (one_le_div (sq_pos_of_pos hε0)).mpr
      (by linarith [(sq_le_one_iff₀ hε0.le).mpr hε1, Real.one_le_exp (zero_le_one' ℝ)])
    exact ((Nat.cast_le.mpr hK1).trans_eq Nat.cast_one).trans (one_le_pow₀ hbase)
  · let F : Finset (EmpiricalL2 x) := hCfin.toFinset
    have hF_card : F.card = K := (Set.ncard_eq_toFinset_card C hCfin).symm
    choose rep hrep_mem hrep_eq using fun u : F ↦ hCsub (hCfin.mem_toFinset.mp u.property)
    let agree : F → F → Finset κ := fun u v ↦
      Finset.univ.filter fun i : κ ↦ (x i ∈ rep u) ↔ (x i ∈ rep v)
    have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    have hagree_lt : ∀ u v : F, u ≠ v →
        ((agree u v).card : ℝ) < (Fintype.card κ : ℝ) * (1 - ε ^ 2) := fun u v huv ↦ by
      have hed : ((Real.toNNReal ε : ℝ≥0) : ℝ≥0∞) < edist u.val v.val :=
        hCsep (hCfin.mem_toFinset.mp u.property) (hCfin.mem_toFinset.mp v.property)
            (Subtype.coe_ne_coe.mpr huv)
      rw [eDist_nnDist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal ε hε0.le,
        coe_nnDist, ← hrep_eq u, ← hrep_eq v, dist_toEmpiricalL2] at hed
      have hsq := (sq_lt_sq₀ hε0.le (empiricalL2Dist_nonneg _ _ _)).mpr hed
      rw [empiricalL2Dist_sq, empiricalExpectation_def] at hsq
      have hsum_eq : ∑ i : κ,
          ((rep u).indicator (1 : α → ℝ) (x i) - (rep v).indicator (1 : α → ℝ) (x i)) ^ 2 =
          (Fintype.card κ : ℝ) - ((agree u v).card : ℝ) := by
        have hterm : ∀ i : κ,
            ((rep u).indicator (1 : α → ℝ) (x i) - (rep v).indicator (1 : α → ℝ) (x i)) ^ 2 =
            (1 : ℝ) - if i ∈ agree u v then 1 else 0 := fun i ↦ by
          by_cases h1 : x i ∈ rep u <;> by_cases h2 : x i ∈ rep v <;> simp [agree, h1, h2]
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hsum_eq] at hsq
      have hmul := mul_lt_mul_of_pos_left hsq hcard_pos
      rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul] at hmul; linarith
    let m : ℕ := max d ⌈2 * Real.log (K : ℝ) / ε ^ 2⌉₊
    have hd_le_m : d ≤ m := le_max_left _ _
    have hm_ne : m ≠ 0 := (lt_of_lt_of_le hd hd_le_m).ne'
    let badTuples : F → F → Finset (Fin m → κ) :=
      fun u v ↦ Fintype.piFinset fun _ : Fin m ↦ agree u v
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hK2)
    have hbad_lt : ∀ u v : F, u ≠ v →
        ((badTuples u v).card : ℝ) < (Fintype.card κ : ℝ) ^ m * ((K : ℝ) ^ 2)⁻¹ :=
      fun u v huv ↦ by
      rw [show ((badTuples u v).card : ℝ) = ((agree u v).card : ℝ) ^ m by simp [badTuples]]
      have h1 : ((agree u v).card : ℝ) ^ m < (Fintype.card κ : ℝ) ^ m * (1 - ε ^ 2) ^ m :=
        (pow_lt_pow_left₀ (hagree_lt u v huv) (Nat.cast_nonneg _) hm_ne).trans_eq (mul_pow _ _ m)
      have h1_nn : 0 ≤ 1 - ε ^ 2 := sub_nonneg.mpr ((sq_le_one_iff₀ hε0.le).mpr hε1)
      have hle_exp : 1 - ε ^ 2 ≤ Real.exp (-ε ^ 2) := by linarith [Real.add_one_le_exp (-ε ^ 2)]
      have ha : (1 - ε ^ 2) ^ m ≤ Real.exp (-(m : ℝ) * ε ^ 2) :=
        (pow_le_pow_left₀ h1_nn hle_exp m).trans_eq (by rw [← exp_natCast_mul]; ring_nf)
      have hceil : 2 * Real.log (K : ℝ) ≤ (m : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε0)).mp
        ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right d _))
      have hexp_le : Real.exp (-(m : ℝ) * ε ^ 2) ≤ Real.exp (-2 * Real.log (K : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hexp_step : (1 - ε ^ 2) ^ m ≤ ((K : ℝ) ^ 2)⁻¹ := ha.trans (hexp_le.trans_eq <| by
        rw [show -2 * Real.log (K : ℝ) = -Real.log ((K : ℝ) ^ 2) by rw [Real.log_pow]; ring,
          Real.exp_neg, Real.exp_log (sq_pos_of_pos hK_pos)])
      exact h1.trans_le (mul_le_mul_of_nonneg_left hexp_step (by positivity))
    let opairs : Finset (F × F) := (Finset.univ : Finset F).offDiag
    have hopairs_ne : opairs.Nonempty := by
      obtain ⟨u, _, v, _, huv⟩ := Finset.one_lt_card.mp
        (by simp [hF_card]; omega : 1 < (Finset.univ : Finset F).card)
      exact ⟨(u, v), Finset.mem_offDiag.mpr ⟨Finset.mem_univ u, Finset.mem_univ v, huv⟩⟩
    have hopairs_le : (opairs.card : ℝ) ≤ (K : ℝ) ^ 2 := by
      have hsub := Finset.card_le_card (show opairs ⊆ Finset.univ ×ˢ Finset.univ from
        fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      rw [Finset.card_product, Finset.card_univ, Fintype.card_coe, hF_card, ← sq] at hsub
      exact_mod_cast hsub
    let allBad : Finset (Fin m → κ) := opairs.biUnion fun p ↦ badTuples p.1 p.2
    have hallBad_lt : allBad.card < (Finset.univ : Finset (Fin m → κ)).card := by
      rw [← Nat.cast_lt (α := ℝ)]
      have hbi : (allBad.card : ℝ) ≤ ∑ p ∈ opairs, ((badTuples p.1 p.2).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have hsum := Finset.sum_lt_sum_of_nonempty hopairs_ne
        fun p hp ↦ hbad_lt p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have hrhs : (opairs.card : ℝ) * ((Fintype.card κ : ℝ) ^ m * ((K : ℝ) ^ 2)⁻¹) ≤
          (Fintype.card κ : ℝ) ^ m :=
        (mul_le_mul_of_nonneg_right hopairs_le (by positivity)).trans_eq (by
          field_simp [hK_pos.ne'])
      exact (hbi.trans_lt (hsum.trans_le hrhs)).trans_eq (by simp)
    obtain ⟨w, _, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_lt
    let trOf : F → Finset (Fin m) := fun u ↦ Finset.univ.filter fun j : Fin m ↦ x (w j) ∈ rep u
    have htr_inj : Function.Injective trOf := fun u v heq ↦ by
      by_contra huv
      refine hw_not (Finset.mem_biUnion.mpr ⟨(u, v),
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ u, Finset.mem_univ v, huv⟩,
        Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩)
      simpa [trOf] using Finset.ext_iff.mp heq j
    have htr_sub : Finset.univ.map ⟨trOf, htr_inj⟩ ⊆ tupleTrace 𝒞 (x ∘ w) := fun _ hs ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hs; exact filter_mem_tupleTrace (hrep_mem u) (x ∘ w)
    have hK_le_tr : K ≤ (tupleTrace 𝒞 (x ∘ w)).card := by
      simpa [hF_card] using Finset.card_le_card htr_sub
    have hK_le_sum : (K : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d :=
      (Nat.cast_le.mpr (hK_le_tr.trans (hvc.card_tupleTrace_fin_le_sum_choose m (x ∘ w)))).trans
        (by simpa using sum_choose_le_exp_mul_div_pow hd hd_le_m)
    exact nat_le_eight_exp_div_sq_pow hK2 hd hε0 hε1 hK_le_sum

/-- Empirical $L^2(\hat{P}_x)$ packing number bound $(8 e / \varepsilon^2)^{2 d}$ for arbitrary
(possibly uncountable) VC-$d$ indicator classes ($d \ge 1$, $0 < \varepsilon \le 1$). -/
theorem HasVCDimLe.packingNumber_empiricalL2_indicatorClass_le {α κ : Type*} [Fintype κ]
    [Nonempty κ] {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d) (hd : 1 ≤ d) (x : κ → α)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (Metric.packingNumber (Real.toNNReal ε) (toEmpiricalL2 x '' indicatorClass 𝒞) : ℝ≥0∞) ≤
      ENNReal.ofReal ((8 * Real.exp 1 / ε ^ 2) ^ (2 * d)) := by
  refine TauCeti.packingNumber_le_of_forall_finset_card_le ENNReal.ofReal_ne_top fun s hs hsep ↦ ?_
  have hs_sub : (s : Set (EmpiricalL2 x)) ⊆
      (fun A : Set α ↦ toEmpiricalL2 x (A.indicator (1 : α → ℝ))) '' 𝒞 := by
    rwa [indicatorClass_def, ← Set.image_comp] at hs
  have hncard := hvc.ncard_le_of_isSeparated_empiricalL2 hd x hε0 hε1 s.finite_toSet hs_sub hsep
  rw [Set.ncard_coe_finset] at hncard
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hncard

/-- Empirical $L^2(\hat{P}_x)$ covering number bound $(8 e / \varepsilon^2)^{2 d}$ for arbitrary
(possibly uncountable) VC-$d$ indicator classes ($d \ge 1$, $0 < \varepsilon \le 1$). -/
theorem HasVCDimLe.coveringNumber_empiricalL2_indicatorClass_le {α κ : Type*} [Fintype κ]
    [Nonempty κ] {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d) (hd : 1 ≤ d) (x : κ → α)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' indicatorClass 𝒞) : ℝ≥0∞) ≤
      ENNReal.ofReal ((8 * Real.exp 1 / ε ^ 2) ^ (2 * d)) :=
  (ENat.toENNReal_le.mpr (Metric.coveringNumber_le_packingNumber _ _)).trans
    (hvc.packingNumber_empiricalL2_indicatorClass_le hd x hε0 hε1)

/-- Universal constant $24 \sqrt{2 \log(128 e)}$ governing the log-free Dudley–VC empirical
discrepancy bound. -/
def vcDudleyConst : ℝ := 24 * √(2 * Real.log (128 * Real.exp 1))

/-- Definitional expansion of `vcDudleyConst`. -/
lemma vcDudleyConst_def : vcDudleyConst = 24 * √(2 * Real.log (128 * Real.exp 1)) := rfl

/-- Strict positivity of `vcDudleyConst`. -/
theorem vcDudleyConst_pos : 0 < vcDudleyConst := by
  rw [vcDudleyConst_def]
  have hgt : 1 < 128 * Real.exp 1 := by linarith [Real.one_le_exp (zero_le_one' ℝ)]
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos zero_lt_two (Real.log_pos hgt)))

private lemma sqrt_log_two_mul_cov_vc_dyadic_le {α κ : Type*} [Fintype κ] [Nonempty κ]
    {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d) (hd : 1 ≤ d) (x : κ → α)
    {S : Finset (EmpiricalL2 x)} (h0S : (0 : EmpiricalL2 x) ∈ S)
    (hS_sub : (S : Set (EmpiricalL2 x)) ⊆ insert (0 : EmpiricalL2 x)
      ((fun A : Set α ↦ toEmpiricalL2 x (A.indicator (1 : α → ℝ))) '' 𝒞))
    {k : ℕ} (hk : 1 ≤ k) :
    √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ((1 : ℝ) / 2 ^ k))
      (S : Set (EmpiricalL2 x))).toNat : ℝ))) ≤
      √(2 * Real.log (128 * Real.exp 1)) * √(d : ℝ) * (k : ℝ) := by
  let r : ℝ≥0 := Real.toNNReal ((1 : ℝ) / 2 ^ k)
  have hε0 : 0 < (1 : ℝ) / 2 ^ k := by positivity
  have hε1 : (1 : ℝ) / 2 ^ k ≤ 1 := div_le_one_of_le₀
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)
  have hpack_ne : Metric.packingNumber r (S : Set (EmpiricalL2 x)) ≠ ⊤ :=
    ((Metric.packingNumber_le_encard_self _).trans_lt (Set.encard_lt_top_iff.mpr S.finite_toSet)).ne
  obtain ⟨C, hCS, hC_fin, hC_sep, hC_enc⟩ := Metric.exists_set_encard_eq_packingNumber hpack_ne
  have hcov_le : Metric.coveringNumber r (S : Set (EmpiricalL2 x)) ≤ (C.ncard : ℕ∞) :=
    (Metric.coveringNumber_le_packingNumber r _).trans
      (hC_enc.symm.trans hC_fin.cast_ncard_eq.symm).le
  have htoNat_le : (Metric.coveringNumber r (S : Set (EmpiricalL2 x))).toNat ≤ C.ncard := by
    simpa using ENat.toNat_le_toNat hcov_le (ENat.natCast_ne_top C.ncard)
  have hdiff_sub : C \ {0} ⊆
      (fun A : Set α ↦ toEmpiricalL2 x (A.indicator (1 : α → ℝ))) '' 𝒞 := fun u hu ↦ by
    rcases hS_sub (hCS hu.1) with rfl | hmem; exacts [False.elim (hu.2 rfl), hmem]
  have hdiff_bd := hvc.ncard_le_of_isSeparated_empiricalL2 hd x hε0 hε1 hC_fin.sdiff
    hdiff_sub (hC_sep.subset Set.sdiff_subset)
  rw [one_div, inv_pow, div_inv_eq_mul,
    show ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by rw [← pow_mul, mul_comm, pow_mul]; norm_num] at hdiff_bd
  have hC_ncard_le : C.ncard ≤ (C \ {0}).ncard + 1 :=
    (Set.ncard_le_ncard (Set.subset_insert_sdiff_singleton 0 C) (hC_fin.sdiff.insert 0)).trans
      (Set.ncard_insert_le 0 _)
  have hpow_ge1 : 1 ≤ (8 * Real.exp 1 * (4 : ℝ) ^ k) ^ (2 * d) := one_le_pow₀
    (by nlinarith [one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 4),
      Real.one_le_exp (zero_le_one' ℝ)])
  have h2cov_le : 2 * ((Metric.coveringNumber r (S : Set (EmpiricalL2 x))).toNat : ℝ) ≤
      (128 * Real.exp 1) ^ (k * (2 * d)) := by
    have hstep1 : 2 * ((Metric.coveringNumber r (S : Set (EmpiricalL2 x))).toNat : ℝ) ≤
        4 * (8 * Real.exp 1 * (4 : ℝ) ^ k) ^ (2 * d) := by
      have hc1 : ((Metric.coveringNumber r (S : Set (EmpiricalL2 x))).toNat : ℝ) ≤ C.ncard :=
        Nat.cast_le.mpr htoNat_le
      have hc2 : (C.ncard : ℝ) ≤ ((C \ {0}).ncard : ℝ) + 1 := by exact_mod_cast hC_ncard_le
      linarith
    have hstep2 : 4 * (8 * Real.exp 1 * (4 : ℝ) ^ k) ^ (2 * d) ≤
        (32 * Real.exp 1 * (4 : ℝ) ^ k) ^ (2 * d) := by
      have h4pow : (4 : ℝ) ≤ (4 : ℝ) ^ (2 * d) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : 1 ≤ 2 * d)
      exact (mul_le_mul_of_nonneg_right h4pow (by positivity)).trans_eq (by rw [← mul_pow]; ring_nf)
    have hstep3 : (32 * Real.exp 1 * (4 : ℝ) ^ k) ^ (2 * d) ≤
        (128 * Real.exp 1) ^ (k * (2 * d)) := by
      have h32 : 32 * Real.exp 1 ≤ (32 * Real.exp 1) ^ k := by
        simpa using pow_le_pow_right₀
          (by linarith [Real.one_le_exp (zero_le_one' ℝ)] : 1 ≤ 32 * Real.exp 1) hk
      have h32_4 : 32 * Real.exp 1 * (4 : ℝ) ^ k ≤ (128 * Real.exp 1) ^ k :=
        (mul_le_mul_of_nonneg_right h32 (by positivity)).trans_eq (by rw [← mul_pow]; ring_nf)
      rw [pow_mul (128 * Real.exp 1) k (2 * d)]
      exact pow_le_pow_left₀ (by positivity) h32_4 (2 * d)
    exact hstep1.trans (hstep2.trans hstep3)
  have hcov_pos : 0 < ((Metric.coveringNumber r (S : Set (EmpiricalL2 x))).toNat : ℝ) := by
    have hpos' : 0 < Metric.coveringNumber r (S : Set (EmpiricalL2 x)) :=
      Metric.coveringNumber_pos_iff.mpr ⟨0, h0S⟩
    have hne_top : Metric.coveringNumber r (S : Set (EmpiricalL2 x)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top C.ncard) hcov_le
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦
      hpos'.ne' ((ENat.natCast_toNat hne_top).symm.trans (by rw [h0]; rfl)))
  have hlog_le : Real.log (2 * ((Metric.coveringNumber r (S : Set (EmpiricalL2 x))).toNat : ℝ)) ≤
      (2 * Real.log (128 * Real.exp 1)) * (d : ℝ) * (k : ℝ) :=
    (Real.log_le_log (by positivity) h2cov_le).trans_eq (by rw [Real.log_pow]; push_cast; ring)
  have hc_nn : 0 ≤ 2 * Real.log (128 * Real.exp 1) :=
    mul_nonneg zero_le_two (Real.log_nonneg (by linarith [Real.one_le_exp (zero_le_one' ℝ)]))
  have hsqrt_le := Real.sqrt_le_sqrt hlog_le
  rw [Real.sqrt_mul (mul_nonneg hc_nn (Nat.cast_nonneg d)), Real.sqrt_mul hc_nn] at hsqrt_le
  refine hsqrt_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (Nat.cast_nonneg k), Real.sq_sqrt (Nat.cast_nonneg k)]
  nlinarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)]

/-- **Log-free Dudley–VC empirical Rademacher bound** ($d \ge 1$): for any (possibly uncountable)
set family $\mathcal{C} \subseteq \mathcal{P}(\alpha)$ with `HasVCDimLe 𝒞 d` and any sample
$x : \kappa \to \alpha$ over a nonempty finite index type $\kappa$,
$\widehat{\mathfrak{R}}_x^{\mathrm{abs}}(\mathcal{I}_{\mathcal{C}}) \le
(\mathrm{vcDudleyConst} / 2) \sqrt{d / |\kappa|}$. -/
theorem HasVCDimLe.absEmpiricalRademacherComplexity_indicatorClass_le_vcDudleyConst {α κ : Type*}
    [Fintype κ] [Nonempty κ] {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d) (hd : 1 ≤ d)
    (x : κ → α) :
    absEmpiricalRademacherComplexity (indicatorClass 𝒞) x ≤
      (vcDudleyConst / 2) * √((d : ℝ) / Fintype.card κ) := by
  classical
  let 𝒞_fin : Finset (Set α) :=
    (tupleTrace 𝒞 x).attach.image fun s ↦ Classical.choose (mem_tupleTrace_iff.mp s.property)
  let ℱx : Finset (α → ℝ) := insert 0 (𝒞_fin.image fun A ↦ A.indicator (1 : α → ℝ))
  have h0 : (0 : α → ℝ) ∈ ℱx := Finset.mem_insert_self 0 _
  have hle_fin : absEmpiricalRademacherComplexity (indicatorClass 𝒞) x ≤
      absEmpiricalRademacherComplexity (ℱx : Set (α → ℝ)) x := by
    rcases 𝒞.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
    · rw [indicatorClass_empty, absEmpiricalRademacherComplexity_empty]
      exact absEmpiricalRademacherComplexity_nonneg _ _
    · rw [absEmpiricalRademacherComplexity_def, absEmpiricalRademacherComplexity_def]
      refine Finset.expect_le_expect fun ε _ ↦ ?_
      rw [← Finset.sup'_eq_csSup_image ℱx ⟨0, h0⟩]
      refine csSup_le ((indicatorClass_nonempty_iff.mpr ⟨A₀, hA₀⟩).image _) ?_
      rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      let sA : Finset κ := Finset.univ.filter fun i : κ ↦ x i ∈ A
      have hsA : sA ∈ tupleTrace 𝒞 x := filter_mem_tupleTrace hA x
      let A' : Set α := Classical.choose (mem_tupleTrace_iff.mp hsA)
      have hA'_spec := Classical.choose_spec (mem_tupleTrace_iff.mp hsA)
      have hf'_mem : A'.indicator (1 : α → ℝ) ∈ ℱx := Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨A', Finset.mem_image.mpr ⟨⟨sA, hsA⟩, Finset.mem_attach _ _, rfl⟩,
          rfl⟩)
      have heval : ∀ i : κ, A'.indicator (1 : α → ℝ) (x i) = A.indicator (1 : α → ℝ) (x i) :=
        fun i ↦ by
          have hiff : x i ∈ A' ↔ x i ∈ A := (hA'_spec.2 i).symm.trans (by simp [sA])
          by_cases hi : x i ∈ A <;> simp [hi, hiff.mpr, mt hiff.mp]
      simpa only [heval] using Finset.le_sup' (s := ℱx) (fun g : α → ℝ ↦
        |(Fintype.card κ : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * g (x i)|) hf'_mem
  refine hle_fin.trans ?_
  have hdiam : ∀ f ∈ ℱx, ∀ g ∈ ℱx, empiricalL2Dist x f g ≤ 1 := fun f hf g hg ↦ by
    have h01 : ∀ h ∈ ℱx, ∀ a, 0 ≤ h a ∧ h a ≤ 1 := fun h hh a ↦ by
      rcases Finset.mem_insert.mp hh with rfl | hh'; · exact ⟨le_rfl, zero_le_one⟩
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hh'; by_cases ha : a ∈ A <;> simp [ha]
    rw [← sq_le_sq₀ (empiricalL2Dist_nonneg _ _ _) zero_le_one, empiricalL2Dist_sq, one_pow]
    exact (empiricalExpectation_mono (g := fun _ ↦ (1 : ℝ)) fun i ↦
      by nlinarith [h01 f hf (x i), h01 g hg (x i)]).trans_eq (empiricalExpectation_const x 1)
  let Z : EmpiricalL2 x → (κ → ℝ) → ℝ :=
    fun u ↦ normalizedRademacherProcess x ((toEmpiricalL2 x).symm u)
  let S : Finset (EmpiricalL2 x) := ℱx.map (toEmpiricalL2 x).toEmbedding
  have h0S : (0 : EmpiricalL2 x) ∈ S := Finset.mem_map.mpr ⟨0, h0, rfl⟩
  have hS : S.Nonempty := ⟨0, h0S⟩
  have hS_sub : (S : Set (EmpiricalL2 x)) ⊆ insert (0 : EmpiricalL2 x)
      ((fun A : Set α ↦ toEmpiricalL2 x (A.indicator (1 : α → ℝ))) '' 𝒞) := by
    rintro _ hu; obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
    rcases Finset.mem_insert.mp hf with rfl | hf'; · exact Set.mem_insert 0 _
    obtain ⟨A, hA_fin, rfl⟩ := Finset.mem_image.mp hf'
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hA_fin
    exact Set.mem_insert_of_mem _ ⟨_, (Classical.choose_spec
        (mem_tupleTrace_iff.mp s.property)).1, rfl⟩
  let B : ℝ := 2 * √(2 * Real.log (128 * Real.exp 1)) * √(d : ℝ)
  have hstep : ∀ K : ℕ, ∫ ω, S.sup' hS (fun u ↦ |Z u ω - Z 0 ω|)
      ∂(Measure.pi fun _ : κ ↦ TauCeti.Probability.rademacherMeasure) ≤
      6 * B + √(2 * Real.log (2 * S.card)) * (1 / 2 : ℝ) ^ K := fun K ↦ by
    have hdy := (isSubgaussianIncrementProcess_normalizedRademacherProcess
      x).integral_sup'_abs_sub_le_dyadicSum hS h0S zero_lt_one (fun u hu v hv ↦ by
        obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hu; obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hv
        exact hdiam f hf g hg) K
    rw [NNReal.coe_one, mul_one, one_mul] at hdy
    have hsum_le : ∑ k ∈ Finset.Icc 1 K, ((1 : ℝ) / 2 ^ k) * √(Real.log (2 *
        ((Metric.coveringNumber (Real.toNNReal ((1 : ℝ) / 2 ^ k))
          (S : Set (EmpiricalL2 x))).toNat : ℝ))) ≤ B := calc
      _ ≤ ∑ k ∈ Finset.Icc 1 K, ((1 : ℝ) / 2 ^ k) *
            (√(2 * Real.log (128 * Real.exp 1)) * √(d : ℝ) * (k : ℝ)) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (sqrt_log_two_mul_cov_vc_dyadic_le hvc hd x h0S hS_sub (Finset.mem_Icc.mp hk).1)
            (by positivity)
      _ = √(2 * Real.log (128 * Real.exp 1)) * √(d : ℝ) *
            ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * (1 / 2 : ℝ) ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [one_div_pow]; ring
      _ ≤ √(2 * Real.log (128 * Real.exp 1)) * √(d : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left (sum_dyadic_Icc_le K) (by positivity)
      _ = B := by dsimp [B]; ring
    refine hdy.trans (le_of_le_of_eq
      (add_le_add (mul_le_mul_of_nonneg_left hsum_le (by norm_num)) le_rfl) ?_)
    rw [one_div_pow]; ring
  have hlim : ∫ ω, S.sup' hS (fun u ↦ |Z u ω - Z 0 ω|)
      ∂(Measure.pi fun _ : κ ↦ TauCeti.Probability.rademacherMeasure) ≤ 6 * B :=
    ge_of_tendsto (f := fun K : ℕ ↦ 6 * B + √(2 * Real.log (2 * S.card)) * (1 / 2 : ℝ) ^ K)
      (by simpa using tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul _)) (Eventually.of_forall hstep)
  have hbr := integral_pi_rademacherMeasure_eq_expect (κ := κ)
    (fun ω ↦ S.sup' hS (fun u ↦ |Z u ω - Z 0 ω|))
  dsimp only at hbr; rw [hbr] at hlim
  have hc : 0 ≤ (√(Fintype.card κ : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hinv_eq : ((Fintype.card κ : ℕ) : ℝ)⁻¹ =
      (√(Fintype.card κ : ℝ))⁻¹ * (√(Fintype.card κ : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [absEmpiricalRademacherComplexity_def]
  have h1 : ∀ ε : κ → ℤˣ, sSup ((fun f : α → ℝ ↦ |(Fintype.card κ : ℝ)⁻¹ *
      ∑ i, ((ε i : ℤ) : ℝ) * f (x i)|) '' (ℱx : Set _)) ≤ (√(Fintype.card κ : ℝ))⁻¹ * S.sup' hS
        (fun u ↦ |Z u (fun i ↦ ((ε i : ℤ) : ℝ)) - Z 0 (fun i ↦ ((ε i : ℤ) : ℝ))|) := fun ε ↦ by
    rw [← Finset.sup'_eq_csSup_image ℱx ⟨0, h0⟩]
    refine Finset.sup'_le ⟨0, h0⟩ _ fun f hf ↦ ?_
    have heq_f : |(Fintype.card κ : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)| =
        (√(Fintype.card κ : ℝ))⁻¹ * |Z (toEmpiricalL2 x f) (fun i ↦ ((ε i : ℤ) : ℝ)) -
          Z 0 (fun i ↦ ((ε i : ℤ) : ℝ))| := by
      have hZ0 : Z 0 (fun i ↦ ((ε i : ℤ) : ℝ)) = 0 := by simp [Z, normalizedRademacherProcess_def]
      rw [hZ0, sub_zero]; simp only [Z, Equiv.symm_apply_apply, normalizedRademacherProcess_def]
      rw [hinv_eq, mul_assoc, abs_mul, abs_of_nonneg hc]
    rw [heq_f]; exact mul_le_mul_of_nonneg_left (Finset.le_sup' (s := S) (fun u ↦
      |Z u (fun i ↦ ((ε i : ℤ) : ℝ)) - Z 0 (fun i ↦ ((ε i : ℤ) : ℝ))|)
      (Finset.mem_map.mpr ⟨f, hf, rfl⟩)) hc
  refine ((Finset.expect_le_expect fun ε _ ↦ h1 ε).trans_eq (Finset.mul_expect _ _ _).symm).trans
    ((mul_le_mul_of_nonneg_left hlim hc).trans_eq ?_)
  rw [vcDudleyConst_def, Real.sqrt_div (Nat.cast_nonneg d), div_eq_mul_inv]; dsimp only [B]; ring

/-- One-sided log-free Dudley–VC empirical Rademacher bound ($d \ge 1$). -/
theorem HasVCDimLe.empiricalRademacherComplexity_indicatorClass_le_sqrt_div {α κ : Type*}
    [Fintype κ] [Nonempty κ] {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d) (hd : 1 ≤ d)
    (x : κ → α) :
    empiricalRademacherComplexity (indicatorClass 𝒞) x ≤
      (vcDudleyConst / 2) * √((d : ℝ) / Fintype.card κ) :=
  (empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity
    ⟨1, fun _ hf i ↦ abs_le_one_of_mem_indicatorClass hf (x i)⟩).trans
    (hvc.absEmpiricalRademacherComplexity_indicatorClass_le_vcDudleyConst hd x)

section VCProbabilityBounds
variable {α κ : Type*} [MeasurableSpace α] [Fintype κ] [Nonempty κ]

/-- Log-free Dudley–VC population Rademacher bound for countable measurable VC-$d$ classes
($d \ge 1$). -/
theorem HasVCDimLe.absPopulationRademacherComplexity_indicatorClass_le_vcDudleyConst (P : Measure α)
    [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d) (hd : 1 ≤ d)
    (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) :
    absPopulationRademacherComplexity κ P (indicatorClass 𝒞) ≤
      (vcDudleyConst / 2) * √((d : ℝ) / Fintype.card κ) := by
  rw [absPopulationRademacherComplexity_def]
  refine (integral_mono
    (integrable_absEmpiricalRademacherComplexity_of_bdd P hcount.indicatorClass
      (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) zero_le_one
      (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a))
    (integrable_const _)
    (fun x ↦ hvc.absEmpiricalRademacherComplexity_indicatorClass_le_vcDudleyConst hd x)).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

/-- **Log-free Dudley–VC expected uniform discrepancy bound** ($d \ge 1$): for any probability
measure $P$ on $\alpha$, nonempty finite index type $\kappa$, and countable measurable family
$\mathcal{C}$ with `HasVCDimLe 𝒞 d`,
$\mathbb{E}_{P^{\otimes \kappa}}\|\hat{P}_X - P\|_{\mathcal{I}_{\mathcal{C}}} \le
\mathrm{vcDudleyConst} \sqrt{d / |\kappa|}$. -/
theorem HasVCDimLe.integral_empiricalSupDiscrepancy_indicatorClass_le_vcDudleyConst (P : Measure α)
    [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d) (hd : 1 ≤ d)
    (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) :
    ∫ x : κ → α, empiricalSupDiscrepancy P (indicatorClass 𝒞) x ∂Measure.pi (fun _ : κ ↦ P) ≤
      vcDudleyConst * √((d : ℝ) / Fintype.card κ) :=
  ((integral_empiricalSupDiscrepancy_le_two_mul_of_bdd P hcount.indicatorClass
    (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) zero_le_one
    (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a)).trans
    (mul_le_mul_of_nonneg_left
      (hvc.absPopulationRademacherComplexity_indicatorClass_le_vcDudleyConst P hd hcount hmeas)
      zero_le_two)).trans_eq (by ring)

/-- **Log-free Dudley–VC Gaussian tail bound** ($d \ge 1$): for every $t \ge 0$,
$P^{\otimes \kappa}(\|\hat{P}_X - P\|_{\mathcal{I}_{\mathcal{C}}} \ge
\mathrm{vcDudleyConst} \sqrt{d / |\kappa|} + t) \le \exp(-2 |\kappa| t^2)$. -/
theorem HasVCDimLe.measureReal_empiricalSupDiscrepancy_indicatorClass_ge_sqrt_div_le
    (P : Measure α) [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d)
    (hd : 1 ≤ d) (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : κ ↦ P).real {x : κ → α |
      vcDudleyConst * √((d : ℝ) / Fintype.card κ) + t ≤
        empiricalSupDiscrepancy P (indicatorClass 𝒞) x} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * t ^ 2) := by
  have hmean := hvc.integral_empiricalSupDiscrepancy_indicatorClass_le_vcDudleyConst (κ := κ) P hd
    hcount hmeas
  have hint : ∀ f ∈ indicatorClass 𝒞, Integrable f P := fun f hf ↦
    (integrable_const (1 : ℝ)).mono'
      (measurable_of_mem_indicatorClass hmeas hf).aestronglyMeasurable
      (ae_of_all P fun a ↦ (Real.norm_eq_abs _).trans_le (abs_le_one_of_mem_indicatorClass hf a))
  have hsub : {x : κ → α | vcDudleyConst * √((d : ℝ) / Fintype.card κ) + t ≤
      empiricalSupDiscrepancy P (indicatorClass 𝒞) x} ⊆
      {x : κ → α | t ≤ empiricalSupDiscrepancy P (indicatorClass 𝒞) x -
        ∫ y, empiricalSupDiscrepancy P (indicatorClass 𝒞) y ∂Measure.pi (fun _ : κ ↦ P)} :=
    fun _ hx ↦ by dsimp at hx ⊢; linarith
  refine (measureReal_mono hsub).trans ?_
  simpa using measureReal_empiricalSupDiscrepancy_sub_ge_le_of_osc (κ := κ) P hcount.indicatorClass
    (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) hint zero_lt_one
    (fun _ hf a b ↦ abs_sub_le_one_of_mem_indicatorClass hf a b) ht

end VCProbabilityBounds

/-- Strictly positive expected empirical discrepancy for the VC-$0$ singleton class
$\{(-\infty, 0]\}$ under `TauCeti.Probability.rademacherMeasure` over every nonempty finite index
type $\kappa$. -/
theorem integral_empiricalSupDiscrepancy_singleton_Iic_zero_rademacher_pos
    {κ : Type*} [Fintype κ] [Nonempty κ] :
    0 < ∫ x : κ → ℝ, empiricalSupDiscrepancy TauCeti.Probability.rademacherMeasure
      (indicatorClass ({Set.Iic (0 : ℝ)} : Set (Set ℝ))) x
      ∂Measure.pi (fun _ : κ ↦ TauCeti.Probability.rademacherMeasure) := by
  classical
  rw [integral_pi_rademacherMeasure_eq_expect, Fintype.expect_eq_sum_div_card]
  refine div_pos ?_ (Nat.cast_pos.mpr Fintype.card_pos)
  have hmean : ∫ a, (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) a
      ∂TauCeti.Probability.rademacherMeasure = 1 / 2 := by
    rw [TauCeti.Probability.integral_rademacherMeasure]
    norm_num [Set.indicator_of_mem, Set.indicator_of_notMem]
  have hpos_one : 0 < empiricalSupDiscrepancy TauCeti.Probability.rademacherMeasure
      (indicatorClass ({Set.Iic (0 : ℝ)} : Set (Set ℝ))) (fun _ : κ ↦ (((1 : ℤˣ) : ℤ) : ℝ)) := by
    rw [indicatorClass_singleton, empiricalSupDiscrepancy_singleton, hmean,
      empiricalExpectation_const_sample]
    norm_num [Set.indicator_of_notMem]
  have hle_sum := Finset.single_le_sum
    (f := fun ε : κ → ℤˣ ↦ empiricalSupDiscrepancy TauCeti.Probability.rademacherMeasure
      (indicatorClass ({Set.Iic (0 : ℝ)} : Set (Set ℝ))) (fun i ↦ (((ε i : ℤˣ) : ℤ) : ℝ)))
    (fun _ _ ↦ empiricalSupDiscrepancy_nonneg _ _ _) (Finset.mem_univ (fun _ : κ ↦ (1 : ℤˣ)))
  exact lt_of_lt_of_le hpos_one hle_sum

/-- **Sharpness of `1 ≤ d` in the log-free $\sqrt{d / |\kappa|}$ VC bound**: the singleton class
$\{(-\infty, 0]\}$ on $\mathbb{R}$ is countable, measurable, and satisfies `HasVCDimLe _ 0`, yet
under `TauCeti.Probability.rademacherMeasure` its expected discrepancy is strictly positive (equal
to $1/2$ at $|\kappa| = 1$), whereas $C \sqrt{0 / |\kappa|} = 0$ for every constant $C \in
\mathbb{R}$. -/
theorem exists_vcDim_zero_discrepancy_sharpness :
    ∃ (P : Measure ℝ) (𝒞 : Set (Set ℝ)),
      IsProbabilityMeasure P ∧ 𝒞.Countable ∧ (∀ C ∈ 𝒞, MeasurableSet C) ∧ HasVCDimLe 𝒞 0 ∧
      ∫ x : Fin 1 → ℝ, empiricalSupDiscrepancy P (indicatorClass 𝒞) x
        ∂Measure.pi (fun _ : Fin 1 ↦ P) = 1 / 2 ∧
      ∀ (κ : Type*) [Fintype κ] [Nonempty κ] (C : ℝ),
        C * √((0 : ℝ) / Fintype.card κ) <
          ∫ x : κ → ℝ, empiricalSupDiscrepancy P (indicatorClass 𝒞) x
            ∂Measure.pi (fun _ : κ ↦ P) := by
  refine ⟨TauCeti.Probability.rademacherMeasure, {Set.Iic (0 : ℝ)}, inferInstance,
    (Set.finite_singleton _).countable, ?_, hasVCDimLe_singleton _ 0, ?_, ?_⟩
  · rintro _ rfl; exact measurableSet_Iic
  · have hmean : ∫ a, (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) a
        ∂TauCeti.Probability.rademacherMeasure = 1 / 2 := by
      rw [TauCeti.Probability.integral_rademacherMeasure]
      norm_num [Set.indicator_of_mem, Set.indicator_of_notMem]
    have hconst : ∀ x : Fin 1 → ℝ,
        empiricalSupDiscrepancy TauCeti.Probability.rademacherMeasure
          (indicatorClass ({Set.Iic (0 : ℝ)} : Set (Set ℝ))) x = 1 / 2 := fun x ↦ by
      rw [indicatorClass_singleton, empiricalSupDiscrepancy_singleton, hmean,
        empiricalExpectation_def, Fintype.card_fin, Fin.sum_univ_one]
      by_cases hx : x 0 ≤ 0
      · simp [hx]; norm_num
      · simp [hx]
    simp_rw [hconst]; rw [integral_const, probReal_univ, one_smul]
  · intro κ _ _ C
    simpa using integral_empiricalSupDiscrepancy_singleton_Iic_zero_rademacher_pos (κ := κ)

end VCDudleyChaining

/-! ### 2. Lower Orthants in `Fin d → ℝ`, Exact VC Dimension, and Equation `\eqref{eq:VC}` -/

section LowerOrthants

/-- Closed lower orthant $(-\infty, t_0] \times \cdots \times (-\infty, t_{d-1}] \subseteq
\mathbb{R}^d$ with upper corner $t : \mathrm{Fin}\,d \to \mathbb{R}$. -/
def piLowerOrthant {d : ℕ} (t : Fin d → ℝ) : Set (Fin d → ℝ) := Set.univ.pi fun j ↦ Set.Iic (t j)

/-- Definitional expansion of `piLowerOrthant`. -/
lemma piLowerOrthant_def {d : ℕ} (t : Fin d → ℝ) :
    piLowerOrthant t = Set.univ.pi fun j ↦ Set.Iic (t j) := rfl

/-- Coordinatewise membership characterization for `piLowerOrthant`. -/
@[simp, grind =] theorem mem_piLowerOrthant_iff {d : ℕ} {t x : Fin d → ℝ} :
    x ∈ piLowerOrthant t ↔ ∀ j : Fin d, x j ≤ t j := by
  simp only [piLowerOrthant_def, Set.mem_univ_pi, Set.mem_Iic]

/-- Every `piLowerOrthant t` is closed in `Fin d → ℝ`. -/
theorem isClosed_piLowerOrthant {d : ℕ} (t : Fin d → ℝ) : IsClosed (piLowerOrthant t) :=
  isClosed_set_pi fun _ _ ↦ isClosed_Iic

/-- Every `piLowerOrthant t` is Borel measurable in `Fin d → ℝ`. -/
theorem measurableSet_piLowerOrthant {d : ℕ} (t : Fin d → ℝ) : MeasurableSet (piLowerOrthant t) :=
  (isClosed_piLowerOrthant t).measurableSet

/-- In dimension $d = 0$, every lower orthant equals `Set.univ`. -/
@[simp] theorem piLowerOrthant_zero_dim (t : Fin 0 → ℝ) : piLowerOrthant t = Set.univ := by
  ext x; simp

/-- Every corner $t$ belongs to its own `piLowerOrthant t`. -/
theorem self_mem_piLowerOrthant {d : ℕ} (t : Fin d → ℝ) : t ∈ piLowerOrthant t :=
  mem_piLowerOrthant_iff.mpr fun _ ↦ le_rfl

/-- Coordinatewise monotonicity $s \le t \implies \mathrm{piLowerOrthant}(s) \subseteq
\mathrm{piLowerOrthant}(t)$. -/
theorem piLowerOrthant_mono {d : ℕ} {s t : Fin d → ℝ} (hst : s ≤ t) :
    piLowerOrthant s ⊆ piLowerOrthant t :=
  fun _ hx ↦ mem_piLowerOrthant_iff.mpr fun j ↦ (mem_piLowerOrthant_iff.mp hx j).trans (hst j)

/-- Intersection of two lower orthants equals the lower orthant at the coordinatewise infimum. -/
@[simp] theorem piLowerOrthant_inf {d : ℕ} (s t : Fin d → ℝ) :
    piLowerOrthant (s ⊓ t) = piLowerOrthant s ∩ piLowerOrthant t := by ext x; simp [forall_and]

/-- Family $\mathcal{O}_d := \{\mathrm{piLowerOrthant}(t) : t \in \mathbb{R}^d\}$ of all closed
lower orthants in `Fin d → ℝ`. -/
def lowerOrthants (d : ℕ) : Set (Set (Fin d → ℝ)) := Set.range (piLowerOrthant (d := d))

/-- Definitional expansion of `lowerOrthants`. -/
lemma lowerOrthants_def (d : ℕ) : lowerOrthants d = Set.range (piLowerOrthant (d := d)) := rfl

/-- Membership characterization for `lowerOrthants d`. -/
@[simp, grind =] theorem mem_lowerOrthants_iff {d : ℕ} {B : Set (Fin d → ℝ)} :
    B ∈ lowerOrthants d ↔ ∃ t : Fin d → ℝ, piLowerOrthant t = B := Iff.rfl

/-- Every `piLowerOrthant t` belongs to `lowerOrthants d`. -/
theorem piLowerOrthant_mem_lowerOrthants {d : ℕ} (t : Fin d → ℝ) :
    piLowerOrthant t ∈ lowerOrthants d := ⟨t, rfl⟩

/-- `lowerOrthants d` is nonempty in every dimension $d \in \mathbb{N}$. -/
theorem nonempty_lowerOrthants (d : ℕ) : (lowerOrthants d).Nonempty := ⟨piLowerOrthant 0, 0, rfl⟩

/-- Every set in `lowerOrthants d` is Borel measurable. -/
theorem measurableSet_of_mem_lowerOrthants {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : B ∈ lowerOrthants d) : MeasurableSet B := by
  obtain ⟨t, rfl⟩ := mem_lowerOrthants_iff.mp hB; exact measurableSet_piLowerOrthant t

/-- In dimension $d = 0$, `lowerOrthants 0` consists solely of `Set.univ`. -/
@[simp] theorem lowerOrthants_zero_dim : lowerOrthants 0 = {Set.univ} := by
  ext B; simp [mem_lowerOrthants_iff, eq_comm]

/-- Countable family $\mathcal{O}_{d, \mathbb{Q}} := \{\mathrm{piLowerOrthant}(q) : q \in
\mathbb{Q}^d\}$ of lower orthants with rational corners in `Fin d → ℝ`. -/
def ratLowerOrthants (d : ℕ) : Set (Set (Fin d → ℝ)) :=
  Set.range fun q : Fin d → ℚ ↦ piLowerOrthant (fun j ↦ (q j : ℝ))

/-- Definitional expansion of `ratLowerOrthants`. -/
lemma ratLowerOrthants_def (d : ℕ) :
    ratLowerOrthants d = Set.range fun q : Fin d → ℚ ↦ piLowerOrthant (fun j ↦ (q j : ℝ)) := rfl

/-- Membership characterization for `ratLowerOrthants d`. -/
@[simp, grind =] theorem mem_ratLowerOrthants_iff {d : ℕ} {B : Set (Fin d → ℝ)} :
    B ∈ ratLowerOrthants d ↔ ∃ q : Fin d → ℚ, piLowerOrthant (fun j ↦ (q j : ℝ)) = B := Iff.rfl

/-- `ratLowerOrthants d` is countable in every dimension $d \in \mathbb{N}$. -/
theorem countable_ratLowerOrthants (d : ℕ) : (ratLowerOrthants d).Countable := Set.countable_range _

/-- `ratLowerOrthants d` is a subfamily of `lowerOrthants d`. -/
theorem ratLowerOrthants_subset_lowerOrthants (d : ℕ) :
    ratLowerOrthants d ⊆ lowerOrthants d := by rintro _ ⟨q, rfl⟩; exact ⟨fun j ↦ (q j : ℝ), rfl⟩

/-- `ratLowerOrthants d` is nonempty in every dimension $d \in \mathbb{N}$. -/
theorem nonempty_ratLowerOrthants (d : ℕ) : (ratLowerOrthants d).Nonempty := ⟨_, 0, rfl⟩

/-- Every set in `ratLowerOrthants d` is Borel measurable. -/
theorem measurableSet_of_mem_ratLowerOrthants {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : B ∈ ratLowerOrthants d) : MeasurableSet B :=
  measurableSet_of_mem_lowerOrthants (ratLowerOrthants_subset_lowerOrthants d hB)

/-- **VC dimension bound for lower orthants**: for every $d \in \mathbb{N}$, `lowerOrthants d`
shatters no $(d + 1)$-element subset of `Fin d → ℝ` (`HasVCDimLe (lowerOrthants d) d`). -/
theorem hasVCDimLe_lowerOrthants (d : ℕ) : HasVCDimLe (lowerOrthants d) d := by
  classical
  intro S hS hshat
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  choose p hp_mem hp_max using fun j : Fin d ↦ S.exists_max_image (fun x : Fin d → ℝ ↦ x j) hS_ne
  let T : Finset (Fin d → ℝ) := Finset.univ.image p
  have hTS : T ⊆ S := fun z hz ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz; exact hp_mem j
  have hT_le : T.card ≤ d := Finset.card_image_le.trans_eq (by simp)
  obtain ⟨x₀, hx₀S, hx₀T⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : T.card < S.card)
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hshat (Finset.coe_subset.mpr hTS)
  have hx₀_orth : x₀ ∈ piLowerOrthant t := mem_piLowerOrthant_iff.mpr fun j ↦ by
    have hp_in : p j ∈ (S : Set (Fin d → ℝ)) ∩ piLowerOrthant t :=
      ht.symm ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem p (Finset.mem_univ j))
    exact (hp_max j x₀ hx₀S).trans (mem_piLowerOrthant_iff.mp hp_in.2 j)
  have hx₀_in : x₀ ∈ (T : Set (Fin d → ℝ)) := ht ▸ ⟨Finset.mem_coe.mpr hx₀S, hx₀_orth⟩
  exact hx₀T (Finset.mem_coe.mp hx₀_in)

/-- `ratLowerOrthants d` has VC dimension at most $d$ for every $d \in \mathbb{N}$. -/
theorem hasVCDimLe_ratLowerOrthants (d : ℕ) : HasVCDimLe (ratLowerOrthants d) d :=
  (hasVCDimLe_lowerOrthants d).mono_left (ratLowerOrthants_subset_lowerOrthants d)

private lemma injective_single_one (d : ℕ) :
    Function.Injective (fun j : Fin (d + 1) ↦ Pi.single j (1 : ℝ)) := fun i _ hij ↦ by
  by_contra hne
  have hi := congrFun hij i; simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hi

/-- The standard basis $\{e_j : j \in \mathrm{Fin}(d + 1)\} \subseteq \mathbb{R}^{d + 1}$ has
exact cardinality $d + 1$. -/
theorem ncard_range_single_one (d : ℕ) :
    (Set.range fun j : Fin (d + 1) ↦ Pi.single j (1 : ℝ)).ncard = d + 1 := by
  rw [← Set.image_univ, Set.ncard_image_of_injective Set.univ (injective_single_one d),
    Set.ncard_univ, Nat.card_fin]

/-- **Shattering witness for lower orthants**: in $\mathbb{R}^{d + 1}$, `lowerOrthants (d + 1)`
shatters the $(d + 1)$-element standard basis $\{e_j : j \in \mathrm{Fin}(d + 1)\}$. -/
theorem shattersSet_lowerOrthants_range_single_one (d : ℕ) :
    ShattersSet (lowerOrthants (d + 1)) (Set.range fun j : Fin (d + 1) ↦ Pi.single j (1 : ℝ)) := by
  classical
  intro U hU
  let t : Fin (d + 1) → ℝ := fun k ↦ if Pi.single k (1 : ℝ) ∈ U then 1 else 0
  refine ⟨piLowerOrthant t, ⟨t, rfl⟩, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨j, rfl⟩, hj_orth⟩
    dsimp only at hj_orth ⊢
    have hj_le := mem_piLowerOrthant_iff.mp hj_orth j
    simp only [Pi.single_eq_same, t] at hj_le
    by_cases hjU : Pi.single j (1 : ℝ) ∈ U
    · exact hjU
    · simp [hjU] at hj_le; norm_num at hj_le
  · intro x hxU
    obtain ⟨j, rfl⟩ := hU hxU
    refine ⟨⟨j, rfl⟩, mem_piLowerOrthant_iff.mpr fun k ↦ ?_⟩
    dsimp only
    by_cases hkj : k = j
    · subst hkj; simp [t, hxU]
    · rw [Pi.single_eq_of_ne hkj]; dsimp only [t]; split_ifs <;> norm_num

/-- **Sharpness of `hasVCDimLe_lowerOrthants`**: for every $d \in \mathbb{N}$,
`lowerOrthants (d + 1)` does not have VC dimension at most $d$. -/
theorem not_hasVCDimLe_lowerOrthants_succ (d : ℕ) :
    ¬ HasVCDimLe (lowerOrthants (d + 1)) d := by
  intro hvc
  let S : Finset (Fin (d + 1) → ℝ) := Finset.univ.map ⟨_, injective_single_one d⟩
  have hcoe : (S : Set (Fin (d + 1) → ℝ)) =
      Set.range fun j : Fin (d + 1) ↦ Pi.single j (1 : ℝ) := by simp [S]
  exact hvc S (by simp [S]) (hcoe ▸ shattersSet_lowerOrthants_range_single_one d)

/-! ### 3. Unconditional Rational Right-Continuity Reduction and Star Discrepancy Bound -/

private lemma abs_empiricalExpectation_indicator_le_one {α κ : Type*} [Fintype κ]
    (x : κ → α) (B : Set α) :
    0 ≤ empiricalExpectation x (B.indicator (1 : α → ℝ)) ∧
      empiricalExpectation x (B.indicator (1 : α → ℝ)) ≤ 1 := by
  rcases isEmpty_or_nonempty κ with _ | _
  · simp
  · constructor
    · have h0 : ∀ i : κ, (0 : ℝ) ≤ B.indicator (1 : α → ℝ) (x i) := fun i ↦ by
        by_cases hi : x i ∈ B <;> simp [hi]
      exact (empiricalExpectation_const x (0 : ℝ)).symm.trans_le (empiricalExpectation_mono h0)
    · exact (empiricalExpectation_mono (g := fun _ ↦ (1 : ℝ)) fun i ↦ by
        by_cases hi : x i ∈ B <;> simp [hi]).trans_eq (empiricalExpectation_const x 1)

private lemma bddAbove_empiricalSupDiscrepancy_lowerOrthants {d : ℕ} {κ : Type*} [Fintype κ]
    (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] (x : κ → Fin d → ℝ) :
    BddAbove ((fun f ↦ |empiricalExpectation x f - ∫ a, f a ∂μ|) ''
      indicatorClass (lowerOrthants d)) := by
  refine ⟨1 + μ.real Set.univ, ?_⟩
  rintro _ ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩; dsimp only
  rw [integral_indicator_one (measurableSet_piLowerOrthant t)]
  have hemp := abs_empiricalExpectation_indicator_le_one x (piLowerOrthant t)
  exact (abs_sub _ _).trans (add_le_add ((abs_of_nonneg hemp.1).trans_le hemp.2)
    ((abs_of_nonneg measureReal_nonneg).trans_le (measureReal_mono (Set.subset_univ _))))

private lemma exists_rat_corner_tendsto_lowerOrthant {d : ℕ} {κ : Type*} [Fintype κ]
    (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] (x : κ → Fin d → ℝ) (t : Fin d → ℝ) :
    ∃ q : ℕ → Fin d → ℚ,
      Tendsto (fun m ↦ |empiricalExpectation x
          ((piLowerOrthant fun j ↦ (q m j : ℝ)).indicator (1 : (Fin d → ℝ) → ℝ)) -
        μ.real (piLowerOrthant fun j ↦ (q m j : ℝ))|) atTop
        (𝓝 |empiricalExpectation x ((piLowerOrthant t).indicator 1) -
          μ.real (piLowerOrthant t)|) := by
  have hex : ∀ (m : ℕ) (j : Fin d),
      ∃ r : ℚ, t j < (r : ℝ) ∧ (r : ℝ) < t j + 1 / ((m : ℝ) + 1) :=
    fun m j ↦ exists_rat_btwn (by linarith [show 0 < 1 / ((m : ℝ) + 1) by positivity])
  choose q hq_gt hq_lt using hex
  refine ⟨q, ?_⟩
  have hind_tend : ∀ i : κ,
      Tendsto (fun m ↦ (piLowerOrthant fun j ↦ (q m j : ℝ)).indicator (1 : (Fin d → ℝ) → ℝ) (x i))
        atTop (𝓝 ((piLowerOrthant t).indicator (1 : (Fin d → ℝ) → ℝ) (x i))) := fun i ↦ by
    by_cases hxi : x i ∈ piLowerOrthant t
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦ ?_)
      have hmem : x i ∈ piLowerOrthant fun j ↦ (q m j : ℝ) :=
        mem_piLowerOrthant_iff.mpr fun j ↦ (mem_piLowerOrthant_iff.mp hxi j).trans (hq_gt m j).le
      simp [hxi, hmem]
    · have hex_j : ∃ j : Fin d, t j < x i j := by
        by_contra! hall; exact hxi (mem_piLowerOrthant_iff.mpr hall)
      obtain ⟨j₀, hj₀⟩ := hex_j
      have hev := tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (Iio_mem_nhds (sub_pos.mpr hj₀))
      refine tendsto_const_nhds.congr' (hev.mono fun m hm ↦ ?_)
      have hnot : x i ∉ piLowerOrthant fun j ↦ (q m j : ℝ) := fun hmem ↦ by
        linarith [mem_piLowerOrthant_iff.mp hmem j₀, hq_lt m j₀,
          (hm : 1 / ((m : ℝ) + 1) < x i j₀ - t j₀)]
      simp [hxi, hnot]
  have hemp_tend : Tendsto (fun m ↦ empiricalExpectation x
      ((piLowerOrthant fun j ↦ (q m j : ℝ)).indicator (1 : (Fin d → ℝ) → ℝ))) atTop
      (𝓝 (empiricalExpectation x ((piLowerOrthant t).indicator 1))) := by
    simp_rw [empiricalExpectation_def]
    exact (tendsto_finsetSum Finset.univ fun i _ ↦ hind_tend i).const_mul _
  let E : ℕ → Set (Fin d → ℝ) := fun m ↦ piLowerOrthant fun j ↦ t j + 1 / ((m : ℝ) + 1)
  have hE_anti : Antitone E := fun m₁ m₂ hm ↦ piLowerOrthant_mono fun j ↦ add_le_add_right
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)) (t j)
  have hE_inter : (⋂ m : ℕ, E m) = piLowerOrthant t := by
    ext z; simp only [Set.mem_iInter, mem_piLowerOrthant_iff, E]
    refine ⟨fun hz j ↦ ?_, fun hz m j ↦ le_add_of_le_of_nonneg (hz j) (by positivity)⟩
    have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have htend_t : Tendsto (fun m : ℕ ↦ t j + 1 / ((m : ℝ) + 1)) atTop (𝓝 (t j)) := by
      simpa using (tendsto_const_nhds (x := t j)).add h0
    exact ge_of_tendsto htend_t (Eventually.of_forall fun m ↦ hz m j)
  have hE_tend : Tendsto (fun m ↦ μ.real (E m)) atTop (𝓝 (μ.real (piLowerOrthant t))) := by
    have hm := tendsto_measure_iInter_atTop
      (fun m ↦ (measurableSet_piLowerOrthant _).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top μ (E 0)⟩
    rw [hE_inter] at hm
    exact (ENNReal.tendsto_toReal (measure_ne_top μ (piLowerOrthant t))).comp hm
  have hmu_tend : Tendsto (fun m ↦ μ.real (piLowerOrthant fun j ↦ (q m j : ℝ))) atTop
      (𝓝 (μ.real (piLowerOrthant t))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE_tend
      (fun m ↦ measureReal_mono (piLowerOrthant_mono fun j ↦ (hq_gt m j).le))
      (fun m ↦ measureReal_mono (piLowerOrthant_mono fun j ↦ (hq_lt m j).le))
  exact continuous_abs.continuousAt.tendsto.comp (hemp_tend.sub hmu_tend)

/-- **Unconditional rational right-continuity supremum reduction**: for any finite Borel measure
$\mu$ on `Fin d → ℝ` (including measures with arbitrary atoms) and any finite sample
$x : \kappa \to \mathrm{Fin}\,d \to \mathbb{R}$, the empirical supremum discrepancy over all lower
orthants coincides identically with that over rational-corner lower orthants. -/
theorem empiricalSupDiscrepancy_lowerOrthants_eq_rat {d : ℕ} {κ : Type*} [Fintype κ]
    (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] (x : κ → Fin d → ℝ) :
    empiricalSupDiscrepancy μ (indicatorClass (lowerOrthants d)) x =
      empiricalSupDiscrepancy μ (indicatorClass (ratLowerOrthants d)) x := by
  have hbdd_all := bddAbove_empiricalSupDiscrepancy_lowerOrthants μ x
  have hbdd_rat := hbdd_all.mono
    (Set.image_mono (indicatorClass_mono (ratLowerOrthants_subset_lowerOrthants d)))
  refine le_antisymm ?_
    (empiricalSupDiscrepancy_mono (indicatorClass_mono (ratLowerOrthants_subset_lowerOrthants d))
      hbdd_all)
  rw [empiricalSupDiscrepancy_le_iff (empiricalSupDiscrepancy_nonneg _ _ _) hbdd_all]
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  rw [integral_indicator_one (measurableSet_piLowerOrthant t)]
  obtain ⟨q, hq⟩ := exists_rat_corner_tendsto_lowerOrthant μ x t
  refine le_of_tendsto hq (Eventually.of_forall fun m ↦ ?_)
  simpa only [integral_indicator_one (measurableSet_piLowerOrthant _)] using
    abs_sub_le_empiricalSupDiscrepancy hbdd_rat (indicator_mem_indicatorClass ⟨q m, rfl⟩)

/-- Borel measurability of `empiricalSupDiscrepancy μ (indicatorClass (lowerOrthants d))` on
`(Fin d → ℝ)^κ` for any finite Borel measure $\mu$ (without atomless assumptions). -/
theorem measurable_empiricalSupDiscrepancy_lowerOrthants {d : ℕ} {κ : Type*} [Fintype κ]
    (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] :
    Measurable (empiricalSupDiscrepancy μ (indicatorClass (lowerOrthants d)) :
      (κ → Fin d → ℝ) → ℝ) := by
  rw [show (empiricalSupDiscrepancy μ (indicatorClass (lowerOrthants d)) : (κ → Fin d → ℝ) → ℝ) =
      empiricalSupDiscrepancy μ (indicatorClass (ratLowerOrthants d)) from
    funext (empiricalSupDiscrepancy_lowerOrthants_eq_rat μ)]
  exact measurable_empiricalSupDiscrepancy μ (countable_ratLowerOrthants d).indicatorClass
    fun _ hf ↦ measurable_of_mem_indicatorClass
      (fun _ hC ↦ measurableSet_of_mem_ratLowerOrthants hC) hf

/-- Integrability of `empiricalSupDiscrepancy μ (indicatorClass (lowerOrthants d))` under any
finite measure $\nu$ on `(Fin d → ℝ)^κ` and any finite Borel measure $\mu$ on `Fin d → ℝ`. -/
theorem integrable_empiricalSupDiscrepancy_lowerOrthants {d : ℕ} {κ : Type*} [Fintype κ]
    (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] {ν : Measure (κ → Fin d → ℝ)}
    [IsFiniteMeasure ν] :
    Integrable (empiricalSupDiscrepancy μ (indicatorClass (lowerOrthants d))) ν := by
  refine (integrable_const (1 + μ.real Set.univ)).mono'
    (measurable_empiricalSupDiscrepancy_lowerOrthants μ).aestronglyMeasurable
    (ae_of_all ν fun x ↦ ?_)
  rw [Real.norm_of_nonneg (empiricalSupDiscrepancy_nonneg _ _ _),
    empiricalSupDiscrepancy_le_iff (by positivity)
      (bddAbove_empiricalSupDiscrepancy_lowerOrthants μ x)]
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  rw [integral_indicator_one (measurableSet_piLowerOrthant t)]
  have hemp := abs_empiricalExpectation_indicator_le_one x (piLowerOrthant t)
  exact (abs_sub _ _).trans (add_le_add ((abs_of_nonneg hemp.1).trans_le hemp.2)
    ((abs_of_nonneg measureReal_nonneg).trans_le (measureReal_mono (Set.subset_univ _))))

/-- Lower-orthant star discrepancy
$\sup_{t \in \mathbb{R}^d} |\hat{P}_x(\mathbf{1}_{(-\infty, t]}) - \mu((-\infty, t])|$ of a finite
sample $x : \kappa \to \mathrm{Fin}\,d \to \mathbb{R}$ relative to a Borel measure $\mu$ on
`Fin d → ℝ`. -/
def lowerOrthantStarDiscrepancy {d : ℕ} {κ : Type*} [Fintype κ]
    (μ : Measure (Fin d → ℝ)) (x : κ → Fin d → ℝ) : ℝ :=
  ⨆ t : Fin d → ℝ,
    |empiricalExpectation x ((piLowerOrthant t).indicator 1) - μ.real (piLowerOrthant t)|

/-- Definitional expansion of `lowerOrthantStarDiscrepancy`. -/
lemma lowerOrthantStarDiscrepancy_def {d : ℕ} {κ : Type*} [Fintype κ]
    (μ : Measure (Fin d → ℝ)) (x : κ → Fin d → ℝ) :
    lowerOrthantStarDiscrepancy μ x = ⨆ t : Fin d → ℝ,
      |empiricalExpectation x ((piLowerOrthant t).indicator 1) - μ.real (piLowerOrthant t)| := rfl

/-- `lowerOrthantStarDiscrepancy μ x` is unconditionally nonnegative. -/
theorem lowerOrthantStarDiscrepancy_nonneg {d : ℕ} {κ : Type*} [Fintype κ]
    (μ : Measure (Fin d → ℝ)) (x : κ → Fin d → ℝ) :
    0 ≤ lowerOrthantStarDiscrepancy μ x := Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- Reindexing a sample along an equivalence $e : \kappa' \simeq \kappa$ preserves
`lowerOrthantStarDiscrepancy`. -/
@[simp, grind =] theorem lowerOrthantStarDiscrepancy_comp_equiv {d : ℕ} {κ κ' : Type*}
    [Fintype κ] [Fintype κ'] (μ : Measure (Fin d → ℝ)) (e : κ' ≃ κ) (x : κ → Fin d → ℝ) :
    lowerOrthantStarDiscrepancy μ (x ∘ e) = lowerOrthantStarDiscrepancy μ x := by
  simp_rw [lowerOrthantStarDiscrepancy_def, empiricalExpectation_comp_equiv]

/-- Exact identification of `lowerOrthantStarDiscrepancy μ x` with
`empiricalSupDiscrepancy μ (indicatorClass (lowerOrthants d)) x` for any finite Borel measure
$\mu$ on `Fin d → ℝ`. -/
theorem lowerOrthantStarDiscrepancy_eq_empiricalSupDiscrepancy {d : ℕ} {κ : Type*} [Fintype κ]
    (μ : Measure (Fin d → ℝ)) (x : κ → Fin d → ℝ) :
    lowerOrthantStarDiscrepancy μ x =
      empiricalSupDiscrepancy μ (indicatorClass (lowerOrthants d)) x := by
  rw [lowerOrthantStarDiscrepancy_def, iSup, empiricalSupDiscrepancy_def, indicatorClass_def,
    lowerOrthants_def, ← Set.image_comp, ← Set.range_comp]
  congr 1; ext y; simp only [Set.mem_range, Function.comp_apply]
  exact exists_congr fun t ↦ by rw [integral_indicator_one (measurableSet_piLowerOrthant t)]

/-- Countable rational-corner supremum formula for `lowerOrthantStarDiscrepancy` under any finite
Borel measure $\mu$ on `Fin d → ℝ`. -/
theorem lowerOrthantStarDiscrepancy_eq_iSup_rat {d : ℕ} {κ : Type*} [Fintype κ]
    (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] (x : κ → Fin d → ℝ) :
    lowerOrthantStarDiscrepancy μ x = ⨆ q : Fin d → ℚ,
      |empiricalExpectation x ((piLowerOrthant fun j ↦ (q j : ℝ)).indicator 1) -
        μ.real (piLowerOrthant fun j ↦ (q j : ℝ))| := by
  rw [lowerOrthantStarDiscrepancy_eq_empiricalSupDiscrepancy,
    empiricalSupDiscrepancy_lowerOrthants_eq_rat, empiricalSupDiscrepancy_def, indicatorClass_def,
    ratLowerOrthants_def, ← Set.image_comp, ← Set.range_comp, iSup]
  congr 1; ext y; simp only [Set.mem_range, Function.comp_apply]
  exact exists_congr fun q ↦ by rw [integral_indicator_one (measurableSet_piLowerOrthant _)]

/-- Borel measurability of `lowerOrthantStarDiscrepancy μ` on `(Fin d → ℝ)^κ` for any finite Borel
measure $\mu$. -/
theorem measurable_lowerOrthantStarDiscrepancy {d : ℕ} {κ : Type*} [Fintype κ]
    (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] :
    Measurable (lowerOrthantStarDiscrepancy μ : (κ → Fin d → ℝ) → ℝ) := by
  rw [show (lowerOrthantStarDiscrepancy μ : (κ → Fin d → ℝ) → ℝ) =
      empiricalSupDiscrepancy μ (indicatorClass (lowerOrthants d)) from
    funext (lowerOrthantStarDiscrepancy_eq_empiricalSupDiscrepancy μ)]
  exact measurable_empiricalSupDiscrepancy_lowerOrthants μ

/-- Integrability of `lowerOrthantStarDiscrepancy μ` under any finite measure $\nu$ on
`(Fin d → ℝ)^κ` and any finite Borel measure $\mu$ on `Fin d → ℝ`. -/
theorem integrable_lowerOrthantStarDiscrepancy {d : ℕ} {κ : Type*} [Fintype κ]
    (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] {ν : Measure (κ → Fin d → ℝ)}
    [IsFiniteMeasure ν] :
    Integrable (lowerOrthantStarDiscrepancy μ) ν := by
  rw [show (lowerOrthantStarDiscrepancy μ : (κ → Fin d → ℝ) → ℝ) =
      empiricalSupDiscrepancy μ (indicatorClass (lowerOrthants d)) from
    funext (lowerOrthantStarDiscrepancy_eq_empiricalSupDiscrepancy μ)]
  exact integrable_empiricalSupDiscrepancy_lowerOrthants μ

/-- In dimension $d = 0$, `lowerOrthantStarDiscrepancy μ x = 0` for every probability measure
$\mu$ on `Fin 0 → ℝ` and nonempty finite sample $x$. -/
@[simp] theorem lowerOrthantStarDiscrepancy_zero_dim {κ : Type*} [Fintype κ] [Nonempty κ]
    (μ : Measure (Fin 0 → ℝ)) [IsProbabilityMeasure μ] (x : κ → Fin 0 → ℝ) :
    lowerOrthantStarDiscrepancy μ x = 0 := by
  have hzero : ∀ t : Fin 0 → ℝ,
      |empiricalExpectation x ((piLowerOrthant t).indicator 1) - μ.real (piLowerOrthant t)| = 0 :=
    fun t ↦ by
      rw [piLowerOrthant_zero_dim, Set.indicator_univ, show (1 : (Fin 0 → ℝ) → ℝ) = fun _ ↦ 1 from
        rfl, empiricalExpectation_const, probReal_univ, sub_self, abs_zero]
  rw [lowerOrthantStarDiscrepancy_def]; simp_rw [hzero]; exact ciSup_const

/-- **Product-measure lower-orthant expected uniform discrepancy bound** (all $d \in \mathbb{N}$):
for every Borel probability measure $\mu$ on `Fin d → ℝ` and nonempty finite index type $\kappa$,
$\mathbb{E}_{\mu^{\otimes \kappa}}\|\hat{P}_X - \mu\|_{\mathcal{I}_{\mathcal{O}_d}} \le
\mathrm{vcDudleyConst} \sqrt{d / |\kappa|}$. -/
theorem integral_empiricalSupDiscrepancy_lowerOrthants_pi_le {d : ℕ} {κ : Type*} [Fintype κ]
    [Nonempty κ] (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    ∫ x : κ → Fin d → ℝ,
      empiricalSupDiscrepancy μ (indicatorClass (lowerOrthants d)) x
      ∂Measure.pi (fun _ : κ ↦ μ) ≤
      vcDudleyConst * √((d : ℝ) / Fintype.card κ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hzero : ∀ x : κ → Fin 0 → ℝ,
        empiricalSupDiscrepancy μ (indicatorClass (lowerOrthants 0)) x = 0 := fun x ↦ by
      rw [← lowerOrthantStarDiscrepancy_eq_empiricalSupDiscrepancy,
        lowerOrthantStarDiscrepancy_zero_dim]
    simp_rw [hzero]; simp
  · rw [show (fun x : κ → Fin d → ℝ ↦
        empiricalSupDiscrepancy μ (indicatorClass (lowerOrthants d)) x) =
        empiricalSupDiscrepancy μ (indicatorClass (ratLowerOrthants d)) from
      funext (empiricalSupDiscrepancy_lowerOrthants_eq_rat μ)]
    have hvc := hasVCDimLe_ratLowerOrthants d
    exact hvc.integral_empiricalSupDiscrepancy_indicatorClass_le_vcDudleyConst μ hd_pos
      (countable_ratLowerOrthants d) (fun _ hC ↦ measurableSet_of_mem_ratLowerOrthants hC)

/-- **Product-measure lower-orthant star discrepancy bound** (all $d \in \mathbb{N}$):
$\mathbb{E}_{\mu^{\otimes \kappa}}[\mathrm{lowerOrthantStarDiscrepancy}(\mu, X)] \le
\mathrm{vcDudleyConst} \sqrt{d / |\kappa|}$. -/
theorem integral_lowerOrthantStarDiscrepancy_pi_le {d : ℕ} {κ : Type*} [Fintype κ] [Nonempty κ]
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    ∫ x : κ → Fin d → ℝ, lowerOrthantStarDiscrepancy μ x ∂Measure.pi (fun _ : κ ↦ μ) ≤
      vcDudleyConst * √((d : ℝ) / Fintype.card κ) := by
  simp_rw [lowerOrthantStarDiscrepancy_eq_empiricalSupDiscrepancy]
  exact integral_empiricalSupDiscrepancy_lowerOrthants_pi_le μ

/-- **Expected lower-orthant empirical supremum discrepancy bound for i.i.d. samples in
$\mathbb{R}^d$** (all $d \in \mathbb{N}$, arbitrary Borel probability measure $\mu$): if
$X : \kappa \to \Omega \to \mathrm{Fin}\,d \to \mathbb{R}$ is an independent family of measurable
random vectors with common distribution $\mu$ on a probability space $(\Omega, P)$, then
$\mathbb{E}_{P}\|\hat{P}_X - \mu\|_{\mathcal{I}_{\mathcal{O}_d}} \le
\mathrm{vcDudleyConst} \sqrt{d / |\kappa|}$. -/
theorem integral_empiricalSupDiscrepancy_lowerOrthants_le {d : ℕ} {κ Ω : Type*} [Fintype κ]
    [Nonempty κ] [MeasurableSpace Ω] {P : Measure Ω}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] {X : κ → Ω → Fin d → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = μ) :
    ∫ ω, empiricalSupDiscrepancy μ (indicatorClass (lowerOrthants d)) (fun i ↦ X i ω) ∂P ≤
      vcDudleyConst * √((d : ℝ) / Fintype.card κ) := by
  have hpi : P.map (fun ω (i : κ) ↦ X i ω) = Measure.pi (fun _ : κ ↦ μ) := by
    rw [hindep.map_fun_eq_pi_map fun i ↦ (hmeas i).aemeasurable]; simp [hmap]
  have hm_tuple : Measurable (fun ω (i : κ) ↦ X i ω) := measurable_pi_iff.mpr hmeas
  rw [← integral_map hm_tuple.aemeasurable
    (measurable_empiricalSupDiscrepancy_lowerOrthants μ).aestronglyMeasurable, hpi]
  exact integral_empiricalSupDiscrepancy_lowerOrthants_pi_le μ

/-- **Expected lower-orthant star discrepancy bound for i.i.d. samples in $\mathbb{R}^d$** (all
$d \in \mathbb{N}$, arbitrary Borel probability measure $\mu$):
$\mathbb{E}_{P}[\sup_{t \in \mathbb{R}^d} |\hat{P}_X(\mathbf{1}_{(-\infty, t]}) -
\mu((-\infty, t])|] \le \mathrm{vcDudleyConst} \sqrt{d / |\kappa|}$. -/
theorem integral_lowerOrthantStarDiscrepancy_le {d : ℕ} {κ Ω : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace Ω] {P : Measure Ω}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] {X : κ → Ω → Fin d → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = μ) :
    ∫ ω, lowerOrthantStarDiscrepancy μ (fun i ↦ X i ω) ∂P ≤
      vcDudleyConst * √((d : ℝ) / Fintype.card κ) := by
  simp_rw [lowerOrthantStarDiscrepancy_eq_empiricalSupDiscrepancy]
  exact integral_empiricalSupDiscrepancy_lowerOrthants_le μ hindep hmeas hmap

/-- **McDiarmid Gaussian tail bound for `lowerOrthantStarDiscrepancy`** (all $d \in \mathbb{N}$):
for every Borel probability measure $\mu$ on `Fin d → ℝ`, nonempty finite index type $\kappa$,
and $t \ge 0$,
$\mu^{\otimes \kappa}(\mathrm{lowerOrthantStarDiscrepancy}(\mu, X) \ge
\mathrm{vcDudleyConst} \sqrt{d / |\kappa|} + t) \le \exp(-2 |\kappa| t^2)$. -/
theorem measureReal_lowerOrthantStarDiscrepancy_pi_ge_le {d : ℕ} {κ : Type*} [Fintype κ]
    [Nonempty κ] (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : κ ↦ μ).real {x : κ → Fin d → ℝ |
      vcDudleyConst * √((d : ℝ) / Fintype.card κ) + t ≤
        lowerOrthantStarDiscrepancy μ x} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * t ^ 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp_rw [lowerOrthantStarDiscrepancy_zero_dim, Nat.cast_zero, zero_div, Real.sqrt_zero,
      mul_zero, zero_add]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [probReal_univ]
    · have hemp : {x : κ → Fin 0 → ℝ | t ≤ (0 : ℝ)} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ not_le_of_gt ht_pos hx
      rw [hemp, measureReal_empty]; exact (Real.exp_pos _).le
  · simp_rw [lowerOrthantStarDiscrepancy_eq_empiricalSupDiscrepancy,
      empiricalSupDiscrepancy_lowerOrthants_eq_rat]
    have hvc := hasVCDimLe_ratLowerOrthants d
    exact hvc.measureReal_empiricalSupDiscrepancy_indicatorClass_ge_sqrt_div_le μ hd_pos
      (countable_ratLowerOrthants d) (fun _ hC ↦ measurableSet_of_mem_ratLowerOrthants hC) ht

end LowerOrthants

end ProbabilityTheory
