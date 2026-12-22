module

public import PaperLib.InformationTheory.Entropy.GraphEntropy.Korner

import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Alon–Orlitsky Asymptotic Theorem and Uniform $n$-Type Chromatic-Entropy Bound

The Alon–Orlitsky single-letter characterization of asymptotic chromatic entropy of graph OR powers,
$\lim_{n \to \infty} \frac{1}{n} H_\chi(G^{\vee n}, p^{\otimes n}) = H_\kappa(G, p)$, proved via
information-density Chebyshev concentration and greedy covering by independent product boxes,
together with the uniform $n$-type upper bound across arbitrary finite probabilistic graph families.

## Main declarations

- `InformationTheory.kornerEntropy_le_chromaticEntropy_orPow_div`: non-asymptotic lower bound
  $H_\kappa(G, p) \le \frac{1}{n} H_\chi(G^{\vee n}, p^{\otimes n})$ for $1 \le n$.
- `InformationTheory.tendsto_chromaticEntropy_orPow_div_eq_kornerEntropy`: the Alon–Orlitsky limit
  $\lim_{n \to \infty} \frac{1}{n} H_\chi(G^{\vee n}, p^{\otimes n}) = H_\kappa(G, p)$.
- `InformationTheory.exists_forall_sum_eq_chromaticEntropy_piOrProd_orPow_le`: uniform $n$-type
  upper bound $H_\chi(\bigvee_i G_i^{\vee k_i}, \prod_i p_i^{\otimes k_i}) \le
  \sum_i k_i H_\kappa(G_i, p_i) + n \varepsilon$ for all sufficiently large $n$ and all
  compositions $\sum_i k_i = n$.

## References

* Nicolas Charpenay, Maël le Treust, Aline Roumy, *Optimal Zero-Error Coding for Computing under
  Pairwise Shared Side Information*, arXiv:2211.03649 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset Set

namespace InformationTheory

section AlonOrlitsky

variable {V : Type*}

/-- Non-asymptotic lower bound: $H_\kappa(G, p) \le \frac{1}{n} H_\chi(G^{\vee n}, p^{\otimes n})$
for every $1 \le n$. -/
theorem kornerEntropy_le_chromaticEntropy_orPow_div [Fintype V] (G : SimpleGraph V) (p : PMF V)
    {n : ℕ} (hn : 1 ≤ n) :
    kornerEntropy G p ≤
      chromaticEntropy (G.orPow n) (PMF.pi fun _ : Fin n ↦ p) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn_pos, mul_comm, ← kornerEntropy_orPow G p n]
  exact kornerEntropy_le_chromaticEntropy (G.orPow n) (PMF.pi fun _ : Fin n ↦ p)

private lemma pos_of_prod_pos_fin' {n : ℕ} {u : Fin n → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hprod : 0 < ∏ j : Fin n, u j) (i : Fin n) : 0 < u i :=
  lt_of_le_of_ne (hu i) (Ne.symm fun h0 ↦ hprod.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h0))

private lemma alon_orlitsky_chebyshev_bad_prob_le [Fintype V] (G : SimpleGraph V) {n : ℕ}
    (hn : 1 ≤ n) (p : PMF V) (K : DiscreteChannel V (SimpleGraph.IndepFinset G))
    {δ : ℝ} (hδ : 0 < δ) :
    (∑ z : (Fin n → V) × (Fin n → SimpleGraph.IndepFinset G),
      (channelThresholdSet n p K ((n : ℝ) * (channelMutualInfo p K + δ))).indicator
        (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n K) z).toReal) z) ≤
      channelInfoVariance p K / ((n : ℝ) * δ ^ 2) := by
  set τ : ℝ := (n : ℝ) * (channelMutualInfo p K + δ)
  set J : PMF ((Fin n → V) × (Fin n → SimpleGraph.IndepFinset G)) :=
    channelJointPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n K)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnδ_pos : 0 < (n : ℝ) * δ := mul_pos hn_pos hδ
  have hpoint : ∀ z : (Fin n → V) × (Fin n → SimpleGraph.IndepFinset G),
      (channelThresholdSet n p K τ).indicator (fun z ↦ (J z).toReal) z * ((n : ℝ) * δ) ^ 2 ≤
        (J z).toReal * (blockInfoDensity n p K z.1 z.2 - (n : ℝ) * channelMutualInfo p K) ^ 2 :=
    fun ⟨x, y⟩ ↦ by
      by_cases hmem : (x, y) ∈ channelThresholdSet n p K τ
      · rw [Set.indicator_of_mem hmem]
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := J (x, y))) with hJ0 | hJ_pos
        · simp [← hJ0]
        · have hprod : 0 < (∏ j : Fin n, (p (x j)).toReal) *
              (∏ j : Fin n, (K (x j) (y j)).toReal) := by
            simpa [J, channelJointPMF_apply, PMF.pi_apply, dmcExtend_apply,
              ENNReal.toReal_mul, ENNReal.toReal_prod] using hJ_pos
          have hp_pos := pos_of_prod_pos_fin' (fun _ ↦ ENNReal.toReal_nonneg)
            (pos_of_mul_pos_left hprod (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
          have hw_pos := pos_of_prod_pos_fin' (fun _ ↦ ENNReal.toReal_nonneg)
            (pos_of_mul_pos_right hprod (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
          have hq_pos : ∀ i : Fin n, 0 < (channelOutputPMF p K (y i)).toReal := fun i ↦ by
            rw [toReal_channelOutputPMF_apply]
            exact lt_of_lt_of_le (mul_pos (hp_pos i) (hw_pos i))
              (Finset.single_le_sum (f := fun v' : V ↦ (p v').toReal * (K v' (y i)).toReal)
                (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                (Finset.mem_univ (x i)))
          have hqn_pos : 0 < (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p K) y).toReal := by
            rw [PMF.pi_apply, ENNReal.toReal_prod]; exact Finset.prod_pos fun i _ ↦ hq_pos i
          have hwn_pos : 0 < (dmcExtend n K x y).toReal := by
            rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
            exact Finset.prod_pos fun i _ ↦ hw_pos i
          have hratio_gt : (2 : ℝ) ^ τ <
              (dmcExtend n K x y).toReal /
                (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p K) y).toReal :=
            (lt_div_iff₀ hqn_pos).mpr (by simpa [mem_channelThresholdSet_iff] using hmem)
          have hbid_eq : blockInfoDensity n p K x y =
              Real.logb 2 ((dmcExtend n K x y).toReal /
                (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p K) y).toReal) := by
            rw [dmcExtend_apply, PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod,
              ENNReal.toReal_prod, ← Finset.prod_div_distrib, Real.logb,
              Real.log_prod fun i _ ↦ (div_pos (hw_pos i) (hq_pos i)).ne', Finset.sum_div,
              blockInfoDensity_def]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [channelInfoDensity_def, Real.logb]
          have hbid_gt : τ < blockInfoDensity n p K x y := by
            rw [hbid_eq, Real.logb]
            have hlog := Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) τ)
              hratio_gt
            rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
            exact (lt_div_iff₀ hlog2).mpr (by linarith)
          have hdiff : (n : ℝ) * δ ≤
              blockInfoDensity n p K x y - (n : ℝ) * channelMutualInfo p K := by
            dsimp [τ] at hbid_gt; linarith
          exact mul_le_mul_of_nonneg_left (by nlinarith [mul_self_le_mul_self hnδ_pos.le hdiff])
            hJ_pos.le
      · rw [Set.indicator_of_notMem hmem, zero_mul]
        exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hsum := (Finset.sum_le_sum fun z _ ↦ hpoint z).trans_eq
    (sum_channelJointPMF_pi_mul_blockInfoDensity_sub_sq n p K)
  rw [← Finset.sum_mul] at hsum
  rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hδ))]
  nlinarith

private lemma exists_ge_of_pmf_expectation_ge {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ}
    {B : ℝ} (hge : B ≤ ∑ a : α, (μ a).toReal * f a) : ∃ a : α, B ≤ f a := by
  by_contra hall; push Not at hall
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have ha₀_pos : 0 < (μ a₀).toReal :=
    ENNReal.toReal_pos ((μ.mem_support_iff a₀).mp ha₀) (μ.apply_ne_top a₀)
  have hstrict : ∑ a : α, (μ a).toReal * f a < ∑ a : α, (μ a).toReal * B :=
    Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hall a).le ENNReal.toReal_nonneg)
      ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hall a₀) ha₀_pos⟩
  rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul] at hstrict; linarith

private lemma exists_greedy_covering_boxes {α β : Type*} [Fintype β] [DecidableEq α]
    (μ : PMF β) (Gₙ : Finset α) (box : β → Finset α) {α₀ : ℝ}
    (hα_le : α₀ ≤ 1) (hcov : ∀ v ∈ Gₙ, α₀ ≤ ∑ s : β with v ∈ box s, (μ s).toReal) :
    ∀ m : ℕ, ∃ s : Fin m → β,
      ((Gₙ \ Finset.univ.biUnion (fun k : Fin m ↦ box (s k))).card : ℝ) ≤
        (1 - α₀) ^ m * (Gₙ.card : ℝ) := by
  intro m
  induction m with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨s', hs'⟩ := ih
    let U : Finset α := Gₙ \ Finset.univ.biUnion (fun k : Fin m ↦ box (s' k))
    obtain ⟨b₀, _⟩ := μ.support_nonempty
    by_cases hU : U = ∅
    · let sNext : Fin (m + 1) → β := Fin.snoc s' b₀
      refine ⟨sNext, ?_⟩
      have hsub : Gₙ \ Finset.univ.biUnion (fun k : Fin (m + 1) ↦ box (sNext k)) ⊆ U :=
        Finset.sdiff_subset_sdiff Finset.Subset.rfl <| Finset.biUnion_subset.mpr fun k _ ↦ by
          have hmem : box (s' k) = box (sNext k.castSucc) := by simp [sNext]
          rw [hmem]
          exact Finset.subset_biUnion_of_mem (fun j : Fin (m + 1) ↦ box (sNext j))
            (Finset.mem_univ k.castSucc)
      have hemp : Gₙ \ Finset.univ.biUnion (fun k : Fin (m + 1) ↦ box (sNext k)) = ∅ :=
        Finset.subset_empty.mp (hU ▸ hsub)
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hα_le) _) (Nat.cast_nonneg _)
    · have hU_sub : U ⊆ Gₙ := Finset.sdiff_subset
      have hsum_exp : (U.card : ℝ) * α₀ ≤ ∑ s : β, (μ s).toReal * ((U ∩ box s).card : ℝ) := by
        have h1 : (U.card : ℝ) * α₀ ≤ ∑ v ∈ U, ∑ s : β with v ∈ box s, (μ s).toReal := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun v hv ↦ hcov v (hU_sub hv)
        have h2 : (∑ v ∈ U, ∑ s : β with v ∈ box s, (μ s).toReal) =
            ∑ s : β, (μ s).toReal * ((U ∩ box s).card : ℝ) := by
          have hrow : ∀ v ∈ U, (∑ s : β with v ∈ box s, (μ s).toReal) =
              ∑ s : β, (μ s).toReal * (if v ∈ box s then (1 : ℝ) else 0) := fun v _ ↦ by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp
          rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul,
            mul_one]
        linarith
      obtain ⟨s₀, hs₀⟩ := exists_ge_of_pmf_expectation_ge μ hsum_exp
      let sNext : Fin (m + 1) → β := Fin.snoc s' s₀
      refine ⟨sNext, ?_⟩
      have hdiff_eq : Gₙ \ Finset.univ.biUnion (fun k : Fin (m + 1) ↦ box (sNext k)) =
          U \ box s₀ := by
        ext v
        simp only [U, sNext, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Fin.exists_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
        tauto
      rw [hdiff_eq]
      have hcard_split : (U \ box s₀).card + (U ∩ box s₀).card = U.card :=
        Finset.card_sdiff_add_card_inter U (box s₀)
      have hcard_le : ((U \ box s₀).card : ℝ) ≤ (1 - α₀) * (U.card : ℝ) := by
        have hcast : ((U \ box s₀).card : ℝ) + ((U ∩ box s₀).card : ℝ) = (U.card : ℝ) := by
          exact_mod_cast hcard_split
        linarith
      calc ((U \ box s₀).card : ℝ)
          ≤ (1 - α₀) * (U.card : ℝ) := hcard_le
        _ ≤ (1 - α₀) * ((1 - α₀) ^ m * (Gₙ.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hs' (sub_nonneg.mpr hα_le)
        _ = (1 - α₀) ^ (m + 1) * (Gₙ.card : ℝ) := by rw [pow_succ']; ring

private lemma pmfEntropyBase_sum_le {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    [Nonempty β] (μ : PMF (α ⊕ β)) :
    pmfEntropyBase 2 μ ≤
      1 + Real.logb 2 (Fintype.card α) +
        (∑ b : β, (μ (Sum.inr b)).toReal) * Real.logb 2 (Fintype.card β) := by
  classical
  let tag : α ⊕ β → Bool := Sum.elim (fun _ ↦ true) (fun _ ↦ false)
  have hgroup := pmfShannonEntropyReal_grouping μ tag
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have htag_le : pmfShannonEntropyReal (μ.map tag) ≤ Real.log 2 := by
    simpa [Fintype.card_bool] using pmfShannonEntropyReal_le_log_card (μ.map tag)
  have hmap_false : (μ.map tag false).toReal = ∑ b : β, (μ (Sum.inr b)).toReal := by
    have hsum : μ.map tag false = ∑ b : β, μ (Sum.inr b) := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_sum_type]
      simp [tag]
    rw [hsum, ENNReal.toReal_sum fun b _ ↦ μ.apply_ne_top _]
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨b₀⟩ := ‹Nonempty β›
  let projL : α ⊕ β → α := Sum.elim id (fun _ ↦ a₀)
  let projR : α ⊕ β → β := Sum.elim (fun _ ↦ b₀) id
  have htrue_le : (if ht : μ.map tag true ≠ 0 then
      (μ.map tag true).toReal * pmfShannonEntropyReal (μ.fiberCond tag true ht) else 0) ≤
      Real.log (Fintype.card α) := by
    split_ifs with ht
    · have hinj : Set.InjOn projL (μ.fiberCond tag true ht).support := by
        intro x₁ hx₁ x₂ hx₂ heq
        rw [PMF.support_fiberCond, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
          at hx₁ hx₂
        rcases x₁ with a₁ | b₁ <;> rcases x₂ with a₂ | b₂
        · simp only [projL, Sum.elim_inl, id_eq] at heq; rw [heq]
        · simp [tag] at hx₂
        · simp [tag] at hx₁
        · simp [tag] at hx₁
      have hent_eq : pmfShannonEntropyReal (μ.fiberCond tag true ht) =
          pmfShannonEntropyReal ((μ.fiberCond tag true ht).map projL) :=
        ((pmfShannonEntropyReal_map_eq_iff _ projL).mpr hinj).symm
      have hcard_le : pmfShannonEntropyReal (μ.fiberCond tag true ht) ≤ Real.log (Fintype.card α) :=
        hent_eq ▸ pmfShannonEntropyReal_le_log_card _
      have hp_le1 : (μ.map tag true).toReal ≤ 1 :=
        ENNReal.toReal_mono ENNReal.one_ne_top ((μ.map tag).coe_le_one true)
      have hlog_nn : 0 ≤ Real.log (Fintype.card α) :=
        Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
      exact (mul_le_mul_of_nonneg_left hcard_le ENNReal.toReal_nonneg).trans
        (mul_le_of_le_one_left hlog_nn hp_le1)
    · exact Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have hfalse_le : (if hf : μ.map tag false ≠ 0 then
      (μ.map tag false).toReal * pmfShannonEntropyReal (μ.fiberCond tag false hf) else 0) ≤
      (∑ b : β, (μ (Sum.inr b)).toReal) * Real.log (Fintype.card β) := by
    rw [← hmap_false]
    split_ifs with hf
    · have hinj : Set.InjOn projR (μ.fiberCond tag false hf).support := by
        intro x₁ hx₁ x₂ hx₂ heq
        rw [PMF.support_fiberCond, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
          at hx₁ hx₂
        rcases x₁ with a₁ | b₁ <;> rcases x₂ with a₂ | b₂
        · simp [tag] at hx₁
        · simp [tag] at hx₁
        · simp [tag] at hx₂
        · simp only [projR, Sum.elim_inr, id_eq] at heq; rw [heq]
      have hent_eq : pmfShannonEntropyReal (μ.fiberCond tag false hf) =
          pmfShannonEntropyReal ((μ.fiberCond tag false hf).map projR) :=
        ((pmfShannonEntropyReal_map_eq_iff _ projR).mpr hinj).symm
      have hcard_le :
          pmfShannonEntropyReal (μ.fiberCond tag false hf) ≤ Real.log (Fintype.card β) :=
        hent_eq ▸ pmfShannonEntropyReal_le_log_card _
      exact mul_le_mul_of_nonneg_left hcard_le ENNReal.toReal_nonneg
    · push Not at hf; simp [hf]
  rw [pmfEntropyBase_two_eq, Real.logb, Real.logb]
  have hreal : pmfShannonEntropyReal μ ≤ Real.log 2 + Real.log (Fintype.card α) +
      (∑ b : β, (μ (Sum.inr b)).toReal) * Real.log (Fintype.card β) := by
    rw [hgroup, Fintype.sum_bool]
    linarith
  have hdiv := div_le_div_of_nonneg_right hreal hlog2.le
  refine hdiv.trans_eq ?_
  rw [add_div, add_div, div_self hlog2.ne', mul_div_assoc]

/-- **Alon–Orlitsky asymptotic theorem**:
$\lim_{n \to \infty} \frac{1}{n} H_\chi(G^{\vee n}, p^{\otimes n}) = H_\kappa(G, p)$. -/
theorem tendsto_chromaticEntropy_orPow_div_eq_kornerEntropy [Fintype V] (G : SimpleGraph V)
    (p : PMF V) :
    Tendsto (fun n : ℕ ↦ chromaticEntropy (G.orPow n) (PMF.pi fun _ : Fin n ↦ p) / (n : ℝ))
      atTop (𝓝 (kornerEntropy G p)) := by
  classical
  obtain ⟨L, _, hL⟩ := tendsto_chromaticEntropy_orPow_div G p
  suffices hLeq : L = kornerEntropy G p from hLeq ▸ hL
  refine le_antisymm ?_ ?_
  · rw [le_iff_forall_pos_lt_add]
    intro ε hε
    obtain ⟨K, hK, hK_eq⟩ := exists_coveringChannel_eq_kornerEntropy G p
    set I : ℝ := channelMutualInfo p K
    have hI_eq : I = kornerEntropy G p := hK_eq
    have hI_nn : 0 ≤ I := hI_eq ▸ kornerEntropy_nonneg G p
    set δ : ℝ := ε / 5
    have hδ : 0 < δ := by positivity
    have hV_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr p.support_nonempty.nonempty
    set logV : ℝ := Real.log (Fintype.card V)
    have hlogV_nn : 0 ≤ logV := Real.log_nonneg (Nat.one_le_cast.mpr hV_pos)
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    set ε' : ℝ := (ε / 5) * Real.log 2 / (2 * logV + 1)
    have hε' : 0 < ε' := by positivity
    have hε'_mul : ε' * (2 * logV) / Real.log 2 ≤ ε / 5 := by
      have hden : 0 < 2 * logV + 1 := by positivity
      calc ε' * (2 * logV) / Real.log 2
          = (ε / 5) * (2 * logV / (2 * logV + 1)) := by
              dsimp [ε']; field_simp [hlog2.ne', hden.ne']
        _ ≤ (ε / 5) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hden).mpr (by linarith))
            (by positivity)
        _ = ε / 5 := mul_one _
    let C₀ : ℝ := 2 * (channelInfoVariance p K / δ ^ 2) * Real.logb 2 (Fintype.card V) +
      (1 + (4 * ε' - Real.log ε') / Real.log 2)
    have hev_bound : ∀ᶠ n : ℕ in atTop,
        chromaticEntropy (G.orPow n) (PMF.pi fun _ : Fin n ↦ p) / (n : ℝ) ≤
          kornerEntropy G p + 2 * (ε / 5) + C₀ / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      set pₙ : PMF (Fin n → V) := PMF.pi fun _ : Fin n ↦ p
      set q : PMF (SimpleGraph.IndepFinset G) := channelOutputPMF p K
      set qₙ : PMF (Fin n → SimpleGraph.IndepFinset G) := PMF.pi fun _ : Fin n ↦ q
      set Kₙ : DiscreteChannel (Fin n → V) (Fin n → SimpleGraph.IndepFinset G) := dmcExtend n K
      set τ : ℝ := (n : ℝ) * (I + δ)
      have hτ_nn : 0 ≤ τ := mul_nonneg hn_pos.le (by positivity)
      set Bad : Set ((Fin n → V) × (Fin n → SimpleGraph.IndepFinset G)) :=
        channelThresholdSet n p K τ
      have hcheb : (∑ z, Bad.indicator (fun z ↦ (channelJointPMF pₙ Kₙ z).toReal) z) ≤
          channelInfoVariance p K / ((n : ℝ) * δ ^ 2) :=
        alon_orlitsky_chebyshev_bad_prob_le G hn p K hδ
      set η : ℝ := channelInfoVariance p K / ((n : ℝ) * δ ^ 2)
      let badFrac : (Fin n → V) → ℝ := fun v ↦
        ∑ s : Fin n → SimpleGraph.IndepFinset G, if (v, s) ∈ Bad then (Kₙ v s).toReal else 0
      let Gₙ : Finset (Fin n → V) := Finset.univ.filter fun v ↦ badFrac v ≤ 1 / 2
      have hbad_exp : ∑ v : Fin n → V, (pₙ v).toReal * badFrac v ≤ η := by
        have heq : (∑ v : Fin n → V, (pₙ v).toReal * badFrac v) =
            ∑ z, Bad.indicator (fun z ↦ (channelJointPMF pₙ Kₙ z).toReal) z := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          dsimp [badFrac]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          by_cases hvs : (v, s) ∈ Bad <;> simp [hvs, channelJointPMF_apply, ENNReal.toReal_mul]
        exact heq.symm ▸ hcheb
      have hpBad : ∑ v ∈ Gₙᶜ, (pₙ v).toReal ≤ 2 * η := by
        have hmarkov : (1 / 2 : ℝ) * ∑ v ∈ Gₙᶜ, (pₙ v).toReal ≤
            ∑ v ∈ Gₙᶜ, (pₙ v).toReal * badFrac v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hgt : 1 / 2 < badFrac v := by simpa [Gₙ, Finset.mem_compl] using hv
          rw [mul_comm (1 / 2) _]
          exact mul_le_mul_of_nonneg_left hgt.le ENNReal.toReal_nonneg
        have hsub : ∑ v ∈ Gₙᶜ, (pₙ v).toReal * badFrac v ≤
            ∑ v : Fin n → V, (pₙ v).toReal * badFrac v :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦
            mul_nonneg ENNReal.toReal_nonneg
              (Finset.sum_nonneg fun s _ ↦ by split_ifs <;> positivity)
        linarith
      let box : (Fin n → SimpleGraph.IndepFinset G) → Finset (Fin n → V) := fun s ↦
        Finset.univ.filter fun v ↦ ∀ i : Fin n, v i ∈ (s i).val
      have hbox_indep : ∀ s, (G.orPow n).IsIndepSet (box s : Set (Fin n → V)) := fun s ↦ by
        rw [SimpleGraph.orPow_def]
        have hcoe : (box s : Set (Fin n → V)) = {x | ∀ i : Fin n, x i ∈ ((s i).val : Set V)} := by
          ext v; simp [box]
        rw [hcoe]
        exact SimpleGraph.isIndepSet_pi_piOrProd fun i ↦ (s i).isIndep
      set α₀ : ℝ := (2 : ℝ) ^ (-τ) / 2
      have hα₀_pos : 0 < α₀ := by positivity
      have hα₀_le : α₀ ≤ 1 := by
        have hle1 : (2 : ℝ) ^ (-τ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hτ_nn)
        dsimp [α₀]
        linarith
      have hcov : ∀ v ∈ Gₙ, α₀ ≤ ∑ s with v ∈ box s, (qₙ s).toReal := fun v hv ↦ by
        have hv_good : badFrac v ≤ 1 / 2 := (Finset.mem_filter.mp hv).2
        have hgood_sum : 1 / 2 ≤ ∑ s with (v, s) ∉ Bad, (Kₙ v s).toReal := by
          have hsplit : (∑ s with (v, s) ∉ Bad, (Kₙ v s).toReal) + badFrac v =
              ∑ s, (Kₙ v s).toReal := by
            dsimp [badFrac]
            rw [Finset.sum_filter, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            by_cases hvs : (v, s) ∈ Bad <;> simp [hvs]
          rw [(Kₙ v).sum_toReal_eq_one] at hsplit
          linarith
        have hterm : ∀ s ∈ Finset.univ.filter (fun s ↦ (v, s) ∉ Bad),
            (2 : ℝ) ^ (-τ) * (Kₙ v s).toReal ≤ (qₙ s).toReal := fun s hs ↦ by
          have hnot : (v, s) ∉ Bad := (Finset.mem_filter.mp hs).2
          have hle_k : (Kₙ v s).toReal ≤ (2 : ℝ) ^ τ * (qₙ s).toReal :=
            not_lt.mp fun hlt ↦ hnot (mem_channelThresholdSet_iff.mpr hlt)
          have hmul := mul_le_mul_of_nonneg_left hle_k
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-τ))
          rwa [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel,
            Real.rpow_zero, one_mul] at hmul
        have hsub_sum : ∑ s with (v, s) ∉ Bad, (2 : ℝ) ^ (-τ) * (Kₙ v s).toReal ≤
            ∑ s with v ∈ box s, (qₙ s).toReal := by
          have hsub_set : Finset.univ.filter (fun s ↦ (v, s) ∉ Bad ∧ Kₙ v s ≠ 0) ⊆
              Finset.univ.filter (fun s ↦ v ∈ box s) := fun s hs ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            simp only [box, Finset.mem_filter, Finset.mem_univ, true_and]
            intro i
            have hki : K (v i) (s i) ≠ 0 := by
              intro h0; apply hs.2
              dsimp [Kₙ]
              exact Finset.prod_eq_zero (Finset.mem_univ i) h0
            exact hK (v i) (s i) hki
          have h1 : (∑ s with (v, s) ∉ Bad, (2 : ℝ) ^ (-τ) * (Kₙ v s).toReal) =
              ∑ s with (v, s) ∉ Bad ∧ Kₙ v s ≠ 0, (2 : ℝ) ^ (-τ) * (Kₙ v s).toReal := by
            rw [Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            by_cases hnot : (v, s) ∉ Bad <;> by_cases hk0 : Kₙ v s = 0 <;> simp [hnot, hk0]
          rw [h1]
          refine (Finset.sum_le_sum fun s hs ↦ hterm s ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_set fun _ _ _ ↦ ENNReal.toReal_nonneg)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          exact hs.1
        calc α₀ = (2 : ℝ) ^ (-τ) * (1 / 2) := by dsimp [α₀]; ring
          _ ≤ (2 : ℝ) ^ (-τ) * ∑ s with (v, s) ∉ Bad, (Kₙ v s).toReal :=
              mul_le_mul_of_nonneg_left hgood_sum (Real.rpow_nonneg (by norm_num) (-τ))
          _ = ∑ s with (v, s) ∉ Bad, (2 : ℝ) ^ (-τ) * (Kₙ v s).toReal := Finset.mul_sum _ _ _
          _ ≤ ∑ s with v ∈ box s, (qₙ s).toReal := hsub_sum
      set Lval : ℝ := (n : ℝ) * logV + 1
      have hLval_ge1 : 1 ≤ Lval := by
        have : 0 ≤ (n : ℝ) * logV := mul_nonneg hn_pos.le hlogV_nn
        linarith
      set m : ℕ := ⌈Lval / α₀⌉₊ + 1
      have hm_pos : 0 < m := Nat.succ_pos _
      have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
      have _ : Nonempty (Fin n → V) := pₙ.support_nonempty.nonempty
      obtain ⟨s, hs⟩ := exists_greedy_covering_boxes qₙ Gₙ box hα₀_le hcov m
      have hrem_zero : Gₙ \ Finset.univ.biUnion (fun k : Fin m ↦ box (s k)) = ∅ := by
        have hrem_lt : ((Gₙ \ Finset.univ.biUnion (fun k : Fin m ↦ box (s k))).card : ℝ) < 1 := by
          have hcard_G : (Gₙ.card : ℝ) ≤ Real.exp ((n : ℝ) * logV) := by
            have hle : Gₙ.card ≤ Fintype.card (Fin n → V) := Finset.card_le_univ Gₙ
            have hcast : (Gₙ.card : ℝ) ≤ (Fintype.card V : ℝ) ^ n := by
              simpa [Fintype.card_fun, Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr hle
            have hexp : (Fintype.card V : ℝ) ^ n = Real.exp ((n : ℝ) * logV) := by
              dsimp [logV]; rw [Real.exp_natCast_mul, Real.exp_log (Nat.cast_pos.mpr hV_pos)]
            exact hcast.trans_eq hexp
          have h1sub : (1 - α₀) ^ m ≤ Real.exp (-Lval) := by
            have hle_exp : 1 - α₀ ≤ Real.exp (-α₀) := by linarith [Real.add_one_le_exp (-α₀)]
            have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hα₀_le) hle_exp m
            have hexp_m : (Real.exp (-α₀)) ^ m = Real.exp (-((m : ℝ) * α₀)) := by
              rw [← Real.exp_natCast_mul]; ring_nf
            have hm_ge : Lval ≤ (m : ℝ) * α₀ := by
              have hm1 : Lval / α₀ ≤ (m : ℝ) :=
                (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
              exact (div_le_iff₀ hα₀_pos).mp hm1
            exact hpow.trans (hexp_m ▸ Real.exp_le_exp.mpr (by linarith))
          have hprod_lt : Real.exp (-Lval) * Real.exp ((n : ℝ) * logV) < 1 := by
            rw [← Real.exp_add]
            have heq : -Lval + (n : ℝ) * logV = -1 := by dsimp [Lval]; ring
            rw [heq, Real.exp_lt_one_iff]
            norm_num
          calc ((Gₙ \ Finset.univ.biUnion (fun k : Fin m ↦ box (s k))).card : ℝ)
              ≤ (1 - α₀) ^ m * (Gₙ.card : ℝ) := hs
            _ ≤ Real.exp (-Lval) * Real.exp ((n : ℝ) * logV) :=
                mul_le_mul h1sub hcard_G (Nat.cast_nonneg _) (Real.exp_pos _).le
            _ < 1 := hprod_lt
        have hnat_lt : (Gₙ \ Finset.univ.biUnion (fun k : Fin m ↦ box (s k))).card < 1 := by
          exact_mod_cast hrem_lt
        exact Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hnat_lt)
      have hGₙ_cov : ∀ v ∈ Gₙ, ∃ k : Fin m, v ∈ box (s k) := fun v hv ↦ by
        by_contra hno
        have hmem : v ∈ Gₙ \ Finset.univ.biUnion (fun k : Fin m ↦ box (s k)) := by
          rw [Finset.mem_sdiff, Finset.mem_biUnion]
          exact ⟨hv, fun ⟨k, _, hk⟩ ↦ hno ⟨k, hk⟩⟩
        rw [hrem_zero] at hmem
        exact Finset.notMem_empty v hmem
      let c : (G.orPow n).Coloring (Fin m ⊕ (Fin n → V)) :=
        SimpleGraph.Coloring.mk
          (fun v ↦ if hv : v ∈ Gₙ then Sum.inl (hGₙ_cov v hv).choose else Sum.inr v)
          fun {u v} huv heq ↦ by
            by_cases hu : u ∈ Gₙ <;> by_cases hv : v ∈ Gₙ
            · simp only [dite_eq_left hu, dite_eq_left hv, Sum.inl.injEq] at heq
              have huk : u ∈ box (s (hGₙ_cov u hu).choose) := (hGₙ_cov u hu).choose_spec
              have hvk : v ∈ box (s (hGₙ_cov u hu).choose) := by
                rw [heq]; exact (hGₙ_cov v hv).choose_spec
              exact hbox_indep (s (hGₙ_cov u hu).choose) huk hvk (G.orPow n |>.ne_of_adj huv) huv
            · simp [dite_eq_left hu, dite_eq_right hv] at heq
            · simp [dite_eq_right hu, dite_eq_left hv] at heq
            · simp only [dite_eq_right hu, dite_eq_right hv, Sum.inr.injEq] at heq
              exact (G.orPow n).ne_of_adj huv heq
      have hchi_le : chromaticEntropy (G.orPow n) pₙ ≤ pmfEntropyBase 2 (pₙ.map c) :=
        chromaticEntropy_le pₙ c
      have hsum_le := pmfEntropyBase_sum_le (pₙ.map c)
      have hbad_eq : ∑ v : Fin n → V, ((pₙ.map c) (Sum.inr v)).toReal =
          ∑ v ∈ Gₙᶜ, (pₙ v).toReal := by
        have hc_val : ∀ x : Fin n → V,
            c x = if hx : x ∈ Gₙ then Sum.inl (hGₙ_cov x hx).choose else Sum.inr x := fun _ ↦ rfl
        have hpt : ∀ v : Fin n → V, (pₙ.map c) (Sum.inr v) = if v ∈ Gₙ then 0 else pₙ v :=
          fun v ↦ by
            rw [PMF.map_apply, tsum_eq_single v]
            · rw [hc_val]; by_cases hv : v ∈ Gₙ <;> simp [hv]
            · intro u hu
              rw [hc_val]; by_cases huG : u ∈ Gₙ <;> simp [huG, hu.symm]
        simp_rw [hpt]
        have h1 : (∑ v : Fin n → V, (if v ∈ Gₙ then (0 : ℝ≥0∞) else pₙ v).toReal) =
            ∑ v : Fin n → V, if v ∈ Gₙᶜ then (pₙ v).toReal else 0 :=
          Finset.sum_congr rfl fun v _ ↦ by by_cases hv : v ∈ Gₙ <;> simp [hv]
        rw [h1, ← Finset.sum_filter]
        congr 1; ext v; simp
      have hm_bound : Real.logb 2 (Fintype.card (Fin m)) ≤ τ + Real.logb 2 (2 * Lval + 2) := by
        rw [Fintype.card_fin]
        have hm_pos_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
        have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ τ :=
          Real.one_le_rpow (by norm_num) hτ_nn
        have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ τ * (2 * Lval + 2) := by
          have hceil : (m : ℝ) ≤ Lval / α₀ + 2 := by
            have h1 : (⌈Lval / α₀⌉₊ : ℝ) < Lval / α₀ + 1 := Nat.ceil_lt_add_one (by positivity)
            push_cast [m]
            linarith
          have hLα : Lval / α₀ = 2 * (2 : ℝ) ^ τ * Lval := by
            have h2ne : (2 : ℝ) ^ τ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) τ).ne'
            dsimp [α₀]
            rw [Real.rpow_neg (by norm_num)]
            field_simp [h2ne]
          rw [hLα] at hceil
          linarith
        have hlogm := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hm_pos_r hm_le
        have hmul_log : Real.logb 2 ((2 : ℝ) ^ τ * (2 * Lval + 2)) =
            τ + Real.logb 2 (2 * Lval + 2) := by
          rw [Real.logb_mul (Real.rpow_pos_of_pos (by norm_num) τ).ne' (by linarith),
            Real.logb_rpow (by norm_num) (by norm_num)]
        exact hlogm.trans_eq hmul_log
      have hlogL_bound : Real.logb 2 (2 * Lval + 2) ≤
          (n : ℝ) * (ε / 5) + (4 * ε' - Real.log ε') / Real.log 2 := by
        have hpos_arg : 0 < 2 * Lval + 2 := by linarith
        have hle_lin := Real.log_le_sub_one_of_pos (mul_pos hε' hpos_arg)
        rw [Real.log_mul hε'.ne' hpos_arg.ne'] at hle_lin
        have hlog_le : Real.log (2 * Lval + 2) ≤ ε' * (2 * Lval + 2) - Real.log ε' := by linarith
        have hexp : ε' * (2 * Lval + 2) - Real.log ε' =
            (n : ℝ) * (ε' * (2 * logV)) + (4 * ε' - Real.log ε') := by
          dsimp [Lval]; ring
        rw [hexp] at hlog_le
        rw [Real.logb]
        have hdiv := div_le_div_of_nonneg_right hlog_le hlog2.le
        have h1 : ((n : ℝ) * (ε' * (2 * logV)) + (4 * ε' - Real.log ε')) / Real.log 2 =
            (n : ℝ) * (ε' * (2 * logV) / Real.log 2) + (4 * ε' - Real.log ε') / Real.log 2 := by
          ring
        have h2 : (n : ℝ) * (ε' * (2 * logV) / Real.log 2) ≤ (n : ℝ) * (ε / 5) :=
          mul_le_mul_of_nonneg_left hε'_mul hn_pos.le
        linarith
      have hcard_fn : Real.logb 2 (Fintype.card (Fin n → V)) =
          (n : ℝ) * Real.logb 2 (Fintype.card V) := by
        rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow]
      have hbad_nn : 0 ≤ (∑ v ∈ Gₙᶜ, (pₙ v).toReal) :=
        Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      have hlogV2_nn : 0 ≤ Real.logb 2 (Fintype.card V) :=
        Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr hV_pos)
      have hmul_bad : (∑ v ∈ Gₙᶜ, (pₙ v).toReal) * Real.logb 2 (Fintype.card (Fin n → V)) ≤
          2 * η * ((n : ℝ) * Real.logb 2 (Fintype.card V)) := by
        rw [hcard_fn]
        exact mul_le_mul_of_nonneg_right hpBad (mul_nonneg hn_pos.le hlogV2_nn)
      have htotal_ent : chromaticEntropy (G.orPow n) pₙ ≤
          (n : ℝ) * (kornerEntropy G p + 2 * (ε / 5)) + C₀ := by
        have h2η : 2 * η * ((n : ℝ) * Real.logb 2 (Fintype.card V)) =
            2 * (channelInfoVariance p K / δ ^ 2) * Real.logb 2 (Fintype.card V) := by
          dsimp [η]; field_simp [hn_pos.ne']
        rw [hbad_eq] at hsum_le
        have hτ_eq : τ = (n : ℝ) * (kornerEntropy G p + ε / 5) := by
          dsimp [τ, δ]; rw [hI_eq]
        rw [hτ_eq] at hm_bound
        have hsum_n : (n : ℝ) * (kornerEntropy G p + ε / 5) + (n : ℝ) * (ε / 5) =
            (n : ℝ) * (kornerEntropy G p + 2 * (ε / 5)) := by ring
        dsimp only [C₀]
        linarith
      calc chromaticEntropy (G.orPow n) pₙ / (n : ℝ)
          ≤ ((n : ℝ) * (kornerEntropy G p + 2 * (ε / 5)) + C₀) / (n : ℝ) :=
              div_le_div_of_nonneg_right htotal_ent hn_pos.le
        _ = kornerEntropy G p + 2 * (ε / 5) + C₀ / (n : ℝ) := by
              rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']
    have hrhs_lim : Tendsto (fun n : ℕ ↦ kornerEntropy G p + 2 * (ε / 5) + C₀ / (n : ℝ))
        atTop (𝓝 (kornerEntropy G p + 2 * (ε / 5))) := by
      simpa [add_zero] using
        (tendsto_const_nhds (x := kornerEntropy G p + 2 * (ε / 5))).add
          ((tendsto_const_nhds (x := C₀)).div_atTop tendsto_natCast_atTop_atTop)
    have hL_le := le_of_tendsto_of_tendsto hL hrhs_lim hev_bound
    linarith
  · exact ge_of_tendsto hL <| (eventually_ge_atTop 1).mono fun n hn ↦
      kornerEntropy_le_chromaticEntropy_orPow_div G p hn

private lemma chromaticEntropy_orPow_mul_le [Fintype V] (G : SimpleGraph V) (p : PMF V)
    (q m₀ : ℕ) :
    chromaticEntropy (G.orPow (q * m₀)) (PMF.pi fun _ : Fin (q * m₀) ↦ p) ≤
      (q : ℝ) * chromaticEntropy (G.orPow m₀) (PMF.pi fun _ : Fin m₀ ↦ p) := by
  induction q with
  | zero =>
    rw [zero_mul, Nat.cast_zero, zero_mul]
    exact (chromaticEntropy_le_logb_card _ _).trans_eq (by simp)
  | succ q ih =>
    have hsub := subadditive_chromaticEntropy_orPow G p (q * m₀) m₀
    rw [← Nat.add_one_mul] at hsub
    push_cast
    linarith

/-- **Uniform $n$-type upper bound**: for any finite family of probabilistic graphs
$\{(G_i, p_i)\}_{i \in \iota}$ and any $\varepsilon > 0$, there exists $N \ge 1$ such that for all
$n \ge N$ and every composition $(k_i)_{i \in \iota}$ with $\sum_{i \in \iota} k_i = n$,
$$H_\chi\Bigl(\bigvee_{i \in \iota} G_i^{\vee k_i}, \prod_{i \in \iota} p_i^{\otimes k_i}\Bigr)
  \le \sum_{i \in \iota} k_i H_\kappa(G_i, p_i) + n \varepsilon.$$ -/
theorem exists_forall_sum_eq_chromaticEntropy_piOrProd_orPow_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ι → Type*} [∀ i, Fintype (W i)]
    (G : ∀ i, SimpleGraph (W i)) (p : ∀ i, PMF (W i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ k : ι → ℕ, (∑ i : ι, k i = n) →
      chromaticEntropy (SimpleGraph.piOrProd fun i ↦ (G i).orPow (k i))
        (PMF.pi fun i ↦ PMF.pi fun _ : Fin (k i) ↦ p i) ≤
        (∑ i : ι, (k i : ℝ) * kornerEntropy (G i) (p i)) + (n : ℝ) * ε := by
  classical
  have hε2 : 0 < ε / 2 := by positivity
  have hsingle : ∀ i : ι, ∃ mᵢ : ℕ, 1 ≤ mᵢ ∧ ∀ m : ℕ, mᵢ ≤ m →
      chromaticEntropy ((G i).orPow m) (PMF.pi fun _ : Fin m ↦ p i) / (m : ℝ) ≤
        kornerEntropy (G i) (p i) + ε / 2 := fun i ↦ by
    have hlim := tendsto_chromaticEntropy_orPow_div_eq_kornerEntropy (G i) (p i)
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨M₀, hM₀⟩ := hlim (ε / 2) hε2
    refine ⟨max M₀ 1, le_max_right _ _, fun m hm ↦ ?_⟩
    have hm' := hM₀ m ((le_max_left M₀ 1).trans hm)
    rw [Real.dist_eq, abs_lt] at hm'
    linarith
  choose mᵢ _ hmᵢ using hsingle
  let m₀ : ℕ := (Finset.univ.sup mᵢ) + 1
  have hm₀_pos : 1 ≤ m₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hm₀_pos_r : (0 : ℝ) < m₀ := by exact_mod_cast hm₀_pos
  have hm₀_rate : ∀ i : ι,
      chromaticEntropy ((G i).orPow m₀) (PMF.pi fun _ : Fin m₀ ↦ p i) ≤
        (m₀ : ℝ) * (kornerEntropy (G i) (p i) + ε / 2) := fun i ↦ by
    have hle := hmᵢ i m₀ ((Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _))
    exact ((div_le_iff₀ hm₀_pos_r).mp hle).trans_eq (mul_comm _ _)
  let R₀ : ℝ := ∑ i : ι, (m₀ : ℝ) * Real.logb 2 (Fintype.card (W i))
  have hR₀_nn : 0 ≤ R₀ := Finset.sum_nonneg fun i _ ↦ by
    have hcard : 1 ≤ Fintype.card (W i) :=
      Fintype.card_pos_iff.mpr (p i).support_nonempty.nonempty
    exact mul_nonneg hm₀_pos_r.le (Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr hcard))
  refine ⟨max 1 ⌈R₀ / (ε / 2)⌉₊, le_max_left _ _, fun n hn k hk ↦ ?_⟩
  have hpi := chromaticEntropy_piOrProd_le (fun i ↦ (G i).orPow (k i))
    (fun i ↦ PMF.pi fun _ : Fin (k i) ↦ p i)
  have hterm : ∀ i : ι,
      chromaticEntropy ((G i).orPow (k i)) (PMF.pi fun _ : Fin (k i) ↦ p i) ≤
        (k i : ℝ) * kornerEntropy (G i) (p i) + (k i : ℝ) * (ε / 2) +
          (m₀ : ℝ) * Real.logb 2 (Fintype.card (W i)) := fun i ↦ by
    have hdiv_mod : (k i / m₀) * m₀ + k i % m₀ = k i := Nat.div_add_mod' (k i) m₀
    have hsub : chromaticEntropy ((G i).orPow (k i)) (PMF.pi fun _ : Fin (k i) ↦ p i) ≤
        chromaticEntropy ((G i).orPow ((k i / m₀) * m₀))
          (PMF.pi fun _ : Fin ((k i / m₀) * m₀) ↦ p i) +
        chromaticEntropy ((G i).orPow (k i % m₀)) (PMF.pi fun _ : Fin (k i % m₀) ↦ p i) := by
      have h0 := subadditive_chromaticEntropy_orPow (G i) (p i) ((k i / m₀) * m₀) (k i % m₀)
      rwa [hdiv_mod] at h0
    have hmain : chromaticEntropy ((G i).orPow ((k i / m₀) * m₀))
        (PMF.pi fun _ : Fin ((k i / m₀) * m₀) ↦ p i) ≤
        (k i : ℝ) * (kornerEntropy (G i) (p i) + ε / 2) := by
      have h1 := chromaticEntropy_orPow_mul_le (G i) (p i) (k i / m₀) m₀
      have h2 : ((k i / m₀ : ℕ) : ℝ) *
          chromaticEntropy ((G i).orPow m₀) (PMF.pi fun _ : Fin m₀ ↦ p i) ≤
          ((k i / m₀ : ℕ) : ℝ) * ((m₀ : ℝ) * (kornerEntropy (G i) (p i) + ε / 2)) :=
        mul_le_mul_of_nonneg_left (hm₀_rate i) (Nat.cast_nonneg _)
      have h3 : ((k i / m₀ : ℕ) : ℝ) * (m₀ : ℝ) ≤ (k i : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (k i) m₀
      have hk_nn : 0 ≤ kornerEntropy (G i) (p i) + ε / 2 :=
        add_nonneg (kornerEntropy_nonneg _ _) hε2.le
      have h4 : ((k i / m₀ : ℕ) : ℝ) * ((m₀ : ℝ) * (kornerEntropy (G i) (p i) + ε / 2)) ≤
          (k i : ℝ) * (kornerEntropy (G i) (p i) + ε / 2) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h3 hk_nn
      exact h1.trans (h2.trans h4)
    have hrem : chromaticEntropy ((G i).orPow (k i % m₀))
        (PMF.pi fun _ : Fin (k i % m₀) ↦ p i) ≤
        (m₀ : ℝ) * Real.logb 2 (Fintype.card (W i)) := by
      have h1 := chromaticEntropy_le_pmfEntropyBase ((G i).orPow (k i % m₀))
        (PMF.pi fun _ : Fin (k i % m₀) ↦ p i)
      rw [pmfEntropyBase_pi_const] at h1
      have h2 := pmfEntropyBase_le_logb_card (p i)
      have hmod_le : ((k i % m₀ : ℕ) : ℝ) ≤ (m₀ : ℝ) := by
        exact_mod_cast (Nat.mod_lt (k i) hm₀_pos).le
      have hcard : 1 ≤ Fintype.card (W i) :=
        Fintype.card_pos_iff.mpr (p i).support_nonempty.nonempty
      have hlog_nn : 0 ≤ Real.logb 2 (Fintype.card (W i)) :=
        Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr hcard)
      calc chromaticEntropy ((G i).orPow (k i % m₀)) (PMF.pi fun _ : Fin (k i % m₀) ↦ p i)
          ≤ ((k i % m₀ : ℕ) : ℝ) * pmfEntropyBase 2 (p i) := h1
        _ ≤ ((k i % m₀ : ℕ) : ℝ) * Real.logb 2 (Fintype.card (W i)) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ ≤ (m₀ : ℝ) * Real.logb 2 (Fintype.card (W i)) :=
            mul_le_mul_of_nonneg_right hmod_le hlog_nn
    linarith
  have hsum_k : (∑ i : ι, (k i : ℝ)) = (n : ℝ) := by exact_mod_cast hk
  have hR₀_le : R₀ ≤ (n : ℝ) * (ε / 2) := by
    have hceil : R₀ / (ε / 2) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈R₀ / (ε / 2)⌉₊).trans hn)
    exact (div_le_iff₀ hε2).mp hceil
  calc chromaticEntropy (SimpleGraph.piOrProd fun i ↦ (G i).orPow (k i))
        (PMF.pi fun i ↦ PMF.pi fun _ : Fin (k i) ↦ p i)
      ≤ ∑ i : ι, chromaticEntropy ((G i).orPow (k i)) (PMF.pi fun _ : Fin (k i) ↦ p i) := hpi
    _ ≤ ∑ i : ι, ((k i : ℝ) * kornerEntropy (G i) (p i) + (k i : ℝ) * (ε / 2) +
          (m₀ : ℝ) * Real.logb 2 (Fintype.card (W i))) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : ι, (k i : ℝ) * kornerEntropy (G i) (p i)) + (∑ i : ι, (k i : ℝ)) * (ε / 2) +
          R₀ := by
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, R₀]
    _ ≤ (∑ i : ι, (k i : ℝ) * kornerEntropy (G i) (p i)) + (n : ℝ) * ε := by
        rw [hsum_k]; linarith

end AlonOrlitsky

end InformationTheory

end
