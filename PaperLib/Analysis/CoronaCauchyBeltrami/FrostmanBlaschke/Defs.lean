module

public import PaperLib.Analysis.CoronaCauchyBeltrami.GleasonHardy

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# Blaschke Sequences, Normalized Blaschke Products, and Carleson–Newman Classes

Core definitions and basic API for uniformly separated (interpolating) sequences, Blaschke
sequences, normalized infinite Blaschke products in $H^\infty_b(B(0, 1))$
(`Complex.HInftyBanachAlg`), interpolating Blaschke elements, Blaschke elements, and the
Carleson–Newman Blaschke class $\mathcal{F}$,

## Main declarations

- `Complex.IsUniformlySeparatedSeq`, `Complex.IsBlaschkeSeq`,
  `Complex.IsUniformlySeparatedSeq.isBlaschkeSeq`, `Complex.isBlaschkeSeq_of_finite`,
  `Complex.isUniformlySeparatedSeq_of_finite_of_injective`
- `Complex.normalizedBlaschkeFactor`,
  `Complex.norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr`,
  `Complex.norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one`,
  `Complex.one_sub_normalizedBlaschkeFactor`
- `Complex.blaschkeSeqMap`, `Complex.isBoundedHolomorphicOn_blaschkeSeqMap`,
  `Complex.blaschkeSeqHInfty`, `Complex.norm_blaschkeSeqHInfty_le_one`,
  `Complex.coe_blaschkeSeqHInfty_eq_zero_iff`,
  `Complex.blaschkeSeqHInfty_eq_algebraMap_of_forall_ne_zero`
- `Complex.IsInterpolatingBlaschkeElement`, `Complex.IsCarlesonNewmanBlaschke`,
  `Complex.IsBlaschkeElement`, `Complex.IsCarlesonNewmanBlaschke.mul`,
  `Complex.isInterpolatingBlaschkeElement_finiteBlaschkeHInfty`,
  `Complex.isInterpolatingBlaschkeElement_one`, `Complex.isCarlesonNewmanBlaschke_one`

## References

* Konstantinos Maronikolakis, *Simultaneous Approximation by Finite Blaschke Products and
  Bounded Universal Functions*, arXiv:2511.06543 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Metric Filter
open scoped ComplexConjugate Topology

namespace Complex

section BlaschkeSequencesAndProducts

/-- An indexed sequence $z : \iota \to \mathbb{C}$ in $B(0, 1)$ is *uniformly separated* (an
interpolating sequence) if there exists $\delta > 0$ such that for every $k \in \iota$, the
punctured product $\prod_{j \ne k} \rho_{\mathrm{ph}}(z_j, z_k)$ is multipliable and bounded below
by $\delta$. -/
def IsUniformlySeparatedSeq {ι : Type*} (z : ι → ℂ) : Prop :=
  (∀ k, z k ∈ ball (0 : ℂ) 1) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ k : ι,
    (Multipliable fun j : {j : ι // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) ∧
      δ ≤ ∏' j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.val) (z k)

/-- Explicit propositional formula for `Complex.IsUniformlySeparatedSeq`. -/
theorem isUniformlySeparatedSeq_def {ι : Type*} (z : ι → ℂ) :
    IsUniformlySeparatedSeq z = ((∀ k, z k ∈ ball (0 : ℂ) 1) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ k : ι,
      (Multipliable fun j : {j : ι // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) ∧
        δ ≤ ∏' j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) := rfl

/-- Definitional characterization of `Complex.IsUniformlySeparatedSeq`. -/
@[simp, grind =]
theorem isUniformlySeparatedSeq_iff {ι : Type*} {z : ι → ℂ} :
    IsUniformlySeparatedSeq z ↔ (∀ k, z k ∈ ball (0 : ℂ) 1) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ k : ι,
      (Multipliable fun j : {j : ι // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) ∧
        δ ≤ ∏' j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.val) (z k) := Iff.rfl

/-- An indexed sequence $z : \iota \to \mathbb{C}$ in $B(0, 1)$ is a *Blaschke sequence* if
$\sum_{k \in \iota} (1 - \|z_k\|) < \infty$. -/
def IsBlaschkeSeq {ι : Type*} (z : ι → ℂ) : Prop :=
  (∀ k, z k ∈ ball (0 : ℂ) 1) ∧ Summable (fun k : ι ↦ 1 - ‖z k‖)

/-- Explicit propositional formula for `Complex.IsBlaschkeSeq`. -/
theorem isBlaschkeSeq_def {ι : Type*} (z : ι → ℂ) :
    IsBlaschkeSeq z = ((∀ k, z k ∈ ball (0 : ℂ) 1) ∧ Summable (fun k : ι ↦ 1 - ‖z k‖)) := rfl

/-- Definitional characterization of `Complex.IsBlaschkeSeq`. -/
@[simp, grind =]
theorem isBlaschkeSeq_iff {ι : Type*} {z : ι → ℂ} :
    IsBlaschkeSeq z ↔ (∀ k, z k ∈ ball (0 : ℂ) 1) ∧ Summable (fun k : ι ↦ 1 - ‖z k‖) := Iff.rfl

private lemma summable_of_exp_prod_ge {α : Type*} {u f : α → ℝ} {c δ : ℝ}
    (hu0 : ∀ a, 0 ≤ u a) (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1)
    (hc : 0 < c) (hδ : 0 < δ) (hfe : ∀ a, f a ≤ Real.exp (-c * u a))
    (hm : Multipliable f) (hge : δ ≤ ∏' a, f a) : Summable u := by
  refine summable_of_sum_le hu0 (c := (-Real.log δ) / c) fun s ↦ ?_
  have hts : (∏' a, f a) ≤ ∏ a ∈ s, f a := le_of_tendsto hm.hasProd <| by
    filter_upwards [Filter.eventually_ge_atTop s] with t hst
    exact Finset.prod_le_prod_of_subset_of_le_one₀ hst (fun a _ ↦ hf0 a) (fun a _ _ ↦ hf1 a)
  have hle : δ ≤ Real.exp (-(c * ∑ a ∈ s, u a)) := by
    calc δ ≤ ∏ a ∈ s, f a := hge.trans hts
      _ ≤ ∏ a ∈ s, Real.exp (-c * u a) := Finset.prod_le_prod₀ (fun a _ ↦ hf0 a) (fun a _ ↦ hfe a)
      _ = Real.exp (∑ a ∈ s, (-c * u a)) := (Real.exp_sum s _).symm
      _ = Real.exp (-(c * ∑ a ∈ s, u a)) := by
          congr 1; simp_rw [neg_mul]; rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hlog := Real.log_le_log hδ hle
  rw [Real.log_exp] at hlog; rw [le_div_iff₀' hc]; linarith

private lemma pseudoHyperbolicExpr_le_exp_of_norm_lt_one {w a : ℂ} (hw : ‖w‖ < 1) (ha : ‖a‖ < 1) :
    TauCeti.pseudoHyperbolicExpr w a ≤ Real.exp (-((1 - ‖a‖ ^ 2) / 8) * (1 - ‖w‖)) := by
  set c : ℝ := (1 - ‖a‖ ^ 2) / 8
  have ha_sq : 0 < 1 - ‖a‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha
  have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw.le ha
  have hden_le : ‖1 - starRingEnd ℂ a * w‖ ≤ 2 :=
    (norm_sub_le 1 _).trans (by
      rw [norm_one, norm_mul, norm_conj]
      linarith [mul_le_mul ha.le hw.le (norm_nonneg w) zero_le_one])
  set r : ℝ := TauCeti.pseudoHyperbolicExpr w a
  have hsq_eq : 1 - r ^ 2 = ((1 - ‖w‖ ^ 2) * (1 - ‖a‖ ^ 2)) / ‖1 - starRingEnd ℂ a * w‖ ^ 2 := by
    dsimp [r]; rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_pow,
      one_sub_div (pow_ne_zero 2 hden_pos.ne'), TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub]
  have hr_lt : r < 1 := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hw ha
  have hsq_ge : 2 * c * (1 - ‖w‖) ≤ 1 - r ^ 2 := by
    rw [hsq_eq, le_div_iff₀ (pow_pos hden_pos 2)]
    have h1 : (2 * c * (1 - ‖w‖)) * ‖1 - starRingEnd ℂ a * w‖ ^ 2 ≤ (2 * c * (1 - ‖w‖)) * 4 :=
      mul_le_mul_of_nonneg_left (by nlinarith)
        (mul_nonneg (by dsimp [c]; positivity) (sub_nonneg.mpr hw.le))
    have h2 : (2 * c * (1 - ‖w‖)) * 4 = (1 - ‖w‖) * (1 - ‖a‖ ^ 2) := by dsimp [c]; ring
    linarith [mul_le_mul_of_nonneg_right (show 1 - ‖w‖ ≤ 1 - ‖w‖ ^ 2 by nlinarith [norm_nonneg w])
      ha_sq.le]
  have h1_sub_ge : c * (1 - ‖w‖) ≤ 1 - r := by
    nlinarith [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, sub_nonneg.mpr hr_lt.le]
  linarith [Real.add_one_le_exp (-c * (1 - ‖w‖))]

/-- Every uniformly separated (interpolating) sequence in $B(0, 1)$ is unconditionally a Blaschke
sequence ($\sum_k (1 - \|z_k\|) < \infty$). -/
theorem IsUniformlySeparatedSeq.isBlaschkeSeq {ι : Type*} {z : ι → ℂ}
    (hz : IsUniformlySeparatedSeq z) : IsBlaschkeSeq z := by
  refine ⟨hz.1, ?_⟩
  rcases isEmpty_or_nonempty ι with _ | hne
  · exact summable_empty
  · obtain ⟨k₀⟩ := hne
    rcases hz.2 with ⟨δ, hδ_pos, hsep⟩
    have hzk : ∀ k, ‖z k‖ < 1 := fun k ↦ mem_ball_zero_iff.mp (hz.1 k)
    have hnonneg : ∀ k, 0 ≤ 1 - ‖z k‖ := fun k ↦ sub_nonneg.mpr (hzk k).le
    have hc_pos : 0 < (1 - ‖z k₀‖ ^ 2) / 8 :=
      div_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (hzk k₀)) (by norm_num)
    obtain ⟨hm, hδ_le⟩ := hsep k₀
    have hsum_sub : Summable (fun j : {j : ι // j ≠ k₀} ↦ 1 - ‖z j.val‖) :=
      summable_of_exp_prod_ge (fun j ↦ hnonneg j.val)
        (fun j ↦ TauCeti.pseudoHyperbolicExpr_nonneg (z j.val) (z k₀))
        (fun j ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one (hzk j.val) (hzk k₀)).le)
        hc_pos hδ_pos (fun j ↦ pseudoHyperbolicExpr_le_exp_of_norm_lt_one (hzk j.val) (hzk k₀))
        hm hδ_le
    classical
    refine summable_of_sum_le hnonneg (c :=
        (1 - ‖z k₀‖) + ∑' j : {j : ι // j ≠ k₀}, (1 - ‖z j.val‖))
      fun s ↦ ?_
    have hsum_s' := (Finset.sum_subtype_eq_sum_filter (s := s) (p := fun j ↦ j ≠ k₀)
      (fun k ↦ 1 - ‖z k‖)).symm.trans_le
      (hsum_sub.sum_le_tsum (s.subtype fun j ↦ j ≠ k₀) fun j _ ↦ hnonneg j.val)
    have hpart := (Finset.sum_filter_add_sum_filter_not s (fun j ↦ j ≠ k₀) (fun k ↦ 1 - ‖z k‖)).symm
    have hle_k0 : ∑ k ∈ s.filter (fun j ↦ ¬ j ≠ k₀), (1 - ‖z k‖) ≤ 1 - ‖z k₀‖ := by
      have hsub : s.filter (fun j ↦ ¬ j ≠ k₀) ⊆ {k₀} := fun x hx ↦ by simp_all
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hnonneg k).trans_eq (by simp)
    linarith

/-- Every finite sequence in $B(0, 1)$ is a Blaschke sequence. -/
theorem isBlaschkeSeq_of_finite {ι : Type*} [Finite ι] {z : ι → ℂ}
    (hz : ∀ k, z k ∈ ball (0 : ℂ) 1) : IsBlaschkeSeq z := by
  cases nonempty_fintype ι; exact ⟨hz, (hasSum_fintype (fun k : ι ↦ 1 - ‖z k‖)).summable⟩

/-- Every injective finite sequence in $B(0, 1)$ is uniformly separated. -/
theorem isUniformlySeparatedSeq_of_finite_of_injective {ι : Type*} [Finite ι] {z : ι → ℂ}
    (hz : ∀ k, z k ∈ ball (0 : ℂ) 1) (hinj : Function.Injective z) :
    IsUniformlySeparatedSeq z := by
  classical
  cases nonempty_fintype ι; refine ⟨hz, ?_⟩
  rcases isEmpty_or_nonempty ι with _ | hne
  · exact ⟨1, zero_lt_one, fun k ↦ isEmptyElim k⟩
  · let P : ι → ℝ := fun k ↦ ∏ j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.val) (z k)
    obtain ⟨k₀, _, hmin⟩ := Finset.univ.exists_min_image P (Finset.univ_nonempty_iff.mpr hne)
    refine ⟨P k₀, Finset.prod_pos fun j _ ↦ lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg _ _)
      (Ne.symm ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball (hz j.val) (hz k₀)).not.mpr
        fun h ↦ j.property (hinj h))), fun k ↦ ⟨(hasProd_fintype _).multipliable, ?_⟩⟩
    rw [tprod_fintype]; exact hmin k (Finset.mem_univ k)

/-- Negative non-tautology witness: the constant sequence $z_n = 0$ on $\mathbb{N}$ is not a
Blaschke sequence. -/
theorem not_isBlaschkeSeq_const_zero : ¬ IsBlaschkeSeq (fun _ : ℕ ↦ (0 : ℂ)) := by
  rintro ⟨_, hsum⟩
  have htend := hsum.tendsto_atTop_zero
  simp only [norm_zero, sub_zero] at htend
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)

/-- Negative non-tautology witness: the constant sequence $z_n = 0$ on $\mathbb{N}$ is not
uniformly separated. -/
theorem not_isUniformlySeparatedSeq_const_zero : ¬ IsUniformlySeparatedSeq (fun _ : ℕ ↦ (0 : ℂ)) :=
  fun h ↦ not_isBlaschkeSeq_const_zero h.isBlaschkeSeq

/-- Normalized Blaschke factor $b_a^{\mathrm{norm}}(z)$: equal to $z$ if $a = 0$, and to
$\frac{\bar{a}}{\|a\|} \frac{a - z}{1 - \bar{a} z}$ if $a \ne 0$. -/
noncomputable def normalizedBlaschkeFactor (a z : ℂ) : ℂ :=
  if a = 0 then z else (starRingEnd ℂ a / (‖a‖ : ℂ)) * ((a - z) / (1 - starRingEnd ℂ a * z))

/-- Explicit formula for `Complex.normalizedBlaschkeFactor`. -/
theorem normalizedBlaschkeFactor_def (a z : ℂ) : normalizedBlaschkeFactor a z = if a = 0 then z
      else (starRingEnd ℂ a / (‖a‖ : ℂ)) * ((a - z) / (1 - starRingEnd ℂ a * z)) := rfl

/-- At center $a = 0$, the normalized Blaschke factor reduces to the identity map $z \mapsto z$. -/
@[simp, grind =]
theorem normalizedBlaschkeFactor_zero (z : ℂ) : normalizedBlaschkeFactor 0 z = z := by
  simp [normalizedBlaschkeFactor]

/-- Modulus identity $\|b_a^{\mathrm{norm}}(z)\| = \rho_{\mathrm{ph}}(z, a)$ for all $a, z \in
\mathbb{C}$. -/
theorem norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr (a z : ℂ) :
    ‖normalizedBlaschkeFactor a z‖ = TauCeti.pseudoHyperbolicExpr z a := by
  by_cases ha0 : a = 0
  · simp [normalizedBlaschkeFactor, ha0]
  · have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    rw [normalizedBlaschkeFactor, ite_eq_right_iff.mpr fun h ↦ absurd h ha0, norm_mul, norm_div,
      norm_conj, Complex.norm_of_nonneg hapos.le, div_self hapos.ne', one_mul,
      TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, norm_div, norm_sub_rev]

private lemma norm_normalizedBlaschkeFactor_le_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖normalizedBlaschkeFactor a z‖ ≤ 1 := by
  rw [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr]
  exact (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hz ha).le

/-- Every normalized Blaschke factor with center $a \in B(0, 1)$ is unimodular on the unit circle
$\|z\| = 1$. -/
theorem norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) : ‖normalizedBlaschkeFactor a z‖ = 1 := by
  rw [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr,
    TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
  have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz.le ha
  have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z a
  rw [hz, one_pow, sub_self, zero_mul, sub_eq_zero] at hid
  rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hid.symm, div_self hden_pos.ne']

private lemma normalizedBlaschkeFactor_eq_zero_iff {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    normalizedBlaschkeFactor a z = 0 ↔ z = a := by
  by_cases ha0 : a = 0
  · simp [normalizedBlaschkeFactor, ha0]
  · have hnorm_ne : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)
    have hconj_ne : starRingEnd ℂ a ≠ 0 := star_ne_zero.mpr ha0
    have hden := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz ha
    rw [normalizedBlaschkeFactor, ite_eq_right_iff.mpr fun h ↦ absurd h ha0,
      mul_eq_zero, div_eq_zero_iff, div_eq_zero_iff,
      or_iff_right (not_or.mpr ⟨hconj_ne, hnorm_ne⟩), or_iff_left hden, sub_eq_zero, eq_comm]

/-- Deviation identity $1 - b_a^{\mathrm{norm}}(z) = (1 - \|a\|)(1 + (\bar{a}/\|a\|) z) /
(1 - \bar{a} z)$ for $a \ne 0$ and $1 - \bar{a} z \ne 0$. -/
theorem one_sub_normalizedBlaschkeFactor {a z : ℂ} (ha0 : a ≠ 0)
    (hden : 1 - starRingEnd ℂ a * z ≠ 0) :
    1 - normalizedBlaschkeFactor a z =
      ((1 - ‖a‖ : ℝ) : ℂ) * (1 + (starRingEnd ℂ a / (‖a‖ : ℂ)) * z) /
        (1 - starRingEnd ℂ a * z) := by
  have hnorm_ne : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)
  rw [normalizedBlaschkeFactor, ite_eq_right_iff.mpr fun h ↦ absurd h ha0,
    ← mul_div_assoc, one_sub_div hden]
  congr 1; refine mul_right_cancel₀ hnorm_ne ?_; push_cast
  have h1 : (starRingEnd ℂ a / (‖a‖ : ℂ)) * (‖a‖ : ℂ) = starRingEnd ℂ a :=
    div_mul_cancel₀ _ hnorm_ne
  calc (1 - starRingEnd ℂ a * z - starRingEnd ℂ a / ↑‖a‖ * (a - z)) * ↑‖a‖
      = (1 - starRingEnd ℂ a * z) * ↑‖a‖ - ((starRingEnd ℂ a / ↑‖a‖) * ↑‖a‖) * (a - z) := by ring
    _ = ↑‖a‖ - starRingEnd ℂ a * a + (1 - ↑‖a‖) * (starRingEnd ℂ a * z) := by rw [h1]; ring
    _ = (1 - ↑‖a‖) * (↑‖a‖ + ((starRingEnd ℂ a / ↑‖a‖) * ↑‖a‖) * z) := by
        rw [Complex.conj_mul' a, h1]; ring
    _ = (1 - ↑‖a‖) * (1 + starRingEnd ℂ a / ↑‖a‖ * z) * ↑‖a‖ := by ring

private lemma norm_normalizedBlaschkeFactor_sub_one_le {a z : ℂ} {r : ℝ}
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hr1 : r < 1) (hz : z ∈ closedBall (0 : ℂ) r) :
    ‖normalizedBlaschkeFactor a z - 1‖ ≤ ((1 + r) / (1 - r)) * (1 - ‖a‖) := by
  have hz_le : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz_le
  have hden_pos :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one (hz_le.trans_lt hr1).le ha
  have hden_ge : 1 - r ≤ ‖1 - starRingEnd ℂ a * z‖ := by
    have htri := norm_sub_le (1 - starRingEnd ℂ a * z) (-(starRingEnd ℂ a * z))
    rw [show (1 - starRingEnd ℂ a * z) - (-(starRingEnd ℂ a * z)) = 1 by ring,
      norm_one, norm_neg, norm_mul, norm_conj] at htri
    linarith [mul_le_mul ha.le hz_le (norm_nonneg _) zero_le_one]
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hunit : ‖starRingEnd ℂ a / (‖a‖ : ℂ)‖ = 1 := by
    rw [norm_div, norm_conj, Complex.norm_of_nonneg hapos.le, div_self hapos.ne']
  have hnum_le : ‖1 + (starRingEnd ℂ a / (‖a‖ : ℂ)) * z‖ ≤ 1 + r :=
    (norm_add_le 1 _).trans (by rw [norm_one, norm_mul, hunit, one_mul]; linarith)
  have ha_nonneg : 0 ≤ 1 - ‖a‖ := sub_nonneg.mpr ha.le
  rw [norm_sub_rev, one_sub_normalizedBlaschkeFactor ha0 (norm_ne_zero_iff.mp hden_pos.ne'),
    norm_div, norm_mul, Complex.norm_of_nonneg ha_nonneg, div_le_iff₀ hden_pos]
  calc (1 - ‖a‖) * ‖1 + (starRingEnd ℂ a / (‖a‖ : ℂ)) * z‖
      ≤ (1 - ‖a‖) * (1 + r) := mul_le_mul_of_nonneg_left hnum_le ha_nonneg
    _ = (((1 + r) / (1 - r)) * (1 - ‖a‖)) * (1 - r) := by field_simp [(sub_pos.mpr hr1).ne']
    _ ≤ (((1 + r) / (1 - r)) * (1 - ‖a‖)) * ‖1 - starRingEnd ℂ a * z‖ :=
        mul_le_mul_of_nonneg_left hden_ge
          (mul_nonneg (div_nonneg (by linarith) (sub_nonneg.mpr hr1.le)) ha_nonneg)

private lemma differentiableOn_normalizedBlaschkeFactor {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (normalizedBlaschkeFactor a) (ball (0 : ℂ) 1) := by
  by_cases ha0 : a = 0
  · rw [show normalizedBlaschkeFactor a = id from funext fun z ↦ by
      simp [normalizedBlaschkeFactor, ha0]]
    exact differentiableOn_id
  · rw [show normalizedBlaschkeFactor a =
        fun z ↦ (starRingEnd ℂ a / (‖a‖ : ℂ)) * ((a - z) / (1 - starRingEnd ℂ a * z)) from
      funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
    exact (differentiableOn_const _).mul (((differentiableOn_const a).sub differentiableOn_id).div
      ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
      fun _ hz ↦ TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz ha)

private lemma continuousOn_normalizedBlaschkeFactor {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ContinuousOn (normalizedBlaschkeFactor a) (closedBall (0 : ℂ) 1) := by
  by_cases ha0 : a = 0
  · rw [show normalizedBlaschkeFactor a = id from funext fun z ↦ by
      simp [normalizedBlaschkeFactor, ha0]]
    exact continuousOn_id
  · rw [show normalizedBlaschkeFactor a =
        fun z ↦ (starRingEnd ℂ a / (‖a‖ : ℂ)) * ((a - z) / (1 - starRingEnd ℂ a * z)) from
      funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
    have hnum : ContinuousOn (fun z : ℂ ↦ a - z) (closedBall (0 : ℂ) 1) :=
      continuousOn_const.sub continuousOn_id
    have hden : ContinuousOn (fun z : ℂ ↦ 1 - starRingEnd ℂ a * z) (closedBall (0 : ℂ) 1) :=
      continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
    exact continuousOn_const.mul (hnum.div hden fun _ hz ↦
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_closedBall_zero_iff.mp hz) (mem_ball_zero_iff.mp ha))

private lemma hasProdUniformlyOn_closedBall_normalizedBlaschkeFactor {ι : Type*} {a : ι → ℂ}
    (ha : IsBlaschkeSeq a) {r : ℝ} (hr1 : r < 1) :
    HasProdUniformlyOn (fun i w ↦ normalizedBlaschkeFactor (a i) w)
      (fun w ↦ ∏' i, normalizedBlaschkeFactor (a i) w) (closedBall (0 : ℂ) r) := by
  let g : ι → ℂ → ℂ := fun i w ↦ normalizedBlaschkeFactor (a i) w - 1
  have hcts : ∀ i, ContinuousOn (g i) (closedBall (0 : ℂ) r) := fun i ↦
    ((continuousOn_normalizedBlaschkeFactor (ha.1 i)).mono
      (closedBall_subset_closedBall hr1.le)).sub continuousOn_const
  have hbound : ∀ᶠ i in cofinite, ∀ w ∈ closedBall (0 : ℂ) r,
      ‖g i w‖ ≤ ((1 + r) / (1 - r)) * (1 - ‖a i‖) := by
    filter_upwards [ha.2.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hi w hw
    have hi0 : a i ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, sub_zero] at hi; linarith
    exact norm_normalizedBlaschkeFactor_sub_one_le hi0 (mem_ball_zero_iff.mp (ha.1 i)) hr1 hw
  simpa [g] using Summable.hasProdUniformlyOn_one_add (isCompact_closedBall 0 r)
    (ha.2.mul_left ((1 + r) / (1 - r))) hbound hcts

private lemma summable_norm_normalizedBlaschkeFactor_sub_one {ι : Type*} {a : ι → ℂ}
    (ha : IsBlaschkeSeq a) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Summable (fun i : ι ↦ ‖normalizedBlaschkeFactor (a i) w - 1‖) := by
  refine (ha.2.mul_left ((1 + ‖w‖) / (1 - ‖w‖))).of_norm_bounded_eventually ?_
  filter_upwards [ha.2.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hi
  have hi0 : a i ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, sub_zero] at hi; linarith
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_normalizedBlaschkeFactor_sub_one_le hi0 (mem_ball_zero_iff.mp (ha.1 i))
    (mem_ball_zero_iff.mp hw) (mem_closedBall_zero_iff.mpr le_rfl)

/-- Planar Blaschke product $B_{u, z}(w) := u \prod_{k \in \iota} b_{z_k}^{\mathrm{norm}}(w)$
associated to a unimodular phase $u \in S^1$ (`Circle`) and an indexed sequence $z : \iota \to
\mathbb{C}$. -/
noncomputable def blaschkeSeqMap {ι : Type*} (u : Circle) (z : ι → ℂ) (w : ℂ) : ℂ :=
  (u : ℂ) * ∏' k : ι, normalizedBlaschkeFactor (z k) w

/-- Explicit formula for `Complex.blaschkeSeqMap`. -/
theorem blaschkeSeqMap_def {ι : Type*} (u : Circle) (z : ι → ℂ) (w : ℂ) :
    blaschkeSeqMap u z w = (u : ℂ) * ∏' k : ι, normalizedBlaschkeFactor (z k) w := rfl

private lemma norm_blaschkeSeqMap_le_one {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖blaschkeSeqMap u z w‖ ≤ 1 := by
  rw [blaschkeSeqMap_def, norm_mul, Circle.norm_coe, one_mul]
  have hm : Multipliable (fun k : ι ↦ normalizedBlaschkeFactor (z k) w) := by
    simpa using multipliable_one_add_of_summable
      (summable_norm_normalizedBlaschkeFactor_sub_one hz hw)
  refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hm.hasProd)
    (Eventually.of_forall fun s ↦ (Finset.norm_prod_le s _).trans ?_)
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦
    norm_normalizedBlaschkeFactor_le_one (mem_ball_zero_iff.mp (hz.1 k))
      (mem_ball_zero_iff.mp hw)).trans_eq Finset.prod_const_one

/-- For every Blaschke sequence $z : \iota \to \mathbb{C}$ in $B(0, 1)$, the infinite Blaschke
product `blaschkeSeqMap u z` is bounded and holomorphic on $B(0, 1)$ with modulus $\le 1$. -/
theorem isBoundedHolomorphicOn_blaschkeSeqMap {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) :
    IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (blaschkeSeqMap u z) := by
  have hloc : HasProdLocallyUniformlyOn (fun k w ↦ normalizedBlaschkeFactor (z k) w)
      (fun w ↦ ∏' k, normalizedBlaschkeFactor (z k) w) (ball (0 : ℂ) 1) :=
    hasProdLocallyUniformlyOn_of_forall_compact isOpen_ball fun K hK_sub hK_comp ↦ by
      by_cases hKe : K = ∅
      · exact hKe ▸ (hasProdUniformlyOn_closedBall_normalizedBlaschkeFactor hz zero_lt_one).mono
          (empty_subset _)
      · obtain ⟨z₀, hz₀, hmax⟩ :=
          hK_comp.exists_isMaxOn (Set.ne_empty_iff_nonempty.mp hKe) continuous_norm.continuousOn
        exact (hasProdUniformlyOn_closedBall_normalizedBlaschkeFactor hz
          (mem_ball_zero_iff.mp (hK_sub hz₀))).mono fun _ hw ↦ mem_closedBall_zero_iff.mpr (hmax hw)
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hloc
  refine ⟨(differentiableOn_const (u : ℂ)).mul
    (TendstoLocallyUniformlyOn.differentiableOn hloc (Eventually.of_forall fun s ↦
      DifferentiableOn.fun_finsetProd fun k _ ↦
        differentiableOn_normalizedBlaschkeFactor (hz.1 k)) isOpen_ball),
    1, zero_le_one, fun _ hw ↦ norm_blaschkeSeqMap_le_one u hz hw⟩

/-- Bundled Blaschke product in $H^\infty_b(B(0, 1))$ associated to $u \in S^1$ and a Blaschke
sequence $z : \iota \to \mathbb{C}$ in $B(0, 1)$. -/
noncomputable def blaschkeSeqHInfty {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) : HInftyBanachAlg (ball (0 : ℂ) 1) :=
  toHInftyBanachAlg (isBoundedHolomorphicOn_blaschkeSeqMap u hz)

/-- Explicit construction of `Complex.blaschkeSeqHInfty`. -/
theorem blaschkeSeqHInfty_def {ι : Type*} (u : Circle) {z : ι → ℂ} (hz : IsBlaschkeSeq z) :
    blaschkeSeqHInfty u hz =
      toHInftyBanachAlg (isBoundedHolomorphicOn_blaschkeSeqMap u hz) := rfl

/-- Pointwise evaluation of `Complex.blaschkeSeqHInfty` on $B(0, 1)$. -/
@[simp, grind =]
theorem coe_blaschkeSeqHInfty_apply {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) (w : ball (0 : ℂ) 1) :
    (blaschkeSeqHInfty u hz).val w = blaschkeSeqMap u z w.val := rfl

/-- Every bundled infinite Blaschke product satisfies $\|B\| \le 1$ in $H^\infty_b(B(0, 1))$. -/
theorem norm_blaschkeSeqHInfty_le_one {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) : ‖blaschkeSeqHInfty u hz‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).mpr fun w ↦ norm_blaschkeSeqMap_le_one u hz
      w.property

/-- Exact interior zero locus of a bundled Blaschke product on $B(0, 1)$:
`blaschkeSeqHInfty u hz` vanishes at $w \in B(0, 1)$ if and only if $w = z_k$ for some $k$. -/
theorem coe_blaschkeSeqHInfty_eq_zero_iff {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) (w : ball (0 : ℂ) 1) :
    (blaschkeSeqHInfty u hz).val w = 0 ↔ ∃ k : ι, w.val = z k := by
  rw [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, mul_eq_zero,
    or_iff_right (Circle.coe_ne_zero u)]
  have hw_le : ‖w.val‖ ≤ 1 := (mem_ball_zero_iff.mp w.property).le
  refine ⟨fun h0 ↦ ?_, fun ⟨k, hk⟩ ↦ tprod_of_exists_eq_zero
    ⟨k, (normalizedBlaschkeFactor_eq_zero_iff (mem_ball_zero_iff.mp (hz.1 k)) hw_le).mpr hk⟩⟩
  by_contra! hne
  have hfac_ne : ∀ k : ι, 1 + (normalizedBlaschkeFactor (z k) w.val - 1) ≠ 0 := fun k ↦ by
    rw [add_sub_cancel]
    exact (normalizedBlaschkeFactor_eq_zero_iff (mem_ball_zero_iff.mp (hz.1 k)) hw_le).not.mpr
      (hne k)
  have htprod := tprod_one_add_ne_zero_of_summable hfac_ne
    (summable_norm_normalizedBlaschkeFactor_sub_one hz w.property)
  simp only [add_sub_cancel] at htprod; exact htprod h0

/-- If `blaschkeSeqHInfty u hz` has no zeros anywhere in $B(0, 1)$, then $\iota$ is empty and
`blaschkeSeqHInfty u hz` is the unimodular constant `algebraMap ℂ _ u`. -/
theorem blaschkeSeqHInfty_eq_algebraMap_of_forall_ne_zero {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) (hne : ∀ w : ball (0 : ℂ) 1, (blaschkeSeqHInfty u hz).val w ≠ 0) :
    blaschkeSeqHInfty u hz = algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) := by
  have : IsEmpty ι := ⟨fun k ↦
    hne ⟨z k, hz.1 k⟩ ((coe_blaschkeSeqHInfty_eq_zero_iff u hz ⟨z k, hz.1 k⟩).mpr ⟨k, rfl⟩)⟩
  apply Subtype.ext; ext w
  simp [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, Algebra.algebraMap_eq_smul_one]

/-- An element $B \in H^\infty_b(B(0, 1))$ is an *interpolating Blaschke element* if it is either a
bundled finite Blaschke product over a finite subset (`Finset ℂ`) of $B(0, 1)$ or a bundled
Blaschke product over a uniformly separated sequence in $B(0, 1)$. -/
def IsInterpolatingBlaschkeElement (B : HInftyBanachAlg (ball (0 : ℂ) 1)) : Prop :=
  (∃ (u : Circle) (s : Finset ℂ) (hs : ∀ a ∈ s.val, ‖a‖ < 1), B = finiteBlaschkeHInfty u hs) ∨
    (∃ (u : Circle) (z : ℕ → ℂ) (hz : IsUniformlySeparatedSeq z),
      B = blaschkeSeqHInfty u hz.isBlaschkeSeq)

/-- Explicit propositional formula for `Complex.IsInterpolatingBlaschkeElement`. -/
theorem isInterpolatingBlaschkeElement_def (B : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    IsInterpolatingBlaschkeElement B =
      ((∃ (u : Circle) (s : Finset ℂ) (hs : ∀ a ∈ s.val, ‖a‖ < 1), B = finiteBlaschkeHInfty u hs) ∨
        (∃ (u : Circle) (z : ℕ → ℂ) (hz : IsUniformlySeparatedSeq z),
          B = blaschkeSeqHInfty u hz.isBlaschkeSeq)) := rfl

/-- Definitional characterization of `Complex.IsInterpolatingBlaschkeElement`. -/
@[simp, grind =]
theorem isInterpolatingBlaschkeElement_iff {B : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    IsInterpolatingBlaschkeElement B ↔
      (∃ (u : Circle) (s : Finset ℂ) (hs : ∀ a ∈ s.val, ‖a‖ < 1), B = finiteBlaschkeHInfty u hs) ∨
        (∃ (u : Circle) (z : ℕ → ℂ) (hz : IsUniformlySeparatedSeq z),
          B = blaschkeSeqHInfty u hz.isBlaschkeSeq) := Iff.rfl

/-- An element $B \in H^\infty_b(B(0, 1))$ belongs to the *Carleson–Newman Blaschke class*
$\mathcal{F}$ (`IsCarlesonNewmanBlaschke`) if $B$ is a finite product in $H^\infty_b(B(0, 1))$ of
interpolating Blaschke elements. -/
def IsCarlesonNewmanBlaschke (B : HInftyBanachAlg (ball (0 : ℂ) 1)) : Prop :=
  ∃ L : List (HInftyBanachAlg (ball (0 : ℂ) 1)),
    (∀ b ∈ L, IsInterpolatingBlaschkeElement b) ∧ B = L.prod

/-- Explicit propositional formula for `Complex.IsCarlesonNewmanBlaschke`. -/
theorem isCarlesonNewmanBlaschke_def (B : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    IsCarlesonNewmanBlaschke B =
      (∃ L : List (HInftyBanachAlg (ball (0 : ℂ) 1)),
        (∀ b ∈ L, IsInterpolatingBlaschkeElement b) ∧ B = L.prod) := rfl

/-- Definitional characterization of `Complex.IsCarlesonNewmanBlaschke`. -/
@[simp, grind =]
theorem isCarlesonNewmanBlaschke_iff {B : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    IsCarlesonNewmanBlaschke B ↔
      ∃ L : List (HInftyBanachAlg (ball (0 : ℂ) 1)),
        (∀ b ∈ L, IsInterpolatingBlaschkeElement b) ∧ B = L.prod := Iff.rfl

/-- An element $B \in H^\infty_b(B(0, 1))$ is a *Blaschke element* if it is either a bundled finite
Blaschke product on $B(0, 1)$ or a unimodular Blaschke product over a $\mathbb{N}$-indexed Blaschke
sequence in $B(0, 1)$. -/
def IsBlaschkeElement (B : HInftyBanachAlg (ball (0 : ℂ) 1)) : Prop :=
  (∃ (u : Circle) (A : Multiset ℂ) (hA : ∀ a ∈ A, ‖a‖ < 1), B = finiteBlaschkeHInfty u hA) ∨
    (∃ (u : Circle) (z : ℕ → ℂ) (hz : IsBlaschkeSeq z), B = blaschkeSeqHInfty u hz)

/-- Explicit propositional formula for `Complex.IsBlaschkeElement`. -/
theorem isBlaschkeElement_def (B : HInftyBanachAlg (ball (0 : ℂ) 1)) : IsBlaschkeElement B =
      ((∃ (u : Circle) (A : Multiset ℂ) (hA : ∀ a ∈ A, ‖a‖ < 1), B = finiteBlaschkeHInfty u hA) ∨
        (∃ (u : Circle) (z : ℕ → ℂ) (hz : IsBlaschkeSeq z), B = blaschkeSeqHInfty u hz)) := rfl

/-- Definitional characterization of `Complex.IsBlaschkeElement`. -/
@[simp, grind =]
theorem isBlaschkeElement_iff {B : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    IsBlaschkeElement B ↔
      (∃ (u : Circle) (A : Multiset ℂ) (hA : ∀ a ∈ A, ‖a‖ < 1), B = finiteBlaschkeHInfty u hA) ∨
        (∃ (u : Circle) (z : ℕ → ℂ) (hz : IsBlaschkeSeq z), B = blaschkeSeqHInfty u hz) := Iff.rfl

/-- Every interpolating Blaschke element belongs to the Carleson–Newman class $\mathcal{F}$. -/
theorem IsInterpolatingBlaschkeElement.isCarlesonNewmanBlaschke
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsInterpolatingBlaschkeElement B) :
    IsCarlesonNewmanBlaschke B :=
  ⟨[B], by rintro b hb; rw [List.mem_singleton.mp hb]; exact hB, (List.prod_singleton).symm⟩

/-- Every interpolating Blaschke element is a Blaschke element. -/
theorem IsInterpolatingBlaschkeElement.isBlaschkeElement
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsInterpolatingBlaschkeElement B) :
    IsBlaschkeElement B :=
  hB.elim (fun ⟨u, s, hs, h⟩ ↦ Or.inl ⟨u, s.val, hs, h⟩)
    (fun ⟨u, z, hz, h⟩ ↦ Or.inr ⟨u, z, hz.isBlaschkeSeq, h⟩)

/-- Every Blaschke element satisfies $\|B\| \le 1$. -/
theorem IsBlaschkeElement.norm_le_one {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsBlaschkeElement B) : ‖B‖ ≤ 1 :=
  hB.elim (fun ⟨u, _, hA, h⟩ ↦ h ▸ (isInnerElement_finiteBlaschkeHInfty u hA).norm_le_one)
    (fun ⟨u, _, hz, h⟩ ↦ h ▸ norm_blaschkeSeqHInfty_le_one u hz)

/-- Every interpolating Blaschke element satisfies $\|B\| \le 1$. -/
theorem IsInterpolatingBlaschkeElement.norm_le_one {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsInterpolatingBlaschkeElement B) : ‖B‖ ≤ 1 := hB.isBlaschkeElement.norm_le_one

/-- Every Carleson–Newman Blaschke element satisfies $\|B\| \le 1$. -/
theorem IsCarlesonNewmanBlaschke.norm_le_one {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsCarlesonNewmanBlaschke B) : ‖B‖ ≤ 1 := by
  rcases hB with ⟨L, hL, rfl⟩
  induction L with
  | nil => rw [List.prod_nil, norm_one_hInftyBanachAlg_ball]
  | cons b bs ih =>
    rw [List.prod_cons]
    have hb : ‖b‖ ≤ 1 := (hL b List.mem_cons_self).norm_le_one
    have hbs : ‖bs.prod‖ ≤ 1 := ih fun x hx ↦ hL x (List.mem_cons_of_mem b hx)
    exact (norm_mul_le b bs.prod).trans (by nlinarith [norm_nonneg bs.prod])

/-- The Carleson–Newman class $\mathcal{F}$ is closed under multiplication in
$H^\infty_b(B(0, 1))$. -/
theorem IsCarlesonNewmanBlaschke.mul {B₁ B₂ : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (h₁ : IsCarlesonNewmanBlaschke B₁) (h₂ : IsCarlesonNewmanBlaschke B₂) :
    IsCarlesonNewmanBlaschke (B₁ * B₂) := by
  rcases h₁ with ⟨L₁, hL₁, rfl⟩; rcases h₂ with ⟨L₂, hL₂, rfl⟩
  exact ⟨L₁ ++ L₂, fun b hb ↦ (List.mem_append.mp hb).elim (hL₁ b) (hL₂ b),
    (List.prod_append).symm⟩

/-- Every unimodular constant `algebraMap ℂ _ (u : ℂ)` ($u \in S^1$) is an interpolating Blaschke
element. -/
theorem isInterpolatingBlaschkeElement_algebraMap (u : Circle) : IsInterpolatingBlaschkeElement
      (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ)) := by
  refine Or.inl ⟨u, ∅, fun a ha ↦ False.elim (Finset.notMem_empty a ha), ?_⟩
  apply Subtype.ext; ext z; simp [coe_finiteBlaschkeHInfty_apply, Algebra.algebraMap_eq_smul_one]

/-- The multiplicative unit `1` is an interpolating Blaschke element. -/
theorem isInterpolatingBlaschkeElement_one :
    IsInterpolatingBlaschkeElement (1 : HInftyBanachAlg (ball (0 : ℂ) 1)) := by
  simpa using isInterpolatingBlaschkeElement_algebraMap 1

/-- The multiplicative unit `1` belongs to the Carleson–Newman class $\mathcal{F}$. -/
theorem isCarlesonNewmanBlaschke_one :
    IsCarlesonNewmanBlaschke (1 : HInftyBanachAlg (ball (0 : ℂ) 1)) :=
  isInterpolatingBlaschkeElement_one.isCarlesonNewmanBlaschke

/-- Every finite Blaschke product over a `Finset ℂ` in $B(0, 1)$ is an interpolating Blaschke
element. -/
theorem isInterpolatingBlaschkeElement_finiteBlaschkeHInfty (u : Circle) (s : Finset ℂ)
    (hs : ∀ a ∈ s.val, ‖a‖ < 1) : IsInterpolatingBlaschkeElement (finiteBlaschkeHInfty u hs) :=
  Or.inl ⟨u, s, hs, rfl⟩

/-- Every single-factor finite Blaschke product $(z - a)/(1 - \bar{a} z)$ ($a \in B(0, 1)$) with
unimodular phase $u \in S^1$ is an interpolating Blaschke element. -/
theorem isInterpolatingBlaschkeElement_singleton (u : Circle) {a : ℂ} (ha : ‖a‖ < 1) :
    IsInterpolatingBlaschkeElement
      (finiteBlaschkeHInfty u (A := ({a} : Finset ℂ).val)
        (by intro x hx; rw [Finset.mem_singleton.mp (Finset.mem_val.mp hx)]; exact ha)) :=
  isInterpolatingBlaschkeElement_finiteBlaschkeHInfty u {a} _
end BlaschkeSequencesAndProducts
end Complex
end
