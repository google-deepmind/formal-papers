module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StolzFrostmanBounds
public import Mathlib.Analysis.Meromorphic.Divisor

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Meromorphic.Order

/-!
# Blaschke Divisor Extraction and Maximum Modulus Bounds on the Unit Disc

This helper module extracts the Blaschke product matching the zero divisor (counted with
multiplicity) of a nonzero bounded holomorphic function $f \in H^\infty_b(B(0, 1))$ via Jensen's
formula, and proves maximum-modulus negativity of $\mathrm{Re} L$ when $f = C \cdot e^L$.
-/

@[expose] public section

open Set Metric Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace Complex

section DivisorAndBlaschkeExtraction

private lemma analyticOrderAt_blaschkeFactor_eq {a p : ℂ} (ha : ‖a‖ < 1) (hp : p ∈ ball (0 : ℂ) 1) :
    analyticOrderAt (blaschkeFactor a) p = if p = a then 1 else 0 := by
  have hden_ne : 1 - starRingEnd ℂ a * p ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp hp).le ha
  have hlin : AnalyticAt ℂ (fun z : ℂ ↦ z - a) p := analyticAt_id.sub analyticAt_const
  have hinv_an : AnalyticAt ℂ (fun z : ℂ ↦ (1 - starRingEnd ℂ a * z)⁻¹) p :=
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv hden_ne
  have hinv_ne : (1 - starRingEnd ℂ a * p)⁻¹ ≠ 0 := inv_ne_zero hden_ne
  have hmul : blaschkeFactor a = (fun z : ℂ ↦ z - a) * (fun z ↦ (1 - starRingEnd ℂ a * z)⁻¹) := by
    funext z; simp [blaschkeFactor_def, div_eq_mul_inv]
  rw [hmul, analyticOrderAt_mul hlin hinv_an,
    hinv_an.analyticOrderAt_eq_zero.mpr hinv_ne, add_zero]
  by_cases hpa : p = a
  · subst hpa
    simp only [↓reduceIte]
    exact analyticOrderAt_id_sub_const_self
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpa h))]
    exact hlin.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hpa)

private lemma analyticOrderAt_normalizedBlaschkeFactor_eq {a p : ℂ}
    (ha : ‖a‖ < 1) (hp : p ∈ ball (0 : ℂ) 1) :
    analyticOrderAt (normalizedBlaschkeFactor a) p = if p = a then 1 else 0 := by
  by_cases ha0 : a = 0
  · subst ha0
    have heq : normalizedBlaschkeFactor 0 = blaschkeFactor 0 := by
      funext z; simp [normalizedBlaschkeFactor_def, blaschkeFactor_def]
    rw [heq]; exact analyticOrderAt_blaschkeFactor_eq ha hp
  · let c : ℂ := -(starRingEnd ℂ a / (‖a‖ : ℂ))
    have hc_ne : c ≠ 0 := neg_ne_zero.mpr (div_ne_zero (star_ne_zero.mpr ha0)
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)))
    have heq : normalizedBlaschkeFactor a = (fun _ : ℂ ↦ c) * blaschkeFactor a := by
      funext z
      rw [Pi.mul_apply, normalizedBlaschkeFactor_def, blaschkeFactor_def]
      simp only [ha0, ↓reduceIte, c]; ring
    have hbf_an : AnalyticAt ℂ (blaschkeFactor a) p := by
      have hden_ne : 1 - starRingEnd ℂ a * p ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_ball_zero_iff.mp hp).le ha
      have hfun : blaschkeFactor a = fun z ↦ (z - a) / (1 - starRingEnd ℂ a * z) := by
        funext z; exact blaschkeFactor_def a z
      rw [hfun]
      exact (analyticAt_id.sub analyticAt_const).div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) hden_ne
    have hconst_an : AnalyticAt ℂ (fun _ : ℂ ↦ c) p := analyticAt_const
    rw [heq, analyticOrderAt_mul hconst_an hbf_an,
      hconst_an.analyticOrderAt_eq_zero.mpr hc_ne, zero_add]
    exact analyticOrderAt_blaschkeFactor_eq ha hp

private lemma analyticOrderAt_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) {p : ℂ} (hp : p ∈ ball (0 : ℂ) 1) :
    analyticOrderAt (blaschkeProduct u A) p = (A.count p : ENat) := by
  classical
  induction A using Multiset.induction_on with
  | empty =>
    have heq : blaschkeProduct u 0 = fun _ ↦ (u : ℂ) := by
      funext z; simp [blaschkeProduct_zero]
    rw [heq, Multiset.count_zero, Nat.cast_zero]
    exact analyticAt_const.analyticOrderAt_eq_zero.mpr (Circle.coe_ne_zero u)
  | cons a s ih =>
    have ha : ‖a‖ < 1 := hA a (Multiset.mem_cons_self a s)
    have hs : ∀ b ∈ s, ‖b‖ < 1 := fun b hb ↦ hA b (Multiset.mem_cons_of_mem hb)
    have hfun : blaschkeProduct u (a ::ₘ s) = blaschkeFactor a * blaschkeProduct u s := by
      funext z; exact blaschkeProduct_cons u a s z
    have hbf_an : AnalyticAt ℂ (blaschkeFactor a) p := by
      have hden_ne : 1 - starRingEnd ℂ a * p ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_ball_zero_iff.mp hp).le ha
      have hbf : blaschkeFactor a = fun z ↦ (z - a) / (1 - starRingEnd ℂ a * z) := by
        funext z; exact blaschkeFactor_def a z
      rw [hbf]
      exact (analyticAt_id.sub analyticAt_const).div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) hden_ne
    have hprod_an : AnalyticAt ℂ (blaschkeProduct u s) p :=
      (isBoundedHolomorphicOn_blaschkeProduct u hs).1.analyticOnNhd isOpen_ball p hp
    rw [hfun, analyticOrderAt_mul hbf_an hprod_an,
      analyticOrderAt_blaschkeFactor_eq ha hp, ih hs, Multiset.count_cons]
    split_ifs with hpa
    · simp [add_comm]
    · simp

private lemma analyticOrderAt_blaschkeSeqMap {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) {p : ℂ} (hp : p ∈ ball (0 : ℂ) 1)
    (hfin : {k : ι | z k = p}.Finite) :
    analyticOrderAt (blaschkeSeqMap u z) p = (hfin.toFinset.card : ENat) := by
  classical
  let S : Set ι := {k : ι | z k = p}
  have hS_fin : S.Finite := hfin
  let SF : Finset ι := hS_fin.toFinset
  have hz_compl : IsBlaschkeSeq (fun k : (Sᶜ : Set ι) ↦ z k.val) :=
    ⟨fun k ↦ hz.1 k.val, hz.2.subtype _⟩
  let fpow : ℂ → ℂ := (normalizedBlaschkeFactor p) ^ SF.card
  let frem : ℂ → ℂ := blaschkeSeqMap u (fun k : (Sᶜ : Set ι) ↦ z k.val)
  have heq : EqOn (blaschkeSeqMap u z) (fpow * frem) (ball (0 : ℂ) 1) := by
    intro w hw
    have hm_S : Multipliable (fun k : S ↦ normalizedBlaschkeFactor (z k.val) w) :=
      (hasProd_prod_of_ne_finset_one (s := hS_fin.fintype.elems)
        (fun k hk ↦ False.elim (hk (hS_fin.fintype.complete k)))).multipliable
    have hm_Sc : Multipliable (fun k : (Sᶜ : Set ι) ↦ normalizedBlaschkeFactor (z k.val) w) :=
      multipliable_normalizedBlaschkeFactor_of_isBlaschkeSeq hz_compl hw
    have hsplit : (∏' k : S, normalizedBlaschkeFactor (z k.val) w) *
        (∏' k : (Sᶜ : Set ι), normalizedBlaschkeFactor (z k.val) w) =
        ∏' k : ι, normalizedBlaschkeFactor (z k) w :=
      Multipliable.tprod_mul_tprod_compl (f := fun k ↦ normalizedBlaschkeFactor (z k) w) (s := S)
        hm_S hm_Sc
    have hS_eq : ∏' k : S, normalizedBlaschkeFactor (z k.val) w =
        (normalizedBlaschkeFactor p w) ^ SF.card := by
      rw [tprod_eq_prod (s := hS_fin.fintype.elems)
        (fun k hk ↦ False.elim (hk (hS_fin.fintype.complete k)))]
      have hbij : ∏ k ∈ hS_fin.fintype.elems, normalizedBlaschkeFactor (z k.val) w =
          ∏ _k ∈ SF, normalizedBlaschkeFactor p w :=
        Finset.prod_bij (fun (k : S) _ ↦ k.val)
          (fun k _ ↦ hS_fin.mem_toFinset.mpr k.property)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun k hk ↦ ⟨⟨k, hS_fin.mem_toFinset.mp hk⟩, hS_fin.fintype.complete _, rfl⟩)
          (fun k _ ↦ by rw [k.property])
      rw [hbij, Finset.prod_const]
    change (u : ℂ) * ∏' k : ι, normalizedBlaschkeFactor (z k) w =
      normalizedBlaschkeFactor p w ^ SF.card *
        ((u : ℂ) * ∏' k : (Sᶜ : Set ι), normalizedBlaschkeFactor (z k.val) w)
    rw [← hsplit, hS_eq]
    ring
  have hnhds : blaschkeSeqMap u z =ᶠ[𝓝 p] (fpow * frem) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hp, heq⟩
  rw [analyticOrderAt_congr hnhds]
  have hp_lt : ‖p‖ < 1 := mem_ball_zero_iff.mp hp
  have hnb_an : AnalyticAt ℂ (normalizedBlaschkeFactor p) p := by
    by_cases hp0 : p = 0
    · subst hp0
      have : normalizedBlaschkeFactor 0 = id :=
        funext fun w ↦ by simp [normalizedBlaschkeFactor_def]
      rw [this]; exact analyticAt_id
    · have hden_ne : 1 - starRingEnd ℂ p * p ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hp_lt.le hp_lt
      have hfun : normalizedBlaschkeFactor p =
          fun w ↦ (starRingEnd ℂ p / (‖p‖ : ℂ)) * ((p - w) / (1 - starRingEnd ℂ p * w)) :=
        funext fun w ↦ by rw [normalizedBlaschkeFactor_def]; simp [hp0]
      rw [hfun]
      exact analyticAt_const.mul ((analyticAt_const.sub analyticAt_id).div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) hden_ne)
  have hpow_an : AnalyticAt ℂ fpow p := hnb_an.pow SF.card
  have hrem_an : AnalyticAt ℂ frem p :=
    (isBoundedHolomorphicOn_blaschkeSeqMap u hz_compl).1.analyticOnNhd isOpen_ball p hp
  have hrem_ne : frem p ≠ 0 := by
    intro h0
    have h0' : (blaschkeSeqHInfty u hz_compl).val ⟨p, hp⟩ = 0 := h0
    rw [coe_blaschkeSeqHInfty_eq_zero_iff] at h0'
    obtain ⟨⟨k, hk⟩, heqk⟩ := h0'
    exact hk heqk.symm
  rw [analyticOrderAt_mul hpow_an hrem_an,
    hrem_an.analyticOrderAt_eq_zero.mpr hrem_ne, add_zero]
  dsimp only [fpow]
  rw [analyticOrderAt_pow hnb_an, analyticOrderAt_normalizedBlaschkeFactor_eq hp_lt hp]
  simp [SF]

/-- Jensen Blaschke sum bound: for any $f \in H^\infty_b(B(0, 1))$ with $\|f\| \le 1$ and $f \ne 0$,
the weighted zero multiplicities $\sum_u \mathrm{ord}_u(f) (1 - \|u\|)$ are uniformly bounded
over all finite subsets of $B(0, 1) \setminus \{0\}$. -/
private lemma jensen_blaschke_sum_bound {f : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hf_norm : ‖f‖ ≤ 1) (hf_ne : ∃ z₀ : ball (0 : ℂ) 1, f.val z₀ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Finset ℂ, (∀ u ∈ s, u ∈ ball (0 : ℂ) 1 ∧ u ≠ 0) →
      ∑ u ∈ s, (analyticOrderNatAt (bcfZeroExtend f.val) u : ℝ) * (1 - ‖u‖) ≤ C := by
  let F : ℂ → ℂ := bcfZeroExtend f.val
  have hF_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) := f.property.analyticOnNhd isOpen_ball
  have hF_ne0 : ∃ z ∈ ball (0 : ℂ) 1, F z ≠ 0 := by
    obtain ⟨z₀, hz₀⟩ := hf_ne
    exact ⟨z₀.val, z₀.property, by dsimp [F]; rwa [bcfZeroExtend_of_mem f.val z₀.property]⟩
  have hord0_ne : meromorphicOrderAt F 0 ≠ ⊤ :=
    hF_an.meromorphicOrderAt_ne_top_of_exists_ne_zero
      ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩)
      hF_ne0 (mem_ball_self zero_lt_one)
  have htrail_pos : 0 < ‖meromorphicTrailingCoeffAt F 0‖ :=
    norm_pos_iff.mpr
      ((hF_an 0 (mem_ball_self zero_lt_one)).meromorphicAt.meromorphicTrailingCoeffAt_ne_zero
        hord0_ne)
  set k₀ : ℕ := analyticOrderNatAt F 0
  set C : ℝ := max 0 ((k₀ : ℝ) * Real.log 2 - Real.log ‖meromorphicTrailingCoeffAt F 0‖)
  refine ⟨C, le_max_left _ _, fun s hs ↦ ?_⟩
  have hr_bound : ∀ r ∈ Ioo (1 / 2 : ℝ) 1, (∀ u ∈ s, ‖u‖ ≤ r) →
      ∑ u ∈ s, (analyticOrderNatAt F u : ℝ) * Real.log (r * ‖u‖⁻¹) ≤ C := by
    intro r hr hsr
    have hr_pos : 0 < r := by linarith [hr.1]
    have hcb_sub : closedBall (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 := by
      rw [abs_of_pos hr_pos]; exact closedBall_subset_ball hr.2
    have hFr : AnalyticOnNhd ℂ F (closedBall (0 : ℂ) |r|) := hF_an.mono hcb_sub
    have hjensen := hFr.meromorphicOn.circleAverage_log_norm hr_pos.ne'
    have havg_le : Real.circleAverage (fun x ↦ Real.log ‖F x‖) 0 r ≤ 0 := by
      have hci : CircleIntegrable (fun x ↦ Real.log ‖F x‖) 0 r :=
        (hFr.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
      refine Real.circleAverage_mono_on_of_le_circle hci fun z hz ↦ ?_
      rcases eq_or_ne (F z) 0 with h0 | hne
      · simp [h0]
      · exact Real.log_nonpos (norm_nonneg _) ((norm_bcfZeroExtend_le_norm f z).trans hf_norm)
    have hdiv0 : (MeromorphicOn.divisor F (closedBall (0 : ℂ) |r|) 0 : ℝ) = (k₀ : ℝ) := by
      rw [hFr.meromorphicOn.divisor_eq_analyticOrderNatAt
        (hFr 0 (mem_closedBall_self (abs_nonneg r))) (mem_closedBall_self (abs_nonneg r))]
      norm_cast
    have hlogr : -Real.log 2 ≤ Real.log r := by
      rw [← Real.log_inv]
      exact Real.log_le_log (by norm_num) (by linarith [hr.1])
    have hfinsum_le : ∑ᶠ u, (MeromorphicOn.divisor F (closedBall (0 : ℂ) |r|) u : ℝ) *
        Real.log (r * ‖0 - u‖⁻¹) ≤ C := by
      rw [hdiv0] at hjensen
      have h1 : ∑ᶠ u, (MeromorphicOn.divisor F (closedBall (0 : ℂ) |r|) u : ℝ) *
          Real.log (r * ‖0 - u‖⁻¹) ≤ -(k₀ : ℝ) * Real.log r -
            Real.log ‖meromorphicTrailingCoeffAt F 0‖ := by linarith
      have h2 : -(k₀ : ℝ) * Real.log r ≤ (k₀ : ℝ) * Real.log 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k₀]
      have h3 : ∑ᶠ u, (MeromorphicOn.divisor F (closedBall (0 : ℂ) |r|) u : ℝ) *
          Real.log (r * ‖0 - u‖⁻¹) ≤ (k₀ : ℝ) * Real.log 2 -
            Real.log ‖meromorphicTrailingCoeffAt F 0‖ := by linarith
      exact h3.trans (le_max_right _ _)
    have hD_fin := (MeromorphicOn.divisor F (closedBall (0 : ℂ) |r|)).finiteSupport
      (isCompact_closedBall (0 : ℂ) |r|)
    have hsupp_fin : (fun u ↦ (MeromorphicOn.divisor F (closedBall (0 : ℂ) |r|) u : ℝ) *
        Real.log (r * ‖0 - u‖⁻¹)).HasFiniteSupport :=
      hD_fin.subset fun u hu h0 ↦ hu (by simp [h0])
    have hnonneg : ∀ u, 0 ≤ (MeromorphicOn.divisor F (closedBall (0 : ℂ) |r|) u : ℝ) *
        Real.log (r * ‖0 - u‖⁻¹) := fun u ↦ by
      by_cases hu : u ∈ closedBall (0 : ℂ) |r|
      · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hFr u) ?_
        by_cases hu0 : u = 0
        · simp [hu0]
        · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
          rw [zero_sub, norm_neg]
          refine Real.log_nonneg ?_
          rw [← div_eq_mul_inv, one_le_div hu_pos]
          simpa [mem_closedBall_zero_iff, abs_of_pos hr_pos] using hu
      · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
    have hsum_le_finsum : ∑ u ∈ s, (analyticOrderNatAt F u : ℝ) * Real.log (r * ‖u‖⁻¹) ≤
        ∑ᶠ u, (MeromorphicOn.divisor F (closedBall (0 : ℂ) |r|) u : ℝ) *
          Real.log (r * ‖0 - u‖⁻¹) := by
      have hcongr : ∑ u ∈ s, (analyticOrderNatAt F u : ℝ) * Real.log (r * ‖u‖⁻¹) =
          ∑ u ∈ s, (MeromorphicOn.divisor F (closedBall (0 : ℂ) |r|) u : ℝ) *
            Real.log (r * ‖0 - u‖⁻¹) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hu_cb : u ∈ closedBall (0 : ℂ) |r| := by
          rw [mem_closedBall_zero_iff, abs_of_pos hr_pos]; exact hsr u hu
        rw [hFr.meromorphicOn.divisor_eq_analyticOrderNatAt (hFr u hu_cb) hu_cb,
          Int.cast_natCast, zero_sub, norm_neg]
      rw [hcongr, finsum_eq_sum_of_support_subset _ (s := hsupp_fin.toFinset ∪ s)
        (fun u hu ↦ Finset.mem_union_left s (hsupp_fin.mem_toFinset.mpr hu))]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun u _ _ ↦ hnonneg u
    exact hsum_le_finsum.trans hfinsum_le
  -- Now let r → 1⁻ to replace log(r * ‖u‖⁻¹) with log(‖u‖⁻¹) = -log ‖u‖ ≥ 1 - ‖u‖
  have hlim_le : ∑ u ∈ s, (analyticOrderNatAt F u : ℝ) * Real.log (1 * ‖u‖⁻¹) ≤ C := by
    let g : ℝ → ℝ := fun r ↦ ∑ u ∈ s, (analyticOrderNatAt F u : ℝ) * Real.log (r * ‖u‖⁻¹)
    have hcont : ContinuousAt g 1 := by
      have hterm : ∀ u ∈ s, ContinuousAt
          (fun r : ℝ ↦ (analyticOrderNatAt F u : ℝ) * Real.log (r * ‖u‖⁻¹)) 1 := fun u hu ↦ by
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (hs u hu).2
        exact continuousAt_const.mul
          ((continuousAt_id.mul continuousAt_const).log (by simp [hu_pos.ne']))
      change ContinuousAt
        (fun r : ℝ ↦ ∑ u ∈ s, (analyticOrderNatAt F u : ℝ) * Real.log (r * ‖u‖⁻¹)) 1
      clear hr_bound hs
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | insert a t ha ih =>
        have h1 := hterm a (Finset.mem_insert_self a t)
        have h2 := ih (fun u hu ↦ hterm u (Finset.mem_insert_of_mem hu))
        convert h1.add h2 using 1
        funext r; exact Finset.sum_insert ha
    have hrad : ∃ r₁ ∈ Ico (1 / 2 : ℝ) 1, ∀ u ∈ s, ‖u‖ ≤ r₁ := by
      by_cases hne : s.Nonempty
      · obtain ⟨u₀, hu₀, hmax⟩ := s.exists_max_image norm hne
        exact ⟨max (1 / 2) ‖u₀‖, ⟨le_max_left _ _, max_lt (by norm_num)
          (mem_ball_zero_iff.mp (hs u₀ hu₀).1)⟩,
          fun u hu ↦ (hmax u hu).trans (le_max_right _ _)⟩
      · exact ⟨1 / 2, ⟨le_rfl, by norm_num⟩, fun u hu ↦ False.elim (hne ⟨u, hu⟩)⟩
    obtain ⟨r₁, hr₁, hsr₁⟩ := hrad
    have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), g r ≤ C := by
      filter_upwards [Ioo_mem_nhdsLT hr₁.2] with r hr
      exact hr_bound r ⟨hr₁.1.trans_lt hr.1, hr.2⟩ fun u hu ↦ (hsr₁ u hu).trans hr.1.le
    exact le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
  refine le_trans ?_ hlim_le
  refine Finset.sum_le_sum fun u hu ↦ ?_
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (hs u hu).2
  have hlog_ge : 1 - ‖u‖ ≤ Real.log (1 * ‖u‖⁻¹) := by
    rw [one_mul, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  exact mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg _)

/-- Every nonzero $f \in H^\infty_b(B(0, 1))$ with $\|f\| \le 1$ has the same interior divisor on
$B(0, 1)$ as either a finite Blaschke product or an $\mathbb{N}$-indexed Blaschke product. -/
theorem exists_blaschke_divisor_eq {f : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hf_norm : ‖f‖ ≤ 1) (hf_ne : ∃ z₀ : ball (0 : ℂ) 1, f.val z₀ ≠ 0) :
    (∃ A : Multiset ℂ, (∀ a ∈ A, ‖a‖ < 1) ∧
      MeromorphicOn.divisor (bcfZeroExtend f.val) (ball (0 : ℂ) 1) =
        MeromorphicOn.divisor (blaschkeProduct 1 A) (ball (0 : ℂ) 1)) ∨
    (∃ z : ℕ → ℂ, IsBlaschkeSeq z ∧
      MeromorphicOn.divisor (bcfZeroExtend f.val) (ball (0 : ℂ) 1) =
        MeromorphicOn.divisor (blaschkeSeqMap 1 z) (ball (0 : ℂ) 1)) := by
  classical
  let F : ℂ → ℂ := bcfZeroExtend f.val
  have hF_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) := f.property.analyticOnNhd isOpen_ball
  have hF_ne0 : ∃ z ∈ ball (0 : ℂ) 1, F z ≠ 0 := by
    obtain ⟨z₀, hz₀⟩ := hf_ne
    exact ⟨z₀.val, z₀.property, by dsimp [F]; rwa [bcfZeroExtend_of_mem f.val z₀.property]⟩
  have hord_ne : ∀ u ∈ ball (0 : ℂ) 1, meromorphicOrderAt F u ≠ ⊤ := fun u hu ↦
    hF_an.meromorphicOrderAt_ne_top_of_exists_ne_zero
      ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩) hF_ne0 hu
  have hord_pos_iff : ∀ u ∈ ball (0 : ℂ) 1, 0 < analyticOrderNatAt F u ↔ F u = 0 := fun u hu ↦ by
    have han := hF_an u hu
    have hne_top : analyticOrderAt F u ≠ ⊤ := by
      intro htop; apply hord_ne u hu; rw [han.meromorphicOrderAt_eq, htop]; rfl
    rw [analyticOrderNatAt]
    cases h : analyticOrderAt F u with
    | top => exact absurd h hne_top
    | coe n =>
      simp only [ENat.toNat_natCast, Nat.pos_iff_ne_zero]
      have h0 : (n : ENat) = 0 ↔ F u ≠ 0 := by rw [← h, han.analyticOrderAt_eq_zero]
      rw [Nat.cast_eq_zero] at h0
      tauto
  let Z : Set ℂ := {u ∈ ball (0 : ℂ) 1 | F u = 0}
  have hZ_sub : Z ⊆ ⋃ n : ℕ, (closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) ∩
      Function.support (MeromorphicOn.divisor F (ball (0 : ℂ) 1))) := by
    intro u hu
    rw [Set.mem_iUnion]
    have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu.1
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖u‖))
    refine ⟨n, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      have h1u_pos : 0 < 1 - ‖u‖ := sub_pos.mpr hu_lt
      have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hinv : 1 / ((n : ℝ) + 2) ≤ 1 - ‖u‖ := by
        rw [div_le_iff₀ hn_pos]
        have h1 : 1 < (n : ℝ) * (1 - ‖u‖) := (div_lt_iff₀ h1u_pos).mp hn
        nlinarith
      linarith
    · rw [Function.mem_support,
        hF_an.meromorphicOn.divisor_eq_analyticOrderNatAt (hF_an u hu.1) hu.1]
      exact Int.natCast_ne_zero.mpr ((hord_pos_iff u hu.1).mpr hu.2).ne'
  have hZ_count : Z.Countable := by
    refine (Set.countable_iUnion fun n : ℕ ↦ ?_).mono hZ_sub
    have hr_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    exact (MeromorphicOn.divisor_finite_inter_support_of_isCompact
      (isCompact_closedBall 0 _) (closedBall_subset_ball hr_lt) Subset.rfl).countable
  let ι := Σ u : Z, Fin (analyticOrderNatAt F u.val)
  have hZ_cnt_type : Countable Z := Set.countable_coe_iff.mpr hZ_count
  have hι_cnt : Countable ι := @instCountableSigma Z _ hZ_cnt_type (fun _ ↦ inferInstance)
  obtain ⟨C, hC_nn, hC_bound⟩ := jensen_blaschke_sum_bound hf_norm hf_ne
  have hι_sum : Summable (fun x : ι ↦ 1 - ‖x.1.val‖) := by
    refine summable_of_sum_le (fun x ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp x.1.property.1).le)
      (c := C + (analyticOrderNatAt F 0 : ℝ)) fun T ↦ ?_
    let s : Finset ℂ := T.image (fun x ↦ x.1.val)
    let s' : Finset ℂ := s.erase 0
    have hgroup : ∑ x ∈ T, (1 - ‖x.1.val‖) =
        ∑ u ∈ s, ∑ x ∈ T.filter (fun x ↦ x.1.val = u), (1 - ‖x.1.val‖) := by
      rw [Finset.sum_fiberwise_of_maps_to (fun x hx ↦ Finset.mem_image_of_mem _ hx)]
    rw [hgroup]
    have hfib : ∀ u ∈ s, ∑ x ∈ T.filter (fun x ↦ x.1.val = u), (1 - ‖x.1.val‖) ≤
        (analyticOrderNatAt F u : ℝ) * (1 - ‖u‖) := fun u hu ↦ by
      have heq : ∑ x ∈ T.filter (fun x ↦ x.1.val = u), (1 - ‖x.1.val‖) =
          ((T.filter (fun x ↦ x.1.val = u)).card : ℝ) * (1 - ‖u‖) := by
        rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
          Finset.sum_const, nsmul_eq_mul]
      rw [heq]
      obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp hu
      have huZ : u ∈ Z := hx₀ ▸ x₀.1.property
      have hcard : (T.filter (fun x ↦ x.1.val = u)).card ≤ analyticOrderNatAt F u := by
        let φ : {x : ι // x ∈ T.filter (fun x ↦ x.1.val = u)} → Fin (analyticOrderNatAt F u) :=
          fun x ↦ Fin.cast (by rw [(Finset.mem_filter.mp x.property).2]) x.val.2
        have hφ_inj : Function.Injective φ := fun a b hab ↦ by
          apply Subtype.ext
          have ha_u : a.val.1.val = u := (Finset.mem_filter.mp a.property).2
          have hb_u : b.val.1.val = u := (Finset.mem_filter.mp b.property).2
          have h1 : a.val.1 = b.val.1 := Subtype.ext (ha_u.trans hb_u.symm)
          refine Sigma.ext h1 ?_
          have hval : (φ a).val = (φ b).val := congrArg Fin.val hab
          have hval' : a.val.2.val = b.val.2.val := by simpa [φ] using hval
          cases a with | mk a₁ ha₂ =>
          cases b with | mk b₁ hb₂ =>
          cases a₁ with | mk au ai =>
          cases b₁ with | mk bu bi =>
          dsimp at h1 hval'
          subst h1
          exact heq_of_eq (Fin.ext hval')
        have := Fintype.card_le_of_injective φ hφ_inj
        simpa using this
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
        (sub_nonneg.mpr (mem_ball_zero_iff.mp huZ.1).le)
    have hle1 : ∑ u ∈ s, ∑ x ∈ T.filter (fun x ↦ x.1.val = u), (1 - ‖x.1.val‖) ≤
        ∑ u ∈ s, (analyticOrderNatAt F u : ℝ) * (1 - ‖u‖) := Finset.sum_le_sum hfib
    refine hle1.trans ?_
    have hs'_mem : ∀ u ∈ s', u ∈ ball (0 : ℂ) 1 ∧ u ≠ 0 := fun u hu ↦ by
      have hu_s := Finset.mem_of_mem_erase hu
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu_s
      exact ⟨x.1.property.1, (Finset.mem_erase.mp hu).1⟩
    by_cases h0s : (0 : ℂ) ∈ s
    · rw [← Finset.add_sum_erase s _ h0s, norm_zero, sub_zero, mul_one]
      linarith [hC_bound s' hs'_mem]
    · have hs'_eq : s' = s := Finset.erase_eq_of_notMem h0s
      rw [← hs'_eq]
      linarith [hC_bound s' hs'_mem, Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt F 0)]
  -- Split on whether ι is finite or infinite
  by_cases hι_fin : Finite ι
  · left
    cases nonempty_fintype ι
    let A : Multiset ℂ := (Finset.univ : Finset ι).val.map (fun x ↦ x.1.val)
    have hA : ∀ a ∈ A, ‖a‖ < 1 := fun a ha ↦ by
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp ha
      exact mem_ball_zero_iff.mp x.1.property.1
    refine ⟨A, hA, ?_⟩
    have hC_an : AnalyticOnNhd ℂ (blaschkeProduct 1 A) (ball (0 : ℂ) 1) :=
      (isBoundedHolomorphicOn_blaschkeProduct 1 hA).1.analyticOnNhd isOpen_ball
    ext p
    by_cases hp : p ∈ ball (0 : ℂ) 1
    · rw [hF_an.meromorphicOn.divisor_eq_analyticOrderNatAt (hF_an p hp) hp,
        hC_an.meromorphicOn.divisor_eq_analyticOrderNatAt (hC_an p hp) hp]
      have hordC : analyticOrderNatAt (blaschkeProduct 1 A) p = A.count p := by
        rw [analyticOrderNatAt, analyticOrderAt_blaschkeProduct 1 hA hp]; simp
      rw [hordC]
      congr 1
      have hcount : A.count p = (Finset.univ.filter (fun x : ι ↦ x.1.val = p)).card := by
        dsimp [A]
        rw [Multiset.count_map, ← Finset.filter_val, Finset.card_def]
        congr 1; ext x; simp [eq_comm]
      rw [hcount]
      by_cases hp0 : F p = 0
      · let zp : Z := ⟨p, hp, hp0⟩
        let e : Fin (analyticOrderNatAt F p) ≃
            {x : ι // x ∈ Finset.univ.filter (fun x : ι ↦ x.1.val = p)} :=
          { toFun := fun j ↦ ⟨⟨zp, j⟩, by simp [zp]⟩
            invFun := fun x ↦ Fin.cast (by rw [(Finset.mem_filter.mp x.property).2]) x.val.2
            left_inv := fun j ↦ by ext; simp
            right_inv := fun x ↦ by
              apply Subtype.ext
              cases x with | mk x₁ hx₂ =>
              cases x₁ with | mk xu xi =>
              have hxu : xu = zp := Subtype.ext (Finset.mem_filter.mp hx₂).2
              subst hxu
              simp }
        have hcard := Fintype.card_congr e
        rw [Fintype.card_fin, Fintype.card_coe] at hcard
        exact hcard
      · have hord0 : analyticOrderNatAt F p = 0 :=
          Nat.eq_zero_of_not_pos ((hord_pos_iff p hp).not.mpr hp0)
        rw [hord0]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hx
        exact hp0 (hx ▸ x.1.property.2)
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hp,
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hp]
  · right
    have hι_inf : Infinite ι := not_finite_iff_infinite.mp hι_fin
    obtain ⟨e⟩ : Nonempty (ι ≃ ℕ) := @nonempty_equiv_of_countable ι ℕ hι_cnt hι_inf _ _
    let z : ℕ → ℂ := fun n ↦ (e.symm n).1.val
    have hz : IsBlaschkeSeq z :=
      ⟨fun n ↦ (e.symm n).1.property.1, e.symm.summable_iff.mpr hι_sum⟩
    refine ⟨z, hz, ?_⟩
    have hC_an : AnalyticOnNhd ℂ (blaschkeSeqMap 1 z) (ball (0 : ℂ) 1) :=
      (isBoundedHolomorphicOn_blaschkeSeqMap 1 hz).1.analyticOnNhd isOpen_ball
    ext p
    by_cases hp : p ∈ ball (0 : ℂ) 1
    · rw [hF_an.meromorphicOn.divisor_eq_analyticOrderNatAt (hF_an p hp) hp,
        hC_an.meromorphicOn.divisor_eq_analyticOrderNatAt (hC_an p hp) hp]
      have hfin_p : {n : ℕ | z n = p}.Finite := by
        by_cases hp0 : F p = 0
        · let zp : Z := ⟨p, hp, hp0⟩
          have hsub : {n : ℕ | z n = p} =
              Set.range (fun j : Fin (analyticOrderNatAt F p) ↦ e ⟨zp, j⟩) := by
            ext n
            simp only [Set.mem_range]; change z n = p ↔ _
            constructor
            · intro hn
              rcases hx : e.symm n with ⟨xu, xi⟩
              have h1 : xu = zp := Subtype.ext (by simpa [z, hx] using hn)
              subst h1
              exact ⟨xi, by rw [← hx, Equiv.apply_symm_apply]⟩
            · rintro ⟨j, rfl⟩
              simp [z, zp]
          rw [hsub]
          exact Set.finite_range _
        · have hempty : {n : ℕ | z n = p} = ∅ := by
            ext n; simp only [Set.mem_empty_iff_false, iff_false]
            intro hn; exact hp0 (hn ▸ (e.symm n).1.property.2)
          rw [hempty]; exact Set.finite_empty
      have hordC : analyticOrderNatAt (blaschkeSeqMap 1 z) p = hfin_p.toFinset.card := by
        rw [analyticOrderNatAt, analyticOrderAt_blaschkeSeqMap 1 hz hp hfin_p]; simp
      rw [hordC]
      congr 1
      by_cases hp0 : F p = 0
      · let zp : Z := ⟨p, hp, hp0⟩
        have hcard : hfin_p.toFinset =
            Finset.univ.image (fun j : Fin (analyticOrderNatAt F p) ↦ e ⟨zp, j⟩) := by
          ext n
          simp only [Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_univ,
            true_and]
          change z n = p ↔ _
          constructor
          · intro hn
            rcases hx : e.symm n with ⟨xu, xi⟩
            have h1 : xu = zp := Subtype.ext (by simpa [z, hx] using hn)
            subst h1
            exact ⟨xi, by rw [← hx, Equiv.apply_symm_apply]⟩
          · rintro ⟨j, rfl⟩; simp [z, zp]
        rw [hcard, Finset.card_image_of_injective]
        · simp
        · intro j₁ j₂ hj
          have h2 := e.injective hj
          exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2
      · have hord0 : analyticOrderNatAt F p = 0 :=
          Nat.eq_zero_of_not_pos ((hord_pos_iff p hp).not.mpr hp0)
        rw [hord0]
        symm
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro n hn
        rw [Set.Finite.mem_toFinset] at hn
        exact hp0 (hn ▸ (e.symm n).1.property.2)
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hp,
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hp]

theorem continuousOn_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) :
    ContinuousOn (blaschkeProduct u A) (closedBall (0 : ℂ) 1) := by
  induction A using Multiset.induction_on with
  | empty =>
    rw [show blaschkeProduct u 0 = fun _ ↦ (u : ℂ) from
      funext fun _ ↦ by simp [blaschkeProduct_zero]]
    exact continuousOn_const
  | cons a s ih =>
    have ha : ‖a‖ < 1 := hA a (Multiset.mem_cons_self a s)
    have hs : ∀ b ∈ s, ‖b‖ < 1 := fun b hb ↦ hA b (Multiset.mem_cons_of_mem hb)
    rw [show blaschkeProduct u (a ::ₘ s) = fun w ↦ blaschkeFactor a w * blaschkeProduct u s w from
      funext fun w ↦ blaschkeProduct_cons u a s w]
    have hbf_cts : ContinuousOn (blaschkeFactor a) (closedBall (0 : ℂ) 1) := by
      rw [show blaschkeFactor a = fun w ↦ (w - a) / (1 - starRingEnd ℂ a * w) from
        funext fun w ↦ blaschkeFactor_def a w]
      exact (continuousOn_id.sub continuousOn_const).div
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun w hw ↦
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_closedBall_zero_iff.mp hw) ha
    exact hbf_cts.mul (ih hs)

theorem norm_blaschkeProduct_eq_one_of_mem_sphere (u : Circle) {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ‖blaschkeProduct u A ζ‖ = 1 := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  induction A using Multiset.induction_on with
  | empty => simp [blaschkeProduct_zero]
  | cons a s ih =>
    rw [blaschkeProduct_cons, norm_mul,
      ih fun b hb ↦ hA b (Multiset.mem_cons_of_mem hb), mul_one]
    have ha : ‖a‖ < 1 := hA a (Multiset.mem_cons_self a s)
    have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hζ1.le ha
    have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub ζ a
    rw [hζ1, one_pow, sub_self, zero_mul, sub_eq_zero] at hid
    rw [blaschkeFactor_def, norm_div, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hid.symm,
      div_self hden_pos.ne']

/-- Maximum modulus estimate on partial quotients: if `F = C * exp L` on `ball 0 1` with `‖F‖ ≤ 1`
and `C` is a finite Blaschke product, then `Re L ≤ 0` everywhere on `ball 0 1`. -/
theorem re_le_zero_of_eqOn_blaschkeProduct_mul_exp {f : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hf_norm : ‖f‖ ≤ 1) {A : Multiset ℂ} (hA : ∀ a ∈ A, ‖a‖ < 1) {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L (ball (0 : ℂ) 1))
    (heq : EqOn (bcfZeroExtend f.val) (fun z ↦ blaschkeProduct 1 A z * Complex.exp (L z))
      (ball (0 : ℂ) 1)) :
    ∀ z ∈ ball (0 : ℂ) 1, (L z).re ≤ 0 := by
  intro z hz
  have hC_cts : ContinuousOn (blaschkeProduct 1 A) (closedBall (0 : ℂ) 1) :=
    continuousOn_blaschkeProduct 1 hA
  have hC_sphere : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖blaschkeProduct 1 A ζ‖ = 1 :=
    fun ζ hζ ↦ norm_blaschkeProduct_eq_one_of_mem_sphere 1 hA hζ
  -- Show ‖exp (L z)‖ ≤ 1 + ε for every ε > 0
  suffices hnorm_le : ‖Complex.exp (L z)‖ ≤ 1 by
    rw [Complex.norm_exp] at hnorm_le
    exact Real.exp_le_one_iff.mp hnorm_le
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- By uniform continuity on closedBall 0 1, ‖C y‖ ≥ (1 + ε)⁻¹ on sphere 0 r for r near 1
  set δ : ℝ := 1 - (1 + ε)⁻¹
  have hδ_pos : 0 < δ := by
    dsimp [δ]; rw [sub_pos, inv_lt_one_iff₀]; right; linarith
  have huc := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hC_cts
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη_pos, hη⟩ := huc δ hδ_pos
  set r : ℝ := max ((1 + ‖z‖) / 2) (1 - η / 2)
  have hr_lt1 : r < 1 := max_lt (by linarith [mem_ball_zero_iff.mp hz]) (by linarith)
  have hr_gt_z : ‖z‖ < r := lt_of_lt_of_le (by linarith [mem_ball_zero_iff.mp hz]) (le_max_left _ _)
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hr_gt_z
  have hdiff : DiffContOnCl ℂ (fun w ↦ Complex.exp (L w)) (ball (0 : ℂ) r) := by
    have hcl_sub : closure (ball (0 : ℂ) r) ⊆ ball (0 : ℂ) 1 :=
      closure_ball_subset_closedBall.trans (closedBall_subset_ball hr_lt1)
    have hdiff_cl : DifferentiableOn ℂ (fun w ↦ Complex.exp (L w)) (closure (ball (0 : ℂ) r)) :=
      (Complex.differentiable_exp.comp_differentiableOn hL).mono hcl_sub
    exact ⟨hdiff_cl.mono subset_closure, hdiff_cl.continuousOn⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff (fun y hy ↦ ?_)
    (subset_closure (mem_ball_zero_iff.mpr hr_gt_z))
  have hy_sph : y ∈ sphere (0 : ℂ) r := frontier_ball_subset_sphere hy
  have hy_norm : ‖y‖ = r := mem_sphere_zero_iff_norm.mp hy_sph
  have hy_ball : y ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hy_norm ▸ hr_lt1)
  let ζ : ℂ := ((r⁻¹ : ℝ) : ℂ) * y
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp [ζ]; rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hy_norm,
      inv_mul_cancel₀ hr_pos.ne']
  have hdist_yζ : dist y ζ < η := by
    rw [dist_eq_norm]
    have : y - ζ = -(((1 - r) / r : ℝ) : ℂ) * y := by
      dsimp [ζ]; push_cast; field_simp [hr_pos.ne']; ring
    rw [this, norm_mul, norm_neg, Complex.norm_of_nonneg (div_nonneg (by linarith) hr_pos.le),
      hy_norm, div_mul_cancel₀ _ hr_pos.ne']
    linarith [le_max_right ((1 + ‖z‖) / 2) (1 - η / 2)]
  have hCy_near := hη y (mem_closedBall_zero_iff.mpr (hy_norm ▸ hr_lt1.le))
    ζ (mem_closedBall_zero_iff.mpr hζ_norm.le) hdist_yζ
  rw [dist_eq_norm] at hCy_near
  have hCy_ge : (1 + ε)⁻¹ < ‖blaschkeProduct 1 A y‖ := by
    have htri := norm_sub_norm_le (blaschkeProduct 1 A ζ) (blaschkeProduct 1 A y)
    rw [hC_sphere ζ (mem_sphere_zero_iff_norm.mpr hζ_norm), norm_sub_rev] at htri
    linarith
  have hCy_pos : 0 < ‖blaschkeProduct 1 A y‖ := lt_trans (by positivity) hCy_ge
  have hfy : ‖blaschkeProduct 1 A y‖ * ‖Complex.exp (L y)‖ ≤ 1 := by
    have hfy' : bcfZeroExtend f.val y = blaschkeProduct 1 A y * Complex.exp (L y) := heq hy_ball
    rw [← norm_mul, ← hfy']
    exact (norm_bcfZeroExtend_le_norm f y).trans hf_norm
  have hinv_pos : 0 < (1 + ε)⁻¹ := by positivity
  have h1 : (1 + ε)⁻¹ * ‖Complex.exp (L y)‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hCy_ge.le (norm_nonneg _)).trans hfy
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + ε)
  rwa [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul, mul_one] at h2

/-- Maximum modulus estimate for infinite Blaschke factorization: if
`F = blaschkeSeqMap 1 z * exp L` on `ball 0 1` with `‖F‖ ≤ 1`, then `Re L ≤ 0` everywhere on
`ball 0 1`. -/
theorem re_le_zero_of_eqOn_blaschkeSeqMap_mul_exp {f : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hf_norm : ‖f‖ ≤ 1) {z : ℕ → ℂ} (hz : IsBlaschkeSeq z) {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L (ball (0 : ℂ) 1))
    (heq : EqOn (bcfZeroExtend f.val) (fun w ↦ blaschkeSeqMap 1 z w * Complex.exp (L w))
      (ball (0 : ℂ) 1)) :
    ∀ w ∈ ball (0 : ℂ) 1, (L w).re ≤ 0 := by
  -- First show ‖F w‖ ≤ ‖blaschkeSeqMap 1 z w‖ for all w ∈ ball 0 1
  have hF_le_C : ∀ w ∈ ball (0 : ℂ) 1, ‖bcfZeroExtend f.val w‖ ≤ ‖blaschkeSeqMap 1 z w‖ := by
    intro w hw
    have hN_le : ∀ N : ℕ, ‖bcfZeroExtend f.val w‖ ≤
        ‖∏ k ∈ Finset.range N, normalizedBlaschkeFactor (z k) w‖ := fun N ↦ by
      let C_N : ℂ → ℂ := fun y ↦ ∏ k ∈ Finset.range N, normalizedBlaschkeFactor (z k) y
      let hz_tail : IsBlaschkeSeq (fun k : ℕ ↦ z (k + N)) :=
        ⟨fun k ↦ hz.1 (k + N), (summable_nat_add_iff N).mpr hz.2⟩
      let h_N : ℂ → ℂ := fun y ↦ blaschkeSeqMap 1 (fun k ↦ z (k + N)) y * Complex.exp (L y)
      have hfac_N : ∀ y ∈ ball (0 : ℂ) 1, bcfZeroExtend f.val y = C_N y * h_N y := fun y hy ↦ by
        rw [heq hy]
        dsimp [C_N, h_N]
        rw [blaschkeSeqMap_def, blaschkeSeqMap_def, Circle.coe_one, one_mul, one_mul, ← mul_assoc]
        congr 1
        exact ((multipliable_normalizedBlaschkeFactor_of_isBlaschkeSeq
          hz_tail hy).prod_mul_tprod_nat_mul').symm
      have h_N_diff : DifferentiableOn ℂ h_N (ball (0 : ℂ) 1) :=
        (isBoundedHolomorphicOn_blaschkeSeqMap 1 hz_tail).1.mul
          (Complex.differentiable_exp.comp_differentiableOn hL)
      -- Show ‖h_N w‖ ≤ 1 using MMP on closedBall 0 r as r → 1⁻
      have hCN_cts : ContinuousOn C_N (closedBall (0 : ℂ) 1) :=
        continuousOn_finsetProd (Finset.range N) fun k _ ↦ by
          by_cases hk0 : z k = 0
          · rw [show normalizedBlaschkeFactor (z k) = id from
              funext fun y ↦ by simp [normalizedBlaschkeFactor_def, hk0]]
            exact continuousOn_id
          · rw [show normalizedBlaschkeFactor (z k) =
                fun y ↦ (starRingEnd ℂ (z k) / (‖z k‖ : ℂ)) *
                  ((z k - y) / (1 - starRingEnd ℂ (z k) * y)) from
              funext fun y ↦ by rw [normalizedBlaschkeFactor_def]; simp [hk0]]
            exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).div
              (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun y hy ↦
              TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
                (mem_closedBall_zero_iff.mp hy) (mem_ball_zero_iff.mp (hz.1 k)))
      have hCN_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖C_N ζ‖ = 1 := fun ζ hζ ↦ by
        dsimp [C_N]; rw [norm_prod]
        refine Finset.prod_eq_one fun k _ ↦
          norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one
            (mem_ball_zero_iff.mp (hz.1 k)) (mem_sphere_zero_iff_norm.mp hζ)
      have hhN_le1 : ‖h_N w‖ ≤ 1 := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        set δ : ℝ := 1 - (1 + ε)⁻¹
        have hδ_pos : 0 < δ := by dsimp [δ]; rw [sub_pos, inv_lt_one_iff₀]; right; linarith
        have huc := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hCN_cts
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨η, hη_pos, hη⟩ := huc δ hδ_pos
        set r : ℝ := max ((1 + ‖w‖) / 2) (1 - η / 2)
        have hr_lt1 : r < 1 := max_lt (by linarith [mem_ball_zero_iff.mp hw]) (by linarith)
        have hr_gt_w : ‖w‖ < r :=
          lt_of_lt_of_le (by linarith [mem_ball_zero_iff.mp hw]) (le_max_left _ _)
        have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg w) hr_gt_w
        have hdiff : DiffContOnCl ℂ h_N (ball (0 : ℂ) r) := by
          have hcl_sub : closure (ball (0 : ℂ) r) ⊆ ball (0 : ℂ) 1 :=
            closure_ball_subset_closedBall.trans (closedBall_subset_ball hr_lt1)
          exact ⟨h_N_diff.mono (subset_closure.trans hcl_sub), (h_N_diff.mono hcl_sub).continuousOn⟩
        refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff (fun y hy ↦ ?_)
          (subset_closure (mem_ball_zero_iff.mpr hr_gt_w))
        have hy_norm : ‖y‖ = r := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hy)
        have hy_ball : y ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hy_norm ▸ hr_lt1)
        let ζ : ℂ := ((r⁻¹ : ℝ) : ℂ) * y
        have hζ_norm : ‖ζ‖ = 1 := by
          dsimp [ζ]; rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hy_norm,
            inv_mul_cancel₀ hr_pos.ne']
        have hdist_yζ : dist y ζ < η := by
          rw [dist_eq_norm]
          have : y - ζ = -(((1 - r) / r : ℝ) : ℂ) * y := by
            dsimp [ζ]; push_cast; field_simp [hr_pos.ne']; ring
          rw [this, norm_mul, norm_neg, Complex.norm_of_nonneg (div_nonneg (by linarith) hr_pos.le),
            hy_norm, div_mul_cancel₀ _ hr_pos.ne']
          linarith [le_max_right ((1 + ‖w‖) / 2) (1 - η / 2)]
        have hCNy_near := hη y (mem_closedBall_zero_iff.mpr (hy_norm ▸ hr_lt1.le))
          ζ (mem_closedBall_zero_iff.mpr hζ_norm.le) hdist_yζ
        rw [dist_eq_norm] at hCNy_near
        have hCNy_ge : (1 + ε)⁻¹ < ‖C_N y‖ := by
          have htri := norm_sub_norm_le (C_N ζ) (C_N y)
          rw [hCN_sph ζ (mem_sphere_zero_iff_norm.mpr hζ_norm), norm_sub_rev] at htri
          linarith
        have hfy : ‖C_N y‖ * ‖h_N y‖ ≤ 1 := by
          rw [← norm_mul, ← hfac_N y hy_ball]
          exact (norm_bcfZeroExtend_le_norm f y).trans hf_norm
        have h1 : (1 + ε)⁻¹ * ‖h_N y‖ ≤ 1 :=
          (mul_le_mul_of_nonneg_right hCNy_ge.le (norm_nonneg _)).trans hfy
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + ε)
        rwa [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul, mul_one] at h2
      rw [hfac_N w hw, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hhN_le1
    have hm := multipliable_normalizedBlaschkeFactor_of_isBlaschkeSeq hz hw
    have htend : Tendsto (fun N : ℕ ↦ ‖∏ k ∈ Finset.range N, normalizedBlaschkeFactor (z k) w‖)
        atTop (𝓝 ‖blaschkeSeqMap 1 z w‖) := by
      rw [blaschkeSeqMap_def, Circle.coe_one, one_mul]
      exact continuous_norm.continuousAt.tendsto.comp hm.hasProd.tendsto_prod_nat
    exact ge_of_tendsto htend (Eventually.of_forall hN_le)
  -- Deduce (L w).re ≤ 0 wherever blaschkeSeqMap 1 z w ≠ 0, then extend by continuity
  have hre_off : ∀ w ∈ ball (0 : ℂ) 1, blaschkeSeqMap 1 z w ≠ 0 → (L w).re ≤ 0 := fun w hw hne ↦ by
    have hle := hF_le_C w hw
    rw [heq hw, norm_mul, Complex.norm_exp] at hle
    have hpos : 0 < ‖blaschkeSeqMap 1 z w‖ := norm_pos_iff.mpr hne
    have hexp : Real.exp (L w).re ≤ 1 := by nlinarith
    exact Real.exp_le_one_iff.mp hexp
  intro w hw
  by_cases hC0 : blaschkeSeqMap 1 z w = 0
  · -- zeros of blaschkeSeqMap 1 z are isolated since it is nonzero somewhere
    have hC_an : AnalyticOnNhd ℂ (blaschkeSeqMap 1 z) (ball (0 : ℂ) 1) :=
      (isBoundedHolomorphicOn_blaschkeSeqMap 1 hz).1.analyticOnNhd isOpen_ball
    obtain ⟨w₀, hw₀⟩ := IsBlaschkeElement.exists_apply_ne_zero
      (B := blaschkeSeqHInfty 1 hz) (Or.inr ⟨1, z, hz, rfl⟩)
    have hord := hC_an.meromorphicOrderAt_ne_top_of_exists_ne_zero
      ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩) ⟨w₀.val, w₀.property,
          hw₀⟩ hw
    have hev_ne : ∀ᶠ y in 𝓝[≠] w, blaschkeSeqMap 1 z y ≠ 0 :=
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hC_an w hw).meromorphicAt).mp hord
    have hev_ball : ∀ᶠ y in 𝓝[≠] w, y ∈ ball (0 : ℂ) 1 :=
      (isOpen_ball.eventually_mem hw).filter_mono nhdsWithin_le_nhds
    have hcont : ContinuousAt (fun y ↦ (L y).re) w :=
      Complex.continuous_re.continuousAt.comp
        (hL.continuousOn.continuousAt (isOpen_ball.mem_nhds hw))
    exact le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      ((hev_ball.and hev_ne).mono fun y ⟨hy1, hy2⟩ ↦ hre_off y hy1 hy2)
  · exact hre_off w hw hC0

/-- If `L : ℂ → ℂ` is holomorphic on `ball 0 1` with vanishing real part everywhere on `ball 0 1`,
then `exp ∘ L` equals a constant unimodular phase on `ball 0 1`. -/
theorem exists_circle_eqOn_exp_of_re_eq_zero {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L (ball (0 : ℂ) 1))
    (hre : ∀ z ∈ ball (0 : ℂ) 1, (L z).re = 0) :
    ∃ u : Circle, ∀ z ∈ ball (0 : ℂ) 1, Complex.exp (L z) = (u : ℂ) := by
  have hderiv0 : ∀ z ∈ ball (0 : ℂ) 1, deriv L z = 0 := fun z hz ↦ by
    have hda : DifferentiableAt ℂ L z := hL.differentiableAt (isOpen_ball.mem_nhds hz)
    have hhas : HasDerivAt L (deriv L z) z := hda.hasDerivAt
    -- Differentiate t ↦ (L (z + t • v)).re = 0 at t = 0 for v = 1 and v = I
    have hdir : ∀ v : ℂ, (deriv L z * v).re = 0 := fun v ↦ by
      let γ : ℝ → ℂ := fun t ↦ z + t • v
      have hγ : HasDerivAt γ v 0 := by
        simpa [γ, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
      have hγ0 : γ 0 = z := by simp [γ]
      have hL_fderiv : HasFDerivAt L
          ((ContinuousLinearMap.toSpanSingleton ℂ (deriv L z)).restrictScalars ℝ) (γ 0) := by
        rw [hγ0]; exact hhas.hasFDerivAt.restrictScalars ℝ
      have h1 : HasDerivAt (fun t : ℝ ↦ L (γ t)) (deriv L z * v) 0 := by
        simpa [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
          mul_comm] using hL_fderiv.comp_hasDerivAt (0 : ℝ) hγ
      have hcomp : HasDerivAt (fun t : ℝ ↦ (L (γ t)).re) (deriv L z * v).re 0 :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
      have hev : (fun t : ℝ ↦ (L (γ t)).re) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
        have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), γ t ∈ ball (0 : ℂ) 1 :=
          hγ.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds (by simpa [γ] using hz))
        exact hmem.mono fun t ht ↦ hre (γ t) ht
      exact hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
    have h1 := hdir 1
    have hI := hdir Complex.I
    simp only [mul_one, Complex.mul_I_re, neg_eq_zero] at h1 hI
    exact Complex.ext h1 hI
  have hconst : ∀ z ∈ ball (0 : ℂ) 1, L z = L 0 := fun z hz ↦ by
    refine (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero hL (fun y hy ↦ ?_) hz
      (mem_ball_self zero_lt_one)
    rw [fderivWithin_of_isOpen isOpen_ball hy]
    ext
    exact hderiv0 y hy
  let u : Circle := ⟨Complex.exp (L 0), mem_sphere_zero_iff_norm.mpr (by
    rw [Complex.norm_exp, hre 0 (mem_ball_self zero_lt_one), Real.exp_zero])⟩
  exact ⟨u, fun z hz ↦ by rw [hconst z hz]⟩

end DivisorAndBlaschkeExtraction

end Complex
