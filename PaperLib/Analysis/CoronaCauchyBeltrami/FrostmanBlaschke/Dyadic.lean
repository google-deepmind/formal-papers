module

public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.Field

/-!
# Infinite Dyadic Blaschke Products, Non-Vanishing Rigidity, and Riesz Unimodularity

Finite and infinite interpolating Blaschke witnesses in $H^\infty_b(B(0, 1))$, non-vanishing
rigidity of Carleson–Newman Blaschke products, the explicit infinite dyadic interpolating Blaschke
product `Complex.dyadicBlaschkeHInfty` together with its unconditional innerness proof, and Riesz's
radial boundary unimodularity property `Complex.RieszBlaschkeInnerProperty`,

## Main declarations

- `Complex.isCarlesonNewmanBlaschke_finiteBlaschkeHInfty`,
  `Complex.isInterpolatingBlaschkeElement_hInftyCoord`,
  `Complex.isCarlesonNewmanBlaschke_hInftyCoord`
- `Complex.IsBlaschkeElement.exists_apply_ne_zero`, `Complex.IsBlaschkeElement.ne_zero`,
  `Complex.IsCarlesonNewmanBlaschke.ne_zero`,
  `Complex.IsCarlesonNewmanBlaschke.exists_algebraMap_of_forall_ne_zero`
- `Complex.dyadicBlaschkeSeq`, `Complex.isUniformlySeparatedSeq_dyadicBlaschkeSeq`,
  `Complex.dyadicBlaschkeHInfty`, `Complex.isInnerElement_dyadicBlaschkeHInfty`,
  `Complex.not_exists_const_dyadicBlaschkeHInfty`
- `Complex.RieszBlaschkeInnerProperty`,
  `Complex.IsBlaschkeElement.isInnerElement_of_rieszBlaschkeInnerProperty`,
  `Complex.IsCarlesonNewmanBlaschke.isInnerElement_of_rieszBlaschkeInnerProperty`
-/

@[expose] public section

open Set Metric Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace Complex

section BlaschkeWitnessesAndDyadic

/-- Every finite Blaschke product `finiteBlaschkeHInfty u hA` belongs to the Carleson–Newman class
$\mathcal{F}$. -/
theorem isCarlesonNewmanBlaschke_finiteBlaschkeHInfty (u : Circle) {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) : IsCarlesonNewmanBlaschke (finiteBlaschkeHInfty u hA) := by
  induction A using Multiset.induction_on generalizing u with
  | empty =>
    rw [show finiteBlaschkeHInfty u hA =
        algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) by
      apply Subtype.ext; ext z
      simp [coe_finiteBlaschkeHInfty_apply, Algebra.algebraMap_eq_smul_one]]
    exact (isInterpolatingBlaschkeElement_algebraMap u).isCarlesonNewmanBlaschke
  | cons a s ih =>
    have ha : ‖a‖ < 1 := hA a (Multiset.mem_cons_self a s)
    have hs : ∀ b ∈ s, ‖b‖ < 1 := fun b hb ↦ hA b (Multiset.mem_cons_of_mem hb)
    have hmul_eq : finiteBlaschkeHInfty u hA =
        finiteBlaschkeHInfty 1 (A := ({a} : Finset ℂ).val)
          (by intro x hx; rw [Finset.mem_singleton.mp (Finset.mem_val.mp hx)]; exact ha) *
        finiteBlaschkeHInfty u hs := by
      apply Subtype.ext; ext z
      change blaschkeProduct u (a ::ₘ s) z.val =
        blaschkeProduct 1 ({a} : Finset ℂ).val z.val * blaschkeProduct u s z.val
      rw [Finset.singleton_val, blaschkeProduct_cons, blaschkeProduct_singleton,
        Circle.coe_one, one_mul]
    rw [hmul_eq]
    exact (isInterpolatingBlaschkeElement_singleton 1 ha).isCarlesonNewmanBlaschke.mul (ih u hs)

/-- The coordinate element `hInftyCoord` ($z \mapsto z$) is an interpolating Blaschke element. -/
theorem isInterpolatingBlaschkeElement_hInftyCoord :
    IsInterpolatingBlaschkeElement hInftyCoord := by
  have h0_lt : ∀ a ∈ ({(0 : ℂ)} : Finset ℂ).val, ‖a‖ < 1 := fun a ha ↦ by
    rw [Finset.mem_singleton.mp (Finset.mem_val.mp ha), norm_zero]; norm_num
  have heq : hInftyCoord = finiteBlaschkeHInfty 1 h0_lt := by
    apply Subtype.ext; ext z
    change z.val = blaschkeProduct 1 ({(0 : ℂ)} : Finset ℂ).val z.val
    rw [Finset.singleton_val, blaschkeProduct_singleton]
    simp
  rw [heq]; exact isInterpolatingBlaschkeElement_singleton 1 (by simp)

/-- The coordinate element `hInftyCoord` belongs to the Carleson–Newman class $\mathcal{F}$. -/
theorem isCarlesonNewmanBlaschke_hInftyCoord : IsCarlesonNewmanBlaschke hInftyCoord :=
  isInterpolatingBlaschkeElement_hInftyCoord.isCarlesonNewmanBlaschke

private lemma exists_mem_ball_forall_ne_of_isBlaschkeSeq {ι : Type*} {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) : ∃ w ∈ ball (0 : ℂ) 1, ∀ k : ι, w ≠ z k := by
  have hfin : {k : ι | 1 - ‖z k‖ ≥ 1 / 4}.Finite := by
    have hev := hz.2.tendsto_cofinite_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    rw [Filter.eventually_cofinite] at hev
    exact hev.subset fun k hk ↦ not_lt.mpr hk
  classical
  let T : Finset ℝ := hfin.toFinset.image fun k ↦ ‖z k‖
  let g : ℕ → ℝ := fun m ↦ (m + 1 : ℝ) / (2 * (T.card + 1 : ℝ))
  have hinj : Function.Injective g := fun a b hab ↦ by
    have h1 := (div_left_inj₀ (by positivity : (2 * (T.card + 1 : ℝ)) ≠ 0)).mp hab
    exact_mod_cast add_right_cancel h1
  let S : Finset ℝ := (Finset.range (T.card + 1)).image g
  have hS_card : S.card = T.card + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  obtain ⟨r, hrS, hrT⟩ := Finset.not_subset.mp fun hsub ↦ by
    have hle : S.card ≤ T.card := Finset.card_le_card hsub; omega
  obtain ⟨m, hm_range, rfl⟩ := Finset.mem_image.mp hrS
  have hm_lt : (m : ℝ) + 1 ≤ T.card + 1 := by exact_mod_cast Finset.mem_range.mp hm_range
  have hr_pos : 0 < g m := by dsimp [g]; positivity
  have hr_le : g m ≤ 1 / 2 := by
    dsimp [g]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨((g m : ℝ) : ℂ), ?_, fun k hk ↦ ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr_pos.le]; linarith
  · have hnorm : ‖z k‖ = g m := by rw [← hk, Complex.norm_of_nonneg hr_pos.le]
    have hk_fin : k ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; linarith
    exact hrT (Finset.mem_image.mpr ⟨k, hk_fin, hnorm⟩)

/-- Every Blaschke element is non-zero at some point of $B(0, 1)$. -/
theorem IsBlaschkeElement.exists_apply_ne_zero {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsBlaschkeElement B) : ∃ z : ball (0 : ℂ) 1, B.val z ≠ 0 := by
  rcases hB with ⟨u, A, hA, rfl⟩ | ⟨u, z, hz, rfl⟩
  · by_contra! hall
    have h0 : finiteBlaschkeHInfty u hA = 0 := Subtype.ext (BoundedContinuousFunction.ext hall)
    exact not_isInnerElement_zero (h0 ▸ isInnerElement_finiteBlaschkeHInfty u hA)
  · obtain ⟨w, hw, hne⟩ := exists_mem_ball_forall_ne_of_isBlaschkeSeq hz
    exact ⟨⟨w, hw⟩, (coe_blaschkeSeqHInfty_eq_zero_iff u hz ⟨w, hw⟩).not.mpr fun ⟨k, hk⟩ ↦ hne k hk⟩

/-- Every Blaschke element is non-zero in $H^\infty_b(B(0, 1))$. -/
theorem IsBlaschkeElement.ne_zero {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsBlaschkeElement B) : B ≠ 0 := by
  obtain ⟨z, hz⟩ := hB.exists_apply_ne_zero; exact fun h0 ↦ hz (by simp [h0])

/-- Negative non-tautology witness: `0` is not a Blaschke element. -/
theorem not_isBlaschkeElement_zero :
    ¬ IsBlaschkeElement (0 : HInftyBanachAlg (ball (0 : ℂ) 1)) := fun h ↦ h.ne_zero rfl

/-- Negative non-tautology witness: `0` is not an interpolating Blaschke element. -/
theorem not_isInterpolatingBlaschkeElement_zero :
    ¬ IsInterpolatingBlaschkeElement (0 : HInftyBanachAlg (ball (0 : ℂ) 1)) :=
  fun h ↦ not_isBlaschkeElement_zero h.isBlaschkeElement

private lemma eq_zero_or_eq_zero_of_mul_eq_zero_hInfty
    {f g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hfg : f * g = 0) : f = 0 ∨ g = 0 := by
  by_contra! hne; rcases hne with ⟨hf0, hg0⟩
  have hf_ex : ∃ z : ball (0 : ℂ) 1, f.val z ≠ 0 := by
    by_contra! hall; exact hf0 (Subtype.ext (BoundedContinuousFunction.ext hall))
  have hg_ex : ∃ z : ball (0 : ℂ) 1, g.val z ≠ 0 := by
    by_contra! hall; exact hg0 (Subtype.ext (BoundedContinuousFunction.ext hall))
  obtain ⟨z₁, hz₁⟩ := hf_ex; obtain ⟨z₂, hz₂⟩ := hg_ex
  have hf_an := DifferentiableOn.analyticOnNhd f.property isOpen_ball
  have hg_an := DifferentiableOn.analyticOnNhd g.property isOpen_ball
  have hfreq_f : ¬ ∃ᶠ w in 𝓝[≠] z₂.val, bcfZeroExtend f.val w = 0 := fun hfreq ↦ hz₁ <| by
    have heq := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hf_an analyticOnNhd_const
      (convex_ball (0 : ℂ) 1).isPreconnected z₂.property hfreq z₁.property
    rwa [bcfZeroExtend_of_mem _ z₁.property] at heq
  rw [Filter.not_frequently] at hfreq_f
  have hev_g : ∀ᶠ w in 𝓝[≠] z₂.val, bcfZeroExtend g.val w ≠ 0 :=
    ((hg_an z₂.val z₂.property).continuousAt.eventually_ne
      (by rwa [bcfZeroExtend_of_mem _ z₂.property])).filter_mono nhdsWithin_le_nhds
  have hev_ball :=
      (isOpen_ball.eventually_mem z₂.property).filter_mono (nhdsWithin_le_nhds (s := {z₂.val}ᶜ))
  obtain ⟨w, ⟨⟨hwf, hwg⟩, hw_ball⟩⟩ := ((hfreq_f.and hev_g).and hev_ball).exists
  have hmul : (f * g).val ⟨w, hw_ball⟩ = 0 := by simp [hfg]
  rw [bcfZeroExtend_of_mem _ hw_ball] at hwf hwg
  exact mul_ne_zero hwf hwg hmul

/-- Every Carleson–Newman Blaschke element is non-zero in $H^\infty_b(B(0, 1))$. -/
theorem IsCarlesonNewmanBlaschke.ne_zero {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsCarlesonNewmanBlaschke B) : B ≠ 0 := by
  rcases hB with ⟨L, hL, rfl⟩
  induction L with
  | nil =>
    rw [List.prod_nil]; intro h0
    have hnorm := congrArg norm h0
    rw [norm_one_hInftyBanachAlg_ball, norm_zero] at hnorm; exact one_ne_zero hnorm
  | cons b bs ih =>
    rw [List.prod_cons]; intro hprod0
    exact (eq_zero_or_eq_zero_of_mul_eq_zero_hInfty hprod0).elim
      (hL b List.mem_cons_self).isBlaschkeElement.ne_zero
      (ih fun x hx ↦ hL x (List.mem_cons_of_mem b hx))

/-- Negative non-tautology witness: $0 \notin \mathcal{F}$ (`¬ IsCarlesonNewmanBlaschke 0`). -/
theorem not_isCarlesonNewmanBlaschke_zero :
    ¬ IsCarlesonNewmanBlaschke (0 : HInftyBanachAlg (ball (0 : ℂ) 1)) := fun h ↦ h.ne_zero rfl

private lemma isInterpolatingBlaschkeElement_eq_algebraMap_of_forall_ne_zero
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : IsInterpolatingBlaschkeElement b)
    (hne : ∀ z : ball (0 : ℂ) 1, b.val z ≠ 0) :
    ∃ u : Circle, b = algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) := by
  rcases hb with ⟨u, s, hs, rfl⟩ | ⟨u, z, hz, rfl⟩
  · have hs_empty : s = ∅ := by
      by_contra hne_s
      obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp hne_s
      have ha_lt : ‖a‖ < 1 := hs a (Finset.mem_val.mpr ha)
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (Finset.mem_val.mpr ha)
      exact hne ⟨a, mem_ball_zero_iff.mpr ha_lt⟩
        (by rw [coe_finiteBlaschkeHInfty_apply, ht, blaschkeProduct_cons, blaschkeFactor_self,
          zero_mul])
    refine ⟨u, ?_⟩; subst hs_empty; apply Subtype.ext; ext w
    simp [coe_finiteBlaschkeHInfty_apply, Algebra.algebraMap_eq_smul_one]
  · exact ⟨u, blaschkeSeqHInfty_eq_algebraMap_of_forall_ne_zero u hz.isBlaschkeSeq hne⟩

/-- Every nowhere-vanishing Carleson–Newman Blaschke element on $B(0, 1)$ is a unimodular
constant `algebraMap ℂ _ u` ($u \in S^1$). -/
theorem IsCarlesonNewmanBlaschke.exists_algebraMap_of_forall_ne_zero
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsCarlesonNewmanBlaschke B)
    (hne : ∀ z : ball (0 : ℂ) 1, B.val z ≠ 0) :
    ∃ u : Circle, B = algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) := by
  rcases hB with ⟨L, hL, rfl⟩
  induction L with
  | nil => exact ⟨1, by simp⟩
  | cons b bs ih =>
    obtain ⟨u₁, hu₁⟩ := isInterpolatingBlaschkeElement_eq_algebraMap_of_forall_ne_zero
      (hL b List.mem_cons_self) fun z hz0 ↦
        hne z (by change b.val z * bs.prod.val z = 0; rw [hz0, zero_mul])
    obtain ⟨u₂, hu₂⟩ := ih (fun x hx ↦ hL x (List.mem_cons_of_mem b hx)) fun z hz0 ↦
      hne z (by change b.val z * bs.prod.val z = 0; rw [hz0, mul_zero])
    exact ⟨u₁ * u₂, by rw [List.prod_cons, hu₁, hu₂, ← map_mul, Circle.coe_mul]⟩

/-- Explicit infinite dyadic-type interpolating sequence $a_n = 1 - 8^{-(n+1)} \in (0, 1) \subset
B(0, 1)$ accumulating solely at $+1 \in \partial B(0, 1)$. -/
noncomputable def dyadicBlaschkeSeq (n : ℕ) : ℂ := ((1 - (1 / 8 : ℝ) ^ (n + 1) : ℝ) : ℂ)

/-- Explicit formula for `Complex.dyadicBlaschkeSeq`. -/
@[simp, grind =] theorem dyadicBlaschkeSeq_apply (n : ℕ) :
    dyadicBlaschkeSeq n = ((1 - (1 / 8 : ℝ) ^ (n + 1) : ℝ) : ℂ) := rfl

private lemma dyadicBlaschkeSeq_norm (n : ℕ) :
    ‖dyadicBlaschkeSeq n‖ = 1 - (1 / 8 : ℝ) ^ (n + 1) := by
  have hlt : (1 / 8 : ℝ) ^ (n + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  dsimp [dyadicBlaschkeSeq]; exact Complex.norm_of_nonneg (by linarith)

private lemma dyadicBlaschkeSeq_mem_ball (n : ℕ) : dyadicBlaschkeSeq n ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, dyadicBlaschkeSeq_norm]
  linarith [show (0 : ℝ) < (1 / 8 : ℝ) ^ (n + 1) by positivity]

private lemma dyadicBlaschkeSeq_ne_zero (n : ℕ) : dyadicBlaschkeSeq n ≠ 0 := by
  have hlt : (1 / 8 : ℝ) ^ (n + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  dsimp [dyadicBlaschkeSeq]; exact Complex.ofReal_ne_zero.mpr (by linarith)

private lemma ph_dyadicBlaschkeSeq_ge {j k : ℕ} (hlt : j < k) :
    Real.exp (-4 * (1 / 8 : ℝ) ^ (k - j)) ≤
      TauCeti.pseudoHyperbolicExpr (dyadicBlaschkeSeq j) (dyadicBlaschkeSeq k) := by
  set d : ℕ := k - j
  have hd_pos : 1 ≤ d := Nat.le_sub_of_add_le (by omega)
  set ε : ℝ := (1 / 8 : ℝ) ^ (j + 1)
  set η : ℝ := (1 / 8 : ℝ) ^ (k + 1)
  have hη_eq : η = ε * (1 / 8 : ℝ) ^ d := by dsimp [ε, η, d]; rw [← pow_add]; congr 1; omega
  have hε_pos : 0 < ε := by positivity
  have hpow_pos : 0 < (1 / 8 : ℝ) ^ d := by positivity
  have hpow_le : (1 / 8 : ℝ) ^ d ≤ 1 / 8 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd_pos).trans (by norm_num)
  have hε_le : ε ≤ 1 / 8 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ j + 1)).trans (by norm_num)
  have hnum : ‖dyadicBlaschkeSeq k - dyadicBlaschkeSeq j‖ = ε - η := by
    rw [show dyadicBlaschkeSeq k - dyadicBlaschkeSeq j = ((ε - η : ℝ) : ℂ) by
      change ((1 - η : ℝ) : ℂ) - ((1 - ε : ℝ) : ℂ) = ((ε - η : ℝ) : ℂ); push_cast; ring,
      Complex.norm_of_nonneg (by rw [hη_eq]; nlinarith)]
  have hden_pos : 0 < ε + η - ε * η := by
    have hη_pos : 0 < η := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hε_le hη_pos.le]
  have hden : ‖1 - starRingEnd ℂ (dyadicBlaschkeSeq k) * dyadicBlaschkeSeq j‖ = ε + η - ε * η := by
    rw [show 1 - starRingEnd ℂ (dyadicBlaschkeSeq k) * dyadicBlaschkeSeq j =
        ((ε + η - ε * η : ℝ) : ℂ) by
      change 1 - starRingEnd ℂ ((1 - η : ℝ) : ℂ) * ((1 - ε : ℝ) : ℂ) = ((ε + η - ε * η : ℝ) : ℂ)
      rw [Complex.conj_ofReal]; push_cast; ring, Complex.norm_of_nonneg hden_pos.le]
  rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, norm_sub_rev, hnum, hden]
  have hexp : Real.exp (-4 * (1 / 8 : ℝ) ^ d) ≤ 1 - 2 * (1 / 8 : ℝ) ^ d := by
    set t : ℝ := (1 / 8 : ℝ) ^ d
    have hpos : 0 < 1 - 2 * t := by linarith
    rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hpos]
    calc (1 - 2 * t)⁻¹ ≤ 1 + 4 * t := by
          rw [inv_le_iff_one_le_mul₀ hpos]
          nlinarith [mul_nonneg hpow_pos.le (by linarith : 0 ≤ 1 / 4 - t)]
      _ ≤ Real.exp (4 * t) := by linarith [Real.add_one_le_exp (4 * t)]
  refine hexp.trans ?_; rw [le_div_iff₀ hden_pos, hη_eq]
  nlinarith [mul_pos hε_pos hpow_pos, sq_nonneg ((1 / 8 : ℝ) ^ d),
    mul_le_mul_of_nonneg_right hε_le (sq_nonneg ((1 / 8 : ℝ) ^ d))]

private lemma hasSum_geom_eight_succ : HasSum (fun n : ℕ ↦ (1 / 8 : ℝ) ^ (n + 1)) (1 / 7) := by
  rw [show (fun n : ℕ ↦ (1 / 8 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 8 : ℝ) * (1 / 8 : ℝ) ^ n from
    funext fun _ ↦ pow_succ' _ _, show (1 / 7 : ℝ) = (1 / 8 : ℝ) * (1 - 1 / 8)⁻¹ by norm_num]
  exact (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 8 : ℝ)

private lemma summable_geom_eight_succ : Summable (fun n : ℕ ↦ (1 / 8 : ℝ) ^ (n + 1)) :=
  hasSum_geom_eight_succ.summable

private lemma finset_sum_geom_eight_le (t : Finset ℕ) :
    ∑ m ∈ t, 4 * (1 / 8 : ℝ) ^ (m + 1) ≤ 4 / 7 := by
  rw [← Finset.mul_sum]
  linarith [summable_geom_eight_succ.sum_le_tsum t fun _ _ ↦ by positivity,
    hasSum_geom_eight_succ.tsum_eq]

/-- The infinite sequence `dyadicBlaschkeSeq` is uniformly separated on $B(0, 1)$ with lower
pseudo-hyperbolic product bound $e^{-8/7} > 0$. -/
theorem isUniformlySeparatedSeq_dyadicBlaschkeSeq : IsUniformlySeparatedSeq dyadicBlaschkeSeq := by
  refine ⟨dyadicBlaschkeSeq_mem_ball, Real.exp (-8 / 7), Real.exp_pos _, fun k ↦ ?_⟩
  let f : {j : ℕ // j ≠ k} → ℝ := fun j ↦
    TauCeti.pseudoHyperbolicExpr (dyadicBlaschkeSeq j.val) (dyadicBlaschkeSeq k)
  let g : {j : ℕ // j ≠ k} → ℝ := fun j ↦
    if j.val < k then 4 * (1 / 8 : ℝ) ^ (k - j.val) else 4 * (1 / 8 : ℝ) ^ (j.val - k)
  have hg_nonneg : ∀ j, 0 ≤ g j := fun j ↦ by
    dsimp [g]; by_cases h : j.val < k
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']; positivity
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]; positivity
  have hfg : ∀ j, Real.exp (-g j) ≤ f j := fun j ↦ by
    dsimp [f, g]; rcases lt_or_gt_of_ne j.property with hlt | hgt
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hlt h', ← neg_mul]; exact ph_dyadicBlaschkeSeq_ge hlt
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr hgt.le), ← neg_mul,
        TauCeti.pseudoHyperbolicExpr_comm]; exact ph_dyadicBlaschkeSeq_ge hgt
  have hsub_le : ∀ j, ‖f j - 1‖ ≤ g j := fun j ↦ by
    have hle1 := (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball
      (dyadicBlaschkeSeq_mem_ball j.val) (dyadicBlaschkeSeq_mem_ball k)).le
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith [hfg j, Real.add_one_le_exp (-g j)]
  have hg_sum_le : ∀ s : Finset {j : ℕ // j ≠ k}, ∑ j ∈ s, g j ≤ 8 / 7 := fun s ↦ by
    let s₁ := s.filter fun j ↦ j.val < k
    let s₂ := s.filter fun j ↦ ¬ j.val < k
    have hs_eq := (Finset.sum_filter_add_sum_filter_not s (fun j ↦ j.val < k) g).symm
    have h_side : ∀ (t : Finset {j : ℕ // j ≠ k}) (φ : {j : ℕ // j ≠ k} → ℕ),
        Set.InjOn φ t → (∀ j ∈ t, g j = 4 * (1 / 8 : ℝ) ^ (φ j + 1)) → ∑ j ∈ t, g j ≤ 4 / 7 :=
      fun t φ hinj hval ↦ by
        rw [Finset.sum_congr rfl hval,
          ← Finset.sum_image (f := fun m : ℕ ↦ 4 * (1 / 8 : ℝ) ^ (m + 1)) hinj]
        exact finset_sum_geom_eight_le _
    have hs1 : ∑ j ∈ s₁, g j ≤ 4 / 7 := h_side s₁ (fun j ↦ k - j.val - 1)
      (fun a ha b hb hab ↦ by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
        ext; dsimp at hab; omega)
      (fun j hj ↦ by
        have hj' := (Finset.mem_filter.mp hj).2
        dsimp [g]; rw [ite_eq_left_iff.mpr fun h' ↦ absurd hj' h']; congr 2; omega)
    have hs2 : ∑ j ∈ s₂, g j ≤ 4 / 7 := h_side s₂ (fun j ↦ j.val - k - 1)
      (fun a ha b hb hab ↦ by
        have : k < a.val := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp ha).2) a.property.symm
        have : k < b.val := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hb).2) b.property.symm
        ext; dsimp at hab; omega)
      (fun j hj ↦ by
        have hj_not := (Finset.mem_filter.mp hj).2
        have : k < j.val := lt_of_le_of_ne (not_lt.mp hj_not) j.property.symm
        dsimp [g]; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hj_not]; congr 2; omega)
    linarith
  have hf_mult : Multipliable f := by
    simpa using multipliable_one_add_of_summable
      ((summable_of_sum_le hg_nonneg hg_sum_le).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hsub_le)
  refine ⟨hf_mult, ge_of_tendsto hf_mult.hasProd (Eventually.of_forall fun s ↦ ?_)⟩
  calc Real.exp (-8 / 7)
      ≤ Real.exp (- ∑ j ∈ s, g j) := Real.exp_le_exp.mpr (by linarith [hg_sum_le s])
    _ = ∏ j ∈ s, Real.exp (-g j) := by rw [← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ ∏ j ∈ s, f j := Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) (fun j _ ↦ hfg j)

/-- Bundled infinite interpolating Blaschke product in $H^\infty_b(B(0, 1))$ over
`dyadicBlaschkeSeq`. -/
noncomputable def dyadicBlaschkeHInfty : HInftyBanachAlg (ball (0 : ℂ) 1) :=
  blaschkeSeqHInfty 1 isUniformlySeparatedSeq_dyadicBlaschkeSeq.isBlaschkeSeq

/-- Explicit definition of `Complex.dyadicBlaschkeHInfty`. -/
theorem dyadicBlaschkeHInfty_def : dyadicBlaschkeHInfty =
      blaschkeSeqHInfty 1 isUniformlySeparatedSeq_dyadicBlaschkeSeq.isBlaschkeSeq := rfl

/-- Pointwise evaluation of `Complex.dyadicBlaschkeHInfty` on $B(0, 1)$. -/
@[simp, grind =]
theorem coe_dyadicBlaschkeHInfty_apply (w : ball (0 : ℂ) 1) :
    dyadicBlaschkeHInfty.val w = blaschkeSeqMap 1 dyadicBlaschkeSeq w.val := rfl

/-- `dyadicBlaschkeHInfty` is an interpolating Blaschke element. -/
theorem isInterpolatingBlaschkeElement_dyadicBlaschkeHInfty :
    IsInterpolatingBlaschkeElement dyadicBlaschkeHInfty :=
  Or.inr ⟨1, dyadicBlaschkeSeq, isUniformlySeparatedSeq_dyadicBlaschkeSeq, rfl⟩

/-- `dyadicBlaschkeHInfty` belongs to the Carleson–Newman class $\mathcal{F}$. -/
theorem isCarlesonNewmanBlaschke_dyadicBlaschkeHInfty :
    IsCarlesonNewmanBlaschke dyadicBlaschkeHInfty :=
  isInterpolatingBlaschkeElement_dyadicBlaschkeHInfty.isCarlesonNewmanBlaschke

/-- `dyadicBlaschkeHInfty` is non-constant on $B(0, 1)$ (it vanishes at $7/8$ and is non-zero at
$0$). -/
theorem not_exists_const_dyadicBlaschkeHInfty :
    ¬ ∃ c : ℂ, ∀ w : ball (0 : ℂ) 1, dyadicBlaschkeHInfty.val w = c := by
  rintro ⟨c, hc⟩
  let w₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  let w₁ : ball (0 : ℂ) 1 := ⟨dyadicBlaschkeSeq 0, dyadicBlaschkeSeq_mem_ball 0⟩
  have h1 : dyadicBlaschkeHInfty.val w₁ = 0 :=
    (coe_blaschkeSeqHInfty_eq_zero_iff 1
      isUniformlySeparatedSeq_dyadicBlaschkeSeq.isBlaschkeSeq w₁).mpr ⟨0, rfl⟩
  have h0_ne : dyadicBlaschkeHInfty.val w₀ ≠ 0 := by
    rw [dyadicBlaschkeHInfty_def, Ne, coe_blaschkeSeqHInfty_eq_zero_iff]
    rintro ⟨n, hn⟩; exact dyadicBlaschkeSeq_ne_zero n hn.symm
  exact h0_ne ((hc w₀).trans ((hc w₁).symm.trans h1))

private lemma norm_sub_one_le_norm_sub_ofReal_of_one_le {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {x : ℝ} (hx : 1 ≤ x) : ‖ζ - 1‖ ≤ ‖ζ - (x : ℂ)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hζ_sq : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    have h := congrArg (· ^ 2) hζ
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow] at h
  have h1 : ‖ζ - 1‖ ^ 2 = (ζ.re - 1) ^ 2 + ζ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hx_sq : ‖ζ - (x : ℂ)‖ ^ 2 = (x - 1) ^ 2 + x * ((ζ.re - 1) ^ 2 + ζ.im ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    linear_combination (1 - x) * hζ_sq
  rw [h1, hx_sq]; nlinarith [sq_nonneg (x - 1), sq_nonneg (ζ.re - 1), sq_nonneg ζ.im]

private lemma norm_normalizedBlaschkeFactor_sub_one_dyadic {n : ℕ} {z ζ : ℂ}
    (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) (hz : z ∈ closedBall ζ (‖ζ - 1‖ / 4))
    (hn : (1 / 8 : ℝ) ^ (n + 1) ≤ ‖ζ - 1‖ / 8) :
    ‖normalizedBlaschkeFactor (dyadicBlaschkeSeq n) z - 1‖ ≤
      (12 / ‖ζ - 1‖) * (1 / 8 : ℝ) ^ (n + 1) := by
  set d : ℝ := ‖ζ - 1‖; set a : ℂ := dyadicBlaschkeSeq n
  have hd_pos : 0 < d := norm_sub_pos_iff.mpr hζ1
  have ha0 : a ≠ 0 := dyadicBlaschkeSeq_ne_zero n
  have han : ‖a‖ = 1 - (1 / 8 : ℝ) ^ (n + 1) := dyadicBlaschkeSeq_norm n
  have hpow_pos : 0 < (1 / 8 : ℝ) ^ (n + 1) := by positivity
  have ha_nonneg : 0 ≤ 1 - ‖a‖ := by linarith [han, hpow_pos]
  have hz_dist : ‖z - ζ‖ ≤ d / 4 := by simpa [dist_eq_norm] using mem_closedBall.mp hz
  have hd_le_two : d ≤ 2 := (norm_sub_le ζ 1).trans (by rw [hζ, norm_one]; norm_num)
  have hz_norm : ‖z‖ ≤ 2 := (show ‖z‖ = ‖(z - ζ) + ζ‖ by ring_nf).trans_le
    ((norm_add_le _ _).trans (by linarith [hζ]))
  have h1z : d / 2 ≤ ‖1 - z‖ := by
    have htri := norm_sub_le_norm_sub_add_norm_sub ζ z 1
    rw [norm_sub_rev ζ z, norm_sub_rev 1 z] at *; linarith
  have h1a : ‖(1 : ℂ) - starRingEnd ℂ a‖ = (1 / 8 : ℝ) ^ (n + 1) := by
    dsimp [a, dyadicBlaschkeSeq]; rw [Complex.conj_ofReal]
    rw [show (1 : ℂ) - ((1 - (1 / 8 : ℝ) ^ (n + 1) : ℝ) : ℂ) = (((1 / 8 : ℝ) ^ (n + 1) : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_of_nonneg hpow_pos.le]
  have hden_ge : d / 4 ≤ ‖1 - starRingEnd ℂ a * z‖ := by
    have hrem : ‖(1 - starRingEnd ℂ a) * z‖ ≤ d / 4 := by
      rw [norm_mul, h1a]
      exact (mul_le_mul hn hz_norm (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have htri := norm_sub_le (1 - starRingEnd ℂ a * z) ((1 - starRingEnd ℂ a) * z)
    rw [show (1 - starRingEnd ℂ a * z) - (1 - starRingEnd ℂ a) * z = 1 - z by ring] at htri
    linarith
  have hden_pos : 0 < ‖1 - starRingEnd ℂ a * z‖ := by linarith
  rw [norm_sub_rev, one_sub_normalizedBlaschkeFactor ha0 (norm_ne_zero_iff.mp hden_pos.ne'),
    norm_div, norm_mul, Complex.norm_of_nonneg ha_nonneg]
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hunit : ‖starRingEnd ℂ a / (‖a‖ : ℂ)‖ = 1 := by
    rw [norm_div, norm_conj, Complex.norm_of_nonneg hapos.le, div_self hapos.ne']
  have hnum_le : ‖1 + starRingEnd ℂ a / (‖a‖ : ℂ) * z‖ ≤ 3 :=
    (norm_add_le 1 _).trans (by rw [norm_one, norm_mul, hunit, one_mul]; linarith)
  rw [show 1 - ‖a‖ = (1 / 8 : ℝ) ^ (n + 1) by linarith [han], div_le_iff₀ hden_pos]
  calc (1 / 8 : ℝ) ^ (n + 1) * ‖1 + starRingEnd ℂ a / (‖a‖ : ℂ) * z‖
      ≤ (1 / 8 : ℝ) ^ (n + 1) * 3 := mul_le_mul_of_nonneg_left hnum_le hpow_pos.le
    _ = ((12 / d) * (1 / 8 : ℝ) ^ (n + 1)) * (d / 4) := by field_simp [hd_pos.ne']; ring
    _ ≤ ((12 / d) * (1 / 8 : ℝ) ^ (n + 1)) * ‖1 - starRingEnd ℂ a * z‖ :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)

private lemma continuousAt_blaschkeSeqMap_dyadic {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) :
    ContinuousAt (blaschkeSeqMap 1 dyadicBlaschkeSeq) ζ := by
  set d : ℝ := ‖ζ - 1‖
  have hd_pos : 0 < d := norm_sub_pos_iff.mpr hζ1
  let K : Set ℂ := closedBall ζ (d / 4)
  let g : ℕ → ℂ → ℂ := fun n z ↦ normalizedBlaschkeFactor (dyadicBlaschkeSeq n) z - 1
  have hcts : ∀ n : ℕ, ContinuousOn (g n) K := fun n ↦ by
    have ha0 := dyadicBlaschkeSeq_ne_zero n
    rw [show g n = fun z ↦ (starRingEnd ℂ (dyadicBlaschkeSeq n) / (‖dyadicBlaschkeSeq n‖ : ℂ)) *
        ((dyadicBlaschkeSeq n - z) / (1 - starRingEnd ℂ (dyadicBlaschkeSeq n) * z)) - 1 from
      funext fun z ↦ by
        change normalizedBlaschkeFactor (dyadicBlaschkeSeq n) z - 1 = _
        rw [normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h ha0]]
    have hnum : ContinuousOn (fun z : ℂ ↦ dyadicBlaschkeSeq n - z) K :=
      continuousOn_const.sub continuousOn_id
    have hden : ContinuousOn (fun z : ℂ ↦ 1 - starRingEnd ℂ (dyadicBlaschkeSeq n) * z) K :=
      continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
    refine (continuousOn_const.mul (hnum.div hden fun z hz hden0 ↦ ?_)).sub continuousOn_const
    set r_n : ℝ := 1 - (1 / 8 : ℝ) ^ (n + 1)
    have hrn_pos : 0 < r_n := by
      dsimp [r_n]
      linarith [pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num) (by omega : n + 1 ≠ 0)]
    have hrn_le1 : r_n ≤ 1 := sub_le_self 1 (by positivity)
    have hz_eq : z = ((r_n⁻¹ : ℝ) : ℂ) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hrn_pos.ne') <| by
      have hconj : starRingEnd ℂ (dyadicBlaschkeSeq n) = (r_n : ℂ) := Complex.conj_ofReal _
      rw [hconj, sub_eq_zero] at hden0
      rw [← hden0, ← Complex.ofReal_mul, mul_inv_cancel₀ hrn_pos.ne', Complex.ofReal_one]
    have hdist_ge : d ≤ ‖ζ - ((r_n⁻¹ : ℝ) : ℂ)‖ :=
      norm_sub_one_le_norm_sub_ofReal_of_one_le hζ ((one_le_inv₀ hrn_pos).mpr hrn_le1)
    rw [← hz_eq, norm_sub_rev] at hdist_ge
    linarith [show ‖z - ζ‖ ≤ d / 4 by simpa [dist_eq_norm] using mem_closedBall.mp hz]
  have hev : ∀ᶠ n : ℕ in atTop, ∀ z ∈ K, ‖g n z‖ ≤ (12 / d) * (1 / 8 : ℝ) ^ (n + 1) := by
    filter_upwards [summable_geom_eight_succ.tendsto_atTop_zero.eventually
      (Iic_mem_nhds (by positivity : (0 : ℝ) < d / 8))] with n hn z hz
    exact norm_normalizedBlaschkeFactor_sub_one_dyadic hζ hζ1 hz hn
  have hprod := Summable.hasProdUniformlyOn_nat_one_add (isCompact_closedBall ζ (d / 4))
    (summable_geom_eight_succ.mul_left (12 / d)) hev hcts
  rw [hasProdUniformlyOn_iff_tendstoUniformlyOn] at hprod
  have hcont_K : ContinuousOn (fun z ↦ ∏' n : ℕ, normalizedBlaschkeFactor (dyadicBlaschkeSeq n) z)
      K := by
    simpa [g] using hprod.continuousOn ((Eventually.of_forall fun s : Finset ℕ ↦
      continuousOn_finsetProd s fun n _ ↦ continuousOn_const.add (hcts n)).frequently)
  rw [show blaschkeSeqMap 1 dyadicBlaschkeSeq =
      fun z ↦ ∏' n : ℕ, normalizedBlaschkeFactor (dyadicBlaschkeSeq n) z from
    funext fun _ ↦ by simp [blaschkeSeqMap_def]]
  exact hcont_K.continuousAt (closedBall_mem_nhds ζ (by positivity))

/-- Unconditional proof that the explicit infinite interpolating Blaschke product
`dyadicBlaschkeHInfty` is an inner element of $H^\infty_b(B(0, 1))$. -/
theorem isInnerElement_dyadicBlaschkeHInfty : IsInnerElement dyadicBlaschkeHInfty := by
  refine ⟨isInterpolatingBlaschkeElement_dyadicBlaschkeHInfty.norm_le_one, ?_⟩
  have hnull : (volume : Measure UnitAddCircle) ({0} : Set UnitAddCircle) = 0 :=
    measure_mono_null (by simp : ({0} : Set UnitAddCircle) ⊆ closedBall 0 0)
      (by rw [AddCircle.volume_closedBall]; simp)
  rw [ae_iff]; refine measure_mono_null (fun t ht ↦ ?_) hnull
  rw [Set.mem_singleton_iff]; by_contra ht0; apply ht
  let ζ : ℂ := (AddCircle.toCircle t : ℂ)
  have hζ_norm : ‖ζ‖ = 1 := Circle.norm_coe _
  have hζ_ne_one : ζ ≠ 1 := fun h1 ↦ ht0 <| by
    apply AddCircle.injective_toCircle one_ne_zero; ext; simpa [ζ] using h1
  refine ⟨blaschkeSeqMap 1 dyadicBlaschkeSeq ζ,
    hasRadialBoundaryLimitAt_toHInftyBanachAlg_of_continuousAt
      (isBoundedHolomorphicOn_blaschkeSeqMap 1
        isUniformlySeparatedSeq_dyadicBlaschkeSeq.isBlaschkeSeq)
      (continuousAt_blaschkeSeqMap_dyadic hζ_norm hζ_ne_one), ?_⟩
  rw [blaschkeSeqMap_def, norm_mul, Circle.coe_one, norm_one, one_mul]
  have hsum_norm : Summable
      (fun n : ℕ ↦ ‖normalizedBlaschkeFactor (dyadicBlaschkeSeq n) ζ - 1‖) := by
    refine (summable_geom_eight_succ.mul_left (12 / ‖ζ - 1‖)).of_norm_bounded_eventually ?_
    filter_upwards [summable_geom_eight_succ.tendsto_cofinite_zero.eventually
      (Iic_mem_nhds (div_pos (norm_sub_pos_iff.mpr hζ_ne_one) (by norm_num : (0 : ℝ) < 8)))]
      with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_normalizedBlaschkeFactor_sub_one_dyadic hζ_norm hζ_ne_one
      (mem_closedBall_self (div_nonneg (norm_nonneg _) (by norm_num))) hn
  have hm : Multipliable (fun n : ℕ ↦ normalizedBlaschkeFactor (dyadicBlaschkeSeq n) ζ) := by
    simpa using multipliable_one_add_of_summable hsum_norm
  rw [Multipliable.norm_tprod hm]
  have hfac1 : ∀ n : ℕ, ‖normalizedBlaschkeFactor (dyadicBlaschkeSeq n) ζ‖ = 1 := fun n ↦
    norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one
      (mem_ball_zero_iff.mp (dyadicBlaschkeSeq_mem_ball n)) hζ_norm
  simp_rw [hfac1]; exact tprod_one

/-- Riesz's radial boundary unimodularity property for infinite Blaschke products: every Blaschke
element $B \in H^\infty_b(B(0, 1))$ is an inner element. -/
def RieszBlaschkeInnerProperty : Prop :=
  ∀ B : HInftyBanachAlg (ball (0 : ℂ) 1), IsBlaschkeElement B → IsInnerElement B

/-- Explicit propositional formula for `Complex.RieszBlaschkeInnerProperty`. -/
theorem rieszBlaschkeInnerProperty_def : RieszBlaschkeInnerProperty =
      (∀ B : HInftyBanachAlg (ball (0 : ℂ) 1), IsBlaschkeElement B → IsInnerElement B) := rfl

/-- Definitional characterization of `Complex.RieszBlaschkeInnerProperty`. -/
@[simp, grind =]
theorem rieszBlaschkeInnerProperty_iff : RieszBlaschkeInnerProperty ↔
      ∀ B : HInftyBanachAlg (ball (0 : ℂ) 1), IsBlaschkeElement B → IsInnerElement B := Iff.rfl

/-- Under `RieszBlaschkeInnerProperty`, every Blaschke element is inner. -/
theorem IsBlaschkeElement.isInnerElement_of_rieszBlaschkeInnerProperty
    (hriesz : RieszBlaschkeInnerProperty) {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsBlaschkeElement B) : IsInnerElement B := hriesz B hB

/-- Under `RieszBlaschkeInnerProperty`, every Carleson–Newman Blaschke element $B \in \mathcal{F}$
is inner. -/
theorem IsCarlesonNewmanBlaschke.isInnerElement_of_rieszBlaschkeInnerProperty
    (hriesz : RieszBlaschkeInnerProperty) {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsCarlesonNewmanBlaschke B) : IsInnerElement B := by
  rcases hB with ⟨L, hL, rfl⟩
  induction L with
  | nil => rw [List.prod_nil]; exact isInnerElement_one
  | cons b bs ih =>
    rw [List.prod_cons]
    exact (hriesz b (hL b List.mem_cons_self).isBlaschkeElement).mul
      (ih fun x hx ↦ hL x (List.mem_cons_of_mem b hx))

end BlaschkeWitnessesAndDyadic
end Complex
end
