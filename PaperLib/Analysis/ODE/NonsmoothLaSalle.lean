/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.ClarkeLieDerivative
public import PaperLib.Analysis.ODE.NonlinearComparison
public import PaperLib.Analysis.ODE.PeanoDissipative
public import PaperLib.Analysis.Real.DiniDeriv

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.Ascoli
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Nonsmooth LaSalle Invariance Principle and Dini-Lyapunov Finite/Fixed-Time Stability

Global forward well-posedness for continuous vector fields locally Lipschitz away from the origin,
strong positive invariance and largest invariant subsets, Cortés's nonsmooth LaSalle invariance
principle for locally Lipschitz Clarke-regular Lyapunov functions, extended-real upper-right Dini
derivative finite-time (Bhat–Bernstein) and fixed-time (Polyakov) Lyapunov stability theorems, and
nonsmooth/sharpness witnesses on finite-dimensional real inner product spaces.

## Main declarations

- `ODE.existsUnique_globalAutoODESol_of_lyapunov_locallyLipschitz_off`: global forward existence
  and uniqueness for continuous vector fields locally Lipschitz away from `0` admitting a
  compact-sublevel Lyapunov function.
- `ODE.IsStronglyInvariant`, `ODE.largestStronglyInvariantSubset`,
  `ODE.largestStronglyInvariantSubset_subset`,
  `ODE.isStronglyInvariant_largestStronglyInvariantSubset`,
  `ODE.subset_largestStronglyInvariantSubset_of_isStronglyInvariant`: strong positive invariance and
  largest strongly invariant subsets.
- `ODE.tendsto_largestStronglyInvariantSubset_of_compact_invariant`,
  `ODE.tendsto_largestStronglyInvariantSubset_of_compact_sublevel`: nonsmooth LaSalle invariance
  principles on compact positively invariant sets and compact sublevel sets.
- `ODE.upperRightDini_eq_of_hasDerivWithinAt`, `ODE.upperRightDini_eq_deriv_of_hasDerivAt`,
  `ODE.exists_settlingTime_of_upperRightDini_rpow`,
  `ODE.isGloballyFixedTimeStableWithin_of_upperRightDini_rpow_add`: Dini derivative bridge and
  finite/fixed-time Lyapunov stability criteria.
- `ODE.nonsmoothLaSalle_radial_witness`, `ODE.not_finiteTime_without_dini_rpow_sharpness`: concrete
  nonsmooth LaSalle and finite-time sharpness witnesses.
-/

public section

noncomputable section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology InnerProductSpace

namespace ODE

/-! ## 1. Global Forward Well-Posedness Locally Lipschitz Off Equilibrium -/

section WellPosednessOffZero

private lemma lyapunov_nonneg_of_pos {H : Type*} [Zero H] {V : H → ℝ}
    (hV0 : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x) (x : H) : 0 ≤ V x := by
  by_cases hx : x = 0 <;> [exact (hx ▸ hV0).ge; exact (hV_pos x hx).le]

private lemma lyapunov_antitoneOn_of_hasDerivWithinAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → H} {V : H → ℝ} (hV_cont : Continuous V) (hV0 : V 0 = 0)
    (hV_pos : ∀ x ≠ 0, 0 < V x)
    (hV_deriv : ∀ x ≠ 0, ∃ V' : H →L[ℝ] ℝ, HasFDerivAt V V' x ∧ V' (f x) ≤ 0)
    {a b : ℝ} {y : ℝ → H} (hy_cont : ContinuousOn y (Icc a b))
    (hy_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt y (f (y t)) (Ici t) t) :
    AntitoneOn (V ∘ y) (Icc a b) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  by_contra! hgt
  dsimp only [Function.comp_apply] at hgt
  let S : Set ℝ := Icc s t ∩ (V ∘ y) ⁻¹' Iic (V (y s))
  have hS_closed : IsClosed S :=
    (hV_cont.comp_continuousOn
      (hy_cont.mono (Icc_subset_Icc hs.1 ht.2))).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hS_bdd : BddAbove S := ⟨t, fun _ hu ↦ hu.1.2⟩
  let tstar : ℝ := sSup S
  have htstar_mem : tstar ∈ S := hS_closed.csSup_mem ⟨s, ⟨le_rfl, hlt.le⟩, le_rfl⟩ hS_bdd
  have htstar_lt : tstar < t := lt_of_le_of_ne htstar_mem.1.2 fun h ↦ by
    have hle : V (y t) ≤ V (y s) := h ▸ htstar_mem.2
    linarith
  have hanti_sub : AntitoneOn (V ∘ y) (Icc tstar t) := by
    refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc tstar t)
      (hV_cont.comp_continuousOn (hy_cont.mono (Icc_subset_Icc (hs.1.trans htstar_mem.1.1) ht.2)))
      (Set.toFinite ({tstar, t} : Set ℝ)).countable fun u ⟨hu_Icc, hu_not⟩ ↦ ?_
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hu_not
    have hu_Ioo : u ∈ Ioo tstar t :=
      ⟨lt_of_le_of_ne hu_Icc.1 (Ne.symm hu_not.1), lt_of_le_of_ne hu_Icc.2 hu_not.2⟩
    have hu_notS : u ∉ S := fun h ↦ absurd (le_csSup hS_bdd h) (not_le.mpr hu_Ioo.1)
    have hVys_lt : V (y s) < V (y u) := not_le.mp fun hle ↦
      hu_notS ⟨⟨htstar_mem.1.1.trans hu_Ioo.1.le, hu_Ioo.2.le⟩, hle⟩
    have hyu_pos : 0 < V (y u) := (lyapunov_nonneg_of_pos hV0 hV_pos (y s)).trans_lt hVys_lt
    have hyu_ne : y u ≠ 0 := fun h ↦ by rw [h, hV0] at hyu_pos; exact lt_irrefl 0 hyu_pos
    obtain ⟨V', hV', hV'le⟩ := hV_deriv (y u) hyu_ne
    have hu_Ico : u ∈ Ico a b :=
      ⟨hs.1.trans (htstar_mem.1.1.trans hu_Ioo.1.le), hu_Ioo.2.trans_le ht.2⟩
    rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp
      ((hV'.comp_hasDerivWithinAt u (hy_deriv u hu_Ico)).mono Ioi_subset_Ici_self)).2]
    exact EReal.coe_nonpos.mpr hV'le
  have hVt_le := hanti_sub ⟨le_rfl, htstar_lt.le⟩ ⟨htstar_lt.le, le_rfl⟩ htstar_lt.le
  dsimp only [Function.comp_apply] at hVt_le
  have hVtstar_le : V (y tstar) ≤ V (y s) := htstar_mem.2
  linarith

private lemma eq_zero_of_eq_zero_of_lyapunov
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → H} {V : H → ℝ} (hV_cont : Continuous V) (hV0 : V 0 = 0)
    (hV_pos : ∀ x ≠ 0, 0 < V x)
    (hV_deriv : ∀ x ≠ 0, ∃ V' : H →L[ℝ] ℝ, HasFDerivAt V V' x ∧ V' (f x) ≤ 0)
    {a b s : ℝ} {y : ℝ → H} (hy_cont : ContinuousOn y (Icc a b))
    (hy_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt y (f (y t)) (Ici t) t)
    (hs : s ∈ Icc a b) (hys : y s = 0) : ∀ t ∈ Icc s b, y t = 0 := by
  have hanti := lyapunov_antitoneOn_of_hasDerivWithinAt hV_cont hV0 hV_pos hV_deriv hy_cont hy_deriv
  intro t ht
  have hVt_le : V (y t) ≤ V (y s) := hanti hs ⟨hs.1.trans ht.1, ht.2⟩ ht.1
  rw [hys, hV0] at hVt_le
  by_contra hne
  exact lt_irrefl 0 ((hV_pos (y t) hne).trans_le hVt_le)

private lemma glue_globalAutoODESol_steps
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → H} {δ : ℝ} (hδ_pos : 0 < δ)
    (seg : ℕ → ℝ → H) (hseg_glue : ∀ n, seg (n + 1) 0 = seg n δ)
    (hseg_deriv : ∀ n, ∀ s ∈ Icc 0 δ, HasDerivWithinAt (seg n) (f (seg n s)) (Icc 0 δ) s) :
    ∃ z : ℝ → H, IsGlobalAutoODESol f z ∧ z 0 = seg 0 0 := by
  let z : ℝ → H := fun t ↦ seg ⌊t / δ⌋₊ (t - (⌊t / δ⌋₊ : ℝ) * δ)
  have hz_on_Icc : ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ),
      z t = seg n (t - (n : ℝ) * δ) := fun n t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hfl : ⌊(((n + 1 : ℕ) : ℝ) * δ) / δ⌋₊ = n + 1 := by
        rw [mul_div_cancel_right₀ _ hδ_pos.ne']; exact Nat.floor_natCast (n + 1)
      simp only [z, hfl, sub_self, hseg_glue,
        show (((n + 1 : ℕ) : ℝ) * δ) - (n : ℝ) * δ = δ by push_cast; ring]
    · have hdiv_lo : (n : ℝ) ≤ t / δ := (le_div_iff₀ hδ_pos).mpr ht.1
      simp only [z, (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hdiv_lo)).mpr
        ⟨hdiv_lo, by simpa using (div_lt_iff₀ hδ_pos).mpr hlt⟩]
  have hz_deriv_Icc : ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ),
      HasDerivWithinAt z (f (z t)) (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) t := fun n t ht ↦ by
    have ht_mem := mem_Icc.mp ht
    have hs : t - (n : ℝ) * δ ∈ Icc 0 δ :=
      mem_Icc.mpr ⟨by linarith [ht_mem.1], by push_cast at ht_mem; linarith [ht_mem.2]⟩
    have hmaps : MapsTo (fun r ↦ r - (n : ℝ) * δ)
        (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) (Icc 0 δ) := fun r hr ↦
      have hr_mem := mem_Icc.mp hr
      mem_Icc.mpr ⟨by linarith [hr_mem.1], by push_cast at hr_mem; linarith [hr_mem.2]⟩
    have hcomp : HasDerivWithinAt (fun r ↦ seg n (r - (n : ℝ) * δ))
        (f (seg n (t - (n : ℝ) * δ))) (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) t := by
      simpa only [Function.comp_def, one_smul] using
        (hseg_deriv n (t - (n : ℝ) * δ) hs).scomp t
          ((hasDerivAt_id' t).sub_const ((n : ℝ) * δ)).hasDerivWithinAt hmaps
    rw [hz_on_Icc n t ht]; exact hcomp.congr (hz_on_Icc n) (hz_on_Icc n t ht)
  have hz_deriv_Ici : ∀ t ≥ 0, HasDerivWithinAt z (f (z t)) (Ici 0) t := fun t ht ↦ by
    let n : ℕ := ⌊t / δ⌋₊
    have ht_lt_hi : t < (((n + 1 : ℕ) : ℝ) * δ) :=
      (div_lt_iff₀ hδ_pos).mp (by simpa using Nat.lt_floor_add_one (t / δ))
    have ht_Icc : t ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ) :=
      ⟨(le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg ht hδ_pos.le)), ht_lt_hi.le⟩
    rcases eq_or_lt_of_le (show 0 ≤ t from ht) with rfl | ht_pos
    · exact (hz_deriv_Icc 0 0 ⟨by simp, by simp [hδ_pos.le]⟩).mono_of_mem_nhdsWithin (by
        simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]
        exact mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hδ_pos))
          fun r hr ↦ ⟨hr.1, hr.2.le⟩)
    · rcases eq_or_lt_of_le ht_Icc.1 with hEq | hgt
      · have hn_pos : 0 < n := by
          by_contra hn0; rw [Nat.eq_zero_of_not_pos hn0, Nat.cast_zero, zero_mul] at hEq; linarith
        let m : ℕ := n - 1; have hm_succ : m + 1 = n := Nat.sub_add_cancel hn_pos
        have hleft : HasDerivWithinAt z (f (z t)) (Iic t) t := by
          have ht_m : t ∈ Icc ((m : ℝ) * δ) (((m + 1 : ℕ) : ℝ) * δ) := by
            rw [hm_succ]; exact ⟨by nlinarith [Nat.cast_le (α := ℝ).mpr (Nat.sub_le n 1)], hEq.ge⟩
          have hmlt : (m : ℝ) * δ < t := by
            rw [← hEq]; exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega)) hδ_pos
          exact (hz_deriv_Icc m t ht_m).mono_of_mem_nhdsWithin (by
            rw [hm_succ, hEq]
            exact mem_of_superset (inter_mem_nhdsWithin (Iic t) (Ioi_mem_nhds hmlt))
              fun r hr ↦ ⟨hr.2.le, hr.1⟩)
        have hright : HasDerivWithinAt z (f (z t)) (Ici t) t :=
          (hz_deriv_Icc n t ht_Icc).mono_of_mem_nhdsWithin (mem_of_superset
            (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht_lt_hi))
            fun r hr ↦ ⟨ht_Icc.1.trans hr.1, hr.2.le⟩)
        have hunion := hleft.union hright
        rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion; exact hunion.hasDerivWithinAt
      · exact ((hz_deriv_Icc n t ht_Icc).hasDerivAt (Icc_mem_nhds hgt ht_lt_hi)).hasDerivWithinAt
  exact ⟨z, ⟨fun t ht ↦ (hz_deriv_Ici t ht).continuousWithinAt, hz_deriv_Ici⟩,
    by simpa using hz_on_Icc 0 0 ⟨by simp, by simp [hδ_pos.le]⟩⟩

/-- **Global forward well-posedness for continuous ODEs locally Lipschitz off `0`**: if `f : H → H`
is continuous on a finite-dimensional real inner product space `H`, locally Lipschitz on open balls
away from `0`, and admits a continuous positive-definite Lyapunov function `V : H → ℝ` with compact
sublevel sets and nonpositive derivative along `f` off `0`, then every initial state `x₀ : H` admits
a unique global autonomous forward ODE solution on `Set.Ici 0`. -/
theorem existsUnique_globalAutoODESol_of_lyapunov_locallyLipschitz_off
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} (hf_cont : Continuous f)
    (hf_lip : ∀ x ≠ 0, ∃ r > 0, ∃ K : ℝ≥0, LipschitzOnWith K f (Metric.ball x r))
    {V : H → ℝ} (hV_cont : Continuous V) (hV0 : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x)
    (hV_comp : ∀ c : ℝ, IsCompact {x : H | V x ≤ c})
    (hV_deriv : ∀ x ≠ 0, ∃ V' : H →L[ℝ] ℝ, HasFDerivAt V V' x ∧ V' (f x) ≤ 0) :
    (∀ x₀ : H, ∃ x : ℝ → H, IsGlobalAutoODESol f x ∧ x 0 = x₀) ∧
      ∀ x₀ : H, ∀ x₁ x₂ : ℝ → H,
        IsGlobalAutoODESol f x₁ → x₁ 0 = x₀ →
        IsGlobalAutoODESol f x₂ → x₂ 0 = x₀ →
        Set.EqOn x₁ x₂ (Set.Ici 0) := by
  refine ⟨fun x₀ ↦ ?_, fun x₀ x₁ x₂ hx₁ h1 hx₂ h2 ↦ ?_⟩
  · let S₀ : Set H := {z : H | V z ≤ V x₀}
    obtain ⟨R, hR_sub⟩ := (hV_comp (V x₀)).isBounded.subset_closedBall 0
    have hx₀_mem : x₀ ∈ S₀ := show V x₀ ≤ V x₀ from le_rfl
    have hR_nn : 0 ≤ R := dist_nonneg.trans (mem_closedBall.mp (hR_sub hx₀_mem))
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : H) (R + 1)).exists_bound_of_continuousOn
      hf_cont.continuousOn
    let M : ℝ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
    let δ : ℝ := 1 / M
    have hδ_pos : 0 < δ := div_pos zero_lt_one hM_pos
    have hmul : M * max (δ - 0) (0 - 0) ≤ 1 := by
      rw [sub_zero, sub_zero, max_eq_left hδ_pos.le]
      dsimp only [δ]; rw [mul_one_div_cancel hM_pos.ne']
    have mkSeg : ∀ z : H, z ∈ S₀ →
        ∃ α : ℝ → H, Continuous α ∧ α 0 = z ∧ (∀ s ∈ Icc 0 δ, α s ∈ S₀) ∧
          ∀ s ∈ Icc 0 δ, HasDerivWithinAt α (f (α s)) (Icc 0 δ) s := fun z hz ↦ by
      have hball_sub : Metric.closedBall z 1 ⊆ Metric.closedBall (0 : H) (R + 1) := fun w hw ↦ by
        rw [mem_closedBall] at hw ⊢
        calc dist w 0 ≤ dist w z + dist z 0 := dist_triangle w z 0
          _ ≤ 1 + R := add_le_add hw (mem_closedBall.mp (hR_sub hz))
          _ = R + 1 := add_comm 1 R
      obtain ⟨α, hα_cont, hα0, _, hα_deriv⟩ :=
        exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
          (f := fun _ : ℝ ↦ f) (tmin := 0) (tmax := δ) (t₀ := 0) (a := 1) (L := M) (x₀ := z)
          ⟨le_rfl, hδ_pos.le⟩ zero_le_one hM_pos.le hmul
          (hf_cont.comp_continuousOn continuousOn_snd)
          fun _ _ w hw ↦ (hM₀ w (hball_sub hw)).trans (le_max_left M₀ 1)
      have hanti := lyapunov_antitoneOn_of_hasDerivWithinAt hV_cont hV0 hV_pos hV_deriv
        hα_cont.continuousOn fun s hs ↦ (hα_deriv s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
          (mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs.2))
            fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.le⟩)
      refine ⟨α, hα_cont, hα0, fun s hs ↦ ?_, hα_deriv⟩
      have hle := hanti ⟨le_rfl, hδ_pos.le⟩ hs hs.1
      dsimp only [Function.comp_apply] at hle
      rw [hα0] at hle; exact hle.trans hz
    let step : ℕ → {z : H // z ∈ S₀} := Nat.rec ⟨x₀, hx₀_mem⟩ fun _ p ↦
      ⟨(mkSeg p.val p.property).choose δ,
          (mkSeg p.val p.property).choose_spec.2.2.1 δ ⟨hδ_pos.le, le_rfl⟩⟩
    obtain ⟨x, hx, hx0⟩ := glue_globalAutoODESol_steps hδ_pos
      (fun n ↦ (mkSeg (step n).val (step n).property).choose)
      (fun n ↦ (mkSeg (step (n + 1)).val (step (n + 1)).property).choose_spec.2.1)
      (fun n ↦ (mkSeg (step n).val (step n).property).choose_spec.2.2.2)
    exact ⟨x, hx, hx0.trans (mkSeg (step 0).val (step 0).property).choose_spec.2.1⟩
  · by_contra hne
    rw [EqOn] at hne; push Not at hne; obtain ⟨t₁, ht₁_nn, ht₁_ne⟩ := hne
    let S : Set ℝ := Icc 0 t₁ ∩ (fun s ↦ ‖x₁ s - x₂ s‖) ⁻¹' {0}
    have hS_closed : IsClosed S :=
      (continuous_norm.comp_continuousOn ((hx₁.continuousOn.mono Icc_subset_Ici_self).sub
        (hx₂.continuousOn.mono Icc_subset_Ici_self))).preimage_isClosed_of_isClosed
        isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
    have hS_bdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
    let tstar : ℝ := sSup S
    have htstar_mem : tstar ∈ S :=
      hS_closed.csSup_mem ⟨0, ⟨⟨le_rfl, ht₁_nn⟩, by simp [h1, h2]⟩⟩ hS_bdd
    have htstar_eq : x₁ tstar = x₂ tstar := sub_eq_zero.mp (norm_eq_zero.mp htstar_mem.2)
    have htstar_lt : tstar < t₁ :=
      lt_of_le_of_ne htstar_mem.1.2 fun h ↦ ht₁_ne (h ▸ htstar_eq)
    have hnot_eqOn : ∀ ε > 0, ¬ EqOn x₁ x₂ (Icc tstar (tstar + ε)) := fun ε hε heqOn ↦ by
      have hmem : min t₁ (tstar + ε) ∈ S :=
        ⟨⟨htstar_mem.1.1.trans (le_min htstar_lt.le (by linarith)), min_le_left _ _⟩,
          by simp [heqOn ⟨le_min htstar_lt.le (by linarith), min_le_right _ _⟩]⟩
      have hle_sup := le_csSup hS_bdd hmem
      have hlt_min := lt_min htstar_lt (by linarith : tstar < tstar + ε)
      linarith
    by_cases hzero : x₁ tstar = 0
    · have h1_zero := eq_zero_of_eq_zero_of_lyapunov hV_cont hV0 hV_pos hV_deriv
        (hx₁.continuousOn.mono Icc_subset_Ici_self)
        (fun s hs ↦ hx₁.hasDerivWithinAt_Ici (mem_Ico.mp hs).1)
        htstar_mem.1 hzero t₁ ⟨htstar_lt.le, le_rfl⟩
      have h2_zero := eq_zero_of_eq_zero_of_lyapunov hV_cont hV0 hV_pos hV_deriv
        (hx₂.continuousOn.mono Icc_subset_Ici_self)
        (fun s hs ↦ hx₂.hasDerivWithinAt_Ici (mem_Ico.mp hs).1)
        htstar_mem.1 (htstar_eq.symm.trans hzero) t₁ ⟨htstar_lt.le, le_rfl⟩
      exact ht₁_ne (h1_zero.trans h2_zero.symm)
    · obtain ⟨r, hr, K, hlip⟩ := hf_lip (x₁ tstar) hzero
      have hball_mem : ∀ z : ℝ → H, IsGlobalAutoODESol f z → z tstar = x₁ tstar →
          ∃ ε > 0, ∀ t ∈ Icc tstar (tstar + ε), z t ∈ Metric.ball (x₁ tstar) r :=
        fun z hz hztstar ↦ by
          obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
            ((hz.continuousOn tstar (mem_Ici.mpr htstar_mem.1.1)).preimage_mem_nhdsWithin
              (Metric.isOpen_ball.mem_nhds (by rw [hztstar]; exact Metric.mem_ball_self hr)))
          refine ⟨η / 2, half_pos hη, fun t ht ↦
            hsub ⟨?_, mem_Ici.mpr (htstar_mem.1.1.trans (mem_Icc.mp ht).1)⟩⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (mem_Icc.mp ht).1)]
          linarith [(mem_Icc.mp ht).2]
      obtain ⟨ε₁, hε₁, hb₁⟩ := hball_mem x₁ hx₁ rfl
      obtain ⟨ε₂, hε₂, hb₂⟩ := hball_mem x₂ hx₂ htstar_eq.symm
      refine hnot_eqOn (min ε₁ ε₂) (lt_min hε₁ hε₂)
        (solution_unique_of_isOneSidedLipschitzOn (v := fun _ ↦ f)
          (s := fun _ ↦ Metric.ball (x₁ tstar) r) (L := (K : ℝ))
          (a := tstar) (b := tstar + min ε₁ ε₂) (fun _ _ ↦ hlip.isOneSidedLipschitzOn)
          (hx₁.continuousOn.mono fun s hs ↦ mem_Ici.mpr (htstar_mem.1.1.trans (mem_Icc.mp hs).1))
          (fun t ht ↦ hx₁.hasDerivWithinAt_Ici (htstar_mem.1.1.trans (mem_Ico.mp ht).1))
          (fun t ht ↦ hb₁ t ⟨(mem_Ico.mp ht).1,
            (mem_Ico.mp ht).2.le.trans (by linarith [min_le_left ε₁ ε₂])⟩)
          (hx₂.continuousOn.mono fun s hs ↦ mem_Ici.mpr (htstar_mem.1.1.trans (mem_Icc.mp hs).1))
          (fun t ht ↦ hx₂.hasDerivWithinAt_Ici (htstar_mem.1.1.trans (mem_Ico.mp ht).1))
          (fun t ht ↦ hb₂ t ⟨(mem_Ico.mp ht).1,
            (mem_Ico.mp ht).2.le.trans (by linarith [min_le_right ε₁ ε₂])⟩)
          htstar_eq)

end WellPosednessOffZero

/-! ## 2. Strong Positive Invariance and Largest Strongly Invariant Subsets -/

section StronglyInvariant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A subset `S : Set H` is **strongly positively invariant** under an autonomous vector field
`f : H → H` if every global forward solution of `x' = f(x)` starting in `S` remains in `S` for
all `t ≥ 0`. -/
@[expose] def IsStronglyInvariant (f : H → H) (S : Set H) : Prop :=
  ∀ x₀ ∈ S, ∀ x : ℝ → H, IsGlobalAutoODESol f x → x 0 = x₀ → ∀ t ≥ 0, x t ∈ S

/-- Defining equality for `ODE.IsStronglyInvariant`. -/
theorem isStronglyInvariant_def (f : H → H) (S : Set H) :
    IsStronglyInvariant f S =
      (∀ x₀ ∈ S, ∀ x : ℝ → H, IsGlobalAutoODESol f x → x 0 = x₀ → ∀ t ≥ 0, x t ∈ S) := rfl

/-- Logical characterization of `ODE.IsStronglyInvariant`. -/
@[simp, grind =]
theorem isStronglyInvariant_iff {f : H → H} {S : Set H} :
    IsStronglyInvariant f S ↔
      ∀ x₀ ∈ S, ∀ x : ℝ → H, IsGlobalAutoODESol f x → x 0 = x₀ → ∀ t ≥ 0, x t ∈ S := Iff.rfl

/-- The **largest strongly positively invariant subset** of `A : Set H` under `f : H → H`, defined
as the union of all strongly positively invariant subsets `S ⊆ A`. -/
@[expose] def largestStronglyInvariantSubset (f : H → H) (A : Set H) : Set H :=
  ⋃ (S : Set H) (_ : S ⊆ A ∧ IsStronglyInvariant f S), S

/-- Defining equality for `ODE.largestStronglyInvariantSubset`. -/
theorem largestStronglyInvariantSubset_def (f : H → H) (A : Set H) :
    largestStronglyInvariantSubset f A =
      ⋃ (S : Set H) (_ : S ⊆ A ∧ IsStronglyInvariant f S), S := rfl

/-- Membership characterization for `ODE.largestStronglyInvariantSubset`. -/
@[simp, grind =]
theorem mem_largestStronglyInvariantSubset_iff {f : H → H} {A : Set H} {x : H} :
    x ∈ largestStronglyInvariantSubset f A ↔
      ∃ S : Set H, S ⊆ A ∧ IsStronglyInvariant f S ∧ x ∈ S := by
  simp [largestStronglyInvariantSubset_def, and_assoc]

/-- The largest strongly positively invariant subset of `A` is contained in `A`. -/
theorem largestStronglyInvariantSubset_subset (f : H → H) (A : Set H) :
    largestStronglyInvariantSubset f A ⊆ A :=
  iUnion₂_subset fun _ hS ↦ hS.1

/-- `ODE.largestStronglyInvariantSubset f A` is itself strongly positively invariant under `f`. -/
theorem isStronglyInvariant_largestStronglyInvariantSubset (f : H → H) (A : Set H) :
    IsStronglyInvariant f (largestStronglyInvariantSubset f A) := by
  intro x₀ hx₀ x hx hx0 t ht
  rw [mem_largestStronglyInvariantSubset_iff] at hx₀ ⊢
  obtain ⟨S, hSA, hS_inv, hx₀S⟩ := hx₀
  exact ⟨S, hSA, hS_inv, hS_inv x₀ hx₀S x hx hx0 t ht⟩

/-- Every strongly positively invariant subset `S ⊆ A` is contained in
`ODE.largestStronglyInvariantSubset f A`. -/
theorem subset_largestStronglyInvariantSubset_of_isStronglyInvariant {f : H → H} {S A : Set H}
    (hSA : S ⊆ A) (hS : IsStronglyInvariant f S) :
    S ⊆ largestStronglyInvariantSubset f A :=
  fun _ hx ↦ mem_largestStronglyInvariantSubset_iff.mpr ⟨S, hSA, hS, hx⟩

/-- Monotonicity of `ODE.largestStronglyInvariantSubset` with respect to set inclusion. -/
theorem largestStronglyInvariantSubset_mono {f : H → H} {A B : Set H} (hAB : A ⊆ B) :
    largestStronglyInvariantSubset f A ⊆ largestStronglyInvariantSubset f B :=
  subset_largestStronglyInvariantSubset_of_isStronglyInvariant
    ((largestStronglyInvariantSubset_subset f A).trans hAB)
    (isStronglyInvariant_largestStronglyInvariantSubset f A)

end StronglyInvariant

/-! ## 3. Cortés Nonsmooth LaSalle Invariance Principle -/

section NonsmoothLaSalle

private lemma zero_mem_clarkeLieDeriv_of_const_along_sol
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} {V : H → ℝ} {y₀ : H}
    (hV_lip : VariationalAnalysis.IsLocallyLipschitzAt V y₀)
    (hV_reg : VariationalAnalysis.IsClarkeRegularAt V y₀) {y : ℝ → H}
    (hy : IsGlobalAutoODESol f y) (hy0 : y 0 = y₀) (hconst : ∀ t ≥ 0, V (y t) = V y₀) :
    (0 : ℝ) ∈ clarkeLieDeriv f V y₀ := by
  have ⟨K, hK_with⟩ := hV_lip
  obtain ⟨_, U, hU, hlip⟩ := id hK_with
  have hIci_diff : (Set.Ici (0 : ℝ) \ {(0 : ℝ)}) = Set.Ioi (0 : ℝ) := by
    ext u; exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2), fun h ↦ ⟨h.le, h.ne'⟩⟩
  have hslope_y :
      Tendsto (fun h : ℝ ↦ h⁻¹ • (y (0 + h) - y 0)) (𝓝[>] (0 : ℝ)) (𝓝 (f y₀)) := by
    have ht := hasDerivWithinAt_iff_tendsto_slope.mp (hy0 ▸ hy.hasDerivWithinAt le_rfl)
    rw [hIci_diff] at ht; exact ht.congr fun h ↦ by simp [slope_def_module, zero_add]
  have hy_cont : Tendsto (fun h : ℝ ↦ y (0 + h)) (𝓝[>] (0 : ℝ)) (𝓝 y₀) := by
    have hadd : Tendsto (fun h : ℝ ↦ y 0 + h • (h⁻¹ • (y (0 + h) - y 0)))
        (𝓝[>] (0 : ℝ)) (𝓝 (y 0 + (0 : ℝ) • f y₀)) :=
      tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).smul hslope_y)
    rw [zero_smul, add_zero, hy0] at hadd
    refine hadd.congr' (eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦ ?_)
    rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul, add_sub_cancel]
  have hv_cont : Tendsto (fun h : ℝ ↦ y₀ + h • f y₀) (𝓝[>] (0 : ℝ)) (𝓝 y₀) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).trans (by simp)
  have hdiff : Tendsto (fun h : ℝ ↦
      (V (y (0 + h)) - V y₀) / h - (V (y₀ + h • f y₀) - V y₀) / h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
        simpa only [sub_self, norm_zero, mul_zero] using
          (hslope_y.sub (tendsto_const_nhds (x := f y₀))).norm.const_mul K))
    filter_upwards [hy_cont.eventually hU, hv_cont.eventually hU,
      self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with h hyU hvU (hh : 0 < h)
    rw [Real.norm_eq_abs,
      show (V (y (0 + h)) - V y₀) / h - (V (y₀ + h • f y₀) - V y₀) / h =
        (V (y (0 + h)) - V (y₀ + h • f y₀)) / h by ring,
      abs_div, abs_of_pos hh, div_le_iff₀ hh]
    calc |V (y (0 + h)) - V (y₀ + h • f y₀)|
        ≤ K * ‖y (0 + h) - (y₀ + h • f y₀)‖ := hlip _ hyU _ hvU
      _ = K * ‖h⁻¹ • (y (0 + h) - y 0) - f y₀‖ * h := by
          have heq : y (0 + h) - (y₀ + h • f y₀) = h • (h⁻¹ • (y (0 + h) - y 0) - f y₀) := by
            rw [smul_sub, smul_inv_smul₀ hh.ne', hy0]; abel
          rw [heq, norm_smul, Real.norm_of_nonneg hh.le]; ring
  have hslope_V : Tendsto (fun h : ℝ ↦ (V (y (0 + h)) - V y₀) / h) (𝓝[>] (0 : ℝ))
      (𝓝 (VariationalAnalysis.clarkeDirDeriv V y₀ (f y₀)).toReal) := by
    simpa using hdiff.add
      ((VariationalAnalysis.isClarkeRegularAt_iff_hasRightDirDerivAt hV_lip).mp hV_reg (f y₀))
  have hslope_zero :
      Tendsto (fun h : ℝ ↦ (V (y (0 + h)) - V y₀) / h) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦ by
      dsimp only; rw [zero_add, hconst h hh.le, sub_self, zero_div])
  have hdir0 := tendsto_nhds_unique hslope_V hslope_zero
  obtain ⟨g, hg, hinner⟩ := hK_with.exists_mem_clarkeGradSubdiff_inner_eq (f y₀)
  exact ⟨g, hg, by have h := congrArg EReal.toReal hinner; rwa [EReal.toReal_coe, hdir0] at h⟩

private lemma antitoneOn_comp_of_clarkeLieDeriv_nonpos
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} (hf : Continuous f)
    {V : H → ℝ} (hV_lip : ∀ x, VariationalAnalysis.IsLocallyLipschitzAt V x)
    {S : Set H} (hV_dec : ∀ x ∈ S, ∀ a ∈ clarkeLieDeriv f V x, a ≤ 0)
    {x : ℝ → H} (hx : IsGlobalAutoODESol f x) (hxS : ∀ t ≥ 0, x t ∈ S) :
    AntitoneOn (V ∘ x) (Ici 0) := by
  obtain ⟨hAC, hae⟩ := ae_hasDerivAt_mem_clarkeLieDeriv_of_locallyLipschitz hf hx hV_lip
  intro a ha b _ hab
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact le_rfl
  have ha0 : 0 ≤ a := mem_Ici.mp ha
  have hb_pos : 0 < b := lt_of_le_of_lt ha0 hab_lt
  obtain ⟨v, hv, hrep⟩ := hAC b hb_pos
  have hae_nonpos : ∀ᵐ t ∂(volume.restrict (Icc a b)), v t ≤ 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ha0)
        (IsAbsolutelyContinuousOn.ae_hasDerivAt hb_pos.le hv hrep),
      ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ha0.trans (mem_Icc.mp ht).1) hae,
      ae_restrict_mem measurableSet_Icc] with t hvt ⟨dV, hdV, hdV_mem⟩ ht_mem
    rw [← hdV.unique hvt]
    exact hV_dec (x t) (hxS t (ha0.trans (mem_Icc.mp ht_mem).1)) dV hdV_mem
  have hv_int_0a : IntervalIntegrable v volume 0 a :=
    hv.mono_set (by rw [uIcc_of_le ha0, uIcc_of_le hb_pos.le]; exact Icc_subset_Icc_right hab)
  have hv_int_ab : IntervalIntegrable v volume a b :=
    hv.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hb_pos.le]; exact Icc_subset_Icc_left ha0)
  have hint_le := intervalIntegral.integral_mono_ae_restrict hab hv_int_ab
    intervalIntegrable_const hae_nonpos
  have hrep_a := hrep a ⟨ha0, hab⟩; have hrep_b := hrep b ⟨hb_pos.le, le_rfl⟩
  dsimp only [Function.comp_apply] at hrep_a hrep_b ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals hv_int_0a hv_int_ab] at hrep_b
  rw [intervalIntegral.integral_zero] at hint_le; linarith

private lemma glue_Icc_Ici_globalAutoODESol
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → H} (hf : Continuous f) {T : ℝ} (hT : 0 < T)
    {γ : ℝ → H} (hγ_cont : Continuous γ)
    (hγ_rep : ∀ s ∈ Icc (0 : ℝ) T, γ s = γ 0 + ∫ u in (0 : ℝ)..s, f (γ u))
    {z : ℝ → H} (hz : IsGlobalAutoODESol f z) (hmatch : z 0 = γ T) :
    ∃ y_tilde : ℝ → H, IsGlobalAutoODESol f y_tilde ∧ y_tilde 0 = γ 0 ∧
      ∀ s ∈ Icc (0 : ℝ) T, y_tilde s = γ s := by
  let y_tilde : ℝ → H := fun s ↦ if s ≤ T then γ s else z (s - T)
  have hy_tilde_Icc : ∀ s ∈ Icc (0 : ℝ) T, y_tilde s = γ s := fun s hs ↦ by
    dsimp only [y_tilde]; split_ifs with h
    · rfl
    · exact absurd (mem_Icc.mp hs).2 h
  have hy_tilde_Ici : ∀ s ≥ T, y_tilde s = z (s - T) := fun s hs ↦ by
    dsimp only [y_tilde]; split_ifs with h
    · obtain rfl := le_antisymm h hs
      rw [sub_self, hmatch]
    · rfl
  have hy_tilde_cont : ContinuousOn y_tilde (Ici 0) := by
    have hunion : Ici (0 : ℝ) = Icc (0 : ℝ) T ∪ Ici T := by
      ext s; simp only [mem_Ici, mem_union, mem_Icc]
      exact ⟨fun hs ↦ (le_total s T).imp (fun h ↦ ⟨hs, h⟩) id, fun h ↦ h.elim And.left hT.le.trans⟩
    rw [hunion]
    exact ContinuousOn.union_of_isClosed (hγ_cont.continuousOn.congr hy_tilde_Icc)
      ((hz.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
        fun s hs ↦ mem_Ici.mpr (sub_nonneg.mpr (mem_Ici.mp hs))).congr hy_tilde_Ici)
      isClosed_Icc isClosed_Ici
  have hfg_cont : Continuous (fun u ↦ f (γ u)) := hf.comp hγ_cont
  have hFTC : ∀ s : ℝ,
      HasDerivAt (fun r ↦ γ 0 + ∫ u in (0 : ℝ)..r, f (γ u)) (f (γ s)) s := fun s ↦ by
    convert (hasDerivAt_const s (γ 0)).add (intervalIntegral.integral_hasDerivAt_right
      (hfg_cont.intervalIntegrable 0 s) hfg_cont.stronglyMeasurable.stronglyMeasurableAtFilter
      hfg_cont.continuousAt) using 1
    simp
  have hy_tilde_deriv : ∀ s ≥ 0, HasDerivWithinAt y_tilde (f (y_tilde s)) (Ici 0) s :=
    fun s hs ↦ by
      rcases lt_trichotomy s T with hs_lt | hs_eq | hs_gt
      · have hmem : Icc (0 : ℝ) T ∈ 𝓝[Ici (0 : ℝ)] s := by
          rw [← Ici_inter_Iic]; exact inter_mem_nhdsWithin _ (Iic_mem_nhds hs_lt)
        have hs_Icc : s ∈ Icc (0 : ℝ) T := ⟨hs, hs_lt.le⟩
        rw [hy_tilde_Icc s hs_Icc]
        exact (hFTC s).hasDerivWithinAt.congr_of_eventuallyEq
          (eventually_of_mem hmem fun r hr ↦ (hy_tilde_Icc r hr).trans (hγ_rep r hr))
          ((hy_tilde_Icc s hs_Icc).trans (hγ_rep s hs_Icc))
      · subst hs_eq
        have hT_Icc : s ∈ Icc (0 : ℝ) s := ⟨hT.le, le_rfl⟩
        have hleft : HasDerivWithinAt y_tilde (f (γ s)) (Iic s) s := by
          have hmem : Icc (0 : ℝ) s ∈ 𝓝[Iic s] s := by
            rw [← Ici_inter_Iic]
            exact inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds hT)) self_mem_nhdsWithin
          exact (hFTC s).hasDerivWithinAt.congr_of_eventuallyEq
            (eventually_of_mem hmem fun r hr ↦ (hy_tilde_Icc r hr).trans (hγ_rep r hr))
            ((hy_tilde_Icc s hT_Icc).trans (hγ_rep s hT_Icc))
        have hright : HasDerivWithinAt y_tilde (f (γ s)) (Ici s) s := by
          have hmaps : MapsTo (fun r : ℝ ↦ r - s) (Ici s) (Ici 0) :=
            fun r hr ↦ mem_Ici.mpr (sub_nonneg.mpr (mem_Ici.mp hr))
          have h0 : HasDerivWithinAt z (f (z 0)) (Ici 0) (s - s) := by
            simpa only [sub_self] using hz.hasDerivWithinAt le_rfl
          have hcomp : HasDerivWithinAt (fun r ↦ z (r - s)) (f (z 0)) (Ici s) s := by
            simpa only [Function.comp_def, one_smul] using
              HasDerivWithinAt.scomp (h := fun r : ℝ ↦ r - s) s h0
                ((hasDerivAt_id' s).sub_const s).hasDerivWithinAt hmaps
          rw [hmatch] at hcomp; exact hcomp.congr hy_tilde_Ici (hy_tilde_Ici s le_rfl)
        have hunion := hleft.union hright
        rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
        rw [hy_tilde_Icc s hT_Icc]; exact hunion.hasDerivWithinAt
      · have hcomp : HasDerivAt (fun r ↦ z (r - T)) (f (z (s - T))) s := by
          simpa only [Function.comp_def, one_smul] using
            (hz.hasDerivAt_of_pos (sub_pos.mpr hs_gt)).scomp s ((hasDerivAt_id' s).sub_const T)
        rw [hy_tilde_Ici s hs_gt.le]
        exact (hcomp.congr_of_eventuallyEq
          (eventually_of_mem (Ici_mem_nhds hs_gt) fun r hr ↦
            hy_tilde_Ici r (mem_Ici.mp hr))).hasDerivWithinAt
  exact ⟨y_tilde, ⟨hy_tilde_cont, hy_tilde_deriv⟩,
    hy_tilde_Icc 0 ⟨le_rfl, hT.le⟩, hy_tilde_Icc⟩

private def seqOmegaLimit {H : Type*} [TopologicalSpace H] (x : ℝ → H) : Set H :=
  {y : H | ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (x ∘ t) atTop (𝓝 y)}

private lemma seqOmegaLimit_nonempty {H : Type*} [MetricSpace H]
    {S : Set H} (hS_comp : IsCompact S) {x : ℝ → H} (hxS : ∀ t ≥ 0, x t ∈ S) :
    (seqOmegaLimit x).Nonempty := by
  obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ :=
    hS_comp.isSeqCompact fun k : ℕ ↦ hxS (k : ℝ) (Nat.cast_nonneg k)
  exact ⟨y, fun k ↦ (φ k : ℝ), tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop, hφ_lim⟩

private lemma seqOmegaLimit_subset {H : Type*} [MetricSpace H]
    {S : Set H} (hS_comp : IsCompact S) {x : ℝ → H} (hxS : ∀ t ≥ 0, x t ∈ S) :
    seqOmegaLimit x ⊆ S := by
  rintro y ⟨t_seq, ht_top, hx_lim⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht_top.eventually (eventually_ge_atTop (0 : ℝ)))
  exact hS_comp.isClosed.mem_of_tendsto (hx_lim.comp (tendsto_add_atTop_nat N))
    (Eventually.of_forall fun k ↦ hxS _ (hN (k + N) (Nat.le_add_left N k)))

private lemma tendsto_infDist_seqOmegaLimit_zero {H : Type*} [MetricSpace H]
    {S : Set H} (hS_comp : IsCompact S) {x : ℝ → H} (hxS : ∀ t ≥ 0, x t ∈ S) :
    Tendsto (fun t ↦ Metric.infDist (x t) (seqOmegaLimit x)) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hcontra⟩ := hnot
  have hex : ∀ k : ℕ, ∃ t ≥ (k : ℝ), ε ≤ Metric.infDist (x t) (seqOmegaLimit x) := fun k ↦ by
    obtain ⟨t, hkt, ht_dist⟩ := hcontra (k : ℝ)
    exact ⟨t, hkt, by rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at ht_dist⟩
  choose t_seq ht_ge ht_inf using hex
  have ht_top : Tendsto t_seq atTop atTop :=
    tendsto_atTop_mono ht_ge tendsto_natCast_atTop_atTop
  obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ :=
    hS_comp.isSeqCompact fun k ↦ hxS (t_seq k) ((Nat.cast_nonneg k).trans (ht_ge k))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim ε hε
  have hdist : dist (x (t_seq (φ N))) y < ε := hN N le_rfl
  have hinf := Metric.infDist_le_dist_of_mem (x := x (t_seq (φ N)))
    (show y ∈ seqOmegaLimit x from ⟨t_seq ∘ φ, ht_top.comp hφ_mono.tendsto_atTop, hφ_lim⟩)
  linarith [ht_inf (φ N)]

private lemma isStronglyInvariant_seqOmegaLimit
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} (hf : Continuous f)
    (huniq : ∀ x₀ : H, (∃ x : ℝ → H, IsGlobalAutoODESol f x ∧ x 0 = x₀) ∧
      ∀ x₁ x₂ : ℝ → H, IsGlobalAutoODESol f x₁ → x₁ 0 = x₀ →
        IsGlobalAutoODESol f x₂ → x₂ 0 = x₀ → Set.EqOn x₁ x₂ (Set.Ici 0))
    {S : Set H} (hS_comp : IsCompact S) (hS_inv : IsStronglyInvariant f S)
    {x : ℝ → H} (hx : IsGlobalAutoODESol f x) (hx0 : x 0 ∈ S) :
    IsStronglyInvariant f (seqOmegaLimit x) := by
  have hxS : ∀ t ≥ 0, x t ∈ S := fun t ht ↦ hS_inv (x 0) hx0 x hx rfl t ht
  intro y₀ hy₀_mem y hy hy0 t ht
  obtain ⟨t_raw, ht_raw_top, hx_raw_lim⟩ := hy₀_mem
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht_raw_top.eventually (eventually_ge_atTop (0 : ℝ)))
  let t_seq : ℕ → ℝ := fun k ↦ t_raw (k + N)
  have ht_nn : ∀ k, 0 ≤ t_seq k := fun k ↦ hN (k + N) (Nat.le_add_left N k)
  have ht_top : Tendsto t_seq atTop atTop := ht_raw_top.comp (tendsto_add_atTop_nat N)
  have hx_lim : Tendsto (x ∘ t_seq) atTop (𝓝 y₀) := hx_raw_lim.comp (tendsto_add_atTop_nat N)
  let T : ℝ := max t 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  have ht_Icc : t ∈ Icc (0 : ℝ) T := ⟨ht, le_max_left t 1⟩
  obtain ⟨M₀, hM₀⟩ := hS_comp.exists_bound_of_continuousOn hf.continuousOn
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  let Mnn : ℝ≥0 := ⟨M, hM_nn⟩
  let γ_seq : ℕ → C(Icc (0 : ℝ) T, H) := fun k ↦
    { toFun := fun s ↦ x (t_seq k + s.val)
      continuous_toFun := hx.continuousOn.comp_continuous
        (continuous_const.add continuous_subtypeVal)
        fun s ↦ mem_Ici.mpr (add_nonneg (ht_nn k) (mem_Icc.mp s.property).1) }
  have hγ_mem : ∀ k (s : Icc (0 : ℝ) T), γ_seq k s ∈ S :=
    fun k s ↦ hxS (t_seq k + s.val) (add_nonneg (ht_nn k) (mem_Icc.mp s.property).1)
  have hγ_lip : ∀ k, LipschitzWith Mnn (γ_seq k) := fun k ↦ by
    have hx_shift : IsGlobalAutoODESol f (fun u ↦ x (u + t_seq k)) := hx.shift (ht_nn k)
    have hdist : ∀ s₁ s₂ : Icc (0 : ℝ) T, s₁ ≤ s₂ →
        dist (γ_seq k s₁) (γ_seq k s₂) ≤ (Mnn : ℝ) * dist s₁ s₂ := fun s₁ s₂ hs₁₂ ↦ by
      have hs_le : (s₁ : ℝ) ≤ (s₂ : ℝ) := Subtype.coe_le_coe.mpr hs₁₂
      have hs₁_mem := mem_Icc.mp s₁.property
      have hint : IntervalIntegrable (fun u ↦ f (x (u + t_seq k))) volume s₁.val s₂.val :=
        (hf.comp_continuousOn (hx_shift.continuousOn.mono fun _ hu ↦
          mem_Ici.mpr (hs₁_mem.1.trans (mem_Icc.mp (uIcc_of_le hs_le ▸ hu)).1))).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs_le
        (hx_shift.continuousOn.mono (fun _ hu ↦ mem_Ici.mpr (hs₁_mem.1.trans (mem_Icc.mp hu).1)))
        (fun u hu ↦ hx_shift.hasDerivAt_of_pos (hs₁_mem.1.trans_lt (mem_Ioo.mp hu).1)) hint
      simp only [γ_seq, ContinuousMap.coe_mk, add_comm (t_seq k)]
      rw [dist_comm, dist_eq_norm, ← hftc, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
      rw [uIoc_of_le hs_le] at hu
      exact (hM₀ _ (hxS _ (add_nonneg (hs₁_mem.1.trans (mem_Ioc.mp hu).1.le)
        (ht_nn k)))).trans (le_max_left M₀ 0)
    rw [lipschitzWith_iff_dist_le_mul]
    intro s₁ s₂
    rcases le_total s₁ s₂ with h12 | h21
    · exact hdist s₁ s₂ h12
    · rw [dist_comm (γ_seq k s₁), dist_comm s₁ s₂]; exact hdist s₂ s₁ h21
  have hequi : Equicontinuous (fun k ↦ ⇑(γ_seq k)) :=
    (Metric.uniformEquicontinuous_iff.mpr fun ε hε ↦
      ⟨ε / (M + 1), div_pos hε (by positivity), fun s' s hs' k ↦
        (hγ_lip k).dist_le_mul s' s |>.trans_lt (by
          calc (Mnn : ℝ) * dist s' s ≤ M * (ε / (M + 1)) :=
              mul_le_mul_of_nonneg_left hs'.le hM_nn
            _ < (M + 1) * (ε / (M + 1)) := by nlinarith [div_pos hε (by positivity : 0 < M + 1)]
            _ = ε := mul_div_cancel₀ _ (by positivity))⟩).equicontinuous
  have hcomp_range : IsCompact (closure (range γ_seq)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi
      fun s ↦ ⟨S, hS_comp, fun k ↦ hγ_mem k s⟩
  obtain ⟨γ, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp_range.isSeqCompact (fun k ↦ subset_closure (mem_range_self k))
  have hφ_unif : TendstoUniformly (fun k (s : Icc (0 : ℝ) T) ↦ γ_seq (φ k) s) γ atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mp hφ_lim
  let s₀ : Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT_pos.le⟩⟩
  have hγ_zero : γ s₀ = y₀ := tendsto_nhds_unique
    ((hφ_unif.tendsto_at s₀).congr fun k ↦ by simp [γ_seq, s₀])
    (hx_lim.comp hφ_mono.tendsto_atTop)
  have hγ_mem_S : ∀ s : Icc (0 : ℝ) T, γ s ∈ S := fun s ↦
    hS_comp.isClosed.mem_of_tendsto (hφ_unif.tendsto_at s)
      (Eventually.of_forall fun k ↦ hγ_mem (φ k) s)
  let γ_ext : ℝ → H := fun s ↦ γ (projIcc 0 T hT_pos.le s)
  have hγ_ext_cont : Continuous γ_ext := γ.continuous.comp continuous_projIcc
  have hγ_ext_eq : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T), γ_ext s = γ ⟨s, hs⟩ := fun s hs ↦ by
    simp only [γ_ext, projIcc_of_mem hT_pos.le hs]
  have hγ_ext_zero : γ_ext 0 = y₀ := (hγ_ext_eq 0 ⟨le_rfl, hT_pos.le⟩).trans hγ_zero
  have hγ_ext_rep : ∀ s ∈ Icc (0 : ℝ) T, γ_ext s = γ_ext 0 + ∫ u in (0 : ℝ)..s, f (γ_ext u) := by
    intro s hs; rw [hγ_ext_zero]
    have hs_mem := mem_Icc.mp hs
    have hstep_rep : ∀ k : ℕ, γ_seq (φ k) ⟨s, hs⟩ =
        x (t_seq (φ k)) + ∫ u in (0 : ℝ)..s, f (γ_seq (φ k) (projIcc 0 T hT_pos.le u)) :=
      fun k ↦ by
        have hx_shift : IsGlobalAutoODESol f (fun u ↦ x (u + t_seq (φ k))) := hx.shift (ht_nn (φ k))
        have hint : IntervalIntegrable (fun u ↦ f (x (u + t_seq (φ k)))) volume 0 s :=
          (hf.comp_continuousOn (hx_shift.continuousOn.mono fun _ hu ↦
            mem_Ici.mpr (mem_Icc.mp (uIcc_of_le hs_mem.1 ▸ hu)).1)).intervalIntegrable
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs_mem.1
          (hx_shift.continuousOn.mono fun _ hu ↦ mem_Ici.mpr (mem_Icc.mp hu).1)
          (fun u hu ↦ hx_shift.hasDerivAt_of_pos (mem_Ioo.mp hu).1) hint
        have hint_eq : ∫ u in (0 : ℝ)..s, f (x (u + t_seq (φ k))) =
            ∫ u in (0 : ℝ)..s, f (γ_seq (φ k) (projIcc 0 T hT_pos.le u)) :=
          intervalIntegral.integral_congr fun u hu ↦ by
            have hu' := mem_Icc.mp (uIcc_of_le hs_mem.1 ▸ hu)
            have hu_Icc : u ∈ Icc (0 : ℝ) T := ⟨hu'.1, hu'.2.trans hs_mem.2⟩
            simp only [γ_seq, ContinuousMap.coe_mk, projIcc_of_mem hT_pos.le hu_Icc,
              add_comm (t_seq (φ k))]
        rw [← hint_eq, hftc]
        simp only [γ_seq, ContinuousMap.coe_mk, zero_add, add_comm (t_seq (φ k)), add_sub_cancel]
    have hint_lim : Tendsto
        (fun k ↦ ∫ u in (0 : ℝ)..s, f (γ_seq (φ k) (projIcc 0 T hT_pos.le u)))
        atTop (𝓝 (∫ u in (0 : ℝ)..s, f (γ_ext u))) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp
        (hS_comp.uniformContinuousOn_of_continuous hf.continuousOn)
        (ε / (2 * T)) (div_pos hε (by positivity))
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hφ_unif δ hδ)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hint1 : IntervalIntegrable
          (fun u ↦ f (γ_seq (φ k) (projIcc 0 T hT_pos.le u))) volume 0 s :=
        (hf.comp ((γ_seq (φ k)).continuous.comp continuous_projIcc)).continuousOn.intervalIntegrable
      have hint2 : IntervalIntegrable (fun u ↦ f (γ_ext u)) volume 0 s :=
        (hf.comp hγ_ext_cont).continuousOn.intervalIntegrable
      rw [dist_eq_norm, ← intervalIntegral.integral_sub hint1 hint2]
      have hnorm_le : ‖∫ u in (0 : ℝ)..s,
          (f (γ_seq (φ k) (projIcc 0 T hT_pos.le u)) - f (γ_ext u))‖ ≤
          (ε / (2 * T)) * |s - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ by
          rw [← dist_eq_norm]
          exact (huc_δ _ (hγ_mem (φ k) _) _ (hγ_mem_S _)
            (by rw [dist_comm]; exact hN k hk _)).le
      have habs : |s - 0| ≤ T := by
        rw [sub_zero, abs_of_nonneg hs_mem.1]; exact hs_mem.2
      calc ‖∫ u in (0 : ℝ)..s,
            (f (γ_seq (φ k) (projIcc 0 T hT_pos.le u)) - f (γ_ext u))‖
          ≤ (ε / (2 * T)) * |s - 0| := hnorm_le
        _ ≤ (ε / (2 * T)) * T := mul_le_mul_of_nonneg_left habs (by positivity)
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
    rw [hγ_ext_eq s hs]
    exact tendsto_nhds_unique (hφ_unif.tendsto_at ⟨s, hs⟩)
      (((hx_lim.comp hφ_mono.tendsto_atTop).add hint_lim).congr fun k ↦ (hstep_rep k).symm)
  obtain ⟨z, hz, hz0⟩ := (huniq (γ_ext T)).1
  obtain ⟨y_tilde, hy_tilde, hy_tilde0, hy_tilde_eq⟩ :=
    glue_Icc_Ici_globalAutoODESol hf hT_pos hγ_ext_cont hγ_ext_rep hz hz0
  have heqOn := (huniq y₀).2 y_tilde y hy_tilde (hy_tilde0.trans hγ_ext_zero) hy hy0
  refine ⟨fun k ↦ t_seq (φ k) + t,
    tendsto_atTop_add_const_right atTop t (ht_top.comp hφ_mono.tendsto_atTop), ?_⟩
  rw [(heqOn (mem_Ici.mpr ht)).symm.trans ((hy_tilde_eq t ht_Icc).trans (hγ_ext_eq t ht_Icc))]
  exact hφ_unif.tendsto_at ⟨t, ht_Icc⟩

private lemma seqOmegaLimit_subset_largestStronglyInvariantSubset
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} (hf : Continuous f)
    (huniq : ∀ x₀ : H, (∃ x : ℝ → H, IsGlobalAutoODESol f x ∧ x 0 = x₀) ∧
      ∀ x₁ x₂ : ℝ → H, IsGlobalAutoODESol f x₁ → x₁ 0 = x₀ →
        IsGlobalAutoODESol f x₂ → x₂ 0 = x₀ → Set.EqOn x₁ x₂ (Set.Ici 0))
    {V : H → ℝ} (hV_lip : ∀ x, VariationalAnalysis.IsLocallyLipschitzAt V x)
    (hV_reg : ∀ y, VariationalAnalysis.IsClarkeRegularAt V y)
    {S : Set H} (hS_comp : IsCompact S) (hS_inv : IsStronglyInvariant f S)
    (hV_dec : ∀ x ∈ S, ∀ a ∈ clarkeLieDeriv f V x, a ≤ 0)
    {x : ℝ → H} (hx : IsGlobalAutoODESol f x) (hx0 : x 0 ∈ S) :
    let M : Set H := {y | (0 : ℝ) ∈ clarkeLieDeriv f V y}
    seqOmegaLimit x ⊆ largestStronglyInvariantSubset f (M ∩ S) := by
  intro M
  have hxS : ∀ t ≥ 0, x t ∈ S := fun t ht ↦ hS_inv (x 0) hx0 x hx rfl t ht
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun z ↦ (hV_lip z).continuousAt
  have hanti : AntitoneOn (V ∘ x) (Ici 0) :=
    antitoneOn_comp_of_clarkeLieDeriv_nonpos hf hV_lip hV_dec hx hxS
  obtain ⟨m, hm⟩ := hS_comp.exists_bound_of_continuousOn hV_cont.continuousOn
  have hbdd : BddBelow ((V ∘ x) '' Ici 0) := ⟨-m, by
    rintro _ ⟨t, ht, rfl⟩
    have habs := hm (x t) (hxS t (mem_Ici.mp ht)); rw [Real.norm_eq_abs, abs_le] at habs
    exact habs.1⟩
  let c : ℝ := sInf ((V ∘ x) '' Ici 0)
  have hc_lim : Tendsto (V ∘ x) atTop (𝓝 c) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        ha.trans_le (csInf_le hbdd ⟨t, mem_Ici.mpr ht, rfl⟩)
    · obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩ :=
        exists_lt_of_csInf_lt (s := (V ∘ x) '' Ici 0) ⟨V (x 0), ⟨0, mem_Ici.mpr le_rfl, rfl⟩⟩ hb
      exact (eventually_ge_atTop t₁).mono fun t ht ↦
        (hanti ht₁ (mem_Ici.mpr ((mem_Ici.mp ht₁).trans ht)) ht).trans_lt hlt
  have hΩ_const : ∀ y ∈ seqOmegaLimit x, V y = c := fun y hy ↦ by
    obtain ⟨t_seq, ht_top, hx_lim⟩ := hy
    exact tendsto_nhds_unique (hV_cont.continuousAt.tendsto.comp hx_lim) (hc_lim.comp ht_top)
  have hΩ_inv : IsStronglyInvariant f (seqOmegaLimit x) :=
    isStronglyInvariant_seqOmegaLimit hf huniq hS_comp hS_inv hx hx0
  have hΩ_sub_S : seqOmegaLimit x ⊆ S := seqOmegaLimit_subset hS_comp hxS
  have hΩ_sub_M : seqOmegaLimit x ⊆ M := fun y₀ hy₀ ↦ by
    obtain ⟨y, hy, hy0⟩ := (huniq y₀).1
    exact zero_mem_clarkeLieDeriv_of_const_along_sol (hV_lip y₀) (hV_reg y₀) hy hy0
      fun t ht ↦ (hΩ_const (y t) (hΩ_inv y₀ hy₀ y hy hy0 t ht)).trans (hΩ_const y₀ hy₀).symm
  exact subset_largestStronglyInvariantSubset_of_isStronglyInvariant
    (subset_inter hΩ_sub_M hΩ_sub_S) hΩ_inv

/-- **Cortés nonsmooth LaSalle invariance principle (compact invariant set form)**: for a continuous
vector field `f : H → H` with unique global forward solutions, a locally Lipschitz Clarke-regular
Lyapunov function `V : H → ℝ` whose Clarke Lie derivative is nonpositive on a compact strongly
positively invariant set `S`, and any global forward solution `x` starting in `S`, the distance from
`x t` to `ODE.largestStronglyInvariantSubset f ({y | 0 ∈ ODE.clarkeLieDeriv f V y} ∩ S)` converges
to `0` as `t → ∞`. -/
theorem tendsto_largestStronglyInvariantSubset_of_compact_invariant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} (hf : Continuous f)
    (huniq : ∀ x₀ : H, (∃ x : ℝ → H, IsGlobalAutoODESol f x ∧ x 0 = x₀) ∧
      ∀ x₁ x₂ : ℝ → H, IsGlobalAutoODESol f x₁ → x₁ 0 = x₀ →
        IsGlobalAutoODESol f x₂ → x₂ 0 = x₀ → Set.EqOn x₁ x₂ (Set.Ici 0))
    {V : H → ℝ} (hV_lip : ∀ x, VariationalAnalysis.IsLocallyLipschitzAt V x)
    (hV_reg : ∀ y, VariationalAnalysis.IsClarkeRegularAt V y)
    {S : Set H} (hS_comp : IsCompact S) (hS_inv : IsStronglyInvariant f S)
    (hV_dec : ∀ x ∈ S, ∀ a ∈ clarkeLieDeriv f V x, a ≤ 0)
    {x : ℝ → H} (hx : IsGlobalAutoODESol f x) (hx0 : x 0 ∈ S) :
    let M : Set H := {y | (0 : ℝ) ∈ clarkeLieDeriv f V y}
    Filter.Tendsto (fun t ↦ Metric.infDist (x t) (largestStronglyInvariantSubset f (M ∩ S)))
      Filter.atTop (nhds 0) := by
  intro M
  have hxS : ∀ t ≥ 0, x t ∈ S := fun t ht ↦ hS_inv (x 0) hx0 x hx rfl t ht
  have hΩ_sub := seqOmegaLimit_subset_largestStronglyInvariantSubset
    hf huniq hV_lip hV_reg hS_comp hS_inv hV_dec hx hx0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_infDist_seqOmegaLimit_zero hS_comp hxS)
    (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg)
    (Eventually.of_forall fun t ↦ Metric.infDist_le_infDist_of_subset hΩ_sub
      (seqOmegaLimit_nonempty hS_comp hxS))

/-- **Cortés nonsmooth LaSalle invariance principle (compact sublevel set form)**: for a continuous
vector field `f : H → H` with unique global forward solutions and a locally Lipschitz Clarke-regular
Lyapunov function `V : H → ℝ` with compact sublevel sets `{x | V x ≤ c}` (`c ≥ 0`) and everywhere
nonpositive Clarke Lie derivative along `f`, every global forward solution `x` converges in distance
to `ODE.largestStronglyInvariantSubset f {y | 0 ∈ ODE.clarkeLieDeriv f V y}` as `t → ∞`. -/
theorem tendsto_largestStronglyInvariantSubset_of_compact_sublevel
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} (hf : Continuous f)
    (huniq : ∀ x₀ : H, (∃ x : ℝ → H, IsGlobalAutoODESol f x ∧ x 0 = x₀) ∧
      ∀ x₁ x₂ : ℝ → H, IsGlobalAutoODESol f x₁ → x₁ 0 = x₀ →
        IsGlobalAutoODESol f x₂ → x₂ 0 = x₀ → Set.EqOn x₁ x₂ (Set.Ici 0))
    {V : H → ℝ} (hV_lip : ∀ x, VariationalAnalysis.IsLocallyLipschitzAt V x)
    (hV_reg : ∀ y, VariationalAnalysis.IsClarkeRegularAt V y)
    (hV_comp : ∀ c ≥ 0, IsCompact {x : H | V x ≤ c})
    (hV_dec : ∀ x, ∀ a ∈ clarkeLieDeriv f V x, a ≤ 0)
    {x : ℝ → H} (hx : IsGlobalAutoODESol f x) :
    let M : Set H := {y | (0 : ℝ) ∈ clarkeLieDeriv f V y}
    Filter.Tendsto (fun t ↦ Metric.infDist (x t) (largestStronglyInvariantSubset f M))
      Filter.atTop (nhds 0) := by
  intro M
  let S : Set H := {y : H | V y ≤ V (x 0)}
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun z ↦ (hV_lip z).continuousAt
  have hS_comp : IsCompact S :=
    (hV_comp (max 0 (V (x 0))) (le_max_left 0 _)).of_isClosed_subset
      (isClosed_Iic.preimage hV_cont)
      (fun _ (hy : V _ ≤ V (x 0)) ↦ show V _ ≤ max 0 (V (x 0)) from le_trans hy (le_max_right 0 _))
  have hS_inv : IsStronglyInvariant f S := fun y₀ hy₀ y hy hy0 t ht ↦ by
    have hanti := antitoneOn_comp_of_clarkeLieDeriv_nonpos hf hV_lip
      (S := univ) (fun z _ ↦ hV_dec z) hy (fun _ _ ↦ mem_univ _)
    have hle := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    dsimp only [Function.comp_apply] at hle
    rw [hy0] at hle; exact hle.trans hy₀
  have hxS : ∀ t ≥ 0, x t ∈ S :=
    fun t ht ↦ hS_inv (x 0) (show V (x 0) ≤ V (x 0) from le_rfl) x hx rfl t ht
  have hΩ_sub := seqOmegaLimit_subset_largestStronglyInvariantSubset
    hf huniq hV_lip hV_reg hS_comp hS_inv (fun z _ ↦ hV_dec z) hx
    (show V (x 0) ≤ V (x 0) from le_rfl)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_infDist_seqOmegaLimit_zero hS_comp hxS)
    (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg)
    (Eventually.of_forall fun t ↦ Metric.infDist_le_infDist_of_subset
      (hΩ_sub.trans (largestStronglyInvariantSubset_mono inter_subset_left))
      (seqOmegaLimit_nonempty hS_comp hxS))

end NonsmoothLaSalle

/-! ## 4. Upper-Right Dini Derivative Bridge and Finite/Fixed-Time Lyapunov Comparison -/

section DiniLyapunovComparison

/-- If `g : ℝ → ℝ` has right-hand derivative `g'` within `Set.Ici t` at `t`, then its extended-real
upper-right Dini derivative `Real.upperRightDini g t` equals `(g' : EReal)`. -/
theorem upperRightDini_eq_of_hasDerivWithinAt {g : ℝ → ℝ} {g' t : ℝ}
    (h : HasDerivWithinAt g g' (Set.Ici t) t) :
    Real.upperRightDini g t = (g' : EReal) :=
  (Real.hasDerivWithinAt_Ioi_iff_dini.mp (h.mono Ioi_subset_Ici_self)).1

/-- If `g : ℝ → ℝ` has two-sided derivative `g'` at `t`, then its extended-real upper-right Dini
derivative `Real.upperRightDini g t` equals `(g' : EReal)`. -/
theorem upperRightDini_eq_deriv_of_hasDerivAt {g : ℝ → ℝ} {g' t : ℝ}
    (h : HasDerivAt g g' t) :
    Real.upperRightDini g t = (g' : EReal) :=
  upperRightDini_eq_of_hasDerivWithinAt h.hasDerivWithinAt

private lemma ereal_le_of_forall_pos_coe_add {x : EReal} {b : ℝ}
    (h : ∀ ε > (0 : ℝ), x ≤ ((b + ε : ℝ) : EReal)) : x ≤ (b : EReal) := by
  rcases x with _ | _ | r
  · exact bot_le
  · exact absurd (h 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top (b + 1)))
  · exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦
      EReal.coe_le_coe_iff.mp (h ε hε))

private lemma upperRightDini_rpow_comp_le {φ : ℝ → ℝ} {M k s t u : ℝ}
    (hM : 0 < M) (hk : k ≠ 1) (hφ_cont : ContinuousOn φ (Icc s t))
    (hφ_pos : ∀ r ∈ Icc s t, 0 < φ r) (hu : u ∈ Ico s t)
    (hφ_dini : Real.upperRightDini φ u ≤ ((-(M * (φ u) ^ k) : ℝ) : EReal)) :
    Real.upperRightDini (fun r ↦ (φ r) ^ (1 - k) / (M * (1 - k))) u ≤ (-1 : EReal) := by
  let ψ : ℝ → ℝ := fun ξ ↦ ξ ^ (1 - k) / (M * (1 - k))
  let ψ' : ℝ → ℝ := fun ξ ↦ ξ ^ (-k) / M
  have h1k : 1 - k ≠ 0 := sub_ne_zero.mpr hk.symm
  have hψ_deriv : ∀ ξ : ℝ, 0 < ξ → HasDerivAt ψ (ψ' ξ) ξ := fun ξ hξ ↦
    ((Real.hasDerivAt_rpow_const (Or.inl hξ.ne')).div_const (M * (1 - k))).congr_deriv (by
      dsimp only [ψ']
      rw [show (1 - k) - 1 = -k by ring, mul_comm M (1 - k), ← div_div, mul_div_cancel_left₀ _ h1k])
  have hφu_pos : 0 < φ u := hφ_pos u (Ico_subset_Icc_self hu)
  let L : ℝ := ψ' (φ u); let B : ℝ := -(M * (φ u) ^ k)
  have hL_pos : 0 < L := div_pos (rpow_pos_of_pos hφu_pos _) hM
  have hB_neg : B < 0 := neg_neg_of_pos (mul_pos hM (rpow_pos_of_pos hφu_pos _))
  have hLB : L * B = -1 := by
    dsimp only [L, ψ', B]
    calc ((φ u) ^ (-k) / M) * -(M * (φ u) ^ k)
        = -(M / M) * ((φ u) ^ (-k) * (φ u) ^ k) := by ring
      _ = -1 := by rw [div_self hM.ne', ← Real.rpow_add hφu_pos, neg_add_cancel,
          Real.rpow_zero, mul_one]
  refine ereal_le_of_forall_pos_coe_add fun ε hε ↦ ?_
  let δ₁ : ℝ := min (L / 2) (ε / (2 * (-B)))
  let δ₂ : ℝ := min (-B / 2) (ε / (2 * L))
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hL_pos) (div_pos hε (by linarith))
  have hδ₂_pos : 0 < δ₂ := lt_min (half_pos (neg_pos.mpr hB_neg)) (div_pos hε (by linarith))
  have hL_sub_pos : 0 < L - δ₁ := by linarith [min_le_left (L / 2) (ε / (2 * (-B)))]
  have hB_add_neg : B + δ₂ < 0 := by linarith [min_le_left (-B / 2) (ε / (2 * L))]
  have hprod_le : (L - δ₁) * (B + δ₂) ≤ -1 + ε := by
    have hB_ne : (-B : ℝ) ≠ 0 := by linarith
    have h1 : L * δ₂ ≤ ε / 2 := by
      calc L * δ₂ ≤ L * (ε / (2 * L)) :=
            mul_le_mul_of_nonneg_left (min_le_right (-B / 2) (ε / (2 * L))) hL_pos.le
        _ = ε / 2 := by field_simp [hL_pos.ne']
    have h2 : δ₁ * (-B) ≤ ε / 2 := by
      calc δ₁ * (-B) ≤ (ε / (2 * (-B))) * (-B) :=
            mul_le_mul_of_nonneg_right (min_le_right (L / 2) (ε / (2 * (-B)))) (by linarith)
        _ = ε / 2 := by field_simp [hB_neg.ne]
    have h3 : 0 ≤ δ₁ * δ₂ := mul_nonneg hδ₁_pos.le hδ₂_pos.le
    nlinarith
  have hu_Ico := mem_Ico.mp hu
  have hφ_tend : Tendsto φ (𝓝[>] u) (𝓝 (φ u)) := by
    have hnhds : Ico u t ∈ 𝓝[>] u := by
      rw [← Ici_inter_Iio]
      exact inter_mem (mem_of_superset self_mem_nhdsWithin Ioi_subset_Ici_self)
        (nhdsWithin_le_nhds (Iio_mem_nhds hu_Ico.2))
    exact ((hφ_cont.mono fun r hr ↦
      mem_Icc.mpr ⟨hu_Ico.1.trans (mem_Ico.mp hr).1, (mem_Ico.mp hr).2.le⟩)
      u ⟨le_rfl, hu_Ico.2⟩).mono_left (nhdsWithin_le_of_mem hnhds)
  have hev_slope : ∀ᶠ y in 𝓝[>] u, slope φ u y < B + δ₂ :=
    (Filter.eventually_lt_of_limsup_lt (hφ_dini.trans_lt
      (EReal.coe_lt_coe_iff.mpr (by linarith)))).mono fun _ hy ↦ EReal.coe_lt_coe_iff.mp hy
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.continuousAt_iff.mp
    ((continuousAt_id.rpow_const (Or.inl hφu_pos.ne')).div_const M : ContinuousAt ψ' (φ u))
    δ₁ hδ₁_pos
  have hev_η : ∀ᶠ y in 𝓝[>] u, |φ y - φ u| < η :=
    (hφ_tend.eventually (Metric.ball_mem_nhds (φ u) hη_pos)).mono fun _ hy ↦ by
      rwa [Real.dist_eq] at hy
  have hev_Ioo : ∀ᶠ y in 𝓝[>] u, y ∈ Ioo u t := by
    rw [← Ioi_inter_Iio]
    exact inter_mem (self_mem_nhdsWithin (s := Ioi u)) (nhdsWithin_le_nhds (Iio_mem_nhds hu_Ico.2))
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hev_slope, hev_η, hev_Ioo] with y hy_slope hy_η hy_Ioo
  rw [EReal.coe_le_coe_iff]
  have hy_mem := mem_Ioo.mp hy_Ioo
  have hyu_pos : 0 < y - u := sub_pos.mpr hy_mem.1
  have hφy_lt : φ y < φ u := by
    rw [slope_def_field, div_lt_iff₀ hyu_pos] at hy_slope
    linarith [mul_neg_of_neg_of_pos hB_add_neg hyu_pos]
  have hφy_pos : 0 < φ y := hφ_pos y (mem_Icc.mpr ⟨hu_Ico.1.trans hy_mem.1.le, hy_mem.2.le⟩)
  obtain ⟨ξ, hξ_Ioo, hξ_slope⟩ := exists_hasDerivAt_eq_slope ψ ψ' hφy_lt
    (fun ξ hξ ↦ (hψ_deriv ξ (hφy_pos.trans_le (mem_Icc.mp hξ).1)).continuousAt.continuousWithinAt)
    (fun ξ hξ ↦ hψ_deriv ξ (hφy_pos.trans (mem_Ioo.mp hξ).1))
  have hξ_mem := mem_Ioo.mp hξ_Ioo
  have hξ_dist : |ξ - φ u| < η := by
    rw [abs_of_neg (sub_neg.mpr hξ_mem.2)]
    rw [abs_of_neg (sub_neg.mpr hφy_lt)] at hy_η
    linarith [hξ_mem.1]
  have hψ'ξ_gt : L - δ₁ < ψ' ξ := by
    have hdist := hη_ball (by simpa [Real.dist_eq] using hξ_dist)
    rw [Real.dist_eq] at hdist; dsimp only [id_eq] at hdist
    linarith [(abs_lt.mp hdist).1]
  have hslope_eq : slope (ψ ∘ φ) u y = ψ' ξ * slope φ u y := by
    have hne : φ u - φ y ≠ 0 := sub_ne_zero.mpr hφy_lt.ne'
    rw [hξ_slope]; simp only [Function.comp_apply, slope_def_field]; field_simp; ring
  change slope (ψ ∘ φ) u y ≤ -1 + ε
  rw [hslope_eq]
  calc ψ' ξ * slope φ u y
      ≤ (L - δ₁) * slope φ u y :=
        mul_le_mul_of_nonpos_right hψ'ξ_gt.le (hy_slope.le.trans hB_add_neg.le)
    _ ≤ (L - δ₁) * (B + δ₂) := mul_le_mul_of_nonneg_left hy_slope.le hL_sub_pos.le
    _ ≤ -1 + ε := hprod_le

private lemma scalar_dini_rpow_barrier {φ : ℝ → ℝ} {M k s t : ℝ} (hst : s ≤ t)
    (hM : 0 < M) (hk : k ≠ 1) (hφ_cont : ContinuousOn φ (Icc s t))
    (hφ_pos : ∀ r ∈ Icc s t, 0 < φ r)
    (hφ_dini : ∀ u ∈ Ico s t, Real.upperRightDini φ u ≤ ((-(M * (φ u) ^ k) : ℝ) : EReal)) :
    (φ t) ^ (1 - k) / (M * (1 - k)) ≤ (φ s) ^ (1 - k) / (M * (1 - k)) - (t - s) := by
  let g : ℝ → ℝ := fun r ↦ (φ r) ^ (1 - k) / (M * (1 - k)) + r
  have hg_cont : ContinuousOn g (Icc s t) :=
    ((hφ_cont.rpow_const fun r hr ↦ Or.inl (hφ_pos r hr).ne').div_const _).add continuousOn_id
  have hg_anti : AntitoneOn g (Icc s t) := by
    refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc s t) hg_cont
      (countable_singleton t) fun u ⟨hu_Icc, hut⟩ ↦ ?_
    have hu_Ico : u ∈ Ico s t := ⟨hu_Icc.1, lt_of_le_of_ne hu_Icc.2 hut⟩
    refine (Real.lowerRightDini_le_upperRightDini g u).trans ?_
    have hg_eq : g = fun r ↦ (fun w ↦ (φ w) ^ (1 - k) / (M * (1 - k))) r + (1 * r + 0) := by
      ext r; simp [g]
    rw [hg_eq, Real.upperRightDini_add_linear]
    have hle := upperRightDini_rpow_comp_le hM hk hφ_cont hφ_pos hu_Ico (hφ_dini u hu_Ico)
    have hzero : (-1 : EReal) + ((1 : ℝ) : EReal) = (0 : EReal) := by
      rw [← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
    calc Real.upperRightDini (fun w ↦ (φ w) ^ (1 - k) / (M * (1 - k))) u + ((1 : ℝ) : EReal)
        ≤ (-1 : EReal) + ((1 : ℝ) : EReal) := add_le_add hle le_rfl
      _ = 0 := hzero
  have hle := hg_anti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  dsimp only [g] at hle; linarith

private lemma scalar_dini_antitoneOn {φ : ℝ → ℝ} {a b : ℝ}
    (hφ_cont : ContinuousOn φ (Icc a b))
    (hφ_dini : ∀ u ∈ Ico a b, Real.upperRightDini φ u ≤ 0) :
    AntitoneOn φ (Icc a b) :=
  Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc a b) hφ_cont
    (countable_singleton b) fun u ⟨hu_Icc, hub⟩ ↦
      (Real.lowerRightDini_le_upperRightDini φ u).trans
        (hφ_dini u ⟨hu_Icc.1, lt_of_le_of_ne hu_Icc.2 hub⟩)

private lemma upperRightDini_le_neg_coe_of_add_nonpos {x : EReal} {r : ℝ}
    (h : x + (r : EReal) ≤ 0) : x ≤ ((-r : ℝ) : EReal) := by
  rw [← EReal.coe_zero, ← add_neg_cancel r, EReal.coe_add, add_comm] at h
  exact (EReal.addLECancellable_coe r).add_le_add_iff_left.mp h

/-- **Bhat–Bernstein nonsmooth finite-time Lyapunov stability theorem**: if `V : H → ℝ` is
continuous and positive definite on an open neighborhood `V_nbhd` of `0` in a finite-dimensional
real inner product space `H`, and every global forward solution `x` of `x' = f(x)` satisfies
`Real.upperRightDini (V ∘ x) t + ((c * (V (x t)) ^ α : ℝ) : EReal) ≤ 0` while `x t ∈ V_nbhd`
(`0 < c`, `0 < α < 1`), then there exists a positively invariant open neighborhood `U ⊆ V_nbhd` of
`0` on which `0` is Lyapunov stable and every trajectory starting in `U` reaches `0` within settling
time `T (x 0) ≤ (V (x 0)) ^ (1 - α) / (c * (1 - α))`. -/
theorem exists_settlingTime_of_upperRightDini_rpow
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} {V_nbhd : Set H} (hV_open : IsOpen V_nbhd) (h0_mem : (0 : H) ∈ V_nbhd)
    {V : H → ℝ} (hV_cont : ContinuousOn V V_nbhd) (hV0 : V 0 = 0)
    (hV_pos : ∀ z ∈ V_nbhd, z ≠ 0 → 0 < V z)
    {c α : ℝ} (hc : 0 < c) (_hα_pos : 0 < α) (hα_lt : α < 1)
    (hV_dini : ∀ x : ℝ → H, IsGlobalAutoODESol f x → ∀ t ≥ 0, x t ∈ V_nbhd →
      Real.upperRightDini (V ∘ x) t + ((c * (V (x t)) ^ α : ℝ) : EReal) ≤ 0) :
    ∃ U : Set H, IsOpen U ∧ (0 : H) ∈ U ∧ U ⊆ V_nbhd ∧
      IsGlobalLyapunovStable f 0 ∧
      ∃ T : H → ℝ, T 0 = 0 ∧ ContinuousAt T 0 ∧
        (∀ x₀ ∈ U, 0 ≤ T x₀ ∧ T x₀ ≤ (V x₀) ^ (1 - α) / (c * (1 - α))) ∧
        ∀ x : ℝ → H, IsGlobalAutoODESol f x → x 0 ∈ U →
          (∀ t ≥ 0, x t ∈ U) ∧ ∀ t ≥ T (x 0), x t = 0 := by
  have hV_nn : ∀ z ∈ V_nbhd, 0 ≤ V z := fun z hz ↦ by
    by_cases h0 : z = 0 <;> [exact (h0 ▸ hV0).ge; exact (hV_pos z hz h0).le]
  have hinv_ball : ∀ r > 0, Metric.closedBall (0 : H) r ⊆ V_nbhd →
      ∃ U_r : Set H, IsOpen U_r ∧ (0 : H) ∈ U_r ∧ U_r ⊆ Metric.ball (0 : H) (r / 2) ∧
        ∀ x : ℝ → H, IsGlobalAutoODESol f x → x 0 ∈ U_r →
          (∀ t ≥ 0, x t ∈ U_r) ∧ AntitoneOn (V ∘ x) (Ici 0) := by
    intro r hr hball_sub
    let K : Set H := Metric.closedBall (0 : H) r ∩ (Metric.ball (0 : H) (r / 2))ᶜ
    obtain ⟨m, hm_pos, hm_le⟩ : ∃ m > 0, ∀ z ∈ K, m ≤ V z := by
      by_cases hne : K.Nonempty
      · obtain ⟨w, hw, hmin⟩ := ((isCompact_closedBall (0 : H) r).inter_right
          Metric.isOpen_ball.isClosed_compl).exists_isMinOn hne
          (hV_cont.mono (inter_subset_left.trans hball_sub))
        exact ⟨V w, hV_pos w (hball_sub hw.1) fun h0 ↦
          hw.2 (h0 ▸ Metric.mem_ball_self (half_pos hr)), fun z hz ↦ hmin hz⟩
      · rw [not_nonempty_iff_eq_empty] at hne; exact ⟨1, zero_lt_one, fun z hz ↦ (hne ▸ hz).elim⟩
    let U_r : Set H := Metric.ball (0 : H) (r / 2) ∩ {z : H | V z < m}
    have hball2_sub : Metric.ball (0 : H) (r / 2) ⊆ Metric.closedBall (0 : H) r :=
      Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (half_le_self hr.le))
    have hU_open : IsOpen U_r := by
      rw [Metric.isOpen_iff]; intro z hz
      rcases hz with ⟨hz1, hz2⟩
      have hz2' : V z < m := mem_ofPred_eq.mp hz2
      have hV_at : ContinuousAt V z := hV_cont.continuousAt
        (mem_of_superset (Metric.isOpen_ball.mem_nhds hz1) (hball2_sub.trans hball_sub))
      obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz1
      obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp hV_at (m - V z) (sub_pos.mpr hz2')
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw ↦
        ⟨hb₁ (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _))),
          mem_ofPred_eq.mpr ?_⟩⟩
      have hd := hb₂ (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).2]
    refine ⟨U_r, hU_open, ⟨Metric.mem_ball_self (half_pos hr), show V 0 < m by rwa [hV0]⟩,
      inter_subset_left, fun x hx hx0 ↦ ?_⟩
    rcases hx0 with ⟨hx0_ball, hx0_lt⟩
    have hx_ball2 : ∀ t ≥ 0, x t ∈ Metric.ball (0 : H) (r / 2) := by
      by_contra! hnot; obtain ⟨t₂, ht₂_nn, ht₂_not⟩ := hnot
      let B : Set ℝ := Ici (0 : ℝ) ∩ (fun s ↦ ‖x s‖) ⁻¹' Ici (r / 2)
      have hB_closed : IsClosed B :=
        (continuous_norm.comp_continuousOn hx.continuousOn).preimage_isClosed_of_isClosed
          isClosed_Ici isClosed_Ici
      have hB_bdd : BddBelow B := ⟨0, fun _ hs ↦ hs.1⟩
      let t₁ : ℝ := sInf B
      have ht₁_mem : t₁ ∈ B := hB_closed.csInf_mem
        ⟨t₂, ht₂_nn, by rwa [Metric.mem_ball, dist_zero_right, not_lt] at ht₂_not⟩ hB_bdd
      have ht₁_nn : 0 ≤ t₁ := mem_Ici.mp ht₁_mem.1
      have ht₁_norm : r / 2 ≤ ‖x t₁‖ := mem_Ici.mp (mem_preimage.mp ht₁_mem.2)
      have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_nn fun h0 ↦ by
        have h0_norm : ‖x 0‖ < r / 2 := by
          simpa [Metric.mem_ball, dist_zero_right] using hx0_ball
        rw [← h0] at ht₁_norm; linarith
      have hIco_lt : ∀ s ∈ Ico 0 t₁, ‖x s‖ < r / 2 := fun s hs ↦
        not_le.mp fun hge ↦ not_le.mpr (mem_Ico.mp hs).2
          (csInf_le hB_bdd ⟨mem_Ici.mpr (mem_Ico.mp hs).1, mem_preimage.mpr (mem_Ici.mpr hge)⟩)
      have ht₁_le : ‖x t₁‖ ≤ r / 2 := by
        have hmem_nhds : Ico 0 t₁ ∈ 𝓝[<] t₁ := by
          rw [← Ici_inter_Iio]
          exact inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds ht₁_pos)) self_mem_nhdsWithin
        have hx_within : ContinuousWithinAt x (Ico 0 t₁) t₁ :=
          (hx.continuousOn t₁ (mem_Ici.mpr ht₁_nn)).mono fun _ hs ↦ mem_Ici.mpr (mem_Ico.mp hs).1
        have htend : Tendsto (fun s ↦ ‖x s‖) (𝓝[<] t₁) (𝓝 ‖x t₁‖) :=
          (continuous_norm.continuousAt.comp_continuousWithinAt hx_within).tendsto.mono_left
            (nhdsWithin_le_of_mem hmem_nhds)
        exact le_of_tendsto htend (eventually_of_mem hmem_nhds fun s hs ↦ (hIco_lt s hs).le)
      have ht₁_eq : ‖x t₁‖ = r / 2 := le_antisymm ht₁_le ht₁_norm
      have hx_Icc_sub : ∀ s ∈ Icc 0 t₁, x s ∈ V_nbhd := fun s hs ↦
        hball_sub (Metric.mem_closedBall.mpr (by
          rw [dist_zero_right]
          exact (eq_or_lt_of_le (mem_Icc.mp hs).2).elim
            (fun h ↦ h ▸ ht₁_eq.le.trans (half_le_self hr.le))
            (fun h ↦ (hIco_lt s ⟨(mem_Icc.mp hs).1, h⟩).le.trans (half_le_self hr.le))))
      have hanti_Icc : AntitoneOn (V ∘ x) (Icc 0 t₁) :=
        scalar_dini_antitoneOn (hV_cont.comp (hx.continuousOn.mono Icc_subset_Ici_self) hx_Icc_sub)
          fun u hu ↦ (upperRightDini_le_neg_coe_of_add_nonpos
            (hV_dini x hx u (mem_Ico.mp hu).1 (hx_Icc_sub u (Ico_subset_Icc_self hu)))).trans
            (EReal.coe_nonpos.mpr (neg_nonpos.mpr (mul_nonneg hc.le
              (rpow_nonneg (hV_nn _ (hx_Icc_sub u (Ico_subset_Icc_self hu))) _))))
      have h1 : m ≤ V (x t₁) := hm_le (x t₁)
        ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right, ht₁_eq]; exact half_le_self hr.le),
          by rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, ht₁_eq]; exact lt_irrefl _⟩
      have h2 := hanti_Icc ⟨le_rfl, ht₁_nn⟩ ⟨ht₁_nn, le_rfl⟩ ht₁_nn
      have h0_lt : V (x 0) < m := mem_ofPred_eq.mp hx0_lt
      dsimp only [Function.comp_apply] at h2; linarith
    have hx_V_sub : ∀ t ≥ 0, x t ∈ V_nbhd := fun t ht ↦ hball_sub (hball2_sub (hx_ball2 t ht))
    have hanti : AntitoneOn (V ∘ x) (Ici 0) := fun a ha _ _ hab ↦
      (scalar_dini_antitoneOn (hV_cont.comp (hx.continuousOn.mono
        fun _ hs ↦ (mem_Ici.mp ha).trans (mem_Icc.mp hs).1)
        fun s hs ↦ hx_V_sub s ((mem_Ici.mp ha).trans (mem_Icc.mp hs).1))
        fun u hu ↦ (upperRightDini_le_neg_coe_of_add_nonpos
          (hV_dini x hx u ((mem_Ici.mp ha).trans (mem_Ico.mp hu).1)
            (hx_V_sub u ((mem_Ici.mp ha).trans (mem_Ico.mp hu).1)))).trans
          (EReal.coe_nonpos.mpr (neg_nonpos.mpr (mul_nonneg hc.le
            (rpow_nonneg (hV_nn _ (hx_V_sub u ((mem_Ici.mp ha).trans (mem_Ico.mp hu).1))) _)))))
        ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    exact ⟨fun t ht ↦ ⟨hx_ball2 t ht,
      mem_ofPred_eq.mpr ((hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht).trans_lt
        (mem_ofPred_eq.mp hx0_lt))⟩, hanti⟩
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (hV_open.mem_nhds h0_mem)
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hr_sub : Metric.closedBall (0 : H) r ⊆ V_nbhd :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hr₀_sub
  obtain ⟨U, hU_open, h0_U, hU_ball2, hU_inv⟩ := hinv_ball r hr hr_sub
  have hU_sub_V : U ⊆ V_nbhd := hU_ball2.trans (Metric.ball_subset_closedBall.trans
    ((Metric.closedBall_subset_closedBall (half_le_self hr.le)).trans hr_sub))
  have hstab : IsGlobalLyapunovStable f 0 := fun ε hε ↦ by
    obtain ⟨Uε, hUε_open, h0_Uε, hUε_ball2, hUε_inv⟩ := hinv_ball (min r ε) (lt_min hr hε)
      ((Metric.closedBall_subset_closedBall (min_le_left r ε)).trans hr_sub)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hUε_open.mem_nhds h0_Uε)
    refine ⟨δ, hδ, fun z hz hz0 t ht ↦ ?_⟩
    have hz0' : z 0 ∈ Metric.ball (0 : H) δ :=
      Metric.mem_ball.mpr (by rwa [dist_zero_right, ← sub_zero (z 0)])
    have hzt_mem := hUε_ball2 ((hUε_inv z hz (hδ_sub hz0')).1 t ht)
    rw [Metric.mem_ball, dist_zero_right] at hzt_mem
    rw [sub_zero]
    exact hzt_mem.trans_le ((half_le_self (lt_min hr hε).le).trans (min_le_right r ε))
  let T : H → ℝ := fun x₀ ↦ (V x₀) ^ (1 - α) / (c * (1 - α))
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  refine ⟨U, hU_open, h0_U, hU_sub_V, hstab, T,
    by simp [T, hV0, Real.zero_rpow h1α_pos.ne'],
    ((hV_cont.continuousAt (hV_open.mem_nhds h0_mem)).rpow_const
      (Or.inr h1α_pos.le)).div_const (c * (1 - α)),
    fun x₀ hx₀ ↦ ⟨div_nonneg (rpow_nonneg (hV_nn x₀ (hU_sub_V hx₀)) _)
      (mul_pos hc h1α_pos).le, le_rfl⟩,
    fun x hx hx0 ↦ ?_⟩
  obtain ⟨hx_U, hanti⟩ := hU_inv x hx hx0
  refine ⟨hx_U, fun t ht ↦ ?_⟩
  have ht_nn : 0 ≤ t :=
    (div_nonneg (rpow_nonneg (hV_nn (x 0) (hU_sub_V hx0)) _) (mul_pos hc h1α_pos).le).trans ht
  by_contra hx_ne
  have hVt_pos : 0 < V (x t) := hV_pos (x t) (hU_sub_V (hx_U t ht_nn)) hx_ne
  have hbar := scalar_dini_rpow_barrier (φ := V ∘ x) ht_nn hc hα_lt.ne
    (hV_cont.comp (hx.continuousOn.mono Icc_subset_Ici_self)
      fun u hu ↦ hU_sub_V (hx_U u (mem_Icc.mp hu).1))
    (fun u hu ↦ hVt_pos.trans_le
      (hanti (mem_Ici.mpr (mem_Icc.mp hu).1) (mem_Ici.mpr ht_nn) (mem_Icc.mp hu).2))
    (fun u hu ↦ upperRightDini_le_neg_coe_of_add_nonpos
      (hV_dini x hx u (mem_Ico.mp hu).1 (hU_sub_V (hx_U u (mem_Ico.mp hu).1))))
  have hVt_rpow_pos : 0 < (V (x t)) ^ (1 - α) / (c * (1 - α)) :=
    div_pos (rpow_pos_of_pos hVt_pos _) (mul_pos hc h1α_pos)
  dsimp only [Function.comp_apply, T] at hbar ht
  linarith

/-- **Polyakov nonsmooth fixed-time Lyapunov stability theorem**: if `f 0 = 0` on a
finite-dimensional real inner product space `H`, `V : H → ℝ` is continuous and positive definite,
and every global forward solution `x` of `x' = f(x)` satisfies
`Real.upperRightDini (V ∘ x) t ≤ ((-a * (V (x t)) ^ p - b * (V (x t)) ^ q : ℝ) : EReal)` for all
`t ≥ 0` (`0 < a, b`, `0 < p < 1 < q`), then `f` is globally fixed-time stable at `0` with
uniform settling-time bound `1 / (a * (1 - p)) + 1 / (b * (q - 1))`. -/
theorem isGloballyFixedTimeStableWithin_of_upperRightDini_rpow_add
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} (hf0 : IsEquilibriumPt f 0)
    {V : H → ℝ} (hV_cont : Continuous V) (hV0 : V 0 = 0) (hV_pos : ∀ z ≠ 0, 0 < V z)
    {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b) (hp_pos : 0 < p) (hp_lt : p < 1) (hq : 1 < q)
    (hV_dini : ∀ x : ℝ → H, IsGlobalAutoODESol f x → ∀ t ≥ 0,
      Real.upperRightDini (V ∘ x) t ≤
        ((-a * (V (x t)) ^ p - b * (V (x t)) ^ q : ℝ) : EReal)) :
    IsGloballyFixedTimeStableWithin f 0 (1 / (a * (1 - p)) + 1 / (b * (q - 1))) := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  let T₁ : ℝ := 1 / (a * (1 - p)); let T₂ : ℝ := 1 / (b * (q - 1))
  have hT₁_pos : 0 < T₁ := div_pos one_pos (mul_pos ha h1p_pos)
  have hT₂_pos : 0 < T₂ := div_pos one_pos (mul_pos hb hq1_pos)
  have ha_dini : ∀ x : ℝ → H, IsGlobalAutoODESol f x → ∀ t ≥ 0,
      Real.upperRightDini (V ∘ x) t + ((a * (V (x t)) ^ p : ℝ) : EReal) ≤ 0 := fun x hx t ht ↦ by
    have hb_nn : 0 ≤ b * (V (x t)) ^ q :=
      mul_nonneg hb.le (rpow_nonneg (lyapunov_nonneg_of_pos hV0 hV_pos (x t)) q)
    have hle_r : -a * (V (x t)) ^ p - b * (V (x t)) ^ q ≤ -(a * (V (x t)) ^ p) := by linarith
    have h1 : Real.upperRightDini (V ∘ x) t ≤ ((-(a * (V (x t)) ^ p) : ℝ) : EReal) :=
      (hV_dini x hx t ht).trans (EReal.coe_le_coe_iff.mpr hle_r)
    have h2 : Real.upperRightDini (V ∘ x) t + ((a * (V (x t)) ^ p : ℝ) : EReal) ≤
        ((-(a * (V (x t)) ^ p) : ℝ) : EReal) + ((a * (V (x t)) ^ p : ℝ) : EReal) :=
      add_le_add h1 le_rfl
    rwa [← EReal.coe_add, neg_add_cancel, EReal.coe_zero] at h2
  obtain ⟨_, _, _, _, hstab, _⟩ := exists_settlingTime_of_upperRightDini_rpow
    isOpen_univ (mem_univ (0 : H)) hV_cont.continuousOn hV0 (fun z _ hz ↦ hV_pos z hz)
    ha hp_pos hp_lt (fun x hx t ht _ ↦ ha_dini x hx t ht)
  refine ⟨hf0, hstab, (add_pos hT₁_pos hT₂_pos).le, fun x hx t ht ↦ ?_⟩
  have hV_nn : ∀ z : H, 0 ≤ V z := lyapunov_nonneg_of_pos hV0 hV_pos
  have hanti : AntitoneOn (V ∘ x) (Ici 0) := fun u hu _ _ huv ↦
    (scalar_dini_antitoneOn (hV_cont.continuousOn.comp
      (hx.continuousOn.mono fun _ hs ↦ (mem_Ici.mp hu).trans (mem_Icc.mp hs).1)
      fun _ _ ↦ mem_univ _)
      fun w hw ↦ (hV_dini x hx w ((mem_Ici.mp hu).trans (mem_Ico.mp hw).1)).trans
        (EReal.coe_nonpos.mpr (by
          have h1 : 0 ≤ a * (V (x w)) ^ p := mul_nonneg ha.le (rpow_nonneg (hV_nn _) _)
          have h2 : 0 ≤ b * (V (x w)) ^ q := mul_nonneg hb.le (rpow_nonneg (hV_nn _) _)
          linarith))) ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
  have hVT₂_le_one : V (x T₂) ≤ 1 := by
    by_contra! hgt
    have hpos_Icc : ∀ u ∈ Icc 0 T₂, 0 < V (x u) := fun u hu ↦
      (zero_lt_one.trans hgt).trans_le
        (hanti (mem_Ici.mpr (mem_Icc.mp hu).1) (mem_Ici.mpr hT₂_pos.le) (mem_Icc.mp hu).2)
    have hbar := scalar_dini_rpow_barrier (φ := V ∘ x) hT₂_pos.le hb hq.ne'
      (hV_cont.continuousOn.comp (hx.continuousOn.mono Icc_subset_Ici_self) fun _ _ ↦ mem_univ _)
      hpos_Icc fun u hu ↦ (hV_dini x hx u (mem_Ico.mp hu).1).trans (EReal.coe_le_coe_iff.mpr (by
        have ha_nn : 0 ≤ a * (V (x u)) ^ p := mul_nonneg ha.le (rpow_nonneg (hV_nn _) _)
        dsimp only [Function.comp_apply]; linarith))
    dsimp only [Function.comp_apply] at hbar
    have hneg_rew : ∀ ξ : ℝ, ξ / (b * (1 - q)) = -(ξ / (b * (q - 1))) := fun ξ ↦ by
      rw [show b * (1 - q) = -(b * (q - 1)) by ring, div_neg]
    rw [hneg_rew, hneg_rew, sub_zero] at hbar
    have hVT₂_rpow : (V (x T₂)) ^ (1 - q) < 1 := by
      simpa using Real.rpow_lt_rpow_of_neg zero_lt_one hgt (sub_neg.mpr hq)
    have hb1 : 0 < (1 - (V (x T₂)) ^ (1 - q)) / (b * (q - 1)) :=
      div_pos (sub_pos.mpr hVT₂_rpow) (mul_pos hb hq1_pos)
    have hb2 : 0 < (V (x 0)) ^ (1 - q) / (b * (q - 1)) :=
      div_pos (rpow_pos_of_pos (hpos_Icc 0 ⟨le_rfl, hT₂_pos.le⟩) _) (mul_pos hb hq1_pos)
    have hT₂_sub : T₂ - (V (x T₂)) ^ (1 - q) / (b * (q - 1)) =
        (1 - (V (x T₂)) ^ (1 - q)) / (b * (q - 1)) := by dsimp only [T₂]; rw [sub_div]
    linarith
  have hV_sum_zero : V (x (T₂ + T₁)) = 0 := by
    by_contra hne
    have hpos : 0 < V (x (T₂ + T₁)) := lt_of_le_of_ne (hV_nn (x (T₂ + T₁))) (Ne.symm hne)
    have hpos_Icc : ∀ u ∈ Icc T₂ (T₂ + T₁), 0 < V (x u) := fun u hu ↦
      hpos.trans_le
        (hanti (mem_Ici.mpr (hT₂_pos.le.trans (mem_Icc.mp hu).1)) (mem_Ici.mpr (by linarith))
          (mem_Icc.mp hu).2)
    have hbar := scalar_dini_rpow_barrier (φ := V ∘ x) (by linarith : T₂ ≤ T₂ + T₁) ha hp_lt.ne
      (hV_cont.continuousOn.comp
        (hx.continuousOn.mono (fun _ hu ↦ mem_Ici.mpr (hT₂_pos.le.trans (mem_Icc.mp hu).1)))
        fun _ _ ↦ mem_univ _)
      hpos_Icc fun u hu ↦ (hV_dini x hx u (hT₂_pos.le.trans (mem_Ico.mp hu).1)).trans
        (EReal.coe_le_coe_iff.mpr (by
          have hb_nn : 0 ≤ b * (V (x u)) ^ q := mul_nonneg hb.le (rpow_nonneg (hV_nn _) _)
          dsimp only [Function.comp_apply]; linarith))
    dsimp only [Function.comp_apply] at hbar
    have hH₁_pos : 0 < (V (x (T₂ + T₁))) ^ (1 - p) / (a * (1 - p)) :=
      div_pos (rpow_pos_of_pos hpos _) (mul_pos ha h1p_pos)
    have hVT₂_rpow : (V (x T₂)) ^ (1 - p) ≤ 1 := by
      simpa using Real.rpow_le_rpow (hpos_Icc T₂ ⟨le_rfl, by linarith⟩).le hVT₂_le_one h1p_pos.le
    have hH₁_VT₂_le : (V (x (T₂ + T₁))) ^ (1 - p) / (a * (1 - p)) ≤
        1 / (a * (1 - p)) - T₁ := by
      have hdiv := div_le_div_of_nonneg_right hVT₂_rpow (mul_pos ha h1p_pos).le
      linarith
    have hT₁_eq : 1 / (a * (1 - p)) - T₁ = 0 := sub_self T₁
    linarith
  have hVt_zero : V (x t) = 0 := le_antisymm
    ((hanti (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith))
      (by linarith : T₂ + T₁ ≤ t)).trans_eq hV_sum_zero)
    (hV_nn (x t))
  by_contra hx_ne
  exact absurd (hVt_zero ▸ hV_pos (x t) hx_ne) (lt_irrefl 0)

end DiniLyapunovComparison

/-! ## 5. Concrete Nonsmooth LaSalle and Finite-Time Sharpness Witnesses -/

section Witnesses

private lemma hasStrictFDerivAt_abs_of_neg {y : ℝ} (hy : y < 0) :
    HasStrictFDerivAt (fun x : ℝ ↦ |x|) (innerSL ℝ (-1 : ℝ)) y := by
  have hid : (-ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) = innerSL ℝ (-1 : ℝ) := by ext; simp
  exact hid ▸ (hasStrictFDerivAt_id y).neg.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Iio_mem_nhds hy) fun z hz ↦ (abs_of_neg (mem_Iio.mp hz)).symm)

private lemma hasStrictFDerivAt_abs_of_pos {y : ℝ} (hy : 0 < y) :
    HasStrictFDerivAt (fun x : ℝ ↦ |x|) (innerSL ℝ (1 : ℝ)) y := by
  have hid : (ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) = innerSL ℝ (1 : ℝ) := by ext; simp
  exact hid ▸ (hasStrictFDerivAt_id y).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz ↦ (abs_of_pos (mem_Ioi.mp hz)).symm)

private lemma isClarkeRegular_abs :
    ∀ y : ℝ, VariationalAnalysis.IsClarkeRegularAt (fun x : ℝ ↦ |x|) y := fun y ↦ by
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · exact (VariationalAnalysis.hasStrongDerivAt_of_hasStrictFDerivAt
      (hasStrictFDerivAt_abs_of_neg hy_neg)).isClarkeRegularAt
  · exact VariationalAnalysis.isClarkeRegularAt_abs_zero
  · exact (VariationalAnalysis.hasStrongDerivAt_of_hasStrictFDerivAt
      (hasStrictFDerivAt_abs_of_pos hy_pos)).isClarkeRegularAt

private lemma clarkeLieDeriv_neg_id_abs_eq_zero_iff (y : ℝ) :
    (0 : ℝ) ∈ clarkeLieDeriv (fun x : ℝ ↦ -x) (fun x : ℝ ↦ |x|) y ↔ y = 0 := by
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · rw [clarkeLieDeriv_eq_singleton_of_hasStrictFDerivAt (hasStrictFDerivAt_abs_of_neg hy_neg),
      mem_singleton_iff]
    simp only [RCLike.inner_apply, conj_trivial, mul_neg, mul_one, neg_neg]
    exact eq_comm
  · rw [clarkeLieDeriv_abs_zero_witness.1, mem_singleton_iff]
  · rw [clarkeLieDeriv_eq_singleton_of_hasStrictFDerivAt (hasStrictFDerivAt_abs_of_pos hy_pos),
      mem_singleton_iff]
    simp only [RCLike.inner_apply, conj_trivial, mul_one]
    rw [eq_comm, neg_eq_zero]

/-- **Concrete 1D nonsmooth LaSalle invariance witness**: for `f(x) = -x` and the nonsmooth
Clarke-regular Lyapunov function `V(x) = |x|` on `ℝ`, the sublevel set `S = {y | V y ≤ V 2}` is
compact and strongly positively invariant,
`largestStronglyInvariantSubset f ({y | 0 ∈ clarkeLieDeriv f V y} ∩ S) = {0}`, and every global
forward solution starting in `S` converges to `0` as `t → ∞`. -/
theorem nonsmoothLaSalle_radial_witness :
    let f : ℝ → ℝ := fun x ↦ -x
    let V : ℝ → ℝ := fun x ↦ |x|
    let S : Set ℝ := {y | V y ≤ V 2}
    let M : Set ℝ := {y | (0 : ℝ) ∈ clarkeLieDeriv f V y}
    (∀ y : ℝ, VariationalAnalysis.IsClarkeRegularAt V y) ∧
      IsCompact S ∧
      IsStronglyInvariant f S ∧
      largestStronglyInvariantSubset f (M ∩ S) = {0} ∧
      ∀ x : ℝ → ℝ, IsGlobalAutoODESol f x → x 0 ∈ S →
        Tendsto (fun t ↦ Metric.infDist (x t) (largestStronglyInvariantSubset f (M ∩ S)))
          atTop (𝓝 0) ∧
        Tendsto x atTop (𝓝 0) := by
  intro f V S M
  have h1lip : IsOneSidedLipschitzOn f (-1) univ := by
    have h := (isOneSidedLipschitzOn_id (E := ℝ) univ).sub_smul_id (μ := 2)
    rwa [show (fun x : ℝ ↦ id x - (2 : ℝ) • x) = f from funext fun x ↦ by dsimp [f]; ring,
      show (1 - 2 : ℝ) = -1 by norm_num] at h
  have hS_eq : S = Icc (-2 : ℝ) 2 := by
    ext y
    simp only [S, V, mem_ofPred_eq, mem_Icc, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact abs_le
  have hS_comp : IsCompact S := hS_eq ▸ isCompact_Icc
  have hS_inv : IsStronglyInvariant f S := fun x₀ hx₀ x hx hx0 t ht ↦ by
    have hbound := norm_sub_equilibrium_le_mul_exp_of_isOneSidedLipschitzOn
      h1lip neg_zero hx.1 (fun s hs ↦ hx.hasDerivWithinAt_Ici (mem_Ici.mp hs)) ht
    rw [sub_zero, sub_zero, hx0, Real.norm_eq_abs, Real.norm_eq_abs] at hbound
    exact (hbound.trans (mul_le_of_le_one_right (abs_nonneg x₀)
      (Real.exp_le_one_iff.mpr (by linarith)))).trans hx₀
  have hMS_eq : M ∩ S = {0} := by
    ext y
    simp only [M, S, V, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
    rw [clarkeLieDeriv_neg_id_abs_eq_zero_iff]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, by rw [h, abs_zero]; exact abs_nonneg 2⟩⟩
  have h0_inv : IsStronglyInvariant f {0} := fun x₀ hx₀ x hx hx0 t ht ↦ by
    rw [mem_singleton_iff] at hx₀ ⊢
    have hbound := norm_sub_equilibrium_le_mul_exp_of_isOneSidedLipschitzOn
      h1lip neg_zero hx.1 (fun s hs ↦ hx.hasDerivWithinAt_Ici (mem_Ici.mp hs)) ht
    rw [sub_zero, sub_zero, hx0, hx₀, norm_zero, zero_mul] at hbound
    exact norm_le_zero_iff.mp hbound
  have hlargest : largestStronglyInvariantSubset f (M ∩ S) = {0} := by
    rw [hMS_eq]
    exact Subset.antisymm (largestStronglyInvariantSubset_subset f {0})
      (subset_largestStronglyInvariantSubset_of_isStronglyInvariant Subset.rfl h0_inv)
  have hV_lip : ∀ y : ℝ, VariationalAnalysis.IsLocallyLipschitzAt V y := fun y ↦ by
    have hnorm : V = fun x : ℝ ↦ ‖x‖ := funext fun x ↦ (Real.norm_eq_abs x).symm
    rw [hnorm]; exact (VariationalAnalysis.isLocallyLipschitzWithAt_norm y).isLocallyLipschitzAt
  have hV_dec : ∀ y ∈ S, ∀ a ∈ clarkeLieDeriv f V y, a ≤ 0 := fun y _ a ha ↦ by
    rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
    · rw [clarkeLieDeriv_eq_singleton_of_hasStrictFDerivAt (hasStrictFDerivAt_abs_of_neg hy_neg),
        mem_singleton_iff] at ha
      simp only [f, RCLike.inner_apply, conj_trivial, mul_neg, mul_one, neg_neg] at ha; linarith
    · rw [clarkeLieDeriv_abs_zero_witness.1, mem_singleton_iff] at ha; linarith
    · rw [clarkeLieDeriv_eq_singleton_of_hasStrictFDerivAt (hasStrictFDerivAt_abs_of_pos hy_pos),
        mem_singleton_iff] at ha
      simp only [f, RCLike.inner_apply, conj_trivial] at ha; linarith
  have huniq : ∀ x₀ : ℝ, (∃ x : ℝ → ℝ, IsGlobalAutoODESol f x ∧ x 0 = x₀) ∧
      ∀ x₁ x₂ : ℝ → ℝ, IsGlobalAutoODESol f x₁ → x₁ 0 = x₀ →
        IsGlobalAutoODESol f x₂ → x₂ 0 = x₀ → Set.EqOn x₁ x₂ (Set.Ici 0) := fun x₀ ↦
    ⟨⟨fun t ↦ Real.exp (-t) * x₀,
      ⟨(Real.continuous_exp.comp continuous_neg).mul continuous_const |>.continuousOn,
        fun t _ ↦ ((hasDerivAt_id' t).neg.exp.mul_const x₀).congr_deriv
          (by simp [f]) |>.hasDerivWithinAt⟩,
      by simp⟩, fun x₁ x₂ hx₁ h1 hx₂ h2 ↦
      solution_unique_of_isOneSidedLipschitzOn_Ici (v := fun _ ↦ f) (s := fun _ ↦ univ)
        (fun _ _ ↦ h1lip) hx₁.1 (fun t ht ↦ hx₁.hasDerivWithinAt_Ici (mem_Ici.mp ht))
        (fun _ _ ↦ mem_univ _) hx₂.1 (fun t ht ↦ hx₂.hasDerivWithinAt_Ici (mem_Ici.mp ht))
        (fun _ _ ↦ mem_univ _) (h1.trans h2.symm)⟩
  refine ⟨isClarkeRegular_abs, hS_comp, hS_inv, hlargest, fun x hx hx0 ↦ ?_⟩
  have htend_dist := tendsto_largestStronglyInvariantSubset_of_compact_invariant
    continuous_neg huniq hV_lip isClarkeRegular_abs hS_comp hS_inv hV_dec hx hx0
  refine ⟨htend_dist, ?_⟩
  dsimp only at htend_dist
  rw [hlargest] at htend_dist
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact htend_dist.congr fun t ↦ by
    rw [sub_zero, Metric.infDist_singleton, Real.dist_eq, sub_zero, Real.norm_eq_abs]

/-- **Sharpness witness for finite-time Dini comparison**: on any nontrivial finite-dimensional
real inner product space `H`, the linear system `f(x) = -x` with `V(x) = ‖x‖ ^ 2` satisfies
`Real.upperRightDini (V ∘ x) t + ((2 * (V (x t)) ^ (1 : ℝ) : ℝ) : EReal) ≤ 0` (`α = 1`, outside
`(0, 1)`) along every global solution `x`, yet `¬ IsGloballyFiniteTimeStable f 0`. -/
theorem not_finiteTime_without_dini_rpow_sharpness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    let f : H → H := fun x ↦ -x
    let V : H → ℝ := fun x ↦ ‖x‖ ^ 2
    V 0 = 0 ∧ (∀ z ≠ 0, 0 < V z) ∧
      (∀ x : ℝ → H, IsGlobalAutoODESol f x → ∀ t ≥ 0,
        Real.upperRightDini (V ∘ x) t + ((2 * (V (x t)) ^ (1 : ℝ) : ℝ) : EReal) ≤ 0) ∧
      ¬ IsGloballyFiniteTimeStable f 0 := by
  intro f V
  refine ⟨by simp [V], fun z hz ↦ sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz),
    fun x hx t ht ↦ ?_, fun hfin ↦ ?_⟩
  · have hderiv : HasDerivWithinAt (V ∘ x) (-2 * ‖x t‖ ^ 2) (Ici t) t := by
      have hd := (HasFDerivAt.inner (𝕜 := ℝ) (hasFDerivAt_id (x t))
        (hasFDerivAt_id (x t))).comp_hasDerivWithinAt t (hx.hasDerivWithinAt_Ici ht)
      dsimp only [Function.comp_def, id_eq] at hd
      have heq : (fun s ↦ ⟪x s, x s⟫_ℝ) = V ∘ x :=
        funext fun s ↦ real_inner_self_eq_norm_sq (x s)
      rw [heq] at hd
      refine hd.congr_deriv ?_
      simp only [f, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, inner_neg_right, inner_neg_left,
        real_inner_self_eq_norm_sq]
      ring
    rw [upperRightDini_eq_of_hasDerivWithinAt hderiv, ← EReal.coe_add, Real.rpow_one]
    simp [V]
  · obtain ⟨e, he⟩ := exists_ne (0 : H)
    let z : ℝ → H := fun t ↦ Real.exp (-t) • e
    have hz_sol : IsGlobalAutoODESol f z :=
      ⟨(Real.continuous_exp.comp continuous_neg).smul continuous_const |>.continuousOn,
        fun t _ ↦ ((hasDerivAt_id' t).neg.exp.smul_const e).congr_deriv
          (by simp [f, z, neg_smul]) |>.hasDerivWithinAt⟩
    obtain ⟨T, _, hT⟩ := hfin.2.2 z hz_sol
    exact he ((smul_eq_zero_iff_right (Real.exp_pos (-T)).ne').mp (hT T le_rfl))

end Witnesses

end ODE

end
