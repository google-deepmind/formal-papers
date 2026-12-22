module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShapiraTower

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.MetricSpace.PiNat
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition
import TauCeti.Probability.Ergodic.Bernoulli.Action
import TauCeti.Probability.Ergodic.Bernoulli.Shift

/-!
# Shapira's Open-Cover Entropy Formula and Scale–Cover Sandwich

This module completes the formalization of Shapira's open-cover entropy formula (Shapira 2007),
the sharp scale–cover sandwich inequality for invertible ergodic systems, and `[Nontrivial]`
separation witnesses for Katok scale entropies.

## Main declarations

- `MeasureTheory.openCoverMeasureEntropy_le_katokOpenCoverLowerEntropy`:
  Shapira's Rokhlin-painting lower bound for an invertible ergodic transformation `e : X ≃ᵐ X` on
  a countably separated probability space (`δ < 1`).
- `MeasureTheory.katokOpenCoverLowerEntropy_eq_openCoverMeasureEntropy`,
  `MeasureTheory.katokOpenCoverUpperEntropy_eq_openCoverMeasureEntropy`:
  full Shapira cover-entropy identity for `0 < δ < 1`.
- `MeasureTheory.katokUpperScaleEntropy_le_openCoverMeasureEntropy_le_katokLowerScaleEntropy`:
  scale–cover sandwich inequality for invertible ergodic systems on metric spaces.
- `MeasureTheory.exists_nontrivial_katokScaleEntropy_zero_and_pos`:
  `[Nontrivial]` separation witnesses with zero and strictly positive Katok scale entropy.
-/

@[expose] public section

open Dynamics ExpGrowth Filter Finset Function Set TauCeti.Probability
open scoped ENNReal MeasureTheory Topology

namespace MeasureTheory

/-! ### Section 1: Multi-Stage Ornstein–Weiss / Shapira Quasi-Tiling Upgrade -/

section MultiStageUpgrade

variable {X : Type*} [MeasurableSpace X]

/-- Disjointify a finite family `𝒢 : Finset (Set X)` restricted to a base set `S ⊆ ⋃ E ∈ 𝒢, E`:
returns a finset `Ps` of pairwise disjoint measurable subsets of `S` with `⋃ P ∈ Ps, P = S`,
`Ps.card ≤ 𝒢.card`, and for each `P ∈ Ps`, an element `E ∈ 𝒢` with `P ⊆ E`. -/
private lemma disjointify_on_base {S : Set X} (hS_meas : MeasurableSet S)
    {𝒢 : Finset (Set X)} (h𝒢_meas : ∀ E ∈ 𝒢, MeasurableSet E)
    (hS_sub : S ⊆ ⋃ E ∈ 𝒢, E) :
    ∃ Ps : Finset (Set X),
      (∀ P ∈ Ps, MeasurableSet P) ∧
      (Ps : Set (Set X)).PairwiseDisjoint id ∧
      (⋃ P ∈ Ps, P) = S ∧
      Ps.card ≤ 𝒢.card ∧
      ∀ P ∈ Ps, ∃ E ∈ 𝒢, P ⊆ E := by
  classical
  let e : Fin 𝒢.card ≃ 𝒢 := (Fintype.equivFinOfCardEq (Fintype.card_coe 𝒢)).symm
  let D : Fin 𝒢.card → Set X := fun r ↦
    (S ∩ (e r).val) \ ⋃ (j : Fin 𝒢.card) (_ : j < r), (e j).val
  have hD_meas : ∀ r, MeasurableSet (D r) := fun r ↦
    (hS_meas.inter (h𝒢_meas _ (e r).property)).diff
      (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ h𝒢_meas _ (e j).property)
  have hD_disj : Pairwise (Disjoint on D) := fun r₁ r₂ hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 (Set.mem_iUnion₂.mpr ⟨r₁, hlt, hx₁.1.2⟩)
    · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 (Set.mem_iUnion₂.mpr ⟨r₂, hgt, hx₂.1.2⟩)
  have hD_union : (⋃ r : Fin 𝒢.card, D r) = S := by
    refine Set.Subset.antisymm
      (Set.iUnion_subset fun _ ↦ Set.sdiff_subset.trans Set.inter_subset_left) fun x hxS ↦ ?_
    obtain ⟨E, hE, hxE⟩ := Set.mem_iUnion₂.mp (hS_sub hxS)
    have hex : ∃ m : ℕ, ∃ hm : m < 𝒢.card, x ∈ (e ⟨m, hm⟩).val :=
      ⟨(e.symm ⟨E, hE⟩).val, (e.symm ⟨E, hE⟩).isLt, by simpa using hxE⟩
    refine Set.mem_iUnion.mpr ⟨⟨Nat.find hex, (Nat.find_spec hex).1⟩,
      ⟨hxS, (Nat.find_spec hex).2⟩, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    exact fun j hj hxj ↦ Nat.not_lt.mpr (Nat.find_min' hex ⟨j.isLt, hxj⟩) hj
  let Ps : Finset (Set X) := Finset.univ.image D
  refine ⟨Ps, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hP
    exact hD_meas r
  · intro P₁ h₁ P₂ h₂ hne
    obtain ⟨r₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
    obtain ⟨r₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
    exact hD_disj fun h ↦ hne (congrArg D h)
  · rw [← hD_union]
    ext x; simp [Ps]
  · exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  · intro P hP
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hP
    exact ⟨(e r).val, (e r).property, Set.sdiff_subset.trans Set.inter_subset_right⟩

/-- **Single-stage Ornstein–Weiss / Shapira tower upgrade**:
Given an existing `PaintedTowerFamily e 𝒰 K` on a countably separated non-atomic probability space
with `μ.real T.covered ≤ 1 - ε` (`0 < ε`), `α = (1 - δ).toReal / 2 > 0`, `c ≥ 0` such that
`katokOpenCoverMincard μ e n 𝒰 δ ≤ exp(c * n)` frequently, and any bound `B_min ≥ 1` on the new
tower height (so we can force `1 / n_new` to be arbitrarily small!), there exists an upgraded
`PaintedTowerFamily e 𝒰 (K + 1)` where:
1. All existing heights `T'.height (Fin.castSucc s) = T.height s` are preserved, and every old base
   shrinks (`T'.base (Fin.castSucc s) ⊆ T.base s`),
2. The new height satisfies `B_min ≤ T'.height (Fin.last K)`,
3. Every stage `s : Fin (K + 1)` satisfies `((T'.pieces s).card : ℝ) ≤ exp(c * T'.height s)` and
   `μ.real (T'.base s) ≤ 1 / (T'.height s : ℝ)`,
4. The covered measure increases by at least `ε * α / 8`:
   `μ.real T.covered + ε * α / 8 ≤ μ.real T'.covered`. -/
private lemma PaintedTowerFamily.upgrade_step [MeasurableSpace.CountablySeparated X]
    {μ : Measure X} [IsProbabilityMeasure μ] {e : X ≃ᵐ X} (hErg : Ergodic e μ)
    (hatom : ∀ x : X, μ {x} = 0) {𝒰 : Set (Set X)} (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    {δ : ℝ≥0∞} (hδ1 : δ < 1) {c : ℝ}
    (hfreq : ∃ᶠ n : ℕ in atTop,
      (katokOpenCoverMincard μ e n 𝒰 δ : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (c * n)))
    {ε : ℝ} (hε : 0 < ε) {K : ℕ} (T : PaintedTowerFamily e 𝒰 K)
    (hcard_prev : ∀ s : Fin K, ((T.pieces s).card : ℝ) ≤ Real.exp (c * T.height s))
    (hun_cov : μ.real T.covered ≤ 1 - ε) (B_min : ℕ) :
    let α := (1 - δ).toReal / 2
    ∃ T' : PaintedTowerFamily e 𝒰 (K + 1),
      (∀ s : Fin K, T'.height (Fin.castSucc s) = T.height s) ∧
      (∀ s : Fin K, T'.base (Fin.castSucc s) ⊆ T.base s) ∧
      B_min ≤ T'.height (Fin.last K) ∧
      (∀ s : Fin (K + 1), ((T'.pieces s).card : ℝ) ≤ Real.exp (c * T'.height s)) ∧
      (∀ s : Fin (K + 1), μ.real (T'.base s) ≤ 1 / (T'.height s : ℝ)) ∧
      μ.real T.covered + ε * α / 8 ≤ μ.real T'.covered := by
  classical
  intro α
  have hmp : MeasurePreserving e μ μ := hErg.toMeasurePreserving
  have hmp_symm : MeasurePreserving e.symm μ μ := hmp.symm e
  have hrem_pos : 0 < 1 - δ := tsub_pos_of_lt hδ1
  have hα_pos : 0 < α := div_pos (ENNReal.toReal_pos hrem_pos.ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)) zero_lt_two
  have h2α : (1 - δ).toReal = 2 * α := by dsimp only [α]; ring
  -- `Uncov = T.coveredᶜ` has `μ.real Uncov ≥ ε > ε / 2`.
  let Uncov : Set X := T.coveredᶜ
  have hUncov_meas : MeasurableSet Uncov := T.measurableSet_covered.compl
  have hUncov_ge : ε ≤ μ.real Uncov := by
    rw [probReal_compl_eq_one_sub T.measurableSet_covered]; linarith
  -- By Birkhoff's Ergodic Theorem on `Uncov.indicator 1`, find `N_Birk ≥ 1` so that
  -- `Bgood = {x | ∀ n ≥ N_Birk, ε / 2 ≤ birkhoffAverage ℝ e (Uncov.indicator 1) n x}` has
  -- `μ.real Bgoodᶜ < α`!
  have hBirk := hErg.ae_tendsto_birkhoffAverage_indicator_prob hUncov_meas
  let BgoodSeq : ℕ → Set X := fun N ↦
    {x : X | ∀ n ≥ N, ε / 2 ≤ birkhoffAverage ℝ e (Uncov.indicator 1) n x}
  have hBgood_mono : Monotone BgoodSeq := fun _ _ hmn _ hx n hn ↦ hx n (hmn.trans hn)
  have hBgood_meas : ∀ N, MeasurableSet (BgoodSeq N) := fun N ↦ by
    have hEq : BgoodSeq N = ⋂ (m : ℕ) (_ : N ≤ m),
        {x : X | ε / 2 ≤ birkhoffAverage ℝ e (Uncov.indicator (1 : X → ℝ)) m x} := by
      ext x; simp [BgoodSeq]
    rw [hEq]
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hmeas_b :
        Measurable fun x : X ↦ birkhoffAverage ℝ e (Uncov.indicator (1 : X → ℝ)) m x := by
      have hfn : (fun x : X ↦ birkhoffAverage ℝ e (Uncov.indicator (1 : X → ℝ)) m x) =
          fun x : X ↦ (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m,
            Uncov.indicator (1 : X → ℝ) ((e : X → X)^[k] x) := by
        ext x; simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      rw [hfn]
      exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
        (measurable_const.indicator hUncov_meas).comp (e.measurable.iterate k))
    exact measurableSet_le measurable_const hmeas_b
  have hBgood_union : μ (⋃ N : ℕ, BgoodSeq N) = 1 := by
    rw [← measure_univ (μ := μ)]
    refine measure_congr (EventuallyEqSet.symm ?_)
    filter_upwards [hBirk] with x hx
    refine ⟨fun _ ↦ Set.mem_iUnion.mpr ?_, fun _ ↦ Set.mem_univ x⟩
    have hlt_lim : ε / 2 < μ.real Uncov := lt_of_lt_of_le (half_lt_self hε) hUncov_ge
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx.eventually (lt_mem_nhds hlt_lim))
    exact ⟨N, fun n hn ↦ (hN n hn).le⟩
  have htendB : Tendsto (fun N ↦ μ (BgoodSeq N)) atTop (𝓝 1) :=
    hBgood_union ▸ tendsto_measure_iUnion_atTop hBgood_mono
  have hlt1_α : 1 - ENNReal.ofReal α < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.mpr hα_pos).ne'
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htendB.eventually (lt_mem_nhds hlt1_α))
  let Bgood : Set X := BgoodSeq N₀
  have hBgood_gt : 1 - ENNReal.ofReal α < μ Bgood := hN₀ N₀ le_rfl
  have hBgood_compl_le : μ.real Bgoodᶜ ≤ α := by
    have hα_le1 : α ≤ 1 := by
      have : (1 - δ).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top tsub_le_self
      dsimp only [α]; linarith
    have h1 : μ Bgoodᶜ ≤ ENNReal.ofReal α := by
      rw [prob_compl_eq_one_sub (hBgood_meas N₀)]
      exact (ENNReal.sub_lt_of_lt_add prob_le_one
        ((add_tsub_cancel_of_le (ENNReal.ofReal_le_one.mpr hα_le1)).symm.trans_lt
          (ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hBgood_gt))).le
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq (ENNReal.toReal_ofReal hα_pos.le)
  let M_prev : ℕ := ∑ s : Fin K, T.height s
  obtain ⟨N_bdry, hN_bdry⟩ := exists_nat_gt ((8 * (M_prev : ℝ)) / ε)
  let N_req : ℕ := max (max (max B_min 1) N₀) N_bdry
  obtain ⟨n, hn_card, hn_req⟩ := (hfreq.and_eventually (eventually_ge_atTop N_req)).exists
  have hnB : B_min ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hn_req))
  have hn1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hn_req))
  have hnN0 : N₀ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn_req)
  have hn_bdry : (2 * (M_prev : ℝ)) ≤ (ε / 4) * (n : ℝ) := by
    have h1 : (8 * (M_prev : ℝ)) / ε < (n : ℝ) :=
      lt_of_lt_of_le hN_bdry (Nat.cast_le.mpr ((le_max_right _ _).trans hn_req))
    have h2 : 8 * (M_prev : ℝ) < (n : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  have hex_𝒢 : ∃ 𝒢 : Finset (Set X),
      (𝒢 : Set (Set X)) ⊆ dynSetCover e 𝒰 n ∧
      1 - δ ≤ μ (⋃ E ∈ 𝒢, E) ∧
      (𝒢.card : ℝ) ≤ Real.exp (c * n) := by
    by_contra hno
    push Not at hno
    have hge_top :
        (katokOpenCoverMincard μ e n 𝒰 δ : ℝ≥0∞) > ENNReal.ofReal (Real.exp (c * n)) := by
      let m0 : ℕ := Nat.floor (Real.exp (c * n)) + 1
      have hm0_le : (m0 : ℕ∞) ≤ katokOpenCoverMincard μ e n 𝒰 δ := by
        refine le_iInf₂ fun 𝒢 ⟨hsub, hcov⟩ ↦ Nat.cast_le.mpr ?_
        have hgt : Real.exp (c * n) < (𝒢.card : ℝ) := hno 𝒢 hsub hcov
        exact Nat.succ_le_of_lt ((Nat.floor_lt (Real.exp_pos _).le).mpr hgt)
      have hm0_gt : ENNReal.ofReal (Real.exp (c * n)) < (m0 : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast]
        refine (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (Nat.succ_pos _))).mpr ?_
        push_cast [m0]
        exact Nat.lt_floor_add_one _
      exact lt_of_lt_of_le hm0_gt (ENat.toENNReal_mono hm0_le)
    exact not_lt_of_ge hn_card hge_top
  obtain ⟨𝒢, h𝒢_sub, h𝒢_cov, h𝒢_card⟩ := hex_𝒢
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn1)
  have h𝒢_meas : ∀ E ∈ 𝒢, MeasurableSet E := fun E hE ↦ by
    obtain ⟨U, hU, rfl⟩ := mem_dynSetCover_succ_iff.mp (h𝒢_sub (Finset.mem_coe.mpr hE))
    exact MeasurableSet.iInter fun k ↦ e.measurable.iterate k.val (h𝒰_meas (U k) (hU k))
  let G_u : Set X := ⋃ E ∈ 𝒢, E
  have hGu_meas : MeasurableSet G_u := MeasurableSet.biUnion (Finset.countable_toSet _) h𝒢_meas
  have hGu_ge : 2 * α ≤ μ.real G_u := by
    rw [← h2α]
    exact ENNReal.toReal_mono (measure_ne_top μ _) h𝒢_cov
  let G_good : Set X := G_u ∩ Bgood
  have hGgood_meas : MeasurableSet G_good := hGu_meas.inter (hBgood_meas N₀)
  have hGgood_ge : α ≤ μ.real G_good := by
    have hunion : G_u ⊆ G_good ∪ Bgoodᶜ := fun x hx ↦
      if hb : x ∈ Bgood then Or.inl ⟨hx, hb⟩ else Or.inr hb
    have h1 : μ.real G_u ≤ μ.real G_good + μ.real Bgoodᶜ :=
      (measureReal_mono hunion).trans (measureReal_union_le _ _)
    linarith
  obtain ⟨S_new, hS_sub_good, hS_meas, hS_ge_raw, hS_ret_fwd⟩ :=
    exists_returnFree_subset_ge_of_nonatomic hErg hatom hGgood_meas
      (lt_of_lt_of_le hα_pos hGgood_ge) (n' + 1) (Nat.succ_pos n')
  have hS_ge : α / (2 * ((n' + 1 : ℕ) : ℝ)) ≤ μ.real S_new := by
    have : α / (2 * ((n' + 1 : ℕ) : ℝ)) ≤ μ.real G_good / (2 * ((n' + 1 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_right hGgood_ge (by positivity)
    exact this.trans hS_ge_raw
  have hS_ret_symm : Pairwise fun i j : Fin (n' + 1) ↦
      Disjoint ((e.symm : X → X)^[i.val] ⁻¹' S_new) ((e.symm : X → X)^[j.val] ⁻¹' S_new) := by
    intro i j hij
    wlog hlt : i.val < j.val generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hij.symm))).symm
    refine Set.disjoint_left.mpr fun z hzi hzj ↦ ?_
    let w : X := (e.symm : X → X)^[j.val] z
    have hw0 : w ∈ (e : X → X)^[0] ⁻¹' S_new := hzj
    have hwd : w ∈ (e : X → X)^[j.val - i.val] ⁻¹' S_new := by
      change (e : X → X)^[j.val - i.val] ((e.symm : X → X)^[j.val] z) ∈ S_new
      have hrinv : Function.LeftInverse (e : X → X) (e.symm : X → X) := e.right_inv
      have hstep : (e : X → X)^[j.val - i.val] ((e.symm : X → X)^[j.val] z) =
          (e.symm : X → X)^[i.val] z := by
        have hj_eq : j.val = (j.val - i.val) + i.val := (Nat.sub_add_cancel hlt.le).symm
        calc (e : X → X)^[j.val - i.val] ((e.symm : X → X)^[j.val] z)
            = (e : X → X)^[j.val - i.val] ((e.symm : X → X)^[(j.val - i.val) + i.val] z) := by
              rw [← hj_eq]
          _ = (e : X → X)^[j.val - i.val]
                ((e.symm : X → X)^[j.val - i.val] ((e.symm : X → X)^[i.val] z)) := by
              rw [Function.iterate_add_apply]
          _ = (e.symm : X → X)^[i.val] z :=
              hrinv.iterate (j.val - i.val) ((e.symm : X → X)^[i.val] z)
      rw [hstep]
      exact hzi
    have hne_idx : (⟨0, Nat.succ_pos n'⟩ : Fin (n' + 1)) ≠ ⟨j.val - i.val, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    exact Set.disjoint_left.mp (hS_ret_fwd hne_idx) hw0 hwd
  obtain ⟨Ps_new, hPs_meas, hPs_disj, hPs_union, hPs_card, hPs_subE⟩ :=
    disjointify_on_base hS_meas h𝒢_meas (hS_sub_good.trans Set.inter_subset_left)
  choose Eof hEof hPsubE using fun (P : Ps_new) ↦ hPs_subE P.val P.property
  choose wordNew hwordNew_mem hwordNew_eq using fun (P : Ps_new) ↦
    mem_dynSetCover_succ_iff.mp (h𝒢_sub (Finset.mem_coe.mpr (hEof P)))
  let T_new : Set X := ⋃ j : Fin (n' + 1), (e.symm : X → X)^[j.val] ⁻¹' S_new
  have hTnew_meas : MeasurableSet T_new :=
    MeasurableSet.iUnion fun j ↦ e.symm.measurable.iterate j.val hS_meas
  let Kill : Fin K → Set X := fun s ↦ ⋃ i : Fin (T.height s), (e : X → X)^[i.val] ⁻¹' T_new
  have hKill_meas : ∀ s, MeasurableSet (Kill s) := fun s ↦
    MeasurableSet.iUnion fun i ↦ e.measurable.iterate i.val hTnew_meas
  let piecesTrim : Fin K → Finset (Set X) := fun s ↦ (T.pieces s).image fun P ↦ P \ Kill s
  have hTrim_orig : ∀ (s : Fin K) (P' : piecesTrim s),
      ∃ P : T.pieces s, P'.val = P.val \ Kill s := fun s P' ↦ by
    obtain ⟨P, hP, heq⟩ := Finset.mem_image.mp P'.property
    exact ⟨⟨P, hP⟩, heq.symm⟩
  choose origP horigP using hTrim_orig
  have hTrim_base_eq : ∀ s : Fin K, (⋃ P' ∈ piecesTrim s, P') = T.base s \ Kill s := fun s ↦ by
    ext x
    simp only [Set.mem_iUnion, Set.mem_sdiff, PaintedTowerFamily.mem_base_iff, piecesTrim,
      Finset.mem_image, exists_prop]
    exact ⟨fun ⟨_, ⟨P, hP, rfl⟩, hxP, hnk⟩ ↦ ⟨⟨P, hP, hxP⟩, hnk⟩,
      fun ⟨⟨P, hP, hxP⟩, hnk⟩ ↦ ⟨P \ Kill s, ⟨P, hP, rfl⟩, hxP, hnk⟩⟩
  let height' : Fin (K + 1) → ℕ := Fin.lastCases (n' + 1) T.height
  let pieces' : Fin (K + 1) → Finset (Set X) := Fin.lastCases Ps_new piecesTrim
  have hheight'_pos : ∀ s, 1 ≤ height' s :=
    Fin.lastCases (by simp [height']) (fun s ↦ by simp [height', T.height_pos s])
  have hpieces'_meas : ∀ s, ∀ P ∈ pieces' s, MeasurableSet P :=
    Fin.lastCases (by simpa [pieces'] using hPs_meas) fun s P hP ↦ by
      simp only [pieces', Fin.lastCases_castSucc, piecesTrim] at hP
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
      exact (T.pieces_meas s Q hQ).diff (hKill_meas s)
  have hpieces'_disj : ∀ s, ((pieces' s) : Set (Set X)).PairwiseDisjoint id :=
    Fin.lastCases (by simpa [pieces'] using hPs_disj) fun s P₁ h₁ P₂ h₂ hne ↦ by
      simp only [pieces', Fin.lastCases_castSucc, piecesTrim, Finset.mem_coe] at h₁ h₂
      obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨Q₂, hQ₂, rfl⟩ := Finset.mem_image.mp h₂
      exact (T.pieces_disj s hQ₁ hQ₂ fun h ↦ hne (congrArg (· \ Kill s) h)).mono
        Set.sdiff_subset Set.sdiff_subset
  let word' : ∀ (s : Fin (K + 1)) (_ : pieces' s), Fin (height' s) → Set X :=
    Fin.lastCases
      (motive := fun s ↦ pieces' s → Fin (height' s) → Set X)
      (fun P j ↦ wordNew ⟨P.val, by simpa [pieces'] using P.property⟩
        ⟨j.val, by simpa [height'] using j.isLt⟩)
      (fun s P' j ↦ T.word s (origP s ⟨P'.val, by simpa [pieces'] using P'.property⟩)
        ⟨j.val, by simpa [height'] using j.isLt⟩)
  have hword'_mem : ∀ s P j, word' s P j ∈ 𝒰 :=
    Fin.lastCases
      (fun P j ↦ by
        simp only [word', Fin.lastCases_last]
        exact hwordNew_mem _ _)
      (fun s P' j ↦ by
        simp only [word', Fin.lastCases_castSucc]
        exact T.word_mem s _ _)
  have hpiece'_sub : ∀ s (P : pieces' s) j, P.val ⊆ (e : X → X)^[j.val] ⁻¹' word' s P j :=
    Fin.lastCases
      (fun P j x hx ↦ by
        simp only [word', Fin.lastCases_last]
        let P0 : Ps_new := ⟨P.val, by simpa [pieces'] using P.property⟩
        have hxE : x ∈ Eof P0 := hPsubE P0 hx
        rw [hwordNew_eq P0] at hxE
        exact Set.mem_iInter.mp hxE ⟨j.val, by simpa [height'] using j.isLt⟩)
      (fun s P' j x hx ↦ by
        simp only [word', Fin.lastCases_castSucc]
        let P0 : piecesTrim s := ⟨P'.val, by simpa [pieces'] using P'.property⟩
        exact T.piece_sub s (origP s P0) ⟨j.val, by simpa [height'] using j.isLt⟩
          ((horigP s P0 ▸ hx).1))
  have hbase'_ret : ∀ s, Pairwise fun i j : Fin (height' s) ↦
      Disjoint ((e.symm : X → X)^[i.val] ⁻¹' (⋃ P ∈ pieces' s, P))
               ((e.symm : X → X)^[j.val] ⁻¹' (⋃ P ∈ pieces' s, P)) :=
    Fin.lastCases
      (fun i j hij ↦ by
        simp only [pieces', Fin.lastCases_last, hPs_union]
        let i0 : Fin (n' + 1) := ⟨i.val, by simpa [height'] using i.isLt⟩
        let j0 : Fin (n' + 1) := ⟨j.val, by simpa [height'] using j.isLt⟩
        have hne0 : i0 ≠ j0 := fun h ↦ hij (Fin.ext (congrArg (Fin.val (n := n' + 1)) h))
        exact hS_ret_symm hne0)
      (fun s i j hij ↦ by
        simp only [pieces', Fin.lastCases_castSucc, hTrim_base_eq]
        let i0 : Fin (T.height s) := ⟨i.val, by simpa [height'] using i.isLt⟩
        let j0 : Fin (T.height s) := ⟨j.val, by simpa [height'] using j.isLt⟩
        have hne0 : i0 ≠ j0 := fun h ↦ hij (Fin.ext (congrArg (Fin.val (n := T.height s)) h))
        exact (T.base_returnFree s hne0).mono
          (Set.preimage_mono (Set.sdiff_subset.trans (PaintedTowerFamily.base_def T s).subset))
          (Set.preimage_mono (Set.sdiff_subset.trans (PaintedTowerFamily.base_def T s).subset)))
  have hTrim_disj_new : ∀ s : Fin K,
      Disjoint (⋃ j : Fin (T.height s), (e.symm : X → X)^[j.val] ⁻¹' (T.base s \ Kill s))
        T_new := by
    intro s
    refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    obtain ⟨j, hzj⟩ := Set.mem_iUnion.mp hz1
    have hnotKill : (e.symm : X → X)^[j.val] z ∉ Kill s := hzj.2
    refine hnotKill (Set.mem_iUnion.mpr ⟨j, ?_⟩)
    change (e : X → X)^[j.val] ((e.symm : X → X)^[j.val] z) ∈ T_new
    have hrinv : Function.LeftInverse (e : X → X) (e.symm : X → X) := e.right_inv
    rwa [hrinv.iterate j.val z]
  have htowers'_disj : Pairwise fun s₁ s₂ : Fin (K + 1) ↦
      Disjoint (⋃ j : Fin (height' s₁), (e.symm : X → X)^[j.val] ⁻¹' (⋃ P ∈ pieces' s₁, P))
               (⋃ j : Fin (height' s₂), (e.symm : X → X)^[j.val] ⁻¹' (⋃ P ∈ pieces' s₂, P)) := by
    refine Fin.lastCases ?_ ?_
    · refine Fin.lastCases (fun hne ↦ absurd rfl hne) fun s₂ _ ↦ ?_
      simp only [height', pieces', Fin.lastCases_last, Fin.lastCases_castSucc,
        hPs_union, hTrim_base_eq]
      refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
      obtain ⟨j₁, hj₁⟩ := Set.mem_iUnion.mp hz1
      obtain ⟨j₂, hj₂⟩ := Set.mem_iUnion.mp hz2
      exact Set.disjoint_left.mp (hTrim_disj_new s₂)
        (Set.mem_iUnion.mpr ⟨⟨j₂.val, by simpa using j₂.isLt⟩, hj₂⟩)
        (Set.mem_iUnion.mpr ⟨⟨j₁.val, by simpa using j₁.isLt⟩, hj₁⟩)
    · intro s₁
      refine Fin.lastCases (fun _ ↦ ?_) (fun s₂ hne ↦ ?_)
      · simp only [height', pieces', Fin.lastCases_last, Fin.lastCases_castSucc,
          hPs_union, hTrim_base_eq]
        refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
        obtain ⟨j₁, hj₁⟩ := Set.mem_iUnion.mp hz1
        obtain ⟨j₂, hj₂⟩ := Set.mem_iUnion.mp hz2
        exact Set.disjoint_left.mp (hTrim_disj_new s₁)
          (Set.mem_iUnion.mpr ⟨⟨j₁.val, by simpa using j₁.isLt⟩, hj₁⟩)
          (Set.mem_iUnion.mpr ⟨⟨j₂.val, by simpa using j₂.isLt⟩, hj₂⟩)
      · simp only [height', pieces', Fin.lastCases_castSucc, hTrim_base_eq]
        have hsne : s₁ ≠ s₂ := fun h ↦ hne (congrArg Fin.castSucc h)
        refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
        obtain ⟨j₁, hj₁⟩ := Set.mem_iUnion.mp hz1
        obtain ⟨j₂, hj₂⟩ := Set.mem_iUnion.mp hz2
        exact Set.disjoint_left.mp (T.towers_disj hsne)
          (Set.mem_iUnion.mpr ⟨⟨j₁.val, by simpa using j₁.isLt⟩,
            (PaintedTowerFamily.base_def T s₁ ▸ hj₁.1 : _ ∈ ⋃ P ∈ T.pieces s₁, P)⟩)
          (Set.mem_iUnion.mpr ⟨⟨j₂.val, by simpa using j₂.isLt⟩,
            (PaintedTowerFamily.base_def T s₂ ▸ hj₂.1 : _ ∈ ⋃ P ∈ T.pieces s₂, P)⟩)
  let T' : PaintedTowerFamily e 𝒰 (K + 1) :=
    { height := height'
      height_pos := hheight'_pos
      pieces := pieces'
      pieces_meas := hpieces'_meas
      pieces_disj := hpieces'_disj
      word := word'
      word_mem := hword'_mem
      piece_sub := hpiece'_sub
      base_returnFree := hbase'_ret
      towers_disj := htowers'_disj }
  refine ⟨T', fun s ↦ by simp [T', height'], ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    rw [PaintedTowerFamily.base_def]
    simp only [T', pieces', Fin.lastCases_castSucc, hTrim_base_eq]
    exact Set.sdiff_subset
  · simpa [T', height'] using hnB
  · refine Fin.lastCases ?_ fun s ↦ ?_
    · simp only [T', pieces', height', Fin.lastCases_last]
      exact (Nat.cast_le.mpr hPs_card).trans h𝒢_card
    · simp only [T', pieces', height', Fin.lastCases_castSucc, piecesTrim]
      exact (Nat.cast_le.mpr Finset.card_image_le).trans (hcard_prev s)
  · intro s
    have hpos_h : (0 : ℝ) < T'.height s := Nat.cast_pos.mpr (T'.height_pos s)
    have hdisj_r :
        ((Finset.univ : Finset (Fin (T'.height s))) : Set (Fin (T'.height s))).PairwiseDisjoint
        (fun j : Fin (T'.height s) ↦ (e.symm : X → X)^[j.val] ⁻¹' T'.base s) :=
      fun _ _ _ _ hne ↦ T'.base_returnFree s hne
    have hmeas_r : ∀ j ∈ (Finset.univ : Finset (Fin (T'.height s))),
        MeasurableSet ((e.symm : X → X)^[j.val] ⁻¹' T'.base s) := fun j _ ↦
      e.symm.measurable.iterate j.val (T'.measurableSet_base s)
    have hbi := measureReal_biUnion_finset (μ := μ) hdisj_r hmeas_r
    have hcongr : ∑ j : Fin (T'.height s), μ.real ((e.symm : X → X)^[j.val] ⁻¹' T'.base s) =
        (T'.height s : ℝ) * μ.real (T'.base s) := by
      have hterm : ∀ j : Fin (T'.height s),
          μ.real ((e.symm : X → X)^[j.val] ⁻¹' T'.base s) = μ.real (T'.base s) := fun j ↦ by
        have hpre := (hmp_symm.iterate j.val).measure_preimage
          (T'.measurableSet_base s).nullMeasurableSet
        simp [Measure.real, hpre]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hle1 : (T'.height s : ℝ) * μ.real (T'.base s) ≤ 1 :=
      hcongr.symm.trans_le (hbi.symm.trans_le
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ))
    exact (le_div_iff₀' hpos_h).mpr hle1
  · let Bdry1 : Set X := ⋃ d ∈ Finset.range M_prev, (e : X → X)^[d] ⁻¹' S_new
    let Bdry2 : Set X := ⋃ t ∈ Finset.range M_prev, (e.symm : X → X)^[n' + 1 + t] ⁻¹' S_new
    have hTnew_sub_T' : T_new ⊆ T'.covered := fun z hz ↦ by
      rw [PaintedTowerFamily.mem_covered_iff]
      refine ⟨Fin.last K, ?_⟩
      rw [PaintedTowerFamily.mem_tower_iff, PaintedTowerFamily.base_def]
      simp only [T', height', pieces', Fin.lastCases_last, hPs_union]
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
      exact ⟨⟨j.val, by simp [j.isLt]⟩, hj⟩
    have hloss_sub : (T.covered ∪ (T_new ∩ Uncov)) ⊆ T'.covered ∪ (Bdry1 ∪ Bdry2) := by
      intro z hz
      by_cases hzT' : z ∈ T'.covered
      · exact Or.inl hzT'
      rcases hz with hzOld | ⟨hzNew, -⟩
      · have hz_not_new : z ∉ T_new := fun h ↦ hzT' (hTnew_sub_T' h)
        obtain ⟨s, hzs⟩ := (PaintedTowerFamily.mem_covered_iff T).mp hzOld
        obtain ⟨i, hzi⟩ := (PaintedTowerFamily.mem_tower_iff T s).mp hzs
        let x : X := (e.symm : X → X)^[i.val] z
        have hx_base : x ∈ T.base s := hzi
        have his_le_M : T.height s ≤ M_prev :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
        have hx_kill : x ∈ Kill s := by
          by_contra hnk
          refine hzT' ((PaintedTowerFamily.mem_covered_iff T').mpr ⟨Fin.castSucc s, ?_⟩)
          rw [PaintedTowerFamily.mem_tower_iff, PaintedTowerFamily.base_def]
          simp only [T', height', pieces', Fin.lastCases_castSucc, hTrim_base_eq]
          exact ⟨⟨i.val, by simp [i.isLt]⟩, hx_base, hnk⟩
        obtain ⟨i', hi'⟩ := Set.mem_iUnion.mp hx_kill
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hi'
        let y : X := (e.symm : X → X)^[j.val] ((e : X → X)^[i'.val] x)
        have hyS : y ∈ S_new := hj
        have hlinv : Function.LeftInverse (e.symm : X → X) (e : X → X) := e.left_inv
        have hrinv : Function.LeftInverse (e : X → X) (e.symm : X → X) := e.right_inv
        have hz_eq : z = (e : X → X)^[i.val] x := (hrinv.iterate i.val z).symm
        have hey_eq : (e : X → X)^[j.val] y = (e : X → X)^[i'.val] x :=
          hrinv.iterate j.val ((e : X → X)^[i'.val] x)
        by_cases hcmp : i.val + j.val < i'.val
        · let d : ℕ := i'.val - (i.val + j.val)
          have hd_lt : d < M_prev := by have := i'.isLt; omega
          have hedz : (e : X → X)^[d] z = y := by
            have h1 : (e : X → X)^[j.val] ((e : X → X)^[d] z) = (e : X → X)^[j.val] y := by
              rw [hey_eq, hz_eq, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
              congr 1; omega
            exact (e.injective.iterate j.val) h1
          exact Or.inr (Or.inl (Set.mem_iUnion₂.mpr ⟨d, Finset.mem_range.mpr hd_lt,
            by simpa [hedz] using hyS⟩))
        · have hge : i'.val ≤ i.val + j.val := not_lt.mp hcmp
          let m : ℕ := i.val + j.val - i'.val
          have hzm : (e.symm : X → X)^[m] z = y := by
            have h1 : (e : X → X)^[i'.val] ((e : X → X)^[m] y) = (e : X → X)^[i'.val] z := by
              calc (e : X → X)^[i'.val] ((e : X → X)^[m] y)
                  = (e : X → X)^[i'.val + m] y := (Function.iterate_add_apply _ _ _ _).symm
                _ = (e : X → X)^[i.val + j.val] y := by congr 1; omega
                _ = (e : X → X)^[i.val] ((e : X → X)^[j.val] y) :=
                    Function.iterate_add_apply _ _ _ _
                _ = (e : X → X)^[i.val] ((e : X → X)^[i'.val] x) := by rw [hey_eq]
                _ = (e : X → X)^[i'.val] ((e : X → X)^[i.val] x) := by
                    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]
                _ = (e : X → X)^[i'.val] z := by rw [← hz_eq]
            have hmy : (e : X → X)^[m] y = z := (e.injective.iterate i'.val) h1
            rw [← hmy, hlinv.iterate m y]
          by_cases hm_lt : m < n' + 1
          · exact absurd (Set.mem_iUnion.mpr ⟨⟨m, hm_lt⟩, by simpa [hzm] using hyS⟩) hz_not_new
          · let t : ℕ := m - (n' + 1)
            have ht_lt : t < M_prev := by have := i.isLt; have := j.isLt; omega
            have hmt : n' + 1 + t = m := by omega
            exact Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨t, Finset.mem_range.mpr ht_lt,
              by simpa [hmt, hzm] using hyS⟩))
      · exact absurd (hTnew_sub_T' hzNew) hzT'
    have hBdry1_le : μ.real Bdry1 ≤ (M_prev : ℝ) * μ.real S_new := by
      calc μ.real Bdry1
          ≤ ∑ d ∈ Finset.range M_prev, μ.real ((e : X → X)^[d] ⁻¹' S_new) :=
            measureReal_biUnion_finset_le _ _
        _ = ∑ _d ∈ Finset.range M_prev, μ.real S_new := Finset.sum_congr rfl fun d _ ↦ by
            have hpre := (hmp.iterate d).measure_preimage hS_meas.nullMeasurableSet
            simp [Measure.real, hpre]
        _ = (M_prev : ℝ) * μ.real S_new := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hBdry2_le : μ.real Bdry2 ≤ (M_prev : ℝ) * μ.real S_new := by
      calc μ.real Bdry2
          ≤ ∑ t ∈ Finset.range M_prev, μ.real ((e.symm : X → X)^[n' + 1 + t] ⁻¹' S_new) :=
            measureReal_biUnion_finset_le _ _
        _ = ∑ _t ∈ Finset.range M_prev, μ.real S_new := Finset.sum_congr rfl fun t _ ↦ by
            have hpre := (hmp_symm.iterate (n' + 1 + t)).measure_preimage hS_meas.nullMeasurableSet
            simp [Measure.real, hpre]
        _ = (M_prev : ℝ) * μ.real S_new := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hgain_ge : (ε / 2) * ((n' + 1 : ℕ) : ℝ) * μ.real S_new ≤ μ.real (T_new ∩ Uncov) := by
      have hdisj_gu :
          ((Finset.univ : Finset (Fin (n' + 1))) : Set (Fin (n' + 1))).PairwiseDisjoint
          (fun j : Fin (n' + 1) ↦ ((e.symm : X → X)^[j.val] ⁻¹' S_new) ∩ Uncov) :=
        fun _ _ _ _ hne ↦ (hS_ret_symm hne).mono Set.inter_subset_left Set.inter_subset_left
      have hmeas_gu : ∀ j ∈ (Finset.univ : Finset (Fin (n' + 1))),
          MeasurableSet (((e.symm : X → X)^[j.val] ⁻¹' S_new) ∩ Uncov) := fun j _ ↦
        (e.symm.measurable.iterate j.val hS_meas).inter hUncov_meas
      have heq_gu : (⋃ j ∈ (Finset.univ : Finset (Fin (n' + 1))),
          ((e.symm : X → X)^[j.val] ⁻¹' S_new) ∩ Uncov) = T_new ∩ Uncov := by
        ext z; simp [T_new, Set.mem_iUnion]
      have hsum_rungs : μ.real (T_new ∩ Uncov) =
          ∑ j : Fin (n' + 1), μ.real (S_new ∩ (e : X → X)^[j.val] ⁻¹' Uncov) := by
        have hbi := measureReal_biUnion_finset (μ := μ) hdisj_gu hmeas_gu
        rw [heq_gu] at hbi; rw [hbi]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hset_eq : ((e.symm : X → X)^[j.val] ⁻¹' S_new) ∩ Uncov =
            (e.symm : X → X)^[j.val] ⁻¹' (S_new ∩ (e : X → X)^[j.val] ⁻¹' Uncov) := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_preimage]
          have hrinv : Function.LeftInverse (e : X → X) (e.symm : X → X) := e.right_inv
          rw [hrinv.iterate j.val z]
        have hpre := (hmp_symm.iterate j.val).measure_preimage
          (hS_meas.inter (e.measurable.iterate j.val hUncov_meas)).nullMeasurableSet
        rw [hset_eq]
        simpa [Measure.real] using congrArg ENNReal.toReal hpre
      let fn : Fin (n' + 1) → X → ℝ := fun j x ↦
        (S_new ∩ (e : X → X)^[j.val] ⁻¹' Uncov).indicator (1 : X → ℝ) x
      have hfn_int : ∀ j : Fin (n' + 1), Integrable (fn j) μ := fun j ↦
        (integrable_const (1 : ℝ)).indicator
          (hS_meas.inter (e.measurable.iterate j.val hUncov_meas))
      have hint_each : ∀ j : Fin (n' + 1), ∫ x, fn j x ∂μ =
          μ.real (S_new ∩ (e : X → X)^[j.val] ⁻¹' Uncov) := fun j ↦ by
        simp [fn, hS_meas.inter (e.measurable.iterate j.val hUncov_meas)]
      have hptwise_ge : ∀ x : X,
          S_new.indicator (fun _ ↦ (ε / 2) * ((n' + 1 : ℕ) : ℝ)) x ≤
            ∑ j : Fin (n' + 1), fn j x := by
        intro x
        by_cases hxS : x ∈ S_new
        · rw [Set.indicator_of_mem hxS]
          have hxB : ε / 2 ≤ birkhoffAverage ℝ e (Uncov.indicator 1) (n' + 1) x :=
            (hS_sub_good hxS).2 (n' + 1) hnN0
          have hn_pos : (0 : ℝ) < (n' + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n')
          have hbirk_eq : ∑ j : Fin (n' + 1), fn j x =
              birkhoffSum e (Uncov.indicator (1 : X → ℝ)) (n' + 1) x := by
            rw [birkhoffSum, Finset.sum_range]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hju : (e : X → X)^[j.val] x ∈ Uncov
            · have hmem : x ∈ S_new ∩ (e : X → X)^[j.val] ⁻¹' Uncov := ⟨hxS, hju⟩
              simp [fn, Set.indicator_of_mem hmem, Set.indicator_of_mem hju]
            · have hmem : x ∉ S_new ∩ (e : X → X)^[j.val] ⁻¹' Uncov := fun h ↦ hju h.2
              simp [fn, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hju]
          rw [hbirk_eq]
          have havg : (((n' + 1 : ℕ) : ℝ))⁻¹ *
              birkhoffSum e (Uncov.indicator (1 : X → ℝ)) (n' + 1) x ≥ ε / 2 := by
            simpa [birkhoffAverage, smul_eq_mul] using hxB
          have := mul_le_mul_of_nonneg_left havg hn_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, mul_comm] at this
        · rw [Set.indicator_of_notMem hxS, Finset.sum_eq_zero]
          intro j _
          have hmem : x ∉ S_new ∩ (e : X → X)^[j.val] ⁻¹' Uncov := fun h ↦ hxS h.1
          simp [fn, Set.indicator_of_notMem hmem]
      have hsum_int : ∀ s : Finset (Fin (n' + 1)),
          Integrable (fun x ↦ ∑ j ∈ s, fn j x) μ := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hfn_int a).add ih
      have hint_sum : ∀ s : Finset (Fin (n' + 1)),
          ∫ x, (∑ j ∈ s, fn j x) ∂μ = ∑ j ∈ s, ∫ x, fn j x ∂μ := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          rw [integral_add (hfn_int a) (hsum_int s), ih]
      have hint_le := integral_mono ((integrable_const _).indicator hS_meas) (hsum_int Finset.univ)
        hptwise_ge
      rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_comm (μ.real S_new),
        hint_sum Finset.univ] at hint_le
      simpa only [hint_each, hsum_rungs] using hint_le
    have hdisj_old_new : Disjoint T.covered (T_new ∩ Uncov) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1
    have hsum_union : μ.real T.covered + μ.real (T_new ∩ Uncov) ≤
        μ.real T'.covered + 2 * (M_prev : ℝ) * μ.real S_new := by
      have h1 : μ.real (T.covered ∪ (T_new ∩ Uncov)) =
          μ.real T.covered + μ.real (T_new ∩ Uncov) :=
        measureReal_union hdisj_old_new (hTnew_meas.inter hUncov_meas)
      have h2 : μ.real (T.covered ∪ (T_new ∩ Uncov)) ≤
          μ.real T'.covered + (μ.real Bdry1 + μ.real Bdry2) :=
        (measureReal_mono hloss_sub).trans
          ((measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _))
      linarith
    have hS_nn : 0 ≤ μ.real S_new := measureReal_nonneg
    have hnet_gain : (ε / 4) * ((n' + 1 : ℕ) : ℝ) * μ.real S_new ≤
        μ.real (T_new ∩ Uncov) - 2 * (M_prev : ℝ) * μ.real S_new := by
      have hbdry_prod : 2 * (M_prev : ℝ) * μ.real S_new ≤
          (ε / 4) * ((n' + 1 : ℕ) : ℝ) * μ.real S_new :=
        mul_le_mul_of_nonneg_right hn_bdry hS_nn
      linarith
    have hconst_gain : ε * α / 8 ≤ (ε / 4) * ((n' + 1 : ℕ) : ℝ) * μ.real S_new := by
      have hn_pos : (0 : ℝ) < (n' + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n')
      calc ε * α / 8
          = (ε / 4) * ((n' + 1 : ℕ) : ℝ) * (α / (2 * ((n' + 1 : ℕ) : ℝ))) := by
            field_simp; norm_num
        _ ≤ (ε / 4) * ((n' + 1 : ℕ) : ℝ) * μ.real S_new :=
            mul_le_mul_of_nonneg_left hS_ge (by positivity)
    linarith

/-! ### Section 2: Monotonicity of `negMulLog` Near `0` and `1`, and Shapira's Formula -/

/-- `Real.negMulLog` is monotone on `[0, 1 / 3]`. -/
private lemma negMulLog_mono_on_third {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 3) :
    Real.negMulLog s ≤ Real.negMulLog t := by
  by_cases hs0 : s = 0
  · rw [hs0, Real.negMulLog_zero]
    exact Real.negMulLog_nonneg (by linarith) (by linarith)
  · by_cases hst_eq : s = t
    · rw [hst_eq]
    · have hderiv_pos : ∀ x ∈ interior (Set.Icc s t), 0 < deriv Real.negMulLog x := by
        rw [interior_Icc]
        intro x ⟨hxs, hxt⟩
        have hx_pos : 0 < x := lt_of_le_of_lt hs hxs
        rw [Real.deriv_negMulLog hx_pos.ne']
        have hx_lt : x < Real.exp (-1) := by
          rw [Real.exp_neg]
          have : (1 : ℝ) / 3 < (Real.exp 1)⁻¹ := by
            rw [one_div]
            exact inv_strictAnti₀ (Real.exp_pos 1) Real.exp_one_lt_three
          linarith
        have hlog_lt : Real.log x < -1 := by
          have := Real.log_lt_log hx_pos hx_lt
          rwa [Real.log_exp] at this
        linarith
      exact monotoneOn_of_deriv_nonneg (convex_Icc s t)
        Real.continuous_negMulLog.continuousOn
        (fun x hx ↦ (Real.differentiableAt_negMulLog
          (lt_of_le_of_lt hs (interior_Icc (a := s) (b := t) ▸ hx).1).ne').differentiableWithinAt)
        (fun x hx ↦ (hderiv_pos x hx).le)
        (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst

/-- `Real.negMulLog` is antitone on `[1 / 2, 1]`. -/
private lemma negMulLog_anti_on_half {s t : ℝ} (hs : 1 / 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Real.negMulLog t ≤ Real.negMulLog s := by
  by_cases hst_eq : s = t
  · rw [hst_eq]
  · have hderiv_neg : ∀ x ∈ interior (Set.Icc s t), deriv Real.negMulLog x ≤ 0 := by
      rw [interior_Icc]
      intro x ⟨hxs, _⟩
      have hx_pos : 0 < x := by linarith
      rw [Real.deriv_negMulLog hx_pos.ne']
      have hx_gt : Real.exp (-1) < x := by
        rw [Real.exp_neg]
        have : (Real.exp 1)⁻¹ < (1 : ℝ) / 2 := by
          rw [one_div, inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)]
          exact Real.exp_one_gt_two
        linarith
      have hlog_gt : -1 < Real.log x := by
        have := Real.log_lt_log (Real.exp_pos _) hx_gt
        rwa [Real.log_exp] at this
      linarith
    exact antitoneOn_of_deriv_nonpos (convex_Icc s t)
      Real.continuous_negMulLog.continuousOn
      (fun x hx ↦ (Real.differentiableAt_negMulLog
        (by have := (interior_Icc (a := s) (b := t) ▸ hx).1; linarith)).differentiableWithinAt)
      hderiv_neg
      (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst

/-- Multi-stage induction: after at most `R = Nat.ceil (8 / (ε * α)) + 1` steps, starting from
`PaintedTowerFamily.empty`, we obtain `K ≤ R` and `T : PaintedTowerFamily e 𝒰 K` with
`1 - ε < μ.real T.covered`, `B_min ≤ T.height s`, `((T.pieces s).card : ℝ) ≤ exp(c * T.height s)`,
and `μ.real (T.base s) ≤ 1 / (T.height s : ℝ)` for every `s : Fin K`. -/
private lemma exists_paintedTowerFamily_covered_gt [MeasurableSpace.CountablySeparated X]
    {μ : Measure X} [IsProbabilityMeasure μ] {e : X ≃ᵐ X} (hErg : Ergodic e μ)
    (hatom : ∀ x : X, μ {x} = 0) {𝒰 : Set (Set X)} (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    {δ : ℝ≥0∞} (hδ1 : δ < 1) {c : ℝ}
    (hfreq : ∃ᶠ n : ℕ in atTop,
      (katokOpenCoverMincard μ e n 𝒰 δ : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (c * n)))
    {ε : ℝ} (hε : 0 < ε) (R : ℕ)
    (hR : 1 < (R : ℝ) * (ε * ((1 - δ).toReal / 2) / 8)) (B_min : ℕ) :
    ∃ (K : ℕ) (T : PaintedTowerFamily e 𝒰 K),
      K ≤ R ∧
      1 - ε < μ.real T.covered ∧
      (∀ s : Fin K, B_min ≤ T.height s) ∧
      (∀ s : Fin K, ((T.pieces s).card : ℝ) ≤ Real.exp (c * T.height s)) ∧
      (∀ s : Fin K, μ.real (T.base s) ≤ 1 / (T.height s : ℝ)) := by
  classical
  let α : ℝ := (1 - δ).toReal / 2
  let step : ℝ := ε * α / 8
  -- Prove by induction on `m : ℕ` (`0 ≤ m ≤ R`): either we already found `K ≤ m` with
  -- `1 - ε < μ.real T.covered`, OR there exists `T : PaintedTowerFamily e 𝒰 m` with
  -- `(m : ℝ) * step ≤ μ.real T.covered` (and the height/card/base invariants)!
  have hind : ∀ m : ℕ,
      (∃ (K : ℕ) (T : PaintedTowerFamily e 𝒰 K),
        K ≤ m ∧ 1 - ε < μ.real T.covered ∧
        (∀ s : Fin K, B_min ≤ T.height s) ∧
        (∀ s : Fin K, ((T.pieces s).card : ℝ) ≤ Real.exp (c * T.height s)) ∧
        (∀ s : Fin K, μ.real (T.base s) ≤ 1 / (T.height s : ℝ))) ∨
      (∃ T : PaintedTowerFamily e 𝒰 m,
        (m : ℝ) * step ≤ μ.real T.covered ∧
        (∀ s : Fin m, B_min ≤ T.height s) ∧
        (∀ s : Fin m, ((T.pieces s).card : ℝ) ≤ Real.exp (c * T.height s)) ∧
        (∀ s : Fin m, μ.real (T.base s) ≤ 1 / (T.height s : ℝ))) := by
    intro m
    induction m with
    | zero =>
      right
      refine ⟨PaintedTowerFamily.empty e 𝒰, ?_, fun s ↦ s.elim0, fun s ↦ s.elim0, fun s ↦ s.elim0⟩
      simp
    | succ m ih =>
      rcases ih with ⟨K, T, hKm, hcov, hh, hc_inv, hb_inv⟩ | ⟨T, hmeas, hh, hc_inv, hb_inv⟩
      · exact Or.inl ⟨K, T, hKm.trans (Nat.le_succ m), hcov, hh, hc_inv, hb_inv⟩
      · by_cases hdone : 1 - ε < μ.real T.covered
        · exact Or.inl ⟨m, T, Nat.le_succ m, hdone, hh, hc_inv, hb_inv⟩
        · right
          obtain ⟨T', hht_eq, _, hB_last, hcard', hbase', hgain⟩ :=
            T.upgrade_step hErg hatom h𝒰_meas hδ1 hfreq hε hc_inv (not_lt.mp hdone) B_min
          refine ⟨T', ?_, ?_, hcard', hbase'⟩
          · push_cast; dsimp only [step, α] at hmeas ⊢; linarith
          · exact Fin.lastCases hB_last fun s ↦ hht_eq s ▸ hh s
  rcases hind R with ⟨K, T, hKR, hcov, hh, hc_inv, hb_inv⟩ | ⟨T, hmeas, _, _, _⟩
  · exact ⟨K, T, hKR, hcov, hh, hc_inv, hb_inv⟩
  · exfalso
    have hle1 : μ.real T.covered ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    dsimp only [step, α] at hmeas
    linarith

/-- **Shapira's cover-entropy lower bound**: on a countably separated probability space (in
particular any `StandardBorelSpace` or metric Borel space), for any measurable-equivalence ergodic
transformation `e : X ≃ᵐ X`, any finite measurable cover `𝒰` of `Set.univ`, and any `δ < 1`,
`ENNReal.ofReal (openCoverMeasureEntropy e μ 𝒰) ≤ katokOpenCoverLowerEntropy μ e 𝒰 δ`. -/
theorem openCoverMeasureEntropy_le_katokOpenCoverLowerEntropy
    [MeasurableSpace.CountablySeparated X] {μ : Measure X} [IsProbabilityMeasure μ] {e : X ≃ᵐ X}
    (hErg : Ergodic e μ) {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite)
    (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U) (h𝒰_cov : IsSetCover Set.univ 𝒰)
    {δ : ℝ≥0∞} (hδ1 : δ < 1) :
    ENNReal.ofReal (openCoverMeasureEntropy e μ 𝒰) ≤ katokOpenCoverLowerEntropy μ e 𝒰 δ := by
  classical
  have : MeasurableSingletonClass X :=
    MeasurableSpace.measurableSingletonClass_of_countablySeparated
  have hmp : MeasurePreserving e μ μ := hErg.toMeasurePreserving
  obtain ⟨ξ₀, hξ₀_meas, hξ₀_ref⟩ := exists_measurable_finpartition_refining h𝒰_fin h𝒰_meas h𝒰_cov
  -- Atomic branch: `μ` is supported on a finite orbit `F`, so `openCoverMeasureEntropy e μ 𝒰 = 0`.
  by_cases hatom : ∃ x₀ : X, μ {x₀} ≠ 0
  · obtain ⟨x₀, hx₀⟩ := hatom
    obtain ⟨F, hF_meas, hF1⟩ := exists_finset_measure_eq_one_of_atom hErg hx₀
    have h0 := dynamicalPartitionEntropy_eq_zero_of_measure_finset_eq_one hmp hF_meas hF1
      ξ₀ hξ₀_meas
    have hcov0 : openCoverMeasureEntropy e μ 𝒰 ≤ 0 := by
      rw [openCoverMeasureEntropy_def]
      have hbnd0 : BddBelow {v | ∃ ξ : Finpartition (Set.univ : Set X),
          (∀ C ∈ ξ.parts, MeasurableSet C) ∧ IsCoverRefinement (ξ.parts : Set (Set X)) 𝒰 ∧
          v = dynamicalPartitionEntropy (e : X → X) μ ξ} := by
        refine ⟨0, ?_⟩
        rintro _ ⟨ξ, _, _, rfl⟩
        exact dynamicalPartitionEntropy_nonneg (e : X → X) ξ
      exact (csInf_le hbnd0 ⟨ξ₀, hξ₀_meas, hξ₀_ref, rfl⟩).trans_eq h0
    rw [ENNReal.ofReal_eq_zero.mpr hcov0]
    exact zero_le
  -- Non-atomic branch: multi-stage Ornstein–Weiss / Shapira painted tower argument!
  push Not at hatom
  -- If `katokOpenCoverLowerEntropy μ e 𝒰 δ = ⊤`, the inequality is trivial.
  by_cases htop : katokOpenCoverLowerEntropy μ e 𝒰 δ = ⊤
  · rw [htop]; exact le_top
  -- Otherwise, let `L := (katokOpenCoverLowerEntropy μ e 𝒰 δ).toReal ≥ 0`.
  let L : ℝ := (katokOpenCoverLowerEntropy μ e 𝒰 δ).toReal
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hL_eq : ENNReal.ofReal L = katokOpenCoverLowerEntropy μ e 𝒰 δ :=
    ENNReal.ofReal_toReal htop
  rw [← hL_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  -- Show `openCoverMeasureEntropy e μ 𝒰 ≤ L` by showing `≤ L + η` for every `η > 0`!
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let c : ℝ := L + η / 2
  have hc_nn : 0 ≤ c := by positivity
  -- Show `expGrowthInf < c`, so `katokOpenCoverMincard μ e n 𝒰 δ ≤ exp(c * n)` frequently!
  have hfreq : ∃ᶠ n : ℕ in atTop,
      (katokOpenCoverMincard μ e n 𝒰 δ : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (c * n)) := by
    have hlt_c : expGrowthInf (fun n ↦ (katokOpenCoverMincard μ e n 𝒰 δ : ℝ≥0∞)) < (c : EReal) := by
      have h1 : expGrowthInf (fun n ↦ (katokOpenCoverMincard μ e n 𝒰 δ : ℝ≥0∞)) ≤ (L : EReal) := by
        set x_er := expGrowthInf (fun n ↦ (katokOpenCoverMincard μ e n 𝒰 δ : ℝ≥0∞))
        by_cases hx_nn : 0 ≤ x_er
        · have hcoe : x_er = ((katokOpenCoverLowerEntropy μ e 𝒰 δ : ℝ≥0∞) : EReal) := by
            rw [katokOpenCoverLowerEntropy_def, EReal.coe_toENNReal hx_nn]
          rw [hcoe, ← hL_eq, EReal.coe_ennreal_ofReal, max_eq_left hL_nn]
        · exact (not_le.mp hx_nn).le.trans (EReal.coe_nonneg.mpr hL_nn)
      exact lt_of_le_of_lt h1 (EReal.coe_lt_coe_iff.mpr (by dsimp only [c]; linarith))
    refine (ExpGrowth.frequently_le_exp hlt_c).mono fun n hn ↦ ?_
    have heq_er : EReal.exp ((c : EReal) * (n : EReal)) = ENNReal.ofReal (Real.exp (c * n)) := by
      rw [show (c : EReal) * (n : EReal) = ((c * (n : ℝ) : ℝ) : EReal) by norm_cast, EReal.exp_coe]
    rwa [heq_er] at hn
  -- Choose `ε > 0` small enough by continuity of `err(t)` at `t = 0`:
  let Ucard : ℕ := max h𝒰_fin.toFinset.card 1
  let errFn : ℝ → ℝ := fun t ↦
    Real.negMulLog (1 - 2 * t) + t * Real.log Ucard + Real.negMulLog t
  have hcont_err : Continuous errFn := by fun_prop
  have herr0 : errFn 0 = 0 := by simp [errFn]
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp
    (hcont_err.tendsto 0 |>.eventually (gt_mem_nhds (herr0 ▸ show 0 < η / 4 by positivity)))
  let ε : ℝ := min (r₀ / 2) (1 / 6)
  have hε_pos : 0 < ε := lt_min (half_pos hr₀_pos) (by norm_num)
  have hε_sixth : ε ≤ 1 / 6 := min_le_right _ _
  have herr_ε : errFn ε < η / 4 := hr₀ <| by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos)
  -- Define `R` so `1 < R * (ε * α / 8)`!
  have hrem_pos : 0 < 1 - δ := tsub_pos_of_lt hδ1
  let α : ℝ := (1 - δ).toReal / 2
  have hα_pos : 0 < α := div_pos (ENNReal.toReal_pos hrem_pos.ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)) zero_lt_two
  let step : ℝ := ε * α / 8
  have hstep_pos : 0 < step := by positivity
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (1 / step)
  let R : ℕ := max R₀ 1
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (le_max_right R₀ 1)
  have hR_gt : 1 < (R : ℝ) * (ε * ((1 - δ).toReal / 2) / 8) := by
    have h1 : 1 / step < (R : ℝ) := lt_of_lt_of_le hR₀ (Nat.cast_le.mpr (le_max_left R₀ 1))
    exact (div_lt_iff₀ hstep_pos).mp h1
  -- Choose `B_min ≥ 3` so large that `1 / B_min < ε / R` AND `negMulLog (1 / B_min) < η / (4 * R)`!
  have htend_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htend_nml : Tendsto (fun n : ℕ ↦ Real.negMulLog (1 / (n : ℝ))) atTop (𝓝 0) := by
    have hcomp := (Real.continuous_negMulLog.tendsto 0).comp htend_inv
    rwa [Real.negMulLog_zero] at hcomp
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp <|
    (htend_nml.eventually (gt_mem_nhds (show 0 < η / (4 * (R : ℝ)) by positivity))).and
    (htend_inv.eventually (gt_mem_nhds (show 0 < ε / (R : ℝ) by positivity)))
  let B_min : ℕ := max B₀ 3
  have hB_nml : Real.negMulLog (1 / (B_min : ℝ)) < η / (4 * (R : ℝ)) :=
    (hB₀ B_min (le_max_left _ _)).1
  have hB_inv : 1 / (B_min : ℝ) < ε / (R : ℝ) :=
    (hB₀ B_min (le_max_left _ _)).2
  have hB_ge3 : 3 ≤ B_min := le_max_right _ _
  -- Run the multi-stage induction!
  obtain ⟨K, T, hKR, hcov_gt, hht_ge, hcard_K, hbase_le⟩ :=
    exists_paintedTowerFamily_covered_gt hErg hatom h𝒰_meas hδ1 hfreq hε_pos R hR_gt B_min
  -- Extract the painted partition `ξ` refining `𝒰`!
  obtain ⟨ξ, hξ_meas, hξ_ref, hξ_ent⟩ :=
    T.exists_finpartition_entropy_le hmp h𝒰_fin h𝒰_meas h𝒰_cov hc_nn hcard_K
  -- Bound the error terms in `hξ_ent`!
  have hbase_each_lt : ∀ s : Fin K, μ.real (T.base s) ≤ 1 / (B_min : ℝ) := fun s ↦
    (hbase_le s).trans (one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (hht_ge s)))
  have hBmin_third : 1 / (B_min : ℝ) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hB_ge3)
  have hsum_base_nml : ∑ s : Fin K, Real.negMulLog (μ.real (T.base s)) ≤ η / 4 := by
    calc ∑ s : Fin K, Real.negMulLog (μ.real (T.base s))
        ≤ ∑ _s : Fin K, Real.negMulLog (1 / (B_min : ℝ)) :=
          Finset.sum_le_sum fun s _ ↦
            negMulLog_mono_on_third measureReal_nonneg (hbase_each_lt s) hBmin_third
      _ = (K : ℝ) * Real.negMulLog (1 / (B_min : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (R : ℝ) * Real.negMulLog (1 / (B_min : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hKR)
            (Real.negMulLog_nonneg (by positivity) (by linarith))
      _ ≤ (R : ℝ) * (η / (4 * (R : ℝ))) := mul_le_mul_of_nonneg_left hB_nml.le hR_pos.le
      _ = η / 4 := by field_simp
  have hsum_bases_le : μ.real (⋃ s : Fin K, T.base s) ≤ ε := by
    calc μ.real (⋃ s : Fin K, T.base s)
        ≤ ∑ s : Fin K, μ.real (T.base s) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _s : Fin K, (1 / (B_min : ℝ)) := Finset.sum_le_sum fun s _ ↦ hbase_each_lt s
      _ = (K : ℝ) * (1 / (B_min : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (R : ℝ) * (1 / (B_min : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hKR) (by positivity)
      _ ≤ (R : ℝ) * (ε / (R : ℝ)) := mul_le_mul_of_nonneg_left hB_inv.le hR_pos.le
      _ = ε := by field_simp
  have hRest_ge : 1 - 2 * ε ≤ μ.real (T.covered \ ⋃ s : Fin K, T.base s) := by
    have hcov_sub : T.covered ⊆ (T.covered \ ⋃ s : Fin K, T.base s) ∪ ⋃ s : Fin K, T.base s :=
      fun x hx ↦ if hb : x ∈ ⋃ s : Fin K, T.base s then Or.inr hb else Or.inl ⟨hx, hb⟩
    have h1 : μ.real T.covered ≤
        μ.real (T.covered \ ⋃ s : Fin K, T.base s) + μ.real (⋃ s : Fin K, T.base s) :=
      (measureReal_mono hcov_sub).trans (measureReal_union_le _ _)
    linarith
  have hRest_le1 : μ.real (T.covered \ ⋃ s : Fin K, T.base s) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hRest_nml : Real.negMulLog (μ.real (T.covered \ ⋃ s : Fin K, T.base s)) ≤
      Real.negMulLog (1 - 2 * ε) :=
    negMulLog_anti_on_half (by linarith) hRest_ge hRest_le1
  have hUncov_lt : μ.real T.coveredᶜ ≤ ε := by
    rw [probReal_compl_eq_one_sub T.measurableSet_covered]; linarith
  have hUncov_nml : Real.negMulLog (μ.real T.coveredᶜ) ≤ Real.negMulLog ε :=
    negMulLog_mono_on_third measureReal_nonneg hUncov_lt (by linarith)
  have hUcard_cast : (Ucard : ℝ) = max (h𝒰_fin.toFinset.card : ℝ) 1 := by
    dsimp only [Ucard]; exact_mod_cast rfl
  have hUncov_log : μ.real T.coveredᶜ * Real.log (max (h𝒰_fin.toFinset.card : ℝ) 1) ≤
      ε * Real.log Ucard := by
    rw [← hUcard_cast]
    exact mul_le_mul_of_nonneg_right hUncov_lt
      (Real.log_nonneg (by exact_mod_cast le_max_right h𝒰_fin.toFinset.card 1))
  have hξ_final : dynamicalPartitionEntropy e μ ξ ≤ L + η := by
    dsimp only [errFn] at herr_ε
    dsimp only [c] at hξ_ent
    linarith
  rw [openCoverMeasureEntropy_def]
  have hbnd : BddBelow {v | ∃ ξ' : Finpartition (Set.univ : Set X),
      (∀ C ∈ ξ'.parts, MeasurableSet C) ∧ IsCoverRefinement (ξ'.parts : Set (Set X)) 𝒰 ∧
      v = dynamicalPartitionEntropy (e : X → X) μ ξ'} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ξ', _, _, rfl⟩
    exact dynamicalPartitionEntropy_nonneg (e : X → X) ξ'
  exact (csInf_le hbnd ⟨ξ, hξ_meas, hξ_ref, rfl⟩).trans hξ_final

/-- **Shapira's Open-Cover Entropy Formula (Lower Growth Rate)**: on a countably separated
probability space, for any ergodic measurable equivalence `e : X ≃ᵐ X`, any finite measurable cover
`𝒰` of `Set.univ`, and any `0 < δ < 1`,
`katokOpenCoverLowerEntropy μ e 𝒰 δ = ENNReal.ofReal (openCoverMeasureEntropy e μ 𝒰)`. -/
theorem katokOpenCoverLowerEntropy_eq_openCoverMeasureEntropy
    [MeasurableSpace.CountablySeparated X] {μ : Measure X} [IsProbabilityMeasure μ] {e : X ≃ᵐ X}
    (hErg : Ergodic e μ) {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite)
    (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U) (h𝒰_cov : IsSetCover Set.univ 𝒰)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    katokOpenCoverLowerEntropy μ e 𝒰 δ = ENNReal.ofReal (openCoverMeasureEntropy e μ 𝒰) :=
  le_antisymm
    ((katokOpenCoverLowerEntropy_le_upper μ e 𝒰 δ).trans
      (katokOpenCoverUpperEntropy_le_openCoverMeasureEntropy hErg h𝒰_fin h𝒰_meas h𝒰_cov hδ0))
    (openCoverMeasureEntropy_le_katokOpenCoverLowerEntropy hErg h𝒰_fin h𝒰_meas h𝒰_cov hδ1)

/-- **Shapira's Open-Cover Entropy Formula (Upper Growth Rate)**: on a countably separated
probability space, for any ergodic measurable equivalence `e : X ≃ᵐ X`, any finite measurable cover
`𝒰` of `Set.univ`, and any `0 < δ < 1`,
`katokOpenCoverUpperEntropy μ e 𝒰 δ = ENNReal.ofReal (openCoverMeasureEntropy e μ 𝒰)`. -/
theorem katokOpenCoverUpperEntropy_eq_openCoverMeasureEntropy
    [MeasurableSpace.CountablySeparated X] {μ : Measure X} [IsProbabilityMeasure μ] {e : X ≃ᵐ X}
    (hErg : Ergodic e μ) {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite)
    (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U) (h𝒰_cov : IsSetCover Set.univ 𝒰)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    katokOpenCoverUpperEntropy μ e 𝒰 δ = ENNReal.ofReal (openCoverMeasureEntropy e μ 𝒰) :=
  le_antisymm
    (katokOpenCoverUpperEntropy_le_openCoverMeasureEntropy hErg h𝒰_fin h𝒰_meas h𝒰_cov hδ0)
    ((openCoverMeasureEntropy_le_katokOpenCoverLowerEntropy hErg h𝒰_fin h𝒰_meas h𝒰_cov hδ1).trans
      (katokOpenCoverLowerEntropy_le_upper μ e 𝒰 δ))

/-- **Scale–Cover Sandwich Inequality for Invertible Ergodic Systems**: for an invertible ergodic
probability system `(e, μ)` on a countably separated pseudometric space (in particular any
separable metric Borel space), any finite measurable cover `𝒰` of `Set.univ` with diameter bound
`ε₁` (`0 ≤ ε₁`) and Lebesgue number at least `ε₂`, any `ε₁' > ε₁`, and any `0 < δ < 1`,
`katokUpperScaleEntropy μ e ε₁' δ ≤ ENNReal.ofReal (openCoverMeasureEntropy e μ 𝒰)` and
`ENNReal.ofReal (openCoverMeasureEntropy e μ 𝒰) ≤ katokLowerScaleEntropy μ e ε₂ δ`. -/
theorem katokUpperScaleEntropy_le_openCoverMeasureEntropy_le_katokLowerScaleEntropy
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {e : Y ≃ᵐ Y} (hErg : Ergodic e μ)
    {𝒰 : Set (Set Y)} (h𝒰_fin : 𝒰.Finite) (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    (h𝒰_cov : IsSetCover Set.univ 𝒰) {ε₁ ε₁' ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε_lt : ε₁ < ε₁')
    (hdiam : ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ ε₁)
    (hleb : ∀ x : Y, ∃ U ∈ 𝒰, Metric.ball x ε₂ ⊆ U)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    katokUpperScaleEntropy μ e ε₁' δ ≤ ENNReal.ofReal (openCoverMeasureEntropy e μ 𝒰) ∧
      ENNReal.ofReal (openCoverMeasureEntropy e μ 𝒰) ≤ katokLowerScaleEntropy μ e ε₂ δ := by
  refine ⟨katokUpperScaleEntropy_le_openCoverMeasureEntropy_of_diam_lt hErg h𝒰_fin h𝒰_meas
    h𝒰_cov hε₁ hε_lt hdiam hδ0, ?_⟩
  -- For `n ≥ 1`, `katokOpenCoverMincard μ e n 𝒰 (δ / 2) ≤ katokBallMincard μ e n ε₂ δ`
  -- wait: `katokBallMincard` uses STRICT `1 - δ < μ (...)`, which implies `1 - δ ≤ μ (...)`, so
  -- `katokOpenCoverMincard μ e n 𝒰 δ ≤ katokBallMincard μ e n ε₂ δ` AT THE SAME `δ`!
  have hmono : katokOpenCoverLowerEntropy μ e 𝒰 δ ≤ katokLowerScaleEntropy μ e ε₂ δ := by
    rw [katokOpenCoverLowerEntropy_def, katokLowerScaleEntropy_def]
    refine EReal.toENNReal_le_toENNReal (expGrowthInf_eventually_monotone ?_)
    filter_upwards [eventually_ge_atTop 1] with n _
    exact ENat.toENNReal_mono (katokOpenCoverMincard_le_katokBallMincard μ e n hleb δ)
  exact (openCoverMeasureEntropy_le_katokOpenCoverLowerEntropy hErg h𝒰_fin h𝒰_meas
    h𝒰_cov hδ1).trans hmono

end MultiStageUpgrade

/-! ### Section 3: `[Nontrivial]` Separation Witnesses for Katok Scale Entropy -/

section Witnesses

/-- **`[Nontrivial]` separation witnesses for Katok scale entropy**:
1. On a nontrivial compact metric Borel space (`Finset.Icc (0 : ℤ) 1`), there exists a non-identity
   ergodic probability-preserving map (`x ↦ 1 - x`) whose Katok upper scale entropy is `0` at every
   `ε > 0` and `0 < δ < 1`;
2. On a nontrivial compact metric Borel space (`ℕ → Bool` with Cantor metric), the uniform
   Bernoulli shift has strictly positive Katok lower scale entropy at `ε = 1 / 3` for every
   `0 < δ < 1`. -/
theorem exists_nontrivial_katokScaleEntropy_zero_and_pos :
    (∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
        (_ : BorelSpace Y) (_ : Nontrivial Y) (μ : Measure Y) (_ : IsProbabilityMeasure μ)
        (f : Y → Y),
      f ≠ id ∧ Ergodic f μ ∧
        ∀ ε > 0, ∀ δ : ℝ≥0∞, 0 < δ → δ < 1 → katokUpperScaleEntropy μ f ε δ = 0) ∧
    (∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z) (_ : MeasurableSpace Z)
        (_ : BorelSpace Z) (_ : Nontrivial Z) (ν : Measure Z) (_ : IsProbabilityMeasure ν)
        (g : Z → Z) (ε : ℝ),
      0 < ε ∧ Ergodic g ν ∧
        ∀ δ : ℝ≥0∞, 0 < δ → δ < 1 → 0 < katokLowerScaleEntropy ν g ε δ) := by
  refine ⟨?_, ?_⟩
  · -- Zero-entropy witness: swap `0 ↔ 1` on `Y0 := ({0, 1} : Finset ℤ)`!
    let S0 : Finset ℤ := {0, 1}
    let y0 : S0 := ⟨0, by simp [S0]⟩
    let y1 : S0 := ⟨1, by simp [S0]⟩
    let swap01 : S0 → S0 := fun y ↦ if y = y0 then y1 else y0
    have hswap_invol : ∀ y : S0, swap01 (swap01 y) = y := by
      rintro ⟨val, hmem⟩
      rcases Finset.mem_insert.mp hmem with rfl | h1
      · simp [swap01, y0, y1]
      · have hv : val = 1 := Finset.mem_singleton.mp h1
        subst hv
        simp [swap01, y0, y1]
    have hy_cases : ∀ y : S0, y = y0 ∨ y = y1 := by
      rintro ⟨val, hmem⟩
      rcases Finset.mem_insert.mp hmem with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h1))
    let μ0 : Measure S0 := ProbabilityTheory.uniformOn (Set.univ : Set S0)
    have hnt0 : Nontrivial S0 := ⟨y0, y1, by decide⟩
    have hmp0 : MeasurePreserving swap01 μ0 μ0 :=
      { measurable := measurable_of_finite swap01
        map_eq := Measure.ext_of_singleton fun y ↦ by
          rw [Measure.map_apply (measurable_of_finite swap01) (measurableSet_singleton y)]
          have hpre : swap01 ⁻¹' {y} = {swap01 y} := by
            ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
            exact ⟨fun h ↦ by rw [← h, hswap_invol], fun h ↦ by rw [h, hswap_invol]⟩
          rw [hpre, ProbabilityTheory.uniformOn_univ, ProbabilityTheory.uniformOn_univ,
            Measure.count_singleton, Measure.count_singleton] }
    have hErg0 : Ergodic swap01 μ0 := by
      refine Ergodic.of_preimage_eq hmp0 fun s _ hs ↦ ?_
      by_cases h0 : y0 ∈ s
      · have h1 : y1 ∈ s := by
          have hmem : y1 ∈ swap01 ⁻¹' s := by
            change swap01 y1 ∈ s
            simpa [swap01, y0, y1] using h0
          rwa [hs] at hmem
        have huniv : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by
          rcases hy_cases y with rfl | rfl <;> assumption
        rw [huniv]
        exact eventuallyEmptyOrUniv_iff.mpr (Or.inl univ_mem)
      · by_cases h1 : y1 ∈ s
        · exfalso
          have hmem : y0 ∈ swap01 ⁻¹' s := by
            change swap01 y0 ∈ s
            simpa [swap01, y0, y1] using h1
          rw [hs] at hmem; exact h0 hmem
        · have hemp : s = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦ by
            rcases hy_cases y with rfl | rfl <;> [exact h0 hy; exact h1 hy]
          rw [hemp]
          exact eventuallyEmptyOrUniv_iff.mpr
            (Or.inr (Filter.Eventually.of_forall fun _ ↦ not_false))
    refine ⟨S0, inferInstance, inferInstance, inferInstance, inferInstance, hnt0,
      μ0, inferInstance, swap01,
      fun h ↦ (by decide : y1 ≠ y0) (congrFun h y0), hErg0, fun ε hε δ hδ0 _ ↦ ?_⟩
    have hks0 : kolmogorovSinaiEntropy swap01 μ0 = 0 :=
      hmp0.kolmogorovSinaiEntropy_eq_zero_of_iterate_eq_id (p := 2) (by omega)
        (funext hswap_invol)
    have hle : katokUpperScaleEntropy μ0 swap01 ε δ ≤ kolmogorovSinaiEntropy swap01 μ0 :=
      katokUpperScaleEntropy_le_kolmogorovSinaiEntropy hErg0 hε hδ0
    exact nonpos_iff_eq_zero.mp (hle.trans_eq hks0)
  · -- Positive-entropy witness: uniform Bernoulli shift on `ℕ → Bool` with `PiNat.metricSpace`!
    let mCantor : MetricSpace (ℕ → Bool) := PiNat.metricSpace
    let ν : Measure (ℕ → Bool) :=
      Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.uniformOn (Set.univ : Set Bool)
    have hErgS : Ergodic (shift Bool) ν := Measure.ergodic_shift_infinitePi_const _
    refine ⟨ℕ → Bool, mCantor, inferInstance, inferInstance, inferInstance,
      ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ by simpa using congrFun h 0⟩,
      ν, inferInstance, shift Bool, 1 / 3, by norm_num, hErgS, fun δ _ hδ1 ↦ ?_⟩
    have hball_cyl : ∀ (n : ℕ) (c : ℕ → Bool),
        bowenBall (shift Bool) n c (1 / 3) ⊆
          {x : ℕ → Bool | ∀ k : Fin n, x k.val = c k.val} := by
      intro n c x hx k
      have hd : dist ((shift Bool)^[k.val] x) ((shift Bool)^[k.val] c) < (1 / 2 : ℝ) ^ 0 :=
        lt_trans (mem_bowenBall_iff.mp hx k.val k.isLt) (by norm_num)
      have heq0 := PiNat.apply_eq_of_dist_lt hd (le_refl 0)
      have hshift_apply : ∀ (m : ℕ) (y : ℕ → Bool), (shift Bool)^[m] y 0 = y m := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih => intro y; rw [Function.iterate_succ_apply, ih]; rfl
      simpa only [hshift_apply] using heq0
    have hcyl_meas : ∀ (n : ℕ) (c : ℕ → Bool),
        ν {x : ℕ → Bool | ∀ k : Fin n, x k.val = c k.val} = (1 / 2 : ℝ≥0∞) ^ n := by
      intro n c
      have hset : {x : ℕ → Bool | ∀ k : Fin n, x k.val = c k.val} =
          (Finset.range n : Set ℕ).pi fun k ↦ if k < n then {c k} else Set.univ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
        exact ⟨fun h k hk ↦ by simp only [hk, ↓reduceIte, Set.mem_singleton_iff]; exact h ⟨k, hk⟩,
          fun h ⟨k, hk⟩ ↦ by
            have := h k hk; simp only [hk, ↓reduceIte, Set.mem_singleton_iff] at this; exact this⟩
      rw [hset, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
      have hpt : ∀ b : Bool, (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) {b} = 1 / 2 := by
        intro b
        rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton]
        norm_num
      trans ∏ _k ∈ Finset.range n, (1 / 2 : ℝ≥0∞)
      · refine Finset.prod_congr rfl fun k hk ↦ ?_
        simp only [Finset.mem_range.mp hk, ↓reduceIte, hpt]
      · rw [Finset.prod_const, Finset.card_range]
    have hrem : 0 < 1 - δ := tsub_pos_of_lt hδ1
    have hrem_real : 0 < (1 - δ).toReal := ENNReal.toReal_pos hrem.ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
    have htend : Tendsto (fun n : ℕ ↦ (1 - δ).toReal * Real.exp ((n : ℝ) * (Real.log 2 / 2)))
        atTop atTop :=
      Tendsto.const_mul_atTop hrem_real <| Real.tendsto_exp_atTop.comp <|
        Tendsto.atTop_mul_const (by positivity : 0 < Real.log 2 / 2) tendsto_natCast_atTop_atTop
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htend.eventually (eventually_ge_atTop (1 : ℝ)))
    have hle_er : ((Real.log 2 / 2 : ℝ) : EReal) ≤
        expGrowthInf fun n ↦ (katokBallMincard ν (shift Bool) n (1 / 3) δ : ℝ≥0∞) := by
      refine Eventually.le_expGrowthInf ?_
      filter_upwards [eventually_ge_atTop N₁] with n hn
      rw [show ((Real.log 2 / 2 : ℝ) : EReal) * (n : EReal) =
          (((Real.log 2 / 2) * (n : ℝ) : ℝ) : EReal) by norm_cast, EReal.exp_coe]
      refine le_of_forall_lt fun r hr ↦ ?_
      have hS_bound : ∀ S : Finset (ℕ → Bool),
          1 - δ < ν (⋃ c ∈ S, bowenBall (shift Bool) n c (1 / 3)) →
          ENNReal.ofReal (Real.exp (Real.log 2 / 2 * n)) ≤ (S.card : ℝ≥0∞) := by
        intro S hScov
        have hcov_le : 1 - δ ≤ (S.card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n := by
          calc 1 - δ ≤ ν (⋃ c ∈ S, bowenBall (shift Bool) n c (1 / 3)) := hScov.le
            _ ≤ ∑ c ∈ S, ν (bowenBall (shift Bool) n c (1 / 3)) := measure_biUnion_finset_le _ _
            _ ≤ ∑ c ∈ S, ν {x : ℕ → Bool | ∀ k : Fin n, x k.val = c k.val} :=
                Finset.sum_le_sum fun c _ ↦ measure_mono (hball_cyl n c)
            _ = ∑ _c ∈ S, (1 / 2 : ℝ≥0∞) ^ n := Finset.sum_congr rfl fun c _ ↦ hcyl_meas n c
            _ = (S.card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n := by rw [Finset.sum_const, nsmul_eq_mul]
        have hreal_le : (1 - δ).toReal ≤ (S.card : ℝ) * (1 / 2 : ℝ) ^ n := by
          have hfin : (S.card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n ≠ ⊤ :=
            ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
              (ENNReal.pow_ne_top (by norm_num))
          have := ENNReal.toReal_mono hfin hcov_le
          simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using this
        have hpow_eq : (1 / 2 : ℝ) ^ n = (Real.exp ((n : ℝ) * Real.log 2))⁻¹ := by
          rw [Real.exp_natCast_mul, Real.exp_log zero_lt_two, one_div, inv_pow]
        rw [hpow_eq] at hreal_le
        have hexp_pos : 0 < Real.exp ((n : ℝ) * Real.log 2) := Real.exp_pos _
        have h1 : (1 - δ).toReal * Real.exp ((n : ℝ) * Real.log 2) ≤ (S.card : ℝ) := by
          have := mul_le_mul_of_nonneg_right hreal_le hexp_pos.le
          rwa [mul_assoc, inv_mul_cancel₀ hexp_pos.ne', mul_one] at this
        have hsplit : Real.exp ((n : ℝ) * Real.log 2) =
            Real.exp ((n : ℝ) * (Real.log 2 / 2)) * Real.exp (Real.log 2 / 2 * n) := by
          rw [← Real.exp_add]; congr 1; ring
        have hge1 : 1 ≤ (1 - δ).toReal * Real.exp ((n : ℝ) * (Real.log 2 / 2)) := hN₁ n hn
        have hcard_ge : Real.exp (Real.log 2 / 2 * n) ≤ (S.card : ℝ) := by
          calc Real.exp (Real.log 2 / 2 * n)
              = 1 * Real.exp (Real.log 2 / 2 * n) := (one_mul _).symm
            _ ≤ ((1 - δ).toReal * Real.exp ((n : ℝ) * (Real.log 2 / 2))) *
                  Real.exp (Real.log 2 / 2 * n) :=
                mul_le_mul_of_nonneg_right hge1 (Real.exp_pos _).le
            _ = (1 - δ).toReal * Real.exp ((n : ℝ) * Real.log 2) := by rw [hsplit]; ring
            _ ≤ (S.card : ℝ) := h1
        exact (ENNReal.ofReal_le_ofReal hcard_ge).trans_eq (ENNReal.ofReal_natCast _)
      have hm_le : (Nat.ceil (Real.exp (Real.log 2 / 2 * n)) : ℕ∞) ≤
          katokBallMincard ν (shift Bool) n (1 / 3) δ := by
        refine le_iInf₂ fun S hScov ↦ Nat.cast_le.mpr (Nat.ceil_le.mpr ?_)
        have h := hS_bound S hScov
        rw [← ENNReal.ofReal_natCast] at h
        exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp h
      have hlt_ceil : r < (Nat.ceil (Real.exp (Real.log 2 / 2 * n)) : ℝ≥0∞) :=
        lt_of_lt_of_le hr <| (ENNReal.ofReal_le_ofReal (Nat.le_ceil _)).trans_eq
          (ENNReal.ofReal_natCast _)
      exact lt_of_lt_of_le hlt_ceil (ENat.toENNReal_mono hm_le)
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.log 2 / 2) :=
      ENNReal.ofReal_pos.mpr (half_pos (Real.log_pos one_lt_two))
    refine lt_of_lt_of_le hpos ?_
    rw [katokLowerScaleEntropy_def]
    calc ENNReal.ofReal (Real.log 2 / 2)
        = (((Real.log 2 / 2 : ℝ) : EReal)).toENNReal := by
          rw [show ((Real.log 2 / 2 : ℝ) : EReal) =
            ((ENNReal.ofReal (Real.log 2 / 2) : ℝ≥0∞) : EReal) by
              rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)], EReal.toENNReal_coe]
      _ ≤ (expGrowthInf fun n ↦
            (katokBallMincard ν (shift Bool) n (1 / 3) δ : ℝ≥0∞)).toENNReal :=
          EReal.toENNReal_le_toENNReal hle_er

end Witnesses

end MeasureTheory
