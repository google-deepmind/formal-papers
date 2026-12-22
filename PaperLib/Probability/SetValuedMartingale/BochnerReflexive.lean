module

public import Mathlib.Analysis.Convex.Uniform.Space
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Function.Holder

import PaperLib.Analysis.NormedSpace.SuperReflexive
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.Dual.Separable
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Bochner–Phillips `L²` Reflexivity and Assani–Klei Weak Compactness

This module establishes two pillars of infinite-dimensional set-valued martingale theory under
standard Lean axioms:

1. **Bochner–Phillips `L²` duality and reflexivity**:
   - Building on `TauCeti`'s isometric pairing
     `TauCeti.bochnerDualMap ℝ F μ 2 2 : Lp (StrongDual ℝ F) 2 μ →L[ℝ] StrongDual ℝ (Lp F 2 μ)`,
     when `μ` is `σ`-finite and `F` is a separable real normed space whose continuous dual
     `StrongDual ℝ F` is also separable, `MeasureTheory.Lp.bochnerDualMap_two_surjective` yields
     the isometric isomorphism `MeasureTheory.Lp.dualBochnerL2Equiv`.
   - When `E` is a separable reflexive real Banach space and `μ` is `σ`-finite, `StrongDual ℝ E` is
     separable via `TauCeti.separableSpace_of_separableSpace_strongDual`, and iterating
     `dualBochnerL2Equiv` proves reflexivity of `Lp E 2 μ`
     (`MeasureTheory.Lp.surjective_inclusionInDoubleDual_two_of_separable_reflexive`).
2. **Weak compactness and Assani–Klei conditional-expectation closedness in `Lp E 1 P`**:
   - Weak compactness and norm-closedness of convex weakly compact images under continuous linear
     maps.
   - **Assani–Klei theorem**: on a finite measure space `(Ω, P)` with values in a separable
     reflexive real Banach space `E`, for any integrable `ρ : Ω → ℝ`, a.e. closed, convex,
     `ρ`-bounded `F : Ω → Set E`, and `𝒜, ℬ ≤ mΩ`, the `𝒜`-measurable selection set is weakly
     compact in `Lp E 1 P`, and its `condExpL1CLM E hℬ P` image is weakly compact and norm-closed.

## Main declarations

* `MeasureTheory.Lp.bochnerDualMap_two_surjective`.
* `MeasureTheory.Lp.dualBochnerL2Equiv`, `MeasureTheory.Lp.dualBochnerL2Equiv_apply`,
  `MeasureTheory.Lp.coe_dualBochnerL2Equiv`,
  `MeasureTheory.Lp.dualBochnerL2Equiv_symm_bochnerDualMap`,
  `MeasureTheory.Lp.bochnerDualMap_dualBochnerL2Equiv_symm`,
  `MeasureTheory.Lp.integral_dualBochnerL2Equiv_symm_apply`.
* `MeasureTheory.Lp.surjective_inclusionInDoubleDual_two_of_separable_reflexive`.
* `ContinuousLinearMap.isCompact_toWeakSpace_image`,
  `ContinuousLinearMap.isClosed_image_of_isCompact_toWeakSpace`.
* `MeasureTheory.Lp.isCompact_toWeakSpace_ae_mem`,
  `MeasureTheory.Lp.isCompact_toWeakSpace_aestronglyMeasurable_ae_mem`,
  `MeasureTheory.Lp.isCompact_toWeakSpace_condExpL1CLM_image`,
  `MeasureTheory.Lp.isClosed_condExpL1CLM_image`.
* `MeasureTheory.Lp.surjective_inclusionInDoubleDual_Lp_two_pi_fin_two_Icc`,
  `MeasureTheory.Lp.nontrivial_and_not_uniformConvexSpace_pi_fin_two_witness`,
  `MeasureTheory.Lp.not_surjective_inclusionInDoubleDual_Lp_two_lp_one_dirac`.

## References

* Luc Tri Tuyen, Vu Thai Luan, *A representation theorem for set-valued submartingales*,
  arXiv:2312.04006 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Function Metric Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory.Lp

/-! ### Private Norming, Partition, and Extension Helpers -/

section NormingHelpers

private lemma measurable_sup'_range_succ {α : Type*} {mα : MeasurableSpace α}
    (q : ℕ → α → ℝ) (hq : ∀ k, Measurable (q k)) (N : ℕ) :
    Measurable fun x ↦
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ q k x) := by
  have heq : (fun x ↦
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ q k x)) =
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one q :=
    funext fun x ↦ (Finset.sup'_apply Finset.nonempty_range_add_one q x).symm
  rw [heq]
  exact Finset.measurable_sup' _ fun k _ ↦ hq k

/-- On a separable real normed space `F`, there is a sequence in the closed unit ball norming every
continuous linear functional in `StrongDual ℝ F`. -/
private lemma exists_seq_closedBall_opNorm_eq_ciSup
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace.SeparableSpace F] :
    ∃ v : ℕ → F, (∀ k, ‖v k‖ ≤ 1) ∧
      ∀ φ : StrongDual ℝ F, BddAbove (Set.range fun k : ℕ ↦ |φ (v k)|) ∧
        ‖φ‖ = ⨆ k : ℕ, |φ (v k)| := by
  obtain ⟨c, hc_sub, hc_cnt, hc_dense⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace
      (Metric.closedBall (0 : F) 1)).exists_countable_dense_subset
  obtain ⟨v, hv_range⟩ := (hc_cnt.insert 0).exists_eq_range (Set.insert_nonempty 0 c)
  have hv_norm : ∀ k, ‖v k‖ ≤ 1 := by
    intro k
    have hmem : v k ∈ insert (0 : F) c := hv_range ▸ Set.mem_range_self k
    rcases hmem with h0 | hvc
    · simp [h0]
    · simpa using hc_sub hvc
  have hv_dense : Metric.closedBall (0 : F) 1 ⊆ closure (Set.range v) := by
    rw [← hv_range]
    exact hc_dense.trans (closure_mono (Set.subset_insert 0 c))
  refine ⟨v, hv_norm, fun φ ↦ ?_⟩
  have hle_φ : ∀ k, |φ (v k)| ≤ ‖φ‖ := fun k ↦ by
    calc |φ (v k)| = ‖φ (v k)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖φ‖ * ‖v k‖ := φ.le_opNorm (v k)
      _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left (hv_norm k) (norm_nonneg _)
      _ = ‖φ‖ := mul_one _
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ |φ (v k)|) :=
    ⟨‖φ‖, by rintro _ ⟨k, rfl⟩; exact hle_φ k⟩
  refine ⟨hbdd, le_antisymm ?_ (ciSup_le hle_φ)⟩
  let s : ℝ := ⨆ k : ℕ, |φ (v k)|
  have hs_nn : 0 ≤ s := (abs_nonneg (φ (v 0))).trans (le_ciSup hbdd 0)
  refine φ.opNorm_le_bound hs_nn fun y ↦ ?_
  rw [Real.norm_eq_abs]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let u : F := ‖y‖⁻¹ • y
    have hu_ball : u ∈ Metric.closedBall (0 : F) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
    have hu_le : |φ u| ≤ s := by
      refine closure_minimal ?_ (isClosed_le (continuous_abs.comp φ.continuous) continuous_const)
        (hv_dense hu_ball)
      rintro _ ⟨k, rfl⟩
      exact le_ciSup hbdd k
    rw [show φ u = ‖y‖⁻¹ * φ y by simp [u], abs_mul, abs_of_pos (inv_pos.mpr hy_pos)] at hu_le
    calc |φ y| ≤ ‖y‖ * s := (inv_mul_le_iff₀ hy_pos).mp hu_le
      _ = s * ‖y‖ := mul_comm _ _

/-- Finite measurable partition selecting the least index `k ≤ N` attaining the finite maximum of
`N + 1` measurable real functions. -/
private lemma exists_disjoint_max_partition {α : Type*} {mα : MeasurableSpace α}
    (q : ℕ → α → ℝ) (hq : ∀ k, Measurable (q k)) (N : ℕ) :
    let m : α → ℝ := fun x ↦
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ q k x)
    ∃ D : ℕ → Set α,
      (∀ k ≤ N, MeasurableSet (D k)) ∧
      (∀ ⦃i j⦄, i ≤ N → j ≤ N → i ≠ j → Disjoint (D i) (D j)) ∧
      (∀ x : α, ∃ k ∈ Finset.range (N + 1), x ∈ D k) ∧
      (∀ k ≤ N, ∀ x ∈ D k, q k x = m x) := by
  intro m
  have hm_meas : Measurable m := measurable_sup'_range_succ q hq N
  let D : ℕ → Set α := fun k ↦
    {x : α | q k x = m x} ∩ ⋂ j ∈ Finset.range k, {x : α | q j x < m x}
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro k _
    exact (measurableSet_eq_fun (hq k) hm_meas).inter
      (Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_lt (hq j) hm_meas)
  · intro i j _ _ hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hlt_q : q i x < m x := Set.mem_iInter₂.mp hxj.2 i (Finset.mem_range.mpr hlt)
      have heq_q : q i x = m x := hxi.1
      linarith
    · exact hij rfl
    · have hlt_q : q j x < m x := Set.mem_iInter₂.mp hxi.2 j (Finset.mem_range.mpr hgt)
      have heq_q : q j x = m x := hxj.1
      linarith
  · intro x
    classical
    obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ :=
      Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one (fun k ↦ q k x)
    have hex : ∃ k, k < N + 1 ∧ q k x = m x := ⟨k₀, Finset.mem_range.mp hk₀_mem, hk₀_eq.symm⟩
    let k := Nat.find hex
    have hk_spec := Nat.find_spec hex
    refine ⟨k, Finset.mem_range.mpr hk_spec.1, hk_spec.2, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hj_not : ¬ (j < N + 1 ∧ q j x = m x) := Nat.find_min hex hj_lt
    have hj_le : q j x ≤ m x :=
      Finset.le_sup' (fun i ↦ q i x) (Finset.mem_range.mpr (hj_lt.trans hk_spec.1))
    exact lt_of_le_of_ne hj_le fun heq ↦ hj_not ⟨hj_lt.trans hk_spec.1, heq⟩
  · exact fun _ _ _ hx ↦ hx.1

/-- Unified `L²` norm bound for the pointwise maximum of `N + 1` scalar pairings tested against a
continuous linear functional `Λ : StrongDual ℝ (Lp F 2 μ)` on unit-ball directions `v k`. -/
private lemma eLpNorm_sup_abs_le_of_pairing
    {α F : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Λ : StrongDual ℝ (Lp F 2 μ)) (v : ℕ → F) (hv : ∀ k, ‖v k‖ ≤ 1)
    (φ : ℕ → α → ℝ) (hφ_meas : ∀ k, Measurable (φ k)) (hφ_lp : ∀ k, MemLp (φ k) 2 μ)
    (hpair : ∀ (k : ℕ) (s : α → ℝ) (hs : MemLp s 2 μ),
      Λ ((((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip).compLpL₂ 2 μ) (v k)
        (hs.toLp s)) = ∫ x, φ k x * s x ∂μ)
    (N : ℕ) :
    let m : α → ℝ := fun x ↦
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ |φ k x|)
    MemLp m 2 μ ∧ eLpNorm m 2 μ ≤ ENNReal.ofReal ‖Λ‖ := by
  intro m
  let S : F →L[ℝ] Lp ℝ 2 μ →L[ℝ] Lp F 2 μ :=
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip).compLpL₂ 2 μ
  have hS_ae : ∀ (w : F) (h : Lp ℝ 2 μ), S w h =ᵐ[μ] fun x ↦ h x • w := fun w h ↦
    (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip) w).coeFn_compLp h
  let q : ℕ → α → ℝ := fun k x ↦ |φ k x|
  have hq_meas : ∀ k, Measurable (q k) := fun k ↦ continuous_abs.measurable.comp (hφ_meas k)
  obtain ⟨D, hD_meas, hD_disj, hD_cov, hD_eq⟩ := exists_disjoint_max_partition q hq_meas N
  have hm_meas : Measurable m := measurable_sup'_range_succ q hq_meas N
  have hm_nn : ∀ x, 0 ≤ m x := fun x ↦
    (abs_nonneg _).trans
      (Finset.le_sup' (fun k ↦ q k x) (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
  have hm_lp : MemLp m 2 μ := by
    have hsum_lp : ∀ (I : Finset ℕ), MemLp (fun x ↦ ∑ k ∈ I, ‖φ k x‖) 2 μ := fun I ↦ by
      classical
      induction I using Finset.induction_on with
      | empty => simp
      | @insert a J ha ih =>
        exact ((hφ_lp a).norm.add ih).ae_eq
          (Eventually.of_forall fun x ↦ (Finset.sum_insert ha).symm)
    refine (hsum_lp (Finset.range (N + 1))).mono' hm_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hm_nn x)]
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    simpa only [q, Real.norm_eq_abs] using
      Finset.single_le_sum (f := fun j ↦ ‖φ j x‖) (fun j _ ↦ norm_nonneg _) hk
  let s : ℕ → α → ℝ := fun k ↦
    (D k).indicator fun x ↦ if 0 ≤ φ k x then m x else -m x
  have hs_meas : ∀ k ≤ N, Measurable (s k) := fun k hk ↦
    (Measurable.ite (measurableSet_le measurable_const (hφ_meas k))
      hm_meas hm_meas.neg).indicator (hD_meas k hk)
  have hs_lp : ∀ k ≤ N, MemLp (s k) 2 μ := fun k hk ↦
    hm_lp.mono' (hs_meas k hk).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ D k
      · simp only [s, Set.indicator_of_mem hx]
        split_ifs <;> simp [abs_of_nonneg (hm_nn x)]
      · simp [s, Set.indicator_of_notMem hx, hm_nn x])
  let skLp : ℕ → Lp ℝ 2 μ := fun k ↦ if hk : k ≤ N then (hs_lp k hk).toLp (s k) else 0
  let u_N : Lp F 2 μ := ∑ k ∈ Finset.range (N + 1), S (v k) (skLp k)
  let M_Lp : Lp ℝ 2 μ := hm_lp.toLp m
  have hu_le_M : ‖u_N‖ ≤ ‖M_Lp‖ := by
    have hstep : ∀ (I : Finset ℕ), (∀ k ∈ I, k ≤ N) →
        (∑ k ∈ I, S (v k) (skLp k) : Lp F 2 μ) =ᵐ[μ] fun x ↦ ∑ k ∈ I, s k x • v k := by
      intro I hI
      classical
      induction I using Finset.induction_on with
      | empty => exact Lp.coeFn_zero F 2 μ
      | @insert a J ha ih =>
        have haN : a ≤ N := hI a (Finset.mem_insert_self a J)
        have hJN : ∀ k ∈ J, k ≤ N := fun k hk ↦ hI k (Finset.mem_insert_of_mem hk)
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (S (v a) (skLp a)) (∑ k ∈ J, S (v k) (skLp k)),
          hS_ae (v a) (skLp a),
          show skLp a =ᵐ[μ] s a by
            simp only [skLp, haN, ↓reduceDIte]; exact (hs_lp a haN).coeFn_toLp,
          ih hJN] with x hadd hva hsa hJ
        rw [hadd, Pi.add_apply, hva, hsa, hJ, Finset.sum_insert ha]
    have hu_ae := hstep (Finset.range (N + 1))
      fun k hk ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hu_ae, hm_lp.coeFn_toLp] with x hux hmx
    rw [hux, hmx, Real.norm_of_nonneg (hm_nn x)]
    obtain ⟨k₀, hk₀_mem, hxD⟩ := hD_cov x
    have hk₀_le : k₀ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀_mem)
    have hsum_eq : (∑ k ∈ Finset.range (N + 1), s k x • v k) = s k₀ x • v k₀ := by
      refine Finset.sum_eq_single k₀ (fun j hj hjk ↦ ?_) (fun h ↦ (h hk₀_mem).elim)
      have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hnot : x ∉ D j := Set.disjoint_left.mp (hD_disj hk₀_le hj_le hjk.symm) hxD
      simp [s, Set.indicator_of_notMem hnot]
    rw [hsum_eq, norm_smul, Real.norm_eq_abs]
    have hsk : |s k₀ x| = m x := by
      simp only [s, Set.indicator_of_mem hxD]
      split_ifs <;> simp [abs_of_nonneg (hm_nn x)]
    rw [hsk]
    calc m x * ‖v k₀‖ ≤ m x * 1 := mul_le_mul_of_nonneg_left (hv k₀) (hm_nn x)
      _ = m x := mul_one _
  have hΛ_eq : Λ u_N = ‖M_Lp‖ ^ 2 := by
    dsimp only [u_N]
    rw [map_sum]
    have hterm : ∀ k ∈ Finset.range (N + 1),
        Λ (S (v k) (skLp k)) = ∫ x, (D k).indicator (fun x ↦ m x ^ 2) x ∂μ := by
      intro k hk
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsk_eq : skLp k = (hs_lp k hk_le).toLp (s k) := by simp only [skLp, hk_le, ↓reduceDIte]
      rw [hsk_eq, hpair k (s k) (hs_lp k hk_le)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hxD : x ∈ D k
      · have hqm : |φ k x| = m x := hD_eq k hk_le x hxD
        simp only [s, Set.indicator_of_mem hxD]
        by_cases hsign : 0 ≤ φ k x
        · simp only [hsign, ↓reduceIte]
          rw [abs_of_nonneg hsign] at hqm
          rw [hqm, sq]
        · simp only [hsign, ↓reduceIte]
          push Not at hsign
          rw [abs_of_neg hsign] at hqm
          have hfx : φ k x = -m x := by linarith
          rw [hfx]
          ring
      · simp [s, Set.indicator_of_notMem hxD]
    rw [Finset.sum_congr rfl hterm]
    have hint_sq : Integrable (fun x ↦ m x ^ 2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using hm_lp.integrable_sq
    have hI_int : ∀ (I : Finset ℕ), (∀ k ∈ I, k ≤ N) →
        Integrable (fun x ↦ ∑ k ∈ I, (D k).indicator (fun x ↦ m x ^ 2) x) μ := by
      intro I
      classical
      induction I using Finset.induction_on with
      | empty => intro _; exact integrable_zero α ℝ μ
      | @insert b K hb ihK =>
        intro hKN
        have hbN : b ≤ N := hKN b (Finset.mem_insert_self b K)
        have hKsub : ∀ k ∈ K, k ≤ N := fun k hk ↦ hKN k (Finset.mem_insert_of_mem hk)
        exact ((hint_sq.indicator (hD_meas b hbN)).add (ihK hKsub)).congr
          (Eventually.of_forall fun x ↦ by
            change (D b).indicator (fun x ↦ m x ^ 2) x +
              (∑ k ∈ K, (D k).indicator (fun x ↦ m x ^ 2) x) =
              ∑ k ∈ insert b K, (D k).indicator (fun x ↦ m x ^ 2) x
            exact (Finset.sum_insert (f := fun k ↦ (D k).indicator (fun x ↦ m x ^ 2) x) hb).symm)
    have hsum_int : ∀ (I : Finset ℕ), (∀ k ∈ I, k ≤ N) →
        (∑ k ∈ I, ∫ x, (D k).indicator (fun x ↦ m x ^ 2) x ∂μ) =
          ∫ x, (∑ k ∈ I, (D k).indicator (fun x ↦ m x ^ 2) x) ∂μ := by
      intro I
      classical
      induction I using Finset.induction_on with
      | empty => intro _; simp
      | @insert a J ha ih =>
        intro hI
        have haN : a ≤ N := hI a (Finset.mem_insert_self a J)
        have hJN : ∀ k ∈ J, k ≤ N := fun k hk ↦ hI k (Finset.mem_insert_of_mem hk)
        rw [Finset.sum_insert ha, ih hJN,
          ← integral_add (hint_sq.indicator (hD_meas a haN)) (hI_int J hJN)]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only
          exact (Finset.sum_insert (f := fun k ↦ (D k).indicator (fun x ↦ m x ^ 2) x) ha).symm)
    rw [hsum_int (Finset.range (N + 1)) fun k hk ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
    rw [hm_lp.norm_toLp_sq]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    obtain ⟨k₀, hk₀_mem, hxD⟩ := hD_cov x
    have hk₀_le : k₀ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀_mem)
    rw [Finset.sum_eq_single k₀ (fun j hj hjk ↦ ?_) (fun h ↦ (h hk₀_mem).elim)]
    · simp [Set.indicator_of_mem hxD, Real.norm_eq_abs, sq_abs]
    · have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hnot : x ∉ D j := Set.disjoint_left.mp (hD_disj hk₀_le hj_le hjk.symm) hxD
      simp [Set.indicator_of_notMem hnot]
  have hsq_le : ‖M_Lp‖ ^ 2 ≤ ‖Λ‖ * ‖M_Lp‖ := by
    calc ‖M_Lp‖ ^ 2 = Λ u_N := hΛ_eq.symm
      _ ≤ ‖Λ u_N‖ := Real.le_norm_self _
      _ ≤ ‖Λ‖ * ‖u_N‖ := Λ.le_opNorm u_N
      _ ≤ ‖Λ‖ * ‖M_Lp‖ := mul_le_mul_of_nonneg_left hu_le_M (norm_nonneg Λ)
  have hM_le : ‖M_Lp‖ ≤ ‖Λ‖ := by
    rcases (norm_nonneg M_Lp).eq_or_lt with h0 | hpos
    · rw [← h0]; exact norm_nonneg Λ
    · rw [sq] at hsq_le
      exact le_of_mul_le_mul_right hsq_le hpos
  rw [Lp.norm_toLp] at hM_le
  refine ⟨hm_lp, ?_⟩
  calc eLpNorm m 2 μ = ENNReal.ofReal (eLpNorm m 2 μ).toReal :=
        (ENNReal.ofReal_toReal hm_lp.eLpNorm_lt_top.ne).symm
    _ ≤ ENNReal.ofReal ‖Λ‖ := ENNReal.ofReal_le_ofReal hM_le

end NormingHelpers

/-! ### 1. Bochner–Phillips `L²` Duality and Reflexivity -/

section BochnerDuality

/-- Every map into a separable dual space `StrongDual ℝ F` whose evaluations at vectors of `F` are
all measurable is strongly measurable. -/
private lemma stronglyMeasurable_strongDual_of_forall_eval_measurable
    {α F : Type*} {mα : MeasurableSpace α} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace.SeparableSpace F]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ F)]
    {g : α → StrongDual ℝ F} (heval : ∀ w : F, Measurable fun x ↦ g x w) :
    StronglyMeasurable g := by
  borelize (StrongDual ℝ F)
  refine Measurable.stronglyMeasurable ?_
  obtain ⟨v, _, hv_sup⟩ := exists_seq_closedBall_opNorm_eq_ciSup (F := F)
  have hclosedBall : ∀ (y₀ : StrongDual ℝ F) (r : ℝ),
      MeasurableSet (g ⁻¹' Metric.closedBall y₀ r) := by
    intro y₀ r
    by_cases hr : r < 0
    · rw [Metric.closedBall_eq_empty.mpr hr]
      exact MeasurableSet.empty
    · push Not at hr
      have hset : g ⁻¹' Metric.closedBall y₀ r =
          ⋂ k : ℕ, {x : α | |g x (v k) - y₀ (v k)| ≤ r} := by
        ext x
        simp only [Set.mem_preimage, Metric.mem_closedBall, Set.mem_iInter, Set.mem_ofPred_eq]
        rw [_root_.dist_eq_norm]
        obtain ⟨hbdd, hnorm_eq⟩ := hv_sup (g x - y₀)
        rw [hnorm_eq, ciSup_le_iff hbdd]
        rfl
      rw [hset]
      exact MeasurableSet.iInter fun k ↦
        measurableSet_le (continuous_abs.measurable.comp ((heval (v k)).sub measurable_const))
          measurable_const
  let d : ℕ → StrongDual ℝ F := TopologicalSpace.denseSeq (StrongDual ℝ F)
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq (StrongDual ℝ F)
  rw [BorelSpace.measurable_eq (α := StrongDual ℝ F)]
  refine measurable_generateFrom fun U hU ↦ ?_
  have hU_eq : U = ⋃ (n : ℕ) (q : ℚ) (_ : 0 < q)
      (_ : Metric.closedBall (d n) (q : ℝ) ⊆ U), Metric.closedBall (d n) (q : ℝ) := by
    refine Set.Subset.antisymm (fun y hy ↦ ?_) ?_
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hy
      obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 3 by positivity)
      have hq_pos : 0 < q := by exact_mod_cast hq0
      obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp (hd y) (q : ℝ) hq0
      have hdn_le : dist (d n) y ≤ (q : ℝ) := by rw [dist_comm]; exact hn.le
      have hsub : Metric.closedBall (d n) (q : ℝ) ⊆ U := fun z hz ↦ hball <| by
        rw [Metric.mem_ball]
        rw [Metric.mem_closedBall] at hz
        calc dist z y ≤ dist z (d n) + dist (d n) y := dist_triangle z (d n) y
          _ ≤ (q : ℝ) + (q : ℝ) := add_le_add hz hdn_le
          _ < ε / 3 + ε / 3 := by linarith
          _ < ε := by linarith
      refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq_pos,
        Set.mem_iUnion.mpr ⟨hsub, ?_⟩⟩⟩⟩
      rw [Metric.mem_closedBall]
      exact hn.le
    · exact Set.iUnion_subset fun _ ↦ Set.iUnion_subset fun _ ↦
        Set.iUnion_subset fun _ ↦ Set.iUnion_subset fun hsub ↦ hsub
  rw [hU_eq]
  simp only [Set.preimage_iUnion]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun q ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hclosedBall (d n) (q : ℝ)

/-- **Bochner–Phillips `L²` duality theorem.** On a `σ`-finite measure space `(α, μ)`, when `F` is
a separable real normed space whose continuous dual `StrongDual ℝ F` is also separable, every
continuous linear functional on `Lp F 2 μ` is represented by `TauCeti.bochnerDualMap ℝ F μ 2 2 g`
for some `g : Lp (StrongDual ℝ F) 2 μ`. -/
theorem bochnerDualMap_two_surjective {α F : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [SigmaFinite μ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace.SeparableSpace F] [TopologicalSpace.SeparableSpace (StrongDual ℝ F)] :
    Function.Surjective (TauCeti.bochnerDualMap ℝ F μ 2 2) := by
  intro Λ
  classical
  let S : F →L[ℝ] Lp ℝ 2 μ →L[ℝ] Lp F 2 μ :=
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip).compLpL₂ 2 μ
  have hS_ae : ∀ (v : F) (h : Lp ℝ 2 μ), S v h =ᵐ[μ] fun x ↦ h x • v := fun v h ↦
    (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip) v).coeFn_compLp h
  let D_scal := dualEquiv ℝ μ 2 2 ENNReal.ofNat_ne_top
  let Φ : F →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun v ↦ D_scal.symm (Λ.comp (S v))
      map_add' := fun v₁ v₂ ↦ by rw [S.map_add, ContinuousLinearMap.comp_add, map_add]
      map_smul' := fun r v ↦ by
        rw [S.map_smul, ContinuousLinearMap.comp_smul, map_smul, RingHom.id_apply] }
  have hΦ_int : ∀ (v : F) (h : Lp ℝ 2 μ), ∫ x, Φ v x * h x ∂μ = Λ (S v h) := fun v h ↦
    integral_dualEquiv_symm_mul ENNReal.ofNat_ne_top (Λ.comp (S v)) h
  let e : ℕ → F := TopologicalSpace.denseSeq F
  have he_dense : DenseRange e := TopologicalSpace.denseRange_denseSeq F
  let qComb : List (ℚ × ℕ) → F := fun l ↦ (l.map fun p ↦ (p.1 : ℝ) • e p.2).sum
  have hqComb_add : ∀ l₁ l₂, qComb (l₁ ++ l₂) = qComb l₁ + qComb l₂ := fun l₁ l₂ ↦ by
    simp [qComb, List.map_append, List.sum_append]
  have hqComb_smul : ∀ (q : ℚ) (l : List (ℚ × ℕ)),
      qComb (l.map fun p ↦ (q * p.1, p.2)) = (q : ℝ) • qComb l := by
    intro q l
    induction l with
    | nil => simp [qComb]
    | cons hd tl ih =>
      simp only [qComb, List.map_cons, List.sum_cons, smul_add] at ih ⊢
      rw [ih, Rat.cast_mul, mul_smul]
  have hqComb_dense : DenseRange qComb :=
    he_dense.mono (by rintro _ ⟨n, rfl⟩; exact ⟨[(1, n)], by simp [qComb]⟩)
  let ψ : List (ℚ × ℕ) → α → ℝ := fun l ↦ (Φ (qComb l) : α → ℝ)
  have hψ_sm : ∀ l, StronglyMeasurable (ψ l) := fun l ↦ Lp.stronglyMeasurable (Φ (qComb l))
  have hψ_add_ae : ∀ᵐ x ∂μ, ∀ l₁ l₂, ψ (l₁ ++ l₂) x = ψ l₁ x + ψ l₂ x := by
    refine ae_all_iff.mpr fun l₁ ↦ ae_all_iff.mpr fun l₂ ↦ ?_
    have heq : Φ (qComb (l₁ ++ l₂)) = Φ (qComb l₁) + Φ (qComb l₂) := by
      rw [hqComb_add, Φ.map_add]
    filter_upwards [Lp.coeFn_add (Φ (qComb l₁)) (Φ (qComb l₂))] with x hx
    simpa only [ψ, heq, Pi.add_apply] using hx
  have hψ_smul_ae : ∀ᵐ x ∂μ, ∀ (q : ℚ) l,
      ψ (l.map fun p ↦ (q * p.1, p.2)) x = (q : ℝ) * ψ l x := by
    refine ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun l ↦ ?_
    have heq : Φ (qComb (l.map fun p ↦ (q * p.1, p.2))) = (q : ℝ) • Φ (qComb l) := by
      rw [hqComb_smul, Φ.map_smul]
    filter_upwards [Lp.coeFn_smul (q : ℝ) (Φ (qComb l))] with x hx
    simpa only [ψ, heq, Pi.smul_apply, smul_eq_mul] using hx
  have hψ_zero_ae : ∀ᵐ x ∂μ, ∀ l, qComb l = 0 → ψ l x = 0 := by
    refine ae_all_iff.mpr fun l ↦ ?_
    by_cases hl : qComb l = 0
    · have heq : Φ (qComb l) = 0 := by rw [hl, map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx _
      simpa only [ψ, heq, Pi.zero_apply] using hx
    · exact Eventually.of_forall fun _ h ↦ (hl h).elim
  let Ω₀ : Set α :=
    (⋂ l₁ : List (ℚ × ℕ), ⋂ l₂ : List (ℚ × ℕ), {x | ψ (l₁ ++ l₂) x = ψ l₁ x + ψ l₂ x}) ∩
    (⋂ q : ℚ, ⋂ l : List (ℚ × ℕ), {x | ψ (l.map fun p ↦ (q * p.1, p.2)) x = (q : ℝ) * ψ l x}) ∩
    (⋂ l : List (ℚ × ℕ), {x | qComb l = 0 → ψ l x = 0})
  have hΩ₀_meas : MeasurableSet Ω₀ := by
    refine ((MeasurableSet.iInter fun l₁ ↦ MeasurableSet.iInter fun l₂ ↦
      measurableSet_eq_fun (hψ_sm (l₁ ++ l₂)).measurable
        ((hψ_sm l₁).measurable.add (hψ_sm l₂).measurable)).inter ?_).inter ?_
    · exact MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun l ↦
        measurableSet_eq_fun (hψ_sm _).measurable (measurable_const.mul (hψ_sm l).measurable)
    · refine MeasurableSet.iInter fun l ↦ ?_
      by_cases hl : qComb l = 0
      · simpa [hl] using measurableSet_eq_fun (hψ_sm l).measurable measurable_const
      · simp [hl]
  have hΩ₀_ae : ∀ᵐ x ∂μ, x ∈ Ω₀ := by
    filter_upwards [hψ_add_ae, hψ_smul_ae, hψ_zero_ae] with x h1 h2 h3
    exact ⟨⟨Set.mem_iInter.mpr fun l₁ ↦ Set.mem_iInter.mpr fun l₂ ↦ h1 l₁ l₂,
      Set.mem_iInter.mpr fun q ↦ Set.mem_iInter.mpr fun l ↦ h2 q l⟩,
      Set.mem_iInter.mpr fun l ↦ h3 l⟩
  obtain ⟨γ, hγ_surj⟩ := exists_surjective_nat (List (ℚ × ℕ))
  let v : ℕ → F := fun k ↦ if qComb (γ k) = 0 then 0 else ‖qComb (γ k)‖⁻¹ • qComb (γ k)
  have hv_norm : ∀ k, ‖v k‖ ≤ 1 := fun k ↦ by
    dsimp only [v]; split_ifs with hk
    · simp
    · have hpos : 0 < ‖qComb (γ k)‖ := norm_pos_iff.mpr hk
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  let φ : ℕ → α → ℝ := fun k x ↦ if qComb (γ k) = 0 then 0 else ‖qComb (γ k)‖⁻¹ * ψ (γ k) x
  have hφ_meas : ∀ k, Measurable (φ k) := fun k ↦ by
    dsimp only [φ]; split_ifs
    · exact measurable_const
    · exact measurable_const.mul (hψ_sm (γ k)).measurable
  have hφ_lp : ∀ k, MemLp (φ k) 2 μ := fun k ↦ by
    dsimp only [φ]; split_ifs
    · exact MemLp.zero
    · exact (Lp.memLp (Φ (qComb (γ k)))).const_mul ‖qComb (γ k)‖⁻¹
  have hpair_φ : ∀ (k : ℕ) (s : α → ℝ) (hs : MemLp s 2 μ),
      Λ (S (v k) (hs.toLp s)) = ∫ x, φ k x * s x ∂μ := by
    intro k s hs; rw [← hΦ_int (v k) (hs.toLp s)]
    by_cases hk : qComb (γ k) = 0
    · have hv0 : v k = 0 := by simp only [v, hk, ↓reduceIte]
      have hΦ0 : Φ (v k) = 0 := by rw [hv0, map_zero]
      refine integral_congr_ae (Lp.coeFn_zero ℝ 2 μ |>.mono fun x hx0 ↦ ?_)
      have hfx0 : Φ (v k) x = 0 := by simpa [hΦ0] using hx0
      simp only [hfx0, zero_mul, φ, hk, ↓reduceIte]
    · have hv_eq : v k = ‖qComb (γ k)‖⁻¹ • qComb (γ k) := by simp only [v, hk, ↓reduceIte]
      have hΦ_eq : Φ (v k) = ‖qComb (γ k)‖⁻¹ • Φ (qComb (γ k)) := by rw [hv_eq, Φ.map_smul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul ‖qComb (γ k)‖⁻¹ (Φ (qComb (γ k))), hs.coeFn_toLp]
        with x hsm hsx
      have hfx : Φ (v k) x = ‖qComb (γ k)‖⁻¹ * ψ (γ k) x := by
        simpa only [hΦ_eq, Pi.smul_apply, smul_eq_mul, ψ] using hsm
      simp only [hfx, hsx, φ, hk, ↓reduceIte]
  let qSlope : List (ℚ × ℕ) → α → ℝ := fun l x ↦
    if qComb l = 0 then 0 else |ψ l x| / ‖qComb l‖
  have hqSlope_meas : ∀ l, Measurable (qSlope l) := fun l ↦ by
    dsimp only [qSlope]
    split_ifs
    · exact measurable_const
    · exact (continuous_abs.measurable.comp (hψ_sm l).measurable).div_const ‖qComb l‖
  have habs_φ : ∀ k x, |φ k x| = qSlope (γ k) x := by
    intro k x
    dsimp only [φ, qSlope]
    split_ifs with hk
    · simp
    · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), div_eq_inv_mul]
  let m : ℕ → α → ℝ := fun N x ↦
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ |φ k x|)
  have hm_nn : ∀ N x, 0 ≤ m N x := fun N x ↦
    (abs_nonneg (φ 0 x)).trans
      (Finset.le_sup' (fun k ↦ |φ k x|) (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
  have hm_meas : ∀ N, Measurable (m N) := fun N ↦
    measurable_sup'_range_succ (fun k x ↦ |φ k x|)
      (fun k ↦ continuous_abs.measurable.comp (hφ_meas k)) N
  have hm_est : ∀ N, MemLp (m N) 2 μ ∧ eLpNorm (m N) 2 μ ≤ ENNReal.ofReal ‖Λ‖ := fun N ↦
    eLpNorm_sup_abs_le_of_pairing Λ v hv_norm φ hφ_meas hφ_lp hpair_φ N
  let Mₑ : α → ℝ≥0∞ := fun x ↦ ⨆ l : List (ℚ × ℕ), ENNReal.ofReal (qSlope l x)
  have hMₑ_meas : Measurable Mₑ :=
    Measurable.iSup fun l ↦ ENNReal.measurable_ofReal.comp (hqSlope_meas l)
  have hMₑ_eq_iSup : ∀ x, Mₑ x = ⨆ N : ℕ, ENNReal.ofReal (m N x) := by
    intro x
    have h1 : Mₑ x = ⨆ k : ℕ, ENNReal.ofReal (|φ k x|) := by
      simp_rw [habs_φ]
      exact (hγ_surj.iSup_comp (fun l ↦ ENNReal.ofReal (qSlope l x))).symm
    rw [h1]
    refine le_antisymm
      (iSup_le fun k ↦ le_iSup_of_le k (ENNReal.ofReal_le_ofReal
        (Finset.le_sup' (fun j ↦ |φ j x|) (Finset.mem_range.mpr (Nat.lt_succ_self k)))))
      (iSup_le fun N ↦ ?_)
    obtain ⟨k₀, _, hk₀_eq⟩ :=
      Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one (fun j ↦ |φ j x|)
    change ENNReal.ofReal ((Finset.range (N + 1)).sup' _ _) ≤ _
    rw [hk₀_eq]
    exact le_iSup (fun k ↦ ENNReal.ofReal (|φ k x|)) k₀
  have hlint_le : ∫⁻ x, Mₑ x ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal ‖Λ‖ ^ (2 : ℝ) := by
    have hsup_sq : ∀ x, Mₑ x ^ (2 : ℝ) = ⨆ N : ℕ, ENNReal.ofReal (m N x) ^ (2 : ℝ) := fun x ↦ by
      rw [hMₑ_eq_iSup x]
      let Sx : ℝ≥0∞ := ⨆ N : ℕ, ENNReal.ofReal (m N x) ^ (2 : ℝ)
      refine le_antisymm ?_
        (iSup_le fun N ↦ ENNReal.rpow_le_rpow
          (le_iSup (fun k ↦ ENNReal.ofReal (m k x)) N) zero_le_two)
      have hle_half : (⨆ N : ℕ, ENNReal.ofReal (m N x)) ≤ Sx ^ (1 / 2 : ℝ) := by
        refine iSup_le fun N ↦ ?_
        have hN : ENNReal.ofReal (m N x) ^ (2 : ℝ) ≤ Sx :=
          le_iSup (fun k ↦ ENNReal.ofReal (m k x) ^ (2 : ℝ)) N
        calc ENNReal.ofReal (m N x)
            = (ENNReal.ofReal (m N x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
          _ ≤ Sx ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hN (by positivity)
      calc (⨆ N : ℕ, ENNReal.ofReal (m N x)) ^ (2 : ℝ)
          ≤ (Sx ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hle_half zero_le_two
        _ = Sx := by rw [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
    simp_rw [hsup_sq]
    rw [lintegral_iSup (f := fun N x ↦ ENNReal.ofReal (m N x) ^ (2 : ℝ))
      (fun N ↦ (ENNReal.measurable_ofReal.comp (hm_meas N)).pow_const (2 : ℝ))
      (fun i j hij x ↦ ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        (Finset.sup'_mono (fun k ↦ |φ k x|)
          (Finset.range_mono (Nat.add_le_add_right hij 1)) Finset.nonempty_range_add_one))
        zero_le_two)]
    refine iSup_le fun N ↦ ?_
    have hint_eq : ∫⁻ x, ENNReal.ofReal (m N x) ^ (2 : ℝ) ∂μ = eLpNorm (m N) 2 μ ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (hm_meas N).aestronglyMeasurable, ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
        inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
      exact lintegral_congr fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hm_nn N x)]
    exact hint_eq ▸ ENNReal.rpow_le_rpow (hm_est N).2 zero_le_two
  have hMₑ_lt_top_ae : ∀ᵐ x ∂μ, Mₑ x < ∞ := by
    have hlt_sq : ∀ᵐ x ∂μ, Mₑ x ^ (2 : ℝ) < ∞ :=
      ae_lt_top (hMₑ_meas.pow_const (2 : ℝ))
        (hlint_le.trans_lt (ENNReal.rpow_lt_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top)).ne
    refine hlt_sq.mono fun x hx ↦ ?_
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos two_pos] at hx; exact lt_irrefl _ hx
  let Ω₁ : Set α := Ω₀ ∩ {x | Mₑ x < ∞}
  have hΩ₁_meas : MeasurableSet Ω₁ :=
    hΩ₀_meas.inter (measurableSet_lt hMₑ_meas measurable_const)
  have hΩ₁_ae : ∀ᵐ x ∂μ, x ∈ Ω₁ := hΩ₀_ae.and hMₑ_lt_top_ae
  have happrox_ex : ∀ y : F, ∃ seq : ℕ → List (ℚ × ℕ),
      Tendsto (fun k ↦ qComb (seq k)) atTop (𝓝 y) := fun y ↦ by
    obtain ⟨seq_v, hseq_v⟩ := mem_closure_iff_seq_limit.mp (hqComb_dense y)
    choose l hl using fun k ↦ hseq_v.1 k
    exact ⟨l, by simpa only [hl] using hseq_v.2⟩
  choose approx happrox using happrox_ex
  have hψ_bound_Ω₁ : ∀ x ∈ Ω₁, ∀ l : List (ℚ × ℕ), |ψ l x| ≤ (Mₑ x).toReal * ‖qComb l‖ := by
    intro x hx l
    by_cases hl : qComb l = 0
    · have h0 : ψ l x = 0 := Set.mem_iInter.mp hx.1.2 l hl
      simp [hl, h0]
    · have hpos : 0 < ‖qComb l‖ := norm_pos_iff.mpr hl
      have hle_e : ENNReal.ofReal (|ψ l x| / ‖qComb l‖) ≤ Mₑ x := by
        simpa only [qSlope, hl, ↓reduceIte] using le_iSup (fun d ↦ ENNReal.ofReal (qSlope d x)) l
      have hle_r : |ψ l x| / ‖qComb l‖ ≤ (Mₑ x).toReal :=
        (ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hpos.le)) ▸
          ENNReal.toReal_mono hx.2.ne hle_e
      exact (div_le_iff₀ hpos).mp hle_r
  have hψ_lip_Ω₁ : ∀ x ∈ Ω₁, ∀ l₁ l₂ : List (ℚ × ℕ),
      |ψ l₁ x - ψ l₂ x| ≤ (Mₑ x).toReal * ‖qComb l₁ - qComb l₂‖ := by
    intro x hx l₁ l₂
    let negL : List (ℚ × ℕ) := l₂.map fun p ↦ ((-1 : ℚ) * p.1, p.2)
    have hadd := Set.mem_iInter.mp (Set.mem_iInter.mp hx.1.1.1 l₁) negL
    have hsm := Set.mem_iInter.mp (Set.mem_iInter.mp hx.1.1.2 (-1 : ℚ)) l₂
    have hbd := hψ_bound_Ω₁ x hx (l₁ ++ negL)
    have hsub_ψ : ψ (l₁ ++ negL) x = ψ l₁ x - ψ l₂ x := by
      rw [hadd, hsm]; ring
    have hsub_q : qComb (l₁ ++ negL) = qComb l₁ - qComb l₂ := by
      have hneg : qComb negL = -qComb l₂ := by
        simpa only [Rat.cast_neg, Rat.cast_one, neg_one_smul] using hqComb_smul (-1 : ℚ) l₂
      rw [hqComb_add, hneg, sub_eq_add_neg]
    rwa [hsub_ψ, hsub_q] at hbd
  have hψ_cauchy_Ω₁ : ∀ x ∈ Ω₁, ∀ (seq : ℕ → List (ℚ × ℕ)) (y : F),
      Tendsto (fun k ↦ qComb (seq k)) atTop (𝓝 y) → CauchySeq (fun k ↦ ψ (seq k) x) := by
    intro x hx seq y hseq
    have hc := hseq.cauchySeq; rw [Metric.cauchySeq_iff] at hc ⊢
    intro ε hε
    let Kx : ℝ := (Mₑ x).toReal + 1
    have hKx : 0 < Kx := by positivity
    obtain ⟨N, hN⟩ := hc (ε / Kx) (div_pos hε hKx)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have hlt := hN i hi j hj; rw [_root_.dist_eq_norm] at hlt; rw [Real.dist_eq]
    calc |ψ (seq i) x - ψ (seq j) x|
        ≤ (Mₑ x).toReal * ‖qComb (seq i) - qComb (seq j)‖ := hψ_lip_Ω₁ x hx (seq i) (seq j)
      _ ≤ Kx * ‖qComb (seq i) - qComb (seq j)‖ :=
          mul_le_mul_of_nonneg_right (by dsimp only [Kx]; linarith) (norm_nonneg _)
      _ < Kx * (ε / Kx) := mul_lt_mul_of_pos_left hlt hKx
      _ = ε := mul_div_cancel₀ ε hKx.ne'
  let gFun : α → F → ℝ := fun x y ↦
    @ite _ (x ∈ Ω₁) (Classical.propDecidable _)
      (limUnder atTop (fun k ↦ ψ (approx y k) x)) 0
  have hgFun_lim : ∀ x ∈ Ω₁, ∀ (seq : ℕ → List (ℚ × ℕ)) (y : F),
      Tendsto (fun k ↦ qComb (seq k)) atTop (𝓝 y) →
      Tendsto (fun k ↦ ψ (seq k) x) atTop (𝓝 (gFun x y)) := by
    intro x hx seq y hseq
    have hbase : Tendsto (fun k ↦ ψ (approx y k) x) atTop (𝓝 (gFun x y)) := by
      simp only [gFun, hx, ↓reduceIte]
      exact (hψ_cauchy_Ω₁ x hx (approx y) y (happrox y)).tendsto_limUnder
    have hdiff0 : Tendsto (fun k ↦ ψ (seq k) x - ψ (approx y k) x) atTop (𝓝 0) := by
      have hnorm0 : Tendsto (fun k ↦ (Mₑ x).toReal * ‖qComb (seq k) - qComb (approx y k)‖)
          atTop (𝓝 0) := by
        simpa only [sub_self, _root_.norm_zero, mul_zero] using
          ((hseq.sub (happrox y)).norm).const_mul (Mₑ x).toReal
      exact squeeze_zero_norm (fun k ↦ by
        rw [Real.norm_eq_abs]; exact hψ_lip_Ω₁ x hx (seq k) (approx y k)) hnorm0
    simpa only [sub_add_cancel, zero_add] using hdiff0.add hbase
  have hgFun_qComb : ∀ x ∈ Ω₁, ∀ l : List (ℚ × ℕ), gFun x (qComb l) = ψ l x := fun x hx l ↦
    tendsto_nhds_unique (hgFun_lim x hx (fun _ ↦ l) (qComb l) tendsto_const_nhds) tendsto_const_nhds
  have hg_clm : ∀ x ∈ Ω₁, ∃ gx : StrongDual ℝ F,
      (∀ y : F, gx y = gFun x y) ∧ ‖gx‖ ≤ (Mₑ x).toReal := by
    intro x hx
    have hadd : ∀ y₁ y₂ : F, gFun x (y₁ + y₂) = gFun x y₁ + gFun x y₂ := by
      intro y₁ y₂
      have h1 := hgFun_lim x hx (fun k ↦ approx y₁ k ++ approx y₂ k) (y₁ + y₂) (by
        have heq : (fun k ↦ qComb (approx y₁ k ++ approx y₂ k)) =
            fun k ↦ qComb (approx y₁ k) + qComb (approx y₂ k) :=
          funext fun k ↦ hqComb_add (approx y₁ k) (approx y₂ k)
        rw [heq]; exact (happrox y₁).add (happrox y₂))
      have h2 := (hgFun_lim x hx (approx y₁) y₁ (happrox y₁)).add
        (hgFun_lim x hx (approx y₂) y₂ (happrox y₂))
      have hseq_eq : (fun k ↦ ψ (approx y₁ k ++ approx y₂ k) x) =
          fun k ↦ ψ (approx y₁ k) x + ψ (approx y₂ k) x :=
        funext fun k ↦ Set.mem_iInter.mp (Set.mem_iInter.mp hx.1.1.1 (approx y₁ k)) (approx y₂ k)
      rw [hseq_eq] at h1
      exact tendsto_nhds_unique h1 h2
    have hbd : ∀ y : F, |gFun x y| ≤ (Mₑ x).toReal * ‖y‖ := fun y ↦
      le_of_tendsto_of_tendsto ((hgFun_lim x hx (approx y) y (happrox y)).abs)
        (((happrox y).norm).const_mul (Mₑ x).toReal)
        (Eventually.of_forall fun k ↦ hψ_bound_Ω₁ x hx (approx y k))
    have hsmul_rat : ∀ (q : ℚ) (y : F), gFun x ((q : ℝ) • y) = (q : ℝ) * gFun x y := by
      intro q y
      let seq : ℕ → List (ℚ × ℕ) := fun k ↦ (approx y k).map fun p ↦ (q * p.1, p.2)
      have h1 := hgFun_lim x hx seq ((q : ℝ) • y) (by
        have heq : (fun k ↦ qComb (seq k)) = fun k ↦ (q : ℝ) • qComb (approx y k) :=
          funext fun k ↦ hqComb_smul q (approx y k)
        rw [heq]; exact tendsto_const_nhds.smul (happrox y))
      have h2 := (hgFun_lim x hx (approx y) y (happrox y)).const_mul (q : ℝ)
      have hseq_eq : (fun k ↦ ψ (seq k) x) = fun k ↦ (q : ℝ) * ψ (approx y k) x :=
        funext fun k ↦ Set.mem_iInter.mp (Set.mem_iInter.mp hx.1.1.2 q) (approx y k)
      rw [hseq_eq] at h1
      exact tendsto_nhds_unique h1 h2
    have hsmul : ∀ (r : ℝ) (y : F), gFun x (r • y) = r * gFun x y := by
      intro r y
      obtain ⟨rseq, hrseq⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast r)
      choose rn hrn using fun k ↦ hrseq.1 k
      have hlim_r : Tendsto (fun k ↦ (rn k : ℝ)) atTop (𝓝 r) := by simpa only [hrn] using hrseq.2
      have hlim_rhs : Tendsto (fun k ↦ (rn k : ℝ) * gFun x y) atTop (𝓝 (r * gFun x y)) :=
        hlim_r.mul_const (gFun x y)
      have hdiff0 : Tendsto (fun k ↦ gFun x ((rn k : ℝ) • y) - gFun x (r • y)) atTop (𝓝 0) := by
        have hsub : ∀ k, gFun x ((rn k : ℝ) • y) - gFun x (r • y) =
            gFun x (((rn k : ℝ) - r) • y) := fun k ↦ by
          have h0 : gFun x 0 = 0 := by simpa using hbd 0
          have hneg : gFun x (-(r • y)) = -gFun x (r • y) := by
            have := hadd (r • y) (-(r • y)); rw [add_neg_cancel, h0] at this; linarith
          have h1 := hadd ((rn k : ℝ) • y) (-(r • y))
          rw [← sub_eq_add_neg, hneg, ← sub_eq_add_neg] at h1
          rw [sub_smul, h1]
        simp_rw [hsub]
        have hnorm0 : Tendsto (fun k ↦ (Mₑ x).toReal * ‖((rn k : ℝ) - r) • y‖) atTop (𝓝 0) := by
          simpa only [sub_self, zero_smul, _root_.norm_zero, mul_zero] using
            (((hlim_r.sub (tendsto_const_nhds (x := r))).smul
              (tendsto_const_nhds (x := y))).norm).const_mul (Mₑ x).toReal
        exact squeeze_zero_norm (fun k ↦ by rw [Real.norm_eq_abs]; exact hbd _) hnorm0
      have hlim_lhs : Tendsto (fun k ↦ gFun x ((rn k : ℝ) • y)) atTop (𝓝 (gFun x (r • y))) := by
        simpa only [sub_add_cancel, zero_add] using
          hdiff0.add (tendsto_const_nhds (x := gFun x (r • y)))
      simp_rw [hsmul_rat] at hlim_lhs
      exact tendsto_nhds_unique hlim_lhs hlim_rhs
    let L : F →ₗ[ℝ] ℝ :=
      { toFun := gFun x
        map_add' := hadd
        map_smul' := fun r y ↦ by simpa only [RingHom.id_apply, smul_eq_mul] using hsmul r y }
    let gx : StrongDual ℝ F :=
      L.mkContinuous (Mₑ x).toReal fun y ↦ by rw [Real.norm_eq_abs]; exact hbd y
    exact ⟨gx, fun _ ↦ rfl, LinearMap.mkContinuous_norm_le L ENNReal.toReal_nonneg _⟩
  have hg_ex : ∀ x : α, ∃ gx : StrongDual ℝ F,
      (x ∈ Ω₁ → (∀ y : F, gx y = gFun x y) ∧ ‖gx‖ ≤ (Mₑ x).toReal) ∧ (x ∉ Ω₁ → gx = 0) :=
    fun x ↦ by
      by_cases hx : x ∈ Ω₁
      · obtain ⟨gx, hgx_eq, hgx_norm⟩ := hg_clm x hx
        exact ⟨gx, fun _ ↦ ⟨hgx_eq, hgx_norm⟩, fun h ↦ (h hx).elim⟩
      · exact ⟨0, fun h ↦ (hx h).elim, fun _ ↦ rfl⟩
  choose g hg_good hg_bad using hg_ex
  have hg_sm : StronglyMeasurable g := by
    refine stronglyMeasurable_strongDual_of_forall_eval_measurable fun y ↦ ?_
    have hfun : (fun x ↦ g x y) = fun x ↦ gFun x y := funext fun x ↦ by
      by_cases hx : x ∈ Ω₁
      · exact (hg_good x hx).1 y
      · simp [gFun, hx, hg_bad x hx]
    rw [hfun]
    refine measurable_of_tendsto_metrizable (f := fun k x ↦ Ω₁.indicator (ψ (approx y k)) x)
      (fun k ↦ (hψ_sm (approx y k)).measurable.indicator hΩ₁_meas)
      (tendsto_pi_nhds.mpr fun x ↦ ?_)
    by_cases hx : x ∈ Ω₁
    · simpa only [Set.indicator_of_mem hx] using hgFun_lim x hx (approx y) y (happrox y)
    · simp only [gFun, hx, ↓reduceIte, Set.indicator_of_notMem hx]; exact tendsto_const_nhds
  have hg_enorm : ∀ x, ‖g x‖ₑ ≤ Mₑ x := fun x ↦ by
    by_cases hx : x ∈ Ω₁
    · calc ‖g x‖ₑ = ENNReal.ofReal ‖g x‖ := (ofReal_norm (g x)).symm
        _ ≤ ENNReal.ofReal (Mₑ x).toReal := ENNReal.ofReal_le_ofReal (hg_good x hx).2
        _ = Mₑ x := ENNReal.ofReal_toReal hx.2.ne
    · simp [hg_bad x hx]
  have hg_lp : MemLp g 2 μ := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hg_sm.aestronglyMeasurable,
      ENNReal.toReal_ofNat]
    have hle : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal ‖Λ‖ ^ (2 : ℝ) :=
      (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hg_enorm x) zero_le_two).trans hlint_le
    exact (ENNReal.rpow_le_rpow hle (by positivity)).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.rpow_lt_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top).ne)
  refine ⟨hg_lp.toLp g, ?_⟩
  let Λ' : StrongDual ℝ (Lp F 2 μ) := TauCeti.bochnerDualMap ℝ F μ 2 2 (hg_lp.toLp g)
  have hagree_S : ∀ (w : F) (h : Lp ℝ 2 μ), Λ' (S w h) = Λ (S w h) := fun w h ↦ by
    have hcont' : Continuous fun z : F ↦ Λ' (S z h) :=
      Λ'.continuous.comp ((ContinuousLinearMap.apply ℝ (Lp F 2 μ) h).continuous.comp S.continuous)
    have hcont : Continuous fun z : F ↦ Λ (S z h) :=
      Λ.continuous.comp ((ContinuousLinearMap.apply ℝ (Lp F 2 μ) h).continuous.comp S.continuous)
    refine hqComb_dense.induction ?_ (isClosed_eq hcont' hcont) w
    rintro _ ⟨l, rfl⟩
    rw [← hΦ_int (qComb l) h]
    change TauCeti.bochnerDualMap ℝ F μ 2 2 (hg_lp.toLp g) (S (qComb l) h) = _
    rw [TauCeti.bochnerDualMap_apply]; refine integral_congr_ae ?_
    filter_upwards [hg_lp.coeFn_toLp, hS_ae (qComb l) h, hΩ₁_ae] with x hgx hsx hx
    rw [hgx, hsx, map_smul, smul_eq_mul, (hg_good x hx).1 (qComb l), hgFun_qComb x hx l, mul_comm]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  refine @Lp.induction _ _ _ _ _ _ _ ENNReal.ofNat_ne_top
    (fun f : Lp F 2 μ ↦ Λ' f = Λ f) ?_ ?_ (isClosed_eq Λ'.continuous Λ.continuous) f
  · intro w s hs hμs
    have hind_eq : indicatorConstLp 2 hs hμs.ne w =
        S w (indicatorConstLp 2 hs hμs.ne (1 : ℝ)) := by
      refine Lp.ext ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := w),
        hS_ae w (indicatorConstLp 2 hs hμs.ne (1 : ℝ)),
        indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := (1 : ℝ))] with x h1 h2 h3
      rw [h1, h2, h3]; by_cases hxs : x ∈ s <;> simp [hxs]
    rw [Lp.simpleFunc.coe_indicatorConst, hind_eq]
    exact hagree_S w (indicatorConstLp 2 hs hμs.ne (1 : ℝ))
  · intro _ _ _ _ _ h1 h2; rw [map_add, map_add, h1, h2]

section DualBochnerL2EquivAPI

variable {α F : Type*} {mα : MeasurableSpace α} {μ : Measure α} [SigmaFinite μ]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace.SeparableSpace F] [TopologicalSpace.SeparableSpace (StrongDual ℝ F)]

variable (F μ) in
/-- Bundled Bochner–Phillips linear isometric equivalence
`Lp (StrongDual ℝ F) 2 μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp F 2 μ)` when `μ` is `σ`-finite and both `F` and
`StrongDual ℝ F` are separable real normed spaces. -/
noncomputable def dualBochnerL2Equiv :
    Lp (StrongDual ℝ F) 2 μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp F 2 μ) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (TauCeti.bochnerDualMap ℝ F μ 2 2).toLinearMap
      norm_map' := TauCeti.norm_bochnerDualMap_of_ne_top ENNReal.ofNat_ne_top }
    (bochnerDualMap_two_surjective (F := F))

/-- Pointwise integral evaluation of `MeasureTheory.Lp.dualBochnerL2Equiv`. -/
@[grind =]
theorem dualBochnerL2Equiv_apply (g : Lp (StrongDual ℝ F) 2 μ) (f : Lp F 2 μ) :
    dualBochnerL2Equiv F μ g f = ∫ x, g x (f x) ∂μ :=
  TauCeti.bochnerDualMap_apply g f

/-- Coercion of `MeasureTheory.Lp.dualBochnerL2Equiv` to a function agrees with
`TauCeti.bochnerDualMap`. -/
@[simp]
theorem coe_dualBochnerL2Equiv :
    ⇑(dualBochnerL2Equiv F μ) = TauCeti.bochnerDualMap ℝ F μ 2 2 :=
  LinearIsometryEquiv.coe_ofSurjective _ _

/-- Left inverse identity for `MeasureTheory.Lp.dualBochnerL2Equiv` on `TauCeti.bochnerDualMap`. -/
@[simp, grind =]
theorem dualBochnerL2Equiv_symm_bochnerDualMap (g : Lp (StrongDual ℝ F) 2 μ) :
    (dualBochnerL2Equiv F μ).symm (TauCeti.bochnerDualMap ℝ F μ 2 2 g) = g := by
  rw [← coe_dualBochnerL2Equiv, LinearIsometryEquiv.symm_apply_apply]

/-- Right inverse identity for `MeasureTheory.Lp.dualBochnerL2Equiv` and
`TauCeti.bochnerDualMap`. -/
@[simp, grind =]
theorem bochnerDualMap_dualBochnerL2Equiv_symm (Λ : StrongDual ℝ (Lp F 2 μ)) :
    TauCeti.bochnerDualMap ℝ F μ 2 2 ((dualBochnerL2Equiv F μ).symm Λ) = Λ := by
  rw [← coe_dualBochnerL2Equiv, LinearIsometryEquiv.apply_symm_apply]

/-- Integral pairing against `(dualBochnerL2Equiv F μ).symm Λ` reproduces `Λ f`. -/
@[simp]
theorem integral_dualBochnerL2Equiv_symm_apply
    (Λ : StrongDual ℝ (Lp F 2 μ)) (f : Lp F 2 μ) :
    ∫ x, (dualBochnerL2Equiv F μ).symm Λ x (f x) ∂μ = Λ f := by
  rw [← dualBochnerL2Equiv_apply, LinearIsometryEquiv.apply_symm_apply]

end DualBochnerL2EquivAPI

/-- **Bochner–Phillips `L²` reflexivity theorem.** For any `σ`-finite measure space `(α, μ)` and
separable reflexive real Banach space `E`, the Bochner space `Lp E 2 μ` is reflexive. -/
theorem surjective_inclusionInDoubleDual_two_of_separable_reflexive
    {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [SigmaFinite μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp E 2 μ)) := by
  let J : E ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ E) :=
    LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ) hE
  have hsep_dd : TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ E)) := by
    refine TopologicalSpace.isSeparable_univ_iff.mp ?_
    rw [← J.surjective.range_eq, ← Set.image_univ]
    exact (TopologicalSpace.IsSeparable.of_separableSpace Set.univ).image J.continuous
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ E)) := hsep_dd
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ E) :=
    TauCeti.separableSpace_of_separableSpace_strongDual ℝ (StrongDual ℝ E)
  let D₁ := dualBochnerL2Equiv E μ
  let D₂ := dualBochnerL2Equiv (StrongDual ℝ E) μ
  intro Ψ
  let ψ₁ : StrongDual ℝ (Lp (StrongDual ℝ E) 2 μ) :=
    Ψ.comp D₁.toContinuousLinearEquiv.toContinuousLinearMap
  let G : Lp (StrongDual ℝ (StrongDual ℝ E)) 2 μ := D₂.symm ψ₁
  let JinvL : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] E :=
    J.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let f : Lp E 2 μ := JinvL.compLp G
  refine ⟨f, ContinuousLinearMap.ext fun Λ ↦ ?_⟩
  obtain ⟨g, rfl⟩ := D₁.surjective Λ
  have h1 : NormedSpace.inclusionInDoubleDual ℝ (Lp E 2 μ) f (D₁ g) = ∫ x, g x (f x) ∂μ :=
    dualBochnerL2Equiv_apply g f
  have h2 : Ψ (D₁ g) = ∫ x, G x (g x) ∂μ := by
    change ψ₁ g = _
    rw [← D₂.apply_symm_apply ψ₁]
    exact dualBochnerL2Equiv_apply G g
  rw [h1, h2]
  refine integral_congr_ae ((JinvL.coeFn_compLp G).mono fun x hfx ↦ ?_)
  dsimp only
  change (g x) ((JinvL.compLp G) x) = (G x) (g x)
  rw [hfx]
  have hJJ : J (J.symm (G x)) = G x := J.apply_symm_apply (G x)
  exact DFunLike.congr_fun hJJ (g x)

end BochnerDuality

end MeasureTheory.Lp

/-! ### 2. Weak Compactness in Reflexive Normed Spaces and Weak Continuity -/

section WeakCompactnessAndLinearImages

/-- Continuous linear maps between real normed spaces send weakly compact sets to weakly compact
sets. -/
theorem ContinuousLinearMap.isCompact_toWeakSpace_image
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) {K : Set X}
    (hK : IsCompact (toWeakSpace ℝ X '' K)) :
    IsCompact (toWeakSpace ℝ Y '' (T '' K)) := by
  have himg : WeakSpace.map T '' (toWeakSpace ℝ X '' K) = toWeakSpace ℝ Y '' (T '' K) := by
    rw [Set.image_image, Set.image_image]
    rfl
  rw [← himg]
  exact hK.image (WeakSpace.map T).continuous

/-- If `K` is a convex weakly compact subset of a real normed space `X`, then for any continuous
linear map `T : X →L[ℝ] Y` into a real normed space `Y`, the image `T '' K` is norm-closed in
`Y`. -/
theorem ContinuousLinearMap.isClosed_image_of_isCompact_toWeakSpace
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) {K : Set X}
    (hK : IsCompact (toWeakSpace ℝ X '' K)) (hconv : Convex ℝ K) :
    IsClosed (T '' K) := by
  have hcomp_Y : IsCompact (toWeakSpace ℝ Y '' (T '' K)) := T.isCompact_toWeakSpace_image hK
  have hclosed_weak : IsClosed (toWeakSpace ℝ Y '' (T '' K)) := hcomp_Y.isClosed
  have hconv_img : Convex ℝ (T '' K) := hconv.linear_image T.toLinearMap
  have hcl_eq : closure (T '' K) = T '' K := by
    refine Set.image_injective.mpr (toWeakSpace ℝ Y).injective ?_
    rw [hconv_img.toWeakSpace_closure ℝ, hclosed_weak.closure_eq]
  exact closure_eq_iff_isClosed.mp hcl_eq

end WeakCompactnessAndLinearImages

/-! ### 3. Assani–Klei Weak Compactness and Conditional-Expectation Closedness in `L¹` -/

namespace MeasureTheory.Lp

section AssaniKlei

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]

omit [CompleteSpace E] in
/-- **Assani–Klei weak compactness theorem** (ambient measurable selections): on a finite measure
space `(Ω, P)` with values in a separable reflexive real Banach space `E`, if `ρ : Ω → ℝ` is
integrable and `F : Ω → Set E` is `P`-almost everywhere closed, convex, and bounded in norm by
`ρ`, then `{f : Lp E 1 P | ∀ᵐ ω ∂P, f ω ∈ F ω}` has compact image in `WeakSpace ℝ (Lp E 1 P)`. -/
theorem isCompact_toWeakSpace_ae_mem
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {ρ : Ω → ℝ} (hρ : Integrable ρ P) {F : Ω → Set E}
    (hF : ∀ᵐ ω ∂P, IsClosed (F ω) ∧ Convex ℝ (F ω) ∧ ∀ x ∈ F ω, ‖x‖ ≤ ρ ω) :
    IsCompact (toWeakSpace ℝ (Lp E 1 P) '' {f : Lp E 1 P | ∀ᵐ ω ∂P, f ω ∈ F ω}) := by
  let w : Ω → ℝ := fun ω ↦ 1 + max (ρ ω) 0
  have hw_one_le : ∀ ω, 1 ≤ w ω := fun ω ↦ by dsimp only [w]; linarith [le_max_right (ρ ω) 0]
  have hw_pos : ∀ ω, 0 < w ω := fun ω ↦ zero_lt_one.trans_le (hw_one_le ω)
  have hw_int : Integrable w P := by
    have hmax_int : Integrable (fun ω ↦ max (ρ ω) 0) P :=
      hρ.norm.mono' ((continuous_id.max continuous_const).comp_aestronglyMeasurable
        hρ.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          rcases le_total 0 (ρ ω) with h0 | h0
          · simp [max_eq_left h0, abs_of_nonneg h0]
          · simp [max_eq_right h0])
    exact (integrable_const (1 : ℝ)).add hmax_int
  let σ : Ω → ℝ := fun ω ↦ Real.sqrt (w ω)
  have hσ_one_le : ∀ ω, 1 ≤ σ ω := fun ω ↦ by
    dsimp only [σ]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hw_one_le ω)
  have hσ_pos : ∀ ω, 0 < σ ω := fun ω ↦ zero_lt_one.trans_le (hσ_one_le ω)
  have hσ_sq : ∀ ω, σ ω ^ 2 = w ω := fun ω ↦ Real.sq_sqrt (hw_pos ω).le
  have hσ_aesm : AEStronglyMeasurable σ P :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hw_int.aestronglyMeasurable
  have hσ_lp : MemLp σ 2 P := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hσ_aesm,
      ENNReal.toReal_ofNat]
    have hlint_eq : ∫⁻ ω, ‖σ ω‖ₑ ^ (2 : ℝ) ∂P = ∫⁻ ω, ‖w ω‖ₑ ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (hσ_pos ω),
        ENNReal.ofReal_rpow_of_pos (hσ_pos ω), Real.rpow_two, hσ_sq ω,
        Real.eNorm_eq_ofReal_abs, abs_of_pos (hw_pos ω)]
    rw [hlint_eq]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hw_int.hasFiniteIntegral.ne
  let sLp : Lp ℝ 2 P := hσ_lp.toLp σ
  let _ : ENNReal.HolderTriple 2 2 1 := ⟨by norm_num [ENNReal.inv_two_add_inv_two]⟩
  let Φ : Lp E 2 P →L[ℝ] Lp E 1 P :=
    LinearMap.mkContinuous
      { toFun := fun h ↦ sLp • h
        map_add' := fun h₁ h₂ ↦ Lp.add_smul sLp h₁ h₂
        map_smul' := fun c h ↦ (Lp.smul_comm c sLp h).symm }
      ‖sLp‖ fun h ↦ Lp.norm_smul_le sLp h
  have hΦ_ae : ∀ h : Lp E 2 P, Φ h =ᵐ[P] fun ω ↦ σ ω • h ω := by
    intro h
    filter_upwards [Lp.coeFn_lpSMul (r := 1) sLp h, hσ_lp.coeFn_toLp] with ω h1 h2
    change (sLp • h : Lp E 1 P) ω = σ ω • h ω
    rw [h1]; change sLp ω • h ω = σ ω • h ω; rw [h2]
  let K₂ : Set (Lp E 2 P) := {h : Lp E 2 P | ∀ᵐ ω ∂P, σ ω • h ω ∈ F ω}
  have hK₂_closed : IsClosed K₂ := by
    refine isSeqClosed_iff_isClosed.mp fun u h hu hlim ↦ ?_
    obtain ⟨τ, -, hτ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    have hu_all : ∀ᵐ ω ∂P, ∀ k : ℕ, σ ω • u (τ k) ω ∈ F ω := ae_all_iff.mpr fun k ↦ hu (τ k)
    filter_upwards [hF, hτ_ae, hu_all] with ω ⟨hF_cl, _, _⟩ hω_lim hω_mem
    exact hF_cl.mem_of_tendsto (((continuous_const_smul (σ ω)).tendsto (h ω)).comp hω_lim)
      (Eventually.of_forall hω_mem)
  have hK₂_conv : Convex ℝ K₂ := by
    intro h₁ hh₁ h₂ hh₂ a b ha hb hab
    filter_upwards [hF, hh₁, hh₂, Lp.coeFn_add (a • h₁) (b • h₂),
      Lp.coeFn_smul a h₁, Lp.coeFn_smul b h₂] with ω ⟨_, hF_cv, _⟩ hm₁ hm₂ hadd hasm hbsm
    rw [hadd, Pi.add_apply, hasm, hbsm, Pi.smul_apply, Pi.smul_apply, smul_add,
      smul_comm (σ ω) a, smul_comm (σ ω) b]
    exact hF_cv hm₁ hm₂ ha hb hab
  have hK₂_bdd : Bornology.IsBounded K₂ := by
    refine isBounded_iff_forall_norm_le.mpr ⟨‖sLp‖, fun h hh ↦ ?_⟩
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hF, hh, hσ_lp.coeFn_toLp] with ω ⟨_, _, hF_bd⟩ hm hσω
    rw [hσω, Real.norm_of_nonneg (hσ_pos ω).le]
    have h1 : ‖σ ω • h ω‖ ≤ σ ω ^ 2 := by
      calc ‖σ ω • h ω‖ ≤ ρ ω := hF_bd _ hm
        _ ≤ max (ρ ω) 0 := le_max_left _ _
        _ ≤ w ω := by dsimp only [w]; linarith
        _ = σ ω ^ 2 := (hσ_sq ω).symm
    rw [norm_smul, Real.norm_of_nonneg (hσ_pos ω).le, sq] at h1
    exact le_of_mul_le_mul_left h1 (hσ_pos ω)
  have hΦ_img : Φ '' K₂ = {f : Lp E 1 P | ∀ᵐ ω ∂P, f ω ∈ F ω} := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨h, hh, rfl⟩
      change ∀ᵐ ω ∂P, Φ h ω ∈ F ω
      filter_upwards [hΦ_ae h, hh] with ω hΦω hm
      rwa [hΦω]
    · intro f hf
      have hinv_aesm : AEStronglyMeasurable (fun ω ↦ (σ ω)⁻¹) P := by
        have hcont_inv : Continuous fun t : ℝ ↦ (max t 1)⁻¹ :=
          (continuous_id.max continuous_const).inv₀ fun t ↦ by
            dsimp only [id]
            have h1 : (1 : ℝ) ≤ max t 1 := le_max_right t 1
            linarith
        refine (hcont_inv.comp_aestronglyMeasurable hσ_aesm).congr ?_
        exact Eventually.of_forall fun ω ↦ by
          dsimp only [Function.comp_apply]
          rw [max_eq_left (hσ_one_le ω)]
      let g : Ω → E := fun ω ↦ (σ ω)⁻¹ • (f : Ω → E) ω
      have hg_aesm : AEStronglyMeasurable g P := hinv_aesm.smul (Lp.aestronglyMeasurable f)
      have hg_lp : MemLp g 2 P := by
        refine hσ_lp.mono' hg_aesm ?_
        filter_upwards [hF, hf] with ω ⟨_, _, hF_bd⟩ hfm
        dsimp only [g]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hσ_pos ω).le)]
        have hf_le : ‖(f : Ω → E) ω‖ ≤ σ ω ^ 2 := by
          calc ‖(f : Ω → E) ω‖ ≤ ρ ω := hF_bd _ hfm
            _ ≤ max (ρ ω) 0 := le_max_left _ _
            _ ≤ w ω := by dsimp only [w]; linarith
            _ = σ ω ^ 2 := (hσ_sq ω).symm
        calc (σ ω)⁻¹ * ‖(f : Ω → E) ω‖ ≤ (σ ω)⁻¹ * (σ ω ^ 2) :=
              mul_le_mul_of_nonneg_left hf_le (inv_nonneg.mpr (hσ_pos ω).le)
          _ = σ ω := by rw [sq, inv_mul_cancel_left₀ (hσ_pos ω).ne']
      let h : Lp E 2 P := hg_lp.toLp g
      have hh_mem : h ∈ K₂ := by
        change ∀ᵐ ω ∂P, σ ω • h ω ∈ F ω
        filter_upwards [hg_lp.coeFn_toLp, hf] with ω hhω hfm
        rw [hhω]
        dsimp only [g]
        rwa [smul_smul, mul_inv_cancel₀ (hσ_pos ω).ne', one_smul]
      have hΦh : Φ h = f := by
        refine Lp.ext ?_
        filter_upwards [hΦ_ae h, hg_lp.coeFn_toLp] with ω hΦω hhω
        rw [hΦω, hhω]
        dsimp only [g]
        rw [smul_smul, mul_inv_cancel₀ (hσ_pos ω).ne', one_smul]
      exact ⟨h, hh_mem, hΦh⟩
  have hrefl2 : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp E 2 P)) :=
    surjective_inclusionInDoubleDual_two_of_separable_reflexive hE
  have hcomp2 : IsCompact (toWeakSpace ℝ (Lp E 2 P) '' K₂) :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hrefl2
      hK₂_closed hK₂_conv hK₂_bdd
  rw [← hΦ_img]
  exact Φ.isCompact_toWeakSpace_image hcomp2

omit [IsFiniteMeasure P] [CompleteSpace E] [TopologicalSpace.SeparableSpace E] in
/-- Convexity of the subspace `{f : Lp E 1 P | AEStronglyMeasurable[𝒜] f P}`. -/
private lemma convex_setOf_aestronglyMeasurable (𝒜 : MeasurableSpace Ω) :
    Convex ℝ {f : Lp E 1 P | AEStronglyMeasurable[𝒜] f P} := by
  intro f₁ hf₁ f₂ hf₂ a b _ _ _
  have h1 : AEStronglyMeasurable[𝒜] (a • f₁ : Lp E 1 P) P :=
    (hf₁.const_smul a).congr (Lp.coeFn_smul a f₁).symm
  have h2 : AEStronglyMeasurable[𝒜] (b • f₂ : Lp E 1 P) P :=
    (hf₂.const_smul b).congr (Lp.coeFn_smul b f₂).symm
  exact (h1.add h2).congr (Lp.coeFn_add (a • f₁) (b • f₂)).symm

/-- **Assani–Klei weak compactness theorem** (`𝒜`-measurable integrable selections): on a finite
measure space `(Ω, P)` with values in a separable reflexive real Banach space `E`, for any
sub-σ-algebra `𝒜 ≤ mΩ`, integrable bound `ρ : Ω → ℝ`, and `P`-almost everywhere closed, convex,
`ρ`-bounded random set `F : Ω → Set E`, the `𝒜`-measurable selection set
`{f : Lp E 1 P | AEStronglyMeasurable[𝒜] f P ∧ ∀ᵐ ω ∂P, f ω ∈ F ω}` is weakly compact in
`Lp E 1 P`. -/
theorem isCompact_toWeakSpace_aestronglyMeasurable_ae_mem
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {𝒜 : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ)
    {ρ : Ω → ℝ} (hρ : Integrable ρ P) {F : Ω → Set E}
    (hF : ∀ᵐ ω ∂P, IsClosed (F ω) ∧ Convex ℝ (F ω) ∧ ∀ x ∈ F ω, ‖x‖ ≤ ρ ω) :
    IsCompact (toWeakSpace ℝ (Lp E 1 P) ''
      {f : Lp E 1 P | AEStronglyMeasurable[𝒜] f P ∧ ∀ᵐ ω ∂P, f ω ∈ F ω}) := by
  let S₀ : Set (Lp E 1 P) := {f : Lp E 1 P | ∀ᵐ ω ∂P, f ω ∈ F ω}
  let M : Set (Lp E 1 P) := {f : Lp E 1 P | AEStronglyMeasurable[𝒜] f P}
  have hinter : {f : Lp E 1 P | AEStronglyMeasurable[𝒜] f P ∧ ∀ᵐ ω ∂P, f ω ∈ F ω} = S₀ ∩ M := by
    ext f; exact and_comm
  rw [hinter, Set.image_inter (toWeakSpace ℝ (Lp E 1 P)).injective]
  have hcomp_S₀ : IsCompact (toWeakSpace ℝ (Lp E 1 P) '' S₀) :=
    isCompact_toWeakSpace_ae_mem hE hρ hF
  have hM_closed : IsClosed M := isClosed_aestronglyMeasurable h𝒜
  have hM_conv : Convex ℝ M := convex_setOf_aestronglyMeasurable 𝒜
  have hM_weak_closed : IsClosed (toWeakSpace ℝ (Lp E 1 P) '' M) := by
    rw [← hM_closed.closure_eq, hM_conv.toWeakSpace_closure ℝ]; exact isClosed_closure
  exact hcomp_S₀.inter_right hM_weak_closed

omit [IsFiniteMeasure P] [CompleteSpace E] [TopologicalSpace.SeparableSpace E] in
/-- Convexity of the `𝒜`-measurable integrable selection set when `F` is `P`-almost everywhere
convex. -/
private lemma convex_aestronglyMeasurable_ae_mem
    {𝒜 : MeasurableSpace Ω} {F : Ω → Set E} (hF : ∀ᵐ ω ∂P, Convex ℝ (F ω)) :
    Convex ℝ {f : Lp E 1 P | AEStronglyMeasurable[𝒜] f P ∧ ∀ᵐ ω ∂P, f ω ∈ F ω} := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  refine ⟨convex_setOf_aestronglyMeasurable 𝒜 hf₁.1 hf₂.1 ha hb hab, ?_⟩
  filter_upwards [hF, hf₁.2, hf₂.2, Lp.coeFn_add (a • f₁) (b • f₂),
    Lp.coeFn_smul a f₁, Lp.coeFn_smul b f₂] with ω hF_cv hm₁ hm₂ hadd hasm hbsm
  rw [hadd, Pi.add_apply, hasm, hbsm, Pi.smul_apply, Pi.smul_apply]
  exact hF_cv hm₁ hm₂ ha hb hab

/-- **Assani–Klei conditional-expectation weak compactness**: under the hypotheses of the
Assani–Klei theorem, for any sub-σ-algebras `𝒜 ≤ mΩ` and `ℬ ≤ mΩ`, the conditional-expectation
image `condExpL1CLM E hℬ P '' {f : Lp E 1 P | AEStronglyMeasurable[𝒜] f P ∧ ∀ᵐ ω ∂P, f ω ∈ F ω}`
is weakly compact in `Lp E 1 P`. -/
theorem isCompact_toWeakSpace_condExpL1CLM_image
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {𝒜 ℬ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ) (hℬ : ℬ ≤ mΩ)
    {ρ : Ω → ℝ} (hρ : Integrable ρ P) {F : Ω → Set E}
    (hF : ∀ᵐ ω ∂P, IsClosed (F ω) ∧ Convex ℝ (F ω) ∧ ∀ x ∈ F ω, ‖x‖ ≤ ρ ω) :
    IsCompact (toWeakSpace ℝ (Lp E 1 P) ''
      (condExpL1CLM E hℬ P ''
        {f : Lp E 1 P | AEStronglyMeasurable[𝒜] f P ∧ ∀ᵐ ω ∂P, f ω ∈ F ω})) :=
  (condExpL1CLM E hℬ P).isCompact_toWeakSpace_image
    (isCompact_toWeakSpace_aestronglyMeasurable_ae_mem hE h𝒜 hρ hF)

/-- **Assani–Klei conditional-expectation closedness theorem**: on a finite measure space `(Ω, P)`
with values in a separable reflexive real Banach space `E`, for any sub-σ-algebras `𝒜 ≤ mΩ` and
`ℬ ≤ mΩ`, integrable bound `ρ : Ω → ℝ`, and `P`-almost everywhere closed, convex, `ρ`-bounded
random set `F : Ω → Set E`, the conditional-expectation image
`condExpL1CLM E hℬ P '' {f : Lp E 1 P | AEStronglyMeasurable[𝒜] f P ∧ ∀ᵐ ω ∂P, f ω ∈ F ω}` is
norm-closed in `Lp E 1 P`. -/
theorem isClosed_condExpL1CLM_image
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {𝒜 ℬ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ) (hℬ : ℬ ≤ mΩ)
    {ρ : Ω → ℝ} (hρ : Integrable ρ P) {F : Ω → Set E}
    (hF : ∀ᵐ ω ∂P, IsClosed (F ω) ∧ Convex ℝ (F ω) ∧ ∀ x ∈ F ω, ‖x‖ ≤ ρ ω) :
    IsClosed (condExpL1CLM E hℬ P ''
      {f : Lp E 1 P | AEStronglyMeasurable[𝒜] f P ∧ ∀ᵐ ω ∂P, f ω ∈ F ω}) :=
  (condExpL1CLM E hℬ P).isClosed_image_of_isCompact_toWeakSpace
    (isCompact_toWeakSpace_aestronglyMeasurable_ae_mem hE h𝒜 hρ hF)
    (convex_aestronglyMeasurable_ae_mem (hF.mono fun _ h ↦ h.2.1))

end AssaniKlei

/-! ### 4. Domain-Authentic Positive and Negative Reflexivity Witnesses -/

section Witnesses

/-- Positive witness: `Lp (Fin 2 → ℝ) 2 (volume.restrict (Set.Icc (0 : ℝ) 1))` is reflexive by
`surjective_inclusionInDoubleDual_two_of_separable_reflexive`, even though `Fin 2 → ℝ` carries the
`ℓ∞` product norm and is not uniformly convex. -/
theorem surjective_inclusionInDoubleDual_Lp_two_pi_fin_two_Icc :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (Lp (Fin 2 → ℝ) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))) :=
  surjective_inclusionInDoubleDual_two_of_separable_reflexive
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional

/-- Non-vacuity and non-uniform-convexity companion witness: `Fin 2 → ℝ` is not uniformly convex,
while `Lp (Fin 2 → ℝ) 2 (volume.restrict (Set.Icc (0 : ℝ) 1))` is nontrivial and reflexive. -/
theorem nontrivial_and_not_uniformConvexSpace_pi_fin_two_witness :
    ¬ UniformConvexSpace (Fin 2 → ℝ) ∧
      Nontrivial (Lp (Fin 2 → ℝ) 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
        (Lp (Fin 2 → ℝ) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))) := by
  refine ⟨NormedSpace.not_uniformConvexSpace_pi_fin_two, ?_,
    surjective_inclusionInDoubleDual_Lp_two_pi_fin_two_Icc⟩
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let v : Fin 2 → ℝ := ![1, 0]
  have hv : ‖v‖ = 1 := le_antisymm
    (by rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; fin_cases i <;> simp [v])
    (by simpa [v] using norm_le_pi_norm v 0)
  have hμ_univ : μ Set.univ ≠ ∞ := measure_ne_top μ Set.univ
  let f : Lp (Fin 2 → ℝ) 2 μ := indicatorConstLp 2 MeasurableSet.univ hμ_univ v
  have hf_norm : ‖f‖ = 1 := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, hv, one_mul]
    have hvol : μ.real Set.univ = 1 := by simp [μ, Measure.real, Real.volume_Icc]
    rw [hvol, Real.one_rpow]
  exact ⟨⟨f, 0, fun h ↦ by simp [h] at hf_norm⟩⟩

/-- Linear isometric equivalence `E ≃ₗᵢ[ℝ] Lp E 2 (Measure.dirac (0 : Unit))` on a Dirac point mass
over `Unit`. -/
private noncomputable def lpTwoDiracUnitEquiv (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    E ≃ₗᵢ[ℝ] Lp E 2 (Measure.dirac (0 : Unit)) := by
  let μ : Measure Unit := Measure.dirac (0 : Unit)
  have hμ_univ : μ Set.univ ≠ ∞ := measure_ne_top μ Set.univ
  let ι : E →ₗᵢ[ℝ] Lp E 2 μ :=
    { toFun := fun v ↦ indicatorConstLp 2 MeasurableSet.univ hμ_univ v
      map_add' := fun v₁ v₂ ↦ by
        refine Lp.ext ?_
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ) (hμs := hμ_univ)
          (c := v₁ + v₂),
          Lp.coeFn_add (indicatorConstLp 2 MeasurableSet.univ hμ_univ v₁)
            (indicatorConstLp 2 MeasurableSet.univ hμ_univ v₂),
          indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ) (hμs := hμ_univ) (c := v₁),
          indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ) (hμs := hμ_univ) (c := v₂)]
          with u h12 hadd h1 h2
        rw [h12, hadd, Pi.add_apply, h1, h2]
        simp
      map_smul' := fun c v ↦ by
        refine Lp.ext ?_
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ) (hμs := hμ_univ)
          (c := c • v),
          Lp.coeFn_smul c (indicatorConstLp 2 MeasurableSet.univ hμ_univ v),
          indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ) (hμs := hμ_univ) (c := v)]
          with u hcv hsm hv
        rw [RingHom.id_apply, hcv, hsm, Pi.smul_apply, hv]
        simp
      norm_map' := fun v ↦ by
        change ‖indicatorConstLp 2 MeasurableSet.univ hμ_univ v‖ = ‖v‖
        rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
        have hreal : μ.real Set.univ = 1 := by simp [μ, Measure.real]
        rw [hreal, Real.one_rpow, mul_one] }
  refine LinearIsometryEquiv.ofSurjective ι fun f ↦ ?_
  refine ⟨(f : Unit → E) 0, Lp.ext ?_⟩
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ) (hμs := hμ_univ)
    (c := (f : Unit → E) 0)] with u hu
  change (indicatorConstLp 2 MeasurableSet.univ hμ_univ ((f : Unit → E) 0) : Unit → E) u = f u
  rw [hu, Set.indicator_of_mem (Set.mem_univ u), Subsingleton.elim u 0]

/-- Negative sharpness witness: when the Banach target space `E = lp (fun _ : ℕ ↦ ℝ) 1` is
separable and complete but not reflexive, `Lp (lp (fun _ : ℕ ↦ ℝ) 1) 2 (Measure.dirac (0 : Unit))`
is not reflexive. -/
theorem not_surjective_inclusionInDoubleDual_Lp_two_lp_one_dirac :
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (Lp (lp (fun _ : ℕ ↦ ℝ) 1) 2 (Measure.dirac (0 : Unit)))) := by
  let e := lpTwoDiracUnitEquiv (lp (fun _ : ℕ ↦ ℝ) 1)
  rw [← e.toContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff]
  exact lp.not_surjective_inclusionInDoubleDual_one

end Witnesses

end MeasureTheory.Lp
