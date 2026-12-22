module

public import PaperLib.Probability.SkorokhodSpace.AldousModulus
public import PaperLib.Probability.SkorokhodSpace.HalfLineCompactness
public import PaperLib.Probability.SkorokhodSpace.ProkhorovCriterion

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Half-Line Tightness, Aldous Criterion, and C-Tightness on $D([0, \infty), \mathbb{R})$

Probabilistic tightness and weak-convergence criteria on `ProbabilityTheory.SkorokhodSpace`,
proved under standard Lean axioms:
- `isTightMeasureSet_skorokhodSpace_of_supNormAt_and_stepModulusAt`
- `isTightMeasureSet_skorokhodSpace_of_aldous`
- `ae_continuous_of_tendsto_skorokhod_of_jump_vanishing`,
  `ae_continuous_of_tendstoInDistribution_skorokhod_of_jump_vanishing`
- `tendstoInDistribution_skorokhod_of_isTightMeasureSet_of_subseq_eq`
- `exists_tight_tendsto_ae_continuous_ramp`,
  `not_isTightMeasureSet_skorokhodSpace_const_nat`,
  `exists_tight_tendsto_not_ae_continuous_skorokhodSpace`.

## References

* Miguel González, Pedro Martín-Chávez, Inés del Puerto, *Diffusion approximation of controlled
  branching processes using limit theorems for random step processes*, arXiv:2112.09887 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal unitInterval

namespace ProbabilityTheory

/-! ### 1. Half-line tightness from `supNormAt` and `stepModulusAt` -/

private lemma supNormAt_mono {E : Type*} [SeminormedAddCommGroup E]
    {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂) (x : SkorokhodSpace E) :
    SkorokhodSpace.supNormAt T₁ x ≤ SkorokhodSpace.supNormAt T₂ x :=
  SkorokhodSpace.supNormAt_le fun _ ht ↦ SkorokhodSpace.norm_le_supNormAt (ht.trans hT) x

private lemma tsum_ennreal_div_two_pow_add_two (η : ℝ≥0∞) :
    ∑' k : ℕ, η / (2 : ℝ≥0∞) ^ (k + 2) = η / 2 := by
  simp_rw [show ∀ k : ℕ, η / (2 : ℝ≥0∞) ^ (k + 2) = (η / 4) * ((2 : ℝ≥0∞)⁻¹) ^ k from fun k ↦ by
    rw [div_eq_mul_inv, pow_add, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)),
      show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num, ENNReal.inv_pow, ← mul_assoc, mul_right_comm,
      ← div_eq_mul_inv], ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    show (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ by rw [← ENNReal.one_sub_inv_two]; simp,
    inv_inv, div_eq_mul_inv, mul_assoc]
  congr 1; rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

private lemma tsum_ennreal_double_div_two_pow (η : ℝ≥0∞) :
    ∑' T : ℕ, ∑' m : ℕ, η / (2 : ℝ≥0∞) ^ (T + m + 3) = η / 2 := by
  simp_rw [show ∀ T : ℕ, ∑' m : ℕ, η / (2 : ℝ≥0∞) ^ (T + m + 3) = η / (2 : ℝ≥0∞) ^ (T + 2) from
    fun T ↦ by
      simp_rw [show ∀ m : ℕ, η / (2 : ℝ≥0∞) ^ (T + m + 3) =
          (η / (2 : ℝ≥0∞) ^ (T + 1)) / (2 : ℝ≥0∞) ^ (m + 2) from fun m ↦ by
        rw [show T + m + 3 = (T + 1) + (m + 2) by omega, pow_add, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)), ← mul_assoc,
          ← div_eq_mul_inv, ← div_eq_mul_inv], tsum_ennreal_div_two_pow_add_two]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
        ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)), ← pow_succ,
          ← div_eq_mul_inv]]
  exact tsum_ennreal_div_two_pow_add_two η

private lemma measure_le_ennreal_div_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Set Ω} {η : ℝ≥0∞} (hη : η ≠ ⊤)
    {k : ℕ} (h : P.real s < η.toReal / (2 : ℝ) ^ k) : P s ≤ η / (2 : ℝ≥0∞) ^ k := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def]
  exact (ENNReal.ofReal_le_ofReal h.le).trans_eq <| by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_toReal hη,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]

/-- **Half-line modulus tightness criterion on $D([0, \infty), \mathbb{R})$**: a family of
measurable path-valued random elements `X i : Ω i → SkorokhodSpace ℝ` induces a tight family of
laws whenever, on every integer horizon $T \in \mathbb{N}$, `SkorokhodSpace.supNormAt T (X i)` is
uniformly tight and `SkorokhodSpace.stepModulusAt (X i) T δ` vanishes uniformly in probability as
$\delta \downarrow 0$. -/
theorem isTightMeasureSet_skorokhodSpace_of_supNormAt_and_stepModulusAt
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {X : (i : ι) → Ω i → SkorokhodSpace ℝ} (hX : ∀ i, Measurable (X i))
    (hsup : ∀ (T : ℕ) (η : ℝ), 0 < η → ∃ K : ℝ, 0 ≤ K ∧
      ∀ i, (P i).real {ω | K < SkorokhodSpace.supNormAt (T : ℝ≥0) (X i ω)} < η)
    (hmod : ∀ (T : ℕ) (ε : ℝ), 0 < ε → ∀ (η : ℝ), 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ i, (P i).real {ω | ε ≤ SkorokhodSpace.stepModulusAt (X i ω) (T : ℝ≥0) δ} < η) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro η hη
  by_cases hη_top : η = ⊤
  · subst hη_top; exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  have hηr : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
  choose K _ hK_prob using fun T : ℕ ↦ hsup T (η.toReal / (2 : ℝ) ^ (T + 2)) (by positivity)
  choose δ hδ_pos hδ_prob using fun T m : ℕ ↦
    hmod T (1 / ((m : ℝ) + 1)) (by positivity) (η.toReal / (2 : ℝ) ^ (T + m + 3)) (by positivity)
  let A : Set (SkorokhodSpace ℝ) :=
    (⋂ T : ℕ, {x | SkorokhodSpace.supNormAt (T : ℝ≥0) x ≤ K T}) ∩
      (⋂ T : ℕ, ⋂ m : ℕ,
        {x | SkorokhodSpace.stepModulusAt x (T : ℝ≥0) (δ T m) < 1 / ((m : ℝ) + 1)})
  refine ⟨closure A, SkorokhodSpace.isCompact_closure_iff_supNormAt_and_stepModulusAt.mpr
    ⟨fun T ↦ ?_, fun T ε hε ↦ ?_⟩, ?_⟩
  · obtain ⟨N, hTN⟩ := exists_nat_ge T; refine ⟨K N, ?_⟩
    rintro _ ⟨x, hxA, rfl⟩; exact (supNormAt_mono hTN x).trans (mem_iInter.mp hxA.1 N)
  · obtain ⟨N, hTN⟩ := exists_nat_ge T; obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    exact ⟨δ N m, hδ_pos N m, fun x hxA ↦ ((SkorokhodSpace.stepModulusAt_mono_horizon x hTN
      (δ N m)).trans_lt (mem_iInter.mp (mem_iInter.mp hxA.2 N) m)).trans hm⟩
  · rintro _ ⟨i, rfl⟩
    rw [Measure.map_apply (hX i) isClosed_closure.isOpen_compl.measurableSet]
    have hsub : X i ⁻¹' (closure A)ᶜ ⊆
        (⋃ T : ℕ, {ω | K T < SkorokhodSpace.supNormAt (T : ℝ≥0) (X i ω)}) ∪
        (⋃ T : ℕ, ⋃ m : ℕ, {ω | 1 / ((m : ℝ) + 1) ≤
          SkorokhodSpace.stepModulusAt (X i ω) (T : ℝ≥0) (δ T m)}) := fun ω hω ↦ by
      have hnotA : X i ω ∉ A := fun hA ↦ hω (subset_closure hA)
      simp only [A, mem_inter_iff, mem_iInter, mem_ofPred_eq, not_and_or, not_forall,
        not_le, not_lt] at hnotA
      exact hnotA.elim (fun ⟨T, hT⟩ ↦ Or.inl (mem_iUnion.mpr ⟨T, hT⟩))
        (fun ⟨T, m, hm⟩ ↦ Or.inr (mem_iUnion.mpr ⟨T, mem_iUnion.mpr ⟨m, hm⟩⟩))
    calc P i (X i ⁻¹' (closure A)ᶜ)
        ≤ (∑' T : ℕ, P i {ω | K T < SkorokhodSpace.supNormAt (T : ℝ≥0) (X i ω)}) +
          (∑' T : ℕ, ∑' m : ℕ, P i {ω | 1 / ((m : ℝ) + 1) ≤
            SkorokhodSpace.stepModulusAt (X i ω) (T : ℝ≥0) (δ T m)}) :=
          ((measure_mono hsub).trans (measure_union_le _ _)).trans <|
            add_le_add (measure_iUnion_le _)
              ((measure_iUnion_le _).trans (tsum_le_tsum fun _ ↦ measure_iUnion_le _))
      _ ≤ (∑' T : ℕ, η / (2 : ℝ≥0∞) ^ (T + 2)) +
          (∑' T : ℕ, ∑' m : ℕ, η / (2 : ℝ≥0∞) ^ (T + m + 3)) :=
          add_le_add (tsum_le_tsum fun T ↦ measure_le_ennreal_div_pow hη_top (hK_prob T i))
            (tsum_le_tsum fun T ↦ tsum_le_tsum fun m ↦
              measure_le_ennreal_div_pow hη_top (hδ_prob T m i))
      _ = η := by
          rw [tsum_ennreal_div_two_pow_add_two, tsum_ennreal_double_div_two_pow, ENNReal.add_halves]

/-! ### 2. Half-line Aldous tightness criterion -/

private def horizonScale (T : ℕ) : ℝ≥0 := (T : ℝ≥0) + 2

private lemma horizonScale_coe (T : ℕ) : ((horizonScale T : ℝ≥0) : ℝ) = (T : ℝ) + 2 := by
  simp [horizonScale]

private def scaleI (T : ℕ) (u : I) : ℝ≥0 :=
  ⟨((horizonScale T : ℝ≥0) : ℝ) * (u : ℝ), mul_nonneg (horizonScale T).val_nonneg u.property.1⟩

private lemma scaleI_coe (T : ℕ) (u : I) : (scaleI T u : ℝ) = ((T : ℝ) + 2) * (u : ℝ) := by
  change ((horizonScale T : ℝ≥0) : ℝ) * (u : ℝ) = _; rw [horizonScale_coe]

private lemma scaleI_le (T : ℕ) (u : I) : scaleI T u ≤ horizonScale T := by
  rw [← NNReal.coe_le_coe, scaleI_coe, horizonScale_coe]; nlinarith [u.property.2]

private lemma scaleI_strictMono (T : ℕ) : StrictMono (scaleI T) := fun _ _ huv ↦ by
  rw [← NNReal.coe_lt_coe, scaleI_coe, scaleI_coe]; exact mul_lt_mul_of_pos_left huv (by positivity)

private lemma continuous_scaleI (T : ℕ) : Continuous (scaleI T) :=
  continuous_induced_rng.mpr (continuous_const.mul continuous_subtypeVal)

private noncomputable def rampCutoff (T : ℕ) (t : ℝ≥0) : ℝ :=
  max 0 (min 1 (2 * ((T : ℝ) + 3 / 2 - (t : ℝ))))

private lemma rampCutoff_eq_one {T : ℕ} {t : ℝ≥0} (ht : (t : ℝ) ≤ (T : ℝ) + 1) :
    rampCutoff T t = 1 := by
  dsimp only [rampCutoff]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma rampCutoff_eq_zero {T : ℕ} {t : ℝ≥0} (ht : (T : ℝ) + 3 / 2 ≤ (t : ℝ)) :
    rampCutoff T t = 0 := by
  dsimp only [rampCutoff]; have hle : 2 * ((T : ℝ) + 3 / 2 - (t : ℝ)) ≤ 0 := by linarith
  rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]

private lemma abs_rampCutoff_sub_le (T : ℕ) (s t : ℝ≥0) :
    |rampCutoff T s - rampCutoff T t| ≤ 2 * |(s : ℝ) - (t : ℝ)| := by
  have hmax : ∀ x y : ℝ, |max 0 x - max 0 y| ≤ |x - y| := fun x y ↦ by
    rw [max_comm 0 x, max_comm 0 y]; exact abs_max_sub_max_le_abs x y 0
  have hmin : ∀ x y : ℝ, |min 1 x - min 1 y| ≤ |x - y| := fun x y ↦ by
    rw [min_def, min_def]; split_ifs <;> rw [abs_le] <;>
      exact ⟨by linarith [neg_abs_le (x - y), abs_nonneg (x - y)],
        by linarith [le_abs_self (x - y), abs_nonneg (x - y)]⟩
  dsimp only [rampCutoff]; refine ((hmax _ _).trans (hmin _ _)).trans_eq ?_
  rw [show 2 * ((T : ℝ) + 3 / 2 - (s : ℝ)) - 2 * ((T : ℝ) + 3 / 2 - (t : ℝ)) =
    -(2 * ((s : ℝ) - (t : ℝ))) by ring, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private noncomputable def cutoffRescaleT (T : ℕ) (x : SkorokhodSpace ℝ) : SkorokhodD01 :=
  ⟨fun u ↦ rampCutoff T (scaleI T u) * x (scaleI T u), by
    have hφ : Continuous (fun u : I ↦ rampCutoff T (scaleI T u)) :=
      (continuous_const.max <| continuous_const.min <|
        continuous_const.mul (continuous_const.sub NNReal.continuous_coe)).comp
          (continuous_scaleI T)
    have hR : ∀ u : I, Tendsto (scaleI T) (𝓝[>] u) (𝓝[>] scaleI T u) := fun u ↦
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_scaleI T).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ hv ↦ scaleI_strictMono T hv)
    have hL : ∀ u : I, Tendsto (scaleI T) (𝓝[<] u) (𝓝[<] scaleI T u) := fun u ↦
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_scaleI T).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ hv ↦ scaleI_strictMono T hv)
    refine ⟨fun u _ ↦ (hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      ((x.isCadlag.isRightContinuous (scaleI T u)).tendsto.comp (hR u)), fun u _ ↦ ?_⟩
    obtain ⟨L, hLim⟩ := x.isCadlag.tendsto_nhdsLT (scaleI T u)
    exact ⟨rampCutoff T (scaleI T u) * L,
      (hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (hLim.comp (hL u))⟩⟩

private lemma measurable_cutoffRescaleT (T : ℕ) : Measurable (cutoffRescaleT T) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (cutoffRescaleT T) (inferInstance : MeasurableSpace SkorokhodD01) ≤ _
  rw [SkorokhodD01.instMeasurableSpace_eq_cylindricalMeasurableSpace,
    SkorokhodD01.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  refine iSup_le fun u ↦ ?_; rw [MeasurableSpace.comap_comp]
  exact (measurable_const.mul (SkorokhodSpace.measurable_eval (scaleI T u))).comap_le

private lemma stepModulusAt_le_skorokhodStepModulus_cutoffRescaleT
    (T : ℕ) (x : SkorokhodSpace ℝ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδS : ((horizonScale T : ℝ≥0) : ℝ) * δ < 1) :
    SkorokhodSpace.stepModulusAt x (T : ℝ≥0) (((horizonScale T : ℝ≥0) : ℝ) * δ) ≤
      skorokhodStepModulus (cutoffRescaleT T x) δ := by
  have hS_pos : (0 : ℝ) < ((horizonScale T : ℝ≥0) : ℝ) := by rw [horizonScale_coe]; positivity
  have hδ1 : δ < 1 := by rw [horizonScale_coe] at hδS; nlinarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let c : ℝ := skorokhodStepModulus (cutoffRescaleT T x) δ + ε
  have hc_nn : 0 ≤ c := by linarith [skorokhodStepModulus_nonneg (cutoffRescaleT T x) δ]
  obtain ⟨k, s, hs0, hs1, hsgap, hsosc⟩ :=
    exists_partition_of_skorokhodStepModulus_lt hδ1 (lt_add_of_pos_right _ hε)
  let t : Fin (k + 2) → ℝ≥0 := fun i ↦ scaleI T (s i)
  have ht0 : t 0 = 0 := by ext; simp [t, scaleI_coe, hs0]
  have ht_last : t (Fin.last (k + 1)) = horizonScale T := by
    ext; simp [t, scaleI_coe, hs1, horizonScale_coe]
  have ht_mono : StrictMono t := fun i j hij ↦ scaleI_strictMono T (by
    change (s i : ℝ) < (s j : ℝ)
    induction j using Fin.inductionOn with
    | zero => exact absurd hij (Fin.not_lt_zero i)
    | succ j ih =>
      have hstep : (s j.castSucc : ℝ) < (s j.succ : ℝ) := by linarith [hsgap j]
      exact (lt_or_eq_of_le (Fin.le_castSucc_iff.mpr hij)).elim (fun h ↦ (ih h).trans hstep)
        (fun h ↦ h ▸ hstep))
  have hex : ∃ j : Fin (k + 1), (T : ℝ≥0) < t j.succ := ⟨Fin.last k, by
    rw [Fin.succ_last, ht_last, ← NNReal.coe_lt_coe, horizonScale_coe, NNReal.coe_natCast]
    linarith⟩
  classical
  let j₀ : Fin (k + 1) := Fin.find (fun j : Fin (k + 1) ↦ (T : ℝ≥0) < t j.succ) hex
  have hj₀_gt : (T : ℝ≥0) < t j₀.succ :=
    Fin.find_spec (p := fun j : Fin (k + 1) ↦ (T : ℝ≥0) < t j.succ) hex
  have hj₀_le : t j₀.castSucc ≤ (T : ℝ≥0) := by
    rcases Nat.eq_zero_or_pos j₀.val with h0 | hpos
    · rw [show j₀.castSucc = 0 from Fin.ext (by simpa using h0), ht0]; exact bot_le
    · let jprev : Fin (k + 1) := ⟨j₀.val - 1, by omega⟩
      rw [← show jprev.succ = j₀.castSucc from Fin.ext (by simp [jprev]; omega)]
      exact not_lt.mp (Fin.find_min (p := fun j : Fin (k + 1) ↦ (T : ℝ≥0) < t j.succ) hex
        (Fin.mk_lt_mk.mpr (by omega)))
  let t' : Fin (j₀.val + 2) → ℝ≥0 := fun i ↦
    if hi : i.val ≤ j₀.val then t ⟨i.val, by omega⟩ else min (t j₀.succ) ((T : ℝ≥0) + 1)
  have ht'0 : t' 0 = 0 := by simp [t', ht0]
  have ht'last : (T : ℝ≥0) < t' (Fin.last (j₀.val + 1)) := by
    simp only [t', Fin.val_last, show ¬ (j₀.val + 1 ≤ j₀.val) by omega, ↓reduceDIte]
    exact lt_min hj₀_gt (by rw [← NNReal.coe_lt_coe]; push_cast; linarith)
  refine SkorokhodSpace.stepModulusAt_le_of_partition hc_nn ht'0 ht'last (fun j ↦ ?_)
    (fun j u v hu1 hu2 hv1 hv2 ↦ ?_)
  · have hj_le : j.val ≤ j₀.val := Nat.lt_succ_iff.mp j.isLt
    simp only [t', Fin.val_castSucc, Fin.val_succ, hj_le, ↓reduceDIte]
    by_cases hle2 : j.val + 1 ≤ j₀.val
    · simp only [hle2, ↓reduceDIte]; let jj : Fin (k + 1) := ⟨j.val, by omega⟩
      rw [show (⟨j.val + 1, by omega⟩ : Fin (k + 2)) = jj.succ from Fin.ext rfl,
        show (⟨j.val, by omega⟩ : Fin (k + 2)) = jj.castSucc from Fin.ext rfl]
      dsimp only [t]; rw [scaleI_coe, scaleI_coe, horizonScale_coe, ← mul_sub]
      exact mul_lt_mul_of_pos_left (hsgap jj) (by positivity)
    · simp only [hle2, ↓reduceDIte, show (⟨j.val, by omega⟩ : Fin (k + 2)) = j₀.castSucc from
        Fin.ext (by simp [Fin.val_castSucc]; omega)]
      by_cases hmin : t j₀.succ ≤ (T : ℝ≥0) + 1
      · rw [min_eq_left hmin]; dsimp only [t]
        rw [scaleI_coe, scaleI_coe, horizonScale_coe, ← mul_sub]
        exact mul_lt_mul_of_pos_left (hsgap j₀) (by positivity)
      · rw [min_eq_right (le_of_not_ge hmin)]
        have : (t j₀.castSucc : ℝ) ≤ (T : ℝ) := by exact_mod_cast hj₀_le
        have : (((T : ℝ≥0) + 1 : ℝ≥0) : ℝ) = (T : ℝ) + 1 := by push_cast; rfl
        linarith
  · have hj_le : j.val ≤ j₀.val := Nat.lt_succ_iff.mp j.isLt; let jj : Fin (k + 1) :=
      ⟨j.val, by omega⟩
    have ht'j_eq : t' j.castSucc = t jj.castSucc := by
      simp only [t', Fin.val_castSucc, hj_le, ↓reduceDIte]; rfl
    have ht'succ_le_t : t' j.succ ≤ t jj.succ := by
      simp only [t', Fin.val_succ]; split_ifs with h2
      · exact le_rfl
      · rw [show jj = j₀ from Fin.ext (by dsimp only [jj]; omega)]; exact min_le_left _ _
    have ht'succ_le_T1 : t' j.succ ≤ (T : ℝ≥0) + 1 := by
      simp only [t', Fin.val_succ]; split_ifs with h2
      · exact ((ht_mono.monotone (Fin.mk_le_mk.mpr h2 :
            (⟨j.val + 1, by omega⟩ : Fin (k + 2)) ≤ j₀.castSucc)).trans hj₀_le).trans
          (by rw [← NNReal.coe_le_coe]; push_cast; linarith)
      · exact min_le_right _ _
    let toI : ∀ w : ℝ≥0, (w : ℝ) ≤ (T : ℝ) + 1 → I := fun w hw ↦
      ⟨(w : ℝ) / ((horizonScale T : ℝ≥0) : ℝ), div_nonneg w.val_nonneg hS_pos.le,
        (div_le_one hS_pos).mpr (by rw [horizonScale_coe]; linarith)⟩
    have hmem : ∀ w hw, t' j.castSucc ≤ w → w < t' j.succ →
        s jj.castSucc ≤ toI w hw ∧ toI w hw < s jj.succ := fun w hw hw1 hw2 ↦
      ⟨by change (s jj.castSucc : ℝ) ≤ (w : ℝ) / ((horizonScale T : ℝ≥0) : ℝ)
          rw [le_div_iff₀ hS_pos, mul_comm, horizonScale_coe, ← scaleI_coe]
          exact NNReal.coe_le_coe.mpr (show t jj.castSucc ≤ w from ht'j_eq ▸ hw1),
       by change (w : ℝ) / ((horizonScale T : ℝ≥0) : ℝ) < (s jj.succ : ℝ)
          rw [div_lt_iff₀ hS_pos, mul_comm, horizonScale_coe, ← scaleI_coe]
          exact NNReal.coe_lt_coe.mpr (hw2.trans_le ht'succ_le_t)⟩
    have hval : ∀ w hw, cutoffRescaleT T x (toI w hw) = x w := fun w hw ↦ by
      have hsc : scaleI T (toI w hw) = w := by ext; exact mul_div_cancel₀ (w : ℝ) hS_pos.ne'
      change rampCutoff T (scaleI T (toI w hw)) * x (scaleI T (toI w hw)) = x w
      rw [hsc, rampCutoff_eq_one hw, one_mul]
    have hu_T1 : (u : ℝ) ≤ (T : ℝ) + 1 := by exact_mod_cast hu2.le.trans ht'succ_le_T1
    have hv_T1 : (v : ℝ) ≤ (T : ℝ) + 1 := by exact_mod_cast hv2.le.trans ht'succ_le_T1
    have hosc := hsosc jj (toI u hu_T1) (toI v hv_T1) (hmem u hu_T1 hu1 hu2).1
      (hmem u hu_T1 hu1 hu2).2 (hmem v hv_T1 hv1 hv2).1 (hmem v hv_T1 hv1 hv2).2
    rw [hval u hu_T1, hval v hv_T1] at hosc; exact hosc.le

private lemma exists_delta_skorokhodStepModulus_lt_of_single
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → SkorokhodD01} (hZ : Measurable Z) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ P.real {ω | ε ≤ skorokhodStepModulus (Z ω) δ} < η := by
  let E : ℕ → Set Ω := fun k ↦ {ω | ε ≤ skorokhodStepModulus (Z ω) (1 / ((k : ℝ) + 2))}
  have hE_empty : ⋂ k : ℕ, E k = ∅ := by
    ext ω; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, E, mem_ofPred_eq,
      not_le]
    obtain ⟨m, t, ht0, ht1, ht_mono, hosc⟩ := SkorokhodD01.exists_osc_partition (Z ω) (half_pos hε)
    let gap : Fin (m + 1) → ℝ := fun j ↦ (t j.succ : ℝ) - (t j.castSucc : ℝ)
    obtain ⟨j_min, _, hj_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty gap
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < Finset.inf' Finset.univ Finset.univ_nonempty
      gap by rw [hj_min]; exact sub_pos.mpr (ht_mono j_min.castSucc_lt_succ))
    refine ⟨k, lt_of_le_of_lt (skorokhodStepModulus_le_of_partition (by positivity) ht0 ht1
      (fun j ↦ ?_) (fun j u v hu1 hu2 hv1 hv2 ↦ (hosc j u v hu1 hu2 hv1 hv2).le)) (half_lt_self hε)⟩
    have h1 : (1 / ((k : ℝ) + 2) : ℝ) < 1 / ((k : ℝ) + 1) := by gcongr; linarith
    have h2 : Finset.inf' Finset.univ Finset.univ_nonempty gap ≤ gap j :=
      Finset.inf'_le gap (Finset.mem_univ j)
    linarith
  have hlim : Tendsto (fun k ↦ P (E k)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (s := E) (fun k ↦
      ((isClosed_skorokhodStepModulus_ge (show (1 / ((k : ℝ) + 2) : ℝ) < 1 by
        rw [div_lt_one (by positivity)]; linarith) ε).measurableSet.preimage hZ).nullMeasurableSet)
      (fun _ _ hab _ hω ↦ hω.trans (skorokhodStepModulus_mono _ (by gcongr)))
      ⟨0, measure_ne_top P _⟩
    rwa [hE_empty, measure_empty] at h
  have hlim_real : Tendsto (fun k ↦ P.real (E k)) atTop (𝓝 0) := by
    simpa only [Measure.real_def, Function.comp_def, ENNReal.toReal_zero] using
      ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto).comp hlim
  obtain ⟨k, hk⟩ := (hlim_real.eventually (Iio_mem_nhds hη)).exists
  exact ⟨1 / ((k : ℝ) + 2), by positivity, by rw [div_lt_one (by positivity)]; linarith, hk⟩

private def rescaleFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℕ) : Filtration I mΩ where
  seq u := ℱ (scaleI T u)
  mono' _ _ huv := ℱ.mono ((scaleI_strictMono T).monotone huv)
  le' u := ℱ.le (scaleI T u)

private lemma isFiniteStoppingTimeOn_scaleI {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (T : ℕ) {τ' : Ω → I}
    (hτ' : IsFiniteStoppingTimeOn (rescaleFiltration ℱ T) τ') :
    IsFiniteStoppingTimeOn ℱ (fun ω ↦ scaleI T (τ' ω)) := by
  rw [isFiniteStoppingTimeOn_iff]
  refine ⟨(hτ'.finite_range.image (scaleI T)).subset
    (by rintro _ ⟨ω, rfl⟩; exact ⟨τ' ω, ⟨ω, rfl⟩, rfl⟩), isStoppingTime_coe fun r ↦ ?_⟩
  by_cases hr : horizonScale T ≤ r
  · rw [show {ω | scaleI T (τ' ω) ≤ r} = Set.univ from by
      ext ω; simp [(scaleI_le T (τ' ω)).trans hr]]; exact MeasurableSet.univ
  · have hS_pos : (0 : ℝ) < ((horizonScale T : ℝ≥0) : ℝ) := by rw [horizonScale_coe]; positivity
    let u : I := ⟨(r : ℝ) / ((horizonScale T : ℝ≥0) : ℝ), div_nonneg r.val_nonneg hS_pos.le,
      (div_le_one hS_pos).mpr (NNReal.coe_lt_coe.mpr (lt_of_not_ge hr)).le⟩
    have hscale_u : scaleI T u = r := by ext; exact mul_div_cancel₀ (r : ℝ) hS_pos.ne'
    rw [show {ω | scaleI T (τ' ω) ≤ r} = {ω | τ' ω ≤ u} from by
      ext ω; simp only [mem_ofPred_eq, ← hscale_u]; exact (scaleI_strictMono T).le_iff_le,
      ← hscale_u]
    exact hτ'.measurableSet_le u

private lemma aldous_cutoffRescaleT_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {X : Ω → SkorokhodSpace ℝ}
    (T : ℕ) {ε M δ_ald p θ : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (hsup_M : P.real {ω | M < SkorokhodSpace.supNormAt ((T + 2 : ℕ) : ℝ≥0) (X ω)} ≤ p / 2)
    (hald_M : ∀ (τ : Ω → ℝ≥0), IsFiniteStoppingTimeOn ℱ τ →
      (∀ ω, τ ω ≤ horizonScale T) → ∀ (h : ℝ≥0), (h : ℝ) ≤ δ_ald →
        P.real {ω | ε / 28 ≤ |X ω (τ ω + h) - X ω (τ ω)|} ≤ p / 2)
    (hθ0 : 0 ≤ θ) (hθ_q : θ ≤ 1 / (4 * ((horizonScale T : ℝ≥0) : ℝ)))
    (hθ_d : θ ≤ δ_ald / ((horizonScale T : ℝ≥0) : ℝ))
    (hθ_M : θ ≤ ε / (112 * ((horizonScale T : ℝ≥0) : ℝ) * (M + 1)))
    (τ' : Ω → I) (hτ' : IsFiniteStoppingTimeOn (rescaleFiltration ℱ T) τ') :
    P.real {ω | ε / 14 ≤ |cutoffRescaleT T (X ω) ⟨min 1 ((τ' ω : ℝ) + θ),
      le_min zero_le_one (add_nonneg (τ' ω).property.1 hθ0), min_le_left _ _⟩ -
        cutoffRescaleT T (X ω) (τ' ω)|} ≤ p := by
  let S : ℝ := ((horizonScale T : ℝ≥0) : ℝ)
  have hS_eq : S = (T : ℝ) + 2 := horizonScale_coe T
  have hS_pos : 0 < S := by rw [hS_eq]; positivity
  have hSθ_q : S * θ ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hθ_q hS_pos.le).trans_eq <| by
    change S * (1 / (4 * S)) = 1 / 4; field_simp [hS_pos.ne']
  have hSθ_d : S * θ ≤ δ_ald :=
    (mul_le_mul_of_nonneg_left hθ_d hS_pos.le).trans_eq (mul_div_cancel₀ _ hS_pos.ne')
  have hSθ_M : 2 * S * θ * M < ε / 28 := by
    have h1 : 2 * S * θ * M ≤ 2 * S * (ε / (112 * S * (M + 1))) * M := by gcongr
    have h2 : 2 * S * (ε / (112 * S * (M + 1))) * M = (ε / 56) * (M / (M + 1)) := by
      field_simp [hS_pos.ne', (by linarith : M + 1 ≠ 0)]; ring
    have h3 : (ε / 56) * (M / (M + 1)) < ε / 56 := by
      simpa using mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr (by linarith))
        (by positivity : 0 < ε / 56)
    linarith
  let τ : Ω → ℝ≥0 := fun ω ↦ scaleI T (τ' ω); let h : ℝ≥0 := ⟨S * θ, mul_nonneg hS_pos.le hθ0⟩
  have hsub : {ω | ε / 14 ≤ |cutoffRescaleT T (X ω) ⟨min 1 ((τ' ω : ℝ) + θ),
      le_min zero_le_one (add_nonneg (τ' ω).property.1 hθ0), min_le_left _ _⟩ -
        cutoffRescaleT T (X ω) (τ' ω)|} ⊆
      {ω | M < SkorokhodSpace.supNormAt ((T + 2 : ℕ) : ℝ≥0) (X ω)} ∪
      {ω | ε / 28 ≤ |X ω (τ ω + h) - X ω (τ ω)|} := fun ω hω ↦ by
    by_cases hhigh : (T : ℝ) + 7 / 4 ≤ (τ ω : ℝ)
    · exfalso; let uShift : I := ⟨min 1 ((τ' ω : ℝ) + θ),
        le_min zero_le_one (add_nonneg (τ' ω).property.1 hθ0), min_le_left _ _⟩
      have hle_coe : (τ ω : ℝ) ≤ (scaleI T uShift : ℝ) := NNReal.coe_le_coe.mpr
        ((scaleI_strictMono T).monotone (le_min (τ' ω).property.2 (le_add_of_nonneg_right hθ0)))
      change ε / 14 ≤ |rampCutoff T (scaleI T uShift) * X ω (scaleI T uShift) -
        rampCutoff T (τ ω) * X ω (τ ω)| at hω
      rw [rampCutoff_eq_zero (by linarith), rampCutoff_eq_zero (by linarith)] at hω
      simp only [zero_mul, sub_self, abs_zero] at hω; linarith
    · push Not at hhigh
      have hsum_lt1 : (τ' ω : ℝ) + θ < 1 := lt_of_mul_lt_mul_left (a := S) (by
        have hτ : S * (τ' ω : ℝ) = (τ ω : ℝ) := by simp [S, τ, scaleI_coe, horizonScale_coe]
        rw [mul_add, hτ, mul_one]; linarith) hS_pos.le
      have hscale_shift : scaleI T ⟨min 1 ((τ' ω : ℝ) + θ),
          le_min zero_le_one (add_nonneg (τ' ω).property.1 hθ0), min_le_left _ _⟩ = τ ω + h := by
        ext; change S * min 1 ((τ' ω : ℝ) + θ) = S * (τ' ω : ℝ) + S * θ
        rw [min_eq_right hsum_lt1.le]; ring
      change ε / 14 ≤ |rampCutoff T _ * X ω _ - rampCutoff T (τ ω) * X ω (τ ω)| at hω
      rw [hscale_shift] at hω
      by_cases hM_ω : M < SkorokhodSpace.supNormAt ((T + 2 : ℕ) : ℝ≥0) (X ω)
      · exact Or.inl hM_ω
      · push Not at hM_ω; refine Or.inr ?_
        have hXτ : |X ω (τ ω)| ≤ M := (SkorokhodSpace.norm_le_supNormAt
          (by simpa [horizonScale] using scaleI_le T (τ' ω)) (X ω)).trans hM_ω
        rw [show rampCutoff T (τ ω + h) * X ω (τ ω + h) - rampCutoff T (τ ω) * X ω (τ ω) =
            rampCutoff T (τ ω + h) * (X ω (τ ω + h) - X ω (τ ω)) +
              (rampCutoff T (τ ω + h) - rampCutoff T (τ ω)) * X ω (τ ω) by ring] at hω
        have h1 : |rampCutoff T (τ ω + h) * (X ω (τ ω + h) - X ω (τ ω))| ≤
            |X ω (τ ω + h) - X ω (τ ω)| := by
          rw [abs_mul, abs_of_nonneg (le_max_left _ _)]
          exact mul_le_of_le_one_left (abs_nonneg _) (max_le zero_le_one (min_le_left _ _))
        have h2 : |(rampCutoff T (τ ω + h) - rampCutoff T (τ ω)) * X ω (τ ω)| ≤
            2 * (h : ℝ) * M := by
          rw [abs_mul]; exact mul_le_mul (by
            simpa [NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg h.val_nonneg] using
              abs_rampCutoff_sub_le T (τ ω + h) (τ ω)) hXτ (abs_nonneg _) (by positivity)
        have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
        have h2hM : 2 * (h : ℝ) * M < ε / 28 := by change 2 * (S * θ) * M < ε / 28; linarith
        change ε / 28 ≤ |X ω (τ ω + h) - X ω (τ ω)|; linarith
  calc P.real _ ≤ P.real {ω | M < SkorokhodSpace.supNormAt ((T + 2 : ℕ) : ℝ≥0) (X ω)} +
        P.real {ω | ε / 28 ≤ |X ω (τ ω + h) - X ω (τ ω)|} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ p / 2 + p / 2 := add_le_add hsup_M
        (hald_M τ (isFiniteStoppingTimeOn_scaleI T hτ') (fun ω ↦ scaleI_le T (τ' ω)) h hSθ_d)
    _ = p := by ring

/-- **Half-line Aldous tightness criterion on $D([0, \infty), \mathbb{R})$**: a sequence of
adapted processes `X n : Ω n → SkorokhodSpace ℝ` induces a tight sequence of laws in the
Skorokhod $J_1$ topology whenever, on every integer horizon $T \in \mathbb{N}$,
`SkorokhodSpace.supNormAt T (X n)` is uniformly tight and Aldous' finite-stopping-time increment
condition holds on $[0, T + 2]$ for all sufficiently large `n`. -/
theorem isTightMeasureSet_skorokhodSpace_of_aldous
    {Ω : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ℱ : (n : ℕ) → Filtration ℝ≥0 (mΩ n)}
    {X : (n : ℕ) → Ω n → SkorokhodSpace ℝ} (hX : ∀ n, Measurable (X n))
    (hX_adapt : ∀ n (t : ℝ≥0), Measurable[ℱ n t] (fun ω ↦ X n ω t))
    (hsup : ∀ (T : ℕ) (η : ℝ), 0 < η → ∃ K : ℝ, 0 ≤ K ∧
      ∀ n, (P n).real {ω | K < SkorokhodSpace.supNormAt (T : ℝ≥0) (X n ω)} < η)
    (hald : ∀ (T : ℕ) (ε : ℝ), 0 < ε → ∀ (η : ℝ), 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (τ : Ω n → ℝ≥0),
        IsFiniteStoppingTimeOn (ℱ n) τ → (∀ ω, τ ω ≤ ((T : ℝ≥0) + 2)) →
        ∀ (h : ℝ≥0), (h : ℝ) ≤ δ →
          (P n).real {ω | ε ≤ |X n ω (τ ω + h) - X n ω (τ ω)|} ≤ η) :
    IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n)) := by
  refine isTightMeasureSet_skorokhodSpace_of_supNormAt_and_stepModulusAt hX hsup
    fun T ε hε η hη ↦ ?_
  let S : ℝ := ((horizonScale T : ℝ≥0) : ℝ)
  have hS_pos : 0 < S := by dsimp only [S]; rw [horizonScale_coe]; positivity
  let p₀ : ℝ := η / 24
  obtain ⟨M₀, hM₀_nn, hM₀_prob⟩ := hsup (T + 2) (p₀ / 2) (by positivity)
  obtain ⟨δ₀, hδ₀_pos, N₀, hN₀⟩ := hald T (ε / 28) (by positivity) (p₀ / 2) (by positivity)
  let θ₀ : ℝ := min (1 / 8) (min (1 / (4 * S)) (min (δ₀ / S) (ε / (112 * S * (M₀ + 1)))))
  have hθ₀_pos : 0 < θ₀ :=
    lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hθ₀_lt : θ₀ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  let K : ℕ := 2 * ⌈8 / θ₀⌉₊ + 2; let C₁ : ℝ := 3 * (K : ℝ) + 2; let p₁ : ℝ := η / (4 * C₁)
  have hC₁_pos : 0 < C₁ := by positivity
  obtain ⟨M₁, hM₁_nn, hM₁_prob⟩ := hsup (T + 2) (p₁ / 2) (by positivity)
  obtain ⟨δ₁, hδ₁_pos, N₁, hN₁⟩ := hald T (ε / 28) (by positivity) (p₁ / 2) (by positivity)
  let θ₁ : ℝ := min θ₀ (min (δ₁ / S) (ε / (112 * S * (M₁ + 1))))
  have hθ₁_pos : 0 < θ₁ := lt_min hθ₀_pos (lt_min (by positivity) (by positivity))
  have hθ₁_le : θ₁ ≤ θ₀ := min_le_left _ _; let N : ℕ := max N₀ N₁
  have htail : ∀ n ≥ N,
      (P n).real {ω | ε ≤ skorokhodStepModulus (cutoffRescaleT T (X n ω)) (θ₁ / 16)} < η := by
    intro n hn
    have hZ_adapt : ∀ u : I,
        Measurable[rescaleFiltration (ℱ n) T u] (fun ω ↦ cutoffRescaleT T (X n ω) u) := fun u ↦
      measurable_const.mul (hX_adapt n (scaleI T u))
    have hbound := measureReal_skorokhodStepModulus_le_of_aldous_two_scale (P := P n)
      hZ_adapt hε hθ₀_pos hθ₀_lt hθ₁_pos hθ₁_le
      (fun τ' hτ' θ hθ0 hθle ↦ aldous_cutoffRescaleT_bound T hε hM₀_nn (hM₀_prob n).le
        (hN₀ n ((le_max_left N₀ N₁).trans hn)) hθ0
        (hθle.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (hθle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        (hθle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
        τ' hτ')
      (fun τ' hτ' θ hθ0 hθle ↦ aldous_cutoffRescaleT_bound T hε hM₁_nn (hM₁_prob n).le
        (hN₁ n ((le_max_right N₀ N₁).trans hn)) hθ0
        ((hθle.trans hθ₁_le).trans ((min_le_right _ _).trans (min_le_left _ _)))
        (hθle.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (hθle.trans ((min_le_right _ _).trans (min_le_right _ _))) τ' hτ')
    have h1 : 6 * p₀ = η / 4 := by dsimp only [p₀]; ring
    have h2 : (3 * ((2 * ⌈8 / θ₀⌉₊ + 2 : ℕ) : ℝ) + 2) * p₁ = η / 4 := by
      change C₁ * (η / (4 * C₁)) = η / 4; field_simp [hC₁_pos.ne']
    linarith
  choose δf hδf_pos _ hδf_prob using fun n : ℕ ↦
    exists_delta_skorokhodStepModulus_lt_of_single (P := P n)
      ((measurable_cutoffRescaleT T).comp (hX n)) hε hη
  let g : ℕ → ℝ := fun i ↦ if i < N then δf i else θ₁ / 16
  let δ_small : ℝ := (Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ g
  have hδ_le_tail : δ_small ≤ θ₁ / 16 :=
    (Finset.inf'_le g (Finset.mem_range.mpr (Nat.lt_succ_self N))).trans_eq (by simp [g])
  have hδ_pos : 0 < δ_small := (Finset.lt_inf'_iff _).mpr fun i _ ↦ by
    dsimp only [g]; split_ifs; exacts [hδf_pos i, by positivity]
  have hSδ_lt1 : S * δ_small < 1 := by
    have h1 : θ₁ ≤ 1 / (4 * S) := hθ₁_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : S * (θ₁ / 16) ≤ S * (1 / (4 * S) / 16) := by gcongr
    have h3 : S * (1 / (4 * S) / 16) = 1 / 64 := by field_simp [hS_pos.ne']; ring
    have h4 : S * δ_small ≤ S * (θ₁ / 16) := mul_le_mul_of_nonneg_left hδ_le_tail hS_pos.le
    linarith
  refine ⟨S * δ_small, by positivity, fun n ↦ ?_⟩
  let E : ℝ → Set (Ω n) := fun r ↦ {ω | ε ≤ skorokhodStepModulus (cutoffRescaleT T (X n ω)) r}
  refine (measureReal_mono (s₂ := E δ_small) fun ω hω ↦
    le_trans hω (stepModulusAt_le_skorokhodStepModulus_cutoffRescaleT T (X n ω) hδ_pos
      hSδ_lt1)).trans_lt ?_
  by_cases hn : N ≤ n
  · exact (measureReal_mono (s₂ := E (θ₁ / 16)) fun ω hω ↦
      le_trans hω (skorokhodStepModulus_mono _ hδ_le_tail)).trans_lt (htail n hn)
  · have hlt : n < N := lt_of_not_ge hn
    have hle : δ_small ≤ δf n :=
      (Finset.inf'_le g (Finset.mem_range.mpr (hlt.trans (Nat.lt_succ_self N)))).trans_eq
        (by simp [g, hlt])
    exact (measureReal_mono (s₂ := E (δf n)) fun ω hω ↦
      le_trans hω (skorokhodStepModulus_mono _ hle)).trans_lt (hδf_prob n)

/-! ### 3. Vanishing-jumps C-tightness continuity criterion -/

private def jumpSet (T : ℝ≥0) (ε : ℝ) : Set (SkorokhodSpace ℝ) :=
  {y | ∃ t : ℝ≥0, t ≤ T ∧ ∀ δ : ℝ, 0 < δ →
    ∃ s : ℝ≥0, s < t ∧ (t : ℝ) - (s : ℝ) < δ ∧ ε < |y t - y s|}

private lemma continuousAt_of_leftLim_eq {x : SkorokhodSpace ℝ} {t₀ : ℝ≥0} {L : ℝ}
    (hL : Tendsto x (𝓝[<] t₀) (𝓝 L)) (hEq : L = x t₀) : ContinuousAt x t₀ := by
  have hright : ContinuousWithinAt x (Ici t₀) t₀ := by
    rw [ContinuousWithinAt, show Ici t₀ = insert t₀ (Ioi t₀) by ext y; simp [le_iff_eq_or_lt],
      nhdsWithin_insert]
    exact (tendsto_pure_nhds _ _).sup (x.isCadlag.isRightContinuous t₀).tendsto
  rw [ContinuousAt, show 𝓝 t₀ = 𝓝[<] t₀ ⊔ 𝓝[≥] t₀ by
    rw [← nhdsWithin_union, Iio_union_Ici, nhdsWithin_univ]]
  exact (hEq ▸ hL).sup hright

private lemma mem_interior_jumpSet_of_discontinuous {x : SkorokhodSpace ℝ} {T t₀ : ℝ≥0}
    (ht₀ : t₀ ≤ T) (hdisc : ¬ ContinuousAt (x : ℝ≥0 → ℝ) t₀) :
    ∃ m : ℕ, x ∈ interior (jumpSet (T + 1) (1 / ((m : ℝ) + 1))) := by
  have ht₀_pos : 0 < t₀ :=
    pos_iff_ne_zero.mpr fun h0 ↦ hdisc (h0 ▸ SkorokhodSpace.continuousAt_zero x)
  obtain ⟨L, hL⟩ := x.isCadlag.tendsto_nhdsLT t₀
  have hdiff_pos : 0 < |x t₀ - L| :=
    abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hdisc (continuousAt_of_leftLim_eq hL h.symm))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by positivity : 0 < |x t₀ - L| / 3)
  let ε : ℝ := 1 / ((m : ℝ) + 1); have h3ε : 3 * ε < |x t₀ - L| := by dsimp only [ε]; linarith
  refine ⟨m, mem_interior_iff_mem_nhds.mpr <| Filter.mem_of_superset
    ((SkorokhodSpace.nhds_hasBasis x).mem_of_mem (i := (T + 1, min (1 / 2) ε))
      (lt_min (by norm_num) (by positivity))) ?_⟩
  rintro y ⟨γ, hγ⟩
  have htd := (SkorokhodSpace.timeDistortion_le_skorokhodCostAt x y (T + 1) γ).trans_lt hγ
  have hds := (SkorokhodSpace.distSupAt_le_skorokhodCostAt x y (T + 1) γ).trans_lt hγ
  let t₁ : ℝ≥0 := γ.symm t₀
  have ht₁_le : t₁ ≤ T + 1 := by
    have hγT1 : |(γ (T + 1) : ℝ) - ((T + 1 : ℝ≥0) : ℝ)| < 1 / 2 :=
      ((SkorokhodSpace.abs_coe_sub_le_timeDistortion γ le_rfl).trans_lt htd).trans_le
        (min_le_left _ _)
    have hlt_γ : t₀ < γ (T + 1) := NNReal.coe_lt_coe.mp (by
      have h1 := (abs_lt.mp hγT1).1; have h2 : (t₀ : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht₀
      push_cast at h1; linarith)
    exact (γ.symm.strictMono hlt_γ).le.trans_eq (γ.symm_apply_apply _)
  have ht₁_pos : 0 < t₁ := by
    rw [← show γ.symm 0 = 0 from γ.symm.map_bot]; exact γ.symm.strictMono ht₀_pos
  have hγt₁ : γ t₁ = t₀ := γ.apply_symm_apply t₀
  have hxy_t₁ : |x t₀ - y t₁| < ε := by
    simpa [Real.dist_eq, hγt₁] using
      ((SkorokhodSpace.dist_le_distSupAt x y γ ht₁_le).trans_lt hds).trans_le (min_le_right _ _)
  refine ⟨t₁, ht₁_le, fun δ hδ ↦ ?_⟩
  have hγ_tend : Tendsto (fun s ↦ x (γ s)) (𝓝[<] t₁) (𝓝 L) := hL.comp (by
    rw [← hγt₁]; exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (γ.toHomeomorph.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hs ↦ γ.strictMono hs))
  let a : ℝ≥0 := ⟨(t₁ : ℝ) - min ((t₁ : ℝ) / 2) (δ / 2),
    by linarith [min_le_left ((t₁ : ℝ) / 2) (δ / 2), NNReal.coe_nonneg t₁]⟩
  have ha_lt : a < t₁ := NNReal.coe_lt_coe.mp (show (t₁ : ℝ) - min ((t₁ : ℝ) / 2) (δ / 2) <
    (t₁ : ℝ) by linarith [lt_min (half_pos (NNReal.coe_pos.mpr ht₁_pos)) (half_pos hδ)])
  have hev : ∀ᶠ (s : ℝ≥0) in 𝓝[<] t₁,
      s < t₁ ∧ (t₁ : ℝ) - (s : ℝ) < δ ∧ |x (γ s) - L| < |x t₀ - L| - 3 * ε := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT ha_lt, hγ_tend.eventually
      (Metric.ball_mem_nhds L (by linarith : 0 < |x t₀ - L| - 3 * ε))] with s hs1 hs2 hs3
    have h1 : (t₁ : ℝ) - min ((t₁ : ℝ) / 2) (δ / 2) < (s : ℝ) := NNReal.coe_lt_coe.mpr hs2.1
    exact ⟨hs1, by linarith [min_le_right ((t₁ : ℝ) / 2) (δ / 2)],
      by simpa [Metric.mem_ball, Real.dist_eq] using hs3⟩
  have _hnb : (𝓝[<] t₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (Metric.mem_closure_iff.mpr fun ρ hρ ↦ by
      let u : ℝ := min ((t₁ : ℝ) / 2) (ρ / 2)
      have hu : 0 < u := lt_min (half_pos (NNReal.coe_pos.mpr ht₁_pos)) (half_pos hρ)
      refine ⟨⟨(t₁ : ℝ) -
        u, by linarith [min_le_left ((t₁ : ℝ) / 2) (ρ / 2), NNReal.coe_nonneg t₁]⟩,
        NNReal.coe_lt_coe.mp (show (t₁ : ℝ) - u < (t₁ : ℝ) by linarith), ?_⟩
      change |(t₁ : ℝ) - ((t₁ : ℝ) - u)| < ρ
      rw [sub_sub_cancel, abs_of_pos hu]; exact (min_le_right _ _).trans_lt (half_lt_self hρ))
  obtain ⟨s, hs_lt, hs_close, hxs_L⟩ := hev.exists
  have hxy_s : |x (γ s) - y s| < ε := by
    simpa [Real.dist_eq] using ((SkorokhodSpace.dist_le_distSupAt x y γ
      (hs_lt.le.trans ht₁_le)).trans_lt hds).trans_le (min_le_right _ _)
  have htri : |x t₀ - L| ≤ |x t₀ - y t₁| + |y t₁ - y s| + |y s - x (γ s)| + |x (γ s) - L| := by
    linarith [abs_sub_le (x t₀) (y t₁) L, abs_sub_le (y t₁) (y s) L, abs_sub_le (y s) (x (γ s)) L]
  rw [abs_sub_comm (y s) (x (γ s))] at htri; exact ⟨s, hs_lt, hs_close, by linarith⟩

private lemma compl_setOf_continuous_eq_iUnion :
    {x : SkorokhodSpace ℝ | Continuous (x : ℝ≥0 → ℝ)}ᶜ =
      ⋃ T : ℕ, ⋃ m : ℕ, interior (jumpSet ((T : ℝ≥0) + 1) (1 / ((m : ℝ) + 1))) := by
  ext x; simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion]
  refine ⟨fun hnot ↦ ?_, fun ⟨T, m, hm⟩ hcont ↦ ?_⟩
  · rw [continuous_iff_continuousAt] at hnot; push Not at hnot
    obtain ⟨t₀, ht₀⟩ := hnot; obtain ⟨T, hT⟩ := exists_nat_ge t₀
    obtain ⟨m, hm⟩ := mem_interior_jumpSet_of_discontinuous hT ht₀; exact ⟨T, m, hm⟩
  · obtain ⟨t, _, ht⟩ := interior_subset hm
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t))
      (1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨s, hst, hs_close, hjump_gt⟩ := ht δ hδ
    have hval := hδ_ball (show dist s t < δ by
      change |(s : ℝ) - (t : ℝ)| < δ
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hst))]; exact hs_close)
    rw [Real.dist_eq, abs_sub_comm] at hval; linarith

/-- **Vanishing-jumps C-tightness criterion on $D([0, \infty), \mathbb{R})$**: if path laws
`(P n).map (X n)` converge weakly to `μ` in `SkorokhodSpace ℝ` and the probability of a jump of
size $> \varepsilon$ on $[0, T]$ tends to $0$ for every $T \ge 0, \varepsilon > 0$, then
`μ`-almost every path is continuous on $\mathbb{R}_{\ge 0}$. -/
theorem ae_continuous_of_tendsto_skorokhod_of_jump_vanishing
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → SkorokhodSpace ℝ} (hX : ∀ n, Measurable (X n))
    {μ : ProbabilityMeasure (SkorokhodSpace ℝ)}
    (hlim : Tendsto (fun n ↦ ((P n).map (X n)).toProbabilityMeasure) atTop (𝓝 μ))
    (hjump : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n) {ω | ∃ t : ℝ≥0, t ≤ T ∧ ∀ δ : ℝ, 0 < δ →
        ∃ s : ℝ≥0, s < t ∧ (t : ℝ) - (s : ℝ) < δ ∧ ε < |X n ω t - X n ω s|}) atTop (𝓝 0)) :
    ∀ᵐ (x : SkorokhodSpace ℝ) ∂(μ : Measure (SkorokhodSpace ℝ)), Continuous (x : ℝ≥0 → ℝ) := by
  let _ : PseudoMetricSpace (SkorokhodSpace ℝ) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric (SkorokhodSpace ℝ)
  rw [ae_iff, show {x : SkorokhodSpace ℝ | ¬ Continuous (x : ℝ≥0 → ℝ)} =
      {x : SkorokhodSpace ℝ | Continuous (x : ℝ≥0 → ℝ)}ᶜ from rfl,
    compl_setOf_continuous_eq_iUnion]
  refine measure_iUnion_null fun T ↦ measure_iUnion_null fun m ↦ ?_
  let U : Set (SkorokhodSpace ℝ) := interior (jumpSet ((T : ℝ≥0) + 1) (1 / ((m : ℝ) + 1)))
  have hprob : ∀ n, IsProbabilityMeasure ((P n).map (X n)) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff (hX n).aemeasurable).mpr inferInstance
  have hport : (μ : Measure (SkorokhodSpace ℝ)) U ≤
      atTop.liminf (fun n ↦ ((P n).map (X n)) U) := by
    simpa only [Measure.coe_toProbabilityMeasure] using
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim
        (isOpen_interior (s := jumpSet ((T : ℝ≥0) + 1) (1 / ((m : ℝ) + 1))))
  have hlim_zero : Tendsto (fun n ↦ ((P n).map (X n)) U) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hjump ((T : ℝ≥0) + 1) (1 / ((m : ℝ) + 1)) (by positivity)) (fun _ ↦ bot_le) (fun n ↦ by
        rw [Measure.map_apply (hX n) isOpen_interior.measurableSet]
        exact measure_mono (preimage_mono interior_subset))
  exact le_antisymm (hport.trans_eq hlim_zero.liminf_eq) bot_le

/-- **Vanishing-jumps C-tightness criterion for `TendstoInDistribution`**: if `X n` converges in
distribution to `Y` in `SkorokhodSpace ℝ` and maximal jumps on compact horizons vanish in
probability, then `Y` is almost surely continuous. -/
theorem ae_continuous_of_tendstoInDistribution_skorokhod_of_jump_vanishing
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → SkorokhodSpace ℝ} {Y : Ω' → SkorokhodSpace ℝ}
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hlim : TendstoInDistribution X atTop Y P P')
    (hjump : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n) {ω | ∃ t : ℝ≥0, t ≤ T ∧ ∀ δ : ℝ, 0 < δ →
        ∃ s : ℝ≥0, s < t ∧ (t : ℝ) - (s : ℝ) < δ ∧ ε < |X n ω t - X n ω s|}) atTop (𝓝 0)) :
    ∀ᵐ ω' ∂P', Continuous (Y ω' : ℝ≥0 → ℝ) := by
  have hprobY : IsProbabilityMeasure (P'.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hae := ae_continuous_of_tendsto_skorokhod_of_jump_vanishing hX
    (μ := (P'.map Y).toProbabilityMeasure) hlim.tendsto hjump
  have hmeas_cont : MeasurableSet {x : SkorokhodSpace ℝ | Continuous (x : ℝ≥0 → ℝ)} := by
    rw [← MeasurableSet.compl_iff, compl_setOf_continuous_eq_iUnion]
    exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ isOpen_interior.measurableSet
  exact (ae_map_iff hY.aemeasurable hmeas_cont).mp (by simpa using hae)

/-! ### 4. Prokhorov subsequential-limit theorem on `SkorokhodSpace E` -/

/-- **Prokhorov subsequential-limit convergence on $D([0, \infty), E)$**: for any separable metric
space `E`, if the laws `(P n).map (X n)` form a tight sequence in `SkorokhodSpace E` and
every weakly convergent subsequence has limit `P'.map Y`, then `X n` converges in distribution
to `Y` in `SkorokhodSpace E`. -/
theorem tendstoInDistribution_skorokhod_of_isTightMeasureSet_of_subseq_eq
    {E : Type*} [MetricSpace E] [SeparableSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → SkorokhodSpace E} {Y : Ω' → SkorokhodSpace E}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hY : AEMeasurable Y P')
    (hTight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n)))
    (hsub : ∀ (φ : ℕ → ℕ) (ν : ProbabilityMeasure (SkorokhodSpace E)), StrictMono φ →
      Tendsto (fun k ↦ ((P (φ k)).map (X (φ k))).toProbabilityMeasure) atTop (𝓝 ν) →
        (ν : Measure (SkorokhodSpace E)) = P'.map Y) :
    TendstoInDistribution X atTop Y P P' where
  forall_aemeasurable := hX
  aemeasurable_limit := hY
  tendsto := by
    let _ : PseudoMetricSpace (SkorokhodSpace E) :=
      TopologicalSpace.pseudoMetrizableSpacePseudoMetric (SkorokhodSpace E)
    let _ : PseudoMetricSpace (ProbabilityMeasure (SkorokhodSpace E)) :=
      TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure (SkorokhodSpace E))
    have hprobX : ∀ n, IsProbabilityMeasure ((P n).map (X n)) := fun n ↦
      (Measure.isProbabilityMeasure_map_iff (hX n)).mpr inferInstance
    have hprobY : IsProbabilityMeasure (P'.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
    let μs : ℕ → ProbabilityMeasure (SkorokhodSpace E) :=
      fun n ↦ ((P n).map (X n)).toProbabilityMeasure
    let μ : ProbabilityMeasure (SkorokhodSpace E) := (P'.map Y).toProbabilityMeasure
    change Tendsto μs atTop (𝓝 μ); by_contra hnot
    rw [Filter.tendsto_def] at hnot; push Not at hnot
    obtain ⟨U, hU_nhds, hnot_ev⟩ := hnot
    obtain ⟨ψ, hψ_mono, hψ_out⟩ :=
      Filter.extraction_of_frequently_atTop (Filter.not_eventually.mp hnot_ev)
    have hcomp : IsCompact (closure (Set.range μs)) := isCompact_closure_of_isTightMeasureSet
      (hTight.subset (by rintro - ⟨ν, ⟨n, rfl⟩, rfl⟩; exact ⟨n, by simp [μs]⟩))
    obtain ⟨ν, -, θ, hθ_mono, hlim⟩ :=
      hcomp.isSeqCompact fun k ↦ subset_closure (mem_range_self (ψ k))
    have hν_eq : ν = μ := ProbabilityMeasure.toMeasure_injective
      (by simpa [μ] using hsub (ψ ∘ θ) ν (hψ_mono.comp hθ_mono) hlim)
    subst hν_eq; obtain ⟨k, hk⟩ := (hlim.eventually hU_nhds).exists; exact hψ_out (θ k) hk

/-! ### 5. Positive and negative sharpness witnesses -/

private lemma tendsto_dirac_const_prob {u : ℕ → SkorokhodSpace ℝ} {x : SkorokhodSpace ℝ}
    (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n ↦ ((Measure.dirac ()).map (fun _ : Unit ↦ u n)).toProbabilityMeasure) atTop
      (𝓝 ((Measure.dirac ()).map (fun _ : Unit ↦ x)).toProbabilityMeasure) := by
  have heq : ∀ y : SkorokhodSpace ℝ,
      ((Measure.dirac ()).map (fun _ : Unit ↦ y)).toProbabilityMeasure =
        (Measure.dirac y).toProbabilityMeasure := fun y ↦
    ProbabilityMeasure.toMeasure_injective (by simp [Measure.map_dirac' measurable_const])
  simp_rw [heq]; rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  simp only [Measure.coe_toProbabilityMeasure, integral_dirac' _ _ f.continuous.stronglyMeasurable]
  exact (f.continuous.continuousAt.tendsto).comp hu

private noncomputable def scaledRamp (n : ℕ) : SkorokhodSpace ℝ :=
  SkorokhodSpace.ofContinuous ⟨fun t : ℝ≥0 ↦ (((n : ℝ) + 1) / ((n : ℝ) + 2)) * (t : ℝ),
    continuous_const.mul NNReal.continuous_coe⟩

private def idRamp : SkorokhodSpace ℝ :=
  SkorokhodSpace.ofContinuous ⟨fun t : ℝ≥0 ↦ (t : ℝ), NNReal.continuous_coe⟩

/-- **Positive witness**: the scaled deterministic ramps `t ↦ ((n + 1) / (n + 2)) * t` are
distinct from `idRamp`, form a tight family in `SkorokhodSpace ℝ` by the half-line Aldous
criterion, converge in distribution to the non-constant continuous ramp `t ↦ t`, and their limit
law is almost surely continuous by the vanishing-jumps criterion. -/
theorem exists_tight_tendsto_ae_continuous_ramp :
    ∃ (X : ℕ → Unit → SkorokhodSpace ℝ) (Y : Unit → SkorokhodSpace ℝ),
      (∀ n, Measurable (X n)) ∧ Measurable Y ∧ (∀ n, X n () ≠ Y ()) ∧ Y () 0 ≠ Y () 1 ∧
      IsTightMeasureSet (Set.range fun n ↦ (Measure.dirac ()).map (X n)) ∧
      TendstoInDistribution X atTop Y (fun _ ↦ Measure.dirac ()) (Measure.dirac ()) ∧
      ∀ᵐ (x : SkorokhodSpace ℝ) ∂((Measure.dirac ()).map Y), Continuous (x : ℝ≥0 → ℝ) := by
  let X : ℕ → Unit → SkorokhodSpace ℝ := fun n _ ↦ scaledRamp n
  let Y : Unit → SkorokhodSpace ℝ := fun _ ↦ idRamp
  have hcoeff : ∀ n : ℕ, ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := fun n ↦
    (div_lt_one (by positivity)).mpr (by linarith)
  have hne : ∀ n, X n () ≠ Y () := fun n h ↦ by
    have h1 := DFunLike.congr_fun h 1
    simp only [X, Y, scaledRamp, idRamp, SkorokhodSpace.ofContinuous_apply, ContinuousMap.coe_mk,
      NNReal.coe_one, mul_one] at h1; linarith [hcoeff n]
  have hlim_pt : Tendsto scaledRamp atTop (𝓝 idRamp) :=
    SkorokhodSpace.tendsto_of_uniformOn_Iic fun T ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / ((T : ℝ) + 1))
      refine eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
      rw [Real.dist_eq]; change |(((n : ℝ) + 1) / ((n : ℝ) + 2)) * (t : ℝ) - (t : ℝ)| < ε
      rw [show (((n : ℝ) + 1) / ((n : ℝ) + 2)) * (t : ℝ) - (t : ℝ) = -(1 / ((n : ℝ) + 2) * (t : ℝ))
        by field_simp [(by positivity : (n : ℝ) + 2 ≠ 0)]; ring,
        abs_neg, abs_of_nonneg (by positivity)]
      have h1 : 1 / ((n : ℝ) + 2) < 1 / ((N : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast (by omega : N + 1 < n + 2))
      calc 1 / ((n : ℝ) + 2) * (t : ℝ) ≤ 1 / ((n : ℝ) + 2) * ((T : ℝ) + 1) := by
            gcongr; linarith [NNReal.coe_le_coe.mpr ht]
        _ < (ε / ((T : ℝ) + 1)) * ((T : ℝ) + 1) :=
            mul_lt_mul_of_pos_right (h1.trans hN) (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
  have hTight : IsTightMeasureSet (Set.range fun n ↦ (Measure.dirac ()).map (X n)) := by
    let ℱ : ℕ → Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit) :=
      fun _ ↦ { seq := fun _ ↦ ⊤, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
    refine isTightMeasureSet_skorokhodSpace_of_aldous (ℱ := ℱ) (fun _ ↦ measurable_const)
      (fun _ _ ↦ measurable_const) (fun T η hη ↦ ⟨(T : ℝ), by positivity, fun n ↦ ?_⟩)
      (fun _ ε hε η hη ↦ ⟨ε / 2, by positivity, 0, fun n _ τ _ _ h hh ↦ ?_⟩)
    · rw [show {ω : Unit | (T : ℝ) < SkorokhodSpace.supNormAt (T : ℝ≥0) (X n ω)} = ∅ from by
        ext; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        refine SkorokhodSpace.supNormAt_le fun t ht ↦ ?_
        change |(((n : ℝ) + 1) / ((n : ℝ) + 2)) * (t : ℝ)| ≤ (T : ℝ)
        rw [abs_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_left t.val_nonneg (hcoeff n).le).trans (by exact_mod_cast ht),
        measureReal_empty]; exact hη
    · rw [show {ω : Unit | ε ≤ |X n ω (τ ω + h) - X n ω (τ ω)|} = ∅ from by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        change |(((n : ℝ) + 1) / ((n : ℝ) + 2)) * ((τ ω + h : ℝ≥0) : ℝ) -
          (((n : ℝ) + 1) / ((n : ℝ) + 2)) * (τ ω : ℝ)| < ε
        rw [← mul_sub, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_left h.val_nonneg (hcoeff n).le).trans_lt (hh.trans_lt
            (half_lt_self hε)),
        measureReal_empty]; exact hη.le
  have htd : TendstoInDistribution X atTop Y (fun _ ↦ Measure.dirac ()) (Measure.dirac ()) :=
    ⟨fun _ ↦ measurable_const.aemeasurable, measurable_const.aemeasurable,
      tendsto_dirac_const_prob hlim_pt⟩
  have hae : ∀ᵐ (x : SkorokhodSpace ℝ) ∂((Measure.dirac ()).map Y), Continuous (x : ℝ≥0 → ℝ) := by
    have hprobY : IsProbabilityMeasure ((Measure.dirac ()).map Y) :=
      (Measure.isProbabilityMeasure_map_iff measurable_const.aemeasurable).mpr inferInstance
    simpa only [Measure.coe_toProbabilityMeasure] using
      ae_continuous_of_tendsto_skorokhod_of_jump_vanishing (P := fun _ ↦ Measure.dirac ())
        (fun _ ↦ measurable_const) (μ := ((Measure.dirac ()).map Y).toProbabilityMeasure)
        htd.tendsto (fun T ε hε ↦ tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ by
          rw [show {ω : Unit | ∃ t : ℝ≥0, t ≤ T ∧ ∀ δ : ℝ, 0 < δ → ∃ s : ℝ≥0,
              s < t ∧ (t : ℝ) - (s : ℝ) < δ ∧ ε < |X n ω t - X n ω s|} = ∅ from by
            ext; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and,
              not_forall, not_lt]
            refine fun t _ ↦ ⟨ε, hε, fun s hst hs_close ↦ ?_⟩
            change |(((n : ℝ) + 1) / ((n : ℝ) + 2)) * (t : ℝ) -
              (((n : ℝ) + 1) / ((n : ℝ) + 2)) * (s : ℝ)| ≤ ε
            have hnn : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst.le)
            rw [← mul_sub, abs_of_nonneg (mul_nonneg (by positivity) hnn)]
            exact (mul_le_of_le_one_left hnn (hcoeff n).le).trans hs_close.le, measure_empty])
  exact ⟨X, Y, fun _ ↦ measurable_const, measurable_const, hne, by simp [Y, idRamp], hTight,
    htd, hae⟩

/-- **Negative witness (non-tightness)**: `n ↦ SkorokhodSpace.const (n : ℝ)` is not tight. -/
theorem not_isTightMeasureSet_skorokhodSpace_const_nat :
    ¬ IsTightMeasureSet (Set.range fun n : ℕ ↦
      (Measure.dirac ()).map (fun _ : Unit ↦ SkorokhodSpace.const (n : ℝ))) := fun hTight ↦ by
  obtain ⟨K, hK_comp, hK_le⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight) (1 / 2 : ℝ≥0∞) (by norm_num)
  have hmem : ∀ n : ℕ, SkorokhodSpace.const (n : ℝ) ∈ K := fun n ↦ by
    by_contra hnot; have h1 := hK_le _ ⟨n, rfl⟩; dsimp only at h1
    rw [Measure.map_dirac' measurable_const,
      Measure.dirac_apply' _ hK_comp.isClosed.isOpen_compl.measurableSet,
      Set.indicator_of_mem hnot] at h1; norm_num at h1
  obtain ⟨M, hM⟩ := (SkorokhodSpace.isCompact_closure_iff_supNormAt_and_stepModulusAt.mp
    (by rwa [hK_comp.isClosed.closure_eq])).1 0
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hnorm : (n : ℝ) ≤ SkorokhodSpace.supNormAt 0 (SkorokhodSpace.const (n : ℝ)) := by
    simpa using SkorokhodSpace.norm_le_supNormAt (le_rfl : (0 : ℝ≥0) ≤ 0)
      (SkorokhodSpace.const (n : ℝ))
  linarith [hnorm.trans (hM ⟨SkorokhodSpace.const (n : ℝ), hmem n, rfl⟩)]

/-- **Negative witness (sharpness of vanishing jumps)**: a tight sequence of distinct jump paths
converging weakly in `SkorokhodSpace ℝ` whose limit is not almost surely continuous. -/
theorem exists_tight_tendsto_not_ae_continuous_skorokhodSpace :
    ∃ (X : ℕ → Unit → SkorokhodSpace ℝ) (μ : ProbabilityMeasure (SkorokhodSpace ℝ)),
      (∀ n, Measurable (X n)) ∧ (∀ n, ((Measure.dirac ()).map (X n)).toProbabilityMeasure ≠ μ) ∧
      IsTightMeasureSet (Set.range fun n ↦ (Measure.dirac ()).map (X n)) ∧
      Tendsto (fun n ↦ ((Measure.dirac ()).map (X n)).toProbabilityMeasure) atTop (𝓝 μ) ∧
      ¬ ∀ᵐ (x : SkorokhodSpace ℝ) ∂(μ : Measure (SkorokhodSpace ℝ)),
          Continuous (x : ℝ≥0 → ℝ) := by
  obtain ⟨x₀, hnot_cont⟩ := SkorokhodSpace.exists_not_continuous_skorokhodSpace
  let xn : ℕ → SkorokhodSpace ℝ := fun n ↦ SkorokhodSpace.const (1 / ((n : ℝ) + 1)) + x₀
  let X : ℕ → Unit → SkorokhodSpace ℝ := fun n _ ↦ xn n
  let μ : ProbabilityMeasure (SkorokhodSpace ℝ) :=
    ((Measure.dirac ()).map (fun _ : Unit ↦ x₀)).toProbabilityMeasure
  have hlim_pt : Tendsto xn atTop (𝓝 x₀) := SkorokhodSpace.tendsto_of_uniformOn_Iic fun _ ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact eventually_atTop.mpr ⟨N, fun n hn t _ ↦ by
      rw [Real.dist_eq, show xn n t - x₀ t = 1 / ((n : ℝ) + 1) by simp [xn],
        abs_of_pos (by positivity)]
      exact (by gcongr : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1)).trans_lt hN⟩
  have hne : ∀ n, ((Measure.dirac ()).map (X n)).toProbabilityMeasure ≠ μ := fun n h ↦ by
    have hm : Measure.dirac (xn n) = Measure.dirac x₀ := by
      simpa [X, μ, Measure.map_dirac' measurable_const] using
        congrArg ProbabilityMeasure.toMeasure h
    have hx : xn n = x₀ := by
      have h1 : (Measure.dirac (xn n)) {x₀} = (Measure.dirac x₀) {x₀} := by rw [hm]
      rw [Measure.dirac_apply' _ (measurableSet_singleton x₀),
        Measure.dirac_apply' _ (measurableSet_singleton x₀),
        Set.indicator_of_mem (Set.mem_singleton x₀)] at h1
      by_contra hneq; rw [Set.indicator_of_notMem hneq] at h1; exact zero_ne_one h1
    have h0 := DFunLike.congr_fun hx 0
    simp only [xn, SkorokhodSpace.add_apply, SkorokhodSpace.const_apply] at h0
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hTight : IsTightMeasureSet (Set.range fun n ↦ (Measure.dirac ()).map (X n)) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro _ _
    have hcomp : IsCompact (insert x₀ (Set.range xn)) := hlim_pt.isCompact_insert_range
    refine ⟨insert x₀ (Set.range xn), hcomp, ?_⟩; rintro _ ⟨n, rfl⟩; dsimp only
    rw [Measure.map_dirac' measurable_const,
      Measure.dirac_apply' _ hcomp.isClosed.isOpen_compl.measurableSet,
      Set.indicator_of_notMem (by simp)]; exact bot_le
  exact ⟨X, μ, fun _ ↦ measurable_const, hne, hTight, tendsto_dirac_const_prob hlim_pt,
    fun hae ↦ hnot_cont (by simpa [μ, Measure.map_dirac' measurable_const] using hae)⟩

end ProbabilityTheory
