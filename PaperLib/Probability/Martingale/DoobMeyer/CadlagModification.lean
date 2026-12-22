module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Order.Cadlag

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Martingale.Convergence
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Martingale.MaximalInequality.Basic
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Usual Conditions, Doob's Càdlàg Modification, and Bounded Optional Stopping on `[0, 1]`

This module formalizes filtration usual conditions, Doob's càdlàg modification theorem for closed
martingales on `Set.Icc (0 : ℝ) 1`, and bounded càdlàg martingale optional stopping with pathwise
left-limit identities for stopped paths. All declarations compile under standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.Filtration.SatisfiesUsualConditions`: right-continuity together with
  `P`-completeness at `⊥`.

## Main results

- `PaperLib.MeasureTheory.Filtration.satisfiesUsualConditions_iff`,
  `PaperLib.MeasureTheory.Filtration.SatisfiesUsualConditions.isRightContinuous`,
  `PaperLib.MeasureTheory.Filtration.SatisfiesUsualConditions.measurableSet_of_null`,
  `PaperLib.MeasureTheory.Filtration.SatisfiesUsualConditions.measurableSet_of_null_at`,
  `PaperLib.MeasureTheory.Filtration.SatisfiesUsualConditions.isComplete`,
  `PaperLib.MeasureTheory.Filtration.SatisfiesUsualConditions.stronglyMeasurable_of_ae_eq`:
  basic API for filtrations satisfying the usual conditions.
- Indistinguishability stability of strong predictability under the usual conditions:
  `PaperLib.MeasureTheory.Filtration.SatisfiesUsualConditions` API methods
  `isStronglyPredictable_of_indistinguishable`,
  `isStronglyPredictable_of_indist_rightCont`,
  `isStronglyPredictable_of_indist_leftCont`.
- `PaperLib.ProbabilityTheory.exists_cadlag_martingale_condExp`,
  `PaperLib.ProbabilityTheory.exists_cadlag_bounded_martingale_condExp`: Doob's càdlàg
  modification theorem on `[0, 1]` (general and uniformly bounded forms).
- `PaperLib.ProbabilityTheory.Martingale.leftLim_stoppedProcess_eq`,
  `PaperLib.ProbabilityTheory.Martingale.stoppedValue_ae_eq_condExp`,
  `PaperLib.ProbabilityTheory.Martingale.stoppedProcess_cadlag_bounded`: pathwise left-limit
  formula and bounded optional stopping theorem on `[0, 1]`.

## References

- P.-A. Meyer, *A decomposition theorem for supermartingales*, Illinois J. Math. 6 (1962),
  doi:10.1215/ijm/1255632318.
- P.-A. Meyer, *Decomposition of supermartingales: The uniqueness theorem*, Illinois J. Math. 7
  (1963), doi:10.1215/ijm/1255637477.
- C. Dellacherie and P.-A. Meyer, *Probabilities and Potential*, North-Holland (1978),
  doi:10.1016/s0304-0208(08)x7141-5.
- C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B: Theory of Martingales*,
  North-Holland (1982), doi:10.1016/s0304-0208(08)x7175-0.
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer (1998),
  doi:10.1007/978-1-4612-0949-2.
- M. Beiglböck, W. Schachermayer, and B. Veliyev, *A short proof of the Doob–Meyer theorem*,
  Stochastic Process. Appl. (2011), doi:10.1016/j.spa.2011.12.001.
-/

public section

open Filter MeasureTheory MeasureTheory.Filtration ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology unitInterval

namespace PaperLib.MeasureTheory.Filtration

section UsualConditions

variable {ι Ω : Type*} [PartialOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}

/-- A filtration `ℱ` satisfies the *usual conditions* with respect to a measure `P` if `ℱ` is
right-continuous and every `P`-null set is measurable in `ℱ ⊥`. -/
@[expose]
def SatisfiesUsualConditions (ℱ : Filtration ι mΩ) (P : Measure Ω) : Prop :=
  ℱ.IsRightContinuous ∧ ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ ⊥] N

/-- Characterization of `SatisfiesUsualConditions`. -/
@[grind =]
theorem satisfiesUsualConditions_iff (ℱ : Filtration ι mΩ) (P : Measure Ω) :
    SatisfiesUsualConditions ℱ P ↔
      ℱ.IsRightContinuous ∧ ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ ⊥] N :=
  Iff.rfl

/-- Right-continuity projection of `SatisfiesUsualConditions`. -/
theorem SatisfiesUsualConditions.isRightContinuous {ℱ : Filtration ι mΩ} {P : Measure Ω}
    (hℱ : SatisfiesUsualConditions ℱ P) : ℱ.IsRightContinuous :=
  hℱ.1

/-- Every `P`-null set belongs to `ℱ ⊥` under the usual conditions. -/
theorem SatisfiesUsualConditions.measurableSet_of_null {ℱ : Filtration ι mΩ} {P : Measure Ω}
    (hℱ : SatisfiesUsualConditions ℱ P) {N : Set Ω} (hN : P N = 0) :
    MeasurableSet[ℱ ⊥] N :=
  hℱ.2 N hN

/-- Every `P`-null set belongs to `ℱ t` for every `t` under the usual conditions. -/
theorem SatisfiesUsualConditions.measurableSet_of_null_at {ℱ : Filtration ι mΩ} {P : Measure Ω}
    (hℱ : SatisfiesUsualConditions ℱ P) (t : ι) {N : Set Ω} (hN : P N = 0) :
    MeasurableSet[ℱ t] N :=
  ℱ.mono bot_le N (hℱ.measurableSet_of_null hN)

/-- A filtration satisfying the usual conditions is complete in the sense of
`MeasureTheory.Filtration.IsComplete`. -/
theorem SatisfiesUsualConditions.isComplete {ℱ : Filtration ι mΩ} {P : Measure Ω}
    (hℱ : SatisfiesUsualConditions ℱ P) : ℱ.IsComplete P :=
  ⟨fun _ hN t ↦ hℱ.measurableSet_of_null_at t hN⟩

/-- Under the usual conditions, strong `ℱ t`-measurability of real-valued functions is preserved
by `P`-almost everywhere equality. -/
theorem SatisfiesUsualConditions.stronglyMeasurable_of_ae_eq {ℱ : Filtration ι mΩ}
    {P : Measure Ω} (hℱ : SatisfiesUsualConditions ℱ P) {t : ι} {f g : Ω → ℝ}
    (hf : StronglyMeasurable[ℱ t] f) (hfg : g =ᵐ[P] f) :
    StronglyMeasurable[ℱ t] g := by
  have : ℱ.IsComplete P := hℱ.isComplete
  refine stronglyMeasurable_iff_measurable.mpr fun U hU ↦
    Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hf.measurable hU) ?_
  filter_upwards [hfg] with ω hω
  simp [hω]

/-- Under the usual conditions on a second-countable linear order with order topology and Borel
σ-algebra, a jointly measurable real-valued process indistinguishable from a strongly predictable
process is strongly predictable. -/
theorem SatisfiesUsualConditions.isStronglyPredictable_of_indistinguishable
    {ι' : Type*} [LinearOrder ι'] [OrderBot ι'] [TopologicalSpace ι'] [OrderTopology ι']
    [SecondCountableTopology ι'] [MeasurableSpace ι'] [BorelSpace ι']
    {ℱ : Filtration ι' mΩ} {P : Measure Ω} (hℱ : SatisfiesUsualConditions ℱ P)
    {A B : ι' → Ω → ℝ} (hA : IsStronglyPredictable ℱ A)
    (hB : Measurable (Function.uncurry B)) (hind : ∀ᵐ ω ∂P, ∀ t, B t ω = A t ω) :
    IsStronglyPredictable ℱ B := by
  let N : Set Ω := {ω | ¬ ∀ t, B t ω = A t ω}
  have hPN : P N = 0 := ae_iff.mp hind
  have hN_bot : MeasurableSet[ℱ ⊥] N := hℱ.measurableSet_of_null hPN
  have hprod_le : (inferInstance : MeasurableSpace ι').prod (ℱ ⊥) ≤ ℱ.predictable := by
    refine sup_le (MeasurableSpace.comap_le_iff_le_map.mpr ℱ.measurable_fst_predictable.le_map)
      (MeasurableSpace.comap_le_iff_le_map.mpr fun S hS ↦ ?_)
    have hpre : Prod.snd ⁻¹' S = ({(⊥ : ι')} ×ˢ S) ∪ (Set.Ioi (⊥ : ι') ×ˢ S) := by
      ext ⟨t, ω⟩
      simp only [mem_preimage, mem_union, mem_prod, mem_singleton_iff, mem_Ioi]
      exact ⟨fun h ↦ (bot_le (a := t)).eq_or_lt.imp (fun ht ↦ ⟨ht.symm, h⟩) (fun ht ↦ ⟨ht, h⟩),
        fun h ↦ h.elim And.right And.right⟩
    rw [MeasurableSpace.map_def, hpre]
    exact (measurableSet_predictable_singleton_bot_prod hS).union
      (measurableSet_predictable_Ioi_prod hS)
  let m' : MeasurableSpace (ι' × Ω) :=
    { MeasurableSet' := fun U ↦ MeasurableSet[ℱ.predictable] (U ∩ (Set.univ ×ˢ N))
      measurableSet_empty := by simp
      measurableSet_compl := fun U hU ↦ by
        rw [show Uᶜ ∩ (Set.univ ×ˢ N) = (Set.univ ×ˢ N) \ (U ∩ (Set.univ ×ˢ N)) by
          ext p; simp [and_comm]]
        exact (hprod_le _ (MeasurableSet.univ.prod hN_bot)).diff hU
      measurableSet_iUnion := fun f hf ↦ by rw [Set.iUnion_inter]; exact MeasurableSet.iUnion hf }
  have hle : (inferInstance : MeasurableSpace ι').prod mΩ ≤ m' :=
    sup_le (MeasurableSpace.comap_le_iff_le_map.mpr fun J hJ ↦ by
      change MeasurableSet[ℱ.predictable] ((Prod.fst ⁻¹' J) ∩ (Set.univ ×ˢ N))
      rw [show (Prod.fst ⁻¹' J) ∩ (Set.univ ×ˢ N) = J ×ˢ N by ext ⟨t, ω⟩; simp]
      exact hprod_le _ (hJ.prod hN_bot))
      (MeasurableSpace.comap_le_iff_le_map.mpr fun S _ ↦ by
        change MeasurableSet[ℱ.predictable] ((Prod.snd ⁻¹' S) ∩ (Set.univ ×ˢ N))
        rw [show (Prod.snd ⁻¹' S) ∩ (Set.univ ×ˢ N) = Set.univ ×ˢ (S ∩ N) by ext ⟨t, ω⟩; simp]
        exact hprod_le _ (MeasurableSet.univ.prod
          (hℱ.measurableSet_of_null (measure_mono_null Set.inter_subset_right hPN))))
  refine stronglyMeasurable_iff_measurable.mpr fun E hE ↦ ?_
  have hsplit : Function.uncurry B ⁻¹' E =
      ((Function.uncurry A ⁻¹' E) ∩ (Set.univ ×ˢ Nᶜ)) ∪
        ((Function.uncurry B ⁻¹' E) ∩ (Set.univ ×ˢ N)) := by
    ext ⟨t, ω⟩
    simp only [mem_preimage, Function.uncurry_apply_pair, mem_union, mem_inter_iff, mem_prod,
      mem_univ, true_and, mem_compl_iff]
    by_cases hω : ω ∈ N
    · simp [hω]
    · simp [hω, (not_not.mp hω) t]
  rw [hsplit]
  exact ((hA.measurable hE).inter (hprod_le _ (MeasurableSet.univ.prod hN_bot.compl))).union
    (hle _ (hB hE))

private lemma measurable_uncurry_Icc_of_isRightContinuous {B : I → Ω → ℝ}
    (hB_meas : ∀ t, StronglyMeasurable (B t))
    (hB_rc : ∀ ω, _root_.IsRightContinuous (fun t ↦ B t ω)) :
    Measurable (Function.uncurry B) := by
  let sample : ℕ → I → I := fun n t ↦
    ⟨min 1 ((⌈(t : ℝ) * (n + 1 : ℕ)⌉₊ : ℝ) / (n + 1 : ℕ)),
      ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩
  have hm (n : ℕ) : StronglyMeasurable (fun p : I × Ω ↦ B (sample n p.1) p.2) := by
    let idx : ℕ → I := fun k ↦
      ⟨min 1 ((k : ℝ) / (n + 1 : ℕ)), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩
    have hs : StronglyMeasurable (Function.uncurry (fun k : ℕ ↦ B (idx k))) :=
      stronglyMeasurable_uncurry_of_countable fun k ↦ hB_meas (idx k)
    have hmap : Measurable (fun p : I × Ω ↦ (⌈(p.1 : ℝ) * (n + 1 : ℕ)⌉₊, p.2)) :=
      ((measurable_subtypeVal.comp measurable_fst).mul_const _).nat_ceil.prodMk measurable_snd
    simpa only [Function.uncurry_def, Function.comp_def, sample, idx] using hs.comp_measurable hmap
  have hlim : ∀ p : I × Ω, Tendsto (fun n ↦ B (sample n p.1) p.2) atTop (𝓝 (B p.1 p.2)) := by
    intro ⟨t, ω⟩
    refine (continuousWithinAt_Ioi_iff_Ici.mp (hB_rc ω t)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_subtype_rng.mpr ?_, .of_forall fun n ↦ ?_⟩)
    · have hceil : Tendsto (fun n : ℕ ↦ (⌈(t : ℝ) * (n + 1 : ℕ)⌉₊ : ℝ) / (n + 1 : ℕ))
          atTop (𝓝 (t : ℝ)) := by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          (tendsto_nat_ceil_mul_div_atTop t.property.1).comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
      have hmin := (tendsto_const_nhds (x := (1 : ℝ))).min hceil
      rwa [min_eq_right t.property.2] at hmin
    · change (t : ℝ) ≤ min 1 ((⌈(t : ℝ) * (n + 1 : ℕ)⌉₊ : ℝ) / (n + 1 : ℕ))
      exact le_min t.property.2 ((le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _))
  exact (stronglyMeasurable_of_tendsto atTop hm (tendsto_pi_nhds.mpr hlim)).measurable

/-- Under the usual conditions on `Set.Icc (0 : ℝ) 1`, a pathwise right-continuous process
indistinguishable from a strongly predictable process is strongly predictable. -/
theorem SatisfiesUsualConditions.isStronglyPredictable_of_indist_rightCont
    {ℱ : Filtration I mΩ} {P : Measure Ω} (hℱ : SatisfiesUsualConditions ℱ P)
    {A B : I → Ω → ℝ} (hA : IsStronglyPredictable ℱ A)
    (hB_rc : ∀ ω, _root_.IsRightContinuous (fun t ↦ B t ω))
    (hind : ∀ᵐ ω ∂P, ∀ t, B t ω = A t ω) :
    IsStronglyPredictable ℱ B :=
  hℱ.isStronglyPredictable_of_indistinguishable hA
    (measurable_uncurry_Icc_of_isRightContinuous (fun t ↦
      (hℱ.stronglyMeasurable_of_ae_eq (hA.stronglyAdapted t)
        (hind.mono fun _ hω ↦ hω t)).mono (ℱ.le t)) hB_rc) hind

/-- Under the usual conditions on `Set.Icc (0 : ℝ) 1`, a pathwise left-continuous process
indistinguishable from a strongly predictable process is strongly predictable. -/
theorem SatisfiesUsualConditions.isStronglyPredictable_of_indist_leftCont
    {ℱ : Filtration I mΩ} {P : Measure Ω} (hℱ : SatisfiesUsualConditions ℱ P)
    {A B : I → Ω → ℝ} (hA : IsStronglyPredictable ℱ A)
    (hB_lc : ∀ ω, _root_.IsLeftContinuous (fun t ↦ B t ω))
    (hind : ∀ᵐ ω ∂P, ∀ t, B t ω = A t ω) :
    IsStronglyPredictable ℱ B := by
  let B' : I → Ω → ℝ := fun t ω ↦ B (unitInterval.symm t) ω
  have hB'_rc : ∀ ω, _root_.IsRightContinuous (fun t ↦ B' t ω) := fun ω t ↦
    (hB_lc ω (unitInterval.symm t)).comp unitInterval.continuous_symm.continuousWithinAt
      fun s hs ↦ by
        change (1 : ℝ) - (s : ℝ) < 1 - (t : ℝ)
        linarith [Subtype.coe_lt_coe.mpr hs]
  have hB'_meas : Measurable (Function.uncurry B') :=
    measurable_uncurry_Icc_of_isRightContinuous (fun t ↦
      (hℱ.stronglyMeasurable_of_ae_eq (hA.stronglyAdapted (unitInterval.symm t))
        (hind.mono fun _ hω ↦ hω (unitInterval.symm t))).mono (ℱ.le _)) hB'_rc
  have hB_joint : Measurable (Function.uncurry B) := by
    have hsymm : Measurable (fun p : I × Ω ↦ (unitInterval.symm p.1, p.2)) :=
      (unitInterval.continuous_symm.measurable.comp measurable_fst).prodMk measurable_snd
    simpa [Function.comp_def, Function.uncurry_def, B'] using hB'_meas.comp hsymm
  exact hℱ.isStronglyPredictable_of_indistinguishable hA hB_joint hind

private theorem exists_nontrivial_satisfiesUsualConditions :
    ∃ (mΩ : MeasurableSpace Bool) (P : @Measure Bool mΩ) (ℱ : Filtration ι mΩ),
      @IsProbabilityMeasure Bool mΩ P ∧ SatisfiesUsualConditions ℱ P :=
  ⟨⊤, @Measure.dirac Bool ⊤ true, Filtration.const ι (⊤ : MeasurableSpace Bool) le_rfl,
    @Measure.dirac.isProbabilityMeasure Bool ⊤ true, ⟨⟨fun _ _ _ ↦ trivial⟩, fun _ _ ↦ trivial⟩⟩

private theorem exists_nontrivial_not_satisfiesUsualConditions :
    ∃ (mΩ : MeasurableSpace Bool) (P : @Measure Bool mΩ) (ℱ : Filtration ι mΩ),
      @IsProbabilityMeasure Bool mΩ P ∧ ¬ SatisfiesUsualConditions ℱ P := by
  let mB : MeasurableSpace Bool := ⊤
  refine ⟨mB, Measure.dirac true, Filtration.const ι (⊥ : MeasurableSpace Bool) bot_le,
    Measure.dirac.isProbabilityMeasure, fun h ↦ ?_⟩
  have hnull : (Measure.dirac true : Measure Bool) ({false} : Set Bool) = 0 := by
    rw [Measure.dirac_apply' true (show MeasurableSet ({false} : Set Bool) from trivial)]; simp
  rcases MeasurableSpace.measurableSet_bot_iff.mp (h.measurableSet_of_null hnull) with h1 | h2
  · exact (Set.singleton_nonempty false).ne_empty h1
  · exact Bool.noConfusion (Set.mem_singleton_iff.mp (h2.symm ▸ Set.mem_univ true))

end UsualConditions

end PaperLib.MeasureTheory.Filtration

namespace PaperLib.ProbabilityTheory

open PaperLib.MeasureTheory.Filtration

/-! ### Doob's Càdlàg Modification Theorem on `[0, 1]` -/

section CadlagModification

private def ratIcc : Set I := {t : I | ∃ q : ℚ, (q : ℝ) = (t : ℝ)}

private lemma countable_ratIcc : ratIcc.Countable :=
  ((Set.countable_range _).preimage Subtype.val_injective).mono fun _ h ↦ h

private lemma exists_ratIcc_btwn {s t : I} (hst : s < t) : ∃ q ∈ ratIcc, s < q ∧ q < t := by
  obtain ⟨r, hsr, hrt⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hst)
  exact ⟨⟨r, s.property.1.trans hsr.le, hrt.le.trans t.property.2⟩, ⟨r, rfl⟩,
    Subtype.coe_lt_coe.mp hsr, Subtype.coe_lt_coe.mp hrt⟩

private lemma nhdsWithin_ratIcc_Ioi_neBot {t : I} (ht : t < 1) :
    (𝓝[ratIcc ∩ Set.Ioi t] t).NeBot := by
  rw [nhdsWithin_neBot]
  intro U hU
  obtain ⟨u, htu, huU⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ht).mp (nhdsWithin_le_nhds hU)
  obtain ⟨q, hq, htq, hqu⟩ := exists_ratIcc_btwn htu
  exact ⟨q, huU ⟨htq, hqu⟩, hq, htq⟩

private lemma measure_iInter_eq_zero_of_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℕ → Set Ω} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hB : ∀ k : ℕ, 1 ≤ k → (k : ℝ≥0∞) * P (B k) ≤ C) : P (⋂ k : ℕ, B k) = 0 := by
  refine le_antisymm ?_ zero_le
  have hlim : Tendsto (fun k : ℕ ↦ C / (k : ℝ≥0∞)) atTop (𝓝 0) := by
    simpa [ENNReal.div_top] using
      ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top (Or.inr hC)
  refine ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  refine (measure_mono (iInter_subset B k)).trans ?_
  have hk0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hk0) (Or.inl (ENNReal.natCast_ne_top k)), mul_comm]
  exact hB k hk

private def HasUpcrossings (φ : I → ℝ) (S : Set I) (a b : ℝ) (k : ℕ) : Prop :=
  ∃ u v : ℕ → I, (∀ i < k, u i ∈ S ∧ v i ∈ S) ∧ (∀ i < k, u i < v i) ∧
    (∀ i, i + 1 < k → v i < u (i + 1)) ∧ (∀ i < k, φ (u i) ≤ a ∧ b ≤ φ (v i))

private lemma le_upcrossings_of_hasUpcrossings {Ω : Type*} (X : I → Ω → ℝ)
    {F : Finset I} (hF : F.Nonempty) {a b : ℝ} (hab : a < b) {k : ℕ} {ω : Ω}
    (hup : HasUpcrossings (fun t ↦ X t ω) (F : Set I) a b k) :
    (k : ℝ≥0∞) ≤
      let m := F.card - 1
      let e := F.orderEmbOfFin (Nat.sub_add_cancel hF.card_pos).symm
      upcrossings a b (fun j ↦ X (e ⟨min j m, by omega⟩)) ω := by
  classical
  dsimp only
  set m := F.card - 1
  have hcard : F.card = m + 1 := (Nat.sub_add_cancel hF.card_pos).symm
  let e := F.orderEmbOfFin hcard
  let g : ℕ → Ω → ℝ := fun j ↦ X (e ⟨min j m, by omega⟩)
  obtain ⟨u, v, hmem, huv, hsep, hval⟩ := hup
  have hidx (t : I) (ht : t ∈ F) : ∃ i : Fin (m + 1), e i = t := by
    have : t ∈ Set.range e := by rw [Finset.range_orderEmbOfFin F hcard]; exact ht
    exact this
  let p : ℕ → Fin (m + 1) := fun i ↦ if h : i < k then (hidx (u i) (hmem i h).1).choose else 0
  let q : ℕ → Fin (m + 1) := fun i ↦ if h : i < k then (hidx (v i) (hmem i h).2).choose else 0
  have hp (i : ℕ) (hi : i < k) : e (p i) = u i := by
    simp only [p, dite_eq_left hi]; exact (hidx (u i) (hmem i hi).1).choose_spec
  have hq (i : ℕ) (hi : i < k) : e (q i) = v i := by
    simp only [q, dite_eq_left hi]; exact (hidx (v i) (hmem i hi).2).choose_spec
  have hge (j : Fin (m + 1)) : g j ω = X (e j) ω := by
    dsimp only [g]
    rw [show (⟨min (j : ℕ) m, by omega⟩ : Fin (m + 1)) = j from
      Fin.ext (min_eq_left (Nat.lt_succ_iff.mp j.isLt))]
  let N := m + 1
  have huc : ∀ j, j ≤ k → 0 < j → upperCrossingTime a b g N j ω ≤ (q (j - 1) : ℕ) := by
    intro j
    induction j with
    | zero => intro _ hpos; exact absurd hpos (lt_irrefl 0)
    | succ r ih =>
      intro hr _
      have hprev : upperCrossingTime a b g N r ω ≤ (p r : ℕ) := by
        cases r with
        | zero => simp [upperCrossingTime_zero]
        | succ s =>
          have hqp : (q s : ℕ) < (p (s + 1) : ℕ) :=
            e.lt_iff_lt.mp (by rw [hq s (by omega), hp (s + 1) hr]; exact hsep s hr)
          exact (ih (by omega) (Nat.succ_pos s)).trans hqp.le
      have hpq : (p r : ℕ) < (q r : ℕ) :=
        e.lt_iff_lt.mp (by rw [hp r hr, hq r hr]; exact huv r hr)
      have hlct : lowerCrossingTime a b g N r ω ≤ (p r : ℕ) := by
        rw [lowerCrossingTime]
        exact Function.hittingBtwn_le_of_mem' hprev (p r).isLt.le
          (by rw [hge, hp r hr]; exact (hval r hr).1)
      rw [upperCrossingTime_succ_eq]
      simp only [Nat.add_sub_cancel]
      exact Function.hittingBtwn_le_of_mem' (hlct.trans hpq.le) (q r).isLt.le
        (by rw [hge, hq r hr]; exact (hval r hr).2)
  cases k with
  | zero => simp
  | succ k' =>
    have hlt : upperCrossingTime a b g N (k' + 1) ω < N :=
      (huc (k' + 1) le_rfl (Nat.succ_pos k')).trans_lt (q k').isLt
    exact (Nat.cast_le.mpr (le_csSup (upperCrossingTime_lt_bddAbove hab) hlt)).trans
      (le_iSup (fun n ↦ (upcrossingsBefore a b g n ω : ℝ≥0∞)) N)

private lemma ae_bdd_on_ratIcc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration I mΩ} {ξ : Ω → ℝ} :
    ∀ᵐ ω ∂P, ∃ K : ℝ, ∀ t ∈ ratIcc, |P[ξ | ℱ t] ω| ≤ K := by
  let X : I → Ω → ℝ := fun t ↦ P[ξ | ℱ t]
  have hsub : Submartingale (fun t ω ↦ |X t ω|) ℱ P := by
    simpa only [Real.norm_eq_abs] using (martingale_condExp ξ ℱ P).submartingale_norm
  let B : ℕ → Set Ω := fun k ↦ {ω | ∃ t ∈ ratIcc, (k : ℝ) ≤ |X t ω|}
  have hInter : P (⋂ k : ℕ, B k) = 0 :=
    measure_iInter_eq_zero_of_mul_le ENNReal.ofReal_ne_top fun k _ ↦
      (hsub.mul_measure_exists_mem_le_le_setIntegral_of_countable
        (fun _ _ ↦ abs_nonneg _) (k : ℝ≥0) countable_ratIcc (fun t _ ↦ unitInterval.le_one t)).trans
        (ENNReal.ofReal_le_ofReal
          (setIntegral_le_integral (hsub.integrable 1) (.of_forall fun _ ↦ abs_nonneg _)))
  filter_upwards [compl_mem_ae_iff.mpr hInter] with ω hω
  simp only [mem_compl_iff, mem_iInter, not_forall] at hω
  obtain ⟨k, hk⟩ := hω
  exact ⟨k, fun t ht ↦ le_of_not_ge fun hle ↦ hk ⟨t, ht, hle⟩⟩

private lemma ae_finite_upcrossings_on_ratIcc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration I mΩ} {ξ : Ω → ℝ}
    (hξ : Integrable ξ P) (a b : ℚ) (hab : a < b) :
    ∀ᵐ ω ∂P, ∃ k : ℕ, ¬ HasUpcrossings (fun t ↦ P[ξ | ℱ t] ω) ratIcc a b k := by
  classical
  let X : I → Ω → ℝ := fun t ↦ P[ξ | ℱ t]
  have habR : (a : ℝ) < (b : ℝ) := Rat.cast_lt.mpr hab
  obtain ⟨enum, henum⟩ := countable_ratIcc.exists_eq_range ⟨0, ⟨0, by simp⟩⟩
  let F : ℕ → Finset I := fun n ↦ (Finset.range (n + 1)).image enum
  have hF_ne (n : ℕ) : (F n).Nonempty := ⟨enum 0, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
  have hF_mono : Monotone F := fun _ _ hij ↦
    Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hij 1))
  have hF_sub (n : ℕ) : (F n : Set I) ⊆ ratIcc := fun t ht ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht; rw [henum]; exact ⟨j, rfl⟩
  let C : ℝ≥0∞ := (eLpNorm ξ 1 P + ‖(a : ℝ)‖ₑ * P Set.univ) / ENNReal.ofReal ((b : ℝ) - (a : ℝ))
  have hC_ne_top : C ≠ ⊤ := ENNReal.div_ne_top
    (ENNReal.add_ne_top.mpr ⟨(memLp_one_iff_integrable.mpr hξ).eLpNorm_lt_top.ne,
      ENNReal.mul_ne_top eNorm_lt_top.ne (measure_ne_top P Set.univ)⟩)
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr habR)).ne'
  let A : ℕ → ℕ → Set Ω := fun k n ↦ {ω | HasUpcrossings (fun t ↦ X t ω) (F n : Set I) a b k}
  have hAn_bound (k n : ℕ) : (k : ℝ≥0∞) * P (A k n) ≤ C := by
    set m := (F n).card - 1
    let e := (F n).orderEmbOfFin (Nat.sub_add_cancel (hF_ne n).card_pos).symm
    let τ : ℕ → I := fun j ↦ e ⟨min j m, by omega⟩
    let 𝒢 : Filtration ℕ mΩ :=
      ⟨fun j ↦ ℱ (τ j), fun _ _ hij ↦ ℱ.mono (e.monotone (Fin.mk_le_mk.2 (min_le_min_right _ hij))),
        fun _ ↦ ℱ.le _⟩
    let g : ℕ → Ω → ℝ := fun j ↦ X (τ j)
    have hg : Martingale g 𝒢 P := martingale_condExp ξ 𝒢 P
    have hU_int : ∫⁻ ω, upcrossings (a : ℝ) (b : ℝ) g ω ∂P ≤ C := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (sub_pos.mpr habR)).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact (hg.submartingale.mul_lintegral_upcrossings_le_lintegral_pos_part (a : ℝ) (b : ℝ)).trans
        (iSup_le fun _ ↦ TauCeti.MeasureTheory.lintegral_ofReal_posPart_condExp_sub_le ξ (a : ℝ))
    have hsubA : A k n ⊆ {ω | (k : ℝ≥0∞) ≤ upcrossings (a : ℝ) (b : ℝ) g ω} :=
      fun ω hω ↦ le_upcrossings_of_hasUpcrossings X (hF_ne n) habR hω
    calc (k : ℝ≥0∞) * P (A k n)
        ≤ (k : ℝ≥0∞) * P {ω | (k : ℝ≥0∞) ≤ upcrossings (a : ℝ) (b : ℝ) g ω} := by gcongr
      _ ≤ ∫⁻ ω, upcrossings (a : ℝ) (b : ℝ) g ω ∂P :=
          mul_meas_ge_le_lintegral₀ (hg.stronglyAdapted.measurable_upcrossings habR).aemeasurable _
      _ ≤ C := hU_int
  let B : ℕ → Set Ω := fun k ↦ {ω | HasUpcrossings (fun t ↦ X t ω) ratIcc a b k}
  have hB_eq (k : ℕ) : B k = ⋃ n, A k n := by
    ext ω; simp only [B, A, mem_ofPred_eq, mem_iUnion]
    refine ⟨fun ⟨u, v, hmem, huv, hsep, hval⟩ ↦ ?_,
      fun ⟨n, u, v, hmem, huv, hsep, hval⟩ ↦
        ⟨u, v, fun i hi ↦ ⟨hF_sub n (hmem i hi).1, hF_sub n (hmem i hi).2⟩, huv, hsep, hval⟩⟩
    have hex (t : I) (ht : t ∈ ratIcc) : ∃ n, t ∈ F n := by
      rw [henum] at ht; obtain ⟨j, rfl⟩ := ht
      exact ⟨j, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), rfl⟩⟩
    let nu : ℕ → ℕ := fun i ↦ if h : i < k then (hex (u i) (hmem i h).1).choose else 0
    let nv : ℕ → ℕ := fun i ↦ if h : i < k then (hex (v i) (hmem i h).2).choose else 0
    let M := ((Finset.range k).sup nu) ⊔ ((Finset.range k).sup nv)
    refine ⟨M, u, v, fun i hi ↦ ⟨?_, ?_⟩, huv, hsep, hval⟩
    · exact hF_mono ((Finset.le_sup (Finset.mem_range.mpr hi)).trans le_sup_left)
        (by simp only [nu, dite_eq_left hi]; exact (hex (u i) (hmem i hi).1).choose_spec)
    · exact hF_mono ((Finset.le_sup (Finset.mem_range.mpr hi)).trans le_sup_right)
        (by simp only [nv, dite_eq_left hi]; exact (hex (v i) (hmem i hi).2).choose_spec)
  have hA_mono (k : ℕ) : Monotone (A k) := fun _ _ hij _ ⟨u, v, hmem, huv, hsep, hval⟩ ↦
    ⟨u, v, fun r hr ↦ ⟨hF_mono hij (hmem r hr).1, hF_mono hij (hmem r hr).2⟩, huv, hsep, hval⟩
  have hInter : P (⋂ k : ℕ, B k) = 0 :=
    measure_iInter_eq_zero_of_mul_le hC_ne_top fun k _ ↦ by
      rw [hB_eq k, (hA_mono k).measure_iUnion, ENNReal.mul_iSup]
      exact iSup_le (hAn_bound k)
  filter_upwards [compl_mem_ae_iff.mpr hInter] with ω hω
  simpa only [B, mem_compl_iff, mem_iInter, mem_ofPred_eq, not_forall] using hω

private lemma exists_rightLim_ratIcc {φ : I → ℝ} {K : ℝ} (hbdd : ∀ t ∈ ratIcc, |φ t| ≤ K)
    (hup : ∀ a b : ℚ, a < b → ∃ k : ℕ, ¬ HasUpcrossings φ ratIcc a b k) {t : I} (ht : t < 1) :
    ∃ L : ℝ, Tendsto φ (𝓝[ratIcc ∩ Set.Ioi t] t) (𝓝 L) := by
  let l := 𝓝[ratIcc ∩ Set.Ioi t] t
  have : l.NeBot := nhdsWithin_ratIcc_Ioi_neBot ht
  have hbdd_above : IsBoundedUnder (· ≤ ·) l φ :=
    ⟨K, eventually_nhdsWithin_of_forall fun s hs ↦ (abs_le.mp (hbdd s hs.1)).2⟩
  have hbdd_below : IsBoundedUnder (· ≥ ·) l φ :=
    ⟨-K, eventually_nhdsWithin_of_forall fun s hs ↦ (abs_le.mp (hbdd s hs.1)).1⟩
  by_cases heq : liminf φ l = limsup φ l
  · exact ⟨liminf φ l, tendsto_of_le_liminf_of_limsup_le le_rfl heq.ge hbdd_above hbdd_below⟩
  · exfalso
    obtain ⟨a, ha₁, ha₂⟩ :=
      exists_rat_btwn (lt_of_le_of_ne (liminf_le_limsup hbdd_above hbdd_below) heq)
    obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn ha₂
    have hfreq_lt : ∃ᶠ s in l, φ s < a :=
      frequently_lt_of_liminf_lt hbdd_above.isCoboundedUnder_ge ha₁
    have hfreq_gt : ∃ᶠ s in l, (b : ℝ) < φ s :=
      frequently_lt_of_lt_limsup hbdd_below.isCoboundedUnder_le hb₂
    have hex_lt (δ : I) (htδ : t < δ) : ∃ s ∈ ratIcc, t < s ∧ s < δ ∧ φ s < a := by
      obtain ⟨s, hφs, ⟨hs_rat, hts⟩, hsδ⟩ := (hfreq_lt.and_eventually
        (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds htδ)))).exists
      exact ⟨s, hs_rat, hts, hsδ, hφs⟩
    have hex_gt (δ : I) (htδ : t < δ) : ∃ s ∈ ratIcc, t < s ∧ s < δ ∧ (b : ℝ) < φ s := by
      obtain ⟨s, hφs, ⟨hs_rat, hts⟩, hsδ⟩ := (hfreq_gt.and_eventually
        (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds htδ)))).exists
      exact ⟨s, hs_rat, hts, hsδ, hφs⟩
    have hbuild : ∀ k : ℕ, ∃ u v : ℕ → I,
        (∀ i < k, u i ∈ ratIcc ∧ v i ∈ ratIcc) ∧ (∀ i < k, t < u i) ∧ (∀ i < k, u i < v i) ∧
        (∀ i, i + 1 < k → v i < u (i + 1)) ∧ (∀ i < k, φ (u i) ≤ a ∧ (b : ℝ) ≤ φ (v i)) := by
      intro k
      induction k with
      | zero => exact ⟨fun _ ↦ 0, fun _ ↦ 0, by simp, by simp, by simp, by simp, by simp⟩
      | succ k ih =>
        obtain ⟨u, v, hmem, htu, huv, hsep, hval⟩ := ih
        let δ : I := if k = 0 then 1 else u 0
        have htδ : t < δ := by
          dsimp only [δ]; split_ifs with hk; exacts [ht, htu 0 (Nat.pos_of_ne_zero hk)]
        obtain ⟨v₀, hv₀_rat, htv₀, hv₀δ, hφv₀⟩ := hex_gt δ htδ
        obtain ⟨u₀, hu₀_rat, htu₀, hu₀v₀, hφu₀⟩ := hex_lt v₀ htv₀
        refine ⟨fun i ↦ if i = 0 then u₀ else u (i - 1),
          fun i ↦ if i = 0 then v₀ else v (i - 1), ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi; cases i with
          | zero => exact ⟨hu₀_rat, hv₀_rat⟩
          | succ j => exact hmem j (Nat.lt_of_succ_lt_succ hi)
        · intro i hi; cases i with
          | zero => exact htu₀
          | succ j => exact htu j (Nat.lt_of_succ_lt_succ hi)
        · intro i hi; cases i with
          | zero => exact hu₀v₀
          | succ j => exact huv j (Nat.lt_of_succ_lt_succ hi)
        · intro i hi; cases i with
          | zero =>
            have hk : k ≠ 0 := by omega
            simpa [δ, hk] using hv₀δ
          | succ j => exact hsep j (Nat.lt_of_succ_lt_succ hi)
        · intro i hi; cases i with
          | zero => exact ⟨hφu₀.le, hφv₀.le⟩
          | succ j => exact hval j (Nat.lt_of_succ_lt_succ hi)
    obtain ⟨k, hk⟩ := hup a b (Rat.cast_lt.mp hb₁)
    obtain ⟨u, v, hmem, _, huv, hsep, hval⟩ := hbuild k
    exact hk ⟨u, v, hmem, huv, hsep, hval⟩

private lemma exists_leftLim_ratIcc {φ : I → ℝ} {K : ℝ} (hbdd : ∀ t ∈ ratIcc, |φ t| ≤ K)
    (hup : ∀ a b : ℚ, a < b → ∃ k : ℕ, ¬ HasUpcrossings φ ratIcc a b k) {t : I} (ht : 0 < t) :
    ∃ L : ℝ, Tendsto φ (𝓝[ratIcc ∩ Set.Iio t] t) (𝓝 L) := by
  let ψ : I → ℝ := fun s ↦ -φ (unitInterval.symm s)
  have hsymm_rat : ∀ s ∈ ratIcc, unitInterval.symm s ∈ ratIcc := by
    rintro s ⟨q, hq⟩; exact ⟨1 - q, by simp [unitInterval.coe_symm_eq, hq]⟩
  have hψ_bdd : ∀ s ∈ ratIcc, |ψ s| ≤ K := fun s hs ↦ by
    simpa [ψ, abs_neg] using hbdd (unitInterval.symm s) (hsymm_rat s hs)
  have hψ_up : ∀ a b : ℚ, a < b → ∃ k : ℕ, ¬ HasUpcrossings ψ ratIcc a b k := by
    intro a b hab
    obtain ⟨k, hk⟩ := hup (-b) (-a) (neg_lt_neg hab)
    refine ⟨k, fun ⟨u, v, hmem, huv, hsep, hval⟩ ↦ hk
      ⟨fun i ↦ unitInterval.symm (v (k - 1 - i)), fun i ↦ unitInterval.symm (u (k - 1 - i)),
        fun i hi ↦ ⟨hsymm_rat _ (hmem _ (by omega)).2, hsymm_rat _ (hmem _ (by omega)).1⟩,
        fun i hi ↦ by
          change (1 : ℝ) - (v (k - 1 - i) : ℝ) < 1 - (u (k - 1 - i) : ℝ)
          linarith [Subtype.coe_lt_coe.mpr (huv (k - 1 - i) (by omega))],
        fun i hi ↦ by
          change (1 : ℝ) - (u (k - 1 - i) : ℝ) < 1 - (v (k - 1 - (i + 1)) : ℝ)
          have hlt := hsep (k - 1 - (i + 1)) (by omega)
          rw [show k - 1 - (i + 1) + 1 = k - 1 - i by omega] at hlt
          linarith [Subtype.coe_lt_coe.mpr hlt],
        fun i hi ↦ by
          have hv := hval (k - 1 - i) (by omega); push_cast
          exact ⟨by linarith [hv.2], by linarith [hv.1]⟩⟩⟩
  have ht' : unitInterval.symm t < 1 := by
    change (1 : ℝ) - (t : ℝ) < 1
    linarith [unitInterval.coe_pos.mpr ht]
  obtain ⟨L, hL⟩ := exists_rightLim_ratIcc hψ_bdd hψ_up ht'
  refine ⟨-L, ?_⟩
  have hmaps : Tendsto unitInterval.symm (𝓝[ratIcc ∩ Set.Iio t] t)
      (𝓝[ratIcc ∩ Set.Ioi (unitInterval.symm t)] (unitInterval.symm t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨unitInterval.continuous_symm.continuousWithinAt,
      eventually_nhdsWithin_of_forall fun s hs ↦ ⟨hsymm_rat s hs.1, by
        change (1 : ℝ) - (t : ℝ) < 1 - (s : ℝ); linarith [Subtype.coe_lt_coe.mpr hs.2]⟩⟩
  simpa [ψ, Function.comp_def] using (hL.comp hmaps).neg

private noncomputable def cadlagReg (φ : I → ℝ) (t : I) : ℝ :=
  if t < 1 then limUnder (𝓝[ratIcc ∩ Set.Ioi t] t) φ else φ 1

private lemma tendsto_cadlagReg_right {φ : I → ℝ} {K : ℝ} (hbdd : ∀ t ∈ ratIcc, |φ t| ≤ K)
    (hup : ∀ a b : ℚ, a < b → ∃ k : ℕ, ¬ HasUpcrossings φ ratIcc a b k) {t : I} (ht : t < 1) :
    Tendsto φ (𝓝[ratIcc ∩ Set.Ioi t] t) (𝓝 (cadlagReg φ t)) := by
  obtain ⟨L, hL⟩ := exists_rightLim_ratIcc hbdd hup ht
  have : (𝓝[ratIcc ∩ Set.Ioi t] t).NeBot := nhdsWithin_ratIcc_Ioi_neBot ht
  simpa [cadlagReg, ht, hL.limUnder_eq] using hL

private lemma isCadlag_cadlagReg {φ : I → ℝ} {K : ℝ} (hbdd : ∀ t ∈ ratIcc, |φ t| ≤ K)
    (hup : ∀ a b : ℚ, a < b → ∃ k : ℕ, ¬ HasUpcrossings φ ratIcc a b k) :
    IsCadlag (cadlagReg φ) := by
  have hdist_le {s u : I} {L ε : ℝ} (hsu : s < u)
      (h : ∀ q ∈ ratIcc, s < q → q < u → dist (φ q) L ≤ ε) :
      dist (cadlagReg φ s) L ≤ ε := by
    have hs1 : s < 1 := hsu.trans_le (unitInterval.le_one u)
    have : (𝓝[ratIcc ∩ Set.Ioi s] s).NeBot := nhdsWithin_ratIcc_Ioi_neBot hs1
    refine le_of_tendsto ((tendsto_cadlagReg_right hbdd hup hs1).dist tendsto_const_nhds) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hsu)] with q hq hqu
    exact h q hq.1 hq.2 hqu
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · by_cases ht : t < 1
    · rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, htδ, hδ⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ht).mp
        (nhdsWithin_le_nhds (eventually_nhdsWithin_iff.mp
          (Metric.tendsto_nhds.mp (tendsto_cadlagReg_right hbdd hup ht) (ε / 2) (half_pos hε))))
      filter_upwards [Ioo_mem_nhdsGT htδ] with s hs
      have hle := hdist_le hs.2 fun q hq hsq hqδ ↦
        (hδ ⟨hs.1.trans hsq, hqδ⟩ ⟨hq, hs.1.trans hsq⟩).le
      linarith
    · have ht1 : t = 1 := le_antisymm (unitInterval.le_one t) (le_of_not_gt ht)
      have hempty : Set.Ioi t = ∅ := by
        ext s; simp only [mem_Ioi, mem_empty_iff_false, iff_false, not_lt, ht1]
        exact unitInterval.le_one s
      simp [ContinuousWithinAt, hempty]
  · by_cases ht : 0 < t
    · obtain ⟨L, hL⟩ := exists_leftLim_ratIcc hbdd hup ht
      refine ⟨L, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδt, hδ⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht).mp
        (nhdsWithin_le_nhds (eventually_nhdsWithin_iff.mp
          (Metric.tendsto_nhds.mp hL (ε / 2) (half_pos hε))))
      filter_upwards [Ioo_mem_nhdsLT hδt] with s hs
      have hle := hdist_le hs.2 fun q hq hsq hqt ↦ (hδ ⟨hs.1.trans hsq, hqt⟩ ⟨hq, hqt⟩).le
      linarith
    · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) unitInterval.nonneg'
      have hempty : Set.Iio t = ∅ := by
        ext s; simp only [mem_Iio, mem_empty_iff_false, iff_false, not_lt, ht0]
        exact unitInterval.nonneg'
      exact ⟨0, by simp [hempty]⟩

private lemma martingale_of_ae_eq_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration I mΩ} (hℱ : SatisfiesUsualConditions ℱ P)
    {ξ : Ω → ℝ} {M : I → Ω → ℝ} (hM_ae : ∀ t, M t =ᵐ[P] P[ξ | ℱ t]) : Martingale M ℱ P :=
  ⟨fun t ↦ hℱ.stronglyMeasurable_of_ae_eq stronglyMeasurable_condExp (hM_ae t),
    fun {s t} hst ↦ (condExp_congr_ae (hM_ae t)).trans
      ((condExp_condExp_of_le (ℱ.mono hst) (ℱ.le t)).trans (hM_ae s).symm)⟩

/-- **Doob's càdlàg modification theorem on `[0, 1]`**: under the usual conditions, every closed
martingale `t ↦ P[ξ | ℱ t]` with `Integrable ξ P` admits a càdlàg modification that is a
martingale with respect to `(ℱ, P)`. -/
theorem exists_cadlag_martingale_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration I mΩ}
    (hℱ : SatisfiesUsualConditions ℱ P) {ξ : Ω → ℝ} (hξ : Integrable ξ P) :
    ∃ M : I → Ω → ℝ, Martingale M ℱ P ∧ (∀ ω, IsCadlag (fun t ↦ M t ω)) ∧
      (∀ t, M t =ᵐ[P] P[ξ | ℱ t]) := by
  classical
  have : ℱ.IsRightContinuous := hℱ.isRightContinuous
  let X : I → Ω → ℝ := fun t ↦ P[ξ | ℱ t]
  have hup_all : ∀ᵐ ω ∂P, ∀ p : {p : ℚ × ℚ // p.1 < p.2},
      ∃ k : ℕ, ¬ HasUpcrossings (fun t ↦ X t ω) ratIcc p.val.1 p.val.2 k :=
    ae_all_iff.mpr fun p ↦ ae_finite_upcrossings_on_ratIcc hξ p.val.1 p.val.2 p.property
  have hgood : ∀ᵐ ω ∂P, (∃ K : ℝ, ∀ t ∈ ratIcc, |X t ω| ≤ K) ∧
      (∀ a b : ℚ, a < b → ∃ k : ℕ, ¬ HasUpcrossings (fun t ↦ X t ω) ratIcc a b k) := by
    filter_upwards [ae_bdd_on_ratIcc (ℱ := ℱ) (P := P) (ξ := ξ), hup_all] with ω hbdd hup
    exact ⟨hbdd, fun a b hab ↦ hup ⟨(a, b), hab⟩⟩
  let Ω₀ : Set Ω := {ω | (∃ K : ℝ, ∀ t ∈ ratIcc, |X t ω| ≤ K) ∧
      (∀ a b : ℚ, a < b → ∃ k : ℕ, ¬ HasUpcrossings (fun t ↦ X t ω) ratIcc a b k)}
  let M : I → Ω → ℝ := fun t ω ↦ if ω ∈ Ω₀ then cadlagReg (fun s ↦ X s ω) t else 0
  have hM_cad : ∀ ω, IsCadlag (fun t ↦ M t ω) := fun ω ↦ by
    by_cases hω : ω ∈ Ω₀
    · simpa [M, hω] using isCadlag_cadlagReg hω.1.choose_spec hω.2
    · simp [M, hω]
  have hM_ae : ∀ t : I, M t =ᵐ[P] P[ξ | ℱ t] := by
    intro t
    by_cases ht : t < 1
    · have hpick (n : ℕ) : ∃ q ∈ ratIcc, t < q ∧ (q : ℝ) < (t : ℝ) + 1 / (n + 1 : ℝ) := by
        let δ : ℝ := min 1 ((t : ℝ) + 1 / (n + 1 : ℝ))
        have htδ : (t : ℝ) < δ :=
          lt_min (unitInterval.coe_lt_one.mpr ht) (lt_add_of_pos_right _ (by positivity))
        obtain ⟨r, htr, hrδ⟩ := exists_rat_btwn htδ
        exact ⟨⟨r, t.property.1.trans htr.le, hrδ.le.trans (min_le_left _ _)⟩, ⟨r, rfl⟩,
          Subtype.coe_lt_coe.mp htr, hrδ.trans_le (min_le_right _ _)⟩
      choose q hq_rat htq hq_ub using hpick
      let seq : ℕ → I := fun n ↦ (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one q
      have hseq_rat (n : ℕ) : seq n ∈ ratIcc := by
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one q
        rw [show seq n = q j from hj]; exact hq_rat j
      have hseq_gt (n : ℕ) : t < seq n :=
        (Finset.lt_inf'_iff Finset.nonempty_range_add_one).mpr fun j _ ↦ htq j
      have hseq_anti : Antitone seq := fun _ _ hij ↦
        Finset.inf'_mono q (Finset.range_mono (Nat.add_le_add_right hij 1))
          Finset.nonempty_range_add_one
      have hseq_lim : Tendsto seq atTop (𝓝 t) :=
        tendsto_subtype_rng.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
          tendsto_const_nhds (by simpa only [add_zero] using
            (tendsto_const_nhds (x := (t : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat)
          (fun n ↦ (Subtype.coe_lt_coe.mpr (hseq_gt n)).le)
          (fun n ↦ (Subtype.coe_le_coe.mpr
            (Finset.inf'_le q (Finset.mem_range.mpr (Nat.lt_succ_self n)))).trans (hq_ub n).le))
      have hiInf_eq : (⨅ n, ℱ (seq n)) = ℱ t := by
        refine le_antisymm ?_ (le_iInf fun n ↦ ℱ.mono (hseq_gt n).le)
        nth_rw 2 [← Filtration.IsRightContinuous.eq (𝓕 := ℱ)]
        rw [ℱ.rightCont_eq_of_not_isMax (not_isMax_of_lt ht)]
        refine le_iInf₂ fun u hu ↦ ?_
        obtain ⟨n, hn⟩ := (hseq_lim.eventually (Iio_mem_nhds hu)).exists
        exact (iInf_le (fun m ↦ ℱ (seq m)) n).trans (ℱ.mono hn.le)
      have hlevy := tendsto_ae_condExp_iInf (μ := P)
        (fun _ _ hij ↦ ℱ.mono (hseq_anti hij)) (ℱ.le _) ξ
      rw [hiInf_eq] at hlevy
      have hseq_within : Tendsto seq atTop (𝓝[ratIcc ∩ Set.Ioi t] t) :=
        tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, .of_forall fun n ↦ ⟨hseq_rat n, hseq_gt n⟩⟩
      filter_upwards [hgood, hlevy] with ω hω hlim_ce
      have hlim_reg : Tendsto (fun n ↦ X (seq n) ω) atTop (𝓝 (M t ω)) := by
        have hMt : M t ω = cadlagReg (fun s ↦ X s ω) t := ite_eq_left hω
        rw [hMt]
        exact (tendsto_cadlagReg_right hω.1.choose_spec hω.2 ht).comp hseq_within
      exact tendsto_nhds_unique hlim_reg hlim_ce
    · have ht1 : t = 1 := le_antisymm (unitInterval.le_one t) (le_of_not_gt ht)
      filter_upwards [hgood] with ω hω
      have hMt : M t ω = cadlagReg (fun s ↦ X s ω) t := ite_eq_left hω
      rw [hMt, ht1, cadlagReg, ite_eq_right (lt_irrefl (1 : I))]
  exact ⟨M, martingale_of_ae_eq_condExp hℱ hM_ae, hM_cad, hM_ae⟩

/-- **Bounded Doob càdlàg modification theorem on `[0, 1]`**: if `|ξ| ≤ C` almost everywhere
with `0 ≤ C`, the càdlàg modification `M` of `t ↦ P[ξ | ℱ t]` can be chosen to satisfy
`|M t ω| ≤ C` everywhere. -/
theorem exists_cadlag_bounded_martingale_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration I mΩ}
    (hℱ : SatisfiesUsualConditions ℱ P) {ξ : Ω → ℝ} (hξ : Integrable ξ P)
    {C : ℝ} (hC : 0 ≤ C) (hξ_bdd : ∀ᵐ ω ∂P, |ξ ω| ≤ C) :
    ∃ M : I → Ω → ℝ, Martingale M ℱ P ∧ (∀ ω, IsCadlag (fun t ↦ M t ω)) ∧
      (∀ t, M t =ᵐ[P] P[ξ | ℱ t]) ∧ (∀ t ω, |M t ω| ≤ C) := by
  obtain ⟨M₀, _, hM₀_cad, hM₀_ae⟩ := exists_cadlag_martingale_condExp hℱ hξ
  let M : I → Ω → ℝ := fun t ω ↦ max (-C) (min C (M₀ t ω))
  have hM_ae : ∀ t : I, M t =ᵐ[P] P[ξ | ℱ t] := by
    intro t
    have h1 : (fun ω ↦ |P[ξ | ℱ t] ω|) ≤ᵐ[P] P[fun ω ↦ |ξ ω| | ℱ t] := by
      simpa only [Real.norm_eq_abs] using norm_condExp_le (μ := P) (m := ℱ t) ξ
    have h2 : P[fun ω ↦ |ξ ω| | ℱ t] ≤ᵐ[P] P[fun _ ↦ C | ℱ t] :=
      condExp_mono hξ.abs (integrable_const C) hξ_bdd
    filter_upwards [hM₀_ae t, h1, h2] with ω hω1 hω2 hω3
    have hle := abs_le.mp (hω2.trans (hω3.trans_eq (congrFun (condExp_const (ℱ.le t) C) ω)))
    change max (-C) (min C (M₀ t ω)) = P[ξ | ℱ t] ω
    rw [hω1, min_eq_right hle.2, max_eq_right hle.1]
  exact ⟨M, martingale_of_ae_eq_condExp hℱ hM_ae,
    fun ω ↦ (hM₀_cad ω).continuous_comp (continuous_const.max (continuous_const.min continuous_id)),
    hM_ae, fun t ω ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩

end CadlagModification

/-! ### Bounded Càdlàg Optional Stopping on `[0, 1]` -/

namespace Martingale

section BoundedOptionalStopping

private noncomputable def dyadicCeilIcc (n : ℕ) (u : I) : I :=
  ⟨(⌈(u : ℝ) * (2 : ℝ) ^ n⌉₊ : ℝ) / (2 : ℝ) ^ n,
    ⟨by positivity, (div_le_one (by positivity)).mpr <| by
      have hceil : ⌈(u : ℝ) * (2 : ℝ) ^ n⌉₊ ≤ 2 ^ n :=
        Nat.ceil_le.mpr (by push_cast; nlinarith [u.property.2, pow_pos (two_pos : (0 : ℝ) < 2) n])
      exact_mod_cast hceil⟩⟩

private lemma le_dyadicCeilIcc (n : ℕ) (u : I) : u ≤ dyadicCeilIcc n u := by
  change (u : ℝ) ≤ (⌈(u : ℝ) * (2 : ℝ) ^ n⌉₊ : ℝ) / (2 : ℝ) ^ n
  exact (le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)

private lemma tendsto_dyadicCeilIcc (u : I) :
    Tendsto (fun n ↦ dyadicCeilIcc n u) atTop (𝓝[≥] u) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_subtype_rng.mpr ?_,
    .of_forall fun n ↦ le_dyadicCeilIcc n u⟩
  have hhi : Tendsto (fun n : ℕ ↦ (u : ℝ) + ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 (u : ℝ)) := by
    simpa [inv_pow] using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
    (fun n ↦ le_dyadicCeilIcc n u) (fun n ↦ ?_)
  change (⌈(u : ℝ) * (2 : ℝ) ^ n⌉₊ : ℝ) / (2 : ℝ) ^ n ≤ (u : ℝ) + ((2 : ℝ) ^ n)⁻¹
  rw [div_le_iff₀ (by positivity), add_mul, inv_mul_cancel₀ (by positivity)]
  exact (Nat.ceil_lt_add_one (mul_nonneg u.property.1 (by positivity))).le

private lemma isStoppingTime_dyadicCeilIcc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration I mΩ} {τ : Ω → I}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop I))) (n : ℕ) :
    IsStoppingTime ℱ (fun ω ↦ (dyadicCeilIcc n (τ ω) : WithTop I)) := by
  intro t
  let t' : I := ⟨(⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n,
    ⟨by positivity, (div_le_one (by positivity)).mpr <| by
      have hfl := Nat.floor_le (mul_nonneg t.property.1 (pow_nonneg (zero_le_two (α := ℝ)) n))
      nlinarith [t.property.2, pow_pos (two_pos : (0 : ℝ) < 2) n]⟩⟩
  have ht' : t' ≤ t := by
    change (⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n ≤ (t : ℝ)
    exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (mul_nonneg t.property.1 (by positivity)))
  have hset : {ω | (dyadicCeilIcc n (τ ω) : WithTop I) ≤ (t : WithTop I)} =
      {ω | (τ ω : WithTop I) ≤ (t' : WithTop I)} := by
    ext ω; simp only [mem_ofPred_eq, WithTop.coe_le_coe]
    change (⌈(τ ω : ℝ) * (2 : ℝ) ^ n⌉₊ : ℝ) / (2 : ℝ) ^ n ≤ (t : ℝ) ↔
      (τ ω : ℝ) ≤ (⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n
    rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity),
      ← Nat.le_floor_iff (mul_nonneg t.property.1 (by positivity)), Nat.ceil_le]
  rw [hset]
  exact ℱ.mono ht' _ (hτ t')

private lemma countable_range_dyadicCeilIcc {Ω : Type*} (τ : Ω → I) (n : ℕ) :
    (Set.range (fun ω ↦ (dyadicCeilIcc n (τ ω) : WithTop I))).Countable := by
  let grid : ℕ → WithTop I := fun k ↦
    ((⟨min 1 ((k : ℝ) / (2 : ℝ) ^ n), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩ :
      I) : WithTop I)
  refine (Set.countable_range grid).mono ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨⌈(τ ω : ℝ) * (2 : ℝ) ^ n⌉₊,
    congrArg WithTop.some (Subtype.ext (min_eq_right (dyadicCeilIcc n (τ ω)).property.2))⟩

private lemma stoppedProcess_dyadicCeilIcc_apply {Ω : Type*} (N : I → Ω → ℝ) (τ : Ω → I)
    (n : ℕ) (t : I) (ω : Ω) :
    stoppedProcess N (fun ω ↦ (dyadicCeilIcc n (τ ω) : WithTop I)) t ω =
      N (min t (dyadicCeilIcc n (τ ω))) ω := by
  rw [stoppedProcess, ← WithTop.coe_min]
  rfl

private lemma tendsto_stoppedProcess_dyadicCeilIcc {Ω : Type*} {N : I → Ω → ℝ}
    (hN_cad : ∀ ω, IsCadlag (fun t ↦ N t ω)) (τ : Ω → I) (t : I) (ω : Ω) :
    Tendsto (fun n ↦ stoppedProcess N (fun ω ↦ (dyadicCeilIcc n (τ ω) : WithTop I)) t ω)
      atTop (𝓝 (N (min t (τ ω)) ω)) := by
  simp_rw [stoppedProcess_dyadicCeilIcc_apply]
  have hsub : Tendsto (fun n ↦ min t (dyadicCeilIcc n (τ ω))) atTop (𝓝[≥] min t (τ ω)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.min
      ((tendsto_dyadicCeilIcc (τ ω)).mono_right nhdsWithin_le_nhds),
      .of_forall fun n ↦ min_le_min_left t (le_dyadicCeilIcc n (τ ω))⟩
  exact (continuousWithinAt_Ioi_iff_Ici.mp
    ((hN_cad ω).isRightContinuous (min t (τ ω)))).tendsto.comp hsub

private lemma isCadlag_stoppedProcess_Icc {f : I → ℝ} (hf : IsCadlag f) (u : I) :
    IsCadlag (fun t : I ↦ f (min t u)) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · by_cases htu : t < u
    · rw [ContinuousWithinAt, min_eq_left htu.le]
      refine (hf.isRightContinuous t).tendsto.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htu)] with s (hs : s < u)
      simp [min_eq_left hs.le]
    · have hut : u ≤ t := le_of_not_gt htu
      rw [ContinuousWithinAt, min_eq_right hut]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      simp [min_eq_right (hut.trans hs.le)]
  · by_cases htu : t ≤ u
    · refine ⟨Function.leftLim f t, (hf.tendsto_nhdsLT_leftLim t).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
      simp [min_eq_left (hs.le.trans htu)]
    · refine ⟨f u, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_not_ge htu))] with s (hs : u < s)
      simp [min_eq_right hs.le]

/-- Left limit of a stopped càdlàg path `t ↦ f (min t u)` on `Set.Icc (0 : ℝ) 1` at `t ∈ (0, 1]`:
it agrees with `Function.leftLim f t` when `t ≤ u`, and equals `f u` when `u < t`. -/
theorem leftLim_stoppedProcess_eq {f : I → ℝ} (hf : IsCadlag f) (u : I) {t : I} (ht : 0 < t) :
    Function.leftLim (fun s : I ↦ f (min s u)) t = if t ≤ u then Function.leftLim f t else f u := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  split_ifs with htu
  · refine leftLim_eq_of_tendsto ((hf.tendsto_nhdsLT_leftLim t).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    simp [min_eq_left (hs.le.trans htu)]
  · refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_not_ge htu))] with s (hs : u < s)
    simp [min_eq_right hs.le]

/-- **Bounded càdlàg optional stopping (conditional expectation form)**: for a bounded càdlàg
martingale `N` on `Set.Icc (0 : ℝ) 1` and a stopping time `τ : Ω → Set.Icc (0 : ℝ) 1`, the
stopped value `N (τ ω) ω` equals `P[N 1 | hτ.measurableSpace]` almost everywhere. -/
theorem stoppedValue_ae_eq_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration I mΩ} {N : I → Ω → ℝ} {C : ℝ}
    (hN : Martingale N ℱ P) (hN_cad : ∀ ω, IsCadlag (fun t ↦ N t ω))
    (hN_bdd : ∀ t ω, |N t ω| ≤ C) {τ : Ω → I}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop I))) :
    stoppedValue N (fun ω ↦ (τ ω : WithTop I)) =ᵐ[P] P[N 1 | hτ.measurableSpace] := by
  let τn : ℕ → Ω → WithTop I := fun n ω ↦ (dyadicCeilIcc n (τ ω) : WithTop I)
  have hτn (n : ℕ) : IsStoppingTime ℱ (τn n) := isStoppingTime_dyadicCeilIcc hτ n
  have hτn_cnt (n : ℕ) : (Set.range (τn n)).Countable := countable_range_dyadicCeilIcc τ n
  have hstop_meas (t : I) : StronglyMeasurable[ℱ t] (fun ω ↦ N (min t (τ ω)) ω) :=
    stronglyMeasurable_of_tendsto atTop
      (fun n ↦ (hN.stoppedProcess_of_countable_range (hτn n) (hτn_cnt n)).stronglyAdapted t)
      (tendsto_pi_nhds.mpr (tendsto_stoppedProcess_dyadicCeilIcc hN_cad τ t))
  have hval_eq1 : stoppedValue N (fun ω ↦ (τ ω : WithTop I)) = fun ω ↦ N (min 1 (τ ω)) ω := by
    ext ω
    have hle : τ ω ≤ (1 : I) := unitInterval.le_one (τ ω)
    rw [stoppedValue, min_eq_right hle]
    rfl
  have hval_meas : StronglyMeasurable[hτ.measurableSpace]
      (stoppedValue N (fun ω ↦ (τ ω : WithTop I))) := by
    refine stronglyMeasurable_iff_measurable.mpr fun U hU ↦ (hτ.measurableSet _).mpr
      ⟨le_iSup (fun t ↦ ℱ t) 1 _ (hval_eq1.symm ▸ (hstop_meas 1).measurable hU), fun t ↦ ?_⟩
    have hEq : (stoppedValue N (fun ω ↦ (τ ω : WithTop I)) ⁻¹' U) ∩
        {ω | (τ ω : WithTop I) ≤ (t : WithTop I)} =
        ((fun ω ↦ N (min t (τ ω)) ω) ⁻¹' U) ∩ {ω | (τ ω : WithTop I) ≤ (t : WithTop I)} := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, WithTop.coe_le_coe, stoppedValue]
      exact and_congr_left fun hle ↦ by simp [min_eq_right hle]
    rw [hEq]
    exact ((hstop_meas t).measurable hU).inter (hτ t)
  have hval_int : Integrable (stoppedValue N (fun ω ↦ (τ ω : WithTop I))) P :=
    Integrable.of_bound (hval_meas.mono hτ.measurableSpace_le).aestronglyMeasurable C
      (.of_forall fun ω ↦ by simpa [stoppedValue, Real.norm_eq_abs] using hN_bdd (τ ω) ω)
  refine ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le (hN.integrable 1)
    (fun _ _ _ ↦ hval_int.integrableOn) (fun G hG _ ↦ ?_) hval_meas.aestronglyMeasurable
  have hle1 (n : ℕ) (ω : Ω) : τn n ω ≤ ((1 : I) : WithTop I) :=
    WithTop.coe_le_coe.mpr (unitInterval.le_one _)
  have hint_n (n : ℕ) : ∫ ω in G, stoppedValue N (τn n) ω ∂P = ∫ ω in G, N 1 ω ∂P := by
    have hce := hN.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hτn n)
      (hle1 n) (hτn_cnt n)
    rw [setIntegral_congr_ae (hτ.measurableSpace_le G hG) (hce.mono fun _ h _ ↦ h),
      setIntegral_condExp (hτn n).measurableSpace_le (hN.integrable 1)
        (hτ.measurableSpace_mono (hτn n)
          (fun ω ↦ WithTop.coe_le_coe.mpr (le_dyadicCeilIcc n (τ ω))) G hG)]
  have hlim : Tendsto (fun n ↦ ∫ ω in G, stoppedValue N (τn n) ω ∂P) atTop
      (𝓝 (∫ ω in G, stoppedValue N (fun ω ↦ (τ ω : WithTop I)) ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ ((hN.integrable_stoppedValue_of_countable_range (hτn n) (hτn_cnt n)
        (hle1 n)).aestronglyMeasurable).restrict)
      (integrable_const C)
      (fun n ↦ .of_forall fun ω ↦ by
        simpa [stoppedValue, τn, Real.norm_eq_abs] using hN_bdd (dyadicCeilIcc n (τ ω)) ω)
      (.of_forall fun ω ↦ by
        simpa [stoppedValue, τn, Function.comp_def] using
          (continuousWithinAt_Ioi_iff_Ici.mp ((hN_cad ω).isRightContinuous (τ ω))).tendsto.comp
            (tendsto_dyadicCeilIcc (τ ω)))
  exact tendsto_nhds_unique hlim (by simpa only [hint_n] using tendsto_const_nhds)

/-- **Bounded càdlàg optional stopping theorem on `[0, 1]`**: for a bounded càdlàg martingale `N`
on `Set.Icc (0 : ℝ) 1` and any stopping time `τ : Ω → Set.Icc (0 : ℝ) 1`, the stopped process is a
bounded càdlàg martingale, and `N (τ ω) ω` shares all `hτ.measurableSpace`-set integrals and
integrable `hτ.measurableSpace`-weighted expectations with `N 1`. -/
theorem stoppedProcess_cadlag_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration I mΩ} {N : I → Ω → ℝ} {C : ℝ}
    (hN : Martingale N ℱ P) (hN_cad : ∀ ω, IsCadlag (fun t ↦ N t ω))
    (hN_bdd : ∀ t ω, |N t ω| ≤ C) {τ : Ω → I}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop I))) :
    Martingale (fun t ω ↦ N (min t (τ ω)) ω) ℱ P ∧
      (∀ ω, IsCadlag (fun t ↦ N (min t (τ ω)) ω)) ∧
      (∀ t ω, |N (min t (τ ω)) ω| ≤ C) ∧
      (∀ G : Set Ω, MeasurableSet[hτ.measurableSpace] G →
        ∫ ω in G, N (τ ω) ω ∂P = ∫ ω in G, N 1 ω ∂P) ∧
      (∀ Z : Ω → ℝ, StronglyMeasurable[hτ.measurableSpace] Z → Integrable Z P →
        ∫ ω, N (τ ω) ω * Z ω ∂P = ∫ ω, N 1 ω * Z ω ∂P) := by
  let τn : ℕ → Ω → WithTop I := fun n ω ↦ (dyadicCeilIcc n (τ ω) : WithTop I)
  have hMn (n : ℕ) : Martingale (stoppedProcess N (τn n)) ℱ P :=
    hN.stoppedProcess_of_countable_range (isStoppingTime_dyadicCeilIcc hτ n)
      (countable_range_dyadicCeilIcc τ n)
  let M : I → Ω → ℝ := fun t ω ↦ N (min t (τ ω)) ω
  have hM_adapt : StronglyAdapted ℱ M := fun t ↦
    stronglyMeasurable_of_tendsto atTop (fun n ↦ (hMn n).stronglyAdapted t)
      (tendsto_pi_nhds.mpr (tendsto_stoppedProcess_dyadicCeilIcc hN_cad τ t))
  have hM_int (t : I) : Integrable (M t) P :=
    Integrable.of_bound ((hM_adapt t).mono (ℱ.le t)).aestronglyMeasurable C
      (.of_forall fun ω ↦ by simpa [M, Real.norm_eq_abs] using hN_bdd (min t (τ ω)) ω)
  have hM_mart : Martingale M ℱ P := by
    refine ⟨hM_adapt, fun {s t} hst ↦
      (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hM_int t)
        (fun _ _ _ ↦ (hM_int s).integrableOn) (fun A hA _ ↦ ?_)
        (hM_adapt s).aestronglyMeasurable).symm⟩
    have hdom (u : I) : Tendsto (fun n ↦ ∫ ω in A, stoppedProcess N (τn n) u ω ∂P) atTop
        (𝓝 (∫ ω in A, M u ω ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ C)
        (fun n ↦ ((hMn n).integrable u).aestronglyMeasurable.restrict) (integrable_const C)
        (fun n ↦ .of_forall fun ω ↦ by
          rw [stoppedProcess_dyadicCeilIcc_apply, Real.norm_eq_abs]
          exact hN_bdd (min u (dyadicCeilIcc n (τ ω))) ω)
        (.of_forall (tendsto_stoppedProcess_dyadicCeilIcc hN_cad τ u))
    exact tendsto_nhds_unique (hdom s)
      (by simpa only [fun n ↦ (hMn n).setIntegral_eq hst hA] using hdom t)
  have hce : (fun ω ↦ N (τ ω) ω) =ᵐ[P] P[N 1 | hτ.measurableSpace] := by
    filter_upwards [stoppedValue_ae_eq_condExp hN hN_cad hN_bdd hτ] with ω hω
    simpa [stoppedValue] using hω
  refine ⟨hM_mart, fun ω ↦ isCadlag_stoppedProcess_Icc (hN_cad ω) (τ ω),
    fun t ω ↦ hN_bdd (min t (τ ω)) ω, fun G hG ↦ ?_, fun Z hZ hZ_int ↦ ?_⟩
  · rw [setIntegral_congr_ae (hτ.measurableSpace_le G hG) (hce.mono fun _ h _ ↦ h),
      setIntegral_condExp hτ.measurableSpace_le (hN.integrable 1) hG]
  · have hNZ_int : Integrable (fun ω ↦ Z ω * N 1 ω) P :=
      (hZ_int.bdd_mul ((hN.integrable 1).aestronglyMeasurable)
        (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hN_bdd 1 ω)).congr
        (.of_forall fun ω ↦ mul_comm _ _)
    have hpull : P[fun ω ↦ Z ω * N 1 ω | hτ.measurableSpace] =ᵐ[P]
        fun ω ↦ Z ω * P[N 1 | hτ.measurableSpace] ω :=
      condExp_mul_of_stronglyMeasurable_left hZ hNZ_int (hN.integrable 1)
    have h1 : ∫ ω, N 1 ω * Z ω ∂P = ∫ ω, P[fun ω ↦ Z ω * N 1 ω | hτ.measurableSpace] ω ∂P := by
      simpa only [mul_comm] using
        (integral_condExp hτ.measurableSpace_le (f := fun ω ↦ Z ω * N 1 ω)).symm
    rw [h1, integral_congr_ae hpull]
    refine integral_congr_ae (hce.mono fun ω hω ↦ ?_)
    dsimp only at hω ⊢
    rw [hω, mul_comm]

end BoundedOptionalStopping

end Martingale

end PaperLib.ProbabilityTheory
