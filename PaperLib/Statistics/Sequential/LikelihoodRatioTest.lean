module

public import PaperLib.Statistics.Sequential.Ville
public import PaperLib.Statistics.Sequential.WaldIdentity

import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import Mathlib.Probability.Independence.InfinitePi

/-!
# Wald's Sequential Probability Ratio Test and Stein's Exponential Termination

This module formalizes Abraham Wald's two-threshold Sequential Probability Ratio Test (SPRT) and
Charles Stein's exponential termination theorem for cumulative i.i.d. random walks:

- **SPRT stopping times and events**: `sprtStoppingTime`,
  `sprtRejectSet`, `sprtAcceptSet`, and `logSprtStoppingTime`, hitting-time and exponential
  bridges, disjointness, finite-horizon partition, and `ℱ_τ`-measurability.
- **Wald's SPRT error bounds**: stopped likelihood-ratio set
  integrals on `ℱ_τ`, `condRNProcess` bridge, universal error chains, linear threshold bounds,
  almost-sure termination identities, and two-sided bounded-overshoot converse bounds.
- **Stein's exponential termination**: geometric
  block tails, finite `ℝ≥0∞` expectation, almost-sure termination, finite moments of all orders
  `p: ℕ`, and an active `[Nontrivial]` witness on `ℕ → Bool`.

## Main declarations

* `sprtStoppingTime`, `sprtRejectSet`, `sprtAcceptSet`, `logSprtStoppingTime`: SPRT stopping times
  and terminal events (`isStoppingTime_sprtStoppingTime`, `measurableSet_sprtRejectSet`,
  `measurableSet_sprtAcceptSet`, `logSprtStoppingTime_eq_sprtStoppingTime`).
* `setIntegral_stoppedValue_eq_measureReal`, `condRNProcess_likelihoodRatio_props`,
  `wald_sprt_reject_bounds`, `wald_sprt_accept_bounds`, `wald_sprt_overshoot_bounds`,
  `wald_sprt_overshoot_bounds_of_forall`: Wald's universal and bounded-overshoot SPRT bounds.
* `exists_block_tail_logSprtStoppingTime`, `lintegral_logSprtStoppingTime_lt_top`,
  `measure_logSprtStoppingTime_lt_top_eq_one`, `integrable_untopA_logSprtStoppingTime_pow`,
  `exists_nontrivial_sprt_and_stein_witness`: Stein's termination and `[Nontrivial]` witness.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Two-threshold SPRT stopping time and terminal decisions -/

section SPRTDefinitions

variable {Ω : Type*}

/-- The **SPRT stopping time** `inf {n ∈ ℕ | L n ω ∉ (A, B)}` in `WithTop ℕ`. -/
noncomputable def sprtStoppingTime (L : ℕ → Ω → ℝ) (A B : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | L n ω ∉ Set.Ioo A B})

/-- Definitional formula for `sprtStoppingTime`. -/
theorem sprtStoppingTime_def (L : ℕ → Ω → ℝ) (A B : ℝ) (ω : Ω) :
    sprtStoppingTime L A B ω = sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n | L n ω ∉ Set.Ioo A B}) := rfl

/-- `sprtStoppingTime L A B` equals `fun ω ↦ Function.hittingAfter (L · ω) (Set.Ioo A B)ᶜ 0`. -/
theorem sprtStoppingTime_eq_hittingAfter (L : ℕ → Ω → ℝ) (A B : ℝ) :
    sprtStoppingTime L A B = fun ω ↦ Function.hittingAfter (L · ω) (Set.Ioo A B)ᶜ 0 := by
  classical
  ext ω; rw [sprtStoppingTime, Function.hittingAfter_def]
  simp only [Nat.zero_le, true_and, mem_compl_iff]
  split_ifs with hex
  · refine le_antisymm (sInf_le ⟨_, Nat.sInf_mem hex, rfl⟩) (le_sInf ?_)
    rintro _ ⟨m, hm, rfl⟩; exact WithTop.coe_le_coe.mpr (Nat.sInf_le hm)
  · have hemp : {n : ℕ | L n ω ∉ Set.Ioo A B} = ∅ :=
      Set.eq_empty_of_forall_notMem fun n hn ↦ hex ⟨n, hn⟩
    rw [hemp, image_empty, sInf_empty]

/-- `sprtStoppingTime L A B ω ≤ n` iff `L` exits `Set.Ioo A B` at some time `k ≤ n`. -/
theorem sprtStoppingTime_le_iff {L : ℕ → Ω → ℝ} {A B : ℝ} {n : ℕ} {ω : Ω} :
    sprtStoppingTime L A B ω ≤ n ↔ ∃ k ≤ n, L k ω ∉ Set.Ioo A B := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hkn, hk⟩ ↦
    (sInf_le (show (k : WithTop ℕ) ∈ (Nat.cast : ℕ → WithTop ℕ) '' {m | L m ω ∉ Set.Ioo A B}
      from ⟨k, hk, rfl⟩)).trans (WithTop.coe_le_coe.mpr hkn)⟩
  by_contra! hall
  have hgt : ((n + 1 : ℕ) : WithTop ℕ) ≤ sprtStoppingTime L A B ω := by
    refine le_sInf ?_; rintro _ ⟨m, hm, rfl⟩
    exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (lt_of_not_ge fun hmn ↦ hm (hall m hmn)))
  exact (not_le_of_gt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n))) (hgt.trans h)

/-- `sprtStoppingTime L A B ω = ⊤` iff `L n ω ∈ Set.Ioo A B` for every `n : ℕ`. -/
theorem sprtStoppingTime_eq_top_iff {L : ℕ → Ω → ℝ} {A B : ℝ} {ω : Ω} :
    sprtStoppingTime L A B ω = ⊤ ↔ ∀ n, L n ω ∈ Set.Ioo A B := by
  rw [congrFun (sprtStoppingTime_eq_hittingAfter L A B) ω, Function.hittingAfter_eq_top_iff]; simp

/-- When `sprtStoppingTime L A B ω ≠ ⊤`, the stopped value of `L` lies outside `Set.Ioo A B`. -/
theorem stoppedValue_notMem_Ioo_of_ne_top {L : ℕ → Ω → ℝ} {A B : ℝ} {ω : Ω}
    (h : sprtStoppingTime L A B ω ≠ ⊤) :
    stoppedValue L (sprtStoppingTime L A B) ω ∉ Set.Ioo A B := by
  rw [sprtStoppingTime_eq_hittingAfter] at h ⊢; exact Function.hittingAfter_mem_of_ne_top h

/-- Strictly before `sprtStoppingTime L A B ω`, `L` stays inside `Set.Ioo A B`. -/
theorem mem_Ioo_of_lt_sprtStoppingTime {L : ℕ → Ω → ℝ} {A B : ℝ} {k : ℕ} {ω : Ω}
    (hk : (k : WithTop ℕ) < sprtStoppingTime L A B ω) : L k ω ∈ Set.Ioo A B := by
  rw [congrFun (sprtStoppingTime_eq_hittingAfter L A B) ω] at hk
  exact not_not.mp (Function.notMem_of_lt_hittingAfter (Nat.zero_le k) hk)

/-- If `L` is strongly adapted to `ℱ`, then `sprtStoppingTime L A B` is an `ℱ`-stopping time. -/
theorem isStoppingTime_sprtStoppingTime {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {L : ℕ → Ω → ℝ} (hL : StronglyAdapted ℱ L) (A B : ℝ) :
    IsStoppingTime ℱ (sprtStoppingTime L A B) := by
  rw [sprtStoppingTime_eq_hittingAfter]
  exact hL.adapted.isStoppingTime_hittingAfter isOpen_Ioo.measurableSet.compl

/-- The **SPRT rejection event** `{ω | τ(ω) < ∞ ∧ B ≤ L_{τ(ω)}(ω)}`. -/
noncomputable def sprtRejectSet (L : ℕ → Ω → ℝ) (A B : ℝ) : Set Ω :=
  {ω | sprtStoppingTime L A B ω ≠ ⊤ ∧ B ≤ stoppedValue L (sprtStoppingTime L A B) ω}

/-- The **SPRT acceptance event** `{ω | τ(ω) < ∞ ∧ L_{τ(ω)}(ω) ≤ A}`. -/
noncomputable def sprtAcceptSet (L : ℕ → Ω → ℝ) (A B : ℝ) : Set Ω :=
  {ω | sprtStoppingTime L A B ω ≠ ⊤ ∧ stoppedValue L (sprtStoppingTime L A B) ω ≤ A}

/-- Definitional formula for `sprtRejectSet`. -/
theorem sprtRejectSet_def (L : ℕ → Ω → ℝ) (A B : ℝ) :
    sprtRejectSet L A B =
      {ω | sprtStoppingTime L A B ω ≠ ⊤ ∧ B ≤ stoppedValue L (sprtStoppingTime L A B) ω} := rfl

/-- Definitional formula for `sprtAcceptSet`. -/
theorem sprtAcceptSet_def (L : ℕ → Ω → ℝ) (A B : ℝ) :
    sprtAcceptSet L A B =
      {ω | sprtStoppingTime L A B ω ≠ ⊤ ∧ stoppedValue L (sprtStoppingTime L A B) ω ≤ A} := rfl

/-- Membership characterization of the SPRT rejection event `sprtRejectSet`. -/
@[simp, grind =] theorem mem_sprtRejectSet_iff {L : ℕ → Ω → ℝ} {A B : ℝ} {ω : Ω} :
    ω ∈ sprtRejectSet L A B ↔
      sprtStoppingTime L A B ω ≠ ⊤ ∧ B ≤ stoppedValue L (sprtStoppingTime L A B) ω := Iff.rfl

/-- Membership characterization of the SPRT acceptance event `sprtAcceptSet`. -/
@[simp, grind =] theorem mem_sprtAcceptSet_iff {L : ℕ → Ω → ℝ} {A B : ℝ} {ω : Ω} :
    ω ∈ sprtAcceptSet L A B ↔
      sprtStoppingTime L A B ω ≠ ⊤ ∧ stoppedValue L (sprtStoppingTime L A B) ω ≤ A := Iff.rfl

/-- When `A < B`, the SPRT rejection and acceptance events are disjoint. -/
theorem disjoint_sprtRejectSet_sprtAcceptSet {L : ℕ → Ω → ℝ} {A B : ℝ} (hAB : A < B) :
    Disjoint (sprtRejectSet L A B) (sprtAcceptSet L A B) :=
  Set.disjoint_left.mpr fun _ hR hA ↦ (hAB.trans_le hR.2).not_ge hA.2

/-- The union of `sprtRejectSet L A B` and `sprtAcceptSet L A B` is `{ω | τ ω ≠ ⊤}`. -/
theorem sprtRejectSet_union_sprtAcceptSet (L : ℕ → Ω → ℝ) (A B : ℝ) :
    sprtRejectSet L A B ∪ sprtAcceptSet L A B = {ω | sprtStoppingTime L A B ω ≠ ⊤} := by
  ext ω; simp only [mem_union, mem_sprtRejectSet_iff, mem_sprtAcceptSet_iff, mem_ofPred_eq]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hfin ↦ ?_⟩
  have hnot := stoppedValue_notMem_Ioo_of_ne_top hfin
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hnot
  exact hnot.elim (fun hle ↦ Or.inr ⟨hfin, hle⟩) (fun hge ↦ Or.inl ⟨hfin, hge⟩)

/-- The SPRT rejection event is measurable in the stopped σ-algebra `ℱ_τ`. -/
theorem measurableSet_sprtRejectSet {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {L : ℕ → Ω → ℝ} (hL : StronglyAdapted ℱ L) (A B : ℝ) :
    MeasurableSet[(isStoppingTime_sprtStoppingTime hL A B).measurableSpace]
      (sprtRejectSet L A B) := by
  let hτ := isStoppingTime_sprtStoppingTime hL A B
  exact (((measurableSet_singleton (⊤ : WithTop ℕ)).compl).preimage hτ.measurable).inter
    (measurableSet_Ici.preimage (hL.adapted.measurable_stoppedValue hτ))

/-- The SPRT acceptance event is measurable in the stopped σ-algebra `ℱ_τ`. -/
theorem measurableSet_sprtAcceptSet {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {L : ℕ → Ω → ℝ} (hL : StronglyAdapted ℱ L) (A B : ℝ) :
    MeasurableSet[(isStoppingTime_sprtStoppingTime hL A B).measurableSpace]
      (sprtAcceptSet L A B) := by
  let hτ := isStoppingTime_sprtStoppingTime hL A B
  exact (((measurableSet_singleton (⊤ : WithTop ℕ)).compl).preimage hτ.measurable).inter
    (measurableSet_Iic.preimage (hL.adapted.measurable_stoppedValue hτ))

/-- The **log-SPRT stopping time** `inf {n ∈ ℕ | Λ n ω ∉ (a, b)}` of `Λ : ℕ → Ω → ℝ`. -/
noncomputable def logSprtStoppingTime (Λ : ℕ → Ω → ℝ) (a b : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | Λ n ω ∉ Set.Ioo a b})

/-- Definitional formula for `logSprtStoppingTime`. -/
theorem logSprtStoppingTime_def (Λ : ℕ → Ω → ℝ) (a b : ℝ) (ω : Ω) :
    logSprtStoppingTime Λ a b ω = sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n | Λ n ω ∉ Set.Ioo a b}) :=
  rfl

/-- `logSprtStoppingTime Λ a b ω ≤ n` iff `Λ` exits `Set.Ioo a b` at some time `k ≤ n`. -/
theorem logSprtStoppingTime_le_iff {Λ : ℕ → Ω → ℝ} {a b : ℝ} {n : ℕ} {ω : Ω} :
    logSprtStoppingTime Λ a b ω ≤ n ↔ ∃ k ≤ n, Λ k ω ∉ Set.Ioo a b := sprtStoppingTime_le_iff

private lemma mem_Ioo_of_lt_logSprtStoppingTime {Λ : ℕ → Ω → ℝ} {a b : ℝ} {k : ℕ} {ω : Ω}
    (hk : (k : WithTop ℕ) < logSprtStoppingTime Λ a b ω) : Λ k ω ∈ Set.Ioo a b :=
  mem_Ioo_of_lt_sprtStoppingTime hk

/-- If `Λ` is strongly adapted to `ℱ`, then `logSprtStoppingTime Λ a b` is an `ℱ`-stopping time. -/
theorem isStoppingTime_logSprtStoppingTime {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {Λ : ℕ → Ω → ℝ} (hΛ : StronglyAdapted ℱ Λ) (a b : ℝ) :
    IsStoppingTime ℱ (logSprtStoppingTime Λ a b) := isStoppingTime_sprtStoppingTime hΛ a b

/-- Exiting `(a, b)` for `Λ` coincides with exiting `(exp a, exp b)` for `exp ∘ Λ`. -/
theorem logSprtStoppingTime_eq_sprtStoppingTime (Λ : ℕ → Ω → ℝ) (a b : ℝ) :
    logSprtStoppingTime Λ a b =
      sprtStoppingTime (fun n ω ↦ Real.exp (Λ n ω)) (Real.exp a) (Real.exp b) := by
  ext ω; simp only [logSprtStoppingTime_def, sprtStoppingTime_def, mem_Ioo, Real.exp_lt_exp]

private lemma logSprtStoppingTime_neg (Λ : ℕ → Ω → ℝ) (a b : ℝ) :
    logSprtStoppingTime (fun n ω ↦ -Λ n ω) (-b) (-a) = logSprtStoppingTime Λ a b := by
  ext ω; simp only [logSprtStoppingTime_def, show {n | -Λ n ω ∉ Set.Ioo (-b) (-a)} =
    {n | Λ n ω ∉ Set.Ioo a b} by ext; simp only [mem_ofPred_eq, mem_Ioo, neg_lt_neg_iff, and_comm]]

end SPRTDefinitions

/-! ### Wald's universal SPRT error bounds and bounded-overshoot converse -/

section StoppedLikelihoodRatio

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
  {P₀ P₁ : Measure Ω} {L : ℕ → Ω → ℝ}

private lemma probReal_le_one {μ : Measure Ω} [IsProbabilityMeasure μ] (s : Set Ω) :
    μ.real s ≤ 1 := (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

private lemma integrable_of_setIntegral_eq_probReal [IsProbabilityMeasure P₁]
    (hLR : ∀ n (F : Set Ω), MeasurableSet[ℱ n] F → ∫ ω in F, L n ω ∂P₀ = P₁.real F) (n : ℕ) :
    Integrable (L n) P₀ := by
  by_contra hni
  linarith [integral_undef hni, (setIntegral_univ (μ := P₀) (f := L n)).symm.trans
    ((hLR n Set.univ MeasurableSet.univ).trans probReal_univ)]

/-- **Stopped likelihood-ratio set-integral identity**: on `E ∩ {ω | τ ω ≠ ⊤}` (`E ∈ ℱ_τ`),
`stoppedValue L τ` is `P₀`-integrable with integral `P₁.real (E ∩ {ω | τ ω ≠ ⊤})`. -/
theorem setIntegral_stoppedValue_eq_measureReal [IsProbabilityMeasure P₁]
    (hL : StronglyAdapted ℱ L) (hL_nn : ∀ n, 0 ≤ᵐ[P₀] L n)
    (hLR : ∀ n (F : Set Ω), MeasurableSet[ℱ n] F → ∫ ω in F, L n ω ∂P₀ = P₁.real F)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {E : Set Ω}
    (hE : MeasurableSet[hτ.measurableSpace] E) :
    IntegrableOn (stoppedValue L τ) (E ∩ {ω | τ ω ≠ ⊤}) P₀ ∧
      ∫ ω in E ∩ {ω | τ ω ≠ ⊤}, stoppedValue L τ ω ∂P₀ = P₁.real (E ∩ {ω | τ ω ≠ ⊤}) := by
  let S : ℕ → Set Ω := fun n ↦ E ∩ {ω | τ ω = n}
  have hS_meas_n (n : ℕ) : MeasurableSet[ℱ n] (S n) :=
    (hτ.measurableSet_inter_eq_iff E n).mp (hE.inter (hτ.measurableSet_eq' n))
  have hS_meas (n : ℕ) : MeasurableSet (S n) := ℱ.le n _ (hS_meas_n n)
  have hS_disj : Pairwise (Disjoint on S) := fun _ _ hij ↦
    Set.disjoint_left.mpr fun _ hi hj ↦ hij (WithTop.coe_injective (hi.2.symm.trans hj.2))
  have hUnion : (⋃ n : ℕ, S n) = E ∩ {ω | τ ω ≠ ⊤} := by
    ext ω; simp only [S, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨_, hEω, hτn⟩ ↦ ⟨hEω, hτn ▸ WithTop.coe_ne_top⟩, fun ⟨hEω, hfin⟩ ↦ ?_⟩
    lift τ ω to ℕ using hfin with n; exact ⟨n, hEω, rfl⟩
  have hint_L (n : ℕ) : Integrable (L n) P₀ := integrable_of_setIntegral_eq_probReal hLR n
  have hnn_sv : 0 ≤ᵐ[P₀] stoppedValue L τ := by
    filter_upwards [ae_all_iff.mpr hL_nn] with ω hω using hω _
  have hsv_meas : Measurable (stoppedValue L τ) :=
    measurable_stoppedValue_of_countable (fun n ↦ (hL n).measurable.mono (ℱ.le n) le_rfl)
      hτ.measurable'
  have hlint : ∫⁻ ω in E ∩ {ω | τ ω ≠ ⊤}, ENNReal.ofReal (stoppedValue L τ ω) ∂P₀ =
      P₁ (E ∩ {ω | τ ω ≠ ⊤}) := by
    rw [← hUnion, lintegral_iUnion hS_meas hS_disj, measure_iUnion hS_disj hS_meas]
    refine tsum_congr fun n ↦ ?_
    have hcongr : EqOn (fun ω ↦ ENNReal.ofReal (stoppedValue L τ ω))
        (fun ω ↦ ENNReal.ofReal (L n ω)) (S n) :=
      fun _ hω ↦ congrArg ENNReal.ofReal (stoppedValue_of_eq hω.2)
    rw [setLIntegral_congr_fun (hS_meas n) hcongr,
      ← ofReal_integral_eq_lintegral_ofReal (hint_L n).integrableOn (ae_restrict_of_ae (hL_nn n)),
      hLR n (S n) (hS_meas_n n), measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P₁ (S n))]
  have hintOn : IntegrableOn (stoppedValue L τ) (E ∩ {ω | τ ω ≠ ⊤}) P₀ :=
    ⟨hsv_meas.stronglyMeasurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_restrict_of_ae hnn_sv)).mpr (hlint ▸ measure_lt_top P₁ _)⟩
  exact ⟨hintOn, (integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hnn_sv)
    hintOn.aestronglyMeasurable).trans (hlint ▸ rfl)⟩

private lemma setIntegral_stoppedValue_of_subset_ne_top [IsProbabilityMeasure P₁]
    (hL : StronglyAdapted ℱ L) (hL_nn : ∀ n, 0 ≤ᵐ[P₀] L n)
    (hLR : ∀ n (F : Set Ω), MeasurableSet[ℱ n] F → ∫ ω in F, L n ω ∂P₀ = P₁.real F) {A B : ℝ}
    {E : Set Ω} (hE : MeasurableSet[(isStoppingTime_sprtStoppingTime hL A B).measurableSpace] E)
    (hsub : E ⊆ {ω | sprtStoppingTime L A B ω ≠ ⊤}) :
    IntegrableOn (stoppedValue L (sprtStoppingTime L A B)) E P₀ ∧
      ∫ ω in E, stoppedValue L (sprtStoppingTime L A B) ω ∂P₀ = P₁.real E := by
  simpa only [inter_eq_left.mpr hsub] using setIntegral_stoppedValue_eq_measureReal hL hL_nn
    hLR (isStoppingTime_sprtStoppingTime hL A B) hE

private lemma measureReal_add_measureReal_sprt_le_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hL : StronglyAdapted ℱ L) {A B : ℝ} (hAB : A < B) :
    μ.real (sprtRejectSet L A B) + μ.real (sprtAcceptSet L A B) ≤ 1 :=
  (measureReal_union (disjoint_sprtRejectSet_sprtAcceptSet hAB)
    ((isStoppingTime_sprtStoppingTime hL A B).measurableSpace_le _
      (measurableSet_sprtAcceptSet hL A B))).symm.trans_le (probReal_le_one _)

private lemma measureReal_sprt_add_eq_one_of_ae_ne_top {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hL : StronglyAdapted ℱ L) {A B : ℝ} (hAB : A < B)
    (hfin : ∀ᵐ ω ∂μ, sprtStoppingTime L A B ω ≠ ⊤) :
    μ.real (sprtRejectSet L A B) + μ.real (sprtAcceptSet L A B) = 1 := by
  rw [← measureReal_union (disjoint_sprtRejectSet_sprtAcceptSet hAB)
      ((isStoppingTime_sprtStoppingTime hL A B).measurableSpace_le _
        (measurableSet_sprtAcceptSet hL A B)),
    sprtRejectSet_union_sprtAcceptSet]
  have huniv : μ {ω | sprtStoppingTime L A B ω ≠ ⊤} = 1 :=
    (prob_compl_eq_zero_iff (isStoppingTime_sprtStoppingTime hL A B).measurableSet_eq_top.compl).mp
      (ae_iff.mp hfin)
  simp [measureReal_def, huniv]

/-- Under `μ`-a.e. termination and `A < B`, `1 - μ.real (sprtAcceptSet L A B)` equals
`μ.real (sprtRejectSet L A B)`. -/
theorem one_sub_measureReal_sprtAcceptSet_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hL : StronglyAdapted ℱ L) {A B : ℝ} (hAB : A < B)
    (hfin : ∀ᵐ ω ∂μ, sprtStoppingTime L A B ω ≠ ⊤) :
    1 - μ.real (sprtAcceptSet L A B) = μ.real (sprtRejectSet L A B) := by
  linarith [measureReal_sprt_add_eq_one_of_ae_ne_top hL hAB hfin]

/-- Under `μ`-a.e. termination and `A < B`, `1 - μ.real (sprtRejectSet L A B)` equals
`μ.real (sprtAcceptSet L A B)`. -/
theorem one_sub_measureReal_sprtRejectSet_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hL : StronglyAdapted ℱ L) {A B : ℝ} (hAB : A < B)
    (hfin : ∀ᵐ ω ∂μ, sprtStoppingTime L A B ω ≠ ⊤) :
    1 - μ.real (sprtRejectSet L A B) = μ.real (sprtAcceptSet L A B) := by
  linarith [measureReal_sprt_add_eq_one_of_ae_ne_top hL hAB hfin]

end StoppedLikelihoodRatio

section WaldSPRTErrorBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
  {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {L : ℕ → Ω → ℝ}

/-- When `P₁ ≪ P₀`, `MeasureTheory.condRNProcess P₁ P₀ ℱ` satisfies the likelihood-ratio
hypotheses of Wald's SPRT theorem. -/
theorem condRNProcess_likelihoodRatio_props (hP : P₁ ≪ P₀) :
    StronglyAdapted ℱ (condRNProcess P₁ P₀ ℱ) ∧ (∀ n, 0 ≤ᵐ[P₀] condRNProcess P₁ P₀ ℱ n) ∧
      ∀ n (F : Set Ω), MeasurableSet[ℱ n] F →
        ∫ ω in F, condRNProcess P₁ P₀ ℱ n ω ∂P₀ = P₁.real F :=
  ⟨(martingale_condRNProcess P₁ P₀ ℱ).stronglyAdapted, ae_nonneg_condRNProcess P₁ P₀ ℱ,
    fun _ _ hF ↦ setIntegral_condRNProcess_eq_of_ac hP hF⟩

private lemma mul_measureReal_sprtRejectSet_le (hL : StronglyAdapted ℱ L)
    (hL_nn : ∀ n, 0 ≤ᵐ[P₀] L n)
    (hLR : ∀ n (F : Set Ω), MeasurableSet[ℱ n] F → ∫ ω in F, L n ω ∂P₀ = P₁.real F) (A B : ℝ) :
    P₀.real (sprtRejectSet L A B) * B ≤ P₁.real (sprtRejectSet L A B) := by
  obtain ⟨hint, heq⟩ := setIntegral_stoppedValue_of_subset_ne_top hL hL_nn hLR
    (measurableSet_sprtRejectSet hL A B) fun _ hω ↦ hω.1
  exact (by rw [setIntegral_const, smul_eq_mul] :
    P₀.real (sprtRejectSet L A B) * B = ∫ _ in sprtRejectSet L A B, B ∂P₀).trans_le
    ((setIntegral_mono_on (integrableOn_const (measure_ne_top P₀ _)) hint
      ((isStoppingTime_sprtStoppingTime hL A B).measurableSpace_le _
        (measurableSet_sprtRejectSet hL A B)) fun _ hω ↦ hω.2).trans_eq heq)

private lemma measureReal_sprtAcceptSet_le_mul_accept (hL : StronglyAdapted ℱ L)
    (hL_nn : ∀ n, 0 ≤ᵐ[P₀] L n)
    (hLR : ∀ n (F : Set Ω), MeasurableSet[ℱ n] F → ∫ ω in F, L n ω ∂P₀ = P₁.real F) (A B : ℝ) :
    P₁.real (sprtAcceptSet L A B) ≤ A * P₀.real (sprtAcceptSet L A B) := by
  obtain ⟨hint, heq⟩ := setIntegral_stoppedValue_of_subset_ne_top hL hL_nn hLR
    (measurableSet_sprtAcceptSet hL A B) fun _ hω ↦ hω.1
  exact heq.symm.trans_le ((setIntegral_mono_on hint (integrableOn_const (measure_ne_top P₀ _))
    ((isStoppingTime_sprtStoppingTime hL A B).measurableSpace_le _
      (measurableSet_sprtAcceptSet hL A B)) fun _ hω ↦ hω.2).trans_eq
    (by rw [setIntegral_const, smul_eq_mul, mul_comm]))

/-- **Wald's linear SPRT upper-threshold inequality**: without termination assumptions, for `A < B`,
`P₀.real (sprtRejectSet L A B) * B + P₁.real (sprtAcceptSet L A B) ≤ 1`. -/
theorem measureReal_sprtRejectSet_mul_add_le_one (hL : StronglyAdapted ℱ L)
    (hL_nn : ∀ n, 0 ≤ᵐ[P₀] L n)
    (hLR : ∀ n (F : Set Ω), MeasurableSet[ℱ n] F → ∫ ω in F, L n ω ∂P₀ = P₁.real F)
    {A B : ℝ} (hAB : A < B) :
    P₀.real (sprtRejectSet L A B) * B + P₁.real (sprtAcceptSet L A B) ≤ 1 := by
  linarith [mul_measureReal_sprtRejectSet_le hL hL_nn hLR A B,
    measureReal_add_measureReal_sprt_le_one (μ := P₁) hL hAB]

/-- **Wald's universal Type I error bound (coupled)**: for `A < B` and `0 < B`,
`P₀.real (sprtRejectSet L A B) ≤ (1 - P₁.real (sprtAcceptSet L A B)) / B`. -/
theorem measureReal_sprtRejectSet_le_div (hL : StronglyAdapted ℱ L) (hL_nn : ∀ n, 0 ≤ᵐ[P₀] L n)
    (hLR : ∀ n (F : Set Ω), MeasurableSet[ℱ n] F → ∫ ω in F, L n ω ∂P₀ = P₁.real F)
    {A B : ℝ} (hAB : A < B) (hB : 0 < B) :
    P₀.real (sprtRejectSet L A B) ≤ (1 - P₁.real (sprtAcceptSet L A B)) / B := by
  rw [le_div_iff₀ hB]; linarith [measureReal_sprtRejectSet_mul_add_le_one hL hL_nn hLR hAB]

/-- **Wald's universal Type I error bound (`1 / B` form)**: `P₀.real (sprtRejectSet L A B) ≤ 1 / B`
for any `A : ℝ` and `0 < B`. -/
theorem measureReal_sprtRejectSet_le_one_div (hL : StronglyAdapted ℱ L) (hL_nn : ∀ n, 0 ≤ᵐ[P₀] L n)
    (hLR : ∀ n (F : Set Ω), MeasurableSet[ℱ n] F → ∫ ω in F, L n ω ∂P₀ = P₁.real F)
    (A : ℝ) {B : ℝ} (hB : 0 < B) : P₀.real (sprtRejectSet L A B) ≤ 1 / B := by
  rw [le_div_iff₀ hB]
  exact (mul_measureReal_sprtRejectSet_le hL hL_nn hLR A B).trans (probReal_le_one _)

/-- **Wald's universal SPRT Type I error chain**: for `A < B` and `0 < B`,
`P₀.real (sprtRejectSet L A B) ≤ (1 - P₁.real (sprtAcceptSet L A B)) / B ≤ 1 / B`. -/
theorem wald_sprt_reject_bounds (hL : StronglyAdapted ℱ L) (hL_nn : ∀ n, 0 ≤ᵐ[P₀] L n)
    (hLR : ∀ n (F : Set Ω), MeasurableSet[ℱ n] F → ∫ ω in F, L n ω ∂P₀ = P₁.real F)
    {A B : ℝ} (hAB : A < B) (hB : 0 < B) :
    P₀.real (sprtRejectSet L A B) ≤ (1 - P₁.real (sprtAcceptSet L A B)) / B ∧
      (1 - P₁.real (sprtAcceptSet L A B)) / B ≤ 1 / B :=
  ⟨measureReal_sprtRejectSet_le_div hL hL_nn hLR hAB hB,
    div_le_div_of_nonneg_right (sub_le_self 1 measureReal_nonneg) hB.le⟩

/-- **Wald's universal Type II error bound (coupled)**: for `0 ≤ A` and `A < B`,
`P₁.real (sprtAcceptSet L A B) ≤ A * (1 - P₀.real (sprtRejectSet L A B))`. -/
theorem measureReal_sprtAcceptSet_le_mul (hL : StronglyAdapted ℱ L) (hL_nn : ∀ n, 0 ≤ᵐ[P₀] L n)
    (hLR : ∀ n (F : Set Ω), MeasurableSet[ℱ n] F → ∫ ω in F, L n ω ∂P₀ = P₁.real F)
    {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B) :
    P₁.real (sprtAcceptSet L A B) ≤ A * (1 - P₀.real (sprtRejectSet L A B)) := by
  have hsum := measureReal_add_measureReal_sprt_le_one (μ := P₀) hL hAB
  exact (measureReal_sprtAcceptSet_le_mul_accept hL hL_nn hLR A B).trans
    (mul_le_mul_of_nonneg_left (by linarith) hA)

/-- **Wald's universal Type II error bound (`A` form)**: `P₁.real (sprtAcceptSet L A B) ≤ A`
for `0 ≤ A` and any `B : ℝ`. -/
theorem measureReal_sprtAcceptSet_le (hL : StronglyAdapted ℱ L) (hL_nn : ∀ n, 0 ≤ᵐ[P₀] L n)
    (hLR : ∀ n (F : Set Ω), MeasurableSet[ℱ n] F → ∫ ω in F, L n ω ∂P₀ = P₁.real F)
    {A : ℝ} (hA : 0 ≤ A) (B : ℝ) : P₁.real (sprtAcceptSet L A B) ≤ A :=
  (measureReal_sprtAcceptSet_le_mul_accept hL hL_nn hLR A B).trans
    ((mul_le_mul_of_nonneg_left (probReal_le_one _) hA).trans_eq (mul_one A))

/-- **Wald's universal SPRT Type II error chain**: for `0 ≤ A` and `A < B`,
`P₁.real (sprtAcceptSet L A B) ≤ A * (1 - P₀.real (sprtRejectSet L A B)) ≤ A`. -/
theorem wald_sprt_accept_bounds (hL : StronglyAdapted ℱ L) (hL_nn : ∀ n, 0 ≤ᵐ[P₀] L n)
    (hLR : ∀ n (F : Set Ω), MeasurableSet[ℱ n] F → ∫ ω in F, L n ω ∂P₀ = P₁.real F)
    {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B) :
    P₁.real (sprtAcceptSet L A B) ≤ A * (1 - P₀.real (sprtRejectSet L A B)) ∧
      A * (1 - P₀.real (sprtRejectSet L A B)) ≤ A :=
  ⟨measureReal_sprtAcceptSet_le_mul hL hL_nn hLR hA hAB,
    (mul_le_mul_of_nonneg_left (sub_le_self 1 measureReal_nonneg) hA).trans_eq (mul_one A)⟩

/-- **Wald's linear SPRT lower-threshold inequality**: without termination assumptions, for
`0 < A < B`, `P₀.real (sprtRejectSet L A B) + P₁.real (sprtAcceptSet L A B) / A ≤ 1`. -/
theorem measureReal_sprtRejectSet_add_div_le_one (hL : StronglyAdapted ℱ L)
    (hL_nn : ∀ n, 0 ≤ᵐ[P₀] L n)
    (hLR : ∀ n (F : Set Ω), MeasurableSet[ℱ n] F → ∫ ω in F, L n ω ∂P₀ = P₁.real F)
    {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    P₀.real (sprtRejectSet L A B) + P₁.real (sprtAcceptSet L A B) / A ≤ 1 := by
  have hdiv : P₁.real (sprtAcceptSet L A B) / A ≤ 1 - P₀.real (sprtRejectSet L A B) := by
    rw [div_le_iff₀ hA, mul_comm]; exact measureReal_sprtAcceptSet_le_mul hL hL_nn hLR hA.le hAB
  linarith

/-- **Wald's two-sided bounded-overshoot SPRT error bounds (`P₀`-a.e. form)**: under `P₀`- and
`P₁`-a.e. termination, `0 ≤ A < B`, `0 < γ_B`, and `P₀`-a.e. terminal overshoot bounds, both Type I
and Type II errors satisfy two-sided inequalities. -/
theorem wald_sprt_overshoot_bounds (hL : StronglyAdapted ℱ L) (hL_nn : ∀ n, 0 ≤ᵐ[P₀] L n)
    (hLR : ∀ n (F : Set Ω), MeasurableSet[ℱ n] F → ∫ ω in F, L n ω ∂P₀ = P₁.real F)
    {A B γ_A γ_B : ℝ} (hA : 0 ≤ A) (hAB : A < B) (hγB : 0 < γ_B)
    (hfin₀ : ∀ᵐ ω ∂P₀, sprtStoppingTime L A B ω ≠ ⊤)
    (hfin₁ : ∀ᵐ ω ∂P₁, sprtStoppingTime L A B ω ≠ ⊤)
    (hover_B : ∀ᵐ ω ∂P₀, ω ∈ sprtRejectSet L A B →
      stoppedValue L (sprtStoppingTime L A B) ω ≤ γ_B * B)
    (hover_A : ∀ᵐ ω ∂P₀, ω ∈ sprtAcceptSet L A B →
      γ_A * A ≤ stoppedValue L (sprtStoppingTime L A B) ω) :
    ((1 - P₁.real (sprtAcceptSet L A B)) / (γ_B * B) ≤ P₀.real (sprtRejectSet L A B) ∧
      P₀.real (sprtRejectSet L A B) ≤ (1 - P₁.real (sprtAcceptSet L A B)) / B) ∧
    (γ_A * A * (1 - P₀.real (sprtRejectSet L A B)) ≤ P₁.real (sprtAcceptSet L A B) ∧
      P₁.real (sprtAcceptSet L A B) ≤ A * (1 - P₀.real (sprtRejectSet L A B))) := by
  have hB : 0 < B := lt_of_le_of_lt hA hAB
  let hτ := isStoppingTime_sprtStoppingTime hL A B
  refine ⟨⟨?_, measureReal_sprtRejectSet_le_div hL hL_nn hLR hAB hB⟩,
    ⟨?_, measureReal_sprtAcceptSet_le_mul hL hL_nn hLR hA hAB⟩⟩
  · rw [div_le_iff₀ (mul_pos hγB hB), one_sub_measureReal_sprtAcceptSet_eq hL hAB hfin₁]
    obtain ⟨hint, heq⟩ := setIntegral_stoppedValue_of_subset_ne_top hL hL_nn hLR
      (measurableSet_sprtRejectSet hL A B) fun _ hω ↦ hω.1
    exact heq.symm.trans_le ((setIntegral_mono_on_ae hint (integrableOn_const (measure_ne_top P₀ _))
      (hτ.measurableSpace_le _ (measurableSet_sprtRejectSet hL A B)) hover_B).trans_eq
      (by rw [setIntegral_const, smul_eq_mul]))
  · rw [one_sub_measureReal_sprtRejectSet_eq hL hAB hfin₀]
    obtain ⟨hint, heq⟩ := setIntegral_stoppedValue_of_subset_ne_top hL hL_nn hLR
      (measurableSet_sprtAcceptSet hL A B) fun _ hω ↦ hω.1
    exact (by rw [setIntegral_const, smul_eq_mul, mul_comm] :
      γ_A * A * P₀.real (sprtAcceptSet L A B) = ∫ _ in sprtAcceptSet L A B, (γ_A * A) ∂P₀).trans_le
      ((setIntegral_mono_on_ae (integrableOn_const (measure_ne_top P₀ _)) hint
        (hτ.measurableSpace_le _ (measurableSet_sprtAcceptSet hL A B)) hover_A).trans_eq heq)

/-- **Wald's two-sided bounded-overshoot SPRT error bounds (pointwise form)**: specialization of
`wald_sprt_overshoot_bounds` to pointwise overshoot bounds. -/
theorem wald_sprt_overshoot_bounds_of_forall (hL : StronglyAdapted ℱ L) (hL_nn : ∀ n, 0 ≤ᵐ[P₀] L n)
    (hLR : ∀ n (F : Set Ω), MeasurableSet[ℱ n] F → ∫ ω in F, L n ω ∂P₀ = P₁.real F)
    {A B γ_A γ_B : ℝ} (hA : 0 ≤ A) (hAB : A < B) (hγB : 0 < γ_B)
    (hfin₀ : ∀ᵐ ω ∂P₀, sprtStoppingTime L A B ω ≠ ⊤)
    (hfin₁ : ∀ᵐ ω ∂P₁, sprtStoppingTime L A B ω ≠ ⊤)
    (hover_B : ∀ ω ∈ sprtRejectSet L A B, stoppedValue L (sprtStoppingTime L A B) ω ≤ γ_B * B)
    (hover_A : ∀ ω ∈ sprtAcceptSet L A B, γ_A * A ≤ stoppedValue L (sprtStoppingTime L A B) ω) :
    ((1 - P₁.real (sprtAcceptSet L A B)) / (γ_B * B) ≤ P₀.real (sprtRejectSet L A B) ∧
      P₀.real (sprtRejectSet L A B) ≤ (1 - P₁.real (sprtAcceptSet L A B)) / B) ∧
    (γ_A * A * (1 - P₀.real (sprtRejectSet L A B)) ≤ P₁.real (sprtAcceptSet L A B) ∧
      P₁.real (sprtAcceptSet L A B) ≤ A * (1 - P₀.real (sprtRejectSet L A B))) :=
  wald_sprt_overshoot_bounds hL hL_nn hLR hA hAB hγB hfin₀ hfin₁
    (Eventually.of_forall hover_B) (Eventually.of_forall hover_A)

end WaldSPRTErrorBounds

/-! ### Stein's exponential termination theorem -/

section SteinExponentialTermination

private lemma partialSumProcess_block_sub {Ω : Type*} (Z : ℕ → Ω → ℝ) (j K₀ : ℕ) (ω : Ω) :
    partialSumProcess Z ((j + 1) * K₀) ω - partialSumProcess Z (j * K₀) ω =
      ∑ k ∈ Finset.range K₀, Z (j * K₀ + k) ω := by
  rw [partialSumProcess_def, partialSumProcess_def, show (j + 1) * K₀ = j * K₀ + K₀ by ring,
    ← Finset.sum_Ico_eq_sub _ (Nat.le_add_right (j * K₀) K₀), Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left]

private lemma summable_block_moment {K p : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun j : ℕ ↦ (((j + 1) * K : ℝ)) ^ p * ρ ^ j) := by
  let r : ℝ := (ρ + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hρr : ρ ≤ r := by dsimp [r]; linarith
  have hrr : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
  have hsum_base : Summable (fun n : ℕ ↦ (n : ℝ) ^ p * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one p (by rw [Real.norm_of_nonneg hr0.le]; exact hr1)
  have hsum_shift : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ p * r ^ (j + 1)) :=
    hsum_base.comp_injective (add_left_injective 1)
  refine Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (pow_nonneg (by positivity) p) (pow_nonneg hρ0 j))
    (fun j ↦ ?_) (hsum_shift.mul_left ((K : ℝ) ^ p * r⁻¹))
  calc (((j + 1) * K : ℝ)) ^ p * ρ ^ j
      ≤ (((j + 1) * K : ℝ)) ^ p * r ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρr j) (pow_nonneg (by positivity) p)
    _ = ((j : ℝ) + 1) ^ p * (K : ℝ) ^ p * r ^ j := by rw [mul_pow]
    _ = (K : ℝ) ^ p * (r⁻¹ * r) * (((j : ℝ) + 1) ^ p * r ^ j) := by rw [hrr]; ring
    _ = (K : ℝ) ^ p * r⁻¹ * (((j + 1 : ℕ) : ℝ) ^ p * r ^ (j + 1)) := by
        push_cast; rw [pow_succ]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}

private lemma measureReal_eq_zero_lt_one_iff :
    P.real {ω | Z 0 ω = 0} < 1 ↔ P {ω | Z 0 ω = 0} < 1 := by
  rw [measureReal_def, ← ENNReal.toReal_one,
    ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.one_ne_top]

private lemma block_tail_le_pow (hZ : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P)
    {K₀ : ℕ} {c ρ : ℝ}
    (hblock : ∀ j : ℕ, P.real {ω | ∑ k ∈ Finset.range K₀, Z (j * K₀ + k) ω < c} ≤ ρ) (hρ : 0 ≤ ρ) :
    ∀ m : ℕ, P.real (⋂ j ∈ Finset.range m,
      {ω | ∑ k ∈ Finset.range K₀, Z (j * K₀ + k) ω < c}) ≤ ρ ^ m := by
  intro m; induction m with
  | zero => simp
  | succ m ih =>
    let B : ℕ → Ω → ℝ := fun j ω ↦ ∑ k ∈ Finset.range K₀, Z (j * K₀ + k) ω
    let E : Set Ω := ⋂ j ∈ Finset.range m, {ω | B j ω < c}
    let F : Set Ω := {ω | B m ω < c}
    have hsplit : (⋂ j ∈ Finset.range (m + 1), {ω | B j ω < c}) = E ∩ F := by
      ext ω; simp only [E, F, mem_iInter, Finset.mem_range, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h m (Nat.lt_succ_self m)⟩,
        fun ⟨h1, h2⟩ j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (h1 j) (fun h ↦ h ▸ h2)⟩
    let S : Finset ℕ := Finset.range (m * K₀)
    let T : Finset ℕ := Finset.Ico (m * K₀) (m * K₀ + K₀)
    have hST : Disjoint S T := Finset.disjoint_left.mpr fun _ hkS hkT ↦
      (not_le_of_gt (Finset.mem_range.mp hkS)) (Finset.mem_Ico.mp hkT).1
    let g₁ : (S → ℝ) → (Fin m → ℝ) := fun u j ↦ ∑ k : Fin K₀, u ⟨j.val * K₀ + k.val,
      Finset.mem_range.mpr ((Nat.add_lt_add_left k.isLt _).trans_le
        ((by ring : j.val * K₀ + K₀ = (j.val + 1) * K₀).le.trans
          (Nat.mul_le_mul_right K₀ (Nat.succ_le_of_lt j.isLt))))⟩
    let g₂ : (T → ℝ) → ℝ := fun v ↦ ∑ k : Fin K₀, v ⟨m * K₀ + k.val,
      Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left k.isLt _⟩⟩
    have hg₁ : Measurable g₁ := measurable_pi_iff.mpr fun _ ↦
      Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_pi_apply _
    have hg₂ : Measurable g₂ := Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_pi_apply _
    have hind_comp := (hindep.indepFun_finset S T hST hZ).comp hg₁ hg₂
    let A₁ : Set (Fin m → ℝ) := ⋂ j : Fin m, (fun y : Fin m → ℝ ↦ y j) ⁻¹' Set.Iio c
    have hE_eq : E = (g₁ ∘ fun ω (i : S) ↦ Z i ω) ⁻¹' A₁ := by
      ext ω; simp only [E, A₁, mem_iInter, Finset.mem_range, mem_preimage, Function.comp_apply,
        mem_Iio, mem_ofPred_eq, g₁, B]
      exact ⟨fun h j ↦ (Fin.sum_univ_eq_sum_range (fun k ↦ Z (j.val * K₀ + k) ω) K₀).trans_lt
        (h j.val j.isLt), fun h j hj ↦ by
          simpa only [Fin.sum_univ_eq_sum_range (fun k ↦ Z (j * K₀ + k) ω) K₀] using h ⟨j, hj⟩⟩
    have hF_eq : F = (g₂ ∘ fun ω (i : T) ↦ Z i ω) ⁻¹' Set.Iio c := by
      ext ω; simp only [F, mem_preimage, Function.comp_apply, mem_Iio, mem_ofPred_eq, g₂, B]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ Z (m * K₀ + k) ω) K₀]
    have hmul : P (E ∩ F) = P E * P F := by
      rw [hE_eq, hF_eq]
      exact hind_comp.measure_inter_preimage_eq_mul A₁ (Set.Iio c)
        (MeasurableSet.iInter fun j ↦ measurableSet_Iio.preimage (measurable_pi_apply j))
        measurableSet_Iio
    rw [hsplit, show P.real (E ∩ F) = P.real E * P.real F by
      simp [measureReal_def, hmul, ENNReal.toReal_mul], pow_succ]
    exact mul_le_mul ih (hblock m) measureReal_nonneg (pow_nonneg hρ m)

private lemma exists_block_tail_of_pos_prob (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hpos : 0 < P {ω | 0 < Z 0 ω}) {a b : ℝ} (hab : a < b) :
    ∃ (K : ℕ) (ρ : ℝ), 1 ≤ K ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ m : ℕ, P.real {ω | ((m * K : ℕ) : WithTop ℕ) ≤
        logSprtStoppingTime (partialSumProcess Z) a b ω} ≤ ρ ^ m := by
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ 0 < P {ω | δ ≤ Z 0 ω} := by
    by_contra! hzero
    have hU : {ω | 0 < Z 0 ω} = ⋃ n : ℕ, {ω | (1 / ((n : ℝ) + 1)) ≤ Z 0 ω} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun hω ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt hω; ⟨n, hn.le⟩,
        fun ⟨_, hn⟩ ↦ lt_of_lt_of_le (by positivity) hn⟩
    exact hpos.ne'
      (hU ▸ measure_iUnion_null fun _ ↦ nonpos_iff_eq_zero.mp (hzero _ (by positivity)))
  obtain ⟨δ, hδ, hp_pos⟩ := hex_δ
  let p : ℝ := P.real {ω | δ ≤ Z 0 ω}
  have hp_pos' : 0 < p := ENNReal.toReal_pos hp_pos.ne' (measure_ne_top P _)
  let K₀ : ℕ := Nat.ceil ((b - a) / δ)
  have hK₀_pos : 1 ≤ K₀ := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hab) hδ))
  have hK₀_ge : b - a ≤ (K₀ : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  let ρ : ℝ := 1 - p ^ K₀
  have hρ0 : 0 ≤ ρ := sub_nonneg.mpr (pow_le_one₀ hp_pos'.le (probReal_le_one _))
  have hρ1 : ρ < 1 := sub_lt_self 1 (pow_pos hp_pos' K₀)
  have hblock_le (j : ℕ) :
      P.real {ω | ∑ k ∈ Finset.range K₀, Z (j * K₀ + k) ω < b - a} ≤ ρ := by
    let G : Set Ω := ⋂ k ∈ Finset.range K₀, Z (j * K₀ + k) ⁻¹' Set.Ici δ
    have hsub : G ⊆ {ω | b - a ≤ ∑ k ∈ Finset.range K₀, Z (j * K₀ + k) ω} := fun ω hω ↦ by
      simp only [G, mem_iInter, Finset.mem_range, mem_preimage, mem_Ici] at hω
      exact hK₀_ge.trans ((by simp : (K₀ : ℝ) * δ = ∑ _k ∈ Finset.range K₀, δ).trans_le
        (Finset.sum_le_sum fun k hk ↦ hω k (Finset.mem_range.mp hk)))
    have hG_eq : G = ⋂ i ∈ Finset.Ico (j * K₀) (j * K₀ + K₀), Z i ⁻¹' Set.Ici δ := by
      ext ω; simp only [G, mem_iInter, Finset.mem_range, Finset.mem_Ico]
      refine ⟨fun h i hi ↦ ?_, fun h k hk ↦ h (j * K₀ + k)
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩⟩
      rw [← Nat.add_sub_of_le hi.1]; exact h (i - j * K₀) (by omega)
    have hPG : P G = (P {ω | δ ≤ Z 0 ω}) ^ K₀ := by
      rw [hG_eq, hindep.meas_biInter (fun _ _ ↦ measurableSet_Ici.preimage (comap_measurable _)),
        Finset.prod_congr rfl (fun i _ ↦ (hident i).measure_mem_eq measurableSet_Ici),
        Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]; rfl
    have hPG_real : P.real G = p ^ K₀ := by simp [p, measureReal_def, hPG, ENNReal.toReal_pow]
    have hcompl : {ω | ∑ k ∈ Finset.range K₀, Z (j * K₀ + k) ω < b - a} =
        {ω | b - a ≤ ∑ k ∈ Finset.range K₀, Z (j * K₀ + k) ω}ᶜ := by
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff, not_le]
    have hB_meas : MeasurableSet {ω | b - a ≤ ∑ k ∈ Finset.range K₀, Z (j * K₀ + k) ω} :=
      measurableSet_Ici.preimage (Finset.measurable_sum _ fun _ _ ↦ hZ _)
    rw [hcompl, probReal_compl_eq_one_sub hB_meas]
    linarith [measureReal_mono (μ := P) hsub]
  have hpow := block_tail_le_pow hZ hindep hblock_le hρ0
  refine ⟨2 * K₀, ρ, by omega, hρ0, hρ1, fun m ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hlt_idx : m * K₀ < m * (2 * K₀) := by have := Nat.pos_of_ne_zero hm; nlinarith
    have hsub_ev : {ω | ((m * (2 * K₀) : ℕ) : WithTop ℕ) ≤
        logSprtStoppingTime (partialSumProcess Z) a b ω} ⊆
        ⋂ j ∈ Finset.range m, {ω | ∑ k ∈ Finset.range K₀, Z (j * K₀ + k) ω < b - a} := by
      intro ω hω
      have hgt := lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlt_idx) hω
      simp only [mem_iInter, Finset.mem_range, mem_ofPred_eq]; intro j hj
      have hS0 : partialSumProcess Z (j * K₀) ω ∈ Set.Ioo a b :=
        mem_Ioo_of_lt_logSprtStoppingTime
          (lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.mul_le_mul_right K₀ hj.le)) hgt)
      have hS1 : partialSumProcess Z ((j + 1) * K₀) ω ∈ Set.Ioo a b :=
        mem_Ioo_of_lt_logSprtStoppingTime (lt_of_le_of_lt
          (WithTop.coe_le_coe.mpr (Nat.mul_le_mul_right K₀ (Nat.succ_le_of_lt hj))) hgt)
      rw [← partialSumProcess_block_sub]; linarith [hS0.1, hS1.2]
    exact (measureReal_mono hsub_ev).trans (hpow m)

/-- **Stein's geometric block-tail decay**: for i.i.d. real increments `Z` with
`P.real {ω | Z 0 ω = 0} < 1` and `a < b`, there exist `1 ≤ K` and `ρ ∈ [0, 1)` such that
`P.real {ω | ((m * K : ℕ) : WithTop ℕ) ≤ logSprtStoppingTime (partialSumProcess Z) a b ω} ≤ ρ ^ m`
for every `m : ℕ`. -/
theorem exists_block_tail_logSprtStoppingTime (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hZ0 : P.real {ω | Z 0 ω = 0} < 1) {a b : ℝ} (hab : a < b) :
    ∃ (K : ℕ) (ρ : ℝ), 1 ≤ K ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ m : ℕ, P.real {ω | ((m * K : ℕ) : WithTop ℕ) ≤
        logSprtStoppingTime (partialSumProcess Z) a b ω} ≤ ρ ^ m := by
  have hP_lt : P {ω | Z 0 ω = 0} < 1 := measureReal_eq_zero_lt_one_iff.mp hZ0
  have hne0_pos : 0 < P {ω | Z 0 ω ≠ 0} := by
    by_contra! hle
    exact hP_lt.ne ((prob_compl_eq_zero_iff ((measurableSet_singleton 0).preimage (hZ 0))).mp
      (nonpos_iff_eq_zero.mp hle))
  have hunion : {ω | Z 0 ω ≠ 0} = {ω | 0 < Z 0 ω} ∪ {ω | 0 < -Z 0 ω} := by
    ext ω; simp only [mem_ofPred_eq, mem_union, Left.neg_pos_iff]
    exact ne_iff_lt_or_gt.trans or_comm
  have hor : 0 < P {ω | 0 < Z 0 ω} ∨ 0 < P {ω | 0 < -Z 0 ω} := by
    by_contra! hboth
    have hle : P {ω | Z 0 ω ≠ 0} ≤ P {ω | 0 < Z 0 ω} + P {ω | 0 < -Z 0 ω} :=
      hunion ▸ measure_union_le (μ := P) {ω | 0 < Z 0 ω} {ω | 0 < -Z 0 ω}
    rw [nonpos_iff_eq_zero.mp hboth.1, nonpos_iff_eq_zero.mp hboth.2, add_zero] at hle
    exact hne0_pos.not_ge hle
  rcases hor with hpos | hneg
  · exact exists_block_tail_of_pos_prob hZ hindep hident hpos hab
  · let Z' : ℕ → Ω → ℝ := fun k ↦ Neg.neg ∘ Z k
    have hS_neg : partialSumProcess Z' = fun n ω ↦ -partialSumProcess Z n ω := by
      ext n ω; simp [Z', partialSumProcess_def, Finset.sum_neg_distrib]
    have hτ_eq : logSprtStoppingTime (partialSumProcess Z') (-b) (-a) =
        logSprtStoppingTime (partialSumProcess Z) a b := by rw [hS_neg, logSprtStoppingTime_neg]
    have hres := exists_block_tail_of_pos_prob (Z := Z') (fun k ↦ (hZ k).neg)
      (hindep.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg))
      (fun k ↦ (hident k).comp measurable_neg) hneg (neg_lt_neg hab)
    rwa [hτ_eq] at hres

private lemma measurable_logSprtStoppingTime_partialSumProcess (hZ : ∀ k, Measurable (Z k))
    (a b : ℝ) : Measurable (logSprtStoppingTime (partialSumProcess Z) a b) :=
  (isStoppingTime_logSprtStoppingTime
    (stronglyAdapted_partialSumProcess fun k ↦
      (measurable_prefixFiltration_succ Z hZ k).stronglyMeasurable) a b).measurable'

/-- **Stein's finite expected sample size (`< ⊤` form)**: for i.i.d. `Z` with
`P.real {ω | Z 0 ω = 0} < 1` and `a < b`, `logSprtStoppingTime` has finite `ℝ≥0∞` expectation. -/
theorem lintegral_logSprtStoppingTime_lt_top (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hZ0 : P.real {ω | Z 0 ω = 0} < 1) {a b : ℝ} (hab : a < b) :
    ∫⁻ ω, ENat.toENNReal (logSprtStoppingTime (partialSumProcess Z) a b ω) ∂P < ⊤ := by
  obtain ⟨K, ρ, hK, hρ0, hρ1, htail⟩ :=
    exists_block_tail_logSprtStoppingTime hZ hindep hident hZ0 hab
  let τ := logSprtStoppingTime (partialSumProcess Z) a b
  have htail_enn (m : ℕ) : P {ω | ((m * K : ℕ) : WithTop ℕ) ≤ τ ω} ≤ (ENNReal.ofReal ρ) ^ m := by
    rw [← ENNReal.ofReal_pow hρ0, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (htail m)
  have hgeom_lt : (∑' m : ℕ, (ENNReal.ofReal ρ) ^ m) < ⊤ := by
    rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top]
    exact tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hρ1)
  exact (lintegral_toENNReal_le_mul_tsum_measure_ge_mul P
    (measurable_logSprtStoppingTime_partialSumProcess hZ a b)
    (Nat.pos_of_ne_zero (by omega))).trans_lt ((mul_le_mul_right (tsum_le_tsum htail_enn)
      _).trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top K) hgeom_lt))

/-- **Stein's finite expected sample size (`≠ ⊤` form)**: `≠ ⊤` companion to
`lintegral_logSprtStoppingTime_lt_top`. -/
theorem lintegral_logSprtStoppingTime_ne_top (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hZ0 : P.real {ω | Z 0 ω = 0} < 1) {a b : ℝ} (hab : a < b) :
    ∫⁻ ω, ENat.toENNReal (logSprtStoppingTime (partialSumProcess Z) a b ω) ∂P ≠ ⊤ :=
  (lintegral_logSprtStoppingTime_lt_top hZ hindep hident hZ0 hab).ne

/-- **Stein's almost-sure termination (`∀ᵐ` form)**: for i.i.d. `Z` with
`P.real {ω | Z 0 ω = 0} < 1` and `a < b`, `logSprtStoppingTime (partialSumProcess Z) a b` is
`P`-a.e. finite. -/
theorem ae_ne_top_logSprtStoppingTime (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hZ0 : P.real {ω | Z 0 ω = 0} < 1) {a b : ℝ} (hab : a < b) :
    ∀ᵐ ω ∂P, logSprtStoppingTime (partialSumProcess Z) a b ω ≠ ⊤ := by
  filter_upwards [ae_lt_top ((measurable_of_countable _).comp
    (measurable_logSprtStoppingTime_partialSumProcess hZ a b))
    (lintegral_logSprtStoppingTime_ne_top hZ hindep hident hZ0 hab)] with ω hω htop
  exact hω.ne ((congrArg ENat.toENNReal htop).trans ENat.toENNReal_top)

/-- **Stein's almost-sure termination (unit-probability form)**: for i.i.d. `Z` with
`P.real {ω | Z 0 ω = 0} < 1` and `a < b`,
`P {ω | logSprtStoppingTime (partialSumProcess Z) a b ω < ⊤} = 1`. -/
theorem measure_logSprtStoppingTime_lt_top_eq_one (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hZ0 : P.real {ω | Z 0 ω = 0} < 1) {a b : ℝ} (hab : a < b) :
    P {ω | logSprtStoppingTime (partialSumProcess Z) a b ω < ⊤} = 1 := by
  have hmeas : MeasurableSet {ω | logSprtStoppingTime (partialSumProcess Z) a b ω < ⊤} :=
    measurableSet_Iio.preimage (measurable_logSprtStoppingTime_partialSumProcess hZ a b)
  rw [← prob_compl_eq_zero_iff hmeas]
  have hcompl : {ω | logSprtStoppingTime (partialSumProcess Z) a b ω < ⊤}ᶜ =
      {ω | ¬ logSprtStoppingTime (partialSumProcess Z) a b ω ≠ ⊤} := by
    ext ω; simp [lt_top_iff_ne_top]
  exact hcompl ▸ ae_iff.mp (ae_ne_top_logSprtStoppingTime hZ hindep hident hZ0 hab)

/-- **Stein's finite moments of all orders**: for i.i.d. `Z` with `P.real {ω | Z 0 ω = 0} < 1`,
`a < b`, and every `p : ℕ`, `(((logSprtStoppingTime ...).untopA : ℝ)) ^ p` is `P`-integrable. -/
theorem integrable_untopA_logSprtStoppingTime_pow (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hZ0 : P.real {ω | Z 0 ω = 0} < 1) {a b : ℝ} (hab : a < b) (p : ℕ) :
    Integrable
      (fun ω ↦ (((logSprtStoppingTime (partialSumProcess Z) a b ω).untopA : ℝ)) ^ p) P := by
  obtain ⟨K, ρ, hK, hρ0, hρ1, htail⟩ :=
    exists_block_tail_logSprtStoppingTime hZ hindep hident hZ0 hab
  let τ := logSprtStoppingTime (partialSumProcess Z) a b
  have hτ_meas := measurable_logSprtStoppingTime_partialSumProcess hZ a b
  refine ⟨((measurable_from_nat.comp hτ_meas.untopA).pow_const p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)]
  let A : ℕ → Set Ω := fun j ↦ {ω | ((j * K : ℕ) : WithTop ℕ) ≤ τ ω}
  have hA_meas (j : ℕ) : MeasurableSet (A j) := measurableSet_Ici.preimage hτ_meas
  let c : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal ((((j + 1) * K : ℝ)) ^ p)
  let g : ℕ → Ω → ℝ≥0∞ := fun j ω ↦ (A j).indicator (fun _ ↦ c j) ω
  have hdom : ∀ᵐ ω ∂P, ENNReal.ofReal ((((τ ω).untopA : ℝ)) ^ p) ≤ ∑' j : ℕ, g j ω := by
    filter_upwards [ae_ne_top_logSprtStoppingTime hZ hindep hident hZ0 hab] with ω hfin
    lift τ ω to ℕ using hfin with n hn
    let m : ℕ := n / K
    have hn_lt : n < (m + 1) * K := by
      calc n = K * m + n % K := (Nat.div_add_mod n K).symm
        _ < K * m + K := Nat.add_lt_add_left (Nat.mod_lt n (Nat.pos_of_ne_zero (by omega))) _
        _ = (m + 1) * K := by ring
    have hmem : ω ∈ A m := by
      change ((m * K : ℕ) : WithTop ℕ) ≤ τ ω
      rw [← hn]; exact WithTop.coe_le_coe.mpr (Nat.div_mul_le_self n K)
    have huntop : (((n : WithTop ℕ).untopA : ℝ)) = (n : ℝ) := rfl
    have hn_le : (n : ℝ) ≤ ((m : ℝ) + 1) * (K : ℝ) := by exact_mod_cast hn_lt.le
    calc ENNReal.ofReal ((((n : WithTop ℕ).untopA : ℝ)) ^ p)
        ≤ c m := by rw [huntop]; exact ENNReal.ofReal_le_ofReal (by gcongr)
      _ = g m ω := (Set.indicator_of_mem hmem (fun _ ↦ c m)).symm
      _ ≤ ∑' j : ℕ, g j ω := le_tsum (fun j ↦ g j ω) m
  calc ∫⁻ ω, ENNReal.ofReal ((((τ ω).untopA : ℝ)) ^ p) ∂P
      ≤ ∑' j : ℕ, ∫⁻ ω, g j ω ∂P := (lintegral_mono_ae hdom).trans_eq
        (lintegral_tsum fun j ↦ (measurable_const.indicator (hA_meas j)).aemeasurable)
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((((j + 1) * K : ℝ)) ^ p * ρ ^ j) := by
        refine tsum_le_tsum fun j ↦ ?_
        rw [lintegral_indicator_const (hA_meas j),
          ← ENNReal.ofReal_toReal (measure_ne_top P (A j)), ← measureReal_def,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (htail j) (by positivity))
    _ < ⊤ := (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_block_moment hρ0 hρ1)).symm.trans_lt ENNReal.ofReal_lt_top

/-- **Stein's Bochner integrability of the SPRT stopping time (`p = 1`)**: specialization of
`integrable_untopA_logSprtStoppingTime_pow` at `p = 1`. -/
theorem integrable_untopA_logSprtStoppingTime (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hZ0 : P.real {ω | Z 0 ω = 0} < 1) {a b : ℝ} (hab : a < b) :
    Integrable (fun ω ↦ ((logSprtStoppingTime (partialSumProcess Z) a b ω).untopA : ℝ)) P := by
  simpa only [pow_one] using integrable_untopA_logSprtStoppingTime_pow hZ hindep hident hZ0 hab 1

/-- **Stein's exponential termination theorem (`Measure` hypothesis, bundled)**: equivalent
`P {ω | Z 0 ω = 0} < 1` formulation bundling block-tail decay, finite expectation, almost-sure
termination, and finite polynomial moments of all orders. -/
theorem stein_sprt_exponential_termination_of_measure_lt_one (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hZ0 : P {ω | Z 0 ω = 0} < 1) {a b : ℝ} (hab : a < b) :
    (∃ (K : ℕ) (ρ : ℝ), 1 ≤ K ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ m : ℕ, P.real {ω | ((m * K : ℕ) : WithTop ℕ) ≤
        logSprtStoppingTime (partialSumProcess Z) a b ω} ≤ ρ ^ m) ∧
    ∫⁻ ω, ENat.toENNReal (logSprtStoppingTime (partialSumProcess Z) a b ω) ∂P < ⊤ ∧
    P {ω | logSprtStoppingTime (partialSumProcess Z) a b ω < ⊤} = 1 ∧
    ∀ p : ℕ, Integrable
      (fun ω ↦ (((logSprtStoppingTime (partialSumProcess Z) a b ω).untopA : ℝ)) ^ p) P := by
  have hreal : P.real {ω | Z 0 ω = 0} < 1 := measureReal_eq_zero_lt_one_iff.mpr hZ0
  exact ⟨exists_block_tail_logSprtStoppingTime hZ hindep hident hreal hab,
    lintegral_logSprtStoppingTime_lt_top hZ hindep hident hreal hab,
    measure_logSprtStoppingTime_lt_top_eq_one hZ hindep hident hreal hab,
    integrable_untopA_logSprtStoppingTime_pow hZ hindep hident hreal hab⟩

end SteinExponentialTermination

/-! ### Active `[Nontrivial]` SPRT and Stein termination witness on `ℕ → Bool` -/

section NontrivialWitness

private noncomputable def weightedBool (p q : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal q • Measure.dirac false

private lemma prob_weightedBool {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    IsProbabilityMeasure (weightedBool p q) :=
  ⟨by simp [weightedBool, ← ENNReal.ofReal_add hp hq, hpq]⟩

private noncomputable def sprtNullCoin : Measure Bool := weightedBool (1 / 3) (2 / 3)

private noncomputable def sprtAltCoin : Measure Bool := weightedBool (2 / 3) (1 / 3)

private instance : IsProbabilityMeasure sprtNullCoin :=
  prob_weightedBool (by norm_num) (by norm_num) (by norm_num)

private instance : IsProbabilityMeasure sprtAltCoin :=
  prob_weightedBool (by norm_num) (by norm_num) (by norm_num)

private lemma setIntegral_pi_sprtCoin (n : ℕ) (S : Set (Fin n → Bool)) :
    ∫ u in S, (∏ i : Fin n, if u i then (2 : ℝ) else 1 / 2)
      ∂Measure.pi (fun _ : Fin n ↦ sprtNullCoin) =
      (Measure.pi (fun _ : Fin n ↦ sprtAltCoin)).real S := by
  classical
  let ν₀ : Measure (Fin n → Bool) := Measure.pi (fun _ : Fin n ↦ sprtNullCoin)
  let ν₁ : Measure (Fin n → Bool) := Measure.pi (fun _ : Fin n ↦ sprtAltCoin)
  let g : (Fin n → Bool) → ℝ := fun u ↦ ∏ i : Fin n, if u i then (2 : ℝ) else 1 / 2
  have hsingle (u : Fin n → Bool) : ν₀.real {u} * g u = ν₁.real {u} := by
    rw [show ν₀.real {u} = ∏ i : Fin n, sprtNullCoin.real {u i} by
        simp [ν₀, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod],
      show ν₁.real {u} = ∏ i : Fin n, sprtAltCoin.real {u i} by
        simp [ν₁, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod],
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases u i <;>
      simp only [sprtNullCoin, sprtAltCoin, weightedBool, measureReal_def, add_apply, smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton _), mem_singleton_iff, Bool.true_eq_false,
        Bool.false_eq_true, not_false_eq_true, indicator_of_mem, indicator_of_notMem, Pi.one_apply,
        smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] <;> norm_num
  have hsum (ν : Measure (Fin n → Bool)) [IsFiniteMeasure ν] (f : (Fin n → Bool) → ℝ) :
      ∫ u in S, f u ∂ν = ∑ u : Fin n → Bool, S.indicator (fun u ↦ ν.real {u} * f u) u := by
    rw [← integral_indicator MeasurableSet.of_discrete, integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u ∈ S <;> simp [hu]
  change ∫ u in S, g u ∂ν₀ = ν₁.real S
  rw [hsum ν₀ g, show ν₁.real S = ∑ u : Fin n → Bool, S.indicator (fun u ↦ ν₁.real {u}) u by
    simpa using hsum ν₁ (fun _ ↦ 1)]
  exact Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u ∈ S <;> simp [hu, hsingle u]

private lemma infinitePi_map_fin_restrict (μ : Measure Bool) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (fun (ω : ℕ → Bool) (i : Fin n) ↦ ω i.val) =
      Measure.pi (fun _ : Fin n ↦ μ) := by
  have hind : iIndepFun (fun (i : Fin n) (ω : ℕ → Bool) ↦ ω i.val)
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ b ↦ b)
      (fun _ ↦ measurable_id)).precomp Fin.val_injective
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (measurable_pi_apply i.val).aemeasurable).mp hind]
  exact congrArg Measure.pi (funext fun i ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) i.val)

private lemma infinitePi_coord_iid (μ : Measure Bool) [IsProbabilityMeasure μ]
    {φ : Bool → ℝ} (hφ : Measurable φ) :
    iIndepFun (fun k (ω : ℕ → Bool) ↦ φ (ω k)) (Measure.infinitePi (fun _ : ℕ ↦ μ)) ∧
      ∀ k, IdentDistrib (fun ω : ℕ → Bool ↦ φ (ω k)) (fun ω : ℕ → Bool ↦ φ (ω 0))
        (Measure.infinitePi (fun _ : ℕ ↦ μ)) (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
  ⟨iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ ↦ φ) (fun _ ↦ hφ), fun k ↦
    (IdentDistrib.mk (measurable_pi_apply k).aemeasurable (measurable_pi_apply 0).aemeasurable
      ((Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) k).trans
        (Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0).symm)).comp hφ⟩

/-- Active `[Nontrivial]` witness on `ℕ → Bool` instantiating `sprtStoppingTime`,
`logSprtStoppingTime`, Wald's SPRT bounds (`3 / 32 ≤ α, β ≤ 1 / 4`), Stein's finite moments and
almost-sure termination, and a deterministic non-terminating path `τ ω = ⊤`. -/
theorem exists_nontrivial_sprt_and_stein_witness :
    Nontrivial (ℕ → Bool) ∧
      ∃ (P₀ P₁ : Measure (ℕ → Bool)) (Z L : ℕ → (ℕ → Bool) → ℝ) (hZ : ∀ k, Measurable (Z k)),
        IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
        StronglyAdapted (prefixFiltration Z hZ) L ∧
        (∀ k, IdentDistrib (Z k) (Z 0) P₀ P₀) ∧ iIndepFun Z P₀ ∧
        logSprtStoppingTime (partialSumProcess Z) (-(2 * Real.log 2)) (2 * Real.log 2) =
          sprtStoppingTime L (1 / 4) 4 ∧
        (∃ ω, sprtStoppingTime L (1 / 4) 4 ω = ⊤) ∧
        P₀ {ω | logSprtStoppingTime (partialSumProcess Z)
          (-(2 * Real.log 2)) (2 * Real.log 2) ω < ⊤} = 1 ∧
        P₁ {ω | logSprtStoppingTime (partialSumProcess Z)
          (-(2 * Real.log 2)) (2 * Real.log 2) ω < ⊤} = 1 ∧
        (∀ p : ℕ, Integrable (fun ω ↦ (((sprtStoppingTime L (1 / 4) 4 ω).untopA : ℝ)) ^ p) P₀) ∧
        3 / 32 ≤ P₀.real (sprtRejectSet L (1 / 4) 4) ∧
        P₀.real (sprtRejectSet L (1 / 4) 4) ≤ 1 / 4 ∧
        3 / 32 ≤ P₁.real (sprtAcceptSet L (1 / 4) 4) ∧
        P₁.real (sprtAcceptSet L (1 / 4) 4) ≤ 1 / 4 := by
  let P₀ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ sprtNullCoin)
  let P₁ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ sprtAltCoin)
  let φ : Bool → ℝ := fun b ↦ (if b then (1 : ℝ) else -1) * Real.log 2
  have hφ : Measurable φ := Measurable.of_discrete
  let Z : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ φ (ω k)
  have hZ : ∀ k, Measurable (Z k) := fun k ↦ hφ.comp (measurable_pi_apply k)
  let L : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ ∏ k ∈ Finset.range n, if ω k then (2 : ℝ) else 1 / 2
  have hexp_φ (b : Bool) : Real.exp (φ b) = if b then (2 : ℝ) else 1 / 2 := by
    cases b <;> simp only [φ, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, Real.exp_neg,
      Real.exp_log zero_lt_two]; norm_num
  have hL_exp (n : ℕ) (ω : ℕ → Bool) : L n ω = Real.exp (partialSumProcess Z n ω) := by
    rw [partialSumProcess_def]; dsimp [L, Z]; rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun k _ ↦ (hexp_φ (ω k)).symm
  have hℱ_adapted : StronglyAdapted (prefixFiltration Z hZ) L := fun n ↦
    (funext (hL_exp n)) ▸ Real.continuous_exp.comp_stronglyMeasurable
      (stronglyAdapted_partialSumProcess
        (fun k ↦ (measurable_prefixFiltration_succ Z hZ k).stronglyMeasurable) n)
  obtain ⟨hindep₀, hident₀⟩ := infinitePi_coord_iid sprtNullCoin hφ
  obtain ⟨hindep₁, hident₁⟩ := infinitePi_coord_iid sprtAltCoin hφ
  have hZ0_ne : {ω : ℕ → Bool | Z 0 ω = 0} = ∅ := by
    have hlog2_ne := Real.log_ne_zero_of_pos_of_ne_one zero_lt_two (by norm_num)
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, Z, φ, mul_eq_zero,
      hlog2_ne, or_false]; cases ω 0 <;> norm_num
  have hZ0_P₀ : P₀.real {ω | Z 0 ω = 0} < 1 := by simp [hZ0_ne]
  have hZ0_P₁ : P₁.real {ω | Z 0 ω = 0} < 1 := by simp [hZ0_ne]
  have hτ_eq : logSprtStoppingTime (partialSumProcess Z) (-(2 * Real.log 2)) (2 * Real.log 2) =
      sprtStoppingTime L (1 / 4) 4 := by
    have hb : Real.exp (2 * Real.log 2) = 4 := by
      rw [show (2 : ℝ) * Real.log 2 = Real.log 2 + Real.log 2 by ring,
        Real.exp_add, Real.exp_log zero_lt_two]; norm_num
    have ha : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by rw [Real.exp_neg, hb]; norm_num
    rw [logSprtStoppingTime_eq_sprtStoppingTime, ha, hb]; congr 1; ext n ω; exact (hL_exp n ω).symm
  have hab : -(2 * Real.log 2) < 2 * Real.log 2 := by have := Real.log_pos one_lt_two; linarith
  have hLR : ∀ n (F : Set (ℕ → Bool)), MeasurableSet[prefixFiltration Z hZ n] F →
      ∫ ω in F, L n ω ∂P₀ = P₁.real F := by
    intro n F hF
    let π : (ℕ → Bool) → (Fin n → Bool) := fun ω i ↦ ω i.val
    let g : (Fin n → Bool) → ℝ := fun u ↦ ∏ i : Fin n, if u i then (2 : ℝ) else 1 / 2
    have hπ_meas : Measurable π := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
    have hle_comap : prefixFiltration Z hZ n ≤ MeasurableSpace.comap π inferInstance := by
      refine iSup₂_le fun k hk ↦ Measurable.comap_le ?_
      change Measurable[MeasurableSpace.comap π inferInstance]
        ((fun u : Fin n → Bool ↦ φ (u ⟨k, hk⟩)) ∘ π)
      exact (hφ.comp (measurable_pi_apply (⟨k, hk⟩ : Fin n))).comp (comap_measurable π)
    obtain ⟨S, hS_meas, rfl⟩ := hle_comap F hF
    have hLg : L n = fun ω ↦ g (π ω) := funext fun ω ↦
      (Fin.prod_univ_eq_prod_range (fun k ↦ if ω k then (2 : ℝ) else 1 / 2) n).symm
    rw [hLg,
      ← setIntegral_map hS_meas Measurable.of_discrete.aestronglyMeasurable hπ_meas.aemeasurable,
      infinitePi_map_fin_restrict sprtNullCoin n, setIntegral_pi_sprtCoin n S,
      ← infinitePi_map_fin_restrict sprtAltCoin n, measureReal_def,
      Measure.map_apply hπ_meas hS_meas, ← measureReal_def]
  have hL_nn : ∀ n, 0 ≤ᵐ[P₀] L n := fun n ↦ Eventually.of_forall fun ω ↦ by
    rw [hL_exp]; exact (Real.exp_pos _).le
  have hstep_bds : ∀ ω, sprtStoppingTime L (1 / 4) 4 ω ≠ ⊤ →
      (1 / 2 : ℝ) * (1 / 4) ≤ stoppedValue L (sprtStoppingTime L (1 / 4) 4) ω ∧
        stoppedValue L (sprtStoppingTime L (1 / 4) 4) ω ≤ 2 * 4 := by
    intro ω hfin
    have hnot := stoppedValue_notMem_Ioo_of_ne_top hfin
    lift sprtStoppingTime L (1 / 4) 4 ω to ℕ using hfin with n hn
    rcases n with _ | m
    · rw [stoppedValue_of_eq hn.symm] at hnot; norm_num [L] at hnot
    · have hm := mem_Ioo_of_lt_sprtStoppingTime (hn ▸ WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m))
      rw [stoppedValue_of_eq hn.symm]; dsimp [L] at hm ⊢; rw [Finset.prod_range_succ]
      cases ω m <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hbnds := wald_sprt_overshoot_bounds_of_forall hℱ_adapted hL_nn hLR
    (A := 1 / 4) (B := 4) (γ_A := 1 / 2) (γ_B := 2) (by norm_num) (by norm_num) (by norm_num)
    (hτ_eq ▸ ae_ne_top_logSprtStoppingTime hZ hindep₀ hident₀ hZ0_P₀ hab)
    (hτ_eq ▸ ae_ne_top_logSprtStoppingTime hZ hindep₁ hident₁ hZ0_P₁ hab)
    (fun ω hω ↦ (hstep_bds ω hω.1).2) (fun ω hω ↦ (hstep_bds ω hω.1).1)
  have htop_path : ∃ ω : ℕ → Bool, sprtStoppingTime L (1 / 4) 4 ω = ⊤ := by
    refine ⟨fun k ↦ k % 2 = 0, sprtStoppingTime_eq_top_iff.mpr fun n ↦ ?_⟩
    have hpair : ∀ m : ℕ, partialSumProcess Z (2 * m) (fun k ↦ k % 2 = 0) = 0 ∧
        partialSumProcess Z (2 * m + 1) (fun k ↦ k % 2 = 0) = Real.log 2 := fun m ↦ by
      induction m with
      | zero => simp [Z, φ]
      | succ m ih =>
        have hodd : (2 * m + 1) % 2 = 1 := by omega
        have h1 : partialSumProcess Z (2 * (m + 1)) (fun k ↦ k % 2 = 0) = 0 := by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, partialSumProcess_succ, ih.2]
          simp [Z, φ, hodd]
        refine ⟨h1, ?_⟩; rw [partialSumProcess_succ, h1]; simp [Z, φ]
    rw [hL_exp]; rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [(hpair m).1, Real.exp_zero]; norm_num
    · rw [(hpair m).2, Real.exp_log zero_lt_two]; norm_num
  refine ⟨inferInstance, P₀, P₁, Z, L, hZ, inferInstance, inferInstance, hℱ_adapted,
    hident₀, hindep₀, hτ_eq, htop_path,
    measure_logSprtStoppingTime_lt_top_eq_one hZ hindep₀ hident₀ hZ0_P₀ hab,
    measure_logSprtStoppingTime_lt_top_eq_one hZ hindep₁ hident₁ hZ0_P₁ hab,
    fun p ↦ hτ_eq ▸ integrable_untopA_logSprtStoppingTime_pow hZ hindep₀ hident₀ hZ0_P₀ hab p,
    by linarith [hbnds.1.1, hbnds.2.2,
      measureReal_nonneg (μ := P₀) (s := sprtRejectSet L (1 / 4) 4)],
    measureReal_sprtRejectSet_le_one_div hℱ_adapted hL_nn hLR (1 / 4) (by norm_num),
    by linarith [hbnds.2.1, hbnds.1.2,
      measureReal_nonneg (μ := P₁) (s := sprtAcceptSet L (1 / 4) 4)],
    measureReal_sprtAcceptSet_le hℱ_adapted hL_nn hLR (by norm_num) 4⟩

end NontrivialWitness

end ProbabilityTheory
