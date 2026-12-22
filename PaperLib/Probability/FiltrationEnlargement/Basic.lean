module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Martingale.Convergence

/-!
# Filtration Enlargement: Joins, Completeness, Independence, and Immersion

Foundational theory for filtration joins (`ℱ ⊔ ℋ` and `⨆ k, ℱ k` via Mathlib's
`CompleteLattice (Filtration I mΩ)`), ambient null-completeness
(`(ambientNullAugmentation P).IsClosed`), zero-mean indicator criteria for independence,
martingale preservation, permanence of standard hypotheses, and immersion.

## Main declarations

* `MeasureTheory.Filtration.sup_apply`, `MeasureTheory.Filtration.iSup_apply`
* `MeasureTheory.Filtration.measurableSet_of_ae_eq_of_isClosed_ambientNullAugmentation`,
  `isClosed_ambientNullAugmentation_of_le`, `isClosed_ambientNullAugmentation_sup`,
  `isClosed_ambientNullAugmentation_iSup`, `isClosed_ambientNullAugmentation_rightCont`,
  `isClosed_ambientNullAugmentation_of_isComplete`,
  `isComplete_of_isClosed_ambientNullAugmentation`, `isComplete_sup`, `isComplete_iSup`,
  `SatisfiesStandardHypotheses`, `satisfiesStandardHypotheses_rightCont_ambientNullAugmentation`
* `ProbabilityTheory.prod_add_sub_prod_eq_sum_nonempty_powerset`,
  `indep_of_zero_mean_indicator_decomp₂`, `indep_of_ae_const_add_zero_mean_decomp₂`,
  `iIndep_of_zero_mean_indicator_decomp`, `measure_eq_of_zero_mean_indicator_decompᵢ`
* `MeasureTheory.condExp_sup_indep_eq`, `condExp_sup_indep_eq_of_le`,
  `Martingale.sup_left_of_indep`, `Martingale.sup_right_of_indep`, `Martingale.iSup_of_iIndep`
* `MeasureTheory.Filtration.isRightContinuous_iSup_of_iIndep`,
  `satisfiesStandardHypotheses_iSup_of_iIndep`, `isRightContinuous_sup_of_indep`,
  `satisfiesStandardHypotheses_sup_of_indep`
* `MeasureTheory.IsImmersed`, `isImmersed_iff`, `isImmersed_iff_le_and_condExp_ae_eq`,
  `isImmersed_sup_left_of_indep`, `isImmersed_sup_right_of_indep`, `isImmersed_iSup_of_iIndep`
* `MeasureTheory.fairCoinPairMeasure`, `coinCoordFiltration`, `coinPeekFiltration`,
  `exists_sup_satisfiesStandardHypotheses_and_isImmersed`, `exists_not_isImmersed_enlargement`

## Source correspondence

* Section 1: pointwise evaluation lemmas for `ℱ ⊔ ℋ` and `⨆ k, ℱ k`.
* Section 2: closure and bridge lemmas for `(ambientNullAugmentation P).IsClosed`,
  `Filtration.IsComplete`, and `SatisfiesStandardHypotheses`.
* Section 3: multilinear expansion, zero-mean independence criteria, and measure uniqueness on
  `⨆ k, m k`.
* Section 4: conditional expectation projection, martingale permanence, right-continuity and
  standard hypotheses joins, `IsImmersed`, and Brémaud–Yor equivalence.
* Section 5: `Fin 2 → Bool` non-vacuity and sharpness witnesses.
-/

@[expose] public section

open Filter MeasurableSpace ProbabilityTheory Set
open scoped Topology ENNReal

/-! ### 1. Pointwise evaluation of filtration joins -/

namespace MeasureTheory.Filtration

variable {Ω I κ : Type*} {mΩ : MeasurableSpace Ω}

section Joins

variable [Preorder I]

@[simp, grind =] theorem sup_apply (ℱ ℋ : Filtration I mΩ) (t : I) :
    (ℱ ⊔ ℋ) t = ℱ t ⊔ ℋ t := rfl

@[simp, grind =] theorem iSup_apply (ℱ : κ → Filtration I mΩ) (t : I) :
    (⨆ k, ℱ k) t = ⨆ k, ℱ k t := by
  change sSup (Set.range ℱ) t = ⨆ k, ℱ k t
  rw [sSup_def, ← Set.range_comp]
  rfl

end Joins

/-! ### 2. Ambient null-completeness and standard hypotheses -/

section Completeness
variable [Preorder I]

theorem measurableSet_of_ae_eq_of_isClosed_ambientNullAugmentation {ℱ : Filtration I mΩ}
    {P : Measure Ω} (hℱ : (ambientNullAugmentation P).IsClosed ℱ) {t : I} {s u : Set Ω}
    (hs : MeasurableSet s) (hu : MeasurableSet[ℱ t] u) (hsu : s =ᵐ[P] u) :
    MeasurableSet[ℱ t] s := by
  rw [← hℱ.closure_eq] at hu ⊢
  exact measurableSet_ambientNullAugmentation_congr P ℱ t hs hu hsu

theorem isClosed_ambientNullAugmentation_of_le {ℱ 𝒢 : Filtration I mΩ} {P : Measure Ω}
    (hle : ℱ ≤ 𝒢) (hℱ : (ambientNullAugmentation P).IsClosed ℱ) :
    (ambientNullAugmentation P).IsClosed 𝒢 :=
  (isClosed_ambientNullAugmentation_iff P 𝒢).mpr fun t _ hs hP ↦
    hle t _ ((isClosed_ambientNullAugmentation_iff P ℱ).mp hℱ t _ hs hP)

theorem isClosed_ambientNullAugmentation_sup {ℱ ℋ : Filtration I mΩ} {P : Measure Ω}
    (h : (ambientNullAugmentation P).IsClosed ℱ ∨ (ambientNullAugmentation P).IsClosed ℋ) :
    (ambientNullAugmentation P).IsClosed (ℱ ⊔ ℋ) :=
  h.elim (isClosed_ambientNullAugmentation_of_le le_sup_left)
    (isClosed_ambientNullAugmentation_of_le le_sup_right)

theorem isClosed_ambientNullAugmentation_iSup [Nonempty κ] {ℱ : κ → Filtration I mΩ}
    {P : Measure Ω} (hℱ : ∀ k, (ambientNullAugmentation P).IsClosed (ℱ k)) :
    (ambientNullAugmentation P).IsClosed (⨆ k, ℱ k) :=
  let ⟨k₀⟩ := ‹Nonempty κ›
  isClosed_ambientNullAugmentation_of_le (le_iSup ℱ k₀) (hℱ k₀)

theorem isClosed_ambientNullAugmentation_of_isComplete (ℱ : Filtration I mΩ) (P : Measure Ω)
    [ℱ.IsComplete P] : (ambientNullAugmentation P).IsClosed ℱ :=
  (isClosed_ambientNullAugmentation_iff P ℱ).mpr fun t _ _ hP ↦
    IsComplete.measurableSet_of_null hP t

theorem isComplete_of_isClosed_ambientNullAugmentation {ℱ : Filtration I mΩ} {P : Measure Ω}
    [P.IsComplete] (hℱ : (ambientNullAugmentation P).IsClosed ℱ) : ℱ.IsComplete P :=
  ⟨fun _ hs t ↦
    (isClosed_ambientNullAugmentation_iff P ℱ).mp hℱ t _
      (MeasureTheory.measurableSet_of_null hs) hs⟩

theorem isComplete_sup (ℱ ℋ : Filtration I mΩ) (P : Measure Ω)
    [ℱ.IsComplete P] : (ℱ ⊔ ℋ).IsComplete P :=
  ⟨fun _ hs t ↦ le_sup_left (a := ℱ) (b := ℋ) t _ (IsComplete.measurableSet_of_null hs t)⟩

theorem isComplete_iSup [Nonempty κ] (ℱ : κ → Filtration I mΩ) (P : Measure Ω)
    (hℱ : ∀ k, (ℱ k).IsComplete P) : (⨆ k, ℱ k).IsComplete P :=
  ⟨fun _ hs t ↦ let ⟨k₀⟩ := ‹Nonempty κ›; have := hℱ k₀
    le_iSup ℱ k₀ t _ (IsComplete.measurableSet_of_null hs t)⟩

end Completeness

section StandardHypotheses
variable [PartialOrder I]

theorem isClosed_ambientNullAugmentation_rightCont {ℱ : Filtration I mΩ} {P : Measure Ω}
    (hℱ : (ambientNullAugmentation P).IsClosed ℱ) :
    (ambientNullAugmentation P).IsClosed ℱ.rightCont :=
  isClosed_ambientNullAugmentation_of_le ℱ.le_rightCont hℱ

/-- A filtration satisfies the *standard hypotheses* for `P` iff right-continuous and ambient
null-complete (closed under `ambientNullAugmentation P`). -/
def SatisfiesStandardHypotheses (ℱ : Filtration I mΩ) (P : Measure Ω) : Prop :=
  ℱ.IsRightContinuous ∧ (ambientNullAugmentation P).IsClosed ℱ

@[simp, grind =] theorem satisfiesStandardHypotheses_iff (ℱ : Filtration I mΩ) (P : Measure Ω) :
    ℱ.SatisfiesStandardHypotheses P ↔
      ℱ.IsRightContinuous ∧ (ambientNullAugmentation P).IsClosed ℱ := Iff.rfl

/-- `(ambientNullAugmentation P ℱ).rightCont` unconditionally satisfies the standard hypotheses. -/
theorem satisfiesStandardHypotheses_rightCont_ambientNullAugmentation
    (ℱ : Filtration I mΩ) (P : Measure Ω) :
    (ambientNullAugmentation P ℱ).rightCont.SatisfiesStandardHypotheses P :=
  ⟨inferInstance,
    isClosed_ambientNullAugmentation_rightCont ((ambientNullAugmentation P).isClosed_closure ℱ)⟩

end StandardHypotheses
end MeasureTheory.Filtration

/-! ### 3. Multilinear indicator expansion and zero-mean independence -/

namespace ProbabilityTheory

open MeasureTheory

/-- Finite multilinear difference expansion over nonempty subsets `J ⊆ s`. -/
theorem prod_add_sub_prod_eq_sum_nonempty_powerset {κ α : Type*} [DecidableEq κ] [CommRing α]
    (s : Finset κ) (a b : κ → α) :
    (∏ k ∈ s, (a k + b k)) - ∏ k ∈ s, a k =
      ∑ J ∈ s.powerset.erase ∅, (∏ k ∈ s \ J, a k) * ∏ k ∈ J, b k := by
  have hprod : ∏ k ∈ s, (a k + b k) = ∑ J ∈ s.powerset, (∏ k ∈ s \ J, a k) * ∏ k ∈ J, b k := by
    simp_rw [add_comm (a _), Finset.prod_add, mul_comm]
  rw [hprod, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset s)]; simp

section ZeroMeanIndep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma integral_indicator_sub_real [IsProbabilityMeasure P]
    {A : Set Ω} (hA : MeasurableSet A) (c : ℝ) :
    ∫ ω, (A.indicator (1 : Ω → ℝ) ω - c) ∂P = P.real A - c := by
  rw [integral_sub (f := A.indicator (1 : Ω → ℝ)) (g := fun _ ↦ c)
    ((integrable_const (1 : ℝ)).indicator hA) (integrable_const _),
    integral_indicator_one hA, integral_const, smul_eq_mul, probReal_univ, one_mul]

private lemma finset_prod_indicator_one {κ : Type*} (s : Finset κ) (A : κ → Set Ω) (ω : Ω) :
    (∏ k ∈ s, (A k).indicator (1 : Ω → ℝ) ω) = (⋂ k ∈ s, A k).indicator (1 : Ω → ℝ) ω := by
  by_cases hω : ω ∈ ⋂ k ∈ s, A k
  · rw [Set.indicator_of_mem hω, Pi.one_apply]
    exact Finset.prod_eq_one fun k hk ↦ Set.indicator_of_mem (Set.mem_iInter₂.mp hω k hk) _
  · rw [Set.indicator_of_notMem hω]; simp only [Set.mem_iInter, not_forall] at hω
    obtain ⟨k, hk, hnk⟩ := hω; exact Finset.prod_eq_zero hk (Set.indicator_of_notMem hnk _)

private lemma indep_iff_iIndep_bool {m₁ m₂ : MeasurableSpace Ω} [IsProbabilityMeasure P] :
    Indep m₁ m₂ P ↔ iIndep (fun b : Bool ↦ bif b then m₁ else m₂) P := by
  refine ⟨fun hInd ↦ ?_, fun hInd ↦ hInd.indep (by decide : true ≠ false)⟩
  rw [iIndep_iff]; intro s A hA
  by_cases hT : true ∈ s <;> by_cases hF : false ∈ s
  · have hs : s = Finset.univ := by ext b; cases b <;> simp [hT, hF]
    subst hs; have hinter : (⋂ b ∈ (Finset.univ : Finset Bool), A b) = A true ∩ A false := by
      ext ω; simp [Bool.forall_bool, and_comm]
    rw [hinter, Fintype.prod_bool]
    exact (Indep_iff _ _ _).1 hInd _ _ (hA true (Finset.mem_univ _)) (hA false (Finset.mem_univ _))
  · simp [show s = {true} by ext b; cases b <;> simp [hT, hF]]
  · simp [show s = {false} by ext b; cases b <;> simp [hT, hF]]
  · simp [show s = ∅ by ext b; cases b <;> simp [hT, hF]]

/-- Mutual independence `iIndep m P` when centered indicator products of size `≥ 2` vanish. -/
theorem iIndep_of_zero_mean_indicator_decomp_two_le {κ : Type*} (m : κ → MeasurableSpace Ω)
    (hm : ∀ k, m k ≤ mΩ) [IsProbabilityMeasure P]
    (h : ∀ (J : Finset κ), 2 ≤ J.card → ∀ A : κ → Set Ω,
      (∀ k ∈ J, MeasurableSet[m k] (A k)) →
      ∫ ω, ∏ k ∈ J, ((A k).indicator (1 : Ω → ℝ) ω - P.real (A k)) ∂P = 0) :
    iIndep m P := by
  classical
  rw [iIndep_iff]; intro s A hA
  have hAm : ∀ k ∈ s, MeasurableSet (A k) := fun k hk ↦ hm k _ (hA k hk)
  have hdiff : P.real (⋂ k ∈ s, A k) - ∏ k ∈ s, P.real (A k) =
      ∑ J ∈ s.powerset.erase ∅, (∏ k ∈ s \ J, P.real (A k)) *
        ∫ ω, ∏ k ∈ J, ((A k).indicator (1 : Ω → ℝ) ω - P.real (A k)) ∂P := by
    have hpt : (fun ω ↦ (⋂ k ∈ s, A k).indicator (1 : Ω → ℝ) ω - ∏ k ∈ s, P.real (A k)) =
        fun ω ↦ ∑ J ∈ s.powerset.erase ∅, (∏ k ∈ s \ J, P.real (A k)) *
          ∏ k ∈ J, ((A k).indicator (1 : Ω → ℝ) ω - P.real (A k)) := by
      ext ω; rw [← finset_prod_indicator_one s A ω]
      simpa only [add_sub_cancel] using prod_add_sub_prod_eq_sum_nonempty_powerset s
        (fun k ↦ P.real (A k)) (fun k ↦ (A k).indicator (1 : Ω → ℝ) ω - P.real (A k))
    rw [← integral_indicator_sub_real (P := P) (Finset.measurableSet_biInter s hAm) _, hpt,
      integral_finsetSum]
    · exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
    · intro J hJ; have hJs : J ⊆ s := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hJ)
      refine ((integrable_const (1 : ℝ)).mono'
        (Finset.measurable_fun_prod J fun k hk ↦
          (measurable_one.indicator (hAm k (hJs hk))).sub measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)).const_mul _
      rw [Real.norm_eq_abs, Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ abs_le.mpr ?_
      have hp0 : 0 ≤ P.real (A k) := measureReal_nonneg
      have hp1 : P.real (A k) ≤ 1 := measureReal_le_one
      by_cases hω : ω ∈ A k <;> simp [hω] <;> linarith
  have hreal : P.real (⋂ k ∈ s, A k) = ∏ k ∈ s, P.real (A k) := sub_eq_zero.mp <| hdiff.trans <|
    Finset.sum_eq_zero fun J hJ ↦ by
      have hJs : J ⊆ s := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hJ)
      rcases eq_or_lt_of_le (Finset.one_le_card.mpr
          (Finset.ne_empty_iff_nonempty.mp (Finset.ne_of_mem_erase hJ))) with hc1 | hc2
      · obtain ⟨k₀, rfl⟩ := Finset.card_eq_one.mp hc1.symm
        have h0 : ∫ ω, ((A k₀).indicator (1 : Ω → ℝ) ω - P.real (A k₀)) ∂P = 0 := by
          simpa only [sub_self] using integral_indicator_sub_real (P := P)
            (hAm k₀ (hJs (Finset.mem_singleton_self k₀))) (P.real (A k₀))
        simp only [Finset.prod_singleton, h0, mul_zero]
      · rw [h J hc2 A fun k hk ↦ hA k (hJs hk), mul_zero]
  rw [← MeasureTheory.ofReal_measureReal (measure_ne_top P _), hreal,
    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ measureReal_nonneg]
  exact Finset.prod_congr rfl fun _ _ ↦ MeasureTheory.ofReal_measureReal (measure_ne_top P _)

/-- Mutual independence `iIndep m P` from vanishing expectations of nonempty finite centered
indicator products. -/
theorem iIndep_of_zero_mean_indicator_decomp {κ : Type*} (m : κ → MeasurableSpace Ω)
    (hm : ∀ k, m k ≤ mΩ) [IsProbabilityMeasure P]
    (h : ∀ (J : Finset κ), 1 ≤ J.card → ∀ A : κ → Set Ω,
      (∀ k ∈ J, MeasurableSet[m k] (A k)) →
      ∫ ω, ∏ k ∈ J, ((A k).indicator (1 : Ω → ℝ) ω - P.real (A k)) ∂P = 0) : iIndep m P :=
  iIndep_of_zero_mean_indicator_decomp_two_le m hm fun J hJ A hA ↦
    h J (Nat.le_trans (by decide) hJ) A hA

/-- Characterization of `iIndep m P` via vanishing centered indicator products. -/
theorem iIndep_iff_zero_mean_indicator_decomp {κ : Type*} (m : κ → MeasurableSpace Ω)
    (hm : ∀ k, m k ≤ mΩ) [IsProbabilityMeasure P] :
    iIndep m P ↔ ∀ (J : Finset κ), 1 ≤ J.card → ∀ A : κ → Set Ω,
      (∀ k ∈ J, MeasurableSet[m k] (A k)) →
      ∫ ω, ∏ k ∈ J, ((A k).indicator (1 : Ω → ℝ) ω - P.real (A k)) ∂P = 0 := by
  refine ⟨fun hInd J hJ A hA ↦ ?_, iIndep_of_zero_mean_indicator_decomp m hm⟩
  let X : J → Ω → ℝ := fun k ω ↦ (A k.val).indicator (1 : Ω → ℝ) ω - P.real (A k.val)
  have hXm : ∀ k : J, Measurable[m k.val] (X k) := fun k ↦
    (stronglyMeasurable_const.indicator (hA k.val k.property)).measurable.sub_const _
  have hXind : iIndepFun X P := by
    rw [iIndepFun_iff_iIndep]
    exact iIndep_of_iIndep_of_le (hInd.precomp Subtype.val_injective) fun k ↦ (hXm k).comap_le
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp hJ
  rw [show (fun ω ↦ ∏ k ∈ J, ((A k).indicator (1 : Ω → ℝ) ω - P.real (A k))) =
      fun ω ↦ ∏ k : J, X k ω by ext ω; exact (Finset.prod_coe_sort J _).symm,
    hXind.integral_fun_prod_eq_prod_integral fun k ↦
      ((hXm k).mono (hm k.val) le_rfl).aestronglyMeasurable]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨k₀, hk₀⟩ : J)) <| by
    simpa only [X, sub_self] using
      integral_indicator_sub_real (P := P) (hm k₀ _ (hA k₀ hk₀)) (P.real (A k₀))

/-- Binary $\sigma$-algebras are independent iff centered event indicators have zero covariance. -/
theorem indep_iff_zero_mean_indicator_decomp₂ {m₁ m₂ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) [IsProbabilityMeasure P] :
    Indep m₁ m₂ P ↔ ∀ A B, MeasurableSet[m₁] A → MeasurableSet[m₂] B →
      ∫ ω, (A.indicator (1 : Ω → ℝ) ω - P.real A) *
        (B.indicator (1 : Ω → ℝ) ω - P.real B) ∂P = 0 := by
  let mb : Bool → MeasurableSpace Ω := fun b ↦ bif b then m₁ else m₂
  have hmb : ∀ b, mb b ≤ mΩ := fun b ↦ by cases b <;> assumption
  refine ⟨fun hInd A B hA hB ↦ ?_, fun hCov ↦ indep_iff_iIndep_bool.mpr ?_⟩
  · simpa only [Fintype.prod_bool, Bool.cond_true, Bool.cond_false] using
      (iIndep_iff_zero_mean_indicator_decomp mb hmb).mp (indep_iff_iIndep_bool.mp hInd) Finset.univ
        (by decide) (fun b ↦ bif b then A else B) (fun b _ ↦ by cases b <;> assumption)
  · refine iIndep_of_zero_mean_indicator_decomp_two_le mb hmb fun J hJ A hA ↦ ?_
    have hJeq : J = Finset.univ := Finset.eq_univ_of_card J (le_antisymm (Finset.card_le_univ _) hJ)
    subst hJeq; simpa only [Fintype.prod_bool] using
      hCov (A true) (A false) (hA true (Finset.mem_univ _)) (hA false (Finset.mem_univ _))

theorem indep_of_zero_mean_indicator_decomp₂ {m₁ m₂ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) [IsProbabilityMeasure P]
    (h : ∀ A B, MeasurableSet[m₁] A → MeasurableSet[m₂] B →
      ∫ ω, (A.indicator (1 : Ω → ℝ) ω - P.real A) *
        (B.indicator (1 : Ω → ℝ) ω - P.real B) ∂P = 0) : Indep m₁ m₂ P :=
  (indep_iff_zero_mean_indicator_decomp₂ hm₁ hm₂).mpr h

/-- Independence from a.e. additive zero-mean orthogonal indicator decompositions. -/
theorem indep_of_ae_const_add_zero_mean_decomp₂ {m₁ m₂ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) [IsProbabilityMeasure P]
    (h : ∀ A B, MeasurableSet[m₁] A → MeasurableSet[m₂] B →
      ∃ (c₁ c₂ : ℝ) (M N : Ω → ℝ),
        A.indicator (1 : Ω → ℝ) =ᵐ[P] Function.const Ω c₁ + M ∧
        B.indicator (1 : Ω → ℝ) =ᵐ[P] Function.const Ω c₂ + N ∧
        ∫ ω, M ω ∂P = 0 ∧ ∫ ω, N ω ∂P = 0 ∧ ∫ ω, M ω * N ω ∂P = 0) :
    Indep m₁ m₂ P := by
  refine indep_of_zero_mean_indicator_decomp₂ hm₁ hm₂ fun A B hA hB ↦ ?_
  obtain ⟨c₁, c₂, M, N, hMA, hNB, hM0, hN0, hMN⟩ := h A B hA hB
  have hM_eq : M =ᵐ[P] fun ω ↦ A.indicator (1 : Ω → ℝ) ω - c₁ :=
    hMA.mono fun _ hω ↦ eq_sub_of_add_eq' hω.symm
  have hN_eq : N =ᵐ[P] fun ω ↦ B.indicator (1 : Ω → ℝ) ω - c₂ :=
    hNB.mono fun _ hω ↦ eq_sub_of_add_eq' hω.symm
  have hc₁ : c₁ = P.real A := by
    linarith [(integral_congr_ae hM_eq).trans (integral_indicator_sub_real (hm₁ A hA) c₁)]
  have hc₂ : c₂ = P.real B := by
    linarith [(integral_congr_ae hN_eq).trans (integral_indicator_sub_real (hm₂ B hB) c₂)]
  rw [← hMN]
  exact integral_congr_ae <| (hM_eq.and hN_eq).mono fun _ ⟨h1, h2⟩ ↦ by simp only [h1, h2, hc₁, hc₂]

/-- Uniqueness on `⨆ k, m k` under agreement on each `m k` and zero-mean indicator products. -/
theorem measure_eq_of_zero_mean_indicator_decompᵢ {κ : Type*} (m : κ → MeasurableSpace Ω)
    (hm : ∀ k, m k ≤ mΩ) {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hagree : ∀ k s, MeasurableSet[m k] s → P s = Q s)
    (hP : ∀ (J : Finset κ), 1 ≤ J.card → ∀ A : κ → Set Ω,
      (∀ k ∈ J, MeasurableSet[m k] (A k)) →
      ∫ ω, ∏ k ∈ J, ((A k).indicator (1 : Ω → ℝ) ω - P.real (A k)) ∂P = 0)
    (hQ : ∀ (J : Finset κ), 1 ≤ J.card → ∀ A : κ → Set Ω,
      (∀ k ∈ J, MeasurableSet[m k] (A k)) →
      ∫ ω, ∏ k ∈ J, ((A k).indicator (1 : Ω → ℝ) ω - Q.real (A k)) ∂Q = 0)
    {A : Set Ω} (hA : MeasurableSet[⨆ k, m k] A) : P A = Q A := by
  have hIndP := iIndep_of_zero_mean_indicator_decomp m hm hP
  have hIndQ := iIndep_of_zero_mean_indicator_decomp m hm hQ
  refine ext_on_measurableSpace_of_generate_finite mΩ
    (piiUnionInter (fun k ↦ {s : Set Ω | MeasurableSet[m k] s}) Set.univ) ?_ (iSup_le hm)
    (by rw [generateFrom_piiUnionInter_measurableSet m Set.univ]
        simp only [Set.mem_univ, iSup_pos])
    (isPiSystem_piiUnionInter _ (fun k ↦ @MeasurableSpace.isPiSystem_measurableSet Ω (m k))
      Set.univ) (by rw [measure_univ, measure_univ]) hA
  rintro _ ⟨J, _, f, hf, rfl⟩
  rw [hIndP.meas_biInter hf, hIndQ.meas_biInter hf]
  exact Finset.prod_congr rfl fun k hk ↦ hagree k (f k) (hf k hk)

end ZeroMeanIndep
end ProbabilityTheory

/-! ### 4. Conditional expectation projection, martingale preservation, & immersion -/

namespace MeasureTheory

section CondExpIndep

private lemma integrable_smul_of_ae_abs_le_one {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ω → ℝ} {g : Ω → E}
    (hf : AEStronglyMeasurable f P) (hbdd : ∀ᵐ ω ∂P, |f ω| ≤ 1) (hg : Integrable g P) :
    Integrable (f • g) P := by
  refine hg.norm.mono' (hf.smul hg.aestronglyMeasurable) (hbdd.mono fun ω hω ↦ ?_)
  dsimp; rw [norm_smul, Real.norm_eq_abs]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hω (norm_nonneg _)

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Under `Indep (⨆ s, ℱ s) (⨆ s, ℋ s) P`, conditioning an `AEStronglyMeasurable[⨆ s, ℱ s]`
observable on `(ℱ ⊔ ℋ) t` collapses to `ℱ t`. -/
theorem condExp_sup_indep_eq {I : Type*} [Preorder I] {ℱ ℋ : Filtration I mΩ}
    (hInd : Indep (⨆ s, ℱ s) (⨆ s, ℋ s) P) (t : I) {f : Ω → E}
    (hf : AEStronglyMeasurable[⨆ s, ℱ s] f P) :
    P[f | (ℱ ⊔ ℋ) t] =ᵐ[P] P[f | ℱ t] :=
  (indep_of_indep_of_le_right hInd (le_iSup ℋ t)).condExp_sup_eq
    (le_iSup ℱ t) (iSup_le ℱ.le) (ℋ.le t) hf

theorem condExp_sup_indep_eq_of_le {I : Type*} [Preorder I] {ℱ ℋ : Filtration I mΩ}
    {t T : I} (htT : t ≤ T) (hInd : Indep (ℱ T) (ℋ T) P) {f : Ω → E}
    (hf : AEStronglyMeasurable[ℱ T] f P) :
    P[f | (ℱ ⊔ ℋ) t] =ᵐ[P] P[f | ℱ t] :=
  (indep_of_indep_of_le_right hInd (ℋ.mono htT)).condExp_sup_eq
    (ℱ.mono htT) (ℱ.le T) (ℋ.le t) hf

end CondExpIndep

namespace Martingale

variable {Ω I E κ : Type*} [Preorder I] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem sup_left_of_indep {ℱ ℋ : Filtration I mΩ} {M : I → Ω → E}
    (hM : Martingale M ℱ P) (hInd : Indep (⨆ s, ℱ s) (⨆ s, ℋ s) P) :
    Martingale M (ℱ ⊔ ℋ) P :=
  ⟨fun t ↦ (hM.stronglyAdapted t).mono (le_sup_left (a := ℱ) (b := ℋ) t), fun {s t} hst ↦
    (condExp_sup_indep_eq hInd s
      ((hM.stronglyMeasurable t).mono (le_iSup ℱ t)).aestronglyMeasurable).trans
      (hM.condExp_ae_eq hst)⟩

theorem sup_right_of_indep {ℱ ℋ : Filtration I mΩ} {M : I → Ω → E}
    (hM : Martingale M ℋ P) (hInd : Indep (⨆ s, ℱ s) (⨆ s, ℋ s) P) :
    Martingale M (ℱ ⊔ ℋ) P := by
  rw [sup_comm]; exact hM.sup_left_of_indep hInd.symm

/-- A martingale for one member `ℱ k₀` of an `iIndep` family remains a martingale under `⨆ k, ℱ k`.
-/
theorem iSup_of_iIndep {ℱ : κ → Filtration I mΩ} {M : I → Ω → E}
    (hInd : iIndep (fun k ↦ ⨆ s, ℱ k s) P) (k₀ : κ) (hM : Martingale M (ℱ k₀) P) :
    Martingale M (⨆ k, ℱ k) P := by
  classical
  let ℋ : Filtration I mΩ := ⨆ k : {k : κ // k ≠ k₀}, ℱ k.val
  have hjoin : (⨆ k, ℱ k) = ℱ k₀ ⊔ ℋ := Filtration.ext <| funext fun t ↦ by
    simp only [Filtration.iSup_apply, Filtration.sup_apply, ℋ]
    refine le_antisymm (iSup_le fun k ↦ ?_)
      (sup_le (le_iSup (fun i ↦ ℱ i t) k₀) (iSup_le fun k ↦ le_iSup (fun i ↦ ℱ i t) k.val))
    by_cases hk : k = k₀
    · subst hk; exact le_sup_left
    · exact le_sup_right.trans' (le_iSup (fun j : {j : κ // j ≠ k₀} ↦ ℱ j.val t) ⟨k, hk⟩)
  have hInd_split : Indep (⨆ s, ℱ k₀ s) (⨆ s, ℋ s) P := by
    have hdisj := indep_iSup_of_disjoint (fun k ↦ iSup_le (ℱ k).le) hInd
      (disjoint_compl_right : Disjoint ({k₀} : Set κ) ({k₀} : Set κ)ᶜ)
    have hleft : (⨆ s, ℱ k₀ s) = ⨆ k ∈ ({k₀} : Set κ), ⨆ s, ℱ k s := by simp
    have hright : (⨆ s, ℋ s) = ⨆ k ∈ ({k₀} : Set κ)ᶜ, ⨆ s, ℱ k s := by
      simp only [ℋ, Filtration.iSup_apply]
      exact le_antisymm
        (iSup_le fun s ↦ iSup_le fun k ↦
          le_iSup₂_of_le k.val k.property (le_iSup (fun t ↦ (ℱ k.val : I → MeasurableSpace Ω) t) s))
        (iSup₂_le fun k hk ↦ iSup_le fun s ↦ le_iSup_of_le s
          (le_iSup (fun j : {j : κ // j ≠ k₀} ↦ (ℱ j.val : I → MeasurableSpace Ω) s) ⟨k, hk⟩))
    rwa [hleft, hright]
  rw [hjoin]; exact hM.sup_left_of_indep hInd_split

end Martingale

/-! #### Right-continuity and standard hypotheses under independent joins -/

namespace Filtration

private lemma setIntegral_eq_of_piiUnionInter {Ω κ : Type*} {m : κ → MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} (hm : (⨆ k, m k) ≤ mΩ)
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hrect : ∀ (K : Finset κ) (B : κ → Set Ω), (∀ k ∈ K, MeasurableSet[m k] (B k)) →
      ∫ ω in ⋂ k ∈ K, B k, f ω ∂P = ∫ ω in ⋂ k ∈ K, B k, g ω ∂P) :
    ∀ S, MeasurableSet[⨆ k, m k] S → ∫ ω in S, f ω ∂P = ∫ ω in S, g ω ∂P := by
  have huniv : ∫ ω, f ω ∂P = ∫ ω, g ω ∂P := by
    simpa only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, setIntegral_univ] using
      hrect ∅ (fun _ ↦ Set.univ) (fun _ h ↦ absurd h (Finset.notMem_empty _))
  refine MeasurableSpace.induction_on_inter (m := ⨆ k, m k)
    (C := fun T _ ↦ ∫ ω in T, f ω ∂P = ∫ ω in T, g ω ∂P)
    (by rw [generateFrom_piiUnionInter_measurableSet m Set.univ]
        simp only [Set.mem_univ, iSup_pos])
    (isPiSystem_piiUnionInter _ (fun k ↦ @MeasurableSpace.isPiSystem_measurableSet Ω (m k))
      Set.univ) (by simp only [Measure.restrict_empty, integral_zero_measure])
    (by rintro _ ⟨K, _, B, hB, rfl⟩; exact hrect K B hB)
    (fun T hTm hT ↦ by
      linarith [integral_add_compl (hm T hTm) hf, integral_add_compl (hm T hTm) hg])
    (fun T_seq hdisj hTm hT ↦
      (hasSum_integral_iUnion (fun i ↦ hm (T_seq i) (hTm i)) hdisj hf.integrableOn).unique <|
        (funext hT : (fun i ↦ ∫ ω in T_seq i, f ω ∂P) = fun i ↦ ∫ ω in T_seq i, g ω ∂P) ▸
          hasSum_integral_iUnion (fun i ↦ hm (T_seq i) (hTm i)) hdisj hg.integrableOn)

private lemma setIntegral_biInter_prod_of_iIndep {Ω κ : Type*} [DecidableEq κ]
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} {m : κ → MeasurableSpace Ω}
    (hm : ∀ k, m k ≤ mΩ) (hInd : iIndep m P) (J K : Finset κ) (B : κ → Set Ω)
    (hB : ∀ k ∈ K, MeasurableSet[m k] (B k)) (φ : κ → Ω → ℝ) (hφ : ∀ k, Measurable[m k] (φ k)) :
    ∫ ω in ⋂ k ∈ K, B k, (∏ k ∈ J, φ k ω) ∂P =
      ∏ k ∈ J ∪ K, ∫ ω in (if k ∈ K then B k else Set.univ),
        (if k ∈ J then φ k ω else 1) ∂P := by
  have : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  let D : κ → Set Ω := fun k ↦ if k ∈ K then B k else Set.univ
  let L : κ → Ω → ℝ := fun k ↦ (D k).indicator (fun ω ↦ if k ∈ J then φ k ω else 1)
  have hD : ∀ k, MeasurableSet[m k] (D k) := fun k ↦ by by_cases hk : k ∈ K <;> simp [D, hk, hB]
  have hLm : ∀ k, Measurable[m k] (L k) := fun k ↦ by
    by_cases hk : k ∈ J <;> simp only [L, hk, ↓reduceIte]
    · exact (hφ k).indicator (hD k)
    · exact (stronglyMeasurable_const.indicator (hD k)).measurable
  have hLind : iIndepFun (fun k : (J ∪ K : Finset κ) ↦ L k.val) P := by
    rw [iIndepFun_iff_iIndep]
    exact iIndep_of_iIndep_of_le (hInd.precomp Subtype.val_injective) fun k ↦ (hLm k.val).comap_le
  have hL_prod : (fun ω ↦ ∏ k : (J ∪ K : Finset κ), L k.val ω) =
      (⋂ k ∈ K, B k).indicator (fun ω ↦ ∏ k ∈ J, φ k ω) := by
    ext ω; rw [Finset.prod_coe_sort (J ∪ K) (fun k ↦ L k ω)]
    by_cases hω : ω ∈ ⋂ k ∈ K, B k
    · rw [Set.indicator_of_mem hω, Finset.prod_congr rfl (g := fun k ↦ if k ∈ J then φ k ω else 1)
        fun k _ ↦ by by_cases hk : k ∈ K <;> simp [L, D, hk, Set.mem_iInter₂.mp hω],
        Finset.prod_ite_mem, Finset.union_inter_cancel_left]
    · rw [Set.indicator_of_notMem hω]; simp only [Set.mem_iInter, not_forall] at hω
      obtain ⟨k, hk, hnk⟩ := hω
      exact Finset.prod_eq_zero (Finset.mem_union_right J hk) (by simp [L, D, hk, hnk])
  rw [← integral_indicator (Finset.measurableSet_biInter K fun k hk ↦ hm k _ (hB k hk)), ← hL_prod,
    hLind.integral_fun_prod_eq_prod_integral fun k ↦
      ((hLm k.val).mono (hm k.val) le_rfl).aestronglyMeasurable,
    Finset.prod_coe_sort (J ∪ K) (fun k ↦ ∫ ω, L k ω ∂P)]
  exact Finset.prod_congr rfl fun k _ ↦ integral_indicator (hm k _ (hD k))

private lemma integral_mul_condExp_prod_eq_setIntegral {Ω κ : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m m' : κ → MeasurableSpace Ω}
    (hm : ∀ k, m k ≤ mΩ) (hm' : ∀ k, m' k ≤ m k) (hInd : iIndep m P)
    (K : Finset κ) (C : κ → Set Ω) (hC : ∀ k ∈ K, MeasurableSet[m k] (C k))
    {A : Set Ω} (hAm : MeasurableSet A) :
    ∫ ω, A.indicator (1 : Ω → ℝ) ω * (∏ k ∈ K, P[(C k).indicator (1 : Ω → ℝ) | m' k] ω) ∂P =
      ∫ ω in ⋂ k ∈ K, C k, P[A.indicator (1 : Ω → ℝ) | ⨆ k, m' k] ω ∂P := by
  classical
  have : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  let f : Ω → ℝ := A.indicator (1 : Ω → ℝ)
  let g : Ω → ℝ := (⋂ k ∈ K, C k).indicator (1 : Ω → ℝ)
  let C' : κ → Set Ω := fun k ↦ if k ∈ K then C k else Set.univ
  have hC' : ∀ k, MeasurableSet[m k] (C' k) := fun k ↦ by by_cases hk : k ∈ K <;> simp [C', hk, hC]
  have hm'₀ : ∀ k, m' k ≤ mΩ := fun k ↦ (hm' k).trans (hm k)
  have hmS : (⨆ k, m' k) ≤ mΩ := iSup_le hm'₀
  have hSK : MeasurableSet (⋂ k ∈ K, C k) :=
    Finset.measurableSet_biInter K fun k hk ↦ hm k _ (hC k hk)
  have hf_int : Integrable f P := (integrable_const 1).indicator hAm
  have hg_int : Integrable g P := (integrable_const 1).indicator hSK
  have hsplit : P[g | ⨆ k, m' k] =ᵐ[P]
      fun ω ↦ ∏ k ∈ K, P[(C' k).indicator (1 : Ω → ℝ) | m' k] ω := by
    have hg_eq : g = fun ω ↦ ∏ k ∈ K, (C' k).indicator (1 : Ω → ℝ) ω := by
      ext ω; dsimp [g]; rw [← ProbabilityTheory.finset_prod_indicator_one K C ω]
      exact Finset.prod_congr rfl fun k hk ↦ by simp [C', hk]
    have hRHS_sm : StronglyMeasurable[⨆ k, m' k]
        (fun ω ↦ ∏ k ∈ K, P[(C' k).indicator (1 : Ω → ℝ) | m' k] ω) :=
      Finset.stronglyMeasurable_fun_prod K fun k _ ↦
        (stronglyMeasurable_condExp (m := m' k)).mono (le_iSup m' k)
    have hRHS_int : Integrable (fun ω ↦ ∏ k ∈ K, P[(C' k).indicator (1 : Ω → ℝ) | m' k] ω) P := by
      refine (integrable_const (1 : ℝ)).mono' (hRHS_sm.mono hmS).aestronglyMeasurable ?_
      have hb : ∀ k ∈ (K : Set κ), ∀ᵐ ω ∂P, |P[(C' k).indicator (1 : Ω → ℝ) | m' k] ω| ≤ 1 :=
        fun k _ ↦ ae_bdd_abs_condExp_of_ae_bdd_abs (Filter.Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ C' k <;> simp [hω])
      filter_upwards [(ae_ball_iff K.countable_toSet).mpr hb] with ω hω
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k hk ↦ hω k (Finset.mem_coe.mpr hk)
    have hset := setIntegral_eq_of_piiUnionInter hmS hRHS_int hg_int fun L B hB ↦ by
      rw [hg_eq, setIntegral_biInter_prod_of_iIndep hm hInd K L B (fun k hk ↦ hm' k _ (hB k hk))
        (fun k ↦ P[(C' k).indicator (1 : Ω → ℝ) | m' k])
        (fun k ↦ (stronglyMeasurable_condExp (m := m' k)).measurable.mono (hm' k) le_rfl),
        setIntegral_biInter_prod_of_iIndep hm hInd K L B (fun k hk ↦ hm' k _ (hB k hk))
          (fun k ↦ (C' k).indicator (1 : Ω → ℝ))
          (fun k ↦ (stronglyMeasurable_const.indicator (hC' k)).measurable)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      by_cases hkK : k ∈ K <;> by_cases hkL : k ∈ L <;> simp only [hkK, hkL, ↓reduceIte]
      · exact setIntegral_condExp (hm'₀ k) ((integrable_const 1).indicator (hm k _ (hC' k)))
          (hB k hkL)
      · simp only [setIntegral_univ]; exact integral_condExp (hm'₀ k)
    exact (ae_eq_condExp_of_forall_setIntegral_eq hmS hg_int
      (fun _ _ _ ↦ hRHS_int.integrableOn) (fun S hS _ ↦ hset S hS)
      hRHS_sm.aestronglyMeasurable).symm
  have hfg : Integrable (f * P[g | ⨆ k, m' k]) P := integrable_smul_of_ae_abs_le_one
    hf_int.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ A <;> simp [f, hω]) integrable_condExp
  have hgf : Integrable (P[f | ⨆ k, m' k] * g) P := by
    rw [show P[f | ⨆ k, m' k] * g = g • P[f | ⨆ k, m' k] by ext ω; simp [mul_comm]]
    exact integrable_smul_of_ae_abs_le_one hg_int.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ ⋂ k ∈ K, C k <;> simp [g, hω])
      integrable_condExp
  calc
    ∫ ω, f ω * (∏ k ∈ K, P[(C k).indicator (1 : Ω → ℝ) | m' k] ω) ∂P
        = ∫ ω, (f * P[g | ⨆ k, m' k]) ω ∂P := integral_congr_ae <| hsplit.mono fun ω hω ↦ by
          dsimp at hω ⊢; rw [hω]; congr 1
          exact Finset.prod_congr rfl fun k hk ↦ by simp [C', hk]
    _ = ∫ ω, (P[f * P[g | ⨆ k, m' k] | ⨆ k, m' k]) ω ∂P := (integral_condExp hmS).symm
    _ = ∫ ω, (P[f | ⨆ k, m' k] * P[g | ⨆ k, m' k]) ω ∂P := integral_congr_ae <|
        condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hfg hf_int
    _ = ∫ ω, (P[P[f | ⨆ k, m' k] * g | ⨆ k, m' k]) ω ∂P := (integral_congr_ae <|
        condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hgf hg_int).symm
    _ = ∫ ω, (P[f | ⨆ k, m' k] * g) ω ∂P := integral_condExp hmS
    _ = ∫ ω in ⋂ k ∈ K, C k, P[f | ⨆ k, m' k] ω ∂P := by
        rw [show P[f | ⨆ k, m' k] * g = (⋂ k ∈ K, C k).indicator P[f | ⨆ k, m' k] by
          ext ω; by_cases hω : ω ∈ ⋂ k ∈ K, C k <;> simp [g, hω], integral_indicator hSK]

/-- Under right-continuity of every `ℱ k`, ambient null-completeness of `⨆ k, ℱ k`, and mutual
independence `iIndep (fun k ↦ ⨆ s, ℱ k s) P`, `⨆ k, ℱ k` is right-continuous. -/
theorem isRightContinuous_iSup_of_iIndep {Ω I κ : Type*} [LinearOrder I] [TopologicalSpace I]
    [OrderTopology I] [FirstCountableTopology I] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : κ → Filtration I mΩ} [∀ k, (ℱ k).IsRightContinuous]
    (hComp : (ambientNullAugmentation P).IsClosed (⨆ k, ℱ k))
    (hInd : iIndep (fun k ↦ ⨆ s, ℱ k s) P) : (⨆ k, ℱ k).IsRightContinuous := by
  classical
  have : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  refine ⟨fun t A hA ↦ ?_⟩
  by_cases hne : (𝓝[>] t).NeBot
  swap; · rwa [rightCont_apply, ite_eq_right hne] at hA
  have hglb : IsGLB (Set.Ioi t) t :=
    isGLB_of_mem_closure (fun _ hx ↦ le_of_lt hx) (mem_closure_iff_nhdsWithin_neBot.mpr hne)
  obtain ⟨u, hanti, hu_gt, hlim, _⟩ := hglb.exists_seq_strictAnti_tendsto_of_notMem (lt_irrefl t)
    (hne.nonempty_of_mem self_mem_nhdsWithin)
  have hiInf : ∀ k, (⨅ n, ℱ k (u n)) = ℱ k t := fun k ↦ by
    refine le_antisymm ?_ (le_iInf fun n ↦ (ℱ k).mono (hu_gt n).le)
    conv_rhs => rw [← IsRightContinuous.eq (𝓕 := ℱ k), (ℱ k).rightCont_eq_of_neBot_nhdsGT t]
    refine le_iInf₂ fun s hts ↦ ?_
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hts)).exists
    exact iInf_le_of_le n ((ℱ k).mono hn.le)
  have hAm : MeasurableSet A := (⨆ k, ℱ k).rightCont.le t A hA
  have hAu0 : MeasurableSet[(⨆ k, ℱ k) (u 0)] A := (⨆ k, ℱ k).rightCont_le_of_lt (hu_gt 0) A hA
  let msup : κ → MeasurableSpace Ω := fun k ↦ ⨆ s, ℱ k s
  have hmsup : ∀ k, msup k ≤ mΩ := fun k ↦ iSup_le (ℱ k).le
  have hmsup_le : (⨆ k, msup k) ≤ mΩ := iSup_le hmsup
  let f : Ω → ℝ := A.indicator (1 : Ω → ℝ)
  have hf_int : Integrable f P := (integrable_const 1).indicator hAm
  have hf_bdd : ∀ᵐ ω ∂P, |f ω| ≤ 1 :=
    Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ A <;> simp [f, hω]
  have hall := setIntegral_eq_of_piiUnionInter hmsup_le integrable_condExp hf_int fun K C hC ↦ by
    have hconst : ∀ n : ℕ, ∫ ω in ⋂ k ∈ K, C k, f ω ∂P =
        ∫ ω, f ω * (∏ k ∈ K, P[(C k).indicator (1 : Ω → ℝ) | ℱ k (u n)] ω) ∂P := fun n ↦ by
      have hf_self : P[f | (⨆ k, ℱ k) (u n)] = f := condExp_of_stronglyMeasurable
        ((⨆ k, ℱ k).le (u n))
        (stronglyMeasurable_const.indicator ((⨆ k, ℱ k).rightCont_le_of_lt (hu_gt n) A hA)) hf_int
      have hm_eq := integral_mul_condExp_prod_eq_setIntegral hmsup
        (fun k ↦ le_iSup (ℱ k) (u n)) hInd K C hC hAm
      rw [← iSup_apply ℱ (u n)] at hm_eq
      change ∫ ω, f ω * _ ∂P = ∫ ω in ⋂ k ∈ K, C k, P[f | (⨆ k, ℱ k) (u n)] ω ∂P at hm_eq
      rw [hf_self] at hm_eq; exact hm_eq.symm
    have hF_aesm : ∀ n, AEStronglyMeasurable
        (fun ω ↦ f ω * ∏ k ∈ K, P[(C k).indicator (1 : Ω → ℝ) | ℱ k (u n)] ω) P := fun n ↦
      hf_int.aestronglyMeasurable.mul (Finset.stronglyMeasurable_fun_prod K fun k _ ↦
        (stronglyMeasurable_condExp (m₀ := mΩ) (m := ℱ k (u n))).mono
          ((ℱ k).le (u n))).aestronglyMeasurable
    have hF_bdd : ∀ n, ∀ᵐ ω ∂P,
        ‖f ω * ∏ k ∈ K, P[(C k).indicator (1 : Ω → ℝ) | ℱ k (u n)] ω‖ ≤ (1 : ℝ) := fun n ↦ by
      have hb : ∀ k ∈ (K : Set κ), ∀ᵐ ω ∂P,
          |P[(C k).indicator (1 : Ω → ℝ) | ℱ k (u n)] ω| ≤ 1 := fun k _ ↦
        ae_bdd_abs_condExp_of_ae_bdd_abs (Filter.Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ C k <;> simp [hω])
      filter_upwards [hf_bdd, (ae_ball_iff K.countable_toSet).mpr hb] with ω hfω hω
      rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, ← one_mul (1 : ℝ)]
      exact mul_le_mul hfω (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
        fun k hk ↦ hω k (Finset.mem_coe.mpr hk)) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
        zero_le_one
    have h_ae : ∀ᵐ ω ∂P, Tendsto
        (fun n ↦ f ω * ∏ k ∈ K, P[(C k).indicator (1 : Ω → ℝ) | ℱ k (u n)] ω)
        atTop (𝓝 (f ω * ∏ k ∈ K, P[(C k).indicator (1 : Ω → ℝ) | ℱ k t] ω)) := by
      have hlevy : ∀ k ∈ (K : Set κ), ∀ᵐ ω ∂P, Tendsto
          (fun n ↦ P[(C k).indicator (1 : Ω → ℝ) | ℱ k (u n)] ω)
          atTop (𝓝 (P[(C k).indicator (1 : Ω → ℝ) | ℱ k t] ω)) := fun k _ ↦ by
        simpa only [hiInf k] using tendsto_ae_condExp_iInf (μ := P)
          (fun i j hij ↦ (ℱ k).mono (hanti.antitone hij)) ((ℱ k).le (u 0))
          ((C k).indicator (1 : Ω → ℝ))
      filter_upwards [(ae_ball_iff K.countable_toSet).mpr hlevy] with ω hω
      exact tendsto_const_nhds.mul (tendsto_finsetProd K fun k hk ↦ hω k (Finset.mem_coe.mpr hk))
    have h_eq := tendsto_nhds_unique (tendsto_const_nhds.congr hconst)
      (tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_aesm
        (integrable_const (1 : ℝ)) hF_bdd h_ae)
    have ht_eq := integral_mul_condExp_prod_eq_setIntegral hmsup (fun k ↦ le_iSup (ℱ k) t)
      hInd K C hC hAm
    rw [← iSup_apply ℱ t] at ht_eq
    exact ht_eq.symm.trans h_eq.symm
  have hce : P[f | (⨆ k, ℱ k) t] =ᵐ[P] f :=
    (ae_eq_condExp_of_forall_setIntegral_eq hmsup_le hf_int
      (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun S hS _ ↦ hall S hS)
      ((stronglyMeasurable_condExp (m₀ := mΩ) (m := (⨆ k, ℱ k) t)).mono
        (by rw [iSup_apply]; exact iSup_mono fun k ↦ le_iSup (ℱ k) t)).aestronglyMeasurable).trans
      (EventuallyEq.of_eq <| condExp_of_stronglyMeasurable hmsup_le
        (stronglyMeasurable_const.indicator
          ((iSup_mono fun k ↦ le_iSup (ℱ k) (u 0)) A (by rwa [← iSup_apply])))
        hf_int)
  have hBm : MeasurableSet[(⨆ k, ℱ k) t] {ω | P[f | (⨆ k, ℱ k) t] ω = 1} :=
    (stronglyMeasurable_condExp (m₀ := mΩ) (m := (⨆ k, ℱ k) t)).measurable
      (measurableSet_singleton 1)
  exact measurableSet_of_ae_eq_of_isClosed_ambientNullAugmentation hComp hAm hBm <|
    hce.mono fun ω hω ↦ by
      change ω ∈ A ↔ P[f | (⨆ k, ℱ k) t] ω = 1; rw [hω]; by_cases h : ω ∈ A <;> simp [f, h]

/-- Permanence of standard hypotheses under nonempty mutually independent indexed joins. -/
theorem satisfiesStandardHypotheses_iSup_of_iIndep {Ω I κ : Type*} [LinearOrder I]
    [TopologicalSpace I] [OrderTopology I] [FirstCountableTopology I] [Nonempty κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : κ → Filtration I mΩ}
    (hℱ : ∀ k, (ℱ k).SatisfiesStandardHypotheses P)
    (hInd : iIndep (fun k ↦ ⨆ s, ℱ k s) P) : (⨆ k, ℱ k).SatisfiesStandardHypotheses P :=
  let hcomp := isClosed_ambientNullAugmentation_iSup fun k ↦ (hℱ k).2
  ⟨@isRightContinuous_iSup_of_iIndep Ω I κ _ _ _ _ mΩ P ℱ (fun k ↦ (hℱ k).1) hcomp hInd, hcomp⟩

/-- Under right-continuity of `ℱ` and `ℋ`, ambient null-completeness of `ℱ ⊔ ℋ`, and
independence of `⨆ s, ℱ s` and `⨆ s, ℋ s`, `ℱ ⊔ ℋ` is right-continuous. -/
theorem isRightContinuous_sup_of_indep {Ω I : Type*} [LinearOrder I] [TopologicalSpace I]
    [OrderTopology I] [FirstCountableTopology I] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ ℋ : Filtration I mΩ} [ℱ.IsRightContinuous] [ℋ.IsRightContinuous]
    (hComp : (ambientNullAugmentation P).IsClosed (ℱ ⊔ ℋ))
    (hInd : Indep (⨆ s, ℱ s) (⨆ s, ℋ s) P) :
    (ℱ ⊔ ℋ).IsRightContinuous := by
  by_cases hP0 : P Set.univ = 0
  · exact ⟨fun t A hA ↦ (isClosed_ambientNullAugmentation_iff P (ℱ ⊔ ℋ)).mp hComp t A
      ((ℱ ⊔ ℋ).rightCont.le t A hA)
      (le_antisymm ((measure_mono (Set.subset_univ A)).trans hP0.le) bot_le)⟩
  · have hP1 : P Set.univ = 1 := by
      have hu := (Indep_iff _ _ P).1 hInd Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
      rw [Set.inter_univ] at hu
      exact (ENNReal.mul_right_inj hP0 (measure_ne_top P _)).mp (hu.symm.trans (mul_one _).symm)
    have : IsProbabilityMeasure P := ⟨hP1⟩
    let pair : Bool → Filtration I mΩ := fun b ↦ bif b then ℱ else ℋ
    have hjoin : ℱ ⊔ ℋ = ⨆ b, pair b := by
      simp only [pair, iSup_bool_eq, Bool.cond_true, Bool.cond_false]
    have hrc : ∀ b : Bool, (pair b).IsRightContinuous := fun b ↦ by cases b <;> assumption
    have hiInd : iIndep (fun b : Bool ↦ ⨆ s, pair b s) P := by
      rw [show (fun b : Bool ↦ ⨆ s, pair b s) = fun b ↦ bif b then (⨆ s, ℱ s) else (⨆ s, ℋ s)
        from funext fun b ↦ by cases b <;> rfl]
      exact ProbabilityTheory.indep_iff_iIndep_bool.mp hInd
    rw [hjoin]; rw [hjoin] at hComp
    exact @isRightContinuous_iSup_of_iIndep Ω I Bool _ _ _ _ mΩ P pair hrc hComp hiInd

/-- Permanence of standard hypotheses under independent binary joins. -/
theorem satisfiesStandardHypotheses_sup_of_indep {Ω I : Type*} [LinearOrder I]
    [TopologicalSpace I] [OrderTopology I] [FirstCountableTopology I] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ ℋ : Filtration I mΩ}
    (hℱ : ℱ.SatisfiesStandardHypotheses P) (hℋ : ℋ.SatisfiesStandardHypotheses P)
    (hInd : Indep (⨆ s, ℱ s) (⨆ s, ℋ s) P) : (ℱ ⊔ ℋ).SatisfiesStandardHypotheses P :=
  let hComp := isClosed_ambientNullAugmentation_sup (Or.inl hℱ.2)
  ⟨@isRightContinuous_sup_of_indep Ω I _ _ _ _ mΩ P _ ℱ ℋ hℱ.1 hℋ.1 hComp hInd, hComp⟩

end Filtration

/-! #### Filtration immersion (Brémaud–Yor `(H)`-hypothesis) -/

section Immersion

variable {Ω I κ : Type*} [Preorder I] {mΩ : MeasurableSpace Ω}

/-- `ℱ` is *immersed* in `𝒢` under `P` (`(H)`-hypothesis) if every `ℝ`-valued `ℱ`-martingale is a
`𝒢`-martingale. -/
def IsImmersed (ℱ 𝒢 : Filtration I mΩ) (P : Measure Ω) : Prop :=
  ∀ M : I → Ω → ℝ, Martingale M ℱ P → Martingale M 𝒢 P

@[simp, grind =] theorem isImmersed_iff (ℱ 𝒢 : Filtration I mΩ) (P : Measure Ω) :
    IsImmersed ℱ 𝒢 P ↔ ∀ M : I → Ω → ℝ, Martingale M ℱ P → Martingale M 𝒢 P := Iff.rfl

theorem IsImmersed.martingale {ℱ 𝒢 : Filtration I mΩ} {P : Measure Ω}
    (h : IsImmersed ℱ 𝒢 P) {M : I → Ω → ℝ} (hM : Martingale M ℱ P) : Martingale M 𝒢 P := h M hM

theorem IsImmersed.refl (ℱ : Filtration I mΩ) (P : Measure Ω) : IsImmersed ℱ ℱ P := fun _ hM ↦ hM

theorem IsImmersed.trans {ℱ 𝒢 ℋ : Filtration I mΩ} {P : Measure Ω}
    (h₁ : IsImmersed ℱ 𝒢 P) (h₂ : IsImmersed 𝒢 ℋ P) : IsImmersed ℱ ℋ P :=
  fun _ hM ↦ h₂ _ (h₁ _ hM)

/-- Under a finite measure `P`, `IsImmersed ℱ 𝒢 P` implies `ℱ ≤ 𝒢`. -/
theorem IsImmersed.le {ℱ 𝒢 : Filtration I mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    (h : IsImmersed ℱ 𝒢 P) : ℱ ≤ 𝒢 := by
  intro t A hA
  let f : Ω → ℝ := A.indicator (1 : Ω → ℝ)
  have hMG : Martingale (fun s ↦ P[f | ℱ s]) 𝒢 P := h _ (martingale_condExp f ℱ P)
  have hself : P[f | ℱ t] = f := condExp_of_stronglyMeasurable (ℱ.le t)
    (stronglyMeasurable_const.indicator hA) ((integrable_const 1).indicator (ℱ.le t A hA))
  have hf_sm : StronglyMeasurable[𝒢 t] f := by simpa only [hself] using hMG.stronglyAdapted t
  rw [show A = f ⁻¹' {1} by ext ω; by_cases hω : ω ∈ A <;> simp [f, hω]]
  exact hf_sm.measurable (measurableSet_singleton (1 : ℝ))

/-- Immersion yields `P[f | 𝒢 s] =ᵐ[P] P[f | ℱ s]` for `s ≤ t` and integrable `ℱ t`-`f`. -/
theorem IsImmersed.condExp_ae_eq {ℱ 𝒢 : Filtration I mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    (h : IsImmersed ℱ 𝒢 P) {s t : I} (hst : s ≤ t) {f : Ω → ℝ}
    (hf : StronglyMeasurable[ℱ t] f) (hint : Integrable f P) :
    P[f | 𝒢 s] =ᵐ[P] P[f | ℱ s] := by
  simpa only [condExp_of_stronglyMeasurable (ℱ.le t) hf hint] using
    (h _ (martingale_condExp f ℱ P)).condExp_ae_eq hst

/-- Brémaud–Yor characterization: under a finite measure, `IsImmersed ℱ 𝒢 P` iff `ℱ ≤ 𝒢` and
`P[f | 𝒢 s] =ᵐ[P] P[f | ℱ s]` for all `s ≤ t` and integrable `ℱ t`-strongly measurable `f`. -/
theorem isImmersed_iff_le_and_condExp_ae_eq {ℱ 𝒢 : Filtration I mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] :
    IsImmersed ℱ 𝒢 P ↔ ℱ ≤ 𝒢 ∧ ∀ ⦃s t : I⦄, s ≤ t → ∀ ⦃f : Ω → ℝ⦄,
      StronglyMeasurable[ℱ t] f → Integrable f P → P[f | 𝒢 s] =ᵐ[P] P[f | ℱ s] :=
  ⟨fun h ↦ ⟨h.le, fun _ _ hst _ hf hint ↦ h.condExp_ae_eq hst hf hint⟩, fun ⟨hle, hce⟩ _ hM ↦
    ⟨fun t ↦ (hM.stronglyAdapted t).mono (hle t), fun hst ↦
      (hce hst (hM.stronglyMeasurable _) (hM.integrable _)).trans (hM.condExp_ae_eq hst)⟩⟩

theorem isImmersed_sup_left_of_indep {ℱ ℋ : Filtration I mΩ} {P : Measure Ω}
    (hInd : Indep (⨆ s, ℱ s) (⨆ s, ℋ s) P) :
    IsImmersed ℱ (ℱ ⊔ ℋ) P := fun _ hM ↦ hM.sup_left_of_indep hInd

theorem isImmersed_sup_right_of_indep {ℱ ℋ : Filtration I mΩ} {P : Measure Ω}
    (hInd : Indep (⨆ s, ℱ s) (⨆ s, ℋ s) P) :
    IsImmersed ℋ (ℱ ⊔ ℋ) P := fun _ hM ↦ hM.sup_right_of_indep hInd

theorem isImmersed_iSup_of_iIndep {ℱ : κ → Filtration I mΩ} {P : Measure Ω}
    (hInd : iIndep (fun k ↦ ⨆ s, ℱ k s) P) (k₀ : κ) :
    IsImmersed (ℱ k₀) (⨆ k, ℱ k) P := fun _ hM ↦ hM.iSup_of_iIndep hInd k₀

end Immersion

/-! ### 5. Non-vacuity and sharpness witnesses on `Fin 2 → Bool` -/

section CoinWitnesses

/-- Uniform Bernoulli product measure on two fair coins `Fin 2 → Bool`. -/
noncomputable def fairCoinPairMeasure : Measure (Fin 2 → Bool) :=
  Measure.pi fun _ : Fin 2 ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional unfolding lemma for `MeasureTheory.fairCoinPairMeasure`. -/
theorem fairCoinPairMeasure_def :
    fairCoinPairMeasure = Measure.pi fun _ : Fin 2 ↦
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ := rfl

instance instIsProbabilityMeasureFairCoinPairMeasure :
    IsProbabilityMeasure fairCoinPairMeasure := by dsimp [fairCoinPairMeasure]; infer_instance

/-- Every point of `Fin 2 → Bool` has strictly positive mass under `fairCoinPairMeasure`. -/
theorem fairCoinPairMeasure_singleton_ne_zero (ω : Fin 2 → Bool) :
    fairCoinPairMeasure {ω} ≠ 0 := by
  rw [fairCoinPairMeasure, Measure.pi_singleton]
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
  cases h : ω k
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
      (MeasurableSet.singleton false) Bool.false_ne_true.symm rfl]
    intro h0; have h1 := congrArg ENNReal.toReal h0; norm_num [unitInterval.symm] at h1
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
      (MeasurableSet.singleton true) rfl Bool.false_ne_true]
    intro h0; have h1 := congrArg ENNReal.toReal h0; norm_num at h1

/-- Discrete-time filtration revealing coin `k : Fin 2` at time `1`. -/
def coinCoordFiltration (k : Fin 2) :
    Filtration (Fin 2) (inferInstance : MeasurableSpace (Fin 2 → Bool)) where
  seq t := if t = 0 then ⊥ else MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω k) inferInstance
  mono' s t hst := by fin_cases s <;> fin_cases t <;> simp_all
  le' t := by split_ifs; · exact bot_le
              · exact (measurable_pi_apply k).comap_le

@[simp] theorem coinCoordFiltration_zero (k : Fin 2) : coinCoordFiltration k 0 = ⊥ := rfl

@[simp] theorem coinCoordFiltration_one (k : Fin 2) :
    coinCoordFiltration k 1 =
      MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω k) inferInstance := rfl

/-- Positive witness for `SatisfiesStandardHypotheses` and `IsImmersed` on `Fin 2 → Bool`. -/
theorem exists_sup_satisfiesStandardHypotheses_and_isImmersed :
    ∃ (ℱ ℋ : Filtration (Fin 2) (inferInstance : MeasurableSpace (Fin 2 → Bool))),
      (ℱ ⊔ ℋ).SatisfiesStandardHypotheses fairCoinPairMeasure ∧
        IsImmersed ℱ (ℱ ⊔ ℋ) fairCoinPairMeasure ∧
        IsImmersed ℋ (ℱ ⊔ ℋ) fairCoinPairMeasure := by
  have hiInd : iIndep (fun k : Fin 2 ↦ ⨆ t : Fin 2, coinCoordFiltration k t)
      fairCoinPairMeasure := by
    have hpi := (iIndepFun_pi (μ := fun _ : Fin 2 ↦
        ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)
        (X := fun _ b ↦ b) fun _ ↦ measurable_id.aemeasurable).iIndep
    exact iIndep_of_iIndep_of_le hpi fun k ↦ iSup_le fun t ↦ by fin_cases t <;> simp [bot_le]
  have hInd := hiInd.indep (by decide : (0 : Fin 2) ≠ 1)
  have hrc (k : Fin 2) : (coinCoordFiltration k).IsRightContinuous := ⟨fun t ↦ by
    fin_cases t
    · rw [Filtration.rightCont_eq_of_exists_gt _ ⟨1, by decide, by ext x; fin_cases x <;> simp⟩]
    · rw [Filtration.rightCont_eq_of_isMax _ (fun x _ ↦ by fin_cases x <;> decide)]⟩
  have hcomp (k : Fin 2) :
      (Filtration.ambientNullAugmentation fairCoinPairMeasure).IsClosed (coinCoordFiltration k) :=
    ((Filtration.ambientNullAugmentation fairCoinPairMeasure).isClosed_iff).mpr <|
      Filtration.ambientNullAugmentation_eq_self_of_forall_measure_eq_zero_eq_empty _ _ fun s _ hs ↦
        Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ fairCoinPairMeasure_singleton_ne_zero ω
          (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hω)).trans hs.le) bot_le)
  exact ⟨coinCoordFiltration 0, coinCoordFiltration 1,
    Filtration.satisfiesStandardHypotheses_sup_of_indep ⟨hrc 0, hcomp 0⟩ ⟨hrc 1, hcomp 1⟩ hInd,
    isImmersed_sup_left_of_indep hInd, isImmersed_sup_right_of_indep hInd⟩

/-- Lookahead filtration on `Fin 2 → Bool` revealing coin `0` at both `t = 0` and `t = 1`. -/
def coinPeekFiltration :
    Filtration (Fin 2) (inferInstance : MeasurableSpace (Fin 2 → Bool)) where
  seq _ := MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 0) inferInstance
  mono' _ _ _ := le_rfl
  le' _ := (measurable_pi_apply 0).comap_le

@[simp] theorem coinPeekFiltration_apply (t : Fin 2) :
    coinPeekFiltration t = MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 0) inferInstance := rfl

/-- Sharpness witness: a filtration enlargement `ℱ ≤ 𝒢` failing immersion (`¬ IsImmersed`). -/
theorem exists_not_isImmersed_enlargement :
    ∃ (ℱ 𝒢 : Filtration (Fin 2) (inferInstance : MeasurableSpace (Fin 2 → Bool))),
      ℱ ≤ 𝒢 ∧ ¬ IsImmersed ℱ 𝒢 fairCoinPairMeasure := by
  let g : Bool → ℝ := fun b ↦ if b then 1 else -1
  let f : (Fin 2 → Bool) → ℝ := fun ω ↦ g (ω 0)
  have hsm : StronglyMeasurable[coinCoordFiltration 0 1] f :=
    (Measurable.of_discrete (f := g)).comp (comap_measurable _) |>.stronglyMeasurable
  have hle : coinCoordFiltration 0 ≤ coinPeekFiltration := fun t s hs ↦ by
    fin_cases t
    · rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl <;> simp
    · exact hs
  refine ⟨coinCoordFiltration 0, coinPeekFiltration, hle, fun hImm ↦ ?_⟩
  have hce := (isImmersed_iff_le_and_condExp_ae_eq.mp hImm).2 (by decide : (0 : Fin 2) ≤ 1) hsm
    Integrable.of_finite
  have hL : fairCoinPairMeasure[f | coinPeekFiltration 0] = f :=
    condExp_of_stronglyMeasurable (coinPeekFiltration.le 0) hsm Integrable.of_finite
  have hint0 : ∫ ω, f ω ∂fairCoinPairMeasure = 0 := by
    have hmap := (measurePreserving_eval (fun _ : Fin 2 ↦
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) 0).map_eq
    have hcomp := (integral_map (μ := fairCoinPairMeasure) (φ := Function.eval 0) (f := g)
      (measurable_pi_apply 0).aemeasurable (Measurable.of_discrete.aestronglyMeasurable)).symm
    change ∫ ω, g (Function.eval 0 ω) ∂fairCoinPairMeasure = 0
    rw [hcomp, fairCoinPairMeasure, hmap, ProbabilityTheory.integral_bernoulliMeasure]; norm_num [g]
  rw [hL, coinCoordFiltration_zero, condExp_bot, hint0] at hce
  have hne : f (fun _ ↦ true) ≠ 0 := by simp [f, g]
  exact fairCoinPairMeasure_singleton_ne_zero (fun _ ↦ true) <|
    le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hne)).trans (ae_iff.mp hce).le) bot_le

end CoinWitnesses
end MeasureTheory
