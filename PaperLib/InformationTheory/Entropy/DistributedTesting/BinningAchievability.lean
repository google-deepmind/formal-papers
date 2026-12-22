module

public import PaperLib.InformationTheory.Entropy.DistributedTesting.Exponents
public import PaperLib.InformationTheory.Entropy.DistributedTesting.SteinRegime
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import PaperLib.InformationTheory.Entropy.DistributedTesting.Typicality
import PaperLib.Probability.LargeDeviations.Sanov
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Lattice.Nat
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Shimokawa–Han–Amari Unquantized Binning Achievability

Single-letter achievability theorem connecting the Shimokawa–Han–Amari no-quantization binning
exponent (`binningExponent` of `PaperLib.InformationTheory.Entropy.DistributedTesting.Exponents`)
with the operational Stein-regime maximum Type II error exponent (`maxExponent` of
`PaperLib.InformationTheory.Entropy.DistributedTesting.SteinRegime`) via random binning and
minimum empirical entropy decoding:

- `PaperLib.InformationTheory.binningExponent_le_maxExponent`:
  $E_{\mathrm{bin}}(P, Q, R) \le E(R)$ for every rate $R \ge H_P(X \mid Y)$.

## Main declarations

- `PaperLib.InformationTheory.binningExponent_le_maxExponent`

## References

* Shun Watanabe, *On Sub-optimality of Random Binning for Distributed Hypothesis Testing*,
  arXiv:2201.13005 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace PaperLib.InformationTheory

section Helpers

private def zipEquiv (X Y : Type*) (n : ℕ) :
    (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) where
  toFun z := (fun i ↦ (z i).1, fun i ↦ (z i).2)
  invFun xy i := (xy.1 i, xy.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma iidBlockPMF_sum_eq_pi_toReal {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : PMF (X × Y)) (n : ℕ) (S : Set (Fin n → X × Y)) [DecidablePred (· ∈ S)] :
    (∑ xy : (Fin n → X) × (Fin n → Y),
      if (fun i ↦ (xy.1 i, xy.2 i)) ∈ S then (iidBlockPMF P n xy).toReal else 0) =
      ((Measure.pi fun _ : Fin n ↦ P.toMeasure) S).toReal := by
  classical
  let T : Finset (Fin n → X × Y) := Finset.univ.filter (· ∈ S)
  have hS : S = (T : Set (Fin n → X × Y)) := by ext z; simp [T]
  let μ := Measure.pi fun _ : Fin n ↦ P.toMeasure
  have hmeas : (μ (T : Set (Fin n → X × Y))).toReal =
      ∑ z ∈ T, (μ {z}).toReal := by
    rw [← sum_measure_singleton]
    exact ENNReal.toReal_sum fun z _ ↦ measure_ne_top μ {z}
  have hiff : ∀ xy : (Fin n → X) × (Fin n → Y),
      ((fun i ↦ (xy.1 i, xy.2 i)) ∈ S) ↔ (fun i ↦ (xy.1 i, xy.2 i)) ∈ T := fun xy ↦ by
    simp [T]
  simp_rw [hiff]
  rw [hS, hmeas, Finset.sum_filter, ← (zipEquiv X Y n).sum_comp]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hz_mem : (fun i ↦ ((zipEquiv X Y n z).1 i, (zipEquiv X Y n z).2 i)) ∈ T ↔ z ∈ T := by
    simp [zipEquiv]
  have hz_S : z ∈ S ↔ z ∈ T := by simp [T]
  by_cases hz : z ∈ T
  · rw [ite_eq_left (hz_mem.mpr hz), ite_eq_left (hz_S.mpr hz), iidBlockPMF_apply]
    simp only [μ, Measure.pi_singleton, ENNReal.toReal_prod,
      P.toMeasure_apply_singleton _ (measurableSet_singleton _), zipEquiv, Equiv.coe_fn_mk]
  · rw [ite_eq_right (fun h ↦ hz (hz_mem.mp h)), ite_eq_right (fun h ↦ hz (hz_S.mp h))]

private lemma toReal_pi_preimage_le {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : PMF α) (n : ℕ) (Γ : Set (ProbabilityMeasure α)) {L : ℝ} (hL0 : 0 ≤ L)
    (hsan : ∀ σ ∈ Γ, ENNReal.ofReal L ≤ sanovRate (pmfToProb P) σ) :
    ((Measure.pi fun _ : Fin (n + 1) ↦ P.toMeasure)
      {z : Fin (n + 1) → α | empiricalMeasureOfFintype z ∈ Γ}).toReal ≤
      ((n + 2 : ℝ) ^ Fintype.card α) * Real.exp (-((n + 1 : ℝ)) * L) := by
  let μ := pmfToProb P
  have hpi := pi_preimage_empiricalMeasure_le μ n Γ
  have hinf_le : ENNReal.ofReal L ≤ sInf (sanovRate μ '' Γ) :=
    le_sInf fun r ⟨σ, hσ, hr⟩ ↦ hr ▸ hsan σ hσ
  have hbound :
      ((n + 2 : ℝ≥0∞) ^ Fintype.card α) *
        EReal.exp (-((n + 1 : ℝ) : EReal) * ((sInf (sanovRate μ '' Γ) : ℝ≥0∞) : EReal)) ≤
      ENNReal.ofReal (((n + 2 : ℝ) ^ Fintype.card α) * Real.exp (-((n + 1 : ℝ)) * L)) := by
    have hexp_le :
        EReal.exp (-((n + 1 : ℝ) : EReal) * ((sInf (sanovRate μ '' Γ) : ℝ≥0∞) : EReal)) ≤
          ENNReal.ofReal (Real.exp (-((n + 1 : ℝ)) * L)) := by
      rw [← EReal.exp_coe]
      refine EReal.exp_monotone ?_
      rw [mul_comm (-((n + 1 : ℝ) : EReal)), mul_comm (-((n + 1 : ℝ)))]
      have h1 : ((ENNReal.ofReal L : ℝ≥0∞) : EReal) ≤
          ((sInf (sanovRate μ '' Γ) : ℝ≥0∞) : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf_le
      have h2 : ((L : ℝ) : EReal) = ((ENNReal.ofReal L : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hL0]
      have h3 : (((L * -((n + 1 : ℝ)) : ℝ) : EReal)) =
          ((L : ℝ) : EReal) * (-((n + 1 : ℝ) : EReal)) := by
        rw [← EReal.coe_neg, ← EReal.coe_mul]
      rw [h3, h2]
      exact EReal.mul_le_mul_of_nonpos_right h1
        (by rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.mpr (by linarith))
    have hpow_eq : ((n + 2 : ℝ≥0∞) ^ Fintype.card α) =
        ENNReal.ofReal ((n + 2 : ℝ) ^ Fintype.card α) := by
      rw [ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_add (Nat.cast_nonneg n) (by norm_num),
        ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    rw [hpow_eq, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left hexp_le bot_le
  have htot := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hpi.trans hbound)
  rwa [ENNReal.toReal_ofReal (by positivity)] at htot

private lemma exists_good_of_sum_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (f g : ι → ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ i, 0 ≤ g i)
    (hf : ∑ i, f i ≤ (Fintype.card ι : ℝ) * A)
    (hg : ∑ i, g i ≤ (Fintype.card ι : ℝ) * B) :
    ∃ i : ι, f i ≤ 3 * A ∧ g i ≤ 3 * B := by
  classical
  let N : ℕ := Fintype.card ι
  have hN_pos : 0 < N := Fintype.card_pos
  let S₁ : Finset ι := Finset.univ.filter fun i ↦ 3 * A < f i
  let S₂ : Finset ι := Finset.univ.filter fun i ↦ 3 * B < g i
  have hS₁ : 3 * S₁.card ≤ N := by
    have h1 : (S₁.card : ℝ) * (3 * A) ≤ (N : ℝ) * A := by
      calc (S₁.card : ℝ) * (3 * A)
          = ∑ _i ∈ S₁, 3 * A := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S₁, f i := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2.le
        _ ≤ ∑ i : ι, f i := Finset.sum_le_univ_sum_of_nonneg hf0
        _ ≤ (N : ℝ) * A := hf
    have h2 : (S₁.card : ℝ) * 3 ≤ (N : ℝ) := by
      have : (S₁.card : ℝ) * 3 * A ≤ (N : ℝ) * A := by linarith
      exact le_of_mul_le_mul_right this hA
    exact_mod_cast (by linarith : 3 * (S₁.card : ℝ) ≤ (N : ℝ))
  have hS₂ : 3 * S₂.card ≤ N := by
    have h1 : (S₂.card : ℝ) * (3 * B) ≤ (N : ℝ) * B := by
      calc (S₂.card : ℝ) * (3 * B)
          = ∑ _i ∈ S₂, 3 * B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S₂, g i := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2.le
        _ ≤ ∑ i : ι, g i := Finset.sum_le_univ_sum_of_nonneg hg0
        _ ≤ (N : ℝ) * B := hg
    have h2 : (S₂.card : ℝ) * 3 ≤ (N : ℝ) := by
      have : (S₂.card : ℝ) * 3 * B ≤ (N : ℝ) * B := by linarith
      exact le_of_mul_le_mul_right this hB
    exact_mod_cast (by linarith : 3 * (S₂.card : ℝ) ≤ (N : ℝ))
  have hU : (S₁ ∪ S₂).card < N := by
    have h1 : 3 * (S₁ ∪ S₂).card < 3 * N := by
      calc 3 * (S₁ ∪ S₂).card
          ≤ 3 * (S₁.card + S₂.card) := Nat.mul_le_mul_left 3 (Finset.card_union_le S₁ S₂)
        _ = 3 * S₁.card + 3 * S₂.card := by ring
        _ ≤ N + N := Nat.add_le_add hS₁ hS₂
        _ < 3 * N := by omega
    omega
  have huniv : (Finset.univ : Finset ι).card = N := Finset.card_univ
  have hdiff_pos : 0 < (Finset.univ \ (S₁ ∪ S₂)).card := by
    rw [Finset.card_sdiff, Finset.inter_univ]; omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hi
  refine ⟨i, ?_, ?_⟩
  · by_contra hlt; push Not at hlt
    exact hi.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
  · by_contra hlt; push Not at hlt
    exact hi.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)

end Helpers

section BinningAchievability

variable {X Y : Type*}

private lemma card_filter_eq_apply_eq {α : Type*} [Fintype α] [DecidableEq α]
    (B : ℕ) {x₁ x₂ : α} (hx : x₁ ≠ x₂) :
    ((Finset.univ.filter fun f : α → Fin B ↦ f x₁ = f x₂).card : ℝ) * (B : ℝ) =
      (Fintype.card (α → Fin B) : ℝ) := by
  let S := Finset.univ.filter fun f : α → Fin B ↦ f x₁ = f x₂
  let φ : S ≃ ({a : α // a ≠ x₁} → Fin B) :=
    { toFun := fun ⟨f, _⟩ a ↦ f a.val
      invFun := fun g ↦
        ⟨fun a ↦ if h : a = x₁ then g ⟨x₂, hx.symm⟩ else g ⟨a, h⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      left_inv := fun ⟨f, hf⟩ ↦ by
        ext a
        have heq : f x₁ = f x₂ := (Finset.mem_filter.mp hf).2
        by_cases h : a = x₁
        · subst h; simp [heq]
        · simp [h]
      right_inv := fun g ↦ by
        ext ⟨a, ha⟩
        simp [ha] }
  have hcard_S : S.card = Fintype.card ({a : α // a ≠ x₁} → Fin B) := by
    rw [← Fintype.card_coe S]
    exact Fintype.card_congr φ
  have hcard_sub : Fintype.card {a : α // a ≠ x₁} + 1 = Fintype.card α := by
    have h1 := Fintype.card_subtype_compl (fun a : α ↦ a = x₁)
    have h2 : Fintype.card {a : α // a = x₁} = 1 := Fintype.card_unique
    have h3 : Fintype.card {a : α // a = x₁} ≤ Fintype.card α := Fintype.card_subtype_le _
    change Fintype.card {a : α // ¬a = x₁} + 1 = Fintype.card α
    omega
  have hpow : S.card * B = Fintype.card (α → Fin B) := by
    rw [hcard_S, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
      ← pow_succ, hcard_sub]
  exact_mod_cast hpow

private lemma binningExponent_le_maxExponent_of_lt [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P Q : PMF (X × Y)) {R : ℝ} (hR : pmfCondEntropy P < R) :
    binningExponent P Q R ≤ maxExponent P Q R := by
  classical
  have hne_xy : Nonempty (X × Y) := P.support_nonempty.nonempty
  have _ : Nonempty X := ⟨hne_xy.some.1⟩
  have _ : Nonempty Y := ⟨hne_xy.some.2⟩
  have hR_nn : 0 ≤ R := (pmfCondEntropy_nonneg P).trans hR.le
  refine le_of_forall_lt fun a₀ ha₀ ↦ ?_
  obtain ⟨a, ha₀_lt, ha⟩ := exists_between ha₀
  have ha_top : a ≠ ∞ := ne_top_of_lt ha
  set E : ℝ := a.toReal
  have hE_nn : 0 ≤ E := ENNReal.toReal_nonneg
  have ha_eq : a = ENNReal.ofReal E := (ENNReal.ofReal_toReal ha_top).symm
  have ha_kl : a < klDiv P.toMeasure Q.toMeasure :=
    ha.trans_le (binningExponent_le_klDiv P Q R)
  let I_inf : ℝ≥0∞ :=
    ⨅ P' ∈ noQuantBinningConstraintSet P, klDiv P'.toMeasure Q.toMeasure
  have ha_bin : a < I_inf + ENNReal.ofReal (R - pmfCondEntropy P) := by
    have h1 := ha.trans_le (min_le_right _ _)
    rwa [max_eq_left (sub_pos.mpr hR).le] at h1
  set gap₁ : ℝ := R - pmfCondEntropy P
  have hgap₁_pos : 0 < gap₁ := sub_pos.mpr hR
  set gap₂ : ℝ := if klDiv P.toMeasure Q.toMeasure = ∞ then 1
    else (klDiv P.toMeasure Q.toMeasure).toReal - E
  have hgap₂_pos : 0 < gap₂ := by
    dsimp only [gap₂]
    split_ifs with htop
    · exact zero_lt_one
    · have hlt : E < (klDiv P.toMeasure Q.toMeasure).toReal := by
        by_contra hle; push Not at hle
        exact ha_kl.not_ge (by
          rw [ha_eq, ← ENNReal.ofReal_toReal htop]
          exact ENNReal.ofReal_le_ofReal hle)
      linarith
  set gap₃ : ℝ := if I_inf = ∞ then 1 else I_inf.toReal + gap₁ - E
  have hgap₃_pos : 0 < gap₃ := by
    dsimp only [gap₃]
    split_ifs with htop
    · exact zero_lt_one
    · have hlt : E < I_inf.toReal + gap₁ := by
        by_contra hle; push Not at hle
        have hsum_eq : I_inf + ENNReal.ofReal gap₁ =
            ENNReal.ofReal (I_inf.toReal + gap₁) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal htop]
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hgap₁_pos.le]
        exact ha_bin.not_ge (by
          rw [ha_eq, hsum_eq]
          exact ENNReal.ofReal_le_ofReal hle)
      linarith
  set Δ : ℝ := min (gap₁ / 4) (min (gap₂ / 4) (gap₃ / 4))
  have hΔ_pos : 0 < Δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hΔ1 : 4 * Δ ≤ gap₁ := by
    have := min_le_left (gap₁ / 4) (min (gap₂ / 4) (gap₃ / 4)); linarith
  have hΔ2 : 4 * Δ ≤ gap₂ := by
    have := (min_le_right (gap₁ / 4) _).trans (min_le_left (gap₂ / 4) (gap₃ / 4)); linarith
  have hΔ3 : 4 * Δ ≤ gap₃ := by
    have := (min_le_right (gap₁ / 4) _).trans (min_le_right (gap₂ / 4) (gap₃ / 4)); linarith
  set L₁ : ℝ := E + Δ
  have hEL₁ : E < L₁ := by linarith
  set L₂ : ℝ := if I_inf = ∞ then E + 1 else I_inf.toReal - Δ
  have hEL₂ : E < L₂ + (R - Δ) - (pmfCondEntropy P + Δ) := by
    dsimp only [L₂, gap₁, gap₃] at hΔ1 hΔ3 ⊢
    split_ifs at hΔ3 ⊢ <;> linarith
  let μP := pmfToProb P
  let μQ := pmfToProb Q
  let p : X × Y → ℝ := probToVec μP
  let q : X × Y → ℝ := probToVec μQ
  let pX : X → ℝ := probToVec (pmfToProb (P.map Prod.fst))
  let pY : Y → ℝ := probToVec (pmfToProb (P.map Prod.snd))
  let F₁ : ℕ → Set (X × Y → ℝ) := fun k ↦
    simplexSet (X × Y) ∩ vecTypicalSet p (1 / (k + 1 : ℝ)) ∩
      {w : X × Y → ℝ | ∀ z, q z = 0 → w z = 0}
  have hF₁_closed : ∀ k, IsClosed (F₁ k) := fun k ↦ by
    refine ((isClosed_simplexSet (X × Y)).inter
      (isClosed_vecTypicalSet p (1 / (k + 1 : ℝ)))).inter ?_
    rw [show {w : X × Y → ℝ | ∀ z, q z = 0 → w z = 0} =
        ⋂ z : X × Y, {w : X × Y → ℝ | q z = 0 → w z = 0} by ext; simp]
    refine isClosed_iInter fun z ↦ ?_
    by_cases hqz : q z = 0
    · simp only [hqz, true_implies]
      exact isClosed_eq (continuous_apply z) continuous_const
    · simp only [hqz, false_implies, Set.ofPred_true, isClosed_univ]
  have hF₁_sub : ∀ k, F₁ k ⊆ simplexSet (X × Y) := fun k ↦
    Set.inter_subset_left.trans Set.inter_subset_left
  have hF₁_anti : Antitone F₁ := fun i j hij w ⟨⟨h1, h2⟩, h3⟩ ↦
    ⟨⟨h1, fun z ↦ (h2.1 z).trans (by gcongr), h2.2⟩, h3⟩
  have hF₁_iInter : ⋂ k, F₁ k = {w : X × Y → ℝ | w = p ∧ ∀ z, q z = 0 → w z = 0} := by
    ext w
    simp only [F₁, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun hw ↦ ⟨funext fun z ↦ ?_, (hw 0).2⟩, ?_⟩
    · refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      exact ((hw k).1.2.1 z).trans hk.le
    · rintro ⟨rfl, hsupp⟩ k
      exact ⟨⟨probToVec_mem_simplexSet μP,
        fun z ↦ by simp only [sub_self, abs_zero, one_div, inv_nonneg]; positivity,
        fun z hz ↦ by simp [hz]⟩, hsupp⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, ∀ w ∈ F₁ k₁, L₁ < discreteKLDiv w q := by
    refine exists_forall_lt_of_iInter q F₁ hF₁_closed hF₁_sub
      (fun _ _ hw ↦ hw.2) hF₁_anti (L := L₁) ?_
    rw [hF₁_iInter]
    rintro w ⟨rfl, hsupp⟩
    have hkl_eq : klDiv P.toMeasure Q.toMeasure = ENNReal.ofReal (discreteKLDiv p q) := by
      have h1 : P.toMeasure =
          (probOfVec p (probToVec_nonneg μP) (probToVec_sum_eq_one μP)).toMeasure :=
        (toMeasure_probOfVec_probToVec μP).symm
      have h2 : Q.toMeasure =
          (probOfVec q (probToVec_nonneg μQ) (probToVec_sum_eq_one μQ)).toMeasure :=
        (toMeasure_probOfVec_probToVec μQ).symm
      rw [h1, h2]
      exact klDiv_probOfVec_eq_discreteKLDiv p q (probToVec_nonneg μP) (probToVec_sum_eq_one μP)
        (probToVec_nonneg μQ) (probToVec_sum_eq_one μQ) hsupp
    have hne_top : klDiv P.toMeasure Q.toMeasure ≠ ∞ := by
      rw [hkl_eq]; exact ENNReal.ofReal_ne_top
    have hvec_nn : 0 ≤ discreteKLDiv p q :=
      discreteKLDiv_nonneg (probToVec_mem_simplexSet μP).1 (probToVec_mem_simplexSet μQ).1
        (probToVec_mem_simplexSet μP).2 (probToVec_mem_simplexSet μQ).2 hsupp
    have htoReal : (klDiv P.toMeasure Q.toMeasure).toReal = discreteKLDiv p q := by
      rw [hkl_eq, ENNReal.toReal_ofReal hvec_nn]
    have hgap₂_eq : gap₂ = discreteKLDiv p q - E := by
      dsimp only [gap₂]; rw [ite_eq_right (fun h ↦ hne_top h), htoReal]
    dsimp only [L₁]; linarith
  let G : ℕ → Set (X × Y → ℝ) := fun k ↦
    simplexSet (X × Y) ∩
    {w | (fun x ↦ ∑ y, w (x, y)) ∈
      vecTypicalSet pX ((Fintype.card Y : ℝ) * (1 / (k + 1 : ℝ)))} ∩
    {w | (fun y ↦ ∑ x, w (x, y)) ∈
      vecTypicalSet pY ((Fintype.card X : ℝ) * (1 / (k + 1 : ℝ)))} ∩
    {w | pmfCondEntropy P - 1 / (k + 1 : ℝ) ≤
      vecEntropy w - vecEntropy (fun y ↦ ∑ x, w (x, y))} ∩
    {w | ∀ z, q z = 0 → w z = 0}
  have hG_closed : ∀ k, IsClosed (G k) := fun k ↦ by
    refine ((((isClosed_simplexSet (X × Y)).inter
      ((isClosed_vecTypicalSet pX _).preimage (by fun_prop))).inter
      ((isClosed_vecTypicalSet pY _).preimage (by fun_prop))).inter
      (isClosed_le continuous_const
        (continuous_vecEntropy.sub (continuous_vecEntropy.comp (by fun_prop))))).inter ?_
    rw [show {w : X × Y → ℝ | ∀ z, q z = 0 → w z = 0} =
        ⋂ z : X × Y, {w : X × Y → ℝ | q z = 0 → w z = 0} by ext; simp]
    refine isClosed_iInter fun z ↦ ?_
    by_cases hqz : q z = 0
    · simp only [hqz, true_implies]
      exact isClosed_eq (continuous_apply z) continuous_const
    · simp only [hqz, false_implies, Set.ofPred_true, isClosed_univ]
  have hG_sub : ∀ k, G k ⊆ simplexSet (X × Y) := fun k ↦
    Set.inter_subset_left.trans
      (Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_left))
  have hG_anti : Antitone G := fun i j hij w ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ ↦ by
    have hle : (1 : ℝ) / (j + 1 : ℝ) ≤ 1 / (i + 1 : ℝ) := by gcongr
    refine ⟨⟨⟨⟨h1, vecTypicalSet_mono pX (by gcongr) h2⟩,
      vecTypicalSet_mono pY (by gcongr) h3⟩, ?_⟩, h5⟩
    dsimp only [Set.mem_ofPred_eq] at h4 ⊢; linarith
  obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℕ, ∀ w ∈ G k₂, L₂ < discreteKLDiv w q := by
    refine exists_forall_lt_of_iInter q G hG_closed hG_sub (fun _ _ hw ↦ hw.2) hG_anti (L := L₂) ?_
    intro w hw
    rw [Set.mem_iInter] at hw
    have hw0 := (hw 0).1.1.1.1
    have hsupp : ∀ z, q z = 0 → w z = 0 := (hw 0).2
    let P' : PMF (X × Y) := probOfVec w hw0.1 hw0.2
    have hP'_fst : P'.map Prod.fst = P.map Prod.fst := by
      ext x
      apply (ENNReal.toReal_eq_toReal_iff' ((P'.map Prod.fst).apply_ne_top x)
        ((P.map Prod.fst).apply_ne_top x)).mp
      rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun y _ ↦ P'.apply_ne_top (x, y)]
      simp_rw [P', probOfVec_toReal]
      refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
      have hY_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hε hY_pos)
      have hmem := (hw k).1.1.1.2.1 x
      have hmul : (Fintype.card Y : ℝ) * (1 / (k + 1 : ℝ)) < ε := by
        rw [← lt_div_iff₀' hY_pos]; exact hk
      rw [← probToVec_pmfToProb (P.map Prod.fst) x]
      exact hmem.trans hmul.le
    have hP'_snd : P'.map Prod.snd = P.map Prod.snd := by
      ext y
      apply (ENNReal.toReal_eq_toReal_iff' ((P'.map Prod.snd).apply_ne_top y)
        ((P.map Prod.snd).apply_ne_top y)).mp
      rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun x _ ↦ P'.apply_ne_top (x, y)]
      simp_rw [P', probOfVec_toReal]
      refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
      have hX_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hε hX_pos)
      have hmem := (hw k).1.1.2.1 y
      have hmul : (Fintype.card X : ℝ) * (1 / (k + 1 : ℝ)) < ε := by
        rw [← lt_div_iff₀' hX_pos]; exact hk
      rw [← probToVec_pmfToProb (P.map Prod.snd) y]
      exact hmem.trans hmul.le
    have hP'_ent_eq : pmfCondEntropy P' =
        vecEntropy w - vecEntropy (fun y ↦ ∑ x, w (x, y)) := by
      rw [pmfCondEntropy_def, pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
        Fintype.sum_prod_type (γ := ℝ), Finset.sum_comm]
      simp_rw [P', probOfVec_toReal, PMF.map_snd_apply_fintype]
      have h2 : ∑ y : Y, Real.negMulLog (∑ x : X, P' (x, y)).toReal =
          vecEntropy (fun y ↦ ∑ x, w (x, y)) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [ENNReal.toReal_sum fun x _ ↦ P'.apply_ne_top (x, y)]
        simp_rw [P', probOfVec_toReal]
      rw [h2]; congr 1; rw [vecEntropy_def, Fintype.sum_prod_type (γ := ℝ), Finset.sum_comm]
    have hP'_cond : pmfCondEntropy P ≤ pmfCondEntropy P' := by
      by_contra hlt; push Not at hlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have h4 := (hw k).1.2
      dsimp only [Set.mem_ofPred_eq] at h4
      linarith
    have hP'_mem : P' ∈ noQuantBinningConstraintSet P := ⟨hP'_fst, hP'_snd, hP'_cond⟩
    have hkl_eq : klDiv P'.toMeasure Q.toMeasure = ENNReal.ofReal (discreteKLDiv w q) := by
      have h2 : Q.toMeasure =
          (probOfVec q (probToVec_nonneg μQ) (probToVec_sum_eq_one μQ)).toMeasure :=
        (toMeasure_probOfVec_probToVec μQ).symm
      rw [h2]
      exact klDiv_probOfVec_eq_discreteKLDiv w q hw0.1 hw0.2
        (probToVec_nonneg μQ) (probToVec_sum_eq_one μQ) hsupp
    have hinf_le : I_inf ≤ klDiv P'.toMeasure Q.toMeasure := iInf₂_le P' hP'_mem
    dsimp only [L₂]
    split_ifs with htop
    · exfalso
      rw [htop, hkl_eq, top_le_iff] at hinf_le
      exact ENNReal.ofReal_ne_top hinf_le
    · have hvec_nn : 0 ≤ discreteKLDiv w q :=
        discreteKLDiv_nonneg hw0.1 (probToVec_mem_simplexSet μQ).1
          hw0.2 (probToVec_mem_simplexSet μQ).2 hsupp
      have htoReal_le : I_inf.toReal ≤ discreteKLDiv w q := by
        rw [← ENNReal.ofReal_toReal htop, hkl_eq, ENNReal.ofReal_le_ofReal_iff hvec_nn]
          at hinf_le
        exact hinf_le
      linarith
  set ε_ent : ℝ := min (Δ / 2) (1 / (2 * (k₂ + 1 : ℝ)))
  have hε_ent_pos : 0 < ε_ent := lt_min (by positivity) (by positivity)
  obtain ⟨δ_p, hδ_p_pos, hδ_p_ent⟩ := exists_delta_vecEntropy p hε_ent_pos
  obtain ⟨δ_Y, hδ_Y_pos, hδ_Y_ent⟩ := exists_delta_vecEntropy pY hε_ent_pos
  have hX_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hY_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  set δ : ℝ :=
    min (1 / (k₁ + 1 : ℝ)) (min (1 / (k₂ + 1 : ℝ)) (min δ_p (δ_Y / Fintype.card X)))
  have hδ_pos : 0 < δ :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min hδ_p_pos (div_pos hδ_Y_pos hX_pos)))
  have hδ_k₁ : δ ≤ 1 / (k₁ + 1 : ℝ) := min_le_left _ _
  have hδ_k₂ : δ ≤ 1 / (k₂ + 1 : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_p : δ ≤ δ_p := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_Y : (Fintype.card X : ℝ) * δ ≤ δ_Y := by
    have h1 : δ ≤ δ_Y / Fintype.card X :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hX_pos] at h1; linarith
  have hent_pair : ∀ {m : ℕ} (x : Fin (m + 1) → X) (y : Fin (m + 1) → Y),
      probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) ∈ vecTypicalSet p δ →
      |finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) -
        vecEntropy p| ≤ ε_ent ∧
      |finiteShannonEntropy (empiricalMeasureOfFintype y) - vecEntropy pY| ≤ ε_ent := by
    intro m x y htyp
    refine ⟨hδ_p_ent _ fun z ↦ (htyp.1 z).trans hδ_p, ?_⟩
    have hp_eq : p = fun z ↦ (P z).toReal := funext (probToVec_pmfToProb P)
    have hpY_eq : pY = fun b ↦ ((P.map Prod.snd) b).toReal :=
      funext (probToVec_pmfToProb (P.map Prod.snd))
    have htyp' :
        probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) ∈
          vecTypicalSet (fun z ↦ (P z).toReal) δ := by
      rwa [← hp_eq]
    have hsnd := probToVec_snd_mem_vecTypicalSet P htyp'
    rw [← hpY_eq] at hsnd
    refine hδ_Y_ent _ fun b ↦ ?_
    have heq : (∑ a : X, probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) (a, b)) =
        probToVec (empiricalMeasureOfFintype y) b :=
      probToVec_empiricalMeasureOfFintype_snd x y b
    have hmem_b := (hsnd.1 b).trans hδ_Y
    dsimp only at hmem_b
    rwa [heq] at hmem_b
  have hcond_eq : vecEntropy p - vecEntropy pY = pmfCondEntropy P := by
    rw [← pmfShannonEntropyReal_eq_vecEntropy P,
      ← pmfShannonEntropyReal_eq_vecEntropy (P.map Prod.snd), pmfCondEntropy_def]
  let B : ℕ → ℕ
    | 0 => 1
    | n + 1 => Nat.floor (Real.exp ((n + 1 : ℝ) * (R - Δ))) + 1
  have hB_pos : ∀ n, 0 < B n
    | 0 => zero_lt_one
    | _ + 1 => Nat.succ_pos _
  have hB_inv_le : ∀ n : ℕ,
      ((B (n + 1) : ℝ))⁻¹ ≤ Real.exp (-((n + 1 : ℝ)) * (R - Δ)) := by
    intro n
    have hlt : Real.exp ((n + 1 : ℝ) * (R - Δ)) < (B (n + 1) : ℝ) := by
      dsimp only [B]; push_cast; exact Nat.lt_floor_add_one _
    have hexp_eq : Real.exp (-((n + 1 : ℝ)) * (R - Δ)) =
        (Real.exp ((n + 1 : ℝ) * (R - Δ)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hexp_eq]
    exact (inv_le_inv₀ (by positivity) (Real.exp_pos _)).mpr hlt.le
  let GoodX : ∀ n : ℕ, Set (Fin (n + 1) → X) := fun n ↦
    {x : Fin (n + 1) → X |
      probToVec (empiricalMeasureOfFintype x) ∈ vecTypicalSet pX ((Fintype.card Y : ℝ) * δ)}
  let mkScheme : ∀ n : ℕ, ((Fin (n + 1) → X) → Fin (B (n + 1))) →
      DistributedTestScheme (Fin (n + 1) → X) (Fin (n + 1) → Y) (Option (Fin (B (n + 1)))) :=
    fun n b ↦
      { encode := fun x ↦ if x ∈ GoodX n then some (b x) else none
        decode := fun m y ↦ match m with
          | none => false
          | some c =>
            let Cand := Finset.univ.filter fun x : Fin (n + 1) → X ↦ x ∈ GoodX n ∧ b x = c
            if hCand : Cand.Nonempty then
              let xHat := Classical.choose (Finset.exists_min_image Cand
                (fun x ↦ finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x i, y i))))
                hCand)
              decide (probToVec (empiricalMeasureOfFintype (fun i ↦ (xHat i, y i))) ∈
                vecTypicalSet p δ)
            else false }
  have hGood_choice : ∀ n : ℕ, ∃ b : (Fin (n + 1) → X) → Fin (B (n + 1)),
      typeIErrorProb (iidBlockPMF P (n + 1)) (mkScheme n b) ≤
        3 * (((Measure.pi fun _ : Fin (n + 1) ↦ P.toMeasure)
            {z : Fin (n + 1) → X × Y |
              probToVec (empiricalMeasureOfFintype z) ∉ vecTypicalSet p δ}).toReal +
          ((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
            Real.exp (-((n + 1 : ℝ)) * (R - pmfCondEntropy P - 2 * Δ))) ∧
      typeIIErrorProb (iidBlockPMF Q (n + 1)) (mkScheme n b) ≤
        3 * (((n + 2 : ℝ) ^ Fintype.card (X × Y)) * Real.exp (-((n + 1 : ℝ)) * L₁) +
          ((n + 2 : ℝ) ^ (2 * Fintype.card (X × Y))) *
            Real.exp (-((n + 1 : ℝ)) * (L₂ + (R - Δ) - (pmfCondEntropy P + Δ)))) := by
    intro n
    let BinFun := (Fin (n + 1) → X) → Fin (B (n + 1))
    have _ : Nonempty BinFun := ⟨fun _ ↦ ⟨0, hB_pos (n + 1)⟩⟩
    let P_n := iidBlockPMF P (n + 1)
    let Q_n := iidBlockPMF Q (n + 1)
    let α_bad : (Fin (n + 1) → X) × (Fin (n + 1) → Y) → ℝ := fun ⟨x, y⟩ ↦
      if probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) ∉ vecTypicalSet p δ
      then (P_n (x, y)).toReal else 0
    let α_coll : BinFun → (Fin (n + 1) → X) × (Fin (n + 1) → Y) → ℝ := fun b ⟨x, y⟩ ↦
      if ∃ x' : Fin (n + 1) → X, x' ≠ x ∧ b x' = b x ∧
          finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))) ≤
            finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x i, y i)))
      then (if probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) ∈ vecTypicalSet p δ
        then (P_n (x, y)).toReal else 0)
      else 0
    have hα_pt : ∀ (b : BinFun) (z : (Fin (n + 1) → X) × (Fin (n + 1) → Y)),
        (if (mkScheme n b).decode ((mkScheme n b).encode z.1) z.2 = false
          then (P_n z).toReal else 0) ≤ α_bad z + α_coll b z := by
      rintro b ⟨x, y⟩
      by_cases htyp :
          probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) ∈ vecTypicalSet p δ
      · have hx_good : x ∈ GoodX n := by
          simp only [GoodX, Set.mem_ofPred_eq]
          have hp_eq : p = fun z ↦ (P z).toReal := funext (probToVec_pmfToProb P)
          have hpX_eq : pX = fun a ↦ ((P.map Prod.fst) a).toReal :=
            funext (probToVec_pmfToProb (P.map Prod.fst))
          have htyp' :
              probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) ∈
                vecTypicalSet (fun z ↦ (P z).toReal) δ := by
            rwa [← hp_eq]
          have hfst := probToVec_fst_mem_vecTypicalSet P htyp'
          rw [← hpX_eq] at hfst
          have heq : (fun a : X ↦
              ∑ b' : Y, probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) (a, b')) =
              probToVec (empiricalMeasureOfFintype x) :=
            funext (probToVec_empiricalMeasureOfFintype_fst x y)
          rwa [heq] at hfst
        by_cases hdec : (mkScheme n b).decode ((mkScheme n b).encode x) y = false
        · rw [ite_eq_left hdec]
          have hcoll : ∃ x' : Fin (n + 1) → X, x' ≠ x ∧ b x' = b x ∧
              finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))) ≤
                finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) := by
            let Cand := Finset.univ.filter fun x' : Fin (n + 1) → X ↦
              x' ∈ GoodX n ∧ b x' = b x
            have hx_cand : x ∈ Cand := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_good, rfl⟩
            have hCand : Cand.Nonempty := ⟨x, hx_cand⟩
            have hspec := Classical.choose_spec (Finset.exists_min_image Cand
              (fun x' ↦ finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))))
              hCand)
            set xHat := Classical.choose (Finset.exists_min_image Cand
              (fun x' ↦ finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))))
              hCand)
            have hntyp :
                probToVec (empiricalMeasureOfFintype (fun i ↦ (xHat i, y i))) ∉
                  vecTypicalSet p δ := by
              intro htyphat
              have htrue : (mkScheme n b).decode ((mkScheme n b).encode x) y = true := by
                simp only [mkScheme, hx_good, ↓reduceIte]
                rw [dite_eq_left hCand, decide_eq_true_eq]
                exact htyphat
              rw [htrue] at hdec
              cases hdec
            have hne : xHat ≠ x := fun heq ↦ hntyp (heq ▸ htyp)
            exact ⟨xHat, hne, (Finset.mem_filter.mp hspec.1).2.2, hspec.2 x hx_cand⟩
          have h1 : α_bad (x, y) = 0 := by simp [α_bad, htyp]
          have h2 : α_coll b (x, y) = (P_n (x, y)).toReal := by simp [α_coll, hcoll, htyp]
          linarith
        · rw [ite_eq_right hdec]
          have hbad_nn : 0 ≤ α_bad (x, y) := by
            by_cases h : probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) ∈
              vecTypicalSet p δ <;> simp [α_bad, h]
          exact add_nonneg hbad_nn (by simp only [α_coll]; split_ifs <;> positivity)
      · have h1 : α_bad (x, y) = (P_n (x, y)).toReal := by simp [α_bad, htyp]
        have h2 : 0 ≤ α_coll b (x, y) := by simp only [α_coll]; split_ifs <;> positivity
        by_cases hdec : (mkScheme n b).decode ((mkScheme n b).encode x) y = false
        · rw [ite_eq_left hdec]; linarith
        · rw [ite_eq_right hdec]; linarith [ENNReal.toReal_nonneg (a := P_n (x, y))]
    have hα_bad_sum : ∑ z : (Fin (n + 1) → X) × (Fin (n + 1) → Y), α_bad z =
        ((Measure.pi fun _ : Fin (n + 1) ↦ P.toMeasure)
          {z : Fin (n + 1) → X × Y |
            probToVec (empiricalMeasureOfFintype z) ∉ vecTypicalSet p δ}).toReal := by
      simpa [α_bad] using iidBlockPMF_sum_eq_pi_toReal P (n + 1)
        {z : Fin (n + 1) → X × Y | probToVec (empiricalMeasureOfFintype z) ∉ vecTypicalSet p δ}
    have hα_coll_sum :
        (∑ b : BinFun, ∑ z : (Fin (n + 1) → X) × (Fin (n + 1) → Y), α_coll b z) ≤
          (Fintype.card BinFun : ℝ) * (((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
            Real.exp (-((n + 1 : ℝ)) * (R - pmfCondEntropy P - 2 * Δ))) := by
      rw [Finset.sum_comm]
      have hpt_z : ∀ z : (Fin (n + 1) → X) × (Fin (n + 1) → Y),
          (∑ b : BinFun, α_coll b z) ≤
            (Fintype.card BinFun : ℝ) * (P_n z).toReal *
              (((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                Real.exp (-((n + 1 : ℝ)) * (R - pmfCondEntropy P - 2 * Δ))) := by
        rintro ⟨x, y⟩
        by_cases htyp :
            probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) ∈ vecTypicalSet p δ
        · obtain ⟨hHxy, hHy⟩ := hent_pair x y htyp
          have hε_le : ε_ent ≤ Δ / 2 := min_le_left _ _
          have hHxy_ub :
              finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) ≤
                vecEntropy p + Δ / 2 := by linarith [(abs_le.mp hHxy).2]
          have hHy_lb : vecEntropy pY - Δ / 2 ≤
              finiteShannonEntropy (empiricalMeasureOfFintype y) := by
            linarith [(abs_le.mp hHy).1]
          let CandX := Finset.univ.filter fun x' : Fin (n + 1) → X ↦
            x' ≠ x ∧ finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))) ≤
              finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x i, y i)))
          have hsum_b : (∑ b : BinFun, α_coll b (x, y)) ≤
              ∑ x' ∈ CandX, (Fintype.card BinFun : ℝ) * ((B (n + 1) : ℝ))⁻¹ *
                (P_n (x, y)).toReal := by
            calc (∑ b : BinFun, α_coll b (x, y))
                = ∑ b : BinFun,
                    if ∃ x' ∈ CandX, b x' = b x then (P_n (x, y)).toReal else 0 := by
                      refine Finset.sum_congr rfl fun b _ ↦ ?_
                      simp only [α_coll, htyp, ↓reduceIte, CandX, Finset.mem_filter,
                        Finset.mem_univ, true_and]
                      refine if_congr ?_ rfl rfl
                      exact ⟨fun ⟨x', h1, h2, h3⟩ ↦ ⟨x', ⟨h1, h3⟩, h2⟩,
                        fun ⟨x', ⟨h1, h3⟩, h2⟩ ↦ ⟨x', h1, h2, h3⟩⟩
              _ ≤ ∑ b : BinFun, ∑ x' ∈ CandX,
                    if b x' = b x then (P_n (x, y)).toReal else 0 := by
                      refine Finset.sum_le_sum fun b _ ↦ ?_
                      by_cases hex : ∃ x' ∈ CandX, b x' = b x
                      · obtain ⟨x', hx', hbx⟩ := hex
                        rw [ite_eq_left ⟨x', hx', hbx⟩]
                        exact (Finset.single_le_sum
                          (fun _ _ ↦ by split_ifs <;> positivity) hx').trans_eq'
                          (by simp [hbx])
                      · rw [ite_eq_right hex]
                        exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
              _ = ∑ x' ∈ CandX, ∑ b : BinFun,
                    if b x' = b x then (P_n (x, y)).toReal else 0 := Finset.sum_comm
              _ = ∑ x' ∈ CandX,
                    (Fintype.card BinFun : ℝ) * ((B (n + 1) : ℝ))⁻¹ * (P_n (x, y)).toReal := by
                      refine Finset.sum_congr rfl fun x' hx' ↦ ?_
                      have hne : x' ≠ x := (Finset.mem_filter.mp hx').2.1
                      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
                        ← card_filter_eq_apply_eq (B (n + 1)) hne]
                      have hB_ne : (B (n + 1) : ℝ) ≠ 0 :=
                        Nat.cast_ne_zero.mpr (hB_pos (n + 1)).ne'
                      field_simp; ring
          have hCandX_sub : CandX ⊆ Finset.univ.filter fun x' : Fin (n + 1) → X ↦
              finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))) ≤
                vecEntropy p + Δ / 2 := fun x' hx' ↦ by
            rw [Finset.mem_filter] at hx' ⊢
            exact ⟨Finset.mem_univ _, hx'.2.2.trans hHxy_ub⟩
          have hCandX_card : (CandX.card : ℝ) ≤
              ((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                Real.exp ((n + 1 : ℝ) * (pmfCondEntropy P + Δ)) := by
            refine (Nat.cast_le.mpr (Finset.card_le_card hCandX_sub)).trans ?_
            have hcoe : ((Finset.univ.filter fun x' : Fin (n + 1) → X ↦
                finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))) ≤
                  vecEntropy p + Δ / 2).card : ℝ) =
                (({x' : Fin (n + 1) → X |
                  finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))) ≤
                    vecEntropy p + Δ / 2} : Set (Fin (n + 1) → X)).ncard : ℝ) := by
              congr 1; rw [← Set.ncard_coe_finset]; congr 1; ext x'; simp
            rw [hcoe]
            refine (card_filter_jointEntropy_le n y (vecEntropy p + Δ / 2)).trans ?_
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [hcond_eq]
          calc (∑ b : BinFun, α_coll b (x, y))
              ≤ (CandX.card : ℝ) *
                  ((Fintype.card BinFun : ℝ) * ((B (n + 1) : ℝ))⁻¹ * (P_n (x, y)).toReal) := by
                    rw [Finset.sum_const, nsmul_eq_mul] at hsum_b; exact hsum_b
            _ ≤ (((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                  Real.exp ((n + 1 : ℝ) * (pmfCondEntropy P + Δ))) *
                  ((Fintype.card BinFun : ℝ) *
                    Real.exp (-((n + 1 : ℝ)) * (R - Δ)) * (P_n (x, y)).toReal) := by
                    refine mul_le_mul hCandX_card ?_ (by positivity) (by positivity)
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (hB_inv_le n) (Nat.cast_nonneg _))
                      ENNReal.toReal_nonneg
            _ = (Fintype.card BinFun : ℝ) * (P_n (x, y)).toReal *
                  (((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                    Real.exp (-((n + 1 : ℝ)) * (R - pmfCondEntropy P - 2 * Δ))) := by
                    have hexp : Real.exp ((n + 1 : ℝ) * (pmfCondEntropy P + Δ)) *
                        Real.exp (-((n + 1 : ℝ)) * (R - Δ)) =
                        Real.exp (-((n + 1 : ℝ)) * (R - pmfCondEntropy P - 2 * Δ)) := by
                      rw [← Real.exp_add]; congr 1; ring
                    calc (((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                            Real.exp ((n + 1 : ℝ) * (pmfCondEntropy P + Δ))) *
                            ((Fintype.card BinFun : ℝ) *
                              Real.exp (-((n + 1 : ℝ)) * (R - Δ)) * (P_n (x, y)).toReal)
                        = (Fintype.card BinFun : ℝ) * (P_n (x, y)).toReal *
                            ((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                            (Real.exp ((n + 1 : ℝ) * (pmfCondEntropy P + Δ)) *
                              Real.exp (-((n + 1 : ℝ)) * (R - Δ))) := by ring
                      _ = (Fintype.card BinFun : ℝ) * (P_n (x, y)).toReal *
                            (((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                              Real.exp (-((n + 1 : ℝ)) * (R - pmfCondEntropy P - 2 * Δ))) := by
                            rw [hexp]; ring
        · have h0 : (∑ b : BinFun, α_coll b (x, y)) = 0 :=
            Finset.sum_eq_zero fun b _ ↦ by simp [α_coll, htyp]
          rw [h0]; positivity
      refine (Finset.sum_le_sum fun z _ ↦ hpt_z z).trans_eq ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, P_n.sum_toReal_eq_one, mul_one]
    have hα_sum : (∑ b : BinFun, typeIErrorProb P_n (mkScheme n b)) ≤
        (Fintype.card BinFun : ℝ) *
          (((Measure.pi fun _ : Fin (n + 1) ↦ P.toMeasure)
              {z : Fin (n + 1) → X × Y |
                probToVec (empiricalMeasureOfFintype z) ∉ vecTypicalSet p δ}).toReal +
            ((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
              Real.exp (-((n + 1 : ℝ)) * (R - pmfCondEntropy P - 2 * Δ))) := by
      calc (∑ b : BinFun, typeIErrorProb P_n (mkScheme n b))
          = ∑ b : BinFun, ∑ z : (Fin (n + 1) → X) × (Fin (n + 1) → Y),
              if (mkScheme n b).decode ((mkScheme n b).encode z.1) z.2 = false
              then (P_n z).toReal else 0 := by
                refine Finset.sum_congr rfl fun b _ ↦ typeIErrorProb_eq_sum P_n (mkScheme n b)
        _ ≤ ∑ b : BinFun, ∑ z : (Fin (n + 1) → X) × (Fin (n + 1) → Y),
              (α_bad z + α_coll b z) :=
                Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun z _ ↦ hα_pt b z
        _ = (∑ b : BinFun, ∑ z, α_bad z) + (∑ b : BinFun, ∑ z, α_coll b z) := by
              simp_rw [Finset.sum_add_distrib]
        _ = (Fintype.card BinFun : ℝ) * (∑ z, α_bad z) +
              (∑ b : BinFun, ∑ z, α_coll b z) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (Fintype.card BinFun : ℝ) * (∑ z, α_bad z) +
              (Fintype.card BinFun : ℝ) * (((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                Real.exp (-((n + 1 : ℝ)) * (R - pmfCondEntropy P - 2 * Δ))) :=
              add_le_add_right hα_coll_sum _
        _ = (Fintype.card BinFun : ℝ) *
              (((Measure.pi fun _ : Fin (n + 1) ↦ P.toMeasure)
                  {z : Fin (n + 1) → X × Y |
                    probToVec (empiricalMeasureOfFintype z) ∉ vecTypicalSet p δ}).toReal +
                ((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                  Real.exp (-((n + 1 : ℝ)) * (R - pmfCondEntropy P - 2 * Δ))) := by
              rw [hα_bad_sum, mul_add]
    let β₁ : (Fin (n + 1) → X) × (Fin (n + 1) → Y) → ℝ := fun ⟨x, y⟩ ↦
      if probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) ∈ vecTypicalSet p δ
      then (Q_n (x, y)).toReal else 0
    let β₂ : BinFun → (Fin (n + 1) → X) × (Fin (n + 1) → Y) → ℝ := fun b ⟨x, y⟩ ↦
      if x ∈ GoodX n ∧ ∃ x' : Fin (n + 1) → X, x' ≠ x ∧ b x' = b x ∧
          probToVec (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))) ∈ vecTypicalSet p δ ∧
          finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))) ≤
            finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x i, y i)))
      then (Q_n (x, y)).toReal else 0
    have hβ_pt : ∀ (b : BinFun) (z : (Fin (n + 1) → X) × (Fin (n + 1) → Y)),
        (if (mkScheme n b).decode ((mkScheme n b).encode z.1) z.2 = true
          then (Q_n z).toReal else 0) ≤ β₁ z + β₂ b z := by
      rintro b ⟨x, y⟩
      by_cases hdec : (mkScheme n b).decode ((mkScheme n b).encode x) y = true
      · rw [ite_eq_left hdec]
        have hx_good : x ∈ GoodX n := by
          by_contra hng
          simp [mkScheme, hng] at hdec
        let Cand := Finset.univ.filter fun x' : Fin (n + 1) → X ↦ x' ∈ GoodX n ∧ b x' = b x
        have hx_cand : x ∈ Cand := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_good, rfl⟩
        have hCand : Cand.Nonempty := ⟨x, hx_cand⟩
        have hspec := Classical.choose_spec (Finset.exists_min_image Cand
          (fun x' ↦ finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))))
          hCand)
        set xHat := Classical.choose (Finset.exists_min_image Cand
          (fun x' ↦ finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))))
          hCand)
        have htyphat :
            probToVec (empiricalMeasureOfFintype (fun i ↦ (xHat i, y i))) ∈
              vecTypicalSet p δ := by
          obtain ⟨_, h⟩ := by simpa [mkScheme, hx_good, hCand] using hdec
          exact h
        by_cases heq : xHat = x
        · have h1 : β₁ (x, y) = (Q_n (x, y)).toReal := by simp [β₁, ← heq, htyphat]
          have h2 : 0 ≤ β₂ b (x, y) := by simp only [β₂]; split_ifs <;> positivity
          linarith
        · have h2 : β₂ b (x, y) = (Q_n (x, y)).toReal := by
            dsimp only [β₂]
            rw [ite_eq_left ⟨hx_good, xHat, heq, (Finset.mem_filter.mp hspec.1).2.2,
              htyphat, hspec.2 x hx_cand⟩]
          have h1 : 0 ≤ β₁ (x, y) := by dsimp only [β₁]; split_ifs <;> positivity
          linarith
      · rw [ite_eq_right hdec]
        exact add_nonneg (by dsimp only [β₁]; split_ifs <;> positivity)
          (by dsimp only [β₂]; split_ifs <;> positivity)
    have hβ₁_sum : (∑ z : (Fin (n + 1) → X) × (Fin (n + 1) → Y), β₁ z) ≤
        ((n + 2 : ℝ) ^ Fintype.card (X × Y)) * Real.exp (-((n + 1 : ℝ)) * L₁) := by
      let Γ₁ : Set (ProbabilityMeasure (X × Y)) :=
        {σ : ProbabilityMeasure (X × Y) | probToVec σ ∈ vecTypicalSet p δ}
      have hsan₁_ge : ∀ σ ∈ Γ₁, ENNReal.ofReal L₁ ≤ sanovRate μQ σ := by
        intro σ hσ
        by_cases hac : (σ : Measure (X × Y)) ≪ (μQ : Measure (X × Y))
        · have hsupp : ∀ z : X × Y, q z = 0 → probToVec σ z = 0 := by
            intro z hqz
            have hμ0 : (μQ : Measure (X × Y)) {z} = 0 := by
              have hqz' : (Q z).toReal = 0 := by
                rw [← probToVec_pmfToProb Q z]; exact hqz
              rcases (ENNReal.toReal_eq_zero_iff (Q z)).mp hqz' with h0 | htop
              · dsimp only [μQ]
                rw [pmfToProb_def,
                  PMF.toMeasure_apply_singleton Q z (measurableSet_singleton z), h0]
              · exact absurd htop (Q.apply_ne_top z)
            rw [probToVec_def]
            simp [Measure.real, hac hμ0]
          have hwF : probToVec σ ∈ F₁ k₁ :=
            ⟨⟨probToVec_mem_simplexSet σ, vecTypicalSet_mono p hδ_k₁ hσ⟩, hsupp⟩
          rw [sanovRate_eq_ofReal_discreteKLDiv μQ σ hsupp]
          exact ENNReal.ofReal_le_ofReal (hk₁ (probToVec σ) hwF).le
        · rw [sanovRate_of_not_ac hac]; exact le_top
      dsimp only [β₁, Q_n]
      change (∑ z : (Fin (n + 1) → X) × (Fin (n + 1) → Y),
        if (fun i ↦ (z.1 i, z.2 i)) ∈
            {w : Fin (n + 1) → X × Y |
              probToVec (empiricalMeasureOfFintype w) ∈ vecTypicalSet p δ}
        then (iidBlockPMF Q (n + 1) z).toReal else 0) ≤ _
      rw [iidBlockPMF_sum_eq_pi_toReal]
      exact toReal_pi_preimage_le Q n Γ₁ (hE_nn.trans hEL₁.le) hsan₁_ge
    have hβ₂_sum :
        (∑ b : BinFun, ∑ z : (Fin (n + 1) → X) × (Fin (n + 1) → Y), β₂ b z) ≤
          (Fintype.card BinFun : ℝ) *
            (((n + 2 : ℝ) ^ (2 * Fintype.card (X × Y))) *
              Real.exp (-((n + 1 : ℝ)) * (L₂ + (R - Δ) - (pmfCondEntropy P + Δ)))) := by
      rw [Finset.sum_comm]
      let Γ₂ : Set (ProbabilityMeasure (X × Y)) :=
        {σ : ProbabilityMeasure (X × Y) | probToVec σ ∈ G k₂}
      have hpt_z : ∀ z : (Fin (n + 1) → X) × (Fin (n + 1) → Y),
          (∑ b : BinFun, β₂ b z) ≤
            if empiricalMeasureOfFintype (fun i ↦ (z.1 i, z.2 i)) ∈ Γ₂ then
              (Fintype.card BinFun : ℝ) * (Q_n z).toReal *
                (((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                  Real.exp (-((n + 1 : ℝ)) * (R - pmfCondEntropy P - 2 * Δ)))
            else 0 := by
        rintro ⟨x, y⟩
        by_cases hQ0 : Q_n (x, y) = 0
        · have h0 : (∑ b : BinFun, β₂ b (x, y)) = 0 :=
            Finset.sum_eq_zero fun b _ ↦ by simp [β₂, hQ0]
          rw [h0]
          split_ifs
          · simp [hQ0]
          · exact le_rfl
        · have hsupp_xy : ∀ w : X × Y, q w = 0 →
              probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) w = 0 := by
            intro w hqw
            have hQw0 : Q w = 0 := by
              have hqw' : (Q w).toReal = 0 := by rw [← probToVec_pmfToProb Q w]; exact hqw
              exact ((ENNReal.toReal_eq_zero_iff (Q w)).1 hqw').resolve_right (Q.apply_ne_top w)
            have hnot_i : ∀ i : Fin (n + 1), (x i, y i) ≠ w := fun i hi ↦ by
              dsimp [Q_n] at hQ0
              rw [iidBlockPMF_apply] at hQ0
              exact hQ0 (Finset.prod_eq_zero (Finset.mem_univ i) (hi ▸ hQw0))
            rw [probToVec_def]
            simp [Measure.real, hnot_i]
          by_cases hex_any : x ∈ GoodX n ∧ ∃ x' : Fin (n + 1) → X, x' ≠ x ∧
              probToVec (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))) ∈ vecTypicalSet p δ ∧
              finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))) ≤
                finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x i, y i)))
          · obtain ⟨hx_good, x₀, _, htyp₀, hH₀⟩ := hex_any
            obtain ⟨hHxy₀, hHy₀⟩ := hent_pair x₀ y htyp₀
            have hε_k₂ : ε_ent ≤ 1 / (2 * (k₂ + 1 : ℝ)) := min_le_right _ _
            have hmem_Γ₂ : empiricalMeasureOfFintype (fun i ↦ (x i, y i)) ∈ Γ₂ := by
              refine ⟨⟨⟨⟨probToVec_mem_simplexSet _, ?_⟩, ?_⟩, ?_⟩, hsupp_xy⟩
              · have hfst :
                    (fun a : X ↦ ∑ b : Y,
                      probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) (a, b)) =
                    probToVec (empiricalMeasureOfFintype x) :=
                  funext (probToVec_empiricalMeasureOfFintype_fst x y)
                change (fun a : X ↦ ∑ b : Y,
                    probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) (a, b)) ∈
                  vecTypicalSet pX (↑(Fintype.card Y) * (1 / (↑k₂ + 1)))
                rw [hfst]
                exact vecTypicalSet_mono pX (by gcongr) hx_good
              · dsimp only [Set.mem_ofPred_eq]
                have hsnd_eq :
                    (fun b : Y ↦ ∑ a : X,
                      probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) (a, b)) =
                    probToVec (empiricalMeasureOfFintype y) :=
                  funext (probToVec_empiricalMeasureOfFintype_snd x y)
                have hsnd_eq₀ :
                    (fun b : Y ↦ ∑ a : X,
                      probToVec (empiricalMeasureOfFintype (fun i ↦ (x₀ i, y i))) (a, b)) =
                    probToVec (empiricalMeasureOfFintype y) :=
                  funext (probToVec_empiricalMeasureOfFintype_snd x₀ y)
                have hp_eq : p = fun z ↦ (P z).toReal := funext (probToVec_pmfToProb P)
                have hpY_eq : pY = fun b ↦ ((P.map Prod.snd) b).toReal :=
                  funext (probToVec_pmfToProb (P.map Prod.snd))
                have htyp₀' :
                    probToVec (empiricalMeasureOfFintype (fun i ↦ (x₀ i, y i))) ∈
                      vecTypicalSet (fun z ↦ (P z).toReal) δ := by
                  rwa [← hp_eq]
                have hsnd_typ := probToVec_snd_mem_vecTypicalSet P htyp₀'
                rw [hsnd_eq₀, ← hpY_eq] at hsnd_typ
                rw [hsnd_eq]
                exact vecTypicalSet_mono pY (by gcongr) hsnd_typ
              · dsimp only [Set.mem_ofPred_eq]
                have hsnd_eq :
                    (fun b : Y ↦ ∑ a : X,
                      probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) (a, b)) =
                    probToVec (empiricalMeasureOfFintype y) :=
                  funext (probToVec_empiricalMeasureOfFintype_snd x y)
                rw [hsnd_eq, ← finiteShannonEntropy_eq_vecEntropy,
                  ← finiteShannonEntropy_eq_vecEntropy]
                have h1 : vecEntropy p - 1 / (2 * (k₂ + 1 : ℝ)) ≤
                    finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x₀ i, y i))) := by
                  linarith [(abs_le.mp hHxy₀).1]
                have h2 : finiteShannonEntropy (empiricalMeasureOfFintype y) ≤
                    vecEntropy pY + 1 / (2 * (k₂ + 1 : ℝ)) := by
                  linarith [(abs_le.mp hHy₀).2]
                have h3 : (1 : ℝ) / (2 * (k₂ + 1 : ℝ)) + 1 / (2 * (k₂ + 1 : ℝ)) =
                    1 / (k₂ + 1 : ℝ) := by
                  have : (k₂ + 1 : ℝ) ≠ 0 := by positivity
                  field_simp; ring
                linarith [hcond_eq]
            rw [ite_eq_left hmem_Γ₂]
            let CandX := Finset.univ.filter fun x' : Fin (n + 1) → X ↦ x' ≠ x ∧
              probToVec (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))) ∈ vecTypicalSet p δ ∧
              finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))) ≤
                finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x i, y i)))
            have hsum_b : (∑ b : BinFun, β₂ b (x, y)) ≤
                ∑ x' ∈ CandX, (Fintype.card BinFun : ℝ) * ((B (n + 1) : ℝ))⁻¹ *
                  (Q_n (x, y)).toReal := by
              calc (∑ b : BinFun, β₂ b (x, y))
                  = ∑ b : BinFun,
                      if ∃ x' ∈ CandX, b x' = b x then (Q_n (x, y)).toReal else 0 := by
                        refine Finset.sum_congr rfl fun b _ ↦ ?_
                        simp only [β₂, hx_good, true_and, CandX, Finset.mem_filter,
                          Finset.mem_univ]
                        refine if_congr ?_ rfl rfl
                        exact ⟨fun ⟨x', h1, h2, h3, h4⟩ ↦ ⟨x', ⟨h1, h3, h4⟩, h2⟩,
                          fun ⟨x', ⟨h1, h3, h4⟩, h2⟩ ↦ ⟨x', h1, h2, h3, h4⟩⟩
                _ ≤ ∑ b : BinFun, ∑ x' ∈ CandX,
                      if b x' = b x then (Q_n (x, y)).toReal else 0 := by
                        refine Finset.sum_le_sum fun b _ ↦ ?_
                        by_cases hex : ∃ x' ∈ CandX, b x' = b x
                        · obtain ⟨x', hx', hbx⟩ := hex
                          rw [ite_eq_left ⟨x', hx', hbx⟩]
                          exact (Finset.single_le_sum
                            (fun _ _ ↦ by split_ifs <;> positivity) hx').trans_eq'
                            (by simp [hbx])
                        · rw [ite_eq_right hex]
                          exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
                _ = ∑ x' ∈ CandX, ∑ b : BinFun,
                      if b x' = b x then (Q_n (x, y)).toReal else 0 := Finset.sum_comm
                _ = ∑ x' ∈ CandX,
                      (Fintype.card BinFun : ℝ) * ((B (n + 1) : ℝ))⁻¹ * (Q_n (x, y)).toReal := by
                        refine Finset.sum_congr rfl fun x' hx' ↦ ?_
                        have hne : x' ≠ x := (Finset.mem_filter.mp hx').2.1
                        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
                          ← card_filter_eq_apply_eq (B (n + 1)) hne]
                        have hB_ne : (B (n + 1) : ℝ) ≠ 0 :=
                          Nat.cast_ne_zero.mpr (hB_pos (n + 1)).ne'
                        field_simp; ring
            have hCandX_sub : CandX ⊆ Finset.univ.filter fun x' : Fin (n + 1) → X ↦
                finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))) ≤
                  vecEntropy p + Δ / 2 := fun x' hx' ↦ by
              obtain ⟨_, _, htyp', _⟩ := Finset.mem_filter.mp hx'
              obtain ⟨hHxy', _⟩ := hent_pair x' y htyp'
              have hε_le : ε_ent ≤ Δ / 2 := min_le_left _ _
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [(abs_le.mp hHxy').2]⟩
            have hCandX_card : (CandX.card : ℝ) ≤
                ((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                  Real.exp ((n + 1 : ℝ) * (pmfCondEntropy P + Δ)) := by
              refine (Nat.cast_le.mpr (Finset.card_le_card hCandX_sub)).trans ?_
              have hncard_eq :
                  ((Finset.univ.filter fun x' : Fin (n + 1) → X ↦
                    finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))) ≤
                      vecEntropy p + Δ / 2).card : ℝ) =
                  ({x' : Fin (n + 1) → X |
                    finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))) ≤
                      vecEntropy p + Δ / 2}.ncard : ℝ) := by
                have hcoe :
                    (({x' : Fin (n + 1) → X |
                      finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))) ≤
                        vecEntropy p + Δ / 2} : Set (Fin (n + 1) → X)).ncard) =
                    (Finset.univ.filter fun x' : Fin (n + 1) → X ↦
                      finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))) ≤
                        vecEntropy p + Δ / 2).card := by
                  rw [← Set.ncard_coe_finset]
                  congr 1; ext x'; simp
                exact_mod_cast hcoe.symm
              rw [hncard_eq]
              refine (card_filter_jointEntropy_le n y (vecEntropy p + Δ / 2)).trans ?_
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hε_le : ε_ent ≤ Δ / 2 := min_le_left _ _
              have hHy_lb : vecEntropy pY - Δ / 2 ≤
                  finiteShannonEntropy (empiricalMeasureOfFintype y) := by
                linarith [(abs_le.mp hHy₀).1]
              linarith [hcond_eq]
            calc (∑ b : BinFun, β₂ b (x, y))
                ≤ (CandX.card : ℝ) *
                    ((Fintype.card BinFun : ℝ) * ((B (n + 1) : ℝ))⁻¹ * (Q_n (x, y)).toReal) := by
                      rw [Finset.sum_const, nsmul_eq_mul] at hsum_b; exact hsum_b
              _ ≤ (((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                    Real.exp ((n + 1 : ℝ) * (pmfCondEntropy P + Δ))) *
                    ((Fintype.card BinFun : ℝ) *
                      Real.exp (-((n + 1 : ℝ)) * (R - Δ)) * (Q_n (x, y)).toReal) := by
                      refine mul_le_mul hCandX_card ?_ (by positivity) (by positivity)
                      exact mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left (hB_inv_le n) (Nat.cast_nonneg _))
                        ENNReal.toReal_nonneg
              _ = (Fintype.card BinFun : ℝ) * (Q_n (x, y)).toReal *
                    (((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                      Real.exp (-((n + 1 : ℝ)) * (R - pmfCondEntropy P - 2 * Δ))) := by
                      have hexp : Real.exp ((n + 1 : ℝ) * (pmfCondEntropy P + Δ)) *
                          Real.exp (-((n + 1 : ℝ)) * (R - Δ)) =
                          Real.exp (-((n + 1 : ℝ)) * (R - pmfCondEntropy P - 2 * Δ)) := by
                        rw [← Real.exp_add]; congr 1; ring
                      calc (((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                              Real.exp ((n + 1 : ℝ) * (pmfCondEntropy P + Δ))) *
                              ((Fintype.card BinFun : ℝ) *
                                Real.exp (-((n + 1 : ℝ)) * (R - Δ)) * (Q_n (x, y)).toReal)
                          = (Fintype.card BinFun : ℝ) * (Q_n (x, y)).toReal *
                              ((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                              (Real.exp ((n + 1 : ℝ) * (pmfCondEntropy P + Δ)) *
                                Real.exp (-((n + 1 : ℝ)) * (R - Δ))) := by ring
                        _ = (Fintype.card BinFun : ℝ) * (Q_n (x, y)).toReal *
                              (((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                                Real.exp (-((n + 1 : ℝ)) * (R - pmfCondEntropy P - 2 * Δ))) := by
                              rw [hexp]; ring
          · have h0 : (∑ b : BinFun, β₂ b (x, y)) = 0 :=
              Finset.sum_eq_zero fun b _ ↦ by
                dsimp only [β₂]
                exact ite_eq_right fun ⟨hx1, x', hne, _, htyp', hH'⟩ ↦
                  hex_any ⟨hx1, x', hne, htyp', hH'⟩
            rw [h0]
            split_ifs
            · positivity
            · exact le_rfl
      have hΓ₂_sum :
          (∑ z : (Fin (n + 1) → X) × (Fin (n + 1) → Y),
            if empiricalMeasureOfFintype (fun i ↦ (z.1 i, z.2 i)) ∈ Γ₂
            then (Q_n z).toReal else 0) ≤
          ((n + 2 : ℝ) ^ Fintype.card (X × Y)) * Real.exp (-((n + 1 : ℝ)) * L₂) := by
        classical
        dsimp only [Q_n]
        have hsum_eq :
            (∑ z : (Fin (n + 1) → X) × (Fin (n + 1) → Y),
              if (fun i ↦ (z.1 i, z.2 i)) ∈
                  {w : Fin (n + 1) → X × Y | empiricalMeasureOfFintype w ∈ Γ₂}
              then (iidBlockPMF Q (n + 1) z).toReal else 0) =
            ((Measure.pi fun _ : Fin (n + 1) ↦ Q.toMeasure)
              {w : Fin (n + 1) → X × Y | empiricalMeasureOfFintype w ∈ Γ₂}).toReal := by
          convert iidBlockPMF_sum_eq_pi_toReal Q (n + 1)
            {w : Fin (n + 1) → X × Y | empiricalMeasureOfFintype w ∈ Γ₂}
        have hsan₂_ge : ∀ σ ∈ Γ₂, ENNReal.ofReal L₂ ≤ sanovRate μQ σ := by
          intro σ hσ
          by_cases hac : (σ : Measure (X × Y)) ≪ (μQ : Measure (X × Y))
          · rw [sanovRate_eq_ofReal_discreteKLDiv μQ σ hσ.2]
            exact ENNReal.ofReal_le_ofReal (hk₂ (probToVec σ) hσ).le
          · rw [sanovRate_of_not_ac hac]; exact le_top
        have hsan₂'_ge : ∀ σ ∈ Γ₂, ENNReal.ofReal (max L₂ 0) ≤ sanovRate μQ σ := by
          intro σ hσ
          by_cases hL : 0 ≤ L₂
          · rw [max_eq_left hL]; exact hsan₂_ge σ hσ
          · rw [max_eq_right (not_le.mp hL).le, ENNReal.ofReal_zero]; exact bot_le
        calc (∑ z : (Fin (n + 1) → X) × (Fin (n + 1) → Y),
                if empiricalMeasureOfFintype (fun i ↦ (z.1 i, z.2 i)) ∈ Γ₂
                then (iidBlockPMF Q (n + 1) z).toReal else 0)
            = ((Measure.pi fun _ : Fin (n + 1) ↦ Q.toMeasure)
                {w : Fin (n + 1) → X × Y | empiricalMeasureOfFintype w ∈ Γ₂}).toReal := by
                  convert hsum_eq
          _ ≤ ((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                Real.exp (-((n + 1 : ℝ)) * max L₂ 0) :=
                  toReal_pi_preimage_le Q n Γ₂ (le_max_right L₂ 0) hsan₂'_ge
          _ ≤ ((n + 2 : ℝ) ^ Fintype.card (X × Y)) * Real.exp (-((n + 1 : ℝ)) * L₂) :=
                mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_max_left L₂ 0)
                    (by linarith [show (0 : ℝ) ≤ n + 1 by positivity])))
                  (by positivity)
      calc (∑ z : (Fin (n + 1) → X) × (Fin (n + 1) → Y), ∑ b : BinFun, β₂ b z)
          ≤ ∑ z : (Fin (n + 1) → X) × (Fin (n + 1) → Y),
              if empiricalMeasureOfFintype (fun i ↦ (z.1 i, z.2 i)) ∈ Γ₂ then
                (Fintype.card BinFun : ℝ) * (Q_n z).toReal *
                  (((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                    Real.exp (-((n + 1 : ℝ)) * (R - pmfCondEntropy P - 2 * Δ)))
              else 0 := Finset.sum_le_sum fun z _ ↦ hpt_z z
        _ = (∑ z : (Fin (n + 1) → X) × (Fin (n + 1) → Y),
              if empiricalMeasureOfFintype (fun i ↦ (z.1 i, z.2 i)) ∈ Γ₂
              then (Q_n z).toReal else 0) *
              ((Fintype.card BinFun : ℝ) * (((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                Real.exp (-((n + 1 : ℝ)) * (R - pmfCondEntropy P - 2 * Δ)))) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              split_ifs <;> ring
        _ ≤ (((n + 2 : ℝ) ^ Fintype.card (X × Y)) * Real.exp (-((n + 1 : ℝ)) * L₂)) *
              ((Fintype.card BinFun : ℝ) * (((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                Real.exp (-((n + 1 : ℝ)) * (R - pmfCondEntropy P - 2 * Δ)))) :=
              mul_le_mul_of_nonneg_right hΓ₂_sum (by positivity)
        _ = (Fintype.card BinFun : ℝ) *
              (((n + 2 : ℝ) ^ (2 * Fintype.card (X × Y))) *
                Real.exp (-((n + 1 : ℝ)) * (L₂ + (R - Δ) - (pmfCondEntropy P + Δ)))) := by
              have hpow : ((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                  ((n + 2 : ℝ) ^ Fintype.card (X × Y)) =
                  (n + 2 : ℝ) ^ (2 * Fintype.card (X × Y)) := by
                rw [← pow_add, two_mul]
              have hexp : Real.exp (-((n + 1 : ℝ)) * L₂) *
                  Real.exp (-((n + 1 : ℝ)) * (R - pmfCondEntropy P - 2 * Δ)) =
                  Real.exp (-((n + 1 : ℝ)) * (L₂ + (R - Δ) - (pmfCondEntropy P + Δ))) := by
                rw [← Real.exp_add]; congr 1; ring
              calc (((n + 2 : ℝ) ^ Fintype.card (X × Y)) * Real.exp (-((n + 1 : ℝ)) * L₂)) *
                      ((Fintype.card BinFun : ℝ) * (((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                        Real.exp (-((n + 1 : ℝ)) * (R - pmfCondEntropy P - 2 * Δ))))
                  = (Fintype.card BinFun : ℝ) *
                      ((((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
                          ((n + 2 : ℝ) ^ Fintype.card (X × Y))) *
                        (Real.exp (-((n + 1 : ℝ)) * L₂) *
                          Real.exp (-((n + 1 : ℝ)) * (R - pmfCondEntropy P - 2 * Δ)))) := by ring
                _ = (Fintype.card BinFun : ℝ) *
                      (((n + 2 : ℝ) ^ (2 * Fintype.card (X × Y))) *
                        Real.exp (-((n + 1 : ℝ)) * (L₂ + (R - Δ) - (pmfCondEntropy P + Δ)))) := by
                      rw [hpow, hexp]
    have hβ_sum : (∑ b : BinFun, typeIIErrorProb Q_n (mkScheme n b)) ≤
        (Fintype.card BinFun : ℝ) *
          (((n + 2 : ℝ) ^ Fintype.card (X × Y)) * Real.exp (-((n + 1 : ℝ)) * L₁) +
            ((n + 2 : ℝ) ^ (2 * Fintype.card (X × Y))) *
              Real.exp (-((n + 1 : ℝ)) * (L₂ + (R - Δ) - (pmfCondEntropy P + Δ)))) := by
      calc (∑ b : BinFun, typeIIErrorProb Q_n (mkScheme n b))
          = ∑ b : BinFun, ∑ z : (Fin (n + 1) → X) × (Fin (n + 1) → Y),
              if (mkScheme n b).decode ((mkScheme n b).encode z.1) z.2 = true
              then (Q_n z).toReal else 0 := by
                refine Finset.sum_congr rfl fun b _ ↦ typeIIErrorProb_eq_sum Q_n (mkScheme n b)
        _ ≤ ∑ b : BinFun, ∑ z : (Fin (n + 1) → X) × (Fin (n + 1) → Y),
              (β₁ z + β₂ b z) :=
                Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun z _ ↦ hβ_pt b z
        _ = (Fintype.card BinFun : ℝ) * (∑ z, β₁ z) +
              (∑ b : BinFun, ∑ z, β₂ b z) := by
              simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        _ ≤ (Fintype.card BinFun : ℝ) *
              (((n + 2 : ℝ) ^ Fintype.card (X × Y)) * Real.exp (-((n + 1 : ℝ)) * L₁)) +
              (Fintype.card BinFun : ℝ) *
                (((n + 2 : ℝ) ^ (2 * Fintype.card (X × Y))) *
                  Real.exp (-((n + 1 : ℝ)) * (L₂ + (R - Δ) - (pmfCondEntropy P + Δ)))) :=
              add_le_add (mul_le_mul_of_nonneg_left hβ₁_sum (Nat.cast_nonneg _)) hβ₂_sum
        _ = (Fintype.card BinFun : ℝ) *
              (((n + 2 : ℝ) ^ Fintype.card (X × Y)) * Real.exp (-((n + 1 : ℝ)) * L₁) +
                ((n + 2 : ℝ) ^ (2 * Fintype.card (X × Y))) *
                  Real.exp (-((n + 1 : ℝ)) * (L₂ + (R - Δ) - (pmfCondEntropy P + Δ)))) := by
              ring
    exact exists_good_of_sum_le
      (fun b ↦ typeIErrorProb P_n (mkScheme n b))
      (fun b ↦ typeIIErrorProb Q_n (mkScheme n b))
      (by positivity) (by positivity)
      (fun _ ↦ typeIErrorProb_nonneg _ _)
      (fun _ ↦ typeIIErrorProb_nonneg _ _)
      hα_sum hβ_sum
  choose b_star hb₁ hb₂ using hGood_choice
  let Msg : ℕ → Type
    | 0 => Unit
    | n + 1 => Option (Fin (B (n + 1)))
  have hInstFin : ∀ n, Fintype (Msg n)
    | 0 => (inferInstance : Fintype Unit)
    | _ + 1 => (inferInstance : Fintype (Option _))
  have hInstNe : ∀ n, Nonempty (Msg n)
    | 0 => inferInstance
    | _ + 1 => ⟨none⟩
  let sch : ∀ n, DistributedTestScheme (Fin n → X) (Fin n → Y) (Msg n)
    | 0 => { encode := fun _ ↦ (), decode := fun _ _ ↦ true }
    | n + 1 => mkScheme n (b_star n)
  let S : DistributedTestSeq X Y :=
    { Msg := Msg, instFintype := hInstFin, instNonempty := hInstNe, scheme := sch }
  refine ha₀_lt.trans_le (ha_eq ▸ IsAchievableSteinPair.le_maxExponent ?_)
  refine isAchievableSteinPair_of_eventually_rate_le hR_nn S ?_ ?_ ?_
  · have hcard_ub : ∀ n : ℕ,
        (Fintype.card (S.Msg (n + 1)) : ℝ) ≤
          3 * Real.exp ((n + 1 : ℝ) * (R - Δ)) := by
      intro n
      have h1 : Fintype.card (S.Msg (n + 1)) = 1 + B (n + 1) := by
        simp [S, Msg]; omega
      have h2 : (B (n + 1) : ℝ) ≤ Real.exp ((n + 1 : ℝ) * (R - Δ)) + 1 := by
        dsimp only [B]; push_cast
        linarith [Nat.floor_le (Real.exp_pos ((n + 1 : ℝ) * (R - Δ))).le]
      have hRΔ_nn : 0 ≤ (n + 1 : ℝ) * (R - Δ) := by
        refine mul_nonneg (by positivity) ?_
        dsimp only [gap₁] at hΔ1
        linarith [pmfCondEntropy_nonneg P]
      have hexp_ge1 : 1 ≤ Real.exp ((n + 1 : ℝ) * (R - Δ)) := Real.one_le_exp hRΔ_nn
      rw [h1, Nat.cast_add, Nat.cast_one]
      linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (((tendsto_const_nhds (x := Real.log 3)).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).eventually
        (ge_mem_nhds (by simpa using hΔ_pos)) : ∀ᶠ n : ℕ in Filter.atTop,
          Real.log 3 * (1 / (n + 1 : ℝ)) ≤ Δ)
    rw [eventually_atTop]
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    have hpos_card : (0 : ℝ) < Fintype.card (S.Msg (m + 1)) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hlog_le : Real.log (Fintype.card (S.Msg (m + 1))) ≤
        Real.log (3 * Real.exp ((m + 1 : ℝ) * (R - Δ))) :=
      Real.log_le_log hpos_card (hcard_ub m)
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog_le
    have hm1_pos : (0 : ℝ) < m + 1 := by positivity
    rw [Nat.cast_add, Nat.cast_one, div_le_iff₀ hm1_pos]
    have hlog3 : Real.log 3 ≤ (m + 1 : ℝ) * Δ := by
      have := hN m (by omega)
      rw [mul_one_div, div_le_iff₀ hm1_pos] at this
      linarith
    rw [Subsingleton.elim (S.instFintype (m + 1)) instFintypeOption]
    linarith
  · have h_ub_lim : Filter.Tendsto
        (fun n : ℕ ↦ 3 * (((Measure.pi fun _ : Fin (n + 1) ↦ P.toMeasure)
            {z : Fin (n + 1) → X × Y |
              probToVec (empiricalMeasureOfFintype z) ∉ vecTypicalSet p δ}).toReal +
          ((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
            Real.exp (-((n + 1 : ℝ)) * (R - pmfCondEntropy P - 2 * Δ))))
        Filter.atTop (nhds 0) := by
      have hc : 0 < R - pmfCondEntropy P - 2 * Δ := by
        dsimp only [gap₁] at hΔ1; linarith
      simpa using tendsto_const_nhds.mul
        ((pi_not_vecTypicalSet_tendsto_zero P hδ_pos).add
          (tendsto_pow_add_two_mul_exp_neg_atTop (Fintype.card (X × Y)) hc))
    have hlim_shift : Filter.Tendsto
        (fun n : ℕ ↦ typeIErrorProb (iidBlockPMF P (n + 1)) (S.scheme (n + 1)))
        Filter.atTop (nhds 0) :=
      squeeze_zero (fun _ ↦ typeIErrorProb_nonneg _ _) hb₁ h_ub_lim
    exact (tendsto_add_atTop_iff_nat 1).mp hlim_shift
  · have hc₁ : 0 < L₁ - E := sub_pos.mpr hEL₁
    have hc₂ : 0 < (L₂ + (R - Δ) - (pmfCondEntropy P + Δ)) - E := sub_pos.mpr hEL₂
    have hlim_ratio : Filter.Tendsto
        (fun n : ℕ ↦ 3 * (((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
            Real.exp (-((n + 1 : ℝ)) * (L₁ - E)) +
          ((n + 2 : ℝ) ^ (2 * Fintype.card (X × Y))) *
            Real.exp (-((n + 1 : ℝ)) * ((L₂ + (R - Δ) - (pmfCondEntropy P + Δ)) - E))))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul
        ((tendsto_pow_add_two_mul_exp_neg_atTop (Fintype.card (X × Y)) hc₁).add
          (tendsto_pow_add_two_mul_exp_neg_atTop (2 * Fintype.card (X × Y)) hc₂))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_ratio.eventually (ge_mem_nhds zero_lt_one))
    have hev_neg : ∀ᶠ n in Filter.atTop,
        ENNReal.ofReal E ≤ negDivLog n (typeIIErrorProb (iidBlockPMF Q n) (S.scheme n)) := by
      rw [eventually_atTop]
      refine ⟨N + 1, fun n hn ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      have hexp₁ : Real.exp (-((m + 1 : ℝ)) * L₁) =
          Real.exp (-((m + 1 : ℝ)) * (L₁ - E)) * Real.exp (-((m + 1 : ℝ)) * E) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp₂ : Real.exp (-((m + 1 : ℝ)) * (L₂ + (R - Δ) - (pmfCondEntropy P + Δ))) =
          Real.exp (-((m + 1 : ℝ)) * ((L₂ + (R - Δ) - (pmfCondEntropy P + Δ)) - E)) *
            Real.exp (-((m + 1 : ℝ)) * E) := by
        rw [← Real.exp_add]; congr 1; ring
      have hle_exp : typeIIErrorProb (iidBlockPMF Q (m + 1)) (S.scheme (m + 1)) ≤
          Real.exp (-E * (m + 1 : ℝ)) := by
        calc typeIIErrorProb (iidBlockPMF Q (m + 1)) (S.scheme (m + 1))
            ≤ 3 * (((m + 2 : ℝ) ^ Fintype.card (X × Y)) * Real.exp (-((m + 1 : ℝ)) * L₁) +
                ((m + 2 : ℝ) ^ (2 * Fintype.card (X × Y))) *
                  Real.exp (-((m + 1 : ℝ)) * (L₂ + (R - Δ) - (pmfCondEntropy P + Δ)))) := hb₂ m
          _ = (3 * (((m + 2 : ℝ) ^ Fintype.card (X × Y)) *
                  Real.exp (-((m + 1 : ℝ)) * (L₁ - E)) +
                ((m + 2 : ℝ) ^ (2 * Fintype.card (X × Y))) *
                  Real.exp (-((m + 1 : ℝ)) * ((L₂ + (R - Δ) - (pmfCondEntropy P + Δ)) - E)))) *
                Real.exp (-((m + 1 : ℝ)) * E) := by
                rw [hexp₁, hexp₂]; ring
          _ ≤ 1 * Real.exp (-((m + 1 : ℝ)) * E) :=
                mul_le_mul_of_nonneg_right (hN m (by omega)) (Real.exp_pos _).le
          _ = Real.exp (-E * (m + 1 : ℝ)) := by rw [one_mul]; congr 1; ring
      exact (le_negDivLog_iff (Nat.succ_pos m) (typeIIErrorProb_nonneg _ _)
        (typeIIErrorProb_le_one _ _)).mpr (by rw [Nat.cast_succ]; exact hle_exp)
    exact Filter.liminf_const (f := (Filter.atTop : Filter ℕ)) (ENNReal.ofReal E) ▸
      Filter.liminf_le_liminf (hev_neg.mono fun _ h ↦ h)

/-- **Shimokawa–Han–Amari no-quantization binning achievability**:
for every rate $R \ge H_P(X \mid Y)$, the pure binning exponent `binningExponent P Q R`
is achievable in the Stein regime: `binningExponent P Q R ≤ maxExponent P Q R`. -/
theorem binningExponent_le_maxExponent [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P Q : PMF (X × Y)) {R : ℝ} (hR : pmfCondEntropy P ≤ R) :
    binningExponent P Q R ≤ maxExponent P Q R := by
  rcases hR.eq_or_lt with hEq | hLt
  · have hR_nn : 0 ≤ R := hEq ▸ pmfCondEntropy_nonneg P
    let R_ : ℕ → ℝ := fun k ↦ R + 1 / (k + 1 : ℝ)
    have hR_lim : Filter.Tendsto R_ Filter.atTop (nhds R) := by
      simpa [R_, one_div] using (tendsto_const_nhds (x := R)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hE_cont : Continuous (binningExponent P Q : ℝ → ℝ≥0∞) := by
      have hE_eq : (binningExponent P Q : ℝ → ℝ≥0∞) = fun R ↦
          min (klDiv P.toMeasure Q.toMeasure)
            ((⨅ P' ∈ noQuantBinningConstraintSet P, klDiv P'.toMeasure Q.toMeasure) +
              ENNReal.ofReal (max (R - pmfCondEntropy P) 0)) :=
        funext fun R ↦ binningExponent_def P Q R
      rw [hE_eq]
      exact continuous_const.min (continuous_const.add
        (ENNReal.continuous_ofReal.comp
          ((continuous_id.sub continuous_const).max continuous_const)))
    have hE_lim : Filter.Tendsto (fun k ↦ binningExponent P Q (R_ k)) Filter.atTop
        (nhds (binningExponent P Q R)) :=
      (hE_cont.tendsto R).comp hR_lim
    have hAch : ∀ k : ℕ, IsAchievableSteinPair P Q (R_ k) (binningExponent P Q (R_ k)) := by
      intro k
      have hk_gt : pmfCondEntropy P < R_ k := by
        dsimp only [R_]
        have : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
        linarith
      have hk_nn : 0 ≤ R_ k := (pmfCondEntropy_nonneg P).trans hk_gt.le
      exact (isAchievableSteinPair_maxExponent P Q hk_nn).mono_exponent
        (binningExponent_le_maxExponent_of_lt P Q hk_gt)
    exact (isAchievableSteinPair_of_tendsto hR_nn hR_lim hE_lim hAch).le_maxExponent
  · exact binningExponent_le_maxExponent_of_lt P Q hLt

end BinningAchievability

end PaperLib.InformationTheory

end
