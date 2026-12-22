module

public import PaperLib.Probability.BranchingProcess.MarkedBinaryTree

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Generating Functions and Conditional Leaf-Generation Laws for Marked Binary Trees

This module develops leaf-count generating functions, joint depth generating functions,
marked-leaf exchangeability, and conditional leaf-generation distributions for subcritical binary
Galton–Watson trees under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.ae_finite_ulamHarrisAliveSet_markedBinaryGWMeasure`,
  `ProbabilityTheory.markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_zero`,
  `ProbabilityTheory.hasSum_ulamHarrisLeafCount_pow_markedBinaryGWMeasure`,
  `ProbabilityTheory.summable_ulamHarrisLeafCount_pow_markedBinaryGWMeasure`,
  `ProbabilityTheory.tsum_ulamHarrisLeafCount_pow_markedBinaryGWMeasure`,
  `ProbabilityTheory.summable_mul_pow_ulamHarrisLeafCount_markedBinaryGWMeasure`,
  `ProbabilityTheory.tsum_mul_pow_ulamHarrisLeafCount_markedBinaryGWMeasure`.
- `ProbabilityTheory.markedBinaryGWMeasure_real_markedLeafCount_eq_zero`,
  `ProbabilityTheory.markedBinaryGWMeasure_real_markedLeafCount_eq_one`,
  `ProbabilityTheory.integrable_markedLeafCount_markedBinaryGWMeasure`,
  `ProbabilityTheory.integral_markedLeafCount_markedBinaryGWMeasure`,
  `ProbabilityTheory.tsum_two_le_mul_markedLeafCount_markedBinaryGWMeasure`.
- `ProbabilityTheory.summable_mul_pow_markedBinaryGWLeafMeasure_gen_leafCount`,
  `ProbabilityTheory.tsum_mul_pow_markedBinaryGWLeafMeasure_gen_leafCount`,
  `ProbabilityTheory.tsum_pow_markedBinaryGWLeafMeasure_gen_leafCount`.

## References

* Céline Bonnet, Hélène Leman, *Site frequency spectrum of a rescued population under rare
  resistant mutations*, arXiv:2303.04069 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace ProbabilityTheory

/-! ### 1. Leaf-count and joint depth generating functions -/

section LeafCountGeneratingFunctions

private lemma isProbabilityMeasure_binary02 {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (binaryOffspringMeasure (1 - p) 0 p) :=
  isProbabilityMeasure_binaryOffspringMeasure (sub_nonneg.mpr hp.2) le_rfl hp.1 (by ring)

private lemma clamp_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : max 0 (min 1 x) = x := by
  rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma clamp_mem (x : ℝ) : max 0 (min 1 x) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

private lemma markedBinaryGWMeasure_map_fst (p β : ℝ) :
    (markedBinaryGWMeasure p β).map Prod.fst =
      gwTreeMeasure (binaryOffspringMeasure (1 - max 0 (min 1 p)) 0 (max 0 (min 1 p))) := by
  rw [markedBinaryGWMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

private lemma measurableSet_ulamHarrisLeafCount_eq (n : ℕ) :
    MeasurableSet {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ulamHarrisLeafCount ωm.1 = n} :=
  (measurable_ulamHarrisLeafCount.comp measurable_fst) (measurableSet_singleton n)

private lemma measurableSet_markedLeafCount_eq (k : ℕ) :
    MeasurableSet {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | markedLeafCount ωm = k} :=
  measurable_markedLeafCount (measurableSet_singleton k)

private lemma finite_ulamHarrisAliveSet_shift' {ω : List ℕ → ℕ}
    (hfin : (ulamHarrisAliveSet ω).Finite) {i : ℕ} (hi : i < ω []) :
    (ulamHarrisAliveSet (ulamHarrisShift [i] ω)).Finite := by
  refine Finite.of_finite_image (f := List.cons i) (hfin.subset ?_) List.cons_injective.injOn
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hi, hu⟩

private lemma two_le_ulamHarrisLeafCount_of_nil_eq_two {ω : List ℕ → ℕ}
    (hfin : (ulamHarrisAliveSet ω).Finite) (h2 : ω [] = 2) :
    2 ≤ ulamHarrisLeafCount ω := by
  have hsum := ulamHarrisLeafCount_eq_sum_ulamHarrisShift hfin (by rw [h2]; decide)
  rw [h2, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have h0 := one_le_ulamHarrisLeafCount
    (finite_ulamHarrisAliveSet_shift' (i := 0) hfin (by rw [h2]; decide))
  have h1 := one_le_ulamHarrisLeafCount
    (finite_ulamHarrisAliveSet_shift' (i := 1) hfin (by rw [h2]; decide))
  omega

private lemma ae_finite_ulamHarrisAliveSet_gwTree {p : ℝ} (hp : p ∈ Ico (0 : ℝ) (1 / 2)) :
    ∀ᵐ ω ∂gwTreeMeasure (binaryOffspringMeasure (1 - p) 0 p),
      (ulamHarrisAliveSet ω).Finite := by
  let μ := binaryOffspringMeasure (1 - p) 0 p
  have hprob := isProbabilityMeasure_binary02 ⟨hp.1, by linarith [hp.2]⟩
  have hsub : IsSubcriticalOffspring μ := isSubcriticalOffspring_binaryOffspringMeasure
    (by linarith [hp.2]) le_rfl hp.1 (by ring) (by linarith [hp.2])
  have hsurv : (gwTreeMeasure μ).real {ω | HasInfiniteUlamHarrisRay ω} = 0 := by
    rw [gwTreeMeasure_real_hasInfiniteUlamHarrisRay,
      gwSurvivalProb_eq_zero_of_isSubcriticalOffspring]
  have heq : {ω : List ℕ → ℕ | (ulamHarrisAliveSet ω).Finite}ᶜ =
      {ω | HasInfiniteUlamHarrisRay ω} := by
    ext ω; rw [mem_compl_iff, mem_ofPred_eq, ← Set.Infinite,
      ← hasInfiniteUlamHarrisRay_iff_infinite_ulamHarrisAliveSet, mem_ofPred_eq]
  rw [ae_iff]; change (gwTreeMeasure μ) {ω : List ℕ → ℕ | (ulamHarrisAliveSet ω).Finite}ᶜ = 0
  rw [heq]; exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hsurv

/-- For $p \in [0, 1/2)$, the Ulam–Harris alive tree $\mathcal{T}(\omega)$ is almost surely finite
under `ProbabilityTheory.markedBinaryGWMeasure` $p\;\beta$. -/
theorem ae_finite_ulamHarrisAliveSet_markedBinaryGWMeasure {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) :
    ∀ᵐ ωm ∂markedBinaryGWMeasure p β, (ulamHarrisAliveSet ωm.1).Finite := by
  have hfst : ∀ᵐ ω ∂(markedBinaryGWMeasure p β).map Prod.fst, (ulamHarrisAliveSet ω).Finite := by
    rw [markedBinaryGWMeasure_map_fst, clamp_eq ⟨hp.1, by linarith [hp.2]⟩]
    exact ae_finite_ulamHarrisAliveSet_gwTree hp
  rw [ae_iff] at hfst ⊢
  change markedBinaryGWMeasure p β
    (Prod.fst ⁻¹' {ω : List ℕ → ℕ | (ulamHarrisAliveSet ω).Finite}ᶜ) = 0
  rwa [← Measure.map_apply measurable_fst measurableSet_finite_ulamHarrisAliveSet.compl]

/-- When $p \in [0, 1/2)$, a tree has zero leaves with probability $0$ under
`ProbabilityTheory.markedBinaryGWMeasure` $p\;\beta$. -/
theorem markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_zero {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) :
    (markedBinaryGWMeasure p β).real {ωm | ulamHarrisLeafCount ωm.1 = 0} = 0 := by
  have hsub : {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ulamHarrisLeafCount ωm.1 = 0} ⊆
      {ωm | (ulamHarrisAliveSet ωm.1).Finite}ᶜ := fun _ h0 hfin ↦ by
    have := one_le_ulamHarrisLeafCount hfin; rw [mem_ofPred_eq] at h0; omega
  have h0 := measure_mono_null hsub
    (ae_iff.mp (ae_finite_ulamHarrisAliveSet_markedBinaryGWMeasure β hp))
  simp [Measure.real, h0]

private lemma markedBinaryGWMeasure_map_nil {p : ℝ} (β : ℝ) (hp : p ∈ Ico (0 : ℝ) (1 / 2)) :
    (markedBinaryGWMeasure p β).map (fun ωm ↦ ωm.1 []) = binaryOffspringMeasure (1 - p) 0 p := by
  have := isProbabilityMeasure_binary02 ⟨hp.1, by linarith [hp.2]⟩
  rw [show (fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦ ωm.1 []) =
      (fun ω : List ℕ → ℕ ↦ ω []) ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_pi_apply []) measurable_fst, markedBinaryGWMeasure_map_fst,
    clamp_eq ⟨hp.1, by linarith [hp.2]⟩, gwTreeMeasure_map_eval]

private lemma ae_nil_mem_zero_two_markedBinaryGWMeasure {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) :
    ∀ᵐ ωm ∂markedBinaryGWMeasure p β, ωm.1 [] = 0 ∨ ωm.1 [] = 2 := by
  have hm : Measurable (fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦ ωm.1 []) :=
    (measurable_pi_apply []).comp measurable_fst
  rw [ae_iff, show {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ¬ (ωm.1 [] = 0 ∨ ωm.1 [] = 2)} =
      (fun ωm ↦ ωm.1 []) ⁻¹' ({0, 2}ᶜ : Set ℕ) by ext; simp [not_or],
    ← Measure.map_apply hm (MeasurableSet.compl (by measurability)),
    markedBinaryGWMeasure_map_nil β hp, binaryOffspringMeasure_apply]
  simp

private lemma markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_beta_indep (p β₁ β₂ : ℝ)
    (n : ℕ) :
    (markedBinaryGWMeasure p β₁).real {ωm | ulamHarrisLeafCount ωm.1 = n} =
      (markedBinaryGWMeasure p β₂).real {ωm | ulamHarrisLeafCount ωm.1 = n} := by
  have hm : MeasurableSet {ω : List ℕ → ℕ | ulamHarrisLeafCount ω = n} :=
    measurable_ulamHarrisLeafCount (measurableSet_singleton n)
  rw [Measure.real, Measure.real,
    show {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ulamHarrisLeafCount ωm.1 = n} =
      Prod.fst ⁻¹' {ω : List ℕ → ℕ | ulamHarrisLeafCount ω = n} from rfl,
    ← Measure.map_apply measurable_fst hm, ← Measure.map_apply measurable_fst hm,
    markedBinaryGWMeasure_map_fst, markedBinaryGWMeasure_map_fst]

private lemma markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_one {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) :
    (markedBinaryGWMeasure p β).real {ωm | ulamHarrisLeafCount ωm.1 = 1} = 1 - p := by
  have hae : {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ulamHarrisLeafCount ωm.1 = 1} =ᵐ[
      markedBinaryGWMeasure p β] {ωm | ωm.1 [] = 0} := by
    filter_upwards [ae_finite_ulamHarrisAliveSet_markedBinaryGWMeasure β hp,
      ae_nil_mem_zero_two_markedBinaryGWMeasure β hp] with ωm hfin h02
    exact ⟨fun _ ↦ h02.resolve_right fun h2 ↦ by
      have := two_le_ulamHarrisLeafCount_of_nil_eq_two hfin h2; omega,
      ulamHarrisLeafCount_of_nil_eq_zero⟩
  have hm : Measurable (fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦ ωm.1 []) :=
    (measurable_pi_apply []).comp measurable_fst
  rw [measureReal_congr hae, Measure.real,
    show {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ωm.1 [] = 0} =
      (fun ωm ↦ ωm.1 []) ⁻¹' {0} from rfl,
    ← Measure.map_apply hm (measurableSet_singleton 0), markedBinaryGWMeasure_map_nil β hp,
    binaryOffspringMeasure_apply]
  simp [ENNReal.toReal_ofReal (by linarith [hp.2] : 0 ≤ 1 - p)]

private lemma setLIntegral_ulamHarrisLeafCount_rec {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) {n : ℕ} (hn : 2 ≤ n)
    {F : ((List ℕ → ℕ) × (List ℕ → Bool)) → ℝ≥0∞}
    {G : ((List ℕ → ℕ) × (List ℕ → Bool)) × ((List ℕ → ℕ) × (List ℕ → Bool)) → ℝ≥0∞}
    (hGm : Measurable G)
    (hFG : ∀ ωm, (ulamHarrisAliveSet ωm.1).Finite → ωm.1 [] = 2 →
      F ωm = G (markedUlamHarrisShift [0] ωm, markedUlamHarrisShift [1] ωm)) :
    ∫⁻ ωm in {ωm | ulamHarrisLeafCount ωm.1 = n}, F ωm ∂markedBinaryGWMeasure p β =
      ENNReal.ofReal p * ∑ i ∈ Finset.Ico 1 n,
        ∫⁻ z in {ωm | ulamHarrisLeafCount ωm.1 = i} ×ˢ
          {ωm | ulamHarrisLeafCount ωm.1 = n - i},
          G z ∂((markedBinaryGWMeasure p β).prod (markedBinaryGWMeasure p β)) := by
  let P := markedBinaryGWMeasure p β
  let A : ℕ → Set ((List ℕ → ℕ) × (List ℕ → Bool)) := fun k ↦ {ωm | ulamHarrisLeafCount ωm.1 = k}
  let Φ := fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦
    (ωm.1 [], (markedUlamHarrisShift [0] ωm, markedUlamHarrisShift [1] ωm))
  let S : ℕ → Set ((List ℕ → ℕ) × (List ℕ → Bool)) := fun i ↦ Φ ⁻¹' ({2} ×ˢ (A i ×ˢ A (n - i)))
  have hΦ : Measurable Φ := ((measurable_pi_apply []).comp measurable_fst).prodMk
    ((measurable_markedUlamHarrisShift [0]).prodMk (measurable_markedUlamHarrisShift [1]))
  have hTm : ∀ i, MeasurableSet ({2} ×ˢ (A i ×ˢ A (n - i))) := fun i ↦
    (measurableSet_singleton 2).prod
      ((measurableSet_ulamHarrisLeafCount_eq i).prod (measurableSet_ulamHarrisLeafCount_eq _))
  have hSm : ∀ i, MeasurableSet (S i) := fun i ↦ (hTm i).preimage hΦ
  have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 n : Set ℕ) S := fun _ _ _ _ hij ↦
    Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.2.1.symm.trans hj.2.1)
  have hae : (A n).indicator F =ᵐ[P]
      (⋃ i ∈ Finset.Ico 1 n, S i).indicator (fun ωm ↦ G (Φ ωm).2) := by
    filter_upwards [ae_finite_ulamHarrisAliveSet_markedBinaryGWMeasure β hp,
      ae_nil_mem_zero_two_markedBinaryGWMeasure β hp] with ωm hfin h02
    have hiff : ωm ∈ A n ↔ ωm ∈ ⋃ i ∈ Finset.Ico 1 n, S i := by
      simp only [A, S, Φ, mem_iUnion, Finset.mem_Ico, exists_prop, mem_preimage, mem_prod,
        mem_singleton_iff, mem_ofPred_eq, markedUlamHarrisShift_fst]
      refine ⟨fun hlam ↦ ?_, fun ⟨i, _, h2, hlam0, hlam1⟩ ↦ ?_⟩
      · rcases h02 with h0 | h2
        · exfalso; have := ulamHarrisLeafCount_of_nil_eq_zero h0; omega
        · have hsum := ulamHarrisLeafCount_eq_sum_ulamHarrisShift hfin (by rw [h2]; decide)
          rw [h2, Finset.sum_range_succ, Finset.sum_range_one] at hsum
          have h0 := one_le_ulamHarrisLeafCount
            (finite_ulamHarrisAliveSet_shift' (i := 0) hfin (by rw [h2]; decide))
          have h1 := one_le_ulamHarrisLeafCount
            (finite_ulamHarrisAliveSet_shift' (i := 1) hfin (by rw [h2]; decide))
          exact ⟨_, ⟨h0, by omega⟩, h2, rfl, by omega⟩
      · have hsum := ulamHarrisLeafCount_eq_sum_ulamHarrisShift hfin (by rw [h2]; decide)
        rw [h2, Finset.sum_range_succ, Finset.sum_range_one] at hsum; omega
    by_cases hmem : ωm ∈ A n
    · obtain ⟨i, _, hSi⟩ := mem_iUnion₂.mp (hiff.mp hmem)
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mp hmem), hFG ωm hfin hSi.1]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff.mpr hmem)]
  have hterm : ∀ i, ∫⁻ ωm in S i, G (Φ ωm).2 ∂P =
      ENNReal.ofReal p * ∫⁻ z in A i ×ˢ A (n - i), G z ∂(P.prod P) := fun i ↦ by
    have := isProbabilityMeasure_binary02 ⟨hp.1, by linarith [hp.2]⟩
    have hms : Measurable (fun x : ℕ × (((List ℕ → ℕ) × (List ℕ → Bool)) ×
        ((List ℕ → ℕ) × (List ℕ → Bool))) ↦ G x.2) := hGm.comp measurable_snd
    rw [show S i = Φ ⁻¹' ({2} ×ˢ (A i ×ˢ A (n - i))) from rfl,
      ← setLIntegral_map (hTm i) hms hΦ, markedBinaryGWMeasure_map_root_shift,
      clamp_eq ⟨hp.1, by linarith [hp.2]⟩, ← Measure.prod_restrict {2} (A i ×ˢ A (n - i)),
      lintegral_prod _ hms.aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ, binaryOffspringMeasure_apply]
    simp [mul_comm, P]
  rw [← lintegral_indicator (measurableSet_ulamHarrisLeafCount_eq n), lintegral_congr_ae hae,
    lintegral_indicator (Finset.measurableSet_biUnion _ fun i _ ↦ hSm i),
    lintegral_biUnion_finset hdisj (fun i _ ↦ hSm i) (fun ωm ↦ G (Φ ωm).2)]
  simp_rw [hterm, ← Finset.mul_sum]; dsimp only [P, A]

private lemma markedBinaryGWMeasure_real_ulamHarrisLeafCount_rec {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) {n : ℕ} (hn : 2 ≤ n) :
    (markedBinaryGWMeasure p β).real {ωm | ulamHarrisLeafCount ωm.1 = n} =
      p * ∑ i ∈ Finset.Ico 1 n,
        (markedBinaryGWMeasure p β).real {ωm | ulamHarrisLeafCount ωm.1 = i} *
          (markedBinaryGWMeasure p β).real {ωm | ulamHarrisLeafCount ωm.1 = n - i} := by
  have hrec := setLIntegral_ulamHarrisLeafCount_rec β hp hn (F := 1) (G := 1) measurable_const
    (fun _ _ _ ↦ rfl)
  simp only [Pi.one_apply, setLIntegral_one, Measure.prod_prod] at hrec
  rw [Measure.real, hrec, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.1,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [ENNReal.toReal_mul, Measure.real]

private def catalanLeafCoeff : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => ∑ i ∈ (Finset.Ico 1 (n + 2)).attach,
      catalanLeafCoeff i.val * catalanLeafCoeff (n + 2 - i.val)
termination_by n => n
decreasing_by
  · exact (Finset.mem_Ico.mp i.property).2
  · have := (Finset.mem_Ico.mp i.property).1; omega

private lemma catalanLeafCoeff_add_two (n : ℕ) :
    catalanLeafCoeff (n + 2) =
      ∑ i ∈ Finset.Ico 1 (n + 2), catalanLeafCoeff i * catalanLeafCoeff (n + 2 - i) := by
  rw [catalanLeafCoeff]
  exact Finset.sum_attach (Finset.Ico 1 (n + 2))
    (fun i ↦ catalanLeafCoeff i * catalanLeafCoeff (n + 2 - i))

private lemma catalanLeafCoeff_nonneg (n : ℕ) : 0 ≤ catalanLeafCoeff n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · rw [catalanLeafCoeff]
    · rw [catalanLeafCoeff]; norm_num
    · rw [catalanLeafCoeff_add_two]
      exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (ih i (Finset.mem_Ico.mp hi).2)
        (ih (n + 2 - i) (by have := (Finset.mem_Ico.mp hi).1; omega))

private lemma markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_catalan {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) {n : ℕ} (hn : 1 ≤ n) :
    (markedBinaryGWMeasure p β).real {ωm | ulamHarrisLeafCount ωm.1 = n} =
      catalanLeafCoeff n * (1 - p) ^ n * p ^ (n - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · omega
    · rw [markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_one β hp, catalanLeafCoeff]; simp
    · rw [markedBinaryGWMeasure_real_ulamHarrisLeafCount_rec β hp (by omega),
        catalanLeafCoeff_add_two, Finset.mul_sum]; simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hi1, him⟩ := Finset.mem_Ico.mp hi
      rw [ih i him hi1, ih (m + 2 - i) (by omega) (by omega)]
      have h1 : (1 - p) ^ i * (1 - p) ^ (m + 2 - i) = (1 - p) ^ (m + 2) := by
        rw [← pow_add]; congr 1; omega
      have h2 : p * (p ^ (i - 1) * p ^ (m + 2 - i - 1)) = p ^ (m + 2 - 1) := by
        rw [← pow_add, ← pow_succ']; congr 1; omega
      calc p * (catalanLeafCoeff i * (1 - p) ^ i * p ^ (i - 1) *
              (catalanLeafCoeff (m + 2 - i) * (1 - p) ^ (m + 2 - i) * p ^ (m + 2 - i - 1)))
          = catalanLeafCoeff i * catalanLeafCoeff (m + 2 - i) *
              ((1 - p) ^ i * (1 - p) ^ (m + 2 - i)) *
              (p * (p ^ (i - 1) * p ^ (m + 2 - i - 1))) := by ring
        _ = _ := by rw [h1, h2]

private lemma tsum_ulamHarrisLeafCount_eq_one (p β : ℝ) :
    HasSum
      (fun n : ℕ ↦ (markedBinaryGWMeasure p β).real {ωm | ulamHarrisLeafCount ωm.1 = n}) 1 := by
  let P := markedBinaryGWMeasure p β
  have hdisj : Pairwise fun i j : ℕ ↦
      Disjoint {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ulamHarrisLeafCount ωm.1 = i}
        {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ulamHarrisLeafCount ωm.1 = j} := fun _ _ hij ↦
    Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.symm.trans hj)
  have hsum : ∑' n : ℕ, P {ωm | ulamHarrisLeafCount ωm.1 = n} = 1 := by
    rw [← measure_iUnion hdisj measurableSet_ulamHarrisLeafCount_eq,
      show (⋃ n : ℕ, {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ulamHarrisLeafCount ωm.1 = n}) =
        univ by ext; simp, measure_univ]
  have hsumm : Summable fun n : ℕ ↦ P.real {ωm | ulamHarrisLeafCount ωm.1 = n} :=
    ENNReal.summable_toReal (by rw [hsum]; exact ENNReal.one_ne_top)
  have hval : ∑' n : ℕ, P.real {ωm | ulamHarrisLeafCount ωm.1 = n} = 1 := by
    simp_rw [Measure.real]
    rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top P _), hsum, ENNReal.toReal_one]
  simpa [hval] using hsumm.hasSum

private lemma hasSum_catalanLeafCoeff_mul {q : ℝ} (hq : q ∈ Ico (0 : ℝ) (1 / 2)) :
    HasSum (fun n : ℕ ↦ catalanLeafCoeff n * (q * (1 - q)) ^ n) q := by
  rcases eq_or_lt_of_le hq.1 with rfl | hq0
  · convert hasSum_zero with n; cases n <;> simp [catalanLeafCoeff]
  · have h1 := (tsum_ulamHarrisLeafCount_eq_one q 0).mul_left q
    rw [mul_one] at h1
    refine h1.congr_fun fun n ↦ ?_
    cases n with
    | zero => rw [catalanLeafCoeff, zero_mul,
        markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_zero 0 hq, mul_zero]
    | succ k =>
      rw [markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_catalan 0 hq (Nat.succ_pos k)]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; rw [mul_pow, pow_succ q k]; ring

/-- Closed-form `HasSum` for the leaf-count probability generating series under
`ProbabilityTheory.markedBinaryGWMeasure` $p\;\beta$ for $p \in (0, 1/2)$ and $y \in [0, 1]$. -/
theorem hasSum_ulamHarrisLeafCount_pow_markedBinaryGWMeasure {p y : ℝ} (β : ℝ)
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) 1) :
    HasSum
      (fun n : ℕ ↦
        if 1 ≤ n then
          y ^ n * (markedBinaryGWMeasure p β).real {ωm | ulamHarrisLeafCount ωm.1 = n}
        else 0)
      (conjBinaryProb p y / p) := by
  have hq_mem := conjBinaryProb_mem_Icc ⟨hp.1.le, hp.2.le⟩ hy
  refine ((hasSum_catalanLeafCoeff_mul ⟨hq_mem.1, hq_mem.2.trans_lt hp.2⟩).div_const p).congr_fun
    fun n ↦ ?_
  cases n with
  | zero => simp [catalanLeafCoeff]
  | succ k =>
    have hq_id := conjBinaryProb_mul_one_sub p hy
    simp only [Nat.succ_eq_add_one, Nat.le_add_left, ↓reduceIte,
      markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_beta_indep p β 0 (k + 1),
      markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_catalan 0 ⟨hp.1.le, hp.2⟩
        (Nat.succ_pos k), Nat.add_sub_cancel]
    rw [hq_id, mul_pow, mul_pow, pow_succ p k]; field_simp [hp.1.ne']

/-- Summability of the leaf-count probability generating series under
`ProbabilityTheory.markedBinaryGWMeasure` $p\;\beta$ for $p \in (0, 1/2)$ and $y \in [0, 1]$. -/
theorem summable_ulamHarrisLeafCount_pow_markedBinaryGWMeasure {p y : ℝ} (β : ℝ)
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) 1) :
    Summable fun n : ℕ ↦
      if 1 ≤ n then
        y ^ n * (markedBinaryGWMeasure p β).real {ωm | ulamHarrisLeafCount ωm.1 = n}
      else 0 :=
  (hasSum_ulamHarrisLeafCount_pow_markedBinaryGWMeasure β hp hy).summable

/-- Closed-form probability generating function of `ProbabilityTheory.ulamHarrisLeafCount` under
`ProbabilityTheory.markedBinaryGWMeasure` $p\;\beta$ for $p \in (0, 1/2)$ and $y \in [0, 1]$:
$\sum_{n=1}^\infty y^n \mathbb{P}_{p, \beta}(\lambda = n) = \tilde{p}(y) / p$. -/
theorem tsum_ulamHarrisLeafCount_pow_markedBinaryGWMeasure {p y : ℝ} (β : ℝ)
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) 1) :
    ∑' n : ℕ,
        (if 1 ≤ n then
          y ^ n * (markedBinaryGWMeasure p β).real {ωm | ulamHarrisLeafCount ωm.1 = n}
        else 0) =
      conjBinaryProb p y / p :=
  (hasSum_ulamHarrisLeafCount_pow_markedBinaryGWMeasure β hp hy).tsum_eq

private lemma leafCountProb_geom_radius {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ (C r R : ℝ), 0 < r ∧ 1 < R ∧ R * r < 1 ∧ ∀ n : ℕ,
      (markedBinaryGWMeasure p 0).real {ωm | ulamHarrisLeafCount ωm.1 = n} ≤ C * r ^ n := by
  let q₀ := (p + 1 / 2) / 2
  have hq₀ : q₀ ∈ Ioo 0 (1 / 2) := ⟨by dsimp [q₀]; linarith [hp.1], by dsimp [q₀]; linarith [hp.2]⟩
  have hqp : 0 < q₀ * (1 - q₀) := mul_pos hq₀.1 (by linarith [hq₀.2])
  have hlt : p * (1 - p) < q₀ * (1 - q₀) := by
    have := mul_pos (show 0 < q₀ - p by dsimp [q₀]; linarith [hp.2])
      (show 0 < 1 - p - q₀ by dsimp [q₀]; linarith [hp.2])
    linarith [show q₀ * (1 - q₀) - p * (1 - p) = (q₀ - p) * (1 - p - q₀) by ring]
  let A := q₀ * (1 - q₀); let B := p * (1 - p); let r := B / A; let R := (1 + r⁻¹) / 2
  have hr0 : 0 < r := div_pos (mul_pos hp.1 (by linarith [hp.2])) hqp
  have hR1 : 1 < R := by
    have := (one_lt_inv₀ hr0).mpr ((div_lt_one hqp).mpr hlt); dsimp [R]; linarith
  refine ⟨q₀ / p, r, R, hr0, hR1, by
    rw [show R * r = (r + 1) / 2 by dsimp [R]; field_simp [hr0.ne']]
    linarith [(div_lt_one hqp).mpr hlt], fun n ↦ ?_⟩
  cases n with
  | zero =>
    rw [markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_zero 0 ⟨hp.1.le, hp.2⟩,
      pow_zero, mul_one]
    exact div_nonneg hq₀.1.le hp.1.le
  | succ k =>
    have hsum := hasSum_catalanLeafCoeff_mul ⟨hq₀.1.le, hq₀.2⟩
    have hle := (le_div_iff₀ (pow_pos hqp (k + 1))).mpr
      ((hsum.summable.le_tsum (k + 1) fun m _ ↦
        mul_nonneg (catalanLeafCoeff_nonneg m) (pow_nonneg hqp.le m)).trans_eq hsum.tsum_eq)
    rw [markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_catalan 0 ⟨hp.1.le, hp.2⟩
      (Nat.succ_pos k), Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hB : B ^ (k + 1) / p = (1 - p) ^ (k + 1) * p ^ k := by
      dsimp [B]; rw [mul_pow, pow_succ p k]; field_simp [hp.1.ne']
    calc catalanLeafCoeff (k + 1) * (1 - p) ^ (k + 1) * p ^ k
        ≤ (q₀ / A ^ (k + 1)) * ((1 - p) ^ (k + 1) * p ^ k) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hle
            (mul_nonneg (pow_nonneg (by linarith [hp.2]) _) (pow_nonneg hp.1.le _))
      _ = (q₀ / p) * r ^ (k + 1) := by
          rw [← hB]; dsimp [r]; rw [div_pow]; field_simp [hp.1.ne', (pow_pos hqp (k + 1)).ne']

private lemma hasDerivAt_leafSeries {a : ℕ → ℝ} {C r R : ℝ}
    (hr0 : 0 < r) (hR : 1 < R) (hRr : R * r < 1) (ha : ∀ n, 0 ≤ a n ∧ a n ≤ C * r ^ n) :
    (Summable fun n : ℕ ↦ (n : ℝ) * R ^ (n - 1) * a n) ∧
    (∀ z ∈ Ioo (-R) R, HasDerivAt (fun w ↦ ∑' n : ℕ, w ^ n * a n)
      (∑' n : ℕ, (n : ℝ) * z ^ (n - 1) * a n) z) := by
  have hnorm : ‖R * r‖ < 1 := by rwa [Real.norm_of_nonneg (mul_nonneg (by linarith) hr0.le)]
  have hsumR : Summable fun n : ℕ ↦ (n : ℝ) * R ^ (n - 1) * a n := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
      (pow_nonneg (by linarith : (0 : ℝ) ≤ R) _)) (ha n).1) (fun n ↦ ?_)
      ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_left (C / R))
    cases n with
    | zero => simp
    | succ k =>
      refine (mul_le_mul_of_nonneg_left (ha (k + 1)).2 (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (by linarith : (0 : ℝ) ≤ R) k))).trans_eq ?_
      rw [mul_pow]; field_simp [(by linarith : R ≠ 0)]; ring
  have hterm : ∀ (n : ℕ) (w : ℝ), w ∈ Ioo (-R) R →
      HasDerivAt (fun x ↦ x ^ n * a n) ((n : ℝ) * w ^ (n - 1) * a n) w := fun n w _ ↦
    (hasDerivAt_pow n w).mul_const (a n)
  refine ⟨hsumR, fun z hz ↦ hasDerivAt_tsum_of_isPreconnected hsumR isOpen_Ioo isPreconnected_Ioo
    hterm (fun n w hw ↦ ?_) (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Ioo (-R) R)
    (summable_of_ne_finset_zero (s := {0})
      fun n hn ↦ by simp only [Finset.mem_singleton] at hn; simp [hn]) hz⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
    abs_of_nonneg (ha n).1, abs_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg w) (abs_lt.mpr hw).le _) (Nat.cast_nonneg n)) (ha n).1

private lemma hasDerivAt_conjBinaryProb_div {p z : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2))
    (hz : z ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun w ↦ conjBinaryProb p w / p)
      ((1 - p) / Real.sqrt (1 - 4 * p * (1 - p) * z)) z := by
  have hdisc : 0 < 1 - 4 * p * (1 - p) * z := by
    rw [show 1 - 4 * p * (1 - p) * z = (1 - z) + z * (1 - 2 * p) ^ 2 by ring]
    rcases eq_or_lt_of_le hz.1 with rfl | hz0
    · norm_num
    · linarith [hz.2, mul_pos hz0 (sq_pos_of_pos (by linarith [hp.2] : 0 < 1 - 2 * p))]
  have hlin : HasDerivAt (fun w : ℝ ↦ 1 - 4 * p * (1 - p) * w) (-(4 * p * (1 - p))) z := by
    simpa using ((hasDerivAt_id z).const_mul (4 * p * (1 - p))).const_sub 1
  have hconj := (((Real.hasDerivAt_sqrt hdisc.ne').comp z hlin).const_sub 1).div_const (2 * p)
  rw [show (fun w ↦ conjBinaryProb p w / p) =
      fun w ↦ (1 - Real.sqrt (1 - 4 * p * (1 - p) * w)) / (2 * p) by
    ext w; rw [conjBinaryProb_def]; ring]
  rwa [show (-((1 / (2 * Real.sqrt (1 - 4 * p * (1 - p) * z))) *
      (-(4 * p * (1 - p))))) / (2 * p) =
      (1 - p) / Real.sqrt (1 - 4 * p * (1 - p) * z) by field_simp [hp.1.ne']; ring] at hconj

/-- Summability of the derivative leaf-count generating series under
`ProbabilityTheory.markedBinaryGWMeasure` $p\;\beta$ for $p \in (0, 1/2)$ and
$y \in [0, 1]$. -/
theorem summable_mul_pow_ulamHarrisLeafCount_markedBinaryGWMeasure {p y : ℝ} (β : ℝ)
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) 1) :
    Summable fun n : ℕ ↦
      (n : ℝ) * y ^ (n - 1) *
        (markedBinaryGWMeasure p β).real {ωm | ulamHarrisLeafCount ωm.1 = n} := by
  obtain ⟨C, r, R, hr0, hR1, hRr, hbound⟩ := leafCountProb_geom_radius hp
  refine (hasDerivAt_leafSeries hr0 hR1 hRr fun n ↦
    ⟨measureReal_nonneg, hbound n⟩).1.of_nonneg_of_le
    (fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hy.1 _)) measureReal_nonneg)
    fun n ↦ ?_
  rw [markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_beta_indep p β 0 n]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hy.1 (hy.2.trans hR1.le) _) (Nat.cast_nonneg n)) measureReal_nonneg

/-- Derivative generating function of `ProbabilityTheory.ulamHarrisLeafCount` under
`ProbabilityTheory.markedBinaryGWMeasure` $p\;\beta$ for $p \in (0, 1/2)$ and $y \in [0, 1]$:
$\sum_{n=1}^\infty n y^{n-1} \mathbb{P}_{p, \beta}(\lambda = n) =
(1 - p)/\sqrt{1 - 4p(1 - p)y}$. -/
theorem tsum_mul_pow_ulamHarrisLeafCount_markedBinaryGWMeasure {p y : ℝ} (β : ℝ)
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) 1) :
    ∑' n : ℕ, (n : ℝ) * y ^ (n - 1) *
        (markedBinaryGWMeasure p β).real {ωm | ulamHarrisLeafCount ωm.1 = n} =
      (1 - p) / Real.sqrt (1 - 4 * p * (1 - p) * y) := by
  simp_rw [markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_beta_indep p β 0]
  obtain ⟨C, r, R, hr0, hR1, hRr, hbound⟩ := leafCountProb_geom_radius hp
  obtain ⟨hsumR, hderiv⟩ :=
    hasDerivAt_leafSeries hr0 hR1 hRr fun n ↦ ⟨measureReal_nonneg, hbound n⟩
  let F' : ℝ → ℝ := fun z ↦ ∑' n : ℕ, (n : ℝ) * z ^ (n - 1) *
    (markedBinaryGWMeasure p 0).real {ωm | ulamHarrisLeafCount ωm.1 = n}
  have hF_eq : ∀ z ∈ Ioo (0 : ℝ) 1, (∑' n : ℕ, z ^ n *
      (markedBinaryGWMeasure p 0).real {ωm | ulamHarrisLeafCount ωm.1 = n}) =
      conjBinaryProb p z / p := fun z hz ↦ by
    rw [← tsum_ulamHarrisLeafCount_pow_markedBinaryGWMeasure 0 hp ⟨hz.1.le, hz.2.le⟩]
    exact tsum_congr fun n ↦ by
      cases n <;> simp [markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_zero 0 ⟨hp.1.le, hp.2⟩]
  have hF'_Ioo : ∀ z ∈ Ioo (0 : ℝ) 1,
      F' z = (1 - p) / Real.sqrt (1 - 4 * p * (1 - p) * z) := fun z hz ↦
    (hderiv z ⟨by linarith [hz.1], by linarith [hz.2]⟩).unique
      ((hasDerivAt_conjBinaryProb_div hp ⟨hz.1.le, hz.2.le⟩).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hz.1 hz.2) hF_eq))
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · have h0 : F' 0 = 1 - p := by
      dsimp [F']; rw [tsum_eq_single 1]
      · simp [markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_one 0 ⟨hp.1.le, hp.2⟩]
      · intro n hn; rcases n with _ | _ | _ <;> simp_all
    simpa [h0]
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · have hcont : ContinuousOn F' (Ioo (-R) R) := continuousOn_tsum (fun n ↦ by fun_prop) hsumR
        fun n z hz ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
            abs_of_nonneg measureReal_nonneg, abs_pow]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg z) (abs_lt.mpr hz).le _) (Nat.cast_nonneg n))
            measureReal_nonneg
      have hdisc : 0 < 1 - 4 * p * (1 - p) * 1 := by
        rw [show 1 - 4 * p * (1 - p) * 1 = (1 - 2 * p) ^ 2 by ring]
        exact sq_pos_of_pos (by linarith [hp.2])
      exact tendsto_nhds_unique
        ((hcont.continuousAt (Ioo_mem_nhds (by linarith) hR1)).tendsto.mono_left nhdsWithin_le_nhds)
        (((continuousAt_const.div ((continuousAt_const.sub (continuousAt_const.mul
            continuousAt_id)).sqrt) (Real.sqrt_ne_zero'.mpr hdisc)).tendsto.mono_left
          nhdsWithin_le_nhds).congr' (by
          filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with z hz
          exact (hF'_Ioo z hz).symm))
    · exact hF'_Ioo y ⟨hy0, hy1⟩

private lemma lintegral_eq_tsum_level {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℕ} (hf : Measurable f) (g : ℕ → ℝ≥0∞) :
    ∫⁻ x, g (f x) ∂μ = ∑' n : ℕ, g n * μ {x | f x = n} := by
  have hm : ∀ n : ℕ, MeasurableSet {x' : α | f x' = n} := fun n ↦ hf (measurableSet_singleton n)
  have hpart : (fun x ↦ g (f x)) =
      fun x ↦ ∑' n : ℕ, {x' : α | f x' = n}.indicator (fun _ ↦ g n) x := funext fun x ↦ by
    symm; rw [tsum_eq_single (f x)]
    · simp
    · intro n hn; simp [mem_ofPred_eq, Ne.symm hn]
  conv_lhs => rw [hpart]
  rw [lintegral_tsum fun n ↦ (measurable_const.indicator (hm n)).aemeasurable]
  exact tsum_congr fun n ↦ by rw [lintegral_indicator (hm n), setLIntegral_const]

private noncomputable def bernoulliInfPi (β : ℝ) : Measure (List ℕ → Bool) :=
  Measure.infinitePi fun _ : List ℕ ↦
    bernoulliMeasure true false ⟨max 0 (min 1 β), clamp_mem β⟩

private lemma isProbabilityMeasure_bernoulliInfPi (β : ℝ) :
    IsProbabilityMeasure (bernoulliInfPi β) := by dsimp [bernoulliInfPi]; infer_instance

private lemma bernoulliInfPi_singleton_true {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (u : List ℕ) :
    bernoulliInfPi β {m | m u = true} = ENNReal.ofReal β := by
  have hc : (⟨max 0 (min 1 β), clamp_mem β⟩ : unitInterval) = ⟨β, hβ⟩ := Subtype.ext (clamp_eq hβ)
  rw [bernoulliInfPi, show {m : List ℕ → Bool | m u = true} = (fun m ↦ m u) ⁻¹' {true} from rfl,
    ← Measure.map_apply (measurable_pi_apply u) .of_discrete, Measure.infinitePi_map_eval, hc,
    bernoulliMeasure_apply_of_mem_of_notMem _ .of_discrete rfl (by decide),
    ENNReal.ofReal_eq_coe_nnreal hβ.1]; rfl

private lemma bernoulliInfPi_pi_subset {L M : Finset (List ℕ)} (hML : M ⊆ L)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    bernoulliInfPi β (Set.pi (L : Set (List ℕ)) fun u ↦ if u ∈ M then {true} else {false}) =
      ENNReal.ofReal (β ^ M.card * (1 - β) ^ (L.card - M.card)) := by
  have hc : (⟨max 0 (min 1 β), clamp_mem β⟩ : unitInterval) = ⟨β, hβ⟩ := Subtype.ext (clamp_eq hβ)
  rw [bernoulliInfPi, Measure.infinitePi_pi _ fun _ _ ↦ .of_discrete]
  have hprod : (∏ u ∈ L, bernoulliMeasure true false ⟨max 0 (min 1 β), clamp_mem β⟩
      (if u ∈ M then {true} else {false})) =
      ∏ u ∈ L, if u ∈ M then ENNReal.ofReal β else ENNReal.ofReal (1 - β) :=
    Finset.prod_congr rfl fun u _ ↦ by
      rw [hc]; split_ifs
      · rw [bernoulliMeasure_apply_of_mem_of_notMem _ .of_discrete rfl (by decide),
          ENNReal.ofReal_eq_coe_nnreal hβ.1]; rfl
      · rw [bernoulliMeasure_apply_of_notMem_of_mem _ .of_discrete (by decide) rfl,
          ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hβ.2)]; rfl
  have hfn : (L.filter (· ∉ M)).card = L.card - M.card := by
    rw [show L.filter (· ∉ M) = L \ M by ext; simp]
    have := Finset.card_sdiff_add_card_inter L M; rw [Finset.inter_eq_right.mpr hML] at this; omega
  rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    show L.filter (· ∈ M) = M by ext u; simp only [Finset.mem_filter]; tauto, hfn,
    ← ENNReal.ofReal_pow hβ.1, ← ENNReal.ofReal_pow (sub_nonneg.mpr hβ.2),
    ← ENNReal.ofReal_mul (pow_nonneg hβ.1 _)]

private lemma setOf_markedLeafCount_eq_biUnion {ω : List ℕ → ℕ}
    (hfin : (ulamHarrisAliveSet ω).Finite) (k : ℕ) :
    {m : List ℕ → Bool | markedLeafCount (ω, m) = k} =
      ⋃ M ∈ (finite_ulamHarrisLeafSet hfin).toFinset.powersetCard k,
        Set.pi ((finite_ulamHarrisLeafSet hfin).toFinset : Set (List ℕ))
          (fun u ↦ if u ∈ M then {true} else {false}) := by
  classical
  set L := (finite_ulamHarrisLeafSet hfin).toFinset
  have hM : ∀ m : List ℕ → Bool,
      ((L.filter fun u ↦ m u = true) : Set (List ℕ)) = markedLeafSet (ω, m) := fun m ↦ by
    ext u; simp [L, (finite_ulamHarrisLeafSet hfin).mem_toFinset]
  ext m; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_powersetCard, Finset.mem_coe,
    Set.mem_pi, exists_prop]
  refine ⟨fun hk ↦ ⟨L.filter fun u ↦ m u = true, ⟨Finset.filter_subset _ L, by
      rw [← Set.ncard_coe_finset, hM m, ← markedLeafCount_apply]; exact hk⟩,
    fun u hu ↦ by by_cases h : m u = true <;> simp [Finset.mem_filter.mpr, hu, h]⟩,
    fun ⟨M, ⟨hML, hcard⟩, hm⟩ ↦ ?_⟩
  have hMeq : L.filter (fun u ↦ m u = true) = M := by
    ext u; simp only [Finset.mem_filter]
    exact ⟨fun ⟨huL, hmu⟩ ↦ by by_contra huM; have := hm u huL; simp [huM, hmu] at this,
      fun huM ↦ ⟨hML huM, by simpa [huM] using hm u (hML huM)⟩⟩
  rw [markedLeafCount_apply, ← hM m, Set.ncard_coe_finset, hMeq, hcard]

private lemma bernoulliInfPi_biUnion_pi {L : Finset (List ℕ)} {F : Finset (Finset (List ℕ))}
    {k : ℕ} (hF : ∀ M ∈ F, M ⊆ L ∧ M.card = k) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    bernoulliInfPi β (⋃ M ∈ F, Set.pi (L : Set (List ℕ)) fun u ↦
        if u ∈ M then {true} else {false}) =
      (F.card : ℝ≥0∞) * ENNReal.ofReal (β ^ k * (1 - β) ^ (L.card - k)) := by
  rw [measure_biUnion_finset]
  · rw [Finset.sum_congr rfl fun M hM ↦ by rw [bernoulliInfPi_pi_subset (hF M hM).1 hβ,
      (hF M hM).2], Finset.sum_const, nsmul_eq_mul]
  · intro M₁ hM₁ M₂ hM₂ hne; refine Set.disjoint_left.mpr fun m hm₁ hm₂ ↦ hne ?_; ext u
    have hmem : ∀ M ∈ F, (∀ v ∈ L, m v ∈ if v ∈ M then ({true} : Set Bool) else {false}) →
        (u ∈ M ↔ u ∈ L ∧ m u = true) := fun M hM hm ↦
      ⟨fun hu ↦ ⟨(hF M hM).1 hu, by simpa [hu] using hm u ((hF M hM).1 hu)⟩,
      fun ⟨huL, hmu⟩ ↦ by by_contra hu; have := hm u huL; simp [hu, hmu] at this⟩
    exact (hmem M₁ hM₁ hm₁).trans (hmem M₂ hM₂ hm₂).symm
  · exact fun _ _ ↦ MeasurableSet.pi L.countable_toSet fun _ _ ↦ .of_discrete

private lemma bernoulliInfPi_markedLeafCount_eq_k {ω : List ℕ → ℕ}
    (hfin : (ulamHarrisAliveSet ω).Finite) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    bernoulliInfPi β {m | markedLeafCount (ω, m) = k} =
      ((ulamHarrisLeafCount ω).choose k : ℝ≥0∞) *
        ENNReal.ofReal (β ^ k * (1 - β) ^ (ulamHarrisLeafCount ω - k)) := by
  have hL : (finite_ulamHarrisLeafSet hfin).toFinset.card = ulamHarrisLeafCount ω := by
    rw [ulamHarrisLeafCount_apply, Set.ncard_eq_toFinset_card _ (finite_ulamHarrisLeafSet hfin)]
  rw [setOf_markedLeafCount_eq_biUnion hfin k,
    bernoulliInfPi_biUnion_pi (fun M hM ↦ Finset.mem_powersetCard.mp hM) hβ,
    Finset.card_powersetCard, hL]

private lemma bernoulliInfPi_markedLeafCount_eq_k_and_mem {ω : List ℕ → ℕ}
    (hfin : (ulamHarrisAliveSet ω).Finite) {u₀ : List ℕ} (hu₀ : u₀ ∈ ulamHarrisLeafSet ω)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    bernoulliInfPi β {m | markedLeafCount (ω, m) = k ∧ m u₀ = true} =
      ((ulamHarrisLeafCount ω - 1).choose (k - 1) : ℝ≥0∞) *
        ENNReal.ofReal (β ^ k * (1 - β) ^ (ulamHarrisLeafCount ω - k)) := by
  classical
  set L := (finite_ulamHarrisLeafSet hfin).toFinset
  have hu₀L : u₀ ∈ L := (finite_ulamHarrisLeafSet hfin).mem_toFinset.mpr hu₀
  have hL : L.card = ulamHarrisLeafCount ω := by
    rw [ulamHarrisLeafCount_apply, Set.ncard_eq_toFinset_card _ (finite_ulamHarrisLeafSet hfin)]
  have hset : {m : List ℕ → Bool | markedLeafCount (ω, m) = k ∧ m u₀ = true} =
      ⋃ M ∈ (L.powersetCard k).filter (fun M ↦ u₀ ∈ M),
        Set.pi (L : Set (List ℕ)) fun u ↦ if u ∈ M then {true} else {false} := by
    rw [show {m : List ℕ → Bool | markedLeafCount (ω, m) = k ∧ m u₀ = true} =
        {m | markedLeafCount (ω, m) = k} ∩ {m | m u₀ = true} from rfl,
      setOf_markedLeafCount_eq_biUnion hfin k]
    ext m; simp only [mem_inter_iff, mem_iUnion, Finset.mem_filter, Finset.mem_powersetCard,
      exists_prop]
    exact ⟨fun ⟨⟨M, hM, hm⟩, hmu⟩ ↦ ⟨M, ⟨hM, by
        by_contra huM; have := hm u₀ hu₀L; simp only [huM, ↓reduceIte, mem_singleton_iff] at this
        rw [mem_ofPred_eq, this] at hmu; exact Bool.false_eq_true.mp hmu⟩, hm⟩,
      fun ⟨M, ⟨hM, huM⟩, hm⟩ ↦ ⟨⟨M, hM, hm⟩, by simpa [huM] using hm u₀ hu₀L⟩⟩
  rw [hset, bernoulliInfPi_biUnion_pi (fun M hM ↦
    Finset.mem_powersetCard.mp (Finset.mem_filter.mp hM).1) hβ, hL]
  congr 2; rw [← hL, ← Finset.card_erase_of_mem hu₀L, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun M _ ↦ M.erase u₀)
    (fun M hM ↦ by
      obtain ⟨hML, hMc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hM).1
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase _ hML,
        by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hM).2, hMc]⟩)
    (fun M₁ hM₁ M₂ hM₂ heq ↦ by
      rw [← Finset.insert_erase (Finset.mem_filter.mp hM₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hM₂).2, heq])
    (fun M hM ↦ by
      obtain ⟨hML, hMc⟩ := Finset.mem_powersetCard.mp hM
      refine ⟨insert u₀ M, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hu₀L, hML.trans (Finset.erase_subset _ _)⟩, ?_⟩,
        Finset.mem_insert_self _ _⟩,
        Finset.erase_insert fun h ↦ (Finset.mem_erase.mp (hML h)).1 rfl⟩
      rw [Finset.card_insert_of_notMem fun h ↦ (Finset.mem_erase.mp (hML h)).1 rfl, hMc]; omega)

private lemma markedBinaryGWMeasure_eq_prod {p : ℝ} (β : ℝ) (hp : p ∈ Ico (0 : ℝ) (1 / 2)) :
    markedBinaryGWMeasure p β =
      (gwTreeMeasure (binaryOffspringMeasure (1 - p) 0 p)).prod (bernoulliInfPi β) := by
  rw [markedBinaryGWMeasure_def, clamp_eq ⟨hp.1, by linarith [hp.2]⟩]; rfl

private lemma gwTreeMeasure_ulamHarrisLeafCount_eq {p : ℝ} (hp : p ∈ Ico (0 : ℝ) (1 / 2))
    (n : ℕ) :
    gwTreeMeasure (binaryOffspringMeasure (1 - p) 0 p) {ω | ulamHarrisLeafCount ω = n} =
      markedBinaryGWMeasure p 0 {ωm | ulamHarrisLeafCount ωm.1 = n} := by
  have hm : MeasurableSet {ω : List ℕ → ℕ | ulamHarrisLeafCount ω = n} :=
    measurable_ulamHarrisLeafCount (measurableSet_singleton n)
  have hmap := markedBinaryGWMeasure_map_fst p 0
  rw [clamp_eq ⟨hp.1, by linarith [hp.2]⟩] at hmap
  change (gwTreeMeasure (binaryOffspringMeasure (1 - p) 0 p))
      {ω : List ℕ → ℕ | ulamHarrisLeafCount ω = n} = _
  rw [← hmap, Measure.map_apply measurable_fst hm]; rfl

private lemma markedBinaryGWMeasure_real_markedLeafCount_eq_k {p β : ℝ}
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    (markedBinaryGWMeasure p β).real {ωm | markedLeafCount ωm = k} =
      ∑' n : ℕ, (n.choose k : ℝ) * β ^ k * (1 - β) ^ (n - k) *
        (markedBinaryGWMeasure p 0).real {ωm | ulamHarrisLeafCount ωm.1 = n} := by
  have := isProbabilityMeasure_binary02 ⟨hp.1, by linarith [hp.2]⟩
  have := isProbabilityMeasure_bernoulliInfPi β
  have hae : (fun ω ↦ bernoulliInfPi β {m | markedLeafCount (ω, m) = k}) =ᵐ[
      gwTreeMeasure (binaryOffspringMeasure (1 - p) 0 p)]
      fun ω ↦ ((ulamHarrisLeafCount ω).choose k : ℝ≥0∞) *
        ENNReal.ofReal (β ^ k * (1 - β) ^ (ulamHarrisLeafCount ω - k)) := by
    filter_upwards [ae_finite_ulamHarrisAliveSet_gwTree hp] with ω hfin
    exact bernoulliInfPi_markedLeafCount_eq_k hfin hβ k
  have hlen : markedBinaryGWMeasure p β {ωm | markedLeafCount ωm = k} =
      ∑' n : ℕ, ((n.choose k : ℝ≥0∞) * ENNReal.ofReal (β ^ k * (1 - β) ^ (n - k))) *
        (markedBinaryGWMeasure p 0) {ωm | ulamHarrisLeafCount ωm.1 = n} := by
    rw [markedBinaryGWMeasure_eq_prod β hp, Measure.prod_apply (measurableSet_markedLeafCount_eq k)]
    change ∫⁻ ω, bernoulliInfPi β {m | markedLeafCount (ω, m) = k}
      ∂gwTreeMeasure (binaryOffspringMeasure (1 - p) 0 p) = _
    rw [lintegral_congr_ae hae, lintegral_eq_tsum_level _ measurable_ulamHarrisLeafCount
      (fun n ↦ (n.choose k : ℝ≥0∞) * ENNReal.ofReal (β ^ k * (1 - β) ^ (n - k)))]
    exact tsum_congr fun n ↦ by rw [gwTreeMeasure_ulamHarrisLeafCount_eq hp n]
  rw [Measure.real, hlen, ENNReal.tsum_toReal_eq fun n ↦ ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) (measure_ne_top _ _)]
  refine tsum_congr fun n ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal
    (mul_nonneg (pow_nonneg hβ.1 k) (pow_nonneg (sub_nonneg.mpr hβ.2) _))]
  simp only [Measure.real, mul_assoc]

/-- Under `ProbabilityTheory.markedBinaryGWMeasure` $p\;\beta$ with $p \in (0, 1/2)$ and
$\beta \in [0, 1]$, $\mathbb{P}_{p, \beta}(K = 0) = (1 - x_{p, \beta}) / (2 p)$. -/
theorem markedBinaryGWMeasure_real_markedLeafCount_eq_zero {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) 1) :
    (markedBinaryGWMeasure p β).real {ωm | markedLeafCount ωm = 0} =
      (1 - markedGenParam p β) / (2 * p) := by
  rw [markedBinaryGWMeasure_real_markedLeafCount_eq_k ⟨hp.1.le, hp.2⟩ hβ 0]
  have hy : 1 - β ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hβ.2, by linarith [hβ.1]⟩
  rw [show (fun n : ℕ ↦ (n.choose 0 : ℝ) * β ^ 0 * (1 - β) ^ (n - 0) *
        (markedBinaryGWMeasure p 0).real {ωm | ulamHarrisLeafCount ωm.1 = n}) =
      fun n : ℕ ↦ if 1 ≤ n then (1 - β) ^ n *
        (markedBinaryGWMeasure p 0).real {ωm | ulamHarrisLeafCount ωm.1 = n} else 0 by
      ext n; cases n <;>
        simp [markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_zero 0 ⟨hp.1.le, hp.2⟩],
    tsum_ulamHarrisLeafCount_pow_markedBinaryGWMeasure 0 hp hy,
    markedGenParam_eq_one_sub_two_mul_conjBinaryProb]
  field_simp [hp.1.ne']; ring

/-- Under `ProbabilityTheory.markedBinaryGWMeasure` $p\;\beta$ with $p \in (0, 1/2)$ and
$\beta \in [0, 1]$, $\mathbb{P}_{p, \beta}(K = 1) = \beta (1 - p) / x_{p, \beta}$. -/
theorem markedBinaryGWMeasure_real_markedLeafCount_eq_one {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) 1) :
    (markedBinaryGWMeasure p β).real {ωm | markedLeafCount ωm = 1} =
      β * (1 - p) / markedGenParam p β := by
  rw [markedBinaryGWMeasure_real_markedLeafCount_eq_k ⟨hp.1.le, hp.2⟩ hβ 1,
    show (fun n : ℕ ↦ (n.choose 1 : ℝ) * β ^ 1 * (1 - β) ^ (n - 1) *
        (markedBinaryGWMeasure p 0).real {ωm | ulamHarrisLeafCount ωm.1 = n}) =
      fun n : ℕ ↦ β * ((n : ℝ) * (1 - β) ^ (n - 1) *
        (markedBinaryGWMeasure p 0).real {ωm | ulamHarrisLeafCount ωm.1 = n}) by
      ext n; simp only [Nat.choose_one_right, pow_one]; ring,
    tsum_mul_left, tsum_mul_pow_ulamHarrisLeafCount_markedBinaryGWMeasure 0 hp
      ⟨sub_nonneg.mpr hβ.2, by linarith [hβ.1]⟩, markedGenParam_def]
  ring

private lemma lintegral_ulamHarrisLeafCount_gwTree {p : ℝ} (hp : p ∈ Ico (0 : ℝ) (1 / 2)) :
    ∫⁻ ω, (ulamHarrisLeafCount ω : ℝ≥0∞)
        ∂gwTreeMeasure (binaryOffspringMeasure (1 - p) 0 p) =
      ENNReal.ofReal ((1 - p) / (1 - 2 * p)) := by
  rw [lintegral_eq_tsum_level _ measurable_ulamHarrisLeafCount (fun n ↦ (n : ℝ≥0∞))]
  simp_rw [gwTreeMeasure_ulamHarrisLeafCount_eq hp]
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · rw [tsum_eq_single 1]
    · have hr := markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_one 0 ⟨le_rfl, by norm_num⟩
      rw [sub_zero, Measure.real, ENNReal.toReal_eq_one_iff] at hr; simp [hr]
    · intro n hn; rcases n with _ | _ | k
      · simp
      · exact absurd rfl hn
      · have hr := markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_catalan 0 (p := 0)
          ⟨le_rfl, by norm_num⟩ (n := k + 2) (by omega)
        simp at hr; simp [(measureReal_eq_zero_iff (measure_ne_top _ _)).mp hr]
  · have htsum := tsum_mul_pow_ulamHarrisLeafCount_markedBinaryGWMeasure 0 ⟨hp0, hp.2⟩
      ⟨zero_le_one, le_rfl⟩
    have hsumm := summable_mul_pow_ulamHarrisLeafCount_markedBinaryGWMeasure 0 ⟨hp0, hp.2⟩
      ⟨zero_le_one, le_rfl⟩
    simp only [one_pow, mul_one] at htsum hsumm
    rw [show Real.sqrt (1 - 4 * p * (1 - p)) = 1 - 2 * p by
      rw [show 1 - 4 * p * (1 - p) = (1 - 2 * p) ^ 2 by ring, Real.sqrt_sq (by linarith [hp.2])]]
      at htsum
    rw [show (fun n : ℕ ↦ (n : ℝ≥0∞) *
        (markedBinaryGWMeasure p 0) {ωm | ulamHarrisLeafCount ωm.1 = n}) =
        fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) *
          (markedBinaryGWMeasure p 0).real {ωm | ulamHarrisLeafCount ωm.1 = n}) by
        ext n; rw [Measure.real, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
          ENNReal.ofReal_toReal (measure_ne_top _ _)],
      ← ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg) hsumm, htsum]

private lemma lintegral_markedLeafCount_markedBinaryGWMeasure {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) :
    ∫⁻ ωm, (markedLeafCount ωm : ℝ≥0∞) ∂markedBinaryGWMeasure p β =
      ENNReal.ofReal (max 0 (min 1 β) * (1 - p) / (1 - 2 * p)) := by
  let β₀ := max 0 (min 1 β); have hβ₀ : β₀ ∈ Icc (0 : ℝ) 1 := clamp_mem β
  have := isProbabilityMeasure_bernoulliInfPi β
  have hmeas : Measurable (fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦
      (markedLeafCount ωm : ℝ≥0∞)) :=
    (measurable_of_countable (fun k : ℕ ↦ (k : ℝ≥0∞))).comp measurable_markedLeafCount
  rw [markedBinaryGWMeasure_eq_prod β hp, lintegral_prod _ hmeas.aemeasurable]
  have hinner : (fun ω ↦ ∫⁻ m, (markedLeafCount (ω, m) : ℝ≥0∞) ∂bernoulliInfPi β) =ᵐ[
      gwTreeMeasure (binaryOffspringMeasure (1 - p) 0 p)]
      fun ω ↦ ENNReal.ofReal β₀ * (ulamHarrisLeafCount ω : ℝ≥0∞) := by
    filter_upwards [ae_finite_ulamHarrisAliveSet_gwTree hp] with ω hfin
    set L := (finite_ulamHarrisLeafSet hfin).toFinset
    have hmu : ∀ u : List ℕ, MeasurableSet {m' : List ℕ → Bool | m' u = true} := fun u ↦ by
      change MeasurableSet ((fun m' : List ℕ → Bool ↦ m' u) ⁻¹' {true})
      exact measurable_pi_apply u .of_discrete
    have hsum_eq : ∀ m : List ℕ → Bool, (markedLeafCount (ω, m) : ℝ≥0∞) =
        ∑ u ∈ L, {m' : List ℕ → Bool | m' u = true}.indicator (fun _ ↦ 1) m := fun m ↦ by
      have hM : ((L.filter fun u ↦ m u = true) : Set (List ℕ)) = markedLeafSet (ω, m) := by
        ext u; simp [L, (finite_ulamHarrisLeafSet hfin).mem_toFinset]
      rw [markedLeafCount_apply, ← hM, Set.ncard_coe_finset, Finset.card_filter]
      push_cast; exact Finset.sum_congr rfl fun u _ ↦ by by_cases hm : m u = true <;> simp [hm]
    have hBeq : bernoulliInfPi β = bernoulliInfPi β₀ := by
      dsimp only [bernoulliInfPi]; congr 2; funext _
      exact congrArg _ (Subtype.ext (clamp_eq hβ₀).symm)
    simp_rw [hsum_eq]
    rw [lintegral_finsetSum L fun u _ ↦ measurable_const.indicator (hmu u),
      Finset.sum_congr rfl fun u _ ↦ by
        rw [lintegral_indicator (hmu u), setLIntegral_one, hBeq,
          bernoulliInfPi_singleton_true hβ₀ u], Finset.sum_const, nsmul_eq_mul,
      show L.card = ulamHarrisLeafCount ω by
        rw [ulamHarrisLeafCount_apply,
          Set.ncard_eq_toFinset_card _ (finite_ulamHarrisLeafSet hfin)], mul_comm]
  have hm_u : Measurable (fun ω : List ℕ → ℕ ↦ (ulamHarrisLeafCount ω : ℝ≥0∞)) :=
    (measurable_of_countable (fun k : ℕ ↦ (k : ℝ≥0∞))).comp measurable_ulamHarrisLeafCount
  rw [lintegral_congr_ae hinner, lintegral_const_mul (ENNReal.ofReal β₀) hm_u,
    lintegral_ulamHarrisLeafCount_gwTree hp, ← ENNReal.ofReal_mul hβ₀.1, mul_div_assoc']

/-- For $p \in [0, 1/2)$, the marked leaf count `ProbabilityTheory.markedLeafCount` is integrable
under `ProbabilityTheory.markedBinaryGWMeasure` $p\;\beta$. -/
theorem integrable_markedLeafCount_markedBinaryGWMeasure {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) :
    Integrable (fun ωm ↦ (markedLeafCount ωm : ℝ)) (markedBinaryGWMeasure p β) := by
  refine ⟨((measurable_of_countable fun k : ℕ ↦ (k : ℝ)).comp
    measurable_markedLeafCount).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun ωm ↦ ‖(markedLeafCount ωm : ℝ)‖ₑ) =
      fun ωm ↦ (markedLeafCount ωm : ℝ≥0∞) by ext ωm; simp [Real.eNorm_natCast],
    lintegral_markedLeafCount_markedBinaryGWMeasure β hp]
  exact ENNReal.ofReal_lt_top

/-- Expected marked leaf count under `ProbabilityTheory.markedBinaryGWMeasure` $p\;\beta$ for
$p \in [0, 1/2)$ and $\beta \in [0, 1]$:
$\mathbb{E}_{p, \beta}[K] = \beta(1 - p)/(1 - 2 p)$. -/
theorem integral_markedLeafCount_markedBinaryGWMeasure {p β : ℝ}
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) 1) :
    ∫ ωm, (markedLeafCount ωm : ℝ) ∂markedBinaryGWMeasure p β = β * (1 - p) / (1 - 2 * p) := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Nat.cast_nonneg _)
      (integrable_markedLeafCount_markedBinaryGWMeasure β hp).aestronglyMeasurable,
    show (fun ωm ↦ ENNReal.ofReal (markedLeafCount ωm : ℝ)) =
      fun ωm ↦ (markedLeafCount ωm : ℝ≥0∞) by ext ωm; rw [ENNReal.ofReal_natCast],
    lintegral_markedLeafCount_markedBinaryGWMeasure β hp, clamp_eq hβ,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hβ.1 (by linarith [hp.2])) (by linarith [hp.2]))]

/-- Sum of $k \mathbb{P}_{p, \beta}(K = k)$ over $k \ge 2$ for $p \in (0, 1/2)$ and
$\beta \in [0, 1]$:
$\sum_{k \ge 2} k \mathbb{P}_{p, \beta}(K = k) = \beta (1 - p) (1/(1 - 2 p) - 1/x_{p, \beta})$. -/
theorem tsum_two_le_mul_markedLeafCount_markedBinaryGWMeasure {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) 1) :
    ∑' k : ℕ, (if 2 ≤ k then
        (k : ℝ) * (markedBinaryGWMeasure p β).real {ωm | markedLeafCount ωm = k} else 0) =
      β * (1 - p) * (1 / (1 - 2 * p) - 1 / markedGenParam p β) := by
  let P := markedBinaryGWMeasure p β
  have hstep := lintegral_eq_tsum_level P measurable_markedLeafCount (fun k ↦ (k : ℝ≥0∞))
  have hlt : ∑' k : ℕ, (k : ℝ≥0∞) * P {ωm | markedLeafCount ωm = k} ≠ ∞ := by
    rw [← hstep, lintegral_markedLeafCount_markedBinaryGWMeasure β ⟨hp.1.le, hp.2⟩]
    exact ENNReal.ofReal_ne_top
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) * P.real {ωm | markedLeafCount ωm = k}
  have hsumm : Summable f := (ENNReal.summable_toReal hlt).congr fun k ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
  have hsum : ∑' k : ℕ, f k = β * (1 - p) / (1 - 2 * p) := by
    rw [show f = fun k : ℕ ↦ ((k : ℝ≥0∞) * P {ωm | markedLeafCount ωm = k}).toReal by
        ext k; rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl,
      ← ENNReal.tsum_toReal_eq fun k ↦ ENNReal.mul_ne_top (ENNReal.natCast_ne_top k)
        (measure_ne_top P _), ← hstep, lintegral_markedLeafCount_markedBinaryGWMeasure β
        ⟨hp.1.le, hp.2⟩, clamp_eq hβ, ENNReal.toReal_ofReal
        (div_nonneg (mul_nonneg hβ.1 (by linarith [hp.2])) (by linarith [hp.2]))]
  have hs2 : Summable fun k : ℕ ↦ if 2 ≤ k then f k else 0 := hsumm.of_nonneg_of_le
    (fun k ↦ by split_ifs <;> positivity)
    (fun k ↦ by split_ifs <;> [rfl; exact mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg])
  have h1 := (hsumm.comp_injective (add_left_injective 1)).tsum_eq_zero_add
  have h2 := (hs2.comp_injective (add_left_injective 1)).tsum_eq_zero_add
  simp only [Function.comp_apply] at h1 h2
  rw [hsumm.tsum_eq_zero_add, h1, ← add_assoc, show f 0 = 0 by simp [f], zero_add,
    show f (0 + 1) = β * (1 - p) / markedGenParam p β by
      simpa [f] using markedBinaryGWMeasure_real_markedLeafCount_eq_one hp hβ] at hsum
  rw [hs2.tsum_eq_zero_add, h2]
  simp only [Nat.reduceLeDiff, show ∀ b : ℕ, 2 ≤ b + 1 + 1 from fun b ↦ by omega, ↓reduceIte,
    zero_add]
  linarith [show β * (1 - p) / (1 - 2 * p) - β * (1 - p) / markedGenParam p β =
    β * (1 - p) * (1 / (1 - 2 * p) - 1 / markedGenParam p β) by ring]

private lemma measurableSet_mem_ulamHarrisLeafSet' (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | u ∈ ulamHarrisLeafSet ω} := by
  have hm : Measurable fun ω : List ℕ → ℕ ↦ ulamHarrisAlive ω u := by
    induction u with
    | nil => simp only [ulamHarrisAlive_nil]; exact measurable_const
    | cons i v ih =>
      simpa only [Function.comp_def, ulamHarrisAlive_cons] using
        (measurable_of_countable fun p : Bool × Bool ↦ p.1 && p.2).comp
          (((measurable_of_countable fun k : ℕ ↦ decide (i < k)).comp
            (measurable_pi_apply [])).prodMk (ih.comp (measurable_ulamHarrisShift [i])))
  rw [show {ω : List ℕ → ℕ | u ∈ ulamHarrisLeafSet ω} =
      (fun ω ↦ ulamHarrisAlive ω u) ⁻¹' {true} ∩ (fun ω ↦ ω u) ⁻¹' {0} by
    ext ω; simp [mem_ulamHarrisLeafSet_iff, mem_ulamHarrisAliveSet_iff]]
  exact (hm .of_discrete).inter (measurable_pi_apply u .of_discrete)

private lemma measurableSet_mem_markedLeafSet' (u : List ℕ) :
    MeasurableSet {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | u ∈ markedLeafSet ωm} := by
  rw [show {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | u ∈ markedLeafSet ωm} =
      Prod.fst ⁻¹' {ω | u ∈ ulamHarrisLeafSet ω} ∩
        ((fun f : List ℕ → Bool ↦ f u) ∘ Prod.snd) ⁻¹' {true} by
    ext ωm; simp [mem_markedLeafSet_iff]]
  exact (measurableSet_mem_ulamHarrisLeafSet' u).preimage measurable_fst |>.inter
    ((measurable_pi_apply u).comp measurable_snd .of_discrete)

private noncomputable def genLeafCount (ω : List ℕ → ℕ) (g : ℕ) : ℝ≥0∞ :=
  ∑' u : List ℕ, if u.length + 1 = g then
    if ulamHarrisAlive ω u = true ∧ ω u = 0 then 1 else 0 else 0

private lemma measurable_genLeafCount (g : ℕ) : Measurable (fun ω ↦ genLeafCount ω g) := by
  refine Measurable.tsum fun u ↦ ?_
  by_cases hg : u.length + 1 = g
  · simp only [hg, ↓reduceIte]
    have hset : (fun ω : List ℕ → ℕ ↦ if ulamHarrisAlive ω u = true ∧ ω u = 0 then (1 : ℝ≥0∞)
        else 0) = {ω | u ∈ ulamHarrisLeafSet ω}.indicator 1 := by
      ext ω
      have hiff : ulamHarrisAlive ω u = true ∧ ω u = 0 ↔ u ∈ ulamHarrisLeafSet ω := by
        simp [mem_ulamHarrisLeafSet_iff, mem_ulamHarrisAliveSet_iff]
      by_cases hu : u ∈ ulamHarrisLeafSet ω <;> simp [hu, hiff.mpr, mt hiff.mp]
    rw [hset]; exact measurable_const.indicator (measurableSet_mem_ulamHarrisLeafSet' u)
  · simp only [hg, ↓reduceIte]; exact measurable_const

private def listSplitEquiv : List ℕ ≃ Unit ⊕ (ℕ × List ℕ) where
  toFun | [] => Sum.inl () | i :: v => Sum.inr (i, v)
  invFun | Sum.inl () => [] | Sum.inr (i, v) => i :: v
  left_inv l := by cases l <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨i, v⟩ <;> rfl

private lemma genLeafCount_one {ω : List ℕ → ℕ} :
    genLeafCount ω 1 = if ulamHarrisAlive ω [] = true ∧ ω [] = 0 then 1 else 0 := by
  rw [genLeafCount, tsum_eq_single ([] : List ℕ)]
  · simp
  · intro u hu; have hlen : u.length + 1 ≠ 1 := by cases u <;> simp_all
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlen]

private lemma genLeafCount_eq_zero_of_nil_eq_zero {ω : List ℕ → ℕ} (h0 : ω [] = 0)
    {g : ℕ} (hg : 2 ≤ g) : genLeafCount ω g = 0 := by
  refine tsum_eq_zero_iff.mpr fun u ↦ ?_
  cases u with
  | nil => simp; omega
  | cons i v => simp [ulamHarrisAlive_cons, h0]

private lemma genLeafCount_succ {ω : List ℕ → ℕ} (h2 : ω [] = 2) {g : ℕ} (hg : 1 ≤ g) :
    genLeafCount ω (g + 1) =
      genLeafCount (ulamHarrisShift [0] ω) g + genLeafCount (ulamHarrisShift [1] ω) g := by
  have hsplit : ∀ f : List ℕ → ℝ≥0∞,
      ∑' u : List ℕ, f u = f [] + ∑' i : ℕ, ∑' v : List ℕ, f (i :: v) := fun f ↦ by
    rw [← listSplitEquiv.symm.tsum_eq, CompleteLattice.summable.tsum_sum CompleteLattice.summable,
      tsum_fintype, Finset.univ_unique, Finset.sum_singleton, tsum_prod']; rfl
  have hbranch : ∀ {i : ℕ} (_ : i < ω []),
      (∑' v : List ℕ, if (i :: v).length + 1 = g + 1 then
        if ulamHarrisAlive ω (i :: v) = true ∧ ω (i :: v) = 0 then (1 : ℝ≥0∞) else 0 else 0) =
        genLeafCount (ulamHarrisShift [i] ω) g := fun {i} hi ↦ by
    rw [genLeafCount]; refine tsum_congr fun v ↦ ?_
    simp only [List.length_cons, Nat.add_right_cancel_iff, ulamHarrisAlive_cons, Bool.and_eq_true,
      decide_eq_true_eq, hi, true_and, ulamHarrisShift_apply, List.singleton_append]
    by_cases hg' : v.length + 1 = g <;>
      by_cases hc : ulamHarrisAlive (ulamHarrisShift [i] ω) v = true ∧ ω (i :: v) = 0 <;>
      simp [hg', hc]
  rw [genLeafCount, hsplit, ite_eq_right_iff.mpr fun h ↦ by simp at h; omega, zero_add,
    tsum_eq_sum (s := Finset.range 2) fun i hi ↦ tsum_eq_zero_iff.mpr fun v ↦ by
      simp only [Finset.mem_range, not_lt] at hi; split_ifs with _ ha
      · exfalso; rw [ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq] at ha; omega
      · rfl
      · rfl, Finset.sum_range_succ, Finset.sum_range_one, hbranch (by omega), hbranch (by omega)]

private lemma markedBinaryGWLeafMeasure_event_gen_eq_lintegral {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) {E : (List ℕ → ℕ) × (List ℕ → Bool) → Prop}
    (hE : MeasurableSet {ωm | E ωm}) (g : ℕ) :
    markedBinaryGWLeafMeasure p β {x | E x.1 ∧ x.2.length + 1 = g} =
      ∫⁻ ωm in {ωm | E ωm},
        (ulamHarrisLeafCount ωm.1 : ℝ≥0∞)⁻¹ * genLeafCount ωm.1 g
          ∂markedBinaryGWMeasure p β := by
  classical
  rw [show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ | E x.1 ∧ x.2.length + 1 = g} =
      {ωm | E ωm} ×ˢ {u : List ℕ | u.length + 1 = g} by ext ⟨_, _⟩; simp,
    markedBinaryGWLeafMeasure_def, Measure.compProd_apply_prod hE .of_discrete]
  refine setLIntegral_congr_fun_ae hE ?_
  filter_upwards [ae_finite_ulamHarrisAliveSet_markedBinaryGWMeasure β hp] with ωm hfin _
  have hm : ωm ∈ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
      (ulamHarrisAliveSet ωm'.1).Finite} := hfin
  rw [ulamHarrisLeafKernel_apply, add_apply, Set.indicator_of_mem hm,
    Set.indicator_of_notMem (notMem_compl_iff.mpr hm), zero_apply, add_zero, uniformOn,
    cond_apply .of_discrete, Measure.count_apply_finite _ (finite_ulamHarrisLeafSet hfin),
    ← Set.ncard_eq_toFinset_card _ (finite_ulamHarrisLeafSet hfin), ← ulamHarrisLeafCount_apply]
  congr 1; set L := (finite_ulamHarrisLeafSet hfin).toFinset
  have hfin_i : (ulamHarrisLeafSet ωm.1 ∩ {u : List ℕ | u.length + 1 = g}).Finite :=
    (finite_ulamHarrisLeafSet hfin).subset inter_subset_left
  rw [Measure.count_apply_finite _ hfin_i, genLeafCount, tsum_eq_sum (s := L) fun u hu ↦ by
    have hnot : ¬ (ulamHarrisAlive ωm.1 u = true ∧ ωm.1 u = 0) := by
      simpa [L, (finite_ulamHarrisLeafSet hfin).mem_toFinset, mem_ulamHarrisLeafSet_iff,
        mem_ulamHarrisAliveSet_iff] using hu
    by_cases hg : u.length + 1 = g <;> simp [hnot, hg],
    show hfin_i.toFinset = L.filter (fun u ↦ u.length + 1 = g) by
      ext u; simp [L, (finite_ulamHarrisLeafSet hfin).mem_toFinset], Finset.card_filter]
  push_cast; refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hul : ulamHarrisAlive ωm.1 u = true ∧ ωm.1 u = 0 := by
    simpa [L, (finite_ulamHarrisLeafSet hfin).mem_toFinset, mem_ulamHarrisLeafSet_iff,
      mem_ulamHarrisAliveSet_iff] using hu
  by_cases hg : u.length + 1 = g <;> simp [hul, hg]

private lemma markedBinaryGWLeafMeasure_gen_leafCount_eq_lintegral {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) (g n : ℕ) :
    markedBinaryGWLeafMeasure p β {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n} =
      ∫⁻ ωm in {ωm | ulamHarrisLeafCount ωm.1 = n},
        (n : ℝ≥0∞)⁻¹ * genLeafCount ωm.1 g ∂markedBinaryGWMeasure p β := by
  rw [show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
        x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n} =
      {x | ulamHarrisLeafCount x.1.1 = n ∧ x.2.length + 1 = g} by ext; exact and_comm,
    markedBinaryGWLeafMeasure_event_gen_eq_lintegral β hp
      (measurableSet_ulamHarrisLeafCount_eq n) g]
  exact setLIntegral_congr_fun (measurableSet_ulamHarrisLeafCount_eq n) fun ωm hωm ↦ by rw [hωm]

private lemma markedBinaryGWLeafMeasure_real_gen_leafCount_zero {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) (g : ℕ) :
    (markedBinaryGWLeafMeasure p β).real
      {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = 0} = 0 := by
  have hsub : {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
      x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = 0} ⊆
      Prod.fst ⁻¹' {ωm | ulamHarrisLeafCount ωm.1 = 0} := fun _ h ↦ h.2
  have h0 : markedBinaryGWLeafMeasure p β
      {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = 0} = 0 := by
    refine measure_mono_null hsub ?_
    rw [← Measure.map_apply measurable_fst (measurableSet_ulamHarrisLeafCount_eq 0),
      (measurePreserving_fst_markedBinaryGWLeafMeasure p β).map_eq]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      (markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_zero β hp)
  simp [Measure.real, h0]

private lemma markedBinaryGWLeafMeasure_real_gen_leafCount_one {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) (n : ℕ) :
    (markedBinaryGWLeafMeasure p β).real
        {x | x.2.length + 1 = 1 ∧ ulamHarrisLeafCount x.1.1 = n} =
      if n = 1 then 1 - p else 0 := by
  rw [Measure.real, markedBinaryGWLeafMeasure_gen_leafCount_eq_lintegral β hp 1 n]
  rcases eq_or_ne n 1 with rfl | hn
  · simp only [↓reduceIte, Nat.cast_one]
    rw [show ∫⁻ ωm in {ωm | ulamHarrisLeafCount ωm.1 = 1},
        (1 : ℝ≥0∞)⁻¹ * genLeafCount ωm.1 1 ∂markedBinaryGWMeasure p β =
        ∫⁻ _ in {ωm | ulamHarrisLeafCount ωm.1 = 1}, 1 ∂markedBinaryGWMeasure p β by
      refine setLIntegral_congr_fun_ae (measurableSet_ulamHarrisLeafCount_eq 1) ?_
      filter_upwards [ae_finite_ulamHarrisAliveSet_markedBinaryGWMeasure β hp,
        ae_nil_mem_zero_two_markedBinaryGWMeasure β hp] with ωm hfin h02 _
      have h0 : ωm.1 [] = 0 := h02.resolve_right fun h2 ↦ by
        have := two_le_ulamHarrisLeafCount_of_nil_eq_two hfin h2; omega
      simp [genLeafCount_one, ulamHarrisAlive_nil, h0], setLIntegral_one, ← Measure.real,
      markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_one β hp]
  · simp only [hn, ↓reduceIte]
    rw [show ∫⁻ ωm in {ωm | ulamHarrisLeafCount ωm.1 = n},
        (n : ℝ≥0∞)⁻¹ * genLeafCount ωm.1 1 ∂markedBinaryGWMeasure p β =
        ∫⁻ _ in {ωm | ulamHarrisLeafCount ωm.1 = n}, 0 ∂markedBinaryGWMeasure p β by
      refine setLIntegral_congr_fun_ae (measurableSet_ulamHarrisLeafCount_eq n) ?_
      filter_upwards with ωm hωm
      have hne0 : ωm.1 [] ≠ 0 :=
        fun h0 ↦ hn (hωm.symm.trans (ulamHarrisLeafCount_of_nil_eq_zero h0))
      simp [genLeafCount_one, hne0], lintegral_zero, ENNReal.toReal_zero]

private lemma setLIntegral_genLeafCount {p : ℝ} (β : ℝ) (hp : p ∈ Ico (0 : ℝ) (1 / 2))
    (g : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∫⁻ ωm in {ωm | ulamHarrisLeafCount ωm.1 = k}, genLeafCount ωm.1 g
        ∂markedBinaryGWMeasure p β =
      (k : ℝ≥0∞) * markedBinaryGWLeafMeasure p β
        {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = k} := by
  have hm_g : Measurable fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦ genLeafCount ωm.1 g :=
    (measurable_genLeafCount g).comp measurable_fst
  rw [markedBinaryGWLeafMeasure_gen_leafCount_eq_lintegral β hp g k,
    ← lintegral_const_mul (k : ℝ≥0∞) (hm_g.const_mul _)]
  refine setLIntegral_congr_fun (measurableSet_ulamHarrisLeafCount_eq k) fun ωm _ ↦ ?_
  rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
    (ENNReal.natCast_ne_top k), one_mul]

private lemma markedBinaryGWLeafMeasure_gen_leafCount_rec {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n) :
    (n : ℝ) * (markedBinaryGWLeafMeasure p β).real
        {x | x.2.length + 1 = g + 1 ∧ ulamHarrisLeafCount x.1.1 = n} =
      2 * p * ∑ i ∈ Finset.Ico 1 n,
        ((i : ℝ) * (markedBinaryGWLeafMeasure p β).real
          {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = i}) *
          (markedBinaryGWMeasure p β).real {ωm | ulamHarrisLeafCount ωm.1 = n - i} := by
  let P := markedBinaryGWMeasure p β
  let A : ℕ → Set ((List ℕ → ℕ) × (List ℕ → Bool)) := fun k ↦ {ωm | ulamHarrisLeafCount ωm.1 = k}
  have hm_g : Measurable fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦ genLeafCount ωm.1 g :=
    (measurable_genLeafCount g).comp measurable_fst
  have hrec := setLIntegral_ulamHarrisLeafCount_rec β hp hn
    (F := fun ωm ↦ genLeafCount ωm.1 (g + 1))
    (G := fun z ↦ genLeafCount z.1.1 g + genLeafCount z.2.1 g)
    ((hm_g.comp measurable_fst).add (hm_g.comp measurable_snd))
    (fun ωm _ h2 ↦ by simp only [markedUlamHarrisShift_fst]; exact genLeafCount_succ h2 hg)
  rw [setLIntegral_genLeafCount β hp (g + 1) (by omega)] at hrec
  have hterm : ∀ i ∈ Finset.Ico 1 n,
      ∫⁻ z in A i ×ˢ A (n - i), (genLeafCount z.1.1 g + genLeafCount z.2.1 g) ∂(P.prod P) =
        ((i : ℝ≥0∞) * markedBinaryGWLeafMeasure p β
            {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = i}) * P (A (n - i)) +
          P (A i) * ((n - i : ℕ) * markedBinaryGWLeafMeasure p β
            {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n - i}) := fun i hi ↦ by
    obtain ⟨hi1, _⟩ := Finset.mem_Ico.mp hi
    have hm_f : Measurable (fun z : ((List ℕ → ℕ) × (List ℕ → Bool)) ×
        ((List ℕ → ℕ) × (List ℕ → Bool)) ↦ genLeafCount z.1.1 g) := hm_g.comp measurable_fst
    have hm_s : Measurable (fun z : ((List ℕ → ℕ) × (List ℕ → Bool)) ×
        ((List ℕ → ℕ) × (List ℕ → Bool)) ↦ genLeafCount z.2.1 g) := hm_g.comp measurable_snd
    rw [← Measure.prod_restrict (A i) (A (n - i)), lintegral_add_left hm_f,
      lintegral_prod _ hm_f.aemeasurable, lintegral_prod_symm' _ hm_s]
    simp only [lintegral_const, Measure.restrict_apply_univ]
    rw [lintegral_mul_const _ hm_g, lintegral_mul_const _ hm_g,
      setLIntegral_genLeafCount β hp g hi1, setLIntegral_genLeafCount β hp g (by omega),
      mul_comm _ (P (A i))]
  have hrec' := congrArg ENNReal.toReal hrec
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.1,
    ENNReal.toReal_sum fun i hi ↦ by rw [hterm i hi]; finiteness] at hrec'
  have hrefl : (∑ i ∈ Finset.Ico 1 n, P.real (A i) * (((n - i : ℕ) : ℝ) *
        (markedBinaryGWLeafMeasure p β).real
          {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n - i})) =
      ∑ i ∈ Finset.Ico 1 n, ((i : ℝ) * (markedBinaryGWLeafMeasure p β).real
        {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = i}) * P.real (A (n - i)) :=
    Finset.sum_bij (fun i _ ↦ n - i)
      (fun i hi ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Ico.mp hi; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun i₁ h₁ i₂ h₂ _ ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Ico.mp h₁; obtain ⟨_, _⟩ := Finset.mem_Ico.mp h₂; omega)
      (fun j hj ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Ico.mp hj
        exact ⟨n - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun i hi ↦ by obtain ⟨_, h2⟩ := Finset.mem_Ico.mp hi; rw [Nat.sub_sub_self h2.le, mul_comm])
  have hsplit : (∑ i ∈ Finset.Ico 1 n, (∫⁻ z in A i ×ˢ A (n - i),
        (genLeafCount z.1.1 g + genLeafCount z.2.1 g) ∂(P.prod P)).toReal) =
      2 * ∑ i ∈ Finset.Ico 1 n, ((i : ℝ) * (markedBinaryGWLeafMeasure p β).real
        {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = i}) * P.real (A (n - i)) := by
    rw [two_mul]; conv_rhs => rhs; rw [← hrefl]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Measure.real]
    rw [hterm i hi, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]
  simp only [Measure.real] at hrec' hsplit ⊢; rw [hrec', hsplit]; ring

/-- Summability of the derivative joint leaf-generation series under
`ProbabilityTheory.markedBinaryGWLeafMeasure` $p\;\beta$ for $p \in (0, 1/2)$ and
$y \in [0, 1]$. -/
theorem summable_mul_pow_markedBinaryGWLeafMeasure_gen_leafCount {p y : ℝ} (β : ℝ)
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) 1) (g : ℕ) :
    Summable fun n : ℕ ↦
      (n : ℝ) * y ^ (n - 1) *
        (markedBinaryGWLeafMeasure p β).real
          {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n} := by
  refine (summable_mul_pow_ulamHarrisLeafCount_markedBinaryGWMeasure β hp hy).of_nonneg_of_le
    (fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hy.1 _)) measureReal_nonneg)
    fun n ↦ mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hy.1 _))
  rw [← (measurePreserving_fst_markedBinaryGWLeafMeasure p β).map_eq, Measure.real, Measure.real,
    Measure.map_apply measurable_fst (measurableSet_ulamHarrisLeafCount_eq n)]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ h ↦ h.2)

/-- Derivative generating function of the joint leaf generation and leaf count under
`ProbabilityTheory.markedBinaryGWLeafMeasure` $p\;\beta$ for $p \in (0, 1/2)$, $y \in [0, 1]$,
and $g \ge 1$:
$\sum_{n=1}^\infty n y^{n-1} \widetilde{\mathbb{P}}_{p, \beta}(\mathrm{gen}(L) = g,\, \lambda = n)
= (1 - p)(2 \tilde{p}(y))^{g-1}$. -/
theorem tsum_mul_pow_markedBinaryGWLeafMeasure_gen_leafCount {p y : ℝ} (β : ℝ)
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) 1) {g : ℕ} (hg : 1 ≤ g) :
    ∑' n : ℕ, (n : ℝ) * y ^ (n - 1) *
        (markedBinaryGWLeafMeasure p β).real
          {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n} =
      (1 - p) * (2 * conjBinaryProb p y) ^ (g - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hg
  induction d with
  | zero =>
    rw [Nat.zero_add, Nat.sub_self, pow_zero, mul_one, tsum_eq_single 1]
    · rw [Nat.cast_one, Nat.sub_self, pow_zero, one_mul, one_mul,
        markedBinaryGWLeafMeasure_real_gen_leafCount_one β ⟨hp.1.le, hp.2⟩ 1]; simp
    · intro n hn; rw [markedBinaryGWLeafMeasure_real_gen_leafCount_one β ⟨hp.1.le, hp.2⟩ n,
        ite_eq_right_iff.mpr fun h ↦ absurd h hn, mul_zero]
  | succ d ih =>
    let a : ℕ → ℝ := fun n ↦ (n : ℝ) * y ^ (n - 1) * (markedBinaryGWLeafMeasure p β).real
      {x | x.2.length + 1 = d + 1 ∧ ulamHarrisLeafCount x.1.1 = n}
    let b : ℕ → ℝ := fun n ↦ if 1 ≤ n then
      y ^ n * (markedBinaryGWMeasure p β).real {ωm | ulamHarrisLeafCount ωm.1 = n} else 0
    have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      ((summable_mul_pow_markedBinaryGWLeafMeasure_gen_leafCount β hp hy (d + 1)).congr fun n ↦
        (Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hy.1 _))
          measureReal_nonneg)).symm)
      ((summable_ulamHarrisLeafCount_pow_markedBinaryGWMeasure β hp hy).congr fun n ↦
        (Real.norm_of_nonneg (by
          split_ifs
          · exact mul_nonneg (pow_nonneg hy.1 n) measureReal_nonneg
          · exact le_rfl)).symm)
    rw [ih (by omega), tsum_ulamHarrisLeafCount_pow_markedBinaryGWMeasure β hp hy] at hprod
    have hcongr : (fun n : ℕ ↦ 2 * p * ∑ i ∈ Finset.range (n + 1), a i * b (n - i)) =
        fun n : ℕ ↦ (n : ℝ) * y ^ (n - 1) * (markedBinaryGWLeafMeasure p β).real
          {x | x.2.length + 1 = d + 1 + 1 ∧ ulamHarrisLeafCount x.1.1 = n} := by
      ext n; rcases lt_or_ge n 2 with hn2 | hn2
      · rcases Nat.lt_succ_iff_lt_or_eq.mp (show n < 2 from hn2) with hn1 | rfl
        · have : n = 0 := by omega
          subst this; simp [a, b]
        · have hv1 : (markedBinaryGWLeafMeasure p β).real
              {x | x.2.length + 1 = d + 1 + 1 ∧ ulamHarrisLeafCount x.1.1 = 1} = 0 := by
            rw [Measure.real, markedBinaryGWLeafMeasure_gen_leafCount_eq_lintegral β
              ⟨hp.1.le, hp.2⟩ (d + 1 + 1) 1]
            simp only [Nat.cast_one]
            rw [show ∫⁻ ωm in {ωm | ulamHarrisLeafCount ωm.1 = 1},
                (1 : ℝ≥0∞)⁻¹ * genLeafCount ωm.1 (d + 1 + 1) ∂markedBinaryGWMeasure p β =
                ∫⁻ _ in {ωm | ulamHarrisLeafCount ωm.1 = 1}, 0 ∂markedBinaryGWMeasure p β by
              refine setLIntegral_congr_fun_ae (measurableSet_ulamHarrisLeafCount_eq 1) ?_
              filter_upwards [ae_finite_ulamHarrisAliveSet_markedBinaryGWMeasure β ⟨hp.1.le, hp.2⟩,
                ae_nil_mem_zero_two_markedBinaryGWMeasure β ⟨hp.1.le, hp.2⟩] with ωm hfin h02 _
              have h0 : ωm.1 [] = 0 := h02.resolve_right fun h2 ↦ by
                have := two_le_ulamHarrisLeafCount_of_nil_eq_two hfin h2; omega
              simp [genLeafCount_eq_zero_of_nil_eq_zero h0 (by omega : 2 ≤ d + 1 + 1)],
              lintegral_zero, ENNReal.toReal_zero]
          rw [Nat.cast_one, Nat.sub_self, pow_zero, one_mul, one_mul, hv1]
          simp [a, b, Finset.sum_range_succ]
      · have hsum_eq : (∑ i ∈ Finset.range (n + 1), a i * b (n - i)) =
            y ^ (n - 1) * ∑ i ∈ Finset.Ico 1 n, ((i : ℝ) * (markedBinaryGWLeafMeasure p β).real
              {x | x.2.length + 1 = d + 1 ∧ ulamHarrisLeafCount x.1.1 = i}) *
              (markedBinaryGWMeasure p β).real {ωm | ulamHarrisLeafCount ωm.1 = n - i} := by
          rw [Finset.sum_range_succ, show n - n = 0 by omega, show b 0 = 0 by simp [b], mul_zero,
            add_zero, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega),
            show a 0 = 0 by simp [a], zero_mul, zero_add, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          obtain ⟨hi1, hin⟩ := Finset.mem_Ico.mp hi
          simp only [a, b, show 1 ≤ n - i by omega, ↓reduceIte]
          have hpow : y ^ (i - 1) * y ^ (n - i) = y ^ (n - 1) := by rw [← pow_add]; congr 1; omega
          rw [show ((i : ℝ) * y ^ (i - 1) * (markedBinaryGWLeafMeasure p β).real
                {x | x.2.length + 1 = d + 1 ∧ ulamHarrisLeafCount x.1.1 = i}) *
              (y ^ (n - i) * (markedBinaryGWMeasure p β).real
                {ωm | ulamHarrisLeafCount ωm.1 = n - i}) =
              (y ^ (i - 1) * y ^ (n - i)) * ((i : ℝ) * (markedBinaryGWLeafMeasure p β).real
                {x | x.2.length + 1 = d + 1 ∧ ulamHarrisLeafCount x.1.1 = i} *
                (markedBinaryGWMeasure p β).real {ωm | ulamHarrisLeafCount ωm.1 = n - i}) by
            ring, hpow]
        rw [hsum_eq, ← mul_assoc, mul_comm (2 * p) (y ^ (n - 1)), mul_assoc (y ^ (n - 1)),
          ← markedBinaryGWLeafMeasure_gen_leafCount_rec β ⟨hp.1.le, hp.2⟩ (by omega) hn2]; ring
    calc ∑' n : ℕ, (n : ℝ) * y ^ (n - 1) * (markedBinaryGWLeafMeasure p β).real
          {x | x.2.length + 1 = d + 1 + 1 ∧ ulamHarrisLeafCount x.1.1 = n}
        = 2 * p * ∑' n : ℕ, ∑ i ∈ Finset.range (n + 1), a i * b (n - i) := by
          rw [← hcongr, tsum_mul_left]
      _ = (1 - p) * (2 * conjBinaryProb p y) ^ (d + 1) := by
          rw [← hprod, Nat.add_sub_cancel, pow_succ]; field_simp [hp.1.ne']

/-- Joint probability generating function of vertex generation $\mathrm{gen}(L)$ and leaf count
$\lambda$ under `ProbabilityTheory.markedBinaryGWLeafMeasure` $p\;\beta$ for $p \in (0, 1/2)$,
$y \in [0, 1]$, and $g \ge 1$:
$\sum_{n=1}^\infty y^n \widetilde{\mathbb{P}}_{p, \beta}(\mathrm{gen}(L) = g,\, \lambda = n) =
\frac{1}{2 p}\!\left(\frac{(2 \tilde{p}(y))^g}{g} -
\frac{(2 \tilde{p}(y))^{g+1}}{g + 1}\right)$. -/
theorem tsum_pow_markedBinaryGWLeafMeasure_gen_leafCount {p y : ℝ} (β : ℝ)
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) 1) {g : ℕ} (hg : 1 ≤ g) :
    ∑' n : ℕ, y ^ n * (markedBinaryGWLeafMeasure p β).real
        {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n} =
      ((2 * conjBinaryProb p y) ^ g / g -
        (2 * conjBinaryProb p y) ^ (g + 1) / (g + 1)) / (2 * p) := by
  let v : ℕ → ℝ := fun n ↦ (markedBinaryGWLeafMeasure p β).real
    {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n}
  let F : ℝ → ℝ := fun w ↦ ∑' n : ℕ, w ^ n * v n
  let G : ℝ → ℝ := fun w ↦
    ((2 * conjBinaryProb p w) ^ g / g - (2 * conjBinaryProb p w) ^ (g + 1) / (g + 1)) / (2 * p)
  have hF0 : F 0 = 0 := by
    dsimp [F]; rw [tsum_eq_single 0]
    · simp [v, markedBinaryGWLeafMeasure_real_gen_leafCount_zero β ⟨hp.1.le, hp.2⟩ g]
    · intro n hn; simp [hn]
  have hG0 : G 0 = 0 := by simp [G, show g ≠ 0 by omega]
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · exact hF0.trans hG0.symm
  obtain ⟨C, r, R, hr0, hR1, hRr, hbound⟩ := leafCountProb_geom_radius hp
  have hv_le : ∀ n : ℕ, 0 ≤ v n ∧ v n ≤ C * r ^ n := fun n ↦ by
    refine ⟨measureReal_nonneg, le_trans ?_ (hbound n)⟩
    dsimp only [v]
    rw [← markedBinaryGWMeasure_real_ulamHarrisLeafCount_eq_beta_indep p β 0 n,
      ← (measurePreserving_fst_markedBinaryGWLeafMeasure p β).map_eq, Measure.real, Measure.real,
      Measure.map_apply measurable_fst (measurableSet_ulamHarrisLeafCount_eq n)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ h ↦ h.2)
  have hF_deriv := (hasDerivAt_leafSeries hr0 hR1 hRr hv_le).2
  have hFG : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivAt (fun w ↦ F w - G w) 0 z := fun z hz ↦ by
    have hFz := (hF_deriv z ⟨by linarith [hz.1], by linarith [hz.2]⟩).congr_deriv
      (tsum_mul_pow_markedBinaryGWLeafMeasure_gen_leafCount β hp hz hg)
    have hcz : HasDerivAt (fun w ↦ 2 * conjBinaryProb p w)
        ((2 * p) * ((1 - p) / (1 - 2 * conjBinaryProb p z))) z := by
      have hcd := (hasDerivAt_conjBinaryProb_div hp hz).const_mul (2 * p)
      rw [show (fun w ↦ 2 * p * (conjBinaryProb p w / p)) = fun w ↦ 2 * conjBinaryProb p w by
        ext w; field_simp [hp.1.ne']] at hcd
      rwa [show Real.sqrt (1 - 4 * p * (1 - p) * z) = 1 - 2 * conjBinaryProb p z by
        rw [conjBinaryProb_def]; ring] at hcd
    have hGz : HasDerivAt G ((1 - p) * (2 * conjBinaryProb p z) ^ (g - 1)) z := by
      have hg1 := (((hcz.pow g).div_const (g : ℝ)).sub
        ((hcz.pow (g + 1)).div_const ((g + 1 : ℕ) : ℝ))).div_const (2 * p)
      refine (hg1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
        simp [G])).congr_deriv ?_
      have hne1 : 1 - 2 * conjBinaryProb p z ≠ 0 := by
        linarith [(conjBinaryProb_mem_Icc ⟨hp.1.le, hp.2.le⟩ hz).2.trans_lt hp.2]
      have hpow : (2 * conjBinaryProb p z) ^ g =
          (2 * conjBinaryProb p z) ^ (g - 1) * (2 * conjBinaryProb p z) := by
        rw [← pow_succ, Nat.sub_add_cancel hg]
      push_cast; rw [hpow]
      field_simp [hp.1.ne', hne1, Nat.cast_ne_zero.mpr (by omega : g ≠ 0),
        Nat.cast_ne_zero.mpr (by omega : g + 1 ≠ 0)]
    convert hFz.sub hGz using 1; ring
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun w ↦ F w - G w) (fun _ ↦ 0) hy0
    (fun z hz ↦ (hFG z ⟨hz.1, hz.2.trans hy.2⟩).continuousAt.continuousWithinAt)
    (fun z hz ↦ hFG z ⟨hz.1.le, hz.2.le.trans hy.2⟩)
  rw [hF0, hG0, sub_zero, sub_zero, sub_zero, eq_comm, div_eq_zero_iff] at hc
  exact sub_eq_zero.mp (hc.resolve_right hy0.ne')

end LeafCountGeneratingFunctions

end ProbabilityTheory

