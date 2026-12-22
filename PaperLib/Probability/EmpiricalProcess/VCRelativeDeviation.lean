module

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import PaperLib.Probability.EmpiricalProcess.EuclideanBallVC

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform VC Relative Deviation Bounds for Empirical Ball Counts

Reusable finite-sample relative Vapnik--Chervonenkis deviation inequalities via ghost-sample
pair-swap symmetrization, lifted to positive-radius Euclidean closed balls
`closedBallFamily (EuclideanSpace ℝ (Fin d))` via countable rational-center/rational-radius
approximation.

## Main declarations

- `ProbabilityTheory.measureReal_exists_mem_empiricalCount_lt_of_hasVCDimLe`,
  `ProbabilityTheory.measureReal_exists_mem_empiricalCount_ge_of_hasVCDimLe`: uniform lower and
  upper relative VC deviation bounds for countable measurable VC classes.
- `ProbabilityTheory.rationalClosedBallFamily`,
  `ProbabilityTheory.rationalClosedBallFamily_def`,
  `ProbabilityTheory.countable_rationalClosedBallFamily`,
  `ProbabilityTheory.rationalClosedBallFamily_subset_closedBallFamily`: countable dense subfamily of
  Euclidean closed balls.
- `ProbabilityTheory.measureReal_exists_closedBall_empiricalCount_lt`,
  `ProbabilityTheory.measureReal_exists_closedBall_empiricalCount_ge`: uniform lower and upper
  relative VC deviation bounds for `closedBallFamily (EuclideanSpace ℝ (Fin d))`.

## References

* Petr Zamolodtchikov, *A Minimax Theory of Nonparametric Regression Under Covariate Shift*,
  arXiv:2603.05897 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Ghost-Sample Pair-Swap Symmetrization and Uniform VC Relative Deviation -/
section VCRelativeDeviation

private noncomputable def berHalf : Measure Bool :=
  bernoulliMeasure true false ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩

private noncomputable def berProd (n : ℕ) : Measure (Fin n → Bool) := Measure.pi fun _ ↦ berHalf

private instance instIsProbabilityMeasureBerHalf : IsProbabilityMeasure berHalf := by
  dsimp only [berHalf]; infer_instance

private instance instIsProbabilityMeasureBerProd (n : ℕ) : IsProbabilityMeasure (berProd n) := by
  dsimp only [berProd]; infer_instance

private abbrev empCnt {α : Type*} {n : ℕ} (C : Set α) [DecidablePred (· ∈ C)]
    (x : Fin n → α) : ℝ := ((Finset.univ.filter fun i : Fin n ↦ x i ∈ C).card : ℝ)

private lemma berHalf_singleton (b : Bool) : berHalf {b} = (2 : ℝ≥0∞)⁻¹ := by
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top berHalf _) (by norm_num)).mp ?_
  dsimp only [berHalf]; rw [bernoulliMeasure_def]
  cases b; · simp [Measure.dirac_apply', ENNReal.toReal_inv]; norm_num
  · simp [Measure.dirac_apply', ENNReal.toReal_inv]

private lemma measureReal_berProd_eq_expect {n : ℕ} (S : Set (Fin n → Bool))
    [DecidablePred (· ∈ S)] :
    (berProd n).real S = 𝔼 σ : Fin n → Bool, if σ ∈ S then (1 : ℝ) else 0 := by
  let Sf : Finset (Fin n → Bool) := Finset.univ.filter (· ∈ S)
  have hdisj : (Sf : Set (Fin n → Bool)).PairwiseDisjoint fun σ ↦ ({σ} : Set (Fin n → Bool)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  have hterm : ∀ σ : Fin n → Bool, (berProd n).real {σ} =
      ((Fintype.card (Fin n → Bool) : ℝ))⁻¹ := fun σ ↦ by
    dsimp only [berProd]; rw [measureReal_def, Measure.pi_singleton]
    simp_rw [berHalf_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, ← ENNReal.inv_pow, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  have hS : S = ⋃ σ ∈ Sf, ({σ} : Set (Fin n → Bool)) := by ext σ; simp [Sf]
  nth_rw 1 [hS]
  rw [measureReal_biUnion_finset hdisj fun σ _ ↦ measurableSet_singleton σ]
  simp_rw [hterm, Finset.sum_const, nsmul_eq_mul, Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul, ← Finset.sum_filter]
  rw [show (Finset.univ.filter fun σ : Fin n → Bool ↦ σ ∈ S) = Sf from rfl,
    Finset.sum_const, nsmul_eq_mul, mul_one, mul_comm]

private def coordSwapBool {α : Type*} {n : ℕ} (σ : Fin n → Bool)
    (p : (Fin n → α) × (Fin n → α)) : (Fin n → α) × (Fin n → α) :=
  (fun i ↦ if σ i then p.1 i else p.2 i, fun i ↦ if σ i then p.2 i else p.1 i)

private lemma measurePreserving_coordSwapBool {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (σ : Fin n → Bool) :
    MeasurePreserving (coordSwapBool (α := α) σ)
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P))
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow α α (Fin n)
  let f (i : Fin n) : α × α → α × α := if σ i then id else Prod.swap
  have mp_f : ∀ i : Fin n, MeasurePreserving (f i) (P.prod P) (P.prod P) := fun i ↦ by
    by_cases h : σ i
    · simp only [f, h, ↓reduceIte]; exact MeasurePreserving.id (P.prod P)
    · simp only [f, h]; exact Measure.measurePreserving_swap
  have mp2 := measurePreserving_arrowProdEquivProdArrow α α (Fin n) (fun _ ↦ P) (fun _ ↦ P)
  have heq : (e1 ∘ (fun (z : Fin n → α × α) i ↦ f i (z i)) ∘ e1.symm) = coordSwapBool σ := by
    ext p i <;> by_cases h : σ i <;> simp [e1, f, coordSwapBool, h,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  rw [← heq]; exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)

private lemma measureReal_prod_eq_expect_coordSwap {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ}
    {E : Set ((Fin n → α) × (Fin n → α))} (hE : MeasurableSet E) :
    ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real E =
      ∫ p, (berProd n).real {σ : Fin n → Bool | coordSwapBool σ p ∈ E}
        ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
  classical
  let μ := (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)
  have hinv : ∀ σ : Fin n → Bool, μ.real (coordSwapBool σ ⁻¹' E) = μ.real E := fun σ ↦ by
    rw [measureReal_def,
      (measurePreserving_coordSwapBool P σ).measure_preimage hE.nullMeasurableSet,
      ← measureReal_def]
  have hind : ∀ σ : Fin n → Bool,
      μ.real (coordSwapBool σ ⁻¹' E) = ∫ p, (if coordSwapBool σ p ∈ E then (1 : ℝ) else 0) ∂μ :=
    fun σ ↦ by
      rw [← integral_indicator_one ((measurePreserving_coordSwapBool P σ).measurable hE)]
      exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [Set.indicator])
  have hint : ∀ σ ∈ (Finset.univ : Finset (Fin n → Bool)),
      Integrable (fun p ↦ if coordSwapBool σ p ∈ E then (1 : ℝ) else 0) μ := fun σ _ ↦
    (integrable_const (1 : ℝ)).mono' ((measurable_one.indicator
      ((measurePreserving_coordSwapBool P σ).measurable hE)).aestronglyMeasurable.congr
      (ae_of_all _ fun p ↦ by simp [Set.indicator]))
      (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
  calc μ.real E = 𝔼 σ : Fin n → Bool, μ.real (coordSwapBool σ ⁻¹' E) := by
          simp_rw [hinv, Finset.expect_const Finset.univ_nonempty]
    _ = ∫ p, (𝔼 σ : Fin n → Bool, if coordSwapBool σ p ∈ E then (1 : ℝ) else 0) ∂μ := by
          simp_rw [hind, Fintype.expect_eq_sum_div_card,
            ← integral_finsetSum _ hint, ← integral_div]
    _ = ∫ p, (berProd n).real {σ : Fin n → Bool | coordSwapBool σ p ∈ E} ∂μ :=
          integral_congr_ae (ae_of_all _ fun p ↦ ((measureReal_berProd_eq_expect
            {σ | coordSwapBool σ p ∈ E}).trans (by simp [Fintype.expect_eq_sum_div_card])).symm)

private lemma ghost_rect_lower_bound {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} {𝒞 : Set (Set α)} (hcount : 𝒞.Countable)
    (U G : Set α → Set (Fin n → α)) (hU : ∀ C ∈ 𝒞, MeasurableSet (U C))
    (hG : ∀ C ∈ 𝒞, MeasurableSet (G C)) {q : ℝ} (hq : 0 ≤ q)
    (hqG : ∀ C ∈ 𝒞, q ≤ (Measure.pi fun _ : Fin n ↦ P).real (G C)) :
    q * (Measure.pi fun _ : Fin n ↦ P).real (⋃ C ∈ 𝒞, U C) ≤
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        (⋃ C ∈ 𝒞, U C ×ˢ G C) := by
  let πP := Measure.pi fun _ : Fin n ↦ P
  rcases 𝒞.eq_empty_or_nonempty with rfl | hne; · simp
  obtain ⟨g, rfl⟩ := hcount.exists_eq_range hne
  let D : ℕ → Set (Fin n → α) := disjointed fun k ↦ U (g k)
  have hDm : ∀ k, MeasurableSet (D k) :=
    MeasurableSet.disjointed fun k ↦ hU (g k) (mem_range_self k)
  have hDdisj : Pairwise fun i j ↦ Disjoint (D i) (D j) := disjoint_disjointed _
  have hrect_sub : (⋃ k : ℕ, D k ×ˢ G (g k)) ⊆ ⋃ C ∈ Set.range g, U C ×ˢ G C := fun _ hp ↦ by
    obtain ⟨k, hpk⟩ := Set.mem_iUnion.mp hp
    exact Set.mem_biUnion (mem_range_self k) ⟨disjointed_subset _ k hpk.1, hpk.2⟩
  have hrect_disj : Pairwise fun i j ↦ Disjoint (D i ×ˢ G (g i)) (D j ×ˢ G (g j)) :=
    fun _ _ h ↦ Set.disjoint_left.mpr fun _ a b ↦ Set.disjoint_left.mp (hDdisj h) a.1 b.1
  have hprod_ge : ENNReal.ofReal q * πP (⋃ C ∈ Set.range g, U C) ≤
      (πP.prod πP) (⋃ C ∈ Set.range g, U C ×ˢ G C) := by
    rw [Set.biUnion_range, (iUnion_disjointed (f := fun k ↦ U (g k))).symm,
      measure_iUnion hDdisj hDm, ← ENNReal.tsum_mul_left]
    refine le_trans ?_ (measure_mono hrect_sub)
    rw [measure_iUnion hrect_disj fun k ↦ (hDm k).prod (hG (g k) (mem_range_self k))]
    refine tsum_le_tsum fun k ↦ ?_; rw [Measure.prod_prod, mul_comm]; refine mul_le_mul_right ?_ _
    have hk := hqG (g k) (mem_range_self k); rw [measureReal_def] at hk
    exact (ENNReal.ofReal_le_ofReal hk).trans_eq (ENNReal.ofReal_toReal (measure_ne_top πP _))
  have htoReal := ENNReal.toReal_mono (measure_ne_top (πP.prod πP) _) hprod_ge
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq] at htoReal

private lemma measurableSet_empCnt_pred {α : Type*} [MeasurableSpace α] {n : ℕ}
    {C : Set α} (hC : MeasurableSet C) [DecidablePred (· ∈ C)]
    {p : ℝ → Prop} (hp : MeasurableSet {r : ℝ | p r}) :
    MeasurableSet {x : Fin n → α | p (empCnt C x)} := by
  have hm : Measurable fun x : Fin n → α ↦ empCnt C x := by
    rw [show (fun x : Fin n → α ↦ empCnt C x) =
        fun x ↦ ∑ i : Fin n, if x i ∈ C then (1 : ℝ) else 0 from funext fun x ↦ by
      dsimp only [empCnt]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      Measurable.ite (measurable_pi_apply i hC) measurable_const measurable_const
  exact hm hp

private def swapBit {n : ℕ} (s : Finset (Fin n ⊕ Fin n)) (i : Fin n) (σ : Fin n → Bool) : ℝ :=
  if (if σ i then Sum.inl i else Sum.inr i) ∈ s then 1 else 0

private lemma swapBit_iIndepFun {n : ℕ} (s : Finset (Fin n ⊕ Fin n)) :
    iIndepFun (swapBit s) (berProd n) :=
  (iIndepFun_pi (μ := fun _ : Fin n ↦ berHalf) fun _ ↦ aemeasurable_id).comp
    (fun i b ↦ if (if b then Sum.inl i else Sum.inr i) ∈ s then (1 : ℝ) else 0)
    fun _ ↦ Measurable.of_discrete

private lemma swapBit_mem_Icc {n : ℕ} (s : Finset (Fin n ⊕ Fin n)) (i : Fin n) (σ : Fin n → Bool) :
    swapBit s i σ ∈ Set.Icc (0 : ℝ) 1 := by dsimp only [swapBit]; split_ifs <;> norm_num

private lemma swapBit_add_compl {n : ℕ} (s : Finset (Fin n ⊕ Fin n)) (σ : Fin n → Bool) :
    (∑ i : Fin n, swapBit s i σ) + (∑ i : Fin n, swapBit s i (fun i ↦ !(σ i))) =
      (s.card : ℝ) := by
  rw [← Finset.sum_add_distrib]
  have htot : ∀ i : Fin n, swapBit s i σ + swapBit s i (fun i ↦ !(σ i)) =
      (if Sum.inl i ∈ s then (1 : ℝ) else 0) + (if Sum.inr i ∈ s then (1 : ℝ) else 0) := fun i ↦ by
    by_cases hσ : σ i
    · simp [swapBit, hσ]
    · simp [swapBit, hσ, add_comm]
  simp_rw [htot, Finset.sum_add_distrib]
  rw [show ((∑ x : Fin n, if Sum.inl x ∈ s then (1 : ℝ) else 0) +
        ∑ x : Fin n, if Sum.inr x ∈ s then (1 : ℝ) else 0) =
      ∑ u : Fin n ⊕ Fin n, if u ∈ s then (1 : ℝ) else 0 from
      (Fintype.sum_sum_type fun u : Fin n ⊕ Fin n ↦ if u ∈ s then (1 : ℝ) else 0).symm,
    ← Finset.sum_filter, show (Finset.univ.filter fun u : Fin n ⊕ Fin n ↦ u ∈ s) = s from by
      ext u; simp, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma integral_swapBit {n : ℕ} (s : Finset (Fin n ⊕ Fin n)) (i : Fin n) :
    ∫ σ, swapBit s i σ ∂(berProd n) =
      ((if Sum.inl i ∈ s then (1 : ℝ) else 0) + (if Sum.inr i ∈ s then (1 : ℝ) else 0)) / 2 := by
  have hlaw := (measurePreserving_eval (fun _ : Fin n ↦ berHalf) i).map_eq
  change Measure.map (fun f : Fin n → Bool ↦ f i) (berProd n) = berHalf at hlaw
  let g : Bool → ℝ := fun b ↦ if (if b then Sum.inl i else Sum.inr i) ∈ s then 1 else 0
  change ∫ σ, g ((fun f : Fin n → Bool ↦ f i) σ) ∂(berProd n) = _
  rw [← integral_map (measurable_pi_apply i).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, hlaw]
  dsimp only [berHalf]; rw [integral_bernoulliMeasure]; norm_num [g]; split_ifs <;> ring

private lemma sum_integral_swapBit {n : ℕ} (s : Finset (Fin n ⊕ Fin n)) :
    ∑ i : Fin n, ∫ σ, swapBit s i σ ∂(berProd n) = (s.card : ℝ) / 2 := by
  simp_rw [integral_swapBit, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [← swapBit_add_compl s (fun _ ↦ true)]
  have htot : ∀ i : Fin n, swapBit s i (fun _ ↦ true) + swapBit s i (fun _ ↦ false) =
      (if Sum.inl i ∈ s then (1 : ℝ) else 0) + (if Sum.inr i ∈ s then (1 : ℝ) else 0) := by
    intro i; simp [swapBit]
  simp_rw [← Finset.sum_add_distrib, ← htot]; rfl

private lemma empCnt_coordSwap_fst_eq {α : Type*} {n : ℕ} {C : Set α} [DecidablePred (· ∈ C)]
    (p : (Fin n → α) × (Fin n → α)) (σ : Fin n → Bool) {s : Finset (Fin n ⊕ Fin n)}
    (hs : ∀ u : Fin n ⊕ Fin n, u ∈ s ↔ Sum.elim p.1 p.2 u ∈ C) :
    empCnt C (coordSwapBool σ p).1 = ∑ i : Fin n, swapBit s i σ := by
  have hcard : (Finset.univ.filter fun i : Fin n ↦ (coordSwapBool σ p).1 i ∈ C).card =
      (Finset.univ.filter fun i : Fin n ↦ (if σ i then Sum.inl i else Sum.inr i) ∈ s).card := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs]
    cases hσ : σ i <;> simp [coordSwapBool, hσ]
  dsimp only [empCnt]; rw [hcard, Finset.card_filter, Nat.cast_sum]; simp [swapBit]

private lemma empCnt_coordSwap_snd_eq {α : Type*} {n : ℕ} {C : Set α} [DecidablePred (· ∈ C)]
    (p : (Fin n → α) × (Fin n → α)) (σ : Fin n → Bool) {s : Finset (Fin n ⊕ Fin n)}
    (hs : ∀ u : Fin n ⊕ Fin n, u ∈ s ↔ Sum.elim p.1 p.2 u ∈ C) :
    empCnt C (coordSwapBool σ p).2 = ∑ i : Fin n, swapBit s i (fun i ↦ !(σ i)) := by
  have hcard : (Finset.univ.filter fun i : Fin n ↦ (coordSwapBool σ p).2 i ∈ C).card =
      (Finset.univ.filter fun i : Fin n ↦ (coordSwapBool (fun j ↦ !(σ j)) p).1 i ∈ C).card := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases hσ : σ i <;> simp [coordSwapBool, hσ]
  dsimp only [empCnt] at *; rw [hcard]; exact empCnt_coordSwap_fst_eq p (fun i ↦ !(σ i)) hs

private lemma pairSwap_vc_bound {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {v n : ℕ}
    (hvc : HasVCDimLe 𝒞 v) (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    (p1 p2 : ℝ → Prop) (hp1 : MeasurableSet {r : ℝ | p1 r})
    (hp2 : MeasurableSet {r : ℝ | p2 r}) {B : ℝ} (hB0 : 0 ≤ B)
    (hslice : ∀ s : Finset (Fin n ⊕ Fin n),
      (berProd n).real {σ : Fin n → Bool |
        p1 (∑ i : Fin n, swapBit s i σ) ∧
        p2 (∑ i : Fin n, swapBit s i (fun i ↦ !(σ i)))} ≤ B) :
    let _ := Classical.propDecidable
    ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
      {p : (Fin n → α) × (Fin n → α) | ∃ C ∈ 𝒞, p1 (empCnt C p.1) ∧ p2 (empCnt C p.2)} ≤
      (2 * (n : ℝ) + 1) ^ v * B := by
  classical
  let πP := Measure.pi fun _ : Fin n ↦ P
  let E : Set ((Fin n → α) × (Fin n → α)) :=
    {p | ∃ C ∈ 𝒞, p1 (empCnt C p.1) ∧ p2 (empCnt C p.2)}
  rcases 𝒞.eq_empty_or_nonempty with rfl | hne
  · refine (measureReal_mono (s₂ := ∅) (fun _ hp ↦ by obtain ⟨_, hC, _⟩ := hp; exact hC)
      (measure_ne_top _ _)).trans (by rw [measureReal_empty]; positivity)
  have hE_meas : MeasurableSet E := by
    obtain ⟨g, rfl⟩ := hcount.exists_eq_range hne
    rw [show E = ⋃ k : ℕ, {x : Fin n → α | p1 (empCnt (g k) x)} ×ˢ
        {x' : Fin n → α | p2 (empCnt (g k) x')} from by ext p; simp [E]]
    exact MeasurableSet.iUnion fun k ↦ (measurableSet_empCnt_pred (hmeas _ (mem_range_self k))
      hp1).prod (measurableSet_empCnt_pred (hmeas _ (mem_range_self k)) hp2)
  have hpt : ∀ p : (Fin n → α) × (Fin n → α),
      (berProd n).real {σ : Fin n → Bool | coordSwapBool σ p ∈ E} ≤ (2 * (n : ℝ) + 1) ^ v * B :=
    fun p ↦ by
      let T := tupleTrace 𝒞 (Sum.elim p.1 p.2)
      have hsub : {σ : Fin n → Bool | coordSwapBool σ p ∈ E} ⊆
          ⋃ s ∈ T, {σ : Fin n → Bool | p1 (∑ i : Fin n, swapBit s i σ) ∧
            p2 (∑ i : Fin n, swapBit s i (fun i ↦ !(σ i)))} := by
        rintro σ ⟨C, hC, h1, h2⟩
        refine Set.mem_biUnion (filter_mem_tupleTrace hC (Sum.elim p.1 p.2)) ?_
        have hs_iff : ∀ u : Fin n ⊕ Fin n, u ∈ (let _ := Classical.propDecidable;
            Finset.univ.filter fun u ↦ Sum.elim p.1 p.2 u ∈ C) ↔ Sum.elim p.1 p.2 u ∈ C :=
          fun _ ↦ by simp
        rw [empCnt_coordSwap_fst_eq p σ hs_iff] at h1
        rw [empCnt_coordSwap_snd_eq p σ hs_iff] at h2; exact ⟨h1, h2⟩
      have hT_card : (T.card : ℝ) ≤ (2 * (n : ℝ) + 1) ^ v :=
        (Nat.cast_le.mpr (hvc.card_tupleTrace_le_add_one_pow (Sum.elim p.1 p.2))).trans_eq
          (by simp [Fintype.card_sum]; ring)
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((measureReal_biUnion_finset_le _ _).trans (((Finset.sum_le_sum fun s _ ↦ hslice s).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])).trans (mul_le_mul_of_nonneg_right hT_card hB0)))
  have hint_slice : Integrable
      (fun p ↦ (berProd n).real {σ : Fin n → Bool | coordSwapBool σ p ∈ E}) (πP.prod πP) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun _ ↦ ?_)
    · have hm : Measurable fun p : (Fin n → α) × (Fin n → α) ↦
          𝔼 σ : Fin n → Bool, if coordSwapBool σ p ∈ E then (1 : ℝ) else 0 := by
        simp_rw [Fintype.expect_eq_sum_div_card]
        exact (Finset.measurable_sum Finset.univ fun σ _ ↦
          Measurable.ite ((measurePreserving_coordSwapBool P σ).measurable hE_meas)
            measurable_const measurable_const).div_const _
      rw [show (fun p ↦ (berProd n).real {σ | coordSwapBool σ p ∈ E}) =
          fun p ↦ 𝔼 σ : Fin n → Bool, if coordSwapBool σ p ∈ E then (1 : ℝ) else 0 from
        funext fun p ↦ measureReal_berProd_eq_expect _]
      exact hm.aestronglyMeasurable
    · rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  refine (measureReal_mono (s₂ := E) (fun p hp ↦ ?_) (measure_ne_top _ _)).trans ?_
  · obtain ⟨C, hC, h1, h2⟩ := hp; exact ⟨C, hC, by convert h1, by convert h2⟩
  · change (πP.prod πP).real E ≤ _; rw [measureReal_prod_eq_expect_coordSwap P hE_meas]
    exact (integral_mono hint_slice (integrable_const _) hpt).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])

private lemma empCount_iIndepFun_and_integral {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} {C : Set α} (hC : MeasurableSet C) :
    let _ := Classical.propDecidable; let πP := Measure.pi fun _ : Fin n ↦ P
    let Y : Fin n → (Fin n → α) → ℝ := fun i x ↦ if x i ∈ C then 1 else 0
    iIndepFun Y πP ∧ (∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (Y i) πP) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ x ∂πP, Y i x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ i : Fin n, ∫ x, Y i x ∂πP = (n : ℝ) * P.real C) ∧
      (∀ (x : Fin n → α) [DecidablePred (· ∈ C)], empCnt C x = ∑ i : Fin n, Y i x) := by
  classical
  refine ⟨(iIndepFun_pi (μ := fun _ : Fin n ↦ P) fun _ ↦ aemeasurable_id).comp
      (fun _ a ↦ if a ∈ C then (1 : ℝ) else 0)
      fun _ ↦ Measurable.ite hC measurable_const measurable_const,
    fun i _ ↦ (Measurable.ite (measurable_pi_apply i hC) measurable_const
      measurable_const).aemeasurable,
    fun _ _ ↦ ae_of_all _ fun _ ↦ by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
  · have hcoord : ∀ i : Fin n,
        ∫ x, (if x i ∈ C then (1 : ℝ) else 0) ∂(Measure.pi fun _ : Fin n ↦ P) = P.real C :=
      fun i ↦ by
        have hlaw := (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq
        let g : α → ℝ := fun a ↦ if a ∈ C then 1 else 0
        change ∫ x, g ((fun x : Fin n → α ↦ x i) x) ∂(Measure.pi fun _ : Fin n ↦ P) = P.real C
        rw [← integral_map (measurable_pi_apply i).aemeasurable
          (Measurable.ite hC measurable_const measurable_const).aestronglyMeasurable, hlaw,
          ← integral_indicator_one hC]
        exact integral_congr_ae (ae_of_all _ fun a ↦ by simp [g, Set.indicator])
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro x _; dsimp only [empCnt]; convert (by rw [← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one] : ((Finset.univ.filter fun i : Fin n ↦ x i ∈ C).card : ℝ) =
        ∑ i : Fin n, if x i ∈ C then (1 : ℝ) else 0)

/-- **Uniform lower relative VC deviation bound**: for any countable measurable VC class
$\mathcal{C}$ of VC dimension at most $v$, probability measure $P$, $n \ge 1$, $h \in (0, 1]$,
and $\lambda \in (0, 1)$ satisfying $8 \log 2 \le n h \lambda^2$,
$P^{\otimes n}(\exists C \in \mathcal{C} : P(C) \ge h \text{ and }
\hat{P}_n(C) < \frac{1-\lambda}{2} h) \le 2 (2n + 1)^v \exp(-n h \lambda^2 / 32)$. -/
theorem measureReal_exists_mem_empiricalCount_lt_of_hasVCDimLe
    {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {𝒞 : Set (Set α)} {v n : ℕ} (hvc : HasVCDimLe 𝒞 v)
    (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) (hn : 1 ≤ n)
    {h lam : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hcond : 8 * Real.log 2 ≤ (n : ℝ) * h * lam ^ 2) :
    let _ := Classical.propDecidable
    (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α | ∃ C ∈ 𝒞, h ≤ P.real C ∧
        ((Finset.univ.filter fun i : Fin n ↦ x i ∈ C).card : ℝ) <
          (1 - lam) / 2 * (n : ℝ) * h} ≤
      2 * (2 * (n : ℝ) + 1) ^ v * Real.exp (-((n : ℝ) * h * lam ^ 2) / 32) := by
  classical
  have _ := hh1; have _ := hn; let πP := Measure.pi fun _ : Fin n ↦ P
  let 𝒞' : Set (Set α) := {C ∈ 𝒞 | h ≤ P.real C}; have h𝒞'_sub : 𝒞' ⊆ 𝒞 := fun _ hC ↦ hC.1
  let U : Set α → Set (Fin n → α) := fun C ↦ {x | empCnt C x < (1 - lam) / 2 * (n : ℝ) * h}
  let G : Set α → Set (Fin n → α) := fun C ↦ {x' | (1 - lam / 2) * (n : ℝ) * h ≤ empCnt C x'}
  have hghost : ∀ C ∈ 𝒞', (1 / 2 : ℝ) ≤ πP.real (G C) := fun C hC ↦ by
    obtain ⟨hY_indep, hY_meas, hY_01, hsum_int, hsum_Y⟩ :=
      empCount_iIndepFun_and_integral P (hmeas C hC.1) (n := n)
    have hsub_c : (G C)ᶜ ⊆ {x' : Fin n → α | ∑ i : Fin n, (if x' i ∈ C then (1 : ℝ) else 0) ≤
        (1 - lam / 2) * ((n : ℝ) * P.real C)} := fun x' hx' ↦ by
      simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq] at hx' ⊢
      dsimp only [empCnt] at hx'; rw [← hsum_Y x']; have : 0 ≤ 1 - lam / 2 := by linarith
      nlinarith [hC.2, not_le.mp hx']
    have hch := hY_indep.measureReal_sum_le_one_sub_mul_le_exp (s := Finset.univ)
      (δ := lam / 2) hY_meas hY_01 (by linarith)
    rw [hsum_int] at hch
    have hfail : πP.real (G C)ᶜ ≤ 1 / 2 := by
      refine (measureReal_mono hsub_c (measure_ne_top _ _)).trans (hch.trans ((Real.exp_le_exp.mpr
        ?_).trans_eq (by rw [Real.exp_neg, Real.exp_log two_pos]; norm_num)))
      have : ((n : ℝ) * h) * (lam / 2) ^ 2 / 2 ≤ ((n : ℝ) * P.real C) * (lam / 2) ^ 2 / 2 := by
        have hCp := hC.2; gcongr
      linarith [show (n : ℝ) * h * lam ^ 2 / 8 = ((n : ℝ) * h) * (lam / 2) ^ 2 / 2 by ring]
    have hcompl := measureReal_add_measureReal_compl (s := G C)
      (measurableSet_empCnt_pred (hmeas C hC.1) measurableSet_Ici) (μ := πP)
    rw [probReal_univ] at hcompl; linarith
  have hrect := ghost_rect_lower_bound P (hcount.mono h𝒞'_sub) U G
    (fun C hC ↦ measurableSet_empCnt_pred (hmeas C hC.1) measurableSet_Iio)
    (fun C hC ↦ measurableSet_empCnt_pred (hmeas C hC.1) measurableSet_Ici) (by norm_num) hghost
  have hslice : ∀ s : Finset (Fin n ⊕ Fin n), (berProd n).real {σ : Fin n → Bool |
        (∑ i : Fin n, swapBit s i σ) < (1 - lam) / 2 * (n : ℝ) * h ∧
        (1 - lam / 2) * (n : ℝ) * h ≤ (∑ i : Fin n, swapBit s i (fun i ↦ !(σ i)))} ≤
        Real.exp (-((n : ℝ) * h * lam ^ 2) / 32) := fun s ↦ by
    by_cases hne_σ : ∃ σ₀ : Fin n → Bool,
        (∑ i : Fin n, swapBit s i σ₀) < (1 - lam) / 2 * (n : ℝ) * h ∧
        (1 - lam / 2) * (n : ℝ) * h ≤ (∑ i : Fin n, swapBit s i (fun i ↦ !(σ₀ i)))
    · obtain ⟨σ₀, _, h2₀⟩ := hne_σ
      have hs_ge : (1 - lam / 2) * (n : ℝ) * h ≤ (s.card : ℝ) := by
        linarith [swapBit_add_compl s σ₀,
          Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (swapBit_mem_Icc s i σ₀).1]
      let m : ℝ := ∑ i : Fin n, ∫ σ, swapBit s i σ ∂(berProd n)
      have hm_eq : m = (s.card : ℝ) / 2 := sum_integral_swapBit s
      have hnh_pos : 0 < (n : ℝ) * h := by positivity
      have hm_ge3 : (1 - lam / 2) / 2 * ((n : ℝ) * h) ≤ m := by rw [hm_eq]; linarith
      have hm_ge2 : ((n : ℝ) * h) / 4 ≤ m := by
        have : (1 / 2 : ℝ) ≤ 1 - lam / 2 := by linarith
        nlinarith
      have hthresh : (1 - lam) / 2 * (n : ℝ) * h ≤ (1 - lam / 2) * m := by
        have h1 : 1 - lam ≤ (1 - lam / 2) ^ 2 := by nlinarith [sq_nonneg lam]
        calc (1 - lam) / 2 * (n : ℝ) * h = (1 - lam) * ((n : ℝ) * h / 2) := by ring
          _ ≤ (1 - lam / 2) ^ 2 * ((n : ℝ) * h / 2) := by gcongr
          _ = (1 - lam / 2) * ((1 - lam / 2) / 2 * ((n : ℝ) * h)) := by ring
          _ ≤ (1 - lam / 2) * m := mul_le_mul_of_nonneg_left hm_ge3 (by linarith)
      have hch := (swapBit_iIndepFun s).measureReal_sum_le_one_sub_mul_le_exp (s := Finset.univ)
        (δ := lam / 2) (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
        (fun i _ ↦ ae_of_all _ fun σ ↦ swapBit_mem_Icc s i σ) (by linarith)
      refine (measureReal_mono (fun σ hσ ↦ (by
          change (∑ i : Fin n, swapBit s i σ) < _ ∧ _ at hσ; exact hσ.1.le.trans hthresh))
        (measure_ne_top _ _)).trans (hch.trans (Real.exp_le_exp.mpr ?_))
      linarith [mul_le_mul_of_nonneg_right hm_ge2 (sq_nonneg (lam / 2))]
    · refine (measureReal_mono (s₂ := ∅) (fun σ hσ ↦ (hne_σ ⟨σ, hσ⟩).elim)
        (measure_ne_top _ _)).trans (by rw [measureReal_empty]; exact (Real.exp_pos _).le)
  have hpair := pairSwap_vc_bound P (hvc.mono_left h𝒞'_sub) (hcount.mono h𝒞'_sub)
    (fun C hC ↦ hmeas C hC.1) (fun r ↦ r < (1 - lam) / 2 * (n : ℝ) * h)
    (fun r ↦ (1 - lam / 2) * (n : ℝ) * h ≤ r) measurableSet_Iio measurableSet_Ici
    (Real.exp_pos _).le hslice
  have hsub_ev : {x : Fin n → α | ∃ C ∈ 𝒞, h ≤ P.real C ∧
      empCnt C x < (1 - lam) / 2 * (n : ℝ) * h} ⊆ ⋃ C ∈ 𝒞', U C := fun x hx ↦ by
    obtain ⟨C, hC, hh, hcnt⟩ := hx; exact Set.mem_biUnion ⟨hC, hh⟩ (by dsimp only [U]; convert hcnt)
  have hE_sub : (⋃ C ∈ 𝒞', U C ×ˢ G C) ⊆ {p : (Fin n → α) × (Fin n → α) | ∃ C ∈ 𝒞',
      empCnt C p.1 < (1 - lam) / 2 * (n : ℝ) * h ∧ (1 - lam / 2) * (n : ℝ) * h ≤ empCnt C p.2} :=
    fun p hp ↦ by obtain ⟨C, hC, h1, h2⟩ := Set.mem_iUnion₂.mp hp; exact ⟨C, hC, h1, h2⟩
  linarith [(mul_le_mul_of_nonneg_left (measureReal_mono hsub_ev (measure_ne_top _ _))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (hrect.trans
      ((measureReal_mono hE_sub (measure_ne_top _ _)).trans hpair))]

private lemma pairSwap_upper_bound_slice {n : ℕ} {A : ℝ} (hA : 0 < A)
    (s : Finset (Fin n ⊕ Fin n)) :
    (berProd n).real {σ : Fin n → Bool | 2 * A ≤ (∑ i : Fin n, swapBit s i σ) ∧
      (∑ i : Fin n, swapBit s i (fun i ↦ !(σ i))) ≤ A} ≤ Real.exp (-A / 6) := by
  let I₂ := Finset.univ.filter fun i : Fin n ↦ Sum.inl i ∈ s ∧ Sum.inr i ∈ s
  let I₁ := Finset.univ.filter fun i : Fin n ↦ (Sum.inl i ∈ s) ≠ (Sum.inr i ∈ s)
  let N₂ : ℝ := (I₂.card : ℝ); let N₁ : ℝ := (I₁.card : ℝ)
  have hdecomp : ∀ (flip : Bool) (σ : Fin n → Bool),
      (∑ i : Fin n, swapBit s i (if flip then fun i ↦ !(σ i) else σ)) =
        N₂ + ∑ i ∈ I₁, (if flip then 1 - swapBit s i σ else swapBit s i σ) := fun flip σ ↦ by
    have hpart : ∀ i : Fin n, swapBit s i (if flip then fun i ↦ !(σ i) else σ) =
        (if i ∈ I₂ then (1 : ℝ) else 0) +
          (if i ∈ I₁ then (if flip then 1 - swapBit s i σ else swapBit s i σ) else 0) := fun i ↦ by
      simp only [I₂, I₁, swapBit, Finset.mem_filter, Finset.mem_univ, true_and]
      cases flip <;> by_cases h1 : Sum.inl i ∈ s <;> by_cases h2 : Sum.inr i ∈ s <;>
        cases hσ : σ i <;> simp [h1, h2, hσ]
    simp_rw [hpart, Finset.sum_add_distrib, ← Finset.sum_filter,
      show (Finset.univ.filter fun i : Fin n ↦ i ∈ I₂) = I₂ from by ext i; simp,
      show (Finset.univ.filter fun i : Fin n ↦ i ∈ I₁) = I₁ from by ext i; simp,
      Finset.sum_const, nsmul_eq_mul, mul_one]; dsimp only [N₂]
  by_cases hne_σ : ∃ σ₀ : Fin n → Bool, 2 * A ≤ (∑ i : Fin n, swapBit s i σ₀) ∧
      (∑ i : Fin n, swapBit s i (fun i ↦ !(σ₀ i))) ≤ A
  · obtain ⟨σ₀, h1₀, h2₀⟩ := hne_σ
    have h1₀' := hdecomp false σ₀ ▸ h1₀; have h2₀' := hdecomp true σ₀ ▸ h2₀
    simp only [Bool.false_eq_true, ↓reduceIte] at h1₀' h2₀'
    have hN₂_nn : 0 ≤ N₂ := Nat.cast_nonneg _
    have hN₂_le : N₂ ≤ A := by
      linarith [Finset.sum_nonneg (s := I₁) fun i _ ↦ sub_nonneg.mpr (swapBit_mem_Icc s i σ₀).2]
    have hN₁_ge : A ≤ N₁ := by
      have := (Finset.sum_le_sum fun i _ ↦ (swapBit_mem_Icc s i σ₀).2).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one] : ∑ _ ∈ I₁, (1 : ℝ) = N₁)
      linarith
    have hN₁_pos : 0 < N₁ := hA.trans_le hN₁_ge
    have hindep_cen : iIndepFun (fun i σ ↦ swapBit s i σ - 1 / 2) (berProd n) :=
      (swapBit_iIndepFun s).comp (fun _ x ↦ x - 1 / 2) fun _ ↦ measurable_id.sub_const _
    have hsubg : ∀ i ∈ I₁,
        HasSubgaussianMGF (fun σ ↦ swapBit s i σ - 1 / 2) (1 / 4 : ℝ≥0) (berProd n) :=
      fun i hi ↦ by
        have hi' : (Sum.inl i ∈ s) ≠ (Sum.inr i ∈ s) := (Finset.mem_filter.mp hi).2
        have hint_eq : ∫ σ, swapBit s i σ ∂(berProd n) = 1 / 2 := by
          rw [integral_swapBit]
          by_cases h1 : Sum.inl i ∈ s <;> by_cases h2 : Sum.inr i ∈ s <;> simp_all
        have hsubg0 := hasSubgaussianMGF_of_mem_Icc (μ := berProd n) (X := fun σ ↦ swapBit s i σ)
          (a := 0) (b := 1) Measurable.of_discrete.aemeasurable
          (ae_of_all _ fun σ ↦ swapBit_mem_Icc s i σ)
        have hpar : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by ext; norm_num
        rwa [hint_eq, hpar] at hsubg0
    have hhoeff_const : 2 * (((∑ _ ∈ I₁, (1 / 4 : ℝ≥0)) : ℝ≥0) : ℝ) = N₁ / 2 := by
      push_cast [N₁]; rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hhoeff_step : ∀ {ε : ℝ}, 0 ≤ ε → A * N₁ ≤ 12 * ε ^ 2 →
        {σ : Fin n → Bool | 2 * A ≤ (∑ i : Fin n, swapBit s i σ) ∧
          (∑ i : Fin n, swapBit s i (fun i ↦ !(σ i))) ≤ A} ⊆
          {σ : Fin n → Bool | ε ≤ ∑ i ∈ I₁, (swapBit s i σ - 1 / 2)} →
        (berProd n).real {σ : Fin n → Bool | 2 * A ≤ (∑ i : Fin n, swapBit s i σ) ∧
          (∑ i : Fin n, swapBit s i (fun i ↦ !(σ i))) ≤ A} ≤ Real.exp (-A / 6) :=
      fun hε hquad hsub_ev ↦ by
        have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_cen hsubg hε
        rw [hhoeff_const] at hhoeff
        refine (measureReal_mono hsub_ev (measure_ne_top _ _)).trans (hhoeff.trans
          (Real.exp_le_exp.mpr ?_))
        rw [neg_div, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]; linarith
    by_cases hbranch : N₁ / 2 ≤ 3 / 2 * A - N₂
    · let ε : ℝ := 2 * A - N₂ - N₁ / 2
      refine hhoeff_step (ε := ε) (by dsimp only [ε]; linarith) ?_ fun σ hσ ↦ ?_
      · have h1 : A * N₁ ≤ A * (4 * A - 2 * ε) :=
          mul_le_mul_of_nonneg_left (by dsimp only [ε]; linarith) hA.le
        linarith [mul_nonneg (show 0 ≤ 2 * ε - A by dsimp only [ε]; linarith)
          (show 0 ≤ 3 * (2 * ε) + 4 * A by dsimp only [ε]; linarith)]
      · have h1 := hdecomp false σ ▸ hσ.1
        simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul] at h1 ⊢; dsimp only [ε, N₁]; linarith
    · push Not at hbranch; let ε : ℝ := N₁ / 2 - (A - N₂)
      refine hhoeff_step (ε := ε) (by dsimp only [ε]; linarith) ?_ fun σ hσ ↦ ?_
      · have h1 : A * N₁ ≤ A * (2 * ε + 2 * A) :=
          mul_le_mul_of_nonneg_left (by dsimp only [ε]; linarith) hA.le
        linarith [mul_nonneg (show 0 ≤ 2 * ε - A by dsimp only [ε]; linarith)
          (show 0 ≤ 3 * (2 * ε) + 2 * A by dsimp only [ε]; linarith)]
      · have h2 := hdecomp true σ ▸ hσ.2
        simp only [↓reduceIte, Set.mem_ofPred_eq, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul] at h2 ⊢; dsimp only [ε, N₁]; linarith
  · refine (measureReal_mono (s₂ := ∅) (fun σ hσ ↦ (hne_σ ⟨σ, hσ⟩).elim)
      (measure_ne_top _ _)).trans (by rw [measureReal_empty]; exact (Real.exp_pos _).le)

private lemma ghost_upper_fail_le_of_markov {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ}
    {C : Set α} (hC : MeasurableSet C) {h' A : ℝ} (hA : 0 < A) (hPC : P.real C ≤ h') :
    let _ := Classical.propDecidable
    (Measure.pi fun _ : Fin n ↦ P).real {x' : Fin n → α | A < empCnt C x'} ≤ (n : ℝ) * h' / A := by
  classical
  let πP := Measure.pi fun _ : Fin n ↦ P
  let Y : Fin n → (Fin n → α) → ℝ := fun i x' ↦ if x' i ∈ C then 1 else 0
  obtain ⟨_, hY_meas, _, hsum_int, hsum_Y⟩ := empCount_iIndepFun_and_integral P hC (n := n)
  have hint_i : ∀ i ∈ Finset.univ, Integrable (Y i) πP := fun i hi ↦
    (integrable_const (1 : ℝ)).mono' (hY_meas i hi).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by change ‖if _ ∈ C then (1 : ℝ) else 0‖ ≤ 1; split_ifs <;> norm_num)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := πP)
    (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      change 0 ≤ if _ ∈ C then (1 : ℝ) else 0; split_ifs <;> norm_num)
    (integrable_finsetSum Finset.univ hint_i) A
  rw [integral_finsetSum _ hint_i, hsum_int] at hmarkov
  have hmul : A * πP.real {x' | A ≤ ∑ i : Fin n, Y i x'} ≤ (n : ℝ) * h' :=
    hmarkov.trans (mul_le_mul_of_nonneg_left hPC (Nat.cast_nonneg n))
  refine (measureReal_mono (fun x' hx' ↦ ?_) (measure_ne_top _ _)).trans
    ((le_div_iff₀ hA).mpr (by linarith))
  simp only [Set.mem_ofPred_eq] at hx' ⊢; rw [← hsum_Y x']; exact hx'.le

private lemma empiricalCount_ge_eps_bound {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {v n : ℕ}
    (hvc : HasVCDimLe 𝒞 v) (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    (hn : 1 ≤ n) {h lam eps : ℝ} (hh0 : 0 < h) (hlam0 : 0 < lam)
    (heps0 : 0 ≤ eps) (heps_lt : eps < lam * h) :
    let _ := Classical.propDecidable
    (1 - (if 1 ≤ lam then (h + eps) / ((1 + lam) * h)
      else Real.exp (-((n : ℝ) * (lam * h - eps) ^ 2) /
        ((4 / 3 : ℝ) * (h + eps) + (2 / 3 : ℝ) * (1 + lam) * h)))) *
      (Measure.pi fun _ : Fin n ↦ P).real
        {x : Fin n → α | ∃ C ∈ 𝒞, P.real C ≤ h + eps ∧ 2 * (1 + lam) * (n : ℝ) * h ≤ empCnt C x} ≤
      (2 * (n : ℝ) + 1) ^ v * Real.exp (-((1 + lam) * (n : ℝ) * h) / 6) := by
  classical
  let πP := Measure.pi fun _ : Fin n ↦ P; let 𝒞' : Set (Set α) := {C ∈ 𝒞 | P.real C ≤ h + eps}
  have h𝒞'_sub : 𝒞' ⊆ 𝒞 := fun _ hC ↦ hC.1
  let A : ℝ := (1 + lam) * (n : ℝ) * h; have hA : 0 < A := by positivity
  let q : ℝ := if 1 ≤ lam then (h + eps) / ((1 + lam) * h) else Real.exp (-((n : ℝ) *
    (lam * h - eps) ^ 2) / ((4 / 3 : ℝ) * (h + eps) + (2 / 3 : ℝ) * (1 + lam) * h))
  have hq1 : q < 1 := by
    dsimp only [q]; split_ifs
    · rw [div_lt_one (by positivity)]; linarith
    · rw [Real.exp_lt_one_iff, div_neg_iff]; right
      have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      exact ⟨by nlinarith [sq_pos_of_pos (sub_pos.mpr heps_lt)], by positivity⟩
  have hfail : ∀ C ∈ 𝒞', πP.real {x' : Fin n → α | A < empCnt C x'} ≤ q := fun C hC ↦ by
    dsimp only [q]; split_ifs
    · refine (ghost_upper_fail_le_of_markov P (hmeas C hC.1) hA hC.2).trans_eq ?_
      dsimp only [A]; have hn0 : (n : ℝ) ≠ 0 := by positivity
      rw [← mul_div_mul_left (h + eps) ((1 + lam) * h) hn0]; congr 1; ring
    · obtain ⟨hY_indep, hY_meas, hY_01, hsum_int, hsum_Y⟩ :=
        empCount_iIndepFun_and_integral P (hmeas C hC.1) (n := n)
      rcases (measureReal_nonneg (μ := P) (s := C) : 0 ≤ P.real C).eq_or_lt with hp0 | hp_pos
      · have hm := ghost_upper_fail_le_of_markov P (hmeas C hC.1) hA hp0.symm.le (n := n)
        rw [mul_zero, zero_div] at hm; exact hm.trans (Real.exp_pos _).le
      · let δ : ℝ := (1 + lam) * h / P.real C - 1
        have hδ_pos : 0 < δ := by
          dsimp only [δ]; rw [sub_pos, one_lt_div hp_pos]; exact hC.2.trans_lt (by linarith)
        have htarget : (1 + δ) * ((n : ℝ) * P.real C) = A := by
          dsimp only [δ, A]; field_simp [hp_pos.ne']; ring
        have hsub : {x' : Fin n → α | A < empCnt C x'} ⊆ {x' : Fin n → α |
            (1 + δ) * ((n : ℝ) * P.real C) ≤ ∑ i : Fin n, (if x' i ∈ C then (1 : ℝ) else 0)} :=
          fun x' hx' ↦ by
            simp only [Set.mem_ofPred_eq] at hx' ⊢; rw [htarget, ← hsum_Y x']; exact hx'.le
        have hch := hY_indep.measureReal_sum_ge_one_add_mul_le_exp (s := Finset.univ)
          (δ := δ) hY_meas hY_01 hδ_pos.le
        rw [hsum_int] at hch
        refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hch.trans
          (Real.exp_le_exp.mpr ?_))
        have hpδ : P.real C * δ = (1 + lam) * h - P.real C := by
          dsimp only [δ]; field_simp [hp_pos.ne']
        have hnum_sq : (lam * h - eps) ^ 2 ≤ (P.real C * δ) ^ 2 := by
          have : 0 ≤ lam * h - eps := sub_nonneg.mpr heps_lt.le
          have : lam * h - eps ≤ P.real C * δ := by linarith [hC.2]
          nlinarith
        have hden_le : 2 * P.real C + (2 / 3 : ℝ) * (P.real C * δ) ≤
            (4 / 3 : ℝ) * (h + eps) + (2 / 3 : ℝ) * (1 + lam) * h := by
          have := hC.2; rw [hpδ]; linarith
        have hrewrite : ((n : ℝ) * P.real C) * δ ^ 2 / (2 + 2 * δ / 3) =
            (n : ℝ) * (P.real C * δ) ^ 2 / (2 * P.real C + (2 / 3 : ℝ) * (P.real C * δ)) := by
          field_simp [hp_pos.ne']
        have hexp_le : ((n : ℝ) * (lam * h - eps) ^ 2) /
              ((4 / 3 : ℝ) * (h + eps) + (2 / 3 : ℝ) * (1 + lam) * h) ≤
            ((n : ℝ) * P.real C) * δ ^ 2 / (2 + 2 * δ / 3) := by
          rw [hrewrite]
          have h1 : ((n : ℝ) * (lam * h - eps) ^ 2) /
              ((4 / 3 : ℝ) * (h + eps) + (2 / 3 : ℝ) * (1 + lam) * h) ≤
              ((n : ℝ) * (P.real C * δ) ^ 2) /
                ((4 / 3 : ℝ) * (h + eps) + (2 / 3 : ℝ) * (1 + lam) * h) := by gcongr
          exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le)
        rw [show -((n : ℝ) * (lam * h - eps) ^ 2) /
            ((4 / 3 : ℝ) * (h + eps) + (2 / 3 : ℝ) * (1 + lam) * h) =
          -(((n : ℝ) * (lam * h - eps) ^ 2) /
            ((4 / 3 : ℝ) * (h + eps) + (2 / 3 : ℝ) * (1 + lam) * h)) from by ring,
          show -((n : ℝ) * P.real C) * δ ^ 2 / (2 + 2 * δ / 3) =
            -(((n : ℝ) * P.real C) * δ ^ 2 / (2 + 2 * δ / 3)) from by ring]; linarith
  let U : Set α → Set (Fin n → α) := fun C ↦ {x | 2 * A ≤ empCnt C x}
  let G : Set α → Set (Fin n → α) := fun C ↦ {x' | empCnt C x' ≤ A}
  have hghost : ∀ C ∈ 𝒞', 1 - q ≤ πP.real (G C) := fun C hC ↦ by
    have hcompl := measureReal_add_measureReal_compl (s := G C)
      (measurableSet_empCnt_pred (hmeas C hC.1) measurableSet_Iic) (μ := πP)
    rw [probReal_univ] at hcompl
    have hGc : (G C)ᶜ = {x' : Fin n → α | A < empCnt C x'} := by
      ext x'; simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    have hf := hfail C hC; rw [← hGc] at hf; linarith
  have hrect := ghost_rect_lower_bound P (hcount.mono h𝒞'_sub) U G
    (fun C hC ↦ measurableSet_empCnt_pred (hmeas C hC.1) measurableSet_Ici)
    (fun C hC ↦ measurableSet_empCnt_pred (hmeas C hC.1) measurableSet_Iic) (by linarith) hghost
  have hpair := pairSwap_vc_bound P (n := n) (hvc.mono_left h𝒞'_sub) (hcount.mono h𝒞'_sub)
    (fun C hC ↦ hmeas C hC.1) (fun r ↦ 2 * A ≤ r) (fun r ↦ r ≤ A) measurableSet_Ici
    measurableSet_Iic (Real.exp_pos _).le (pairSwap_upper_bound_slice (n := n) hA)
  have hsub_ev : {x : Fin n → α | ∃ C ∈ 𝒞, P.real C ≤ h + eps ∧ 2 * (1 + lam) * (n : ℝ) * h ≤
      empCnt C x} ⊆ ⋃ C ∈ 𝒞', U C := fun x ⟨C, hC, hle, hcnt⟩ ↦
    Set.mem_biUnion ⟨hC, hle⟩ (show 2 * A ≤ empCnt C x from by
      simpa [A, show 2 * ((1 + lam) * (n : ℝ) * h) = 2 * (1 + lam) * (n : ℝ) * h by ring]
        using hcnt)
  have hE_sub : (⋃ C ∈ 𝒞', U C ×ˢ G C) ⊆ {p : (Fin n → α) × (Fin n → α) | ∃ C ∈ 𝒞',
      2 * A ≤ empCnt C p.1 ∧ empCnt C p.2 ≤ A} := fun p hp ↦ by
    obtain ⟨C, hC, h1, h2⟩ := Set.mem_iUnion₂.mp hp; exact ⟨C, hC, h1, h2⟩
  have hres := (mul_le_mul_of_nonneg_left (measureReal_mono hsub_ev (measure_ne_top _ _))
    (by linarith)).trans (hrect.trans ((measureReal_mono hE_sub (measure_ne_top _ _)).trans hpair))
  dsimp only [q, A] at hres; exact hres

private lemma q_zero_le_half {n : ℕ} {h lam : ℝ} (hh0 : 0 < h) (hlam0 : 0 < lam)
    (hcond : 1 ≤ lam ∨ Real.log 2 * (2 + 2 * lam / 3) ≤ (n : ℝ) * h * lam ^ 2) :
    (if 1 ≤ lam then (h + 0) / ((1 + lam) * h)
      else Real.exp (-((n : ℝ) * (lam * h - 0) ^ 2) /
        ((4 / 3 : ℝ) * (h + 0) + (2 / 3 : ℝ) * (1 + lam) * h))) ≤ 1 / 2 := by
  split_ifs with hlam1
  · rw [add_zero, show h / ((1 + lam) * h) = 1 / (1 + lam) by field_simp [hh0.ne']]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  · have hlog := hcond.resolve_left hlam1
    have halg : -((n : ℝ) * (lam * h - 0) ^ 2) /
          ((4 / 3 : ℝ) * (h + 0) + (2 / 3 : ℝ) * (1 + lam) * h) =
        -((n : ℝ) * h * lam ^ 2) / (2 + 2 * lam / 3) := by
      have hden : (2 + 2 * lam / 3 : ℝ) ≠ 0 := by positivity
      field_simp [hh0.ne', hden]; ring
    have hexp_le : -((n : ℝ) * h * lam ^ 2) / (2 + 2 * lam / 3) ≤ -Real.log 2 := by
      rw [neg_div, neg_le_neg_iff]; exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact (Real.exp_le_exp.mpr (halg ▸ hexp_le)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log two_pos]; norm_num)

/-- **Uniform upper relative VC deviation bound**: for any countable measurable VC class
$\mathcal{C}$ of VC dimension at most $v$, probability measure $P$, $n \ge 1$, $h \in (0, 1]$,
and $\lambda > 0$ satisfying either $\lambda \ge 1$ or
$(\log 2)(2 + 2\lambda / 3) \le n h \lambda^2$,
$P^{\otimes n}(\exists C \in \mathcal{C} : P(C) \le h \text{ and } \hat{P}_n(C) \ge 2(1+\lambda) h)
\le 2 (2n + 1)^v \exp(-(1 + \lambda) n h / 6)$. -/
theorem measureReal_exists_mem_empiricalCount_ge_of_hasVCDimLe
    {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {𝒞 : Set (Set α)} {v n : ℕ} (hvc : HasVCDimLe 𝒞 v)
    (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) (hn : 1 ≤ n)
    {h lam : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hlam0 : 0 < lam)
    (hcond : 1 ≤ lam ∨ Real.log 2 * (2 + 2 * lam / 3) ≤ (n : ℝ) * h * lam ^ 2) :
    let _ := Classical.propDecidable
    (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α | ∃ C ∈ 𝒞, P.real C ≤ h ∧
        2 * (1 + lam) * (n : ℝ) * h ≤
          ((Finset.univ.filter fun i : Fin n ↦ x i ∈ C).card : ℝ)} ≤
      2 * (2 * (n : ℝ) + 1) ^ v * Real.exp (-((1 + lam) * (n : ℝ) * h) / 6) := by
  classical
  have _ := hh1
  have hbd := empiricalCount_ge_eps_bound P hvc hcount hmeas hn hh0 hlam0 le_rfl (mul_pos hlam0 hh0)
  have hq : (if 1 ≤ lam then h / ((1 + lam) * h)
      else Real.exp (-((n : ℝ) * (lam * h - 0) ^ 2) /
        ((4 / 3 : ℝ) * h + (2 / 3 : ℝ) * (1 + lam) * h))) ≤ 1 / 2 := by
    simpa only [add_zero] using q_zero_le_half (n := n) hh0 hlam0 hcond
  simp only [add_zero] at hbd
  have hm1 := mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ 1 -
      (if 1 ≤ lam then h / ((1 + lam) * h)
      else Real.exp (-((n : ℝ) * (lam * h - 0) ^ 2) /
        ((4 / 3 : ℝ) * h + (2 / 3 : ℝ) * (1 + lam) * h))))
    (measureReal_nonneg (μ := Measure.pi fun _ : Fin n ↦ P)
      (s := {x : Fin n → α | ∃ C ∈ 𝒞, P.real C ≤ h ∧ 2 * (1 + lam) * (n : ℝ) * h ≤ empCnt C x}))
  change _ ≤ _ at hbd; linarith [hm1.trans hbd]

/-- Countable dense rational closed-ball subfamily on `EuclideanSpace ℝ (Fin d)`. -/
def rationalClosedBallFamily (d : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {B | ∃ c : Fin d → ℚ, ∃ r : {q : ℚ // 0 < q},
    B = Metric.closedBall (WithLp.toLp 2 fun i ↦ (c i : ℝ)) (r.val : ℝ)}

/-- Definitional unfolding of `ProbabilityTheory.rationalClosedBallFamily`. -/
lemma rationalClosedBallFamily_def (d : ℕ) :
    rationalClosedBallFamily d =
      {B | ∃ c : Fin d → ℚ, ∃ r : {q : ℚ // 0 < q},
        B = Metric.closedBall (WithLp.toLp 2 fun i ↦ (c i : ℝ)) (r.val : ℝ)} := rfl

/-- `ProbabilityTheory.rationalClosedBallFamily d` is countable. -/
theorem countable_rationalClosedBallFamily (d : ℕ) : (rationalClosedBallFamily d).Countable := by
  rw [show rationalClosedBallFamily d = Set.range fun p : (Fin d → ℚ) × {q : ℚ // 0 < q} ↦
      Metric.closedBall (WithLp.toLp 2 fun i ↦ (p.1 i : ℝ)) (p.2.val : ℝ) from by
    ext B; simp only [rationalClosedBallFamily_def, Set.mem_ofPred_eq, Set.mem_range, Prod.exists]
    exact ⟨fun ⟨c, r, h⟩ ↦ ⟨c, r, h.symm⟩, fun ⟨c, r, h⟩ ↦ ⟨c, r, h.symm⟩⟩]
  exact Set.countable_range _

/-- `ProbabilityTheory.rationalClosedBallFamily d` is a subfamily of `closedBallFamily`. -/
theorem rationalClosedBallFamily_subset_closedBallFamily (d : ℕ) :
    rationalClosedBallFamily d ⊆ closedBallFamily (EuclideanSpace ℝ (Fin d)) := by
  rintro B ⟨c, r, rfl⟩; exact closedBall_mem_closedBallFamily _ (Rat.cast_pos.mpr r.property)

private lemma exists_rationalClosedBall_seq_approx {d n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ B : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      (∀ m, B m ∈ rationalClosedBallFamily d) ∧ (∀ m, Metric.closedBall c r ⊆ B m) ∧
      Tendsto (fun m ↦ P.real (B m)) atTop (𝓝 (P.real (Metric.closedBall c r))) ∧
      (∀ᶠ m in atTop, ∀ i : Fin n, x i ∈ B m ↔ x i ∈ Metric.closedBall c r) := by
  classical
  have hrat : ∀ m : ℕ, ∃ (cm : EuclideanSpace ℝ (Fin d)) (rm : ℝ),
      Metric.closedBall cm rm ∈ rationalClosedBallFamily d ∧ dist c cm < 1 / (2 * ((m : ℝ) + 1)) ∧
      r + dist c cm < rm ∧ rm < r + 1 / ((m : ℝ) + 1) := fun m ↦ by
    have hδ : (0 : ℝ) < 1 / (2 * ((d : ℝ) + 1) * ((m : ℝ) + 1)) := by positivity
    have hq_i : ∀ i : Fin d, ∃ q : ℚ, |c i - (q : ℝ)| <
        1 / (2 * ((d : ℝ) + 1) * ((m : ℝ) + 1)) := fun i ↦ by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (c i) hδ)
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hq_i
    let cm : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (q i : ℝ)
    have hdist_lt : dist c cm < 1 / (2 * ((m : ℝ) + 1)) := by
      refine (sq_lt_sq₀ dist_nonneg (by positivity)).mp ?_; rw [EuclideanSpace.dist_sq_eq]
      have hsum_le : ∑ i : Fin d, dist (c i) (cm i) ^ 2 ≤
          (d : ℝ) * (1 / (2 * ((d : ℝ) + 1) * ((m : ℝ) + 1))) ^ 2 := by
        calc ∑ i : Fin d, dist (c i) (cm i) ^ 2
            ≤ ∑ _ : Fin d, (1 / (2 * ((d : ℝ) + 1) * ((m : ℝ) + 1))) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [Real.dist_eq]; exact pow_le_pow_left₀ (abs_nonneg _) (hq i).le 2
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine hsum_le.trans_lt ?_
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      have hd_lt : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
      rw [show (d : ℝ) * (1 / (2 * ((d : ℝ) + 1) * ((m : ℝ) + 1))) ^ 2 =
        ((d : ℝ) / ((d : ℝ) + 1) ^ 2) * (1 / (2 * ((m : ℝ) + 1))) ^ 2 by
          field_simp [hd1.ne', hm1.ne']]
      exact (mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr hd_lt)
        (by positivity)).trans_eq (one_mul _)
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    obtain ⟨rq, hrq1, hrq2⟩ := exists_rat_btwn (by
      linarith [show 1 / (2 * ((m : ℝ) + 1)) < 1 / ((m : ℝ) + 1) by
        rw [div_lt_div_iff₀ (by positivity) hm1]; linarith] :
      r + dist c cm < r + 1 / ((m : ℝ) + 1))
    exact ⟨cm, (rq : ℝ), ⟨q, ⟨rq, Rat.cast_pos.mp (by
      linarith [hr, dist_nonneg (x := c) (y := cm), hrq1] : (0 : ℝ) < (rq : ℝ))⟩, rfl⟩,
      hdist_lt, hrq1, hrq2⟩
  choose cm rm hB_mem hdist_lt hrm_gt hrm_lt using hrat
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun m ↦ Metric.closedBall (cm m) (rm m)
  have hmem_ev : ∀ y : EuclideanSpace ℝ (Fin d),
      ∀ᶠ m in atTop, y ∈ B m ↔ y ∈ Metric.closedBall c r := fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall c r
    · exact Eventually.of_forall fun m ↦ ⟨fun _ ↦ hy, fun _ ↦ Metric.mem_closedBall.mpr
        ((dist_triangle y c (cm m)).trans ((add_le_add (Metric.mem_closedBall.mp hy) le_rfl).trans
          (hrm_gt m).le))⟩
    · rw [Metric.mem_closedBall, not_le] at hy
      obtain ⟨M, hM⟩ :=
        exists_nat_one_div_lt (mul_pos (by norm_num : (0 : ℝ) < 2 / 3) (sub_pos.mpr hy))
      refine eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
      have hinv : 1 / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      have hstep : 3 / 2 * (1 / ((m : ℝ) + 1)) < dist y c - r := by linarith
      have hhalf : 1 / (2 * ((m : ℝ) + 1)) = (1 / 2) * (1 / ((m : ℝ) + 1)) := by field_simp
      have hnot : y ∉ B m := by
        rw [Metric.mem_closedBall, not_le]; have htri := dist_triangle y (cm m) c
        rw [dist_comm (cm m) c] at htri; linarith [hdist_lt m, hrm_lt m, hstep, htri, hhalf]
      rw [iff_false_right (by rw [Metric.mem_closedBall, not_le]; exact hy)]; exact hnot
  refine ⟨B, hB_mem, fun m y hy ↦ Metric.mem_closedBall.mpr
      ((dist_triangle y c (cm m)).trans ((add_le_add (Metric.mem_closedBall.mp hy) le_rfl).trans
        (hrm_gt m).le)), ?_, eventually_all.mpr fun i ↦ hmem_ev (x i)⟩
  rw [show (fun m ↦ P.real (B m)) = fun m ↦ ∫ y, (B m).indicator (fun _ ↦ (1 : ℝ)) y ∂P from
    funext fun m ↦ (integral_indicator_one (measurableSet_of_mem_closedBallFamily
      (rationalClosedBallFamily_subset_closedBallFamily d (hB_mem m)))).symm,
    (integral_indicator_one Metric.isClosed_closedBall.measurableSet).symm]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun m ↦ (measurable_one.indicator (measurableSet_of_mem_closedBallFamily
      (rationalClosedBallFamily_subset_closedBallFamily d (hB_mem m)))).aestronglyMeasurable)
    (integrable_const 1)
    (fun m ↦ ae_of_all _ fun y ↦ by by_cases hym : y ∈ B m <;> simp [Set.indicator, hym])
    (ae_of_all _ fun y ↦ tendsto_const_nhds.congr' ((hmem_ev y).mono fun m hm ↦ by
      simp only [Set.indicator_apply, hm, Pi.one_apply]))

/-- **Uniform lower relative VC deviation bound for Euclidean closed balls**:
for any probability measure $P$ on $\mathbb{R}^d$, $n \ge 1$, $h \in (0, 1]$, and
$\lambda \in (0, 1)$ with $8 \log 2 \le n h \lambda^2$,
$P^{\otimes n}(\exists B \in \mathcal{B}(\mathbb{R}^d) : P(B) \ge h \text{ and }
\hat{P}_n(B) < \frac{1-\lambda}{2} h) \le 2 (2n + 1)^{d+1} \exp(-n h \lambda^2 / 32)$. -/
theorem measureReal_exists_closedBall_empiricalCount_lt
    {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    (hn : 1 ≤ n) {h lam : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hcond : 8 * Real.log 2 ≤ (n : ℝ) * h * lam ^ 2) :
    let _ := Classical.propDecidable
    (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → EuclideanSpace ℝ (Fin d) |
        ∃ B ∈ closedBallFamily (EuclideanSpace ℝ (Fin d)), h ≤ P.real B ∧
          ((Finset.univ.filter fun i : Fin n ↦ x i ∈ B).card : ℝ) <
            (1 - lam) / 2 * (n : ℝ) * h} ≤
      2 * (2 * (n : ℝ) + 1) ^ (d + 1) * Real.exp (-((n : ℝ) * h * lam ^ 2) / 32) := by
  classical
  have hsub : {x : Fin n → EuclideanSpace ℝ (Fin d) |
      ∃ B ∈ closedBallFamily (EuclideanSpace ℝ (Fin d)), h ≤ P.real B ∧
        empCnt B x < (1 - lam) / 2 * (n : ℝ) * h} ⊆
      {x : Fin n → EuclideanSpace ℝ (Fin d) | ∃ B ∈ rationalClosedBallFamily d, h ≤ P.real B ∧
        empCnt B x < (1 - lam) / 2 * (n : ℝ) * h} := by
    rintro x ⟨B, hB, hPB, hcnt⟩; obtain ⟨c, r, hr, rfl⟩ := mem_closedBallFamily_iff.mp hB
    obtain ⟨Bm, hBm_mem, hBm_sup, _, hev⟩ := exists_rationalClosedBall_seq_approx P c hr x
    obtain ⟨m, hm⟩ := hev.exists
    refine ⟨Bm m, hBm_mem m, hPB.trans (measureReal_mono (hBm_sup m)), ?_⟩
    dsimp only [empCnt] at hcnt ⊢
    convert hcnt using 2; exact congrArg Finset.card (by ext i; simp [hm i])
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_exists_mem_empiricalCount_lt_of_hasVCDimLe P
      ((hasVCDimLe_closedBallFamily_euclideanSpace d).mono_left
        (rationalClosedBallFamily_subset_closedBallFamily d))
      (countable_rationalClosedBallFamily d)
      (fun B hB ↦ measurableSet_of_mem_closedBallFamily
        (rationalClosedBallFamily_subset_closedBallFamily d hB))
      hn hh0 hh1 hlam0 hlam1 hcond)

/-- **Uniform upper relative VC deviation bound for Euclidean closed balls**:
for any probability measure $P$ on $\mathbb{R}^d$, $n \ge 1$, $h \in (0, 1]$, and
$\lambda > 0$ satisfying $\lambda \ge 1$ or $(\log 2)(2 + 2\lambda/3) \le n h \lambda^2$,
$P^{\otimes n}(\exists B \in \mathcal{B}(\mathbb{R}^d) : P(B) \le h \text{ and }
\hat{P}_n(B) \ge 2(1+\lambda) h) \le 2 (2n + 1)^{d+1} \exp(-(1 + \lambda) n h / 6)$. -/
theorem measureReal_exists_closedBall_empiricalCount_ge
    {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    (hn : 1 ≤ n) {h lam : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hlam0 : 0 < lam)
    (hcond : 1 ≤ lam ∨ Real.log 2 * (2 + 2 * lam / 3) ≤ (n : ℝ) * h * lam ^ 2) :
    let _ := Classical.propDecidable
    (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → EuclideanSpace ℝ (Fin d) |
        ∃ B ∈ closedBallFamily (EuclideanSpace ℝ (Fin d)), P.real B ≤ h ∧
          2 * (1 + lam) * (n : ℝ) * h ≤
            ((Finset.univ.filter fun i : Fin n ↦ x i ∈ B).card : ℝ)} ≤
      2 * (2 * (n : ℝ) + 1) ^ (d + 1) * Real.exp (-((1 + lam) * (n : ℝ) * h) / 6) := by
  classical
  rcases hh1.eq_or_lt with rfl | _
  · refine (measureReal_mono (s₂ := ∅) (fun x hx ↦ by
      obtain ⟨B, _, _, hle⟩ := hx
      have hcard : empCnt B x ≤ n := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
      have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); nlinarith)
      (measure_ne_top _ _)).trans (by rw [measureReal_empty]; positivity)
  let πP := Measure.pi fun _ : Fin n ↦ P
  let Ev := {x : Fin n → EuclideanSpace ℝ (Fin d) | ∃ B ∈ closedBallFamily
    (EuclideanSpace ℝ (Fin d)), P.real B ≤ h ∧ 2 * (1 + lam) * (n : ℝ) * h ≤ empCnt B x}
  let ε : ℕ → ℝ := fun m ↦ (lam * h / 2) / ((m : ℝ) + 1)
  have hε_pos : ∀ m, 0 < ε m := fun m ↦ by dsimp only [ε]; positivity
  have hε_lt : ∀ m, ε m < lam * h := fun m ↦ by
    have : (lam * h / 2) / ((m : ℝ) + 1) ≤ lam * h / 2 :=
      div_le_self (by positivity) (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
    linarith [mul_pos hlam0 hh0]
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_div_atTop _
  let q : ℕ → ℝ := fun m ↦ if 1 ≤ lam then (h + ε m) / ((1 + lam) * h) else Real.exp (-((n : ℝ) *
    (lam * h - ε m) ^ 2) / ((4 / 3 : ℝ) * (h + ε m) + (2 / 3 : ℝ) * (1 + lam) * h))
  have hq_ev : ∀ m : ℕ, (1 - q m) * πP.real Ev ≤
      (2 * (n : ℝ) + 1) ^ (d + 1) * Real.exp (-((1 + lam) * (n : ℝ) * h) / 6) := fun m ↦ by
    have hsub : Ev ⊆ {x | ∃ B ∈ rationalClosedBallFamily d, P.real B ≤ h + ε m ∧
        2 * (1 + lam) * (n : ℝ) * h ≤ empCnt B x} := by
      rintro x ⟨B, hB, hPB, hcnt⟩; obtain ⟨c, r, hr, rfl⟩ := mem_closedBallFamily_iff.mp hB
      obtain ⟨Bm, hBm_mem, _, hBm_tend, hev_i⟩ := exists_rationalClosedBall_seq_approx P c hr x
      obtain ⟨k, hk_p, hk_i⟩ := ((hBm_tend.eventually (gt_mem_nhds
        (by linarith [hε_pos m, hPB] : P.real (Metric.closedBall c r) < h + ε m))).and hev_i).exists
      refine ⟨Bm k, hBm_mem k, hk_p.le, ?_⟩
      dsimp only [empCnt] at hcnt ⊢
      convert hcnt using 2; exact congrArg Finset.card (by ext i; simp [hk_i i])
    have hbd := empiricalCount_ge_eps_bound P ((hasVCDimLe_closedBallFamily_euclideanSpace
      d).mono_left (rationalClosedBallFamily_subset_closedBallFamily d))
      (countable_rationalClosedBallFamily d) (fun B hB ↦ measurableSet_of_mem_closedBallFamily
        (rationalClosedBallFamily_subset_closedBallFamily d hB))
      hn hh0 hlam0 (hε_pos m).le (hε_lt m)
    have hq_lt : q m < 1 := by
      dsimp only [q]; split_ifs
      · rw [div_lt_one (by positivity)]; linarith [hε_lt m]
      · rw [Real.exp_lt_one_iff, div_neg_iff]; right
        have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        exact ⟨by nlinarith [sq_pos_of_pos (sub_pos.mpr (hε_lt m))], by positivity⟩
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _))
      (by linarith)).trans hbd
  let q₀ : ℝ := if 1 ≤ lam then (h + 0) / ((1 + lam) * h) else Real.exp (-((n : ℝ) *
    (lam * h - 0) ^ 2) / ((4 / 3 : ℝ) * (h + 0) + (2 / 3 : ℝ) * (1 + lam) * h))
  have hq_tend : Tendsto q atTop (𝓝 q₀) := by
    by_cases hlam1 : 1 ≤ lam
    · rw [show q = fun m ↦ (h + ε m) / ((1 + lam) * h) from funext fun m ↦ ite_eq_left hlam1,
        show q₀ = (h + 0) / ((1 + lam) * h) from ite_eq_left hlam1]
      exact (tendsto_const_nhds.add hε_tend).div_const _
    · rw [show q = fun m ↦ Real.exp (-((n : ℝ) * (lam * h - ε m) ^ 2) /
            ((4 / 3 : ℝ) * (h + ε m) + (2 / 3 : ℝ) * (1 + lam) * h)) from
          funext fun m ↦ ite_eq_right hlam1,
        show q₀ = Real.exp (-((n : ℝ) * (lam * h - 0) ^ 2) /
            ((4 / 3 : ℝ) * (h + 0) + (2 / 3 : ℝ) * (1 + lam) * h)) from ite_eq_right hlam1]
      exact Real.continuous_exp.continuousAt.tendsto.comp (Tendsto.div
        (((tendsto_const_nhds.sub hε_tend).pow 2).const_mul (n : ℝ) |>.neg)
        (((tendsto_const_nhds.add hε_tend).const_mul (4 / 3 : ℝ)).add tendsto_const_nhds)
        (by positivity))
  have hlim_le := le_of_tendsto ((tendsto_const_nhds.sub hq_tend).mul_const _)
    (Eventually.of_forall hq_ev)
  have hq₀_le : q₀ ≤ 1 / 2 := q_zero_le_half hh0 hlam0 hcond
  linarith [mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ 1 - q₀)
    (measureReal_nonneg (μ := πP) (s := Ev))]

end VCRelativeDeviation

end ProbabilityTheory
