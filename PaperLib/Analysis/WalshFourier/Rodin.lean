module

public import PaperLib.Analysis.WalshFourier.StrongCesaro

import Mathlib.MeasureTheory.Function.Floor

/-!
# Rodin's Weak-Type $(1, 1)$ Inequality for Strong Cesàro Means of Walsh–Fourier Series

This module proves Rodin's weak-type `(1, 1)` inequality
(`MeasureTheory.mul_volume_walshStrongCesaroMaximal_gt_le`) for the strong Cesàro maximal
operator `PaperLib.Analysis.WalshFourier.walshStrongCesaroMaximal` of Walsh–Fourier series on
`[0, 1)` under standard Lean axioms, completing the bad-part Calderón–Zygmund dyadic-XOR pairing
estimate on top of `PaperLib.Analysis.WalshFourier.StrongCesaro`.

## Main declarations

* `MeasureTheory.mul_volume_walshStrongCesaroMaximal_gt_le`: Rodin's weak-type `(1, 1)` inequality
  `ENNReal.ofReal t * volume {x ∈ Set.Ico 0 1 | ENNReal.ofReal t < walshStrongCesaroMaximal f x} ≤
  ENNReal.ofReal 1024 * ∫⁻ y in Set.Ico 0 1, ‖f y‖ₑ`.
* `MeasureTheory.walshStrongCesaroMaximal_walshFun_zero_eq_one`,
  `MeasureTheory.walshStrongCesaroMaximal_walshFun_zero_le_one`: concrete witnesses on `w_0 = 1`.

## References

* Ushangi Goginava, *de la Vallée Poussin Means of Walsh-Fourier Expansions*, arXiv:2605.05135
  (2026) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open PaperLib.MeasureTheory PaperLib.Analysis.WalshFourier
open scoped BigOperators ENNReal

namespace MeasureTheory

section BadPartPairing

private noncomputable def badPairingSeries (f : ℝ → ℝ) (t₀ : ℝ) (x : ℝ) : ℝ≥0∞ := by
  classical
  exact ∑' (ℓ : ℕ) (j : ℕ) (a : Bool) (c : Bool) (q : unitCZCubes f t₀),
    if j ≤ ℓ ∧ unitCZInterval q.val ⊆ dyadicBlock ℓ x then
      ((2 : ℝ≥0∞) ^ (j + ℓ)) *
        (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ) *
        (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val,
          ‖unitCZBadSum f t₀ y‖ₑ)
    else 0

private lemma measurable_badPairingSeries (f : ℝ → ℝ) (t₀ : ℝ) :
    Measurable (badPairingSeries f t₀) := by
  classical
  have : Countable (unitCZCubes f t₀) := (Set.to_countable _).to_subtype
  change Measurable fun x ↦
    ∑' (ℓ : ℕ) (j : ℕ) (a : Bool) (c : Bool) (q : unitCZCubes f t₀),
      if j ≤ ℓ ∧ unitCZInterval q.val ⊆ dyadicBlock ℓ x then
        ((2 : ℝ≥0∞) ^ (j + ℓ)) *
          (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ) *
          (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val,
            ‖unitCZBadSum f t₀ y‖ₑ)
      else 0
  refine Measurable.tsum fun ℓ ↦ Measurable.tsum fun j ↦
    Measurable.tsum fun a ↦ Measurable.tsum fun c ↦ Measurable.tsum fun q ↦ ?_
  let F : ℕ → ℝ≥0∞ := fun k ↦
    if j ≤ ℓ ∧ unitCZInterval q.val ⊆ dyadicIco ℓ k then
      ((2 : ℝ≥0∞) ^ (j + ℓ)) * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ) *
        (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBadSum f t₀ y‖ₑ)
    else 0
  have hcomp :
      (fun x ↦ if j ≤ ℓ ∧ unitCZInterval q.val ⊆ dyadicBlock ℓ x then
          ((2 : ℝ≥0∞) ^ (j + ℓ)) * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ) *
            (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBadSum f t₀ y‖ₑ)
        else 0) = F ∘ fun x : ℝ ↦ ⌊(2 : ℝ) ^ ℓ * x⌋₊ := by
    ext x; dsimp only [Function.comp_apply, F]; rw [dyadicBlock_def]
  rw [hcomp]
  exact (Measurable.of_discrete (f := F)).comp
    ((measurable_const.mul measurable_id).nat_floor)

private lemma inv_two_pow_sum_sq_unitCZBadSum_le_badPairingSeries {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    {t₀ : ℝ} (ht₀ : ∫ x in Set.Ico (0 : ℝ) 1, |f x| < t₀)
    (m : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hx_not : x ∉ ⋃ q ∈ unitCZCubes f t₀, unitCZInterval q) :
    ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹ *
        ∑ k ∈ Finset.range (2 ^ m), walshFunPartialSum (unitCZBadSum f t₀) k x ^ 2) ≤
      2 * badPairingSeries f t₀ x := by
  classical
  have : Countable (unitCZCubes f t₀) := (Set.to_countable _).to_subtype
  have htrunc_eq :
      ∑ k ∈ Finset.range (2 ^ m), walshFunPartialSum (unitCZBadSum f t₀) k x ^ 2 =
        ∑ k ∈ Finset.range (2 ^ m), walshFunPartialSum (unitCZBadTrunc f t₀ m) k x ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [walshFunPartialSum_unitCZBadSum_eq_trunc hf ht₀ m k (Finset.mem_range.1 hk).le x]
  have htrunc_int_univ : Integrable (unitCZBadTrunc f t₀ m) volume := by
    rw [show unitCZBadTrunc f t₀ m =
      fun y ↦ ∑ q ∈ unitCZBadCubesLt f t₀ m, unitCZBad f q y from
        funext (unitCZBadTrunc_def f t₀ m)]
    exact integrable_finsetSum _ fun q _ ↦ integrable_unitCZBad hf q
  have htrunc_int : IntegrableOn (unitCZBadTrunc f t₀ m) (Set.Ico (0 : ℝ) 1) volume :=
    htrunc_int_univ.integrableOn
  have hpair := inv_two_pow_sum_sq_walshFunPartialSum_le_pairing htrunc_int m hx
  have hinner_q : ∀ ℓ ∈ Finset.range m, ∀ j ∈ Finset.range (ℓ + 1), ∀ a c : Bool,
      ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ k / 2 ^ (m - ℓ) = ⌊(2 : ℝ) ^ ℓ * x⌋₊),
        (∫ z in dyadicInterval1D (m : ℤ) (k : ℤ), |unitCZBadTrunc f t₀ m z|) *
          (∫ y in walshPairingMap j ℓ a c ⁻¹' dyadicInterval1D (m : ℤ) (k : ℤ),
            |unitCZBadTrunc f t₀ m y|) ≤
      ∑ q ∈ (unitCZBadCubesLt f t₀ m).filter (fun q ↦ unitCZInterval q ⊆ dyadicBlock ℓ x),
        (∫ z in unitCZInterval q, |unitCZBad f q z|) *
          (∫ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q, |unitCZBadSum f t₀ y|) := by
    intro ℓ hℓ j _ a c
    have hℓm : ℓ < m := Finset.mem_range.1 hℓ
    let K_flt := (Finset.range (2 ^ m)).filter (fun k ↦ k / 2 ^ (m - ℓ) = ⌊(2 : ℝ) ^ ℓ * x⌋₊)
    let Q_x := (unitCZBadCubesLt f t₀ m).filter (fun q ↦ unitCZInterval q ⊆ dyadicBlock ℓ x)
    let term : ℕ → ℝ := fun k ↦
      (∫ z in dyadicInterval1D (m : ℤ) (k : ℤ), |unitCZBadTrunc f t₀ m z|) *
        (∫ y in walshPairingMap j ℓ a c ⁻¹' dyadicInterval1D (m : ℤ) (k : ℤ),
          |unitCZBadTrunc f t₀ m y|)
    let K_act := K_flt.filter (fun k : ℕ ↦
      0 < ∫ z in dyadicInterval1D (m : ℤ) (k : ℤ), |unitCZBadTrunc f t₀ m z|)
    have hact_eq : ∑ k ∈ K_flt, term k = ∑ k ∈ K_act, term k := by
      rw [← Finset.sum_filter_add_sum_filter_not K_flt (fun k : ℕ ↦
        0 < ∫ z in dyadicInterval1D (m : ℤ) (k : ℤ), |unitCZBadTrunc f t₀ m z|)]
      have hzero : ∑ k ∈ K_flt.filter (fun k : ℕ ↦
          ¬ 0 < ∫ z in dyadicInterval1D (m : ℤ) (k : ℤ), |unitCZBadTrunc f t₀ m z|),
          term k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have heq0 :
              ∫ z in dyadicInterval1D (m : ℤ) (k : ℤ), |unitCZBadTrunc f t₀ m z| = 0 :=
            le_antisymm (not_lt.1 (Finset.mem_filter.1 hk).2)
              (setIntegral_nonneg (measurableSet_dyadicInterval1D _ _) fun _ _ ↦ abs_nonneg _)
          dsimp only [term]; rw [heq0, zero_mul]
      rw [hzero, add_zero]
    let K_q : ℤ × (Fin 1 → ℤ) → Finset ℕ := fun q ↦
      K_act.filter (fun k : ℕ ↦ dyadicInterval1D (m : ℤ) (k : ℤ) ⊆ unitCZInterval q)
    have hK_eq : K_act = Q_x.biUnion K_q := by
      ext k
      rw [Finset.mem_biUnion]
      constructor
      · intro hk
        have hk1 := Finset.mem_filter.1 hk
        have hk_mem := Finset.mem_filter.1 hk1.1
        have hsub_blk : dyadicInterval1D (m : ℤ) (k : ℤ) ⊆ dyadicBlock ℓ x :=
          (mem_filter_dyadicBlock_iff hℓm.le (Finset.mem_range.1 hk_mem.1) hx).1 hk_mem.2
        obtain ⟨q, ⟨hq_lt, hsub_q⟩, _⟩ :=
          exists_unique_unitCZBadCubesLt_of_integral_pos hf ht₀ hk1.2
        have hq_blk := (dyadicInterval1D_subset_dyadicBlock_of_notMem hx hx_not
          (mem_unitCZBadCubesLt_sub hq_lt).1 hsub_blk hsub_q).2
        exact ⟨q, Finset.mem_filter.2 ⟨hq_lt, hq_blk⟩, Finset.mem_filter.2 ⟨hk, hsub_q⟩⟩
      · rintro ⟨_, _, hk_act⟩
        exact (Finset.mem_filter.1 hk_act).1
    have hK_disj : (Q_x : Set (ℤ × (Fin 1 → ℤ))).PairwiseDisjoint K_q := by
      intro q₁ hq₁ q₂ hq₂ hne
      change Disjoint (K_q q₁) (K_q q₂)
      rw [Finset.disjoint_left]; intro k hk₁ hk₂
      have hz_mem : (k : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) ∈ dyadicInterval1D (m : ℤ) (k : ℤ) := by
        rw [mem_dyadicInterval1D]
        exact ⟨le_rfl, mul_lt_mul_of_pos_right (lt_add_one _) (zpow_pos two_pos _)⟩
      exact Set.disjoint_left.1 (pairwiseDisjoint_unitCZInterval hf ht₀
        (mem_unitCZBadCubesLt_sub (Finset.mem_filter.1 hq₁).1).1
        (mem_unitCZBadCubesLt_sub (Finset.mem_filter.1 hq₂).1).1 hne)
        ((Finset.mem_filter.1 hk₁).2 hz_mem) ((Finset.mem_filter.1 hk₂).2 hz_mem)
    rw [hact_eq, hK_eq, Finset.sum_biUnion hK_disj]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq_lt := (Finset.mem_filter.1 hq).1
    have hq_c := (mem_unitCZBadCubesLt_sub hq_lt).1
    have hterm_q : ∀ k ∈ K_q q, term k ≤
        (∫ z in dyadicInterval1D (m : ℤ) (k : ℤ), |unitCZBad f q z|) *
          (∫ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q, |unitCZBadSum f t₀ y|) := by
      intro k hk
      have hk_sub_q := (Finset.mem_filter.1 hk).2
      have hLHS_eq : ∫ z in dyadicInterval1D (m : ℤ) (k : ℤ), |unitCZBadTrunc f t₀ m z| =
          ∫ z in dyadicInterval1D (m : ℤ) (k : ℤ), |unitCZBad f q z| := by
        refine setIntegral_congr_fun (measurableSet_dyadicInterval1D _ _) fun z hz ↦ ?_
        congr 1; rw [unitCZBadTrunc_def]
        refine Finset.sum_eq_single q (fun q' hq' hne ↦ ?_) (fun h ↦ absurd hq_lt h)
        exact unitCZBad_eq_zero_of_notMem hf ht₀ (mem_unitCZBadCubesLt_sub hq').1
          (Set.disjoint_left.1 (pairwiseDisjoint_unitCZInterval hf ht₀ hq_c
            (mem_unitCZBadCubesLt_sub hq').1 hne.symm) (hk_sub_q hz))
      have htrunc_abs_int : Integrable (fun y ↦ |unitCZBadTrunc f t₀ m y|) volume := by
        simpa [Real.norm_eq_abs] using htrunc_int_univ.norm
      have hbadsum_abs_int : Integrable (fun y ↦ |unitCZBadSum f t₀ y|) volume := by
        simpa [Real.norm_eq_abs] using (integrable_unitCZBadSum hf t₀).norm
      have hRHS_le :
          ∫ y in walshPairingMap j ℓ a c ⁻¹' dyadicInterval1D (m : ℤ) (k : ℤ),
            |unitCZBadTrunc f t₀ m y| ≤
          ∫ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q, |unitCZBadSum f t₀ y| :=
        (setIntegral_mono_on htrunc_abs_int.integrableOn hbadsum_abs_int.integrableOn
          ((measurable_walshPairingMap j ℓ a c) (measurableSet_dyadicInterval1D _ _))
          fun y _ ↦ abs_unitCZBadTrunc_le_abs_unitCZBadSum f t₀ m y).trans
          (setIntegral_mono_set hbadsum_abs_int.integrableOn
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall (Set.preimage_mono hk_sub_q)))
      dsimp only [term]; rw [hLHS_eq]
      exact mul_le_mul_of_nonneg_left hRHS_le
        (setIntegral_nonneg (measurableSet_dyadicInterval1D _ _) fun _ _ ↦ abs_nonneg _)
    calc ∑ k ∈ K_q q, term k
        ≤ (∑ k ∈ K_q q, ∫ z in dyadicInterval1D (m : ℤ) (k : ℤ), |unitCZBad f q z|) *
            (∫ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q, |unitCZBadSum f t₀ y|) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm_q
      _ ≤ (∫ z in unitCZInterval q, |unitCZBad f q z|) *
            (∫ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q, |unitCZBadSum f t₀ y|) := by
          refine mul_le_mul_of_nonneg_right ?_ (setIntegral_nonneg
            ((measurable_walshPairingMap j ℓ a c) (measurableSet_unitCZInterval q))
            fun _ _ ↦ abs_nonneg _)
          have hdisj_k : (K_q q : Set ℕ).PairwiseDisjoint
              fun k ↦ dyadicInterval1D (m : ℤ) (k : ℤ) :=
            fun _ _ _ _ hne ↦
              disjoint_dyadicInterval1D_of_ne ((Nat.cast_injective (R := ℤ)).ne hne)
          have hbad_abs_int : Integrable (fun z ↦ |unitCZBad f q z|) volume := by
            simpa [Real.norm_eq_abs] using (integrable_unitCZBad hf q).norm
          rw [← integral_biUnion_finset (K_q q) (fun _ _ ↦ measurableSet_dyadicInterval1D _ _)
            hdisj_k (fun _ _ ↦ hbad_abs_int.integrableOn)]
          exact setIntegral_mono_set hbad_abs_int.integrableOn
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall (Set.iUnion₂_subset fun k hk ↦ (Finset.mem_filter.1 hk).2))
  have hreal_bound :
      ((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ Finset.range (2 ^ m), walshFunPartialSum (unitCZBadSum f t₀) k x ^ 2 ≤
        2 * ∑ ℓ ∈ Finset.range m, ∑ j ∈ Finset.range (ℓ + 1), ∑ a : Bool, ∑ c : Bool,
          (2 : ℝ) ^ (j + ℓ) *
            ∑ q ∈ (unitCZBadCubesLt f t₀ m).filter (fun q ↦ unitCZInterval q ⊆ dyadicBlock ℓ x),
              (∫ z in unitCZInterval q, |unitCZBad f q z|) *
                (∫ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q, |unitCZBadSum f t₀ y|) := by
    rw [htrunc_eq]
    exact hpair.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ hℓ ↦
      Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦
        mul_le_mul_of_nonneg_left (hinner_q ℓ hℓ j hj a c) (by positivity)) zero_le_two)
  have hofReal := ENNReal.ofReal_le_ofReal hreal_bound
  have hterm_nn : ∀ (ℓ j : ℕ) (a c : Bool) (q : ℤ × (Fin 1 → ℤ)),
      0 ≤ (∫ z in unitCZInterval q, |unitCZBad f q z|) *
        (∫ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q, |unitCZBadSum f t₀ y|) :=
    fun ℓ j a c q ↦ mul_nonneg
      (setIntegral_nonneg (measurableSet_unitCZInterval q) fun _ _ ↦ abs_nonneg _)
      (setIntegral_nonneg ((measurable_walshPairingMap j ℓ a c)
        (measurableSet_unitCZInterval q)) fun _ _ ↦ abs_nonneg _)
  have hRHS_eq :
      ENNReal.ofReal (2 * ∑ ℓ ∈ Finset.range m, ∑ j ∈ Finset.range (ℓ + 1),
          ∑ a : Bool, ∑ c : Bool, (2 : ℝ) ^ (j + ℓ) *
            ∑ q ∈ (unitCZBadCubesLt f t₀ m).filter (fun q ↦ unitCZInterval q ⊆ dyadicBlock ℓ x),
              (∫ z in unitCZInterval q, |unitCZBad f q z|) *
                (∫ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q, |unitCZBadSum f t₀ y|)) =
        2 * ∑ ℓ ∈ Finset.range m, ∑ j ∈ Finset.range (ℓ + 1), ∑ a : Bool, ∑ c : Bool,
          ((2 : ℝ≥0∞) ^ (j + ℓ)) *
            ∑ q ∈ (unitCZBadCubesLt f t₀ m).filter (fun q ↦ unitCZInterval q ⊆ dyadicBlock ℓ x),
              (∫⁻ z in unitCZInterval q, ‖unitCZBad f q z‖ₑ) *
                (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q, ‖unitCZBadSum f t₀ y‖ₑ) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_sum_of_nonneg fun ℓ _ ↦ Finset.sum_nonneg fun j _ ↦
        Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun c _ ↦
          mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ ↦ hterm_nn ℓ j a c q)]
    congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Finset.sum_nonneg fun a _ ↦
      Finset.sum_nonneg fun c _ ↦
        mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ ↦ hterm_nn ℓ j a c q)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ Finset.sum_nonneg fun c _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ ↦ hterm_nn ℓ j a c q)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun c _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ ↦ hterm_nn ℓ j a c q)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_sum_of_nonneg fun q _ ↦ hterm_nn ℓ j a c q]
    congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hz_eq : ENNReal.ofReal (∫ z in unitCZInterval q, |unitCZBad f q z|) =
        ∫⁻ z in unitCZInterval q, ‖unitCZBad f q z‖ₑ := by
      simp_rw [← Real.norm_eq_abs]
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_unitCZBad hf q).norm.integrableOn
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      simp_rw [ofReal_norm]
    have hy_eq : ENNReal.ofReal
          (∫ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q, |unitCZBadSum f t₀ y|) =
        ∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q, ‖unitCZBadSum f t₀ y‖ₑ := by
      simp_rw [← Real.norm_eq_abs]
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_unitCZBadSum hf t₀).norm.integrableOn
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      simp_rw [ofReal_norm]
    rw [ENNReal.ofReal_mul (setIntegral_nonneg (measurableSet_unitCZInterval q)
      fun _ _ ↦ abs_nonneg _), hz_eq, hy_eq]
  rw [hRHS_eq] at hofReal
  refine hofReal.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  dsimp only [badPairingSeries]
  refine (Finset.sum_le_sum fun ℓ _ ↦ ?_).trans (sum_le_tsum (Finset.range m))
  refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (sum_le_tsum (Finset.range (ℓ + 1)))
  have hjℓ : j ≤ ℓ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  simp_rw [tsum_fintype]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
  rw [Finset.mul_sum]
  let Q_x := (unitCZBadCubesLt f t₀ m).filter (fun q ↦ unitCZInterval q ⊆ dyadicBlock ℓ x)
  let toCube : {q // q ∈ Q_x} → unitCZCubes f t₀ :=
    fun q ↦ ⟨q.val, (mem_unitCZBadCubesLt_sub (Finset.mem_filter.1 q.property).1).1⟩
  have hinj : Function.Injective toCube :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : unitCZCubes f t₀ → _) h)
  let F : Finset (unitCZCubes f t₀) := Q_x.attach.map ⟨toCube, hinj⟩
  have hsum_F :
      ∑ q ∈ Q_x, ((2 : ℝ≥0∞) ^ (j + ℓ)) *
          ((∫⁻ z in unitCZInterval q, ‖unitCZBad f q z‖ₑ) *
            (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q, ‖unitCZBadSum f t₀ y‖ₑ)) =
        ∑ q ∈ F, if j ≤ ℓ ∧ unitCZInterval q.val ⊆ dyadicBlock ℓ x then
          ((2 : ℝ≥0∞) ^ (j + ℓ)) * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ) *
            (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBadSum f t₀ y‖ₑ)
        else 0 := by
    rw [Finset.sum_map, ← Finset.sum_attach Q_x]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [Function.Embedding.coeFn_mk, toCube]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hjℓ, (Finset.mem_filter.1 q.property).2⟩), mul_assoc]
  exact hsum_F ▸ sum_le_tsum F

private lemma sum_range_two_pow_div_le (s : ℕ) :
    ∑ j ∈ Finset.range s, ((2 : ℝ) ^ j / (2 : ℝ) ^ s) ≤ 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, pow_succ (2 : ℝ) s]
    have h1 : ∑ j ∈ Finset.range s, (2 : ℝ) ^ j / ((2 : ℝ) ^ s * 2) =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range s, (2 : ℝ) ^ j / (2 : ℝ) ^ s := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (2 : ℝ) ^ s / ((2 : ℝ) ^ s * 2) = 1 / 2 := by
      have hp : (2 : ℝ) ^ s ≠ 0 := by positivity
      field_simp
    rw [h1, h2]; linarith

private lemma sum_range_sub_mul_two_pow_div_le (s : ℕ) :
    ∑ j ∈ Finset.range s, (((s - j : ℕ) : ℝ) * ((2 : ℝ) ^ j / (2 : ℝ) ^ s)) ≤ 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel_left]
    have hterm : ∑ j ∈ Finset.range s, (((s + 1 - j : ℕ) : ℝ) * ((2 : ℝ) ^ j / (2 : ℝ) ^ (s + 1))) =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range s, (((s - j : ℕ) : ℝ) * ((2 : ℝ) ^ j / (2 : ℝ) ^ s)) +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.range s, ((2 : ℝ) ^ j / (2 : ℝ) ^ s) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < s := Finset.mem_range.1 hj
      have hcast : ((s + 1 - j : ℕ) : ℝ) = ((s - j : ℕ) : ℝ) + 1 := by
        have : s + 1 - j = (s - j) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      rw [hcast, pow_succ]; ring
    have hlast : ((1 : ℕ) : ℝ) * ((2 : ℝ) ^ s / (2 : ℝ) ^ (s + 1)) = 1 / 2 := by
      rw [pow_succ]; have hp : (2 : ℝ) ^ s ≠ 0 := by positivity
      simp; field_simp
    rw [hterm, hlast]; linarith [sum_range_two_pow_div_le s]

private lemma sum_range_range_two_pow_le (s : ℕ) :
    ∑ ℓ ∈ Finset.range s, ∑ j ∈ Finset.range (ℓ + 1), (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ s := by
  have hinner : ∀ ℓ : ℕ, ∑ j ∈ Finset.range (ℓ + 1), (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ ℓ := fun ℓ ↦ by
    induction ℓ with
    | zero => norm_num
    | succ ℓ ihℓ => rw [Finset.sum_range_succ (n := ℓ + 1), pow_succ']; linarith
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, pow_succ']; linarith [hinner s]

private lemma tsum_ofReal_inv_two_pow_succ :
    (∑' d : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(d + 1 : ℤ)))) = 1 := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
  have hsum : HasSum (fun d : ℕ ↦ (2 : ℝ) ^ (-(d + 1 : ℤ))) 1 := by
    convert hg using 1
    · ext d
      rw [neg_add', zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast, zpow_one, ← inv_pow,
        ← one_div (2 : ℝ)]
      ring
    · norm_num
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_one]

private lemma tsum_ofReal_succ_mul_inv_two_pow_succ :
    (∑' d : ℕ, ENNReal.ofReal (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(d + 1 : ℤ)))) = 2 := by
  have hs1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  have hs0 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hsum : HasSum (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(d + 1 : ℤ))) 2 := by
    convert (hs1.add hs0).mul_left (1 / 2 : ℝ) using 1
    · ext d
      rw [neg_add', zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast, zpow_one, ← inv_pow,
        ← one_div (2 : ℝ)]
      push_cast; ring
    · norm_num
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_ofNat]

private lemma setLIntegral_badPairingSeries_le_mainTerm {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    {t₀ : ℝ} (ht₀ : ∫ x in Set.Ico (0 : ℝ) 1, |f x| < t₀) :
    ∫⁻ x in Set.Ico (0 : ℝ) 1 \ ⋃ q ∈ unitCZCubes f t₀, unitCZInterval q,
        badPairingSeries f t₀ x ≤
      ∑' (ℓ : ℕ) (j : ℕ) (a : Bool) (c : Bool) (q : unitCZCubes f t₀) (q' : unitCZCubes f t₀),
        if j ≤ ℓ ∧ ℓ < unitCZLevel q.val ∧ j < unitCZLevel q'.val then
          ((2 : ℝ≥0∞) ^ j * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
            (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBad f q'.val y‖ₑ)
        else 0 := by
  classical
  have : Countable (unitCZCubes f t₀) := (Set.to_countable _).to_subtype
  let Ω : Set ℝ := ⋃ q ∈ unitCZCubes f t₀, unitCZInterval q
  let S : Set ℝ := Set.Ico (0 : ℝ) 1 \ Ω
  let μ : Measure ℝ := volume.restrict S
  have hmeas_piece : ∀ (ℓ j : ℕ) (a c : Bool) (q : unitCZCubes f t₀), Measurable fun x : ℝ ↦
      if j ≤ ℓ ∧ unitCZInterval q.val ⊆ dyadicBlock ℓ x then
        ((2 : ℝ≥0∞) ^ (j + ℓ)) * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ) *
          (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBadSum f t₀ y‖ₑ)
      else 0 := fun ℓ j a c q ↦ by
    let F : ℕ → ℝ≥0∞ := fun k ↦
      if j ≤ ℓ ∧ unitCZInterval q.val ⊆ dyadicIco ℓ k then
        ((2 : ℝ≥0∞) ^ (j + ℓ)) * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ) *
          (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBadSum f t₀ y‖ₑ)
      else 0
    have hcomp :
        (fun x ↦ if j ≤ ℓ ∧ unitCZInterval q.val ⊆ dyadicBlock ℓ x then
            ((2 : ℝ≥0∞) ^ (j + ℓ)) * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ) *
              (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBadSum f t₀ y‖ₑ)
          else 0) = F ∘ fun x : ℝ ↦ ⌊(2 : ℝ) ^ ℓ * x⌋₊ := by
      ext x; dsimp only [Function.comp_apply, F]; rw [dyadicBlock_def]
    rw [hcomp]
    exact (Measurable.of_discrete (f := F)).comp
      ((measurable_const.mul measurable_id).nat_floor)
  have hlint_eq : ∫⁻ x in S, badPairingSeries f t₀ x =
      ∑' (ℓ : ℕ) (j : ℕ) (a : Bool) (c : Bool) (q : unitCZCubes f t₀) (q' : unitCZCubes f t₀),
        if j ≤ ℓ then
          (volume (S ∩ {x | unitCZInterval q.val ⊆ dyadicBlock ℓ x}) * ((2 : ℝ≥0∞) ^ (j + ℓ)) *
            (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
            (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBad f q'.val y‖ₑ)
        else 0 := by
    change ∫⁻ x, badPairingSeries f t₀ x ∂μ = _
    dsimp only [badPairingSeries]
    rw [lintegral_tsum fun _ ↦ (Measurable.tsum fun _ ↦ Measurable.tsum fun _ ↦
      Measurable.tsum fun _ ↦ Measurable.tsum fun _ ↦ hmeas_piece _ _ _ _ _).aemeasurable]
    refine tsum_congr fun ℓ ↦ ?_
    rw [lintegral_tsum fun _ ↦ (Measurable.tsum fun _ ↦ Measurable.tsum fun _ ↦
      Measurable.tsum fun _ ↦ hmeas_piece _ _ _ _ _).aemeasurable]
    refine tsum_congr fun j ↦ ?_
    rw [lintegral_tsum fun _ ↦ (Measurable.tsum fun _ ↦
      Measurable.tsum fun _ ↦ hmeas_piece _ _ _ _ _).aemeasurable]
    refine tsum_congr fun a ↦ ?_
    rw [lintegral_tsum fun _ ↦ (Measurable.tsum fun _ ↦ hmeas_piece _ _ _ _ _).aemeasurable]
    refine tsum_congr fun c ↦ ?_
    rw [lintegral_tsum fun q ↦ (hmeas_piece ℓ j a c q).aemeasurable]
    refine tsum_congr fun q ↦ ?_
    by_cases hjℓ : j ≤ ℓ
    · simp only [hjℓ, true_and, ↓reduceIte]
      have hset_eq : (fun x ↦ if unitCZInterval q.val ⊆ dyadicBlock ℓ x then
            ((2 : ℝ≥0∞) ^ (j + ℓ)) * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ) *
              (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBadSum f t₀ y‖ₑ)
          else 0) =
          {x | unitCZInterval q.val ⊆ dyadicBlock ℓ x}.indicator
            (fun _ ↦ ((2 : ℝ≥0∞) ^ (j + ℓ)) *
              (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ) *
              (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val,
                ‖unitCZBadSum f t₀ y‖ₑ)) := by
        ext x
        by_cases hx : unitCZInterval q.val ⊆ dyadicBlock ℓ x
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hx), Set.indicator_of_mem hx]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hx), Set.indicator_of_notMem hx]
      have hset_meas : MeasurableSet {x : ℝ | unitCZInterval q.val ⊆ dyadicBlock ℓ x} := by
        rw [show {x : ℝ | unitCZInterval q.val ⊆ dyadicBlock ℓ x} =
            (fun x : ℝ ↦ ⌊(2 : ℝ) ^ ℓ * x⌋₊) ⁻¹' {k : ℕ | unitCZInterval q.val ⊆ dyadicIco ℓ k}
            from by ext x; simp [dyadicBlock_def]]
        exact MeasurableSet.of_discrete.preimage
          ((measurable_const.mul measurable_id).nat_floor)
      rw [hset_eq, lintegral_indicator hset_meas, lintegral_const, Measure.restrict_apply_univ,
        show μ {x | unitCZInterval q.val ⊆ dyadicBlock ℓ x} =
          volume (S ∩ {x | unitCZInterval q.val ⊆ dyadicBlock ℓ x}) by
          dsimp only [μ]; rw [Measure.restrict_apply hset_meas, Set.inter_comm],
        mul_comm _ (volume (S ∩ _))]
      have hbad_eq :
          (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBadSum f t₀ y‖ₑ) =
            ∑' q' : unitCZCubes f t₀,
              ∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBad f q'.val y‖ₑ :=
                  by
        rw [show (fun y ↦ ‖unitCZBadSum f t₀ y‖ₑ) =
            fun y ↦ ∑' q' : unitCZCubes f t₀, ‖unitCZBad f q'.val y‖ₑ
          from funext (enorm_unitCZBadSum_eq_tsum f t₀)]
        exact lintegral_tsum fun q' ↦
          (integrable_unitCZBad hf q'.val).aestronglyMeasurable.aemeasurable.eNorm.restrict
      rw [hbad_eq]; simp only [mul_assoc, ENNReal.tsum_mul_left]
    · simp only [hjℓ, false_and, ↓reduceIte, lintegral_zero]
      exact (tsum_eq_zero_iff.2 fun _ ↦ rfl).symm
  rw [hlint_eq]
  refine tsum_le_tsum fun ℓ ↦ tsum_le_tsum fun j ↦ tsum_le_tsum fun a ↦
    tsum_le_tsum fun c ↦ tsum_le_tsum fun q ↦ tsum_le_tsum fun q' ↦ ?_
  by_cases hjℓ : j ≤ ℓ
  · by_cases hne_x : (S ∩ {x | unitCZInterval q.val ⊆ dyadicBlock ℓ x}).Nonempty
    · obtain ⟨x₀, hx₀S, hx₀_sub⟩ := hne_x
      have hqp := unitCZCube_props hf ht₀ q.property
      let z₀ : ℝ := (unitCZIndex q.val : ℝ) / (2 : ℝ) ^ (unitCZLevel q.val)
      have hz₀_mem : z₀ ∈ unitCZInterval q.val := by
        rw [unitCZInterval_def, dyadicIco_def, Set.mem_Ico]
        exact ⟨le_rfl, div_lt_div_of_pos_right (lt_add_one _) (by positivity)⟩
      have hvol_le : volume (S ∩ {x | unitCZInterval q.val ⊆ dyadicBlock ℓ x}) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-(ℓ : ℤ))) := by
        refine (measure_mono (t := dyadicBlock ℓ z₀) ?_).trans
          (by rw [volume_dyadicBlock, zpow_neg, zpow_natCast])
        intro x ⟨⟨hxIco, _⟩, hx_sub⟩
        exact (mem_dyadicBlock_iff (hqp.2.2.2.2.2.2.2 hz₀_mem)).2
          ⟨hxIco, ((mem_dyadicBlock_iff hxIco).1 (hx_sub hz₀_mem)).2.symm⟩
      have hblk_eq : dyadicBlock ℓ x₀ = dyadicInterval1D (ℓ : ℤ) (⌊(2 : ℝ) ^ ℓ * x₀⌋₊ : ℤ) := by
        rw [dyadicBlock_def, dyadicIco_def, dyadicInterval1D_def]
        ext z; simp [zpow_neg, zpow_natCast, div_eq_mul_inv]
      have hℓ_lt_sq : ℓ < unitCZLevel q.val := by
        by_contra! hle
        have hne_qz : (unitCZInterval q.val ∩ dyadicBlock ℓ x₀).Nonempty :=
          ⟨z₀, hz₀_mem, hx₀_sub hz₀_mem⟩
        rw [unitCZInterval_eq_dyadicInterval1D, hblk_eq] at hne_qz
        rcases dyadicInterval1D_subset_or_disjoint (ℓ := (unitCZLevel q.val : ℤ)) (ℓ' := (ℓ : ℤ))
            (a := (unitCZIndex q.val : ℤ)) (a' := (⌊(2 : ℝ) ^ ℓ * x₀⌋₊ : ℤ))
            (by exact_mod_cast hle) with hsub' | hdisj
        · exact hx₀S.2 (Set.mem_iUnion₂.2 ⟨q.val, q.property,
            unitCZInterval_eq_dyadicInterval1D q.val ▸ hsub'
                (hblk_eq ▸ mem_dyadicBlock_self hx₀S.1)⟩)
        · exact hne_qz.ne_empty (Set.disjoint_iff_inter_eq_empty.1 hdisj.symm)
      by_cases hne_y :
          (walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val ∩ unitCZInterval q'.val).Nonempty
      · obtain ⟨y₀, hy₀_pre, hy₀_q'⟩ := hne_y
        have hj_lt_sq' : j < unitCZLevel q'.val := by
          by_contra! hle'
          have hle_ℓ' : unitCZLevel q'.val ≤ ℓ := hle'.trans hjℓ
          let w₀ := walshPairingMap j ℓ a c y₀
          have hw₀_q' : w₀ ∈ unitCZInterval q'.val := by
            have hmem_pre : w₀ ∈ walshPairingMap j ℓ a c ⁻¹' unitCZInterval q'.val := by
              rw [Set.mem_preimage, walshPairingMap_walshPairingMap]; exact hy₀_q'
            rw [unitCZInterval_eq_dyadicInterval1D,
              walshPairingMap_preimage_dyadicInterval1D_of_le_level hle' hle_ℓ'] at hmem_pre
            rwa [unitCZInterval_eq_dyadicInterval1D]
          have hne_qw : (unitCZInterval q'.val ∩ dyadicBlock ℓ x₀).Nonempty :=
            ⟨w₀, hw₀_q', hx₀_sub hy₀_pre⟩
          rw [unitCZInterval_eq_dyadicInterval1D, hblk_eq] at hne_qw
          rcases dyadicInterval1D_subset_or_disjoint (ℓ := (unitCZLevel q'.val : ℤ)) (ℓ' := (ℓ : ℤ))
              (a := (unitCZIndex q'.val : ℤ)) (a' := (⌊(2 : ℝ) ^ ℓ * x₀⌋₊ : ℤ))
              (by exact_mod_cast hle_ℓ') with hsub' | hdisj
          · exact hx₀S.2 (Set.mem_iUnion₂.2 ⟨q'.val, q'.property,
              unitCZInterval_eq_dyadicInterval1D q'.val ▸
                hsub' (hblk_eq ▸ mem_dyadicBlock_self hx₀S.1)⟩)
          · exact hne_qw.ne_empty (Set.disjoint_iff_inter_eq_empty.1 hdisj.symm)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hjℓ),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hjℓ, hℓ_lt_sq, hj_lt_sq'⟩)]
        have hpow_le : volume (S ∩ {x | unitCZInterval q.val ⊆ dyadicBlock ℓ x}) *
            ((2 : ℝ≥0∞) ^ (j + ℓ)) ≤ (2 : ℝ≥0∞) ^ j := by
          calc volume (S ∩ {x | unitCZInterval q.val ⊆ dyadicBlock ℓ x}) * ((2 : ℝ≥0∞) ^ (j + ℓ))
              ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(ℓ : ℤ))) * ((2 : ℝ≥0∞) ^ (j + ℓ)) :=
                mul_le_mul_of_nonneg_right hvol_le zero_le
            _ = (2 : ℝ≥0∞) ^ j := by
                rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two,
                  ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
                have heq : (2 : ℝ) ^ (-(ℓ : ℤ)) * (2 : ℝ) ^ (j + ℓ) = (2 : ℝ) ^ j := by
                  rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; push_cast
                  rw [show -(ℓ : ℤ) + ((j : ℤ) + ℓ) = j by ring, zpow_natCast]
                rw [heq, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le zero_le) zero_le
      · have hzero_y :
            ∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBad f q'.val y‖ₑ = 0 :=
          lintegral_eq_zero_of_ae_eq_zero (ae_restrict_of_forall_mem
            ((measurable_walshPairingMap j ℓ a c)
                (measurableSet_unitCZInterval q.val)) fun y hy ↦ by
              dsimp only
              rw [unitCZBad_eq_zero_of_notMem hf ht₀ q'.property fun hy' ↦ hne_y ⟨y, hy, hy'⟩,
                eNorm_zero]; rfl)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hjℓ), hzero_y, mul_zero]; exact zero_le
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hjℓ), Set.not_nonempty_iff_eq_empty.1 hne_x,
        measure_empty]
      simp
  · simp [hjℓ]

private lemma pairing_preimage_subset_or_disjoint {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    {t₀ : ℝ} (ht₀ : ∫ x in Set.Ico (0 : ℝ) 1, |f x| < t₀)
    {q₁ q₂ : unitCZCubes f t₀} (hle : unitCZLevel q₁.val ≤ unitCZLevel q₂.val)
    {j ℓ : ℕ} (hjℓ : j ≤ ℓ) (hℓq : ℓ < unitCZLevel q₁.val) (a c : Bool) :
    unitCZInterval q₂.val ⊆ walshPairingMap j ℓ a c ⁻¹' unitCZInterval q₁.val ∨
      Disjoint (unitCZInterval q₂.val) (walshPairingMap j ℓ a c ⁻¹' unitCZInterval q₁.val) := by
  have hp₁ := unitCZCube_props hf ht₀ q₁.property
  rw [unitCZInterval_eq_dyadicInterval1D q₁.val,
    walshPairingMap_preimage_dyadicInterval1D_of_le hjℓ hℓq hp₁.2.2.2.2.2.1 a c,
    unitCZInterval_eq_dyadicInterval1D q₂.val]
  exact dyadicInterval1D_subset_or_disjoint (by exact_mod_cast hle)

private lemma badPairing_caseA_le {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    {t₀ : ℝ} (ht₀ : ∫ x in Set.Ico (0 : ℝ) 1, |f x| < t₀) :
    ∑' (q : unitCZCubes f t₀) (a : Bool) (c : Bool) (ℓ : ℕ) (j : ℕ) (q' : unitCZCubes f t₀),
        (if unitCZLevel q.val ≤ unitCZLevel q'.val ∧ j ≤ ℓ ∧ ℓ < unitCZLevel q.val ∧
            j < unitCZLevel q'.val then
          ((2 : ℝ≥0∞) ^ j * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
            (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBad f q'.val y‖ₑ)
        else 0) ≤
      ENNReal.ofReal (64 * t₀) * (∫⁻ y in Set.Ico (0 : ℝ) 1, ‖f y‖ₑ) := by
  classical
  have : Countable (unitCZCubes f t₀) := (Set.to_countable _).to_subtype
  have ht₀_pos : 0 < t₀ :=
    (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ abs_nonneg _).trans_lt ht₀
  have hinner : ∀ (q : unitCZCubes f t₀) (a c : Bool) (ℓ j : ℕ),
      (∑' q' : unitCZCubes f t₀,
        if unitCZLevel q.val ≤ unitCZLevel q'.val ∧ j ≤ ℓ ∧ ℓ < unitCZLevel q.val ∧
            j < unitCZLevel q'.val then
          ((2 : ℝ≥0∞) ^ j * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
            (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBad f q'.val y‖ₑ)
        else 0) ≤
      if j ≤ ℓ ∧ ℓ < unitCZLevel q.val then
        (ENNReal.ofReal (4 * t₀) * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
          ENNReal.ofReal ((2 : ℝ) ^ j * (2 : ℝ) ^ (-(unitCZLevel q.val : ℤ)))
      else 0 := fun q a c ℓ j ↦ by
    by_cases hcond : j ≤ ℓ ∧ ℓ < unitCZLevel q.val
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      let T := walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val
      let I_sub : unitCZCubes f t₀ → Set ℝ := fun q' ↦
        if unitCZLevel q.val ≤ unitCZLevel q'.val ∧ j < unitCZLevel q'.val ∧
            unitCZInterval q'.val ⊆ T then
          unitCZInterval q'.val
        else ∅
      have hterm_q' : ∀ q' : unitCZCubes f t₀,
          (if unitCZLevel q.val ≤ unitCZLevel q'.val ∧ j ≤ ℓ ∧ ℓ < unitCZLevel q.val ∧
              j < unitCZLevel q'.val then
            ((2 : ℝ≥0∞) ^ j * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
              (∫⁻ y in T, ‖unitCZBad f q'.val y‖ₑ)
          else 0) ≤
          ((2 : ℝ≥0∞) ^ j * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
            (ENNReal.ofReal (4 * t₀) * volume (I_sub q')) := fun q' ↦ by
        by_cases hqq' : unitCZLevel q.val ≤ unitCZLevel q'.val ∧ j < unitCZLevel q'.val
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hqq'.1, hcond.1, hcond.2, hqq'.2⟩)]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rcases pairing_preimage_subset_or_disjoint hf ht₀ hqq'.1 hcond.1 hcond.2 a c with
            hsub | hdisj
          · have hI_eq : I_sub q' = unitCZInterval q'.val :=
              ite_eq_left_of_eq_true _ _ (eq_true ⟨hqq'.1, hqq'.2, hsub⟩)
            rw [hI_eq]
            calc ∫⁻ y in T, ‖unitCZBad f q'.val y‖ₑ
                = ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖unitCZBad f q'.val y‖ₑ := by
                  rw [← lintegral_indicator ((measurable_walshPairingMap j ℓ a c)
                    (measurableSet_unitCZInterval q.val)), ← lintegral_indicator measurableSet_Ico]
                  refine lintegral_congr fun y ↦ ?_
                  by_cases hy : y ∈ unitCZInterval q'.val
                  · rw [Set.indicator_of_mem (hsub hy),
                      Set.indicator_of_mem ((unitCZCube_props hf ht₀ q'.property).2.2.2.2.2.2.2 hy)]
                  · by_cases hyI : y ∈ Set.Ico (0 : ℝ) 1 <;>
                      simp [hyI, unitCZBad_eq_zero_of_notMem hf ht₀ q'.property hy]
              _ = ∫⁻ y in unitCZInterval q'.val, ‖unitCZBad f q'.val y‖ₑ :=
                  setLIntegral_Ico_enorm_unitCZBad_eq hf ht₀ q'.property
              _ ≤ ENNReal.ofReal (4 * t₀) * ENNReal.ofReal ((2 : ℝ) ^
                  (-(unitCZLevel q'.val : ℤ))) :=
                  lintegral_enorm_unitCZBad_le_four_mul hf ht₀ q'.property
              _ = ENNReal.ofReal (4 * t₀) * volume (unitCZInterval q'.val) := by
                  rw [unitCZInterval_eq_dyadicInterval1D, volume_dyadicInterval1D]
          · have hzero : ∫⁻ y in T, ‖unitCZBad f q'.val y‖ₑ = 0 :=
              lintegral_eq_zero_of_ae_eq_zero (ae_restrict_of_forall_mem
                ((measurable_walshPairingMap j ℓ a c) (measurableSet_unitCZInterval q.val))
                fun y hy ↦ by
                  dsimp only
                  rw [unitCZBad_eq_zero_of_notMem hf ht₀ q'.property
                      (Set.disjoint_right.1 hdisj hy),
                    eNorm_zero]; rfl)
            rw [hzero]; exact zero_le
        · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hqq' ⟨h.1, h.2.2.2⟩)]; exact zero_le
      have hdisj_I : Pairwise (Function.onFun Disjoint I_sub) := fun q₁ q₂ hne ↦ by
        dsimp only [Function.onFun, I_sub]
        by_cases h₁ :
            unitCZLevel q.val ≤ unitCZLevel q₁.val ∧ j < unitCZLevel q₁.val ∧
                unitCZInterval q₁.val ⊆ T
        · by_cases h₂ :
              unitCZLevel q.val ≤ unitCZLevel q₂.val ∧ j < unitCZLevel q₂.val ∧
                  unitCZInterval q₂.val ⊆ T
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h₁), ite_eq_left_of_eq_true _ _ (eq_true h₂)]
            exact pairwiseDisjoint_unitCZInterval hf ht₀ q₁.property q₂.property (fun h ↦ hne
                (Subtype.ext h))
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h₁), ite_eq_right_of_eq_false _ _ (eq_false h₂)]
            exact disjoint_empty _
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h₁)]; exact empty_disjoint _
      have hmeas_I : ∀ q', MeasurableSet (I_sub q') := fun q' ↦ by
        dsimp only [I_sub]
        by_cases h :
            unitCZLevel q.val ≤ unitCZLevel q'.val ∧ j < unitCZLevel q'.val ∧
                unitCZInterval q'.val ⊆ T
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact measurableSet_unitCZInterval q'.val
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; exact MeasurableSet.empty
      have hvol_sum : (∑' q' : unitCZCubes f t₀, volume (I_sub q')) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-(unitCZLevel q.val : ℤ))) := by
        rw [← measure_iUnion hdisj_I hmeas_I]
        refine (measure_mono (Set.iUnion_subset fun q' ↦ by
          dsimp only [I_sub]
          by_cases h :
              unitCZLevel q.val ≤ unitCZLevel q'.val ∧ j < unitCZLevel q'.val ∧
                  unitCZInterval q'.val ⊆ T
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact h.2.2
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; exact Set.empty_subset _)).trans ?_
        have hT_sub : T ⊆ Set.Ico (0 : ℝ) 1 := fun y hy ↦
          (walshPairingMap_mem_Ico_iff j ℓ a c).1
              ((unitCZCube_props hf ht₀ q.property).2.2.2.2.2.2.2 hy)
        have hq_sub : unitCZInterval q.val ⊆ Set.Ico (0 : ℝ) 1 :=
          (unitCZCube_props hf ht₀ q.property).2.2.2.2.2.2.2
        have hmpT := (measurePreserving_walshPairingMap_Ico j ℓ a c).measure_preimage
          (measurableSet_unitCZInterval q.val).nullMeasurableSet
        rw [Measure.restrict_apply (measurableSet_unitCZInterval q.val),
          Measure.restrict_apply ((measurable_walshPairingMap j ℓ a c)
            (measurableSet_unitCZInterval q.val)),
          Set.inter_eq_left.2 hT_sub, Set.inter_eq_left.2 hq_sub] at hmpT
        rw [show volume T = volume (unitCZInterval q.val) from hmpT,
          unitCZInterval_eq_dyadicInterval1D, volume_dyadicInterval1D]
      calc (∑' q' : unitCZCubes f t₀, _)
          ≤ ∑' q' : unitCZCubes f t₀,
              ((2 : ℝ≥0∞) ^ j * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
                (ENNReal.ofReal (4 * t₀) * volume (I_sub q')) := tsum_le_tsum hterm_q'
        _ = (2 : ℝ≥0∞) ^ j * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ) *
              ENNReal.ofReal (4 * t₀) * ∑' q' : unitCZCubes f t₀, volume (I_sub q') := by
            simp only [mul_assoc, ENNReal.tsum_mul_left]
        _ ≤ (2 : ℝ≥0∞) ^ j * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ) *
              ENNReal.ofReal (4 * t₀) * ENNReal.ofReal ((2 : ℝ) ^ (-(unitCZLevel q.val : ℤ))) :=
            mul_le_mul_of_nonneg_left hvol_sum zero_le
        _ = (ENNReal.ofReal (4 * t₀) * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
              ENNReal.ofReal ((2 : ℝ) ^ j * (2 : ℝ) ^ (-(unitCZLevel q.val : ℤ))) := by
            rw [ENNReal.ofReal_mul (p := (2 : ℝ) ^ j) (by positivity),
              ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
            ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), tsum_eq_zero_iff.2 fun q' ↦
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hcond ⟨h.2.1, h.2.2.1⟩)]
  calc (∑' (q : unitCZCubes f t₀) (a : Bool) (c : Bool) (ℓ : ℕ) (j : ℕ) (q' : unitCZCubes f t₀), _)
      ≤ ∑' (q : unitCZCubes f t₀) (a : Bool) (c : Bool) (ℓ : ℕ) (j : ℕ),
          if j ≤ ℓ ∧ ℓ < unitCZLevel q.val then
            (ENNReal.ofReal (4 * t₀) * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
              ENNReal.ofReal ((2 : ℝ) ^ j * (2 : ℝ) ^ (-(unitCZLevel q.val : ℤ)))
          else 0 :=
        tsum_le_tsum fun q ↦ tsum_le_tsum fun a ↦ tsum_le_tsum fun c ↦
          tsum_le_tsum fun ℓ ↦ tsum_le_tsum fun j ↦ hinner q a c ℓ j
    _ = ∑' q : unitCZCubes f t₀,
          4 * (ENNReal.ofReal (4 * t₀) * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
            ∑' (ℓ : ℕ) (j : ℕ), if j ≤ ℓ ∧ ℓ < unitCZLevel q.val then
              ENNReal.ofReal ((2 : ℝ) ^ j * (2 : ℝ) ^ (-(unitCZLevel q.val : ℤ))) else 0 := by
        refine tsum_congr fun q ↦ ?_
        have hpull : ∀ (ℓ j : ℕ),
            (if j ≤ ℓ ∧ ℓ < unitCZLevel q.val then
              (ENNReal.ofReal (4 * t₀) * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
                ENNReal.ofReal ((2 : ℝ) ^ j * (2 : ℝ) ^ (-(unitCZLevel q.val : ℤ)))
            else 0) =
            (ENNReal.ofReal (4 * t₀) * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
              (if j ≤ ℓ ∧ ℓ < unitCZLevel q.val then
                ENNReal.ofReal ((2 : ℝ) ^ j * (2 : ℝ) ^ (-(unitCZLevel q.val : ℤ))) else 0) :=
          fun ℓ j ↦ by by_cases h : j ≤ ℓ ∧ ℓ < unitCZLevel q.val <;> simp [h]
        simp_rw [hpull, ENNReal.tsum_mul_left, tsum_bool]
        ring
    _ ≤ ∑' q : unitCZCubes f t₀,
          4 * (ENNReal.ofReal (4 * t₀) * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
            ENNReal.ofReal 2 := by
        refine tsum_le_tsum fun q ↦ mul_le_mul_of_nonneg_left ?_ zero_le
        have hlj : (∑' (ℓ : ℕ) (j : ℕ), if j ≤ ℓ ∧ ℓ < unitCZLevel q.val then
              ENNReal.ofReal ((2 : ℝ) ^ j * (2 : ℝ) ^ (-(unitCZLevel q.val : ℤ))) else 0) =
            ∑ ℓ ∈ Finset.range (unitCZLevel q.val), ∑ j ∈ Finset.range (ℓ + 1),
              ENNReal.ofReal ((2 : ℝ) ^ j * (2 : ℝ) ^ (-(unitCZLevel q.val : ℤ))) := by
          rw [tsum_eq_sum (s := Finset.range (unitCZLevel q.val)) fun ℓ hℓ ↦ by
            simp only [Finset.mem_range, not_lt] at hℓ
            exact tsum_eq_zero_iff.2 fun j ↦
              ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ absurd h.2 (not_lt.2 hℓ))]
          refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
          rw [tsum_eq_sum (s := Finset.range (ℓ + 1)) fun j hj ↦ by
            simp only [Finset.mem_range, not_lt] at hj
            exact ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ absurd h.1 (not_le.2 hj))]
          exact Finset.sum_congr rfl fun j hj ↦
            ite_eq_left_of_eq_true _ _
              (eq_true ⟨Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), Finset.mem_range.1 hℓ⟩)
        rw [hlj]
        have hsum_in : ∀ ℓ ∈ Finset.range (unitCZLevel q.val),
            ∑ j ∈ Finset.range (ℓ + 1),
              ENNReal.ofReal ((2 : ℝ) ^ j * (2 : ℝ) ^ (-(unitCZLevel q.val : ℤ))) =
            ENNReal.ofReal (∑ j ∈ Finset.range (ℓ + 1),
              (2 : ℝ) ^ j * (2 : ℝ) ^ (-(unitCZLevel q.val : ℤ))) := fun ℓ _ ↦
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
        rw [Finset.sum_congr rfl hsum_in,
          ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity]
        simp_rw [← Finset.sum_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (∑ ℓ ∈ Finset.range (unitCZLevel q.val), ∑ j ∈ Finset.range (ℓ + 1), (2 : ℝ) ^ j) *
                (2 : ℝ) ^ (-(unitCZLevel q.val : ℤ))
            ≤ (2 * (2 : ℝ) ^ (unitCZLevel q.val)) * (2 : ℝ) ^ (-(unitCZLevel q.val : ℤ)) :=
              mul_le_mul_of_nonneg_right (sum_range_range_two_pow_le (unitCZLevel q.val))
                (by positivity)
          _ = 2 := by
              rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero,
                mul_one]
    _ ≤ ENNReal.ofReal (64 * t₀) * (∫⁻ y in Set.Ico (0 : ℝ) 1, ‖f y‖ₑ) := by
        have hconst : (∑' q : unitCZCubes f t₀,
            4 * (ENNReal.ofReal (4 * t₀) * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
              ENNReal.ofReal 2) =
            ENNReal.ofReal (32 * t₀) *
              ∑' q : unitCZCubes f t₀, ∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun q ↦ ?_
          rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
            show (4 * t₀ : ℝ) = 4 * t₀ from rfl]
          calc ENNReal.ofReal 4 * (ENNReal.ofReal (4 * t₀) *
                  (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) * ENNReal.ofReal 2
              = (ENNReal.ofReal 4 * ENNReal.ofReal (4 * t₀) * ENNReal.ofReal 2) *
                  (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ) := by ring
            _ = ENNReal.ofReal (32 * t₀) *
                  (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ) := by
                rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
                congr 2; ring
        rw [hconst]
        calc ENNReal.ofReal (32 * t₀) *
                ∑' q : unitCZCubes f t₀, ∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ
            ≤ ENNReal.ofReal (32 * t₀) * (2 * ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖f y‖ₑ) :=
              mul_le_mul_of_nonneg_left (tsum_lintegral_enorm_unitCZBad_le hf ht₀) zero_le
          _ = ENNReal.ofReal (64 * t₀) * (∫⁻ y in Set.Ico (0 : ℝ) 1, ‖f y‖ₑ) := by
              rw [← mul_assoc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 2; ring

private lemma badPairing_caseB_le {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    {t₀ : ℝ} (ht₀ : ∫ x in Set.Ico (0 : ℝ) 1, |f x| < t₀) :
    ∑' (q' : unitCZCubes f t₀) (a : Bool) (c : Bool) (ℓ : ℕ) (j : ℕ) (q : unitCZCubes f t₀),
        (if unitCZLevel q'.val < unitCZLevel q.val ∧ j ≤ ℓ ∧ ℓ < unitCZLevel q.val ∧
            j < unitCZLevel q'.val then
          ((2 : ℝ≥0∞) ^ j * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
            (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBad f q'.val y‖ₑ)
        else 0) ≤
      ENNReal.ofReal (128 * t₀) * (∫⁻ y in Set.Ico (0 : ℝ) 1, ‖f y‖ₑ) := by
  classical
  have : Countable (unitCZCubes f t₀) := (Set.to_countable _).to_subtype
  have ht₀_pos : 0 < t₀ :=
    (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ abs_nonneg _).trans_lt ht₀
  have hinner_d : ∀ (q' : unitCZCubes f t₀) (a c : Bool) (ℓ j : ℕ),
      (∑' q : unitCZCubes f t₀,
        if unitCZLevel q'.val < unitCZLevel q.val ∧ j ≤ ℓ ∧ ℓ < unitCZLevel q.val ∧
            j < unitCZLevel q'.val then
          ((2 : ℝ≥0∞) ^ j * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
            (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBad f q'.val y‖ₑ)
        else 0) =
      ∑' d : ℕ, ∑' q : unitCZCubes f t₀,
        if unitCZLevel q.val = unitCZLevel q'.val + (d + 1) ∧ j ≤ ℓ ∧
            ℓ < unitCZLevel q'.val + (d + 1) ∧ j < unitCZLevel q'.val then
          ((2 : ℝ≥0∞) ^ j * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
            (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBad f q'.val y‖ₑ)
        else 0 := fun q' a c ℓ j ↦ by
    rw [tsum_comm]
    refine tsum_congr fun q ↦ ?_
    by_cases hlt : unitCZLevel q'.val < unitCZLevel q.val
    · let d₀ : ℕ := unitCZLevel q.val - unitCZLevel q'.val - 1
      have hd₀ : unitCZLevel q.val = unitCZLevel q'.val + (d₀ + 1) := by omega
      rw [tsum_eq_single d₀ fun d hd ↦
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ absurd h.1 (by omega))]
      by_cases hrest : j ≤ ℓ ∧ ℓ < unitCZLevel q.val ∧ j < unitCZLevel q'.val
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hlt, hrest⟩),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hd₀, hrest.1, hd₀ ▸ hrest.2.1, hrest.2.2⟩)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hrest h.2),
          ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hrest ⟨h.2.1, hd₀ ▸ h.2.2.1, h.2.2.2⟩)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hlt h.1)]
      exact (tsum_eq_zero_iff.2 fun d ↦
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hlt (by omega))).symm
  have hbound_d : ∀ (q' : unitCZCubes f t₀) (a c : Bool) (d ℓ j : ℕ),
      (∑' q : unitCZCubes f t₀,
        if unitCZLevel q.val = unitCZLevel q'.val + (d + 1) ∧ j ≤ ℓ ∧
            ℓ < unitCZLevel q'.val + (d + 1) ∧ j < unitCZLevel q'.val then
          ((2 : ℝ≥0∞) ^ j * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
            (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBad f q'.val y‖ₑ)
        else 0) ≤
      if j < unitCZLevel q'.val ∧ j ≤ ℓ ∧ ℓ < unitCZLevel q'.val + (d + 1) then
        (ENNReal.ofReal (4 * t₀) * (∫⁻ y in unitCZInterval q'.val, ‖unitCZBad f q'.val y‖ₑ)) *
          ENNReal.ofReal ((2 : ℝ) ^ j * (2 : ℝ) ^ (-((unitCZLevel q'.val + (d + 1) : ℕ) : ℤ)))
      else 0 := fun q' a c d ℓ j ↦ by
    by_cases hcond : j < unitCZLevel q'.val ∧ j ≤ ℓ ∧ ℓ < unitCZLevel q'.val + (d + 1)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      let J_sub : unitCZCubes f t₀ → Set ℝ := fun q ↦
        if unitCZLevel q.val = unitCZLevel q'.val + (d + 1) ∧
            walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val ⊆ unitCZInterval q'.val then
          walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val
        else ∅
      have hterm_q : ∀ q : unitCZCubes f t₀,
          (if unitCZLevel q.val = unitCZLevel q'.val + (d + 1) ∧ j ≤ ℓ ∧
              ℓ < unitCZLevel q'.val + (d + 1) ∧ j < unitCZLevel q'.val then
            ((2 : ℝ≥0∞) ^ j * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
              (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBad f q'.val y‖ₑ)
          else 0) ≤
          (2 : ℝ≥0∞) ^ j * ENNReal.ofReal (4 * t₀) *
            ENNReal.ofReal ((2 : ℝ) ^ (-((unitCZLevel q'.val + (d + 1) : ℕ) : ℤ))) *
            (∫⁻ y in J_sub q, ‖unitCZBad f q'.val y‖ₑ) := fun q ↦ by
        by_cases hlev : unitCZLevel q.val = unitCZLevel q'.val + (d + 1)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hlev, hcond.2.1, hcond.2.2, hcond.1⟩)]
          have hℓq : ℓ < unitCZLevel q.val := hlev ▸ hcond.2.2
          have hp_q := unitCZCube_props hf ht₀ q.property
          have hpre_eq : ∃ k' : ℤ,
              walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val =
                dyadicInterval1D (unitCZLevel q.val : ℤ) k' :=
            ⟨_, by
              rw [unitCZInterval_eq_dyadicInterval1D q.val]
              exact walshPairingMap_preimage_dyadicInterval1D_of_le
                hcond.2.1 hℓq hp_q.2.2.2.2.2.1 a c⟩
          obtain ⟨k', hk'⟩ := hpre_eq
          have hsub_disj : walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val ⊆ unitCZInterval
              q'.val ∨
              Disjoint (walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val)
                  (unitCZInterval q'.val) := by
            rw [hk', unitCZInterval_eq_dyadicInterval1D q'.val]
            exact dyadicInterval1D_subset_or_disjoint (by omega)
          rcases hsub_disj with hsub | hdisj
          · have hJ_eq : J_sub q = walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val :=
              ite_eq_left_of_eq_true _ _ (eq_true ⟨hlev, hsub⟩)
            rw [hJ_eq]
            have hbad_q := lintegral_enorm_unitCZBad_le_four_mul hf ht₀ q.property
            rw [hlev] at hbad_q
            calc ((2 : ℝ≥0∞) ^ j * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
                  (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBad f q'.val
                      y‖ₑ)
                ≤ (2 : ℝ≥0∞) ^ j * (ENNReal.ofReal (4 * t₀) *
                    ENNReal.ofReal ((2 : ℝ) ^ (-((unitCZLevel q'.val + (d + 1) : ℕ) : ℤ)))) *
                    (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val,
                      ‖unitCZBad f q'.val y‖ₑ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbad_q zero_le) zero_le
              _ = (2 : ℝ≥0∞) ^ j * ENNReal.ofReal (4 * t₀) *
                    ENNReal.ofReal ((2 : ℝ) ^ (-((unitCZLevel q'.val + (d + 1) : ℕ) : ℤ))) *
                    (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val,
                      ‖unitCZBad f q'.val y‖ₑ) := by ring
          · have hzero : ∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val,
                ‖unitCZBad f q'.val y‖ₑ = 0 :=
              lintegral_eq_zero_of_ae_eq_zero (ae_restrict_of_forall_mem
                ((measurable_walshPairingMap j ℓ a c) (measurableSet_unitCZInterval q.val))
                fun y hy ↦ by
                  dsimp only
                  rw [unitCZBad_eq_zero_of_notMem hf ht₀ q'.property (Set.disjoint_left.1 hdisj hy),
                    eNorm_zero]; rfl)
            rw [hzero, mul_zero]; exact zero_le
        · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hlev h.1)]; exact zero_le
      have hdisj_J : Pairwise (Function.onFun Disjoint J_sub) := fun q₁ q₂ hne ↦ by
        dsimp only [Function.onFun, J_sub]
        by_cases h₁ : unitCZLevel q₁.val = unitCZLevel q'.val + (d + 1) ∧
            walshPairingMap j ℓ a c ⁻¹' unitCZInterval q₁.val ⊆ unitCZInterval q'.val
        · by_cases h₂ : unitCZLevel q₂.val = unitCZLevel q'.val + (d + 1) ∧
              walshPairingMap j ℓ a c ⁻¹' unitCZInterval q₂.val ⊆ unitCZInterval q'.val
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h₁), ite_eq_left_of_eq_true _ _ (eq_true h₂)]
            exact (pairwiseDisjoint_unitCZInterval hf ht₀ q₁.property q₂.property
              (fun h ↦ hne (Subtype.ext h))).preimage (walshPairingMap j ℓ a c)
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h₁), ite_eq_right_of_eq_false _ _ (eq_false h₂)]
            exact disjoint_empty _
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h₁)]; exact empty_disjoint _
      have hmeas_J : ∀ q, MeasurableSet (J_sub q) := fun q ↦ by
        dsimp only [J_sub]
        by_cases h : unitCZLevel q.val = unitCZLevel q'.val + (d + 1) ∧
            walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val ⊆ unitCZInterval q'.val
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
          exact (measurable_walshPairingMap j ℓ a c) (measurableSet_unitCZInterval q.val)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; exact MeasurableSet.empty
      have hlint_sum : (∑' q : unitCZCubes f t₀, ∫⁻ y in J_sub q, ‖unitCZBad f q'.val y‖ₑ) ≤
          ∫⁻ y in unitCZInterval q'.val, ‖unitCZBad f q'.val y‖ₑ := by
        rw [← lintegral_iUnion hmeas_J hdisj_J]
        refine lintegral_mono_set (Set.iUnion_subset fun q ↦ ?_)
        dsimp only [J_sub]
        by_cases h : unitCZLevel q.val = unitCZLevel q'.val + (d + 1) ∧
            walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val ⊆ unitCZInterval q'.val
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact h.2
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; exact Set.empty_subset _
      calc (∑' q : unitCZCubes f t₀, _)
          ≤ ∑' q : unitCZCubes f t₀, (2 : ℝ≥0∞) ^ j * ENNReal.ofReal (4 * t₀) *
              ENNReal.ofReal ((2 : ℝ) ^ (-((unitCZLevel q'.val + (d + 1) : ℕ) : ℤ))) *
              (∫⁻ y in J_sub q, ‖unitCZBad f q'.val y‖ₑ) := tsum_le_tsum hterm_q
        _ = (2 : ℝ≥0∞) ^ j * ENNReal.ofReal (4 * t₀) *
              ENNReal.ofReal ((2 : ℝ) ^ (-((unitCZLevel q'.val + (d + 1) : ℕ) : ℤ))) *
              ∑' q : unitCZCubes f t₀, ∫⁻ y in J_sub q, ‖unitCZBad f q'.val y‖ₑ :=
            ENNReal.tsum_mul_left
        _ ≤ (2 : ℝ≥0∞) ^ j * ENNReal.ofReal (4 * t₀) *
              ENNReal.ofReal ((2 : ℝ) ^ (-((unitCZLevel q'.val + (d + 1) : ℕ) : ℤ))) *
              (∫⁻ y in unitCZInterval q'.val, ‖unitCZBad f q'.val y‖ₑ) :=
            mul_le_mul_of_nonneg_left hlint_sum zero_le
        _ = (ENNReal.ofReal (4 * t₀) * (∫⁻ y in unitCZInterval q'.val, ‖unitCZBad f q'.val y‖ₑ)) *
              ENNReal.ofReal ((2 : ℝ) ^ j *
                (2 : ℝ) ^ (-((unitCZLevel q'.val + (d + 1) : ℕ) : ℤ))) := by
            rw [ENNReal.ofReal_mul (p := (2 : ℝ) ^ j) (by positivity),
              ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
            ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), tsum_eq_zero_iff.2 fun q ↦
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hcond ⟨h.2.2.2, h.2.1, h.2.2.1⟩)]
  have hscalar : ∀ s : ℕ,
      (∑' (d : ℕ) (ℓ : ℕ) (j : ℕ), if j < s ∧ j ≤ ℓ ∧ ℓ < s + (d + 1) then
        ENNReal.ofReal ((2 : ℝ) ^ j * (2 : ℝ) ^ (-((s + (d + 1) : ℕ) : ℤ))) else 0) ≤
      ENNReal.ofReal 4 := fun s ↦ by
    have hswap : ∀ d : ℕ,
        (∑' (ℓ : ℕ) (j : ℕ), if j < s ∧ j ≤ ℓ ∧ ℓ < s + (d + 1) then
          ENNReal.ofReal ((2 : ℝ) ^ j * (2 : ℝ) ^ (-((s + (d + 1) : ℕ) : ℤ))) else 0) =
        ∑ j ∈ Finset.range s, ∑ ℓ ∈ Finset.Ico j (s + (d + 1)),
          ENNReal.ofReal ((2 : ℝ) ^ j * (2 : ℝ) ^ (-((s + (d + 1) : ℕ) : ℤ))) := fun d ↦ by
      rw [tsum_comm, tsum_eq_sum (s := Finset.range s) fun j hj ↦ by
        simp only [Finset.mem_range, not_lt] at hj
        exact tsum_eq_zero_iff.2 fun ℓ ↦
          ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ absurd h.1 (not_lt.2 hj))]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [tsum_eq_sum (s := Finset.Ico j (s + (d + 1))) fun ℓ hℓ ↦ by
        simp only [Finset.mem_Ico, not_and, not_lt] at hℓ
        exact ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h.2.2.not_ge (hℓ h.2.1))]
      exact Finset.sum_congr rfl fun ℓ hℓ ↦
        ite_eq_left_of_eq_true _ _
          (eq_true ⟨Finset.mem_range.1 hj, (Finset.mem_Ico.1 hℓ).1, (Finset.mem_Ico.1 hℓ).2⟩)
    simp_rw [hswap]
    have hd_le : ∀ d : ℕ,
        (∑ j ∈ Finset.range s, ∑ ℓ ∈ Finset.Ico j (s + (d + 1)),
          ENNReal.ofReal ((2 : ℝ) ^ j * (2 : ℝ) ^ (-((s + (d + 1) : ℕ) : ℤ)))) ≤
        2 * ENNReal.ofReal ((2 : ℝ) ^ (-(d + 1 : ℤ))) +
          ENNReal.ofReal (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(d + 1 : ℤ))) := fun d ↦ by
      simp_rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      have hreal : ∑ j ∈ Finset.range s, ((s + (d + 1) - j : ℕ) : ℝ) *
            ((2 : ℝ) ^ j * (2 : ℝ) ^ (-((s + (d + 1) : ℕ) : ℤ))) ≤
          2 * (2 : ℝ) ^ (-(d + 1 : ℤ)) + ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(d + 1 : ℤ)) := by
        have hsplit : ∀ j ∈ Finset.range s,
            ((s + (d + 1) - j : ℕ) : ℝ) *
              ((2 : ℝ) ^ j * (2 : ℝ) ^ (-((s + (d + 1) : ℕ) : ℤ))) =
            (((s - j : ℕ) : ℝ) * ((2 : ℝ) ^ j / (2 : ℝ) ^ s)) * (2 : ℝ) ^ (-(d + 1 : ℤ)) +
            ((2 : ℝ) ^ j / (2 : ℝ) ^ s) * (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(d + 1 : ℤ))) := by
          intro j hj
          have hj_lt : j < s := Finset.mem_range.1 hj
          have hsub_nat : s + (d + 1) - j = (s - j) + (d + 1) := by omega
          have hpow : (2 : ℝ) ^ (-((s + (d + 1) : ℕ) : ℤ)) =
              ((2 : ℝ) ^ s)⁻¹ * (2 : ℝ) ^ (-(d + 1 : ℤ)) := by
            push_cast; rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ two_ne_zero]
            congr 1; ring
          rw [hsub_nat, Nat.cast_add, hpow]; ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right (sum_range_sub_mul_two_pow_div_le s)
            (zpow_nonneg zero_le_two _)
        · exact (mul_le_mul_of_nonneg_right (sum_range_two_pow_div_le s) (mul_nonneg
            (Nat.cast_nonneg (d + 1)) (zpow_nonneg zero_le_two (-(d + 1 : ℤ))))).trans_eq
            (one_mul _)
      calc ENNReal.ofReal _
          ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (-(d + 1 : ℤ)) +
              ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(d + 1 : ℤ))) := ENNReal.ofReal_le_ofReal hreal
        _ = 2 * ENNReal.ofReal ((2 : ℝ) ^ (-(d + 1 : ℤ))) +
              ENNReal.ofReal (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(d + 1 : ℤ))) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    calc (∑' d : ℕ, _)
        ≤ ∑' d : ℕ, (2 * ENNReal.ofReal ((2 : ℝ) ^ (-(d + 1 : ℤ))) +
            ENNReal.ofReal (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(d + 1 : ℤ)))) := tsum_le_tsum hd_le
      _ = 2 * (∑' d : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(d + 1 : ℤ)))) +
            ∑' d : ℕ, ENNReal.ofReal (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(d + 1 : ℤ))) := by
          rw [tsum_add, ENNReal.tsum_mul_left]
      _ = ENNReal.ofReal 4 := by
          rw [tsum_ofReal_inv_two_pow_succ, tsum_ofReal_succ_mul_inv_two_pow_succ]
          norm_num
  have hq'_step : ∀ q' : unitCZCubes f t₀, ∀ a c : Bool,
      (∑' (ℓ : ℕ) (j : ℕ) (q : unitCZCubes f t₀),
        if unitCZLevel q'.val < unitCZLevel q.val ∧ j ≤ ℓ ∧ ℓ < unitCZLevel q.val ∧
            j < unitCZLevel q'.val then
          ((2 : ℝ≥0∞) ^ j * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
            (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBad f q'.val y‖ₑ)
        else 0) ≤
      ENNReal.ofReal 4 * (ENNReal.ofReal (4 * t₀) *
        (∫⁻ y in unitCZInterval q'.val, ‖unitCZBad f q'.val y‖ₑ)) := fun q' a c ↦ by
    simp_rw [hinner_d q' a c]
    conv_lhs =>
      arg 1; ext ℓ
      rw [tsum_comm]
    rw [tsum_comm]
    have hpull : ∀ (d ℓ j : ℕ),
        (if j < unitCZLevel q'.val ∧ j ≤ ℓ ∧ ℓ < unitCZLevel q'.val + (d + 1) then
          (ENNReal.ofReal (4 * t₀) * (∫⁻ y in unitCZInterval q'.val, ‖unitCZBad f q'.val y‖ₑ)) *
            ENNReal.ofReal ((2 : ℝ) ^ j *
              (2 : ℝ) ^ (-((unitCZLevel q'.val + (d + 1) : ℕ) : ℤ)))
        else 0) =
        (ENNReal.ofReal (4 * t₀) * (∫⁻ y in unitCZInterval q'.val, ‖unitCZBad f q'.val y‖ₑ)) *
          (if j < unitCZLevel q'.val ∧ j ≤ ℓ ∧ ℓ < unitCZLevel q'.val + (d + 1) then
            ENNReal.ofReal ((2 : ℝ) ^ j *
              (2 : ℝ) ^ (-((unitCZLevel q'.val + (d + 1) : ℕ) : ℤ))) else 0) :=
      fun d ℓ j ↦ by
        by_cases h : j < unitCZLevel q'.val ∧ j ≤ ℓ ∧ ℓ < unitCZLevel q'.val + (d + 1) <;>
          simp [h]
    calc (∑' (d : ℕ) (ℓ : ℕ) (j : ℕ), _)
        ≤ ∑' (d : ℕ) (ℓ : ℕ) (j : ℕ),
            if j < unitCZLevel q'.val ∧ j ≤ ℓ ∧ ℓ < unitCZLevel q'.val + (d + 1) then
              (ENNReal.ofReal (4 * t₀) * (∫⁻ y in unitCZInterval q'.val, ‖unitCZBad f q'.val y‖ₑ)) *
                ENNReal.ofReal ((2 : ℝ) ^ j *
                  (2 : ℝ) ^ (-((unitCZLevel q'.val + (d + 1) : ℕ) : ℤ)))
            else 0 :=
          tsum_le_tsum fun d ↦ tsum_le_tsum fun ℓ ↦ tsum_le_tsum fun j ↦ hbound_d q' a c d ℓ j
      _ = (ENNReal.ofReal (4 * t₀) * (∫⁻ y in unitCZInterval q'.val, ‖unitCZBad f q'.val y‖ₑ)) *
            ∑' (d : ℕ) (ℓ : ℕ) (j : ℕ),
              if j < unitCZLevel q'.val ∧ j ≤ ℓ ∧ ℓ < unitCZLevel q'.val + (d + 1) then
                ENNReal.ofReal ((2 : ℝ) ^ j *
                  (2 : ℝ) ^ (-((unitCZLevel q'.val + (d + 1) : ℕ) : ℤ))) else 0 := by
          simp_rw [hpull, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal (4 * t₀) *
            (∫⁻ y in unitCZInterval q'.val, ‖unitCZBad f q'.val y‖ₑ)) := by
          rw [mul_comm (ENNReal.ofReal 4)]
          exact mul_le_mul_of_nonneg_left (hscalar (unitCZLevel q'.val)) zero_le
  calc (∑' (q' : unitCZCubes f t₀) (a : Bool) (c : Bool) (ℓ : ℕ) (j : ℕ) (q : unitCZCubes f t₀), _)
      ≤ ∑' (q' : unitCZCubes f t₀) (a : Bool) (c : Bool), ENNReal.ofReal 4 *
          (ENNReal.ofReal (4 * t₀) * (∫⁻ y in unitCZInterval q'.val, ‖unitCZBad f q'.val y‖ₑ)) :=
        tsum_le_tsum fun q' ↦ tsum_le_tsum fun a ↦ tsum_le_tsum fun c ↦ hq'_step q' a c
    _ = ENNReal.ofReal (64 * t₀) *
          ∑' q' : unitCZCubes f t₀, ∫⁻ y in unitCZInterval q'.val, ‖unitCZBad f q'.val y‖ₑ := by
        simp_rw [tsum_bool]
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun q' ↦ ?_
        have h4 : (2 : ℝ≥0∞) * 2 * ENNReal.ofReal 4 = ENNReal.ofReal 16 := by
          rw [show (2 : ℝ≥0∞) * 2 = ENNReal.ofReal 4 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]; norm_num
        calc (ENNReal.ofReal 4 * (ENNReal.ofReal (4 * t₀) *
                (∫⁻ y in unitCZInterval q'.val, ‖unitCZBad f q'.val y‖ₑ)) +
              ENNReal.ofReal 4 * (ENNReal.ofReal (4 * t₀) *
                (∫⁻ y in unitCZInterval q'.val, ‖unitCZBad f q'.val y‖ₑ))) +
              (ENNReal.ofReal 4 * (ENNReal.ofReal (4 * t₀) *
                (∫⁻ y in unitCZInterval q'.val, ‖unitCZBad f q'.val y‖ₑ)) +
              ENNReal.ofReal 4 * (ENNReal.ofReal (4 * t₀) *
                (∫⁻ y in unitCZInterval q'.val, ‖unitCZBad f q'.val y‖ₑ)))
            = ((2 : ℝ≥0∞) * 2 * ENNReal.ofReal 4) * ENNReal.ofReal (4 * t₀) *
                (∫⁻ y in unitCZInterval q'.val, ‖unitCZBad f q'.val y‖ₑ) := by ring
          _ = ENNReal.ofReal (64 * t₀) *
                (∫⁻ y in unitCZInterval q'.val, ‖unitCZBad f q'.val y‖ₑ) := by
              rw [h4, ← ENNReal.ofReal_mul (by norm_num)]; congr 2; ring
    _ ≤ ENNReal.ofReal (128 * t₀) * (∫⁻ y in Set.Ico (0 : ℝ) 1, ‖f y‖ₑ) := by
        calc ENNReal.ofReal (64 * t₀) *
                ∑' q' : unitCZCubes f t₀, ∫⁻ y in unitCZInterval q'.val, ‖unitCZBad f q'.val y‖ₑ
            ≤ ENNReal.ofReal (64 * t₀) * (2 * ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖f y‖ₑ) :=
              mul_le_mul_of_nonneg_left (tsum_lintegral_enorm_unitCZBad_le hf ht₀) zero_le
          _ = ENNReal.ofReal (128 * t₀) * (∫⁻ y in Set.Ico (0 : ℝ) 1, ‖f y‖ₑ) := by
              rw [← mul_assoc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 2; ring

private lemma setLIntegral_badPairingSeries_le {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    {t₀ : ℝ} (ht₀ : ∫ x in Set.Ico (0 : ℝ) 1, |f x| < t₀) :
    ∫⁻ x in Set.Ico (0 : ℝ) 1 \ ⋃ q ∈ unitCZCubes f t₀, unitCZInterval q,
        badPairingSeries f t₀ x ≤
      ENNReal.ofReal (192 * t₀) * (∫⁻ y in Set.Ico (0 : ℝ) 1, ‖f y‖ₑ) := by
  classical
  have : Countable (unitCZCubes f t₀) := (Set.to_countable _).to_subtype
  have ht₀_pos : 0 < t₀ :=
    (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ abs_nonneg _).trans_lt ht₀
  let I_f := ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖f y‖ₑ
  let F : ℕ → ℕ → Bool → Bool → unitCZCubes f t₀ → unitCZCubes f t₀ → ℝ≥0∞ :=
    fun ℓ j a c q q' ↦
      if j ≤ ℓ ∧ ℓ < unitCZLevel q.val ∧ j < unitCZLevel q'.val then
        ((2 : ℝ≥0∞) ^ j * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
          (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBad f q'.val y‖ₑ)
      else 0
  have hmain := setLIntegral_badPairingSeries_le_mainTerm hf ht₀
  have hsplit : (∑' (ℓ : ℕ) (j : ℕ) (a : Bool) (c : Bool) (q : unitCZCubes f t₀)
        (q' : unitCZCubes f t₀), F ℓ j a c q q') =
      (∑' (q : unitCZCubes f t₀) (a : Bool) (c : Bool) (ℓ : ℕ) (j : ℕ) (q' : unitCZCubes f t₀),
        if unitCZLevel q.val ≤ unitCZLevel q'.val then F ℓ j a c q q' else 0) +
      (∑' (q' : unitCZCubes f t₀) (a : Bool) (c : Bool) (ℓ : ℕ) (j : ℕ) (q : unitCZCubes f t₀),
        if unitCZLevel q'.val < unitCZLevel q.val then F ℓ j a c q q' else 0) := by
    have hsum2 : (∑' (ℓ : ℕ) (j : ℕ) (a : Bool) (c : Bool) (q : unitCZCubes f t₀)
          (q' : unitCZCubes f t₀), F ℓ j a c q q') =
        (∑' (ℓ : ℕ) (j : ℕ) (a : Bool) (c : Bool) (q : unitCZCubes f t₀) (q' : unitCZCubes f t₀),
          if unitCZLevel q.val ≤ unitCZLevel q'.val then F ℓ j a c q q' else 0) +
        (∑' (ℓ : ℕ) (j : ℕ) (a : Bool) (c : Bool) (q : unitCZCubes f t₀) (q' : unitCZCubes f t₀),
          if unitCZLevel q'.val < unitCZLevel q.val then F ℓ j a c q q' else 0) := by
      simp_rw [← tsum_add]
      refine tsum_congr fun ℓ ↦ tsum_congr fun j ↦ tsum_congr fun a ↦
        tsum_congr fun c ↦ tsum_congr fun q ↦ tsum_congr fun q' ↦ ?_
      rcases le_or_gt (unitCZLevel q.val) (unitCZLevel q'.val) with hle | hlt
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hle),
          ite_eq_right_of_eq_false _ _ (eq_false (not_lt_of_ge hle)), add_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_le_of_gt hlt)),
          ite_eq_left_of_eq_true _ _ (eq_true hlt), zero_add]
    rw [hsum2]; congr 1
    · rw [tsum_congr fun ℓ ↦ tsum_congr fun j ↦ tsum_congr fun a ↦ tsum_comm]
      rw [tsum_congr fun ℓ ↦ tsum_congr fun j ↦ tsum_comm]
      rw [tsum_congr fun ℓ ↦ tsum_comm]
      rw [tsum_comm]
      refine tsum_congr fun q ↦ ?_
      rw [tsum_congr fun ℓ ↦ tsum_comm]
      rw [tsum_comm]
      refine tsum_congr fun a ↦ ?_
      rw [tsum_congr fun ℓ ↦ tsum_comm]
      rw [tsum_comm]
    · rw [tsum_congr fun ℓ ↦ tsum_congr fun j ↦ tsum_congr fun a ↦
        tsum_congr fun c ↦ tsum_comm]
      rw [tsum_congr fun ℓ ↦ tsum_congr fun j ↦ tsum_congr fun a ↦ tsum_comm]
      rw [tsum_congr fun ℓ ↦ tsum_congr fun j ↦ tsum_comm]
      rw [tsum_congr fun ℓ ↦ tsum_comm]
      rw [tsum_comm]
      refine tsum_congr fun q' ↦ ?_
      rw [tsum_congr fun ℓ ↦ tsum_comm]
      rw [tsum_comm]
      refine tsum_congr fun a ↦ ?_
      rw [tsum_congr fun ℓ ↦ tsum_comm]
      rw [tsum_comm]
  have hA_eq : (∑' (q : unitCZCubes f t₀) (a : Bool) (c : Bool) (ℓ : ℕ) (j : ℕ)
      (q' : unitCZCubes f t₀), if unitCZLevel q.val ≤
          unitCZLevel q'.val then F ℓ j a c q q' else 0) =
      ∑' (q : unitCZCubes f t₀) (a : Bool) (c : Bool) (ℓ : ℕ) (j : ℕ) (q' : unitCZCubes f t₀),
        if unitCZLevel q.val ≤ unitCZLevel q'.val ∧ j ≤ ℓ ∧ ℓ < unitCZLevel q.val ∧
            j < unitCZLevel q'.val then
          ((2 : ℝ≥0∞) ^ j * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
            (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBad f q'.val y‖ₑ)
        else 0 := by
    refine tsum_congr fun q ↦ tsum_congr fun a ↦ tsum_congr fun c ↦ tsum_congr fun ℓ ↦
      tsum_congr fun j ↦ tsum_congr fun q' ↦ ?_
    by_cases h1 : unitCZLevel q.val ≤ unitCZLevel q'.val
    · by_cases h2 : j ≤ ℓ ∧ ℓ < unitCZLevel q.val ∧ j < unitCZLevel q'.val
      · simp only [F, h1, h2, and_self, ↓reduceIte]
      · simp only [F, h1, h2, and_false, ↓reduceIte]
    · simp only [h1, false_and, ↓reduceIte]
  have hB_eq : (∑' (q' : unitCZCubes f t₀) (a : Bool) (c : Bool) (ℓ : ℕ) (j : ℕ)
      (q : unitCZCubes f t₀), if unitCZLevel q'.val < unitCZLevel q.val then F ℓ j a c q q' else
          0) =
      ∑' (q' : unitCZCubes f t₀) (a : Bool) (c : Bool) (ℓ : ℕ) (j : ℕ) (q : unitCZCubes f t₀),
        if unitCZLevel q'.val < unitCZLevel q.val ∧ j ≤ ℓ ∧ ℓ < unitCZLevel q.val ∧
            j < unitCZLevel q'.val then
          ((2 : ℝ≥0∞) ^ j * (∫⁻ z in unitCZInterval q.val, ‖unitCZBad f q.val z‖ₑ)) *
            (∫⁻ y in walshPairingMap j ℓ a c ⁻¹' unitCZInterval q.val, ‖unitCZBad f q'.val y‖ₑ)
        else 0 := by
    refine tsum_congr fun q' ↦ tsum_congr fun a ↦ tsum_congr fun c ↦ tsum_congr fun ℓ ↦
      tsum_congr fun j ↦ tsum_congr fun q ↦ ?_
    by_cases h1 : unitCZLevel q'.val < unitCZLevel q.val
    · by_cases h2 : j ≤ ℓ ∧ ℓ < unitCZLevel q.val ∧ j < unitCZLevel q'.val
      · simp only [F, h1, h2, and_self, ↓reduceIte]
      · simp only [F, h1, h2, and_false, ↓reduceIte]
    · simp only [h1, false_and, ↓reduceIte]
  have hA : (∑' (q : unitCZCubes f t₀) (a : Bool) (c : Bool) (ℓ : ℕ) (j : ℕ)
      (q' : unitCZCubes f t₀), if unitCZLevel q.val ≤
          unitCZLevel q'.val then F ℓ j a c q q' else 0) ≤
      ENNReal.ofReal (64 * t₀) * I_f := hA_eq ▸ badPairing_caseA_le hf ht₀
  have hB : (∑' (q' : unitCZCubes f t₀) (a : Bool) (c : Bool) (ℓ : ℕ) (j : ℕ)
      (q : unitCZCubes f t₀), if unitCZLevel q'.val < unitCZLevel q.val then F ℓ j a c q q' else
          0) ≤
      ENNReal.ofReal (128 * t₀) * I_f := hB_eq ▸ badPairing_caseB_le hf ht₀
  calc ∫⁻ x in Set.Ico (0 : ℝ) 1 \ ⋃ q ∈ unitCZCubes f t₀, unitCZInterval q,
          badPairingSeries f t₀ x
      ≤ _ := hmain
    _ = _ := hsplit
    _ ≤ ENNReal.ofReal (64 * t₀) * I_f + ENNReal.ofReal (128 * t₀) * I_f := add_le_add hA hB
    _ = ENNReal.ofReal (192 * t₀) * I_f := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring

private lemma rodin_bad_part_bound {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume) {t : ℝ} (ht : 0 < t)
    (ht₀ : ∫ x in Set.Ico (0 : ℝ) 1, |f x| < t / 128) :
    let t₀ := t / 128
    ENNReal.ofReal t *
        volume {x ∈ Set.Ico (0 : ℝ) 1 |
          ENNReal.ofReal (t / 2) < walshStrongCesaroMaximal (unitCZBadSum f t₀) x} ≤
      ENNReal.ofReal 152 * (∫⁻ y in Set.Ico (0 : ℝ) 1, ‖f y‖ₑ) := by
  intro t₀
  let I_f := ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖f y‖ₑ
  let Ω : Set ℝ := ⋃ q ∈ unitCZCubes f t₀, unitCZInterval q
  let S : Set ℝ := Set.Ico (0 : ℝ) 1 \ Ω
  let E_bad := {x ∈ Set.Ico (0 : ℝ) 1 |
    ENNReal.ofReal (t / 2) < walshStrongCesaroMaximal (unitCZBadSum f t₀) x}
  have hsub : E_bad ⊆ Ω ∪ (S ∩ {x | ENNReal.ofReal (t ^ 2 / 16) ≤ badPairingSeries f t₀ x}) := by
    rintro x ⟨hxIco, hx_gt⟩
    by_cases hxΩ : x ∈ Ω
    · exact Or.inl hxΩ
    · refine Or.inr ⟨⟨hxIco, hxΩ⟩, ?_⟩
      obtain ⟨m, hm⟩ := exists_dyadicBlock_sq_gt_of_lt_walshStrongCesaroMaximal (half_pos ht) hx_gt
      have hsq1 : ENNReal.ofReal ((t / 2) ^ 2 / 2) <
          ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹ *
            ∑ k ∈ Finset.range (2 ^ m), walshFunPartialSum (unitCZBadSum f t₀) k x ^ 2) :=
        (ENNReal.ofReal_lt_ofReal_iff ((by positivity : 0 < (t / 2) ^ 2 / 2).trans hm)).2 hm
      have hlt :=
        hsq1.trans_le (inv_two_pow_sum_sq_unitCZBadSum_le_badPairingSeries hf ht₀ m hxIco hxΩ)
      by_contra hnot
      have hlt' : badPairingSeries f t₀ x < ENNReal.ofReal (t ^ 2 / 16) := not_le.1 hnot
      have h2_le : 2 * badPairingSeries f t₀ x ≤ ENNReal.ofReal ((t / 2) ^ 2 / 2) := by
        calc 2 * badPairingSeries f t₀ x
            ≤ 2 * ENNReal.ofReal (t ^ 2 / 16) := mul_le_mul_of_nonneg_left hlt'.le zero_le
          _ = ENNReal.ofReal (2 * (t ^ 2 / 16)) := by
              rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_mul zero_le_two]
          _ = ENNReal.ofReal ((t / 2) ^ 2 / 2) := by congr 1; ring
      exact not_lt_of_ge h2_le hlt
  have hΩ_bound : ENNReal.ofReal t * volume Ω ≤ ENNReal.ofReal 128 * I_f := by
    have hcz := mul_volume_biUnion_unitCZInterval_le hf ht₀
    calc ENNReal.ofReal t * volume Ω
        = ENNReal.ofReal 128 * (ENNReal.ofReal t₀ * volume Ω) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; congr 2; dsimp [t₀]; ring
      _ ≤ ENNReal.ofReal 128 * ENNReal.ofReal (∫ x in Set.Ico (0 : ℝ) 1, |f x|) :=
          mul_le_mul_of_nonneg_left hcz zero_le
      _ = ENNReal.ofReal 128 * I_f := by
          dsimp only [I_f]; congr 1; simp_rw [← ofReal_norm]
          rw [← ofReal_integral_eq_lintegral_ofReal hf.norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)]
          simp [Real.norm_eq_abs]
  have hS_bound : ENNReal.ofReal t *
      volume (S ∩ {x | ENNReal.ofReal (t ^ 2 / 16) ≤ badPairingSeries f t₀ x}) ≤
      ENNReal.ofReal 24 * I_f := by
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := volume.restrict S)
      (measurable_badPairingSeries f t₀).aemeasurable (ENNReal.ofReal (t ^ 2 / 16))
    rw [Measure.restrict_apply
      (measurableSet_le measurable_const (measurable_badPairingSeries f t₀)), Set.inter_comm]
      at hmarkov
    have h1 := hmarkov.trans (setLIntegral_badPairingSeries_le hf ht₀)
    calc ENNReal.ofReal t *
            volume (S ∩ {x | ENNReal.ofReal (t ^ 2 / 16) ≤ badPairingSeries f t₀ x})
        = ENNReal.ofReal (16 / t) *
            (ENNReal.ofReal (t ^ 2 / 16) *
              volume (S ∩ {x | ENNReal.ofReal (t ^ 2 / 16) ≤ badPairingSeries f t₀ x})) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
      _ ≤ ENNReal.ofReal (16 / t) * (ENNReal.ofReal (192 * t₀) * I_f) :=
          mul_le_mul_of_nonneg_left h1 zero_le
      _ = ENNReal.ofReal 24 * I_f := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; dsimp [t₀]
          field_simp; norm_num
  calc ENNReal.ofReal t * volume E_bad
      ≤ ENNReal.ofReal t *
          (volume Ω + volume (S ∩ {x | ENNReal.ofReal (t ^ 2 / 16) ≤ badPairingSeries f t₀ x})) :=
        mul_le_mul_of_nonneg_left ((measure_mono hsub).trans (measure_union_le _ _)) zero_le
    _ = ENNReal.ofReal t * volume Ω + ENNReal.ofReal t *
          volume (S ∩ {x | ENNReal.ofReal (t ^ 2 / 16) ≤ badPairingSeries f t₀ x}) :=
        mul_add _ _ _
    _ ≤ ENNReal.ofReal 128 * I_f + ENNReal.ofReal 24 * I_f := add_le_add hΩ_bound hS_bound
    _ = ENNReal.ofReal 152 * I_f := by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

end BadPartPairing

section RodinWeakType

/-- **Rodin's weak-type `(1, 1)` inequality**: for every
`AEMeasurable` function `f` on `[0, 1)` and `t > 0`,
`ENNReal.ofReal t * volume {x ∈ Set.Ico 0 1 | ENNReal.ofReal t < walshStrongCesaroMaximal f x} ≤
ENNReal.ofReal 1024 * ∫⁻ y in Set.Ico 0 1, ‖f y‖ₑ`. -/
theorem mul_volume_walshStrongCesaroMaximal_gt_le {f : ℝ → ℝ}
    (hf_meas : AEMeasurable f (volume.restrict (Set.Ico (0 : ℝ) 1)))
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t *
        volume {x ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal t < walshStrongCesaroMaximal f x} ≤
      ENNReal.ofReal 1024 * ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖f y‖ₑ := by
  let I_f := ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖f y‖ₑ
  change _ ≤ ENNReal.ofReal 1024 * I_f
  by_cases hfin : I_f = ∞
  · rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by norm_num)).ne']
    exact le_top
  · have hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume :=
      ⟨hf_meas.aestronglyMeasurable, Ne.lt_top hfin⟩
    have hlint_eq : I_f = ENNReal.ofReal (∫ x in Set.Ico (0 : ℝ) 1, |f x|) := by
      dsimp only [I_f]; simp_rw [← ofReal_norm]
      rw [← ofReal_integral_eq_lintegral_ofReal hf.norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      simp [Real.norm_eq_abs]
    by_cases ht_le : t / 128 ≤ ∫ x in Set.Ico (0 : ℝ) 1, |f x|
    · have hvol : volume {x ∈ Set.Ico (0 : ℝ) 1 |
          ENNReal.ofReal t < walshStrongCesaroMaximal f x} ≤ 1 :=
        (measure_mono (fun x (hx : x ∈ {x ∈ Set.Ico (0 : ℝ) 1 |
          ENNReal.ofReal t < walshStrongCesaroMaximal f x}) ↦ hx.1)).trans
          (by rw [Real.volume_Ico]; simp)
      calc ENNReal.ofReal t * volume {x ∈ Set.Ico (0 : ℝ) 1 |
              ENNReal.ofReal t < walshStrongCesaroMaximal f x}
          ≤ ENNReal.ofReal t * 1 := mul_le_mul_of_nonneg_left hvol zero_le
        _ = ENNReal.ofReal 128 * ENNReal.ofReal (t / 128) := by
            rw [mul_one, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
        _ ≤ ENNReal.ofReal 1024 * I_f := by
            rw [hlint_eq]
            exact mul_le_mul (ENNReal.ofReal_le_ofReal (by norm_num))
              (ENNReal.ofReal_le_ofReal ht_le) zero_le zero_le
    · push Not at ht_le
      let t₀ := t / 128
      let fLift : (Fin 1 → ℝ) → ℝ := fun y ↦ (Set.Ico (0 : ℝ) 1).indicator f (y 0)
      have hfLift_int : Integrable fLift volume :=
        ((volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_emb
          (MeasurableEquiv.measurableEmbedding _)).2
          ((integrable_indicator_iff measurableSet_Ico).2 hf)
      have hg_int : IntegrableOn (unitCZGood f t₀) (Set.Ico (0 : ℝ) 1) volume := by
        have hg_eq : unitCZGood f t₀ =
            TauCeti.calderonZygmundGood fLift (ENNReal.ofReal t₀) ∘
              (MeasurableEquiv.funUnique (Fin 1) ℝ).symm := funext (unitCZGood_def f t₀)
        rw [hg_eq]
        exact ((volume_preserving_funUnique (Fin 1) ℝ).symm.integrable_comp_emb
          (MeasurableEquiv.measurableEmbedding _) |>.2
          (TauCeti.integrable_calderonZygmundGood hfLift_int (ENNReal.ofReal t₀))).integrableOn
      have hb_int : IntegrableOn (unitCZBadSum f t₀) (Set.Ico (0 : ℝ) 1) volume :=
        (integrable_unitCZBadSum hf t₀).integrableOn
      have hsub : {x ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal t < walshStrongCesaroMaximal f x} ⊆
          {x ∈ Set.Ico (0 : ℝ) 1 |
              ENNReal.ofReal (t / 2) < walshStrongCesaroMaximal (unitCZGood f t₀) x} ∪
            {x ∈ Set.Ico (0 : ℝ) 1 |
              ENNReal.ofReal (t / 2) < walshStrongCesaroMaximal (unitCZBadSum f t₀) x} := by
        rintro x ⟨hxIco, hx_gt⟩
        have hcongr_ps : ∀ k, walshFunPartialSum f k x =
            walshFunPartialSum (fun y ↦ unitCZGood f t₀ y + unitCZBadSum f t₀ y) k x := fun k ↦
          walshFunPartialSum_congr_ae (ae_restrict_of_forall_mem measurableSet_Ico fun y hy ↦ by
            rw [unitCZBadSum_eq_indicator_sub_unitCZGood, Set.indicator_of_mem hy]; ring) k x
        have hle_sum : walshStrongCesaroMaximal f x ≤
            walshStrongCesaroMaximal (unitCZGood f t₀) x +
              walshStrongCesaroMaximal (unitCZBadSum f t₀) x := by
          calc walshStrongCesaroMaximal f x
              = walshStrongCesaroMaximal (fun y ↦ unitCZGood f t₀ y + unitCZBadSum f t₀ y) x := by
                simp only [walshStrongCesaroMaximal_def, hcongr_ps]
            _ ≤ walshStrongCesaroMaximal (unitCZGood f t₀) x +
                  walshStrongCesaroMaximal (unitCZBadSum f t₀) x :=
                walshStrongCesaroMaximal_add_le hg_int hb_int x
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, hxIco, true_and, not_or, not_lt] at hnot
        have hsum_le : walshStrongCesaroMaximal (unitCZGood f t₀) x +
            walshStrongCesaroMaximal (unitCZBadSum f t₀) x ≤ ENNReal.ofReal t := by
          calc _ ≤ ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := add_le_add hnot.1 hnot.2
            _ = ENNReal.ofReal t := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
        exact not_lt_of_ge (hle_sum.trans hsum_le) hx_gt
      have hgood : ENNReal.ofReal t * volume {x ∈ Set.Ico (0 : ℝ) 1 |
            ENNReal.ofReal (t / 2) < walshStrongCesaroMaximal (unitCZGood f t₀) x} ≤
          ENNReal.ofReal (1 / 2) * I_f := by
        have hgood0 := mul_volume_walshStrongCesaroMaximal_unitCZGood_gt_le hf
          (by dsimp [t₀]; positivity : 0 < t₀) (by dsimp [t₀]; linarith : 4 * t₀ < t / 2)
        have hstep : ENNReal.ofReal (t ^ 2 / 32) * volume {x ∈ Set.Ico (0 : ℝ) 1 |
              ENNReal.ofReal (t / 2) < walshStrongCesaroMaximal (unitCZGood f t₀) x} ≤
            ENNReal.ofReal (2 * t₀) * I_f := by
          rw [hlint_eq]
          refine (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le).trans hgood0
          dsimp [t₀]; nlinarith [sq_nonneg t]
        calc ENNReal.ofReal t * volume {x ∈ Set.Ico (0 : ℝ) 1 |
                ENNReal.ofReal (t / 2) < walshStrongCesaroMaximal (unitCZGood f t₀) x}
            = ENNReal.ofReal (32 / t) * (ENNReal.ofReal (t ^ 2 / 32) *
                volume {x ∈ Set.Ico (0 : ℝ) 1 |
                  ENNReal.ofReal (t / 2) < walshStrongCesaroMaximal (unitCZGood f t₀) x}) := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
          _ ≤ ENNReal.ofReal (32 / t) * (ENNReal.ofReal (2 * t₀) * I_f) :=
                mul_le_mul_of_nonneg_left hstep zero_le
          _ = ENNReal.ofReal (1 / 2) * I_f := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
                congr 2; dsimp [t₀]; field_simp; ring
      have hbad : ENNReal.ofReal t * volume {x ∈ Set.Ico (0 : ℝ) 1 |
            ENNReal.ofReal (t / 2) < walshStrongCesaroMaximal (unitCZBadSum f t₀) x} ≤
          ENNReal.ofReal 152 * I_f := by
        simpa only [I_f] using rodin_bad_part_bound hf ht ht_le
      calc ENNReal.ofReal t *
              volume {x ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal t < walshStrongCesaroMaximal f x}
          ≤ ENNReal.ofReal t * (volume {x ∈ Set.Ico (0 : ℝ) 1 |
                ENNReal.ofReal (t / 2) < walshStrongCesaroMaximal (unitCZGood f t₀) x} +
              volume {x ∈ Set.Ico (0 : ℝ) 1 |
                ENNReal.ofReal (t / 2) < walshStrongCesaroMaximal (unitCZBadSum f t₀) x}) :=
            mul_le_mul_of_nonneg_left ((measure_mono hsub).trans (measure_union_le _ _)) zero_le
        _ = ENNReal.ofReal t * volume {x ∈ Set.Ico (0 : ℝ) 1 |
                ENNReal.ofReal (t / 2) < walshStrongCesaroMaximal (unitCZGood f t₀) x} +
              ENNReal.ofReal t * volume {x ∈ Set.Ico (0 : ℝ) 1 |
                ENNReal.ofReal (t / 2) < walshStrongCesaroMaximal (unitCZBadSum f t₀) x} :=
            mul_add _ _ _
        _ ≤ ENNReal.ofReal (1 / 2) * I_f + ENNReal.ofReal 152 * I_f := add_le_add hgood hbad
        _ ≤ ENNReal.ofReal 1024 * I_f := by
            rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            gcongr; norm_num

end RodinWeakType

section Witnesses

/-- Positive witness: `walshStrongCesaroMaximal (walshFun 0) x = 1` for every `x : ℝ`. -/
theorem walshStrongCesaroMaximal_walshFun_zero_eq_one (x : ℝ) :
    walshStrongCesaroMaximal (walshFun 0) x = 1 := by
  have hps : ∀ k, 1 ≤ k → walshFunPartialSum (walshFun 0) k x = 1 := fun k hk ↦ by
    rw [walshFunPartialSum_def]
    have hcoeff : ∀ j ∈ Finset.range k, walshCoeff (walshFun 0) j * walshFun j x =
        if j = 0 then 1 else 0 := fun j _ ↦ by
      rw [walshCoeff_walshFun]
      by_cases h0 : j = 0
      · subst h0; simp [walshFun_zero]
      · simp [h0, Ne.symm h0]
    rw [Finset.sum_congr rfl hcoeff, Finset.sum_eq_single 0
      (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_range.2 hk) h)]
    simp
  rw [walshStrongCesaroMaximal_def]
  refine le_antisymm (iSup₂_le fun n hn ↦ ?_) ?_
  · have hsum : ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum (walshFun 0) k x| = (n : ℝ) := by
      have hcongr : ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum (walshFun 0) k x| =
          ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hps k (Finset.mem_Icc.1 hk).1, abs_one]
      rw [hcongr, Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul,
        mul_one]
    have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    rw [hsum, inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
  · refine le_iSup₂_of_le 1 le_rfl ?_
    simp [hps 1 le_rfl]

/-- Sanity witness on `w_0 = 1`: `walshStrongCesaroMaximal (walshFun 0) x ≤ 1` for every `x`,
with unit superlevel measure for `t < 1` compatible with Rodin's weak-type `(1, 1)` bound. -/
theorem walshStrongCesaroMaximal_walshFun_zero_le_one (x : ℝ) :
    walshStrongCesaroMaximal (walshFun 0) x ≤ 1 :=
  (walshStrongCesaroMaximal_walshFun_zero_eq_one x).le

end Witnesses

end MeasureTheory
