module

public import PaperLib.Probability.CentralLimitTheorem.FinitePopulationMoments
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Distributions.BinomialSampling
import PaperLib.Probability.Percolation.BernoulliProduct
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Finite-Population Central Limit Theorems under Complete Randomization

Textbook Hájek (1960) and Li–Ding (2017) univariate and multivariate central limit theorems for
complete randomization (`creSubsetMeasure`), proved under standard Lean axioms via the
permutation-and-Binomial coupling combined with `IsLindebergArray.tendstoInDistribution_sum`,
Pólya–Slutsky perturbation, and Cramér–Wold.

## Main declarations

* `ProbabilityTheory.tendstoInDistribution_sum_armSet_true_div_sqrt_creSubsetMeasure`: Hájek CLT
  for zero-sum finite-population arrays standardized by exact variance.
* `ProbabilityTheory.tendstoInDistribution_sum_armSet_true_creSubsetMeasure`: convergence in
  distribution of zero-sum finite-population arrays to `gaussianReal 0 v₀` (including `v₀ = 0`).
* `ProbabilityTheory.tendstoInDistribution_diffInMeans_div_sqrt_creSubsetMeasure`: standardized
  difference-in-means CLT under complete randomization.
* `ProbabilityTheory.tendstoInDistribution_diffInMeans_creSubsetMeasure`: scaled
  difference-in-means CLT converging to `gaussianReal 0 v₀` (including `v₀ = 0`).
* `ProbabilityTheory.neymanCovMatrix`, `ProbabilityTheory.neymanCovMatrix_isSymm`,
  `ProbabilityTheory.posSemidef_neymanCovMatrix`,
  `ProbabilityTheory.tendstoInDistribution_multivariate_diffInMeans_creSubsetMeasure`: Neyman
  covariance matrix, positive semidefiniteness, and multivariate finite-population CLT via
  Cramér–Wold.

## References

* Zhen Zhong, Per Johansson, Junni L. Zhang, *A Two-stage Inference Procedure for Sample Local
  Average Treatment Effects in Randomized Experiments*, arXiv:2409.13300 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Permutation Representation and Coupling Bounds -/

section CouplingHelpers

private def permToAssign {ι : Type*} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι)) (k : ℕ)
    (perm : Equiv.Perm (Fin (Fintype.card ι))) : ι → Bool :=
  fun i ↦ decide ((perm (e i)).val < k)

private lemma card_armSet_permToAssign {ι : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) {k : ℕ} (hk : k ≤ Fintype.card ι)
    (perm : Equiv.Perm (Fin (Fintype.card ι))) :
    (armSet (permToAssign e k perm) true).card = k := by
  classical
  have hcard : (armSet (permToAssign e k perm) true).card =
      (Finset.univ.filter fun m : Fin (Fintype.card ι) ↦ m.val < k).card := by
    refine Finset.card_bij (fun i _ ↦ perm (e i))
      (fun i hi ↦ by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        simpa [permToAssign, mem_armSet] using hi)
      (fun _ _ _ _ h ↦ e.injective (perm.injective h))
      fun m hm ↦ ⟨e.symm (perm.symm m), by
        simp only [mem_armSet, permToAssign, Equiv.apply_symm_apply, decide_eq_true_eq]
        exact (Finset.mem_filter.mp hm).2, by simp⟩
  rw [hcard, show (Finset.univ.filter fun m : Fin (Fintype.card ι) ↦ m.val < k).card = k by
    refine (Finset.card_bij (fun m _ ↦ m.val)
      (fun _ hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      fun a ha ↦ ⟨⟨a, (Finset.mem_range.mp ha).trans_le hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩).trans
      (Finset.card_range k)]

private lemma mem_creFinset_permToAssign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin (Fintype.card ι)) {k : ℕ} (hk : k ≤ Fintype.card ι)
    (perm : Equiv.Perm (Fin (Fintype.card ι))) :
    permToAssign e k perm ∈ creFinset ι k :=
  mem_creFinset.mpr (card_armSet_permToAssign e hk perm)

private lemma perm_exists_image_finset_eq {N : ℕ} {S₁ S₂ : Finset (Fin N)}
    (hcard : S₁.card = S₂.card) :
    ∃ τ : Equiv.Perm (Fin N), ∀ j : Fin N, τ j ∈ S₂ ↔ j ∈ S₁ := by
  classical
  have hcomp : (Finset.univ \ S₁).card = (Finset.univ \ S₂).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard]
  let eS : ↥S₁ ≃ ↥S₂ := (S₁.equivFinOfCardEq hcard).trans (S₂.equivFinOfCardEq rfl).symm
  let eC : ↥(Finset.univ \ S₁) ≃ ↥(Finset.univ \ S₂) :=
    ((Finset.univ \ S₁).equivFinOfCardEq hcomp).trans ((Finset.univ \ S₂).equivFinOfCardEq rfl).symm
  let f : Fin N → Fin N := fun j ↦
    if h : j ∈ S₁ then (eS ⟨j, h⟩).val
    else (eC ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).val
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ hj; dsimp only [f] at hj
    by_cases h₁ : j₁ ∈ S₁ <;> by_cases h₂ : j₂ ∈ S₁
    · simp only [dite_eq_left h₁, dite_eq_left h₂] at hj
      exact congrArg Subtype.val (eS.injective (Subtype.ext hj))
    · simp only [dite_eq_left h₁, dite_eq_right h₂] at hj
      have hmem : (eC ⟨j₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h₂⟩⟩).val ∈ S₂ :=
        hj ▸ (eS ⟨j₁, h₁⟩).property
      exact absurd hmem (Finset.mem_sdiff.mp
        (eC ⟨j₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h₂⟩⟩).property).2
    · simp only [dite_eq_right h₁, dite_eq_left h₂] at hj
      have hmem : (eC ⟨j₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h₁⟩⟩).val ∈ S₂ :=
        hj.symm ▸ (eS ⟨j₂, h₂⟩).property
      exact absurd hmem (Finset.mem_sdiff.mp
        (eC ⟨j₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h₁⟩⟩).property).2
    · simp only [dite_eq_right h₁, dite_eq_right h₂] at hj
      exact congrArg Subtype.val (eC.injective (Subtype.ext hj))
  let τ : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨τ, fun j ↦ ?_⟩
  change f j ∈ S₂ ↔ j ∈ S₁; dsimp only [f]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ (eS ⟨j, h⟩).property⟩
  · refine ⟨fun hmem ↦ ?_, fun h' ↦ (h h').elim⟩
    exact absurd hmem (Finset.mem_sdiff.mp
      (eC ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).property).2

private lemma card_filter_permToAssign_eq_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin (Fintype.card ι)) {k : ℕ} {Z₁ Z₂ : ι → Bool}
    (hZ₁ : Z₁ ∈ creFinset ι k) (hZ₂ : Z₂ ∈ creFinset ι k) :
    (Finset.univ.filter fun perm : Equiv.Perm (Fin (Fintype.card ι)) ↦
        permToAssign e k perm = Z₁).card =
      (Finset.univ.filter fun perm : Equiv.Perm (Fin (Fintype.card ι)) ↦
        permToAssign e k perm = Z₂).card := by
  let S₁ : Finset (Fin (Fintype.card ι)) := (armSet Z₁ true).image e
  let S₂ : Finset (Fin (Fintype.card ι)) := (armSet Z₂ true).image e
  have hcard : S₁.card = S₂.card := by
    rw [Finset.card_image_of_injective _ e.injective,
      Finset.card_image_of_injective _ e.injective,
      mem_creFinset.mp hZ₁, mem_creFinset.mp hZ₂]
  obtain ⟨τ, hτ⟩ := perm_exists_image_finset_eq hcard
  have hmem : ∀ (Z : ι → Bool) (x : Fin (Fintype.card ι)),
      x ∈ (armSet Z true).image e ↔ Z (e.symm x) = true := fun Z x ↦ by
    simp only [Finset.mem_image, mem_armSet]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ by simpa using ha,
      fun hx ↦ ⟨e.symm x, hx, e.apply_symm_apply x⟩⟩
  refine Finset.card_bij (fun perm _ ↦ perm * τ⁻¹) ?_ (fun _ _ _ _ h ↦ mul_right_cancel h) ?_
  · intro perm hperm; rw [Finset.mem_filter] at hperm ⊢; refine ⟨Finset.mem_univ _, ?_⟩
    ext i
    rw [Bool.eq_iff_iff]
    simp only [permToAssign, decide_eq_true_eq]
    rw [Equiv.Perm.mul_apply]
    have hperm_iff : ∀ x, (perm x).val < k ↔ x ∈ S₁ := fun x ↦ by
      rw [hmem Z₁ x, ← congrFun hperm.2 (e.symm x)]
      simp [permToAssign]
    have hτ' : τ⁻¹ (e i) ∈ S₁ ↔ e i ∈ S₂ := by
      simpa [Equiv.Perm.inv_def] using (hτ (τ⁻¹ (e i))).symm
    rw [hperm_iff (τ⁻¹ (e i)), hτ', hmem Z₂ (e i), Equiv.symm_apply_apply]
  · intro σ hσ; rw [Finset.mem_filter] at hσ
    refine ⟨σ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    ext i
    rw [Bool.eq_iff_iff]
    simp only [permToAssign, decide_eq_true_eq]
    rw [Equiv.Perm.mul_apply]
    have hσ_iff : ∀ x, (σ x).val < k ↔ x ∈ S₂ := fun x ↦ by
      rw [hmem Z₂ x, ← congrFun hσ.2 (e.symm x)]
      simp [permToAssign]
    rw [hσ_iff (τ (e i)), hτ (e i), hmem Z₁ (e i), Equiv.symm_apply_apply]

private lemma card_filter_permToAssign_eq_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin (Fintype.card ι)) {k : ℕ} (hk : k ≤ Fintype.card ι) {Z : ι → Bool}
    (hZ : Z ∈ creFinset ι k) :
    (Finset.univ.filter fun perm : Equiv.Perm (Fin (Fintype.card ι)) ↦
        permToAssign e k perm = Z).card * (Fintype.card ι).choose k =
      Fintype.card (Equiv.Perm (Fin (Fintype.card ι))) := by
  let c : ℕ :=
    (Finset.univ.filter fun perm : Equiv.Perm (Fin (Fintype.card ι)) ↦
      permToAssign e k perm = Z).card
  have hsum : ∑ W ∈ creFinset ι k,
      (Finset.univ.filter fun perm : Equiv.Perm (Fin (Fintype.card ι)) ↦
        permToAssign e k perm = W).card =
      Fintype.card (Equiv.Perm (Fin (Fintype.card ι))) := by
    have hfw := Finset.card_eq_sum_card_fiberwise (f := permToAssign e k)
      (s := Finset.univ) (t := creFinset ι k) fun perm _ ↦ mem_creFinset_permToAssign e hk perm
    rw [Finset.card_univ] at hfw; exact hfw.symm
  have hconst : ∑ W ∈ creFinset ι k,
      (Finset.univ.filter fun perm : Equiv.Perm (Fin (Fintype.card ι)) ↦
        permToAssign e k perm = W).card = (creFinset ι k).card * c := by
    rw [Finset.sum_congr rfl fun W hW ↦ card_filter_permToAssign_eq_const e hW hZ,
      Finset.sum_const, smul_eq_mul]
  rw [← hsum, hconst, card_creFinset, mul_comm]

private lemma map_permToAssign_uniformOn {ι : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    @Measure.map _ _ ⊤ _ (permToAssign e k)
        (@uniformOn (Equiv.Perm (Fin (Fintype.card ι))) ⊤ Set.univ) =
      creSubsetMeasure ι k := by
  classical
  let _ : MeasurableSpace (Equiv.Perm (Fin (Fintype.card ι))) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm (Fin (Fintype.card ι))) := ⟨fun _ ↦ trivial⟩
  let μp : Measure (Equiv.Perm (Fin (Fintype.card ι))) := uniformOn Set.univ
  have : IsProbabilityMeasure μp :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure (creSubsetMeasure ι k) :=
    isProbabilityMeasure_creSubsetMeasure hk
  refine Measure.ext_of_singleton fun Z ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton Z)]
  have hreal_l : (μp (permToAssign e k ⁻¹' {Z})).toReal =
      ((Finset.univ.filter fun perm : Equiv.Perm (Fin (Fintype.card ι)) ↦
        permToAssign e k perm = Z).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin (Fintype.card ι))) : ℝ) := by
    change μp.real (permToAssign e k ⁻¹' {Z}) = _
    rw [show permToAssign e k ⁻¹' {Z} =
      ((Finset.univ.filter fun perm ↦ permToAssign e k perm = Z : Finset _) : Set _) by
      ext perm; simp]
    simp only [μp, Measure.real, uniformOn_univ, Measure.count_apply_finset, ENNReal.toReal_div,
      ENNReal.toReal_natCast]
  have hreal_r : (creSubsetMeasure ι k {Z}).toReal =
      if Z ∈ creFinset ι k then ((Fintype.card ι).choose k : ℝ)⁻¹ else 0 := by
    change (creSubsetMeasure ι k).real {Z} = _
    rw [creSubsetMeasure_real_apply]; split_ifs with hZ
    · rw [show (creFinset ι k).filter (· ∈ ({Z} : Set _)) = {Z} by
        ext W; simp only [Finset.mem_filter, Set.mem_singleton_iff, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hZ, h⟩⟩]; simp [div_eq_mul_inv]
    · rw [show (creFinset ι k).filter (· ∈ ({Z} : Set _)) = ∅ by
        ext W; simp only [Finset.mem_filter, Set.mem_singleton_iff, Finset.notMem_empty,
          iff_false, not_and]; intro hW hWZ; exact hZ (hWZ ▸ hW)]; simp
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  rw [hreal_l, hreal_r]; split_ifs with hZ
  · have hposP : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (Fintype.card ι))) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hposC : (0 : ℝ) < (Fintype.card ι).choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
    have hdiv_nat : ((Finset.univ.filter fun perm : Equiv.Perm (Fin (Fintype.card ι)) ↦
          permToAssign e k perm = Z).card : ℝ) * ((Fintype.card ι).choose k : ℝ) =
        (Fintype.card (Equiv.Perm (Fin (Fintype.card ι))) : ℝ) := by
      exact_mod_cast card_filter_permToAssign_eq_div e hk hZ
    rw [div_eq_iff hposP.ne', eq_inv_mul_iff_mul_eq₀ hposC.ne', mul_comm]
    exact hdiv_nat
  · have hemp : Finset.univ.filter (fun perm ↦ permToAssign e k perm = Z) = ∅ := by
      ext perm; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro heq; exact hZ (heq ▸ mem_creFinset_permToAssign e hk perm)
    simp [hemp]

private lemma integral_permToAssign_diff_sq_le {ι : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) {k n₁ : ℕ} (hk : k ≤ Fintype.card ι)
    (hn₁ : n₁ ≤ Fintype.card ι) (hN : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∑ i : ι, c i = 0) :
    let _ : MeasurableSpace (Equiv.Perm (Fin (Fintype.card ι))) := ⊤
    ∫ perm, (∑ i ∈ armSet (permToAssign e k perm) true, c i -
          ∑ i ∈ armSet (permToAssign e n₁ perm) true, c i) ^ 2
        ∂(uniformOn Set.univ) ≤
      (|(k : ℝ) - (n₁ : ℝ)| / ((Fintype.card ι : ℝ) - 1)) * ∑ i : ι, (c i) ^ 2 := by
  classical
  let _ : MeasurableSpace (Equiv.Perm (Fin (Fintype.card ι))) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm (Fin (Fintype.card ι))) := ⟨fun _ ↦ trivial⟩
  let μp : Measure (Equiv.Perm (Fin (Fintype.card ι))) := uniformOn Set.univ
  have : IsProbabilityMeasure μp :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hN_pos : 0 < Fintype.card ι := by omega
  have : NeZero (Fintype.card ι) := ⟨hN_pos.ne'⟩
  have hN1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN)
  have hshift_bd : ∀ {a b : ℕ} (hab : a ≤ b) (hb : b ≤ Fintype.card ι),
      ∫ perm, (∑ i ∈ armSet (permToAssign e b perm) true, c i -
          ∑ i ∈ armSet (permToAssign e a perm) true, c i) ^ 2 ∂μp ≤
        (((b - a : ℕ) : ℝ) / ((Fintype.card ι : ℝ) - 1)) * ∑ i : ι, (c i) ^ 2 := by
    intro a b hab hb
    rcases eq_or_lt_of_le hab with rfl | halt
    · simp only [sub_self, zero_pow two_ne_zero, integral_zero, Nat.sub_self, Nat.cast_zero,
        zero_div, zero_mul, le_refl]
    · have ha_lt : a < Fintype.card ι := halt.trans_le hb
      let aFin : Fin (Fintype.card ι) := ⟨a, ha_lt⟩
      let σ : Equiv.Perm (Fin (Fintype.card ι)) := Equiv.addRight aFin
      have haFin : aFin.val = a := rfl
      have hiff : ∀ m : Fin (Fintype.card ι),
          m.val < b - a ↔ a ≤ (σ m).val ∧ (σ m).val < b := fun m ↦ by
        change m.val < b - a ↔ a ≤ (m + aFin).val ∧ (m + aFin).val < b
        rw [Fin.val_add, haFin]
        have hmN : m.val < Fintype.card ι := m.isLt
        by_cases hlt : m.val + a < Fintype.card ι
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have hge : Fintype.card ι ≤ m.val + a := le_of_not_gt hlt
          have hmod : (m.val + a) % Fintype.card ι = m.val + a - Fintype.card ι := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt]; omega
          rw [hmod]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      have hsum_eq : ∀ perm : Equiv.Perm (Fin (Fintype.card ι)),
          ∑ i ∈ armSet (permToAssign e b perm) true, c i -
            ∑ i ∈ armSet (permToAssign e a perm) true, c i =
          ∑ i ∈ armSet (permToAssign e (b - a) (σ⁻¹ * perm)) true, c i := fun perm ↦ by
        have hsub : armSet (permToAssign e a perm) true ⊆
            armSet (permToAssign e b perm) true := by
          intro i hi; simp only [mem_armSet, permToAssign, decide_eq_true_eq] at hi ⊢; omega
        rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
        congr 1; ext i
        simp only [Finset.mem_sdiff, mem_armSet, permToAssign, decide_eq_true_eq]
        rw [Equiv.Perm.mul_apply]
        have hperm_eq : σ (σ⁻¹ (perm (e i))) = perm (e i) := σ.apply_symm_apply _
        have hmod := hiff (σ⁻¹ (perm (e i)))
        rw [hmod, hperm_eq]; omega
      have hmap_inv : μp.map (fun perm ↦ σ⁻¹ * perm) = μp := by
        refine Measure.ext_of_singleton fun perm ↦ ?_
        rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton perm)]
        have hpre : (fun τ ↦ σ⁻¹ * τ) ⁻¹' {perm} = {σ * perm} := by
          ext τ; simp only [Set.mem_preimage, Set.mem_singleton_iff]
          exact ⟨fun h ↦ by rw [← h, ← mul_assoc, mul_inv_cancel, one_mul],
            fun h ↦ by rw [h, ← mul_assoc, inv_mul_cancel, one_mul]⟩
        rw [hpre]
        simp only [μp, uniformOn_univ, Measure.count_singleton]
      have hint_eq :
          ∫ perm, (∑ i ∈ armSet (permToAssign e (b - a) (σ⁻¹ * perm)) true, c i) ^ 2 ∂μp =
          ∫ Z, (∑ i ∈ armSet Z true, c i) ^ 2 ∂creSubsetMeasure ι (b - a) := by
        rw [← map_permToAssign_uniformOn e (by omega : b - a ≤ Fintype.card ι),
          integral_map (measurable_of_countable _).aemeasurable
            (measurable_of_countable _).aestronglyMeasurable]
        dsimp only [μp] at hmap_inv ⊢
        conv_rhs => rw [← hmap_inv,
          integral_map (measurable_of_countable _).aemeasurable
            (measurable_of_countable _).aestronglyMeasurable]
      simp_rw [hsum_eq]
      rw [hint_eq,
        integral_sq_sum_armSet_true_of_sum_eq_zero (by omega : b - a ≤ Fintype.card ι) hc]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [div_le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hN_pos) hN1) hN1,
        mul_assoc ((b - a : ℕ) : ℝ)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          ((Nat.cast_le (α := ℝ)).mpr (Nat.sub_le (Fintype.card ι) (b - a))) hN1.le)
        (Nat.cast_nonneg _)
  change ∫ perm, (∑ i ∈ armSet (permToAssign e k perm) true, c i -
      ∑ i ∈ armSet (permToAssign e n₁ perm) true, c i) ^ 2 ∂μp ≤ _
  rcases le_or_gt n₁ k with hle | hgt
  · simpa only [abs_of_nonneg (sub_nonneg.mpr ((Nat.cast_le (α := ℝ)).mpr hle)),
      Nat.cast_sub hle] using hshift_bd hle hk
  · have hstep := hshift_bd hgt.le hn₁
    have hsq_eq : ∀ perm : Equiv.Perm (Fin (Fintype.card ι)),
        (∑ i ∈ armSet (permToAssign e k perm) true, c i -
            ∑ i ∈ armSet (permToAssign e n₁ perm) true, c i) ^ 2 =
          (∑ i ∈ armSet (permToAssign e n₁ perm) true, c i -
            ∑ i ∈ armSet (permToAssign e k perm) true, c i) ^ 2 := fun _ ↦ by ring
    simp_rw [hsq_eq]
    refine hstep.trans_eq ?_
    rw [abs_of_neg (sub_neg.mpr ((Nat.cast_lt (α := ℝ)).mpr hgt)), Nat.cast_sub hgt.le]; ring

private lemma bernoulliHomMeasure_real_card_sampleFinset {N : ℕ} (p : unitInterval) {k : ℕ}
    (hk : k ≤ N) :
    (bernoulliHomMeasure (Fin N) p).real {ω : Fin N → Bool | #(sampleFinset Finset.univ ω) = k} =
      (N.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (N - k) := by
  classical
  let A : Finset (Fin N → Bool) := Finset.univ.filter fun ω ↦ #(sampleFinset Finset.univ ω) = k
  have hA_eq : {ω : Fin N → Bool | #(sampleFinset Finset.univ ω) = k} =
      (A : Set (Fin N → Bool)) := by
    ext ω; simp [A]
  have hA_cre : A = creFinset (Fin N) k := by
    ext ω; simp only [A, mem_creFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show sampleFinset Finset.univ ω = armSet ω true by
      ext j; simp only [mem_sampleFinset, Finset.mem_univ, true_and, mem_armSet]]
  rw [hA_eq, bernoulliHomMeasure_def, bernoulliProdMeasure_real_apply_finset, hA_cre]
  have hterm : ∀ ω ∈ creFinset (Fin N) k,
      ∏ i : Fin N, (p : ℝ) ^ (ω i).toNat * (1 - (p : ℝ)) ^ (1 - (ω i).toNat) =
        (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (N - k) := fun ω hω ↦ by
    have hcard : (armSet ω true).card = k := mem_creFinset.mp hω
    have hcard_f : (armSet ω false).card = N - k := by
      have := card_armSet_add_card_armSet_not ω true
      rw [hcard, Bool.not_true, Fintype.card_fin] at this; omega
    have hsplit : ∏ i : Fin N, (p : ℝ) ^ (ω i).toNat * (1 - (p : ℝ)) ^ (1 - (ω i).toNat) =
        (∏ i ∈ armSet ω true, (p : ℝ) ^ (ω i).toNat * (1 - (p : ℝ)) ^ (1 - (ω i).toNat)) *
          (∏ i ∈ armSet ω false, (p : ℝ) ^ (ω i).toNat * (1 - (p : ℝ)) ^ (1 - (ω i).toNat)) := by
      rw [← Finset.prod_union (disjoint_armSet_true_false ω),
        show armSet ω true ∪ armSet ω false = Finset.univ by
          ext i; simp only [Finset.mem_union, mem_armSet, Finset.mem_univ, iff_true]
          cases ω i <;> simp]
    rw [hsplit]
    have hp1 : ∏ i ∈ armSet ω true, (p : ℝ) ^ (ω i).toNat * (1 - (p : ℝ)) ^ (1 - (ω i).toNat) =
        (p : ℝ) ^ k := by
      calc ∏ i ∈ armSet ω true, (p : ℝ) ^ (ω i).toNat * (1 - (p : ℝ)) ^ (1 - (ω i).toNat)
          = ∏ _ ∈ armSet ω true, (p : ℝ) := Finset.prod_congr rfl fun i hi ↦ by
              rw [mem_armSet.mp hi]; simp
        _ = (p : ℝ) ^ (armSet ω true).card := Finset.prod_const _
        _ = (p : ℝ) ^ k := by rw [hcard]
    have hp0 : ∏ i ∈ armSet ω false, (p : ℝ) ^ (ω i).toNat * (1 - (p : ℝ)) ^ (1 - (ω i).toNat) =
        (1 - (p : ℝ)) ^ (N - k) := by
      calc ∏ i ∈ armSet ω false, (p : ℝ) ^ (ω i).toNat * (1 - (p : ℝ)) ^ (1 - (ω i).toNat)
          = ∏ _ ∈ armSet ω false, (1 - (p : ℝ)) := Finset.prod_congr rfl fun i hi ↦ by
              rw [mem_armSet.mp hi]; simp
        _ = (1 - (p : ℝ)) ^ (armSet ω false).card := Finset.prod_const _
        _ = (1 - (p : ℝ)) ^ (N - k) := by rw [hcard_f]
    rw [hp1, hp0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_creFinset, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc]

private lemma hasLaw_permToAssign_sampleFinset {ι : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) (p : unitInterval) :
    let _ : MeasurableSpace (Equiv.Perm (Fin (Fintype.card ι))) := ⊤
    HasLaw (fun q : Equiv.Perm (Fin (Fintype.card ι)) × (Fin (Fintype.card ι) → Bool) ↦
        permToAssign e #(sampleFinset Finset.univ q.2) q.1)
      (bernoulliHomMeasure ι p)
      ((@uniformOn (Equiv.Perm (Fin (Fintype.card ι))) ⊤ Set.univ).prod
        (bernoulliHomMeasure (Fin (Fintype.card ι)) p)) := by
  classical
  let _ : MeasurableSpace (Equiv.Perm (Fin (Fintype.card ι))) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm (Fin (Fintype.card ι))) := ⟨fun _ ↦ trivial⟩
  let μp : Measure (Equiv.Perm (Fin (Fintype.card ι))) := uniformOn Set.univ
  let μb : Measure (Fin (Fintype.card ι) → Bool) := bernoulliHomMeasure (Fin (Fintype.card ι)) p
  have : IsProbabilityMeasure μp :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure (μp.prod μb) := inferInstance
  refine ⟨(measurable_of_countable _).aemeasurable, Measure.ext_of_singleton fun Z ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton Z)]
  let k : ℕ := (armSet Z true).card
  have hk : k ≤ Fintype.card ι := Finset.card_le_univ _
  have hprod_real : ((μp.prod μb)
      ((fun q ↦ permToAssign e #(sampleFinset Finset.univ q.2) q.1) ⁻¹' {Z})).toReal =
      (bernoulliHomMeasure ι p {Z}).toReal := by
    rw [Measure.prod_apply_symm ((measurableSet_singleton Z).preimage (measurable_of_countable _))]
    have hfun : ∀ ω : Fin (Fintype.card ι) → Bool,
        μp ((fun perm : Equiv.Perm (Fin (Fintype.card ι)) ↦ (perm, ω)) ⁻¹'
          ((fun q ↦ permToAssign e #(sampleFinset Finset.univ q.2) q.1) ⁻¹' {Z})) =
          if #(sampleFinset Finset.univ ω) = k then
            (((Fintype.card ι).choose k : ℝ≥0∞))⁻¹ else 0 := fun ω ↦ by
      let m : ℕ := #(sampleFinset Finset.univ ω)
      have hm_le : m ≤ Fintype.card ι := by
        simpa [m] using (Finset.card_le_univ (sampleFinset Finset.univ ω))
      change μp {perm | permToAssign e m perm = Z} = _
      split_ifs with hmk
      · have hm_eq : m = k := hmk
        have hmap := congrArg (fun ν : Measure (ι → Bool) ↦ ν {Z})
          (map_permToAssign_uniformOn e hk)
        rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton Z)] at hmap
        change μp {perm | permToAssign e k perm = Z} = creSubsetMeasure ι k {Z} at hmap
        rw [hm_eq, hmap, creSubsetMeasure_def, ← coe_creFinset, ← Finset.coe_singleton Z,
          uniformOn_apply_finset,
          show creFinset ι k ∩ ({Z} : Finset (ι → Bool)) = {Z} by
            refine Finset.inter_eq_right.mpr
              (Finset.singleton_subset_iff.mpr (mem_creFinset.mpr rfl)),
          Finset.card_singleton, Nat.cast_one, card_creFinset, one_div]
      · rw [show {perm : Equiv.Perm (Fin (Fintype.card ι)) | permToAssign e m perm = Z} = ∅ by
          ext perm; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro heq
          have hc := card_armSet_permToAssign e hm_le perm
          rw [heq] at hc; exact hmk hc.symm, measure_empty]
    simp_rw [hfun]
    have hlint : ∫⁻ ω, (if #(sampleFinset Finset.univ ω) = k then
          (((Fintype.card ι).choose k : ℝ≥0∞))⁻¹ else 0) ∂μb =
        (((Fintype.card ι).choose k : ℝ≥0∞))⁻¹ *
          μb {ω | #(sampleFinset Finset.univ ω) = k} := by
      have hif : (fun ω : Fin (Fintype.card ι) → Bool ↦
          if #(sampleFinset Finset.univ ω) = k then
            (((Fintype.card ι).choose k : ℝ≥0∞))⁻¹ else 0) =
          {ω : Fin (Fintype.card ι) → Bool | #(sampleFinset Finset.univ ω) = k}.indicator
            (fun _ ↦ (((Fintype.card ι).choose k : ℝ≥0∞))⁻¹) := by
        ext ω; by_cases h : #(sampleFinset Finset.univ ω) = k <;> simp [h]
      rw [hif, lintegral_indicator_const MeasurableSet.of_discrete]
    rw [hlint, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    change (((Fintype.card ι).choose k : ℝ))⁻¹ *
        μb.real {ω | #(sampleFinset Finset.univ ω) = k} = (bernoulliHomMeasure ι p).real {Z}
    have hinv_c : (((Fintype.card ι).choose k : ℝ))⁻¹ *
        (((Fintype.card ι).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (Fintype.card ι - k)) =
        (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (Fintype.card ι - k) := by
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'),
        one_mul]
    rw [bernoulliHomMeasure_real_card_sampleFinset p hk, hinv_c]
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton_pow]
    have hsplit : ∏ i : ι, (p : ℝ) ^ (Z i).toNat * (1 - (p : ℝ)) ^ (1 - (Z i).toNat) =
        (∏ i ∈ armSet Z true, (p : ℝ) ^ (Z i).toNat * (1 - (p : ℝ)) ^ (1 - (Z i).toNat)) *
          (∏ i ∈ armSet Z false, (p : ℝ) ^ (Z i).toNat * (1 - (p : ℝ)) ^ (1 - (Z i).toNat)) := by
      rw [← Finset.prod_union (disjoint_armSet_true_false Z),
        show armSet Z true ∪ armSet Z false = Finset.univ by
          ext i; simp only [Finset.mem_union, mem_armSet, Finset.mem_univ, iff_true]
          cases Z i <;> simp]
    have hcard_f : (armSet Z false).card = Fintype.card ι - k := by
      have := card_armSet_add_card_armSet_not Z true
      rw [Bool.not_true] at this; dsimp only [k]; omega
    have hp1 : ∏ i ∈ armSet Z true, (p : ℝ) ^ (Z i).toNat * (1 - (p : ℝ)) ^ (1 - (Z i).toNat) =
        (p : ℝ) ^ k := by
      calc ∏ i ∈ armSet Z true, (p : ℝ) ^ (Z i).toNat * (1 - (p : ℝ)) ^ (1 - (Z i).toNat)
          = ∏ _ ∈ armSet Z true, (p : ℝ) := Finset.prod_congr rfl fun i hi ↦ by
              rw [mem_armSet.mp hi]; simp
        _ = (p : ℝ) ^ k := by rw [Finset.prod_const]
    have hp0 : ∏ i ∈ armSet Z false, (p : ℝ) ^ (Z i).toNat * (1 - (p : ℝ)) ^ (1 - (Z i).toNat) =
        (1 - (p : ℝ)) ^ (Fintype.card ι - k) := by
      calc ∏ i ∈ armSet Z false, (p : ℝ) ^ (Z i).toNat * (1 - (p : ℝ)) ^ (1 - (Z i).toNat)
          = ∏ _ ∈ armSet Z false, (1 - (p : ℝ)) := Finset.prod_congr rfl fun i hi ↦ by
              rw [mem_armSet.mp hi]; simp
        _ = (1 - (p : ℝ)) ^ (Fintype.card ι - k) := by rw [Finset.prod_const, hcard_f]
    rw [hsplit, hp1, hp0]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hprod_real

private lemma integral_card_sampleFinset_bernoulliHomMeasure {N : ℕ} (p : unitInterval) :
    ∫ ω : Fin N → Bool, (#(sampleFinset Finset.univ ω) : ℝ)
        ∂bernoulliHomMeasure (Fin N) p = (N : ℝ) * (p : ℝ) := by
  classical
  let μb : Measure (Fin N → Bool) := bernoulliHomMeasure (Fin N) p
  have : IsProbabilityMeasure μb := inferInstance
  have hsum : ∀ ω : Fin N → Bool, (#(sampleFinset Finset.univ ω) : ℝ) =
      ∑ j : Fin N, if ω j then (1 : ℝ) else 0 := fun ω ↦ by
    rw [card_sampleFinset_eq_sum]; push_cast; rfl
  simp_rw [hsum]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  have hpt : ∀ j : Fin N, ∫ ω : Fin N → Bool, (if ω j then (1 : ℝ) else 0) ∂μb = (p : ℝ) :=
    fun j ↦ by
      rw [show (fun ω : Fin N → Bool ↦ if ω j then (1 : ℝ) else 0) =
          ({ω : Fin N → Bool | ω j = true}).indicator (fun _ ↦ (1 : ℝ)) by
        ext ω; by_cases h : ω j = true <;> simp [h]]
      rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one,
        show μb.real {ω | ω j = true} = (p : ℝ) by simp [μb, bernoulliHomMeasure_def]]
  rw [Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

private lemma integral_abs_sub_card_sampleFinset_le {N : ℕ} (p : unitInterval) :
    ∫ ω : Fin N → Bool, |(#(sampleFinset Finset.univ ω) : ℝ) - (N : ℝ) * (p : ℝ)|
        ∂bernoulliHomMeasure (Fin N) p ≤
      √((p : ℝ) * (1 - (p : ℝ)) * (N : ℝ)) := by
  let μb : Measure (Fin N → Bool) := bernoulliHomMeasure (Fin N) p
  have : IsProbabilityMeasure μb := inferInstance
  let f : (Fin N → Bool) → ℝ := fun ω ↦ |(#(sampleFinset Finset.univ ω) : ℝ) - (N : ℝ) * (p : ℝ)|
  have hmean : (∫ ω, f ω ∂μb) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂μb := by
    have hvar : 0 ≤ ∫ ω, (f ω - ∫ ω', f ω' ∂μb) ^ 2 ∂μb := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ ω, (f ω - ∫ ω', f ω' ∂μb) ^ 2 =
        (f ω) ^ 2 - 2 * (∫ ω', f ω' ∂μb) * f ω + (∫ ω', f ω' ∂μb) ^ 2 := fun _ ↦ by ring
    simp_rw [hexp] at hvar
    rw [integral_add Integrable.of_finite (integrable_const _),
      integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const, probReal_univ, one_smul] at hvar
    linarith
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, N, p) Bin(N, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hlaw : HasLaw (fun ω : Fin N → Bool ↦ (#(sampleFinset Finset.univ ω) : ℝ))
      Bin(ℝ, N, p) μb := by
    have hs := hasLaw_card_sampleFinset_bernoulliHomMeasure (Finset.univ : Finset (Fin N)) p
    rw [Finset.card_univ, Fintype.card_fin] at hs
    change HasLaw (fun ω : Fin N → Bool ↦ (#(sampleFinset Finset.univ ω) : ℝ))
      Bin(ℝ, N, p) (bernoulliHomMeasure (Fin N) p)
    simpa only [Function.comp_def] using hcast.comp hs
  have hvar_eq : ∫ ω, (f ω) ^ 2 ∂μb = (p : ℝ) * (1 - (p : ℝ)) * (N : ℝ) := by
    have hv := TauCeti.Probability.variance_of_hasLaw_binomial hlaw
    rw [variance_eq_integral (Integrable.of_finite (μ := μb)).aemeasurable,
      integral_card_sampleFinset_bernoulliHomMeasure] at hv
    simpa only [f, sq_abs] using hv
  rw [hvar_eq] at hmean
  exact Real.le_sqrt_of_sq_le hmean

private lemma integral_sq_sub_permToAssign_le {ι : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) {n₁ : ℕ} (hn₁ : n₁ ≤ Fintype.card ι)
    (hN : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∑ i : ι, c i = 0) :
    let _ : MeasurableSpace (Equiv.Perm (Fin (Fintype.card ι))) := ⊤
    let p : unitInterval := ⟨(n₁ : ℝ) / (Fintype.card ι : ℝ),
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hn₁)⟩
    ∫ q : Equiv.Perm (Fin (Fintype.card ι)) × (Fin (Fintype.card ι) → Bool),
        (∑ i ∈ armSet (permToAssign e #(sampleFinset Finset.univ q.2) q.1) true, c i -
          ∑ i ∈ armSet (permToAssign e n₁ q.1) true, c i) ^ 2
        ∂((@uniformOn (Equiv.Perm (Fin (Fintype.card ι))) ⊤ Set.univ).prod
          (bernoulliHomMeasure (Fin (Fintype.card ι)) p)) ≤
      (√((n₁ : ℝ) * ((Fintype.card ι - n₁ : ℕ) : ℝ) / (Fintype.card ι : ℝ)) /
        ((Fintype.card ι : ℝ) - 1)) * ∑ i : ι, (c i) ^ 2 := by
  classical
  let _ : MeasurableSpace (Equiv.Perm (Fin (Fintype.card ι))) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm (Fin (Fintype.card ι))) := ⟨fun _ ↦ trivial⟩
  let p : unitInterval := ⟨(n₁ : ℝ) / (Fintype.card ι : ℝ),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hn₁)⟩
  let μp : Measure (Equiv.Perm (Fin (Fintype.card ι))) := uniformOn Set.univ
  let μb : Measure (Fin (Fintype.card ι) → Bool) := bernoulliHomMeasure (Fin (Fintype.card ι)) p
  have : IsProbabilityMeasure μp :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure μb := inferInstance
  change ∫ q, (∑ i ∈ armSet (permToAssign e #(sampleFinset Finset.univ q.2) q.1) true, c i -
      ∑ i ∈ armSet (permToAssign e n₁ q.1) true, c i) ^ 2 ∂(μp.prod μb) ≤ _
  rw [integral_prod_symm _ Integrable.of_finite]; dsimp only
  have hinner : ∀ ω : Fin (Fintype.card ι) → Bool,
      ∫ perm, (∑ i ∈ armSet (permToAssign e #(sampleFinset Finset.univ ω) perm) true, c i -
          ∑ i ∈ armSet (permToAssign e n₁ perm) true, c i) ^ 2 ∂μp ≤
        (|(#(sampleFinset Finset.univ ω) : ℝ) - (n₁ : ℝ)| / ((Fintype.card ι : ℝ) - 1)) *
          ∑ i : ι, (c i) ^ 2 := fun ω ↦
    integral_permToAssign_diff_sq_le e
      (by simpa using (Finset.card_le_univ (sampleFinset Finset.univ ω))) hn₁ hN hc
  have houter := integral_mono (Integrable.of_finite (μ := μb))
    (Integrable.of_finite (μ := μb)) hinner
  rw [integral_mul_const, integral_div] at houter
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN)
  have hpN : (Fintype.card ι : ℝ) * (p : ℝ) = (n₁ : ℝ) := by
    dsimp only [p]; field_simp [hN_pos.ne']
  have hbern_bd := integral_abs_sub_card_sampleFinset_le (N := Fintype.card ι) p
  rw [hpN] at hbern_bd
  have hprod_eq : (p : ℝ) * (1 - (p : ℝ)) * (Fintype.card ι : ℝ) =
      (n₁ : ℝ) * ((Fintype.card ι - n₁ : ℕ) : ℝ) / (Fintype.card ι : ℝ) := by
    dsimp only [p]; rw [Nat.cast_sub hn₁]; field_simp [hN_pos.ne']
  rw [hprod_eq] at hbern_bd
  exact houter.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hbern_bd hN1_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

end CouplingHelpers

/-! ### 2. Univariate Hájek Finite-Population Central Limit Theorem -/

section UnivariateHajekCLT

private lemma sum_armSet_true_eq_centered_bernoulli {ι : Type*} [Fintype ι] {c : ι → ℝ}
    (hc : ∑ i : ι, c i = 0) (p : ℝ) (Z : ι → Bool) :
    ∑ i ∈ armSet Z true, c i = ∑ i : ι, ((if Z i then (1 : ℝ) else 0) - p) * c i := by
  have h1 : ∑ i ∈ armSet Z true, c i = ∑ i : ι, (if Z i then (1 : ℝ) else 0) * c i := by
    rw [armSet_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hZ : Z i = true <;> simp [hZ]
  rw [h1]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hc, mul_zero, sub_zero]

private lemma sum_armSet_true_bernoulliHomMeasure_clt
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (n₁ : ℕ → ℕ) (c : ∀ n, ι n → ℝ)
    (hn₁ : Tendsto n₁ atTop atTop)
    (hn₀ : Tendsto (fun n ↦ Fintype.card (ι n) - n₁ n) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (hsum0 : ∀ n, ∑ i : ι n, c n i = 0)
    (hv_pos : ∀ᶠ n in atTop, 0 < ((n₁ n : ℝ) * ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
      ((Fintype.card (ι n) : ℝ) * ((Fintype.card (ι n) : ℝ) - 1))) * ∑ i : ι n, (c n i) ^ 2)
    (hmax : Tendsto (fun n ↦ fpMaxSq (c n) /
      (((n₁ n : ℝ) * ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
        ((Fintype.card (ι n) : ℝ) * ((Fintype.card (ι n) : ℝ) - 1))) *
        ∑ i : ι n, (c n i) ^ 2)) atTop (𝓝 0)) :
    let p : ℕ → unitInterval := fun n ↦ if h : 0 < Fintype.card (ι n)
      then ⟨(n₁ n : ℝ) / (Fintype.card (ι n) : ℝ),
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        (div_le_one (Nat.cast_pos.mpr h)).mpr (by exact_mod_cast hle n)⟩
      else 0
    TendstoInDistribution
      (fun n Z ↦ (∑ i ∈ armSet Z true, c n i) /
        √(((n₁ n : ℝ) * ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
          ((Fintype.card (ι n) : ℝ) * ((Fintype.card (ι n) : ℝ) - 1))) *
          ∑ i : ι n, (c n i) ^ 2))
      atTop (id : ℝ → ℝ) (fun n ↦ bernoulliHomMeasure (ι n) (p n)) (gaussianReal 0 1) := by
  classical
  intro p
  let vB : ℕ → ℝ := fun n ↦ (p n : ℝ) * (1 - (p n : ℝ)) * ∑ i : ι n, (c n i) ^ 2
  let vC : ℕ → ℝ := fun n ↦ ((n₁ n : ℝ) * ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
    ((Fintype.card (ι n) : ℝ) * ((Fintype.card (ι n) : ℝ) - 1))) * ∑ i : ι n, (c n i) ^ 2
  let e : ∀ n, ι n ≃ Fin (Fintype.card (ι n)) := fun n ↦ Fintype.equivFin (ι n)
  let k : ℕ → ℕ := fun n ↦ Fintype.card (ι n)
  let X : (n : ℕ) → ℕ → (ι n → Bool) → ℝ := fun n j Z ↦
    if hj : j < k n then
      if 0 < vB n then
        ((if Z ((e n).symm ⟨j, hj⟩) then (1 : ℝ) else 0) - (p n : ℝ)) *
          c n ((e n).symm ⟨j, hj⟩) / √(vB n)
      else 0
    else 0
  let P : (n : ℕ) → Measure (ι n → Bool) := fun n ↦ bernoulliHomMeasure (ι n) (p n)
  have : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ inferInstance
  have h1_pos : ∀ᶠ n in atTop, 0 < n₁ n := hn₁.eventually (eventually_ge_atTop 1)
  have h0_pos : ∀ᶠ n in atTop, 0 < Fintype.card (ι n) - n₁ n :=
    hn₀.eventually (eventually_ge_atTop 1)
  have hN2 : ∀ᶠ n in atTop, 2 ≤ Fintype.card (ι n) := by
    filter_upwards [h1_pos, h0_pos] with n h1n h0n; have := hle n; omega
  have hvB_eq : ∀ᶠ n in atTop, vB n =
      ((Fintype.card (ι n) : ℝ) - 1) / (Fintype.card (ι n) : ℝ) * vC n := by
    filter_upwards [hN2] with n hN2n
    have hN_pos : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.mpr (by omega)
    have hN1_ne : (Fintype.card (ι n) : ℝ) - 1 ≠ 0 := by
      have hN2r : (2 : ℝ) ≤ Fintype.card (ι n) := by exact_mod_cast hN2n
      linarith
    have hp_eq : (p n : ℝ) = (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ) := by
      dsimp only [p]; rw [dite_eq_left (by omega)]
    dsimp only [vB, vC]; rw [hp_eq, Nat.cast_sub (hle n)]; field_simp [hN_pos.ne', hN1_ne]
  have hvB_pos : ∀ᶠ n in atTop, 0 < vB n := by
    filter_upwards [hvB_eq, hv_pos, hN2] with n hveq hvC hN2n
    have hN2r : (2 : ℝ) ≤ Fintype.card (ι n) := by exact_mod_cast hN2n
    rw [hveq]; exact mul_pos (div_pos (by linarith) (by linarith)) hvC
  have hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n) := fun n ↦ by
    let g : ↥(Finset.range (k n)) → ι n :=
        fun j ↦ (e n).symm ⟨j.val, Finset.mem_range.mp j.property⟩
    have hg_inj : Function.Injective g := fun j₁ j₂ h ↦ Subtype.ext (by
      have := congrArg Fin.val ((e n).symm.injective h); simpa using this)
    have hpre := (iIndepFun_eval_bernoulliProdMeasure (fun _ : ι n ↦ p n)).precomp hg_inj
    have hX_eq : (Finset.range (k n)).restrict (X n) = fun j ↦
        (fun b : Bool ↦ if 0 < vB n then ((if b then (1 : ℝ) else 0) - (p n : ℝ)) *
          c n (g j) / √(vB n) else 0) ∘ fun Z ↦ Z (g j) := by
      ext j Z
      simp only [Function.comp_apply, X]
      exact dite_eq_left (Finset.mem_range.mp j.property)
    rw [hX_eq]
    exact hpre.comp (fun j (b : Bool) ↦
      if 0 < vB n then ((if b then (1 : ℝ) else 0) - (p n : ℝ)) * c n (g j) / √(vB n) else 0)
      fun _ ↦ measurable_of_countable _
  have hmemLp : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n) := fun n j _ ↦
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
      Integrable.of_finite
  have hX_eval : ∀ n {j : ℕ} (hj : j < k n) (Z : ι n → Bool), X n j Z =
      if 0 < vB n then
        ((if Z ((e n).symm ⟨j, hj⟩) then (1 : ℝ) else 0) - (p n : ℝ)) *
          c n ((e n).symm ⟨j, hj⟩) / √(vB n)
      else 0 := fun n j hj Z ↦ dite_eq_left hj
  have hbern_mean : ∀ n (i : ι n),
      ∫ Z, ((if Z i then (1 : ℝ) else 0) - (p n : ℝ)) ∂P n = 0 := fun n i ↦ by
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
      one_smul,
      show (fun Z : ι n → Bool ↦ if Z i then (1 : ℝ) else 0) =
        ({Z : ι n → Bool | Z i = true}).indicator (fun _ ↦ (1 : ℝ)) by
        ext Z; by_cases hZ : Z i = true <;> simp [hZ],
      integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one,
      show (P n).real {Z | Z i = true} = (p n : ℝ) by simp [P, bernoulliHomMeasure_def],
      sub_self]
  have hbern_sq : ∀ n (i : ι n),
      ∫ Z, ((if Z i then (1 : ℝ) else 0) - (p n : ℝ)) ^ 2 ∂P n =
        (p n : ℝ) * (1 - (p n : ℝ)) := fun n i ↦ by
    have hpt : ∀ Z : ι n → Bool, ((if Z i then (1 : ℝ) else 0) - (p n : ℝ)) ^ 2 =
        (1 - 2 * (p n : ℝ)) * (if Z i then (1 : ℝ) else 0) + (p n : ℝ) ^ 2 := fun Z ↦ by
      cases Z i <;> simp; ring
    simp_rw [hpt]
    rw [integral_add (Integrable.of_finite.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul,
      show (fun Z : ι n → Bool ↦ if Z i then (1 : ℝ) else 0) =
        ({Z : ι n → Bool | Z i = true}).indicator (fun _ ↦ (1 : ℝ)) by
        ext Z; by_cases hZ : Z i = true <;> simp [hZ],
      integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one,
      show (P n).real {Z | Z i = true} = (p n : ℝ) by simp [P, bernoulliHomMeasure_def]]
    ring
  have hmean : ∀ n, ∀ j < k n, ∫ Z, X n j Z ∂P n = 0 := fun n j hj ↦ by
    simp_rw [hX_eval n hj]
    split_ifs with hv
    · simp_rw [mul_div_assoc, mul_comm _ (c n _ / √(vB n))]
      rw [integral_const_mul, hbern_mean, mul_zero]
    · simp
  have hvar_sum : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ Z, X n j Z ^ 2 ∂P n)
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hvB_pos] with n hvn
    have hfin : ∑ j ∈ Finset.range (k n), ∫ Z, X n j Z ^ 2 ∂P n =
        ∑ j : Fin (k n), ∫ Z, X n j.val Z ^ 2 ∂P n := (Fin.sum_univ_eq_sum_range _ _).symm
    have hterm : ∀ j : Fin (k n), ∫ Z, X n j.val Z ^ 2 ∂P n =
        (p n : ℝ) * (1 - (p n : ℝ)) * (c n ((e n).symm j)) ^ 2 / vB n := fun j ↦ by
      have hpt : ∀ Z, X n j.val Z ^ 2 =
          ((c n ((e n).symm j)) ^ 2 / vB n) *
            ((if Z ((e n).symm j) then (1 : ℝ) else 0) - (p n : ℝ)) ^ 2 := fun Z ↦ by
        rw [hX_eval n j.isLt Z, ite_eq_left hvn, div_pow, mul_pow, Real.sq_sqrt hvn.le]; ring
      simp_rw [hpt, integral_const_mul, hbern_sq]
      ring
    rw [hfin, Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_div, ← Finset.mul_sum,
      Equiv.sum_comp (e n).symm fun i ↦ (c n i) ^ 2, div_self hvn.ne', NNReal.coe_one]
  have hmax_vB : Tendsto (fun n ↦ fpMaxSq (c n) / vB n) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n ↦ div_nonneg (fpMaxSq_nonneg _)
      (mul_nonneg (mul_nonneg (p n).property.1 (sub_nonneg.mpr (p n).property.2))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) ?_
      (by simpa [mul_zero] using hmax.const_mul (2 : ℝ))
    filter_upwards [hN2, hv_pos, hvB_eq] with n hN2n hvCn hveq
    have hN2r : (2 : ℝ) ≤ Fintype.card (ι n) := by exact_mod_cast hN2n
    have hrat_le : (Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    calc fpMaxSq (c n) / vB n
        = ((Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) : ℝ) - 1)) *
            (fpMaxSq (c n) / vC n) := by
          rw [hveq]; field_simp [show (Fintype.card (ι n) : ℝ) - 1 ≠ 0 by linarith,
            show (Fintype.card (ι n) : ℝ) ≠ 0 by linarith, hvCn.ne']
      _ ≤ 2 * (fpMaxSq (c n) / vC n) :=
          mul_le_mul_of_nonneg_right hrat_le (div_nonneg (fpMaxSq_nonneg _) hvCn.le)
  have hlind : IsLindebergArray X k P := by
    refine isLindebergArray_iff.mpr ⟨hmemLp, fun ε hε ↦ tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hvB_pos, (tendsto_order.1 hmax_vB).2 (ε ^ 2) (sq_pos_of_pos hε)]
      with n hvn hmax_lt
    refine (Finset.sum_eq_zero fun j hj ↦ ?_).symm
    have hj_lt : j < k n := Finset.mem_range.mp hj
    have hemp : {Z : ι n → Bool | ε < |X n j Z|} = ∅ := by
      ext Z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [hX_eval n hj_lt Z, ite_eq_left hvn, abs_div, abs_of_pos (Real.sqrt_pos.mpr hvn),
        abs_mul]
      have hbd1 : |(if Z ((e n).symm ⟨j, hj_lt⟩) then (1 : ℝ) else 0) - (p n : ℝ)| ≤ 1 := by
        rw [abs_le]
        by_cases hZ : Z ((e n).symm ⟨j, hj_lt⟩) = true
        · rw [ite_eq_left hZ]; constructor <;> linarith [(p n).property.1, (p n).property.2]
        · rw [ite_eq_right hZ]; constructor <;> linarith [(p n).property.1, (p n).property.2]
      have hsq : (|c n ((e n).symm ⟨j, hj_lt⟩)| / √(vB n)) ^ 2 ≤ ε ^ 2 := by
        rw [div_pow, sq_abs, Real.sq_sqrt hvn.le]
        exact (div_le_div_of_nonneg_right (sq_le_fpMaxSq (c n) _) hvn.le).trans hmax_lt.le
      calc |((if Z ((e n).symm ⟨j, hj_lt⟩) then (1 : ℝ) else 0) - (p n : ℝ))| *
              |c n ((e n).symm ⟨j, hj_lt⟩)| / √(vB n)
          ≤ 1 * |c n ((e n).symm ⟨j, hj_lt⟩)| / √(vB n) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbd1 (abs_nonneg _))
              (Real.sqrt_nonneg _)
        _ = |c n ((e n).symm ⟨j, hj_lt⟩)| / √(vB n) := by ring
        _ ≤ ε := (abs_le_of_sq_le_sq' hsq hε.le).2
    rw [hemp, setIntegral_empty]
  have hclt_vB := hlind.tendstoInDistribution_sum hindep hmean hvar_sum
    (HasLaw.id (μ := gaussianReal 0 (1 : ℝ≥0)))
  have hclt_vB' : TendstoInDistribution
      (fun n Z ↦ (∑ i ∈ armSet Z true, c n i) / √(vB n)) atTop (id : ℝ → ℝ) P
      (gaussianReal 0 1) := by
    have hae : ∀ᶠ n in atTop,
        (fun Z ↦ ∑ j ∈ Finset.range (k n), X n j Z) =
          (fun Z ↦ (∑ i ∈ armSet Z true, c n i) / √(vB n)) := by
      filter_upwards [hvB_pos] with n hvn
      ext Z
      have hfin : ∑ j ∈ Finset.range (k n), X n j Z = ∑ j : Fin (k n), X n j.val Z :=
        (Fin.sum_univ_eq_sum_range _ _).symm
      rw [hfin, Finset.sum_congr rfl fun j _ ↦ hX_eval n j.isLt Z]
      simp_rw [ite_eq_left hvn, ← Finset.sum_div]
      rw [Equiv.sum_comp (e n).symm
          (fun i ↦ ((if Z i then (1 : ℝ) else 0) - (p n : ℝ)) * c n i),
        ← sum_armSet_true_eq_centered_bernoulli (hsum0 n) (p n : ℝ) Z]
    refine ⟨fun n ↦ (measurable_of_countable _).aemeasurable, aemeasurable_id, ?_⟩
    refine hclt_vB.tendsto.congr' ?_
    filter_upwards [hae] with n hn; exact ProbabilityMeasure.toMeasure_injective (by simp [hn])
  have hN_atTop : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop := by
    rw [tendsto_atTop_atTop] at hn₁ ⊢
    intro b; obtain ⟨N₀, hN₀⟩ := hn₁ b
    exact ⟨N₀, fun n hn ↦ (hN₀ n hn).trans (hle n)⟩
  have hs_lim : Tendsto (fun n ↦ √(vC n / vB n)) atTop (𝓝 1) := by
    have hrat : Tendsto (fun n ↦ vC n / vB n) atTop (𝓝 1) := by
      have hN_inv : Tendsto (fun n ↦ (1 : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat.comp hN_atTop
      have hsub1 : Tendsto (fun n ↦ 1 - 1 / (Fintype.card (ι n) : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hN_inv
      have hinv : Tendsto (fun n ↦ (1 - 1 / (Fintype.card (ι n) : ℝ))⁻¹) atTop (𝓝 1⁻¹) :=
        hsub1.inv₀ one_ne_zero
      rw [inv_one] at hinv
      refine hinv.congr' ?_
      filter_upwards [hN2, hv_pos, hvB_eq] with n hN2n hvCn hveq
      have hN_pos : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.mpr (by omega)
      have hN1_ne : (Fintype.card (ι n) : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ Fintype.card (ι n) := by exact_mod_cast hN2n
        linarith
      rw [hveq, show ((Fintype.card (ι n) : ℝ) - 1) / (Fintype.card (ι n) : ℝ) =
        1 - 1 / (Fintype.card (ι n) : ℝ) by field_simp [hN_pos.ne']]
      field_simp [hN_pos.ne', hN1_ne, hvCn.ne']; rw [div_self hvCn.ne']
    exact by simpa [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hrat
  have hdiv := hclt_vB'.div_of_tendsto_measure_abs_sub_ge (c := 1) one_ne_zero
    (fun _ ↦ aemeasurable_const) fun ε hε ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_order.1 hs_lim).1 (1 - ε) (by linarith),
        (tendsto_order.1 hs_lim).2 (1 + ε) (by linarith)] with n hn1 hn2
      have hemp : {Z : ι n → Bool | ε ≤ |√(vC n / vB n) - 1|} = ∅ := by
        ext Z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [hemp, measureReal_empty]
  refine ⟨fun n ↦ (measurable_of_countable _).aemeasurable, aemeasurable_id, ?_⟩
  have ht := hdiv.tendsto
  have hprob_eq : ((gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ id x / 1)).toProbabilityMeasure =
      ((gaussianReal 0 1).map id).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (by simp)
  rw [hprob_eq] at ht
  refine ht.congr' ?_
  filter_upwards [hv_pos, hvB_pos] with n hvCn hvBn
  congr 1; refine congrArg ((P n).map ·) ?_
  ext Z; rw [div_div, ← Real.sqrt_mul hvBn.le, mul_div_cancel₀ _ hvBn.ne']

/-- **Hájek (1960) finite-population central limit theorem** for zero-sum arrays `c n : ι n → ℝ`
standardized by the exact finite-population variance `v n` under complete randomization. -/
theorem tendstoInDistribution_sum_armSet_true_div_sqrt_creSubsetMeasure
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (n₁ : ℕ → ℕ) (c : ∀ n, ι n → ℝ)
    (hn₁ : Tendsto n₁ atTop atTop)
    (hn₀ : Tendsto (fun n ↦ Fintype.card (ι n) - n₁ n) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (hsum0 : ∀ n, ∑ i : ι n, c n i = 0)
    (hv_pos : ∀ᶠ n in atTop, 0 < ((n₁ n : ℝ) * ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
      ((Fintype.card (ι n) : ℝ) * ((Fintype.card (ι n) : ℝ) - 1))) * ∑ i : ι n, (c n i) ^ 2)
    (hmax : Tendsto (fun n ↦ fpMaxSq (c n) /
      (((n₁ n : ℝ) * ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
        ((Fintype.card (ι n) : ℝ) * ((Fintype.card (ι n) : ℝ) - 1))) *
        ∑ i : ι n, (c n i) ^ 2)) atTop (𝓝 0)) :
    have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
      fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
    TendstoInDistribution
      (fun n Z ↦ (∑ i ∈ armSet Z true, c n i) /
        √(((n₁ n : ℝ) * ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
          ((Fintype.card (ι n) : ℝ) * ((Fintype.card (ι n) : ℝ) - 1))) *
          ∑ i : ι n, (c n i) ^ 2))
      atTop (id : ℝ → ℝ) (fun n ↦ creSubsetMeasure (ι n) (n₁ n)) (gaussianReal 0 1) := by
  classical
  have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
    fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
  let p : ℕ → unitInterval := fun n ↦ if h : 0 < Fintype.card (ι n)
    then ⟨(n₁ n : ℝ) / (Fintype.card (ι n) : ℝ),
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (Nat.cast_pos.mpr h)).mpr (by exact_mod_cast hle n)⟩
    else 0
  let vC : ℕ → ℝ := fun n ↦ ((n₁ n : ℝ) * ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
    ((Fintype.card (ι n) : ℝ) * ((Fintype.card (ι n) : ℝ) - 1))) * ∑ i : ι n, (c n i) ^ 2
  let e : ∀ n, ι n ≃ Fin (Fintype.card (ι n)) := fun n ↦ Fintype.equivFin (ι n)
  let _ : ∀ n, MeasurableSpace (Equiv.Perm (Fin (Fintype.card (ι n)))) := fun _ ↦ ⊤
  let Ω : ℕ → Type _ := fun n ↦
    Equiv.Perm (Fin (Fintype.card (ι n))) × (Fin (Fintype.card (ι n)) → Bool)
  let P_coup : (n : ℕ) → Measure (Ω n) := fun n ↦
    (@uniformOn (Equiv.Perm (Fin (Fintype.card (ι n)))) ⊤ Set.univ).prod
      (bernoulliHomMeasure (Fin (Fintype.card (ι n))) (p n))
  have : ∀ n, IsProbabilityMeasure (P_coup n) := fun n ↦ by
    have : MeasurableSingletonClass (Equiv.Perm (Fin (Fintype.card (ι n)))) := ⟨fun _ ↦ trivial⟩
    have : IsProbabilityMeasure
        (@uniformOn (Equiv.Perm (Fin (Fintype.card (ι n)))) ⊤ Set.univ) :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    exact inferInstance
  let Z_bern : (n : ℕ) → Ω n → (ι n → Bool) := fun n q ↦
    permToAssign (e n) #(sampleFinset Finset.univ q.2) q.1
  let Z_cre : (n : ℕ) → Ω n → (ι n → Bool) := fun n q ↦ permToAssign (e n) (n₁ n) q.1
  let S_bern : (n : ℕ) → Ω n → ℝ := fun n q ↦ (∑ i ∈ armSet (Z_bern n q) true, c n i) / √(vC n)
  let S_cre : (n : ℕ) → Ω n → ℝ := fun n q ↦ (∑ i ∈ armSet (Z_cre n q) true, c n i) / √(vC n)
  have hbern_law := sum_armSet_true_bernoulliHomMeasure_clt n₁ c hn₁ hn₀ hle hsum0 hv_pos hmax
  have hS_bern_dist :
      TendstoInDistribution S_bern atTop (id : ℝ → ℝ) P_coup (gaussianReal 0 1) := by
    refine ⟨fun n ↦ (measurable_of_countable _).aemeasurable, aemeasurable_id, ?_⟩
    refine hbern_law.tendsto.congr fun n ↦ ?_
    congr 1
    have hmap : (P_coup n).map (Z_bern n) = bernoulliHomMeasure (ι n) (p n) :=
      (hasLaw_permToAssign_sampleFinset (e n) (p n)).map_eq
    have hS_bern_eq : S_bern n = (fun Z ↦ (∑ i ∈ armSet Z true, c n i) / √(vC n)) ∘ Z_bern n :=
      rfl
    rw [hS_bern_eq, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _), hmap]
  have h1_pos : ∀ᶠ n in atTop, 0 < n₁ n := hn₁.eventually (eventually_ge_atTop 1)
  have h0_pos : ∀ᶠ n in atTop, 0 < Fintype.card (ι n) - n₁ n :=
    hn₀.eventually (eventually_ge_atTop 1)
  have hN2 : ∀ᶠ n in atTop, 2 ≤ Fintype.card (ι n) := by
    filter_upwards [h1_pos, h0_pos] with n h1n h0n; have := hle n; omega
  have hl2 : ∀ᶠ n in atTop,
      ∫ q, (S_cre n q - S_bern n q) ^ 2 ∂P_coup n ≤
        √(1 / (n₁ n : ℝ) + 1 / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) := by
    filter_upwards [h1_pos, h0_pos, hN2, hv_pos] with n h1n h0n hN2n hvCn
    have hle_n := hle n
    have hN_pos : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.mpr (by omega)
    have hN1_pos : (0 : ℝ) < (Fintype.card (ι n) : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN2n)
    have h1_r : (0 : ℝ) < n₁ n := Nat.cast_pos.mpr h1n
    have h0_r : (0 : ℝ) < ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) := Nat.cast_pos.mpr h0n
    have hp_eq : p n = ⟨(n₁ n : ℝ) / (Fintype.card (ι n) : ℝ),
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        (div_le_one hN_pos).mpr (by exact_mod_cast hle_n)⟩ := dite_eq_left (by omega)
    have hbd := integral_sq_sub_permToAssign_le (e n) hle_n hN2n (hsum0 n)
    rw [← hp_eq] at hbd
    have hsq_eq : ∀ q : Ω n, (S_cre n q - S_bern n q) ^ 2 =
        (∑ i ∈ armSet (Z_bern n q) true, c n i -
          ∑ i ∈ armSet (Z_cre n q) true, c n i) ^ 2 / vC n := fun q ↦ by
      dsimp only [S_cre, S_bern]; rw [← sub_div, div_pow, Real.sq_sqrt hvCn.le]; congr 1; ring
    simp_rw [hsq_eq]
    rw [integral_div]
    refine (div_le_div_of_nonneg_right hbd hvCn.le).trans_eq ?_
    have hsum_pos : 0 < ∑ i : ι n, (c n i) ^ 2 := by
      by_contra hle0
      have hle_z : ∑ i : ι n, (c n i) ^ 2 = 0 :=
        le_antisymm (not_lt.mp hle0) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [hle_z, mul_zero] at hvCn; exact lt_irrefl 0 hvCn
    have hadd_r : (n₁ n : ℝ) + ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) = Fintype.card (ι n) := by
      exact_mod_cast Nat.add_sub_of_le hle_n
    let x : ℝ := (n₁ n : ℝ) * ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) / (Fintype.card (ι n) : ℝ)
    have hx_pos : 0 < x := div_pos (mul_pos h1_r h0_r) hN_pos
    have hdiv_sqrt : √x / x = (√x)⁻¹ := by
      rw [div_eq_iff hx_pos.ne', inv_mul_eq_div, eq_div_iff (Real.sqrt_pos.mpr hx_pos).ne',
        mul_comm, Real.mul_self_sqrt hx_pos.le]
    rw [show (((n₁ n : ℝ) * ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
            ((Fintype.card (ι n) : ℝ) * ((Fintype.card (ι n) : ℝ) - 1))) *
            ∑ i : ι n, (c n i) ^ 2) =
          x / ((Fintype.card (ι n) : ℝ) - 1) * ∑ i : ι n, (c n i) ^ 2 by
        dsimp only [x]; field_simp [hN_pos.ne', hN1_pos.ne'],
      mul_div_mul_right _ _ hsum_pos.ne',
      div_div_div_cancel_right₀ hN1_pos.ne', hdiv_sqrt, ← Real.sqrt_inv]
    congr 1; dsimp only [x]; rw [← hadd_r]; field_simp [h1_r.ne', h0_r.ne']; ring
  have hdist_lim : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P_coup n).real {q | ε ≤ dist (S_cre n q) (S_bern n q)}) atTop (𝓝 0) := by
    intro ε hε
    have hrt0 : Tendsto (fun n ↦ √(1 / (n₁ n : ℝ) + 1 / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) /
        ε ^ 2) atTop (𝓝 0) := by
      have h1_0 : Tendsto (fun n ↦ (1 : ℝ) / (n₁ n : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat.comp hn₁
      have h0_0 : Tendsto (fun n ↦ (1 : ℝ) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ))
          atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat.comp hn₀
      have hsum0' := h1_0.add h0_0
      rw [add_zero] at hsum0'
      have hrt := (Real.continuous_sqrt.tendsto 0).comp hsum0'
      rw [Real.sqrt_zero] at hrt
      simpa [zero_div] using hrt.div_const (ε ^ 2)
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hrt0
    filter_upwards [hl2] with n hl2n
    have hmarkov : (P_coup n).real {q | ε ≤ dist (S_cre n q) (S_bern n q)} ≤
        (∫ q, (S_cre n q - S_bern n q) ^ 2 ∂P_coup n) / ε ^ 2 := by
      have hp : ∀ q : Ω n,
          ({r : Ω n | ε ≤ |S_cre n r - S_bern n r|}).indicator (fun _ ↦ ε ^ 2) q ≤
            (S_cre n q - S_bern n q) ^ 2 := fun q ↦ by
        by_cases hq : ε ≤ |S_cre n q - S_bern n q|
        · rw [Set.indicator_of_mem hq]
          exact (sq_le_sq' (by linarith [abs_nonneg (S_cre n q - S_bern n q)]) hq).trans_eq
            (sq_abs _)
        · rw [Set.indicator_of_notMem hq]; exact sq_nonneg _
      have hint := integral_mono (Integrable.of_finite (μ := P_coup n))
        (Integrable.of_finite (μ := P_coup n)) hp
      rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul] at hint
      simpa only [Real.dist_eq] using (le_div_iff₀ (sq_pos_of_pos hε)).mpr hint
    exact hmarkov.trans (div_le_div_of_nonneg_right hl2n (sq_nonneg ε))
  have hS_cre_dist := tendstoInDistribution_of_tendsto_measure_dist_ge hS_bern_dist
    (fun n ↦ (measurable_of_countable _).aemeasurable) hdist_lim
  refine ⟨fun n ↦ (measurable_of_countable _).aemeasurable, aemeasurable_id, ?_⟩
  refine hS_cre_dist.tendsto.congr fun n ↦ ?_
  congr 1
  have hmap_cre : (P_coup n).map (Z_cre n) = creSubsetMeasure (ι n) (n₁ n) := by
    have hfst : ((@uniformOn (Equiv.Perm (Fin (Fintype.card (ι n)))) ⊤ Set.univ).prod
        (bernoulliHomMeasure (Fin (Fintype.card (ι n))) (p n))).map Prod.fst =
        @uniformOn (Equiv.Perm (Fin (Fintype.card (ι n)))) ⊤ Set.univ := by
      have : MeasurableSingletonClass (Equiv.Perm (Fin (Fintype.card (ι n)))) := ⟨fun _ ↦ trivial⟩
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hZ : Z_cre n = permToAssign (e n) (n₁ n) ∘ Prod.fst := rfl
    rw [hZ, ← Measure.map_map (measurable_of_countable _) measurable_fst, hfst,
      map_permToAssign_uniformOn (e n) (hle n)]
  have hS_cre_eq : S_cre n = (fun Z ↦ (∑ i ∈ armSet Z true, c n i) / √(vC n)) ∘ Z_cre n := rfl
  rw [hS_cre_eq, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    hmap_cre]

/-- **Zero-sum finite-population CLT with limiting variance `v₀ ≥ 0`** (covering both `v₀ > 0`
via Slutsky scaling and `v₀ = 0` via Chebyshev concentration). -/
theorem tendstoInDistribution_sum_armSet_true_creSubsetMeasure
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (n₁ : ℕ → ℕ) (c : ∀ n, ι n → ℝ) (r : ℕ → ℝ)
    {v₀ : ℝ} (hv₀ : 0 ≤ v₀)
    (hn₁ : Tendsto n₁ atTop atTop)
    (hn₀ : Tendsto (fun n ↦ Fintype.card (ι n) - n₁ n) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (hr_pos : ∀ᶠ n in atTop, 0 < r n)
    (hsum0 : ∀ n, ∑ i : ι n, c n i = 0)
    (hvar : Tendsto (fun n ↦ (r n) ^ 2 *
      (((n₁ n : ℝ) * ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
        ((Fintype.card (ι n) : ℝ) * ((Fintype.card (ι n) : ℝ) - 1))) *
        ∑ i : ι n, (c n i) ^ 2)) atTop (𝓝 v₀))
    (hmax : Tendsto (fun n ↦ (r n) ^ 2 * fpMaxSq (c n)) atTop (𝓝 0)) :
    have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
      fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
    TendstoInDistribution (fun n Z ↦ r n * ∑ i ∈ armSet Z true, c n i)
      atTop (id : ℝ → ℝ) (fun n ↦ creSubsetMeasure (ι n) (n₁ n))
      (gaussianReal 0 (NNReal.mk v₀ hv₀)) := by
  classical
  have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
    fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
  let P : (n : ℕ) → Measure (ι n → Bool) := fun n ↦ creSubsetMeasure (ι n) (n₁ n)
  let vC : ℕ → ℝ := fun n ↦ ((n₁ n : ℝ) * ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
    ((Fintype.card (ι n) : ℝ) * ((Fintype.card (ι n) : ℝ) - 1))) * ∑ i : ι n, (c n i) ^ 2
  rcases eq_or_lt_of_le hv₀ with rfl | hv₀_pos
  · have hconst : TendstoInDistribution (fun _ (_ : ι _ → Bool) ↦ (0 : ℝ)) atTop (id : ℝ → ℝ)
        P (gaussianReal 0 (NNReal.mk 0 hv₀)) := by
      refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_id, ?_⟩
      refine tendsto_const_nhds.congr fun n ↦ ?_
      exact ProbabilityMeasure.toMeasure_injective (by simp [Measure.map_const])
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hconst
      (fun n ↦ (measurable_of_countable _).aemeasurable) fun ε hε ↦ ?_
    have hlim : Tendsto (fun n ↦ ((r n) ^ 2 * vC n) / ε ^ 2) atTop (𝓝 0) := by
      simpa [zero_div] using hvar.div_const (ε ^ 2)
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_) hlim
    simp only [Real.dist_eq, sub_zero]
    refine (creSubsetMeasure_real_abs_ge_le (n₁ n) _ hε).trans ?_
    simp_rw [mul_pow, integral_const_mul, integral_sq_sum_armSet_true_of_sum_eq_zero (hle n)
      (hsum0 n)]
    dsimp only [vC]; exact le_rfl
  · have hpos_r2v : ∀ᶠ n in atTop, 0 < (r n) ^ 2 * vC n :=
      (tendsto_order.1 hvar).1 0 hv₀_pos
    have hv_pos : ∀ᶠ n in atTop, 0 < vC n := by
      filter_upwards [hr_pos, hpos_r2v] with n hrn hr2v
      exact pos_of_mul_pos_right hr2v (sq_nonneg _)
    have hmax_vC : Tendsto (fun n ↦ fpMaxSq (c n) / vC n) atTop (𝓝 0) := by
      have hdiv := hmax.div hvar hv₀_pos.ne'
      rw [zero_div] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [hr_pos] with n hrn
      dsimp only [Pi.div_apply, vC]
      field_simp [hrn.ne']
    have hclt := tendstoInDistribution_sum_armSet_true_div_sqrt_creSubsetMeasure n₁ c hn₁ hn₀ hle
      hsum0 hv_pos hmax_vC
    let s : (n : ℕ) → (ι n → Bool) → ℝ := fun n _ ↦ r n * √(vC n)
    have hs_lim : Tendsto (fun n ↦ r n * √(vC n)) atTop (𝓝 (√v₀)) := by
      have hrt : Tendsto (fun n ↦ √((r n) ^ 2 * vC n)) atTop (𝓝 (√v₀)) :=
        (Real.continuous_sqrt.tendsto v₀).comp hvar
      refine hrt.congr' ?_
      filter_upwards [hr_pos] with n hrn
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hrn.le]
    have hprod := hclt.continuous_comp_prodMk_of_tendsto_measure_dist_ge (c := √v₀)
      (g := fun p : ℝ × ℝ ↦ p.2 * p.1) (continuous_snd.mul continuous_fst)
      (fun _ ↦ aemeasurable_const) fun ε hε ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_order.1 hs_lim).1 (√v₀ - ε) (by linarith),
          (tendsto_order.1 hs_lim).2 (√v₀ + ε) (by linarith)] with n hn1 hn2
        have hemp : {Z : ι n → Bool | ε ≤ dist (r n * √(vC n)) (√v₀)} = ∅ := by
          ext Z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
            Real.dist_eq]
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        rw [hemp, measureReal_empty]
    have hfinal := tendstoInDistribution_of_tendsto_measure_dist_ge hprod
      (fun n ↦ (measurable_of_countable _).aemeasurable) fun ε hε ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hv_pos] with n hvn
        have hemp : {Z : ι n → Bool | ε ≤ dist (r n * ∑ i ∈ armSet Z true, c n i)
            ((r n * √(vC n)) * ((∑ i ∈ armSet Z true, c n i) / √(vC n)))} = ∅ := by
          ext Z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          rw [mul_assoc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hvn).ne', dist_self]
          exact hε
        rw [hemp, measureReal_empty]
    refine ⟨fun n ↦ (measurable_of_countable _).aemeasurable, aemeasurable_id, ?_⟩
    have hmap_g : (gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ √v₀ * id x) =
        gaussianReal 0 (NNReal.mk v₀ hv₀) := by
      have h1 : (fun x : ℝ ↦ √v₀ * id x) = fun x : ℝ ↦ √v₀ * x := rfl
      rw [h1, gaussianReal_map_const_mul, mul_zero, mul_one]
      exact congrArg (gaussianReal 0) (NNReal.coe_injective (Real.sq_sqrt hv₀))
    have ht := hfinal.tendsto
    have hprob_eq : ((gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ √v₀ * id x)).toProbabilityMeasure =
        ((gaussianReal 0 (NNReal.mk v₀ hv₀)).map id).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective (hmap_g.trans Measure.map_id.symm)
    rw [hprob_eq] at ht; exact ht

end UnivariateHajekCLT

/-! ### 3. Difference-in-Means and Multivariate Finite-Population CLTs -/

section DiffInMeansAndMultivariateCLT

private lemma fpMaxSq_neymanCentered_le {ι : Type*} [Fintype ι] {n₁ : ℕ} (hn₁ : 0 < n₁)
    (hn₀ : n₁ < Fintype.card ι) (q₁ q₀ : ι → ℝ) :
    fpMaxSq (neymanCentered n₁ q₁ q₀) ≤
      2 * (fpMaxSq (fun i ↦ q₁ i - fpMean q₁) + fpMaxSq (fun i ↦ q₀ i - fpMean q₀)) /
        (((min n₁ (Fintype.card ι - n₁) : ℕ) : ℝ) ^ 2) := by
  have hm_pos : 0 < min n₁ (Fintype.card ι - n₁) := lt_min hn₁ (Nat.sub_pos_of_lt hn₀)
  have hm_le1 : ((min n₁ (Fintype.card ι - n₁) : ℕ) : ℝ) ≤ (n₁ : ℝ) :=
    Nat.cast_le.mpr (min_le_left _ _)
  have hm_le0 : ((min n₁ (Fintype.card ι - n₁) : ℕ) : ℝ) ≤
      ((Fintype.card ι - n₁ : ℕ) : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
  refine (fpMaxSq_le_iff (div_nonneg (mul_nonneg zero_le_two (add_nonneg (fpMaxSq_nonneg _)
    (fpMaxSq_nonneg _))) (sq_nonneg _))).mpr fun i ↦ ?_
  rw [neymanCentered_apply]
  have h1 : ((q₁ i - fpMean q₁) / (n₁ : ℝ)) ^ 2 ≤
      fpMaxSq (fun j ↦ q₁ j - fpMean q₁) / (((min n₁ (Fintype.card ι - n₁) : ℕ) : ℝ) ^ 2) := by
    rw [div_pow]
    exact div_le_div₀ (fpMaxSq_nonneg _) (sq_le_fpMaxSq (fun j ↦ q₁ j - fpMean q₁) i)
      (sq_pos_of_pos (Nat.cast_pos.mpr hm_pos)) (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le1 2)
  have h0 : ((q₀ i - fpMean q₀) / ((Fintype.card ι - n₁ : ℕ) : ℝ)) ^ 2 ≤
      fpMaxSq (fun j ↦ q₀ j - fpMean q₀) / (((min n₁ (Fintype.card ι - n₁) : ℕ) : ℝ) ^ 2) := by
    rw [div_pow]
    exact div_le_div₀ (fpMaxSq_nonneg _) (sq_le_fpMaxSq (fun j ↦ q₀ j - fpMean q₀) i)
      (sq_pos_of_pos (Nat.cast_pos.mpr hm_pos)) (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le0 2)
  calc ((q₁ i - fpMean q₁) / (n₁ : ℝ) +
          (q₀ i - fpMean q₀) / ((Fintype.card ι - n₁ : ℕ) : ℝ)) ^ 2
      ≤ 2 * (((q₁ i - fpMean q₁) / (n₁ : ℝ)) ^ 2 +
          ((q₀ i - fpMean q₀) / ((Fintype.card ι - n₁ : ℕ) : ℝ)) ^ 2) := by
        nlinarith [sq_nonneg (((q₁ i - fpMean q₁) / (n₁ : ℝ)) -
          ((q₀ i - fpMean q₀) / ((Fintype.card ι - n₁ : ℕ) : ℝ)))]
    _ ≤ 2 * (fpMaxSq (fun j ↦ q₁ j - fpMean q₁) /
            (((min n₁ (Fintype.card ι - n₁) : ℕ) : ℝ) ^ 2) +
          fpMaxSq (fun j ↦ q₀ j - fpMean q₀) /
            (((min n₁ (Fintype.card ι - n₁) : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h0) zero_le_two
    _ = _ := by ring

/-- **Standardized difference-in-means finite-population CLT**: under complete randomization,
`(fpDiffInMeans Z (q₁ n) (q₀ n) - (fpMean (q₁ n) - fpMean (q₀ n))) /`
`√(neymanVar (n₁ n) (q₁ n) (q₀ n))` converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_diffInMeans_div_sqrt_creSubsetMeasure
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (n₁ : ℕ → ℕ) (q₁ q₀ : ∀ n, ι n → ℝ)
    (hn₁ : Tendsto n₁ atTop atTop)
    (hn₀ : Tendsto (fun n ↦ Fintype.card (ι n) - n₁ n) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (hV_pos : ∀ᶠ n in atTop, 0 < neymanVar (n₁ n) (q₁ n) (q₀ n))
    (hmax₁ : Tendsto (fun n ↦ fpMaxSq (fun i ↦ q₁ n i - fpMean (q₁ n)) /
      (((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2 *
        neymanVar (n₁ n) (q₁ n) (q₀ n))) atTop (𝓝 0))
    (hmax₀ : Tendsto (fun n ↦ fpMaxSq (fun i ↦ q₀ n i - fpMean (q₀ n)) /
      (((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2 *
        neymanVar (n₁ n) (q₁ n) (q₀ n))) atTop (𝓝 0)) :
    have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
      fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
    TendstoInDistribution
      (fun n Z ↦ (fpDiffInMeans Z (q₁ n) (q₀ n) - (fpMean (q₁ n) - fpMean (q₀ n))) /
        √(neymanVar (n₁ n) (q₁ n) (q₀ n)))
      atTop (id : ℝ → ℝ) (fun n ↦ creSubsetMeasure (ι n) (n₁ n)) (gaussianReal 0 1) := by
  classical
  have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
    fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
  let c : ∀ n, ι n → ℝ := fun n ↦ neymanCentered (n₁ n) (q₁ n) (q₀ n)
  have h1_pos : ∀ᶠ n in atTop, 0 < n₁ n := hn₁.eventually (eventually_ge_atTop 1)
  have h0_pos : ∀ᶠ n in atTop, 0 < Fintype.card (ι n) - n₁ n :=
    hn₀.eventually (eventually_ge_atTop 1)
  have hv_eq : ∀ᶠ n in atTop,
      ((n₁ n : ℝ) * ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
        ((Fintype.card (ι n) : ℝ) * ((Fintype.card (ι n) : ℝ) - 1))) * ∑ i : ι n, (c n i) ^ 2 =
      neymanVar (n₁ n) (q₁ n) (q₀ n) := by
    filter_upwards [h1_pos, h0_pos] with n h1n h0n
    have := hle n
    exact (neymanVar_eq_sum_sq_centered h1n (by omega) (q₁ n) (q₀ n)).symm
  have hv_pos : ∀ᶠ n in atTop,
      0 < ((n₁ n : ℝ) * ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
        ((Fintype.card (ι n) : ℝ) * ((Fintype.card (ι n) : ℝ) - 1))) * ∑ i : ι n, (c n i) ^ 2 :=
    hv_eq.mp (hV_pos.mono fun n hVn heq ↦ heq.symm ▸ hVn)
  have hmax : Tendsto (fun n ↦ fpMaxSq (c n) /
      (((n₁ n : ℝ) * ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
        ((Fintype.card (ι n) : ℝ) * ((Fintype.card (ι n) : ℝ) - 1))) *
        ∑ i : ι n, (c n i) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n ↦ ?_) ?_
      (by simpa only [add_zero, mul_zero] using (hmax₁.add hmax₀).const_mul (2 : ℝ))
    · rcases Nat.eq_zero_or_pos (Fintype.card (ι n)) with h0 | hpos
      · simp [h0]
      · exact div_nonneg (fpMaxSq_nonneg _) (mul_nonneg (div_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hpos))))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    · filter_upwards [h1_pos, h0_pos, hv_eq, hV_pos] with n h1n h0n heq hVn
      have := hle n
      rw [heq]
      refine (div_le_div_of_nonneg_right
        (fpMaxSq_neymanCentered_le h1n (by omega) (q₁ n) (q₀ n)) hVn.le).trans_eq ?_
      ring
  have hclt := tendstoInDistribution_sum_armSet_true_div_sqrt_creSubsetMeasure n₁ c hn₁ hn₀ hle
    (fun n ↦ sum_neymanCentered (n₁ n) (q₁ n) (q₀ n)) hv_pos hmax
  refine ⟨fun n ↦ (measurable_of_countable _).aemeasurable, aemeasurable_id, ?_⟩
  refine hclt.tendsto.congr' ?_
  filter_upwards [h1_pos, h0_pos, hv_eq] with n h1n h0n heq
  have := hle n
  have hae : (fun Z : ι n → Bool ↦
      (∑ i ∈ armSet Z true, c n i) /
        √(((n₁ n : ℝ) * ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
          ((Fintype.card (ι n) : ℝ) * ((Fintype.card (ι n) : ℝ) - 1))) *
          ∑ i : ι n, (c n i) ^ 2)) =ᵐ[creSubsetMeasure (ι n) (n₁ n)]
      fun Z ↦ (fpDiffInMeans Z (q₁ n) (q₀ n) - (fpMean (q₁ n) - fpMean (q₀ n))) /
        √(neymanVar (n₁ n) (q₁ n) (q₀ n)) := by
    refine (ae_card_true_creSubsetMeasure (ι n) (n₁ n)).mono fun Z hZ ↦ ?_
    dsimp only
    rw [heq, diffInMeans_sub_eq_sum_armSet_true h1n (by omega) (mem_creAssignmentSet.mpr hZ)]
  exact ProbabilityMeasure.toMeasure_injective (Measure.map_congr hae)

/-- **Scaled difference-in-means finite-population CLT** with limiting variance `v₀ ≥ 0`
(covering both `v₀ > 0` and degenerate `v₀ = 0`). -/
theorem tendstoInDistribution_diffInMeans_creSubsetMeasure
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (n₁ : ℕ → ℕ) (q₁ q₀ : ∀ n, ι n → ℝ) (r : ℕ → ℝ)
    {v₀ : ℝ} (hv₀ : 0 ≤ v₀)
    (hn₁ : Tendsto n₁ atTop atTop)
    (hn₀ : Tendsto (fun n ↦ Fintype.card (ι n) - n₁ n) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (hr_pos : ∀ᶠ n in atTop, 0 < r n)
    (hvar : Tendsto (fun n ↦ (r n) ^ 2 * neymanVar (n₁ n) (q₁ n) (q₀ n)) atTop (𝓝 v₀))
    (hmax₁ : Tendsto (fun n ↦ (r n) ^ 2 * fpMaxSq (fun i ↦ q₁ n i - fpMean (q₁ n)) /
      ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2) atTop (𝓝 0))
    (hmax₀ : Tendsto (fun n ↦ (r n) ^ 2 * fpMaxSq (fun i ↦ q₀ n i - fpMean (q₀ n)) /
      ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2) atTop (𝓝 0)) :
    have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
      fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
    TendstoInDistribution
      (fun n Z ↦ r n * (fpDiffInMeans Z (q₁ n) (q₀ n) - (fpMean (q₁ n) - fpMean (q₀ n))))
      atTop (id : ℝ → ℝ) (fun n ↦ creSubsetMeasure (ι n) (n₁ n))
      (gaussianReal 0 (NNReal.mk v₀ hv₀)) := by
  classical
  have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
    fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
  let c : ∀ n, ι n → ℝ := fun n ↦ neymanCentered (n₁ n) (q₁ n) (q₀ n)
  have h1_pos : ∀ᶠ n in atTop, 0 < n₁ n := hn₁.eventually (eventually_ge_atTop 1)
  have h0_pos : ∀ᶠ n in atTop, 0 < Fintype.card (ι n) - n₁ n :=
    hn₀.eventually (eventually_ge_atTop 1)
  have hv_eq : ∀ᶠ n in atTop,
      ((n₁ n : ℝ) * ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
        ((Fintype.card (ι n) : ℝ) * ((Fintype.card (ι n) : ℝ) - 1))) * ∑ i : ι n, (c n i) ^ 2 =
      neymanVar (n₁ n) (q₁ n) (q₀ n) := by
    filter_upwards [h1_pos, h0_pos] with n h1n h0n
    have := hle n
    exact (neymanVar_eq_sum_sq_centered h1n (by omega) (q₁ n) (q₀ n)).symm
  have hvar' : Tendsto (fun n ↦ (r n) ^ 2 *
      (((n₁ n : ℝ) * ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
        ((Fintype.card (ι n) : ℝ) * ((Fintype.card (ι n) : ℝ) - 1))) *
        ∑ i : ι n, (c n i) ^ 2)) atTop (𝓝 v₀) := by
    refine hvar.congr' ?_
    filter_upwards [hv_eq] with n heq
    rw [heq]
  have hmax' : Tendsto (fun n ↦ (r n) ^ 2 * fpMaxSq (c n)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n ↦ mul_nonneg (sq_nonneg _) (fpMaxSq_nonneg _)) ?_
      (by simpa only [add_zero, mul_zero] using (hmax₁.add hmax₀).const_mul (2 : ℝ))
    filter_upwards [h1_pos, h0_pos] with n h1n h0n
    have := hle n
    refine (mul_le_mul_of_nonneg_left
      (fpMaxSq_neymanCentered_le h1n (by omega) (q₁ n) (q₀ n)) (sq_nonneg _)).trans_eq ?_
    ring
  have hclt := tendstoInDistribution_sum_armSet_true_creSubsetMeasure n₁ c r hv₀ hn₁ hn₀ hle hr_pos
    (fun n ↦ sum_neymanCentered (n₁ n) (q₁ n) (q₀ n)) hvar' hmax'
  refine ⟨fun n ↦ (measurable_of_countable _).aemeasurable, aemeasurable_id, ?_⟩
  refine hclt.tendsto.congr' ?_
  filter_upwards [h1_pos, h0_pos] with n h1n h0n
  have := hle n
  have hae : (fun Z : ι n → Bool ↦ r n * ∑ i ∈ armSet Z true, c n i) =ᵐ[
        creSubsetMeasure (ι n) (n₁ n)]
      fun Z ↦ r n * (fpDiffInMeans Z (q₁ n) (q₀ n) - (fpMean (q₁ n) - fpMean (q₀ n))) := by
    refine (ae_card_true_creSubsetMeasure (ι n) (n₁ n)).mono fun Z hZ ↦ ?_
    dsimp only
    rw [diffInMeans_sub_eq_sum_armSet_true h1n (by omega) (mem_creAssignmentSet.mpr hZ)]
  exact ProbabilityMeasure.toMeasure_injective (Measure.map_congr hae)

/-- Exact finite-population Neyman covariance matrix for a `κ`-indexed family of potential
outcome pairs `(q₁, q₀)`. -/
def neymanCovMatrix {ι κ : Type*} [Fintype ι] (n₁ : ℕ) (q₁ q₀ : κ → ι → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun a b ↦ neymanCov n₁ (q₁ a) (q₀ a) (q₁ b) (q₀ b)

lemma neymanCovMatrix_def {ι κ : Type*} [Fintype ι] (n₁ : ℕ) (q₁ q₀ : κ → ι → ℝ) :
    neymanCovMatrix n₁ q₁ q₀ = Matrix.of fun a b ↦ neymanCov n₁ (q₁ a) (q₀ a) (q₁ b) (q₀ b) := by
  rfl

@[simp] theorem neymanCovMatrix_apply {ι κ : Type*} [Fintype ι] (n₁ : ℕ) (q₁ q₀ : κ → ι → ℝ)
    (a b : κ) : neymanCovMatrix n₁ q₁ q₀ a b = neymanCov n₁ (q₁ a) (q₀ a) (q₁ b) (q₀ b) := by
  rfl

/-- Symmetry of `neymanCovMatrix`. -/
theorem neymanCovMatrix_isSymm {ι κ : Type*} [Fintype ι] (n₁ : ℕ) (q₁ q₀ : κ → ι → ℝ) :
    (neymanCovMatrix n₁ q₁ q₀).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, neymanCovMatrix_apply, neymanCov_def, fpCov_comm]

private lemma fpMean_linearComb {ι κ : Type*} [Fintype ι] [Fintype κ] (u : κ → ℝ)
    (q : κ → ι → ℝ) : fpMean (fun i ↦ ∑ k : κ, u k * q k i) = ∑ k : κ, u k * fpMean (q k) := by
  simp only [fpMean_def]; rw [Finset.sum_comm, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, mul_div_assoc]

private lemma armMean_linearComb {ι κ : Type*} [Fintype ι] [Fintype κ] (Z : ι → Bool) (z : Bool)
    (u : κ → ℝ) (q : κ → ι → ℝ) :
    armMean Z (fun i ↦ ∑ k : κ, u k * q k i) z = ∑ k : κ, u k * armMean Z (q k) z := by
  simp only [armMean_def]; rw [Finset.sum_comm, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, mul_div_assoc]

private lemma diffInMeans_linearComb {ι κ : Type*} [Fintype ι] [Fintype κ] (Z : ι → Bool)
    (u : κ → ℝ) (q₁ q₀ : κ → ι → ℝ) :
    fpDiffInMeans Z (fun i ↦ ∑ k : κ, u k * q₁ k i) (fun i ↦ ∑ k : κ, u k * q₀ k i) =
      ∑ k : κ, u k * fpDiffInMeans Z (q₁ k) (q₀ k) := by
  simp only [fpDiffInMeans_def, armMean_linearComb, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma neymanCentered_linearComb {ι κ : Type*} [Fintype ι] [Fintype κ] (n₁ : ℕ)
    (u : κ → ℝ) (q₁ q₀ : κ → ι → ℝ) (i : ι) :
    neymanCentered n₁ (fun j ↦ ∑ k : κ, u k * q₁ k j) (fun j ↦ ∑ k : κ, u k * q₀ k j) i =
      ∑ k : κ, u k * neymanCentered n₁ (q₁ k) (q₀ k) i := by
  simp only [neymanCentered_apply, fpMean_linearComb, ← Finset.sum_sub_distrib, Finset.sum_div,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_neymanCovMatrix_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ] {n₁ : ℕ}
    (hn₁ : 0 < n₁) (hn₀ : n₁ < Fintype.card ι) (u : κ → ℝ) (q₁ q₀ : κ → ι → ℝ) :
    u ⬝ᵥ (neymanCovMatrix n₁ q₁ q₀ *ᵥ u) =
      neymanVar n₁ (fun i ↦ ∑ k : κ, u k * q₁ k i) (fun i ↦ ∑ k : κ, u k * q₀ k i) := by
  rw [neymanVar_eq_sum_sq_centered hn₁ hn₀]
  simp only [dotProduct, Matrix.mulVec, neymanCovMatrix_apply]
  simp_rw [neymanCov_eq_sum_mul_centered hn₁ hn₀, neymanCentered_linearComb, sq]
  simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  have hswap : ∀ F : ι → κ → κ → ℝ,
      (∑ i : ι, ∑ b : κ, ∑ a : κ, F i b a) = ∑ a : κ, ∑ b : κ, ∑ i : ι, F i b a := fun F ↦ by
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Positive semidefiniteness of `neymanCovMatrix` whenever `0 < n₁ < Fintype.card ι`. -/
theorem posSemidef_neymanCovMatrix {ι κ : Type*} [Fintype ι] [Finite κ] {n₁ : ℕ}
    (hn₁ : 0 < n₁) (hn₀ : n₁ < Fintype.card ι) (q₁ q₀ : κ → ι → ℝ) :
    (neymanCovMatrix n₁ q₁ q₀).PosSemidef := by
  have := Fintype.ofFinite κ
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (neymanCovMatrix_isSymm n₁ q₁ q₀), fun u ↦ ?_⟩
  rw [star_trivial, dotProduct_neymanCovMatrix_mulVec hn₁ hn₀]
  exact neymanVar_nonneg hn₁ hn₀ _ _

/-- **Multivariate difference-in-means finite-population CLT**: under complete randomization,
if `(r n)^2 • neymanCovMatrix (n₁ n) (q₁ n) (q₀ n) → S₀` and each coordinate satisfies the
finite-population Lindeberg condition, the scaled difference-in-means vector converges in
distribution to `multivariateGaussian 0 S₀` (proved via Cramér–Wold). -/
theorem tendstoInDistribution_multivariate_diffInMeans_creSubsetMeasure
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n₁ : ℕ → ℕ) (q₁ q₀ : ∀ n, κ → ι n → ℝ) (r : ℕ → ℝ) (S₀ : Matrix κ κ ℝ)
    (hn₁ : Tendsto n₁ atTop atTop)
    (hn₀ : Tendsto (fun n ↦ Fintype.card (ι n) - n₁ n) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (hr_pos : ∀ᶠ n in atTop, 0 < r n)
    (hcov : Tendsto (fun n ↦ (r n) ^ 2 • neymanCovMatrix (n₁ n) (q₁ n) (q₀ n)) atTop (𝓝 S₀))
    (hmax₁ : ∀ k : κ, Tendsto (fun n ↦
      (r n) ^ 2 * fpMaxSq (fun i ↦ q₁ n k i - fpMean (q₁ n k)) /
        ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2) atTop (𝓝 0))
    (hmax₀ : ∀ k : κ, Tendsto (fun n ↦
      (r n) ^ 2 * fpMaxSq (fun i ↦ q₀ n k i - fpMean (q₀ n k)) /
        ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2) atTop (𝓝 0)) :
    have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
      fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
    TendstoInDistribution
      (fun n Z ↦ WithLp.toLp 2 fun k : κ ↦
        r n * (fpDiffInMeans Z (q₁ n k) (q₀ n k) - (fpMean (q₁ n k) - fpMean (q₀ n k))))
      atTop (id : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
      (fun n ↦ creSubsetMeasure (ι n) (n₁ n)) (multivariateGaussian 0 S₀) := by
  classical
  have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
    fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
  have h1_pos : ∀ᶠ n in atTop, 0 < n₁ n := hn₁.eventually (eventually_ge_atTop 1)
  have h0_pos : ∀ᶠ n in atTop, 0 < Fintype.card (ι n) - n₁ n :=
    hn₀.eventually (eventually_ge_atTop 1)
  have hS₀ : S₀.PosSemidef := by
    have hpsd_ev : ∀ᶠ n in atTop,
        ((r n) ^ 2 • neymanCovMatrix (n₁ n) (q₁ n) (q₀ n)).PosSemidef := by
      filter_upwards [h1_pos, h0_pos] with n h1n h0n
      have := hle n
      exact (posSemidef_neymanCovMatrix h1n (by omega) (q₁ n) (q₀ n)).smul (sq_nonneg _)
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun u ↦ ?_⟩
    · ext a b
      simp only [Matrix.conjTranspose_apply, star_trivial]
      have hcont_ab : Continuous fun M : Matrix κ κ ℝ ↦ M a b :=
        (continuous_apply b).comp (continuous_apply a)
      have hcont_ba : Continuous fun M : Matrix κ κ ℝ ↦ M b a :=
        (continuous_apply a).comp (continuous_apply b)
      have hlim_ab : Tendsto (fun n ↦ ((r n) ^ 2 • neymanCovMatrix (n₁ n) (q₁ n) (q₀ n)) a b)
          atTop (𝓝 (S₀ a b)) := hcont_ab.continuousAt.tendsto.comp hcov
      have hlim_ba : Tendsto (fun n ↦ ((r n) ^ 2 • neymanCovMatrix (n₁ n) (q₁ n) (q₀ n)) b a)
          atTop (𝓝 (S₀ b a)) := hcont_ba.continuousAt.tendsto.comp hcov
      have hsymm : (fun n ↦ ((r n) ^ 2 • neymanCovMatrix (n₁ n) (q₁ n) (q₀ n)) b a) =
          fun n ↦ ((r n) ^ 2 • neymanCovMatrix (n₁ n) (q₁ n) (q₀ n)) a b := by
        ext n
        simp only [Matrix.smul_apply, smul_eq_mul, neymanCovMatrix_apply, neymanCov_def, fpCov_comm]
      exact tendsto_nhds_unique hlim_ba (hsymm.symm ▸ hlim_ab)
    · have hcont : Continuous fun M : Matrix κ κ ℝ ↦ u ⬝ᵥ (M *ᵥ u) := by
        simp only [dotProduct, Matrix.mulVec]; fun_prop
      refine ge_of_tendsto (hcont.continuousAt.tendsto.comp hcov) ?_
      filter_upwards [hpsd_ev] with n hM
      simpa only [Function.comp_apply, star_trivial] using hM.dotProduct_mulVec_nonneg u
  refine (tendstoInDistribution_multivariateGaussian_iff hS₀
    (fun n ↦ (measurable_of_countable _).aemeasurable)
    (HasLaw.id (μ := multivariateGaussian 0 S₀))).mpr fun u ↦ ?_
  let U₁ : ∀ n, ι n → ℝ := fun n i ↦ ∑ k : κ, u.ofLp k * q₁ n k i
  let U₀ : ∀ n, ι n → ℝ := fun n i ↦ ∑ k : κ, u.ofLp k * q₀ n k i
  have hv₀_nn : 0 ≤ u.ofLp ⬝ᵥ (S₀ *ᵥ u.ofLp) := hS₀.dotProduct_mulVec_nonneg u.ofLp
  have hvar_u : Tendsto (fun n ↦ (r n) ^ 2 * neymanVar (n₁ n) (U₁ n) (U₀ n))
      atTop (𝓝 (u.ofLp ⬝ᵥ (S₀ *ᵥ u.ofLp))) := by
    have hcont : Continuous fun M : Matrix κ κ ℝ ↦ u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by
      simp only [dotProduct, Matrix.mulVec]; fun_prop
    refine (hcont.continuousAt.tendsto.comp hcov).congr' ?_
    filter_upwards [h1_pos, h0_pos] with n h1n h0n
    have := hle n; dsimp only [Function.comp_apply]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_neymanCovMatrix_mulVec h1n (by omega) u.ofLp (q₁ n) (q₀ n)]
  have hmax_bd : ∀ (q : ∀ n, κ → ι n → ℝ) (U : ∀ n, ι n → ℝ),
      (∀ n i, U n i = ∑ k : κ, u.ofLp k * q n k i) →
      (∀ k : κ, Tendsto (fun n ↦
        (r n) ^ 2 * fpMaxSq (fun i ↦ q n k i - fpMean (q n k)) /
          ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2) atTop (𝓝 0)) →
      Tendsto (fun n ↦ (r n) ^ 2 * fpMaxSq (fun i ↦ U n i - fpMean (U n)) /
        ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
    intro q U hU hmax_q
    have hlim_sum : Tendsto (fun n ↦ (∑ k : κ, (u.ofLp k) ^ 2) * ∑ k : κ,
        ((r n) ^ 2 * fpMaxSq (fun i ↦ q n k i - fpMean (q n k)) /
          ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum Finset.univ fun k _ ↦ hmax_q k).const_mul
        (∑ k : κ, (u.ofLp k) ^ 2)
    refine squeeze_zero' (.of_forall fun n ↦ div_nonneg
      (mul_nonneg (sq_nonneg _) (fpMaxSq_nonneg _)) (sq_nonneg _)) (.of_forall fun n ↦ ?_)
      hlim_sum
    have hfp_bd : fpMaxSq (fun i ↦ U n i - fpMean (U n)) ≤
        (∑ k : κ, (u.ofLp k) ^ 2) * ∑ k : κ, fpMaxSq (fun i ↦ q n k i - fpMean (q n k)) := by
      refine (fpMaxSq_le_iff (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ fpMaxSq_nonneg _))).mpr fun i ↦ ?_
      have hUi : U n i - fpMean (U n) = ∑ k : κ, u.ofLp k * (q n k i - fpMean (q n k)) := by
        rw [show U n = fun j ↦ ∑ k : κ, u.ofLp k * q n k j from funext (hU n),
          fpMean_linearComb, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hUi]
      refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u.ofLp
        (fun k ↦ q n k i - fpMean (q n k))).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ ↦ sq_le_fpMaxSq (fun j ↦ q n k j - fpMean (q n k)) i)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc (r n) ^ 2 * fpMaxSq (fun i ↦ U n i - fpMean (U n)) /
          ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2
        ≤ (r n) ^ 2 * ((∑ k : κ, (u.ofLp k) ^ 2) *
            ∑ k : κ, fpMaxSq (fun i ↦ q n k i - fpMean (q n k))) /
          ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfp_bd (sq_nonneg _)) (sq_nonneg _)
      _ = (∑ k : κ, (u.ofLp k) ^ 2) * ∑ k : κ,
          ((r n) ^ 2 * fpMaxSq (fun i ↦ q n k i - fpMean (q n k)) /
            ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2) := by
          rw [← Finset.sum_div, ← Finset.mul_sum]; ring
  have hclt_u := tendstoInDistribution_diffInMeans_creSubsetMeasure n₁ U₁ U₀ r hv₀_nn
    hn₁ hn₀ hle hr_pos hvar_u (hmax_bd q₁ U₁ (fun _ _ ↦ rfl) hmax₁)
    (hmax_bd q₀ U₀ (fun _ _ ↦ rfl) hmax₀)
  rw [inner_zero_left]
  refine ⟨fun n ↦ (measurable_of_countable _).aemeasurable, aemeasurable_id, ?_⟩
  refine hclt_u.tendsto.congr fun n ↦ ?_
  refine ProbabilityMeasure.toMeasure_injective
    (congrArg ((creSubsetMeasure (ι n) (n₁ n)).map ·) ?_)
  ext Z
  dsimp only [U₁, U₀]
  simp_rw [PiLp.inner_apply, diffInMeans_linearComb, fpMean_linearComb]
  simp only [RCLike.inner_apply, conj_trivial, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

end DiffInMeansAndMultivariateCLT

end ProbabilityTheory
