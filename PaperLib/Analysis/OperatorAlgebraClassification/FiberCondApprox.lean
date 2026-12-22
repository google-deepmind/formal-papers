/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.FiberTowerMul

import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.VonNeumannAlgebra.Adjoin
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Condition (10) Borel Approximation and Compression Membership

This module proves Borel gluing for Condition (10) of `IsFiberAFDTowerMatrix`, showing that
for any central projection `w ≤ cantorProj sk hF` and any finite-dimensional tower subalgebra
containing the compressions `compressOp w (gluedMatUnit ...)` on Borel sub-pieces `B ⊆ F`,
every `compressOp w (sk.a₀ k)` lies in `adjoin (⋃ n, F n)`, and consequently
`adjoin (⋃ n, F n) = cornerVonNeumannAlgebra N hw_mem hw_proj`.
-/

@[expose] public section

open scoped CompactlySupported ENNReal InnerProductSpace Topology
open Filter MeasureTheory TopologicalSpace

namespace VonNeumannAlgebra

section CornerCompressionHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

lemma compressOp_mul_of_comm {w : H →L[ℂ] H} (hw : IsStarProjection w)
    {a b : H →L[ℂ] H} (ha : w * a = a * w) :
    compressOp w (a * b) = compressOp w a * compressOp w b := by
  have hinj : Function.Injective (liftCornerOp w) :=
    Function.LeftInverse.injective (compressOp_liftCornerOp w)
  apply hinj
  rw [liftCornerOp_mul, liftCornerOp_compressOp hw, liftCornerOp_compressOp hw,
    liftCornerOp_compressOp hw]
  calc w * (a * b) * w
      = (w * w) * a * b * w := by rw [hw.isIdempotentElem]; simp only [mul_assoc]
    _ = w * (w * a) * b * w := by simp only [mul_assoc]
    _ = w * (a * w) * b * w := by rw [ha]
    _ = w * a * (w * w) * b * w := by rw [hw.isIdempotentElem]; simp only [mul_assoc]
    _ = (w * a * w) * (w * b * w) := by simp only [mul_assoc]

lemma compressOp_mul_proj_left {w p : H →L[ℂ] H} (hw : IsStarProjection w)
    (hwp : w * p = w) (T : H →L[ℂ] H) :
    compressOp w (p * T) = compressOp w T := by
  have hinj : Function.Injective (liftCornerOp w) :=
    Function.LeftInverse.injective (compressOp_liftCornerOp w)
  apply hinj
  rw [liftCornerOp_compressOp hw, liftCornerOp_compressOp hw, ← mul_assoc, hwp]

end CornerCompressionHelpers

section Cond10Partition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

/-- Countable code for stage index, block dimensions, and rational matrix coefficients. -/
abbrev Cond10Code := ℕ × (Σ R : ℕ, Fin R → ℕ) × (ℕ →₀ ℚ × ℚ)

private lemma countable_finsupp_rat_cond10 : Countable (ℕ →₀ ℚ × ℚ) := by
  refine Function.Injective.countable
    (f := fun f : ℕ →₀ ℚ × ℚ ↦ (f.support.sort (· ≤ ·)).map fun n ↦ (n, f n)) ?_
  intro f g hfg
  dsimp only at hfg
  have hmem : ∀ n : ℕ,
      (n ∈ f.support → f n = g n) ∧ (n ∈ g.support → g n = f n) := fun n ↦ by
    refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
    · have h1 : (n, f n) ∈ (f.support.sort (· ≤ ·)).map fun k ↦ (k, f k) :=
        List.mem_map.mpr ⟨n, (Finset.mem_sort (· ≤ ·)).mpr hn, rfl⟩
      rw [hfg] at h1
      obtain ⟨k, _, hk⟩ := List.mem_map.mp h1
      obtain ⟨rfl, hval⟩ := Prod.mk.inj hk
      exact hval.symm
    · have h1 : (n, g n) ∈ (g.support.sort (· ≤ ·)).map fun k ↦ (k, g k) :=
        List.mem_map.mpr ⟨n, (Finset.mem_sort (· ≤ ·)).mpr hn, rfl⟩
      rw [← hfg] at h1
      obtain ⟨k, _, hk⟩ := List.mem_map.mp h1
      obtain ⟨rfl, hval⟩ := Prod.mk.inj hk
      exact hval.symm
  ext n
  · by_cases hnf : n ∈ f.support
    · exact congrArg Prod.fst ((hmem n).1 hnf)
    · by_cases hng : n ∈ g.support
      · exact congrArg Prod.fst ((hmem n).2 hng).symm
      · simp [Finsupp.notMem_support_iff.mp hnf, Finsupp.notMem_support_iff.mp hng]
  · by_cases hnf : n ∈ f.support
    · exact congrArg Prod.snd ((hmem n).1 hnf)
    · by_cases hng : n ∈ g.support
      · exact congrArg Prod.snd ((hmem n).2 hng).symm
      · simp [Finsupp.notMem_support_iff.mp hnf, Finsupp.notMem_support_iff.mp hng]

lemma exists_surjective_cond10Code :
    ∃ e : ℕ → Cond10Code, Function.Surjective e := by
  have _ : Countable (ℕ →₀ ℚ × ℚ) := countable_finsupp_rat_cond10
  have _ : Countable Cond10Code := inferInstance
  exact exists_surjective_nat Cond10Code

/-- Surjective enumeration of `Cond10Code`. -/
noncomputable def cond10Enum : ℕ → Cond10Code :=
  exists_surjective_cond10Code.choose

lemma cond10Enum_surjective : Function.Surjective cond10Enum :=
  exists_surjective_cond10Code.choose_spec

/-- Measurable fiber set where rational matrix approximation code `t` holds. -/
noncomputable def cond10Set (sk : CountableSkeleton H N) (F : Set CantorSpace)
    (σ : CantorSpace → ℕ → ℕ → ℂ) (k M res t : ℕ) : Set CantorSpace :=
  let n := (cond10Enum t).1
  let R := (cond10Enum t).2.1.1
  let d := (cond10Enum t).2.1.2
  let q := (cond10Enum t).2.2
  F ∩ {x : CantorSpace |
    σ x 0 (codeR n) = (R : ℂ) ∧
    (∀ r : Fin R, σ x 0 (codeD n r) = (d r : ℂ)) ∧
    (∀ f : ℕ →₀ ℚ × ℚ,
      (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
        star (complexRat (q (triCode r i j))) * complexRat (q (triCode r i j')) *
          gramForm (matEntry (σ x) n r j' j) (ratToComplexFinsupp f)
            (ratToComplexFinsupp f)).re ≤
        4 * (‖sk.a₀ k‖ + 1) ^ 2 *
          (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
            (ratToComplexFinsupp f)).re) ∧
    (∀ m < M,
      (fiberKernel sk x (sk.actIdx k m) (sk.actIdx k m)).re -
        2 * (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r),
          star (complexRat (q (triCode r i j))) *
            matEntry (σ x) n r i j m (sk.actIdx k m)).re +
        (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
          star (complexRat (q (triCode r i j))) *
            complexRat (q (triCode r i j')) *
            matEntry (σ x) n r j' j m m).re < (res + 1 : ℝ)⁻¹)}

lemma measurableSet_cond10Set (sk : CountableSkeleton H N) {F : Set CantorSpace}
    (hF : MeasurableSet F) {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (k M res t : ℕ) : MeasurableSet (cond10Set sk F σ k M res t) := by
  let n := (cond10Enum t).1
  let R := (cond10Enum t).2.1.1
  let d := (cond10Enum t).2.1.2
  let q := (cond10Enum t).2.2
  have hσ0 : ∀ a b, Measurable (fun x : CantorSpace ↦ σ x a b) := fun a b ↦
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hσ)
  have hR_meas : MeasurableSet {x : CantorSpace | σ x 0 (codeR n) = (R : ℂ)} :=
    measurableSet_eq_fun (hσ0 0 (codeR n)) measurable_const
  have hd_meas :
      MeasurableSet {x : CantorSpace | ∀ r : Fin R, σ x 0 (codeD n r) = (d r : ℂ)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun r ↦
      measurableSet_eq_fun (hσ0 0 (codeD n r)) measurable_const
  have hmat_gf : ∀ (r : Fin R) (j j' : Fin (d r)) (f : ℕ →₀ ℚ × ℚ),
      Measurable (fun x : CantorSpace ↦
        gramForm (matEntry (σ x) n r j' j) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)) := fun r j j' f ↦
    measurable_gramForm_of_measurable (fun x ↦ matEntry (σ x) n r j' j)
      (fun m l ↦ (measurable_pi_apply l).comp
        ((measurable_pi_apply m).comp (measurable_matEntry_sigma hσ n r j' j))) _ _
  have h10a_meas : MeasurableSet {x : CantorSpace | ∀ f : ℕ →₀ ℚ × ℚ,
      (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
        star (complexRat (q (triCode r i j))) * complexRat (q (triCode r i j')) *
          gramForm (matEntry (σ x) n r j' j) (ratToComplexFinsupp f)
            (ratToComplexFinsupp f)).re ≤
        4 * (‖sk.a₀ k‖ + 1) ^ 2 *
          (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
            (ratToComplexFinsupp f)).re} := by
    have _ : Countable (ℕ →₀ ℚ × ℚ) := countable_finsupp_rat_cond10
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun f ↦ measurableSet_le ?_ ?_
    · refine Complex.continuous_re.measurable.comp ?_
      refine Finset.measurable_sum Finset.univ fun r _ ↦
        Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦
        Finset.measurable_sum Finset.univ fun j' _ ↦ ?_
      exact measurable_const.mul (hmat_gf r j j' f)
    · refine measurable_const.mul (Complex.continuous_re.measurable.comp ?_)
      exact measurable_gramForm_of_measurable (fiberKernel sk)
        (measurable_fiberKernel sk) _ _
  have h10b_meas : MeasurableSet {x : CantorSpace | ∀ m < M,
      (fiberKernel sk x (sk.actIdx k m) (sk.actIdx k m)).re -
        2 * (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r),
          star (complexRat (q (triCode r i j))) *
            matEntry (σ x) n r i j m (sk.actIdx k m)).re +
        (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
          star (complexRat (q (triCode r i j))) *
            complexRat (q (triCode r i j')) *
            matEntry (σ x) n r j' j m m).re < (res + 1 : ℝ)⁻¹} := by
    have heq : {x : CantorSpace | ∀ m < M,
        (fiberKernel sk x (sk.actIdx k m) (sk.actIdx k m)).re -
          2 * (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r),
            star (complexRat (q (triCode r i j))) *
              matEntry (σ x) n r i j m (sk.actIdx k m)).re +
          (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
            star (complexRat (q (triCode r i j))) *
              complexRat (q (triCode r i j')) *
              matEntry (σ x) n r j' j m m).re < (res + 1 : ℝ)⁻¹} =
        ⋂ m : Fin M, {x : CantorSpace |
          (fiberKernel sk x (sk.actIdx k m.val) (sk.actIdx k m.val)).re -
            2 * (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r),
              star (complexRat (q (triCode r i j))) *
                matEntry (σ x) n r i j m.val (sk.actIdx k m.val)).re +
            (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
              star (complexRat (q (triCode r i j))) *
                complexRat (q (triCode r i j')) *
                matEntry (σ x) n r j' j m.val m.val).re < (res + 1 : ℝ)⁻¹} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Fin.forall_iff]
    rw [heq]
    refine MeasurableSet.iInter fun m ↦ measurableSet_lt ?_ measurable_const
    have hA : Measurable (fun x : CantorSpace ↦
        (fiberKernel sk x (sk.actIdx k m.val) (sk.actIdx k m.val)).re) :=
      Complex.continuous_re.measurable.comp
        (measurable_fiberKernel sk (sk.actIdx k m.val) (sk.actIdx k m.val))
    have hB : Measurable (fun x : CantorSpace ↦
        2 * (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r),
          star (complexRat (q (triCode r i j))) *
            matEntry (σ x) n r i j m.val (sk.actIdx k m.val)).re) := by
      refine measurable_const.mul (Complex.continuous_re.measurable.comp ?_)
      refine Finset.measurable_sum Finset.univ fun r _ ↦
        Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      exact measurable_const.mul ((measurable_pi_apply (sk.actIdx k m.val)).comp
        ((measurable_pi_apply m.val).comp (measurable_matEntry_sigma hσ n r i j)))
    have hC : Measurable (fun x : CantorSpace ↦
        (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
          star (complexRat (q (triCode r i j))) *
            complexRat (q (triCode r i j')) *
            matEntry (σ x) n r j' j m.val m.val).re) := by
      refine Complex.continuous_re.measurable.comp ?_
      refine Finset.measurable_sum Finset.univ fun r _ ↦
        Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦
        Finset.measurable_sum Finset.univ fun j' _ ↦ ?_
      exact measurable_const.mul ((measurable_pi_apply m.val).comp
        ((measurable_pi_apply m.val).comp (measurable_matEntry_sigma hσ n r j' j)))
    exact (hA.sub hB).add hC
  exact hF.inter (hR_meas.inter (hd_meas.inter (h10a_meas.inter h10b_meas)))

/-- Disjointified measurable fiber set for rational approximation code `t`. -/
noncomputable def disj10Set (sk : CountableSkeleton H N) (F : Set CantorSpace)
    (σ : CantorSpace → ℕ → ℕ → ℂ) (k M res t : ℕ) : Set CantorSpace :=
  cond10Set sk F σ k M res t \ ⋃ t' < t, cond10Set sk F σ k M res t'

lemma measurableSet_disj10Set (sk : CountableSkeleton H N) {F : Set CantorSpace}
    (hF : MeasurableSet F) {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (k M res t : ℕ) : MeasurableSet (disj10Set sk F σ k M res t) :=
  (measurableSet_cond10Set sk hF hσ k M res t).diff
    (MeasurableSet.biUnion (Set.to_countable _) fun t' _ ↦
      measurableSet_cond10Set sk hF hσ k M res t')

lemma disj10Set_pairwiseDisjoint (sk : CountableSkeleton H N) (F : Set CantorSpace)
    (σ : CantorSpace → ℕ → ℕ → ℂ) (k M res : ℕ) :
    Pairwise (fun t₁ t₂ ↦ Disjoint (disj10Set sk F σ k M res t₁)
      (disj10Set sk F σ k M res t₂)) := by
  intro t₁ t₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with h | h
  · exact hx₂.2 (Set.mem_iUnion₂.mpr ⟨t₁, h, hx₁.1⟩)
  · exact hx₁.2 (Set.mem_iUnion₂.mpr ⟨t₂, h, hx₂.1⟩)

lemma disj10Set_iUnion (sk : CountableSkeleton H N) {F : Set CantorSpace}
    {σ : CantorSpace → ℕ → ℕ → ℂ}
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x)) (k M res : ℕ) :
    (⋃ t : ℕ, disj10Set sk F σ k M res t) = F := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp hx
    exact hxt.1.1
  · intro hxF
    have hex : ∃ t : ℕ, x ∈ cond10Set sk F σ k M res t := by
      obtain ⟨n, R, d, q, hR, hd, h10a, h10b⟩ :=
        (hσ_mem x hxF).2.2.2.2.2.2.2.2.2 k M res
      obtain ⟨t, ht⟩ := cond10Enum_surjective (n, ⟨R, d⟩, q)
      refine ⟨t, hxF, ?_⟩
      change σ x 0 (codeR (cond10Enum t).1) = ((cond10Enum t).2.1.1 : ℂ) ∧ _
      rw [ht]
      exact ⟨hR, hd, h10a, h10b⟩
    let t0 := Nat.find hex
    refine Set.mem_iUnion.mpr ⟨t0, Nat.find_spec hex, ?_⟩
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro t' ht'
    exact Nat.find_min hex ht'

lemma exists_tail_lt_of_disj10 (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    (k M res : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ,
      ∀ m < M, ∫ x in F \ ⋃ t ∈ Finset.range K, disj10Set sk F σ k M res t,
        (1 + (fiberKernel sk x (sk.actIdx k m) (sk.actIdx k m)).re) ∂skMeasure sk < ε := by
  let D := fun t ↦ disj10Set sk F σ k M res t
  let hD := fun t ↦ measurableSet_disj10Set sk hF hσ k M res t
  have hD_iUnion : ⋃ t : ℕ, D t = F := disj10Set_iUnion sk hσ_mem k M res
  have hD_range_iUnion : ⋃ K : ℕ, ⋃ t ∈ Finset.range K, D t = F := by
    rw [← hD_iUnion]
    ext x
    simp only [Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨_, t, _, hx⟩; exact ⟨t, hx⟩
    · rintro ⟨t, hx⟩; exact ⟨t + 1, t, Nat.lt_succ_self t, hx⟩
  have hmono : Monotone (fun K : ℕ ↦ ⋃ t ∈ Finset.range K, D t) :=
    fun _ _ hle ↦ Set.biUnion_subset_biUnion_left (Finset.range_mono hle)
  have hmU : ∀ K : ℕ, MeasurableSet (⋃ t ∈ Finset.range K, D t) := fun K ↦
    MeasurableSet.biUnion (Finset.range K).countable_toSet fun t _ ↦ hD t
  have h1_int : ∀ m : ℕ,
      IntegrableOn (fun x ↦ 1 + (fiberKernel sk x (sk.actIdx k m) (sk.actIdx k m)).re)
        F (skMeasure sk) := fun m ↦ by
    have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
    have hk : Integrable
        (fun x ↦ (fiberKernel sk x (sk.actIdx k m) (sk.actIdx k m)).re) (skMeasure sk) := by
      have h := (integrable_gramForm_fiberKernel sk
        (Finsupp.single (sk.actIdx k m) 1) (Finsupp.single (sk.actIdx k m) 1)).re
      simpa [gramForm_single] using h
    exact ((integrable_const (1 : ℝ)).add hk).integrableOn
  have hK1 : ∀ m : Fin M, ∃ K : ℕ,
      ∫ x in F \ ⋃ t ∈ Finset.range K, D t,
        (1 + (fiberKernel sk x (sk.actIdx k m.val) (sk.actIdx k m.val)).re)
        ∂skMeasure sk < ε := fun m ↦ by
    let g := fun x ↦ 1 + (fiberKernel sk x (sk.actIdx k m.val) (sk.actIdx k m.val)).re
    have hg := h1_int m.val
    have htend : Tendsto (fun K : ℕ ↦
        ∫ x in ⋃ t ∈ Finset.range K, D t, g x ∂skMeasure sk)
        atTop (𝓝 (∫ x in F, g x ∂skMeasure sk)) := by
      have hgU : IntegrableOn g (⋃ K : ℕ, ⋃ t ∈ Finset.range K, D t) (skMeasure sk) := by
        rw [hD_range_iUnion]; exact hg
      simpa only [hD_range_iUnion] using tendsto_setIntegral_of_monotone hmU hmono hgU
    have htend_diff : Tendsto (fun K : ℕ ↦
        ∫ x in F \ ⋃ t ∈ Finset.range K, D t, g x ∂skMeasure sk) atTop (𝓝 0) := by
      have heq : ∀ K : ℕ,
          ∫ x in F \ ⋃ t ∈ Finset.range K, D t, g x ∂skMeasure sk =
            (∫ x in F, g x ∂skMeasure sk) -
              (∫ x in ⋃ t ∈ Finset.range K, D t, g x ∂skMeasure sk) := fun K ↦ by
        have hsub : ⋃ t ∈ Finset.range K, D t ⊆ F := by
          rw [← hD_iUnion]; exact Set.iUnion₂_subset fun t _ ↦ Set.subset_iUnion D t
        have hunion : (∫ x in F, g x ∂skMeasure sk) =
            (∫ x in ⋃ t ∈ Finset.range K, D t, g x ∂skMeasure sk) +
              ∫ x in F \ ⋃ t ∈ Finset.range K, D t, g x ∂skMeasure sk := by
          conv_lhs => rw [← Set.union_sdiff_cancel hsub]
          exact setIntegral_union disjoint_sdiff_self_right (hF.diff (hmU K))
            (hg.mono_set hsub) (hg.mono_set Set.sdiff_subset)
        linarith
      simp_rw [heq]
      simpa [sub_self] using (tendsto_const_nhds (x := ∫ x in F, g x ∂skMeasure sk)).sub htend
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend_diff ε hε
    have hK0 := hK K le_rfl
    have hgnn : ∀ᵐ x ∂skMeasure sk, 0 ≤ g x := by
      filter_upwards [ae_goodFiber sk] with x hgood
      have h := hgood.psd (Finsupp.single (sk.actIdx k m.val) 1)
      simp only [gramForm_single] at h
      dsimp only [g]; linarith
    have hnn : 0 ≤ ∫ x in F \ ⋃ t ∈ Finset.range K, D t, g x ∂skMeasure sk :=
      setIntegral_nonneg_ae (hF.diff (hmU K)) (hgnn.mono fun _ hx _ ↦ hx)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hK0
    exact ⟨K, hK0⟩
  choose Kf hKf using hK1
  let K : ℕ := Finset.univ.sup Kf
  refine ⟨K, fun m hm ↦ ?_⟩
  have hle : Kf ⟨m, hm⟩ ≤ K := Finset.le_sup (Finset.mem_univ _)
  have hsub : F \ ⋃ t ∈ Finset.range K, D t ⊆
      F \ ⋃ t ∈ Finset.range (Kf ⟨m, hm⟩), D t :=
    Set.sdiff_subset_sdiff_right (Set.biUnion_subset_biUnion_left (Finset.range_mono hle))
  have hnn : ∀ᵐ x ∂skMeasure sk,
      0 ≤ 1 + (fiberKernel sk x (sk.actIdx k m) (sk.actIdx k m)).re := by
    filter_upwards [ae_goodFiber sk] with x hgood
    have h := hgood.psd (Finsupp.single (sk.actIdx k m) 1)
    simp only [gramForm_single] at h
    linarith
  calc ∫ x in F \ ⋃ t ∈ Finset.range K, D t,
        (1 + (fiberKernel sk x (sk.actIdx k m) (sk.actIdx k m)).re) ∂skMeasure sk
      ≤ ∫ x in F \ ⋃ t ∈ Finset.range (Kf ⟨m, hm⟩), D t,
          (1 + (fiberKernel sk x (sk.actIdx k m) (sk.actIdx k m)).re) ∂skMeasure sk :=
        setIntegral_mono_set ((h1_int m).mono_set Set.sdiff_subset)
          (ae_restrict_of_ae hnn) hsub.eventuallySubset
    _ < ε := hKf ⟨m, hm⟩

end Cond10Partition

section Cond10Convergence

section BasicCompressOps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

lemma compressOp_add (p A B : H →L[ℂ] H) :
    compressOp p (A + B) = compressOp p A + compressOp p B := by
  ext x; simp [compressOp_apply]

lemma compressOp_smul (p : H →L[ℂ] H) (c : ℂ) (A : H →L[ℂ] H) :
    compressOp p (c • A) = c • compressOp p A := by
  ext x; simp [compressOp_apply]

@[simp] lemma compressOp_zero (p : H →L[ℂ] H) : compressOp p 0 = 0 := by
  ext x; simp [compressOp_apply]

lemma compressOp_sum {ι : Type*} (p : H →L[ℂ] H) (s : Finset ι) (f : ι → H →L[ℂ] H) :
    compressOp p (∑ i ∈ s, f i) = ∑ i ∈ s, compressOp p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [compressOp_zero]
  | insert i s hi ih => simp [Finset.sum_insert hi, compressOp_add, ih]

lemma compressOp_star {p : H →L[ℂ] H} (hp : IsStarProjection p) (A : H →L[ℂ] H) :
    compressOp p (star A) = star (compressOp p A) := by
  have hinj : Function.Injective (liftCornerOp p) :=
    Function.LeftInverse.injective (compressOp_liftCornerOp p)
  apply hinj
  rw [liftCornerOp_compressOp hp, liftCornerOp_star, liftCornerOp_compressOp hp,
    star_mul, star_mul, hp.isSelfAdjoint.star_eq, mul_assoc]

lemma norm_compressOp_le (p T : H →L[ℂ] H) : ‖compressOp p T‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦
    ((cornerSubspace p).norm_orthogonalProjectionOnto_apply_le (T x.val)).trans
      (by simpa using T.le_opNorm x.val)

end BasicCompressOps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

lemma cantorProj_mul_gluedMatUnit_inter (sk : CountableSkeleton H N)
    {F B : Set CantorSpace} (hF : MeasurableSet F) (hB : MeasurableSet B)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    {n R : ℕ} {d : Fin R → ℕ}
    (hR : ∀ x ∈ F, σ x 0 (codeR n) = (R : ℂ))
    (hd : ∀ x ∈ F, ∀ r : Fin R, σ x 0 (codeD n r) = (d r : ℂ))
    (r : Fin R) (i j : Fin (d r)) :
    cantorProj sk hB * gluedMatUnit sk hF hσ hσ_mem n r.val i.val j.val =
      gluedMatUnit sk (hF.inter hB) hσ (fun x hx ↦ hσ_mem x hx.1) n r.val i.val j.val := by
  have hF₁ : MeasurableSet (F ∩ B) := hF.inter hB
  have hF₂ : MeasurableSet (F \ B) := hF.diff hB
  have hmem₁ : ∀ x ∈ F ∩ B, IsFiberAFDTowerMatrix sk x (σ x) := fun x hx ↦ hσ_mem x hx.1
  have hmem₂ : ∀ x ∈ F \ B, IsFiberAFDTowerMatrix sk x (σ x) := fun x hx ↦ hσ_mem x hx.1
  have hunion : F ∩ B ∪ F \ B = F := Set.inter_union_sdiff F B
  have hmem_u : ∀ x ∈ F ∩ B ∪ F \ B, IsFiberAFDTowerMatrix sk x (σ x) :=
    fun x hx ↦ hσ_mem x (hunion ▸ hx)
  have hdisj : Disjoint (F ∩ B) (F \ B) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hgl : gluedMatUnit sk hF hσ hσ_mem n r.val i.val j.val =
      gluedMatUnit sk hF₁ hσ hmem₁ n r.val i.val j.val +
        gluedMatUnit sk hF₂ hσ hmem₂ n r.val i.val j.val := by
    rw [gluedMatUnit_congr sk hF (hF₁.union hF₂) hunion.symm hσ hσ_mem hmem_u,
      gluedMatUnit_union_disjoint sk hF₁ hF₂ hdisj hσ hmem_u]
  rw [hgl, mul_add]
  have h1 : cantorProj sk hB * gluedMatUnit sk hF₁ hσ hmem₁ n r.val i.val j.val =
      gluedMatUnit sk hF₁ hσ hmem₁ n r.val i.val j.val := by
    have hself := cantorProj_mul_gluedMatUnit_self sk hF₁ hσ hmem₁
      (fun x hx ↦ hR x hx.1) (fun x hx r' ↦ hd x hx.1 r') r i j
    have heq : B ∩ (F ∩ B) = F ∩ B := by
      ext x; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2, h⟩⟩
    conv_lhs => rw [← hself, ← mul_assoc, cantorProj_mul sk hB hF₁,
      cantorProj_congr sk (hB.inter hF₁) hF₁ heq, hself]
  have h2 : cantorProj sk hB * gluedMatUnit sk hF₂ hσ hmem₂ n r.val i.val j.val = 0 :=
    cantorProj_mul_gluedMatUnit_disjoint sk hF₂ hB disjoint_sdiff_self_right hσ hmem₂
      (fun x hx ↦ hR x hx.1) (fun x hx r' ↦ hd x hx.1 r') r i j
  rw [h1, h2, add_zero]

/-- Piecewise matrix approximation operator on `disj10Set ... t`. -/
noncomputable def approxPiece10 (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    (k M res t : ℕ) : H →L[ℂ] H :=
  let n := (cond10Enum t).1
  let R := (cond10Enum t).2.1.1
  let d := (cond10Enum t).2.1.2
  let q := (cond10Enum t).2.2
  ∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r),
    complexRat (q (triCode r.val i.val j.val)) •
      gluedMatUnit sk (measurableSet_disj10Set sk hF hσ k M res t) hσ
        (fun x hx ↦ hσ_mem x hx.1.1) n r.val i.val j.val

private lemma disj10_hR (sk : CountableSkeleton H N) (F : Set CantorSpace)
    (σ : CantorSpace → ℕ → ℕ → ℂ) (k M res t : ℕ) :
    ∀ x ∈ disj10Set sk F σ k M res t,
      σ x 0 (codeR (cond10Enum t).1) = ((cond10Enum t).2.1.1 : ℂ) :=
  fun _ hx ↦ hx.1.2.1

private lemma disj10_hd (sk : CountableSkeleton H N) (F : Set CantorSpace)
    (σ : CantorSpace → ℕ → ℕ → ℂ) (k M res t : ℕ) :
    ∀ x ∈ disj10Set sk F σ k M res t,
      ∀ r : Fin (cond10Enum t).2.1.1,
        σ x 0 (codeD (cond10Enum t).1 r) = ((cond10Enum t).2.1.2 r : ℂ) :=
  fun _ hx ↦ hx.1.2.2.1

private lemma cantorProj_mul_approxPiece10_self (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    (k M res t : ℕ) :
    cantorProj sk (measurableSet_disj10Set sk hF hσ k M res t) *
        approxPiece10 sk hF hσ hσ_mem k M res t =
      approxPiece10 sk hF hσ hσ_mem k M res t := by
  dsimp only [approxPiece10]
  simp only [Finset.mul_sum, mul_smul_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cantorProj_mul_gluedMatUnit_self sk (measurableSet_disj10Set sk hF hσ k M res t) hσ
    (fun x hx ↦ hσ_mem x hx.1.1) (disj10_hR sk F σ k M res t)
    (disj10_hd sk F σ k M res t) r i j]

private lemma integrable_finset_sum_cond10 {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_cond10 {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum_cond10 s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma approxPiece10_star_mul_self (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    (k M res t : ℕ) :
    star (approxPiece10 sk hF hσ hσ_mem k M res t) *
        approxPiece10 sk hF hσ hσ_mem k M res t =
      ∑ r : Fin (cond10Enum t).2.1.1,
        ∑ i : Fin ((cond10Enum t).2.1.2 r),
        ∑ j : Fin ((cond10Enum t).2.1.2 r),
        ∑ j' : Fin ((cond10Enum t).2.1.2 r),
          (star (complexRat ((cond10Enum t).2.2 (triCode r.val i.val j.val))) *
            complexRat ((cond10Enum t).2.2 (triCode r.val i.val j'.val))) •
            gluedMatUnit sk (measurableSet_disj10Set sk hF hσ k M res t) hσ
              (fun x hx ↦ hσ_mem x hx.1.1) (cond10Enum t).1 r.val j.val j'.val := by
  let D := disj10Set sk F σ k M res t
  let hD := measurableSet_disj10Set sk hF hσ k M res t
  let hmem : ∀ x ∈ D, IsFiberAFDTowerMatrix sk x (σ x) := fun x hx ↦ hσ_mem x hx.1.1
  let n := (cond10Enum t).1
  let R := (cond10Enum t).2.1.1
  let d := (cond10Enum t).2.1.2
  let q := (cond10Enum t).2.2
  let c : ∀ r : Fin R, Fin (d r) → Fin (d r) → ℂ := fun r i j ↦
    complexRat (q (triCode r.val i.val j.val))
  let U : ∀ r : Fin R, Fin (d r) → Fin (d r) → H →L[ℂ] H := fun r i j ↦
    gluedMatUnit sk hD hσ hmem n r.val i.val j.val
  have hstar : star (approxPiece10 sk hF hσ hσ_mem k M res t) =
      ∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), star (c r i j) • U r j i := by
    dsimp only [approxPiece10]
    rw [star_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_smul, gluedMatUnit_star]
  rw [hstar]
  have hRHS :
      (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), star (c r i j) • U r j i) *
          (∑ r' : Fin R, ∑ i' : Fin (d r'), ∑ j' : Fin (d r'), c r' i' j' • U r' i' j') =
        ∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
          (star (c r i j) * c r i j') • U r j j' := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    have hcollapse : ∀ r' : Fin R,
        (star (c r i j) • U r j i) *
            (∑ i' : Fin (d r'), ∑ j' : Fin (d r'), c r' i' j' • U r' i' j') =
          if r' = r then
            ∑ j' : Fin (d r), (star (c r i j) * c r i j') • U r j j'
          else 0 := fun r' ↦ by
      by_cases hrr' : r' = r
      · subst hrr'
        simp only [↓reduceIte]
        rw [Finset.mul_sum]
        have hi_term : ∀ i' : Fin (d r'),
            (star (c r' i j) • U r' j i) * (∑ j' : Fin (d r'), c r' i' j' • U r' i' j') =
              if i' = i then
                ∑ j' : Fin (d r'), (star (c r' i j) * c r' i j') • U r' j j'
              else 0 := fun i' ↦ by
          rw [Finset.mul_sum]
          have hj_term : ∀ j' : Fin (d r'),
              (star (c r' i j) • U r' j i) * (c r' i' j' • U r' i' j') =
                if i' = i then (star (c r' i j) * c r' i j') • U r' j j' else 0 :=
            fun j' ↦ by
              rw [smul_mul_assoc, mul_smul_comm, smul_smul]
              dsimp only [U]
              rw [gluedMatUnit_mul sk hD hσ hmem (disj10_hR sk F σ k M res t)
                (disj10_hd sk F σ k M res t) r' r' j i i' j']
              by_cases hii' : i' = i
              · subst hii'; dsimp only [n]; simp
              · have hne : i.val ≠ i'.val := fun h ↦ hii' (Fin.ext h.symm)
                simp [hne, hii']
          simp_rw [hj_term]
          split_ifs with hii'
          · rfl
          · simp
        simp_rw [hi_term]
        simp
      · simp only [hrr', ↓reduceIte]
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun i' _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        dsimp only [U]
        rw [gluedMatUnit_mul sk hD hσ hmem (disj10_hR sk F σ k M res t)
          (disj10_hd sk F σ k M res t) r r' j i i' j']
        have hne : r.val ≠ r'.val := fun h ↦ hrr' (Fin.ext h.symm)
        simp [hne]
    simp_rw [hcollapse]
    simp
  exact hRHS

private lemma norm_sq_approxPiece10_skSpanVec (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    (k M res t : ℕ) (g : ℕ →₀ ℚ × ℚ) :
    ‖approxPiece10 sk hF hσ hσ_mem k M res t
        (skSpanVec sk (ratToComplexFinsupp g))‖ ^ 2 ≤
      ∫ x in disj10Set sk F σ k M res t,
        4 * (‖sk.a₀ k‖ + 1) ^ 2 *
          (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
            (ratToComplexFinsupp g)).re ∂skMeasure sk := by
  let D := disj10Set sk F σ k M res t
  let hD := measurableSet_disj10Set sk hF hσ k M res t
  let hmem : ∀ x ∈ D, IsFiberAFDTowerMatrix sk x (σ x) := fun x hx ↦ hσ_mem x hx.1.1
  let n := (cond10Enum t).1
  let R := (cond10Enum t).2.1.1
  let d := (cond10Enum t).2.1.2
  let q := (cond10Enum t).2.2
  let T := approxPiece10 sk hF hσ hσ_mem k M res t
  let v := skSpanVec sk (ratToComplexFinsupp g)
  let c : ∀ r : Fin R, Fin (d r) → Fin (d r) → ℂ := fun r i j ↦
    complexRat (q (triCode r.val i.val j.val))
  let hterm_int : ∀ (r : Fin R) (j j' : Fin (d r)),
      IntegrableOn (fun x ↦ gramForm (matEntry (σ x) n r.val j'.val j.val)
        (ratToComplexFinsupp g) (ratToComplexFinsupp g)) D (skMeasure sk) := fun r j j' ↦
    integrableOn_gramForm_mat sk hD (measurable_matEntry_sigma hσ n r.val j'.val j.val)
      (fun x hx _ f1 f2 ↦ (hmem x hx).2.2.2.1 n r.val j'.val j.val f1 f2) _ _
  have hinner_eq : ((‖T v‖ ^ 2 : ℝ) : ℂ) =
      ∫ x in D, (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
        star (c r i j) * c r i j' *
          gramForm (matEntry (σ x) n r.val j'.val j.val)
            (ratToComplexFinsupp g) (ratToComplexFinsupp g)) ∂skMeasure sk := by
    have h1 : ((‖T v‖ ^ 2 : ℝ) : ℂ) = ⟪(star T * T) v, v⟫_ℂ := by
      have h0 : ((‖T v‖ ^ 2 : ℝ) : ℂ) = ⟪T v, T v⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [h0, mul_apply_eq_comp]
      change ⟪T v, T v⟫_ℂ = ⟪(star T) (T v), v⟫_ℂ
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [h1]
    dsimp only [T]
    rw [approxPiece10_star_mul_self]
    simp only [sum_apply, smul_apply, sum_inner, inner_smul_left]
    have hint_j : ∀ (r : Fin R) (i j : Fin (d r)),
        IntegrableOn (fun x ↦ ∑ j' : Fin (d r), star (c r i j) * c r i j' *
          gramForm (matEntry (σ x) n r.val j'.val j.val)
            (ratToComplexFinsupp g) (ratToComplexFinsupp g)) D (skMeasure sk) :=
      fun r i j ↦ integrable_finset_sum_cond10 Finset.univ
        fun j' _ ↦ (hterm_int r j j').const_mul _
    have hint_i : ∀ (r : Fin R) (i : Fin (d r)),
        IntegrableOn (fun x ↦ ∑ j : Fin (d r), ∑ j' : Fin (d r),
          star (c r i j) * c r i j' *
            gramForm (matEntry (σ x) n r.val j'.val j.val)
              (ratToComplexFinsupp g) (ratToComplexFinsupp g)) D (skMeasure sk) :=
      fun r i ↦ integrable_finset_sum_cond10 Finset.univ fun j _ ↦ hint_j r i j
    have hint_r : ∀ r : Fin R,
        IntegrableOn (fun x ↦ ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
          star (c r i j) * c r i j' *
            gramForm (matEntry (σ x) n r.val j'.val j.val)
              (ratToComplexFinsupp g) (ratToComplexFinsupp g)) D (skMeasure sk) :=
      fun r ↦ integrable_finset_sum_cond10 Finset.univ fun i _ ↦ hint_i r i
    rw [integral_finset_sum_cond10 Finset.univ fun r _ ↦ hint_r r]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_finset_sum_cond10 Finset.univ fun i _ ↦ hint_i r i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [integral_finset_sum_cond10 Finset.univ fun j _ ↦ hint_j r i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finset_sum_cond10 Finset.univ fun j' _ ↦
      (hterm_int r j j').const_mul _]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    dsimp only [v]
    rw [map_mul, show (starRingEnd ℂ) (star (c r i j')) = c r i j' from star_star _,
      show (starRingEnd ℂ) (c r i j) = star (c r i j) from rfl, mul_comm (c r i j'),
      inner_gluedMatUnit_skSpanVec sk hD hσ hmem n r.val j'.val j.val
        (ratToComplexFinsupp g) (ratToComplexFinsupp g), ← integral_const_mul]
  have hint_all : IntegrableOn (fun x ↦ ∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r),
      ∑ j' : Fin (d r), star (c r i j) * c r i j' *
        gramForm (matEntry (σ x) n r.val j'.val j.val)
          (ratToComplexFinsupp g) (ratToComplexFinsupp g)) D (skMeasure sk) :=
    integrable_finset_sum_cond10 Finset.univ fun r _ ↦
      integrable_finset_sum_cond10 Finset.univ fun i _ ↦
      integrable_finset_sum_cond10 Finset.univ fun j _ ↦
      integrable_finset_sum_cond10 Finset.univ fun j' _ ↦
        (hterm_int r j j').const_mul _
  have hre_eq : ‖T v‖ ^ 2 =
      ∫ x in D, (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
        star (c r i j) * c r i j' *
          gramForm (matEntry (σ x) n r.val j'.val j.val)
            (ratToComplexFinsupp g) (ratToComplexFinsupp g)).re ∂skMeasure sk := by
    have hre := congrArg Complex.re hinner_eq
    rw [Complex.ofReal_re] at hre
    rw [hre]
    exact (by simpa [← RCLike.re_eq_complex_re] using (integral_re hint_all).symm)
  rw [hre_eq]
  have hint_R : IntegrableOn (fun x ↦ 4 * (‖sk.a₀ k‖ + 1) ^ 2 *
      (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
        (ratToComplexFinsupp g)).re) D (skMeasure sk) :=
    ((integrable_gramForm_fiberKernel sk _ _).re.const_mul _).integrableOn
  refine integral_mono_ae hint_all.re hint_R ?_
  refine (ae_restrict_iff' hD).mpr ?_
  refine Eventually.of_forall fun x hxD ↦ ?_
  exact hxD.1.2.2.2.1 g

lemma norm_sum_approxPiece10_le (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    (k M res : ℕ) (s : Finset ℕ) :
    ‖∑ t ∈ s, approxPiece10 sk hF hσ hσ_mem k M res t‖ ≤ 2 * (‖sk.a₀ k‖ + 1) := by
  let S := ∑ t ∈ s, approxPiece10 sk hF hσ hσ_mem k M res t
  let C : ℝ := 2 * (‖sk.a₀ k‖ + 1)
  have hC_nn : 0 ≤ C := by positivity
  refine ContinuousLinearMap.opNorm_le_bound S hC_nn fun v ↦ ?_
  refine DenseRange.induction_on (denseRange_sk_v0 sk) v
    (isClosed_le S.continuous.norm (continuous_const.mul continuous_norm)) fun m ↦ ?_
  let D := fun t ↦ disj10Set sk F σ k M res t
  let hD := fun t ↦ measurableSet_disj10Set sk hF hσ k M res t
  have hdisj := disj10Set_pairwiseDisjoint sk F σ k M res
  have hsq : ‖S (sk.v₀ m)‖ ^ 2 ≤ (C * ‖sk.v₀ m‖) ^ 2 := by
    have horth : ‖S (sk.v₀ m)‖ ^ 2 =
        ∑ t ∈ s, ‖approxPiece10 sk hF hσ hσ_mem k M res t (sk.v₀ m)‖ ^ 2 := by
      have hc : ((‖S (sk.v₀ m)‖ ^ 2 : ℝ) : ℂ) =
          ⟪∑ t ∈ s, approxPiece10 sk hF hσ hσ_mem k M res t (sk.v₀ m),
            ∑ t ∈ s, approxPiece10 sk hF hσ hσ_mem k M res t (sk.v₀ m)⟫_ℂ := by
        dsimp only [S]
        rw [sum_apply, inner_self_eq_norm_sq_to_K]
        push_cast; rfl
      have hc2 :
          ⟪∑ t ∈ s, approxPiece10 sk hF hσ hσ_mem k M res t (sk.v₀ m),
              ∑ t ∈ s, approxPiece10 sk hF hσ hσ_mem k M res t (sk.v₀ m)⟫_ℂ =
            ∑ t ∈ s,
              ((‖approxPiece10 sk hF hσ hσ_mem k M res t (sk.v₀ m)‖ ^ 2 : ℝ) : ℂ) := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun t₁ ht₁ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single t₁]
        · rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
        · intro t₂ ht₂ hne
          have hp1 : approxPiece10 sk hF hσ hσ_mem k M res t₁ (sk.v₀ m) =
              cantorProj sk (hD t₁)
                (approxPiece10 sk hF hσ hσ_mem k M res t₁ (sk.v₀ m)) := by
            simpa [mul_apply_eq_comp] using
              congrArg (fun op : H →L[ℂ] H ↦ op (sk.v₀ m))
                (cantorProj_mul_approxPiece10_self sk hF hσ hσ_mem k M res t₁).symm
          have hp2 : approxPiece10 sk hF hσ hσ_mem k M res t₂ (sk.v₀ m) =
              cantorProj sk (hD t₂)
                (approxPiece10 sk hF hσ hσ_mem k M res t₂ (sk.v₀ m)) := by
            simpa [mul_apply_eq_comp] using
              congrArg (fun op : H →L[ℂ] H ↦ op (sk.v₀ m))
                (cantorProj_mul_approxPiece10_self sk hF hσ hσ_mem k M res t₂).symm
          rw [hp1, hp2]
          exact cantorProj_inner_eq_zero_of_disjoint sk (hD t₁) (hD t₂) (hdisj hne.symm) _ _
        · intro ht₁'; exact absurd ht₁ ht₁'
      exact Complex.ofReal_inj.mp (hc.trans (hc2.trans (by push_cast; rfl)))
    have hrat : ratToComplexFinsupp (Finsupp.single m (1, 0)) = Finsupp.single m (1 : ℂ) :=
      ratToComplexFinsupp_single_one_zero m
    have hvm : skSpanVec sk (ratToComplexFinsupp (Finsupp.single m (1, 0))) = sk.v₀ m := by
      rw [hrat, skSpanVec_single]
    have hterm : ∀ t ∈ s,
        ‖approxPiece10 sk hF hσ hσ_mem k M res t (sk.v₀ m)‖ ^ 2 ≤
          ∫ x in D t, C ^ 2 * (fiberKernel sk x m m).re ∂skMeasure sk := fun t _ ↦ by
      have h0 := norm_sq_approxPiece10_skSpanVec sk hF hσ hσ_mem k M res t
        (Finsupp.single m (1, 0))
      rw [hvm, hrat] at h0
      simp only [gramForm_single] at h0
      have hC2 : 4 * (‖sk.a₀ k‖ + 1) ^ 2 = C ^ 2 := by dsimp only [C]; ring
      rwa [hC2] at h0
    have hint_g : Integrable (fun x ↦ C ^ 2 * (fiberKernel sk x m m).re) (skMeasure sk) := by
      have h := (integrable_gramForm_fiberKernel sk
        (Finsupp.single m 1) (Finsupp.single m 1)).re.const_mul (C ^ 2)
      simpa [gramForm_single] using h
    have hnn : ∀ᵐ x ∂skMeasure sk, 0 ≤ C ^ 2 * (fiberKernel sk x m m).re := by
      filter_upwards [ae_goodFiber sk] with x hgood
      have h := hgood.psd (Finsupp.single m 1)
      simp only [gramForm_single] at h
      exact mul_nonneg (sq_nonneg C) h
    have hv_norm : ‖sk.v₀ m‖ ^ 2 = ∫ x, (fiberKernel sk x m m).re ∂skMeasure sk := by
      have h1 : ((‖sk.v₀ m‖ ^ 2 : ℝ) : ℂ) = ⟪sk.v₀ m, sk.v₀ m⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      have h2 : ⟪sk.v₀ m, sk.v₀ m⟫_ℂ = ∫ x, fiberKernel sk x m m ∂skMeasure sk := by
        have hcp : cantorProj sk MeasurableSet.univ (sk.v₀ m) = sk.v₀ m := by
          have huniv : (Set.univ : Set CantorSpace) = cantorCyl 0 Fin.elim0 :=
            (cantorCyl_zero Fin.elim0).symm
          rw [cantorProj_congr sk MeasurableSet.univ
            (isClopen_cantorCyl 0 Fin.elim0).2.measurableSet huniv,
            cantorProj_cantorCyl, cylProj_zero]
          rfl
        calc ⟪sk.v₀ m, sk.v₀ m⟫_ℂ
            = ⟪cantorProj sk MeasurableSet.univ (sk.v₀ m), sk.v₀ m⟫_ℂ := by rw [hcp]
          _ = ∫ x in Set.univ, fiberKernel sk x m m ∂skMeasure sk := by
              rw [← skSpanVec_single (sk := sk) m, inner_cantorProj_eq]
              have hae := fiberDensity_skSpanVec sk (Finsupp.single m 1) (Finsupp.single m 1)
              simp only [gramForm_single] at hae
              exact setIntegral_congr_ae MeasurableSet.univ (hae.mono fun _ hx _ ↦ hx)
          _ = ∫ x, fiberKernel sk x m m ∂skMeasure sk := setIntegral_univ
      have hre := congrArg Complex.re (h1.trans h2)
      have hint_m : Integrable (fun x ↦ fiberKernel sk x m m) (skMeasure sk) := by
        simpa [gramForm_single] using
          integrable_gramForm_fiberKernel sk (Finsupp.single m 1) (Finsupp.single m 1)
      rw [Complex.ofReal_re] at hre
      exact hre.trans (by simpa [← RCLike.re_eq_complex_re] using (integral_re hint_m).symm)
    calc ‖S (sk.v₀ m)‖ ^ 2
        = ∑ t ∈ s, ‖approxPiece10 sk hF hσ hσ_mem k M res t (sk.v₀ m)‖ ^ 2 := horth
      _ ≤ ∑ t ∈ s, ∫ x in D t, C ^ 2 * (fiberKernel sk x m m).re ∂skMeasure sk :=
          Finset.sum_le_sum hterm
      _ = ∫ x in ⋃ t ∈ s, D t, C ^ 2 * (fiberKernel sk x m m).re ∂skMeasure sk := by
          symm
          exact integral_biUnion_finset s (fun t _ ↦ hD t)
            (fun t₁ _ t₂ _ hne ↦ hdisj hne) (fun _ _ ↦ hint_g.integrableOn)
      _ ≤ ∫ x, C ^ 2 * (fiberKernel sk x m m).re ∂skMeasure sk :=
          setIntegral_le_integral hint_g hnn
      _ = C ^ 2 * ∫ x, (fiberKernel sk x m m).re ∂skMeasure sk := integral_const_mul _ _
      _ = (C * ‖sk.v₀ m‖) ^ 2 := by rw [← hv_norm, mul_pow]; dsimp only [C]; ring
  exact le_of_sq_le_sq hsq (mul_nonneg hC_nn (norm_nonneg _))

private lemma norm_sq_cantorProj_actIdx (sk : CountableSkeleton H N)
    {R : Set CantorSpace} (hR : MeasurableSet R) (k m : ℕ) :
    ‖cantorProj sk hR (sk.a₀ k (sk.v₀ m))‖ ^ 2 =
      ∫ x in R, (fiberKernel sk x (sk.actIdx k m) (sk.actIdx k m)).re ∂skMeasure sk := by
  let w := sk.a₀ k (sk.v₀ m)
  let P := cantorProj sk hR
  have h1 : ((‖P w‖ ^ 2 : ℝ) : ℂ) = ⟪P w, P w⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h2 : ⟪P w, P w⟫_ℂ = ⟪P w, w⟫_ℂ := by
    calc ⟪P w, P w⟫_ℂ
        = ⟪(star P * P) w, w⟫_ℂ := by
          rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪P w, w⟫_ℂ := by
          rw [show star P = P from cantorProj_star sk hR,
            (cantorProj_isStarProjection sk hR).isIdempotentElem]
  have h3 : ⟪P w, w⟫_ℂ =
      ∫ x in R, fiberKernel sk x (sk.actIdx k m) (sk.actIdx k m) ∂skMeasure sk := by
    dsimp only [P, w]
    rw [← sk.hactIdx, ← skSpanVec_single (sk := sk) (sk.actIdx k m),
      inner_cantorProj_eq sk hR]
    have hae := fiberDensity_skSpanVec sk
      (Finsupp.single (sk.actIdx k m) 1) (Finsupp.single (sk.actIdx k m) 1)
    simp only [gramForm_single] at hae
    exact setIntegral_congr_ae hR (hae.mono fun _ hx _ ↦ hx)
  have hint : IntegrableOn (fun x ↦ fiberKernel sk x (sk.actIdx k m) (sk.actIdx k m))
      R (skMeasure sk) := by
    simpa [gramForm_single] using (integrable_gramForm_fiberKernel sk
      (Finsupp.single (sk.actIdx k m) 1) (Finsupp.single (sk.actIdx k m) 1)).integrableOn
  have hre := congrArg Complex.re (h1.trans (h2.trans h3))
  rw [Complex.ofReal_re] at hre
  exact hre.trans (by simpa [← RCLike.re_eq_complex_re] using (integral_re hint).symm)

private lemma piece10_inner_TPw (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    (k M res t m : ℕ) :
    ⟪approxPiece10 sk hF hσ hσ_mem k M res t (sk.v₀ m),
        cantorProj sk (measurableSet_disj10Set sk hF hσ k M res t)
          (sk.a₀ k (sk.v₀ m))⟫_ℂ =
      ∫ x in disj10Set sk F σ k M res t,
        (∑ r' : Fin (cond10Enum t).2.1.1,
          ∑ i : Fin ((cond10Enum t).2.1.2 r'),
          ∑ j : Fin ((cond10Enum t).2.1.2 r'),
          star (complexRat ((cond10Enum t).2.2 (triCode r'.val i.val j.val))) *
            matEntry (σ x) (cond10Enum t).1 r'.val i.val j.val m (sk.actIdx k m))
        ∂skMeasure sk := by
  let D := disj10Set sk F σ k M res t
  let hD := measurableSet_disj10Set sk hF hσ k M res t
  let P := cantorProj sk hD
  let T := approxPiece10 sk hF hσ hσ_mem k M res t
  have h1 : ⟪T (sk.v₀ m), P (sk.a₀ k (sk.v₀ m))⟫_ℂ =
      ⟪T (sk.v₀ m), sk.a₀ k (sk.v₀ m)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      cantorProj_star]
    change ⟪(P * T) (sk.v₀ m), sk.a₀ k (sk.v₀ m)⟫_ℂ = _
    rw [cantorProj_mul_approxPiece10_self]
  rw [h1]
  change _ = ∫ x in D, _ ∂skMeasure sk
  dsimp only [T, approxPiece10]
  rw [← sk.hactIdx, sum_apply, sum_inner]
  have hint_term : ∀ (r' : Fin (cond10Enum t).2.1.1)
      (i j : Fin ((cond10Enum t).2.1.2 r')),
      IntegrableOn (fun x ↦
        star (complexRat ((cond10Enum t).2.2 (triCode r'.val i.val j.val))) *
          matEntry (σ x) (cond10Enum t).1 r'.val i.val j.val m (sk.actIdx k m))
        D (skMeasure sk) := fun r' i j ↦ by
    have h0 := integrableOn_gramForm_mat sk hD
      (measurable_matEntry_sigma hσ (cond10Enum t).1 r'.val i.val j.val)
      (fun x hx _ f1 f2 ↦ (hσ_mem x hx.1.1).2.2.2.1 (cond10Enum t).1 r'.val i.val j.val f1 f2)
      (Finsupp.single m 1) (Finsupp.single (sk.actIdx k m) 1)
    simp only [gramForm_single] at h0
    exact h0.const_mul _
  rw [integral_finset_sum_cond10 Finset.univ fun r' _ ↦
    integrable_finset_sum_cond10 Finset.univ fun i _ ↦
    integrable_finset_sum_cond10 Finset.univ fun j _ ↦ hint_term r' i j]
  refine Finset.sum_congr rfl fun r' _ ↦ ?_
  rw [sum_apply, sum_inner, integral_finset_sum_cond10 Finset.univ fun i _ ↦
    integrable_finset_sum_cond10 Finset.univ fun j _ ↦ hint_term r' i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_apply, sum_inner, integral_finset_sum_cond10 Finset.univ fun j _ ↦ hint_term r' i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, inner_smul_left, inner_gluedMatUnit_v0, ← integral_const_mul]
  rfl

private lemma piece10_norm_Tv (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    (k M res t m : ℕ) :
    ((‖approxPiece10 sk hF hσ hσ_mem k M res t (sk.v₀ m)‖ ^ 2 : ℝ) : ℂ) =
      ∫ x in disj10Set sk F σ k M res t,
        (∑ r' : Fin (cond10Enum t).2.1.1,
          ∑ i : Fin ((cond10Enum t).2.1.2 r'),
          ∑ j : Fin ((cond10Enum t).2.1.2 r'),
          ∑ j' : Fin ((cond10Enum t).2.1.2 r'),
          star (complexRat ((cond10Enum t).2.2 (triCode r'.val i.val j.val))) *
            complexRat ((cond10Enum t).2.2 (triCode r'.val i.val j'.val)) *
            matEntry (σ x) (cond10Enum t).1 r'.val j'.val j.val m m)
        ∂skMeasure sk := by
  let D := disj10Set sk F σ k M res t
  let hD := measurableSet_disj10Set sk hF hσ k M res t
  let T := approxPiece10 sk hF hσ hσ_mem k M res t
  have h0 : ((‖T (sk.v₀ m)‖ ^ 2 : ℝ) : ℂ) =
      ⟪(star T * T) (sk.v₀ m), sk.v₀ m⟫_ℂ := by
    have hs0 : ((‖T (sk.v₀ m)‖ ^ 2 : ℝ) : ℂ) =
        ⟪T (sk.v₀ m), T (sk.v₀ m)⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hs0, mul_apply_eq_comp]
    change ⟪T (sk.v₀ m), T (sk.v₀ m)⟫_ℂ = ⟪(star T) (T (sk.v₀ m)), sk.v₀ m⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rw [h0]
  change _ = ∫ x in D, _ ∂skMeasure sk
  dsimp only [T]
  rw [approxPiece10_star_mul_self]
  simp only [sum_apply, smul_apply, sum_inner, inner_smul_left]
  have hterm_int : ∀ (r' : Fin (cond10Enum t).2.1.1)
      (i j j' : Fin ((cond10Enum t).2.1.2 r')),
      IntegrableOn (fun x ↦
        star (complexRat ((cond10Enum t).2.2 (triCode r'.val i.val j.val))) *
          complexRat ((cond10Enum t).2.2 (triCode r'.val i.val j'.val)) *
          matEntry (σ x) (cond10Enum t).1 r'.val j'.val j.val m m)
        D (skMeasure sk) := fun r' i j j' ↦ by
    have hg := integrableOn_gramForm_mat sk hD
      (measurable_matEntry_sigma hσ (cond10Enum t).1 r'.val j'.val j.val)
      (fun x hx _ f1 f2 ↦ (hσ_mem x hx.1.1).2.2.2.1 (cond10Enum t).1 r'.val j'.val j.val f1 f2)
      (Finsupp.single m 1) (Finsupp.single m 1)
    simp only [gramForm_single] at hg
    exact hg.const_mul _
  rw [integral_finset_sum_cond10 Finset.univ fun r' _ ↦
    integrable_finset_sum_cond10 Finset.univ fun i _ ↦
    integrable_finset_sum_cond10 Finset.univ fun j _ ↦
    integrable_finset_sum_cond10 Finset.univ fun j' _ ↦ hterm_int r' i j j']
  refine Finset.sum_congr rfl fun r' _ ↦ ?_
  rw [integral_finset_sum_cond10 Finset.univ fun i _ ↦
    integrable_finset_sum_cond10 Finset.univ fun j _ ↦
    integrable_finset_sum_cond10 Finset.univ fun j' _ ↦ hterm_int r' i j j']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  rw [integral_finset_sum_cond10 Finset.univ fun j _ ↦
    integrable_finset_sum_cond10 Finset.univ fun j' _ ↦ hterm_int r' i j j']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finset_sum_cond10 Finset.univ fun j' _ ↦ hterm_int r' i j j']
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [map_mul, show (starRingEnd ℂ) (star (complexRat _)) = complexRat _ from star_star _,
    show (starRingEnd ℂ) (complexRat _) = star (complexRat _) from rfl,
    mul_comm (complexRat _), inner_gluedMatUnit_v0, ← integral_const_mul]

private lemma piece10_dist_sq_le (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    (k M res t m : ℕ) (hm_lt : m < M) :
    ‖approxPiece10 sk hF hσ hσ_mem k M res t (sk.v₀ m) -
        cantorProj sk (measurableSet_disj10Set sk hF hσ k M res t)
          (sk.a₀ k (sk.v₀ m))‖ ^ 2 ≤
      (res + 1 : ℝ)⁻¹ * (skMeasure sk (disj10Set sk F σ k M res t)).toReal := by
  let D := disj10Set sk F σ k M res t
  let hD := measurableSet_disj10Set sk hF hσ k M res t
  let P := cantorProj sk hD
  let T := approxPiece10 sk hF hσ hσ_mem k M res t
  let v := sk.v₀ m
  let w := sk.a₀ k (sk.v₀ m)
  let R_c := (cond10Enum t).2.1.1
  let d_c := (cond10Enum t).2.1.2
  let c : ∀ r' : Fin R_c, Fin (d_c r') → Fin (d_c r') → ℂ := fun r' i j ↦
    complexRat ((cond10Enum t).2.2 (triCode r'.val i.val j.val))
  let g1 : CantorSpace → ℂ := fun x ↦ fiberKernel sk x (sk.actIdx k m) (sk.actIdx k m)
  let g2 : CantorSpace → ℂ := fun x ↦
    ∑ r' : Fin R_c, ∑ i : Fin (d_c r'), ∑ j : Fin (d_c r'),
      star (c r' i j) * matEntry (σ x) (cond10Enum t).1 r'.val i.val j.val m (sk.actIdx k m)
  let g3 : CantorSpace → ℂ := fun x ↦
    ∑ r' : Fin R_c, ∑ i : Fin (d_c r'), ∑ j : Fin (d_c r'), ∑ j' : Fin (d_c r'),
      star (c r' i j) * c r' i j' * matEntry (σ x) (cond10Enum t).1 r'.val j'.val j.val m m
  have hg1 : IntegrableOn g1 D (skMeasure sk) := by
    simpa [g1, gramForm_single] using (integrable_gramForm_fiberKernel sk
      (Finsupp.single (sk.actIdx k m) 1) (Finsupp.single (sk.actIdx k m) 1)).integrableOn
  have hg2 : IntegrableOn g2 D (skMeasure sk) :=
    integrable_finset_sum_cond10 Finset.univ fun r' _ ↦
    integrable_finset_sum_cond10 Finset.univ fun i _ ↦
    integrable_finset_sum_cond10 Finset.univ fun j _ ↦ by
      have hg := integrableOn_gramForm_mat sk hD
        (measurable_matEntry_sigma hσ (cond10Enum t).1 r'.val i.val j.val)
        (fun x hx _ a b ↦ (hσ_mem x hx.1.1).2.2.2.1 (cond10Enum t).1 r'.val i.val j.val a b)
        (Finsupp.single m 1) (Finsupp.single (sk.actIdx k m) 1)
      simp only [gramForm_single] at hg
      exact hg.const_mul _
  have hg3 : IntegrableOn g3 D (skMeasure sk) :=
    integrable_finset_sum_cond10 Finset.univ fun r' _ ↦
    integrable_finset_sum_cond10 Finset.univ fun i _ ↦
    integrable_finset_sum_cond10 Finset.univ fun j _ ↦
    integrable_finset_sum_cond10 Finset.univ fun j' _ ↦ by
      have hg := integrableOn_gramForm_mat sk hD
        (measurable_matEntry_sigma hσ (cond10Enum t).1 r'.val j'.val j.val)
        (fun x hx _ a b ↦ (hσ_mem x hx.1.1).2.2.2.1 (cond10Enum t).1 r'.val j'.val j.val a b)
        (Finsupp.single m 1) (Finsupp.single m 1)
      simp only [gramForm_single] at hg
      exact hg.const_mul _
  have hre1 : ‖P w‖ ^ 2 = ∫ x in D, (g1 x).re ∂skMeasure sk :=
    norm_sq_cantorProj_actIdx sk hD k m
  have hre2 : (⟪T v, P w⟫_ℂ).re = ∫ x in D, (g2 x).re ∂skMeasure sk := by
    have h0 := congrArg Complex.re (piece10_inner_TPw sk hF hσ hσ_mem k M res t m)
    exact h0.trans (by simpa [g2, ← RCLike.re_eq_complex_re] using (integral_re hg2).symm)
  have hre3 : ‖T v‖ ^ 2 = ∫ x in D, (g3 x).re ∂skMeasure sk := by
    have h0 := congrArg Complex.re (piece10_norm_Tv sk hF hσ hσ_mem k M res t m)
    rw [Complex.ofReal_re] at h0
    exact h0.trans (by simpa [g3, ← RCLike.re_eq_complex_re] using (integral_re hg3).symm)
  have hsplit :
      ‖T v - P w‖ ^ 2 = ‖P w‖ ^ 2 - 2 * (⟪T v, P w⟫_ℂ).re + ‖T v‖ ^ 2 := by
    have h0 : ((‖T v - P w‖ ^ 2 : ℝ) : ℂ) = ⟪T v - P w, T v - P w⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [inner_sub_left, inner_sub_right, inner_sub_right] at h0
    have hc0 := congrArg Complex.re h0
    have hs1 : (⟪T v, T v⟫_ℂ).re = ‖T v‖ ^ 2 := by
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    have hs2 : (⟪P w, P w⟫_ℂ).re = ‖P w‖ ^ 2 := by
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    have hs3 : (⟪P w, T v⟫_ℂ).re = (⟪T v, P w⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    simp only [Complex.ofReal_re, Complex.sub_re] at hc0
    linarith
  have hg1r : IntegrableOn (fun x ↦ (g1 x).re) D (skMeasure sk) := by
    simpa [← RCLike.re_eq_complex_re] using hg1.re
  have hg2r : IntegrableOn (fun x ↦ (g2 x).re) D (skMeasure sk) := by
    simpa [← RCLike.re_eq_complex_re] using hg2.re
  have hg3r : IntegrableOn (fun x ↦ (g3 x).re) D (skMeasure sk) := by
    simpa [← RCLike.re_eq_complex_re] using hg3.re
  have hre_sq : ‖T v - P w‖ ^ 2 =
      ∫ x in D, ((g1 x).re - 2 * (g2 x).re + (g3 x).re) ∂skMeasure sk := by
    rw [hsplit, hre1, hre2, hre3, ← integral_const_mul]
    rw [← integral_sub hg1r (hg2r.const_mul 2)]
    exact (integral_add (hg1r.sub (hg2r.const_mul 2)) hg3r).symm
  rw [hre_sq]
  have hint_c : IntegrableOn (fun _ : CantorSpace ↦ (res + 1 : ℝ)⁻¹) D (skMeasure sk) := by
    have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
    exact (integrable_const _).integrableOn
  have hle : ∫ x in D, ((g1 x).re - 2 * (g2 x).re + (g3 x).re) ∂skMeasure sk ≤
      ∫ _ in D, (res + 1 : ℝ)⁻¹ ∂skMeasure sk := by
    refine integral_mono_ae ((hg1r.sub (hg2r.const_mul 2)).add hg3r)
      hint_c ((ae_restrict_iff' hD).mpr (Eventually.of_forall fun x hxD ↦ ?_))
    exact (hxD.1.2.2.2.2 m hm_lt).le
  refine hle.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]


private lemma approxSeq10_tendsto_v0 (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    (k : ℕ) :
    ∃ S : ℕ → H →L[ℂ] H,
      (∀ r, S r = ∑ t ∈ Finset.range ((exists_tail_lt_of_disj10 sk hF hσ hσ_mem k (r + 1) r
          (show (0 : ℝ) < (r + 1 : ℝ)⁻¹ by positivity)).choose),
        approxPiece10 sk hF hσ hσ_mem k (r + 1) r t) ∧
      (∀ r, ‖S r‖ ≤ 2 * (‖sk.a₀ k‖ + 1)) ∧
      (∀ m, Tendsto (fun r ↦ S r (sk.v₀ m)) atTop
        (𝓝 ((cantorProj sk hF * sk.a₀ k) (sk.v₀ m)))) := by
  let hK_ex := fun r : ℕ ↦
    exists_tail_lt_of_disj10 sk hF hσ hσ_mem k (r + 1) r
      (show (0 : ℝ) < (r + 1 : ℝ)⁻¹ by positivity)
  let K : ℕ → ℕ := fun r ↦ (hK_ex r).choose
  let S : ℕ → H →L[ℂ] H := fun r ↦
    ∑ t ∈ Finset.range (K r), approxPiece10 sk hF hσ hσ_mem k (r + 1) r t
  refine ⟨S, fun _ ↦ rfl,
    fun r ↦ norm_sum_approxPiece10_le sk hF hσ hσ_mem k (r + 1) r _, ?_⟩
  intro m
  rw [Metric.tendsto_atTop]
  intro ε hε
  let μU : ℝ := (skMeasure sk Set.univ).toReal
  have hμU_nn : 0 ≤ μU := ENNReal.toReal_nonneg
  obtain ⟨R0, hR0⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε ^ 2 / (μU + 1) by positivity)
  refine ⟨max m R0, fun r hr ↦ ?_⟩
  have hm_lt : m < r + 1 := Nat.lt_succ_of_le ((le_max_left m R0).trans hr)
  have hR0_le : R0 ≤ r := (le_max_right m R0).trans hr
  let D := fun t ↦ disj10Set sk F σ k (r + 1) r t
  let hD := fun t ↦ measurableSet_disj10Set sk hF hσ k (r + 1) r t
  have hdisj := disj10Set_pairwiseDisjoint sk F σ k (r + 1) r
  let G := ⋃ t ∈ Finset.range (K r), D t
  have hG : MeasurableSet G :=
    MeasurableSet.biUnion (Finset.range (K r)).countable_toSet fun t _ ↦ hD t
  let R := F \ G
  have hR : MeasurableSet R := hF.diff hG
  have hdisj_G : ∀ t ∈ Finset.range (K r), Disjoint (D t) R := fun t ht ↦
    Set.disjoint_left.mpr fun x hxt hxR ↦ hxR.2 (Set.mem_biUnion ht hxt)
  have hF_eq : F = G ∪ R := by
    have hG_sub : G ⊆ F := Set.iUnion₂_subset fun t _ x hx ↦ hx.1.1
    exact (Set.union_sdiff_cancel hG_sub).symm
  have hP_split : cantorProj sk hF (sk.a₀ k (sk.v₀ m)) =
      (∑ t ∈ Finset.range (K r), cantorProj sk (hD t) (sk.a₀ k (sk.v₀ m))) +
        cantorProj sk hR (sk.a₀ k (sk.v₀ m)) := by
    have hdisj_GR : Disjoint G R := disjoint_sdiff_self_right
    rw [cantorProj_congr sk hF (hG.union hR) hF_eq,
      cantorProj_union_disjoint sk hG hR hdisj_GR, add_apply]
    congr 1
    clear hdisj_GR
    have hG_sum : ∀ s : Finset ℕ, ∀ hs : MeasurableSet (⋃ t ∈ s, D t),
        cantorProj sk hs (sk.a₀ k (sk.v₀ m)) =
          ∑ t ∈ s, cantorProj sk (hD t) (sk.a₀ k (sk.v₀ m)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro hs; simp [cantorProj_empty]
      | insert t s ht ih =>
          intro hs
          have hUs : MeasurableSet (⋃ u ∈ s, D u) :=
            MeasurableSet.biUnion s.countable_toSet fun u _ ↦ hD u
          have heq : (⋃ u ∈ insert t s, D u) = D t ∪ ⋃ u ∈ s, D u := by
            ext x; simp [Finset.mem_insert]
          have hd_t : Disjoint (D t) (⋃ u ∈ s, D u) := by
            rw [Set.disjoint_iUnion₂_right]
            intro u hu
            exact hdisj fun he ↦ ht (he ▸ hu)
          rw [cantorProj_congr sk hs ((hD t).union hUs) heq,
            cantorProj_union_disjoint sk (hD t) hUs hd_t, add_apply,
            ih hUs, Finset.sum_insert ht]
    exact hG_sum (Finset.range (K r)) hG
  let v := sk.v₀ m
  let w := sk.a₀ k (sk.v₀ m)
  have hdiff : S r v - (cantorProj sk hF * sk.a₀ k) v =
      (∑ t ∈ Finset.range (K r),
        cantorProj sk (hD t) (approxPiece10 sk hF hσ hσ_mem k (r + 1) r t v - w)) -
      cantorProj sk hR w := by
    have hS : S r v = ∑ t ∈ Finset.range (K r),
        cantorProj sk (hD t) (approxPiece10 sk hF hσ hσ_mem k (r + 1) r t v) := by
      dsimp only [S]; rw [sum_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simpa [mul_apply_eq_comp] using congrArg (fun op : H →L[ℂ] H ↦ op v)
        (cantorProj_mul_approxPiece10_self sk hF hσ hσ_mem k (r + 1) r t).symm
    change S r v - cantorProj sk hF w = _
    rw [hS, hP_split]
    simp_rw [map_sub, Finset.sum_sub_distrib]
    abel
  have hsq_orth : ‖S r v - (cantorProj sk hF * sk.a₀ k) v‖ ^ 2 =
      (∑ t ∈ Finset.range (K r),
        ‖approxPiece10 sk hF hσ hσ_mem k (r + 1) r t v - cantorProj sk (hD t) w‖ ^ 2) +
      ‖cantorProj sk hR w‖ ^ 2 := by
    let u₁ := ∑ t ∈ Finset.range (K r),
      cantorProj sk (hD t) (approxPiece10 sk hF hσ hσ_mem k (r + 1) r t v - w)
    let u₂ := cantorProj sk hR w
    have hu12 : ⟪u₁, u₂⟫_ℂ = 0 := by
      dsimp only [u₁, u₂]
      rw [sum_inner]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      exact cantorProj_inner_eq_zero_of_disjoint sk (hD t) hR (hdisj_G t ht) _ _
    have hu21 : ⟪u₂, u₁⟫_ℂ = 0 := by rw [← inner_conj_symm, hu12, map_zero]
    have hnorm12 : ‖u₁ - u₂‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
      have h0 :
          ((‖u₁ - u₂‖ ^ 2 : ℝ) : ℂ) =
            ((‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 : ℝ) : ℂ) := by
        have hs0 : ((‖u₁ - u₂‖ ^ 2 : ℝ) : ℂ) = ⟪u₁ - u₂, u₁ - u₂⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
        have hs1 : ⟪u₁, u₁⟫_ℂ = ((‖u₁‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
        have hs2 : ⟪u₂, u₂⟫_ℂ = ((‖u₂‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
        rw [hs0, inner_sub_left, inner_sub_right, inner_sub_right, hu12, hu21, hs1, hs2]
        push_cast; ring
      exact Complex.ofReal_inj.mp h0
    have hu1_sq : ‖u₁‖ ^ 2 = ∑ t ∈ Finset.range (K r),
        ‖approxPiece10 sk hF hσ hσ_mem k (r + 1) r t v - cantorProj sk (hD t) w‖ ^ 2 := by
      have h0 : ((‖u₁‖ ^ 2 : ℝ) : ℂ) = ⟪u₁, u₁⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      have h1 : ⟪u₁, u₁⟫_ℂ = ∑ t ∈ Finset.range (K r),
          ((‖approxPiece10 sk hF hσ hσ_mem k (r + 1) r t v -
            cantorProj sk (hD t) w‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [u₁]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun t₁ ht₁ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single t₁]
        · have heq : cantorProj sk (hD t₁)
              (approxPiece10 sk hF hσ hσ_mem k (r + 1) r t₁ v - w) =
              approxPiece10 sk hF hσ hσ_mem k (r + 1) r t₁ v - cantorProj sk (hD t₁) w := by
            rw [map_sub]
            congr 1
            simpa [mul_apply_eq_comp] using congrArg (fun op : H →L[ℂ] H ↦ op v)
              (cantorProj_mul_approxPiece10_self sk hF hσ hσ_mem k (r + 1) r t₁)
          rw [heq, inner_self_eq_norm_sq_to_K]; push_cast; rfl
        · intro t₂ ht₂ hne
          exact cantorProj_inner_eq_zero_of_disjoint sk (hD t₁) (hD t₂) (hdisj hne.symm) _ _
        · intro ht₁'; exact absurd ht₁ ht₁'
      exact Complex.ofReal_inj.mp (h0.trans (h1.trans (by push_cast; rfl)))
    rw [hdiff]
    exact hnorm12.trans (by rw [hu1_sq])
  have htail_bd : ‖cantorProj sk hR w‖ ^ 2 < (r + 1 : ℝ)⁻¹ := by
    have hint_k : IntegrableOn (fun x ↦ (fiberKernel sk x (sk.actIdx k m) (sk.actIdx k m)).re)
        R (skMeasure sk) := by
      have hk := (integrable_gramForm_fiberKernel sk
        (Finsupp.single (sk.actIdx k m) 1) (Finsupp.single (sk.actIdx k m) 1)).integrableOn
        (s := R)
      simp only [gramForm_single] at hk
      simpa [← RCLike.re_eq_complex_re] using hk.re
    have hint_1 : IntegrableOn
        (fun x ↦ 1 + (fiberKernel sk x (sk.actIdx k m) (sk.actIdx k m)).re)
        R (skMeasure sk) := by
      have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
      exact (integrable_const (1 : ℝ)).integrableOn.add hint_k
    have hmono :
        ∫ x in R, (fiberKernel sk x (sk.actIdx k m) (sk.actIdx k m)).re ∂skMeasure sk ≤
        ∫ x in R, (1 + (fiberKernel sk x (sk.actIdx k m) (sk.actIdx k m)).re)
          ∂skMeasure sk :=
      integral_mono_ae hint_k hint_1
        (Eventually.of_forall fun _ ↦ le_add_of_nonneg_left zero_le_one)
    exact (norm_sq_cantorProj_actIdx sk hR k m).trans_lt
      (hmono.trans_lt ((hK_ex r).choose_spec m hm_lt))
  have hpiece_bd : ∀ t ∈ Finset.range (K r),
      ‖approxPiece10 sk hF hσ hσ_mem k (r + 1) r t v - cantorProj sk (hD t) w‖ ^ 2 ≤
        (r + 1 : ℝ)⁻¹ * (skMeasure sk (D t)).toReal := fun t _ ↦
    piece10_dist_sq_le sk hF hσ hσ_mem k (r + 1) r t m hm_lt
  have hsum_meas : (∑ t ∈ Finset.range (K r), (skMeasure sk (D t)).toReal) ≤ μU := by
    have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
    have hsum_enn : ∑ t ∈ Finset.range (K r), skMeasure sk (D t) =
        skMeasure sk (⋃ t ∈ Finset.range (K r), D t) := by
      symm
      exact measure_biUnion_finset (fun t₁ _ t₂ _ hne ↦ hdisj hne) fun t _ ↦ hD t
    have hle_enn : skMeasure sk (⋃ t ∈ Finset.range (K r), D t) ≤ skMeasure sk Set.univ :=
      measure_mono (Set.subset_univ _)
    have hto : ∑ t ∈ Finset.range (K r), (skMeasure sk (D t)).toReal =
        (∑ t ∈ Finset.range (K r), skMeasure sk (D t)).toReal :=
      (ENNReal.toReal_sum fun t _ ↦ measure_ne_top _ _).symm
    rw [hto, hsum_enn]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hle_enn
  have hsq_tot :
      ‖S r v - (cantorProj sk hF * sk.a₀ k) v‖ ^ 2 < (r + 1 : ℝ)⁻¹ * (μU + 1) := by
    rw [hsq_orth]
    have hs1 : ∑ t ∈ Finset.range (K r),
        ‖approxPiece10 sk hF hσ hσ_mem k (r + 1) r t v - cantorProj sk (hD t) w‖ ^ 2 ≤
        (r + 1 : ℝ)⁻¹ * μU := by
      calc ∑ t ∈ Finset.range (K r),
              ‖approxPiece10 sk hF hσ hσ_mem k (r + 1) r t v - cantorProj sk (hD t) w‖ ^ 2
          ≤ ∑ t ∈ Finset.range (K r), (r + 1 : ℝ)⁻¹ * (skMeasure sk (D t)).toReal :=
            Finset.sum_le_sum hpiece_bd
        _ = (r + 1 : ℝ)⁻¹ * ∑ t ∈ Finset.range (K r), (skMeasure sk (D t)).toReal :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (r + 1 : ℝ)⁻¹ * μU := mul_le_mul_of_nonneg_left hsum_meas (by positivity)
    linarith
  have hbound : (r + 1 : ℝ)⁻¹ * (μU + 1) < ε ^ 2 := by
    have h1 : (r + 1 : ℝ)⁻¹ ≤ (R0 + 1 : ℝ)⁻¹ := by gcongr
    have h2 : (R0 + 1 : ℝ)⁻¹ < ε ^ 2 / (μU + 1) := by simpa [one_div] using hR0
    have h3 : (r + 1 : ℝ)⁻¹ < ε ^ 2 / (μU + 1) := h1.trans_lt h2
    calc (r + 1 : ℝ)⁻¹ * (μU + 1)
        < (ε ^ 2 / (μU + 1)) * (μU + 1) := mul_lt_mul_of_pos_right h3 (by positivity)
      _ = ε ^ 2 := div_mul_cancel₀ _ (by positivity)
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hsq_tot.trans hbound)

lemma compressOp_a0_mem_of_approx10 (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    {w : H →L[ℂ] H} (hw_proj : IsStarProjection w) (hw_le : w * cantorProj sk hF = w)
    (V : VonNeumannAlgebra (cornerSubspace w))
    (k : ℕ)
    (hmat : ∀ M res t : ℕ,
      let e := cond10Enum t
      ∀ (r : Fin e.2.1.1) (i j : Fin (e.2.1.2 r)),
        compressOp w (gluedMatUnit sk (measurableSet_disj10Set sk hF hσ k M res t) hσ
          (fun x hx ↦ hσ_mem x hx.1.1) e.1 r.val i.val j.val) ∈ V) :
    compressOp w (sk.a₀ k) ∈ V := by
  obtain ⟨S, hS_eq, hS_norm, hS_tend⟩ := approxSeq10_tendsto_v0 sk hF hσ hσ_mem k
  have hSV : ∀ r, compressOp w (S r) ∈ V := fun r ↦ by
    rw [hS_eq r, compressOp_sum]
    refine V.sum_mem fun t _ ↦ ?_
    dsimp only [approxPiece10]
    simp only [compressOp_sum, compressOp_smul]
    refine V.sum_mem fun r' _ ↦ V.sum_mem fun i _ ↦ V.sum_mem fun j _ ↦ ?_
    exact V.smul_mem (hmat (r + 1) r t r' i j) _
  have hS_sot : ∀ u : H,
      Tendsto (fun r ↦ S r u) atTop (𝓝 ((cantorProj sk hF * sk.a₀ k) u)) := by
    intro u
    rw [Metric.tendsto_atTop]
    intro ε hε
    let P := cantorProj sk hF * sk.a₀ k
    let C : ℝ := 2 * (‖sk.a₀ k‖ + 1) + ‖P‖ + 1
    have hC_pos : 0 < C := by positivity
    obtain ⟨m, hm_u⟩ := Metric.denseRange_iff.mp (denseRange_sk_v0 sk) u (ε / (3 * C))
      (by positivity)
    rw [dist_eq_norm] at hm_u
    obtain ⟨R0, hR0⟩ := Metric.tendsto_atTop.mp (hS_tend m) (ε / 3) (by positivity)
    refine ⟨R0, fun r hr ↦ ?_⟩
    have h1 : ‖S r u - S r (sk.v₀ m)‖ ≤ (2 * (‖sk.a₀ k‖ + 1)) * (ε / (3 * C)) := by
      rw [← map_sub]
      calc ‖S r (u - sk.v₀ m)‖
          ≤ ‖S r‖ * ‖u - sk.v₀ m‖ := (S r).le_opNorm _
        _ ≤ (2 * (‖sk.a₀ k‖ + 1)) * (ε / (3 * C)) :=
            mul_le_mul (hS_norm r) hm_u.le (norm_nonneg _) (by positivity)
    have h2 : ‖S r (sk.v₀ m) - P (sk.v₀ m)‖ < ε / 3 := by
      change ‖S r (sk.v₀ m) - (cantorProj sk hF * sk.a₀ k) (sk.v₀ m)‖ < ε / 3
      simpa [dist_eq_norm] using hR0 r hr
    have h3 : ‖P (sk.v₀ m) - P u‖ ≤ ‖P‖ * (ε / (3 * C)) := by
      rw [← map_sub]
      calc ‖P (sk.v₀ m - u)‖
          ≤ ‖P‖ * ‖sk.v₀ m - u‖ := P.le_opNorm _
        _ = ‖P‖ * ‖u - sk.v₀ m‖ := by rw [norm_sub_rev]
        _ ≤ ‖P‖ * (ε / (3 * C)) := mul_le_mul_of_nonneg_left hm_u.le (norm_nonneg _)
    have htri : ‖S r u - P u‖ ≤
        ‖S r u - S r (sk.v₀ m)‖ +
          ‖S r (sk.v₀ m) - P (sk.v₀ m)‖ + ‖P (sk.v₀ m) - P u‖ := by
      calc ‖S r u - P u‖
          = ‖(S r u - S r (sk.v₀ m)) + (S r (sk.v₀ m) - P (sk.v₀ m)) +
              (P (sk.v₀ m) - P u)‖ := by congr 1; abel
        _ ≤ ‖S r u - S r (sk.v₀ m)‖ +
              ‖S r (sk.v₀ m) - P (sk.v₀ m)‖ + ‖P (sk.v₀ m) - P u‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hsum_bd : (2 * (‖sk.a₀ k‖ + 1) + ‖P‖) * (ε / (3 * C)) < 2 * (ε / 3) := by
      have hlt : 2 * (‖sk.a₀ k‖ + 1) + ‖P‖ < C := by dsimp only [C]; linarith
      calc (2 * (‖sk.a₀ k‖ + 1) + ‖P‖) * (ε / (3 * C))
          < C * (ε / (3 * C)) := mul_lt_mul_of_pos_right hlt (by positivity)
        _ = ε / 3 := by field_simp [hC_pos.ne']
        _ < 2 * (ε / 3) := by linarith
    rw [dist_eq_norm]
    linarith
  refine mem_of_tendsto_inner_dense_bounded V
    (fun m ↦ (cornerSubspace w).orthogonalProjectionOnto (sk.v₀ m))
    (denseRange_cornerProj_v0 sk w) (2 * (‖sk.a₀ k‖ + 1))
    (fun r ↦ compressOp w (S r)) (compressOp w (sk.a₀ k))
    hSV (fun r ↦ (norm_compressOp_le w (S r)).trans (hS_norm r)) fun m l ↦ ?_
  let vm := (cornerSubspace w).orthogonalProjectionOnto (sk.v₀ m)
  have hcomp_eq : compressOp w (cantorProj sk hF * sk.a₀ k) = compressOp w (sk.a₀ k) :=
    compressOp_mul_proj_left hw_proj hw_le (sk.a₀ k)
  have htend_vm : Tendsto (fun r ↦ compressOp w (S r) vm) atTop
      (𝓝 (compressOp w (sk.a₀ k) vm)) := by
    rw [← hcomp_eq]
    have h0 := (((cornerSubspace w).orthogonalProjectionOnto.continuous).tendsto
      ((cantorProj sk hF * sk.a₀ k) (vm : H))).comp (hS_sot (vm : H))
    exact h0
  exact htend_vm.inner tendsto_const_nhds

lemma cornerVonNeumannAlgebra_le_of_a0_mem (sk : CountableSkeleton H N)
    {w : H →L[ℂ] H} (hw_mem : w ∈ N) (hw_proj : IsStarProjection w)
    (V : VonNeumannAlgebra (cornerSubspace w))
    (ha₀ : ∀ k : ℕ, compressOp w (sk.a₀ k) ∈ V) :
    ∀ y, y ∈ cornerVonNeumannAlgebra N hw_mem hw_proj → y ∈ V := by
  intro y hy
  let T := liftCornerOp w y
  have hTN : T ∈ N := hy
  by_cases hT0 : ‖T‖ = 0
  · have hTz : T = 0 := norm_eq_zero.mp hT0
    have hy0 : y = 0 := by
      rw [← compressOp_liftCornerOp w y]
      change compressOp w T = 0
      rw [hTz, compressOp_zero]
    rw [hy0]
    exact V.zero_mem
  · have hT_pos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
    let T₁ : H →L[ℂ] H := ((‖T‖ : ℂ)⁻¹) • T
    have hT₁_mem : T₁ ∈ N := N.smul_mem hTN _
    have hT₁_norm : ‖T₁‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT_pos.le,
        inv_mul_cancel₀ hT_pos.ne']
    obtain ⟨idx, hidx_norm, hidx_sot⟩ := sk.ha₀_dense T₁ hT₁_mem hT₁_norm
    have hseq_mem : ∀ k : ℕ, (‖T‖ : ℂ) • compressOp w (sk.a₀ (idx k)) ∈ V :=
      fun k ↦ V.smul_mem (ha₀ (idx k)) _
    have hseq_norm :
        ∀ k : ℕ, ‖(‖T‖ : ℂ) • compressOp w (sk.a₀ (idx k))‖ ≤ ‖T‖ :=
      fun k ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hT_pos.le]
      calc ‖T‖ * ‖compressOp w (sk.a₀ (idx k))‖
          ≤ ‖T‖ * ‖sk.a₀ (idx k)‖ :=
            mul_le_mul_of_nonneg_left (norm_compressOp_le w _) hT_pos.le
        _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left (hidx_norm k) hT_pos.le
        _ = ‖T‖ := mul_one _
    refine mem_of_tendsto_inner_dense_bounded V
      (fun m ↦ (cornerSubspace w).orthogonalProjectionOnto (sk.v₀ m))
      (denseRange_cornerProj_v0 sk w) ‖T‖
      (fun k ↦ (‖T‖ : ℂ) • compressOp w (sk.a₀ (idx k))) y
      hseq_mem hseq_norm fun m l ↦ ?_
    let vm := (cornerSubspace w).orthogonalProjectionOnto (sk.v₀ m)
    have hcomp_T₁ : (‖T‖ : ℂ) • compressOp w T₁ = y := by
      rw [← compressOp_smul, show (‖T‖ : ℂ) • T₁ = T by
        dsimp only [T₁]
        rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hT_pos.ne'), one_smul]]
      exact compressOp_liftCornerOp w y
    have htend : Tendsto (fun k ↦ ((‖T‖ : ℂ) • compressOp w (sk.a₀ (idx k))) vm) atTop
        (𝓝 (y vm)) := by
      rw [← hcomp_T₁]
      have h0 := (((cornerSubspace w).orthogonalProjectionOnto.continuous).tendsto
        (T₁ (vm : H))).comp (hidx_sot (vm : H))
      have h1 : Tendsto (fun k ↦ compressOp w (sk.a₀ (idx k)) vm) atTop
          (𝓝 (compressOp w T₁ vm)) := h0
      exact (tendsto_const_nhds (x := (‖T‖ : ℂ))).smul h1
    exact htend.inner tendsto_const_nhds

end Cond10Convergence

end VonNeumannAlgebra
