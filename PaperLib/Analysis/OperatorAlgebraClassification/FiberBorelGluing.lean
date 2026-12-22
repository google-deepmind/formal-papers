/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.AFDInjective
public import PaperLib.Analysis.OperatorAlgebraClassification.FiberCondApprox
public import PaperLib.Analysis.OperatorAlgebraClassification.FiberInjectivity
public import PaperLib.Analysis.OperatorAlgebraClassification.TypeIAFD

import PaperLib.Analysis.OperatorAlgebraClassification.FactorDisintegration
import PaperLib.Analysis.OperatorAlgebraClassification.FiberTowerExist
import PaperLib.Analysis.OperatorAlgebraClassification.StateStandardForm
import TauCeti.Analysis.VonNeumannAlgebra.Adjoin

/-!
# Positive-Measure Borel Gluing and the Connes–Haagerup Theorem

This module completes the proof of the Connes–Haagerup theorem
(`VonNeumannAlgebra.isInjective_iff_isAFD_univ`):
* Relates nullity of `cantorProj sk hF` and `skMeasure sk F`.
* Extracts a positive-measure Borel subset `F ⊆ F₀` on which
  `σ : CantorSpace → ℕ → ℕ → ℂ` admits a finite-piece dimension/inclusion partition
  `FiberDimPartition`.
* Builds an increasing sequence of finite-dimensional $*$-subalgebras inside any
  positive-measure central corner `w = cantorProj sk hF` and proves
  `adjoin (⋃ n, towerAlg n) = cornerVonNeumannAlgebra N hw_mem hw_proj` via
  `compressOp_a0_mem_of_approx10` and `cornerVonNeumannAlgebra_le_of_a0_mem`.
* Proves `isAFD_of_isInjective_separable_typeZero` via Zorn central exhaustion
  (`isAFD_of_forall_corner_exists_central_isAFD`) and lifts to arbitrary universes via
  `isInjective_iff_isAFD_of_universeZero`.
-/

@[expose] public section

open scoped CompactlySupported ENNReal InnerProductSpace Topology
open Filter MeasureTheory TopologicalSpace

namespace VonNeumannAlgebra

section MeasureProjectionHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

lemma cantorProj_eq_zero_of_skMeasure_zero (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E) (hμ : skMeasure sk E = 0) :
    cantorProj sk hE = 0 := by
  refine ext_of_forall_inner_v0 sk fun m l ↦ ?_
  rw [inner_cantorProj_eq sk hE, zero_apply, inner_zero_left]
  rw [Measure.restrict_eq_zero.mpr hμ, integral_zero_measure]

omit [SeparableSpace H] in
private lemma cantorMeasure_toReal_eq_setIntegral_aux
    (z : ℕ → H →L[ℂ] H) (hz : ∀ n, IsStarProjection (z n))
    (hcomm : ∀ i j, z i * z j = z j * z i)
    {μ : Measure CantorSpace} [IsFiniteMeasure μ]
    (w : H) (hw : cantorMeasure z hz hcomm w ≪ μ)
    (E : Set CantorSpace) :
    (cantorMeasure z hz hcomm w E).toReal =
      ∫ x in E, cantorRealDensity z hz hcomm μ w x ∂μ := by
  have _ : IsFiniteMeasure (cantorMeasure z hz hcomm w) :=
    isFiniteMeasure_cantorMeasure z hz hcomm w
  have hint := setIntegral_toReal_rnDeriv_mul' hw (fun _ ↦ (1 : ℝ)) E
  simp only [mul_one, setIntegral_const, smul_eq_mul, measureReal_def] at hint
  exact hint.symm

lemma skMeasure_eq_zero_of_cantorProj_zero (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E) (hP0 : cantorProj sk hE = 0) :
    skMeasure sk E = 0 := by
  have _ : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have hcomp : ∀ n : ℕ,
      cantorMeasure sk.z sk.hz_proj sk.hz_comm (domWeightVec (H := H) n) E = 0 := by
    intro n
    have hac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (domWeightVec (H := H) n)
    have _ : IsFiniteMeasure (cantorMeasure sk.z sk.hz_proj sk.hz_comm (domWeightVec (H := H) n)) :=
      isFiniteMeasure_cantorMeasure _ _ _ _
    have hnsq : ‖cantorProj sk hE (domWeightVec (H := H) n)‖ ^ 2 = 0 := by
      rw [hP0, zero_apply, norm_zero, zero_pow two_ne_zero]
    rw [norm_sq_cantorProj sk hE] at hnsq
    rw [skMeasure_def] at hnsq
    have hto := cantorMeasure_toReal_eq_setIntegral_aux sk.z sk.hz_proj sk.hz_comm
      (domWeightVec (H := H) n) hac E
    rw [hnsq] at hto
    exact ((ENNReal.toReal_eq_zero_iff _).mp hto).resolve_right (measure_ne_top _ E)
  rw [skMeasure_def, domMeasure_def]
  rw [Measure.sum_apply _ hE]
  simp [hcomp]

lemma skMeasure_pos_of_cantorProj_ne_zero (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E) (hne : cantorProj sk hE ≠ 0) :
    0 < skMeasure sk E :=
  pos_iff_ne_zero.mpr fun h0 ↦ hne (cantorProj_eq_zero_of_skMeasure_zero sk hE h0)

lemma sum_cantorProj_finset (sk : CountableSkeleton H N) {ι : Type*}
    (s : Finset ι) {A : ι → Set CantorSpace} (hA : ∀ i, MeasurableSet (A i))
    (hdisj : (s : Set ι).PairwiseDisjoint A) :
    (∑ i ∈ s, cantorProj sk (hA i)) =
      cantorProj sk (Finset.measurableSet_biUnion s fun i _ ↦ hA i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      symm
      rw [cantorProj_congr sk _ MeasurableSet.empty (by simp), cantorProj_empty]
  | @insert a s has ih =>
      have hdisj_s : (s : Set ι).PairwiseDisjoint A :=
        hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
      have hdisj_a : Disjoint (A a) (⋃ i ∈ s, A i) := by
        rw [Set.disjoint_iUnion₂_right]
        intro i hi
        exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ has (h ▸ hi))
      rw [Finset.sum_insert has, ih hdisj_s,
        ← cantorProj_union_disjoint sk (hA a)
          (Finset.measurableSet_biUnion s fun i _ ↦ hA i) hdisj_a]
      refine cantorProj_congr sk _ _ ?_
      ext x; simp

end MeasureProjectionHelpers

section GluedUnionHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

private lemma sum_gluedMatUnit_finset (sk : CountableSkeleton H N) {ι : Type*}
    (s : Finset ι) {A : ι → Set CantorSpace} (hA : ∀ i, MeasurableSet (A i))
    (hdisj : (s : Set ι).PairwiseDisjoint A)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hmem : ∀ i, ∀ x ∈ A i, IsFiberAFDTowerMatrix sk x (σ x))
    (hmemU : ∀ x ∈ ⋃ i ∈ s, A i, IsFiberAFDTowerMatrix sk x (σ x))
    (n r i j : ℕ) :
    (∑ t ∈ s, gluedMatUnit sk (hA t) hσ (hmem t) n r i j) =
      gluedMatUnit sk (Finset.measurableSet_biUnion s fun t _ ↦ hA t) hσ hmemU n r i j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      symm
      rw [gluedMatUnit_congr sk _ MeasurableSet.empty (by simp) hσ _
        (fun _ hx ↦ absurd hx (by simp)), gluedMatUnit_empty]
  | @insert a s has ih =>
      have hdisj_s : (s : Set ι).PairwiseDisjoint A :=
        hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
      have hdisj_a : Disjoint (A a) (⋃ t ∈ s, A t) := by
        rw [Set.disjoint_iUnion₂_right]
        intro t ht
        exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem ht)) (fun h ↦ has (h ▸ ht))
      have hmemU_s : ∀ x ∈ ⋃ t ∈ s, A t, IsFiberAFDTowerMatrix sk x (σ x) :=
        fun x hx ↦ by
          obtain ⟨t, _, hxt⟩ := Set.mem_iUnion₂.mp hx
          exact hmem t x hxt
      have hU_eq : (⋃ t ∈ insert a s, A t) = A a ∪ ⋃ t ∈ s, A t := by
        ext x; simp
      have hmemU_u : ∀ x ∈ A a ∪ ⋃ t ∈ s, A t, IsFiberAFDTowerMatrix sk x (σ x) :=
        fun x hx ↦ hmemU x (hU_eq ▸ hx)
      rw [Finset.sum_insert has, ih hdisj_s hmemU_s,
        ← gluedMatUnit_union_disjoint sk (hA a)
          (Finset.measurableSet_biUnion s fun t _ ↦ hA t) hdisj_a hσ hmemU_u]
      exact gluedMatUnit_congr sk _ _ hU_eq.symm hσ _ _ n r i j

end GluedUnionHelpers

section FiberDimPartition

/-- Finite block-dimension code at a single tower stage. -/
private abbrev DimCode := Σ R : ℕ, Fin R → ℕ

/-- Combinatorial inclusion matrix between two tower stage dimension codes. -/
private abbrev InclCode (c₁ c₂ : DimCode) :=
  ∀ (r : Fin c₁.1), Fin (c₁.2 r) → Fin (c₁.2 r) →
    ∀ (s : Fin c₂.1), Fin (c₂.2 s) → Fin (c₂.2 s) → Bool

/-- One-step combinatorial tower transition code. -/
private abbrev StepCode := Σ p : DimCode × DimCode, InclCode p.1 p.2

private instance : Inhabited StepCode :=
  ⟨⟨(⟨0, Fin.elim0⟩, ⟨0, Fin.elim0⟩), fun r ↦ r.elim0⟩⟩

private lemma countable_stepCode : Countable StepCode := by
  dsimp only [StepCode, InclCode, DimCode]
  infer_instance

/-- Borel partition of a positive-measure set `F` into uniform combinatorial step codes. -/
private structure FiberDimPartition (σ : CantorSpace → ℕ → ℕ → ℂ) where
  /-- Measurable support set of the partition. -/
  F : Set CantorSpace
  hF : MeasurableSet F
  /-- Number of pieces at each tower stage `n`. -/
  M : ℕ → ℕ
  hM_pos : ∀ n, 0 < M n
  /-- Step code assigned to piece `j` at stage `n`. -/
  code : (n : ℕ) → Fin (M n) → StepCode
  /-- Measurable partition piece `j` at stage `n`. -/
  piece : (n : ℕ) → Fin (M n) → Set CantorSpace
  hpiece_meas : ∀ n j, MeasurableSet (piece n j)
  hpiece_disj : ∀ n, Set.PairwiseDisjoint (Set.univ : Set (Fin (M n))) (piece n)
  hF_sub : ∀ n, F ⊆ ⋃ j : Fin (M n), piece n j
  hpiece_spec : ∀ n j x, x ∈ F → x ∈ piece n j →
    σ x 0 (codeR n) = ((code n j).1.1.1 : ℂ) ∧
    (∀ r : Fin (code n j).1.1.1, σ x 0 (codeD n r.val) = ((code n j).1.1.2 r : ℂ)) ∧
    σ x 0 (codeR (n + 1)) = ((code n j).1.2.1 : ℂ) ∧
    (∀ s : Fin (code n j).1.2.1, σ x 0 (codeD (n + 1) s.val) = ((code n j).1.2.2 s : ℂ)) ∧
    (∀ (r : Fin (code n j).1.1.1) (a b : Fin ((code n j).1.1.2 r))
       (s : Fin (code n j).1.2.1) (u v : Fin ((code n j).1.2.2 s)),
      σ x 0 (codeIncl n r.val a.val b.val s.val u.val v.val) =
        if (code n j).2 r a b s u v then 1 else 0)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

private lemma measurableSet_stepSet (σ : CantorSpace → ℕ → ℕ → ℂ) (hσ : Measurable σ)
    (n : ℕ) (c : StepCode) :
    MeasurableSet {x : CantorSpace |
      σ x 0 (codeR n) = (c.1.1.1 : ℂ) ∧
      (∀ r : Fin c.1.1.1, σ x 0 (codeD n r.val) = (c.1.1.2 r : ℂ)) ∧
      σ x 0 (codeR (n + 1)) = (c.1.2.1 : ℂ) ∧
      (∀ s : Fin c.1.2.1, σ x 0 (codeD (n + 1) s.val) = (c.1.2.2 s : ℂ)) ∧
      (∀ (r : Fin c.1.1.1) (a b : Fin (c.1.1.2 r))
         (s : Fin c.1.2.1) (u v : Fin (c.1.2.2 s)),
        σ x 0 (codeIncl n r.val a.val b.val s.val u.val v.val) =
            if c.2 r a b s u v then 1 else 0)} := by
  have heval : ∀ col : ℕ, Measurable (fun x : CantorSpace ↦ σ x 0 col) := fun col ↦
    (measurable_pi_apply col).comp ((measurable_pi_apply 0).comp hσ)
  have h1 : MeasurableSet {x : CantorSpace | σ x 0 (codeR n) = (c.1.1.1 : ℂ)} :=
    (heval (codeR n)) (measurableSet_singleton _)
  have h2 : MeasurableSet {x : CantorSpace |
      ∀ r : Fin c.1.1.1, σ x 0 (codeD n r.val) = (c.1.1.2 r : ℂ)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun r ↦ (heval (codeD n r.val)) (measurableSet_singleton _)
  have h3 : MeasurableSet {x : CantorSpace | σ x 0 (codeR (n + 1)) = (c.1.2.1 : ℂ)} :=
    (heval (codeR (n + 1))) (measurableSet_singleton _)
  have h4 : MeasurableSet {x : CantorSpace |
      ∀ s : Fin c.1.2.1, σ x 0 (codeD (n + 1) s.val) = (c.1.2.2 s : ℂ)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun s ↦ (heval (codeD (n + 1) s.val)) (measurableSet_singleton _)
  have h5 : MeasurableSet {x : CantorSpace |
      ∀ (r : Fin c.1.1.1) (a b : Fin (c.1.1.2 r))
        (s : Fin c.1.2.1) (u v : Fin (c.1.2.2 s)),
        σ x 0 (codeIncl n r.val a.val b.val s.val u.val v.val) =
            if c.2 r a b s u v then 1 else 0} := by
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun a ↦
      MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun s ↦
      MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦
        (heval (codeIncl n r.val a.val b.val s.val u.val v.val)) (measurableSet_singleton _)
  simpa only [Set.ofPred_and] using h1.inter (h2.inter (h3.inter (h4.inter h5)))

private lemma exists_pos_measure_fiberDimPartition (sk : CountableSkeleton H N)
    {E₁ : Set CantorSpace} (hE₁ : MeasurableSet E₁) (hE₁_pos : 0 < skMeasure sk E₁)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ E₁, IsFiberAFDTowerMatrix sk x (σ x)) :
    ∃ P : FiberDimPartition σ, P.F ⊆ E₁ ∧ 0 < skMeasure sk P.F := by
  classical
  have _ : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
  have _ : Countable StepCode := countable_stepCode
  obtain ⟨enum, henum⟩ := exists_surjective_nat StepCode
  let stepSet : ℕ → ℕ → Set CantorSpace := fun n k ↦
    {x : CantorSpace |
      σ x 0 (codeR n) = ((enum k).1.1.1 : ℂ) ∧
      (∀ r : Fin (enum k).1.1.1, σ x 0 (codeD n r.val) = ((enum k).1.1.2 r : ℂ)) ∧
      σ x 0 (codeR (n + 1)) = ((enum k).1.2.1 : ℂ) ∧
      (∀ s : Fin (enum k).1.2.1, σ x 0 (codeD (n + 1) s.val) = ((enum k).1.2.2 s : ℂ)) ∧
      (∀ (r : Fin (enum k).1.1.1) (a b : Fin ((enum k).1.1.2 r))
         (s : Fin (enum k).1.2.1) (u v : Fin ((enum k).1.2.2 s)),
        σ x 0 (codeIncl n r.val a.val b.val s.val u.val v.val) =
          if (enum k).2 r a b s u v then 1 else 0)}
  have hstep_meas : ∀ n k, MeasurableSet (stepSet n k) :=
    fun n k ↦ measurableSet_stepSet σ hσ n (enum k)
  have hcover : ∀ n : ℕ, E₁ ⊆ ⋃ k : ℕ, stepSet n k := fun n x hxE ↦ by
    have hx := hσ_mem x hxE
    obtain ⟨R₁, _, hR₁⟩ := hx.1 n
    obtain ⟨R₂, _, hR₂⟩ := hx.1 (n + 1)
    have hd₁_ex : ∀ r : Fin R₁, ∃ d : ℕ, σ x 0 (codeD n r.val) = (d : ℂ) := fun r ↦ by
      obtain ⟨d, _, hd⟩ := hx.2.1 n r.val; exact ⟨d, hd⟩
    choose d₁ hd₁ using hd₁_ex
    have hd₂_ex : ∀ s : Fin R₂, ∃ d : ℕ, σ x 0 (codeD (n + 1) s.val) = (d : ℂ) :=
      fun s ↦ by obtain ⟨d, _, hd⟩ := hx.2.1 (n + 1) s.val; exact ⟨d, hd⟩
    choose d₂ hd₂ using hd₂_ex
    let incl : InclCode ⟨R₁, d₁⟩ ⟨R₂, d₂⟩ := fun r a b s u v ↦
      if σ x 0 (codeIncl n r.val a.val b.val s.val u.val v.val) = 1 then true else false
    let c : StepCode := ⟨(⟨R₁, d₁⟩, ⟨R₂, d₂⟩), incl⟩
    obtain ⟨k, hk⟩ := henum c
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    rw [Set.mem_ofPred_eq, hk]
    refine ⟨hR₁, hd₁, hR₂, hd₂, fun r a b s u v ↦ ?_⟩
    dsimp only [c, incl]
    rcases hx.2.2.1 n r.val a.val b.val s.val u.val v.val with hz | ho
    · simp [hz]
    · simp [ho]
  let part : ℕ → ℕ → Set CantorSpace := fun n k ↦
    (E₁ ∩ stepSet n k) \ ⋃ j ∈ Finset.range k, stepSet n j
  have hpart_meas : ∀ n k, MeasurableSet (part n k) := fun n k ↦
    (hE₁.inter (hstep_meas n k)).diff
      (MeasurableSet.biUnion (Finset.range k).countable_toSet fun j _ ↦ hstep_meas n j)
  have hpart_disj : ∀ n, Pairwise fun i j ↦ Disjoint (part n i) (part n j) :=
    fun n i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · refine Set.disjoint_left.mpr fun x hxi hxj ↦ hxj.2 ?_
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hlt, hxi.1.2⟩
    · refine Set.disjoint_right.mpr fun x hxj hxi ↦ hxi.2 ?_
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hlt, hxj.1.2⟩
  have hpart_union : ∀ n, ⋃ k : ℕ, part n k = E₁ := fun n ↦ by
    ext x
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, hx⟩; exact hx.1.1
    · intro hxE
      have hex : ∃ k : ℕ, x ∈ stepSet n k := Set.mem_iUnion.mp (hcover n hxE)
      refine Set.mem_iUnion.mpr ⟨Nat.find hex, ⟨⟨hxE, Nat.find_spec hex⟩, ?_⟩⟩
      simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
      intro j hj
      exact Nat.find_min hex hj
  let μ := skMeasure sk
  have hE₁_toReal_pos : 0 < (μ E₁).toReal :=
    ENNReal.toReal_pos hE₁_pos.ne' (measure_lt_top μ E₁).ne
  have htrunc : ∀ n : ℕ, ∃ M : ℕ, 0 < M ∧
      μ (E₁ \ ⋃ j ∈ Finset.range M, part n j) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2) * (μ E₁).toReal) := by
    intro n
    let S : ℕ → Set CantorSpace := fun K ↦ ⋃ j ∈ Finset.range (K + 1), part n j
    have hS_meas : ∀ K, MeasurableSet (S K) := fun K ↦
      MeasurableSet.biUnion (Finset.range (K + 1)).countable_toSet fun j _ ↦ hpart_meas n j
    have hS_mono : Monotone S := fun a b hab ↦ Set.iUnion₂_mono' fun j hj ↦
      ⟨j, Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.add_le_add_right hab 1)), Set.Subset.rfl⟩
    have hS_union : ⋃ K : ℕ, S K = E₁ := by
      rw [← hpart_union n]
      ext x
      simp only [Set.mem_iUnion, S, Finset.mem_range]
      constructor
      · rintro ⟨K, j, _, hx⟩; exact ⟨j, hx⟩
      · rintro ⟨j, hx⟩; exact ⟨j, j, Nat.lt_succ_self j, hx⟩
    have htend : Tendsto (fun K ↦ μ (S K)) atTop (𝓝 (μ E₁)) := by
      rw [← hS_union]
      exact MeasureTheory.tendsto_measure_iUnion_atTop hS_mono
    have htendR : Tendsto (fun K ↦ (μ E₁).toReal - (μ (S K)).toReal) atTop (𝓝 0) := by
      have h1 : Tendsto (fun K ↦ (μ (S K)).toReal) atTop (𝓝 (μ E₁).toReal) :=
        (ENNReal.continuousAt_toReal (measure_ne_top μ E₁)).tendsto.comp htend
      simpa only [sub_self] using (tendsto_const_nhds (x := (μ E₁).toReal)).sub h1
    have hpos_eps : 0 < (1 / 2 : ℝ) ^ (n + 2) * (μ E₁).toReal := by positivity
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htendR _ hpos_eps
    specialize hK K le_rfl
    refine ⟨K + 1, Nat.succ_pos K, ?_⟩
    have hSK_sub : S K ⊆ E₁ := by
      intro x hx
      rw [← hpart_union n]
      obtain ⟨j, _, hxj⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion.mpr ⟨j, hxj⟩
    have hdiff_eq : (μ (E₁ \ S K)).toReal = (μ E₁).toReal - (μ (S K)).toReal := by
      rw [measure_sdiff hSK_sub (hS_meas K).nullMeasurableSet (measure_ne_top μ _),
        ENNReal.toReal_sub_of_le (measure_mono hSK_sub) (measure_ne_top μ E₁)]
    have hbdR : (μ (E₁ \ S K)).toReal ≤ (1 / 2 : ℝ) ^ (n + 2) * (μ E₁).toReal := by
      rw [hdiff_eq]
      have hnorm :
          |(μ E₁).toReal - (μ (S K)).toReal| < (1 / 2 : ℝ) ^ (n + 2) * (μ E₁).toReal := by
        simpa [Real.dist_eq, sub_zero] using hK
      exact (le_abs_self _).trans hnorm.le
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)).mpr hbdR
  choose M hM_pos hM_bd using htrunc
  let F : Set CantorSpace := ⋂ n : ℕ, ⋃ j ∈ Finset.range (M n), part n j
  have hF_meas : MeasurableSet F := MeasurableSet.iInter fun n ↦
    MeasurableSet.biUnion (Finset.range (M n)).countable_toSet fun j _ ↦ hpart_meas n j
  have hF_sub_E₁ : F ⊆ E₁ := fun x hx ↦ by
    have h0 := Set.mem_iInter.mp hx 0
    obtain ⟨j, _, hxj⟩ := Set.mem_iUnion₂.mp h0
    exact hxj.1.1
  have hF_pos : 0 < μ F := by
    have hdiff_sub : E₁ \ F ⊆ ⋃ n : ℕ, E₁ \ ⋃ j ∈ Finset.range (M n), part n j := by
      intro x hx
      have hnot : ¬ ∀ n, x ∈ ⋃ j ∈ Finset.range (M n), part n j :=
        fun h ↦ hx.2 (Set.mem_iInter.mpr h)
      push Not at hnot
      obtain ⟨n, hn⟩ := hnot
      exact Set.mem_iUnion.mpr ⟨n, hx.1, hn⟩
    have hsum_le : μ (E₁ \ F) ≤
        ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2) * (μ E₁).toReal) :=
      (measure_mono hdiff_sub).trans
        ((measure_iUnion_le _).trans (tsum_le_tsum hM_bd))
    have htsum_eq : (∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2) * (μ E₁).toReal)) =
        ENNReal.ofReal ((1 / 2 : ℝ) * (μ E₁).toReal) := by
      have hsumm : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2) * (μ E₁).toReal) :=
        ((summable_geometric_two).comp_injective (fun a b h ↦ by omega)).mul_right _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsumm]
      congr 1
      have hpow : ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * (μ E₁).toReal =
          ((1 / 4 : ℝ) * (μ E₁).toReal) * (1 / 2 : ℝ) ^ n := fun n ↦ by ring
      simp_rw [hpow, tsum_mul_left, tsum_geometric_two]
      ring
    have hdiff_lt : μ (E₁ \ F) < μ E₁ := by
      refine hsum_le.trans_lt ?_
      rw [htsum_eq]
      conv_rhs => rw [← ENNReal.ofReal_toReal (measure_ne_top μ E₁)]
      rw [ENNReal.ofReal_lt_ofReal_iff hE₁_toReal_pos]
      linarith
    by_contra hF0
    have hFz : μ F = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hF0)
    have hEq : μ E₁ = μ (E₁ \ F) := by
      have h1 : μ E₁ = μ (E₁ \ F) + μ F := by
        rw [← measure_union disjoint_sdiff_self_left hF_meas,
          Set.sdiff_union_of_subset hF_sub_E₁]
      rw [hFz, add_zero] at h1
      exact h1
    exact hdiff_lt.ne hEq.symm
  refine ⟨{
    F := F
    hF := hF_meas
    M := M
    hM_pos := hM_pos
    code := fun n j ↦ enum j.val
    piece := fun n j ↦ part n j.val
    hpiece_meas := fun n j ↦ hpart_meas n j.val
    hpiece_disj := fun n a _ b _ hab ↦ hpart_disj n (Fin.val_ne_of_ne hab)
    hF_sub := fun n x hx ↦ by
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx n)
      exact Set.mem_iUnion.mpr ⟨⟨j, Finset.mem_range.mp hj⟩, hxj⟩
    hpiece_spec := fun n j x _ hxj ↦ hxj.1.2
  }, hF_sub_E₁, hF_pos⟩

end FiberDimPartition

section TowerAlgebraCorner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

/-- Finite path indexing partition pieces from stage `0` through stage `n`. -/
private abbrev PathIdx (M : ℕ → ℕ) (n : ℕ) := ∀ m : Fin (n + 1), Fin (M m.val)

private noncomputable def snocPath {M : ℕ → ℕ} {n : ℕ} (ω : PathIdx M n)
    (k : Fin (M (n + 1))) : PathIdx M (n + 1) :=
  fun m ↦
    if h : m.val < n + 1 then ω ⟨m.val, h⟩
    else Fin.cast (congrArg M (by have := m.isLt; omega)) k

private lemma snocPath_last {M : ℕ → ℕ} {n : ℕ} (ω : PathIdx M n) (k : Fin (M (n + 1))) :
    snocPath ω k ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = k := by
  dsimp only [snocPath]
  split_ifs with h
  · omega
  · rfl

private lemma snocPath_init {M : ℕ → ℕ} {n : ℕ} (ω : PathIdx M n) (k : Fin (M (n + 1)))
    (m : Fin (n + 1)) : snocPath ω k ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩ = ω m := by
  simp [snocPath, m.isLt]

private noncomputable def partSet {σ : CantorSpace → ℕ → ℕ → ℂ}
    (P : FiberDimPartition σ) (n : ℕ) (ω : PathIdx P.M n) : Set CantorSpace :=
  P.F ∩ ⋂ m : Fin (n + 1), P.piece m.val (ω m)

private lemma measurableSet_partSet {σ : CantorSpace → ℕ → ℕ → ℂ}
    (P : FiberDimPartition σ) (n : ℕ) (ω : PathIdx P.M n) :
    MeasurableSet (partSet P n ω) :=
  P.hF.inter (MeasurableSet.iInter fun m ↦ P.hpiece_meas m.val (ω m))

private lemma partSet_disjoint {σ : CantorSpace → ℕ → ℕ → ℂ}
    (P : FiberDimPartition σ) (n : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (PathIdx P.M n)) (partSet P n) := by
  intro ω₁ _ ω₂ _ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have hex : ∃ m : Fin (n + 1), ω₁ m ≠ ω₂ m := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨m, hm⟩ := hex
  have h1 := Set.mem_iInter.mp hx₁.2 m
  have h2 := Set.mem_iInter.mp hx₂.2 m
  exact (Set.disjoint_left.mp (P.hpiece_disj m.val trivial trivial hm) h1) h2

private lemma iUnion_partSet {σ : CantorSpace → ℕ → ℕ → ℂ}
    (P : FiberDimPartition σ) (n : ℕ) :
    (⋃ ω : PathIdx P.M n, partSet P n ω) = P.F := by
  ext x
  constructor
  · rintro ⟨_, ⟨ω, rfl⟩, hx⟩; exact hx.1
  · intro hxF
    have hex : ∀ m : Fin (n + 1), ∃ j : Fin (P.M m.val), x ∈ P.piece m.val j :=
      fun m ↦ Set.mem_iUnion.mp (P.hF_sub m.val hxF)
    choose ω hω using hex
    exact Set.mem_iUnion.mpr ⟨ω, hxF, Set.mem_iInter.mpr hω⟩

private lemma piece_fin_cast {σ : CantorSpace → ℕ → ℕ → ℂ} (P : FiberDimPartition σ)
    {a b : ℕ} (h : a = b) (k : Fin (P.M a)) :
    P.piece b (Fin.cast (congrArg P.M h) k) = P.piece a k := by
  subst h; rfl

private lemma partSet_succ_eq_iUnion {σ : CantorSpace → ℕ → ℕ → ℂ}
    (P : FiberDimPartition σ) (n : ℕ) (ω : PathIdx P.M n) :
    partSet P n ω = ⋃ k : Fin (P.M (n + 1)), partSet P (n + 1) (snocPath ω k) := by
  ext x
  constructor
  · rintro ⟨hxF, hxω⟩
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (P.hF_sub (n + 1) hxF)
    refine Set.mem_iUnion.mpr ⟨k, hxF, Set.mem_iInter.mpr fun m ↦ ?_⟩
    dsimp only [snocPath]
    split_ifs with h
    · exact Set.mem_iInter.mp hxω ⟨m.val, h⟩
    · have hm : m.val = n + 1 := by have := m.isLt; omega
      rw [piece_fin_cast P hm.symm k]
      exact hxk
  · rintro ⟨_, ⟨k, rfl⟩, hxF, hxsn⟩
    refine ⟨hxF, Set.mem_iInter.mpr fun m ↦ ?_⟩
    simpa [snocPath_init] using Set.mem_iInter.mp hxsn ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩

private lemma partSet_snoc_disjoint {σ : CantorSpace → ℕ → ℕ → ℂ}
    (P : FiberDimPartition σ) (n : ℕ) (ω : PathIdx P.M n) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin (P.M (n + 1))))
      (fun k ↦ partSet P (n + 1) (snocPath ω k)) := by
  intro k₁ _ k₂ _ hne
  refine partSet_disjoint P (n + 1) trivial trivial fun heq ↦ hne ?_
  have h1 := congrFun heq ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
  simpa [snocPath_last] using h1

private lemma partSet_R1 {σ : CantorSpace → ℕ → ℕ → ℂ} (P : FiberDimPartition σ)
    (n : ℕ) (ω : PathIdx P.M n) :
    ∀ x ∈ partSet P n ω,
      σ x 0 (codeR n) = ((P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).1.1.1 : ℂ) := fun x hx ↦
  (P.hpiece_spec n (ω ⟨n, Nat.lt_succ_self n⟩) x hx.1
    (Set.mem_iInter.mp hx.2 ⟨n, Nat.lt_succ_self n⟩)).1

private lemma partSet_d1 {σ : CantorSpace → ℕ → ℕ → ℂ} (P : FiberDimPartition σ)
    (n : ℕ) (ω : PathIdx P.M n) :
    ∀ x ∈ partSet P n ω, ∀ r : Fin (P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).1.1.1,
      σ x 0 (codeD n r.val) = ((P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).1.1.2 r : ℂ) :=
  fun x hx ↦
  (P.hpiece_spec n (ω ⟨n, Nat.lt_succ_self n⟩) x hx.1
    (Set.mem_iInter.mp hx.2 ⟨n, Nat.lt_succ_self n⟩)).2.1

private lemma partSet_snoc_spec {σ : CantorSpace → ℕ → ℕ → ℂ}
    (P : FiberDimPartition σ) (n : ℕ) (ω : PathIdx P.M n)
    (k : Fin (P.M (n + 1))) (x : CantorSpace)
    (hx : x ∈ partSet P (n + 1) (snocPath ω k)) :
    σ x 0 (codeR n) = ((P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).1.1.1 : ℂ) ∧
    (∀ r : Fin (P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).1.1.1,
      σ x 0 (codeD n r.val) = ((P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).1.1.2 r : ℂ)) ∧
    σ x 0 (codeR (n + 1)) = ((P.code (n + 1) k).1.1.1 : ℂ) ∧
    (∀ s : Fin (P.code (n + 1) k).1.1.1,
      σ x 0 (codeD (n + 1) s.val) = ((P.code (n + 1) k).1.1.2 s : ℂ)) ∧
    ((P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).1.2.1 = (P.code (n + 1) k).1.1.1) := by
  have hmem_n : x ∈ P.piece n (ω ⟨n, Nat.lt_succ_self n⟩) := by
    have h0 := Set.mem_iInter.mp hx.2 ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
    rwa [snocPath_init ω k ⟨n, Nat.lt_succ_self n⟩] at h0
  have hmem_s : x ∈ P.piece (n + 1) k := by
    have h0 := Set.mem_iInter.mp hx.2 ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    rwa [snocPath_last ω k] at h0
  have sp1 := P.hpiece_spec n (ω ⟨n, Nat.lt_succ_self n⟩) x hx.1 hmem_n
  have sp2 := P.hpiece_spec (n + 1) k x hx.1 hmem_s
  have hReq : (P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).1.2.1 = (P.code (n + 1) k).1.1.1 :=
    Nat.cast_injective (R := ℂ) (sp1.2.2.1.symm.trans sp2.1)
  exact ⟨sp1.1, sp1.2.1, sp2.1, sp2.2.1, hReq⟩

/-- Index type for glued tower matrix-unit generators at stage `n`. -/
private abbrev TowerGenIdx {σ : CantorSpace → ℕ → ℕ → ℂ}
    (P : FiberDimPartition σ) (n : ℕ) : Type :=
  (Fin n → Bool) ×
    (Σ (ω : PathIdx P.M n)
      (r : Fin (P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).1.1.1),
      Fin ((P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).1.1.2 r) ×
        Fin ((P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).1.1.2 r))

private noncomputable def towerGenOp (sk : CountableSkeleton H N)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (P : FiberDimPartition σ)
    (hP_mem : ∀ x ∈ P.F, IsFiberAFDTowerMatrix sk x (σ x))
    (w : H →L[ℂ] H) (n : ℕ) (g : TowerGenIdx P n) :
    cornerSubspace w →L[ℂ] cornerSubspace w :=
  compressOp w
    (cantorProj sk (isClopen_cantorCyl n g.1).isOpen.measurableSet *
      gluedMatUnit sk (measurableSet_partSet P n g.2.1) hσ
        (fun x hx ↦ hP_mem x hx.1) n g.2.2.1.val g.2.2.2.1.val g.2.2.2.2.val)

private lemma towerGenOp_mem_corner (sk : CountableSkeleton H N)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (P : FiberDimPartition σ) (hP_mem : ∀ x ∈ P.F, IsFiberAFDTowerMatrix sk x (σ x))
    {w : H →L[ℂ] H} (hw_mem : w ∈ N) (hw_proj : IsStarProjection w)
    (n : ℕ) (g : TowerGenIdx P n) :
    towerGenOp sk hσ P hP_mem w n g ∈ cornerVonNeumannAlgebra N hw_mem hw_proj := by
  refine compressOp_mem_cornerVonNeumannAlgebra hw_mem hw_proj ?_
  refine N.mul_mem (cantorProj_mem sk _) ?_
  exact gluedMatUnit_mem_N sk (measurableSet_partSet P n g.2.1) hσ (fun x hx ↦ hP_mem x hx.1)
    (partSet_R1 P n g.2.1) (partSet_d1 P n g.2.1) g.2.2.1 g.2.2.2.1 g.2.2.2.2

private lemma towerGenOp_star (sk : CountableSkeleton H N)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (P : FiberDimPartition σ) (hP_mem : ∀ x ∈ P.F, IsFiberAFDTowerMatrix sk x (σ x))
    {w : H →L[ℂ] H} (hw_proj : IsStarProjection w) (n : ℕ) (g : TowerGenIdx P n) :
    star (towerGenOp sk hσ P hP_mem w n g) =
      towerGenOp sk hσ P hP_mem w n ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.2, g.2.2.2.1⟩ := by
  dsimp only [towerGenOp]
  rw [← compressOp_star hw_proj, star_mul, gluedMatUnit_star, cantorProj_star]
  have hgl : gluedMatUnit sk (measurableSet_partSet P n g.2.1) hσ
      (fun x hx ↦ hP_mem x hx.1) n g.2.2.1.val g.2.2.2.2.val g.2.2.2.1.val ∈ N :=
    gluedMatUnit_mem_N sk (measurableSet_partSet P n g.2.1) hσ (fun x hx ↦ hP_mem x hx.1)
      (partSet_R1 P n g.2.1) (partSet_d1 P n g.2.1) g.2.2.1 g.2.2.2.2 g.2.2.2.1
  rw [cantorProj_comm_N sk (isClopen_cantorCyl n g.1).isOpen.measurableSet hgl]

private lemma towerGen_dim_eq {σ : CantorSpace → ℕ → ℕ → ℂ}
    {P : FiberDimPartition σ} {n : ℕ}
    {ω₁ ω₂ : PathIdx P.M n}
    {r₁ : Fin (P.code n (ω₁ ⟨n, Nat.lt_succ_self n⟩)).1.1.1}
    {r₂ : Fin (P.code n (ω₂ ⟨n, Nat.lt_succ_self n⟩)).1.1.1}
    (hω : ω₁ = ω₂) (hr : r₁.val = r₂.val) :
    (P.code n (ω₂ ⟨n, Nat.lt_succ_self n⟩)).1.1.2 r₂ =
      (P.code n (ω₁ ⟨n, Nat.lt_succ_self n⟩)).1.1.2 r₁ := by
  subst hω; cases Fin.ext hr; rfl

private lemma towerGenOp_mul (sk : CountableSkeleton H N)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (P : FiberDimPartition σ) (hP_mem : ∀ x ∈ P.F, IsFiberAFDTowerMatrix sk x (σ x))
    {w : H →L[ℂ] H} (hw_proj : IsStarProjection w)
    (hw_cent : ∀ a ∈ N, w * a = a * w)
    (n : ℕ) (g₁ g₂ : TowerGenIdx P n) :
    towerGenOp sk hσ P hP_mem w n g₁ * towerGenOp sk hσ P hP_mem w n g₂ =
      if h : g₁.1 = g₂.1 ∧ g₁.2.1 = g₂.2.1 ∧
          g₁.2.2.1.val = g₂.2.2.1.val ∧ g₁.2.2.2.2.val = g₂.2.2.2.1.val then
        towerGenOp sk hσ P hP_mem w n
          ⟨g₁.1, g₁.2.1, g₁.2.2.1, g₁.2.2.2.1,
            ⟨g₂.2.2.2.2.val, Nat.lt_of_lt_of_eq g₂.2.2.2.2.isLt
              (towerGen_dim_eq h.2.1 h.2.2.1)⟩⟩
      else 0 := by
  rcases g₁ with ⟨b₁, ω₁, r₁, i₁, j₁⟩
  rcases g₂ with ⟨b₂, ω₂, r₂, i₂, j₂⟩
  dsimp only [towerGenOp]
  have hgl₁ : gluedMatUnit sk (measurableSet_partSet P n ω₁) hσ
      (fun x hx ↦ hP_mem x hx.1) n r₁.val i₁.val j₁.val ∈ N :=
    gluedMatUnit_mem_N sk (measurableSet_partSet P n ω₁) hσ (fun x hx ↦ hP_mem x hx.1)
      (partSet_R1 P n ω₁) (partSet_d1 P n ω₁) r₁ i₁ j₁
  have hgl₂ : gluedMatUnit sk (measurableSet_partSet P n ω₂) hσ
      (fun x hx ↦ hP_mem x hx.1) n r₂.val i₂.val j₂.val ∈ N :=
    gluedMatUnit_mem_N sk (measurableSet_partSet P n ω₂) hσ (fun x hx ↦ hP_mem x hx.1)
      (partSet_R1 P n ω₂) (partSet_d1 P n ω₂) r₂ i₂ j₂
  have hprod₁ : cantorProj sk (isClopen_cantorCyl n b₁).isOpen.measurableSet *
      gluedMatUnit sk (measurableSet_partSet P n ω₁) hσ
        (fun x hx ↦ hP_mem x hx.1) n r₁.val i₁.val j₁.val ∈ N :=
    N.mul_mem (cantorProj_mem sk _) hgl₁
  rw [← compressOp_mul_of_comm hw_proj (hw_cent _ hprod₁)]
  have hcomm_c : gluedMatUnit sk (measurableSet_partSet P n ω₁) hσ
        (fun x hx ↦ hP_mem x hx.1) n r₁.val i₁.val j₁.val *
      cantorProj sk (isClopen_cantorCyl n b₂).isOpen.measurableSet =
      cantorProj sk (isClopen_cantorCyl n b₂).isOpen.measurableSet *
        gluedMatUnit sk (measurableSet_partSet P n ω₁) hσ
          (fun x hx ↦ hP_mem x hx.1) n r₁.val i₁.val j₁.val :=
    (cantorProj_comm_N sk (isClopen_cantorCyl n b₂).isOpen.measurableSet hgl₁).symm
  have hmul_eq :
      (cantorProj sk (isClopen_cantorCyl n b₁).isOpen.measurableSet *
        gluedMatUnit sk (measurableSet_partSet P n ω₁) hσ
          (fun x hx ↦ hP_mem x hx.1) n r₁.val i₁.val j₁.val) *
      (cantorProj sk (isClopen_cantorCyl n b₂).isOpen.measurableSet *
        gluedMatUnit sk (measurableSet_partSet P n ω₂) hσ
          (fun x hx ↦ hP_mem x hx.1) n r₂.val i₂.val j₂.val) =
      (cantorProj sk (isClopen_cantorCyl n b₁).isOpen.measurableSet *
        cantorProj sk (isClopen_cantorCyl n b₂).isOpen.measurableSet) *
      (gluedMatUnit sk (measurableSet_partSet P n ω₁) hσ
          (fun x hx ↦ hP_mem x hx.1) n r₁.val i₁.val j₁.val *
        gluedMatUnit sk (measurableSet_partSet P n ω₂) hσ
          (fun x hx ↦ hP_mem x hx.1) n r₂.val i₂.val j₂.val) := by
    calc _ = cantorProj sk (isClopen_cantorCyl n b₁).isOpen.measurableSet *
          (gluedMatUnit sk (measurableSet_partSet P n ω₁) hσ
            (fun x hx ↦ hP_mem x hx.1) n r₁.val i₁.val j₁.val *
          cantorProj sk (isClopen_cantorCyl n b₂).isOpen.measurableSet) *
          gluedMatUnit sk (measurableSet_partSet P n ω₂) hσ
            (fun x hx ↦ hP_mem x hx.1) n r₂.val i₂.val j₂.val := by
          simp only [mul_assoc]
      _ = _ := by rw [hcomm_c]; simp only [mul_assoc]
  rw [hmul_eq]
  by_cases hb : b₁ = b₂
  · subst hb
    have hb_proj : cantorProj sk (isClopen_cantorCyl n b₁).isOpen.measurableSet *
        cantorProj sk (isClopen_cantorCyl n b₁).isOpen.measurableSet =
        cantorProj sk (isClopen_cantorCyl n b₁).isOpen.measurableSet := by
      rw [cantorProj_mul, cantorProj_congr sk _ (isClopen_cantorCyl n b₁).isOpen.measurableSet
        (Set.inter_self _)]
    rw [hb_proj]
    by_cases hω : ω₁ = ω₂
    · subst hω
      have hmul_gl := gluedMatUnit_mul sk (measurableSet_partSet P n ω₁) hσ
        (fun x hx ↦ hP_mem x hx.1) (partSet_R1 P n ω₁)
        (partSet_d1 P n ω₁) r₁ r₂ i₁ j₁ i₂ j₂
      rw [hmul_gl]
      by_cases hij : r₁.val = r₂.val ∧ j₁.val = i₂.val
      · have hr : r₁ = r₂ := Fin.ext hij.1
        subst hr
        split_ifs with hc
        · rfl
        · exact absurd ⟨rfl, rfl, rfl, hij.2⟩ hc
      · have hgl0 :
            (if r₁.val = r₂.val ∧ j₁.val = i₂.val then
              gluedMatUnit sk (measurableSet_partSet P n ω₁) hσ
                (fun x hx ↦ hP_mem x hx.1) n r₁.val i₁.val j₂.val
            else 0) = 0 :=
          ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hij
        rw [hgl0, mul_zero, compressOp_zero]
        split_ifs with h2
        · exact absurd ⟨h2.2.2.1, h2.2.2.2⟩ hij
        · rfl
    · have hdisj : Disjoint (partSet P n ω₁) (partSet P n ω₂) :=
        partSet_disjoint P n trivial trivial hω
      have hself₁ := gluedMatUnit_mul_cantorProj_self sk (measurableSet_partSet P n ω₁) hσ
        (fun x hx ↦ hP_mem x hx.1) (partSet_R1 P n ω₁) (partSet_d1 P n ω₁) r₁ i₁ j₁
      have hzero :
          gluedMatUnit sk (measurableSet_partSet P n ω₁) hσ
              (fun x hx ↦ hP_mem x hx.1) n r₁.val i₁.val j₁.val *
            gluedMatUnit sk (measurableSet_partSet P n ω₂) hσ
              (fun x hx ↦ hP_mem x hx.1) n r₂.val i₂.val j₂.val = 0 := by
        rw [← hself₁, mul_assoc]
        rw [cantorProj_mul_gluedMatUnit_disjoint sk (measurableSet_partSet P n ω₂)
          (measurableSet_partSet P n ω₁) hdisj hσ (fun x hx ↦ hP_mem x hx.1)
          (partSet_R1 P n ω₂) (partSet_d1 P n ω₂) r₂ i₂ j₂, mul_zero]
      rw [hzero, mul_zero, compressOp_zero]
      split_ifs with hc
      · exact absurd hc.2.1 hω
      · rfl
  · have hdisj : Disjoint (cantorCyl n b₁) (cantorCyl n b₂) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      apply hb; ext i
      exact (hx1 i).symm.trans (hx2 i)
    have hz : cantorProj sk (isClopen_cantorCyl n b₁).isOpen.measurableSet *
        cantorProj sk (isClopen_cantorCyl n b₂).isOpen.measurableSet = 0 := by
      rw [cantorProj_mul, cantorProj_congr sk _ MeasurableSet.empty hdisj.inter_eq,
        cantorProj_empty]
    rw [hz, zero_mul, compressOp_zero]
    split_ifs with hc
    · exact absurd hc.1 hb
    · rfl

private lemma sum_cantorCyl_cantorProj (sk : CountableSkeleton H N) (n : ℕ) :
    (∑ b : Fin n → Bool, cantorProj sk (isClopen_cantorCyl n b).isOpen.measurableSet) = 1 := by
  have hdisj : (Set.univ : Set (Fin n → Bool)).PairwiseDisjoint
      (fun b ↦ cantorCyl n b) := by
    intro b₁ _ b₂ _ hne
    change Disjoint (cantorCyl n b₁) (cantorCyl n b₂)
    rw [Set.disjoint_left]
    intro x h1 h2
    apply hne; ext i; exact (h1 i).symm.trans (h2 i)
  have huniv : (⋃ b ∈ (Finset.univ : Finset (Fin n → Bool)), cantorCyl n b) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_univ, iff_true]
    exact ⟨fun i ↦ x i, trivial, fun _ ↦ rfl⟩
  rw [sum_cantorProj_finset sk Finset.univ (fun b ↦ (isClopen_cantorCyl n b).isOpen.measurableSet)
    (by simpa [Finset.coe_univ] using hdisj)]
  have huniv0 : (Set.univ : Set CantorSpace) = cantorCyl 0 Fin.elim0 :=
    (cantorCyl_zero Fin.elim0).symm
  rw [cantorProj_congr sk _ (isClopen_cantorCyl 0 Fin.elim0).isOpen.measurableSet
    (huniv.trans huniv0), cantorProj_cantorCyl, cylProj_zero]

private lemma cantorCyl_succ_eq_union (n : ℕ) (b : Fin n → Bool) :
    cantorCyl n b =
      cantorCyl (n + 1) (Fin.snoc b false) ∪ cantorCyl (n + 1) (Fin.snoc b true) := by
  ext x
  simp only [mem_cantorCyl, Set.mem_union]
  constructor
  · intro hx
    cases hxn : x n
    · left; intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [Fin.snoc_last] using hxn
      · simpa [Fin.snoc_castSucc] using hx j
    · right; intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [Fin.snoc_last] using hxn
      · simpa [Fin.snoc_castSucc] using hx j
  · rintro (hx | hx) i
    · simpa [Fin.snoc_castSucc] using hx (Fin.castSucc i)
    · simpa [Fin.snoc_castSucc] using hx (Fin.castSucc i)

private lemma cantorCyl_snoc_disjoint (n : ℕ) (b : Fin n → Bool) :
    Disjoint (cantorCyl (n + 1) (Fin.snoc b false)) (cantorCyl (n + 1) (Fin.snoc b true)) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  have hf := h1 (Fin.last n)
  have ht := h2 (Fin.last n)
  simp only [Fin.snoc_last] at hf ht
  exact Bool.false_ne_true (hf.symm.trans ht)

private lemma sum_towerGenOp_diag_eq_cyl (sk : CountableSkeleton H N)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (P : FiberDimPartition σ) (hP_mem : ∀ x ∈ P.F, IsFiberAFDTowerMatrix sk x (σ x))
    (w : H →L[ℂ] H) (n : ℕ) (b : Fin n → Bool) :
    (∑ ω : PathIdx P.M n,
      ∑ r : Fin (P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).1.1.1,
      ∑ i : Fin ((P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).1.1.2 r),
        towerGenOp sk hσ P hP_mem w n ⟨b, ω, r, i, i⟩) =
      compressOp w (cantorProj sk (isClopen_cantorCyl n b).isOpen.measurableSet *
        cantorProj sk P.hF) := by
  have hω_diag : ∀ ω : PathIdx P.M n,
      (∑ r : Fin (P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).1.1.1,
        ∑ i : Fin ((P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).1.1.2 r),
          gluedMatUnit sk (measurableSet_partSet P n ω) hσ (fun x hx ↦ hP_mem x hx.1)
            n r.val i.val i.val) =
        cantorProj sk (measurableSet_partSet P n ω) := fun ω ↦
    sum_diag_gluedMatUnit sk (measurableSet_partSet P n ω) hσ (fun x hx ↦ hP_mem x hx.1)
      (partSet_R1 P n ω) (partSet_d1 P n ω)
  have hsum_cant : (∑ ω : PathIdx P.M n, cantorProj sk (measurableSet_partSet P n ω)) =
      cantorProj sk P.hF := by
    rw [sum_cantorProj_finset sk Finset.univ (fun ω ↦ measurableSet_partSet P n ω)
      (by simpa [Finset.coe_univ] using partSet_disjoint P n)]
    refine cantorProj_congr sk _ P.hF ?_
    rw [← iUnion_partSet P n]
    ext x; simp
  have hstep :
      compressOp w (cantorProj sk (isClopen_cantorCyl n b).isOpen.measurableSet *
        cantorProj sk P.hF) =
      ∑ ω : PathIdx P.M n,
        ∑ r : Fin (P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).1.1.1,
        ∑ i : Fin ((P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).1.1.2 r),
          towerGenOp sk hσ P hP_mem w n ⟨b, ω, r, i, i⟩ := by
    rw [← hsum_cant, Finset.mul_sum, compressOp_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [← hω_diag ω, Finset.mul_sum, compressOp_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, compressOp_sum]
    rfl
  exact hstep.symm

private lemma sum_towerGenOp_diag_eq_one (sk : CountableSkeleton H N)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (P : FiberDimPartition σ) (hP_mem : ∀ x ∈ P.F, IsFiberAFDTowerMatrix sk x (σ x))
    {w : H →L[ℂ] H} (hw_proj : IsStarProjection w) (hw_le : w * cantorProj sk P.hF = w)
    (n : ℕ) :
    (∑ b : Fin n → Bool,
      ∑ ω : PathIdx P.M n,
      ∑ r : Fin (P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).1.1.1,
      ∑ i : Fin ((P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).1.1.2 r),
        towerGenOp sk hσ P hP_mem w n ⟨b, ω, r, i, i⟩) = 1 := by
  simp_rw [sum_towerGenOp_diag_eq_cyl]
  rw [← compressOp_sum, ← Finset.sum_mul, sum_cantorCyl_cantorProj, one_mul]
  have hinj : Function.Injective (liftCornerOp w) :=
    Function.LeftInverse.injective (compressOp_liftCornerOp w)
  apply hinj
  rw [liftCornerOp_compressOp hw_proj, liftCornerOp_one hw_proj, hw_le,
    hw_proj.isIdempotentElem.eq]

private lemma snocPath_last_code_dim {σ : CantorSpace → ℕ → ℕ → ℂ}
    (P : FiberDimPartition σ) {n : ℕ} (k k' : Fin (P.M (n + 1))) (hk : k' = k)
    (s : Fin (P.code (n + 1) k).1.1.1) (s' : Fin (P.code (n + 1) k').1.1.1)
    (hs : s'.val = s.val) :
    (P.code (n + 1) k).1.1.2 s = (P.code (n + 1) k').1.1.2 s' := by
  subst hk
  cases Fin.ext hs
  rfl

private lemma towerGenOp_mem_succ_span (sk : CountableSkeleton H N)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (P : FiberDimPartition σ) (hP_mem : ∀ x ∈ P.F, IsFiberAFDTowerMatrix sk x (σ x))
    (w : H →L[ℂ] H) (n : ℕ) (g : TowerGenIdx P n) :
    towerGenOp sk hσ P hP_mem w n g ∈
      Submodule.span ℂ (Set.range (towerGenOp sk hσ P hP_mem w (n + 1))) := by
  rcases g with ⟨b, ω, r, i, j⟩
  dsimp only [towerGenOp]
  have hcyl : cantorProj sk (isClopen_cantorCyl n b).isOpen.measurableSet =
      cantorProj sk (isClopen_cantorCyl (n + 1) (Fin.snoc b false)).isOpen.measurableSet +
        cantorProj sk (isClopen_cantorCyl (n + 1) (Fin.snoc b true)).isOpen.measurableSet := by
    rw [← cantorProj_union_disjoint sk _ _ (cantorCyl_snoc_disjoint n b)]
    exact cantorProj_congr sk _ _ (cantorCyl_succ_eq_union n b)
  have hpart :
      gluedMatUnit sk (measurableSet_partSet P n ω) hσ (fun x hx ↦ hP_mem x hx.1)
          n r.val i.val j.val =
        ∑ k : Fin (P.M (n + 1)),
          gluedMatUnit sk (measurableSet_partSet P (n + 1) (snocPath ω k)) hσ
            (fun x hx ↦ hP_mem x hx.1) n r.val i.val j.val := by
    rw [sum_gluedMatUnit_finset sk Finset.univ
      (fun k ↦ measurableSet_partSet P (n + 1) (snocPath ω k))
      (by simpa [Finset.coe_univ] using partSet_snoc_disjoint P n ω) hσ
      (fun k x hx ↦ hP_mem x hx.1)
      (fun x hx ↦ by
        obtain ⟨k, _, hxk⟩ := Set.mem_iUnion₂.mp hx
        exact hP_mem x hxk.1) n r.val i.val j.val]
    exact gluedMatUnit_congr sk _ _ (by
      rw [partSet_succ_eq_iUnion P n ω]; ext x; simp)
      hσ _ _ n r.val i.val j.val
  rw [hcyl, hpart, add_mul, Finset.mul_sum, Finset.mul_sum, compressOp_add,
    compressOp_sum, compressOp_sum]
  have hpiece : ∀ (b' : Fin (n + 1) → Bool) (k : Fin (P.M (n + 1))),
      compressOp w (cantorProj sk (isClopen_cantorCyl (n + 1) b').isOpen.measurableSet *
        gluedMatUnit sk (measurableSet_partSet P (n + 1) (snocPath ω k)) hσ
          (fun x hx ↦ hP_mem x hx.1) n r.val i.val j.val) ∈
        Submodule.span ℂ (Set.range (towerGenOp sk hσ P hP_mem w (n + 1))) := by
    intro b' k
    let Q' := partSet P (n + 1) (snocPath ω k)
    let hQ' := measurableSet_partSet P (n + 1) (snocPath ω k)
    by_cases hne : Q'.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hsp := partSet_snoc_spec P n ω k x₀ hx₀
      let c₁ := (P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).1.1
      let c_mid := (P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).1.2
      let c₂ := (P.code (n + 1) k).1.1
      have hR₁ : ∀ x ∈ Q', σ x 0 (codeR n) = (c₁.1 : ℂ) := fun x hx ↦
        (partSet_snoc_spec P n ω k x hx).1
      have hd₁ : ∀ x ∈ Q', ∀ r' : Fin c₁.1,
          σ x 0 (codeD n r'.val) = (c₁.2 r' : ℂ) := fun x hx ↦
        (partSet_snoc_spec P n ω k x hx).2.1
      have hR₂ : ∀ x ∈ Q', σ x 0 (codeR (n + 1)) = (c₂.1 : ℂ) := fun x hx ↦
        (partSet_snoc_spec P n ω k x hx).2.2.1
      have hd₂ : ∀ x ∈ Q', ∀ s : Fin c₂.1,
          σ x 0 (codeD (n + 1) s.val) = (c₂.2 s : ℂ) := fun x hx ↦
        (partSet_snoc_spec P n ω k x hx).2.2.2.1
      have hReq : c_mid.1 = c₂.1 := hsp.2.2.2.2
      have hd_mid : ∀ s : Fin c₂.1,
          c_mid.2 ⟨s.val, hReq.symm ▸ s.isLt⟩ = c₂.2 s := fun s ↦ by
        have hx₀_n : x₀ ∈ P.piece n (ω ⟨n, Nat.lt_succ_self n⟩) := by
          have h0 := Set.mem_iInter.mp hx₀.2 ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
          rwa [snocPath_init ω k ⟨n, Nat.lt_succ_self n⟩] at h0
        have hsp_n := P.hpiece_spec n (ω ⟨n, Nat.lt_succ_self n⟩) x₀ hx₀.1 hx₀_n
        have h1 := hsp_n.2.2.2.1 ⟨s.val, hReq.symm ▸ s.isLt⟩
        have h2 := hsp.2.2.2.1 s
        exact Nat.cast_injective (R := ℂ) (h1.symm.trans h2)
      let c_incl : (s : Fin c₂.1) → Fin (c₂.2 s) → Fin (c₂.2 s) → ℂ := fun s a b ↦
        if (P.code n (ω ⟨n, Nat.lt_succ_self n⟩)).2 r i j ⟨s.val, hReq.symm ▸ s.isLt⟩
            ⟨a.val, (hd_mid s).symm ▸ a.isLt⟩ ⟨b.val, (hd_mid s).symm ▸ b.isLt⟩ then
          1
        else 0
      have hc_star : ∀ s a b, star (c_incl s a b) = c_incl s a b := fun s a b ↦ by
        dsimp only [c_incl]; split_ifs <;> simp
      have hc_incl : ∀ x ∈ Q', ∀ (s : Fin c₂.1) (a b : Fin (c₂.2 s)),
          σ x 0 (codeIncl n r.val i.val j.val s.val a.val b.val) = c_incl s a b :=
              fun x hx s a b ↦ by
        have hx_n : x ∈ P.piece n (ω ⟨n, Nat.lt_succ_self n⟩) := by
          have h0 := Set.mem_iInter.mp hx.2 ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
          rwa [snocPath_init ω k ⟨n, Nat.lt_succ_self n⟩] at h0
        have hsp_n := P.hpiece_spec n (ω ⟨n, Nat.lt_succ_self n⟩) x hx.1 hx_n
        exact hsp_n.2.2.2.2 r i j ⟨s.val, hReq.symm ▸ s.isLt⟩
          ⟨a.val, (hd_mid s).symm ▸ a.isLt⟩ ⟨b.val, (hd_mid s).symm ▸ b.isLt⟩
      have hincl := gluedMatUnit_incl sk hQ' hσ (fun x hx ↦ hP_mem x hx.1)
        hR₁ hR₂ hd₁ hd₂ r i j c_incl hc_star hc_incl
      rw [hincl]
      simp only [Finset.mul_sum, mul_smul_comm, compressOp_sum, compressOp_smul]
      refine Submodule.sum_mem _ fun s _ ↦ Submodule.sum_mem _ fun a _ ↦
        Submodule.sum_mem _ fun b₀ _ ↦ Submodule.smul_mem _ _ ?_
      let s' : Fin (P.code (n + 1)
          (snocPath ω k ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)).1.1.1 :=
        ⟨s.val, by simp only [snocPath_last]; exact s.isLt⟩
      have hdim_eq := snocPath_last_code_dim P k
        (snocPath ω k ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) (snocPath_last ω k) s s' rfl
      refine Submodule.subset_span ⟨⟨b', snocPath ω k, s',
        ⟨a.val, Nat.lt_of_lt_of_eq a.isLt hdim_eq⟩,
        ⟨b₀.val, Nat.lt_of_lt_of_eq b₀.isLt hdim_eq⟩⟩, ?_⟩
      rfl
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hgz : gluedMatUnit sk hQ' hσ (fun x hx ↦ hP_mem x hx.1) n r.val i.val j.val = 0 := by
        rw [gluedMatUnit_congr sk hQ' MeasurableSet.empty hne hσ _
          (fun _ hx ↦ absurd hx (by simp)), gluedMatUnit_empty]
      rw [hgz, mul_zero, compressOp_zero]
      exact Submodule.zero_mem _
  exact Submodule.add_mem _
    (Submodule.sum_mem _ fun k _ ↦ hpiece (Fin.snoc b false) k)
    (Submodule.sum_mem _ fun k _ ↦ hpiece (Fin.snoc b true) k)

private noncomputable def towerSubalgebra (sk : CountableSkeleton H N)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (P : FiberDimPartition σ) (hP_mem : ∀ x ∈ P.F, IsFiberAFDTowerMatrix sk x (σ x))
    {w : H →L[ℂ] H} (hw_proj : IsStarProjection w)
    (hw_le : w * cantorProj sk P.hF = w) (hw_cent : ∀ a ∈ N, w * a = a * w)
    (n : ℕ) : StarSubalgebra ℂ (cornerSubspace w →L[ℂ] cornerSubspace w) :=
  let gen := towerGenOp sk hσ P hP_mem w n
  let S := Submodule.span ℂ (Set.range gen)
  { carrier := (S : Set _)
    one_mem' := by
      rw [← sum_towerGenOp_diag_eq_one sk hσ P hP_mem hw_proj hw_le n]
      exact Submodule.sum_mem _ fun b _ ↦ Submodule.sum_mem _ fun ω _ ↦
        Submodule.sum_mem _ fun r _ ↦ Submodule.sum_mem _ fun i _ ↦
          Submodule.subset_span ⟨⟨b, ω, r, i, i⟩, rfl⟩
    mul_mem' := fun {x y} hx hy ↦ by
      refine Submodule.span_induction (p := fun a _ ↦ a * y ∈ S) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨g₁, rfl⟩
        refine Submodule.span_induction (p := fun b _ ↦ gen g₁ * b ∈ S) ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨g₂, rfl⟩
          change towerGenOp sk hσ P hP_mem w n g₁ * towerGenOp sk hσ P hP_mem w n g₂ ∈ S
          rw [towerGenOp_mul sk hσ P hP_mem hw_proj hw_cent n g₁ g₂]
          split_ifs
          · exact Submodule.subset_span ⟨_, rfl⟩
          · exact Submodule.zero_mem _
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
        · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
      · rw [zero_mul]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
    add_mem' := fun hx hy ↦ Submodule.add_mem _ hx hy
    zero_mem' := Submodule.zero_mem _
    algebraMap_mem' := fun c ↦ by
      rw [Algebra.algebraMap_eq_smul_one,
        ← sum_towerGenOp_diag_eq_one sk hσ P hP_mem hw_proj hw_le n]
      exact Submodule.smul_mem _ c (Submodule.sum_mem _ fun b _ ↦ Submodule.sum_mem _ fun ω _ ↦
        Submodule.sum_mem _ fun r _ ↦ Submodule.sum_mem _ fun i _ ↦
          Submodule.subset_span ⟨⟨b, ω, r, i, i⟩, rfl⟩)
    star_mem' := fun {x} hx ↦ by
      refine Submodule.span_induction (p := fun a _ ↦ star a ∈ S) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨g, rfl⟩
        change star (towerGenOp sk hσ P hP_mem w n g) ∈ S
        rw [towerGenOp_star sk hσ P hP_mem hw_proj]
        exact Submodule.subset_span ⟨_, rfl⟩
      · rw [star_zero]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [star_add]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; rw [star_smul]; exact Submodule.smul_mem _ _ ha }

private lemma isAFD_corner_of_fiberDimPartition (sk : CountableSkeleton H N)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (P : FiberDimPartition σ) (hP_mem : ∀ x ∈ P.F, IsFiberAFDTowerMatrix sk x (σ x)) :
    (cornerVonNeumannAlgebra N (cantorProj_mem sk P.hF)
      (cantorProj_isStarProjection sk P.hF)).IsAFD := by
  classical
  let w := cantorProj sk P.hF
  have hw_mem : w ∈ N := cantorProj_mem sk P.hF
  have hw_proj : IsStarProjection w := cantorProj_isStarProjection sk P.hF
  have hw_le : w * cantorProj sk P.hF = w := hw_proj.isIdempotentElem.eq
  have hw_cent : ∀ a ∈ N, w * a = a * w := fun a ha ↦ cantorProj_comm_N sk P.hF ha
  let A := towerSubalgebra sk hσ P hP_mem hw_proj hw_le hw_cent
  refine ⟨A, ?_, ?_, ?_⟩
  · refine monotone_nat_of_le_succ fun n x hx ↦ ?_
    change x ∈ Submodule.span ℂ (Set.range (towerGenOp sk hσ P hP_mem w (n + 1)))
    refine Submodule.span_induction (p := fun y _ ↦
      y ∈ Submodule.span ℂ (Set.range (towerGenOp sk hσ P hP_mem w (n + 1)))) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨g, rfl⟩
      exact towerGenOp_mem_succ_span sk hσ P hP_mem w n g
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; exact Submodule.smul_mem _ c ha
  · intro n
    have _ : FiniteDimensional ℂ (Submodule.span ℂ
        (Set.range (towerGenOp sk hσ P hP_mem w n))) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    exact LinearEquiv.finiteDimensional
      (show Submodule.span ℂ (Set.range (towerGenOp sk hσ P hP_mem w n)) ≃ₗ[ℂ] A n from
        LinearEquiv.refl ℂ _)
  · refine le_antisymm ?_ ?_
    · refine adjoin_le_iff.mpr ?_
      intro x hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      refine Submodule.span_induction (p := fun y _ ↦
          y ∈ cornerVonNeumannAlgebra N hw_mem hw_proj) ?_ ?_ ?_ ?_ hn
      · rintro _ ⟨g, rfl⟩
        exact towerGenOp_mem_corner sk hσ P hP_mem hw_mem hw_proj n g
      · exact (cornerVonNeumannAlgebra N hw_mem hw_proj).zero_mem
      · intro a b _ _ ha hb; exact (cornerVonNeumannAlgebra N hw_mem hw_proj).add_mem ha hb
      · intro c a _ ha; exact (cornerVonNeumannAlgebra N hw_mem hw_proj).smul_mem ha c
    · let V := adjoin (⋃ n : ℕ, (A n : Set (cornerSubspace w →L[ℂ] cornerSubspace w)))
      have hcyl : ∀ (m : ℕ) (b : Fin m → Bool), compressOp w (cylProj sk.z m b) ∈ V := by
        intro m b
        rw [← cantorProj_cantorCyl sk m b]
        have hproj_eq :
            compressOp w (cantorProj sk (isClopen_cantorCyl m b).isOpen.measurableSet) =
              compressOp w (cantorProj sk (isClopen_cantorCyl m b).isOpen.measurableSet *
                cantorProj sk P.hF) := by
          have hinj : Function.Injective (liftCornerOp w) :=
            Function.LeftInverse.injective (compressOp_liftCornerOp w)
          apply hinj
          rw [liftCornerOp_compressOp hw_proj, liftCornerOp_compressOp hw_proj]
          have h1 := cantorProj_comm_N sk P.hF (cantorProj_mem sk
            (isClopen_cantorCyl m b).isOpen.measurableSet)
          calc w * cantorProj sk (isClopen_cantorCyl m b).isOpen.measurableSet * w
              = (w * cantorProj sk P.hF) *
                  cantorProj sk (isClopen_cantorCyl m b).isOpen.measurableSet * w := by rw [hw_le]
            _ = w * (cantorProj sk P.hF *
                  cantorProj sk (isClopen_cantorCyl m b).isOpen.measurableSet) * w := by
                  simp only [mul_assoc]
            _ = w * (cantorProj sk (isClopen_cantorCyl m b).isOpen.measurableSet *
                  cantorProj sk P.hF) * w := by rw [h1]
        rw [hproj_eq, ← sum_towerGenOp_diag_eq_cyl sk hσ P hP_mem w m b]
        refine V.sum_mem fun ω _ ↦ V.sum_mem fun r _ ↦ V.sum_mem fun i _ ↦ ?_
        exact subset_adjoin _ (Set.mem_iUnion.mpr
          ⟨m, Submodule.subset_span ⟨⟨b, ω, r, i, i⟩, rfl⟩⟩)
      have hcantor : ∀ {B : Set CantorSpace} (hB : MeasurableSet B),
          compressOp w (cantorProj sk hB) ∈ V :=
        fun hB ↦ cantorProj_mem_of_cylProj_mem sk V hcyl hB
      refine cornerVonNeumannAlgebra_le_of_a0_mem sk hw_mem hw_proj V fun k ↦ ?_
      refine compressOp_a0_mem_of_approx10 sk P.hF hσ hP_mem hw_proj hw_le V k ?_
      intro M res t
      dsimp only
      let e := cond10Enum t
      intro r i j
      let D := disj10Set sk P.F σ k M res t
      have hD : MeasurableSet D := measurableSet_disj10Set sk P.hF hσ k M res t
      let Dω : PathIdx P.M e.1 → Set CantorSpace := fun ω ↦ partSet P e.1 ω ∩ D
      have hDω_meas : ∀ ω, MeasurableSet (Dω ω) :=
        fun ω ↦ (measurableSet_partSet P e.1 ω).inter hD
      have hDω_disj : Set.PairwiseDisjoint (Set.univ : Set (PathIdx P.M e.1)) Dω := by
        intro ω₁ _ ω₂ _ hne
        exact (partSet_disjoint P e.1 trivial trivial hne).mono
          Set.inter_subset_left Set.inter_subset_left
      have hDω_union : (⋃ ω ∈ (Finset.univ : Finset (PathIdx P.M e.1)), Dω ω) = D := by
        ext x
        simp only [Set.mem_iUnion, Finset.mem_univ, Dω, Set.mem_inter_iff]
        constructor
        · rintro ⟨_, _, hx⟩; exact hx.2
        · intro hxD
          have hxF : x ∈ P.F := hxD.1.1
          rw [← iUnion_partSet P e.1] at hxF
          obtain ⟨ω, hxω⟩ := Set.mem_iUnion.mp hxF
          exact ⟨ω, trivial, hxω, hxD⟩
      have hsplit : gluedMatUnit sk hD hσ (fun x hx ↦ hP_mem x hx.1.1) e.1 r.val i.val j.val =
          ∑ ω : PathIdx P.M e.1,
            gluedMatUnit sk (hDω_meas ω) hσ (fun x hx ↦ hP_mem x hx.1.1) e.1 r.val i.val j.val := by
        symm
        rw [sum_gluedMatUnit_finset sk Finset.univ hDω_meas
          (by simpa [Finset.coe_univ] using hDω_disj) hσ
          (fun ω x hx ↦ hP_mem x hx.1.1)
          (fun x hx ↦ by
            rw [hDω_union] at hx
            exact hP_mem x hx.1.1) e.1 r.val i.val j.val]
        exact gluedMatUnit_congr sk _ hD hDω_union hσ _ _ e.1 r.val i.val j.val
      rw [hsplit, compressOp_sum]
      refine V.sum_mem fun ω _ ↦ ?_
      by_cases hne : (Dω ω).Nonempty
      · obtain ⟨x₀, hx₀ω, hx₀D⟩ := hne
        have he_R := hx₀D.1.2.1
        have he_d := hx₀D.1.2.2.1
        have hp_R := partSet_R1 P e.1 ω x₀ hx₀ω
        have hp_d := partSet_d1 P e.1 ω x₀ hx₀ω
        have hReq : (P.code e.1 (ω ⟨e.1, Nat.lt_succ_self e.1⟩)).1.1.1 = e.2.1.1 :=
          Nat.cast_injective (R := ℂ) (hp_R.symm.trans he_R)
        have hdeq : ∀ r' : Fin (P.code e.1 (ω ⟨e.1, Nat.lt_succ_self e.1⟩)).1.1.1,
            (P.code e.1 (ω ⟨e.1, Nat.lt_succ_self e.1⟩)).1.1.2 r' =
              e.2.1.2 ⟨r'.val, hReq ▸ r'.isLt⟩ := fun r' ↦
          Nat.cast_injective (R := ℂ) ((hp_d r').symm.trans (he_d ⟨r'.val, hReq ▸ r'.isLt⟩))
        let r' : Fin (P.code e.1 (ω ⟨e.1, Nat.lt_succ_self e.1⟩)).1.1.1 :=
          ⟨r.val, hReq.symm ▸ r.isLt⟩
        let i' : Fin ((P.code e.1 (ω ⟨e.1, Nat.lt_succ_self e.1⟩)).1.1.2 r') :=
          ⟨i.val, (hdeq r').symm ▸ i.isLt⟩
        let j' : Fin ((P.code e.1 (ω ⟨e.1, Nat.lt_succ_self e.1⟩)).1.1.2 r') :=
          ⟨j.val, (hdeq r').symm ▸ j.isLt⟩
        have hinter := cantorProj_mul_gluedMatUnit_inter sk (measurableSet_partSet P e.1 ω) hD hσ
          (fun x hx ↦ hP_mem x hx.1) (partSet_R1 P e.1 ω) (partSet_d1 P e.1 ω) r' i' j'
        have hinter' : gluedMatUnit sk (hDω_meas ω) hσ (fun x hx ↦ hP_mem x hx.1.1)
              e.1 r.val i.val j.val =
            cantorProj sk hD *
              gluedMatUnit sk (measurableSet_partSet P e.1 ω) hσ
                (fun x hx ↦ hP_mem x hx.1) e.1 r'.val i'.val j'.val := by
          rw [hinter]
        rw [hinter', compressOp_mul_of_comm hw_proj (cantorProj_comm_N sk hD hw_mem).symm]
        refine V.mul_mem (hcantor hD) ?_
        have hgl_eq :
            compressOp w (gluedMatUnit sk (measurableSet_partSet P e.1 ω) hσ
                (fun x hx ↦ hP_mem x hx.1) e.1 r'.val i'.val j'.val) =
              ∑ b : Fin e.1 → Bool,
                towerGenOp sk hσ P hP_mem w e.1 ⟨b, ω, r', i', j'⟩ := by
          have hsum :
              (∑ b : Fin e.1 → Bool,
                cantorProj sk (isClopen_cantorCyl e.1 b).isOpen.measurableSet *
                  gluedMatUnit sk (measurableSet_partSet P e.1 ω) hσ
                    (fun x hx ↦ hP_mem x hx.1) e.1 r'.val i'.val j'.val) =
                (∑ b : Fin e.1 → Bool,
                  cantorProj sk (isClopen_cantorCyl e.1 b).isOpen.measurableSet) *
                  gluedMatUnit sk (measurableSet_partSet P e.1 ω) hσ
                    (fun x hx ↦ hP_mem x hx.1) e.1 r'.val i'.val j'.val :=
            (Finset.sum_mul Finset.univ
              (fun b : Fin e.1 → Bool ↦
                cantorProj sk (isClopen_cantorCyl e.1 b).isOpen.measurableSet)
              (gluedMatUnit sk (measurableSet_partSet P e.1 ω) hσ
                (fun x hx ↦ hP_mem x hx.1) e.1 r'.val i'.val j'.val)).symm
          calc compressOp w (gluedMatUnit sk (measurableSet_partSet P e.1 ω) hσ
                (fun x hx ↦ hP_mem x hx.1) e.1 r'.val i'.val j'.val)
              = compressOp w ((∑ b : Fin e.1 → Bool,
                  cantorProj sk (isClopen_cantorCyl e.1 b).isOpen.measurableSet) *
                  gluedMatUnit sk (measurableSet_partSet P e.1 ω) hσ
                    (fun x hx ↦ hP_mem x hx.1) e.1 r'.val i'.val j'.val) := by
                  rw [sum_cantorCyl_cantorProj, one_mul]
            _ = ∑ b : Fin e.1 → Bool,
                  towerGenOp sk hσ P hP_mem w e.1 ⟨b, ω, r', i', j'⟩ := by
                  rw [← hsum, compressOp_sum]
                  rfl
        rw [hgl_eq]
        refine V.sum_mem fun b _ ↦ ?_
        exact subset_adjoin _ (Set.mem_iUnion.mpr ⟨e.1, Submodule.subset_span ⟨_, rfl⟩⟩)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have hgz : gluedMatUnit sk (hDω_meas ω) hσ (fun x hx ↦ hP_mem x hx.1.1)
            e.1 r.val i.val j.val = 0 := by
          rw [gluedMatUnit_congr sk (hDω_meas ω) MeasurableSet.empty hne hσ _
            (fun _ hx ↦ absurd hx (by simp)), gluedMatUnit_empty]
        rw [hgz, compressOp_zero]
        exact V.zero_mem

end TowerAlgebraCorner

section ConnesHaagerupProof

private lemma exists_central_isAFD_of_pos_skMeasure {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K]
    {N : VonNeumannAlgebra K} (sk : CountableSkeleton K N) (hN : N.IsInjective)
    (Ω : K) (hΩ_norm : ‖Ω‖ = 1) (hΩ_cyc : N.IsCyclicVector Ω)
    (hΩ_sep : N.IsSeparatingVector Ω)
    {F₀ : Set CantorSpace} (hF₀ : MeasurableSet F₀) (hF₀_pos : 0 < skMeasure sk F₀) :
    ∃ (F : Set CantorSpace) (hF : MeasurableSet F),
      F ⊆ F₀ ∧ 0 < skMeasure sk F ∧
      (cornerVonNeumannAlgebra N (cantorProj_mem sk hF)
        (cantorProj_isStarProjection sk hF)).IsAFD := by
  let μ := skMeasure sk
  have _ : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
  have hae_ex : ∀ᵐ x ∂μ, ∃ c : ℕ → ℕ → ℂ, IsFiberAFDTowerMatrix sk x c := by
    filter_upwards [ae_goodFiber sk,
      ae_isAFD_fiberAlg sk hN Ω hΩ_norm hΩ_cyc hΩ_sep,
      disintVec_ne_zero_of_isSeparating sk hΩ_sep] with x hgood hafd hne
    have _ : Nontrivial (fiberSubspace sk x) := ⟨⟨disintVec sk Ω x, 0, hne⟩⟩
    exact exists_isFiberAFDTowerMatrix sk hgood hafd
  let S_bad : Set CantorSpace := {x | ¬ ∃ c : ℕ → ℕ → ℂ, IsFiberAFDTowerMatrix sk x c}
  have hS_null : μ S_bad = 0 := ae_iff.mp hae_ex
  obtain ⟨U_null, hU_sub, hU_meas, hU_zero⟩ := exists_measurable_superset_of_null hS_null
  let E₀ : Set CantorSpace := F₀ \ U_null
  have hE₀_meas : MeasurableSet E₀ := hF₀.diff hU_meas
  have hE₀_sub : E₀ ⊆ F₀ := Set.sdiff_subset
  have hE₀_pos : 0 < μ E₀ := by
    have h1 : μ F₀ ≤ μ E₀ + μ U_null := by
      have hsub : F₀ ⊆ E₀ ∪ U_null := fun x hx ↦ by
        by_cases hxU : x ∈ U_null
        · exact Or.inr hxU
        · exact Or.inl ⟨hx, hxU⟩
      exact (measure_mono hsub).trans (measure_union_le E₀ U_null)
    rw [hU_zero, add_zero] at h1
    exact lt_of_lt_of_le hF₀_pos h1
  let B : Set (CantorSpace × (ℕ → ℕ → ℂ)) :=
    (E₀ ×ˢ Set.univ) ∩ {p | IsFiberAFDTowerMatrix sk p.1 p.2}
  have hB_meas : MeasurableSet B :=
    (hE₀_meas.prod MeasurableSet.univ).inter (measurableSet_isFiberAFDTowerMatrix sk)
  obtain ⟨E₁, σ, hE₁_meas, hσ_meas, hE₁_sub, hdiff0, hσ_mem⟩ :=
    measurable_selection_cantor_matrix μ hB_meas
  have hE₀_sub_fst : E₀ ⊆ Prod.fst '' B := fun x hxE₀ ↦ by
    have hx_not_bad : x ∉ S_bad := fun hbad ↦ hxE₀.2 (hU_sub hbad)
    obtain ⟨c, hc⟩ := not_not.mp hx_not_bad
    exact ⟨(x, c), ⟨⟨hxE₀, Set.mem_univ c⟩, hc⟩, rfl⟩
  have hE₁_sub_E₀ : E₁ ⊆ E₀ := fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := hE₁_sub hx
    exact hp.1.1
  have hE₁_pos : 0 < μ E₁ := by
    have hE₀_sub_tm : E₀ ⊆ toMeasurable μ (Prod.fst '' B) :=
      hE₀_sub_fst.trans (subset_toMeasurable μ _)
    have hsub : E₀ ⊆ E₁ ∪ (toMeasurable μ (Prod.fst '' B) \ E₁) := fun x hx ↦ by
      by_cases hx1 : x ∈ E₁
      · exact Or.inl hx1
      · exact Or.inr ⟨hE₀_sub_tm hx, hx1⟩
    have hle : μ E₀ ≤ μ E₁ + μ (toMeasurable μ (Prod.fst '' B) \ E₁) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [hdiff0, add_zero] at hle
    exact lt_of_lt_of_le hE₀_pos hle
  obtain ⟨P, hP_sub, hP_pos⟩ := exists_pos_measure_fiberDimPartition sk hE₁_meas hE₁_pos
    hσ_meas fun x hx ↦ (hσ_mem x hx).2
  have hP_mem : ∀ x ∈ P.F, IsFiberAFDTowerMatrix sk x (σ x) :=
    fun x hx ↦ (hσ_mem x (hP_sub hx)).2
  exact ⟨P.F, P.hF, (hP_sub.trans hE₁_sub_E₀).trans hE₀_sub, hP_pos,
    isAFD_corner_of_fiberDimPartition sk hσ_meas P hP_mem⟩

theorem isAFD_of_isInjective_separable_typeZero
    {H₀ : Type} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [SeparableSpace H₀] (M₀ : VonNeumannAlgebra H₀) (hM₀ : M₀.IsInjective) :
    M₀.IsAFD := by
  by_cases hsub : Subsingleton H₀
  · exact IsAFD.of_subsingleton M₀
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨K, _, _, _, _, N, e, Ω, hΩ_norm, hΩ_cyc, hΩ_sep⟩ :=
      exists_cyclic_separating_rep M₀
    have hN : N.IsInjective := PaperLib.VonNeumannAlgebra.IsInjective.of_starAlgEquiv hM₀ e
    refine IsAFD.of_starAlgEquiv ?_ e.symm
    let sk := mkCountableSkeleton N
    refine isAFD_of_forall_corner_exists_central_isAFD fun z hz_ne hz_cent ↦ ?_
    have hz_mem : z.val ∈ N := z.property
    have hz_proj : IsStarProjection z.val := isStarProjection_coe hz_cent.isStarProjection
    have hz_comm : ∀ a ∈ N, z.val * a = a * z.val := fun a ha ↦
      (congrArg Subtype.val (hz_cent.mul_comm ⟨a, ha⟩)).symm
    obtain ⟨F₀, hF₀, hz_eq⟩ := central_proj_eq_cantorProj sk z.val hz_mem hz_proj hz_comm
    have hcant_ne : cantorProj sk hF₀ ≠ 0 := by
      rw [← hz_eq]; exact fun h0 ↦ hz_ne (Subtype.ext h0)
    have hF₀_pos : 0 < skMeasure sk F₀ := skMeasure_pos_of_cantorProj_ne_zero sk hF₀ hcant_ne
    obtain ⟨F, hF, hF_sub, hF_pos, hcorner_afd⟩ :=
      exists_central_isAFD_of_pos_skMeasure sk hN Ω hΩ_norm hΩ_cyc hΩ_sep hF₀ hF₀_pos
    let w : N := ⟨cantorProj sk hF, cantorProj_mem sk hF⟩
    have hw_proj : IsStarProjection w :=
      ⟨Subtype.ext (cantorProj_isStarProjection sk hF).isIdempotentElem.eq,
       Subtype.ext (cantorProj_star sk hF)⟩
    have hw_cent : StarProjection.IsCentralStarProjection w :=
      ⟨hw_proj, fun a ↦ Subtype.ext (cantorProj_comm_N sk hF a.property).symm⟩
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have hcz : cantorProj sk hF = 0 := congrArg Subtype.val h0
      exact hF_pos.ne' (skMeasure_eq_zero_of_cantorProj_zero sk hF hcz)
    have hw_le : StarProjection.ProjLe w z := by
      change w * z = w
      refine Subtype.ext ?_
      change cantorProj sk hF * z.val = cantorProj sk hF
      rw [hz_eq, cantorProj_mul sk hF hF₀]
      exact cantorProj_congr sk (hF.inter hF₀) hF (Set.inter_eq_left.mpr hF_sub)
    exact ⟨w, hw_cent, hw_ne, hw_le, hcorner_afd⟩

theorem isInjective_iff_isAFD_univ.{u}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] (M : VonNeumannAlgebra H) :
    M.IsInjective ↔ M.IsAFD :=
  isInjective_iff_isAFD_of_universeZero isAFD_of_isInjective_separable_typeZero M

end ConnesHaagerupProof

end VonNeumannAlgebra
