/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.HypergraphRegularity.BorelKernelRemoval
import PaperLib.Combinatorics.HypergraphRegularity.LoebFubini
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Topology.Instances.Discrete

/-!
# Partite Hypergraph Simplex Removal Lemma

This module proves the partite `k`-uniform hypergraph removal lemma for arbitrary nonempty
`k`-uniform families (`LoebProduct.partite_hypergraph_removal_of_family`) and its specialization
to complete `k`-simplices (`LoebProduct.partite_hypergraph_removal`) via the Loeb ultraproduct
correspondence and the Borel kernel removal lemma on hierarchical Cantor towers
(`ProbabilityTheory.borel_kernel_removal`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace LoebProduct

section CantorPiSystem

/-- Cylinder set on `ℕ → Bool` fixing the first `n` coordinates to `b`. -/
private def bitCyl (n : ℕ) (b : Fin n → Bool) : Set (ℕ → Bool) :=
  {w | ∀ i : Fin n, w i.val = b i}

/-- The family of empty or prefix cylinder sets on `ℕ → Bool`. -/
private def bitCyl₀ : Set (Set (ℕ → Bool)) :=
  {s | s = ∅ ∨ ∃ n b, s = bitCyl n b}

private lemma measurableSet_bitCyl (n : ℕ) (b : Fin n → Bool) :
    MeasurableSet (bitCyl n b) := by
  have hEq : bitCyl n b = ⋂ i : Fin n, (fun w : ℕ → Bool ↦ w i.val) ⁻¹' {b i} := by
    ext w
    simp [bitCyl]
  rw [hEq]
  exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i.val (measurableSet_singleton (b i))

private lemma measurableSet_of_mem_bitCyl₀ {s : Set (ℕ → Bool)} (hs : s ∈ bitCyl₀) :
    MeasurableSet s := by
  rcases hs with rfl | ⟨n, b, rfl⟩
  · exact MeasurableSet.empty
  · exact measurableSet_bitCyl n b

private lemma univ_mem_bitCyl₀ : (Set.univ : Set (ℕ → Bool)) ∈ bitCyl₀ :=
  Or.inr ⟨0, Fin.elim0, by ext w; simp [bitCyl]⟩

private lemma isPiSystem_bitCyl₀ : IsPiSystem bitCyl₀ := by
  rintro _ (rfl | ⟨n₁, b₁, rfl⟩) _ (rfl | ⟨n₂, b₂, rfl⟩) hne
  · simp at hne
  · simp at hne
  · simp at hne
  · rcases hne with ⟨w₀, hw₁, hw₂⟩
    refine Or.inr ⟨max n₁ n₂, fun i ↦ w₀ i.val, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, bitCyl, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩ i
      rcases lt_max_iff.mp i.isLt with hi1 | hi2
      · rw [h1 ⟨i.val, hi1⟩, hw₁ ⟨i.val, hi1⟩]
      · rw [h2 ⟨i.val, hi2⟩, hw₂ ⟨i.val, hi2⟩]
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [h ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left n₁ n₂)⟩, hw₁ i]
      · rw [h ⟨i.val, lt_of_lt_of_le i.isLt (le_max_right n₁ n₂)⟩, hw₂ i]

private lemma generateFrom_bitCyl₀ :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) = MeasurableSpace.generateFrom bitCyl₀ := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ hs ↦ measurableSet_of_mem_bitCyl₀ hs)
  rw [MeasurableSpace.pi_eq_generateFrom_projections]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨k, t, _, rfl⟩
  have hSingle : ∀ b : Bool,
      MeasurableSet[MeasurableSpace.generateFrom bitCyl₀]
        ((fun w : ℕ → Bool ↦ w k) ⁻¹' {b}) := by
    intro b
    have hEq : (fun w : ℕ → Bool ↦ w k) ⁻¹' {b} =
        ⋃ c : {c : Fin (k + 1) → Bool // c ⟨k, Nat.lt_succ_self k⟩ = b}, bitCyl (k + 1) c.val := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, bitCyl, Set.mem_ofPred_eq]
      constructor
      · intro hwk
        exact ⟨⟨fun i ↦ w i.val, hwk⟩, fun _ ↦ rfl⟩
      · rintro ⟨c, hc⟩
        rw [hc ⟨k, Nat.lt_succ_self k⟩, c.property]
    rw [hEq]
    exact MeasurableSet.iUnion fun c ↦
      MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨k + 1, c.val, rfl⟩)
  have hUnion : (fun w : ℕ → Bool ↦ w k) ⁻¹' t =
      ⋃ b : {b : Bool // b ∈ t}, (fun w : ℕ → Bool ↦ w k) ⁻¹' {b.val} := by
    ext w
    simp
  rw [hUnion]
  exact MeasurableSet.iUnion fun b ↦ hSingle b.val

/-- Product boxes of prefix cylinders on `ι → (ℕ → Bool)`. -/
private def piBitCyl (ι : Type*) : Set (Set (ι → (ℕ → Bool))) :=
  {s | ∃ B : ι → Set (ℕ → Bool), (∀ i, B i ∈ bitCyl₀) ∧ s = Set.univ.pi B}

private lemma isPiSystem_piBitCyl (ι : Type*) : IsPiSystem (piBitCyl ι) := by
  rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ _
  refine ⟨fun i ↦ B₁ i ∩ B₂ i, fun i ↦ ?_, Set.pi_inter_distrib.symm⟩
  dsimp only
  by_cases hne : (B₁ i ∩ B₂ i).Nonempty
  · exact isPiSystem_bitCyl₀ _ (hB₁ i) _ (hB₂ i) hne
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Or.inl rfl

private lemma generateFrom_piBitCyl (ι : Type*) [Finite ι] :
    (MeasurableSpace.pi : MeasurableSpace (ι → (ℕ → Bool))) =
      MeasurableSpace.generateFrom (piBitCyl ι) := by
  classical
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨i, t, ht, rfl⟩
    rw [generateFrom_bitCyl₀] at ht
    induction ht with
    | basic s hs =>
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨fun j ↦ if j = i then s else Set.univ, fun j ↦ ?_, ?_⟩
      · dsimp only
        split_ifs
        · exact hs
        · exact univ_mem_bitCyl₀
      · ext x
        simp
    | empty =>
      exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom _)
    | compl s _ ih =>
      exact ih.compl
    | iUnion f _ ih =>
      rw [Set.preimage_iUnion]
      exact MeasurableSet.iUnion ih
  · rintro _ ⟨B, hB, rfl⟩
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_of_mem_bitCyl₀ (hB i)

end CantorPiSystem

section SeparableGenerators

private lemma iSup_eq_generateFrom_iUnion {Ω ι : Type*} (m : ι → MeasurableSpace Ω) :
    (⨆ i, m i) = MeasurableSpace.generateFrom (⋃ i, {s | MeasurableSet[m i] s}) := by
  refine le_antisymm ?_ ?_
  · exact iSup_le fun i s hs ↦
      MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨i, hs⟩)
  · refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
    rcases Set.mem_iUnion.mp hs with ⟨i, hi⟩
    exact le_iSup m i s hi

private lemma exists_countable_generators_of_measurableSet_iSup {Ω ι : Type*}
    (m : ι → MeasurableSpace Ω) {E : Set Ω} (hE : MeasurableSet[⨆ i, m i] E) :
    ∃ A : ι → ℕ → Set Ω,
      (∀ i n, MeasurableSet[m i] (A i n)) ∧
      MeasurableSet[MeasurableSpace.generateFrom (⋃ i, Set.range (A i))] E := by
  classical
  rw [iSup_eq_generateFrom_iUnion] at hE
  induction hE with
  | basic s hs =>
    rcases Set.mem_iUnion.mp hs with ⟨i₀, hi₀⟩
    refine ⟨fun i _ ↦ if i = i₀ then s else ∅, fun i _ ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · subst h; exact hi₀
      · exact @MeasurableSet.empty _ (m i)
    · refine MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨i₀, 0, ?_⟩)
      simp
  | empty =>
    exact ⟨fun _ _ ↦ ∅, fun i _ ↦ @MeasurableSet.empty _ (m i),
      @MeasurableSet.empty _ (MeasurableSpace.generateFrom _)⟩
  | compl s _ ih =>
    rcases ih with ⟨A, hAm, hAs⟩
    exact ⟨A, hAm, hAs.compl⟩
  | iUnion f _ ih =>
    choose A hAm hAf using ih
    let A' : ι → ℕ → Set Ω := fun i n ↦ A (Nat.unpair n).1 i (Nat.unpair n).2
    refine ⟨A', fun i n ↦ hAm (Nat.unpair n).1 i (Nat.unpair n).2, MeasurableSet.iUnion fun k ↦ ?_⟩
    have hSub : (⋃ i, Set.range (A k i)) ⊆ (⋃ i, Set.range (A' i)) := by
      rintro s hs
      rcases Set.mem_iUnion.mp hs with ⟨i, n, rfl⟩
      refine Set.mem_iUnion.mpr ⟨i, Nat.pair k n, ?_⟩
      simp [A', Nat.unpair_pair]
    exact MeasurableSpace.generateFrom_mono hSub _ (hAf k)

private lemma exists_countable_generators_of_measurable_real_iSup {Ω ι : Type*}
    (m : ι → MeasurableSpace Ω) {f : Ω → ℝ}
    (hf : @Measurable Ω ℝ (⨆ i, m i) _ f) :
    ∃ A : ι → ℕ → Set Ω,
      (∀ i n, MeasurableSet[m i] (A i n)) ∧
      @Measurable Ω ℝ (MeasurableSpace.generateFrom (⋃ i, Set.range (A i))) _ f := by
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  have hStep : ∀ k : ℕ, ∃ A : ι → ℕ → Set Ω,
      (∀ i n, MeasurableSet[m i] (A i n)) ∧
      MeasurableSet[MeasurableSpace.generateFrom (⋃ i, Set.range (A i))]
        (f ⁻¹' Set.Iio (q k : ℝ)) := fun k ↦
    exists_countable_generators_of_measurableSet_iSup m (hf measurableSet_Iio)
  choose A hAm hAf using hStep
  let A' : ι → ℕ → Set Ω := fun i n ↦ A (Nat.unpair n).1 i (Nat.unpair n).2
  refine ⟨A', fun i n ↦ hAm (Nat.unpair n).1 i (Nat.unpair n).2, ?_⟩
  have hBorel : (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom (⋃ a : ℚ, {Set.Iio (a : ℝ)}) := by
    rw [BorelSpace.measurable_eq (α := ℝ), Real.borel_eq_generateFrom_Iio_rat]
  intro s hs
  change MeasurableSet[(inferInstance : MeasurableSpace ℝ)] s at hs
  rw [hBorel] at hs
  refine MeasurableSpace.generateFrom_le (m := MeasurableSpace.map f
      (MeasurableSpace.generateFrom (⋃ i, Set.range (A' i)))) ?_ s hs
  rintro t ht
  rcases Set.mem_iUnion.mp ht with ⟨r, hr⟩
  rw [Set.mem_singleton_iff] at hr
  subst hr
  obtain ⟨k, rfl⟩ := hq r
  have hSub : (⋃ i, Set.range (A k i)) ⊆ (⋃ i, Set.range (A' i)) := by
    rintro u hu
    rcases Set.mem_iUnion.mp hu with ⟨i, n, rfl⟩
    refine Set.mem_iUnion.mpr ⟨i, Nat.pair k n, ?_⟩
    simp [A', Nat.unpair_pair]
  exact MeasurableSpace.generateFrom_mono hSub _ (hAf k)

/-- Encode a sequence of indicator sets as a Cantor-space-valued random variable. -/
private noncomputable def cantorEncode {Ω : Type*} (A : ℕ → Set Ω) (ω : Ω) : ℕ → Bool :=
  fun n ↦ @decide (ω ∈ A n) (Classical.propDecidable _)

private lemma measurable_cantorEncode {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet[mΩ] (A n)) :
    @Measurable Ω (ℕ → Bool) mΩ _ (cantorEncode A) := by
  classical
  refine @Measurable.of_eval Ω ℕ (fun _ ↦ Bool) mΩ _ _ fun n ↦ ?_
  intro t _
  have hEq : (fun ω ↦ cantorEncode A ω n) ⁻¹' t =
      (if true ∈ t then A n else ∅) ∪ (if false ∈ t then (A n)ᶜ else ∅) := by
    ext ω
    by_cases h : ω ∈ A n <;> simp [cantorEncode, h]
  rw [hEq]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact hA n
    · exact @MeasurableSet.empty _ mΩ
  · split_ifs
    · exact (hA n).compl
    · exact @MeasurableSet.empty _ mΩ

private lemma comap_cantorEncode_eq_generateFrom {Ω : Type*} (A : ℕ → Set Ω) :
    MeasurableSpace.comap (cantorEncode A) inferInstance =
      MeasurableSpace.generateFrom (Set.range A) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · exact (measurable_cantorEncode fun n ↦
      MeasurableSpace.measurableSet_generateFrom (Set.mem_range_self n)).comap_le
  · rintro _ ⟨n, rfl⟩
    refine ⟨(fun w : ℕ → Bool ↦ w n) ⁻¹' {true},
      measurable_pi_apply n (measurableSet_singleton true), ?_⟩
    ext ω
    simp [cantorEncode]

private lemma comap_pi_cantorEncode_eq_generateFrom {Ω ι : Type*} (A : ι → ℕ → Set Ω) :
    MeasurableSpace.comap (fun ω i ↦ cantorEncode (A i) ω) inferInstance =
      MeasurableSpace.generateFrom (⋃ i, Set.range (A i)) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · refine (@Measurable.of_eval Ω ι (fun _ ↦ ℕ → Bool)
      (MeasurableSpace.generateFrom (⋃ i, Set.range (A i))) _ _ fun i ↦ ?_).comap_le
    exact measurable_cantorEncode fun n ↦
      MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨i, n, rfl⟩)
  · rintro _ hs
    rcases Set.mem_iUnion.mp hs with ⟨i, n, rfl⟩
    refine ⟨((fun w : ℕ → Bool ↦ w n) ∘ (fun x : ι → (ℕ → Bool) ↦ x i)) ⁻¹' {true},
      (measurable_pi_apply n).comp (measurable_pi_apply i) (measurableSet_singleton true), ?_⟩
    ext ω
    simp [cantorEncode]

end SeparableGenerators

section DownwardTower

variable {m : ℕ} (V : ℕ → Fin m → Type) [∀ n t, Fintype (V n t)] [∀ n t, Nonempty (V n t)]

/-- Downward separable Cantor tower on the Loeb product space up to level `d₀`. -/
private lemma exists_downward_cantor_tower (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (d₀ : ℕ) (seed : Finset (Fin m) → ℕ → Set (FullSpace V 𝒰))
    (hseed : ∀ S n, MeasurableSet[subSigma V 𝒰 S] (seed S n)) :
    ∃ ξ : Finset (Fin m) → FullSpace V 𝒰 → (ℕ → Bool),
      (∀ S, @Measurable _ _ (subSigma V 𝒰 S) _ (ξ S)) ∧
      (∀ S n, MeasurableSet[MeasurableSpace.comap (ξ S) inferInstance] (seed S n)) ∧
      (∀ T, 1 ≤ T.card → T.card ≤ d₀ → ∀ (n : ℕ) (b : Fin n → Bool),
        @Measurable _ _
          (MeasurableSpace.comap (fun ω (S : StrictSub T) ↦ ξ S.val ω) inferInstance) _
          ((loebFullMeasure V 𝒰 h𝒰)[(ξ T ⁻¹' bitCyl n b).indicator (fun _ ↦ (1 : ℝ)) |
            ssubSigma V 𝒰 T])) := by
  classical
  let μ := loebFullMeasure V 𝒰 h𝒰
  -- Build a sequence of countable generating families `A` by descending cardinality from `d₀`.
  have hInd : ∀ r : ℕ, r ≤ d₀ →
      ∃ A : Finset (Fin m) → ℕ → Set (FullSpace V 𝒰),
        (∀ S n, MeasurableSet[subSigma V 𝒰 S] (A S n)) ∧
        (∀ S n, ∃ k, A S k = seed S n) ∧
        (∀ T, d₀ - r < T.card → T.card ≤ d₀ → ∀ (n : ℕ) (b : Fin n → Bool),
          @Measurable _ _
            (MeasurableSpace.comap (fun ω (S : StrictSub T) ↦ cantorEncode
                (A S.val) ω) inferInstance)
            _ (μ[(cantorEncode (A T) ⁻¹' bitCyl n b).indicator (fun _ ↦ (1 : ℝ)) |
              ssubSigma V 𝒰 T])) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨seed, hseed, fun S n ↦ ⟨n, rfl⟩, fun T hgt hle ↦ ?_⟩
      omega
    | succ r ih =>
      intro hr
      obtain ⟨A, hAm, hAseed, hAcond⟩ := ih (Nat.le_of_succ_le hr)
      let c : ℕ := d₀ - r
      have hc1 : 1 ≤ c := by omega
      -- Extract countable strict-subset generators for every `T` of card `c` and cylinder `(n, b)`.
      have hGen : ∀ (T : LevelIdx m c) (p : Σ n : ℕ, Fin n → Bool),
          ∃ G : StrictSub T.val → ℕ → Set (FullSpace V 𝒰),
            (∀ S k, MeasurableSet[subSigma V 𝒰 S.val] (G S k)) ∧
            @Measurable _ _ (MeasurableSpace.generateFrom (⋃ S, Set.range (G S))) _
              (μ[(cantorEncode (A T.val) ⁻¹' bitCyl p.1 p.2).indicator (fun _ ↦ (1 : ℝ)) |
                ssubSigma V 𝒰 T.val]) := by
        intro T p
        have hM : @Measurable _ _ (⨆ S : StrictSub T.val, subSigma V 𝒰 S.val) _
            (μ[(cantorEncode (A T.val) ⁻¹' bitCyl p.1 p.2).indicator (fun _ ↦ (1 : ℝ)) |
              ssubSigma V 𝒰 T.val]) := by
          rw [← ssubSigma_eq_iSup_strictSub V 𝒰 T.val]
          exact stronglyMeasurable_condExp.measurable
        exact exists_countable_generators_of_measurable_real_iSup
          (fun S : StrictSub T.val ↦ subSigma V 𝒰 S.val) hM
      choose G hGm hGmeas using hGen
      obtain ⟨enum, henum⟩ :=
        exists_surjective_nat (Option (LevelIdx m c × (Σ n : ℕ, Fin n → Bool)))
      -- Append the new generators to all sets `S` with `1 ≤ S.card < c`, leaving `card ≥ c` fixed.
      let A' : Finset (Fin m) → ℕ → Set (FullSpace V 𝒰) := fun S idx ↦
        if hS : 1 ≤ S.card ∧ S.card < c then
          match enum (Nat.unpair idx).1 with
          | none => A S (Nat.unpair idx).2
          | some (T, p) =>
            if hST : S ⊂ T.val then G T p ⟨S, hS.1, hST⟩ (Nat.unpair idx).2 else ∅
        else
          A S idx
      have hA'_eq_ge : ∀ T : Finset (Fin m), c ≤ T.card → A' T = A T := by
        intro T hTc
        funext idx
        have hnot : ¬ (1 ≤ T.card ∧ T.card < c) := by omega
        dsimp only [A']
        rw [dite_eq_right hnot]
      have hA'_sub : ∀ S n, ∃ k, A' S k = A S n := by
        intro S n
        by_cases hS : 1 ≤ S.card ∧ S.card < c
        · obtain ⟨a, ha⟩ := henum none
          refine ⟨Nat.pair a n, ?_⟩
          dsimp only [A']
          rw [dite_eq_left hS, Nat.unpair_pair, ha]
        · refine ⟨n, ?_⟩
          dsimp only [A']
          rw [dite_eq_right hS]
      refine ⟨A', ?_, ?_, ?_⟩
      · intro S idx
        dsimp only [A']
        split_ifs with hS
        · cases hE : enum (Nat.unpair idx).1 with
          | none => exact hAm S _
          | some Tp =>
            rcases Tp with ⟨T, p⟩
            dsimp only
            split_ifs with hST
            · exact hGm T p ⟨S, hS.1, hST⟩ _
            · exact @MeasurableSet.empty _ (subSigma V 𝒰 S)
        · exact hAm S idx
      · intro S n
        obtain ⟨k₁, hk₁⟩ := hAseed S n
        obtain ⟨k₂, hk₂⟩ := hA'_sub S k₁
        exact ⟨k₂, hk₂.trans hk₁⟩
      · intro T hgt hle n b
        have hTc : c ≤ T.card := by omega
        rw [hA'_eq_ge T hTc]
        by_cases hEq : T.card = c
        · let T' : LevelIdx m c := ⟨T, hEq⟩
          let p : Σ n : ℕ, Fin n → Bool := ⟨n, b⟩
          obtain ⟨a, ha⟩ := henum (some (T', p))
          have hSub : (⋃ S : StrictSub T, Set.range (G T' p S)) ⊆
              (⋃ S : StrictSub T, Set.range (A' S.val)) := by
            rintro s hs
            rcases Set.mem_iUnion.mp hs with ⟨S, k, rfl⟩
            have hScard : 1 ≤ S.val.card ∧ S.val.card < c :=
              ⟨S.property.1, hEq ▸ Finset.card_lt_card S.property.2⟩
            refine Set.mem_iUnion.mpr ⟨S, Nat.pair a k, ?_⟩
            dsimp only [A']
            rw [dite_eq_left hScard, Nat.unpair_pair, ha]
            dsimp only
            rw [dite_eq_left S.property.2]
          rw [comap_pi_cantorEncode_eq_generateFrom]
          exact (hGmeas T' p).mono (MeasurableSpace.generateFrom_mono hSub) le_rfl
        · have hgt' : d₀ - r < T.card := by omega
          have hPrev := hAcond T hgt' hle n b
          have hSub : (⋃ S : StrictSub T, Set.range (A S.val)) ⊆
              (⋃ S : StrictSub T, Set.range (A' S.val)) := by
            rintro s hs
            rcases Set.mem_iUnion.mp hs with ⟨S, k, rfl⟩
            obtain ⟨k', hk'⟩ := hA'_sub S.val k
            exact Set.mem_iUnion.mpr ⟨S, k', hk'⟩
          rw [comap_pi_cantorEncode_eq_generateFrom] at hPrev ⊢
          exact hPrev.mono (MeasurableSpace.generateFrom_mono hSub) le_rfl
  obtain ⟨A, hAm, hAseed, hAcond⟩ := hInd d₀ le_rfl
  refine ⟨fun S ↦ cantorEncode (A S), fun S ↦ measurable_cantorEncode (hAm S), fun S n ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hAseed S n
    rw [comap_cantorEncode_eq_generateFrom]
    exact MeasurableSpace.measurableSet_generateFrom ⟨k, hk⟩
  · intro T hT1 hTd n b
    exact hAcond T (by omega) hTd n b

/-- Joint-law identification: the pushforward of the Loeb measure along the downward Cantor tower
equals `towerMeasure` built from the regular conditional distributions `condDistrib`. -/
private lemma map_tower_eq_towerMeasure (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (d₀ : ℕ) (ξ : Finset (Fin m) → FullSpace V 𝒰 → (ℕ → Bool))
    (hξ_meas : ∀ S, @Measurable _ _ (subSigma V 𝒰 S) _ (ξ S))
    (hξ_cond : ∀ T, 1 ≤ T.card → T.card ≤ d₀ → ∀ (n : ℕ) (b : Fin n → Bool),
      @Measurable _ _
        (MeasurableSpace.comap (fun ω (S : StrictSub T) ↦ ξ S.val ω) inferInstance) _
        ((loebFullMeasure V 𝒰 h𝒰)[(ξ T ⁻¹' bitCyl n b).indicator (fun _ ↦ (1 : ℝ)) |
          ssubSigma V 𝒰 T])) :
    ∀ d ≤ d₀,
      (loebFullMeasure V 𝒰 h𝒰).map (fun ω (T : SubIdx m d) ↦ ξ T.val ω) =
        towerMeasure m
          (fun T ↦ ProbabilityTheory.condDistrib (ξ T)
            (fun ω (S : StrictSub T) ↦ ξ S.val ω) (loebFullMeasure V 𝒰 h𝒰)) d := by
  classical
  let μ := loebFullMeasure V 𝒰 h𝒰
  let ξStrict : ∀ T : Finset (Fin m), FullSpace V 𝒰 → (StrictSub T → (ℕ → Bool)) :=
    fun T ω S ↦ ξ S.val ω
  let ξTower : ∀ d : ℕ, FullSpace V 𝒰 → (SubIdx m d → (ℕ → Bool)) :=
    fun _ ω T ↦ ξ T.val ω
  let κ : ∀ T : Finset (Fin m), Kernel (StrictSub T → (ℕ → Bool)) (ℕ → Bool) :=
    fun T ↦ ProbabilityTheory.condDistrib (ξ T) (ξStrict T) μ
  have hξ_full : ∀ S, Measurable (ξ S) := fun S ↦
    (hξ_meas S).mono (subSigma_le_full V 𝒰 h𝒰 S) le_rfl
  have hξStrict_ssub : ∀ T, @Measurable _ _ (ssubSigma V 𝒰 T) _ (ξStrict T) := fun T ↦
    @Measurable.of_eval _ _ _ (ssubSigma V 𝒰 T) _ _ fun S ↦
      (hξ_meas S.val).mono (subSigma_le_ssubSigma V 𝒰 S.property.2) le_rfl
  have hξStrict_full : ∀ T, Measurable (ξStrict T) := fun T ↦
    (hξStrict_ssub T).mono (ssubSigma_le_full V 𝒰 h𝒰 T) le_rfl
  have hξTower_full : ∀ d, Measurable (ξTower d) := fun d ↦
    Measurable.of_eval fun T ↦ hξ_full T.val
  -- Bridge conditional expectation over `ssubSigma T` to `κ T` on every `U ∈ bitCyl₀`.
  have hBridge : ∀ (T : Finset (Fin m)), 1 ≤ T.card → T.card ≤ d₀ →
      ∀ U ∈ bitCyl₀,
        μ[(ξ T ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) | ssubSigma V 𝒰 T] =ᵐ[μ]
          fun ω ↦ (κ T (ξStrict T ω)).real U := by
    intro T hT1 hTd U hU
    rcases hU with rfl | ⟨n, b, rfl⟩
    · simp only [Set.preimage_empty, Set.indicator_empty, measureReal_empty]
      change μ[0 | ssubSigma V 𝒰 T] =ᵐ[μ] 0
      rw [condExp_zero]
    · let f : FullSpace V 𝒰 → ℝ := (ξ T ⁻¹' bitCyl n b).indicator (fun _ ↦ (1 : ℝ))
      let m₁ : MeasurableSpace (FullSpace V 𝒰) :=
        MeasurableSpace.comap (ξStrict T) inferInstance
      have hm12 : m₁ ≤ ssubSigma V 𝒰 T := (hξStrict_ssub T).comap_le
      have hm2 : ssubSigma V 𝒰 T ≤ instMeasurableSpaceSpace V 𝒰 Finset.univ :=
        ssubSigma_le_full V 𝒰 h𝒰 T
      have hce_m1 : @Measurable _ _ m₁ _ (μ[f | ssubSigma V 𝒰 T]) := hξ_cond T hT1 hTd n b
      have h1 : μ[μ[f | ssubSigma V 𝒰 T] | m₁] = μ[f | ssubSigma V 𝒰 T] :=
        condExp_of_stronglyMeasurable (hm12.trans hm2) hce_m1.stronglyMeasurable integrable_condExp
      have h2 : μ[μ[f | ssubSigma V 𝒰 T] | m₁] =ᵐ[μ] μ[f | m₁] :=
        condExp_condExp_of_le hm12 hm2
      have h3 : (fun ω ↦ (κ T (ξStrict T ω)).real (bitCyl n b)) =ᵐ[μ] μ[f | m₁] :=
        condDistrib_ae_eq_condExp (hξStrict_full T) (hξ_full T) (measurableSet_bitCyl n b)
      filter_upwards [h2, h3] with ω h2ω h3ω
      rw [← h1]
      exact h2ω.trans h3ω.symm
  intro d
  induction d with
  | zero =>
    intro _
    refine Measure.ext fun s hs ↦ ?_
    have hSub : Subsingleton (SubIdx m 0 → (ℕ → Bool)) := ⟨fun x y ↦ by
      ext T; exact False.elim (by have := T.property.1; have := T.property.2; omega)⟩
    rcases Set.subsingleton_of_subsingleton.eq_empty_or_singleton (s := s) with rfl | ⟨a, rfl⟩
    · simp
    · have hUniv : ({a} : Set (SubIdx m 0 → (ℕ → Bool))) = Set.univ := by
        ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim x a⟩
      rw [hUniv, Measure.map_apply (hξTower_full 0) MeasurableSet.univ, Set.preimage_univ,
        measure_univ, measure_univ]
  | succ d ih =>
    intro hd
    have hMapD : μ.map (ξTower d) = towerMeasure m κ d := ih (Nat.le_of_succ_le hd)
    have hProbMap : IsProbabilityMeasure (μ.map (ξTower (d + 1))) :=
      (Measure.isProbabilityMeasure_map_iff (hξTower_full (d + 1)).aemeasurable).mpr inferInstance
    refine ext_of_generate_finite (piBitCyl (SubIdx m (d + 1)))
      (generateFrom_piBitCyl (SubIdx m (d + 1))) (isPiSystem_piBitCyl (SubIdx m (d + 1))) ?_ ?_
    · rintro _ ⟨B, hB, rfl⟩
      let Blow : SubIdx m d → Set (ℕ → Bool) := fun T ↦
        B ⟨T.val, T.property.1, T.property.2.trans (Nat.le_succ d)⟩
      let Bhigh : LevelIdx m (d + 1) → Set (ℕ → Bool) := fun T ↦
        B ⟨T.val, by have := T.property; omega, le_of_eq T.property⟩
      let indLow : SubIdx m d → FullSpace V 𝒰 → ℝ := fun T ↦
        (ξ T.val ⁻¹' Blow T).indicator (fun _ ↦ (1 : ℝ))
      let indHigh : LevelIdx m (d + 1) → FullSpace V 𝒰 → ℝ := fun T ↦
        (ξ T.val ⁻¹' Bhigh T).indicator (fun _ ↦ (1 : ℝ))
      let kerHigh : LevelIdx m (d + 1) → FullSpace V 𝒰 → ℝ := fun T ω ↦
        (κ T.val (ξStrict T.val ω)).real (Bhigh T)
      -- Telescope level `d + 1` indicators into conditional kernel densities.
      have hTele : ∀ J : Finset (LevelIdx m (d + 1)),
          ∫ ω, (∏ T : SubIdx m d, indLow T ω) * (∏ T ∈ J, indHigh T ω) *
              (∏ T ∈ Finset.univ \ J, kerHigh T ω) ∂μ =
            ∫ ω, (∏ T : SubIdx m d, indLow T ω) *
              (∏ T : LevelIdx m (d + 1), kerHigh T ω) ∂μ := by
        intro J
        induction J using Finset.induction_on with
        | empty =>
          simp
        | insert T₀ J hT₀ ihJ =>
          let restHigh : Finset (LevelIdx m (d + 1)) := Finset.univ \ insert T₀ J
          let idxSet : Finset (SubIdx m d ⊕ LevelIdx m (d + 1)) :=
            Finset.univ.image Sum.inl ∪ (J ∪ restHigh).image Sum.inr
          let R : (SubIdx m d ⊕ LevelIdx m (d + 1)) → Finset (Fin m) :=
            Sum.elim (fun T ↦ T.val) (fun T ↦ T.val)
          let hFun : (SubIdx m d ⊕ LevelIdx m (d + 1)) → FullSpace V 𝒰 → ℝ :=
            Sum.elim indLow (fun T ↦ if T ∈ J then indHigh T else kerHigh T)
          have hnot : ∀ i ∈ idxSet, ¬ (T₀.val ⊆ R i) := by
            intro i hi
            rcases Finset.mem_union.mp hi with hiL | hiR
            · rcases Finset.mem_image.mp hiL with ⟨T, _, rfl⟩
              intro hSub
              dsimp only [R, Sum.elim_inl] at hSub
              have := Finset.card_le_card hSub
              have := T.property.2
              have := T₀.property
              omega
            · rcases Finset.mem_image.mp hiR with ⟨T, hT, rfl⟩
              intro hSub
              dsimp only [R, Sum.elim_inr] at hSub
              have hEqT : T₀ = T := Subtype.ext (Finset.eq_of_subset_of_card_le hSub
                (by rw [T.property, T₀.property]))
              subst hEqT
              rcases Finset.mem_union.mp hT with hInJ | hInRest
              · exact hT₀ hInJ
              · exact (Finset.mem_sdiff.mp hInRest).2 (Finset.mem_insert_self T₀ J)
          have hf_meas : @Measurable _ _ (subSigma V 𝒰 T₀.val) _ (indHigh T₀) :=
            (@measurable_const ℝ (FullSpace V 𝒰) _ (subSigma V 𝒰 T₀.val) 1).indicator
              ((hξ_meas T₀.val) (measurableSet_of_mem_bitCyl₀ (hB _)))
          have hf_bdd : ∃ C, ∀ ω, |indHigh T₀ ω| ≤ C := ⟨1, fun ω ↦ by
            by_cases h : ω ∈ ξ T₀.val ⁻¹' Bhigh T₀ <;> simp [indHigh, h]⟩
          have hh_meas : ∀ i ∈ idxSet, @Measurable _ _ (subSigma V 𝒰 (R i)) _ (hFun i) := by
            intro i _
            cases i with
            | inl T =>
              exact (@measurable_const ℝ (FullSpace V 𝒰) _ (subSigma V 𝒰 T.val) 1).indicator
                ((hξ_meas T.val) (measurableSet_of_mem_bitCyl₀ (hB _)))
            | inr T =>
              dsimp only [hFun, R, Sum.elim_inr]
              split_ifs
              · exact (@measurable_const ℝ (FullSpace V 𝒰) _ (subSigma V 𝒰 T.val) 1).indicator
                  ((hξ_meas T.val) (measurableSet_of_mem_bitCyl₀ (hB _)))
              · have hKmeas : Measurable (fun x : StrictSub T.val → (ℕ → Bool) ↦
                    (κ T.val x).real (Bhigh T)) :=
                  ((κ T.val).measurable_coe (measurableSet_of_mem_bitCyl₀ (hB _))).ennreal_toReal
                exact hKmeas.comp
                  ((hξStrict_ssub T.val).mono (ssubSigma_le_subSigma V 𝒰 h𝒰 T.val) le_rfl)
          have hh_bdd : ∀ i ∈ idxSet, ∃ C, ∀ ω, |hFun i ω| ≤ C := by
            intro i _
            refine ⟨1, fun ω ↦ ?_⟩
            cases i with
            | inl T =>
              by_cases h : ω ∈ ξ T.val ⁻¹' Blow T <;> simp [hFun, indLow, h]
            | inr T =>
              dsimp only [hFun, Sum.elim_inr]
              split_ifs
              · by_cases h : ω ∈ ξ T.val ⁻¹' Bhigh T <;> simp [indHigh, h]
              · rw [abs_of_nonneg measureReal_nonneg, measureReal_def]
                exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
          have hProdEq : ∀ ω, ∏ i ∈ idxSet, hFun i ω =
              (∏ T : SubIdx m d, indLow T ω) * (∏ T ∈ J, indHigh T ω) *
                (∏ T ∈ restHigh, kerHigh T ω) := by
            intro ω
            have hDisjLR : Disjoint
                (Finset.univ.image (Sum.inl : SubIdx m d → SubIdx m d ⊕ LevelIdx m (d + 1)))
                ((J ∪ restHigh).image
                  (Sum.inr : LevelIdx m (d + 1) → SubIdx m d ⊕ LevelIdx m (d + 1))) := by
              rw [Finset.disjoint_left]
              intro x hxL hxR
              rcases Finset.mem_image.mp hxL with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp hxR with ⟨_, _, hEq⟩
              cases hEq
            have hDisjJR : Disjoint J restHigh := by
              rw [Finset.disjoint_left]
              intro T hTJ hTR
              exact (Finset.mem_sdiff.mp hTR).2 (Finset.mem_insert_of_mem hTJ)
            rw [Finset.prod_union hDisjLR, Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
              Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h), Finset.prod_union hDisjJR,
              mul_assoc]
            congr 1
            congr 1
            · refine Finset.prod_congr rfl fun T hTJ ↦ by simp [hFun, hTJ]
            · refine Finset.prod_congr rfl fun T hTR ↦ ?_
              have hnotJ : T ∉ J := fun hJ ↦
                (Finset.mem_sdiff.mp hTR).2 (Finset.mem_insert_of_mem hJ)
              simp [hFun, hnotJ]
          have hLhsEq : ∀ ω, (∏ T : SubIdx m d, indLow T ω) *
              (∏ T ∈ insert T₀ J, indHigh T ω) * (∏ T ∈ restHigh, kerHigh T ω) =
              indHigh T₀ ω * ∏ i ∈ idxSet, hFun i ω := by
            intro ω
            rw [hProdEq ω, Finset.prod_insert hT₀]
            ring
          have hSdiff : Finset.univ \ J = insert T₀ restHigh := by
            ext T
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, restHigh,
              not_or]
            by_cases hEq : T = T₀
            · subst hEq; simp [hT₀]
            · simp [hEq]
          have hT₀NotRest : T₀ ∉ restHigh := by
            simp [restHigh]
          have hRhsEq : ∀ ω, (∏ T : SubIdx m d, indLow T ω) * (∏ T ∈ J, indHigh T ω) *
              (∏ T ∈ Finset.univ \ J, kerHigh T ω) =
              kerHigh T₀ ω * ∏ i ∈ idxSet, hFun i ω := by
            intro ω
            rw [hProdEq ω, hSdiff, Finset.prod_insert hT₀NotRest]
            ring
          have hStep := loeb_integral_mul_eq_condExp_mul V 𝒰 h𝒰 T₀.val idxSet R hnot
            hf_meas hf_bdd hh_meas hh_bdd
          have hBr := hBridge T₀.val (by have := T₀.property; omega) (by have := T₀.property; omega)
            (Bhigh T₀) (hB _)
          calc ∫ ω, (∏ T : SubIdx m d, indLow T ω) * (∏ T ∈ insert T₀ J, indHigh T ω) *
                  (∏ T ∈ restHigh, kerHigh T ω) ∂μ
              = ∫ ω, indHigh T₀ ω * ∏ i ∈ idxSet, hFun i ω ∂μ := by simp_rw [hLhsEq]
            _ = ∫ ω, μ[indHigh T₀ | ssubSigma V 𝒰 T₀.val] ω * ∏ i ∈ idxSet, hFun i ω ∂μ := hStep
            _ = ∫ ω, kerHigh T₀ ω * ∏ i ∈ idxSet, hFun i ω ∂μ := by
                refine integral_congr_ae ?_
                filter_upwards [hBr] with ω hω
                rw [hω]
            _ = ∫ ω, (∏ T : SubIdx m d, indLow T ω) * (∏ T ∈ J, indHigh T ω) *
                  (∏ T ∈ Finset.univ \ J, kerHigh T ω) ∂μ := by simp_rw [hRhsEq]
            _ = ∫ ω, (∏ T : SubIdx m d, indLow T ω) *
                  (∏ T : LevelIdx m (d + 1), kerHigh T ω) ∂μ := ihJ
      -- Relate the two sides of `hTele Finset.univ` to the two measures on `Set.univ.pi B`.
      have hPiMeas : MeasurableSet (Set.univ.pi B) :=
        MeasurableSet.univ_pi fun T ↦ measurableSet_of_mem_bitCyl₀ (hB T)
      have hIndEq : ∀ ω, (ξTower (d + 1) ⁻¹' Set.univ.pi B).indicator (fun _ ↦ (1 : ℝ)) ω =
          (∏ T : SubIdx m d, indLow T ω) * (∏ T : LevelIdx m (d + 1), indHigh T ω) := by
        intro ω
        by_cases hAll : ∀ T : SubIdx m (d + 1), ξ T.val ω ∈ B T
        · have hL : ω ∈ ξTower (d + 1) ⁻¹' Set.univ.pi B := fun T _ ↦ hAll T
          rw [Set.indicator_of_mem hL]
          have h1 : ∏ T : SubIdx m d, indLow T ω = 1 :=
            Finset.prod_eq_one fun T _ ↦ by
              have hMem : ω ∈ ξ T.val ⁻¹' Blow T :=
                  hAll ⟨T.val, T.property.1, T.property.2.trans (Nat.le_succ d)⟩
              exact Set.indicator_of_mem hMem _
          have h2 : ∏ T : LevelIdx m (d + 1), indHigh T ω = 1 :=
            Finset.prod_eq_one fun T _ ↦ by
              have hMem : ω ∈ ξ T.val ⁻¹' Bhigh T :=
                hAll ⟨T.val, by have := T.property; omega, le_of_eq T.property⟩
              exact Set.indicator_of_mem hMem _
          rw [h1, h2, mul_one]
        · have hL : ω ∉ ξTower (d + 1) ⁻¹' Set.univ.pi B := fun h ↦ hAll fun T ↦ h T trivial
          rw [Set.indicator_of_notMem hL]
          push Not at hAll
          rcases hAll with ⟨T, hT⟩
          by_cases hTd : T.val.card ≤ d
          · have hNot : ω ∉ ξ T.val ⁻¹' Blow ⟨T.val, T.property.1, hTd⟩ := hT
            have h1 : ∏ S : SubIdx m d, indLow S ω = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ (⟨T.val, T.property.1, hTd⟩ : SubIdx m d))
                (Set.indicator_of_notMem hNot _)
            rw [h1, zero_mul]
          · have hTeq : T.val.card = d + 1 := by have := T.property.2; omega
            have hNot : ω ∉ ξ T.val ⁻¹' Bhigh ⟨T.val, hTeq⟩ := hT
            have h2 : ∏ S : LevelIdx m (d + 1), indHigh S ω = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ (⟨T.val, hTeq⟩ : LevelIdx m (d + 1)))
                (Set.indicator_of_notMem hNot _)
            rw [h2, mul_zero]
      have hLHS : (μ.map (ξTower (d + 1))).real (Set.univ.pi B) =
          ∫ ω, (∏ T : SubIdx m d, indLow T ω) * (∏ T : LevelIdx m (d + 1), indHigh T ω) ∂μ := by
        rw [measureReal_def, Measure.map_apply (hξTower_full (d + 1)) hPiMeas, ← measureReal_def,
          ← integral_indicator_one ((hξTower_full (d + 1)) hPiMeas)]
        congr 1; ext ω; exact hIndEq ω
      let F : (SubIdx m d → (ℕ → Bool)) → ℝ := fun z ↦
        (Set.univ.pi Blow).indicator (fun _ ↦ (1 : ℝ)) z *
          ∏ T : LevelIdx m (d + 1), (κ T.val (restrictStrictSub T.val T.property z)).real (Bhigh T)
      have hF_meas : Measurable F := by
        have h1 : Measurable ((Set.univ.pi Blow).indicator (fun _ ↦ (1 : ℝ))) :=
          measurable_const.indicator
            (MeasurableSet.univ_pi fun T ↦ measurableSet_of_mem_bitCyl₀ (hB _))
        have h2 : Measurable (fun z : SubIdx m d → (ℕ → Bool) ↦
            ∏ T : LevelIdx m (d +
                1), (κ T.val (restrictStrictSub T.val T.property z)).real (Bhigh T)) :=
          Finset.measurable_prod Finset.univ fun T _ ↦
            (((κ T.val).measurable_coe (measurableSet_of_mem_bitCyl₀ (hB _))).comp
              (measurable_restrictStrictSub T.val T.property)).ennreal_toReal
        exact h1.mul h2
      have hF_comp : ∀ ω, F (ξTower d ω) =
          (∏ T : SubIdx m d, indLow T ω) * (∏ T : LevelIdx m (d + 1), kerHigh T ω) := by
        intro ω
        dsimp only [F, kerHigh]
        congr 1
        by_cases hAll : ∀ T : SubIdx m d, ξ T.val ω ∈ Blow T
        · have hMemZ : ξTower d ω ∈ Set.univ.pi Blow := fun T _ ↦ hAll T
          rw [Set.indicator_of_mem hMemZ]
          refine (Finset.prod_eq_one fun T _ ↦ ?_).symm
          have hMem : ω ∈ ξ T.val ⁻¹' Blow T := hAll T
          exact Set.indicator_of_mem hMem _
        · have hNotZ : ξTower d ω ∉ Set.univ.pi Blow := fun h ↦ hAll fun T ↦ h T trivial
          rw [Set.indicator_of_notMem hNotZ]
          push Not at hAll
          rcases hAll with ⟨T, hT⟩
          have hNot : ω ∉ ξ T.val ⁻¹' Blow T := hT
          exact (Finset.prod_eq_zero (Finset.mem_univ T) (Set.indicator_of_notMem hNot _)).symm
      have hSliceEq : ∀ z : SubIdx m d → (ℕ → Bool),
          F z = (levelKernel m d κ z
            {w | (splitTowerEquiv m d).symm (z, w) ∈ Set.univ.pi B}).toReal := by
        intro z
        by_cases hz : z ∈ Set.univ.pi Blow
        · have hSet : {w | (splitTowerEquiv m d).symm (z, w) ∈ Set.univ.pi B} =
              Set.univ.pi Bhigh := by
            ext w
            simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, splitTowerEquiv_symm_apply]
            constructor
            · intro h T
              have hnot : ¬ T.val.card ≤ d := by have := T.property; omega
              simpa [hnot, Bhigh] using h ⟨T.val, by have := T.property; omega, le_of_eq T.property⟩
            · intro h T
              by_cases hTd : T.val.card ≤ d
              · simpa [hTd] using hz ⟨T.val, T.property.1, hTd⟩ trivial
              · simpa [hTd] using h ⟨T.val, by have := T.property.2; omega⟩
          rw [hSet, levelKernel_apply, Measure.pi_pi, ENNReal.toReal_prod]
          simp [F, hz, measureReal_def]
        · have hSet : {w | (splitTowerEquiv m d).symm (z, w) ∈ Set.univ.pi B} = ∅ := by
            ext w
            simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, splitTowerEquiv_symm_apply,
              Set.mem_empty_iff_false, iff_false]
            intro h
            apply hz
            intro T _
            simpa [T.property.2] using h ⟨T.val, T.property.1, T.property.2.trans (Nat.le_succ d)⟩
          rw [hSet, measure_empty, ENNReal.toReal_zero]
          simp [F, hz]
      have hRealEq : (μ.map (ξTower (d + 1))).real (Set.univ.pi B) =
          (towerMeasure m κ (d + 1)).real (Set.univ.pi B) := by
        calc (μ.map (ξTower (d + 1))).real (Set.univ.pi B)
            = ∫ ω, (∏ T : SubIdx m d, indLow T ω) * (∏ T : LevelIdx m (d + 1), indHigh T ω) ∂μ :=
                hLHS
          _ = ∫ ω, (∏ T : SubIdx m d, indLow T ω) * (∏ T ∈ Finset.univ, indHigh T ω) *
                (∏ T ∈ Finset.univ \ Finset.univ, kerHigh T ω) ∂μ := by simp
          _ = ∫ ω, (∏ T : SubIdx m d, indLow T ω) *
                (∏ T : LevelIdx m (d + 1), kerHigh T ω) ∂μ := hTele Finset.univ
          _ = ∫ ω, F (ξTower d ω) ∂μ := by simp_rw [hF_comp]
          _ = ∫ z, F z ∂(μ.map (ξTower d)) :=
                (integral_map (hξTower_full d).aemeasurable hF_meas.aestronglyMeasurable).symm
          _ = ∫ z, (levelKernel m d κ z
                {w | (splitTowerEquiv m d).symm (z, w) ∈ Set.univ.pi B}).toReal
                ∂(towerMeasure m κ d) := by rw [hMapD]; simp_rw [hSliceEq]
          _ = (∫⁻ z, levelKernel m d κ z
                {w | (splitTowerEquiv m d).symm (z, w) ∈ Set.univ.pi B}
                ∂(towerMeasure m κ d)).toReal := by
                refine integral_toReal ?_ (Filter.Eventually.of_forall fun z ↦ measure_lt_top _ _)
                exact (Kernel.measurable_kernel_prodMk_left
                  ((splitTowerEquiv m d).symm.measurable hPiMeas)).aemeasurable
          _ = (towerMeasure m κ (d + 1)).real (Set.univ.pi B) := by
                rw [← towerMeasure_succ_apply m d κ hPiMeas, measureReal_def]
      rw [← ENNReal.ofReal_toReal (measure_ne_top (μ.map (ξTower (d + 1))) (Set.univ.pi B)),
        ← ENNReal.ofReal_toReal (measure_ne_top (towerMeasure m κ (d + 1)) (Set.univ.pi B))]
      exact congrArg ENNReal.ofReal hRealEq
    · rw [measure_univ, measure_univ]

end DownwardTower

section Removal

/-- Contradiction core for `partite_hypergraph_removal_of_family` when `2 ≤ k`: a sequence of
counterexamples with vanishing `K`-copy density and no small hitting set contradicts
`borel_kernel_removal`. -/
private lemma partite_hypergraph_removal_contra {m k : ℕ} (hk2 : 2 ≤ k)
    (K : Finset (Finset (Fin m))) (hK_card : ∀ e ∈ K, e.card = k) (hKne : K.Nonempty)
    {ε : ℝ} (hε : 0 < ε)
    (V : ℕ → Fin m → Type) [∀ n t, Fintype (V n t)] [∀ n t, Nonempty (V n t)]
    (H : ∀ n (e : Finset (Fin m)), Set (Coord V e n))
    (hDens : ∀ n,
      ({x : ∀ t, V n t | ∀ e ∈ K, (fun t : e ↦ x t.val) ∈ H n e}.ncard : ℝ) ≤
        (1 / ((n : ℝ) + 1)) * (Fintype.card (∀ t, V n t) : ℝ))
    (hNoDel : ∀ n (D : ∀ e : Finset (Fin m), Set (Coord V e n)),
      (∀ e ∈ K, ((D e).ncard : ℝ) ≤ ε * (Fintype.card (Coord V e n) : ℝ)) →
      ∃ x : ∀ t, V n t, ∀ e ∈ K, (fun t : e ↦ x t.val) ∈ H n e \ D e) :
    False := by
  classical
  let d₀ : ℕ := k - 1
  have hd₀ : d₀ + 1 = k := by omega
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
  let μ := loebFullMeasure V 𝒰 h𝒰
  let H_int : ∀ e : Finset (Fin m), Set (Space V 𝒰 e) := fun e ↦ intSet V 𝒰 e (fun n ↦ H n e)
  let E : Finset (Fin m) → Set (FullSpace V 𝒰) := fun e ↦ projFull V 𝒰 e ⁻¹' H_int e
  have hE_sub : ∀ e, MeasurableSet[subSigma V 𝒰 e] (E e) := fun e ↦
    measurableSet_subSigma_of_isInternal V 𝒰 e (isInternal_intSet V 𝒰 e (fun n ↦ H n e))
  have hE_full : ∀ e, MeasurableSet (E e) := fun e ↦
    subSigma_le_full V 𝒰 h𝒰 e _ (hE_sub e)
  -- Step 1: The Loeb measure of the simplex intersection `⋂ e ∈ K, E e` is `0`.
  let A_all : ∀ n, Set (Coord V Finset.univ n) := fun n ↦
    ⋂ e ∈ K, projCoord V (Finset.subset_univ e) n ⁻¹' H n e
  have hInterE_eq : (⋂ e ∈ K, E e) = intSet V 𝒰 Finset.univ A_all := by
    have h1 : ∀ e, E e = intSet V 𝒰 Finset.univ
        (fun n ↦ projCoord V (Finset.subset_univ e) n ⁻¹' H n e) := fun _ ↦ rfl
    simp_rw [h1]
    exact intSet_biInter V 𝒰 Finset.univ K _
  have hInterE_zero : μ (⋂ e ∈ K, E e) = 0 := by
    have hFinLe : ∀ n, finProb V Finset.univ n (A_all n) ≤ 1 / ((n : ℝ) + 1) := by
      intro n
      let eqU : (∀ t, V n t) ≃ Coord V Finset.univ n :=
        { toFun := fun x t ↦ x t.val
          invFun := fun x t ↦ x ⟨t, Finset.mem_univ t⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hCardEq : Fintype.card (Coord V Finset.univ n) = Fintype.card (∀ t, V n t) :=
        (Fintype.card_congr eqU).symm
      have hSetEq : A_all n = eqU '' {x : ∀ t, V n t |
          ∀ e ∈ K, (fun t : e ↦ x t.val) ∈ H n e} := by
        ext z
        simp only [A_all, Set.mem_iInter, Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · intro hz
          exact ⟨eqU.symm z, fun e he ↦ hz e he, eqU.apply_symm_apply z⟩
        · rintro ⟨x, hx, rfl⟩ e he
          exact hx e he
      have hNcard : (A_all n).ncard =
          ({x : ∀ t, V n t | ∀ e ∈ K, (fun t : e ↦ x t.val) ∈ H n e}).ncard := by
        rw [hSetEq, Set.ncard_image_of_injective _ eqU.injective]
      rw [finProb_eq_div, hCardEq, hNcard]
      have hPos : (0 : ℝ) < (Fintype.card (∀ t, V n t) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      exact (div_le_iff₀ hPos).mpr (hDens n)
    have hTendstoZero : Tendsto (fun n ↦ finProb V Finset.univ n (A_all n)) (𝒰 : Filter ℕ) (𝓝 0) :=
      squeeze_zero (fun n ↦ finProb_nonneg V Finset.univ n (A_all n)) hFinLe
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left h𝒰)
    have hUltralim0 : ultralimIcc 𝒰 (fun n ↦ finProb V Finset.univ n (A_all n)) = 0 :=
      tendsto_nhds_unique
        (tendsto_ultralimIcc 𝒰 (fun n ↦ finProb_mem_Icc V Finset.univ n (A_all n))) hTendstoZero
    change loebMeasure V 𝒰 h𝒰 Finset.univ (⋂ e ∈ K, E e) = 0
    rw [hInterE_eq, loebMeasure_intSet V 𝒰 h𝒰 Finset.univ A_all, hUltralim0, ENNReal.ofReal_zero]
  -- Step 2: Conditional expectation shadows `g e` and positive-shadow sets `B_set e`.
  let fE : Finset (Fin m) → FullSpace V 𝒰 → ℝ := fun e ↦ (E e).indicator (fun _ ↦ (1 : ℝ))
  let g : Finset (Fin m) → FullSpace V 𝒰 → ℝ := fun e ↦ μ[fE e | ssubSigma V 𝒰 e]
  let g' : Finset (Fin m) → FullSpace V 𝒰 → ℝ := fun e ω ↦ max 0 (min 1 (g e ω))
  let B_set : Finset (Fin m) → Set (FullSpace V 𝒰) := fun e ↦ g e ⁻¹' Set.Ioi 0
  have hfE_int : ∀ e, Integrable (fE e) μ := fun e ↦
    (integrable_const (1 : ℝ)).indicator (hE_full e)
  have hg_nonneg : ∀ e, 0 ≤ᵐ[μ] g e := fun e ↦
    condExp_nonneg (Filter.Eventually.of_forall fun ω ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hg_le_one : ∀ e, g e ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := fun e ↦ by
    have h1 : μ[fun _ : FullSpace V 𝒰 ↦ (1 : ℝ) | ssubSigma V 𝒰 e] = fun _ ↦ (1 : ℝ) :=
      condExp_const (ssubSigma_le_full V 𝒰 h𝒰 e) 1
    rw [← h1]
    exact condExp_mono (hfE_int e) (integrable_const 1)
      (Filter.Eventually.of_forall fun ω ↦ by
        by_cases h : ω ∈ E e <;> simp [fE, h])
  have hg'_ae : ∀ e, g' e =ᵐ[μ] g e := fun e ↦ by
    filter_upwards [hg_nonneg e, hg_le_one e] with ω h0 h1
    have h0' : 0 ≤ g e ω := h0
    simp [g', min_eq_right h1, max_eq_right h0']
  have hB_ssub : ∀ e, MeasurableSet[ssubSigma V 𝒰 e] (B_set e) := fun e ↦
    stronglyMeasurable_condExp.measurable measurableSet_Ioi
  have hDiff_zero : ∀ e, μ (E e \ B_set e) = 0 := by
    intro e
    let C : Set (FullSpace V 𝒰) := (B_set e)ᶜ
    have hCm : MeasurableSet[ssubSigma V 𝒰 e] C := (hB_ssub e).compl
    have hCfull : MeasurableSet C := ssubSigma_le_full V 𝒰 h𝒰 e _ hCm
    have hIntEq := setIntegral_condExp (ssubSigma_le_full V 𝒰 h𝒰 e) (hfE_int e) hCm
    have hZeroL : ∫ ω in C, g e ω ∂μ = 0 := by
      have hAe : g e =ᵐ[μ.restrict C] 0 := by
        have hGe : 0 ≤ᵐ[μ.restrict C] g e := ae_restrict_of_ae (hg_nonneg e)
        have hLe : ∀ᵐ ω ∂(μ.restrict C), g e ω ≤ 0 := by
          filter_upwards [ae_restrict_mem hCfull] with ω hω
          exact not_lt.mp hω
        filter_upwards [hGe, hLe] with ω h0 h1
        exact le_antisymm h1 h0
      rw [integral_congr_ae hAe]
      simp
    rw [hZeroL] at hIntEq
    have hIndInt : ∫ ω in C, fE e ω ∂μ = (μ (E e ∩ C)).toReal := by
      change ∫ ω in C, (E e).indicator (1 : FullSpace V 𝒰 → ℝ) ω ∂μ = (μ (E e ∩ C)).toReal
      rw [integral_indicator_one (hE_full e), measureReal_restrict_apply (hE_full e),
        measureReal_def]
    rw [hIndInt] at hIntEq
    have hToReal0 : (μ (E e ∩ C)).toReal = 0 := hIntEq.symm
    exact (ENNReal.toReal_eq_zero_iff _).mp hToReal0 |>.resolve_right (measure_ne_top _ _)
  -- Step 3: Telescope `∏ fE` into `∏ g'` via conditional independence to get `μ (⋂ B_set) = 0`.
  have hTeleK : ∀ J : Finset (Finset (Fin m)), J ⊆ K →
      ∫ ω, (∏ e ∈ J, fE e ω) * (∏ e ∈ K \ J, g' e ω) ∂μ =
        ∫ ω, (∏ e ∈ K, g' e ω) ∂μ := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert e₀ J he₀ ihJ =>
      intro hSubK
      have he₀K : e₀ ∈ K := hSubK (Finset.mem_insert_self e₀ J)
      have hJK : J ⊆ K := (Finset.subset_insert e₀ J).trans hSubK
      let rest : Finset (Finset (Fin m)) := K \ insert e₀ J
      let idx : Finset (Finset (Fin m)) := J ∪ rest
      let hFun : Finset (Fin m) → FullSpace V 𝒰 → ℝ := fun e ↦ if e ∈ J then fE e else g' e
      have hnot : ∀ e ∈ idx, ¬ (e₀ ⊆ e) := by
        intro e he hSub
        have heK : e ∈ K := by
          rcases Finset.mem_union.mp he with hJ | hR
          · exact hJK hJ
          · exact (Finset.mem_sdiff.mp hR).1
        have hEq : e₀ = e := Finset.eq_of_subset_of_card_le hSub
          (by rw [hK_card e heK, hK_card e₀ he₀K])
        subst hEq
        rcases Finset.mem_union.mp he with hJ | hR
        · exact he₀ hJ
        · exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_insert_self e₀ J)
      have hf_meas : @Measurable _ _ (subSigma V 𝒰 e₀) _ (fE e₀) :=
        (@measurable_const ℝ (FullSpace V 𝒰) _ (subSigma V 𝒰 e₀) 1).indicator (hE_sub e₀)
      have hf_bdd : ∃ C, ∀ ω, |fE e₀ ω| ≤ C := ⟨1, fun ω ↦ by
        by_cases h : ω ∈ E e₀ <;> simp [fE, h]⟩
      have hh_meas : ∀ e ∈ idx, @Measurable _ _ (subSigma V 𝒰 e) _ (hFun e) := by
        intro e _
        dsimp only [hFun]
        split_ifs
        · exact (@measurable_const ℝ (FullSpace V 𝒰) _ (subSigma V 𝒰 e) 1).indicator (hE_sub e)
        · have hgM : @Measurable _ _ (ssubSigma V 𝒰 e) _ (g e) :=
            stronglyMeasurable_condExp.measurable
          exact ((@measurable_const ℝ (FullSpace V 𝒰) _ (ssubSigma V 𝒰 e) 0).max
            ((@measurable_const ℝ (FullSpace V 𝒰) _ (ssubSigma V 𝒰 e) 1).min hgM)).mono
              (ssubSigma_le_subSigma V 𝒰 h𝒰 e) le_rfl
      have hh_bdd : ∀ e ∈ idx, ∃ C, ∀ ω, |hFun e ω| ≤ C := by
        intro e _
        refine ⟨1, fun ω ↦ ?_⟩
        dsimp only [hFun]
        split_ifs
        · by_cases h : ω ∈ E e <;> simp [fE, h]
        · rw [abs_of_nonneg (le_max_left 0 _)]
          exact max_le zero_le_one (min_le_left 1 _)
      have hDisjJR : Disjoint J rest := by
        rw [Finset.disjoint_left]
        intro e hJ hR
        exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_insert_of_mem hJ)
      have hProdEq : ∀ ω, ∏ e ∈ idx, hFun e ω =
          (∏ e ∈ J, fE e ω) * (∏ e ∈ rest, g' e ω) := by
        intro ω
        rw [Finset.prod_union hDisjJR]
        congr 1
        · exact Finset.prod_congr rfl fun e hJ ↦ by simp [hFun, hJ]
        · refine Finset.prod_congr rfl fun e hR ↦ ?_
          have hnotJ : e ∉ J := fun hJ ↦ (Finset.mem_sdiff.mp hR).2 (Finset.mem_insert_of_mem hJ)
          simp [hFun, hnotJ]
      have hSdiff : K \ J = insert e₀ rest := by
        ext e
        simp only [Finset.mem_sdiff, Finset.mem_insert, rest, not_or]
        by_cases hEq : e = e₀
        · subst hEq; simp [he₀K, he₀]
        · simp [hEq]
      have he₀NotRest : e₀ ∉ rest := by simp [rest]
      have hLhsEq : ∀ ω, (∏ e ∈ insert e₀ J, fE e ω) * (∏ e ∈ rest, g' e ω) =
          fE e₀ ω * ∏ e ∈ idx, hFun e ω := by
        intro ω; rw [hProdEq ω, Finset.prod_insert he₀]; ring
      have hRhsEq : ∀ ω, (∏ e ∈ J, fE e ω) * (∏ e ∈ K \ J, g' e ω) =
          g' e₀ ω * ∏ e ∈ idx, hFun e ω := by
        intro ω; rw [hProdEq ω, hSdiff, Finset.prod_insert he₀NotRest]; ring
      have hStep := loeb_integral_mul_eq_condExp_mul V 𝒰 h𝒰 e₀ idx id hnot
        hf_meas hf_bdd hh_meas hh_bdd
      calc ∫ ω, (∏ e ∈ insert e₀ J, fE e ω) * (∏ e ∈ rest, g' e ω) ∂μ
          = ∫ ω, fE e₀ ω * ∏ e ∈ idx, hFun e ω ∂μ := by simp_rw [hLhsEq]
        _ = ∫ ω, g e₀ ω * ∏ e ∈ idx, hFun e ω ∂μ := hStep
        _ = ∫ ω, g' e₀ ω * ∏ e ∈ idx, hFun e ω ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hg'_ae e₀] with ω hω
            rw [hω]
        _ = ∫ ω, (∏ e ∈ J, fE e ω) * (∏ e ∈ K \ J, g' e ω) ∂μ := by simp_rw [hRhsEq]
        _ = ∫ ω, (∏ e ∈ K, g' e ω) ∂μ := ihJ hJK
  have hInterB_zero : μ (⋂ e ∈ K, B_set e) = 0 := by
    have hProdFE : ∀ ω, (∏ e ∈ K, fE e ω) = (⋂ e ∈ K, E e).indicator (fun _ ↦ (1 : ℝ)) ω := by
      intro ω
      by_cases hAll : ∀ e ∈ K, ω ∈ E e
      · rw [Set.indicator_of_mem (Set.mem_iInter₂.mpr hAll)]
        exact Finset.prod_eq_one fun e he ↦ Set.indicator_of_mem (hAll e he) _
      · rw [Set.indicator_of_notMem fun h ↦ hAll fun e he ↦ Set.mem_iInter₂.mp h e he]
        push Not at hAll
        rcases hAll with ⟨e, he, hnot⟩
        exact Finset.prod_eq_zero he (Set.indicator_of_notMem hnot _)
    have hIntG'_zero : ∫ ω, ∏ e ∈ K, g' e ω ∂μ = 0 := by
      have hEq := (hTeleK K Subset.rfl).symm
      simp only [Finset.sdiff_self, Finset.prod_empty, mul_one] at hEq
      rw [hEq]
      simp_rw [hProdFE]
      change ∫ ω, (⋂ e ∈ K, E e).indicator (1 : FullSpace V 𝒰 → ℝ) ω ∂μ = 0
      have hMeasInter : MeasurableSet (⋂ e ∈ K, E e) := by
        convert MeasurableSet.biInter (Finset.countable_toSet K) fun e _ ↦ hE_full e
      rw [integral_indicator_one hMeasInter, measureReal_def, hInterE_zero, ENNReal.toReal_zero]
    have hProdG'_meas : Measurable (fun ω ↦ ∏ e ∈ K, g' e ω) :=
      Finset.measurable_prod K fun e _ ↦
        (measurable_const.max (measurable_const.min
          (stronglyMeasurable_condExp.measurable.mono (ssubSigma_le_full V 𝒰 h𝒰 e) le_rfl)))
    have hProdG'_int : Integrable (fun ω ↦ ∏ e ∈ K, g' e ω) μ :=
      Integrable.of_bound hProdG'_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ le_max_left 0 _)]
          simpa using Finset.prod_le_prod₀ (s := K) (f := fun e ↦ g' e ω) (g := fun _ ↦ (1 : ℝ))
            (fun _ _ ↦ le_max_left 0 _)
            (fun _ _ ↦ max_le zero_le_one (min_le_left 1 _)))
    have hProdG'_ae0 : (fun ω ↦ ∏ e ∈ K, g' e ω) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω ↦ Finset.prod_nonneg fun _ _ ↦ le_max_left 0 _)
        hProdG'_int).mp hIntG'_zero
    refine measure_mono_null ?_ (ae_iff.mp hProdG'_ae0)
    intro ω hω
    have hPos : 0 < ∏ e ∈ K, g' e ω := Finset.prod_pos fun e he ↦
      lt_of_lt_of_le (lt_min zero_lt_one (Set.mem_iInter₂.mp hω e he)) (le_max_right 0 _)
    exact ne_of_gt hPos
  -- Step 4: Build a downward Cantor tower seeded with generators of every `B_set e` (`e ∈ K`).
  have hB_gen : ∀ e : {e // e ∈ K},
      ∃ A : StrictSub e.val → ℕ → Set (FullSpace V 𝒰),
        (∀ T n, MeasurableSet[subSigma V 𝒰 T.val] (A T n)) ∧
        MeasurableSet[MeasurableSpace.generateFrom (⋃ T, Set.range (A T))] (B_set e.val) := by
    intro e
    have hM : MeasurableSet[⨆ T : StrictSub e.val, subSigma V 𝒰 T.val] (B_set e.val) := by
      rw [← ssubSigma_eq_iSup_strictSub V 𝒰 e.val]
      exact hB_ssub e.val
    exact exists_countable_generators_of_measurableSet_iSup
      (fun T : StrictSub e.val ↦ subSigma V 𝒰 T.val) hM
  choose A_B hAB_meas hAB_gen using hB_gen
  have hKtype_ne : Nonempty {e // e ∈ K} := ⟨⟨hKne.choose, hKne.choose_spec⟩⟩
  obtain ⟨enumK, henumK⟩ := exists_surjective_nat {e // e ∈ K}
  let seed : Finset (Fin m) → ℕ → Set (FullSpace V 𝒰) := fun S idx ↦
    let e := enumK (Nat.unpair idx).1
    if h : 1 ≤ S.card ∧ S ⊂ e.val then A_B e ⟨S, h⟩ (Nat.unpair idx).2 else ∅
  have hseed : ∀ S idx, MeasurableSet[subSigma V 𝒰 S] (seed S idx) := by
    intro S idx
    dsimp only [seed]
    split_ifs with h
    · exact hAB_meas _ ⟨S, h⟩ _
    · exact @MeasurableSet.empty _ (subSigma V 𝒰 S)
  obtain ⟨ξ, hξ_meas, hξ_seed, hξ_cond⟩ :=
    exists_downward_cantor_tower V 𝒰 h𝒰 d₀ seed hseed
  let ξTower : FullSpace V 𝒰 → (SubIdx m d₀ → (ℕ → Bool)) := fun ω T ↦ ξ T.val ω
  let κ : ∀ T : Finset (Fin m), Kernel (StrictSub T → (ℕ → Bool)) (ℕ → Bool) :=
    fun T ↦ ProbabilityTheory.condDistrib (ξ T) (fun ω (S : StrictSub T) ↦ ξ S.val ω) μ
  have hMapLaw : μ.map ξTower = towerMeasure m κ d₀ :=
    map_tower_eq_towerMeasure V 𝒰 h𝒰 d₀ ξ hξ_meas hξ_cond d₀ le_rfl
  have hξTower_full : Measurable ξTower :=
    Measurable.of_eval fun T ↦ (hξ_meas T.val).mono (subSigma_le_full V 𝒰 h𝒰 T.val) le_rfl
  -- Step 5: Factor `B_set e` through `projSub e ∘ ξTower` and invoke `borel_kernel_removal`.
  have hFactorB : ∀ e (he : e ∈ K),
      ∃ Btilde : Set (SubIdxOf m d₀ e → (ℕ → Bool)),
        MeasurableSet Btilde ∧ (ProbabilityTheory.projSub e ∘ ξTower) ⁻¹' Btilde = B_set e := by
    intro e he
    obtain ⟨a, ha⟩ := henumK ⟨e, he⟩
    have hLe : MeasurableSpace.generateFrom (⋃ T : StrictSub e, Set.range (A_B ⟨e, he⟩ T)) ≤
        MeasurableSpace.comap (ProbabilityTheory.projSub e ∘ ξTower) inferInstance := by
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ hs
      rcases Set.mem_iUnion.mp hs with ⟨T, r, rfl⟩
      have hSeedEq : seed T.val (Nat.pair a r) = A_B ⟨e, he⟩ T r := by
        dsimp only [seed]
        rw [Nat.unpair_pair, ha, dite_eq_left T.property]
      rw [← hSeedEq]
      rcases hξ_seed T.val (Nat.pair a r) with ⟨U, hUm, hUeq⟩
      have hTcard : T.val.card ≤ d₀ := by
        have hlt := Finset.card_lt_card T.property.2
        have heCard := hK_card e he
        omega
      let Tsub : SubIdxOf m d₀ e := ⟨T.val, T.property.1, hTcard, T.property.2.subset⟩
      refine ⟨(fun z : SubIdxOf m d₀ e → (ℕ → Bool) ↦ z Tsub) ⁻¹' U,
        measurable_pi_apply Tsub hUm, ?_⟩
      exact hUeq
    exact hLe _ (hAB_gen ⟨e, he⟩)
  choose Btilde hBtilde_meas hBtilde_eq using hFactorB
  have hTowerZero : towerMeasure m κ d₀
      (⋂ (e : Finset (Fin m)) (he : e ∈ K), ProbabilityTheory.projSub e ⁻¹' Btilde e he) = 0 := by
    have hMeas : MeasurableSet
        (⋂ (e : Finset (Fin m)) (he : e ∈ K), ProbabilityTheory.projSub e ⁻¹' Btilde e he) :=
      MeasurableSet.iInter fun e ↦ MeasurableSet.iInter fun he ↦
        (ProbabilityTheory.measurable_projSub e) (hBtilde_meas e he)
    rw [← hMapLaw, Measure.map_apply hξTower_full hMeas]
    have hPre : ξTower ⁻¹' (⋂ (e : Finset (Fin m)) (he : e ∈ K),
        ProbabilityTheory.projSub e ⁻¹' Btilde e he) = ⋂ e ∈ K, B_set e := by
      simp only [Set.preimage_iInter, ← Set.preimage_comp]
      exact Set.iInter₂_congr fun e he ↦ hBtilde_eq e he
    rw [hPre]
    exact hInterB_zero
  obtain ⟨Ntilde, hNtilde_meas, hNtilde_zero, hNtilde_empty⟩ :=
    borel_kernel_removal κ K hKne d₀ Btilde hBtilde_meas hTowerZero
  -- Pull back null sets to `FullSpace V 𝒰` and cover them with small internal unions.
  let N : ∀ e ∈ K, Set (FullSpace V 𝒰) := fun e he ↦
    (E e \ B_set e) ∪ ((ProbabilityTheory.projSub e ∘ ξTower) ⁻¹' Ntilde e he)
  have hN_sub : ∀ e (he : e ∈ K), MeasurableSet[subSigma V 𝒰 e] (N e he) := by
    intro e he
    have hProjMeas : @Measurable _ _ (subSigma V 𝒰 e) _ (ProbabilityTheory.projSub e ∘ ξTower) :=
      @Measurable.of_eval _ _ _ (subSigma V 𝒰 e) _ _ fun T ↦
        (hξ_meas T.val).mono (subSigma_mono V 𝒰 h𝒰 T.property.2.2) le_rfl
    exact ((hE_sub e).diff (ssubSigma_le_subSigma V 𝒰 h𝒰 e _ (hB_ssub e))).union
      (hProjMeas (hNtilde_meas e he))
  have hN_zero : ∀ e (he : e ∈ K), μ (N e he) = 0 := by
    intro e he
    refine measure_union_null (hDiff_zero e) ?_
    have hPreEq : (ProbabilityTheory.projSub e ∘ ξTower) ⁻¹' Ntilde e he =
        ξTower ⁻¹' (ProbabilityTheory.projSub e ⁻¹' Ntilde e he) := rfl
    rw [hPreEq, ← Measure.map_apply hξTower_full
      ((ProbabilityTheory.measurable_projSub e) (hNtilde_meas e he)), hMapLaw]
    exact hNtilde_zero e he
  have hEmptyEN : (⋂ (e : Finset (Fin m)) (he : e ∈ K), E e \ N e he) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
    intro hAll
    have hMem : ξTower ω ∈
        ⋂ (e : Finset (Fin m)) (he : e ∈ K),
          ProbabilityTheory.projSub e ⁻¹' (Btilde e he \ Ntilde e he) := by
      refine Set.mem_iInter₂.mpr fun e he ↦ ?_
      have hω := hAll e he
      have hInB : ω ∈ B_set e := by
        by_contra hnotB
        exact hω.2 (Or.inl ⟨hω.1, hnotB⟩)
      rw [← hBtilde_eq e he] at hInB
      exact ⟨hInB, fun hInN ↦ hω.2 (Or.inr hInN)⟩
    rw [hNtilde_empty] at hMem
    exact hMem
  -- Step 6: Cover each `N e he` by countably many internal sets of total measure `< ε / 2`.
  have hCovAll : ∀ e (he : e ∈ K),
      ∃ C : ℕ → ∀ n, Set (Coord V e n),
        N e he ⊆ ⋃ j, projFull V 𝒰 e ⁻¹' intSet V 𝒰 e (C j) ∧
        ∑' j, loebMeasure V 𝒰 h𝒰 e (intSet V 𝒰 e (C j)) < ENNReal.ofReal (ε / 2) := by
    intro e he
    obtain ⟨I, hInt, hCov, hSum⟩ := exists_internal_cover_of_subSigma_null V 𝒰 h𝒰 e
      (hN_sub e he) (hN_zero e he) (ENNReal.ofReal_pos.mpr (half_pos hε))
    choose C hC using hInt
    refine ⟨C, ?_, ?_⟩
    · simpa [hC] using hCov
    · simpa [hC] using hSum
  choose C hC_cov hC_sum using hCovAll
  -- Step 7: Apply `loeb_saturation` to reduce to a finite stage `J₀` and extract a finite `n₀`.
  let F : ℕ → Set (FullSpace V 𝒰) := fun J ↦
    intSet V 𝒰 Finset.univ fun n ↦
      ⋂ (e : Finset (Fin m)) (he : e ∈ K),
        projCoord V (Finset.subset_univ e) n ⁻¹'
          (H n e \ ⋃ j ∈ Finset.range (J + 1), C e he j n)
  have hF_eq : ∀ J : ℕ, F J =
      ⋂ (e : Finset (Fin m)) (he : e ∈ K),
        E e \ ⋃ j ∈ Finset.range (J + 1), projFull V 𝒰 e ⁻¹' intSet V 𝒰 e (C e he j) := by
    intro J
    ext ω
    simp only [F, E, H_int, Set.mem_iInter, Set.mem_sdiff, Set.mem_iUnion, Set.mem_preimage]
    have hEq1 : ∀ e (he : e ∈ K),
        (E e \ ⋃ j ∈ Finset.range (J + 1), projFull V 𝒰 e ⁻¹' intSet V 𝒰 e (C e he j)) =
        intSet V 𝒰 Finset.univ (fun n ↦ projCoord V (Finset.subset_univ e) n ⁻¹'
          (H n e \ ⋃ j ∈ Finset.range (J + 1), C e he j n)) := by
      intro e he
      rw [← Set.preimage_iUnion₂, intSet_biUnion, ← Set.preimage_sdiff, intSet_sdiff]
      rfl
    have hEq2 : (⋂ (e : Finset (Fin m)) (he : e ∈ K),
        E e \ ⋃ j ∈ Finset.range (J + 1), projFull V 𝒰 e ⁻¹' intSet V 𝒰 e (C e he j)) =
        F J := by
      have hBi := intSet_biInter V 𝒰 Finset.univ K
        (fun e n ↦ if he : e ∈ K then projCoord V (Finset.subset_univ e) n ⁻¹'
          (H n e \ ⋃ j ∈ Finset.range (J + 1), C e he j n) else Set.univ)
      have hL : (⋂ e ∈ K, E e \ ⋃ j ∈ Finset.range (J + 1),
          if he : e ∈ K then projFull V 𝒰 e ⁻¹' intSet V 𝒰 e (C e he j) else ∅) =
          intSet V 𝒰 Finset.univ (fun n ↦ ⋂ e ∈ K, if he : e ∈ K then
            projCoord V (Finset.subset_univ e) n ⁻¹'
              (H n e \ ⋃ j ∈ Finset.range (J + 1), C e he j n) else Set.univ) := by
        rw [← hBi]
        refine Set.iInter₂_congr fun e he ↦ ?_
        simp only [he, ↓reduceDIte]
        exact hEq1 e he
      ext x
      have hx := Set.ext_iff.mp hL x
      simp only [F, mem_intSet, Set.mem_iInter] at hx ⊢
      refine Iff.trans ?_ (hx.trans ?_)
      · refine forall₂_congr fun e he ↦ ?_; simp [he]
      · refine iff_of_eq (congrArg (· ∈ 𝒰) ?_)
        ext n; simp only [Set.mem_ofPred_eq]
        exact forall₂_congr fun e he ↦ by simp [he]
    have := Set.ext_iff.mp hEq2 ω
    simpa only [E, H_int, Set.mem_iInter, Set.mem_sdiff, Set.mem_iUnion, Set.mem_preimage]
      using this.symm
  have hF_inter_empty : (⋂ J, F J) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hAll
    have hIn : ω ∈ ⋂ (e : Finset (Fin m)) (he : e ∈ K), E e \ N e he := by
      refine Set.mem_iInter₂.mpr fun e he ↦ ?_
      have h0 := Set.mem_iInter₂.mp ((hF_eq 0) ▸ hAll 0) e he
      refine ⟨h0.1, fun hN ↦ ?_⟩
      rcases Set.mem_iUnion.mp (hC_cov e he hN) with ⟨j, hj⟩
      have hjF := Set.mem_iInter₂.mp ((hF_eq j) ▸ hAll j) e he
      exact hjF.2 (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), hj⟩)
    rw [hEmptyEN] at hIn
    exact hIn
  have hExJ : ∃ J₀ : ℕ, F J₀ = ∅ := by
    by_contra hAllNe
    push Not at hAllNe
    have hAnti : Antitone F := by
      intro J₁ J₂ hle
      rw [hF_eq J₁, hF_eq J₂]
      refine Set.iInter₂_mono fun e he ↦ Set.sdiff_subset_sdiff Subset.rfl ?_
      exact Set.biUnion_subset_biUnion_left fun j hj ↦
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.add_le_add_right hle 1))
    have hFinNe : ∀ N : ℕ, (⋂ J ≤ N, F J).Nonempty := by
      intro N
      have hEq : (⋂ J ≤ N, F J) = F N :=
        Set.Subset.antisymm (fun x hx ↦ Set.mem_iInter₂.mp hx N le_rfl)
          (Set.subset_iInter₂ fun _ h ↦ hAnti h)
      rw [hEq]
      exact hAllNe N
    have hNe := loeb_saturation V 𝒰 h𝒰 Finset.univ F (fun J ↦ isInternal_intSet V 𝒰 Finset.univ _)
      hFinNe
    rw [hF_inter_empty] at hNe
    exact hNe.ne_empty rfl
  obtain ⟨J₀, hFJ₀⟩ := hExJ
  let D_seq : ∀ n (e : Finset (Fin m)), Set (Coord V e n) := fun n e ↦
    if he : e ∈ K then ⋃ j ∈ Finset.range (J₀ + 1), C e he j n else ∅
  have hU_empty : {n : ℕ | (⋂ (e : Finset (Fin m)) (he : e ∈ K),
      projCoord V (Finset.subset_univ e) n ⁻¹' (H n e \ D_seq n e)) = ∅} ∈ 𝒰 := by
    have h1 := (intSet_eq_empty_iff V 𝒰 Finset.univ _).mp hFJ₀
    refine 𝒰.sets_of_superset h1 ?_
    intro n hn
    change (⋂ (e : Finset (Fin m)) (he : e ∈ K),
      projCoord V (Finset.subset_univ e) n ⁻¹' (H n e \ D_seq n e)) = ∅
    have hEq : (⋂ (e : Finset (Fin m)) (he : e ∈ K),
        projCoord V (Finset.subset_univ e) n ⁻¹' (H n e \ D_seq n e)) =
        ⋂ (e : Finset (Fin m)) (he : e ∈ K),
          projCoord V (Finset.subset_univ e) n ⁻¹'
            (H n e \ ⋃ j ∈ Finset.range (J₀ + 1), C e he j n) :=
      Set.iInter₂_congr fun e he ↦ by simp [D_seq, he]
    rw [hEq]
    exact hn
  have hU_small : ∀ e ∈ K, {n : ℕ | finProb V e n (D_seq n e) < ε} ∈ 𝒰 := by
    intro e he
    have hIntEq : intSet V 𝒰 e (fun n ↦ D_seq n e) =
        ⋃ j ∈ Finset.range (J₀ + 1), intSet V 𝒰 e (C e he j) := by
      rw [intSet_biUnion]
      congr 1; ext n; simp [D_seq, he]
    have hMeasLt : loebMeasure V 𝒰 h𝒰 e (intSet V 𝒰 e (fun n ↦ D_seq n e)) <
        ENNReal.ofReal (ε / 2) := by
      rw [hIntEq]
      calc loebMeasure V 𝒰 h𝒰 e (⋃ j ∈ Finset.range (J₀ + 1), intSet V 𝒰 e (C e he j))
          ≤ ∑ j ∈ Finset.range (J₀ + 1), loebMeasure V 𝒰 h𝒰 e (intSet V 𝒰 e (C e he j)) :=
              measure_biUnion_finset_le _ _
        _ ≤ ∑' j, loebMeasure V 𝒰 h𝒰 e (intSet V 𝒰 e (C e he j)) :=
              sum_le_tsum (Finset.range (J₀ + 1))
        _ < ENNReal.ofReal (ε / 2) := hC_sum e he
    rw [loebMeasure_intSet V 𝒰 h𝒰 e (fun n ↦ D_seq n e)] at hMeasLt
    have hLimLt : ultralimIcc 𝒰 (fun n ↦ finProb V e n (D_seq n e)) < ε := by
      have hLtHalf : ultralimIcc 𝒰 (fun n ↦ finProb V e n (D_seq n e)) < ε / 2 :=
        (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp hMeasLt
      linarith
    exact (tendsto_ultralimIcc 𝒰 (fun n ↦ finProb_mem_Icc V e n (D_seq n e)))
      (isOpen_Iio.mem_nhds hLimLt)
  have hGoodU : ({n : ℕ | (⋂ (e : Finset (Fin m)) (he : e ∈ K),
      projCoord V (Finset.subset_univ e) n ⁻¹' (H n e \ D_seq n e)) = ∅} ∩
      ⋂ e ∈ K, {n : ℕ | finProb V e n (D_seq n e) < ε}) ∈ 𝒰 :=
    Filter.inter_mem hU_empty ((Filter.biInter_finset_mem K).mpr hU_small)
  obtain ⟨n₀, hn₀_empty, hn₀_small⟩ := Ultrafilter.nonempty_of_mem hGoodU
  have hCardBound : ∀ e ∈ K, ((D_seq n₀ e).ncard : ℝ) ≤ ε * (Fintype.card (Coord V e n₀) : ℝ) := by
    intro e he
    have hLt : finProb V e n₀ (D_seq n₀ e) < ε := Set.mem_iInter₂.mp hn₀_small e he
    rw [finProb_eq_div] at hLt
    have hPos : (0 : ℝ) < (Fintype.card (Coord V e n₀) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    exact ((div_le_iff₀ hPos).mp hLt.le)
  obtain ⟨x, hx⟩ := hNoDel n₀ (D_seq n₀) hCardBound
  let z : Coord V Finset.univ n₀ := fun t ↦ x t.val
  have hz : z ∈ ⋂ (e : Finset (Fin m)) (he : e ∈ K),
      projCoord V (Finset.subset_univ e) n₀ ⁻¹' (H n₀ e \ D_seq n₀ e) :=
    Set.mem_iInter₂.mpr fun e he ↦ hx e he
  rw [hn₀_empty] at hz
  exact hz

/-- **Partite `k`-uniform hypergraph removal lemma for an arbitrary `k`-uniform family**: if an
`m`-partite `k`-uniform hypergraph on finite nonempty parts `V : Fin m → Type` has at most
`δ ∏ |V_t|` partite copies of a nonempty `k`-uniform family `K`, then deleting at most
`ε ∏_{t ∈ e} |V_t|` edges from each part `e ∈ K` destroys all partite copies of `K`. -/
theorem partite_hypergraph_removal_of_family {m k : ℕ} (hk1 : 1 ≤ k)
    (K : Finset (Finset (Fin m))) (hK_card : ∀ e ∈ K, e.card = k) (hKne : K.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (V : Fin m → Type) [∀ t, Fintype (V t)] [∀ t, Nonempty (V t)]
        (H : ∀ e : Finset (Fin m), Set (∀ t : e, V t)),
        ({x : ∀ t, V t | ∀ e ∈ K, (fun t : e ↦ x t.val) ∈ H e}.ncard : ℝ) ≤
          δ * (Fintype.card (∀ t, V t) : ℝ) →
        ∃ D : ∀ e : Finset (Fin m), Set (∀ t : e, V t),
          (∀ e ∈ K, ((D e).ncard : ℝ) ≤ ε * (Fintype.card (∀ t : e, V t) : ℝ)) ∧
          ∀ x : ∀ t, V t, ∃ e ∈ K, (fun t : e ↦ x t.val) ∉ H e \ D e := by
  classical
  by_cases hk2 : 2 ≤ k
  · by_contra hNo
    push Not at hNo
    have hStep : ∀ n : ℕ,
        ∃ (V : Fin m → Type) (_ : ∀ t, Fintype (V t)),
          (∀ t, Nonempty (V t)) ∧
          ∃ (H : ∀ e : Finset (Fin m), Set (∀ t : e, V t)),
            ({x : ∀ t, V t | ∀ e ∈ K, (fun t : e ↦ x t.val) ∈ H e}.ncard : ℝ) ≤
              (1 / ((n : ℝ) + 1)) * (Fintype.card (∀ t, V t) : ℝ) ∧
            ∀ D : ∀ e : Finset (Fin m), Set (∀ t : e, V t),
              (∀ e ∈ K, ((D e).ncard : ℝ) ≤ ε * (Fintype.card (∀ t : e, V t) : ℝ)) →
              ∃ x : ∀ t, V t, ∀ e ∈ K, (fun t : e ↦ x t.val) ∈ H e \ D e := fun n ↦
      hNo (1 / ((n : ℝ) + 1))
        (div_pos one_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos))
    choose V hFin hNe H hDens hNoDel using hStep
    exact @partite_hypergraph_removal_contra m k hk2 K hK_card hKne ε hε V hFin hNe H hDens hNoDel
  · have hkEq : k = 1 := by omega
    subst hkEq
    let ε₁ : ℝ := min ε 1
    have hε₁_pos : 0 < ε₁ := lt_min hε zero_lt_one
    refine ⟨ε₁ ^ m, pow_pos hε₁_pos m, fun V _ _ H hSimp ↦ ?_⟩
    by_cases hEx : ∃ e₀ ∈ K,
        ((H e₀).ncard : ℝ) ≤ ε * (Fintype.card (∀ u : e₀, V u.val) : ℝ)
    · rcases hEx with ⟨e₀, he₀K, he₀⟩
      refine ⟨fun e ↦ if e = e₀ then H e else ∅, fun e _ ↦ ?_, fun x ↦ ?_⟩
      · dsimp only
        split_ifs with h
        · subst h; exact he₀
        · simp only [Set.ncard_empty, Nat.cast_zero]
          exact mul_nonneg hε.le (Nat.cast_nonneg _)
      · exact ⟨e₀, he₀K, by simp⟩
    · exfalso
      push Not at hEx
      let S : ∀ t : Fin m, Set (V t) := fun t ↦
        if ({t} : Finset (Fin m)) ∈ K then
          {v | (fun u : ({t} : Finset (Fin m)) ↦
            (Finset.mem_singleton.mp u.property).symm ▸ v) ∈ H {t}}
        else
          Set.univ
      have hCardS_mem : ∀ t : Fin m, ({t} : Finset (Fin m)) ∈ K →
          (S t).ncard = (H {t}).ncard := by
        intro t ht
        let eT : V t ≃ (∀ u : ({t} : Finset (Fin m)), V u.val) :=
          { toFun := fun v u ↦ (Finset.mem_singleton.mp u.property).symm ▸ v
            invFun := fun f ↦ f ⟨t, Finset.mem_singleton_self t⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun f ↦ by
              funext ⟨u, hu⟩
              have hEq : u = t := Finset.mem_singleton.mp hu
              subst hEq; rfl }
        have hIm : H {t} = eT '' S t := by
          ext f
          simp only [Set.mem_image, S, ht, ↓reduceIte, Set.mem_ofPred_eq]
          constructor
          · intro hf
            refine ⟨eT.symm f, ?_, eT.apply_symm_apply f⟩
            change eT (eT.symm f) ∈ H {t}
            rwa [eT.apply_symm_apply f]
          · rintro ⟨v, hv, rfl⟩
            exact hv
        rw [hIm, Set.ncard_image_of_injective _ eT.injective]
      have hCardV : ∀ t : Fin m,
          Fintype.card (∀ u : ({t} : Finset (Fin m)), V u.val) = Fintype.card (V t) := by
        intro t
        refine Fintype.card_congr
          { toFun := fun f ↦ f ⟨t, Finset.mem_singleton_self t⟩
            invFun := fun v u ↦ (Finset.mem_singleton.mp u.property).symm ▸ v
            left_inv := fun f ↦ by
              funext ⟨u, hu⟩
              have hEq : u = t := Finset.mem_singleton.mp hu
              subst hEq; rfl
            right_inv := fun _ ↦ rfl }
      have hPiEq : {x : ∀ t, V t | ∀ e ∈ K, (fun t : e ↦ x t.val) ∈ H e} = Set.univ.pi S := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
        constructor
        · intro hx t
          dsimp only [S]
          split_ifs with ht
          · simp only [Set.mem_ofPred_eq]
            convert hx {t} ht using 1
            funext ⟨u, hu⟩
            have hEq : u = t := Finset.mem_singleton.mp hu
            subst hEq; rfl
          · trivial
        · intro hx e he
          obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp (hK_card e he)
          have h1 := hx t
          simp only [S, he, ↓reduceIte, Set.mem_ofPred_eq] at h1
          convert h1 using 1
          funext ⟨u, hu⟩
          have hEq : u = t := Finset.mem_singleton.mp hu
          subst hEq; rfl
      have hNcardPi : (Set.univ.pi S).ncard = ∏ t : Fin m, (S t).ncard := by
        have hFin : (Set.toFinite (Set.univ.pi S)).toFinset =
            Fintype.piFinset (fun t ↦ (Set.toFinite (S t)).toFinset) := by
          ext x
          simp only [Fintype.mem_piFinset, Set.Finite.mem_toFinset, Set.mem_univ_pi]
        rw [Set.ncard_eq_toFinset_card (Set.univ.pi S) (Set.toFinite _), hFin,
          Fintype.card_piFinset]
        exact Finset.prod_congr rfl fun t _ ↦
          (Set.ncard_eq_toFinset_card (S t) (Set.toFinite _)).symm
      have hS_ge : ∀ t : Fin m, ε₁ * (Fintype.card (V t) : ℝ) ≤ ((S t).ncard : ℝ) := by
        intro t
        by_cases ht : ({t} : Finset (Fin m)) ∈ K
        · rw [hCardS_mem t ht, ← hCardV t]
          exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
            (hEx {t} ht).le
        · simp only [S, ht, ↓reduceIte, Set.ncard_univ, Nat.card_eq_fintype_card]
          exact mul_le_of_le_one_left (Nat.cast_nonneg _) (min_le_right _ _)
      obtain ⟨e₀, he₀K⟩ := hKne
      obtain ⟨t₀, rfl⟩ := Finset.card_eq_one.mp (hK_card e₀ he₀K)
      have ht₀_lt : ε₁ * (Fintype.card (V t₀) : ℝ) < ((S t₀).ncard : ℝ) := by
        rw [hCardS_mem t₀ he₀K, ← hCardV t₀]
        exact lt_of_le_of_lt
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)) (hEx {t₀} he₀K)
      have hProdLt : ε₁ ^ m * (Fintype.card (∀ t, V t) : ℝ) <
          ({x : ∀ t, V t | ∀ e ∈ K, (fun t : e ↦ x t.val) ∈ H e}.ncard : ℝ) := by
        rw [hPiEq, hNcardPi, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod]
        have hPow : ε₁ ^ m = ∏ _t : Fin m, ε₁ := by simp
        rw [hPow, ← Finset.prod_mul_distrib]
        rw [← Finset.mul_prod_erase Finset.univ (fun t : Fin m ↦ ε₁ * (Fintype.card (V t) : ℝ))
          (Finset.mem_univ t₀),
          ← Finset.mul_prod_erase Finset.univ (fun t : Fin m ↦ ((S t).ncard : ℝ))
          (Finset.mem_univ t₀)]
        have hRest_le : ∏ t ∈ Finset.univ.erase t₀, (ε₁ * (Fintype.card (V t) : ℝ)) ≤
            ∏ t ∈ Finset.univ.erase t₀, ((S t).ncard : ℝ) :=
          Finset.prod_le_prod₀
            (fun t _ ↦ mul_nonneg hε₁_pos.le (Nat.cast_nonneg _))
            (fun t _ ↦ hS_ge t)
        have hRest_pos : 0 < ∏ t ∈ Finset.univ.erase t₀, (ε₁ * (Fintype.card (V t) : ℝ)) :=
          Finset.prod_pos fun t _ ↦ mul_pos hε₁_pos (Nat.cast_pos.mpr Fintype.card_pos)
        have hHead_pos : 0 < ((S t₀).ncard : ℝ) :=
          (mul_pos hε₁_pos (Nat.cast_pos.mpr Fintype.card_pos)).trans ht₀_lt
        calc (ε₁ * (Fintype.card (V t₀) : ℝ)) *
              ∏ t ∈ Finset.univ.erase t₀, (ε₁ * (Fintype.card (V t) : ℝ))
            < ((S t₀).ncard : ℝ) *
              ∏ t ∈ Finset.univ.erase t₀, (ε₁ * (Fintype.card (V t) : ℝ)) :=
                mul_lt_mul_of_pos_right ht₀_lt hRest_pos
          _ ≤ ((S t₀).ncard : ℝ) * ∏ t ∈ Finset.univ.erase t₀, ((S t).ncard : ℝ) :=
                mul_le_mul_of_nonneg_left hRest_le hHead_pos.le
      exact not_lt_of_ge hSimp hProdLt

/-- **Partite `k`-uniform hypergraph simplex removal lemma**: if an `m`-partite `k`-uniform
hypergraph has at most `δ ∏ |V_t|` complete `k`-simplices, then deleting at most `ε ∏_{t ∈ e} |V_t|`
edges from each `k`-part `e` destroys all complete `k`-simplices. -/
theorem partite_hypergraph_removal {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (V : Fin m → Type) [∀ t, Fintype (V t)] [∀ t, Nonempty (V t)]
        (H : ∀ e : Finset (Fin m), Set (∀ t : e, V t)),
        ({x : ∀ t, V t | ∀ e ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
            (fun t : e ↦ x t.val) ∈ H e}.ncard : ℝ) ≤
          δ * (Fintype.card (∀ t, V t) : ℝ) →
        ∃ D : ∀ e : Finset (Fin m), Set (∀ t : e, V t),
          (∀ e ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
            ((D e).ncard : ℝ) ≤ ε * (Fintype.card (∀ t : e, V t) : ℝ)) ∧
          ∀ x : ∀ t, V t, ∃ e ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
            (fun t : e ↦ x t.val) ∉ H e \ D e :=
  partite_hypergraph_removal_of_family hk1
    ((Finset.univ : Finset (Fin m)).powersetCard k)
    (fun _ he ↦ (Finset.mem_powersetCard.mp he).2)
    (by
      obtain ⟨e, he, hc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m)))
        (by simpa using hkm)
      exact ⟨e, Finset.mem_powersetCard.mpr ⟨he, hc⟩⟩)
    hε

end Removal

end LoebProduct
