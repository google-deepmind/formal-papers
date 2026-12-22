module

public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.Basic

import Mathlib.Tactic.Linarith

/-!
# Towers, Aperiodicity of Ergodic Automorphisms, and Induced Measurable Equivalences

This module develops foundational infrastructure for Rokhlin–Alpern tower constructions:
1. `MeasureTheory.IsTower` and `MeasureTheory.towerSet`: measurable tower bases of height `h ≥ 1`
   with pairwise disjoint forward iterates `T^[k] '' B` (`0 ≤ k < h`), tower measure identity,
   and nontrivial positive/negative witnesses.
2. `Ergodic.isAperiodic`: every ergodic measure-preserving measurable automorphism `T : X ≃ᵐ X` on
   a countably separated finite atomless space `(X, μ)` is aperiodic.
3. `MeasureTheory.exists_inducedMeasurableEquiv_of_exhaustive`: on any countably separated finite
   aperiodic system `(X, μ, T)`, every exhaustive measurable set `D` contains a co-null measurable
   subset `D₀ ⊆ D` avoiding the `T`-orbit saturation of any prescribed measurable null set on which
   Kakutani's first-return map restricts to a literal aperiodic measure-preserving
   `MeasurableEquiv` `S : D₀ ≃ᵐ D₀`.

## Main declarations

- `MeasureTheory.IsTower`, `MeasureTheory.towerSet`: tower predicate and total tower set.
- `MeasureTheory.IsTower.measurableSet`, `MeasureTheory.IsTower.measure_towerSet`: measurability
  and measure identity `μ (towerSet T B h) = h * μ B`.
- `Ergodic.isAperiodic`: ergodic automorphisms on finite atomless countably separated spaces are
  aperiodic.
- `MeasureTheory.exists_inducedMeasurableEquiv_of_exhaustive`: exact co-null Kakutani induced
  automorphism.

## References

* Valery V. Ryzhikov, *Slow convergences of ergodic averages*, arXiv:2211.06599 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal

namespace MeasureTheory

/-! ### 1. Towers and Basic API -/

section TowerAPI

variable {X : Type*} [MeasurableSpace X]

/-- A measurable set `B : Set X` is the base of a `T`-tower of height `h : ℕ` if `1 ≤ h` and
the forward iterates `T^[k] '' B` for `0 ≤ k < h` are pairwise disjoint. -/
def IsTower (T : X → X) (B : Set X) (h : ℕ) : Prop :=
  1 ≤ h ∧ MeasurableSet B ∧
    ∀ k₁ < h, ∀ k₂ < h, k₁ ≠ k₂ → Disjoint (T^[k₁] '' B) (T^[k₂] '' B)

lemma isTower_def (T : X → X) (B : Set X) (h : ℕ) :
    IsTower T B h ↔ 1 ≤ h ∧ MeasurableSet B ∧
      ∀ k₁ < h, ∀ k₂ < h, k₁ ≠ k₂ → Disjoint (T^[k₁] '' B) (T^[k₂] '' B) :=
  Iff.rfl

@[simp, grind =] lemma isTower_iff {T : X → X} {B : Set X} {h : ℕ} :
    IsTower T B h ↔ 1 ≤ h ∧ MeasurableSet B ∧
      ∀ k₁ < h, ∀ k₂ < h, k₁ ≠ k₂ → Disjoint (T^[k₁] '' B) (T^[k₂] '' B) :=
  Iff.rfl

omit [MeasurableSpace X] in
/-- The total set `⋃ k ∈ Finset.range h, T^[k] '' B` spanned by a `T`-tower of height `h`. -/
def towerSet (T : X → X) (B : Set X) (h : ℕ) : Set X :=
  ⋃ k ∈ Finset.range h, T^[k] '' B

omit [MeasurableSpace X] in
lemma towerSet_def (T : X → X) (B : Set X) (h : ℕ) :
    towerSet T B h = ⋃ k ∈ Finset.range h, T^[k] '' B :=
  rfl

omit [MeasurableSpace X] in
@[simp, grind =] lemma mem_towerSet_iff {T : X → X} {B : Set X} {h : ℕ} {x : X} :
    x ∈ towerSet T B h ↔ ∃ k < h, x ∈ T^[k] '' B := by
  simp [towerSet]

private lemma measurableEmbedding_iterate {Y : Type*} [MeasurableSpace Y] {f : Y → Y}
    (hf : MeasurableEmbedding f) (n : ℕ) : MeasurableEmbedding f^[n] :=
  Nat.rec MeasurableEmbedding.id (fun _ ih ↦ by simpa only [iterate_succ] using ih.comp hf) n

private lemma measurableEquiv_iterate_symm_apply {Y : Type*} [MeasurableSpace Y] (T : Y ≃ᵐ Y)
    (n : ℕ) (y : Y) : (T : Y → Y)^[n] ((T.symm : Y → Y)^[n] y) = y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply, ih (T.symm y), T.apply_symm_apply]

private lemma measurableEquiv_symm_iterate_apply {Y : Type*} [MeasurableSpace Y] (T : Y ≃ᵐ Y)
    (n : ℕ) (y : Y) : (T.symm : Y → Y)^[n] ((T : Y → Y)^[n] y) = y :=
  measurableEquiv_iterate_symm_apply T.symm n y

private lemma measurableEquiv_iterate_image_eq_preimage {Y : Type*} [MeasurableSpace Y]
    (T : Y ≃ᵐ Y) (n : ℕ) (B : Set Y) :
    (T : Y → Y)^[n] '' B = (T.symm : Y → Y)^[n] ⁻¹' B := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨(T.symm : Y → Y)^[n] y, hy, measurableEquiv_iterate_symm_apply T n y⟩⟩
  rintro ⟨z, hz, rfl⟩
  simpa only [mem_preimage, measurableEquiv_symm_iterate_apply] using hz

private lemma measurableSet_image_iterate {Y : Type*} [MeasurableSpace Y] (T : Y ≃ᵐ Y) (n : ℕ)
    {B : Set Y} (hB : MeasurableSet B) : MeasurableSet ((T : Y → Y)^[n] '' B) :=
  (measurableEmbedding_iterate T.measurableEmbedding n).measurableSet_image.mpr hB

private lemma measurePreserving_image_iterate {Y : Type*} [MeasurableSpace Y] {T : Y ≃ᵐ Y}
    {ν : Measure Y} (hT : MeasurePreserving T ν ν) {B : Set Y} (hB : MeasurableSet B) (n : ℕ) :
    ν ((T : Y → Y)^[n] '' B) = ν B := by
  rw [measurableEquiv_iterate_image_eq_preimage,
    ((hT.symm T).iterate n).measure_preimage hB.nullMeasurableSet]

lemma IsTower.measurableSet {T : X ≃ᵐ X} {B : Set X} {h : ℕ} (hB : IsTower T B h) :
    MeasurableSet (towerSet T B h) :=
  Finset.measurableSet_biUnion (Finset.range h) fun k _ ↦
    measurableSet_image_iterate T k hB.2.1

theorem IsTower.measure_towerSet {T : X ≃ᵐ X} {μ : Measure X} (hT : MeasurePreserving T μ μ)
    {B : Set X} {h : ℕ} (hB : IsTower T B h) :
    μ (towerSet T B h) = (h : ℝ≥0∞) * μ B := by
  rw [towerSet_def, measure_biUnion_finset
    (fun k₁ hk₁ k₂ hk₂ hne ↦
      hB.2.2 k₁ (Finset.mem_range.mp hk₁) k₂ (Finset.mem_range.mp hk₂) hne)
    (fun k _ ↦ measurableSet_image_iterate T k hB.2.1)]
  simp [measurePreserving_image_iterate hT hB.2.1]

/-- Positive witness for `IsTower`: `{0}` under `+ 1` on `Fin 3` forms a tower of height `3`. -/
theorem isTower_add_one_fin3_zero :
    IsTower (fun x : Fin 3 ↦ x + 1) ({0} : Set (Fin 3)) 3 := by
  refine ⟨by decide, MeasurableSet.singleton 0, fun k₁ hk₁ k₂ hk₂ hne ↦ ?_⟩
  interval_cases k₁ <;> interval_cases k₂ <;> simp_all

/-- Negative witness for `IsTower`: height `0` is never a valid tower. -/
theorem not_isTower_zero_empty :
    ¬ IsTower (fun x : Fin 3 ↦ x + 1) (∅ : Set (Fin 3)) 0 := by
  simp [IsTower]

/-- Negative witness for `IsTower`: `{true}` under `id` on `Bool` fails disjointness at height `2`.
-/
theorem not_isTower_id_bool_true :
    ¬ IsTower (id : Bool → Bool) ({true} : Set Bool) 2 := by
  intro ⟨_, _, hdisj⟩
  exact Set.disjoint_left.mp (hdisj 0 (by decide) 1 (by decide) (by decide))
    ⟨true, rfl, rfl⟩ ⟨true, rfl, rfl⟩

end TowerAPI

/-! ### 2. Ergodicity Implies Aperiodicity and Co-Null Induced Automorphisms -/

section ErgodicAperiodicAndInduced

private lemma measurableSet_eq_of_nat_bool {Y : Type*} [MeasurableSpace Y]
    (f : Y → ℕ → Bool) (hf_meas : Measurable f) (hf_inj : Injective f)
    {g₁ g₂ : Y → Y} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    MeasurableSet {y : Y | g₁ y = g₂ y} := by
  have hEq : {y : Y | g₁ y = g₂ y} = ⋂ k : ℕ,
      ((fun y ↦ f (g₁ y) k) ⁻¹' {true} ∩ (fun y ↦ f (g₂ y) k) ⁻¹' {true}) ∪
      ((fun y ↦ f (g₁ y) k) ⁻¹' {false} ∩ (fun y ↦ f (g₂ y) k) ⁻¹' {false}) := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_inter_iff, mem_preimage,
      mem_singleton_iff]
    refine ⟨fun hy k ↦ ?_, fun hy ↦ hf_inj (funext fun k ↦ ?_)⟩
    · rw [hy]; cases f (g₂ y) k <;> simp
    · specialize hy k; cases h1 : f (g₁ y) k <;> cases h2 : f (g₂ y) k <;> simp_all
  rw [hEq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.union ?_ ?_
  · exact (((measurable_pi_apply k).comp (hf_meas.comp hg₁)) (measurableSet_singleton true)).inter
      (((measurable_pi_apply k).comp (hf_meas.comp hg₂)) (measurableSet_singleton true))
  · exact (((measurable_pi_apply k).comp (hf_meas.comp hg₁)) (measurableSet_singleton false)).inter
      (((measurable_pi_apply k).comp (hf_meas.comp hg₂)) (measurableSet_singleton false))

/-- An ergodic measure-preserving automorphism `T : X ≃ᵐ X` on a countably separated finite
atomless measure space `(X, μ)` is automatically aperiodic. -/
theorem _root_.Ergodic.isAperiodic {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {T : X ≃ᵐ X} {μ : Measure X}
    [IsFiniteMeasure μ] [IsAtomless μ] (hT : Ergodic T μ) :
    IsAperiodic T μ := by
  obtain ⟨f, hf_meas, hf_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  rw [isAperiodic_iff]
  have hsub : {x : X | ∃ n : ℕ, 1 ≤ n ∧ (T : X → X)^[n] x = x} =
      ⋃ n : ℕ, {x : X | (T : X → X)^[n + 1] x = x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨n, hn1, hn⟩ ↦ ⟨n - 1, by rwa [Nat.sub_add_cancel hn1]⟩,
      fun ⟨n, hn⟩ ↦ ⟨n + 1, Nat.succ_pos n, hn⟩⟩
  rw [hsub, measure_iUnion_null_iff]
  intro n
  let P : Set X := {x : X | (T : X → X)^[n + 1] x = x}
  have hPm : MeasurableSet P :=
    measurableSet_eq_of_nat_bool f hf_meas hf_inj (T.measurable.iterate (n + 1)) measurable_id
  have hPinv : (T : X → X) ⁻¹' P = P := by
    ext x
    simp only [mem_preimage, P, mem_ofPred_eq]
    rw [← iterate_succ_apply, iterate_succ_apply']
    exact T.injective.eq_iff
  rcases hT.measure_self_or_compl_eq_zero hPm.nullMeasurableSet
      (Eventually.of_forall (Set.ext_iff.mp hPinv)) with h0 | hcompl
  · exact h0
  · by_contra hPpos
    have hPpos' : 0 < μ P := pos_iff_ne_zero.mpr hPpos
    have hPunv : μ P = μ Set.univ := by
      have hadd := measure_add_measure_compl hPm (μ := μ)
      rw [hcompl, add_zero] at hadd
      exact hadd
    have hdiv_pos : 0 < μ P / ((n + 2 : ℕ) : ℝ≥0∞) :=
      ENNReal.div_pos hPpos'.ne' (ENNReal.natCast_ne_top (n + 2))
    obtain ⟨C, hCm, hCP, hCpos, hCle⟩ := IsAtomless.exists_subset_measure_pos_le
      hPm hPpos' (measure_lt_top μ P) hdiv_pos
    let U : Set X := ⋃ k ∈ Finset.range (n + 1), (T : X → X)^[k] '' C
    have hUm : MeasurableSet U := Finset.measurableSet_biUnion (Finset.range (n + 1)) fun k _ ↦
      measurableSet_image_iterate T k hCm
    have hUinv : (T : X → X) ⁻¹' U = U := by
      have himg : (T : X → X) '' U = U := by
        ext y
        simp only [U, mem_image, mem_iUnion, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨k, hk, z, hzC, rfl⟩, rfl⟩
          rw [(iterate_succ_apply' T k z).symm]
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hk1 | hk1
          · obtain rfl : n = k := by omega
            exact ⟨0, Nat.succ_pos n, z, hzC, (hCP hzC).symm⟩
          · exact ⟨k + 1, hk1, z, hzC, rfl⟩
        · rintro ⟨k, hk, z, hzC, rfl⟩
          cases k with
          | zero =>
            refine ⟨(T : X → X)^[n] z, ⟨n, Nat.lt_succ_self n, z, hzC, rfl⟩, ?_⟩
            rw [(iterate_succ_apply' T n z).symm]
            exact hCP hzC
          | succ k =>
            exact ⟨(T : X → X)^[k] z, ⟨k, Nat.lt_of_succ_lt hk, z, hzC, rfl⟩,
              (iterate_succ_apply' T k z).symm⟩
      ext x
      simp only [mem_preimage]
      refine ⟨fun hx ↦ ?_, fun hx ↦ himg ▸ mem_image_of_mem T hx⟩
      rw [← himg] at hx
      rcases hx with ⟨y, hy, hyx⟩
      exact (T.injective hyx) ▸ hy
    rcases hT.measure_self_or_compl_eq_zero hUm.nullMeasurableSet
        (Eventually.of_forall (Set.ext_iff.mp hUinv)) with hU0 | hUcompl
    · have hCU : C ⊆ U := fun x hx ↦
        mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), x, hx, rfl⟩
      exact hCpos.ne' (le_antisymm (hU0 ▸ measure_mono hCU) bot_le)
    · have hUuniv : μ U = μ P := by
        have hadd := measure_add_measure_compl hUm (μ := μ)
        rw [hUcompl, add_zero] at hadd
        exact hadd.trans hPunv.symm
      have hUle : μ U ≤ ((n + 1 : ℕ) : ℝ≥0∞) * μ C := by
        calc
          μ U ≤ ∑ k ∈ Finset.range (n + 1), μ ((T : X → X)^[k] '' C) :=
            measure_biUnion_finset_le _ _
          _ = ∑ _k ∈ Finset.range (n + 1), μ C := Finset.sum_congr rfl fun k _ ↦
              measurePreserving_image_iterate hT.toMeasurePreserving hCm k
          _ = ((n + 1 : ℕ) : ℝ≥0∞) * μ C := by simp
      have hUlt : μ U < μ P := by
        have hCle' : μ C * ((n + 2 : ℕ) : ℝ≥0∞) ≤ μ P := ENNReal.mul_le_of_le_div hCle
        have hmul1 : μ U * ((n + 2 : ℕ) : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) * μ P := calc
          μ U * ((n + 2 : ℕ) : ℝ≥0∞)
              ≤ (((n + 1 : ℕ) : ℝ≥0∞) * μ C) * ((n + 2 : ℕ) : ℝ≥0∞) :=
                mul_le_mul_left hUle ((n + 2 : ℕ) : ℝ≥0∞)
          _ = ((n + 1 : ℕ) : ℝ≥0∞) * (μ C * ((n + 2 : ℕ) : ℝ≥0∞)) := mul_assoc _ _ _
          _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) * μ P := mul_le_mul_right hCle' ((n + 1 : ℕ) : ℝ≥0∞)
        have hmul2 : ((n + 1 : ℕ) : ℝ≥0∞) * μ P < μ P * ((n + 2 : ℕ) : ℝ≥0∞) := by
          rw [mul_comm ((n + 1 : ℕ) : ℝ≥0∞) (μ P)]
          exact ENNReal.mul_lt_mul_right hPpos'.ne' (measure_ne_top μ P)
            (Nat.cast_lt.mpr (Nat.lt_succ_self (n + 1)))
        by_contra hnot
        have hEq : μ U * ((n + 2 : ℕ) : ℝ≥0∞) = μ P * ((n + 2 : ℕ) : ℝ≥0∞) := by
          rw [le_antisymm (hUuniv ▸ le_rfl) (le_of_not_gt hnot)]
        exact (lt_of_le_of_lt hmul1 hmul2).ne hEq
      exact hUlt.ne hUuniv

private lemma measure_orbitSaturation_eq_zero {X : Type*} [MeasurableSpace X]
    {T : X ≃ᵐ X} {μ : Measure X} (hT : MeasurePreserving T μ μ)
    {N : Set X} (hNm : MeasurableSet N) (hN0 : μ N = 0) :
    μ (orbitSaturation T N) = 0 := by
  rw [orbitSaturation_def]
  exact measure_union_null
    (measure_iUnion_null fun n ↦ (measurePreserving_image_iterate hT hNm n).trans hN0)
    (measure_iUnion_null fun n ↦ (measurePreserving_image_iterate (hT.symm T) hNm n).trans hN0)

private lemma mem_orbitSaturation_iterate_iff {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    (N : Set X) (x : X) (k : ℕ) :
    (T : X → X)^[k] x ∈ orbitSaturation T N ↔ x ∈ orbitSaturation T N := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    exact (Set.ext_iff.mp (preimage_orbitSaturation T N) ((T : X → X)^[k] x)).trans ih

private lemma mem_orbitSaturation_symm_iterate_iff {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    (N : Set X) (x : X) (k : ℕ) :
    (T.symm : X → X)^[k] x ∈ orbitSaturation T N ↔ x ∈ orbitSaturation T N := by
  have h := mem_orbitSaturation_iterate_iff T N ((T.symm : X → X)^[k] x) k
  rw [measurableEquiv_iterate_symm_apply T k x] at h
  exact h.symm

/-- Given an exhaustive measurable set `D` and an auxiliary measurable null set `Nextra` for a
countably separated finite aperiodic system `(X, μ, T)`, there exists a measurable co-null subset
`D₀ ⊆ D` (`μ (D \ D₀) = 0`) avoiding `orbitSaturation T Nextra` on which Kakutani's induced
transformation restricts to a literal measure-preserving aperiodic `MeasurableEquiv`
`S : D₀ ≃ᵐ D₀` with exact return-time accounting. -/
theorem exists_inducedMeasurableEquiv_of_exhaustive {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {T : X ≃ᵐ X} {μ : Measure X}
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) [IsAperiodic T μ]
    {D : Set X} (hDm : MeasurableSet D) (hDexh : IsExhaustiveSet T μ D)
    {Nextra : Set X} (hNextra_m : MeasurableSet Nextra) (hNextra_zero : μ Nextra = 0) :
    ∃ (D₀ : Set X) (_hD₀m : MeasurableSet D₀) (S : D₀ ≃ᵐ D₀),
      D₀ ⊆ D ∧
      Disjoint D₀ (orbitSaturation T Nextra) ∧
      μ (D \ D₀) = 0 ∧
      IsExhaustiveSet T μ D₀ ∧
      MeasurePreserving S (μ.comap (Subtype.val : D₀ → X)) (μ.comap Subtype.val) ∧
      IsAperiodic S (μ.comap (Subtype.val : D₀ → X)) ∧
      (∀ x : D₀, 1 ≤ (firstReturnTime T D x.val).toNat ∧
        firstReturnTime T D x.val = ((firstReturnTime T D x.val).toNat : ℕ∞) ∧
        (S x).val = (T : X → X)^[(firstReturnTime T D x.val).toNat] x.val ∧
        (∀ m : ℕ, 1 ≤ m → m < (firstReturnTime T D x.val).toNat → (T : X → X)^[m] x.val ∉ D)) := by
  obtain ⟨f, hf_meas, hf_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let Dfwd : Set X := {x ∈ D | firstReturnTime T D x ≠ ⊤}
  let Dbwd : Set X := {y ∈ D | firstReturnTime T.symm D y ≠ ⊤}
  have hDfwd_m : MeasurableSet Dfwd :=
    hDm.inter (measurable_firstReturnTime T.measurable hDm (measurableSet_singleton ⊤)).compl
  have hDbwd_m : MeasurableSet Dbwd :=
    hDm.inter (measurable_firstReturnTime T.symm.measurable hDm (measurableSet_singleton ⊤)).compl
  let N₀ : Set X := Nextra ∪ ((D \ Dfwd) ∪ (D \ Dbwd))
  have hN₀m : MeasurableSet N₀ := hNextra_m.union ((hDm.diff hDfwd_m).union (hDm.diff hDbwd_m))
  have hN₀_zero : μ N₀ = 0 := by
    refine measure_union_null hNextra_zero (measure_union_null ?_ ?_)
    · rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hT.ae_firstReturnTime_ne_top hDm.nullMeasurableSet] with x hx hmem
      exact hx hmem.1 (by simpa [Dfwd, hmem.1] using hmem.2)
    · rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [(hT.symm T).ae_firstReturnTime_ne_top hDm.nullMeasurableSet]
        with y hy hmem
      exact hy hmem.1 (by simpa [Dbwd, hmem.1] using hmem.2)
  let Nsat : Set X := orbitSaturation T N₀
  have hNsat_m : MeasurableSet Nsat := measurableSet_orbitSaturation T hN₀m
  have hNsat_zero : μ Nsat = 0 := measure_orbitSaturation_eq_zero hT hN₀m hN₀_zero
  let D₀ : Set X := D \ Nsat
  have hD₀m : MeasurableSet D₀ := hDm.diff hNsat_m
  have hD₀_sub : D₀ ⊆ D := Set.sdiff_subset
  have hD₀_disj : Disjoint D₀ (orbitSaturation T Nextra) :=
    disjoint_sdiff_self_left.mono_right (orbitSaturation_mono T subset_union_left)
  have hD_diff : μ (D \ D₀) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) hNsat_zero
    by_contra hxN
    exact hx.2 ⟨hx.1, hxN⟩
  have hfwd_spec : ∀ x ∈ D₀,
      1 ≤ (firstReturnTime T D x).toNat ∧
      firstReturnTime T D x = ((firstReturnTime T D x).toNat : ℕ∞) ∧
      (T : X → X)^[(firstReturnTime T D x).toNat] x ∈ D₀ ∧
      (∀ m : ℕ, 1 ≤ m → m < (firstReturnTime T D x).toNat → (T : X → X)^[m] x ∉ D) := by
    intro x hx
    have hxDfwd : x ∈ Dfwd := by
      by_contra hnot
      exact hx.2 (subset_orbitSaturation T N₀ (Or.inr (Or.inl ⟨hx.1, hnot⟩)))
    have hne : firstReturnTime T D x ≠ ⊤ := hxDfwd.2
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have htoNat : (firstReturnTime T D x).toNat = n := by rw [← hn, ENat.toNat_natCast]
    rw [htoNat, ← hn]
    obtain ⟨hn1, hnD, hnmin⟩ := firstReturnTime_eq_nat_iff.mp hn.symm
    refine ⟨hn1, rfl, ⟨hnD, ?_⟩, hnmin⟩
    rw [mem_orbitSaturation_iterate_iff]
    exact hx.2
  have hbwd_spec : ∀ y ∈ D₀,
      1 ≤ (firstReturnTime T.symm D y).toNat ∧
      firstReturnTime T.symm D y = ((firstReturnTime T.symm D y).toNat : ℕ∞) ∧
      (T.symm : X → X)^[(firstReturnTime T.symm D y).toNat] y ∈ D₀ ∧
      (∀ m : ℕ, 1 ≤ m → m < (firstReturnTime T.symm D y).toNat → (T.symm : X → X)^[m] y ∉ D) := by
    intro y hy
    have hyDbwd : y ∈ Dbwd := by
      by_contra hnot
      exact hy.2 (subset_orbitSaturation T N₀ (Or.inr (Or.inr ⟨hy.1, hnot⟩)))
    have hne : firstReturnTime T.symm D y ≠ ⊤ := hyDbwd.2
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    have htoNat : (firstReturnTime T.symm D y).toNat = m := by rw [← hm, ENat.toNat_natCast]
    rw [htoNat, ← hm]
    obtain ⟨hm1, hmD, hmmin⟩ := firstReturnTime_eq_nat_iff.mp hm.symm
    refine ⟨hm1, rfl, ⟨hmD, ?_⟩, hmmin⟩
    rw [mem_orbitSaturation_symm_iterate_iff]
    exact hy.2
  have hret_eq : ∀ x ∈ D₀, firstReturnTime T D₀ x = firstReturnTime T D x := by
    intro x hx
    obtain ⟨hn1, hn_eq, hnD₀, hnmin⟩ := hfwd_spec x hx
    rw [hn_eq, firstReturnTime_eq_nat_iff]
    exact ⟨hn1, hnD₀, fun m hm1 hmn hmem ↦ hnmin m hm1 hmn (hD₀_sub hmem)⟩
  have hret_symm_eq : ∀ y ∈ D₀, firstReturnTime T.symm D₀ y = firstReturnTime T.symm D y := by
    intro y hy
    obtain ⟨hm1, hm_eq, hmD₀, hmmin⟩ := hbwd_spec y hy
    rw [hm_eq, firstReturnTime_eq_nat_iff]
    exact ⟨hm1, hmD₀, fun k hk1 hkm hmem ↦ hmmin k hk1 hkm (hD₀_sub hmem)⟩
  have hind_fwd : ∀ x ∈ D₀, inducedMap T D₀ x =
      (T : X → X)^[(firstReturnTime T D x).toNat] x := by
    intro x hx
    obtain ⟨_, hn_eq, _, _⟩ := hfwd_spec x hx
    exact inducedMap_of_firstReturnTime_eq_nat ((hret_eq x hx).trans hn_eq)
  have hind_bwd : ∀ y ∈ D₀, inducedMap T.symm D₀ y =
      (T.symm : X → X)^[(firstReturnTime T.symm D y).toNat] y := by
    intro y hy
    obtain ⟨_, hm_eq, _, _⟩ := hbwd_spec y hy
    exact inducedMap_of_firstReturnTime_eq_nat ((hret_symm_eq y hy).trans hm_eq)
  have hleft : ∀ x ∈ D₀, inducedMap T.symm D₀ (inducedMap T D₀ x) = x := by
    intro x hx
    obtain ⟨hn1, _, hnD₀, hnmin⟩ := hfwd_spec x hx
    set n := (firstReturnTime T D x).toNat
    have hy : (T : X → X)^[n] x ∈ D₀ := hnD₀
    have hret_y : firstReturnTime T.symm D ((T : X → X)^[n] x) = (n : ℕ∞) := by
      rw [firstReturnTime_eq_nat_iff]
      refine ⟨hn1, ?_, fun k hk1 hkn hmem ↦ ?_⟩
      · rw [measurableEquiv_symm_iterate_apply]
        exact hx.1
      · have hsub : n = (n - k) + k := (Nat.sub_add_cancel hkn.le).symm
        have hstep : (T.symm : X → X)^[k] ((T : X → X)^[n] x) = (T : X → X)^[n - k] x := by
          conv_lhs => rw [hsub, add_comm, iterate_add_apply, measurableEquiv_symm_iterate_apply]
        rw [hstep] at hmem
        exact hnmin (n - k) (by omega) (by omega) hmem
    rw [hind_fwd x hx, hind_bwd ((T : X → X)^[n] x) hy, hret_y, ENat.toNat_natCast,
      measurableEquiv_symm_iterate_apply]
  have hright : ∀ y ∈ D₀, inducedMap T D₀ (inducedMap T.symm D₀ y) = y := by
    intro y hy
    obtain ⟨hm1, _, hmD₀, hmmin⟩ := hbwd_spec y hy
    set m := (firstReturnTime T.symm D y).toNat
    have hx : (T.symm : X → X)^[m] y ∈ D₀ := hmD₀
    have hret_x : firstReturnTime T D ((T.symm : X → X)^[m] y) = (m : ℕ∞) := by
      rw [firstReturnTime_eq_nat_iff]
      refine ⟨hm1, ?_, fun k hk1 hkm hmem ↦ ?_⟩
      · rw [measurableEquiv_iterate_symm_apply]
        exact hy.1
      · have hsub : m = (m - k) + k := (Nat.sub_add_cancel hkm.le).symm
        have hstep : (T : X → X)^[k] ((T.symm : X → X)^[m] y) = (T.symm : X → X)^[m - k] y := by
          conv_lhs => rw [hsub, add_comm, iterate_add_apply, measurableEquiv_iterate_symm_apply]
        rw [hstep] at hmem
        exact hmmin (m - k) (by omega) (by omega) hmem
    rw [hind_bwd y hy, hind_fwd ((T.symm : X → X)^[m] y) hx, hret_x, ENat.toNat_natCast,
      measurableEquiv_iterate_symm_apply]
  let S : D₀ ≃ᵐ D₀ :=
    { toFun := fun x ↦ ⟨inducedMap T D₀ x.val, mapsTo_inducedMap (T : X → X) D₀ x.property⟩
      invFun := fun y ↦ ⟨inducedMap T.symm D₀ y.val, mapsTo_inducedMap (T.symm : X →
          X) D₀ y.property⟩
      left_inv := fun x ↦ Subtype.ext (hleft x.val x.property)
      right_inv := fun y ↦ Subtype.ext (hright y.val y.property)
      measurable_toFun :=
        ((measurable_inducedMap T.measurable hD₀m).comp measurable_subtypeVal).subtype_mk
      measurable_invFun :=
        ((measurable_inducedMap T.symm.measurable hD₀m).comp measurable_subtypeVal).subtype_mk }
  have hExh_D₀ : IsExhaustiveSet T μ D₀ := by
    rw [isExhaustiveSet_iff_measure_compl_orbitSaturation_eq_zero hT]
    refine ⟨hD₀m, ?_⟩
    have hsub_compl : Set.univ \ orbitSaturation T D₀ ⊆
        (Set.univ \ orbitSaturation T D) ∪ Nsat := by
      intro x ⟨_, hxD₀⟩
      by_cases hxN : x ∈ Nsat
      · exact Or.inr hxN
      · refine Or.inl ⟨trivial, fun hxD ↦ hxD₀ ?_⟩
        simp only [mem_orbitSaturation_iff] at hxD ⊢
        rcases hxD with ⟨n, hnD⟩ | ⟨n, hnD⟩
        · refine Or.inl ⟨n, hnD, fun hnN ↦ hxN ?_⟩
          rwa [mem_orbitSaturation_iterate_iff] at hnN
        · refine Or.inr ⟨n, hnD, fun hnN ↦ hxN ?_⟩
          rwa [mem_orbitSaturation_symm_iterate_iff] at hnN
    exact measure_mono_null hsub_compl (measure_union_null
      ((isExhaustiveSet_iff_measure_compl_orbitSaturation_eq_zero hT).mp hDexh).2 hNsat_zero)
  let μ₀ : Measure D₀ := μ.comap (Subtype.val : D₀ → X)
  have hemb : MeasurableEmbedding (Subtype.val : D₀ → X) := MeasurableEmbedding.subtypeVal hD₀m
  have hSmp : MeasurePreserving S μ₀ μ₀ := by
    refine ⟨S.measurable, ?_⟩
    have hmap_val : Measure.map (Subtype.val : D₀ → X) μ₀ = μ.restrict D₀ := by
      simpa [μ₀, Subtype.range_val] using hemb.map_comap μ
    apply hemb.map_injective
    have hcomm : (Subtype.val : D₀ → X) ∘ S = inducedMap T D₀ ∘ (Subtype.val : D₀ → X) := rfl
    rw [Measure.map_map hemb.measurable S.measurable, hcomm,
      ← Measure.map_map (measurable_inducedMap T.measurable hD₀m) hemb.measurable, hmap_val,
      (hT.inducedMap_restrict hD₀m).map_eq]
  have hSaper : IsAperiodic S μ₀ := by
    rw [isAperiodic_iff]
    let PerS : Set D₀ := {x : D₀ | ∃ p : ℕ, 1 ≤ p ∧ (S : D₀ → D₀)^[p] x = x}
    have hper_sub : (Subtype.val : D₀ → X) '' PerS ⊆
        {z : X | ∃ n : ℕ, 1 ≤ n ∧ (T : X → X)^[n] z = z} := by
      rintro _ ⟨x, ⟨p, hp1, hp⟩, rfl⟩
      have hiter : ∀ k : ℕ, ∃ N : ℕ, k ≤ N ∧ ((S : D₀ → D₀)^[k] x).val = (T : X → X)^[N] x.val := by
        intro k
        induction k with
        | zero => exact ⟨0, le_rfl, rfl⟩
        | succ k ih =>
          obtain ⟨N, hNk, hSk⟩ := ih
          set y : D₀ := (S : D₀ → D₀)^[k] x
          obtain ⟨m1, _, _, _⟩ := hfwd_spec y.val y.property
          set m := (firstReturnTime T D y.val).toNat
          refine ⟨m + N, by omega, ?_⟩
          rw [iterate_succ_apply', iterate_add_apply, ← hSk]
          exact hind_fwd y.val y.property
      obtain ⟨N, hNp, hSN⟩ := hiter p
      refine ⟨N, hp1.trans hNp, ?_⟩
      have hval : ((S : D₀ → D₀)^[p] x).val = x.val := congrArg Subtype.val hp
      exact hSN.symm.trans hval
    have hmeas_per : MeasurableSet PerS := by
      have hEq : PerS = ⋃ p : ℕ, ⋃ (_ : 1 ≤ p), {x : D₀ | (S : D₀ → D₀)^[p] x = x} := by
        ext x; simp [PerS]
      rw [hEq]
      exact MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_eq_of_nat_bool (f ∘ Subtype.val) (hf_meas.comp measurable_subtypeVal)
          (hf_inj.comp Subtype.val_injective) (S.measurable.iterate p) measurable_id
    have hzero : μ₀ PerS = 0 := by
      have hpre : (Subtype.val : D₀ → X) ⁻¹' ((Subtype.val : D₀ → X) '' PerS) = PerS :=
        Set.preimage_image_eq PerS Subtype.val_injective
      dsimp only [μ₀]
      rw [← hpre, hemb.comap_apply]
      exact measure_mono_null
        ((Set.image_preimage_subset Subtype.val ((Subtype.val : D₀ → X) '' PerS)).trans hper_sub)
        (isAperiodic_iff.mp ‹IsAperiodic T μ›)
    exact hzero
  refine ⟨D₀, hD₀m, S, hD₀_sub, hD₀_disj, hD_diff, hExh_D₀, hSmp, hSaper, fun x ↦ ?_⟩
  obtain ⟨hn1, hn_eq, _, hnmin⟩ := hfwd_spec x.val x.property
  exact ⟨hn1, hn_eq, hind_fwd x.val x.property, hnmin⟩

end ErgodicAperiodicAndInduced

end MeasureTheory
