module

public import PaperLib.Combinatorics.HypergraphRegularity.LoebIndependence

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Inductive Counting Lemma in Loeb Product Spaces

This module defines partition atoms, conditional densities, and proves the inductive counting
lemma (`counting_lemma`) across partition levels in Loeb product spaces.

## Main declarations

* `HypergraphRegularity.Loeb.atomSet`: level-`j` atom supported on coordinate set `T`.
* `HypergraphRegularity.Loeb.cellCondExp`: clamped conditional probability of a partition cell.
* `HypergraphRegularity.Loeb.atomDensity`: conditional density of a cell inside its lower atom.
* `HypergraphRegularity.Loeb.counting_lemma`: inductive counting lemma across partition levels.
-/

open Set Finset Filter MeasureTheory
open scoped ENNReal Topology

namespace HypergraphRegularity.Loeb

/-! ### Section 3: Partition Atoms and the Inductive Counting Lemma -/

public section

/-- Nonempty subsets of `T` of cardinality at most `j`. -/
def subSets {k : ℕ} (j : ℕ) (T : Finset (Fin k)) : Finset (Finset (Fin k)) :=
  T.powerset.filter (fun t ↦ 1 ≤ t.card ∧ t.card ≤ j)

@[simp]
theorem mem_subSets {k : ℕ} {j : ℕ} {T t : Finset (Fin k)} :
    t ∈ subSets j T ↔ t ⊆ T ∧ 1 ≤ t.card ∧ t.card ≤ j := by
  simp [subSets]

@[simp]
theorem subSets_zero {k : ℕ} (T : Finset (Fin k)) : subSets 0 T = ∅ := by
  ext t
  simp only [mem_subSets, Finset.notMem_empty, iff_false]
  omega

theorem subSets_mono_left {k : ℕ} {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) (T : Finset (Fin k)) :
    subSets j₁ T ⊆ subSets j₂ T := by
  intro t ht
  rw [mem_subSets] at ht ⊢
  exact ⟨ht.1, ht.2.1, ht.2.2.trans hj⟩

theorem subSets_mono_right {k : ℕ} (j : ℕ) {S T : Finset (Fin k)} (hST : S ⊆ T) :
    subSets j S ⊆ subSets j T := by
  intro t ht
  rw [mem_subSets] at ht ⊢
  exact ⟨ht.1.trans hST, ht.2⟩

/-- The single partition cell at subset `s` assigned color `c s`. -/
def atomCell {k : ℕ} {N : ℕ → ℕ} {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (c : ∀ s : Finset (Fin k), Fin (M s.card)) (s : Finset (Fin k)) :
    Set (UltraSpace k N) :=
  π s ⁻¹' {c s}

/-- The level-`j` atom supported on coordinate set `T` for color assignment `c`. -/
def atomSet {k : ℕ} {N : ℕ → ℕ} {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (c : ∀ s : Finset (Fin k), Fin (M s.card)) (j : ℕ) (T : Finset (Fin k)) :
    Set (UltraSpace k N) :=
  ⋂ t ∈ subSets j T, atomCell π c t

/-- The clamped conditional probability `p_{s, c_val} = μ[1_{π s ⁻¹' {c_val}} | lowerSigma s]`. -/
noncomputable def cellCondExp {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (s : Finset (Fin k)) (c_val : Fin (M s.card)) : UltraSpace k N → ℝ :=
  unitCondExp hN s ((π s ⁻¹' {c_val}).indicator (fun _ ↦ (1 : ℝ)))

/-- The conditional density of `atomCell π c s` inside the strict lower atom
`atomSet π c (s.card - 1) s`. -/
noncomputable def atomDensity {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (c : ∀ s : Finset (Fin k), Fin (M s.card)) (s : Finset (Fin k)) : ℝ :=
  if loebMeasure hN (atomSet π c (s.card - 1) s) = 0 then 0
  else (loebMeasure hN (atomCell π c s ∩ atomSet π c (s.card - 1) s)).toReal /
    (loebMeasure hN (atomSet π c (s.card - 1) s)).toReal

/-- Product of `atomDensity` over all nonempty subsets of `T` of size `≤ j`. -/
noncomputable def atomProd {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (c : ∀ s : Finset (Fin k), Fin (M s.card)) (j : ℕ) (T : Finset (Fin k)) : ℝ :=
  ∏ t ∈ subSets j T, atomDensity hN π c t

/-- Product of `atomDensity` over `subSets j T \ subSets j S`. -/
noncomputable def atomDiffProd {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (c : ∀ s : Finset (Fin k), Fin (M s.card)) (j : ℕ) (T S : Finset (Fin k)) : ℝ :=
  ∏ t ∈ subSets j T \ subSets j S, atomDensity hN π c t

theorem atomCell_def {k : ℕ} {N : ℕ → ℕ} {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (c : ∀ s : Finset (Fin k), Fin (M s.card)) (s : Finset (Fin k)) :
    atomCell π c s = π s ⁻¹' {c s} := by
  rfl

theorem atomSet_def {k : ℕ} {N : ℕ → ℕ} {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (c : ∀ s : Finset (Fin k), Fin (M s.card)) (j : ℕ) (T : Finset (Fin k)) :
    atomSet π c j T = ⋂ t ∈ subSets j T, atomCell π c t := by
  rfl

theorem cellCondExp_def {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (s : Finset (Fin k)) (c_val : Fin (M s.card)) :
    cellCondExp hN π s c_val =
      unitCondExp hN s ((π s ⁻¹' {c_val}).indicator (fun _ ↦ (1 : ℝ))) := by
  rfl

theorem atomDensity_def {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (c : ∀ s : Finset (Fin k), Fin (M s.card)) (s : Finset (Fin k)) :
    atomDensity hN π c s =
      if loebMeasure hN (atomSet π c (s.card - 1) s) = 0 then 0
      else (loebMeasure hN (atomCell π c s ∩ atomSet π c (s.card - 1) s)).toReal /
        (loebMeasure hN (atomSet π c (s.card - 1) s)).toReal := by
  rfl

theorem atomProd_def {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (c : ∀ s : Finset (Fin k), Fin (M s.card)) (j : ℕ) (T : Finset (Fin k)) :
    atomProd hN π c j T = ∏ t ∈ subSets j T, atomDensity hN π c t := by
  rfl

theorem atomDiffProd_def {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (c : ∀ s : Finset (Fin k), Fin (M s.card)) (j : ℕ) (T S : Finset (Fin k)) :
    atomDiffProd hN π c j T S =
      ∏ t ∈ subSets j T \ subSets j S, atomDensity hN π c t := by
  rfl

@[simp]
theorem atomDiffProd_empty_right {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (c : ∀ s : Finset (Fin k), Fin (M s.card)) (j : ℕ) (T : Finset (Fin k)) :
    atomDiffProd hN π c j T ∅ = atomProd hN π c j T := by
  have hempty : subSets (k := k) j ∅ = ∅ := by
    ext t
    simp only [mem_subSets, Finset.subset_empty, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, h1, _⟩
    simp at h1
  simp [atomDiffProd, atomProd, hempty]

theorem measurable_cellCondExp {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (s : Finset (Fin k)) (c_val : Fin (M s.card)) :
    Measurable[lowerSigma s] (cellCondExp hN π s c_val) := by
  exact measurable_unitCondExp hN s _

theorem cellCondExp_mem_Icc {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (s : Finset (Fin k)) (c_val : Fin (M s.card)) (x : UltraSpace k N) :
    cellCondExp hN π s c_val x ∈ Set.Icc (0 : ℝ) 1 := by
  exact unitCondExp_mem_Icc hN s _ x

@[simp]
theorem atomSet_zero {k : ℕ} {N : ℕ → ℕ} {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (c : ∀ s : Finset (Fin k), Fin (M s.card)) (T : Finset (Fin k)) :
    atomSet π c 0 T = Set.univ := by
  simp [atomSet]

@[simp]
theorem atomSet_empty_coord {k : ℕ} {N : ℕ → ℕ} {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (c : ∀ s : Finset (Fin k), Fin (M s.card)) (j : ℕ) :
    atomSet π c j ∅ = Set.univ := by
  have hsub : subSets (k := k) j ∅ = ∅ := by
    ext t
    simp only [mem_subSets, Finset.subset_empty, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, h1, _⟩
    simp at h1
  simp [atomSet, hsub]

theorem atomDensity_mem_Icc {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (c : ∀ s : Finset (Fin k), Fin (M s.card)) (s : Finset (Fin k)) :
    atomDensity hN π c s ∈ Set.Icc (0 : ℝ) 1 := by
  unfold atomDensity
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < (loebMeasure hN (atomSet π c (s.card - 1) s)).toReal :=
      ENNReal.toReal_pos h0 (measure_ne_top _ _)
    refine ⟨div_nonneg ENNReal.toReal_nonneg hpos.le, ?_⟩
    rw [div_le_one hpos]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_right)

theorem atomDensity_card_one {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (c : ∀ s : Finset (Fin k), Fin (M s.card)) {s : Finset (Fin k)} (hs : s.card = 1) :
    atomDensity hN π c s = (loebMeasure hN (atomCell π c s)).toReal := by
  unfold atomDensity
  rw [hs]
  simp only [Nat.sub_self, atomSet_zero, measure_univ, one_ne_zero, ↓reduceIte, Set.inter_univ,
    ENNReal.toReal_one, div_one]

theorem atomProd_eq_mul_atomDiffProd {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (c : ∀ s : Finset (Fin k), Fin (M s.card)) (j : ℕ) {S T : Finset (Fin k)} (hST : S ⊆ T) :
    atomProd hN π c j T = atomProd hN π c j S * atomDiffProd hN π c j T S := by
  unfold atomProd atomDiffProd
  rw [mul_comm]
  exact (Finset.prod_sdiff (subSets_mono_right j hST)).symm

theorem atomProd_nonneg {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (c : ∀ s : Finset (Fin k), Fin (M s.card)) (j : ℕ) (T : Finset (Fin k)) :
    0 ≤ atomProd hN π c j T :=
  Finset.prod_nonneg fun t _ ↦ (atomDensity_mem_Icc hN π c t).1

theorem atomDiffProd_mem_Icc {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (c : ∀ s : Finset (Fin k), Fin (M s.card)) (j : ℕ) (T S : Finset (Fin k)) :
    atomDiffProd hN π c j T S ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun t _ ↦ (atomDensity_mem_Icc hN π c t).1,
   Finset.prod_le_one₀ (fun t _ ↦ (atomDensity_mem_Icc hN π c t).1)
     (fun t _ ↦ (atomDensity_mem_Icc hN π c t).2)⟩

theorem measurableSet_atomSet {k : ℕ} {N : ℕ → ℕ} {M : ℕ → ℕ} {j : ℕ}
    {π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card)}
    (hπ : ∀ s c_val, 1 ≤ s.card → s.card ≤ j → π s ⁻¹' {c_val} ∈ internalAlgebra s)
    (c : ∀ s : Finset (Fin k), Fin (M s.card)) (T : Finset (Fin k)) :
    MeasurableSet[coordSigma T] (atomSet π c j T) := by
  refine Finset.measurableSet_biInter _ fun t ht ↦ ?_
  rw [mem_subSets] at ht
  exact coordSigma_mono ht.1 _
    (measurableSet_coordSigma_of_mem_internalAlgebra (hπ t (c t) ht.2.1 ht.2.2))

private lemma indicator_biInter_one {α ι : Type*} (I : Finset ι) (A : ι → Set α) (x : α) :
    (⋂ i ∈ I, A i).indicator (fun _ ↦ (1 : ℝ)) x =
      ∏ i ∈ I, (A i).indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ ⋂ i ∈ I, A i
  · rw [Set.indicator_of_mem hx]
    symm
    refine Finset.prod_eq_one fun i hi ↦ ?_
    rw [Set.indicator_of_mem (Set.mem_iInter₂.mp hx i hi)]
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_iInter, not_forall] at hx
    obtain ⟨i, hi, hni⟩ := hx
    symm
    exact Finset.prod_eq_zero hi (Set.indicator_of_notMem hni _)

/-- **Inductive Counting Lemma**: if an atom satisfies the lower density bound `δ` and the `L¹`
conditional-expectation error bound `γ` up to level `j`, then every bounded `coordSigma S`-weighted
integral over `atomSet π c j T` factorizes through `atomSet π c j S` up to error
`R j * atomProd hN π c j T`. -/
theorem counting_lemma {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) {M : ℕ → ℕ}
    (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (c : ∀ s : Finset (Fin k), Fin (M s.card))
    (R δ γ : ℕ → ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hπ : ∀ s c_val, 1 ≤ s.card → s.card ≤ j → π s ⁻¹' {c_val} ∈ internalAlgebra s)
    (hR_pos : ∀ l, 1 ≤ l → l ≤ j → 0 ≤ R l ∧ R l ≤ 1)
    (hδ_le : ∀ l, 2 ≤ l → l ≤ j → 0 < δ l ∧ δ l ≤ 1)
    (hγ_nonneg : ∀ l, 2 ≤ l → l ≤ j → 0 ≤ γ l)
    (hparam : ∀ l, 2 ≤ l → l ≤ j →
      2 * (k.choose l : ℝ) * γ l + ((k.choose l : ℝ) + 1) * R (l - 1) ≤
        R l * (δ l) ^ (k.choose l))
    (hH1 : ∀ s : Finset (Fin k), 2 ≤ s.card → s.card ≤ j → δ s.card ≤ atomDensity hN π c s)
    (hH2 : ∀ s : Finset (Fin k), 2 ≤ s.card → s.card ≤ j →
      ∫ x in atomSet π c (s.card - 1) s, |cellCondExp hN π s (c s) x - atomDensity hN π c s|
        ∂(loebMeasure hN) ≤
        γ s.card * (loebMeasure hN (atomSet π c (s.card - 1) s)).toReal) :
    ∀ (T S : Finset (Fin k)), S ⊆ T →
      ∀ (w : UltraSpace k N → ℝ),
        Measurable[coordSigma S] w → (∀ x, w x ∈ Set.Icc (0 : ℝ) 1) →
        |∫ x, w x * (atomSet π c j T).indicator (fun _ ↦ (1 : ℝ)) x ∂(loebMeasure hN) -
          atomDiffProd hN π c j T S *
            ∫ x, w x * (atomSet π c j S).indicator (fun _ ↦ (1 : ℝ)) x ∂(loebMeasure hN)| ≤
          R j * atomProd hN π c j T := by
  classical
  let μ : Measure (UltraSpace k N) := loebMeasure hN
  induction j with
  | zero => omega
  | succ j' ih =>
    by_cases hj' : j' = 0
    · -- Base case `j = 1`: exact factorization by disjoint coordinate independence.
      subst hj'
      intro T S hST w hw_meas hw_mem
      have hatom1 : ∀ U : Finset (Fin k),
          atomSet π c 1 U = ⋂ i ∈ U, atomCell π c {i} := by
        intro U
        ext x
        simp only [atomSet, Set.mem_iInter, mem_subSets]
        constructor
        · intro hx i hi
          exact hx {i} ⟨Finset.singleton_subset_iff.mpr hi, by simp⟩
        · intro hx t ⟨htU, ht1, htle1⟩
          obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (le_antisymm htle1 ht1)
          exact hx i (Finset.singleton_subset_iff.mp htU)
      have hdiff1 : atomDiffProd hN π c 1 T S =
          ∏ i ∈ T \ S, (μ (atomCell π c {i})).toReal := by
        have hset_eq : subSets 1 T \ subSets 1 S =
            (T \ S).image (fun i ↦ ({i} : Finset (Fin k))) := by
          ext t
          simp only [Finset.mem_sdiff, mem_subSets, Finset.mem_image]
          constructor
          · rintro ⟨⟨htT, ht1, htle1⟩, hnot⟩
            obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (le_antisymm htle1 ht1)
            refine ⟨i, ⟨Finset.singleton_subset_iff.mp htT, fun hiS ↦ hnot ?_⟩, rfl⟩
            exact ⟨Finset.singleton_subset_iff.mpr hiS, by simp⟩
          · rintro ⟨i, ⟨hiT, hiS⟩, rfl⟩
            refine ⟨⟨Finset.singleton_subset_iff.mpr hiT, by simp⟩, ?_⟩
            rintro ⟨hsub, _⟩
            exact hiS (Finset.singleton_subset_iff.mp hsub)
        unfold atomDiffProd
        rw [hset_eq, Finset.prod_image (fun a _ b _ hab ↦ Finset.singleton_injective hab)]
        exact Finset.prod_congr rfl fun i _ ↦ atomDensity_card_one hN π c (Finset.card_singleton i)
      have hstep : ∀ F : Finset (Fin k), Disjoint S F →
          ∫ x, w x * (atomSet π c 1 (S ∪ F)).indicator (fun _ ↦ (1 : ℝ)) x ∂μ =
            (∏ i ∈ F, (μ (atomCell π c {i})).toReal) *
              ∫ x, w x * (atomSet π c 1 S).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
        intro F
        induction F using Finset.induction_on with
        | empty => intro _; simp
        | insert a F' ha ihF =>
          intro hdisj
          have haS : a ∉ S := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a F')
          have hdisj' : Disjoint S F' := hdisj.mono_right (Finset.subset_insert a F')
          have hdisj_a : Disjoint (S ∪ F') {a} :=
            Finset.disjoint_singleton_right.mpr (by simp [haS, ha])
          have hinter : atomSet π c 1 (S ∪ insert a F') =
              atomSet π c 1 (S ∪ F') ∩ atomCell π c {a} := by
            rw [hatom1, hatom1]
            ext x
            simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_union, Finset.mem_insert]
            constructor
            · intro hx
              exact ⟨fun i hi ↦ hx i (by tauto), hx a (by tauto)⟩
            · rintro ⟨h1, h2⟩ i (hiS | rfl | hiF')
              · exact h1 i (Or.inl hiS)
              · exact h2
              · exact h1 i (Or.inr hiF')
          have hpt : ∀ x,
              w x * (atomSet π c 1 (S ∪ insert a F')).indicator (fun _ ↦ (1 : ℝ)) x =
                (w x * (atomSet π c 1 (S ∪ F')).indicator (fun _ ↦ (1 : ℝ)) x) *
                  (atomCell π c {a}).indicator (fun _ ↦ (1 : ℝ)) x := by
            intro x
            rw [hinter]
            by_cases h1 : x ∈ atomSet π c 1 (S ∪ F') <;>
              by_cases h2 : x ∈ atomCell π c {a} <;> simp [h1, h2]
          simp_rw [hpt]
          have hf_meas : Measurable[coordSigma (S ∪ F')]
              (fun x ↦ w x * (atomSet π c 1 (S ∪ F')).indicator (fun _ ↦ (1 : ℝ)) x) :=
            (hw_meas.mono (coordSigma_mono Finset.subset_union_left) le_rfl).mul
              (measurable_const.indicator (measurableSet_atomSet hπ c (S ∪ F')))
          have hf_bdd : ∀ x,
              |w x * (atomSet π c 1 (S ∪ F')).indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
            intro x
            by_cases h1 : x ∈ atomSet π c 1 (S ∪ F')
            · simp only [Set.indicator_of_mem h1, mul_one, abs_of_nonneg (hw_mem x).1]
              exact (hw_mem x).2
            · simp [Set.indicator_of_notMem h1]
          have hcell_mem : atomCell π c {a} ∈ internalAlgebra {a} :=
            hπ {a} (c {a}) (by simp) (by simp)
          have hg_meas : Measurable[coordSigma {a}]
              ((atomCell π c {a}).indicator (fun _ ↦ (1 : ℝ))) :=
            measurable_const.indicator (measurableSet_coordSigma_of_mem_internalAlgebra hcell_mem)
          have hg_bdd : ∀ x, |(atomCell π c {a}).indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
            intro x
            by_cases h2 : x ∈ atomCell π c {a} <;> simp [h2]
          rw [integral_mul_of_disjoint_coordSigma hN hdisj_a zero_lt_one hf_meas hg_meas hf_bdd
            hg_bdd]
          have hg_int : ∫ x, (atomCell π c {a}).indicator (fun _ ↦ (1 : ℝ)) x ∂μ =
              (μ (atomCell π c {a})).toReal := by
            rw [integral_indicator_const (1 : ℝ) (measurableSet_of_mem_internalAlgebra hcell_mem),
              smul_eq_mul, mul_one, Measure.real_def]
          rw [hg_int, ihF hdisj', Finset.prod_insert ha]
          ring
      have hexact : ∫ x, w x * (atomSet π c 1 T).indicator (fun _ ↦ (1 : ℝ)) x ∂μ =
          atomDiffProd hN π c 1 T S *
            ∫ x, w x * (atomSet π c 1 S).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
        have h1 := hstep (T \ S) disjoint_sdiff_self_right
        rw [Finset.union_sdiff_of_subset hST, ← hdiff1] at h1
        exact h1
      rw [hexact, sub_self, abs_zero]
      exact mul_nonneg (hR_pos 1 le_rfl le_rfl).1 (atomProd_nonneg hN π c 1 T)
    · -- Inductive step `j = j' + 1 ≥ 2`.
      have hj'1 : 1 ≤ j' := Nat.one_le_iff_ne_zero.mpr hj'
      have hIH := ih hj'1
        (fun s c_val h1 h2 ↦ hπ s c_val h1 (by omega))
        (fun l h1 h2 ↦ hR_pos l h1 (by omega))
        (fun l h1 h2 ↦ hδ_le l h1 (by omega))
        (fun l h1 h2 ↦ hγ_nonneg l h1 (by omega))
        (fun l h1 h2 ↦ hparam l h1 (by omega))
        (fun s h1 h2 ↦ hH1 s h1 (by omega))
        (fun s h1 h2 ↦ hH2 s h1 (by omega))
      intro T S hST w hw_meas hw_mem
      let L : Finset (Finset (Fin k)) :=
        (T.powersetCard (j' + 1)).filter (fun s ↦ ¬ (s ⊆ S))
      let wS : UltraSpace k N → ℝ :=
        fun x ↦ w x * (atomSet π c (j' + 1) S).indicator (fun _ ↦ (1 : ℝ)) x
      have hL_card : L.card ≤ k.choose (j' + 1) := by
        have hsub : L ⊆ (Finset.univ : Finset (Fin k)).powersetCard (j' + 1) := by
          intro s hs
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs.1.2⟩
        calc L.card ≤ ((Finset.univ : Finset (Fin k)).powersetCard (j' + 1)).card :=
              Finset.card_le_card hsub
          _ = k.choose (j' + 1) := by
              rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hdiff_split : atomDiffProd hN π c (j' + 1) T S =
          atomDiffProd hN π c j' T S * ∏ s ∈ L, atomDensity hN π c s := by
        have hset : subSets (j' + 1) T \ subSets (j' + 1) S =
            (subSets j' T \ subSets j' S) ∪ L := by
          ext t
          simp only [Finset.mem_sdiff, mem_subSets, Finset.mem_union, L, Finset.mem_filter,
            Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨htT, ht1, htle⟩, hnot⟩
            have hnotS : ¬ (t ⊆ S) := fun hsub ↦ hnot ⟨hsub, ht1, htle⟩
            by_cases hcard : t.card ≤ j'
            · exact Or.inl ⟨⟨htT, ht1, hcard⟩, fun h ↦ hnotS h.1⟩
            · exact Or.inr ⟨⟨htT, by omega⟩, hnotS⟩
          · rintro (⟨⟨htT, ht1, htle⟩, hnot⟩ | ⟨⟨htT, hcard⟩, hnotS⟩)
            · refine ⟨⟨htT, ht1, by omega⟩, fun h ↦ hnot ⟨h.1, ht1, htle⟩⟩
            · exact ⟨⟨htT, by omega, by omega⟩, fun h ↦ hnotS h.1⟩
        have hdisj : Disjoint (subSets j' T \ subSets j' S) L := by
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          rw [Finset.mem_sdiff, mem_subSets] at ht1
          rw [Finset.mem_filter, Finset.mem_powersetCard] at ht2
          omega
        unfold atomDiffProd
        rw [hset, Finset.prod_union hdisj]
      have hatom_split : ∀ x,
          w x * (atomSet π c (j' + 1) T).indicator (fun _ ↦ (1 : ℝ)) x =
            wS x * (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x *
              ∏ s ∈ L, (atomCell π c s).indicator (fun _ ↦ (1 : ℝ)) x := by
        intro x
        have hset : atomSet π c (j' + 1) T =
            atomSet π c (j' + 1) S ∩ atomSet π c j' T ∩ ⋂ s ∈ L, atomCell π c s := by
          ext y
          simp only [atomSet, Set.mem_inter_iff, Set.mem_iInter, mem_subSets, L,
            Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · intro hy
            refine ⟨⟨fun t ⟨htS, h1, h2⟩ ↦ hy t ⟨htS.trans hST, h1, h2⟩,
              fun t ⟨htT, h1, h2⟩ ↦ hy t ⟨htT, h1, by omega⟩⟩,
              fun s ⟨⟨hsT, hsc⟩, _⟩ ↦ hy s ⟨hsT, by omega, by omega⟩⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩ t ⟨htT, ht1, htle⟩
            by_cases htS : t ⊆ S
            · exact h1 t ⟨htS, ht1, htle⟩
            · by_cases hcard : t.card ≤ j'
              · exact h2 t ⟨htT, ht1, hcard⟩
              · exact h3 t ⟨⟨htT, by omega⟩, htS⟩
        rw [hset, ← indicator_biInter_one]
        by_cases h1 : x ∈ atomSet π c (j' + 1) S <;>
          by_cases h2 : x ∈ atomSet π c j' T <;>
          by_cases h3 : x ∈ ⋂ s ∈ L, atomCell π c s <;>
          simp [wS, h1, h2, h3]
      have hwS_meas : Measurable[coordSigma S] wS :=
        hw_meas.mul (measurable_const.indicator (measurableSet_atomSet hπ c S))
      have hwS_mem : ∀ x, wS x ∈ Set.Icc (0 : ℝ) 1 := by
        intro x
        by_cases h1 : x ∈ atomSet π c (j' + 1) S
        · simp [wS, h1, hw_mem x]
        · simp [wS, h1]
      have hatomT_m : MeasurableSet (atomSet π c j' T) :=
        coordSigma_le_ambient T _
          (measurableSet_atomSet (fun s c_val h1 h2 ↦ hπ s c_val h1 (by omega)) c T)
      have hwS_m : Measurable wS := hwS_meas.mono (coordSigma_le_ambient S) le_rfl
      -- Step 1: Factorize `∏ s ∈ L, 1_{atomCell s}` into `∏ s ∈ L, cellCondExp s`.
      have hpeel_ind : ∀ J : Finset (Finset (Fin k)), J ⊆ L →
          ∫ x, wS x * (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x *
            (∏ s ∈ J, (atomCell π c s).indicator (fun _ ↦ (1 : ℝ)) x) *
            (∏ s ∈ L \ J, cellCondExp hN π s (c s) x) ∂μ =
          ∫ x, wS x * (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x *
            (∏ s ∈ L, cellCondExp hN π s (c s) x) ∂μ := by
        intro J
        induction J using Finset.induction_on with
        | empty => intro _; simp
        | insert e J' he ih =>
          intro hsub
          have heL : e ∈ L := hsub (Finset.mem_insert_self e J')
          have hec : e.card = j' + 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heL).1).2
          have hJ'L : J' ⊆ L := Finset.Subset.trans (Finset.subset_insert e J') hsub
          have hsdiff_eq : insert e (L \ insert e J') = L \ J' := by
            ext s; simp only [Finset.mem_insert, Finset.mem_sdiff]
            by_cases hse : s = e <;> simp [hse, heL, he]
          have he_nmem_sdiff : e ∉ L \ insert e J' := by simp
          let f_e : UltraSpace k N → ℝ := fun x ↦ (atomCell π c e).indicator (fun _ ↦ (1 : ℝ)) x
          have hf_meas : Measurable[coordSigma e] f_e :=
            measurable_const.indicator
              (measurableSet_coordSigma_of_mem_internalAlgebra
                (hπ e (c e) (by omega) (by omega)))
          have hf_mem : ∀ x, f_e x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
            by_cases hx : x ∈ atomCell π c e <;> simp [f_e, hx]
          let ι := Option (({t : Finset (Fin k) // t ∈ subSets j' T} ⊕
            {s : Finset (Fin k) // s ∈ J'}) ⊕ {s : Finset (Fin k) // s ∈ L \ insert e J'})
          let S_i : ι → Finset (Fin k) := fun i ↦ match i with
            | none => S
            | some (Sum.inl (Sum.inl t)) => t.val
            | some (Sum.inl (Sum.inr s)) => s.val
            | some (Sum.inr s) => s.val
          let g_i : ι → UltraSpace k N → ℝ := fun i x ↦ match i with
            | none => wS x
            | some (Sum.inl (Sum.inl t)) => (atomCell π c t.val).indicator (fun _ ↦ (1 : ℝ)) x
            | some (Sum.inl (Sum.inr s)) => (atomCell π c s.val).indicator (fun _ ↦ (1 : ℝ)) x
            | some (Sum.inr s) => cellCondExp hN π s.val (c s.val) x
          have hS_not : ∀ i : ι, ¬ (e ⊆ S_i i) := by
            rintro (_ | ((⟨t, ht⟩ | ⟨s, hs⟩) | ⟨s, hs⟩))
            · exact (Finset.mem_filter.mp heL).2
            · intro hsub_e
              have hle := Finset.card_le_card hsub_e
              have htc := (mem_subSets.mp ht).2.2
              dsimp only [S_i] at hle; omega
            · intro hsub_e
              have hsL := hJ'L hs
              have hsc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hsL).1).2
              dsimp only [S_i] at hsub_e
              exact he (Finset.eq_of_subset_of_card_le hsub_e (by omega) ▸ hs)
            · intro hsub_e
              have hsL := (Finset.mem_sdiff.mp hs).1
              have hsne : s ≠ e := by
                intro hEq; rw [hEq] at hs; exact he_nmem_sdiff hs
              have hsc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hsL).1).2
              dsimp only [S_i] at hsub_e
              exact hsne (Finset.eq_of_subset_of_card_le hsub_e (by omega)).symm
          have hg_meas : ∀ i : ι, Measurable[coordSigma (S_i i)] (g_i i) := by
            rintro (_ | ((⟨t, ht⟩ | ⟨s, hs⟩) | ⟨s, _⟩))
            · exact hwS_meas
            · rw [mem_subSets] at ht
              exact measurable_const.indicator
                (measurableSet_coordSigma_of_mem_internalAlgebra
                  (hπ t (c t) ht.2.1 (by omega)))
            · have hsL := hJ'L hs
              have hsc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hsL).1).2
              exact measurable_const.indicator
                (measurableSet_coordSigma_of_mem_internalAlgebra
                  (hπ s (c s) (by omega) (by omega)))
            · exact (measurable_cellCondExp hN π s (c s)).mono (lowerSigma_le_coordSigma s) le_rfl
          have hg_bdd : ∀ i : ι, ∀ x, |g_i i x| ≤ 1 := by
            rintro (_ | ((⟨t, _⟩ | ⟨s, _⟩) | ⟨s, _⟩)) x
            · dsimp only [g_i]; rw [abs_of_nonneg (hwS_mem x).1]; exact (hwS_mem x).2
            · by_cases hx : x ∈ atomCell π c t <;> simp [g_i, hx]
            · by_cases hx : x ∈ atomCell π c s <;> simp [g_i, hx]
            · have hm := cellCondExp_mem_Icc hN π s (c s) x
              dsimp only [g_i]; rw [abs_of_nonneg hm.1]; exact hm.2
          have hprod_g : ∀ x, (∏ i : ι, g_i i x) =
              wS x * (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x *
                (∏ s ∈ J', (atomCell π c s).indicator (fun _ ↦ (1 : ℝ)) x) *
                (∏ s ∈ L \ insert e J', cellCondExp hN π s (c s) x) := by
            intro x
            rw [Fintype.prod_option, Fintype.prod_sum_type, Fintype.prod_sum_type]
            have h1 : (∏ t : {t : Finset (Fin k) // t ∈ subSets j' T},
                g_i (some (Sum.inl (Sum.inl t))) x) =
                (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x := by
              change (∏ t : {t : Finset (Fin k) // t ∈ subSets j' T},
                (atomCell π c t.val).indicator (fun _ ↦ (1 : ℝ)) x) = _
              rw [Finset.prod_coe_sort (subSets j' T)
                (fun t ↦ (atomCell π c t).indicator (fun _ ↦ (1 : ℝ)) x), ← indicator_biInter_one]
              rfl
            have h2 : (∏ s : {s : Finset (Fin k) // s ∈ J'},
                g_i (some (Sum.inl (Sum.inr s))) x) =
                ∏ s ∈ J', (atomCell π c s).indicator (fun _ ↦ (1 : ℝ)) x :=
              Finset.prod_coe_sort J' (fun s ↦ (atomCell π c s).indicator (fun _ ↦ (1 : ℝ)) x)
            have h3 : (∏ s : {s : Finset (Fin k) // s ∈ L \ insert e J'},
                g_i (some (Sum.inr s)) x) =
                ∏ s ∈ L \ insert e J', cellCondExp hN π s (c s) x :=
              Finset.prod_coe_sort (L \ insert e J') (fun s ↦ cellCondExp hN π s (c s) x)
            dsimp only [g_i]
            rw [h1, h2, h3]
            ring
          have hstep_e := integral_mul_prod_eq_unitCondExp hN hf_meas hf_mem hS_not hg_meas hg_bdd
          have hLHS_eq : ∀ x,
              wS x * (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x *
                (∏ s ∈ insert e J', (atomCell π c s).indicator (fun _ ↦ (1 : ℝ)) x) *
                (∏ s ∈ L \ insert e J', cellCondExp hN π s (c s) x) =
              f_e x * ∏ i : ι, g_i i x := fun x ↦ by
            rw [hprod_g x, Finset.prod_insert he]; dsimp only [f_e]; ring
          have hRHS_eq : ∀ x,
              unitCondExp hN e f_e x * ∏ i : ι, g_i i x =
              wS x * (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x *
                (∏ s ∈ J', (atomCell π c s).indicator (fun _ ↦ (1 : ℝ)) x) *
                (∏ s ∈ L \ J', cellCondExp hN π s (c s) x) := fun x ↦ by
            rw [hprod_g x, ← hsdiff_eq, Finset.prod_insert he_nmem_sdiff]
            change cellCondExp hN π e (c e) x * _ = _
            ring
          simp_rw [hLHS_eq]
          rw [hstep_e]
          simp_rw [hRHS_eq]
          exact ih hJ'L
      have hpeel_L : ∫ x, w x * (atomSet π c (j' + 1) T).indicator (fun _ ↦ (1 : ℝ)) x ∂μ =
          ∫ x, wS x * (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x *
            (∏ s ∈ L, cellCondExp hN π s (c s) x) ∂μ := by
        have h1 := hpeel_ind L Finset.Subset.rfl
        simp only [Finset.sdiff_self, Finset.prod_empty, mul_one] at h1
        simpa only [hatom_split] using h1
      -- Step 2: Split into telescoping term `|I₁ - I₂|` and lower-level IH term `|I₂ - I₃|`.
      let I₁ : ℝ := ∫ x, wS x * (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x *
        (∏ s ∈ L, cellCondExp hN π s (c s) x) ∂μ
      let I₂ : ℝ := ∫ x, wS x * (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x *
        (∏ s ∈ L, atomDensity hN π c s) ∂μ
      let I₃ : ℝ := atomDiffProd hN π c (j' + 1) T S *
        ∫ x, w x * (atomSet π c (j' + 1) S).indicator (fun _ ↦ (1 : ℝ)) x ∂μ
      have hprod_ce_m : Measurable (fun x ↦ ∏ s ∈ L, cellCondExp hN π s (c s) x) :=
        Finset.measurable_prod L fun s _ ↦
          (measurable_cellCondExp hN π s (c s)).mono (lowerSigma_le_ambient s) le_rfl
      have hI₁_int : Integrable (fun x ↦ wS x * (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x *
          (∏ s ∈ L, cellCondExp hN π s (c s) x)) μ := by
        refine Integrable.of_bound
          ((hwS_m.mul (measurable_const.indicator hatomT_m)).mul hprod_ce_m).aestronglyMeasurable 1
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod]
        have h1 : |wS x| ≤ 1 := by rw [abs_of_nonneg (hwS_mem x).1]; exact (hwS_mem x).2
        have h2 : |(atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
          by_cases hx : x ∈ atomSet π c j' T <;> simp [hx]
        have h3 : ∏ s ∈ L, |cellCondExp hN π s (c s) x| ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦ by
            have hm := cellCondExp_mem_Icc hN π s (c s) x
            rw [abs_of_nonneg hm.1]; exact hm.2
        calc |wS x| * |(atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x| *
              ∏ s ∈ L, |cellCondExp hN π s (c s) x|
            ≤ 1 * 1 * 1 := by
              refine mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3
                (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
          _ = 1 := by ring
      have hprod_dens_mem : (∏ s ∈ L, atomDensity hN π c s) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨Finset.prod_nonneg fun s _ ↦ (atomDensity_mem_Icc hN π c s).1,
         Finset.prod_le_one₀ (fun s _ ↦ (atomDensity_mem_Icc hN π c s).1)
           (fun s _ ↦ (atomDensity_mem_Icc hN π c s).2)⟩
      have hI₂_int : Integrable (fun x ↦ wS x * (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x *
          (∏ s ∈ L, atomDensity hN π c s)) μ := by
        refine Integrable.of_bound
          ((hwS_m.mul (measurable_const.indicator hatomT_m)).mul
            measurable_const).aestronglyMeasurable
          1 (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 : |wS x| ≤ 1 := by rw [abs_of_nonneg (hwS_mem x).1]; exact (hwS_mem x).2
        have h2 : |(atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
          by_cases hx : x ∈ atomSet π c j' T <;> simp [hx]
        have h3 : |∏ s ∈ L, atomDensity hN π c s| ≤ 1 := by
          rw [abs_of_nonneg hprod_dens_mem.1]; exact hprod_dens_mem.2
        calc |wS x| * |(atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x| *
              |∏ s ∈ L, atomDensity hN π c s|
            ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3
              (abs_nonneg _) (by positivity)
          _ = 1 := by ring
      -- Bound `|I₂ - I₃|` by IH applied to `(T, S, wS)`.
      have hbound23 : |I₂ - I₃| ≤ R j' * atomProd hN π c j' T := by
        have hwS_ind : ∀ x,
            wS x * (atomSet π c j' S).indicator (fun _ ↦ (1 : ℝ)) x =
              w x * (atomSet π c (j' + 1) S).indicator (fun _ ↦ (1 : ℝ)) x := by
          intro x
          have hsub : atomSet π c (j' + 1) S ⊆ atomSet π c j' S := by
            intro y hy
            simp only [atomSet, Set.mem_iInter] at hy ⊢
            exact fun t ht ↦ hy t (subSets_mono_left (Nat.le_succ j') S ht)
          by_cases hx : x ∈ atomSet π c (j' + 1) S
          · simp [wS, hx, hsub hx]
          · simp [wS, hx]
        have hI₂_eq : I₂ = (∏ s ∈ L, atomDensity hN π c s) *
            ∫ x, wS x * (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
          dsimp only [I₂]
          rw [integral_mul_const, mul_comm]
        have hI₃_eq : I₃ = (∏ s ∈ L, atomDensity hN π c s) *
            (atomDiffProd hN π c j' T S *
              ∫ x, wS x * (atomSet π c j' S).indicator (fun _ ↦ (1 : ℝ)) x ∂μ) := by
          dsimp only [I₃]
          simp_rw [hwS_ind]
          rw [hdiff_split]
          ring
        rw [hI₂_eq, hI₃_eq, ← mul_sub, abs_mul, abs_of_nonneg hprod_dens_mem.1]
        calc (∏ s ∈ L, atomDensity hN π c s) *
              |∫ x, wS x * (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x ∂μ -
                atomDiffProd hN π c j' T S *
                  ∫ x, wS x * (atomSet π c j' S).indicator (fun _ ↦ (1 : ℝ)) x ∂μ|
            ≤ 1 * (R j' * atomProd hN π c j' T) :=
              mul_le_mul hprod_dens_mem.2 (hIH T S hST wS hwS_meas hwS_mem)
                (abs_nonneg _) zero_le_one
          _ = R j' * atomProd hN π c j' T := one_mul _
      -- Bound `|I₁ - I₂|` by telescoping over `s ∈ L` and applying IH + `hH2` on each `s`.
      have hterm_int : ∀ s ∈ L, Integrable (fun x ↦
          |cellCondExp hN π s (c s) x - atomDensity hN π c s| *
            (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x) μ := by
        intro s _
        have hm : Measurable (fun x ↦ |cellCondExp hN π s (c s) x - atomDensity hN π c s| *
            (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x) :=
          (continuous_abs.measurable.comp
            (((measurable_cellCondExp hN π s (c s)).mono (lowerSigma_le_ambient s) le_rfl).sub
              measurable_const)).mul (measurable_const.indicator hatomT_m)
        refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_abs]
        have hce := cellCondExp_mem_Icc hN π s (c s) x
        have hd := atomDensity_mem_Icc hN π c s
        have h1 : |cellCondExp hN π s (c s) x - atomDensity hN π c s| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [hce.1, hce.2, hd.1, hd.2]
        have h2 : |(atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
          by_cases hx : x ∈ atomSet π c j' T <;> simp [hx]
        calc |cellCondExp hN π s (c s) x - atomDensity hN π c s| *
              |(atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x|
            ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = 1 := mul_one _
      have hterm_bound : ∀ s ∈ L,
          ∫ x, |cellCondExp hN π s (c s) x - atomDensity hN π c s| *
              (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x ∂μ ≤
            (2 * γ (j' + 1) + R j') * atomProd hN π c j' T := by
        intro s hsL
        have hsT : s ⊆ T := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hsL).1).1
        have hscard : s.card = j' + 1 :=
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hsL).1).2
        let u : UltraSpace k N → ℝ :=
          fun x ↦ |cellCondExp hN π s (c s) x - atomDensity hN π c s|
        have hu_meas : Measurable[coordSigma s] u :=
          continuous_abs.measurable.comp
            (((measurable_cellCondExp hN π s (c s)).mono (lowerSigma_le_coordSigma s) le_rfl).sub
              measurable_const)
        have hu_mem : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1 := by
          intro x
          have hce := cellCondExp_mem_Icc hN π s (c s) x
          have hd := atomDensity_mem_Icc hN π c s
          refine ⟨abs_nonneg _, ?_⟩
          rw [abs_le]; constructor <;> linarith [hce.1, hce.2, hd.1, hd.2]
        have h1 := (abs_sub_le_iff.mp (hIH T s hsT u hu_meas hu_mem)).1
        have hatoms_m : MeasurableSet (atomSet π c j' s) :=
          coordSigma_le_ambient s _
            (measurableSet_atomSet (fun t c_val h1 h2 ↦ hπ t c_val h1 (by omega)) c s)
        have hsetInt : ∫ x, u x * (atomSet π c j' s).indicator (fun _ ↦ (1 : ℝ)) x ∂μ =
            ∫ x in atomSet π c j' s, u x ∂μ := by
          rw [← integral_indicator hatoms_m]
          congr 1; funext x
          by_cases hx : x ∈ atomSet π c j' s <;> simp [hx]
        have h2 : ∫ x in atomSet π c j' s, u x ∂μ ≤
            γ (j' + 1) * (μ (atomSet π c j' s)).toReal := by
          have hh2 := hH2 s (by omega) (by omega)
          simpa [hscard, u] using hh2
        -- Upper bound `(μ (atomSet π c j' s)).toReal ≤ 2 * atomProd` via IH at `(s, ∅, 1)`.
        have hmeas_le : (μ (atomSet π c j' s)).toReal ≤ 2 * atomProd hN π c j' s := by
          have h3 := (abs_sub_le_iff.mp
            (hIH s ∅ (Finset.empty_subset s) (fun _ ↦ (1 : ℝ)) measurable_const
              (fun _ ↦ ⟨zero_le_one, le_rfl⟩))).1
          have hlhs : ∫ x, (1 : ℝ) * (atomSet π c j' s).indicator (fun _ ↦ (1 : ℝ)) x ∂μ =
              (μ (atomSet π c j' s)).toReal := by
            simp_rw [one_mul]
            rw [integral_indicator_const (1 : ℝ) hatoms_m, smul_eq_mul, mul_one, Measure.real_def]
          have hrhs : ∫ x, (1 : ℝ) * (atomSet π c j' ∅).indicator (fun _ ↦ (1 : ℝ)) x ∂μ = 1 := by
            simp_rw [one_mul, atomSet_empty_coord]
            rw [integral_indicator_const (1 : ℝ) MeasurableSet.univ, smul_eq_mul, mul_one,
              Measure.real_def, measure_univ, ENNReal.toReal_one]
          have hdiff0 : atomDiffProd hN π c j' s ∅ = atomProd hN π c j' s := by
            have hempty : subSets (k := k) j' ∅ = ∅ := by
              ext t
              simp only [mem_subSets, Finset.subset_empty, Finset.notMem_empty, iff_false]
              rintro ⟨rfl, h1, _⟩; simp at h1
            simp [atomDiffProd, atomProd, hempty]
          rw [hlhs, hrhs, mul_one, hdiff0] at h3
          have hRj' : R j' ≤ 1 := (hR_pos j' hj'1 (by omega)).2
          have hap : 0 ≤ atomProd hN π c j' s := atomProd_nonneg hN π c j' s
          nlinarith
        have hγ_nn : 0 ≤ γ (j' + 1) := hγ_nonneg (j' + 1) (by omega) le_rfl
        have hdp_nn : 0 ≤ atomDiffProd hN π c j' T s := (atomDiffProd_mem_Icc hN π c j' T s).1
        have hprod_eq := atomProd_eq_mul_atomDiffProd hN π c j' hsT
        calc ∫ x, u x * (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x ∂μ
            ≤ atomDiffProd hN π c j' T s *
                ∫ x, u x * (atomSet π c j' s).indicator (fun _ ↦ (1 : ℝ)) x ∂μ +
                R j' * atomProd hN π c j' T := by linarith
          _ = atomDiffProd hN π c j' T s * (∫ x in atomSet π c j' s, u x ∂μ) +
                R j' * atomProd hN π c j' T := by rw [hsetInt]
          _ ≤ atomDiffProd hN π c j' T s * (γ (j' + 1) * (μ (atomSet π c j' s)).toReal) +
                R j' * atomProd hN π c j' T := by gcongr
          _ ≤ atomDiffProd hN π c j' T s * (γ (j' + 1) * (2 * atomProd hN π c j' s)) +
                R j' * atomProd hN π c j' T := by gcongr
          _ = 2 * γ (j' + 1) * (atomProd hN π c j' s * atomDiffProd hN π c j' T s) +
                R j' * atomProd hN π c j' T := by ring
          _ = (2 * γ (j' + 1) + R j') * atomProd hN π c j' T := by rw [← hprod_eq]; ring
      have hbound12 : |I₁ - I₂| ≤
          (k.choose (j' + 1) : ℝ) * (2 * γ (j' + 1) + R j') * atomProd hN π c j' T := by
        dsimp only [I₁, I₂]
        rw [← integral_sub hI₁_int hI₂_int]
        calc |∫ x, (wS x * (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x *
                (∏ s ∈ L, cellCondExp hN π s (c s) x) -
              wS x * (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x *
                (∏ s ∈ L, atomDensity hN π c s)) ∂μ|
            ≤ ∫ x, |wS x * (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x *
                (∏ s ∈ L, cellCondExp hN π s (c s) x) -
              wS x * (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x *
                (∏ s ∈ L, atomDensity hN π c s)| ∂μ := abs_integral_le_integral_abs
          _ ≤ ∫ x, ∑ s ∈ L, |cellCondExp hN π s (c s) x - atomDensity hN π c s| *
                (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
              refine integral_mono (hI₁_int.sub hI₂_int).abs
                (integrable_finsetSum L hterm_int) fun x ↦ ?_
              rw [← mul_sub, abs_mul, abs_mul, ← Finset.sum_mul]
              have h1 : |wS x| ≤ 1 := by rw [abs_of_nonneg (hwS_mem x).1]; exact (hwS_mem x).2
              have h2 : |(atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x| =
                  (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x := by
                by_cases hx : x ∈ atomSet π c j' T <;> simp [hx]
              have h3 : |∏ s ∈ L, cellCondExp hN π s (c s) x - ∏ s ∈ L, atomDensity hN π c s| ≤
                  ∑ s ∈ L, |cellCondExp hN π s (c s) x - atomDensity hN π c s| :=
                abs_prod_sub_prod_le L
                  (fun s ↦ cellCondExp hN π s (c s) x) (fun s ↦ atomDensity hN π c s)
                  (fun s _ ↦ by
                    have hm := cellCondExp_mem_Icc hN π s (c s) x
                    rw [abs_of_nonneg hm.1]; exact hm.2)
                  (fun s _ ↦ by
                    have hm := atomDensity_mem_Icc hN π c s
                    rw [abs_of_nonneg hm.1]; exact hm.2)
              have hind_nn : 0 ≤ (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x := by
                by_cases hx : x ∈ atomSet π c j' T <;> simp [hx]
              rw [h2]
              calc |wS x| * (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x *
                    |∏ s ∈ L, cellCondExp hN π s (c s) x - ∏ s ∈ L, atomDensity hN π c s|
                  ≤ 1 * (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x *
                    ∑ s ∈ L, |cellCondExp hN π s (c s) x - atomDensity hN π c s| :=
                    mul_le_mul (mul_le_mul_of_nonneg_right h1 hind_nn) h3 (abs_nonneg _)
                      (by positivity)
                _ = (∑ s ∈ L, |cellCondExp hN π s (c s) x - atomDensity hN π c s|) *
                    (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x := by ring
          _ = ∑ s ∈ L, ∫ x, |cellCondExp hN π s (c s) x - atomDensity hN π c s| *
                (atomSet π c j' T).indicator (fun _ ↦ (1 : ℝ)) x ∂μ :=
              integral_finsetSum L hterm_int
          _ ≤ ∑ _s ∈ L, ((2 * γ (j' + 1) + R j') * atomProd hN π c j' T) :=
              Finset.sum_le_sum hterm_bound
          _ = (L.card : ℝ) * ((2 * γ (j' + 1) + R j') * atomProd hN π c j' T) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (k.choose (j' + 1) : ℝ) * ((2 * γ (j' + 1) + R j') * atomProd hN π c j' T) := by
              have hnn : 0 ≤ (2 * γ (j' + 1) + R j') * atomProd hN π c j' T :=
                mul_nonneg (add_nonneg (by linarith [hγ_nonneg (j' + 1) (by omega) le_rfl])
                  (hR_pos j' hj'1 (by omega)).1) (atomProd_nonneg hN π c j' T)
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL_card) hnn
          _ = (k.choose (j' + 1) : ℝ) * (2 * γ (j' + 1) + R j') * atomProd hN π c j' T := by ring
      -- Step 3: Compare `atomProd j' T` with `atomProd (j' + 1) T` using `hH1` and `hparam`.
      have hprod_step : (δ (j' + 1)) ^ (k.choose (j' + 1)) * atomProd hN π c j' T ≤
          atomProd hN π c (j' + 1) T := by
        have hsub_eq : subSets (j' + 1) T = subSets j' T ∪ T.powersetCard (j' + 1) := by
          ext t
          simp only [mem_subSets, Finset.mem_union, Finset.mem_powersetCard]
          constructor
          · rintro ⟨htT, ht1, htle⟩
            by_cases hc : t.card ≤ j'
            · exact Or.inl ⟨htT, ht1, hc⟩
            · exact Or.inr ⟨htT, by omega⟩
          · rintro (⟨htT, ht1, hc⟩ | ⟨htT, hc⟩)
            · exact ⟨htT, ht1, by omega⟩
            · exact ⟨htT, by omega, by omega⟩
        have hdisj : Disjoint (subSets j' T) (T.powersetCard (j' + 1)) := by
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          rw [mem_subSets] at ht1
          rw [Finset.mem_powersetCard] at ht2
          omega
        have hprod_eq : atomProd hN π c (j' + 1) T =
            atomProd hN π c j' T * ∏ s ∈ T.powersetCard (j' + 1), atomDensity hN π c s := by
          unfold atomProd
          rw [hsub_eq, Finset.prod_union hdisj]
        have hδ_pos : 0 < δ (j' + 1) := (hδ_le (j' + 1) (by omega) le_rfl).1
        have hδ_le1 : δ (j' + 1) ≤ 1 := (hδ_le (j' + 1) (by omega) le_rfl).2
        have hcard_le : (T.powersetCard (j' + 1)).card ≤ k.choose (j' + 1) := by
          rw [Finset.card_powersetCard]
          exact Nat.choose_le_choose (j' + 1)
            ((Finset.card_le_univ T).trans (by rw [Fintype.card_fin]))
        have hpow_le : (δ (j' + 1)) ^ (k.choose (j' + 1)) ≤
            ∏ s ∈ T.powersetCard (j' + 1), atomDensity hN π c s := by
          calc (δ (j' + 1)) ^ (k.choose (j' + 1))
              ≤ (δ (j' + 1)) ^ (T.powersetCard (j' + 1)).card :=
                pow_le_pow_of_le_one hδ_pos.le hδ_le1 hcard_le
            _ = ∏ _s ∈ T.powersetCard (j' + 1), δ (j' + 1) := by rw [Finset.prod_const]
            _ ≤ ∏ s ∈ T.powersetCard (j' + 1), atomDensity hN π c s := by
                refine Finset.prod_le_prod₀ (fun _ _ ↦ hδ_pos.le) fun s hs ↦ ?_
                have hsc := (Finset.mem_powersetCard.mp hs).2
                have h1 := hH1 s (by omega) (by omega)
                simpa [hsc] using h1
        rw [hprod_eq, mul_comm (atomProd hN π c j' T)]
        exact mul_le_mul_of_nonneg_right hpow_le (atomProd_nonneg hN π c j' T)
      have hpar := hparam (j' + 1) (by omega) le_rfl
      simp only [Nat.add_sub_cancel] at hpar
      have hap_nn : 0 ≤ atomProd hN π c j' T := atomProd_nonneg hN π c j' T
      have hR_nn : 0 ≤ R (j' + 1) := (hR_pos (j' + 1) (by omega) le_rfl).1
      rw [hpeel_L]
      change |I₁ - I₃| ≤ R (j' + 1) * atomProd hN π c (j' + 1) T
      calc |I₁ - I₃|
          ≤ |I₁ - I₂| + |I₂ - I₃| := by
            have := abs_add_le (I₁ - I₂) (I₂ - I₃)
            simpa using this
        _ ≤ (k.choose (j' + 1) : ℝ) * (2 * γ (j' + 1) + R j') * atomProd hN π c j' T +
              R j' * atomProd hN π c j' T := add_le_add hbound12 hbound23
        _ = (2 * (k.choose (j' + 1) : ℝ) * γ (j' + 1) +
              ((k.choose (j' + 1) : ℝ) + 1) * R j') * atomProd hN π c j' T := by ring
        _ ≤ (R (j' + 1) * (δ (j' + 1)) ^ (k.choose (j' + 1))) * atomProd hN π c j' T :=
            mul_le_mul_of_nonneg_right hpar hap_nn
        _ = R (j' + 1) * ((δ (j' + 1)) ^ (k.choose (j' + 1)) * atomProd hN π c j' T) := by ring
        _ ≤ R (j' + 1) * atomProd hN π c (j' + 1) T :=
            mul_le_mul_of_nonneg_left hprod_step hR_nn

end

end HypergraphRegularity.Loeb
