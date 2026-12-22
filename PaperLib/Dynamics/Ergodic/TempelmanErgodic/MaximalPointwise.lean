/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Ergodic.TempelmanErgodic.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Data.Int.Interval

/-!
# Tempelman's Maximal Inequality, Pointwise Ergodic Theorem, and Dominated Pointwise Averaging

Finite greedy Vitali–Tempelman covering on measurable commutative groups, inversion-invariant
scale-$N$ Calderón transference, Banach-principle $L^1$-density pointwise upgrades, Tempelman's
pointwise ergodic theorem, dominated weighted pointwise averaging, and concrete `[Nontrivial]`
positive and sharpness witnesses on $(\mathbb{Z}, \mathrm{count})$ and `Fin 2`.

## Main declarations

- `PaperLib.MeasureTheory.HasWeakTypeMaximalMeasureSeq`,
  `PaperLib.MeasureTheory.HasWeakTypeMaximalSetSeq`.
- `PaperLib.MeasureTheory.measure_biUnion_le_of_monotone_doubling`,
  `PaperLib.MeasureTheory.calderon_transference_scale_le`,
  `PaperLib.MeasureTheory.calderon_transference_weakType_le`,
  `PaperLib.MeasureTheory.hasWeakTypeMaximalSetSeq_of_monotone_doubling`.
- `PaperLib.MeasureTheory.isPointwiseAveragingMeasureSeq_of_weakType_of_asymptoticallyInvariant`,
  `PaperLib.MeasureTheory.isPointwiseAveragingSetSeq_of_monotone_doubling_isAddFoelner`.
- `PaperLib.MeasureTheory.isPointwiseAveragingMeasureSeq_withDensity_of_dominated`,
  `PaperLib.MeasureTheory.isPointwiseAveragingMeasureSeq_withDensity_of_monotone_doubling`.
- `PaperLib.MeasureTheory.isPointwiseAveragingSetSeq_int_symmIcc`,
  `PaperLib.MeasureTheory.isPointwiseAveragingSetSeq_int_Ico`,
  `PaperLib.MeasureTheory.isPointwiseAveragingMeasureSeq_int_Ico`,
  `PaperLib.MeasureTheory.hasWeakTypeMaximalSetSeq_int_singleton_zero`,
  `PaperLib.MeasureTheory.not_isPointwiseAveragingSetSeq_int_singleton_zero`.

## References

- A. A. Tempel'man, *Ergodic theorems for general dynamical systems*, Trudy Moskov. Mat. Obshch.
  **26** (1972), 95–132 (English transl. Trans. Moscow Math. Soc. **26** (1972), 94–132).
- A. Tempelman, *Ergodic Theorems for Group Actions: Informational and Thermodynamical Aspects*,
  Mathematics and Its Applications **78**, Kluwer Academic Publishers, Dordrecht, 1992.
- U. Krengel, *Ergodic Theorems*, De Gruyter Studies in Mathematics **6**, Walter de Gruyter,
  Berlin, 1985.
- E. Lindenstrauss, *Pointwise theorems for amenable groups*, Invent. Math. **146** (2001), no. 2,
  259–295.
* Sebastian Andres, Xin Chen, Martin Slowik, Kun Yin, *Anchored Nash inequalities and heat
  kernel bounds for a class of random conductance models with long-range jumps*,
  arXiv:2607.14718 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Pointwise symmDiff Topology

namespace PaperLib.MeasureTheory

universe u v

/-! ### 1. Weak-Type `(1, 1)` Maximal Inequality Predicates -/

section WeakTypePredicates

variable {G : Type v} [AddMonoid G] [MeasurableSpace G]

/-- Weak-type `(1, 1)` maximal inequality predicate for a sequence of measures $(\nu_n)$ on $G$
with constant $K$ (across actions on probability spaces in universe `u`). -/
@[expose]
def HasWeakTypeMaximalMeasureSeq (ν : ℕ → Measure G) (K : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (γ : G → Ω → Ω), IsMeasurePreservingAddAction γ P → ∀ f : Ω → ℝ, Integrable f P →
      ∀ ⦃lam : ℝ⦄, 0 < lam →
        P {ω | ∃ n : ℕ, lam < |addActionMeasureAvg (ν n) γ f ω|} ≤
          ENNReal.ofReal (K / lam * ∫ ω, |f ω| ∂P)

lemma hasWeakTypeMaximalMeasureSeq_def (ν : ℕ → Measure G) (K : ℝ) :
    HasWeakTypeMaximalMeasureSeq.{u, v} ν K =
      (∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (γ : G → Ω → Ω), IsMeasurePreservingAddAction γ P → ∀ f : Ω → ℝ, Integrable f P →
          ∀ ⦃lam : ℝ⦄, 0 < lam →
            P {ω | ∃ n : ℕ, lam < |addActionMeasureAvg (ν n) γ f ω|} ≤
              ENNReal.ofReal (K / lam * ∫ ω, |f ω| ∂P)) := rfl

@[grind =] lemma hasWeakTypeMaximalMeasureSeq_iff {ν : ℕ → Measure G} {K : ℝ} :
    HasWeakTypeMaximalMeasureSeq.{u, v} ν K ↔
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (γ : G → Ω → Ω), IsMeasurePreservingAddAction γ P → ∀ f : Ω → ℝ, Integrable f P →
          ∀ ⦃lam : ℝ⦄, 0 < lam →
            P {ω | ∃ n : ℕ, lam < |addActionMeasureAvg (ν n) γ f ω|} ≤
              ENNReal.ofReal (K / lam * ∫ ω, |f ω| ∂P) := Iff.rfl

/-- Weak-type `(1, 1)` maximal inequality predicate for a sequence of sets $(S_n)$ on $(G, \mu)$
with constant $K$ (across actions on probability spaces in universe `u`). -/
@[expose]
def HasWeakTypeMaximalSetSeq (μ : Measure G) (S : ℕ → Set G) (K : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (γ : G → Ω → Ω), IsMeasurePreservingAddAction γ P → ∀ f : Ω → ℝ, Integrable f P →
      ∀ ⦃lam : ℝ⦄, 0 < lam →
        P {ω | ∃ n : ℕ, lam < |addActionSetAvg μ (S n) γ f ω|} ≤
          ENNReal.ofReal (K / lam * ∫ ω, |f ω| ∂P)

lemma hasWeakTypeMaximalSetSeq_def (μ : Measure G) (S : ℕ → Set G) (K : ℝ) :
    HasWeakTypeMaximalSetSeq.{u, v} μ S K =
      (∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (γ : G → Ω → Ω), IsMeasurePreservingAddAction γ P → ∀ f : Ω → ℝ, Integrable f P →
          ∀ ⦃lam : ℝ⦄, 0 < lam →
            P {ω | ∃ n : ℕ, lam < |addActionSetAvg μ (S n) γ f ω|} ≤
              ENNReal.ofReal (K / lam * ∫ ω, |f ω| ∂P)) := rfl

@[grind =] lemma hasWeakTypeMaximalSetSeq_iff {μ : Measure G} {S : ℕ → Set G} {K : ℝ} :
    HasWeakTypeMaximalSetSeq.{u, v} μ S K ↔
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (γ : G → Ω → Ω), IsMeasurePreservingAddAction γ P → ∀ f : Ω → ℝ, Integrable f P →
          ∀ ⦃lam : ℝ⦄, 0 < lam →
            P {ω | ∃ n : ℕ, lam < |addActionSetAvg μ (S n) γ f ω|} ≤
              ENNReal.ofReal (K / lam * ∫ ω, |f ω| ∂P) := Iff.rfl

/-- Bridge between `HasWeakTypeMaximalSetSeq` and `HasWeakTypeMaximalMeasureSeq`. -/
theorem hasWeakTypeMaximalSetSeq_iff_measureSeq (μ : Measure G) (S : ℕ → Set G) (K : ℝ) :
    HasWeakTypeMaximalSetSeq.{u, v} μ S K ↔
      HasWeakTypeMaximalMeasureSeq.{u, v} (fun n ↦ (μ (S n))⁻¹ • μ.restrict (S n)) K := by
  simp only [hasWeakTypeMaximalSetSeq_iff, hasWeakTypeMaximalMeasureSeq_iff,
    addActionSetAvg_eq_addActionMeasureAvg]

/-- Monotonicity of `HasWeakTypeMaximalMeasureSeq` in the weak-type constant $K$. -/
theorem HasWeakTypeMaximalMeasureSeq.mono {ν : ℕ → Measure G} {K K' : ℝ}
    (hν : HasWeakTypeMaximalMeasureSeq.{u, v} ν K) (hKK' : K ≤ K') :
    HasWeakTypeMaximalMeasureSeq.{u, v} ν K' := by
  intro Ω _ P _ γ hγ f hf lam hlam
  refine (hν P γ hγ f hf hlam).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hKK' hlam.le)
    (integral_nonneg fun _ ↦ abs_nonneg _)

/-- Monotonicity of `HasWeakTypeMaximalSetSeq` in the weak-type constant $K$. -/
theorem HasWeakTypeMaximalSetSeq.mono {μ : Measure G} {S : ℕ → Set G} {K K' : ℝ}
    (hS : HasWeakTypeMaximalSetSeq.{u, v} μ S K) (hKK' : K ≤ K') :
    HasWeakTypeMaximalSetSeq.{u, v} μ S K' := by
  intro Ω _ P _ γ hγ f hf lam hlam
  refine (hS P γ hγ f hf hlam).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hKK' hlam.le)
    (integral_nonneg fun _ ↦ abs_nonneg _)

end WeakTypePredicates

/-! ### 2. Finite Greedy Vitali–Tempelman Covering and Calderón Transference -/

section VitaliCalderon

private lemma vadd_set_eq_preimage_neg_add {G : Type*} [AddGroup G] (g : G) (s : Set G) :
    g +ᵥ s = ((-g) + ·) ⁻¹' s := by
  ext x; simp [mem_vadd_set_iff_neg_vadd_mem]

private lemma measurableSet_vadd_set {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd G] (g : G) {s : Set G} (hs : MeasurableSet s) :
    MeasurableSet (g +ᵥ s) := by
  rw [vadd_set_eq_preimage_neg_add]; exact (measurable_const_add (-g)) hs

private lemma measure_vadd_set {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd G] {μ : Measure G} [μ.IsAddLeftInvariant] (g : G) (s : Set G) :
    μ (g +ᵥ s) = μ s := by
  rw [vadd_set_eq_preimage_neg_add, measure_preimage_add]

private lemma vadd_set_subset_sub_of_mem_neg {G : Type*} [AddCommGroup G] {S : ℕ → Set G}
    (hmono : Monotone S) {N n : ℕ} (hn : n ≤ N) {g : G} (hg : g ∈ -S N) :
    g +ᵥ S n ⊆ S N - S N := by
  rintro u ⟨s, hs, rfl⟩
  exact ⟨s, hmono hn hs, -g, hg, by simp [vadd_eq_add, sub_eq_add_neg, add_comm]⟩

private lemma mem_vadd_sub_of_not_disjoint {G : Type*} [AddCommGroup G] {S : ℕ → Set G}
    (hmono : Monotone S) {n m : ℕ} (hnm : n ≤ m) {x g' : G}
    (hnd : ¬ Disjoint (x +ᵥ S n) (g' +ᵥ S m)) :
    x ∈ g' +ᵥ (S m - S m) := by
  rw [Set.not_disjoint_iff] at hnd
  obtain ⟨z, ⟨s₁, hs₁, hzx⟩, ⟨s₂, hs₂, hzg⟩⟩ := hnd
  refine ⟨s₂ - s₁, ⟨s₂, hs₂, s₁, hmono hnm hs₁, rfl⟩, ?_⟩
  simp only [vadd_eq_add] at hzx hzg ⊢
  rw [← hzg] at hzx
  calc g' + (s₂ - s₁) = (g' + s₂) - s₁ := by abel
    _ = (x + s₁) - s₁ := by rw [hzx]
    _ = x := add_sub_cancel_right x s₁

private def GreedyValid {G : Type*} [AddCommGroup G] (S : ℕ → Set G) (E : ℕ → Set G)
    (N k : ℕ) (I : ℕ → Finset G) : Prop :=
  (∀ n, k ≤ n → n ≤ N → ∀ g ∈ I n, g ∈ E n) ∧
  (∀ n₁, k ≤ n₁ → n₁ ≤ N → ∀ g₁ ∈ I n₁,
    ∀ n₂, k ≤ n₂ → n₂ ≤ N → ∀ g₂ ∈ I n₂,
      (n₁ ≠ n₂ ∨ g₁ ≠ g₂) → Disjoint (g₁ +ᵥ S n₁) (g₂ +ᵥ S n₂))

private lemma greedyValid_pairwiseDisjoint {G : Type*} [AddCommGroup G] {S : ℕ → Set G}
    {E : ℕ → Set G} {N k : ℕ} {I : ℕ → Finset G} (hval : GreedyValid S E N k I) :
    (((Finset.Icc k N).sigma I : Finset (Σ _ : ℕ, G)) : Set (Σ _ : ℕ, G)).PairwiseDisjoint
      fun p ↦ p.2 +ᵥ S p.1 := by
  rintro ⟨n₁, g₁⟩ hp₁ ⟨n₂, g₂⟩ hp₂ hne
  simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hp₁ hp₂
  have hne' : n₁ ≠ n₂ ∨ g₁ ≠ g₂ := by
    by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩; exact hne rfl
  exact hval.2 n₁ hp₁.1.1 hp₁.1.2 g₁ hp₁.2 n₂ hp₂.1.1 hp₂.1.2 g₂ hp₂.2 hne'

private lemma greedyValid_card_lt {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] {μ : Measure G} [μ.IsAddLeftInvariant]
    {S : ℕ → Set G} {E : ℕ → Set G} (hmono : Monotone S) (hmeas : ∀ n, MeasurableSet (S n))
    (hpos : ∀ n, 0 < μ (S n)) (hS0_top : μ (S 0) ≠ ∞) {N : ℕ}
    (hB_lt : μ (toMeasurable μ (S N - S N)) < ∞) (hE : ∀ n ≤ N, E n ⊆ -S N) {k : ℕ}
    {I : ℕ → Finset G} (hval : GreedyValid S E N k I) :
    ((Finset.Icc k N).sigma I).card <
      ⌊(μ (toMeasurable μ (S N - S N)) / μ (S 0)).toReal⌋₊ + 1 := by
  classical
  let B := toMeasurable μ (S N - S N)
  let seg := (Finset.Icc k N).sigma I
  have hsub : ∀ p ∈ seg, p.2 +ᵥ S p.1 ⊆ B := fun ⟨n, g⟩ hp ↦ by
    simp only [seg, Finset.mem_sigma, Finset.mem_Icc] at hp
    exact (vadd_set_subset_sub_of_mem_neg hmono hp.1.2
      (hE n hp.1.2 (hval.1 n hp.1.1 hp.1.2 g hp.2))).trans (subset_toMeasurable μ (S N - S N))
  have hmeas_p : ∀ p ∈ seg, MeasurableSet (p.2 +ᵥ S p.1) := fun ⟨n, g⟩ _ ↦
    measurableSet_vadd_set g (hmeas n)
  have hsum : (seg.card : ℝ≥0∞) * μ (S 0) ≤ μ B := by
    calc (seg.card : ℝ≥0∞) * μ (S 0)
        = ∑ _p ∈ seg, μ (S 0) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ seg, μ (p.2 +ᵥ S p.1) := Finset.sum_le_sum fun p _ ↦ by
          rw [measure_vadd_set]; exact measure_mono (hmono (Nat.zero_le p.1))
      _ = μ (⋃ p ∈ seg, p.2 +ᵥ S p.1) :=
          (measure_biUnion_finset (greedyValid_pairwiseDisjoint hval) hmeas_p).symm
      _ ≤ μ B := measure_mono (iUnion₂_subset hsub)
  have hdiv : (seg.card : ℝ≥0∞) ≤ μ B / μ (S 0) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (hpos 0).ne') (Or.inl hS0_top)).mpr hsum
  have hreal : (seg.card : ℝ) ≤ (μ B / μ (S 0)).toReal := by
    rw [← ENNReal.toReal_natCast seg.card]
    exact ENNReal.toReal_mono (ENNReal.div_ne_top hB_lt.ne (hpos 0).ne') hdiv
  exact_mod_cast hreal.trans_lt (Nat.lt_floor_add_one _)

private lemma greedyValid_insert {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S : ℕ → Set G} {E : ℕ → Set G} {N n : ℕ} {I : ℕ → Finset G} {J : Finset G}
    (hval : GreedyValid S E N n (Function.update I n J)) {x : G} (hx : x ∈ E n)
    (hnone : ∀ m ∈ Finset.Icc n N, ∀ g' ∈ Function.update I n J m,
      Disjoint (x +ᵥ S n) (g' +ᵥ S m)) :
    GreedyValid S E N n (Function.update I n (insert x J)) := by
  let I' := Function.update I n (insert x J)
  refine ⟨fun m hm1 hm2 g hg ↦ ?_, fun n₁ hn₁1 hn₁2 g₁ hg₁ n₂ hn₂1 hn₂2 g₂ hg₂ hne ↦ ?_⟩
  · rcases eq_or_ne m n with rfl | hmn
    · rw [Function.update_self, Finset.mem_insert] at hg
      rcases hg with rfl | hgJ
      · exact hx
      · exact hval.1 m hm1 hm2 g (by rwa [Function.update_self])
    · rw [Function.update_of_ne hmn] at hg
      exact hval.1 m hm1 hm2 g (by rwa [Function.update_of_ne hmn])
  · have hmem : ∀ {m g}, n ≤ m → m ≤ N → g ∈ I' m →
        (m = n ∧ g = x) ∨ g ∈ Function.update I n J m := fun {m g} _ _ hg ↦ by
      rcases eq_or_ne m n with rfl | hmn
      · dsimp only [I'] at hg
        rw [Function.update_self, Finset.mem_insert] at hg
        rcases hg with rfl | hgJ
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (by rwa [Function.update_self])
      · dsimp only [I'] at hg
        rw [Function.update_of_ne hmn] at hg
        exact Or.inr (by rwa [Function.update_of_ne hmn])
    rcases hmem hn₁1 hn₁2 hg₁ with ⟨rfl, rfl⟩ | hg₁' <;>
      rcases hmem hn₂1 hn₂2 hg₂ with ⟨rfl, rfl⟩ | hg₂'
    · rcases hne with h | h <;> exact absurd rfl h
    · exact hnone n₂ (Finset.mem_Icc.mpr ⟨hn₂1, hn₂2⟩) g₂ hg₂'
    · exact (hnone n₁ (Finset.mem_Icc.mpr ⟨hn₁1, hn₁2⟩) g₁ hg₁').symm
    · exact hval.2 n₁ hn₁1 hn₁2 g₁ hg₁' n₂ hn₂1 hn₂2 g₂ hg₂' hne

private lemma sigma_card_insert_eq {G : Type*} [DecidableEq G] {N n : ℕ} (hn : n ≤ N)
    (I : ℕ → Finset G) (J : Finset G) {x : G} (hx : x ∉ J) :
    ((Finset.Icc n N).sigma (Function.update I n (insert x J))).card =
      ((Finset.Icc n N).sigma (Function.update I n J)).card + 1 := by
  have hn_mem : n ∈ Finset.Icc n N := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  rw [Finset.card_sigma, Finset.card_sigma,
    ← Finset.add_sum_erase (Finset.Icc n N) _ hn_mem,
    ← Finset.add_sum_erase (Finset.Icc n N) (fun a ↦ (Function.update I n J a).card) hn_mem]
  have hsum_eq : ∑ i ∈ (Finset.Icc n N).erase n, (Function.update I n (insert x J) i).card =
      ∑ i ∈ (Finset.Icc n N).erase n, (Function.update I n J i).card :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hin : i ≠ n := (Finset.mem_erase.mp hi).1
      simp [Function.update_of_ne hin]
  rw [hsum_eq, Function.update_self, Function.update_self, Finset.card_insert_of_notMem hx]
  omega

private lemma not_mem_of_disjoint_update {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] {μ : Measure G} [μ.IsAddLeftInvariant] {S : ℕ → Set G}
    (hpos : ∀ n, 0 < μ (S n)) {N n : ℕ} (hn : n ≤ N) (I : ℕ → Finset G) (J : Finset G) {x : G}
    (hnone : ∀ m ∈ Finset.Icc n N, ∀ g' ∈ Function.update I n J m,
      Disjoint (x +ᵥ S n) (g' +ᵥ S m)) : x ∉ J := fun hxJ ↦ by
  have hdis := hnone n (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) x (by simpa using hxJ)
  have hne : μ (x +ᵥ S n) ≠ 0 := by rw [measure_vadd_set]; exact (hpos n).ne'
  exact hne (by rw [disjoint_self.mp hdis, Set.bot_eq_empty, measure_empty])

private lemma exists_greedy_level_extension {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] {μ : Measure G} [μ.IsAddLeftInvariant]
    {S : ℕ → Set G} {E : ℕ → Set G} (hmono : Monotone S) (hmeas : ∀ n, MeasurableSet (S n))
    (hpos : ∀ n, 0 < μ (S n)) (hS0_top : μ (S 0) ≠ ∞) {N n : ℕ}
    (hB_lt : μ (toMeasurable μ (S N - S N)) < ∞) (hE : ∀ m ≤ N, E m ⊆ -S N) (hn : n ≤ N)
    {I : ℕ → Finset G} :
    ∀ (fuel : ℕ) (J : Finset G),
      GreedyValid S E N n (Function.update I n J) →
      (⌊(μ (toMeasurable μ (S N - S N)) / μ (S 0)).toReal⌋₊ + 1) -
        ((Finset.Icc n N).sigma (Function.update I n J)).card ≤ fuel →
      ∃ J_max : Finset G,
        GreedyValid S E N n (Function.update I n J_max) ∧
        ∀ x ∈ E n, ∃ m ∈ Finset.Icc n N, ∃ g' ∈ Function.update I n J_max m,
          ¬ Disjoint (x +ᵥ S n) (g' +ᵥ S m) := by
  classical
  let M : ℕ := ⌊(μ (toMeasurable μ (S N - S N)) / μ (S 0)).toReal⌋₊ + 1
  intro fuel
  induction fuel with
  | zero =>
    intro J hval hfuel
    refine ⟨J, hval, fun x hx ↦ ?_⟩
    by_contra hnone; push Not at hnone
    have hval' := greedyValid_insert hval hx hnone
    have hcard_lt : ((Finset.Icc n N).sigma (Function.update I n (insert x J))).card < M :=
      greedyValid_card_lt hmono hmeas hpos hS0_top hB_lt hE hval'
    have hcard_eq := sigma_card_insert_eq hn I J (not_mem_of_disjoint_update hpos hn I J hnone)
    omega
  | succ k ih =>
    intro J hval hfuel
    by_cases hmax : ∀ x ∈ E n, ∃ m ∈ Finset.Icc n N, ∃ g' ∈ Function.update I n J m,
        ¬ Disjoint (x +ᵥ S n) (g' +ᵥ S m)
    · exact ⟨J, hval, hmax⟩
    · push Not at hmax
      obtain ⟨x, hx, hnone⟩ := hmax
      have hval' := greedyValid_insert hval hx hnone
      have hcard_eq := sigma_card_insert_eq hn I J (not_mem_of_disjoint_update hpos hn I J hnone)
      have hfuel' : M - ((Finset.Icc n N).sigma (Function.update I n (insert x J))).card ≤ k := by
        omega
      exact ih (insert x J) hval' hfuel'

private lemma exists_greedy_covering_family {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] {μ : Measure G} [μ.IsAddLeftInvariant]
    {S : ℕ → Set G} {E : ℕ → Set G} (hmono : Monotone S) (hmeas : ∀ n, MeasurableSet (S n))
    (hpos : ∀ n, 0 < μ (S n)) (hS0_top : μ (S 0) ≠ ∞) {N : ℕ}
    (hB_lt : μ (toMeasurable μ (S N - S N)) < ∞) (hE : ∀ m ≤ N, E m ⊆ -S N) :
    ∃ I : ℕ → Finset G, GreedyValid S E N 0 I ∧
      ∀ n ≤ N, ∀ x ∈ E n, ∃ m ∈ Finset.Icc n N, ∃ g' ∈ I m, ¬ Disjoint (x +ᵥ S n) (g' +ᵥ S m) := by
  classical
  let M : ℕ := ⌊(μ (toMeasurable μ (S N - S N)) / μ (S 0)).toReal⌋₊ + 1
  have hstep : ∀ d : ℕ, d ≤ N + 1 →
      ∃ I : ℕ → Finset G, GreedyValid S E N (N + 1 - d) I ∧
        ∀ n ∈ Finset.Icc (N + 1 - d) N, ∀ x ∈ E n,
          ∃ m ∈ Finset.Icc n N, ∃ g' ∈ I m, ¬ Disjoint (x +ᵥ S n) (g' +ᵥ S m) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨fun _ ↦ ∅, ⟨fun n hn1 hn2 ↦ by omega, fun n₁ hn11 hn12 ↦ by omega⟩,
        fun n hn ↦ by simp only [Finset.mem_Icc] at hn; omega⟩
    | succ d ih =>
      intro hd
      obtain ⟨I, hval, hcov⟩ := ih (Nat.le_of_succ_le hd)
      let n := N - d
      have hn_le : n ≤ N := Nat.sub_le N d
      have hsucc : N + 1 - d = n + 1 := by omega
      have hsub_eq : N + 1 - (d + 1) = n := by omega
      rw [hsucc] at hval hcov
      have hval0 : GreedyValid S E N n (Function.update I n ∅) := by
        refine ⟨fun m hm1 hm2 g hg ↦ ?_, fun n₁ hn₁1 hn₁2 g₁ hg₁ n₂ hn₂1 hn₂2 g₂ hg₂ hne ↦ ?_⟩
        · rcases eq_or_ne m n with rfl | hmn
          · simp at hg
          · rw [Function.update_of_ne hmn] at hg
            exact hval.1 m (by omega) hm2 g hg
        · have hne_n : ∀ {m g}, n ≤ m → m ≤ N → g ∈ Function.update I n ∅ m →
              n + 1 ≤ m ∧ g ∈ I m := fun {m g} hm1 _ hg ↦ by
            rcases eq_or_ne m n with rfl | hmn
            · simp at hg
            · rw [Function.update_of_ne hmn] at hg; exact ⟨by omega, hg⟩
          obtain ⟨hn₁', hg₁'⟩ := hne_n hn₁1 hn₁2 hg₁
          obtain ⟨hn₂', hg₂'⟩ := hne_n hn₂1 hn₂2 hg₂
          exact hval.2 n₁ hn₁' hn₁2 g₁ hg₁' n₂ hn₂' hn₂2 g₂ hg₂' hne
      obtain ⟨J_max, hval_max, hcov_n⟩ := exists_greedy_level_extension hmono hmeas hpos hS0_top
        hB_lt hE hn_le M ∅ hval0 (Nat.sub_le M _)
      refine ⟨Function.update I n J_max, hsub_eq ▸ hval_max, fun k hk x hx ↦ ?_⟩
      rw [hsub_eq, Finset.mem_Icc] at hk
      rcases eq_or_ne k n with rfl | hkn
      · exact hcov_n x hx
      · obtain ⟨m, hm, g', hg', hnd⟩ := hcov k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩) x hx
        have hmn : m ≠ n := by simp only [Finset.mem_Icc] at hm; omega
        exact ⟨m, hm, g', by rwa [Function.update_of_ne hmn], hnd⟩
  obtain ⟨I, hval, hcov⟩ := hstep (N + 1) le_rfl
  rw [Nat.sub_self] at hval hcov
  exact ⟨I, hval, fun n hn x hx ↦ hcov n (Finset.mem_Icc.mpr ⟨Nat.zero_le n, hn⟩) x hx⟩

/-- **Finite Greedy Vitali–Tempelman Covering Inequality**: for a monotone sequence of
measurable positive-finite-measure sets $(S_n)$ with difference-set doubling
$\mu(S_n - S_n) \le C \mu(S_n)$ ($C \ge 0$), any nonnegative function $\varphi \in L^1(B, \mu)$ on
$B = \mathrm{toMeasurable}\,\mu\,(S_N - S_N)$ satisfies the localized weak-type $(1, 1)$ bound on
$-S_N$. -/
theorem measure_biUnion_le_of_monotone_doubling {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] {μ : Measure G} [μ.IsAddLeftInvariant]
    {S : ℕ → Set G} {C : ℝ} (hC : 0 ≤ C) (hmono : Monotone S)
    (hmeas : ∀ n, MeasurableSet (S n)) (hpos : ∀ n, 0 < μ (S n))
    (htop : ∀ n, μ (S n) ≠ ∞) (hdoub : ∀ n, μ (S n - S n) ≤ ENNReal.ofReal C * μ (S n))
    (N : ℕ) {ϕ : G → ℝ} (hϕ_nn : ∀ x, 0 ≤ ϕ x)
    (hϕ_int : IntegrableOn ϕ (toMeasurable μ (S N - S N)) μ)
    {lam : ℝ} (hlam : 0 < lam) :
    μ (⋃ n ≤ N, {x ∈ -S N | lam * (μ (S n)).toReal < ∫ u in x +ᵥ S n, ϕ u ∂μ}) ≤
      ENNReal.ofReal (C / lam * ∫ u in toMeasurable μ (S N - S N), ϕ u ∂μ) := by
  classical
  let B := toMeasurable μ (S N - S N)
  let E : ℕ → Set G := fun n ↦ {x ∈ -S N | lam * (μ (S n)).toReal < ∫ u in x +ᵥ S n, ϕ u ∂μ}
  have hB_lt : μ B < ∞ := by
    change μ (toMeasurable μ (S N - S N)) < ∞
    rw [measure_toMeasurable]
    exact (hdoub N).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (htop N).lt_top)
  obtain ⟨I, hval, hcov⟩ := exists_greedy_covering_family (E := E) hmono hmeas hpos (htop 0) hB_lt
    (fun n _ _ hx ↦ hx.1)
  let seg := (Finset.Icc 0 N).sigma I
  have hcover : (⋃ n ≤ N, E n) ⊆ ⋃ p ∈ seg, p.2 +ᵥ (S p.1 - S p.1) := by
    intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨n, hn, hxE⟩ := hx
    obtain ⟨m, hm, g', hg', hnd⟩ := hcov n hn x hxE
    have hnm : n ≤ m := (Finset.mem_Icc.mp hm).1
    refine mem_iUnion₂.mpr ⟨⟨m, g'⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le m, (Finset.mem_Icc.mp hm).2⟩, hg'⟩, ?_⟩
    exact mem_vadd_sub_of_not_disjoint hmono hnm hnd
  have hsub_B : ∀ p ∈ seg, p.2 +ᵥ S p.1 ⊆ B := fun ⟨m, g'⟩ hp ↦ by
    simp only [seg, Finset.mem_sigma, Finset.mem_Icc] at hp
    exact (vadd_set_subset_sub_of_mem_neg hmono hp.1.2
      (hval.1 m hp.1.1 hp.1.2 g' hp.2).1).trans (subset_toMeasurable μ (S N - S N))
  have hmeas_p : ∀ p ∈ seg, MeasurableSet (p.2 +ᵥ S p.1) := fun ⟨m, g'⟩ _ ↦
    measurableSet_vadd_set g' (hmeas m)
  have hp_bound : ∀ p ∈ seg,
      μ (p.2 +ᵥ S p.1) ≤ ENNReal.ofReal lam⁻¹ * ∫⁻ u in p.2 +ᵥ S p.1, ENNReal.ofReal (ϕ u) ∂μ := by
    rintro ⟨m, g'⟩ hp
    have hp' := hp
    simp only [seg, Finset.mem_sigma, Finset.mem_Icc] at hp
    have hg'E : g' ∈ E m := hval.1 m hp.1.1 hp.1.2 g' hp.2
    have hint_gt : lam * (μ (S m)).toReal < ∫ u in g' +ᵥ S m, ϕ u ∂μ := hg'E.2
    have hmeas_eq : μ (g' +ᵥ S m) = ENNReal.ofReal (μ (S m)).toReal := by
      rw [measure_vadd_set, ENNReal.ofReal_toReal (htop m)]
    have hle_real : (μ (S m)).toReal ≤ lam⁻¹ * ∫ u in g' +ᵥ S m, ϕ u ∂μ := by
      rw [inv_mul_eq_div, le_div_iff₀ hlam, mul_comm]
      exact hint_gt.le
    have hϕ_int_p : IntegrableOn ϕ (g' +ᵥ S m) μ := hϕ_int.mono_set (hsub_B ⟨m, g'⟩ hp')
    have hint_eq : ENNReal.ofReal (∫ u in g' +ᵥ S m, ϕ u ∂μ) =
        ∫⁻ u in g' +ᵥ S m, ENNReal.ofReal (ϕ u) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hϕ_int_p (Eventually.of_forall fun _ ↦ hϕ_nn _)
    rw [hmeas_eq]
    calc ENNReal.ofReal (μ (S m)).toReal
        ≤ ENNReal.ofReal (lam⁻¹ * ∫ u in g' +ᵥ S m, ϕ u ∂μ) := ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal lam⁻¹ * ENNReal.ofReal (∫ u in g' +ᵥ S m, ϕ u ∂μ) :=
          ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le)
      _ = ENNReal.ofReal lam⁻¹ * ∫⁻ u in g' +ᵥ S m, ENNReal.ofReal (ϕ u) ∂μ := by rw [hint_eq]
  have hsum_B : ∑ p ∈ seg, μ (p.2 +ᵥ S p.1) ≤
      ENNReal.ofReal lam⁻¹ * ENNReal.ofReal (∫ u in B, ϕ u ∂μ) := by
    calc ∑ p ∈ seg, μ (p.2 +ᵥ S p.1)
        ≤ ∑ p ∈ seg, ENNReal.ofReal lam⁻¹ * ∫⁻ u in p.2 +ᵥ S p.1, ENNReal.ofReal (ϕ u) ∂μ :=
          Finset.sum_le_sum hp_bound
      _ = ENNReal.ofReal lam⁻¹ * ∑ p ∈ seg, ∫⁻ u in p.2 +ᵥ S p.1, ENNReal.ofReal (ϕ u) ∂μ :=
          (Finset.mul_sum _ _ _).symm
      _ = ENNReal.ofReal lam⁻¹ * ∫⁻ u in ⋃ p ∈ seg, p.2 +ᵥ S p.1, ENNReal.ofReal (ϕ u) ∂μ := by
          rw [lintegral_biUnion_finset (greedyValid_pairwiseDisjoint hval) hmeas_p]
      _ ≤ ENNReal.ofReal lam⁻¹ * ∫⁻ u in B, ENNReal.ofReal (ϕ u) ∂μ := by
          gcongr; exact iUnion₂_subset hsub_B
      _ = ENNReal.ofReal lam⁻¹ * ENNReal.ofReal (∫ u in B, ϕ u ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal hϕ_int (Eventually.of_forall fun _ ↦ hϕ_nn _)]
  calc μ (⋃ n ≤ N, E n)
      ≤ μ (⋃ p ∈ seg, p.2 +ᵥ (S p.1 - S p.1)) := measure_mono hcover
    _ ≤ ∑ p ∈ seg, μ (p.2 +ᵥ (S p.1 - S p.1)) := measure_biUnion_finset_le _ _
    _ = ∑ p ∈ seg, μ (S p.1 - S p.1) := Finset.sum_congr rfl fun p _ ↦ measure_vadd_set _ _
    _ ≤ ∑ p ∈ seg, ENNReal.ofReal C * μ (S p.1) := Finset.sum_le_sum fun p _ ↦ hdoub p.1
    _ = ENNReal.ofReal C * ∑ p ∈ seg, μ (p.2 +ᵥ S p.1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by rw [measure_vadd_set]
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal lam⁻¹ * ENNReal.ofReal (∫ u in B, ϕ u ∂μ)) :=
        mul_le_mul_right hsum_B _
    _ = ENNReal.ofReal (C / lam * ∫ u in B, ϕ u ∂μ) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le), ← ENNReal.ofReal_mul hC]
        congr 1; rw [← mul_assoc, ← div_eq_mul_inv]

private lemma setIntegral_vadd_eq_setIntegral {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd G] {μ : Measure G} [μ.IsAddLeftInvariant] (g : G) {s : Set G}
    (hs : MeasurableSet s) (ϕ : G → ℝ) :
    ∫ u in g +ᵥ s, ϕ u ∂μ = ∫ y in s, ϕ (g + y) ∂μ := by
  have hgs : MeasurableSet (g +ᵥ s) := measurableSet_vadd_set g hs
  rw [← integral_indicator hgs, ← integral_indicator hs]
  have hfun : (fun y ↦ s.indicator (fun x ↦ ϕ (g + x)) y) =
      fun y ↦ (g +ᵥ s).indicator ϕ (g + y) := by
    ext y; by_cases hy : y ∈ s
    · have hgy : g + y ∈ g +ᵥ s := ⟨y, hy, rfl⟩
      simp [hy, hgy]
    · have hgy : g + y ∉ g +ᵥ s := fun ⟨z, hz, hzy⟩ ↦ hy (add_left_cancel hzy ▸ hz)
      simp [hy, hgy]
  rw [hfun, integral_add_left_eq_self]

/-- **Scale-$N$ Calderón Transference Principle**: under monotone difference-set doubling
$\mu(S_n - S_n) \le C \mu(S_n)$ ($C \ge 0$) and inversion invariance $\mu(-S_N) = \mu(S_N)$, the
truncated maximal function over $n \le N$ satisfies the weak-type $(1, 1)$ bound with constant
$C^2$ without requiring any Følner or absorption hypothesis. -/
theorem calderon_transference_scale_le {G : Type v} {Ω : Type u} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] [MeasurableSpace Ω]
    {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : G → Ω → Ω}
    (hγ : IsMeasurePreservingAddAction γ P) {S : ℕ → Set G} {C : ℝ} (hC : 0 ≤ C)
    (hmono : Monotone S) (hmeas : ∀ n, MeasurableSet (S n))
    (hpos : ∀ n, 0 < μ (S n)) (htop : ∀ n, μ (S n) ≠ ∞)
    (hdoub : ∀ n, μ (S n - S n) ≤ ENNReal.ofReal C * μ (S n))
    {f : Ω → ℝ} (hf : Integrable f P) {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    P {ω | ∃ n ≤ N, lam < |addActionSetAvg μ (S n) γ f ω|} ≤
      ENNReal.ofReal (C ^ 2 / lam * ∫ ω, |f ω| ∂P) := by
  let f₀ := hf.aestronglyMeasurable.mk f
  let g₀ : Ω → ℝ := fun ω ↦ |f₀ ω|
  have hg₀_meas : Measurable g₀ :=
    continuous_abs.measurable.comp hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₀_nn : ∀ ω, 0 ≤ g₀ ω := fun ω ↦ abs_nonneg _
  have hg₀_ae : g₀ =ᵐ[P] fun ω ↦ |f ω| := hf.aestronglyMeasurable.ae_eq_mk.symm.mono fun _ h ↦
    congrArg abs h
  have hg₀_int : Integrable g₀ P := hf.abs.congr hg₀_ae.symm
  have hg₀_int_eq : ∫ ω, g₀ ω ∂P = ∫ ω, |f ω| ∂P := integral_congr_ae hg₀_ae
  let Ω_N : Set Ω := {ω | ∃ n ≤ N, lam < |addActionSetAvg μ (S n) γ f ω|}
  let Ω₀_N : Set Ω := {ω | ∃ n ≤ N, lam < addActionSetAvg μ (S n) γ g₀ ω}
  have havg_le : ∀ n ω, |addActionSetAvg μ (S n) γ f₀ ω| ≤ addActionSetAvg μ (S n) γ g₀ ω := by
    intro n ω
    let νₙ : Measure G := (μ (S n))⁻¹ • μ.restrict (S n)
    rw [addActionSetAvg_eq_addActionMeasureAvg, addActionSetAvg_eq_addActionMeasureAvg]
    change |∫ x, f₀ (γ x ω) ∂νₙ| ≤ ∫ x, |f₀ (γ x ω)| ∂νₙ
    by_cases hint : Integrable (fun x ↦ f₀ (γ x ω)) νₙ
    · simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ f₀ (γ x ω))
    · rw [integral_undef hint, abs_zero]
      exact integral_nonneg fun x ↦ abs_nonneg _
  have hP_le : P Ω_N ≤ P Ω₀_N := by
    have hae_fin : ∀ᵐ ω ∂P, ∀ n ∈ Finset.range (N + 1),
        addActionSetAvg μ (S n) γ f ω = addActionSetAvg μ (S n) γ f₀ ω :=
      (ae_ball_iff (Finset.range (N + 1)).countable_toSet).mpr fun n _ ↦ by
        simp only [addActionSetAvg_eq_addActionMeasureAvg]
        have : IsFiniteMeasure ((μ (S n))⁻¹ • μ.restrict (S n)) :=
          ⟨by simp [ENNReal.inv_mul_cancel (hpos n).ne' (htop n)]⟩
        exact addActionMeasureAvg_congr_ae hγ hf.aestronglyMeasurable.ae_eq_mk
    have hdiff_null : P (Ω_N \ Ω₀_N) = 0 := by
      refine measure_mono_null (fun ω ⟨h1, h2⟩ ↦ ?_) (ae_iff.mp hae_fin)
      intro heq
      obtain ⟨n, hn, hlt⟩ := h1
      apply h2
      refine ⟨n, hn, ?_⟩
      rw [heq n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))] at hlt
      exact hlt.trans_le (havg_le n ω)
    calc P Ω_N ≤ P (Ω₀_N ∪ (Ω_N \ Ω₀_N)) := measure_mono fun ω hω ↦ by
            by_cases h0 : ω ∈ Ω₀_N <;> [exact Or.inl h0; exact Or.inr ⟨hω, h0⟩]
      _ ≤ P Ω₀_N + P (Ω_N \ Ω₀_N) := measure_union_le _ _
      _ = P Ω₀_N := by rw [hdiff_null, add_zero]
  have hΩ₀_meas : MeasurableSet Ω₀_N := by
    have h_each : ∀ n : ℕ, Measurable (fun ω ↦ addActionSetAvg μ (S n) γ g₀ ω) := fun n ↦ by
      simp only [addActionSetAvg_eq_addActionMeasureAvg]
      exact (hg₀_meas.comp (hγ.measurable_uncurry.comp measurable_swap)).stronglyMeasurable
        |>.integral_prod_right'.measurable
    have h_eq : Ω₀_N = ⋃ n ∈ Finset.range (N + 1),
        {ω | lam < addActionSetAvg μ (S n) γ g₀ ω} := by
      ext ω; simp [Ω₀_N]
    rw [h_eq]
    exact Finset.measurableSet_biUnion _ fun n _ ↦ measurableSet_lt measurable_const (h_each n)
  let B := toMeasurable μ (S N - S N)
  have hB_meas : MeasurableSet B := measurableSet_toMeasurable μ (S N - S N)
  have hB_le : μ B ≤ ENNReal.ofReal C * μ (S N) := by
    rw [measure_toMeasurable]; exact hdoub N
  have hB_lt : μ B < ∞ := hB_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (htop N).lt_top)
  have : IsFiniteMeasure (μ.restrict B) := ⟨by simp [hB_lt]⟩
  have hae_slice : ∀ᵐ ω ∂P, IntegrableOn (fun u ↦ g₀ (γ u ω)) B μ :=
    ae_integrable_slice_of_integrable (μ.restrict B) hγ hg₀_int
  let A : Set (G × Ω) := {q : G × Ω | q.1 ∈ -S N ∧ γ q.1 q.2 ∈ Ω₀_N}
  have hA_meas : MeasurableSet A :=
    (measurable_fst (hmeas N).neg).inter (hγ.measurable_uncurry hΩ₀_meas)
  have h_lhs : (μ.prod P) A = μ (S N) * P Ω₀_N := by
    rw [Measure.prod_apply hA_meas]
    have h_in : ∀ g : G, P {ω | (g, ω) ∈ A} = (-S N).indicator (fun _ ↦ P Ω₀_N) g := fun g ↦ by
      by_cases hg : g ∈ -S N
      · have hset : {ω | (g, ω) ∈ A} = γ g ⁻¹' Ω₀_N := by
          ext ω; simp only [A, mem_ofPred_eq, mem_preimage, hg, true_and]
        rw [hset, (hγ.measurePreserving g).measure_preimage hΩ₀_meas.nullMeasurableSet,
          indicator_of_mem hg]
      · have hset : {ω | (g, ω) ∈ A} = ∅ := by
          ext ω; simp only [A, mem_ofPred_eq, mem_empty_iff_false, hg, false_and]
        rw [hset, measure_empty, indicator_of_notMem hg]
    have h_int : ∫⁻ g, P (Prod.mk g ⁻¹' A) ∂μ =
        ∫⁻ g, (-S N).indicator (fun _ ↦ P Ω₀_N) g ∂μ := lintegral_congr h_in
    rw [h_int, lintegral_indicator (hmeas N).neg, setLIntegral_const, μ.measure_neg (S N),
      mul_comm]
  have h_slice_bound : ∀ᵐ ω ∂P,
      μ {g | (g, ω) ∈ A} ≤ ENNReal.ofReal (C / lam) * ∫⁻ u in B, ENNReal.ofReal (g₀ (γ u ω)) ∂μ :=
    hae_slice.mono fun ω hω_int ↦ by
      have hsub : {g | (g, ω) ∈ A} ⊆
          ⋃ n ≤ N, {g ∈ -S N | lam * (μ (S n)).toReal < ∫ u in g +ᵥ S n, g₀ (γ u ω) ∂μ} := by
        intro g ⟨hg_neg, hg_om⟩
        obtain ⟨n, hn, hlt⟩ := hg_om
        refine mem_iUnion₂.mpr ⟨n, hn, hg_neg, ?_⟩
        have h_pos_sn : 0 < (μ (S n)).toReal := ENNReal.toReal_pos (hpos n).ne' (htop n)
        have havg_eq : addActionSetAvg μ (S n) γ g₀ (γ g ω) =
            (μ (S n)).toReal⁻¹ * ∫ u in g +ᵥ S n, g₀ (γ u ω) ∂μ := by
          rw [addActionSetAvg_eq_addActionMeasureAvg, addActionMeasureAvg_def,
            integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
            setIntegral_vadd_eq_setIntegral g (hmeas n)]
          congr 1; refine setIntegral_congr_fun (hmeas n) fun y _ ↦ ?_
          rw [← hγ.map_add, add_comm y g]
        rw [havg_eq, ← div_eq_inv_mul, lt_div_iff₀ h_pos_sn] at hlt
        exact hlt
      have hvit := measure_biUnion_le_of_monotone_doubling hC hmono hmeas hpos htop hdoub N
        (fun u ↦ hg₀_nn (γ u ω)) hω_int hlam
      refine (measure_mono hsub).trans (hvit.trans_eq ?_)
      rw [ENNReal.ofReal_mul (div_nonneg hC hlam.le),
        ofReal_integral_eq_lintegral_ofReal hω_int (Eventually.of_forall fun _ ↦ hg₀_nn _)]
  have h_rhs : (μ.prod P) A ≤ μ (S N) * ENNReal.ofReal (C ^ 2 / lam * ∫ ω, |f ω| ∂P) := by
    rw [Measure.prod_apply_symm hA_meas]
    calc ∫⁻ ω, μ {g | (g, ω) ∈ A} ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (C / lam) * ∫⁻ u in B, ENNReal.ofReal (g₀ (γ u ω)) ∂μ ∂P :=
          lintegral_mono_ae h_slice_bound
      _ = ENNReal.ofReal (C / lam) * ∫⁻ ω, ∫⁻ u in B, ENNReal.ofReal (g₀ (γ u ω)) ∂μ ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (C / lam) * ∫⁻ u in B, ∫⁻ ω, ENNReal.ofReal (g₀ (γ u ω)) ∂P ∂μ := by
          congr 1
          have haemeas : AEMeasurable (uncurry fun u ω ↦ ENNReal.ofReal (g₀ (γ u ω)))
              ((μ.restrict B).prod P) :=
            (hg₀_meas.comp hγ.measurable_uncurry).ennreal_ofReal.aemeasurable
          exact (lintegral_lintegral_swap haemeas).symm
      _ = ENNReal.ofReal (C / lam) * ∫⁻ _u in B, ENNReal.ofReal (∫ ω, |f ω| ∂P) ∂μ := by
          congr 1; refine setLIntegral_congr_fun hB_meas fun u _ ↦ ?_
          have hmap := (hγ.measurePreserving u).map_eq
          have htr : ∫⁻ x, ENNReal.ofReal (g₀ x) ∂Measure.map (γ u) P =
              ∫⁻ x, ENNReal.ofReal (g₀ (γ u x)) ∂P :=
            lintegral_map hg₀_meas.ennreal_ofReal (hγ.measurable_apply u)
          rw [hmap] at htr
          rw [← htr, ← ofReal_integral_eq_lintegral_ofReal hg₀_int (Eventually.of_forall hg₀_nn),
            hg₀_int_eq]
      _ = ENNReal.ofReal (C / lam) * (μ B * ENNReal.ofReal (∫ ω, |f ω| ∂P)) := by
          rw [setLIntegral_const]; ring
      _ ≤ ENNReal.ofReal (C / lam) *
            ((ENNReal.ofReal C * μ (S N)) * ENNReal.ofReal (∫ ω, |f ω| ∂P)) := by
          gcongr
      _ = μ (S N) * ENNReal.ofReal (C ^ 2 / lam * ∫ ω, |f ω| ∂P) := by
          calc ENNReal.ofReal (C / lam) *
                  ((ENNReal.ofReal C * μ (S N)) * ENNReal.ofReal (∫ ω, |f ω| ∂P))
              = μ (S N) * ((ENNReal.ofReal (C / lam) * ENNReal.ofReal C) *
                  ENNReal.ofReal (∫ ω, |f ω| ∂P)) := by ring
            _ = μ (S N) * ENNReal.ofReal (C ^ 2 / lam * ∫ ω, |f ω| ∂P) := by
                rw [← ENNReal.ofReal_mul (div_nonneg hC hlam.le),
                  ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hC hlam.le) hC)]
                congr 2; ring
  have hΩ₀_le : P Ω₀_N ≤ ENNReal.ofReal (C ^ 2 / lam * ∫ ω, |f ω| ∂P) :=
    (ENNReal.mul_le_mul_iff_right (hpos N).ne' (htop N)).mp (h_lhs.symm.trans_le h_rhs)
  exact hP_le.trans hΩ₀_le

/-- **Calderón Transference Weak-Type `(1, 1)` Maximal Inequality** (passing $N \to \infty$
by monotone continuity from below). -/
theorem calderon_transference_weakType_le {G : Type v} {Ω : Type u} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] [MeasurableSpace Ω]
    {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : G → Ω → Ω}
    (hγ : IsMeasurePreservingAddAction γ P) {S : ℕ → Set G} {C : ℝ} (hC : 0 ≤ C)
    (hmono : Monotone S) (hmeas : ∀ n, MeasurableSet (S n))
    (hpos : ∀ n, 0 < μ (S n)) (htop : ∀ n, μ (S n) ≠ ∞)
    (hdoub : ∀ n, μ (S n - S n) ≤ ENNReal.ofReal C * μ (S n))
    {f : Ω → ℝ} (hf : Integrable f P) {lam : ℝ} (hlam : 0 < lam) :
    P {ω | ∃ n : ℕ, lam < |addActionSetAvg μ (S n) γ f ω|} ≤
      ENNReal.ofReal (C ^ 2 / lam * ∫ ω, |f ω| ∂P) := by
  let U : ℕ → Set Ω := fun N ↦ {ω | ∃ n ≤ N, lam < |addActionSetAvg μ (S n) γ f ω|}
  have hU_mono : Monotone U := fun m n hmn ω ⟨k, hk, hlt⟩ ↦ ⟨k, hk.trans hmn, hlt⟩
  have hU_eq : {ω | ∃ n : ℕ, lam < |addActionSetAvg μ (S n) γ f ω|} = ⋃ N : ℕ, U N := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, U]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, n, le_rfl, hn⟩, fun ⟨_, n, _, hn⟩ ↦ ⟨n, hn⟩⟩
  rw [hU_eq, hU_mono.measure_iUnion]
  exact iSup_le fun N ↦
    calderon_transference_scale_le hγ hC hmono hmeas hpos htop hdoub hf hlam N

/-- Every monotone sequence of measurable positive-finite-measure sets with difference-set
doubling $\mu(S_n - S_n) \le C \mu(S_n)$ satisfies `HasWeakTypeMaximalSetSeq` with constant
$C^2$. -/
theorem hasWeakTypeMaximalSetSeq_of_monotone_doubling {G : Type v} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SFinite μ]
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {S : ℕ → Set G} {C : ℝ} (hC : 0 ≤ C)
    (hmono : Monotone S) (hmeas : ∀ n, MeasurableSet (S n)) (hpos : ∀ n, 0 < μ (S n))
    (htop : ∀ n, μ (S n) ≠ ∞) (hdoub : ∀ n, μ (S n - S n) ≤ ENNReal.ofReal C * μ (S n)) :
    HasWeakTypeMaximalSetSeq.{u, v} μ S (C ^ 2) :=
  fun P _ γ hγ f hf lam hlam ↦
    calderon_transference_weakType_le (P := P) (γ := γ) hγ hC hmono hmeas hpos htop hdoub
      (f := f) hf (lam := lam) hlam

end VitaliCalderon

/-! ### 3. Banach-Principle Pointwise Upgrade and Tempelman's Pointwise Ergodic Theorem -/

section PointwiseErgodic

private lemma measure_condExp_gt_le {G Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (γ : G → Ω → Ω) {h : Ω → ℝ} (hh : Integrable h P) {t : ℝ} (ht : 0 < t) :
    P {ω | t < |P[h | addActionInvariantSigma γ P] ω|} ≤
      ENNReal.ofReal (t⁻¹ * ∫ ω, |h ω| ∂P) := by
  let g := P[h | addActionInvariantSigma γ P]
  have hg_meas : AEStronglyMeasurable g P :=
    (stronglyMeasurable_condExp (μ := P) (m := addActionInvariantSigma γ P)
      (f := h)).mono (addActionInvariantSigma_le γ P) |>.aestronglyMeasurable
  have _hg_int : Integrable g P := integrable_condExp
  have hmarkov : ENNReal.ofReal t * P {ω | t < |g ω|} ≤ ∫⁻ ω, ‖g ω‖ₑ ∂P := by
    have hsub : {ω | t < |g ω|} ⊆ {ω | ENNReal.ofReal t ≤ ‖g ω‖ₑ} := fun ω hω ↦ by
      rw [mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hω)
    exact (mul_le_mul_right (measure_mono hsub) _).trans
      (mul_meas_ge_le_lintegral₀ hg_meas.eNorm (ENNReal.ofReal t))
  have hce_le : ∫⁻ ω, ‖g ω‖ₑ ∂P ≤ ENNReal.ofReal (∫ ω, |h ω| ∂P) := by
    have h1 : ∫⁻ ω, ‖g ω‖ₑ ∂P = eLpNorm g 1 P := (eLpNorm_one_eq_lintegral_eNorm hg_meas).symm
    have h2 : eLpNorm g 1 P ≤ eLpNorm h 1 P := eLpNorm_condExp_le_eLpNorm h le_rfl
    have h3 : eLpNorm h 1 P = ENNReal.ofReal (∫ ω, |h ω| ∂P) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable,
        ofReal_integral_eq_lintegral_ofReal hh.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      refine lintegral_congr fun ω ↦ ?_
      simp [Real.eNorm_eq_ofReal_abs]
    exact h1.trans_le (h2.trans_eq h3)
  have hmul : ENNReal.ofReal t * P {ω | t < |g ω|} ≤ ENNReal.ofReal (∫ ω, |h ω| ∂P) :=
    hmarkov.trans hce_le
  have ht_pos : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  calc P {ω | t < |g ω|}
      ≤ ENNReal.ofReal (∫ ω, |h ω| ∂P) / ENNReal.ofReal t :=
        (ENNReal.le_div_iff_mul_le (Or.inl ht_pos) (Or.inl ENNReal.ofReal_ne_top)).mpr
          (by rwa [mul_comm])
    _ = ENNReal.ofReal (t⁻¹ * ∫ ω, |h ω| ∂P) := by
        rw [← ENNReal.ofReal_div_of_pos ht, div_eq_inv_mul]

/-- **Banach Principle / $L^1$-Density Pointwise Upgrade**: every sequence of probability
measures $(\nu_n)$ that is asymptotically translation invariant and satisfies a weak-type $(1, 1)$
maximal inequality is a pointwise averaging sequence of probability measures. -/
theorem isPointwiseAveragingMeasureSeq_of_weakType_of_asymptoticallyInvariant {G : Type v}
    [AddCommGroup G] [MeasurableSpace G] {ν : ℕ → Measure G}
    (hν_prob : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n))
    (hν_asymp : IsAsymptoticallyAddInvariantMeasureSeq ν) {K : ℝ} (hK : 0 ≤ K)
    (hweak : HasWeakTypeMaximalMeasureSeq.{u, v} ν K) :
    IsPointwiseAveragingMeasureSeq.{u, v} ν := by
  refine ⟨hν_prob, fun {Ω} _ P _ γ hγ f hf ↦ ?_⟩
  let bad : ℝ → Set Ω := fun ε ↦
    {ω | ∃ᶠ n in atTop, ε < |addActionMeasureAvg (ν n) γ f ω -
      P[f | addActionInvariantSigma γ P] ω|}
  have hbad_null : ∀ ε : ℝ, 0 < ε → P (bad ε) = 0 := fun ε hε ↦ by
    have hδ_le : ∀ δ : ℝ, 0 < δ → P (bad ε) ≤ ENNReal.ofReal δ := fun δ hδ ↦ by
      have hK1_pos : 0 < 4 * (K + 1) := by positivity
      let η : ℝ := δ * ε / (4 * (K + 1))
      have hη : 0 < η := div_pos (mul_pos hδ hε) hK1_pos
      obtain ⟨u, hu_int, hu_dist, hu_lim⟩ :=
        hν_asymp.exists_ae_tendsto_l1_approx hν_prob hγ hf hη
      let h : Ω → ℝ := f - u
      have hh_int : Integrable h P := hf.sub hu_int
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hν_prob
      have hae_sub : ∀ᵐ ω ∂P, ∀ n : ℕ, n₀ ≤ n →
          addActionMeasureAvg (ν n) γ h ω =
            addActionMeasureAvg (ν n) γ f ω - addActionMeasureAvg (ν n) γ u ω := by
        rw [ae_all_iff]
        intro n
        by_cases hn : n₀ ≤ n
        · have : IsProbabilityMeasure (ν n) := hn₀ n hn
          exact (addActionMeasureAvg_sub_ae (ν := ν n) hγ hf hu_int).mono fun _ hω _ ↦ hω
        · exact Eventually.of_forall fun _ hn' ↦ absurd hn' hn
      have hae_ce : P[h | addActionInvariantSigma γ P] =ᵐ[P]
          P[f | addActionInvariantSigma γ P] - P[u | addActionInvariantSigma γ P] :=
        condExp_sub hf hu_int (addActionInvariantSigma γ P)
      let M₁ : Set Ω := {ω | ∃ n : ℕ, ε / 4 < |addActionMeasureAvg (ν n) γ h ω|}
      let M₂ : Set Ω := {ω | ε / 4 < |P[h | addActionInvariantSigma γ P] ω|}
      have h_good_sub : ∀ᵐ ω ∂P, ω ∈ bad ε → ω ∈ M₁ ∪ M₂ := by
        filter_upwards [hu_lim, hae_sub, hae_ce] with ω hω_lim hω_sub hω_ce hω_bad
        have hω_ev_u : ∀ᶠ n in atTop,
            |addActionMeasureAvg (ν n) γ u ω - P[u | addActionInvariantSigma γ P] ω| < ε / 2 :=
          eventually_atTop.mpr <| by
            simpa only [Real.dist_eq] using Metric.tendsto_atTop.mp hω_lim (ε / 2) (half_pos hε)
        have hω_ev : ∀ᶠ n in atTop, n₀ ≤ n ∧
            |addActionMeasureAvg (ν n) γ u ω - P[u | addActionInvariantSigma γ P] ω| < ε / 2 :=
          (eventually_ge_atTop n₀).and hω_ev_u
        obtain ⟨n, ⟨hn_ge, hn_u⟩, hn_f⟩ := (hω_ev.and_frequently hω_bad).exists
        have havg_eq : addActionMeasureAvg (ν n) γ f ω - addActionMeasureAvg (ν n) γ u ω =
            addActionMeasureAvg (ν n) γ h ω := (hω_sub n hn_ge).symm
        have hce_eq : P[f | addActionInvariantSigma γ P] ω -
            P[u | addActionInvariantSigma γ P] ω = P[h | addActionInvariantSigma γ P] ω :=
          hω_ce.symm
        have htri : ε < |addActionMeasureAvg (ν n) γ h ω - P[h | addActionInvariantSigma γ P] ω| +
            |addActionMeasureAvg (ν n) γ u ω - P[u | addActionInvariantSigma γ P] ω| := by
          calc ε < |addActionMeasureAvg (ν n) γ f ω -
                P[f | addActionInvariantSigma γ P] ω| := hn_f
            _ = |(addActionMeasureAvg (ν n) γ h ω - P[h | addActionInvariantSigma γ P] ω) +
                  (addActionMeasureAvg (ν n) γ u ω - P[u | addActionInvariantSigma γ P] ω)| := by
                congr 1; rw [← havg_eq, ← hce_eq]; ring
            _ ≤ _ := abs_add_le _ _
        have hsum_gt : ε / 2 < |addActionMeasureAvg (ν n) γ h ω| +
            |P[h | addActionInvariantSigma γ P] ω| := by
          linarith [abs_sub (addActionMeasureAvg (ν n) γ h ω)
            (P[h | addActionInvariantSigma γ P] ω)]
        by_contra hnot
        simp only [M₁, M₂, mem_union, mem_ofPred_eq, not_or, not_exists, not_lt] at hnot
        linarith [hnot.1 n, hnot.2]
      have hbad_le : P (bad ε) ≤ P M₁ + P M₂ := by
        have hnull : P (bad ε \ (M₁ ∪ M₂)) = 0 := by
          refine measure_mono_null ?_ (ae_iff.mp h_good_sub)
          intro ω ⟨h1, h2⟩ hω
          exact h2 (hω h1)
        calc P (bad ε) ≤ P ((M₁ ∪ M₂) ∪ (bad ε \ (M₁ ∪ M₂))) := measure_mono fun ω hω ↦ by
                by_cases hm : ω ∈ M₁ ∪ M₂ <;> [exact Or.inl hm; exact Or.inr ⟨hω, hm⟩]
          _ ≤ P (M₁ ∪ M₂) + P (bad ε \ (M₁ ∪ M₂)) := measure_union_le _ _
          _ ≤ P M₁ + P M₂ := by rw [hnull, add_zero]; exact measure_union_le _ _
      have hM₁_le : P M₁ ≤ ENNReal.ofReal (K / (ε / 4) * ∫ ω, |h ω| ∂P) :=
        hweak P γ hγ h hh_int (by linarith)
      have hM₂_le : P M₂ ≤ ENNReal.ofReal ((ε / 4)⁻¹ * ∫ ω, |h ω| ∂P) :=
        measure_condExp_gt_le γ hh_int (by linarith)
      have h_int_nn : 0 ≤ ∫ ω, |h ω| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
      have h_sum_real : K / (ε / 4) * ∫ ω, |h ω| ∂P + (ε / 4)⁻¹ * ∫ ω, |h ω| ∂P ≤ δ := by
        calc K / (ε / 4) * ∫ ω, |h ω| ∂P + (ε / 4)⁻¹ * ∫ ω, |h ω| ∂P
            = (4 * (K + 1) / ε) * ∫ ω, |h ω| ∂P := by field_simp
          _ ≤ (4 * (K + 1) / ε) * η :=
              mul_le_mul_of_nonneg_left hu_dist.le (by positivity)
          _ = δ := by simp only [η]; field_simp
      calc P (bad ε) ≤ P M₁ + P M₂ := hbad_le
        _ ≤ ENNReal.ofReal (K / (ε / 4) * ∫ ω, |h ω| ∂P) +
              ENNReal.ofReal ((ε / 4)⁻¹ * ∫ ω, |h ω| ∂P) := add_le_add hM₁_le hM₂_le
        _ = ENNReal.ofReal (K / (ε / 4) * ∫ ω, |h ω| ∂P + (ε / 4)⁻¹ * ∫ ω, |h ω| ∂P) :=
            (ENNReal.ofReal_add (mul_nonneg (div_nonneg hK (by linarith)) h_int_nn)
              (mul_nonneg (inv_nonneg.mpr (by linarith)) h_int_nn)).symm
        _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal h_sum_real
    refine le_antisymm ?_ bot_le
    have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    exact ge_of_tendsto htend (Eventually.of_forall fun k ↦ hδ_le _ (by positivity))
  have hunion : P (⋃ m : ℕ, bad (((m : ℝ) + 1)⁻¹)) = 0 :=
    measure_iUnion_null fun m ↦ hbad_null _ (by positivity)
  have hae_good : ∀ᵐ ω ∂P, ω ∉ ⋃ m : ℕ, bad (((m : ℝ) + 1)⁻¹) := by
    have heq : {a | ¬ a ∉ ⋃ m : ℕ, bad (((m : ℝ) + 1)⁻¹)} = ⋃ m : ℕ, bad (((m : ℝ) + 1)⁻¹) := by
      ext a; simp
    rw [ae_iff, heq]
    exact hunion
  filter_upwards [hae_good] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have hnot_freq : ¬ ∃ᶠ n in atTop, ((m : ℝ) + 1)⁻¹ <
      |addActionMeasureAvg (ν n) γ f ω - P[f | addActionInvariantSigma γ P] ω| := fun hfreq ↦
    hω (mem_iUnion.mpr ⟨m, hfreq⟩)
  rw [Filter.not_frequently] at hnot_freq
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hnot_freq.mono fun n hn ↦ not_lt.mp hn)
  exact ⟨N, fun n hn ↦ (hN n hn).trans_lt (by simpa [one_div] using hm)⟩

/-- Ergodic specialization of `IsPointwiseAveragingMeasureSeq`: for an ergodic action on a
probability space, $A_{\nu_n}^\gamma f(\omega) \to \int_\Omega f\,\mathrm{d}P$ $P$-a.e. -/
theorem IsPointwiseAveragingMeasureSeq.tendsto_integral_of_isErgodicAddAction {G : Type v}
    [AddMonoid G] [MeasurableSpace G] {ν : ℕ → Measure G}
    (hν : IsPointwiseAveragingMeasureSeq.{u, v} ν) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : G → Ω → Ω}
    (hγ : IsMeasurePreservingAddAction γ P) (herg : IsErgodicAddAction γ P)
    {f : Ω → ℝ} (hf : Integrable f P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ addActionMeasureAvg (ν n) γ f ω) atTop (𝓝 (∫ ω', f ω' ∂P)) := by
  filter_upwards [hν.2 P γ hγ f hf, herg.condExp_ae_eq_integral hf] with ω hlim hce
  rwa [hce] at hlim

/-- Ergodic specialization of `IsPointwiseAveragingSetSeq`: for an ergodic action on a
probability space, $A_{S_n}^\gamma f(\omega) \to \int_\Omega f\,\mathrm{d}P$ $P$-a.e. -/
theorem IsPointwiseAveragingSetSeq.tendsto_integral_of_isErgodicAddAction {G : Type v}
    [AddMonoid G] [MeasurableSpace G] {μ : Measure G} {S : ℕ → Set G}
    (hS : IsPointwiseAveragingSetSeq.{u, v} μ S) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : G → Ω → Ω}
    (hγ : IsMeasurePreservingAddAction γ P) (herg : IsErgodicAddAction γ P)
    {f : Ω → ℝ} (hf : Integrable f P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ addActionSetAvg μ (S n) γ f ω) atTop (𝓝 (∫ ω', f ω' ∂P)) := by
  filter_upwards [hS.2 P γ hγ f hf, herg.condExp_ae_eq_integral hf] with ω hlim hce
  rwa [hce] at hlim

/-- **Tempelman's Pointwise Ergodic Theorem**: every monotone additive Følner sequence $(S_n)$
of measurable positive-finite-measure sets satisfying difference-set doubling
$\mu(S_n - S_n) \le C \mu(S_n)$ on a commutative group with left- and inversion-invariant
$S$-finite measure $\mu$ is a pointwise averaging sequence of sets. -/
theorem isPointwiseAveragingSetSeq_of_monotone_doubling_isAddFoelner {G : Type v}
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {S : ℕ → Set G} {C : ℝ} (hC : 0 ≤ C) (hmono : Monotone S)
    (hmeas : ∀ n, MeasurableSet (S n)) (hpos : ∀ n, 0 < μ (S n))
    (htop : ∀ n, μ (S n) ≠ ∞) (hdoub : ∀ n, μ (S n - S n) ≤ ENNReal.ofReal C * μ (S n))
    (hfoel : IsAddFoelner G μ atTop S) :
    IsPointwiseAveragingSetSeq.{u, v} μ S := by
  have hS_ev : ∀ᶠ n in atTop, MeasurableSet (S n) ∧ μ (S n) ≠ 0 ∧ μ (S n) ≠ ∞ :=
    Eventually.of_forall fun n ↦ ⟨hmeas n, (hpos n).ne', htop n⟩
  have hweak_m : HasWeakTypeMaximalMeasureSeq.{u, v}
      (fun n ↦ (μ (S n))⁻¹ • μ.restrict (S n)) (C ^ 2) :=
    (hasWeakTypeMaximalSetSeq_iff_measureSeq μ S (C ^ 2)).mp
      (hasWeakTypeMaximalSetSeq_of_monotone_doubling hC hmono hmeas hpos htop hdoub)
  have hprob : ∀ᶠ n in atTop, IsProbabilityMeasure ((μ (S n))⁻¹ • μ.restrict (S n)) :=
    Eventually.of_forall fun n ↦ ⟨by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        ENNReal.inv_mul_cancel (hpos n).ne' (htop n)]⟩
  have hasymp := isAsymptoticallyAddInvariantMeasureSeq_of_isAddFoelner hfoel
  exact (isPointwiseAveragingSetSeq_iff_measureSeq hS_ev).mpr
    (isPointwiseAveragingMeasureSeq_of_weakType_of_asymptoticallyInvariant hprob hasymp
      (sq_nonneg C) hweak_m)

/-- Ergodic specialization of Tempelman's pointwise ergodic theorem. -/
theorem tendsto_addActionSetAvg_integral_of_monotone_doubling_isAddFoelner_of_isErgodic
    {G : Type v} {Ω : Type u} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    [MeasurableNeg G] [MeasurableSpace Ω] {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant]
    [μ.IsNegInvariant] {P : Measure Ω} [IsProbabilityMeasure P] {γ : G → Ω → Ω}
    (hγ : IsMeasurePreservingAddAction γ P) (herg : IsErgodicAddAction γ P)
    {S : ℕ → Set G} {C : ℝ} (hC : 0 ≤ C) (hmono : Monotone S)
    (hmeas : ∀ n, MeasurableSet (S n)) (hpos : ∀ n, 0 < μ (S n))
    (htop : ∀ n, μ (S n) ≠ ∞) (hdoub : ∀ n, μ (S n - S n) ≤ ENNReal.ofReal C * μ (S n))
    (hfoel : IsAddFoelner G μ atTop S) {f : Ω → ℝ} (hf : Integrable f P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ addActionSetAvg μ (S n) γ f ω) atTop (𝓝 (∫ ω', f ω' ∂P)) :=
  (isPointwiseAveragingSetSeq_of_monotone_doubling_isAddFoelner hC hmono hmeas hpos htop hdoub
    hfoel).tendsto_integral_of_isErgodicAddAction hγ herg hf

end PointwiseErgodic

/-! ### 4. Dominated Weighted Pointwise Averaging Theorem -/

section DominatedWeighted

private lemma integrable_density_of_integral_eq_one {G : Type*} [MeasurableSpace G] {μ : Measure G}
    {p : G → ℝ} (hp_int : ∫ g, p g ∂μ = 1) : Integrable p μ := by
  by_contra hni
  have h0 : ∫ g, p g ∂μ = 0 := integral_undef hni
  linarith

/-- A nonnegative density integrating to $1$ defines a probability measure via
`Measure.withDensity`. -/
theorem isProbabilityMeasure_withDensity_ofReal {G : Type*} [MeasurableSpace G] (μ : Measure G)
    {p : G → ℝ} (hp_nn : ∀ g, 0 ≤ p g) (hp_int : ∫ g, p g ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity fun g ↦ ENNReal.ofReal (p g)) := by
  have hp_integrable : Integrable p μ := integrable_density_of_integral_eq_one hp_int
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp_integrable (Eventually.of_forall hp_nn), hp_int,
    ENNReal.ofReal_one]

/-- $L^1(\mu)$-asymptotic translation invariance of probability densities implies
`IsAsymptoticallyAddInvariantMeasureSeq` for the weighted measures `μ.withDensity`. -/
theorem isAsymptoticallyAddInvariantMeasureSeq_withDensity {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] {μ : Measure G} [μ.IsAddLeftInvariant]
    {p : ℕ → G → ℝ} (hp_meas : ∀ n, Measurable (p n)) (hp_nn : ∀ n g, 0 ≤ p n g)
    (hp_int1 : ∀ n, ∫ g, p n g ∂μ = 1)
    (hp_inv : ∀ h : G, Tendsto (fun n ↦ ∫ g, |p n (g + h) - p n g| ∂μ) atTop (𝓝 0)) :
    IsAsymptoticallyAddInvariantMeasureSeq
      (fun n ↦ μ.withDensity fun g ↦ ENNReal.ofReal (p n g)) := by
  intro h
  refine ⟨fun n ↦ ∫ g, |p n (g + (-h)) - p n g| ∂μ, hp_inv (-h),
    Eventually.of_forall fun n u hu_meas hu_bdd ↦ ?_⟩
  have hp_int : Integrable (p n) μ := integrable_density_of_integral_eq_one (hp_int1 n)
  have hp_shift_int : Integrable (fun g ↦ p n (g + (-h))) μ := by
    simpa [add_comm] using hp_int.comp_add_left (-h)
  have hd_meas : Measurable (fun g ↦ ENNReal.ofReal (p n g)) := (hp_meas n).ennreal_ofReal
  have hd_lt : ∀ᵐ g ∂μ, ENNReal.ofReal (p n g) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hint_eq : ∀ v : G → ℝ, ∫ g, v g ∂(μ.withDensity fun x ↦ ENNReal.ofReal (p n x)) =
      ∫ g, p n g * v g ∂μ := fun v ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul hd_meas hd_lt]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hp_nn n g), smul_eq_mul]
  have hshift_eq : ∫ g, p n g * u (g + h) ∂μ = ∫ g, p n (g + (-h)) * u g ∂μ := by
    have hfun : (fun g ↦ p n g * u (g + h)) =
        fun g ↦ p n ((h + g) + (-h)) * u (h + g) := by
      ext g; simp [add_comm h g]
    conv_lhs => rw [hfun]
    exact integral_add_left_eq_self (fun g ↦ p n (g + (-h)) * u g) h
  have hint1 : Integrable (fun g ↦ p n (g + (-h)) * u g) μ := by
    refine Integrable.mono' hp_shift_int
      (((hp_meas n).comp (measurable_add_const (-h))).mul hu_meas).aestronglyMeasurable
      (Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn n _)]
    exact mul_le_of_le_one_right (hp_nn n _) (hu_bdd g)
  have hint2 : Integrable (fun g ↦ p n g * u g) μ := by
    refine Integrable.mono' hp_int ((hp_meas n).mul hu_meas).aestronglyMeasurable
      (Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn n _)]
    exact mul_le_of_le_one_right (hp_nn n _) (hu_bdd g)
  rw [hint_eq (fun x ↦ u (x + h)), hint_eq u, hshift_eq, ← integral_sub hint1 hint2]
  calc |∫ g, (p n (g + (-h)) * u g - p n g * u g) ∂μ|
      ≤ ∫ g, |p n (g + (-h)) * u g - p n g * u g| ∂μ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun g ↦ p n (g + (-h)) * u g - p n g * u g)
    _ ≤ ∫ g, |p n (g + (-h)) - p n g| ∂μ := by
        refine integral_mono (hint1.sub hint2).abs (hp_shift_int.sub hp_int).abs fun g ↦ ?_
        rw [← sub_mul, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hu_bdd g)

/-- Pointwise domination of weighted density averages `addActionMeasureAvg` by
`M * addActionSetAvg`. -/
theorem abs_addActionMeasureAvg_withDensity_le_mul_addActionSetAvg {G Ω : Type*}
    [AddMonoid G] [MeasurableSpace G] [MeasurableSpace Ω] {μ : Measure G} [SFinite μ]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : G → Ω → Ω}
    (hγ : IsMeasurePreservingAddAction γ P) {S : ℕ → Set G} (hS_meas : ∀ n, MeasurableSet (S n))
    (hS_pos : ∀ n, 0 < μ (S n)) (hS_top : ∀ n, μ (S n) ≠ ∞) {p : ℕ → G → ℝ}
    (hp_meas : ∀ n, Measurable (p n)) (hp_nn : ∀ n g, 0 ≤ p n g) (hp_int1 : ∀ n, ∫ g, p n g ∂μ = 1)
    {M : ℝ} (hdom : ∀ n, ∀ᵐ g ∂μ, p n g ≤ M / (μ (S n)).toReal * (S n).indicator 1 g)
    {f : Ω → ℝ} (hf : Integrable f P) (n : ℕ) :
    ∀ᵐ ω ∂P, |addActionMeasureAvg (μ.withDensity fun g ↦ ENNReal.ofReal (p n g)) γ f ω| ≤
      M * addActionSetAvg μ (S n) γ (fun x ↦ |f x|) ω := by
  let νₙ := μ.withDensity fun g ↦ ENNReal.ofReal (p n g)
  have : IsProbabilityMeasure νₙ :=
    isProbabilityMeasure_withDensity_ofReal μ (hp_nn n) (hp_int1 n)
  let σₙ := (μ (S n))⁻¹ • μ.restrict (S n)
  have : IsProbabilityMeasure σₙ := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel (hS_pos n).ne' (hS_top n)]⟩
  let f₀ := hf.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_ae : f =ᵐ[P] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀_int : Integrable f₀ P := hf.congr hf₀_ae
  have hd_meas : Measurable (fun g ↦ ENNReal.ofReal (p n g)) := (hp_meas n).ennreal_ofReal
  have hd_lt : ∀ᵐ g ∂μ, ENNReal.ofReal (p n g) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  filter_upwards [addActionMeasureAvg_congr_ae (ν := νₙ) hγ hf₀_ae,
    addActionMeasureAvg_congr_ae (ν := σₙ) hγ (hf₀_ae.mono fun _ h ↦ congrArg abs h),
    ae_integrable_slice_of_integrable σₙ hγ hf₀_int.abs] with ω hω_avg hω_savg hω_σ
  rw [hω_avg, addActionSetAvg_eq_addActionMeasureAvg, hω_savg]
  have h1 : |addActionMeasureAvg νₙ γ f₀ ω| ≤ ∫ g, |f₀ (γ g ω)| ∂νₙ := by
    change |∫ g, f₀ (γ g ω) ∂νₙ| ≤ ∫ g, |f₀ (γ g ω)| ∂νₙ
    by_cases hint : Integrable (fun g ↦ f₀ (γ g ω)) νₙ
    · simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun g ↦ f₀ (γ g ω))
    · rw [integral_undef hint, abs_zero]; exact integral_nonneg fun _ ↦ abs_nonneg _
  have h2 : ∫ g, |f₀ (γ g ω)| ∂νₙ = ∫ g, p n g * |f₀ (γ g ω)| ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hd_meas hd_lt]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hp_nn n g), smul_eq_mul]
  have hf₀_slice_meas : Measurable (fun g ↦ |f₀ (γ g ω)|) :=
    continuous_abs.measurable.comp
      (hf₀_meas.comp (hγ.measurable_uncurry.comp (measurable_id.prodMk measurable_const)))
  have _hSn_pos : 0 < (μ (S n)).toReal := ENNReal.toReal_pos (hS_pos n).ne' (hS_top n)
  have hint_ind : Integrable (fun g ↦ (S n).indicator (fun x ↦ |f₀ (γ x ω)|) g) μ := by
    rw [integrable_indicator_iff (hS_meas n)]
    exact (integrable_smul_measure (ENNReal.inv_ne_zero.mpr (hS_top n))
      (ENNReal.inv_ne_top.mpr (hS_pos n).ne')).mp hω_σ
  have hint_rhs : Integrable (fun g ↦ (M / (μ (S n)).toReal) *
      (S n).indicator (fun x ↦ |f₀ (γ x ω)|) g) μ := hint_ind.const_mul _
  have hint_lhs : Integrable (fun g ↦ p n g * |f₀ (γ g ω)|) μ := by
    refine Integrable.mono' hint_rhs
      ((hp_meas n).mul hf₀_slice_meas).aestronglyMeasurable ?_
    filter_upwards [hdom n] with g hg
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn n g), abs_abs]
    calc p n g * |f₀ (γ g ω)|
        ≤ (M / (μ (S n)).toReal * (S n).indicator 1 g) * |f₀ (γ g ω)| :=
          mul_le_mul_of_nonneg_right hg (abs_nonneg _)
      _ = (M / (μ (S n)).toReal) * (S n).indicator (fun x ↦ |f₀ (γ x ω)|) g := by
          by_cases hgs : g ∈ S n <;> simp [hgs]
  have hmono_int : ∫ g, p n g * |f₀ (γ g ω)| ∂μ ≤
      ∫ g, (M / (μ (S n)).toReal) * (S n).indicator (fun x ↦ |f₀ (γ x ω)|) g ∂μ := by
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [hdom n] with g hg
    calc p n g * |f₀ (γ g ω)|
        ≤ (M / (μ (S n)).toReal * (S n).indicator 1 g) * |f₀ (γ g ω)| :=
          mul_le_mul_of_nonneg_right hg (abs_nonneg _)
      _ = (M / (μ (S n)).toReal) * (S n).indicator (fun x ↦ |f₀ (γ x ω)|) g := by
          by_cases hgs : g ∈ S n <;> simp [hgs]
  have hrhs_eq : ∫ g, (M / (μ (S n)).toReal) * (S n).indicator (fun x ↦ |f₀ (γ x ω)|) g ∂μ =
      M * addActionMeasureAvg σₙ γ (fun x ↦ |f₀ x|) ω := by
    rw [integral_const_mul, integral_indicator (hS_meas n), addActionMeasureAvg_def,
      integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, div_eq_mul_inv]
    ring
  exact h1.trans (h2.symm ▸ (hmono_int.trans_eq hrhs_eq))

/-- Domination by a sequence $S$ satisfying `HasWeakTypeMaximalSetSeq` transfers weak-type
$(1, 1)$ maximal estimates to the weighted density measures `μ.withDensity`. -/
theorem hasWeakTypeMaximalMeasureSeq_withDensity_of_dominated {G : Type v} [AddMonoid G]
    [MeasurableSpace G] {μ : Measure G} [SFinite μ] {S : ℕ → Set G}
    (hS_meas : ∀ n, MeasurableSet (S n)) (hS_pos : ∀ n, 0 < μ (S n)) (hS_top : ∀ n, μ (S n) ≠ ∞)
    {K : ℝ} (hS_weak : HasWeakTypeMaximalSetSeq.{u, v} μ S K)
    {p : ℕ → G → ℝ} (hp_meas : ∀ n, Measurable (p n)) (hp_nn : ∀ n g, 0 ≤ p n g)
    (hp_int1 : ∀ n, ∫ g, p n g ∂μ = 1) {M : ℝ} (hM : 0 ≤ M)
    (hdom : ∀ n, ∀ᵐ g ∂μ, p n g ≤ M / (μ (S n)).toReal * (S n).indicator 1 g) :
    HasWeakTypeMaximalMeasureSeq.{u, v}
      (fun n ↦ μ.withDensity fun g ↦ ENNReal.ofReal (p n g)) (M * K) := by
  intro Ω _ P _ γ hγ f hf lam hlam
  let ν : ℕ → Measure G := fun n ↦ μ.withDensity fun g ↦ ENNReal.ofReal (p n g)
  have hae_dom : ∀ᵐ ω ∂P, ∀ n : ℕ,
      |addActionMeasureAvg (ν n) γ f ω| ≤ M * addActionSetAvg μ (S n) γ (fun x ↦ |f x|) ω :=
    ae_all_iff.mpr fun n ↦
      abs_addActionMeasureAvg_withDensity_le_mul_addActionSetAvg hγ hS_meas hS_pos hS_top
        hp_meas hp_nn hp_int1 hdom hf n
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have h_null : P {ω | ∃ n : ℕ, lam < |addActionMeasureAvg (ν n) γ f ω|} = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hae_dom)
      intro ω ⟨n, hn⟩ hω
      have hlt : lam < 0 * addActionSetAvg μ (S n) γ (fun x ↦ |f x|) ω := hn.trans_le (hω n)
      rw [zero_mul] at hlt
      linarith
    exact h_null.trans_le bot_le
  · let T : Set Ω := {ω | ∃ n : ℕ, lam / M < |addActionSetAvg μ (S n) γ (fun x ↦ |f x|) ω|}
    have h_sub_null : P ({ω | ∃ n : ℕ, lam < |addActionMeasureAvg (ν n) γ f ω|} \ T) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hae_dom)
      intro ω ⟨⟨n, hn⟩, hT⟩ hω
      apply hT
      refine ⟨n, ?_⟩
      have h1 : lam < M * addActionSetAvg μ (S n) γ (fun x ↦ |f x|) ω := hn.trans_le (hω n)
      have h2 : lam / M < addActionSetAvg μ (S n) γ (fun x ↦ |f x|) ω :=
        (div_lt_iff₀' hM_pos).mpr h1
      exact h2.trans_le (le_abs_self _)
    have hT_le : P T ≤ ENNReal.ofReal (K / (lam / M) * ∫ ω, |(|f ω|)| ∂P) :=
      hS_weak P γ hγ (fun x ↦ |f x|) hf.abs (div_pos hlam hM_pos)
    have h_eq_rhs : ENNReal.ofReal (K / (lam / M) * ∫ ω, |(|f ω|)| ∂P) =
        ENNReal.ofReal ((M * K) / lam * ∫ ω, |f ω| ∂P) := by
      congr 1; simp only [abs_abs]; field_simp
    calc P {ω | ∃ n : ℕ, lam < |addActionMeasureAvg (ν n) γ f ω|}
        ≤ P (T ∪ ({ω | ∃ n : ℕ, lam < |addActionMeasureAvg (ν n) γ f ω|} \ T)) :=
          measure_mono fun ω hω ↦ by
            by_cases h : ω ∈ T <;> [exact Or.inl h; exact Or.inr ⟨hω, h⟩]
      _ ≤ P T + P ({ω | ∃ n : ℕ, lam < |addActionMeasureAvg (ν n) γ f ω|} \ T) :=
          measure_union_le _ _
      _ = P T := by rw [h_sub_null, add_zero]
      _ ≤ ENNReal.ofReal ((M * K) / lam * ∫ ω, |f ω| ∂P) := h_eq_rhs ▸ hT_le

/-- **Dominated Weighted Pointwise Averaging Theorem**: if $(S_n)$
satisfies `HasWeakTypeMaximalSetSeq μ S K` ($K \ge 0$) and $(p_n)$ are nonnegative measurable
probability densities dominated $\mu$-a.e. by $M \mu(S_n)^{-1} \mathbf{1}_{S_n}$ that are
$L^1(\mu)$-asymptotically translation invariant, then the probability measures
$\nu_n = p_n\,\mathrm{d}\mu$ form a pointwise averaging sequence. -/
theorem isPointwiseAveragingMeasureSeq_withDensity_of_dominated {G : Type v} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant]
    {S : ℕ → Set G} (hS_meas : ∀ n, MeasurableSet (S n)) (hS_pos : ∀ n, 0 < μ (S n))
    (hS_top : ∀ n, μ (S n) ≠ ∞) {K : ℝ} (hK : 0 ≤ K)
    (hS_weak : HasWeakTypeMaximalSetSeq.{u, v} μ S K)
    {p : ℕ → G → ℝ} (hp_meas : ∀ n, Measurable (p n)) (hp_nn : ∀ n g, 0 ≤ p n g)
    (hp_int1 : ∀ n, ∫ g, p n g ∂μ = 1) {M : ℝ} (hM : 0 ≤ M)
    (hdom : ∀ n, ∀ᵐ g ∂μ, p n g ≤ M / (μ (S n)).toReal * (S n).indicator 1 g)
    (hp_inv : ∀ h : G, Tendsto (fun n ↦ ∫ g, |p n (g + h) - p n g| ∂μ) atTop (𝓝 0)) :
    IsPointwiseAveragingMeasureSeq.{u, v}
      (fun n ↦ μ.withDensity fun g ↦ ENNReal.ofReal (p n g)) :=
  isPointwiseAveragingMeasureSeq_of_weakType_of_asymptoticallyInvariant
    (Eventually.of_forall fun n ↦ isProbabilityMeasure_withDensity_ofReal μ (hp_nn n) (hp_int1 n))
    (isAsymptoticallyAddInvariantMeasureSeq_withDensity hp_meas hp_nn hp_int1 hp_inv)
    (mul_nonneg hM hK)
    (hasWeakTypeMaximalMeasureSeq_withDensity_of_dominated hS_meas hS_pos hS_top hS_weak
      hp_meas hp_nn hp_int1 hM hdom)

/-- Specialization of dominated weighted pointwise averaging when the dominating envelope $(S_n)$
is a monotone difference-set doubling sequence. -/
theorem isPointwiseAveragingMeasureSeq_withDensity_of_monotone_doubling {G : Type v}
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {S : ℕ → Set G} {C : ℝ} (hC : 0 ≤ C) (hmono : Monotone S)
    (hS_meas : ∀ n, MeasurableSet (S n)) (hS_pos : ∀ n, 0 < μ (S n))
    (hS_top : ∀ n, μ (S n) ≠ ∞) (hdoub : ∀ n, μ (S n - S n) ≤ ENNReal.ofReal C * μ (S n))
    {p : ℕ → G → ℝ} (hp_meas : ∀ n, Measurable (p n)) (hp_nn : ∀ n g, 0 ≤ p n g)
    (hp_int1 : ∀ n, ∫ g, p n g ∂μ = 1) {M : ℝ} (hM : 0 ≤ M)
    (hdom : ∀ n, ∀ᵐ g ∂μ, p n g ≤ M / (μ (S n)).toReal * (S n).indicator 1 g)
    (hp_inv : ∀ h : G, Tendsto (fun n ↦ ∫ g, |p n (g + h) - p n g| ∂μ) atTop (𝓝 0)) :
    IsPointwiseAveragingMeasureSeq.{u, v}
      (fun n ↦ μ.withDensity fun g ↦ ENNReal.ofReal (p n g)) :=
  isPointwiseAveragingMeasureSeq_withDensity_of_dominated hS_meas hS_pos hS_top (sq_nonneg C)
    (hasWeakTypeMaximalSetSeq_of_monotone_doubling hC hmono hS_meas hS_pos hS_top hdoub)
    hp_meas hp_nn hp_int1 hM hdom hp_inv

end DominatedWeighted

/-! ### 5. Concrete `[Nontrivial]` Witnesses and Hypothesis Sharpness -/

section Witnesses

/-- Symmetric integer intervals `[-n, n]` form an additive Følner sequence on `(ℤ, Measure.count)`.
-/
theorem isAddFoelner_int_symmIcc :
    IsAddFoelner ℤ Measure.count atTop (fun n : ℕ ↦ (Set.Icc (-(n : ℤ)) n : Set ℤ)) where
  eventually_measurableSet := Eventually.of_forall fun _ ↦ measurableSet_Icc
  eventually_meas_ne_zero := Eventually.of_forall fun n ↦ by
    rw [← Finset.coe_Icc, Measure.count_apply_finset, Int.card_Icc]
    exact Nat.cast_ne_zero.mpr (by omega)
  eventually_meas_ne_top := Eventually.of_forall fun n ↦ by
    rw [← Finset.coe_Icc, Measure.count_apply_finset]
    exact ENNReal.natCast_ne_top _
  tendsto_meas_vadd_symmDiff k := by
    have hcard (n : ℕ) : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
      rw [Int.card_Icc]; omega
    have hlim : Tendsto (fun n : ℕ ↦
        (((Finset.Icc (-(n : ℤ)) n).image (k + ·) ∆ Finset.Icc (-(n : ℤ)) n).card : ℝ) /
          (Finset.Icc (-(n : ℤ)) n).card) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Int.card_image_add_left_Icc_symmDiff_le k (-(n : ℤ)) n))
        (by positivity)) ?_
      simp_rw [hcard, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hsub_tend : Tendsto (fun n : ℕ ↦ (2 * (k.natAbs : ℝ)) * (2 * (n : ℝ) + 1)⁻¹)
          atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
            (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
        simpa using hinv.const_mul (2 * (k.natAbs : ℝ))
      simpa [div_eq_mul_inv] using hsub_tend
    have heq (n : ℕ) : ENNReal.ofReal
        ((((Finset.Icc (-(n : ℤ)) n).image (k + ·) ∆ Finset.Icc (-(n : ℤ)) n).card : ℝ) /
          (Finset.Icc (-(n : ℤ)) n).card) =
        Measure.count ((k +ᵥ (Set.Icc (-(n : ℤ)) n : Set ℤ)) ∆ Set.Icc (-(n : ℤ)) n) /
          Measure.count (Set.Icc (-(n : ℤ)) n : Set ℤ) := by
      rw [← Finset.coe_Icc, ← Finset.coe_vadd_finset, ← Finset.coe_symmDiff,
        Measure.count_apply_finset, Measure.count_apply_finset, Finset.vadd_finset_def]
      simp only [vadd_eq_add]
      have hpos : 0 < ((Finset.Icc (-(n : ℤ)) n).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.nonempty_Icc.mpr (by omega)).card_pos
      rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    simpa only [heq, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim

/-- Positive witness: symmetric integer intervals `[-n, n]` form a monotone, difference-doubling
(`C = 3`), Følner pointwise averaging sequence of sets on `(ℤ, Measure.count)`. -/
theorem isPointwiseAveragingSetSeq_int_symmIcc :
    IsPointwiseAveragingSetSeq.{u, 0} Measure.count (fun n : ℕ ↦ Set.Icc (-(n : ℤ)) n) := by
  refine isPointwiseAveragingSetSeq_of_monotone_doubling_isAddFoelner (C := 3) (by norm_num) ?_
    (fun _ ↦ measurableSet_Icc) ?_ ?_ ?_ isAddFoelner_int_symmIcc
  · intro m n hmn x hx
    simp only [mem_Icc] at hx ⊢
    have _hle : (m : ℤ) ≤ n := Int.ofNat_le.mpr hmn
    exact ⟨by linarith, by linarith⟩
  · intro n
    rw [← Finset.coe_Icc, Measure.count_apply_finset, Int.card_Icc]
    exact Nat.cast_pos.mpr (by omega)
  · intro n
    rw [← Finset.coe_Icc, Measure.count_apply_finset]
    exact ENNReal.natCast_ne_top _
  · intro n
    have hsub : Set.Icc (-(n : ℤ)) n - Set.Icc (-(n : ℤ)) n ⊆
        (Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) : Set ℤ) := by
      rintro z ⟨x, hx, y, hy, rfl⟩
      simp only [Finset.coe_Icc, mem_Icc] at hx hy ⊢
      exact ⟨by linarith, by linarith⟩
    calc Measure.count (Set.Icc (-(n : ℤ)) n - Set.Icc (-(n : ℤ)) n)
        ≤ Measure.count (Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) : Set ℤ) := measure_mono hsub
      _ = ((4 * n + 1 : ℕ) : ℝ≥0∞) := by
          rw [Measure.count_apply_finset, Int.card_Icc]; congr 1; omega
      _ ≤ ENNReal.ofReal 3 * Measure.count (Set.Icc (-(n : ℤ)) n) := by
          rw [← Finset.coe_Icc, Measure.count_apply_finset, Int.card_Icc]
          have h3 : ENNReal.ofReal 3 = (3 : ℕ) := by norm_num
          rw [h3, ← Nat.cast_mul]; exact Nat.cast_le.mpr (by omega)

/-- Sharpness witness (part 1): the constant singleton sequence `S n = {0}` on `(ℤ, Measure.count)`
is monotone and doubling (`C = 1`), hence satisfies `HasWeakTypeMaximalSetSeq` with constant `1`. -/
theorem hasWeakTypeMaximalSetSeq_int_singleton_zero :
    HasWeakTypeMaximalSetSeq.{u, 0} Measure.count (fun _ : ℕ ↦ ({0} : Set ℤ)) 1 := by
  have h1 : HasWeakTypeMaximalSetSeq.{u, 0} Measure.count (fun _ : ℕ ↦ ({0} : Set ℤ))
      ((1 : ℝ) ^ 2) :=
    hasWeakTypeMaximalSetSeq_of_monotone_doubling zero_le_one (fun _ _ _ x hx ↦ hx)
      (fun _ ↦ measurableSet_singleton 0)
      (fun _ ↦ by rw [Measure.count_singleton]; exact one_pos)
      (fun _ ↦ by rw [Measure.count_singleton]; exact ENNReal.one_ne_top)
      (fun _ ↦ by
        have hsub : ({0} : Set ℤ) - {0} = {0} := by ext x; simp
        rw [hsub, Measure.count_singleton, ENNReal.ofReal_one, one_mul])
  rwa [one_pow] at h1

/-- Sharpness witness (part 2): the constant singleton sequence `S n = {0}` fails `IsAddFoelner`. -/
theorem not_isAddFoelner_int_singleton_zero :
    ¬ IsAddFoelner ℤ Measure.count atTop (fun _ : ℕ ↦ ({0} : Set ℤ)) := by
  intro hfoel
  have hlim := hfoel.tendsto_meas_vadd_symmDiff 1
  have hconst : (fun _ : ℕ ↦ Measure.count (((1 : ℤ) +ᵥ ({0} : Set ℤ)) ∆ {0}) /
      Measure.count ({0} : Set ℤ)) = fun _ ↦ (2 : ℝ≥0∞) := by
    ext _n
    have hv : (1 : ℤ) +ᵥ ({0} : Set ℤ) = {1} := by ext x; simp
    have hsym : ({1} : Set ℤ) ∆ {0} = ({0, 1} : Finset ℤ) := by
      ext x
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_symmDiff, mem_singleton_iff,
        mem_insert_iff]
      omega
    rw [hv, hsym, Measure.count_apply_finset, Measure.count_singleton, div_one]
    norm_num
  rw [hconst] at hlim
  have h20 : (2 : ℝ≥0∞) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h20

/-- Positive witness: expanding integer intervals `[0, n + 1)` form a monotone, difference-doubling
(`C = 2`), Følner pointwise averaging sequence of sets on `(ℤ, Measure.count)`. -/
theorem isPointwiseAveragingSetSeq_int_Ico :
    IsPointwiseAveragingSetSeq.{u, 0} Measure.count (fun n : ℕ ↦ Set.Ico (0 : ℤ) (n + 1)) := by
  refine isPointwiseAveragingSetSeq_of_monotone_doubling_isAddFoelner (C := 2) (by norm_num) ?_
    (fun _ ↦ measurableSet_Ico) ?_ ?_ ?_ isAddFoelner_int_Ico
  · intro m n hmn x hx
    simp only [mem_Ico] at hx ⊢
    exact ⟨hx.1, hx.2.trans_le (by gcongr)⟩
  · intro n
    have heq : Set.Ico (0 : ℤ) (n + 1) = (Finset.Ico (0 : ℤ) (n + 1) : Set ℤ) := by
      simp [Finset.coe_Ico]
    rw [heq, Measure.count_apply_finset, Int.card_Ico]
    exact Nat.cast_pos.mpr (by omega)
  · intro n
    have heq : Set.Ico (0 : ℤ) (n + 1) = (Finset.Ico (0 : ℤ) (n + 1) : Set ℤ) := by
      simp [Finset.coe_Ico]
    rw [heq, Measure.count_apply_finset]
    exact ENNReal.natCast_ne_top _
  · intro n
    have hsub : Set.Ico (0 : ℤ) (n + 1) - Set.Ico (0 : ℤ) (n + 1) ⊆
        (Finset.Icc (-(n : ℤ)) n : Set ℤ) := by
      rintro z ⟨x, hx, y, hy, rfl⟩
      simp only [Finset.coe_Icc, mem_Ico, mem_Icc] at hx hy ⊢
      exact ⟨by linarith, by linarith⟩
    calc Measure.count (Set.Ico (0 : ℤ) (n + 1) - Set.Ico (0 : ℤ) (n + 1))
        ≤ Measure.count (Finset.Icc (-(n : ℤ)) n : Set ℤ) := measure_mono hsub
      _ = ((2 * n + 1 : ℕ) : ℝ≥0∞) := by
          rw [Measure.count_apply_finset, Int.card_Icc]; congr 1; omega
      _ ≤ ENNReal.ofReal 2 * Measure.count (Set.Ico (0 : ℤ) (n + 1)) := by
          have heq : Set.Ico (0 : ℤ) (n + 1) = (Finset.Ico (0 : ℤ) (n + 1) : Set ℤ) := by
            simp [Finset.coe_Ico]
          rw [heq, Measure.count_apply_finset, Int.card_Ico]
          have h2 : ENNReal.ofReal 2 = (2 : ℕ) := by norm_num
          rw [h2, ← Nat.cast_mul]; exact Nat.cast_le.mpr (by omega)

/-- Positive witness: uniform distributions on `[0, n + 1)` form a pointwise averaging sequence of
probability measures on `ℤ`. -/
theorem isPointwiseAveragingMeasureSeq_int_Ico :
    IsPointwiseAveragingMeasureSeq.{u, 0}
      (fun n : ℕ ↦ (Measure.count (Set.Ico (0 : ℤ) (n + 1)))⁻¹ •
        Measure.count.restrict (Set.Ico (0 : ℤ) (n + 1))) :=
  (isPointwiseAveragingSetSeq_iff_measureSeq <|
    isAddFoelner_int_Ico.eventually_measurableSet.and
      (isAddFoelner_int_Ico.eventually_meas_ne_zero.and
        isAddFoelner_int_Ico.eventually_meas_ne_top)).mp isPointwiseAveragingSetSeq_int_Ico

/-- Sharpness witness (part 3): although `S n = {0}` satisfies the weak-`(1,1)` maximal inequality
on `(ℤ, Measure.count)`, it fails ergodic pointwise convergence on the `Fin 2` flip action and
therefore fails `IsPointwiseAveragingSetSeq`. -/
theorem not_isPointwiseAveragingSetSeq_int_singleton_zero :
    ¬ IsPointwiseAveragingSetSeq.{0, 0} Measure.count (fun _ : ℕ ↦ ({0} : Set ℤ)) := by
  intro hpt
  let f : Fin 2 → ℝ := fun x ↦ if x = 0 then 1 else 0
  have hf_int : Integrable f finTwoFlipProb := Integrable.of_finite
  have hae := hpt.tendsto_integral_of_isErgodicAddAction
    isMeasurePreservingAddAction_finTwoFlip isErgodicAddAction_finTwoFlip hf_int
  have hint_eq : ∫ x, f x ∂finTwoFlipProb = (1 : ℝ) / 2 := by
    rw [finTwoFlipProb_def, integral_smul_measure, smul_eq_mul, integral_count]
    simp [f]
  have havg_eq : ∀ x : Fin 2,
      addActionSetAvg Measure.count ({0} : Set ℤ) finTwoFlipAction f x = f x := fun x ↦ by
    rw [addActionSetAvg_eq_addActionMeasureAvg, addActionMeasureAvg_def, Measure.restrict_singleton,
      Measure.count_singleton, inv_one, one_smul, one_smul, integral_dirac, finTwoFlipAction_apply]
    simp
  have h0_mem : (0 : Fin 2) ∈ {x : Fin 2 |
      ¬ Tendsto (fun _ : ℕ ↦ addActionSetAvg Measure.count ({0} : Set ℤ) finTwoFlipAction f x)
        atTop (𝓝 (∫ y, f y ∂finTwoFlipProb))} := by
    simp_rw [havg_eq, hint_eq]
    intro hlim
    have heq : f 0 = (1 : ℝ) / 2 := tendsto_nhds_unique tendsto_const_nhds hlim
    simp [f] at heq
  have h0_null : finTwoFlipProb {0} = 0 := measure_mono_null (singleton_subset_iff.mpr h0_mem) hae
  have h0_pos : 0 < finTwoFlipProb {0} := by
    rw [finTwoFlipProb_def, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
    exact ENNReal.inv_pos.mpr (by norm_num)
  exact h0_pos.ne' h0_null

end Witnesses

end PaperLib.MeasureTheory
