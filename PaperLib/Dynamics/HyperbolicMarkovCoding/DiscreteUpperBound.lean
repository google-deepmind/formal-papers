module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.ThermodynamicFormalism.Pressure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Dynamics.TopologicalEntropy.IterateProduct
import PaperLib.Dynamics.TopologicalEntropy.Metric
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Discrete-Time Walters Upper Variational Bound for Topological Pressure

This module proves the upper half of the discrete-time variational principle for continuous maps on
compact metric spaces with finite topological entropy, following Walters (1975), entirely under
standard Lean axioms
 without any unproved axioms.

## Main declarations

- `Dynamics.condPartitionEntropy_le_measureReal_mul_log_card`: conditional Shannon entropy bound
  `H_μ(P | Q) ≤ μ.real E * log |P|` whenever every atom of `Q` not contained in an atom of `P`
  lies inside a measurable exceptional set `E`.
- `Dynamics.exists_subset_preimage_of_mem_dynamicalRefinement`: every atom of
  `Q.dynamicalRefinement f n` lies inside `(f^[k]) ⁻¹' B` for some `B ∈ Q.parts` when `k < n`.
- `Dynamics.partitionEntropy_dynamicalRefinement_le`: sublinear bound
  `H_μ(P_f^{(n)}) ≤ n * log |P|` valid for every (not necessarily invariant) probability measure.
- `Dynamics.kolmogorovSinaiEntropy_add_integral_le_topologicalPressure`: upper variational bound
  establishing `kolmogorovSinaiEntropy f ν < ⊤` and
  `(kolmogorovSinaiEntropy f ν).toReal + ∫ x, Φ x ∂ν ≤ (topologicalPressure f Φ Set.univ).toReal`
  for every `f`-invariant Borel probability measure `ν`.
-/

@[expose] public section

open ENNReal ExpGrowth Filter Finset Function MeasureTheory Set UniformSpace
open scoped Topology Uniformity SetRel NNReal

namespace Dynamics

/-! ### Part 1: Gibbs Inequality and Conditional Partition Entropy Bounds -/

section GibbsAndEntropy

/-- Finite Gibbs variational inequality: for nonnegative weights `p` summing to `1` on a nonempty
finset `s`, `∑ i ∈ s, (negMulLog (p i) + p i * a i) ≤ log (∑ i ∈ s, exp (a i))`. -/
private lemma gibbs_ineq {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {p a : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) :
    ∑ i ∈ s, (Real.negMulLog (p i) + p i * a i) ≤ Real.log (∑ i ∈ s, Real.exp (a i)) := by
  let Z : ℝ := ∑ i ∈ s, Real.exp (a i)
  have hZ : 0 < Z := Finset.sum_pos (fun i _ ↦ Real.exp_pos (a i)) hs
  have hterm : ∀ i ∈ s,
      Real.negMulLog (p i) + p i * a i - p i * Real.log Z ≤ Real.exp (a i) / Z - p i := by
    intro i hi
    rcases eq_or_lt_of_le (hp i hi) with hp0 | hp_pos
    · rw [← hp0]
      simp only [Real.negMulLog_zero, zero_mul, add_zero, sub_zero]
      exact div_nonneg (Real.exp_pos _).le hZ.le
    · have hratio_pos : 0 < Real.exp (a i) / (Z * p i) :=
        div_pos (Real.exp_pos _) (mul_pos hZ hp_pos)
      have hlog := Real.log_le_sub_one_of_pos hratio_pos
      have hlog_eq : Real.log (Real.exp (a i) / (Z * p i)) =
          a i - Real.log Z - Real.log (p i) := by
        rw [Real.log_div (Real.exp_ne_zero _) (mul_ne_zero hZ.ne' hp_pos.ne'),
          Real.log_exp, Real.log_mul hZ.ne' hp_pos.ne']
        ring
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      rw [hlog_eq] at hmul
      have hrhs : p i * (Real.exp (a i) / (Z * p i) - 1) = Real.exp (a i) / Z - p i := by
        field_simp [hZ.ne', hp_pos.ne']
      rw [hrhs] at hmul
      rw [Real.negMulLog]
      linarith
  have hsum : ∑ i ∈ s, (Real.negMulLog (p i) + p i * a i - p i * Real.log Z) ≤
      ∑ i ∈ s, (Real.exp (a i) / Z - p i) := Finset.sum_le_sum hterm
  have hlhs : ∑ i ∈ s, (Real.negMulLog (p i) + p i * a i - p i * Real.log Z) =
      (∑ i ∈ s, (Real.negMulLog (p i) + p i * a i)) - Real.log Z := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
  have hrhs : ∑ i ∈ s, (Real.exp (a i) / Z - p i) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, hp1, div_self hZ.ne', sub_self]
  linarith

private lemma sum_parts_inf {X M : Type*} [AddCommMonoid M]
    (P Q : Finpartition (Set.univ : Set X)) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ C ∈ (P ⊓ Q).parts, g C = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by
  classical
  have hdisj : ((P.parts ×ˢ Q.parts : Finset (Set X × Set X)) : Set (Set X × Set X)).Pairwise
      fun bc₁ bc₂ ↦ Disjoint (bc₁.1 ∩ bc₁.2) (bc₂.1 ∩ bc₂.2) := by
    intro bc₁ h₁ bc₂ h₂ hne
    rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
    · exact (P.disjoint (mem_product.mp h₁).1 (mem_product.mp h₂).1 h1).mono
        Set.inter_subset_left Set.inter_subset_left
    · exact (Q.disjoint (mem_product.mp h₁).2 (mem_product.mp h₂).2
        fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right
  let filt : Finset (Set X × Set X) :=
    (P.parts ×ˢ Q.parts).filter fun bc : Set X × Set X ↦ bc.1 ∩ bc.2 ≠ ∅
  have hinj : Set.InjOn (fun bc : Set X × Set X ↦ bc.1 ∩ bc.2) (filt : Set (Set X × Set X)) := by
    intro bc₁ h₁ bc₂ h₂ heq
    have h₁' := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
    have h₂' := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
    by_contra hne
    have hd := hdisj (Finset.mem_coe.mpr h₁'.1) (Finset.mem_coe.mpr h₂'.1) hne
    dsimp only at heq hd
    rw [heq, disjoint_self, Set.bot_eq_empty] at hd
    exact h₂'.2 hd
  have hparts : (P ⊓ Q).parts = filt.image (fun bc ↦ bc.1 ∩ bc.2) := by
    ext C
    simp only [Finpartition.parts_inf, Set.bot_eq_empty, Finset.mem_erase, Finset.mem_image,
      filt, Finset.mem_filter, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨hCne, a, b, ⟨ha, hb⟩, rfl⟩
      exact ⟨a, b, ⟨⟨ha, hb⟩, hCne⟩, rfl⟩
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hne⟩, rfl⟩
      exact ⟨hne, a, b, ⟨ha, hb⟩, rfl⟩
  rw [hparts, Finset.sum_image (fun x hx y hy hxy ↦ hinj hx hy hxy)]
  have hfilter : ∑ bc ∈ filt, g (bc.1 ∩ bc.2) = ∑ bc ∈ P.parts ×ˢ Q.parts, g (bc.1 ∩ bc.2) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun bc hbc hnot ↦ ?_
    have hempty : bc.1 ∩ bc.2 = ∅ := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hbc, hne⟩)
    rw [hempty, hg]
  rw [hfilter, Finset.sum_product]

private lemma sum_measureReal_inter_parts {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {B : Set X} (hB : MeasurableSet B) :
    ∑ A ∈ P.parts, μ.real (A ∩ B) = μ.real B := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by simpa [sup_id_set_eq_sUnion] using P.sup_parts
  have hunion : (⋃ A ∈ P.parts, A ∩ B) = B :=
    Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right) fun x hxB ↦
      let ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
      Set.mem_iUnion₂.mpr ⟨A, hA, hxA, hxB⟩
  conv_rhs => rw [← hunion]
  exact (measureReal_biUnion_finset (μ := μ) (f := fun A ↦ A ∩ B)
    (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
    (fun A hA ↦ (hP A hA).inter hB)).symm

/-- Conditional Shannon entropy bound `H_μ(P | Q) ≤ μ.real E * log |P|` whenever every atom of `Q`
not contained in a single atom of `P` is contained in the exceptional set `E`. -/
theorem condPartitionEntropy_le_measureReal_mul_log_card {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B)
    {E : Set X}
    (hcov : ∀ B ∈ Q.parts, (∃ A ∈ P.parts, B ⊆ A) ∨ B ⊆ E) :
    condPartitionEntropy μ P Q ≤ μ.real E * Real.log P.parts.card := by
  classical
  rw [condPartitionEntropy_def, partitionEntropy_def, partitionEntropy_def,
    sum_parts_inf P Q (fun C ↦ Real.negMulLog (μ.real C)) (by simp), Finset.sum_comm,
    ← Finset.sum_sub_distrib]
  let S_E : Finset (Set X) := Q.parts.filter (· ⊆ E)
  have hterm_le : ∀ B ∈ Q.parts,
      (∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B))) - Real.negMulLog (μ.real B) ≤
        if B ∈ S_E then μ.real B * Real.log P.parts.card else 0 := by
    intro B hB
    rcases hcov B hB with ⟨A₀, hA₀, hBA₀⟩ | hBE
    · have hsum_eq :
          ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B)) = Real.negMulLog (μ.real B) := by
        rw [Finset.sum_eq_single A₀]
        · rw [Set.inter_eq_right.mpr hBA₀]
        · intro A hA hne
          have hdisj : Disjoint A B := (P.disjoint hA hA₀ hne).mono_right hBA₀
          rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, measureReal_empty, Real.negMulLog_zero]
        · intro hnot; exact False.elim (hnot hA₀)
      rw [hsum_eq, sub_self]
      split_ifs
      · exact mul_nonneg measureReal_nonneg (Real.log_natCast_nonneg P.parts.card)
      · exact le_rfl
    · have hmem : B ∈ S_E := Finset.mem_filter.mpr ⟨hB, hBE⟩
      simp only [hmem, ↓reduceIte]
      rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := B)) with hB0 | hB_pos
      · have hAB0 : ∀ A : Set X, μ.real (A ∩ B) = 0 := fun A ↦
          le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hB0.symm)
            measureReal_nonneg
        simp [← hB0, hAB0]
      · have hPne : P.parts.Nonempty := by
          have hBne : (B : Set X).Nonempty := by
            by_contra h
            rw [Set.not_nonempty_iff_eq_empty] at h
            rw [h, measureReal_empty] at hB_pos
            exact lt_irrefl 0 hB_pos
          exact P.parts_nonempty (hBne.mono (Set.subset_univ B)).ne_empty
        have hexp : ∀ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B)) =
            (μ.real (A ∩ B) / μ.real B) * Real.negMulLog (μ.real B) +
              μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := fun A _ ↦ by
          conv_lhs =>
            rw [show μ.real (A ∩ B) = μ.real B * (μ.real (A ∩ B) / μ.real B) from
              (mul_div_cancel₀ _ hB_pos.ne').symm]
          exact Real.negMulLog_mul _ _
        have hsum1 : ∑ A ∈ P.parts, μ.real (A ∩ B) / μ.real B = 1 := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, ← div_eq_mul_inv, sum_measureReal_inter_parts hP (hQ B hB),
            div_self hB_pos.ne']
        have hgibbs := gibbs_ineq hPne
          (p := fun A ↦ μ.real (A ∩ B) / μ.real B) (a := fun _ ↦ (0 : ℝ))
          (fun A _ ↦ div_nonneg measureReal_nonneg hB_pos.le) hsum1
        simp only [mul_zero, add_zero, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          at hgibbs
        rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul,
          add_sub_cancel_left, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hgibbs hB_pos.le
  calc ∑ B ∈ Q.parts,
        ((∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B))) - Real.negMulLog (μ.real B))
      ≤ ∑ B ∈ Q.parts, (if B ∈ S_E then μ.real B * Real.log P.parts.card else 0) :=
        Finset.sum_le_sum hterm_le
    _ = ∑ B ∈ S_E, μ.real B * Real.log P.parts.card := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext B; simp [S_E]) fun _ _ ↦ rfl
    _ = (∑ B ∈ S_E, μ.real B) * Real.log P.parts.card := (Finset.sum_mul _ _ _).symm
    _ ≤ μ.real E * Real.log P.parts.card := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg P.parts.card)
        have hunion : (⋃ B ∈ S_E, B) ⊆ E :=
          Set.iUnion₂_subset fun B hB ↦ (Finset.mem_filter.mp hB).2
        have hmeas_eq : ∑ B ∈ S_E, μ.real B = μ.real (⋃ B ∈ S_E, B) :=
          (measureReal_biUnion_finset (μ := μ) (f := id)
            (fun B₁ h₁ B₂ h₂ hne ↦
              Q.disjoint (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne)
            (fun B hB ↦ hQ B (Finset.mem_filter.mp hB).1)).symm
        rw [hmeas_eq]
        exact measureReal_mono hunion

/-- If two atoms `D₁, D₂` of `Q.dynamicalRefinement f n` share the same itinerary in `Q` at every
step `k < n`, then `D₁ = D₂`. -/
private lemma eq_of_forall_subset_preimage_dynamicalRefinement {X : Type*}
    {Q : Finpartition (Set.univ : Set X)} {f : X → X} :
    ∀ (n : ℕ) {D₁ D₂ : Set X},
      D₁ ∈ (Q.dynamicalRefinement f n).parts →
      D₂ ∈ (Q.dynamicalRefinement f n).parts →
      (∀ k < n, ∃ B ∈ Q.parts, D₁ ⊆ (f^[k]) ⁻¹' B ∧ D₂ ⊆ (f^[k]) ⁻¹' B) →
      D₁ = D₂
  | 0, D₁, D₂, hD₁, hD₂, _ => by
      have h1 : D₁ = Set.univ := Finset.mem_singleton.mp
        (Finpartition.parts_top_subset Set.univ hD₁)
      have h2 : D₂ = Set.univ := Finset.mem_singleton.mp
        (Finpartition.parts_top_subset Set.univ hD₂)
      exact h1.trans h2.symm
  | n + 1, D₁, D₂, hD₁, hD₂, hall => by
      rw [Finpartition.dynamicalRefinement_succ] at hD₁ hD₂
      obtain ⟨hne₁, A₁, C₁, ⟨hA₁, _, hC₁⟩, rfl⟩ := by
        simpa [Finpartition.parts_inf, Set.bot_eq_empty] using hD₁
      obtain ⟨hne₂, A₂, C₂, ⟨hA₂, _, hC₂⟩, rfl⟩ := by
        simpa [Finpartition.parts_inf, Set.bot_eq_empty] using hD₂
      have hA_eq : A₁ = A₂ := by
        obtain ⟨B, hB, h1B, h2B⟩ := hall 0 (Nat.zero_lt_succ n)
        obtain ⟨x₁, hx₁A, hx₁C⟩ := hne₁
        obtain ⟨x₂, hx₂A, hx₂C⟩ := hne₂
        have hx₁B : x₁ ∈ B := h1B ⟨hx₁A, hx₁C⟩
        have hx₂B : x₂ ∈ B := h2B ⟨hx₂A, hx₂C⟩
        have hA₁B : A₁ = B := by
          by_contra hne
          exact Set.disjoint_left.mp (Q.disjoint hA₁ hB hne) hx₁A hx₁B
        have hA₂B : A₂ = B := by
          by_contra hne
          exact Set.disjoint_left.mp (Q.disjoint hA₂ hB hne) hx₂A hx₂B
        exact hA₁B.trans hA₂B.symm
      have hC_eq : C₁ = C₂ := by
        refine eq_of_forall_subset_preimage_dynamicalRefinement n hC₁ hC₂ fun k hk ↦ ?_
        obtain ⟨B, hB, h1B, h2B⟩ := hall (k + 1) (Nat.succ_lt_succ hk)
        obtain ⟨x₁, hx₁A, hx₁C⟩ := hne₁
        obtain ⟨x₂, hx₂A, hx₂C⟩ := hne₂
        have hsub : ∀ C ∈ (Q.dynamicalRefinement f n).parts, ∀ y ∈ C,
            f^[k] y ∈ B → C ⊆ (f^[k]) ⁻¹' B := by
          intro C hC y hyC hyB
          have hle : Q.dynamicalRefinement f n ≤ Q.preimage (f^[k]) := by
            have hadd := Q.dynamicalRefinement_add f k (n - k)
            have hkn : k + (n - k) = n := Nat.add_sub_of_le hk.le
            rw [hkn] at hadd
            have hle1 : Q.dynamicalRefinement f n ≤
                (Q.dynamicalRefinement f (n - k)).preimage (f^[k]) := by
              rw [hadd]; exact inf_le_right
            have hle2 : Q.dynamicalRefinement f (n - k) ≤ Q := by
              obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.sub_pos_of_lt hk)
              rw [hm, Finpartition.dynamicalRefinement_succ]; exact inf_le_left
            exact hle1.trans (Finpartition.preimage_mono hle2 (f^[k]))
          obtain ⟨E, hE, hCE⟩ := hle hC
          obtain ⟨B', hB', rfl⟩ := (Finpartition.mem_parts_preimage_iff.mp hE).2
          have hBB' : B' = B := by
            by_contra hne
            exact Set.disjoint_left.mp (Q.disjoint hB' hB hne) (hCE hyC) hyB
          rwa [← hBB']
        have hf1 : f^[k] (f x₁) ∈ B := by
          have := h1B ⟨hx₁A, hx₁C⟩
          simpa [Function.iterate_succ_apply] using this
        have hf2 : f^[k] (f x₂) ∈ B := by
          have := h2B ⟨hx₂A, hx₂C⟩
          simpa [Function.iterate_succ_apply] using this
        exact ⟨B, hB, hsub C₁ hC₁ (f x₁) hx₁C hf1, hsub C₂ hC₂ (f x₂) hx₂C hf2⟩
      rw [hA_eq, hC_eq]

/-- For every atom `D` of `Q.dynamicalRefinement f n` and every `k < n`, there exists a part
`B ∈ Q.parts` with `D ⊆ (f^[k]) ⁻¹' B`. -/
theorem exists_subset_preimage_of_mem_dynamicalRefinement {X : Type*}
    {Q : Finpartition (Set.univ : Set X)} {f : X → X} {n k : ℕ} (hk : k < n)
    {D : Set X} (hD : D ∈ (Q.dynamicalRefinement f n).parts) :
    ∃ B ∈ Q.parts, D ⊆ (f^[k]) ⁻¹' B := by
  have hadd := Q.dynamicalRefinement_add f k (n - k)
  rw [Nat.add_sub_of_le hk.le] at hadd
  have hle1 : Q.dynamicalRefinement f n ≤ (Q.dynamicalRefinement f (n - k)).preimage (f^[k]) := by
    rw [hadd]; exact inf_le_right
  have hle2 : Q.dynamicalRefinement f (n - k) ≤ Q := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.sub_pos_of_lt hk)
    rw [hm, Finpartition.dynamicalRefinement_succ]; exact inf_le_left
  obtain ⟨E, hE, hDE⟩ := (hle1.trans (Finpartition.preimage_mono hle2 (f^[k]))) hD
  obtain ⟨B, hB, rfl⟩ := (Finpartition.mem_parts_preimage_iff.mp hE).2
  exact ⟨B, hB, hDE⟩

/-- Any probability measure satisfies `H_μ(P_f^{(n)}) ≤ n * log |P|` without invariance. -/
theorem partitionEntropy_dynamicalRefinement_le {X : Type*} [MeasurableSpace X]
    {f : X → X} (hf : Measurable f) {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    ∀ (n : ℕ) (μ : Measure X) [IsProbabilityMeasure μ],
      partitionEntropy μ (P.dynamicalRefinement f n) ≤ (n : ℝ) * Real.log P.parts.card
  | 0, μ, _ => by simp
  | n + 1, μ, _ => by
      rw [Finpartition.dynamicalRefinement_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_comm]
      have hPn : ∀ B ∈ (P.dynamicalRefinement f n).parts, MeasurableSet B := fun _ ↦
        P.measurableSet_of_mem_dynamicalRefinement hP hf n
      have hmp : MeasurePreserving f μ (μ.map f) := ⟨hf, rfl⟩
      have hprob_map : IsProbabilityMeasure (μ.map f) :=
        ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      calc partitionEntropy μ (P ⊓ (P.dynamicalRefinement f n).preimage f)
          ≤ partitionEntropy μ P + partitionEntropy μ ((P.dynamicalRefinement f n).preimage f) :=
            partitionEntropy_inf_le_add hP
              (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hPn hf)
        _ = partitionEntropy μ P + partitionEntropy (μ.map f) (P.dynamicalRefinement f n) := by
            rw [hmp.partitionEntropy_preimage hPn]
        _ ≤ Real.log P.parts.card + (n : ℝ) * Real.log P.parts.card :=
            add_le_add (partitionEntropy_le_log_card hP)
              (@partitionEntropy_dynamicalRefinement_le X _ f hf P hP n (μ.map f) hprob_map)

end GibbsAndEntropy

/-! ### Part 2: Upper Variational Bound (Walters) -/

section UpperBound

private lemma integral_birkhoffSum_eq_mul {X : Type*} [MeasurableSpace X]
    {f : X → X} {ν : Measure X} (hν : MeasurePreserving f ν ν)
    {Φ : X → ℝ} (hΦ : Integrable Φ ν) (n : ℕ) :
    ∫ x, birkhoffSum f Φ n x ∂ν = (n : ℝ) * ∫ x, Φ x ∂ν := by
  have hint : ∀ k ∈ Finset.range n, Integrable (fun x ↦ Φ (f^[k] x)) ν := fun k _ ↦
    (hν.iterate k).integrable_comp_of_integrable hΦ
  calc ∫ x, birkhoffSum f Φ n x ∂ν
      = ∫ x, ∑ k ∈ Finset.range n, Φ (f^[k] x) ∂ν := rfl
    _ = ∑ k ∈ Finset.range n, ∫ x, Φ (f^[k] x) ∂ν := integral_finsetSum _ hint
    _ = ∑ _k ∈ Finset.range n, ∫ x, Φ x ∂ν := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hΦ' : Integrable Φ (ν.map (f^[k])) := by rwa [(hν.iterate k).map_eq]
        have h := integral_map (hν.iterate k).aemeasurable hΦ'.aestronglyMeasurable
        rw [(hν.iterate k).map_eq] at h; exact h.symm
    _ = (n : ℝ) * ∫ x, Φ x ∂ν := by simp

private lemma dynamicalPartitionEntropy_add_integral_le_log_two_add {X : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {Φ : X → ℝ} (hΦ : Continuous Φ)
    (hent : coverEntropy f (Set.univ : Set X) < ⊤)
    {ν : Measure X} [IsProbabilityMeasure ν] (hν : MeasurePreserving f ν ν)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    dynamicalPartitionEntropy f ν P + ∫ x, Φ x ∂ν ≤
      Real.log 2 + (topologicalPressure f Φ (Set.univ : Set X)).toReal := by
  classical
  obtain ⟨MΦ, hMΦ⟩ := isBounded_iff_forall_norm_le.mp (isCompact_univ.image hΦ).isBounded
  have hMΦ' : ∀ x ∈ (Set.univ : Set X), |Φ x| ≤ MΦ := fun x _ ↦ by
    simpa [Real.norm_eq_abs] using hMΦ (Φ x) (mem_image_of_mem Φ (Set.mem_univ x))
  have hP_ne_bot : topologicalPressure f Φ (Set.univ : Set X) ≠ ⊥ :=
    topologicalPressure_ne_bot_of_mapsTo Set.univ_nonempty (mapsTo_univ f _) hMΦ'
  have hP_ne_top : topologicalPressure f Φ (Set.univ : Set X) ≠ ⊤ :=
    topologicalPressure_ne_top_of_coverEntropy_lt_top (mapsTo_univ f _) hent hMΦ'
  have hP_eq_span : topologicalPressure f Φ (Set.univ : Set X) =
      spanTopologicalPressure f Φ (Set.univ : Set X) :=
    topologicalPressure_eq_spanTopologicalPressure Set.univ
      (CompactSpace.uniformContinuous_of_continuous hΦ)
      ⟨-MΦ, fun x ↦ (abs_le.mp (hMΦ' x (Set.mem_univ x))).1⟩
  have hΦ_int : Integrable Φ ν :=
    hΦ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace Φ)
  have hP_parts_ne : P.parts.Nonempty := P.parts_nonempty Set.univ_nonempty.ne_empty
  -- Prove the bound up to an arbitrary `3 * ε` for every `ε > 0`.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε' : ℝ := ε / 3
  have hε' : 0 < ε' := by positivity
  let η : ℝ := ε' / (Real.log P.parts.card + 1)
  have hη : 0 < η := div_pos hε' (add_pos_of_nonneg_of_pos (Real.log_natCast_nonneg _) one_pos)
  let c_k : ℝ := η / ((P.parts.card : ℝ) + 1)
  have hc_k : 0 < c_k := div_pos hη (by positivity)
  have hex_K : ∀ A : Set X, ∃ K : Set X,
      A ∈ P.parts → K ⊆ A ∧ IsCompact K ∧ ν (A \ K) < ENNReal.ofReal c_k := fun A ↦ by
    by_cases hA : A ∈ P.parts
    · obtain ⟨K, hKA, hKc, hKlt⟩ :=
        (hP A hA).exists_isCompact_sdiff_lt (measure_ne_top ν A)
          (ENNReal.ofReal_pos.mpr hc_k).ne'
      exact ⟨K, fun _ ↦ ⟨hKA, hKc, hKlt⟩⟩
    · exact ⟨∅, fun h ↦ False.elim (hA h)⟩
  let K : Set X → Set X := fun A ↦ (hex_K A).choose
  have hK_sub : ∀ A ∈ P.parts, K A ⊆ A := fun A hA ↦ ((hex_K A).choose_spec hA).1
  have hK_comp : ∀ A ∈ P.parts, IsCompact (K A) := fun A hA ↦ ((hex_K A).choose_spec hA).2.1
  have hK_lt : ∀ A ∈ P.parts, ν (A \ K A) < ENNReal.ofReal c_k :=
    fun A hA ↦ ((hex_K A).choose_spec hA).2.2
  let B₀ : Set X := (⋃ A ∈ P.parts, K A)ᶜ
  have hB₀_open : IsOpen B₀ :=
    (P.parts.isCompact_biUnion hK_comp).isClosed.isOpen_compl
  have hB₀_meas : MeasurableSet B₀ := hB₀_open.measurableSet
  have hB₀_sub : B₀ ⊆ ⋃ A ∈ P.parts, A \ K A := by
    intro x hx
    have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by simpa [sup_id_set_eq_sUnion] using P.sup_parts
    obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
    have hxnot : x ∉ K A := fun hxK ↦ hx (Set.mem_iUnion₂.mpr ⟨A, hA, hxK⟩)
    exact Set.mem_iUnion₂.mpr ⟨A, hA, hxA, hxnot⟩
  have hB₀_real : ν.real B₀ ≤ η := by
    have h1 : ν B₀ ≤ ∑ A ∈ P.parts, ν (A \ K A) :=
      (measure_mono hB₀_sub).trans (measure_biUnion_finset_le P.parts fun A ↦ A \ K A)
    have h2 : ∑ A ∈ P.parts, ν (A \ K A) ≤ ∑ _A ∈ P.parts, ENNReal.ofReal c_k :=
      Finset.sum_le_sum fun A hA ↦ (hK_lt A hA).le
    have h3 : ν B₀ ≤ ENNReal.ofReal ((P.parts.card : ℝ) * c_k) := by
      refine h1.trans (h2.trans ?_)
      simp [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have h4 : ν.real B₀ ≤ (P.parts.card : ℝ) * c_k := by
      rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ (P.parts.card : ℝ) * c_k)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
    refine h4.trans ?_
    dsimp [c_k]
    rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (P.parts.card : ℝ) + 1)]
    nlinarith
  -- Construct partition `Q` from `{B₀} ∪ {K A | A ∈ P.parts}` using `Finpartition.ofErase`.
  let SQ : Finset (Set X) := insert B₀ (P.parts.image K)
  have hSQ_indep : SQ.SupIndep id := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro S₁ h₁ S₂ h₂ hne
    have hK_disj : ∀ A ∈ P.parts, Disjoint B₀ (K A) := fun A hA ↦
      Set.disjoint_left.mpr fun x hxB hxK ↦ hxB (Set.mem_iUnion₂.mpr ⟨A, hA, hxK⟩)
    rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
      rcases Finset.mem_insert.mp h₂ with rfl | h₂'
    · exact False.elim (hne rfl)
    · obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp h₂'
      exact hK_disj A₂ hA₂
    · obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h₁'
      exact (hK_disj A₁ hA₁).symm
    · obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h₁'
      obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp h₂'
      have hA_ne : A₁ ≠ A₂ := fun h ↦ hne (congrArg K h)
      exact (P.disjoint hA₁ hA₂ hA_ne).mono (hK_sub A₁ hA₁) (hK_sub A₂ hA₂)
  have hSQ_sup : SQ.sup id = Set.univ := by
    ext x
    simp only [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion, Finset.mem_coe, SQ,
      Finset.mem_insert, Finset.mem_image, Set.mem_univ, iff_true]
    by_cases hx : x ∈ B₀
    · exact ⟨B₀, Or.inl rfl, hx⟩
    · simp only [B₀, Set.mem_compl_iff, not_not, Set.mem_iUnion] at hx
      obtain ⟨A, hA, hxK⟩ := hx
      exact ⟨K A, Or.inr ⟨A, hA, rfl⟩, hxK⟩
  let Q : Finpartition (Set.univ : Set X) := Finpartition.ofErase SQ hSQ_indep hSQ_sup
  have hQ_meas : ∀ B ∈ Q.parts, MeasurableSet B := by
    intro B hB
    have hB' : B ∈ SQ := Finset.mem_of_mem_erase hB
    rcases Finset.mem_insert.mp hB' with rfl | hBimg
    · exact hB₀_meas
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hBimg
      exact (hK_comp A hA).isClosed.measurableSet
  have hQ_cov : ∀ B ∈ Q.parts, (∃ A ∈ P.parts, B ⊆ A) ∨ B ⊆ B₀ := by
    intro B hB
    have hB' : B ∈ SQ := Finset.mem_of_mem_erase hB
    rcases Finset.mem_insert.mp hB' with rfl | hBimg
    · exact Or.inr Subset.rfl
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hBimg
      exact Or.inl ⟨A, hA, hK_sub A hA⟩
  have hcond : condPartitionEntropy ν P Q ≤ ε' := by
      calc condPartitionEntropy ν P Q
          ≤ ν.real B₀ * Real.log P.parts.card :=
            condPartitionEntropy_le_measureReal_mul_log_card hP hQ_meas hQ_cov
        _ ≤ η * Real.log P.parts.card :=
            mul_le_mul_of_nonneg_right hB₀_real (Real.log_natCast_nonneg _)
        _ ≤ ε' := by
            dsimp [η]
            rw [div_mul_eq_mul_div, div_le_iff₀
              (add_pos_of_nonneg_of_pos (Real.log_natCast_nonneg _) one_pos)]
            nlinarith [Real.log_natCast_nonneg P.parts.card]
  have hPQ : dynamicalPartitionEntropy f ν P ≤ dynamicalPartitionEntropy f ν Q + ε' :=
    (hν.dynamicalPartitionEntropy_le_add hQ_meas hP).trans (add_le_add le_rfl hcond)
  -- Open cover `U A = B₀ ∪ K A` where each `U A` meets at most 2 parts of `Q`.
  let U : P.parts → Set X := fun A ↦ B₀ ∪ K A.val
  have hU_open : ∀ A : P.parts, IsOpen (U A) := fun A ↦ by
    have hcompl : (U A)ᶜ = ⋃ A' ∈ P.parts.erase A.val, K A' := by
      ext x
      simp only [U, B₀, Set.mem_compl_iff, Set.mem_union, not_or, not_not, Set.mem_iUnion,
        Finset.mem_erase]
      constructor
      · rintro ⟨⟨A', hA', hxA'⟩, hxnot⟩
        exact ⟨A', ⟨fun h ↦ hxnot (h ▸ hxA'), hA'⟩, hxA'⟩
      · rintro ⟨A', ⟨hne, hA'⟩, hxA'⟩
        refine ⟨⟨A', hA', hxA'⟩, fun hxA ↦ ?_⟩
        exact Set.disjoint_left.mp (P.disjoint hA' A.property hne) (hK_sub A' hA' hxA')
          (hK_sub A.val A.property hxA)
    rw [← isClosed_compl_iff, hcompl]
    exact ((P.parts.erase A.val).isCompact_biUnion
      fun A' hA' ↦ hK_comp A' (Finset.mem_of_mem_erase hA')).isClosed
  have hU_cov : (Set.univ : Set X) ⊆ ⋃ A : P.parts, U A := by
    intro x _
    by_cases hx : x ∈ B₀
    · obtain ⟨A₀, hA₀⟩ := hP_parts_ne
      exact Set.mem_iUnion.mpr ⟨⟨A₀, hA₀⟩, Or.inl hx⟩
    · simp only [B₀, Set.mem_compl_iff, not_not, Set.mem_iUnion] at hx
      obtain ⟨A, hA, hxK⟩ := hx
      exact Set.mem_iUnion.mpr ⟨⟨A, hA⟩, Or.inr hxK⟩
  have hU_two : ∀ A : P.parts, ∀ B ∈ Q.parts, (B ∩ U A).Nonempty → B = B₀ ∨ B = K A.val := by
    intro A B hB ⟨x, hxB, hxU⟩
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hB) with rfl | hBimg
    · exact Or.inl rfl
    · obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hBimg
      rcases hxU with hxB₀ | hxKA
      · exact False.elim (hxB₀ (Set.mem_iUnion₂.mpr ⟨A', hA', hxB⟩))
      · have hAeq : A' = A.val := by
          by_contra hne
          exact Set.disjoint_left.mp (P.disjoint hA' A.property hne)
            (hK_sub A' hA' hxB) (hK_sub A.val A.property hxKA)
        exact Or.inr (congrArg K hAeq)
  -- Lebesgue number `δ₁` of `U` and uniform continuity scale `δ₂` of `Φ`.
  obtain ⟨δ₁, hδ₁, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU_open hU_cov
  obtain ⟨δ₂, hδ₂, hucΦ⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hΦ) ε' hε'
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  -- Core finite-`n` Gibbs + spanning bound.
  have hfin_bound : ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (Real.exp (partitionEntropy ν (Q.dynamicalRefinement f n) +
        (n : ℝ) * ∫ x, Φ x ∂ν - ε')) ≤
      ENNReal.ofReal ((2 * Real.exp ε') ^ n) *
        spanPartitionSum f Φ (Set.univ : Set X) (metricEntourage δ) n := by
    intro n _
    have hpos_ne : ENNReal.ofReal ((2 * Real.exp ε') ^ n) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [spanPartitionSum_def, ENNReal.mul_iInf_of_ne hpos_ne ENNReal.ofReal_ne_top]
    refine le_iInf fun s ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hpos_ne ENNReal.ofReal_ne_top]
    refine le_iInf fun hs ↦ ?_
    let sD : Finset (Set X) := (Q.dynamicalRefinement f n).parts
    have hsD_ne : sD.Nonempty := (Q.dynamicalRefinement f n).parts_nonempty
      Set.univ_nonempty.ne_empty
    have hsD_meas : ∀ D ∈ sD, MeasurableSet D := fun _ ↦
      Q.measurableSet_of_mem_dynamicalRefinement hQ_meas hf.measurable n
    -- For each `D ∈ sD`, pick `xD D ∈ D` nearly maximizing `birkhoffSum f Φ n` on `D`.
    have hex_xD : ∀ D : Set X, ∃ x : X, D ∈ sD →
        x ∈ D ∧ ∀ z ∈ D, birkhoffSum f Φ n z ≤ birkhoffSum f Φ n x + ε' := fun D ↦ by
      by_cases hD : D ∈ sD
      · have hDne : D.Nonempty := Set.ne_empty_iff_nonempty.mp
          ((Q.dynamicalRefinement f n).ne_bot hD)
        have hbdd : BddAbove (birkhoffSum f Φ n '' D) := by
          refine ⟨(n : ℝ) * MΦ, ?_⟩
          rintro _ ⟨z, _, rfl⟩
          calc birkhoffSum f Φ n z = ∑ k ∈ Finset.range n, Φ (f^[k] z) := rfl
            _ ≤ ∑ _k ∈ Finset.range n, MΦ :=
                Finset.sum_le_sum fun k _ ↦ (abs_le.mp (hMΦ' _ (Set.mem_univ _))).2
            _ = (n : ℝ) * MΦ := by simp
        obtain ⟨_, ⟨x, hxD, rfl⟩, hlt⟩ :=
          exists_lt_of_lt_csSup (hDne.image _) (sub_lt_self (sSup (birkhoffSum f Φ n '' D)) hε')
        refine ⟨x, fun _ ↦ ⟨hxD, fun z hzD ↦ ?_⟩⟩
        have hle := le_csSup hbdd (mem_image_of_mem _ hzD)
        linarith
      · exact ⟨Classical.arbitrary X, fun h ↦ False.elim (hD h)⟩
    let xD : Set X → X := fun D ↦ (hex_xD D).choose
    have hxD_mem : ∀ D ∈ sD, xD D ∈ D := fun D hD ↦ ((hex_xD D).choose_spec hD).1
    have hxD_max : ∀ D ∈ sD, ∀ z ∈ D, birkhoffSum f Φ n z ≤ birkhoffSum f Φ n (xD D) + ε' :=
      fun D hD ↦ ((hex_xD D).choose_spec hD).2
    -- Apply Gibbs inequality on `sD`.
    have hsum_p : ∑ D ∈ sD, ν.real D = 1 := by
      simpa [Measure.real] using sum_measureReal_inter_parts (μ := ν) hsD_meas MeasurableSet.univ
    have hgibbs := gibbs_ineq hsD_ne (p := fun D ↦ ν.real D)
      (a := fun D ↦ birkhoffSum f Φ n (xD D)) (fun _ _ ↦ measureReal_nonneg) hsum_p
    -- Relate `∑ D ∈ sD, ν.real D * birkhoffSum f Φ n (xD D)` to `n * ∫ Φ ∂ν`.
    have hint_birk : Integrable (birkhoffSum f Φ n) ν := by
      change Integrable (fun x ↦ ∑ k ∈ Finset.range n, Φ (f^[k] x)) ν
      exact integrable_finsetSum _ fun k _ ↦ (hν.iterate k).integrable_comp_of_integrable hΦ_int
    have hsup_sD : (⋃ D ∈ sD, D) = Set.univ := by
      simpa [sup_id_set_eq_sUnion] using (Q.dynamicalRefinement f n).sup_parts
    have hsum_int : (n : ℝ) * ∫ x, Φ x ∂ν ≤
        (∑ D ∈ sD, ν.real D * birkhoffSum f Φ n (xD D)) + ε' := by
      calc (n : ℝ) * ∫ x, Φ x ∂ν
          = ∫ x, birkhoffSum f Φ n x ∂ν := (integral_birkhoffSum_eq_mul hν hΦ_int n).symm
        _ = ∫ x in (⋃ D ∈ sD, D), birkhoffSum f Φ n x ∂ν := by rw [hsup_sD, Measure.restrict_univ]
        _ = ∑ D ∈ sD, ∫ x in D, birkhoffSum f Φ n x ∂ν :=
            integral_biUnion_finset sD (fun D hD ↦ hsD_meas D hD)
              (fun D₁ h₁ D₂ h₂ hne ↦ (Q.dynamicalRefinement f n).disjoint h₁ h₂ hne)
              (fun D _ ↦ hint_birk.integrableOn)
        _ ≤ ∑ D ∈ sD, ν.real D * (birkhoffSum f Φ n (xD D) + ε') := by
            refine Finset.sum_le_sum fun D hD ↦ ?_
            have hle_const : ∫ x in D, birkhoffSum f Φ n x ∂ν ≤
                ∫ _x in D, (birkhoffSum f Φ n (xD D) + ε') ∂ν :=
              setIntegral_mono_on hint_birk.integrableOn (integrableOn_const (measure_ne_top ν D))
                (hsD_meas D hD) (fun z hz ↦ hxD_max D hD z hz)
            simpa [setIntegral_const, smul_eq_mul] using hle_const
        _ = (∑ D ∈ sD, ν.real D * birkhoffSum f Φ n (xD D)) + ε' := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_p, one_mul]
    have hgibbs' : partitionEntropy ν (Q.dynamicalRefinement f n) + (n : ℝ) * ∫ x, Φ x ∂ν - ε' ≤
        Real.log (∑ D ∈ sD, Real.exp (birkhoffSum f Φ n (xD D))) := by
      rw [Finset.sum_add_distrib] at hgibbs
      rw [partitionEntropy_def]
      linarith
    -- Assign each `D ∈ sD` a spanning point `yD D ∈ s` close along the orbit of length `n`.
    have hex_yD : ∀ D : Set X, ∃ y : X, D ∈ sD →
        y ∈ s ∧ ∀ k < n, dist (f^[k] (xD D)) (f^[k] y) < δ := fun D ↦ by
      by_cases hD : D ∈ sD
      · obtain ⟨y, hy, hxy⟩ := hs.2 (Set.mem_univ (xD D))
        simp only [mem_dynEntourage, mem_metricEntourage_iff] at hxy
        exact ⟨y, fun _ ↦ ⟨Finset.mem_coe.mp hy, fun k hk ↦ hxy k hk⟩⟩
      · exact ⟨Classical.arbitrary X, fun h ↦ False.elim (hD h)⟩
    let yD : Set X → X := fun D ↦ (hex_yD D).choose
    have hyD_mem : ∀ D ∈ sD, yD D ∈ s := fun D hD ↦ ((hex_yD D).choose_spec hD).1
    have hyD_dist : ∀ D ∈ sD, ∀ k < n, dist (f^[k] (xD D)) (f^[k] (yD D)) < δ :=
      fun D hD ↦ ((hex_yD D).choose_spec hD).2
    -- Every `y ∈ s` has fiber cardinality `≤ 2 ^ n` in `sD`.
    have hfiber_card : ∀ y ∈ s, (sD.filter fun D ↦ yD D = y).card ≤ 2 ^ n := fun y _ ↦ by
      have hex_Ak : ∀ k : Fin n, ∃ A : P.parts, Metric.ball (f^[k.val] y) δ₁ ⊆ U A := fun k ↦
        hleb (f^[k.val] y) (Set.mem_univ _)
      let Ak : Fin n → P.parts := fun k ↦ (hex_Ak k).choose
      have hAk_sub : ∀ k : Fin n, Metric.ball (f^[k.val] y) δ₁ ⊆ U (Ak k) :=
        fun k ↦ (hex_Ak k).choose_spec
      -- Map each `D` in the fiber to `Fin n → Bool` via `B_k = B₀` vs `B_k = K (Ak k)`.
      have hex_Bk : ∀ D : Set X, ∀ k : Fin n, ∃ B : Set X,
          D ∈ sD → B ∈ Q.parts ∧ D ⊆ (f^[k.val]) ⁻¹' B := fun D k ↦ by
        by_cases hD : D ∈ sD
        · obtain ⟨B, hB, hDB⟩ := exists_subset_preimage_of_mem_dynamicalRefinement k.isLt hD
          exact ⟨B, fun _ ↦ ⟨hB, hDB⟩⟩
        · exact ⟨∅, fun h ↦ False.elim (hD h)⟩
      let Bk : Set X → Fin n → Set X := fun D k ↦ (hex_Bk D k).choose
      let code : Set X → (Fin n → Bool) := fun D k ↦ decide (Bk D k = B₀)
      have hcode_inj : Set.InjOn code (sD.filter fun D ↦ yD D = y : Set (Set X)) := by
        intro D₁ h₁ D₂ h₂ hcode
        have hD₁ : D₁ ∈ sD := (Finset.mem_filter.mp h₁).1
        have hD₂ : D₂ ∈ sD := (Finset.mem_filter.mp h₂).1
        have hy₁ : yD D₁ = y := (Finset.mem_filter.mp h₁).2
        have hy₂ : yD D₂ = y := (Finset.mem_filter.mp h₂).2
        refine eq_of_forall_subset_preimage_dynamicalRefinement n hD₁ hD₂ fun k hk ↦ ?_
        let kf : Fin n := ⟨k, hk⟩
        have hB₁_mem : Bk D₁ kf ∈ Q.parts := ((hex_Bk D₁ kf).choose_spec hD₁).1
        have hB₁_sub : D₁ ⊆ (f^[k]) ⁻¹' (Bk D₁ kf) := ((hex_Bk D₁ kf).choose_spec hD₁).2
        have hB₂_mem : Bk D₂ kf ∈ Q.parts := ((hex_Bk D₂ kf).choose_spec hD₂).1
        have hB₂_sub : D₂ ⊆ (f^[k]) ⁻¹' (Bk D₂ kf) := ((hex_Bk D₂ kf).choose_spec hD₂).2
        have hB₁_or : Bk D₁ kf = B₀ ∨ Bk D₁ kf = K (Ak kf).val := by
          refine hU_two (Ak kf) (Bk D₁ kf) hB₁_mem ⟨f^[k] (xD D₁), hB₁_sub (hxD_mem D₁ hD₁), ?_⟩
          refine hAk_sub kf ?_
          rw [Metric.mem_ball]
          exact (hy₁ ▸ hyD_dist D₁ hD₁ k hk).trans_le (min_le_left _ _)
        have hB₂_or : Bk D₂ kf = B₀ ∨ Bk D₂ kf = K (Ak kf).val := by
          refine hU_two (Ak kf) (Bk D₂ kf) hB₂_mem ⟨f^[k] (xD D₂), hB₂_sub (hxD_mem D₂ hD₂), ?_⟩
          refine hAk_sub kf ?_
          rw [Metric.mem_ball]
          exact (hy₂ ▸ hyD_dist D₂ hD₂ k hk).trans_le (min_le_left _ _)
        have hck : decide (Bk D₁ kf = B₀) = decide (Bk D₂ kf = B₀) := congrFun hcode kf
        have hB_eq : Bk D₁ kf = Bk D₂ kf := by
          by_cases h0 : Bk D₁ kf = B₀
          · have h0' : Bk D₂ kf = B₀ := by simpa [h0] using hck.symm
            exact h0.trans h0'.symm
          · have h0' : Bk D₂ kf ≠ B₀ := by simpa [h0] using hck
            exact (hB₁_or.resolve_left h0).trans (hB₂_or.resolve_left h0').symm
        exact ⟨Bk D₁ kf, hB₁_mem, hB₁_sub, hB_eq ▸ hB₂_sub⟩
      calc (sD.filter fun D ↦ yD D = y).card
          = ((sD.filter fun D ↦ yD D = y).image code).card :=
            (Finset.card_image_of_injOn hcode_inj).symm
        _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ _
        _ = 2 ^ n := by simp
    -- Bound the sum of exponentials over `sD` by `(2 * exp ε')^n * ∑ y ∈ s, exp (S_n Φ y)`.
    have hsum_exp_le : ∑ D ∈ sD, Real.exp (birkhoffSum f Φ n (xD D)) ≤
        (2 * Real.exp ε') ^ n * ∑ y ∈ s, Real.exp (birkhoffSum f Φ n y) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := sD) (t := s) (g := yD)
        (f := fun D ↦ Real.exp (birkhoffSum f Φ n (xD D))) hyD_mem
      rw [← hfib, Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      have hterm_y : ∀ D ∈ sD.filter (fun D ↦ yD D = y),
          Real.exp (birkhoffSum f Φ n (xD D)) ≤
            Real.exp ((n : ℝ) * ε') * Real.exp (birkhoffSum f Φ n y) := fun D hD ↦ by
        have hDs : D ∈ sD := (Finset.mem_filter.mp hD).1
        have hDy : yD D = y := (Finset.mem_filter.mp hD).2
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hdiff : birkhoffSum f Φ n (xD D) - birkhoffSum f Φ n y ≤ (n : ℝ) * ε' := by
          calc birkhoffSum f Φ n (xD D) - birkhoffSum f Φ n y
              = ∑ k ∈ Finset.range n, (Φ (f^[k] (xD D)) - Φ (f^[k] y)) :=
                (Finset.sum_sub_distrib ..).symm
            _ ≤ ∑ _k ∈ Finset.range n, ε' := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hdk : dist (f^[k] (xD D)) (f^[k] y) < δ₂ :=
                  (hDy ▸ hyD_dist D hDs k (Finset.mem_range.mp hk)).trans_le (min_le_right _ _)
                have hlt := hucΦ hdk
                rw [Real.dist_eq] at hlt
                exact (le_abs_self _).trans hlt.le
            _ = (n : ℝ) * ε' := by simp
        linarith
      calc ∑ D ∈ sD.filter (fun D ↦ yD D = y), Real.exp (birkhoffSum f Φ n (xD D))
          ≤ ∑ _D ∈ sD.filter (fun D ↦ yD D = y),
              (Real.exp ((n : ℝ) * ε') * Real.exp (birkhoffSum f Φ n y)) :=
            Finset.sum_le_sum hterm_y
        _ = ((sD.filter (fun D ↦ yD D = y)).card : ℝ) *
              (Real.exp ((n : ℝ) * ε') * Real.exp (birkhoffSum f Φ n y)) := by simp
        _ ≤ ((2 ^ n : ℕ) : ℝ) *
              (Real.exp ((n : ℝ) * ε') * Real.exp (birkhoffSum f Φ n y)) := by
            gcongr; exact hfiber_card y hy
        _ = (2 * Real.exp ε') ^ n * Real.exp (birkhoffSum f Φ n y) := by
            push_cast
            rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc]
    have hexp_bound : Real.exp (partitionEntropy ν (Q.dynamicalRefinement f n) +
        (n : ℝ) * ∫ x, Φ x ∂ν - ε') ≤
        (2 * Real.exp ε') ^ n * ∑ y ∈ s, Real.exp (birkhoffSum f Φ n y) := by
      have hpos_sum : 0 < ∑ D ∈ sD, Real.exp (birkhoffSum f Φ n (xD D)) :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hsD_ne
      calc Real.exp (partitionEntropy ν (Q.dynamicalRefinement f n) +
            (n : ℝ) * ∫ x, Φ x ∂ν - ε')
          ≤ Real.exp (Real.log (∑ D ∈ sD, Real.exp (birkhoffSum f Φ n (xD D)))) :=
            Real.exp_le_exp.mpr hgibbs'
        _ = ∑ D ∈ sD, Real.exp (birkhoffSum f Φ n (xD D)) := Real.exp_log hpos_sum
        _ ≤ (2 * Real.exp ε') ^ n * ∑ y ∈ s, Real.exp (birkhoffSum f Φ n y) := hsum_exp_le
    calc ENNReal.ofReal (Real.exp (partitionEntropy ν (Q.dynamicalRefinement f n) +
          (n : ℝ) * ∫ x, Φ x ∂ν - ε'))
        ≤ ENNReal.ofReal ((2 * Real.exp ε') ^ n * ∑ y ∈ s, Real.exp (birkhoffSum f Φ n y)) :=
          ENNReal.ofReal_le_ofReal hexp_bound
      _ = ENNReal.ofReal ((2 * Real.exp ε') ^ n) *
          ∑ y ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum f Φ n y)) := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.exp_nonneg _]
  -- Pass to exponential growth rates as `n → ∞`.
  have hQ_bound : dynamicalPartitionEntropy f ν Q + ∫ x, Φ x ∂ν ≤
      Real.log 2 + ε' + (topologicalPressure f Φ (Set.univ : Set X)).toReal + ε' := by
    let α : ℝ := dynamicalPartitionEntropy f ν Q + ∫ x, Φ x ∂ν
    have hα_le_lhs : ((α - ε' : ℝ) : EReal) ≤
        expGrowthSup (fun n ↦ ENNReal.ofReal (Real.exp
          (partitionEntropy ν (Q.dynamicalRefinement f n) + (n : ℝ) * ∫ x, Φ x ∂ν - ε'))) := by
      have hlim : Tendsto (fun n : ℕ ↦
          (partitionEntropy ν (Q.dynamicalRefinement f n) + (n : ℝ) * ∫ x, Φ x ∂ν - ε') / (n : ℝ))
          atTop (𝓝 α) := by
        have h1 := (hν.tendsto_partitionEntropy_div hQ_meas).add
          (tendsto_const_nhds (x := ∫ x, Φ x ∂ν))
        have h2 : Tendsto (fun n : ℕ ↦ ε' / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h3 := h1.sub h2
        rw [sub_zero] at h3
        refine h3.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn_ne]
      have hev : ∀ᶠ n : ℕ in atTop,
          α - ε' ≤ (partitionEntropy ν (Q.dynamicalRefinement f n) +
            (n : ℝ) * ∫ x, Φ x ∂ν - ε') / (n : ℝ) :=
        hlim.eventually (Ici_mem_nhds (sub_lt_self α hε'))
      rw [← expGrowthSup_exp (a := ((α - ε' : ℝ) : EReal))]
      refine expGrowthSup_eventually_monotone
        ((hev.and (eventually_ge_atTop 1)).mono fun n ⟨hle, hn⟩ ↦ ?_)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      dsimp only
      rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ((le_div_iff₀ hn_pos).mp hle))
    have hrhs_le : expGrowthSup (fun n ↦ ENNReal.ofReal ((2 * Real.exp ε') ^ n) *
        spanPartitionSum f Φ (Set.univ : Set X) (metricEntourage δ) n) ≤
        ((Real.log 2 + ε' : ℝ) : EReal) + topologicalPressure f Φ (Set.univ : Set X) := by
      let c : ℝ≥0∞ := ENNReal.ofReal (2 * Real.exp ε')
      have hc_eq : ∀ n : ℕ, ENNReal.ofReal ((2 * Real.exp ε') ^ n) = c ^ n := fun n ↦ by
        rw [ENNReal.ofReal_pow (by positivity)]
      simp_rw [hc_eq]
      have hlogc : ENNReal.log c = ((Real.log 2 + ε' : ℝ) : EReal) := by
        rw [ENNReal.log_ofReal_of_pos (by positivity),
          Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp]
      have hmem : metricEntourage (X := X) δ ∈ 𝓤 X :=
        Metric.mem_uniformity_dist.mpr ⟨δ, hδ, fun {_ _} h ↦ h⟩
      calc expGrowthSup (fun n ↦ c ^ n *
            spanPartitionSum f Φ (Set.univ : Set X) (metricEntourage δ) n)
          ≤ expGrowthSup (fun n ↦ c ^ n) +
              spanPressureEntourage f Φ (Set.univ : Set X) (metricEntourage δ) :=
            expGrowthSup_mul_le
              (Or.inl (by rw [expGrowthSup_pow, hlogc]; exact EReal.coe_ne_bot _))
              (Or.inl (by rw [expGrowthSup_pow, hlogc]; exact EReal.coe_ne_top _))
        _ = ((Real.log 2 + ε' : ℝ) : EReal) +
              spanPressureEntourage f Φ (Set.univ : Set X) (metricEntourage δ) := by
            rw [expGrowthSup_pow, hlogc]
        _ ≤ ((Real.log 2 + ε' : ℝ) : EReal) + topologicalPressure f Φ (Set.univ : Set X) := by
            rw [hP_eq_span]
            exact add_le_add_right
              (spanPressureEntourage_le_spanTopologicalPressure f Φ Set.univ hmem) _
    have htotal : ((α - ε' : ℝ) : EReal) ≤
        ((Real.log 2 + ε' + (topologicalPressure f Φ (Set.univ : Set X)).toReal : ℝ) : EReal) := by
      have hPcoe : ((topologicalPressure f Φ (Set.univ : Set X)).toReal : EReal) =
          topologicalPressure f Φ (Set.univ : Set X) := EReal.coe_toReal hP_ne_top hP_ne_bot
      calc ((α - ε' : ℝ) : EReal)
          ≤ expGrowthSup (fun n ↦ ENNReal.ofReal (Real.exp
              (partitionEntropy ν (Q.dynamicalRefinement f n) + (n : ℝ) * ∫ x, Φ x ∂ν - ε'))) :=
            hα_le_lhs
        _ ≤ expGrowthSup (fun n ↦ ENNReal.ofReal ((2 * Real.exp ε') ^ n) *
              spanPartitionSum f Φ (Set.univ : Set X) (metricEntourage δ) n) :=
            expGrowthSup_eventually_monotone ((eventually_ge_atTop 1).mono hfin_bound)
        _ ≤ ((Real.log 2 + ε' : ℝ) : EReal) + topologicalPressure f Φ (Set.univ : Set X) :=
            hrhs_le
        _ = ((Real.log 2 + ε' +
              (topologicalPressure f Φ (Set.univ : Set X)).toReal : ℝ) : EReal) := by
            conv_lhs => rw [← hPcoe]
            rw [← EReal.coe_add]
    have hreal := EReal.coe_le_coe_iff.mp htotal
    dsimp [α] at hreal
    linarith
  have hε3 : ε' + ε' + ε' = ε := by dsimp [ε']; ring
  linarith

/-- **Walters Upper Variational Bound**: for any continuous map `f` on a compact nonempty Borel
metric space `X` with finite topological entropy, continuous potential `Φ`, and `f`-invariant
Borel probability measure `ν`, the Kolmogorov–Sinai entropy `kolmogorovSinaiEntropy f ν` is finite
and `(kolmogorovSinaiEntropy f ν).toReal + ∫ x, Φ x ∂ν ≤ (topologicalPressure f Φ Set.univ).toReal`.
-/
theorem kolmogorovSinaiEntropy_add_integral_le_topologicalPressure
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {Φ : X → ℝ} (hΦ : Continuous Φ)
    (hent : coverEntropy f (Set.univ : Set X) < ⊤)
    {ν : Measure X} [IsProbabilityMeasure ν] (hν : MeasurePreserving f ν ν) :
    kolmogorovSinaiEntropy f ν < ⊤ ∧
      (kolmogorovSinaiEntropy f ν).toReal + ∫ x, Φ x ∂ν ≤
        (topologicalPressure f Φ (Set.univ : Set X)).toReal := by
  have hstep : ∀ {g : X → X} (hg : Continuous g) {ψ : X → ℝ} (hψ : Continuous ψ)
      (hgent : coverEntropy g (Set.univ : Set X) < ⊤) (hgν : MeasurePreserving g ν ν),
      kolmogorovSinaiEntropy g ν < ⊤ ∧
        (kolmogorovSinaiEntropy g ν).toReal + ∫ x, ψ x ∂ν ≤
          Real.log 2 + (topologicalPressure g ψ (Set.univ : Set X)).toReal := by
    intro g hg ψ hψ hgent hgν
    let B : ℝ := Real.log 2 + (topologicalPressure g ψ (Set.univ : Set X)).toReal - ∫ x, ψ x ∂ν
    have hle_B : kolmogorovSinaiEntropy g ν ≤ ENNReal.ofReal B := by
      rw [kolmogorovSinaiEntropy_def]
      refine iSup₂_le fun P hP ↦ ENNReal.ofReal_le_ofReal ?_
      have := dynamicalPartitionEntropy_add_integral_le_log_two_add hg hψ hgent hgν hP
      dsimp [B]; linarith
    have hlt_top : kolmogorovSinaiEntropy g ν < ⊤ := hle_B.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hlt_top, ?_⟩
    have hB_nn : 0 ≤ B := by
      have h0 := dynamicalPartitionEntropy_add_integral_le_log_two_add hg hψ hgent hgν
        (P := ⊤) (fun A hA ↦ (Finset.mem_singleton.mp
          (Finpartition.parts_top_subset Set.univ hA)) ▸ MeasurableSet.univ)
      have hnn := dynamicalPartitionEntropy_nonneg (μ := ν) g ⊤
      dsimp [B]; linarith
    have htoReal : (kolmogorovSinaiEntropy g ν).toReal ≤ B := by
      calc (kolmogorovSinaiEntropy g ν).toReal
          ≤ (ENNReal.ofReal B).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_B
        _ = B := ENNReal.toReal_ofReal hB_nn
    dsimp [B] at htoReal
    linarith
  have hbase := hstep hf hΦ hent hν
  refine ⟨hbase.1, ?_⟩
  -- Eliminate `Real.log 2` by the power trick on `(f^[m], birkhoffSum f Φ m)` for `m ≥ 1`.
  obtain ⟨MΦ, hMΦ⟩ := isBounded_iff_forall_norm_le.mp (isCompact_univ.image hΦ).isBounded
  have hMΦ' : ∀ x ∈ (Set.univ : Set X), |Φ x| ≤ MΦ := fun x _ ↦ by
    simpa [Real.norm_eq_abs] using hMΦ (Φ x) (mem_image_of_mem Φ (Set.mem_univ x))
  have hP_ne_bot : topologicalPressure f Φ (Set.univ : Set X) ≠ ⊥ :=
    topologicalPressure_ne_bot_of_mapsTo Set.univ_nonempty (mapsTo_univ f _) hMΦ'
  have hP_ne_top : topologicalPressure f Φ (Set.univ : Set X) ≠ ⊤ :=
    topologicalPressure_ne_top_of_coverEntropy_lt_top (mapsTo_univ f _) hent hMΦ'
  have hΦ_int : Integrable Φ ν :=
    hΦ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace Φ)
  have hm_bound : ∀ m : ℕ, 1 ≤ m →
      (kolmogorovSinaiEntropy f ν).toReal + ∫ x, Φ x ∂ν ≤
        Real.log 2 / (m : ℝ) + (topologicalPressure f Φ (Set.univ : Set X)).toReal := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hfm_cont : Continuous (f^[m]) := hf.iterate m
    have hSm_cont : Continuous (birkhoffSum f Φ m) := by
      change Continuous (fun x ↦ ∑ k ∈ Finset.range m, Φ (f^[k] x))
      exact continuous_finsetSum _ fun k _ ↦ hΦ.comp (hf.iterate k)
    have hment : coverEntropy (f^[m]) (Set.univ : Set X) < ⊤ := by
      rw [coverEntropy_iterate_of_compactSpace hf Set.univ hm]
      cases h : coverEntropy f (Set.univ : Set X) with
      | bot => rw [EReal.mul_bot_of_pos (Nat.cast_pos'.mpr hm)]; exact bot_lt_top
      | top => rw [h] at hent; exact absurd hent (lt_irrefl _)
      | coe r => rw [← EReal.coe_natCast, ← EReal.coe_mul]; exact EReal.coe_lt_top _
    have hbm := (hstep hfm_cont hSm_cont hment (hν.iterate m)).2
    have hks : (kolmogorovSinaiEntropy (f^[m]) ν).toReal =
        (m : ℝ) * (kolmogorovSinaiEntropy f ν).toReal := by
      rw [hν.kolmogorovSinaiEntropy_iterate m, nsmul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_natCast]
    have hint : ∫ x, birkhoffSum f Φ m x ∂ν = (m : ℝ) * ∫ x, Φ x ∂ν :=
      integral_birkhoffSum_eq_mul hν hΦ_int m
    have hPm : (topologicalPressure (f^[m]) (birkhoffSum f Φ m) (Set.univ : Set X)).toReal =
        (m : ℝ) * (topologicalPressure f Φ (Set.univ : Set X)).toReal := by
      conv_lhs =>
        rw [topologicalPressure_iterate (CompactSpace.uniformContinuous_of_continuous hf)
          (mapsTo_univ f _) hMΦ' hm,
          ← EReal.coe_toReal hP_ne_top hP_ne_bot, ← EReal.coe_natCast, ← EReal.coe_mul,
          EReal.toReal_coe]
    rw [hks, hint, hPm] at hbm
    have hdiv := div_le_div_of_nonneg_right hbm hm_pos.le
    have hL : ((m : ℝ) * (kolmogorovSinaiEntropy f ν).toReal + (m : ℝ) * ∫ x, Φ x ∂ν) / (m : ℝ) =
        (kolmogorovSinaiEntropy f ν).toReal + ∫ x, Φ x ∂ν := by
      field_simp [hm_pos.ne']
    have hR : (Real.log 2 + (m : ℝ) * (topologicalPressure f Φ (Set.univ : Set X)).toReal) /
        (m : ℝ) = Real.log 2 / (m : ℝ) + (topologicalPressure f Φ (Set.univ : Set X)).toReal := by
      field_simp [hm_pos.ne']
    linarith
  have htend : Tendsto (fun m : ℕ ↦
      Real.log 2 / (m : ℝ) + (topologicalPressure f Φ (Set.univ : Set X)).toReal)
      atTop (𝓝 ((topologicalPressure f Φ (Set.univ : Set X)).toReal)) := by
    simpa using (tendsto_const_nhds (x := Real.log 2)).div_atTop
      tendsto_natCast_atTop_atTop |>.add_const _
  exact ge_of_tendsto htend ((eventually_ge_atTop 1).mono hm_bound)

end UpperBound


end Dynamics
