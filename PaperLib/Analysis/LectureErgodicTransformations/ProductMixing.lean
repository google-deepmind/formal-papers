module

public import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Process.PathLaw.Shift

import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Product Mixing Systems, Diagonal Square Characterization, and Bernoulli Shifts

This module develops Cartesian products of mixing transformations, the diagonal square
characterization of weak mixing, and strong mixing of one-sided Bernoulli shifts:

1. **Cartesian products of mixing systems**: `MeasureTheory.IsStronglyMixing.prod` and
   `MeasureTheory.IsWeaklyMixing.prod` show that `Prod.map T S` preserves strong and weak mixing on
   `μ.prod ν`.
2. **Cartesian-square characterization of weak mixing**:
   `MeasureTheory.MeasurePreserving.isWeaklyMixing_iff_ergodic_prod_self`,
   `MeasureTheory.MeasurePreserving.isWeaklyMixing_iff_isWeaklyMixing_prod_self`, and
   `MeasureTheory.MeasurePreserving.isWeaklyMixing_prod_self_tfae` establish the three-way
   equivalence between weak mixing of `T` on `(X, μ)`, weak mixing of `Prod.map T T` on
   `(X × X, μ.prod μ)`, and ergodicity of `Prod.map T T` on `(X × X, μ.prod μ)`.
3. **One-sided Bernoulli shifts and separation witnesses**:
   `MeasureTheory.Measure.isStronglyMixing_shift_of_iIndepFun` and
   `MeasureTheory.Measure.isStronglyMixing_shift_infinitePi_const` establish strong mixing of
   one-sided shifts over independent coordinates, while concrete theorems on `Bool.not` with
   `MeasureTheory.uniformBoolMeasure` and existential witnesses on `ℕ → Bool` and `Bool` exhibit
   both genuine strong mixing and an ergodic transformation that fails weak and strong mixing.

## Main declarations

- `MeasureTheory.IsStronglyMixing.prod`, `MeasureTheory.IsWeaklyMixing.prod`,
  `MeasureTheory.MeasurePreserving.isWeaklyMixing_iff_ergodic_prod_self`,
  `MeasureTheory.MeasurePreserving.isWeaklyMixing_iff_isWeaklyMixing_prod_self`,
  `MeasureTheory.MeasurePreserving.isWeaklyMixing_prod_self_tfae`.
- `MeasureTheory.Measure.isStronglyMixing_shift_of_iIndepFun`,
  `MeasureTheory.Measure.isStronglyMixing_shift_infinitePi_const`,
  `MeasureTheory.Measure.isWeaklyMixing_shift_infinitePi_const`.
- `MeasureTheory.not_isWeaklyMixing_not_uniformBoolMeasure`,
  `MeasureTheory.not_isStronglyMixing_not_uniformBoolMeasure`,
  `MeasureTheory.exists_nontrivial_isStronglyMixing`,
  `MeasureTheory.exists_nontrivial_ergodic_and_not_isWeaklyMixing`.

## Source correspondence

-
  `MeasureTheory.IsStronglyMixing.prod`, `MeasureTheory.IsWeaklyMixing.prod`,
  `MeasureTheory.MeasurePreserving.isWeaklyMixing_iff_ergodic_prod_self`,
  `MeasureTheory.MeasurePreserving.isWeaklyMixing_prod_self_tfae`,
  `MeasureTheory.Measure.isStronglyMixing_shift_infinitePi_const`.
-:
  `MeasureTheory.IsStronglyMixing.prod`, `MeasureTheory.IsWeaklyMixing.prod`,
  `MeasureTheory.MeasurePreserving.isWeaklyMixing_iff_ergodic_prod_self`,
  `MeasureTheory.MeasurePreserving.isWeaklyMixing_iff_isWeaklyMixing_prod_self`,
  `MeasureTheory.MeasurePreserving.isWeaklyMixing_prod_self_tfae`.
-:
  `MeasureTheory.Measure.isStronglyMixing_shift_of_iIndepFun`,
  `MeasureTheory.Measure.isStronglyMixing_shift_infinitePi_const`,
  `MeasureTheory.Measure.isWeaklyMixing_shift_infinitePi_const`,
  `MeasureTheory.not_isWeaklyMixing_not_uniformBoolMeasure`,
  `MeasureTheory.not_isStronglyMixing_not_uniformBoolMeasure`,
  `MeasureTheory.exists_nontrivial_isStronglyMixing`,
  `MeasureTheory.exists_nontrivial_ergodic_and_not_isWeaklyMixing`.

## References

* Mark Holmes, Thomas S. Salisbury, *The velocity is deterministic in random walk in 2-valued
  i.i.d. random environment*, arXiv:2610.40464 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function ProbabilityTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### 1. Products of mixing systems and square characterization of weak mixing -/

section Products

private lemma isSetSemiring_prod_measurableSet {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] :
    IsSetSemiring
      (Set.image2 (· ×ˢ ·) {A : Set X | MeasurableSet A} {B : Set Y | MeasurableSet B}) where
  empty_mem := ⟨∅, MeasurableSet.empty, ∅, MeasurableSet.empty, Set.empty_prod⟩
  inter_mem := by
    rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
    exact ⟨A₁ ∩ A₂, hA₁.inter hA₂, B₁ ∩ B₂, hB₁.inter hB₂, Set.prod_inter_prod.symm⟩
  sdiff_eq_sUnion' := by
    classical
    rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
    let R₁ : Set (X × Y) := (A₁ \ A₂) ×ˢ B₁
    let R₂ : Set (X × Y) := (A₁ ∩ A₂) ×ˢ (B₁ \ B₂)
    have hdisj_R : Disjoint R₁ R₂ := by
      rw [Set.disjoint_left]
      rintro ⟨x, _⟩ hx₁ hx₂
      exact hx₁.1.2 hx₂.1.2
    refine ⟨{R₁, R₂}, ?_, ?_, ?_⟩
    · intro R hR
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hR
      rcases hR with rfl | rfl
      · exact ⟨A₁ \ A₂, hA₁.diff hA₂, B₁, hB₁, rfl⟩
      · exact ⟨A₁ ∩ A₂, hA₁.inter hA₂, B₁ \ B₂, hB₁.diff hB₂, rfl⟩
    · rw [Finset.coe_insert, Finset.coe_singleton]
      exact (pairwiseDisjoint_singleton R₂ id).insert fun R hR _ ↦
        mem_singleton_iff.mp hR ▸ hdisj_R
    · ext ⟨x, y⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, sUnion_insert, sUnion_singleton,
        Set.mem_sdiff, mem_prod, mem_union, mem_inter_iff, R₁, R₂]
      by_cases hx₂ : x ∈ A₂
      · simp [hx₂]; tauto
      · simp [hx₂]

private lemma prodMap_iterate {X Y : Type*} (T : X → X) (S : Y → Y) (n : ℕ) :
    (Prod.map T S)^[n] = Prod.map (T^[n]) (S^[n]) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ', ih, iterate_succ', iterate_succ', Prod.map_comp_map]

private lemma measureReal_prod_preimage_iterate_inter {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y}
    [SigmaFinite ν]
    (A₁ A₂ : Set X) (B₁ B₂ : Set Y) (n : ℕ) :
    (μ.prod ν).real ((Prod.map T S)^[n] ⁻¹' (A₁ ×ˢ B₁) ∩ (A₂ ×ˢ B₂)) *
        (μ.prod ν).real Set.univ =
      (μ.real (T^[n] ⁻¹' A₁ ∩ A₂) * μ.real Set.univ) *
        (ν.real (S^[n] ⁻¹' B₁ ∩ B₂) * ν.real Set.univ) := by
  have hpre : (Prod.map T S)^[n] ⁻¹' (A₁ ×ˢ B₁) ∩ (A₂ ×ˢ B₂) =
      (T^[n] ⁻¹' A₁ ∩ A₂) ×ˢ (S^[n] ⁻¹' B₁ ∩ B₂) := by
    rw [prodMap_iterate]
    ext ⟨x, y⟩
    simp only [mem_inter_iff, mem_preimage, Prod.map_apply, mem_prod]
    tauto
  rw [hpre, (Set.univ_prod_univ : (Set.univ : Set X) ×ˢ (Set.univ : Set Y) = Set.univ).symm,
    measureReal_prod_prod, measureReal_prod_prod]
  ring

/-- The Cartesian product of two strongly mixing transformations is strongly mixing with respect to
the product measure. -/
theorem IsStronglyMixing.prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y}
    (hT : IsStronglyMixing T μ) (hS : IsStronglyMixing S ν) :
    IsStronglyMixing (Prod.map T S) (μ.prod ν) := by
  have : IsFiniteMeasure μ := hT.isFiniteMeasure
  have : IsFiniteMeasure ν := hS.isFiniteMeasure
  let C := Set.image2 (· ×ˢ ·) {A : Set X | MeasurableSet A} {B : Set Y | MeasurableSet B}
  have huniv_mem : (Set.univ : Set (X × Y)) ∈ C :=
    ⟨Set.univ, MeasurableSet.univ, Set.univ, MeasurableSet.univ, Set.univ_prod_univ⟩
  refine IsStronglyMixing.of_generateFrom_isSetSemiring
    (hT.measurePreserving.prod hS.measurePreserving) isSetSemiring_prod_measurableSet
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr huniv_mem, by simp⟩
    generateFrom_prod.symm ?_
  rintro _ _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
  simp_rw [measureReal_prod_preimage_iterate_inter, measureReal_prod_prod]
  convert (hT.tendsto_measureReal_inter hA₁ hA₂).mul
    (hS.tendsto_measureReal_inter hB₁ hB₂) using 2
  ring

/-- The Cartesian product of two weakly mixing transformations is weakly mixing with respect to the
product measure. -/
theorem IsWeaklyMixing.prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y}
    (hT : IsWeaklyMixing T μ) (hS : IsWeaklyMixing S ν) :
    IsWeaklyMixing (Prod.map T S) (μ.prod ν) := by
  have : IsFiniteMeasure μ := hT.isFiniteMeasure
  have : IsFiniteMeasure ν := hS.isFiniteMeasure
  let C := Set.image2 (· ×ˢ ·) {A : Set X | MeasurableSet A} {B : Set Y | MeasurableSet B}
  have huniv_mem : (Set.univ : Set (X × Y)) ∈ C :=
    ⟨Set.univ, MeasurableSet.univ, Set.univ, MeasurableSet.univ, Set.univ_prod_univ⟩
  refine IsWeaklyMixing.of_generateFrom_isSetSemiring
    (hT.measurePreserving.prod hS.measurePreserving) isSetSemiring_prod_measurableSet
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr huniv_mem, by simp⟩
    generateFrom_prod.symm ?_
  rintro _ _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
  set a : ℕ → ℝ := fun k ↦ μ.real (T^[k] ⁻¹' A₁ ∩ A₂) * μ.real Set.univ
  set a₀ : ℝ := μ.real A₁ * μ.real A₂
  set b : ℕ → ℝ := fun k ↦ ν.real (S^[k] ⁻¹' B₁ ∩ B₂) * ν.real Set.univ
  set b₀ : ℝ := ν.real B₁ * ν.real B₂
  have ha_le (k : ℕ) : |a k| ≤ (μ.real Set.univ) ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg), sq]
    exact mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) measureReal_nonneg
  have hb₀_nonneg : 0 ≤ b₀ := mul_nonneg measureReal_nonneg measureReal_nonneg
  have hterm_le (k : ℕ) :
      |(μ.prod ν).real ((Prod.map T S)^[k] ⁻¹' (A₁ ×ˢ B₁) ∩ (A₂ ×ˢ B₂)) *
          (μ.prod ν).real Set.univ -
        (μ.prod ν).real (A₁ ×ˢ B₁) * (μ.prod ν).real (A₂ ×ˢ B₂)| ≤
      (μ.real Set.univ) ^ 2 * |b k - b₀| + b₀ * |a k - a₀| := by
    have heq :
        (μ.prod ν).real ((Prod.map T S)^[k] ⁻¹' (A₁ ×ˢ B₁) ∩ (A₂ ×ˢ B₂)) *
            (μ.prod ν).real Set.univ -
          (μ.prod ν).real (A₁ ×ˢ B₁) * (μ.prod ν).real (A₂ ×ˢ B₂) =
        a k * (b k - b₀) + b₀ * (a k - a₀) := by
      rw [measureReal_prod_preimage_iterate_inter, measureReal_prod_prod, measureReal_prod_prod]
      ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (a k), abs_mul b₀, abs_of_nonneg hb₀_nonneg]
    exact add_le_add (mul_le_mul_of_nonneg_right (ha_le k) (abs_nonneg _)) le_rfl
  have hces_le (n : ℕ) :
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        |(μ.prod ν).real ((Prod.map T S)^[k] ⁻¹' (A₁ ×ˢ B₁) ∩ (A₂ ×ˢ B₂)) *
            (μ.prod ν).real Set.univ -
          (μ.prod ν).real (A₁ ×ˢ B₁) * (μ.prod ν).real (A₂ ×ˢ B₂)| ≤
      (μ.real Set.univ) ^ 2 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |b k - b₀|) +
        b₀ * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |a k - a₀|) := by
    have hsum := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.range n) fun k _ ↦ hterm_le k)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    refine hsum.trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hrhs_zero : Tendsto
      (fun n : ℕ ↦ (μ.real Set.univ) ^ 2 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |b k - b₀|) +
        b₀ * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |a k - a₀|))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((hS.tendsto_cesaro_abs_sub hB₁ hB₂).const_mul ((μ.real Set.univ) ^ 2)).add
        ((hT.tendsto_cesaro_abs_sub hA₁ hA₂).const_mul b₀)
  exact squeeze_zero
    (fun n : ℕ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    hces_le hrhs_zero

end Products

section SquareCharacterization

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]

/-- **Cartesian-square characterization of weak mixing.** A measure-preserving transformation `T`
of a finite measure space `(X, μ)` is weakly mixing if and only if `Prod.map T T` is ergodic with
respect to `μ.prod μ`. -/
theorem MeasurePreserving.isWeaklyMixing_iff_ergodic_prod_self
    (hT : MeasurePreserving T μ μ) :
    IsWeaklyMixing T μ ↔ Ergodic (Prod.map T T) (μ.prod μ) := by
  refine ⟨fun h ↦ (h.prod h).ergodic,
    fun hTT ↦ isWeaklyMixing_iff_of_isFiniteMeasure.mpr ⟨hT, fun A B hA hB ↦ ?_⟩⟩
  by_cases hμ : μ = 0
  · subst hμ
    simp only [measureReal_zero_apply, mul_zero, sub_self, abs_zero, Finset.sum_const_zero]
    exact tendsto_const_nhds
  have hμ_univ : μ Set.univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp hμ
  have hT_erg : Ergodic T μ := by
    refine Ergodic.of_preimage_eq hT fun E hE hinv ↦ ?_
    have hrect_meas : MeasurableSet (E ×ˢ (Set.univ : Set X)) := hE.prod MeasurableSet.univ
    have hrect_inv : (Prod.map T T) ⁻¹' (E ×ˢ (Set.univ : Set X)) = E ×ˢ Set.univ := by
      ext ⟨x, y⟩
      simp only [mem_preimage, Prod.map_apply, mem_prod, mem_univ, and_true]
      exact Eq.to_iff (congrArg (x ∈ ·) hinv)
    have hrect_compl : (E ×ˢ (Set.univ : Set X))ᶜ = Eᶜ ×ˢ Set.univ := by ext ⟨x, y⟩; simp [mem_prod]
    rcases hTT.measure_self_or_compl_eq_zero hrect_meas.nullMeasurableSet
        (by rw [hrect_inv]) with h0 | hc0
    · rw [Measure.prod_prod, mul_eq_zero] at h0
      exact eventuallyEmptyOrUniv_iff.mpr
        (Or.inr (ae_iff.mpr (by simpa using h0.resolve_right hμ_univ)))
    · rw [hrect_compl, Measure.prod_prod, mul_eq_zero] at hc0
      exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (ae_iff.mpr (hc0.resolve_right hμ_univ)))
  let u : ℕ → ℝ := fun k ↦ μ.real (T^[k] ⁻¹' A ∩ B) * μ.real Set.univ
  let L : ℝ := μ.real A * μ.real B
  have hces1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, u k) atTop (𝓝 L) :=
    (hT.ergodic_iff_tendsto_cesaro_measureReal_inter.mp hT_erg) A B hA hB
  have hces2 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (u k) ^ 2)
      atTop (𝓝 (L ^ 2)) := by
    have hprod := (hTT.toMeasurePreserving.ergodic_iff_tendsto_cesaro_measureReal_inter.mp hTT)
      (A ×ˢ A) (B ×ˢ B) (hA.prod hA) (hB.prod hB)
    have hterm (k : ℕ) :
        (μ.prod μ).real ((Prod.map T T)^[k] ⁻¹' (A ×ˢ A) ∩ (B ×ˢ B)) *
            (μ.prod μ).real Set.univ = (u k) ^ 2 := by
      rw [measureReal_prod_preimage_iterate_inter, sq]
    have hlim_eq : (μ.prod μ).real (A ×ˢ A) * (μ.prod μ).real (B ×ˢ B) = L ^ 2 := by
      rw [measureReal_prod_prod, measureReal_prod_prod]; dsimp [L]; ring
    simpa only [hterm, hlim_eq] using hprod
  have hces_sq : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (u k - L) ^ 2)
      atTop (𝓝 0) := by
    have hlin : Tendsto
        (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (u k) ^ 2) -
          2 * L * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, u k) + L ^ 2) atTop (𝓝 0) := by
      have h := (hces2.sub (hces1.const_mul (2 * L))).add_const (L ^ 2)
      rwa [show L ^ 2 - 2 * L * L + L ^ 2 = 0 by ring] at h
    refine hlin.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    have hexp (k : ℕ) : (u k - L) ^ 2 = (u k) ^ 2 - 2 * L * u k + L ^ 2 := by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [mul_add, mul_sub, ← mul_assoc (n : ℝ)⁻¹ (n : ℝ) (L ^ 2), inv_mul_cancel₀ hn0, one_mul]
    ring
  have hcs (n : ℕ) :
      ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |u k - L|) ^ 2 ≤
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (u k - L) ^ 2 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hsum_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun k ↦ |u k - L|) fun _ ↦ 1
      simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at hsum_cs
      calc
        ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |u k - L|) ^ 2
            ≤ (n : ℝ)⁻¹ ^ 2 * ((∑ k ∈ Finset.range n, (u k - L) ^ 2) * n) := by
              rw [mul_pow]; exact mul_le_mul_of_nonneg_left hsum_cs (sq_nonneg _)
        _ = ((n : ℝ)⁻¹ * n) * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (u k - L) ^ 2) := by ring
        _ = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (u k - L) ^ 2 := by
              rw [inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hsqrt_zero : Tendsto
      (fun n : ℕ ↦ Real.sqrt ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (u k - L) ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hces_sq
  refine squeeze_zero
    (fun n : ℕ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    (fun n : ℕ ↦ ?_) hsqrt_zero
  have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |u k - L| :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  exact (Real.sqrt_sq hnn).symm.trans_le (Real.sqrt_le_sqrt (hcs n))

/-- A measure-preserving transformation `T` of a finite measure space `(X, μ)` is weakly mixing if
and only if `Prod.map T T` is weakly mixing with respect to `μ.prod μ`. -/
theorem MeasurePreserving.isWeaklyMixing_iff_isWeaklyMixing_prod_self
    (hT : MeasurePreserving T μ μ) :
    IsWeaklyMixing T μ ↔ IsWeaklyMixing (Prod.map T T) (μ.prod μ) :=
  ⟨fun h ↦ h.prod h, fun h ↦ hT.isWeaklyMixing_iff_ergodic_prod_self.mpr h.ergodic⟩

/-- **Diagonal-square characterization of weak mixing (`List.TFAE` form).** For a
measure-preserving transformation `T` of a finite measure space `(X, μ)`, the following are
equivalent:
1. `IsWeaklyMixing T μ`;
2. `IsWeaklyMixing (Prod.map T T) (μ.prod μ)`;
3. `Ergodic (Prod.map T T) (μ.prod μ)`. -/
theorem MeasurePreserving.isWeaklyMixing_prod_self_tfae (hT : MeasurePreserving T μ μ) :
    List.TFAE
      [IsWeaklyMixing T μ,
       IsWeaklyMixing (Prod.map T T) (μ.prod μ),
       Ergodic (Prod.map T T) (μ.prod μ)] := by
  tfae_have 1 → 2 := fun h ↦ h.prod h
  tfae_have 2 → 3 := IsWeaklyMixing.ergodic
  tfae_have 3 → 1 := hT.isWeaklyMixing_iff_ergodic_prod_self.mpr
  tfae_finish

end SquareCharacterization

end MeasureTheory

/-! ### 2. Bernoulli shifts and nontrivial separation of ergodicity from weak mixing -/

namespace MeasureTheory.Measure

section BernoulliShift

variable {α : Type*} [MeasurableSpace α]

/-- A shift-preserving probability law on one-sided paths `ℕ → α` with independent coordinates is
strongly mixing for `TauCeti.Probability.shift α`. -/
theorem isStronglyMixing_shift_of_iIndepFun (m : Measure (ℕ → α)) [IsProbabilityMeasure m]
    (hindep : iIndepFun (fun n (x : ℕ → α) ↦ x n) m)
    (hmp : MeasurePreserving (TauCeti.Probability.shift α) m m) :
    IsStronglyMixing (TauCeti.Probability.shift α) m := by
  refine IsStronglyMixing.of_generateFrom_isSetSemiring hmp
    (isSetSemiring_measurableCylinders (α := fun _ : ℕ ↦ α))
    ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.mpr (univ_mem_measurableCylinders _), by simp⟩
    generateFrom_measurableCylinders.symm ?_
  intro A B hA hB
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders A).mp hA
  obtain ⟨J, U, hU, rfl⟩ := (mem_measurableCylinders B).mp hB
  refine tendsto_atTop_of_eventually_const (i₀ := J.sup id + 1) fun n hn ↦ ?_
  let Z : ℕ → (ℕ → α) → α := fun k x ↦ x k
  have hdisj : Disjoint (↑(I.image (· + n)) : Set ℕ) (↑J : Set ℕ) := by
    rw [Set.disjoint_left]
    intro k hk hj
    rw [Finset.mem_coe, Finset.mem_image] at hk
    obtain ⟨i, _, rfl⟩ := hk
    have hj_le : i + n ≤ J.sup id := Finset.le_sup (f := id) (Finset.mem_coe.mp hj)
    omega
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint
    hindep (fun k ↦ measurable_pi_apply k) hdisj
  have hB_meas : MeasurableSet[TauCeti.Probability.blockSigma Z ↑J] (cylinder J U) := by
    rw [TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict]
    exact ⟨U, hU, rfl⟩
  have hA_meas : MeasurableSet[TauCeti.Probability.blockSigma Z ↑(I.image (· + n))]
      ((TauCeti.Probability.shift α)^[n] ⁻¹' cylinder I S) := by
    have hmap : Measurable[TauCeti.Probability.blockSigma Z ↑(I.image (· + n))]
        (fun x : ℕ → α ↦ fun i : I ↦ Z (i.val + n) x) :=
      @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma Z ↑(I.image (· + n))) _ _
        fun i ↦ TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem (· + n) i.property))
    have hpre : (TauCeti.Probability.shift α)^[n] ⁻¹' cylinder I S =
        (fun x : ℕ → α ↦ fun i : I ↦ Z (i.val + n) x) ⁻¹' S := by
      ext x
      simp [cylinder, Finset.restrict_def, Z, TauCeti.Probability.shift_iterate_apply]
    rw [hpre]
    exact hmap hS
  have hinter_eq : m ((TauCeti.Probability.shift α)^[n] ⁻¹' cylinder I S ∩ cylinder J U) =
      m (cylinder I S) * m (cylinder J U) := by
    rw [(Indep_iff _ _ m).mp hind _ _ hA_meas hB_meas,
      (hmp.iterate n).measure_preimage hS.cylinder.nullMeasurableSet]
  rw [probReal_univ, mul_one]
  simp only [Measure.real, hinter_eq, ENNReal.toReal_mul]

/-- **Every one-sided Bernoulli shift is strongly mixing.** For any probability measure `μ` on a
measurable space `α`, the one-sided shift `TauCeti.Probability.shift α` on `ℕ → α` is strongly
mixing with respect to the product probability measure `Measure.infinitePi (ι := ℕ) fun _ ↦ μ`. -/
theorem isStronglyMixing_shift_infinitePi_const (μ : Measure α) [IsProbabilityMeasure μ] :
    IsStronglyMixing (TauCeti.Probability.shift α) (Measure.infinitePi (ι := ℕ) fun _ ↦ μ) := by
  have hshift : TauCeti.Probability.shift α = fun x n ↦ x (n + 1) := by
    funext x n; exact TauCeti.Probability.shift_apply x n
  have hmp : MeasurePreserving (TauCeti.Probability.shift α)
      (Measure.infinitePi (ι := ℕ) fun _ ↦ μ) (Measure.infinitePi (ι := ℕ) fun _ ↦ μ) := by
    refine ⟨TauCeti.Probability.measurable_shift, ?_⟩
    rw [hshift]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ μ) (add_left_injective 1)
  exact isStronglyMixing_shift_of_iIndepFun (Measure.infinitePi (ι := ℕ) fun _ ↦ μ)
    (iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id) hmp

/-- Every one-sided Bernoulli shift is weakly mixing with respect to its product probability
measure. -/
theorem isWeaklyMixing_shift_infinitePi_const (μ : Measure α) [IsProbabilityMeasure μ] :
    IsWeaklyMixing (TauCeti.Probability.shift α) (Measure.infinitePi (ι := ℕ) fun _ ↦ μ) :=
  (isStronglyMixing_shift_infinitePi_const μ).isWeaklyMixing

end BernoulliShift

end MeasureTheory.Measure

namespace MeasureTheory

section SeparationWitnesses

/-- Boolean negation `Bool.not` on `Bool` is *not* weakly mixing with respect to the uniform
probability measure `uniformBoolMeasure`. -/
theorem not_isWeaklyMixing_not_uniformBoolMeasure :
    ¬ IsWeaklyMixing Bool.not uniformBoolMeasure := by
  intro hwm
  have hces := hwm.tendsto_cesaro_abs_sub
    (measurableSet_singleton true) (measurableSet_singleton true)
  have hterm (k : ℕ) :
      |uniformBoolMeasure.real (Bool.not^[k] ⁻¹' {true} ∩ {true}) *
          uniformBoolMeasure.real Set.univ -
        uniformBoolMeasure.real {true} * uniformBoolMeasure.real {true}| = 1 / 4 := by
    rw [probReal_univ, mul_one, measureReal_uniformBoolMeasure_singleton]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hiter : Bool.not^[2 * m] = id := by
        induction m with
        | zero => rfl
        | succ m ihm => rw [Nat.mul_succ, iterate_add, ihm]; ext b; cases b <;> rfl
      rw [hiter, preimage_id, inter_self, measureReal_uniformBoolMeasure_singleton]; norm_num
    · have hiter : Bool.not^[2 * m + 1] = Bool.not := by
        induction m with
        | zero => rfl
        | succ m ihm =>
            rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, iterate_add, ihm]
            ext b; cases b <;> rfl
      have hempty : Bool.not ⁻¹' ({true} : Set Bool) ∩ {true} = ∅ := by ext b; cases b <;> simp
      rw [hiter, hempty, measureReal_empty]; norm_num
  have hev : (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      |uniformBoolMeasure.real (Bool.not^[k] ⁻¹' {true} ∩ {true}) *
          uniformBoolMeasure.real Set.univ -
        uniformBoolMeasure.real {true} * uniformBoolMeasure.real {true}|) =ᶠ[atTop]
      fun _ ↦ (1 / 4 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hn0, one_mul]
  have hquarter : (1 / 4 : ℝ) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (hces.congr' hev)
  norm_num at hquarter

/-- Boolean negation `Bool.not` on `Bool` is *not* strongly mixing with respect to the uniform
probability measure `uniformBoolMeasure`. -/
theorem not_isStronglyMixing_not_uniformBoolMeasure :
    ¬ IsStronglyMixing Bool.not uniformBoolMeasure :=
  fun hsm ↦ not_isWeaklyMixing_not_uniformBoolMeasure hsm.isWeaklyMixing

/-- **Nontrivial witness for strong mixing.** On the nontrivial space `ℕ → Bool`, there exist a
non-degenerate probability measure `μ` (admitting a measurable event `A` with `μ A ≠ 0` and
`μ Aᶜ ≠ 0`) and a strongly mixing transformation `T` (namely, the one-sided Bernoulli shift over
`uniformBoolMeasure`). -/
theorem exists_nontrivial_isStronglyMixing :
    ∃ (μ : Measure (ℕ → Bool)) (T : (ℕ → Bool) → (ℕ → Bool)),
      IsProbabilityMeasure μ ∧
        (∃ A : Set (ℕ → Bool), MeasurableSet A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0) ∧
        IsStronglyMixing T μ := by
  let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ uniformBoolMeasure
  refine ⟨P, TauCeti.Probability.shift Bool, inferInstance, ?_,
    Measure.isStronglyMixing_shift_infinitePi_const uniformBoolMeasure⟩
  let A : Set (ℕ → Bool) := (fun x : ℕ → Bool ↦ x 0) ⁻¹' {true}
  have hA_meas : MeasurableSet A := measurable_pi_apply 0 (measurableSet_singleton true)
  have hPA : P A = (2 : ℝ≥0∞)⁻¹ := by
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true),
      Measure.infinitePi_map_eval, uniformBoolMeasure_singleton]
  have hPAc : P Aᶜ = (2 : ℝ≥0∞)⁻¹ := by
    have hcompl : Aᶜ = (fun x : ℕ → Bool ↦ x 0) ⁻¹' {false} := by
      ext x; dsimp [A]; cases x 0 <;> simp
    rw [hcompl, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton false),
      Measure.infinitePi_map_eval, uniformBoolMeasure_singleton]
  exact ⟨A, hA_meas, by rw [hPA]; norm_num, by rw [hPAc]; norm_num⟩

/-- **Nontrivial separation of ergodicity from weak and strong mixing.** On the nontrivial space
`Bool`, the uniform probability measure `uniformBoolMeasure` and the involution `Bool.not` form a
non-degenerate probability-preserving dynamical system that is ergodic yet neither weakly mixing
nor strongly mixing. -/
theorem exists_nontrivial_ergodic_and_not_isWeaklyMixing :
    ∃ (μ : Measure Bool) (T : Bool → Bool),
      IsProbabilityMeasure μ ∧
        (∃ A : Set Bool, MeasurableSet A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0) ∧
        Ergodic T μ ∧ ¬ IsWeaklyMixing T μ ∧ ¬ IsStronglyMixing T μ := by
  refine ⟨uniformBoolMeasure, Bool.not, inferInstance, ?_,
    ergodic_not_uniformBoolMeasure,
    not_isWeaklyMixing_not_uniformBoolMeasure,
    not_isStronglyMixing_not_uniformBoolMeasure⟩
  refine ⟨{true}, measurableSet_singleton true, ?_, ?_⟩
  · rw [uniformBoolMeasure_singleton]; norm_num
  · have hcompl : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
    rw [hcompl, uniformBoolMeasure_singleton]; norm_num

end SeparationWitnesses

end MeasureTheory
