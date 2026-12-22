module

public import PaperLib.Combinatorics.HypergraphRegularity.InducedRemoval.LoebRosenblatt
import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Countable Lower Generators and Symmetric Cantor Coding on Loeb Spaces

This module provides two foundational tools for building symmetric factor representations on
ultraproduct Loeb spaces `UltraTuple N U j`:

1. `exists_countable_lower_generators`: any countable family of `lowerSigma hN U (j' + 1)`-
   measurable sets is measurable in `⨆ i, comap (reindex i.succAbove) (generateFrom (range T))`
   for a single countable family `T` of Loeb-measurable sets on `UltraTuple N U j'`.
2. `exists_symmetric_coding`: any countable family `S` of Loeb-measurable sets on
   `UltraTuple N U j` (`j ≥ 1`) is captured up to null sets by a single symmetric uniform random
   variable `ξ` independent of `lowerSigma hN U j` together with a countable family `A` of
   `lowerSigma hN U j`-measurable sets, via orientation breaking with an atomless `1`-coordinate
   and base-4 `{0, 2}` Cantor coding.
-/

open Filter MeasureTheory Topology Finset

namespace TauCeti.UniformHypergraph.InducedRemoval

open TauCeti.UniformHypergraph

public section LoebCoding

variable {N : ℕ → ℕ} {U : Ultrafilter ℕ}

/-! ### Countable generator extraction and `σ`-algebra a.e.-transfer -/

/-- If every generator in `C` agrees almost everywhere with an `M`-measurable set, then every set
measurable in `MeasurableSpace.generateFrom C` agrees almost everywhere with an `M`-measurable
set. -/
lemma exists_ae_eq_of_generateFrom_ae_eq {α : Type*} {m₀ M : MeasurableSpace α}
    (μ : Measure[m₀] α) {C : Set (Set α)}
    (hC : ∀ s ∈ C, ∃ B, MeasurableSet[M] B ∧ μ (symmDiff s B) = 0)
    {E : Set α} (hE : MeasurableSet[MeasurableSpace.generateFrom C] E) :
    ∃ B, MeasurableSet[M] B ∧ μ (symmDiff E B) = 0 := by
  induction hE with
  | basic u hu => exact hC u hu
  | empty => exact ⟨∅, MeasurableSet.empty, by simp⟩
  | compl s _ ih =>
    rcases ih with ⟨B, hB, h0⟩
    refine ⟨Bᶜ, hB.compl, ?_⟩
    have hsd : symmDiff sᶜ Bᶜ = symmDiff s B := by
      ext x; simp only [Set.mem_symmDiff, Set.mem_compl_iff]; tauto
    rw [hsd]; exact h0
  | iUnion f _ ih =>
    choose B hB h0 using ih
    refine ⟨⋃ n, B n, MeasurableSet.iUnion hB, ?_⟩
    have hsub : symmDiff (⋃ n, f n) (⋃ n, B n) ⊆ ⋃ n, symmDiff (f n) (B n) := by
      intro x hx
      simp only [Set.mem_symmDiff, Set.mem_iUnion, not_exists] at hx ⊢
      rcases hx with ⟨⟨n, hfn⟩, hnot⟩ | ⟨⟨n, hBn⟩, hnot⟩
      · exact ⟨n, Or.inl ⟨hfn, hnot n⟩⟩
      · exact ⟨n, Or.inr ⟨hBn, hnot n⟩⟩
    exact measure_mono_null hsub (measure_iUnion_null h0)

private lemma lowerSigma_le_iSup_succAbove (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    (j' : ℕ) :
    lowerSigma hN U (j' + 1) ≤
      ⨆ i : Fin (j' + 1),
        MeasurableSpace.comap (UltraTuple.reindex i.succAbove) (loebMeasurableSpace hN U j') := by
  classical
  refine iSup₂_le fun S hS ↦ ?_
  have hne : ∃ i : Fin (j' + 1), i ∉ S := by
    by_contra hall; push Not at hall
    have : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [this, Finset.card_univ, Fintype.card_fin] at hS
    exact lt_irrefl _ hS
  rcases hne with ⟨i, hiS⟩
  have hmem : ∀ a : Fin #S, ∃ b : Fin j', i.succAbove b = S.orderEmbOfFin rfl a := fun a ↦ by
    have hne_i : S.orderEmbOfFin rfl a ≠ i := fun h ↦ hiS (h ▸ S.orderEmbOfFin_mem rfl a)
    exact Fin.exists_succAbove_eq hne_i
  choose ψ hψ using hmem
  have hψ_inj : Function.Injective ψ := fun a₁ a₂ h ↦
    (S.orderEmbOfFin rfl).injective (by rw [← hψ a₁, ← hψ a₂, h])
  have hcomp : UltraTuple.reindex (N := N) (U := U) (S.orderEmbOfFin rfl) =
      UltraTuple.reindex ψ ∘ UltraTuple.reindex i.succAbove := by
    funext x; ext a; simp [hψ]
  have hmp : MeasurableSpace.comap (UltraTuple.reindex (N := N) (U := U) ψ)
      (loebMeasurableSpace hN U #S) ≤ loebMeasurableSpace hN U j' := by
    let _ : MeasurableSpace (UltraTuple N U #S) := loebMeasurableSpace hN U #S
    let _ : MeasurableSpace (UltraTuple N U j') := loebMeasurableSpace hN U j'
    exact (measurePreserving_reindex hN hU hψ_inj).measurable.comap_le
  refine le_trans ?_ (le_iSup (fun k : Fin (j' + 1) ↦
    MeasurableSpace.comap (UltraTuple.reindex k.succAbove) (loebMeasurableSpace hN U j')) i)
  have hface : faceSigma hN U (j' + 1) S =
      MeasurableSpace.comap (UltraTuple.reindex i.succAbove)
        (MeasurableSpace.comap (UltraTuple.reindex ψ) (loebMeasurableSpace hN U #S)) := by
    change MeasurableSpace.comap (UltraTuple.reindex (S.orderEmbOfFin rfl)) _ = _
    rw [hcomp, MeasurableSpace.comap_comp]
  rw [hface]
  exact MeasurableSpace.comap_mono hmp

/-- Any countable sequence of `lowerSigma hN U (j' + 1)`-measurable sets is measurable in the
supremum of codimension-1 pullbacks of a single countable family `T` of Loeb-measurable sets on
`UltraTuple N U j'`. -/
lemma exists_countable_lower_generators (hN : ∀ n, 0 < N n)
    (hU : (U : Filter ℕ) ≤ atTop) {j' : ℕ}
    (A : ℕ → Set (UltraTuple N U (j' + 1)))
    (hA : ∀ k, MeasurableSet[lowerSigma hN U (j' + 1)] (A k)) :
    ∃ T : ℕ → Set (UltraTuple N U j'),
      (∀ n, MeasurableSet[loebMeasurableSpace hN U j'] (T n)) ∧
      (∀ k, MeasurableSet[⨆ i : Fin (j' + 1),
        MeasurableSpace.comap (UltraTuple.reindex i.succAbove)
          (MeasurableSpace.generateFrom (Set.range T))] (A k)) := by
  classical
  let C : Set (Set (UltraTuple N U (j' + 1))) :=
    ⋃ i : Fin (j' + 1),
      (fun s : Set (UltraTuple N U j') ↦ UltraTuple.reindex i.succAbove ⁻¹' s) ''
        {s | MeasurableSet[loebMeasurableSpace hN U j'] s}
  have hle : (⨆ i : Fin (j' + 1),
      MeasurableSpace.comap (UltraTuple.reindex i.succAbove) (loebMeasurableSpace hN U j')) ≤
      MeasurableSpace.generateFrom C := by
    refine iSup_le fun i s hs ↦ ?_
    rcases hs with ⟨t, ht, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      (Set.mem_iUnion.mpr ⟨i, ⟨t, ht, rfl⟩⟩)
  have hAC : ∀ k, MeasurableSet[MeasurableSpace.generateFrom C] (A k) := fun k ↦
    hle _ (lowerSigma_le_iSup_succAbove hN hU j' _ (hA k))
  choose F hFC hFc hFA using fun k ↦ MeasurableSet.exists_countable_subset_generateFrom (hAC k)
  let Uset : Set (Set (UltraTuple N U (j' + 1))) := ⋃ k, F k
  have hU_sub : Uset ⊆ C := Set.iUnion_subset hFC
  have hU_cnt : Uset.Countable := Set.countable_iUnion hFc
  have hex_rep : ∀ u ∈ Uset, ∃ (i : Fin (j' + 1)) (s : Set (UltraTuple N U j')),
      MeasurableSet[loebMeasurableSpace hN U j'] s ∧
        UltraTuple.reindex i.succAbove ⁻¹' s = u := by
    intro u hu
    rcases Set.mem_iUnion.mp (hU_sub hu) with ⟨i, s, hs, rfl⟩
    exact ⟨i, s, hs, rfl⟩
  let Sset : Set (Set (UltraTuple N U j')) :=
    {s | MeasurableSet[loebMeasurableSpace hN U j'] s ∧
      ∃ u : Uset, s = (hex_rep u.val u.property).choose_spec.choose}
  have hS_cnt : Sset.Countable := by
    let g : Uset → Set (UltraTuple N U j') := fun u ↦ (hex_rep u.val u.property).choose_spec.choose
    have hsub : Sset ⊆ Set.range g := by
      rintro s ⟨_, u, rfl⟩; exact ⟨u, rfl⟩
    let _ : Countable Uset := hU_cnt.to_subtype
    exact (Set.countable_range g).mono hsub
  have hS_sub : Sset ⊆ {s | MeasurableSet[loebMeasurableSpace hN U j'] s} := fun _ hs ↦ hs.1
  by_cases hne : Sset.Nonempty
  · obtain ⟨T, hTrange⟩ := hS_cnt.exists_eq_range hne
    refine ⟨T, fun n ↦ hS_sub (hTrange ▸ Set.mem_range_self n), fun k ↦ ?_⟩
    have hFk_le : MeasurableSpace.generateFrom (F k) ≤
        ⨆ i : Fin (j' + 1), MeasurableSpace.comap (UltraTuple.reindex i.succAbove)
          (MeasurableSpace.generateFrom (Set.range T)) := by
      refine MeasurableSpace.generateFrom_le fun u hu ↦ ?_
      have huU : u ∈ Uset := Set.mem_iUnion.mpr ⟨k, hu⟩
      let i := (hex_rep u huU).choose
      let s := (hex_rep u huU).choose_spec.choose
      have hs_meas : MeasurableSet[loebMeasurableSpace hN U j'] s :=
        (hex_rep u huU).choose_spec.choose_spec.1
      have hs_eq : UltraTuple.reindex i.succAbove ⁻¹' s = u :=
        (hex_rep u huU).choose_spec.choose_spec.2
      have hs_in_T : s ∈ Set.range T := hTrange ▸ ⟨hs_meas, ⟨u, huU⟩, rfl⟩
      refine le_iSup (fun j : Fin (j' + 1) ↦
        MeasurableSpace.comap (UltraTuple.reindex j.succAbove)
          (MeasurableSpace.generateFrom (Set.range T))) i _ ?_
      exact ⟨s, MeasurableSpace.measurableSet_generateFrom hs_in_T, hs_eq⟩
    exact hFk_le _ (hFA k)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨fun _ ↦ ∅, fun _ ↦ @MeasurableSet.empty _ (loebMeasurableSpace hN U j'),
      fun k ↦ ?_⟩
    have hFk_empty : F k = ∅ := by
      by_contra hFk_ne
      rcases Set.ne_empty_iff_nonempty.mp hFk_ne with ⟨u, hu⟩
      have huU : u ∈ Uset := Set.mem_iUnion.mpr ⟨k, hu⟩
      have : (hex_rep u huU).choose_spec.choose ∈ Sset :=
        ⟨(hex_rep u huU).choose_spec.choose_spec.1, ⟨u, huU⟩, rfl⟩
      rw [hne] at this
      exact this
    have hFA' := hFA k
    rw [hFk_empty] at hFA'
    exact (MeasurableSpace.generateFrom_le fun _ hu ↦ False.elim hu) _ hFA'

/-! ### Orientation-breaking and base-4 `{0, 2}` Cantor coding -/

private lemma exists_atomless_coord1 (hN : ∀ n, 0 < N n) (hN_fast : ∀ n, 8 ^ n ≤ N n)
    (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ ι₁ : UltraTuple N U 1 → ℝ,
      Measurable[loebMeasurableSpace hN U 1] ι₁ ∧
      (∀ x, 0 ≤ ι₁ x ∧ ι₁ x ≤ 1) ∧
      (∀ c : ℝ, loebMeasure hN hU 1 {x | ι₁ x = c} = 0) := by
  let _ : MeasurableSpace (UltraTuple N U 1) := loebMeasurableSpace hN U 1
  obtain ⟨ι₁, hmeas, hbounds, _, hindep⟩ :=
    exists_indep_uniform_sets hN hN_fast hU (le_refl 1) (fun _ ↦ ∅)
      (fun _ ↦ MeasurableSet.empty)
  refine ⟨ι₁, hmeas, hbounds, fun c ↦ ?_⟩
  by_cases hc0 : c < 0
  · have hEq : {x : UltraTuple N U 1 | ι₁ x = c} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; linarith [(hbounds x).1]
    rw [hEq, measure_empty]
  · push Not at hc0
    by_cases hc1 : 1 < c
    · have hEq : {x : UltraTuple N U 1 | ι₁ x = c} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h; linarith [(hbounds x).2]
      rw [hEq, measure_empty]
    · push Not at hc1
      have ⟨hle, hlt⟩ := hindep Set.univ MeasurableSet.univ c hc0 hc1
      rw [Set.univ_inter, loebMeasure_univ hN hU, mul_one] at hle hlt
      have hdiff : {x : UltraTuple N U 1 | ι₁ x = c} =
          {x | ι₁ x ≤ c} \ {x | ι₁ x < c} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
        exact ⟨fun h ↦ ⟨h.le, h.ge⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩
      have hsub : {x : UltraTuple N U 1 | ι₁ x < c} ⊆ {x | ι₁ x ≤ c} :=
        fun _ (h : ι₁ _ < c) ↦ le_of_lt h
      rw [hdiff, measure_sdiff hsub (measurableSet_lt hmeas measurable_const).nullMeasurableSet
        (loebMeasure_ne_top hN hU _), hle, hlt, tsub_self]

private lemma tsum_two_div_four_pow :
    ∑' m : ℕ, (2 : ℝ) / (4 : ℝ) ^ (m + 1) = 2 / 3 := by
  have h1 : (fun m : ℕ ↦ (2 : ℝ) / (4 : ℝ) ^ (m + 1)) =
      fun m : ℕ ↦ ((1 : ℝ) / 2) * ((1 : ℝ) / 4) ^ m := by
    funext m; rw [pow_succ, one_div_pow]; ring
  rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

private lemma summable_two_div_four_pow :
    Summable (fun n : ℕ ↦ (2 : ℝ) / (4 : ℝ) ^ (n + 1)) := by
  have h1 : (fun n : ℕ ↦ (2 : ℝ) / (4 : ℝ) ^ (n + 1)) =
      fun n : ℕ ↦ ((1 : ℝ) / 2) * ((1 : ℝ) / 4) ^ n := by
    funext n; rw [pow_succ, one_div_pow]; ring
  rw [h1]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

private lemma summable_cantor_bits {α : Type*} (S' : ℕ → Set α) (y : α) :
    Summable (fun n : ℕ ↦ (S' n).indicator (fun _ ↦ (2 : ℝ) / (4 : ℝ) ^ (n + 1)) y) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) summable_two_div_four_pow
  · by_cases hy : y ∈ S' n
    · rw [Set.indicator_of_mem hy]; positivity
    · rw [Set.indicator_of_notMem hy]
  · by_cases hy : y ∈ S' n
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]; positivity

private lemma cantor_bit_decode {α : Type*} (S' : ℕ → Set α) (y : α) (n : ℕ) :
    (∑' k : ℕ, (S' k).indicator (fun _ ↦ (2 : ℝ) / (4 : ℝ) ^ (k + 1)) y) ∈
      (⋃ m ∈ Finset.range (4 ^ n),
        Set.Ico (((4 * m + 2 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1))
          (((4 * m + 3 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1))) ↔ y ∈ S' n := by
  classical
  let term : ℕ → ℝ := fun k ↦ (S' k).indicator (fun _ ↦ (2 : ℝ) / (4 : ℝ) ^ (k + 1)) y
  have hsum : Summable term := summable_cantor_bits S' y
  have hsplit := (hsum.sum_add_tsum_nat_add (n + 1)).symm
  rw [Finset.sum_range_succ] at hsplit
  let prefNat : ℕ := ∑ k ∈ Finset.range n, (if y ∈ S' k then 2 else 0) * 4 ^ (n - 1 - k)
  have hpref_lt : prefNat < 4 ^ n := by
    have hle : prefNat ≤ ∑ k ∈ Finset.range n, 2 * 4 ^ (n - 1 - k) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      split_ifs <;> omega
    have hgeom : ∀ m : ℕ, 3 * (∑ k ∈ Finset.range m, 4 ^ (m - 1 - k)) + 1 = 4 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ]
        have hsimp : ∑ k ∈ Finset.range d, 4 ^ (d - k) =
            4 * ∑ k ∈ Finset.range d, 4 ^ (d - 1 - k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk' : k < d := Finset.mem_range.mp hk
          have : d - k = (d - 1 - k) + 1 := by omega
          rw [this, pow_succ']
        simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero]
        rw [hsimp, pow_succ']
        omega
    have hgeom_n := hgeom n
    have hmul : ∑ k ∈ Finset.range n, 2 * 4 ^ (n - 1 - k) =
        2 * ∑ k ∈ Finset.range n, 4 ^ (n - 1 - k) := (Finset.mul_sum _ _ _).symm
    omega
  have hpref_real :
      (∑ k ∈ Finset.range n, term k) = (4 * (prefNat : ℝ)) / (4 : ℝ) ^ (n + 1) := by
    have hpow : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    rw [eq_div_iff hpow, Finset.sum_mul]
    simp only [prefNat, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < n := Finset.mem_range.mp hk
    dsimp only [term]
    by_cases hy : y ∈ S' k
    · rw [Set.indicator_of_mem hy]
      simp only [hy, ↓reduceIte, Nat.cast_ofNat]
      have hexp :
          (4 : ℝ) ^ (n + 1) = (4 : ℝ) ^ (k + 1) * (4 : ℝ) * (4 : ℝ) ^ (n - 1 - k) := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      rw [hexp, div_mul_eq_mul_div]
      have hne : (4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      field_simp [hne]
    · rw [Set.indicator_of_notMem hy]
      simp only [hy, ↓reduceIte, Nat.cast_zero, zero_mul, mul_zero]
  have htail_nonneg : 0 ≤ ∑' m : ℕ, term (m + (n + 1)) := by
    refine tsum_nonneg fun m ↦ ?_
    dsimp only [term]
    by_cases hy : y ∈ S' (m + (n + 1))
    · rw [Set.indicator_of_mem hy]; positivity
    · rw [Set.indicator_of_notMem hy]
  have htail_lt : (∑' m : ℕ, term (m + (n + 1))) < (1 : ℝ) / (4 : ℝ) ^ (n + 1) := by
    have hdom : Summable (fun m : ℕ ↦ ((1 : ℝ) / (4 : ℝ) ^ (n + 1)) *
        ((2 : ℝ) / (4 : ℝ) ^ (m + 1))) :=
      summable_two_div_four_pow.mul_left _
    have hle : (∑' m : ℕ, term (m + (n + 1))) ≤
        ∑' m : ℕ, ((1 : ℝ) / (4 : ℝ) ^ (n + 1)) * ((2 : ℝ) / (4 : ℝ) ^ (m + 1)) := by
      refine Summable.tsum_le_tsum (fun m ↦ ?_) (hsum.comp_injective (add_left_injective (n + 1)))
        hdom
      dsimp only [term]
      by_cases hy : y ∈ S' (m + (n + 1))
      · rw [Set.indicator_of_mem hy]
        have hexp : (4 : ℝ) ^ (m + (n + 1) + 1) = (4 : ℝ) ^ (n + 1) * (4 : ℝ) ^ (m + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hexp]
        have h1 : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
        have h2 : (4 : ℝ) ^ (m + 1) ≠ 0 := by positivity
        field_simp [h1, h2]
        exact le_rfl
      · rw [Set.indicator_of_notMem hy]; positivity
    rw [tsum_mul_left, tsum_two_div_four_pow] at hle
    have hpos : (0 : ℝ) < (1 : ℝ) / (4 : ℝ) ^ (n + 1) := by positivity
    linarith
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ (n + 1) := by positivity
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_Ico]
  constructor
  · rintro ⟨m, hm, hlo, hhi⟩
    by_contra hnot
    have hterm_n : term n = 0 := Set.indicator_of_notMem hnot _
    have hval : ∑' k : ℕ, term k =
        (4 * (prefNat : ℝ)) / (4 : ℝ) ^ (n + 1) + ∑' r : ℕ, term (r + (n + 1)) := by
      rw [hsplit, hpref_real, hterm_n, add_zero]
    rw [hval] at hlo hhi
    have h1 : ((4 * m + 2 : ℕ) : ℝ) < (4 * (prefNat : ℝ) + 1) := by
      have : ((4 * m + 2 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1) <
          (4 * (prefNat : ℝ) + 1) / (4 : ℝ) ^ (n + 1) := by
        rw [add_div]; linarith
      exact (div_lt_div_iff_of_pos_right h4pos).mp this
    have h2 : (4 * (prefNat : ℝ)) < ((4 * m + 3 : ℕ) : ℝ) := by
      have : (4 * (prefNat : ℝ)) / (4 : ℝ) ^ (n + 1) <
          ((4 * m + 3 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1) := by linarith
      exact (div_lt_div_iff_of_pos_right h4pos).mp this
    have h1' : 4 * m + 2 < 4 * prefNat + 1 := by exact_mod_cast h1
    have h2' : 4 * prefNat < 4 * m + 3 := by exact_mod_cast h2
    omega
  · intro hmem
    have hterm_n : term n = (2 : ℝ) / (4 : ℝ) ^ (n + 1) := Set.indicator_of_mem hmem _
    refine ⟨prefNat, hpref_lt, ?_, ?_⟩
    · rw [hsplit, hpref_real, hterm_n]
      have : (((4 * prefNat + 2 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1)) =
          (4 * (prefNat : ℝ)) / (4 : ℝ) ^ (n + 1) + 2 / (4 : ℝ) ^ (n + 1) := by
        push_cast; rw [add_div]
      linarith
    · rw [hsplit, hpref_real, hterm_n]
      have : (((4 * prefNat + 3 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1)) =
          (4 * (prefNat : ℝ)) / (4 : ℝ) ^ (n + 1) + 2 / (4 : ℝ) ^ (n + 1) +
            1 / (4 : ℝ) ^ (n + 1) := by
        push_cast; rw [add_div]; ring
      linarith

private lemma measurable_cantor_bits {α : Type*} {m : MeasurableSpace α}
    (S' : ℕ → Set α) (hS' : ∀ n, MeasurableSet[m] (S' n)) :
    Measurable[m] (fun y : α ↦
      ∑' n : ℕ, (S' n).indicator (fun _ ↦ (2 : ℝ) / (4 : ℝ) ^ (n + 1)) y) := by
  let _ : MeasurableSpace α := m
  refine measurable_of_tendsto_metrizable (f := fun N y ↦
    ∑ n ∈ Finset.range N, (S' n).indicator (fun _ ↦ (2 : ℝ) / (4 : ℝ) ^ (n + 1)) y) ?_ ?_
  · intro N
    exact Finset.measurable_sum _ fun n _ ↦ measurable_const.indicator (hS' n)
  · exact tendsto_pi_nhds.mpr fun y ↦ (summable_cantor_bits S' y).hasSum.tendsto_sum_nat

private lemma cantor_bits_bounds {α : Type*} (S' : ℕ → Set α) (y : α) :
    0 ≤ (∑' n : ℕ, (S' n).indicator (fun _ ↦ (2 : ℝ) / (4 : ℝ) ^ (n + 1)) y) ∧
    (∑' n : ℕ, (S' n).indicator (fun _ ↦ (2 : ℝ) / (4 : ℝ) ^ (n + 1)) y) ≤ 1 := by
  refine ⟨tsum_nonneg fun n ↦ ?_, ?_⟩
  · by_cases hy : y ∈ S' n
    · rw [Set.indicator_of_mem hy]; positivity
    · rw [Set.indicator_of_notMem hy]
  · have hle : (∑' n : ℕ, (S' n).indicator (fun _ ↦ (2 : ℝ) / (4 : ℝ) ^ (n + 1)) y) ≤
        ∑' n : ℕ, (2 : ℝ) / (4 : ℝ) ^ (n + 1) :=
      Summable.tsum_le_tsum (fun n ↦ by
        by_cases hy : y ∈ S' n
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy]; positivity)
        (summable_cantor_bits S' y) summable_two_div_four_pow
    rw [tsum_two_div_four_pow] at hle
    linarith

/-- **Symmetric Coding Lemma**: for any `j ≥ 1`, fast growth `∀ n, 8 ^ n ≤ N n`, and any
countable sequence `S` of Loeb-measurable sets on `UltraTuple N U j`, there exist an everywhere
permutation-invariant uniform `[0, 1]`-valued Loeb-measurable random variable `ξ` independent of
`lowerSigma hN U j` and a countable sequence `A` of `lowerSigma hN U j`-measurable sets such that
every `S k` agrees almost everywhere with a set measurable in
`MeasurableSpace.generateFrom (Set.range A) ⊔ MeasurableSpace.comap ξ inferInstance`. -/
theorem exists_symmetric_coding (hN : ∀ n, 0 < N n) (hN_fast : ∀ n, 8 ^ n ≤ N n)
    (hU : (U : Filter ℕ) ≤ atTop) {j : ℕ} (hj : 1 ≤ j)
    (S : ℕ → Set (UltraTuple N U j))
    (hS : ∀ k, MeasurableSet[loebMeasurableSpace hN U j] (S k)) :
    ∃ (ξ : UltraTuple N U j → ℝ) (A : ℕ → Set (UltraTuple N U j)),
      Measurable[loebMeasurableSpace hN U j] ξ ∧
      (∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) ∧
      (∀ (π : Equiv.Perm (Fin j)) x, ξ (x.reindex π) = ξ x) ∧
      (∀ B, MeasurableSet[lowerSigma hN U j] B → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        loebMeasure hN hU j (B ∩ {x | ξ x ≤ u}) = ENNReal.ofReal u * loebMeasure hN hU j B ∧
        loebMeasure hN hU j (B ∩ {x | ξ x < u}) = ENNReal.ofReal u * loebMeasure hN hU j B) ∧
      (∀ l, MeasurableSet[lowerSigma hN U j] (A l)) ∧
      (∀ k, ∃ B, MeasurableSet[MeasurableSpace.generateFrom (Set.range A) ⊔
          MeasurableSpace.comap ξ inferInstance] B ∧
        loebMeasure hN hU j (symmDiff (S k) B) = 0) := by
  classical
  let _ : MeasurableSpace (UltraTuple N U j) := loebMeasurableSpace hN U j
  let μ := loebMeasure hN hU j
  -- Helper: from a symmetric [0,1] Loeb-measurable Y_sym, get (ξ, Gplus) and approximate
  -- preimages of finite unions of base-4 bit intervals in generateFrom(AG) ⊔ comap ξ.
  have hfactor_bits : ∀ (Y_sym : UltraTuple N U j → ℝ),
      Measurable Y_sym → (∀ x, 0 ≤ Y_sym x ∧ Y_sym x ≤ 1) →
      (∀ (π : Equiv.Perm (Fin j)) x, Y_sym (x.reindex π) = Y_sym x) →
      ∃ (ξ : UltraTuple N U j → ℝ) (AG : ℕ → Set (UltraTuple N U j)),
        Measurable ξ ∧ (∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) ∧
        (∀ (π : Equiv.Perm (Fin j)) x, ξ (x.reindex π) = ξ x) ∧
        (∀ B, MeasurableSet[lowerSigma hN U j] B → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
          μ (B ∩ {x | ξ x ≤ u}) = ENNReal.ofReal u * μ B ∧
          μ (B ∩ {x | ξ x < u}) = ENNReal.ofReal u * μ B) ∧
        (∀ l, MeasurableSet[lowerSigma hN U j] (AG l)) ∧
        (∀ n : ℕ, ∃ B, MeasurableSet[MeasurableSpace.generateFrom (Set.range AG) ⊔
            MeasurableSpace.comap ξ inferInstance] B ∧
          μ (symmDiff (Y_sym ⁻¹' (⋃ m ∈ Finset.range (4 ^ n),
            Set.Ico (((4 * m + 2 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1))
              (((4 * m + 3 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1)))) B) = 0) := by
    intro Y_sym hYm hYb hYs
    obtain ⟨ξ, Gplus, hξm, hξb, hξs, hGpm, _, _, hξind, hrec⟩ :=
      exists_uniform_factor hN hN_fast hU hj hYm hYb hYs
    obtain ⟨eQQ, heQQ⟩ := exists_surjective_nat (ℚ × ℚ)
    let AG : ℕ → Set (UltraTuple N U j) :=
      fun l ↦ {x | Gplus (eQQ l).1 x ≤ ((eQQ l).2 : ℝ)}
    have hAG : ∀ l, MeasurableSet[lowerSigma hN U j] (AG l) := fun l ↦
      measurableSet_le (hGpm (eQQ l).1) measurable_const
    let M := MeasurableSpace.generateFrom (Set.range AG) ⊔ MeasurableSpace.comap ξ inferInstance
    have hG_M : ∀ q : ℚ, Measurable[M] (Gplus q) := fun q ↦ by
      refine measurable_of_Iic fun t ↦ ?_
      have hEq : Gplus q ⁻¹' Set.Iic t =
          ⋂ (r : ℚ) (_ : t ≤ (r : ℝ)), {x | Gplus q x ≤ (r : ℝ)} := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Set.mem_ofPred_eq]
        constructor
        · intro h r hr; exact h.trans hr
        · intro h
          by_contra hlt; push Not at hlt
          obtain ⟨r, htr, hrx⟩ := exists_rat_btwn hlt
          exact not_lt.mpr (h r htr.le) hrx
      rw [hEq]
      refine MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun _ ↦ ?_
      obtain ⟨l, hl⟩ := heQQ (q, r)
      have hmem : {x | Gplus q x ≤ (r : ℝ)} ∈ Set.range AG := ⟨l, by simp [AG, hl]⟩
      exact (le_sup_left : MeasurableSpace.generateFrom (Set.range AG) ≤ M) _
        (MeasurableSpace.measurableSet_generateFrom hmem)
    have hξ_M : Measurable[M] ξ :=
      (measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl
    have hlt_rat : ∀ q : ℚ, ∃ B, MeasurableSet[M] B ∧
        μ (symmDiff {x | Y_sym x < (q : ℝ)} B) = 0 := by
      intro q
      let qseq : ℕ → ℚ := fun k ↦ q - 1 / ((k : ℚ) + 1)
      have hUeq : {x | Y_sym x < (q : ℝ)} = ⋃ k : ℕ, {x | Y_sym x ≤ (qseq k : ℝ)} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro hlt
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / ((q : ℝ) - Y_sym x))
          refine ⟨k, ?_⟩
          have hpos : 0 < (q : ℝ) - Y_sym x := sub_pos.mpr hlt
          have h1 : 1 / ((k : ℝ) + 1) < (q : ℝ) - Y_sym x := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hpos).mp hk
            nlinarith
          have hcast : (qseq k : ℝ) = (q : ℝ) - 1 / ((k : ℝ) + 1) := by
            dsimp only [qseq]; push_cast; rfl
          linarith
        · rintro ⟨k, hle⟩
          have hcast : (qseq k : ℝ) = (q : ℝ) - 1 / ((k : ℝ) + 1) := by
            dsimp only [qseq]; push_cast; rfl
          have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
      refine ⟨⋃ k : ℕ, {x | ξ x ≤ Gplus (qseq k) x},
        MeasurableSet.iUnion fun k ↦ measurableSet_le hξ_M (hG_M (qseq k)), ?_⟩
      rw [hUeq]
      have hsub : symmDiff (⋃ k, {x | Y_sym x ≤ (qseq k : ℝ)})
          (⋃ k, {x | ξ x ≤ Gplus (qseq k) x}) ⊆
          ⋃ k, symmDiff {x | Y_sym x ≤ (qseq k : ℝ)} {x | ξ x ≤ Gplus (qseq k) x} := by
        intro x hx
        simp only [Set.mem_symmDiff, Set.mem_iUnion, not_exists] at hx ⊢
        rcases hx with ⟨⟨k, hk⟩, hn⟩ | ⟨⟨k, hk⟩, hn⟩
        · exact ⟨k, Or.inl ⟨hk, hn k⟩⟩
        · exact ⟨k, Or.inr ⟨hk, hn k⟩⟩
      exact measure_mono_null hsub (measure_iUnion_null fun k ↦ hrec (qseq k))
    refine ⟨ξ, AG, hξm, hξb, hξs, hξind, hAG, fun n ↦ ?_⟩
    have hIco_approx : ∀ m : ℕ, ∃ B, MeasurableSet[M] B ∧
        μ (symmDiff (Y_sym ⁻¹' Set.Ico (((4 * m + 2 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1))
          (((4 * m + 3 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1))) B) = 0 := by
      intro m
      let a : ℚ := ((4 * m + 2 : ℕ) : ℚ) / (4 : ℚ) ^ (n + 1)
      let b : ℚ := ((4 * m + 3 : ℕ) : ℚ) / (4 : ℚ) ^ (n + 1)
      obtain ⟨Ba, hBaM, hBa0⟩ := hlt_rat a
      obtain ⟨Bb, hBbM, hBb0⟩ := hlt_rat b
      have hEq : Y_sym ⁻¹' Set.Ico (((4 * m + 2 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1))
          (((4 * m + 3 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1)) =
          {x | Y_sym x < (b : ℝ)} \ {x | Y_sym x < (a : ℝ)} := by
        ext x
        have haR : (a : ℝ) = ((4 * m + 2 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1) := by
          dsimp only [a]; push_cast; rfl
        have hbR : (b : ℝ) = ((4 * m + 3 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1) := by
          dsimp only [b]; push_cast; rfl
        simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt,
          haR, hbR]
        tauto
      refine ⟨Bb \ Ba, hBbM.diff hBaM, ?_⟩
      rw [hEq]
      have hsub : symmDiff ({x | Y_sym x < (b : ℝ)} \ {x | Y_sym x < (a : ℝ)}) (Bb \ Ba) ⊆
          symmDiff {x | Y_sym x < (b : ℝ)} Bb ∪ symmDiff {x | Y_sym x < (a : ℝ)} Ba := by
        intro x hx
        simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_union] at hx ⊢
        tauto
      exact measure_mono_null hsub (measure_union_null hBb0 hBa0)
    choose Bm hBmM hBm0 using hIco_approx
    refine ⟨⋃ m ∈ Finset.range (4 ^ n), Bm m,
      MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦ hBmM m, ?_⟩
    have hpre : Y_sym ⁻¹' (⋃ m ∈ Finset.range (4 ^ n),
        Set.Ico (((4 * m + 2 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1))
          (((4 * m + 3 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1))) =
        ⋃ m ∈ Finset.range (4 ^ n),
          Y_sym ⁻¹' Set.Ico (((4 * m + 2 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1))
            (((4 * m + 3 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1)) := by
      ext x; simp
    rw [hpre]
    have hsub : symmDiff (⋃ m ∈ Finset.range (4 ^ n),
        Y_sym ⁻¹' Set.Ico (((4 * m + 2 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1))
          (((4 * m + 3 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1)))
        (⋃ m ∈ Finset.range (4 ^ n), Bm m) ⊆
        ⋃ m ∈ Finset.range (4 ^ n),
          symmDiff (Y_sym ⁻¹' Set.Ico (((4 * m + 2 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1))
            (((4 * m + 3 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1))) (Bm m) := by
      intro x hx
      simp only [Set.mem_symmDiff, Set.mem_iUnion, exists_prop, not_exists, not_and] at hx ⊢
      rcases hx with ⟨⟨m, hm, h1⟩, hn⟩ | ⟨⟨m, hm, h1⟩, hn⟩
      · exact ⟨m, hm, Or.inl ⟨h1, hn m hm⟩⟩
      · exact ⟨m, hm, Or.inr ⟨h1, hn m hm⟩⟩
    exact measure_mono_null hsub
      (measure_iUnion_null fun m ↦ measure_iUnion_null fun _ ↦ hBm0 m)
  by_cases hj1 : j = 1
  · subst hj1
    let Y : UltraTuple N U 1 → ℝ := fun x ↦
      ∑' k : ℕ, (S k).indicator (fun _ ↦ (2 : ℝ) / (4 : ℝ) ^ (k + 1)) x
    have hY_meas : Measurable Y := measurable_cantor_bits S hS
    have hY_bounds : ∀ x, 0 ≤ Y x ∧ Y x ≤ 1 := cantor_bits_bounds S
    have hY_sym : ∀ (π : Equiv.Perm (Fin 1)) x, Y (x.reindex π) = Y x := fun π x ↦ by
      congr 1; ext a; simp [Subsingleton.elim (π a) a]
    obtain ⟨ξ, AG, hξm, hξb, hξs, hξind, hAG, hbits⟩ :=
      hfactor_bits Y hY_meas hY_bounds hY_sym
    refine ⟨ξ, AG, hξm, hξb, hξs, hξind, hAG, fun k ↦ ?_⟩
    obtain ⟨B, hBM, hB0⟩ := hbits k
    have hSk : S k = Y ⁻¹' (⋃ m ∈ Finset.range (4 ^ k),
        Set.Ico (((4 * m + 2 : ℕ) : ℝ) / (4 : ℝ) ^ (k + 1))
          (((4 * m + 3 : ℕ) : ℝ) / (4 : ℝ) ^ (k + 1))) := by
      ext x; exact (cantor_bit_decode S x k).symm
    exact ⟨B, hBM, hSk ▸ hB0⟩
  · have hj2 : 2 ≤ j := by omega
    obtain ⟨ι₁, hι₁_meas, _, hι₁_atom⟩ := exists_atomless_coord1 hN hN_fast hU
    let v : UltraTuple N U j → Fin j → ℝ :=
      fun x a ↦ ι₁ (x.reindex (fun _ : Fin 1 ↦ a))
    have hv_lower : ∀ a : Fin j, Measurable[lowerSigma hN U j] (fun x ↦ v x a) := fun a ↦ by
      have hre : @Measurable (UltraTuple N U j) (UltraTuple N U 1)
          (lowerSigma hN U j) (loebMeasurableSpace hN U 1)
          (UltraTuple.reindex (fun _ : Fin 1 ↦ a)) := by
        refine measurable_iff_comap_le.mpr ?_
        have hinj : Function.Injective (fun _ : Fin 1 ↦ a) := fun _ _ _ ↦ Subsingleton.elim _ _
        let b : Fin j := if a = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hba : a ≠ b := by
          dsimp only [b]; split_ifs with h0
          · rw [h0]; intro h; have := congrArg Fin.val h; norm_num at this
          · exact h0
        exact comap_reindex_le_lowerSigma hN hU hinj (a := b) (fun _ ↦ hba)
      exact hι₁_meas.comp hre
    let Inj : Set (UltraTuple N U j) := {x | Function.Injective (v x)}
    have hInj_eq : Inj = ⋂ (a : Fin j), ⋂ (b : Fin j),
        if a = b then Set.univ else {x | v x a ≠ v x b} := by
      ext x; simp only [Inj, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hinj a b; split_ifs with hab
        · trivial
        · intro heq; exact hab (hinj heq)
      · intro h a b heq
        by_contra hne
        have h' := h a b
        simp only [hne, ↓reduceIte, Set.mem_ofPred_eq] at h'
        exact h' heq
    have hInj_lower : MeasurableSet[lowerSigma hN U j] Inj := by
      rw [hInj_eq]
      refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_
      split_ifs
      · exact MeasurableSet.univ
      · exact (measurableSet_eq_fun (hv_lower a) (hv_lower b)).compl
    have hInj_compl_null : μ Injᶜ = 0 := by
      have hsub : Injᶜ ⊆ ⋃ (a : Fin j), ⋃ (b : Fin j),
          if a = b then (∅ : Set (UltraTuple N U j)) else {x | v x a = v x b} := by
        intro x hx
        simp only [Inj, Set.mem_compl_iff, Set.mem_ofPred_eq, Function.Injective, not_forall] at hx
        rcases hx with ⟨a, b, heq, hne⟩
        refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, ?_⟩⟩
        simp only [hne, ↓reduceIte, Set.mem_ofPred_eq]
        exact heq
      refine measure_mono_null hsub (measure_iUnion_null fun a ↦ measure_iUnion_null fun b ↦ ?_)
      split_ifs with hab
      · exact measure_empty
      · let φ : Fin 2 → Fin j := ![a, b]
        have hφ : Function.Injective φ := fun u v h ↦ by
          fin_cases u <;> fin_cases v
          · rfl
          · exact absurd h hab
          · exact absurd h.symm hab
          · rfl
        let E₂ : Set (UltraTuple N U 2) :=
          {y | ι₁ (y.reindex (fun _ : Fin 1 ↦ (0 : Fin 2))) =
            ι₁ (y.reindex (fun _ : Fin 1 ↦ (1 : Fin 2)))}
        have hpre : {x : UltraTuple N U j | v x a = v x b} = UltraTuple.reindex φ ⁻¹' E₂ := by
          ext x
          have h0 : (x.reindex φ).reindex (fun _ : Fin 1 ↦ (0 : Fin 2)) =
              x.reindex (fun _ : Fin 1 ↦ a) := by ext c; simp [φ]
          have h1 : (x.reindex φ).reindex (fun _ : Fin 1 ↦ (1 : Fin 2)) =
              x.reindex (fun _ : Fin 1 ↦ b) := by ext c; simp [φ]
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, E₂, v, h0, h1]
        have hE₂_meas : MeasurableSet[loebMeasurableSpace hN U 2] E₂ := by
          let _ : MeasurableSpace (UltraTuple N U 2) := loebMeasurableSpace hN U 2
          let _ : MeasurableSpace (UltraTuple N U 1) := loebMeasurableSpace hN U 1
          have hm0 : Measurable (UltraTuple.reindex (N := N) (U := U)
              (fun _ : Fin 1 ↦ (0 : Fin 2))) :=
            (measurePreserving_reindex hN hU (fun _ _ _ ↦ Subsingleton.elim _ _)).measurable
          have hm1 : Measurable (UltraTuple.reindex (N := N) (U := U)
              (fun _ : Fin 1 ↦ (1 : Fin 2))) :=
            (measurePreserving_reindex hN hU (fun _ _ _ ↦ Subsingleton.elim _ _)).measurable
          exact measurableSet_eq_fun (hι₁_meas.comp hm0) (hι₁_meas.comp hm1)
        have hE₂_zero : loebMeasure hN hU 2 E₂ = 0 := by
          have hfub := (loeb_fubini_set hN hU (j := 1) (l := 1) hE₂_meas).2.2
          have hslice0 : ∀ z : UltraTuple N U 1,
              (loebMeasure hN hU 1
                {y : UltraTuple N U 1 | appendTuple y z ∈ E₂}).toReal = 0 := by
            intro z
            have hseq : {y : UltraTuple N U 1 | appendTuple y z ∈ E₂} =
                {y | ι₁ y = ι₁ z} := by
              ext y
              have h0 : (appendTuple y z).reindex (fun _ : Fin 1 ↦ (0 : Fin 2)) = y := by
                ext c; fin_cases c; rfl
              have h1 : (appendTuple y z).reindex (fun _ : Fin 1 ↦ (1 : Fin 2)) = z := by
                ext c; fin_cases c; rfl
              simp only [Set.mem_ofPred_eq, E₂, h0, h1]
            rw [hseq, hι₁_atom (ι₁ z), ENNReal.toReal_zero]
          simp only [hslice0, integral_zero] at hfub
          exact (ENNReal.toReal_eq_zero_iff _).mp hfub.symm |>.resolve_right
            (loebMeasure_ne_top hN hU _)
        let _ : MeasurableSpace (UltraTuple N U 2) := loebMeasurableSpace hN U 2
        rw [hpre,
          (measurePreserving_reindex hN hU hφ).measure_preimage hE₂_meas.nullMeasurableSet]
        exact hE₂_zero
    let πsort : UltraTuple N U j → Equiv.Perm (Fin j) := fun x ↦ Tuple.sort (v x)
    have hπ_iff : ∀ x ∈ Inj, ∀ σ : Equiv.Perm (Fin j),
        πsort x = σ ↔ StrictMono (v x ∘ σ) := fun x hx σ ↦
      (Tuple.strictMono_comp_perm_iff_sort_eq hx σ).symm
    let Orient : Equiv.Perm (Fin j) → Set (UltraTuple N U j) :=
      fun σ ↦ {x | x ∈ Inj ∧ πsort x = σ}
    have hOrient_lower : ∀ σ, MeasurableSet[lowerSigma hN U j] (Orient σ) := fun σ ↦ by
      have hEq : Orient σ = Inj ∩ ⋂ (a : Fin j), ⋂ (b : Fin j),
          if a < b then {x | v x (σ a) < v x (σ b)} else Set.univ := by
        ext x
        simp only [Orient, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨hx, hσ⟩
          refine ⟨hx, fun a b ↦ ?_⟩
          split_ifs with hab
          · exact ((hπ_iff x hx σ).mp hσ) hab
          · trivial
        · rintro ⟨hx, hall⟩
          refine ⟨hx, (hπ_iff x hx σ).mpr fun a b hab ↦ ?_⟩
          have h' := hall a b
          simp only [hab, ↓reduceIte, Set.mem_ofPred_eq] at h'
          exact h'
      rw [hEq]
      refine hInj_lower.inter (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_)
      split_ifs
      · exact measurableSet_lt (hv_lower (σ a)) (hv_lower (σ b))
      · exact MeasurableSet.univ
    obtain ⟨ePerm, hePerm⟩ := exists_surjective_nat (ℕ × Equiv.Perm (Fin j))
    choose nPerm hnPerm using fun p : ℕ × Equiv.Perm (Fin j) ↦ hePerm p
    let S' : ℕ → Set (UltraTuple N U j) :=
      fun n ↦ UltraTuple.reindex (ePerm n).2 ⁻¹' S (ePerm n).1
    have hS'_meas : ∀ n, MeasurableSet (S' n) := fun n ↦
      (measurePreserving_reindex hN hU (ePerm n).2.injective).measurable (hS (ePerm n).1)
    let Y_code : UltraTuple N U j → ℝ := fun y ↦
      ∑' n : ℕ, (S' n).indicator (fun _ ↦ (2 : ℝ) / (4 : ℝ) ^ (n + 1)) y
    have hYc_meas : Measurable Y_code := measurable_cantor_bits S' hS'_meas
    have hYc_bounds : ∀ y, 0 ≤ Y_code y ∧ Y_code y ≤ 1 := cantor_bits_bounds S'
    let Y_sym : UltraTuple N U j → ℝ :=
      fun x ↦ if x ∈ Inj then Y_code (x.reindex (πsort x)) else 0
    have hYs_eq_sum : Y_sym = fun x ↦
        ∑ σ : Equiv.Perm (Fin j), (Orient σ).indicator (fun x ↦ Y_code (x.reindex σ)) x := by
      funext x
      by_cases hx : x ∈ Inj
      · simp only [Y_sym, hx, ↓reduceIte]
        rw [Finset.sum_eq_single (πsort x)]
        · exact (Set.indicator_of_mem (show x ∈ Orient (πsort x) from ⟨hx, rfl⟩)
            (fun y ↦ Y_code (y.reindex (πsort x)))).symm
        · intro σ _ hne
          exact Set.indicator_of_notMem (show x ∉ Orient σ from fun h ↦ hne h.2.symm) _
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [Y_sym, hx, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        exact Set.indicator_of_notMem (show x ∉ Orient σ from fun h ↦ hx h.1) _
    have hYs_meas : Measurable Y_sym := by
      rw [hYs_eq_sum]
      refine Finset.measurable_sum _ fun σ _ ↦ ?_
      exact (hYc_meas.comp (measurePreserving_reindex hN hU σ.injective).measurable).indicator
        (lowerSigma_le_loeb hN hU j _ (hOrient_lower σ))
    have hYs_bounds : ∀ x, 0 ≤ Y_sym x ∧ Y_sym x ≤ 1 := fun x ↦ by
      dsimp only [Y_sym]
      split_ifs
      · exact hYc_bounds _
      · exact ⟨le_rfl, zero_le_one⟩
    have hYs_sym : ∀ (τ : Equiv.Perm (Fin j)) x, Y_sym (x.reindex τ) = Y_sym x := by
      intro τ x
      have hv_re : v (x.reindex τ) = v x ∘ τ := by
        funext a; dsimp only [v, Function.comp_apply]; congr 1
      have hInj_iff : x.reindex τ ∈ Inj ↔ x ∈ Inj := by
        simp only [Inj, Set.mem_ofPred_eq, hv_re]
        refine ⟨fun h a b hab ↦ ?_, fun h ↦ h.comp τ.injective⟩
        have h' : (v x ∘ τ) (τ.symm a) = (v x ∘ τ) (τ.symm b) := by
          simp only [Function.comp_apply, Equiv.apply_symm_apply, hab]
        exact τ.symm.injective (h h')
      by_cases hx : x ∈ Inj
      · have hxτ : x.reindex τ ∈ Inj := hInj_iff.mpr hx
        simp only [Y_sym, hx, hxτ, ↓reduceIte]
        have hπ_re : πsort (x.reindex τ) = τ⁻¹ * πsort x := by
          refine (hπ_iff (x.reindex τ) hxτ (τ⁻¹ * πsort x)).mpr ?_
          have hcomp : v (x.reindex τ) ∘ ⇑(τ⁻¹ * πsort x) = v x ∘ πsort x := by
            funext a; simp [hv_re]
          rw [hcomp]
          exact (hπ_iff x hx (πsort x)).mp rfl
        rw [hπ_re]
        congr 1; ext a; simp
      · have hxτ : x.reindex τ ∉ Inj := mt hInj_iff.mp hx
        simp only [Y_sym, hx, hxτ, ↓reduceIte]
    obtain ⟨ξ, AG, hξm, hξb, hξs, hξind, hAG, hbits⟩ :=
      hfactor_bits Y_sym hYs_meas hYs_bounds hYs_sym
    obtain ⟨eAll, heAll⟩ := exists_surjective_nat (ℕ ⊕ Equiv.Perm (Fin j))
    let A : ℕ → Set (UltraTuple N U j) := fun l ↦ Sum.elim AG Orient (eAll l)
    have hA_lower : ∀ l, MeasurableSet[lowerSigma hN U j] (A l) := fun l ↦ by
      dsimp only [A]; cases h : eAll l with
      | inl m => exact hAG m
      | inr σ => exact hOrient_lower σ
    let MA := MeasurableSpace.generateFrom (Set.range A) ⊔ MeasurableSpace.comap ξ inferInstance
    have hAG_le : MeasurableSpace.generateFrom (Set.range AG) ⊔
        MeasurableSpace.comap ξ inferInstance ≤ MA := by
      refine sup_le (le_trans (MeasurableSpace.generateFrom_mono ?_) le_sup_left) le_sup_right
      rintro _ ⟨m, rfl⟩
      obtain ⟨l, hl⟩ := heAll (Sum.inl m)
      exact ⟨l, by simp [A, hl]⟩
    have hOr_MA : ∀ σ, MeasurableSet[MA] (Orient σ) := fun σ ↦ by
      obtain ⟨l, hl⟩ := heAll (Sum.inr σ)
      exact (le_sup_left : MeasurableSpace.generateFrom (Set.range A) ≤ MA) _
        (MeasurableSpace.measurableSet_generateFrom ⟨l, by simp [A, hl]⟩)
    refine ⟨ξ, A, hξm, hξb, hξs, hξind, hA_lower, fun k ↦ ?_⟩
    choose Bσ hBσM hBσ0 using fun σ : Equiv.Perm (Fin j) ↦ hbits (nPerm (k, σ⁻¹))
    let bitSet : ℕ → Set ℝ := fun n ↦
      ⋃ m ∈ Finset.range (4 ^ n),
        Set.Ico (((4 * m + 2 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1))
          (((4 * m + 3 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1))
    refine ⟨⋃ σ : Equiv.Perm (Fin j), Orient σ ∩ Bσ σ,
      MeasurableSet.iUnion fun σ ↦ (hOr_MA σ).inter (hAG_le _ (hBσM σ)), ?_⟩
    have hsub : symmDiff (S k) (⋃ σ : Equiv.Perm (Fin j), Orient σ ∩ Bσ σ) ⊆
        Injᶜ ∪ ⋃ σ : Equiv.Perm (Fin j),
          symmDiff (Y_sym ⁻¹' bitSet (nPerm (k, σ⁻¹))) (Bσ σ) := by
      intro x hx
      by_cases hxI : x ∈ Inj
      · right
        refine Set.mem_iUnion.mpr ⟨πsort x, ?_⟩
        have hYmem : Y_sym x ∈ bitSet (nPerm (k, (πsort x)⁻¹)) ↔ x ∈ S k := by
          simp only [Y_sym, hxI, ↓reduceIte, bitSet]
          rw [cantor_bit_decode S' (x.reindex (πsort x)) (nPerm (k, (πsort x)⁻¹))]
          dsimp only [S']
          rw [hnPerm (k, (πsort x)⁻¹)]
          have hre : (x.reindex (πsort x)).reindex ⇑((πsort x)⁻¹) = x := by ext a; simp
          simp only [Set.mem_preimage, hre]
        have hUmem :
            x ∈ (⋃ τ : Equiv.Perm (Fin j), Orient τ ∩ Bσ τ) ↔ x ∈ Bσ (πsort x) := by
          simp only [Set.mem_iUnion, Set.mem_inter_iff, Orient, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨τ, ⟨_, rfl⟩, hB⟩; exact hB
          · intro hB; exact ⟨πsort x, ⟨hxI, rfl⟩, hB⟩
        simp only [Set.mem_symmDiff] at hx ⊢
        simp only [Set.mem_preimage, hYmem]
        rwa [hUmem] at hx
      · exact Or.inl hxI
    exact measure_mono_null hsub
      (measure_union_null hInj_compl_null (measure_iUnion_null hBσ0))

end LoebCoding

end TauCeti.UniformHypergraph.InducedRemoval
