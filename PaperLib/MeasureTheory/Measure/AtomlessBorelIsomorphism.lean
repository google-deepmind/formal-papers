module

public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel

/-!
# Atomless Standard Borel Isomorphism Theorem

This module proves the isomorphism theorem for finite atomless measures on standard Borel spaces:
any two standard Borel spaces equipped with positive finite atomless measures of the same total mass
are Borel isomorphic via a measure-preserving measurable equivalence in both directions.

The proof constructs an uncountable compact null set in every Polish probability space carrying a
positive finite atomless measure (via a Cantor tree built from Sierpiński's continuum-range theorem
and inner regularity on Polish spaces), composes mod-null measure-preserving maps through the unit
interval (`TauCeti.MeasureTheory.Measure.AtomlessStandardBorel`), and repairs the exceptional null
sets by closing them under forward and backward preimages and applying the Kuratowski–Lusin Borel
isomorphism theorem (`PolishSpace.measurableEquivOfNotCountable`) on the resulting uncountable
measurable null sets.

## Main declarations

- `MeasureTheory.IsAtomless.comap`: pullback of an atomless measure along a measurable embedding is
  atomless.
- `MeasureTheory.exists_uncountable_isCompact_measure_zero`: every positive finite atomless Borel
  measure on a Polish space admits an uncountable compact (hence closed and measurable) null set.
- `MeasureTheory.exists_uncountable_measurableSet_measure_eq_zero`: every positive finite atomless
  measure on a standard Borel space admits an uncountable measurable null set.
- `MeasureTheory.exists_measurableEquiv_measurePreserving`: isomorphism theorem for positive finite
  atomless measures of equal total mass on standard Borel spaces.
- `MeasureTheory.exists_measurableEquiv_measurePreserving_restrict`: subspace isomorphism
  theorem for positive finite-measure Borel subsets under arbitrary atomless measures on standard
  Borel spaces.
- `MeasureTheory.exists_measurableEquiv_measurePreserving_prob`,
  `MeasureTheory.instIsAtomlessVolumeUnitInterval`,
  `MeasureTheory.exists_measurableEquiv_measurePreserving_unitInterval`,
  `MeasureTheory.exists_measurableEquiv_measurePreserving_unitInterval_prod`: probability
  specialization and canonical Borel measure isomorphism between $[0, 1]$ and $[0, 1]^2$.
- `MeasureTheory.not_exists_measurableEquiv_measurePreserving_of_ne`,
  `MeasureTheory.exists_atomless_ne_measure_univ_not_measurableEquiv_real`,
  `MeasureTheory.not_exists_measurableEquiv_measurePreserving_dirac_volume`,
  `MeasureTheory.exists_dirac_volume_not_measurableEquiv_real`,
  `MeasureTheory.not_exists_measurableEquiv_zero_bool_real`: sharpness and non-vacuity witnesses.

## References

- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer-Verlag, 1995, §17.F (Theorem 17.41).
- D. H. Fremlin, *Measure Theory*, Vol. 3, §344, Torres Fremlin, 2002.
-/

public section

open Set Filter Function
open scoped ENNReal Topology unitInterval

namespace MeasureTheory

section Comap

/-- Pulling back an atomless measure along a measurable embedding preserves atomlessness. -/
theorem IsAtomless.comap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure β} [IsAtomless μ] {f : α → β} (hf : MeasurableEmbedding f) :
    IsAtomless (μ.comap f) where
  exists_lt_lt B hB hpos := by
    rw [hf.comap_apply] at hpos
    obtain ⟨C, hCm, hCB, hCpos, hClt⟩ :=
      IsAtomless.exists_lt_lt (hf.measurableSet_image.mpr hB) hpos
    have hCimg : f '' (f ⁻¹' C) = C :=
      image_preimage_eq_iff.mpr (hCB.trans (image_subset_range f B))
    refine ⟨f ⁻¹' C, hf.measurable hCm, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hyB, hyx⟩ := hCB hx
      exact hf.injective hyx ▸ hyB
    · rwa [hf.comap_apply, hCimg]
    · rwa [hf.comap_apply, hCimg, hf.comap_apply]

end Comap

section UncountableNullSet

private lemma not_countable_nat_bool : ¬ Countable (ℕ → Bool) := fun _ ↦ by
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg fun k ↦ !(g k k)
  have hnn := congrFun hn n
  cases h : g n n <;> simp [h] at hnn

private lemma exists_compact_closed_subset_pos {Ω : Type*} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {B : Set Ω} (hB : MeasurableSet B) (hpos : 0 < μ B) :
    ∃ K, K ⊆ B ∧ IsCompact K ∧ IsClosed K ∧ 0 < μ K := by
  obtain ⟨K, hKB, ⟨hKc, hKcl⟩, hKpos⟩ :=
    innerRegular_isCompact_isClosed_measurableSet_of_finite μ hB 0 hpos
  exact ⟨K, hKB, hKc, hKcl, hKpos⟩

private lemma exists_two_disjoint_compact_closed_pos_le {Ω : Type*} [TopologicalSpace Ω]
    [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    [IsAtomless μ] {A : Set Ω} (hA : IsClosed A) (hpos : 0 < μ A) :
    ∃ K₀ K₁ : Set Ω,
      K₀ ⊆ A ∧ K₁ ⊆ A ∧ Disjoint K₀ K₁ ∧
      IsCompact K₀ ∧ IsClosed K₀ ∧ 0 < μ K₀ ∧ μ K₀ ≤ (3 : ℝ≥0∞)⁻¹ * μ A ∧
      IsCompact K₁ ∧ IsClosed K₁ ∧ 0 < μ K₁ ∧ μ K₁ ≤ (3 : ℝ≥0∞)⁻¹ * μ A := by
  have hAm : MeasurableSet A := hA.measurableSet
  set t : ℝ≥0∞ := (3 : ℝ≥0∞)⁻¹ * μ A
  have ht_pos : 0 < t := ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) hpos.ne'
  have h3_le : (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ ≤ 1 := by
    rw [← two_mul]
    calc (2 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ ≤ (3 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ := by gcongr; norm_num
      _ = 1 := ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top
  have htt_le : t + t ≤ μ A := by
    calc t + t = ((3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹) * μ A := (add_mul _ _ _).symm
      _ ≤ 1 * μ A := mul_le_mul_left h3_le (μ A)
      _ = μ A := one_mul _
  have ht_le : t ≤ μ A := le_self_add.trans htt_le
  have ht_fin : t ≠ ∞ := ((ht_le.trans_lt (measure_lt_top μ A)).ne)
  obtain ⟨B₀, hB₀m, hB₀A, hB₀eq⟩ := IsAtomless.exists_subset_measure_eq hAm ht_le
  have hrem_ge : t ≤ μ (A \ B₀) := by
    rw [measure_sdiff hB₀A hB₀m.nullMeasurableSet (measure_ne_top μ B₀), hB₀eq]
    calc t = t + t - t := (ENNReal.add_sub_cancel_right ht_fin).symm
      _ ≤ μ A - t := tsub_le_tsub_right htt_le t
  obtain ⟨B₁, hB₁m, hB₁sub, hB₁eq⟩ := IsAtomless.exists_subset_measure_eq (hAm.diff hB₀m) hrem_ge
  obtain ⟨K₀, hK₀B₀, hK₀c, hK₀cl, hK₀pos⟩ :=
    exists_compact_closed_subset_pos μ hB₀m (hB₀eq ▸ ht_pos)
  obtain ⟨K₁, hK₁B₁, hK₁c, hK₁cl, hK₁pos⟩ :=
    exists_compact_closed_subset_pos μ hB₁m (hB₁eq ▸ ht_pos)
  refine ⟨K₀, K₁, hK₀B₀.trans hB₀A, hK₁B₁.trans (hB₁sub.trans sdiff_subset),
    disjoint_sdiff_right.mono hK₀B₀ (hK₁B₁.trans hB₁sub),
    hK₀c, hK₀cl, hK₀pos, (measure_mono hK₀B₀).trans_eq hB₀eq,
    hK₁c, hK₁cl, hK₁pos, (measure_mono hK₁B₁).trans_eq hB₁eq⟩

private structure CantorTreeLevel {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) (n : ℕ) where
  cell : (Fin n → Bool) → Set Ω
  compact : ∀ w, IsCompact (cell w)
  closed : ∀ w, IsClosed (cell w)
  pos : ∀ w, 0 < μ (cell w)
  disj : Pairwise (Disjoint on cell)
  bound : ∀ w, μ (cell w) ≤ ((3 : ℝ≥0∞)⁻¹) ^ n * μ Set.univ

private lemma exists_cantorTreeLevel_succ {Ω : Type*} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] [IsAtomless μ]
    {n : ℕ} (L : CantorTreeLevel μ n) :
    ∃ L' : CantorTreeLevel μ (n + 1),
      ∀ w : Fin (n + 1) → Bool, L'.cell w ⊆ L.cell (Fin.init w) := by
  classical
  have hsplit := fun u : Fin n → Bool ↦
    exists_two_disjoint_compact_closed_pos_le μ (L.closed u) (L.pos u)
  choose K₀ K₁ hK₀sub hK₁sub hKdisj hK₀c hK₀cl hK₀pos hK₀le hK₁c hK₁cl hK₁pos hK₁le using hsplit
  let cell' : (Fin (n + 1) → Bool) → Set Ω :=
    fun w ↦ cond (w (Fin.last n)) (K₁ (Fin.init w)) (K₀ (Fin.init w))
  have hcell'_sub : ∀ w, cell' w ⊆ L.cell (Fin.init w) := fun w ↦ by
    dsimp only [cell']
    cases w (Fin.last n)
    · exact hK₀sub (Fin.init w)
    · exact hK₁sub (Fin.init w)
  refine ⟨⟨cell', ?_, ?_, ?_, ?_, ?_⟩, hcell'_sub⟩
  · intro w; dsimp only [cell']; cases w (Fin.last n) <;> [exact hK₀c _; exact hK₁c _]
  · intro w; dsimp only [cell']; cases w (Fin.last n) <;> [exact hK₀cl _; exact hK₁cl _]
  · intro w; dsimp only [cell']; cases w (Fin.last n) <;> [exact hK₀pos _; exact hK₁pos _]
  · intro w₁ w₂ hne
    by_cases hinit : Fin.init w₁ = Fin.init w₂
    · have hlast : w₁ (Fin.last n) ≠ w₂ (Fin.last n) := by
        intro hlast
        apply hne
        ext i
        induction i using Fin.lastCases with
        | last => exact hlast
        | cast j => exact congrFun hinit j
      dsimp only [onFun, cell']
      rw [hinit]
      cases hb₁ : w₁ (Fin.last n) <;> cases hb₂ : w₂ (Fin.last n)
      · exact (hlast (hb₁.trans hb₂.symm)).elim
      · exact hKdisj (Fin.init w₂)
      · exact (hKdisj (Fin.init w₂)).symm
      · exact (hlast (hb₁.trans hb₂.symm)).elim
    · exact (L.disj hinit).mono (hcell'_sub w₁) (hcell'_sub w₂)
  · intro w
    have hstep : μ (cell' w) ≤ (3 : ℝ≥0∞)⁻¹ * μ (L.cell (Fin.init w)) := by
      dsimp only [cell']; cases w (Fin.last n)
      · exact hK₀le (Fin.init w)
      · exact hK₁le (Fin.init w)
    calc μ (cell' w)
        ≤ (3 : ℝ≥0∞)⁻¹ * μ (L.cell (Fin.init w)) := hstep
      _ ≤ (3 : ℝ≥0∞)⁻¹ * (((3 : ℝ≥0∞)⁻¹) ^ n * μ Set.univ) := mul_le_mul_right (L.bound _) _
      _ = ((3 : ℝ≥0∞)⁻¹) ^ (n + 1) * μ Set.univ := by rw [pow_succ', mul_assoc]

private noncomputable def cantorTree {Ω : Type*} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] [IsAtomless μ]
    (hne : μ Set.univ ≠ 0) : ∀ n : ℕ, CantorTreeLevel μ n
  | 0 =>
    let hex := exists_compact_closed_subset_pos μ MeasurableSet.univ (pos_iff_ne_zero.mpr hne)
    let K₀ := Classical.choose hex
    let hspec := Classical.choose_spec hex
    { cell := fun _ ↦ K₀
      compact := fun _ ↦ hspec.2.1
      closed := fun _ ↦ hspec.2.2.1
      pos := fun _ ↦ hspec.2.2.2
      disj := fun w₁ w₂ hne' ↦ (hne' (Subsingleton.elim w₁ w₂)).elim
      bound := fun _ ↦ by simp [measure_mono (subset_univ K₀)] }
  | n + 1 => Classical.choose (exists_cantorTreeLevel_succ μ (cantorTree μ hne n))

private lemma cantorTree_succ_sub {Ω : Type*} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] [IsAtomless μ]
    (hne : μ Set.univ ≠ 0) (n : ℕ) (w : Fin (n + 1) → Bool) :
    (cantorTree μ hne (n + 1)).cell w ⊆ (cantorTree μ hne n).cell (Fin.init w) :=
  Classical.choose_spec (exists_cantorTreeLevel_succ μ (cantorTree μ hne n)) w

private def branchPrefix (b : ℕ → Bool) (n : ℕ) : Fin n → Bool :=
  fun i ↦ b i.val

/-- Every positive finite atomless Borel measure on a Polish space admits an uncountable compact
(hence closed and Borel measurable) set of measure zero. -/
theorem exists_uncountable_isCompact_measure_zero {Ω : Type*} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] [IsAtomless μ]
    (hne : μ Set.univ ≠ 0) :
    ∃ K : Set Ω, IsCompact K ∧ ¬ Countable K ∧ μ K = 0 := by
  let U : ℕ → Set Ω := fun n ↦ ⋃ w : Fin n → Bool, (cantorTree μ hne n).cell w
  let K : Set Ω := ⋂ n, U n
  have hU_closed : ∀ n, IsClosed (U n) := fun n ↦
    isClosed_iUnion_of_finite fun w ↦ (cantorTree μ hne n).closed w
  have hU0_compact : IsCompact (U 0) := by
    have hc : IsCompact (⋃ w ∈ (Set.univ : Set (Fin 0 → Bool)), (cantorTree μ hne 0).cell w) :=
      Set.Finite.isCompact_biUnion Set.finite_univ fun w _ ↦ (cantorTree μ hne 0).compact w
    simpa only [biUnion_univ] using hc
  have hK_closed : IsClosed K := isClosed_iInter hU_closed
  have hK_compact : IsCompact K := hU0_compact.of_isClosed_subset hK_closed (iInter_subset U 0)
  have hK_meas_bound : ∀ n : ℕ, μ K ≤ ((2 : ℝ≥0∞) / 3) ^ n * μ Set.univ := fun n ↦ by
    calc μ K ≤ μ (U n) := measure_mono (iInter_subset U n)
      _ ≤ ∑ w : Fin n → Bool, μ ((cantorTree μ hne n).cell w) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : Fin n → Bool, ((3 : ℝ≥0∞)⁻¹) ^ n * μ Set.univ :=
        Finset.sum_le_sum fun w _ ↦ (cantorTree μ hne n).bound w
      _ = ((2 : ℝ≥0∞) ^ n) * (((3 : ℝ≥0∞)⁻¹) ^ n * μ Set.univ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((2 : ℝ≥0∞) / 3) ^ n * μ Set.univ := by
        rw [← mul_assoc, ← mul_pow, ← div_eq_mul_inv]
  have h23_lt : (2 : ℝ≥0∞) / 3 < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  have htend : Tendsto (fun n : ℕ ↦ ((2 : ℝ≥0∞) / 3) ^ n * μ Set.univ) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ ((2 : ℝ≥0∞) / 3) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h23_lt
    simpa [zero_mul] using ENNReal.Tendsto.mul_const hpow (Or.inr (measure_ne_top μ Set.univ))
  have hK_zero : μ K = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hK_meas_bound) bot_le
  have hbranch_ne : ∀ b : ℕ → Bool, (⋂ n, (cantorTree μ hne n).cell (branchPrefix b n)).Nonempty :=
    fun b ↦ IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ (cantorTree μ hne n).cell (branchPrefix b n))
      (fun n ↦ by
        have hinit : Fin.init (branchPrefix b (n + 1)) = branchPrefix b n := by ext i; rfl
        exact hinit ▸ cantorTree_succ_sub μ hne n (branchPrefix b (n + 1)))
      (fun n ↦ ne_empty_iff_nonempty.mp fun he ↦ by
        have hp := (cantorTree μ hne n).pos (branchPrefix b n)
        simp [he] at hp)
      ((cantorTree μ hne 0).compact _)
      (fun n ↦ (cantorTree μ hne n).closed _)
  choose φ hφ using hbranch_ne
  have hφ_mem : ∀ b, φ b ∈ K := fun b ↦ mem_iInter.mpr fun n ↦
    mem_iUnion.mpr ⟨branchPrefix b n, mem_iInter.mp (hφ b) n⟩
  let ψ : (ℕ → Bool) → K := fun b ↦ ⟨φ b, hφ_mem b⟩
  have hψ_inj : Injective ψ := fun b₁ b₂ hψeq ↦ by
    by_contra hne_b
    have hex : ∃ n, b₁ n ≠ b₂ n := by
      by_contra hall
      push Not at hall
      exact hne_b (funext hall)
    obtain ⟨n, hn⟩ := hex
    have hpre_ne : branchPrefix b₁ (n + 1) ≠ branchPrefix b₂ (n + 1) := fun heq ↦
      hn (congrFun heq ⟨n, Nat.lt_succ_self n⟩)
    have h1 : φ b₁ ∈ (cantorTree μ hne (n + 1)).cell (branchPrefix b₁ (n + 1)) :=
      mem_iInter.mp (hφ b₁) (n + 1)
    have h2 : φ b₂ ∈ (cantorTree μ hne (n + 1)).cell (branchPrefix b₂ (n + 1)) :=
      mem_iInter.mp (hφ b₂) (n + 1)
    have hφeq : φ b₁ = φ b₂ := congrArg Subtype.val hψeq
    exact Set.disjoint_left.mp ((cantorTree μ hne (n + 1)).disj hpre_ne) h1 (hφeq ▸ h2)
  have hK_uncountable : ¬ Countable K := fun _ ↦ not_countable_nat_bool (hψ_inj.countable)
  exact ⟨K, hK_compact, hK_uncountable, hK_zero⟩

/-- Every positive finite atomless measure on a standard Borel space admits an uncountable
measurable set of measure zero. -/
theorem exists_uncountable_measurableSet_measure_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    [hSB : StandardBorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] [IsAtomless μ]
    (hne : μ Set.univ ≠ 0) :
    ∃ C : Set Ω, MeasurableSet C ∧ ¬ Countable C ∧ μ C = 0 := by
  obtain ⟨τ, hB, hP⟩ := hSB.polish
  let : TopologicalSpace Ω := τ
  have : BorelSpace Ω := hB
  have : PolishSpace Ω := hP
  obtain ⟨K, hKc, hKun, hK0⟩ := exists_uncountable_isCompact_measure_zero μ hne
  exact ⟨K, hKc.isClosed.measurableSet, hKun, hK0⟩

end UncountableNullSet

section BorelIsomorphism

private lemma exists_mpModNull_pair {Ω Ω' : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Ω'] [StandardBorelSpace Ω'] (μ : Measure Ω) (μ' : Measure Ω')
    [IsFiniteMeasure μ] [IsAtomless μ] [IsAtomless μ']
    (hpos : 0 < μ Set.univ) (heq : μ Set.univ = μ' Set.univ) :
    ∃ (f : Ω → Ω') (g : Ω' → Ω),
      MeasurePreserving f μ μ' ∧ MeasurePreserving g μ' μ ∧
      (∀ᵐ x ∂μ, g (f x) = x) ∧ (∀ᵐ y ∂μ', f (g y) = y) := by
  set c : ℝ≥0∞ := μ Set.univ
  have hc0 : c ≠ 0 := hpos.ne'
  have hctop : c ≠ ∞ := measure_ne_top μ Set.univ
  have hc_inv0 : c⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hctop
  let P : Measure Ω := c⁻¹ • μ
  let P' : Measure Ω' := c⁻¹ • μ'
  have hP : IsProbabilityMeasure P := ⟨by
    change c⁻¹ * μ Set.univ = 1
    exact ENNReal.inv_mul_cancel hc0 hctop⟩
  have hP' : IsProbabilityMeasure P' := ⟨by
    change c⁻¹ * μ' Set.univ = 1
    rw [← heq]
    exact ENNReal.inv_mul_cancel hc0 hctop⟩
  have hNull : NullSingletonClass P := ⟨fun x ↦ by simp [P, smul_apply]⟩
  have hNull' : NullSingletonClass P' := ⟨fun y ↦ by simp [P', smul_apply]⟩
  obtain ⟨f₁, g₁, hf₁, hg₁, hgf₁, hfg₁⟩ := Measure.exists_mpModNull_equiv_unitInterval P
  obtain ⟨f₂, g₂, hf₂, hg₂, hgf₂, hfg₂⟩ := Measure.exists_mpModNull_equiv_unitInterval P'
  have hμ_eq : c • P = μ := by simp [P, smul_smul, ENNReal.mul_inv_cancel hc0 hctop]
  have hμ'_eq : c • P' = μ' := by simp [P', smul_smul, ENNReal.mul_inv_cancel hc0 hctop]
  have hf_mp : MeasurePreserving (g₂ ∘ f₁) μ μ' := by
    simpa [hμ_eq, hμ'_eq] using (hg₂.comp hf₁).smul_measure c
  have hg_mp : MeasurePreserving (g₁ ∘ f₂) μ' μ := by
    simpa [hμ_eq, hμ'_eq] using (hg₁.comp hf₂).smul_measure c
  have hgf_ae_P : ∀ᵐ x ∂P, (g₁ ∘ f₂) ((g₂ ∘ f₁) x) = x := by
    have hf₁_ae := hf₁.quasiMeasurePreserving.ae hfg₂
    filter_upwards [hgf₁, hf₁_ae] with x hx₁ hx₂
    simp only [comp_apply] at hx₂ ⊢
    rw [hx₂, hx₁]
  have hfg_ae_P' : ∀ᵐ y ∂P', (g₂ ∘ f₁) ((g₁ ∘ f₂) y) = y := by
    have hf₂_ae := hf₂.quasiMeasurePreserving.ae hfg₁
    filter_upwards [hgf₂, hf₂_ae] with y hy₁ hy₂
    simp only [comp_apply] at hy₂ ⊢
    rw [hy₂, hy₁]
  exact ⟨g₂ ∘ f₁, g₁ ∘ f₂, hf_mp, hg_mp,
    (Measure.ae_ennreal_smul_measure_iff hc_inv0).mp hgf_ae_P,
    (Measure.ae_ennreal_smul_measure_iff hc_inv0).mp hfg_ae_P'⟩

private def nullClosurePair {Ω Ω' : Type*} (f : Ω → Ω') (g : Ω' → Ω)
    (C : Set Ω) (C' : Set Ω') : ℕ → Set Ω × Set Ω'
  | 0 => ({x | g (f x) ≠ x} ∪ C, {y | f (g y) ≠ y} ∪ C')
  | n + 1 => (f ⁻¹' (nullClosurePair f g C C' n).2, g ⁻¹' (nullClosurePair f g C C' n).1)

/-- **Atomless Standard Borel Isomorphism Theorem**: any two standard Borel spaces equipped with
positive finite atomless measures of the same total mass admit a measurable equivalence
preserving both measures. -/
theorem exists_measurableEquiv_measurePreserving {Ω Ω' : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω'] (μ : Measure Ω)
    (μ' : Measure Ω') [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsAtomless μ] [IsAtomless μ']
    (hpos : 0 < μ Set.univ) (heq : μ Set.univ = μ' Set.univ) :
    ∃ e : Ω ≃ᵐ Ω', MeasurePreserving e μ μ' ∧ MeasurePreserving e.symm μ' μ := by
  classical
  have hpos' : 0 < μ' Set.univ := heq ▸ hpos
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := exists_mpModNull_pair μ μ' hpos heq
  obtain ⟨C, hCm, hCun, hC0⟩ := exists_uncountable_measurableSet_measure_eq_zero μ hpos.ne'
  obtain ⟨C', hC'm, hC'un, hC'0⟩ := exists_uncountable_measurableSet_measure_eq_zero μ' hpos'.ne'
  let S : ℕ → Set Ω := fun n ↦ (nullClosurePair f g C C' n).1
  let T : ℕ → Set Ω' := fun n ↦ (nullClosurePair f g C C' n).2
  have hSm_eq : ∀ n, MeasurableSet (S n) ∧ MeasurableSet (T n) := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨(measurableSet_eq_fun (hg.measurable.comp hf.measurable) measurable_id).compl.union
          hCm,
        (measurableSet_eq_fun (hf.measurable.comp hg.measurable) measurable_id).compl.union
          hC'm⟩
    | succ n ih => exact ⟨hf.measurable ih.2, hg.measurable ih.1⟩
  have hS0 : μ (S 0) = 0 := by
    have hgf0 : μ {x | g (f x) ≠ x} = 0 := ae_iff.mp hgf
    exact le_antisymm ((measure_union_le _ _).trans (by simp [hgf0, hC0])) bot_le
  have hT0 : μ' (T 0) = 0 := by
    have hfg0 : μ' {y | f (g y) ≠ y} = 0 := ae_iff.mp hfg
    exact le_antisymm ((measure_union_le _ _).trans (by simp [hfg0, hC'0])) bot_le
  have hnull : ∀ n, μ (S n) = 0 ∧ μ' (T n) = 0 := fun n ↦ by
    induction n with
    | zero => exact ⟨hS0, hT0⟩
    | succ n ih => exact ⟨hf.preimage_null ih.2, hg.preimage_null ih.1⟩
  let SInf : Set Ω := ⋃ n, S n
  let TInf : Set Ω' := ⋃ n, T n
  have hSInf_m : MeasurableSet SInf := MeasurableSet.iUnion fun n ↦ (hSm_eq n).1
  have hTInf_m : MeasurableSet TInf := MeasurableSet.iUnion fun n ↦ (hSm_eq n).2
  have hSInf_0 : μ SInf = 0 := measure_iUnion_null fun n ↦ (hnull n).1
  have hSInf_un : ¬ Countable SInf := fun _ ↦
    have : Countable C := Set.Countable.mono (subset_union_right.trans (subset_iUnion S 0))
      (Set.countable_coe_iff.mp inferInstance)
    hCun (Set.countable_coe_iff.mpr this)
  have hTInf_un : ¬ Countable TInf := fun _ ↦
    have : Countable C' := Set.Countable.mono (subset_union_right.trans (subset_iUnion T 0))
      (Set.countable_coe_iff.mp inferInstance)
    hC'un (Set.countable_coe_iff.mpr this)
  have : StandardBorelSpace SInf := hSInf_m.standardBorel
  have : StandardBorelSpace TInf := hTInf_m.standardBorel
  let eNull : SInf ≃ᵐ TInf := PolishSpace.measurableEquivOfNotCountable hSInf_un hTInf_un
  have hf_compl : ∀ x, x ∉ SInf → f x ∉ TInf := fun x hx hfx ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.mp hfx
    exact hx (mem_iUnion.mpr ⟨n + 1, hn⟩)
  have hg_compl : ∀ y, y ∉ TInf → g y ∉ SInf := fun y hy hgy ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.mp hgy
    exact hy (mem_iUnion.mpr ⟨n + 1, hn⟩)
  have hgf_compl : ∀ x, x ∉ SInf → g (f x) = x := fun x hx ↦ by
    by_contra hne
    exact hx (mem_iUnion.mpr ⟨0, Or.inl hne⟩)
  have hfg_compl : ∀ y, y ∉ TInf → f (g y) = y := fun y hy ↦ by
    by_contra hne
    exact hy (mem_iUnion.mpr ⟨0, Or.inl hne⟩)
  let toFun : Ω → Ω' := fun x ↦ if hx : x ∈ SInf then (eNull ⟨x, hx⟩ : Ω') else f x
  let invFun : Ω' → Ω := fun y ↦ if hy : y ∈ TInf then (eNull.symm ⟨y, hy⟩ : Ω) else g y
  have hleft : LeftInverse invFun toFun := fun x ↦ by
    by_cases hx : x ∈ SInf
    · simp [toFun, invFun, hx, (eNull ⟨x, hx⟩).property]
    · simp [toFun, invFun, hx, hf_compl x hx, hgf_compl x hx]
  have hright : RightInverse invFun toFun := fun y ↦ by
    by_cases hy : y ∈ TInf
    · simp [toFun, invFun, hy, (eNull.symm ⟨y, hy⟩).property]
    · simp [toFun, invFun, hy, hg_compl y hy, hfg_compl y hy]
  have hto_meas : Measurable toFun :=
    Measurable.dite (measurable_subtypeVal.comp eNull.measurable)
      (hf.measurable.comp measurable_subtypeVal) hSInf_m
  have hinv_meas : Measurable invFun :=
    Measurable.dite (measurable_subtypeVal.comp eNull.symm.measurable)
      (hg.measurable.comp measurable_subtypeVal) hTInf_m
  let e : Ω ≃ᵐ Ω' := ⟨⟨toFun, invFun, hleft, hright⟩, hto_meas, hinv_meas⟩
  have he_ae : (e : Ω → Ω') =ᵐ[μ] f := by
    filter_upwards [compl_mem_ae_iff.mpr hSInf_0] with x hx
    exact dite_eq_right_iff.mpr fun h ↦ (hx h).elim
  have he_mp : MeasurePreserving e μ μ' := hf.congr hto_meas he_ae.symm
  exact ⟨e, he_mp, he_mp.symm⟩

/-- **Subspace Atomless Borel Isomorphism Theorem**: if $A \subseteq \Omega$ and
$A' \subseteq \Omega'$ are measurable sets of equal positive finite measure under atomless measures
on standard Borel spaces, then the induced measurable subspaces $(A, \mu|_A)$ and $(A', \mu'|_{A'})$
are measure-preservingly Borel isomorphic. -/
theorem exists_measurableEquiv_measurePreserving_restrict {Ω Ω' : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω'] (μ : Measure Ω)
    (μ' : Measure Ω') [IsAtomless μ] [IsAtomless μ'] {A : Set Ω} {A' : Set Ω'}
    (hA : MeasurableSet A) (hA' : MeasurableSet A') (hpos : 0 < μ A) (hfin : μ A < ∞)
    (heq : μ A = μ' A') :
    ∃ e : A ≃ᵐ A',
      MeasurePreserving e (μ.comap Subtype.val) (μ'.comap Subtype.val) ∧
      MeasurePreserving e.symm (μ'.comap Subtype.val) (μ.comap Subtype.val) := by
  let ν : Measure A := μ.comap Subtype.val
  let ν' : Measure A' := μ'.comap Subtype.val
  have hν_univ : ν Set.univ = μ A := by simp [ν, comap_subtypeVal_apply hA]
  have hν'_univ : ν' Set.univ = μ' A' := by simp [ν', comap_subtypeVal_apply hA']
  have : StandardBorelSpace A := hA.standardBorel
  have : StandardBorelSpace A' := hA'.standardBorel
  have : IsFiniteMeasure ν := ⟨hν_univ ▸ hfin⟩
  have : IsFiniteMeasure ν' := ⟨hν'_univ ▸ heq ▸ hfin⟩
  have : IsAtomless ν := IsAtomless.comap (MeasurableEmbedding.subtypeVal hA)
  have : IsAtomless ν' := IsAtomless.comap (MeasurableEmbedding.subtypeVal hA')
  exact exists_measurableEquiv_measurePreserving ν ν' (hν_univ ▸ hpos)
    (hν_univ.trans (heq.trans hν'_univ.symm))

/-- **Atomless Probability Borel Isomorphism Theorem**: any two standard Borel spaces equipped
with atomless probability measures are measure-preservingly Borel isomorphic. -/
theorem exists_measurableEquiv_measurePreserving_prob {Ω Ω' : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω'] (μ : Measure Ω)
    (μ' : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsAtomless μ]
    [IsAtomless μ'] :
    ∃ e : Ω ≃ᵐ Ω', MeasurePreserving e μ μ' ∧ MeasurePreserving e.symm μ' μ :=
  exists_measurableEquiv_measurePreserving μ μ' (by simp) (by simp)

/-- Lebesgue measure on the unit interval `I = Set.Icc (0 : ℝ) 1` is atomless. -/
instance instIsAtomlessVolumeUnitInterval : IsAtomless (volume : Measure I) :=
  isAtomless_iff_nullSingletonClass.mpr inferInstance

/-- Every atomless standard Borel probability space is measure-preservingly Borel isomorphic to the
unit interval equipped with Lebesgue measure. -/
theorem exists_measurableEquiv_measurePreserving_unitInterval {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [IsAtomless μ] :
    ∃ e : Ω ≃ᵐ I, MeasurePreserving e μ volume ∧ MeasurePreserving e.symm volume μ :=
  exists_measurableEquiv_measurePreserving_prob μ volume

/-- **Measure-preserving Borel isomorphism between $[0, 1]$ and $[0, 1]^2$**: despite having
different topological dimensions, the unit interval and unit square with Lebesgue measures are
measure-preservingly Borel isomorphic. -/
theorem exists_measurableEquiv_measurePreserving_unitInterval_prod :
    ∃ e : I ≃ᵐ (I × I),
      MeasurePreserving e (volume : Measure I) ((volume : Measure I).prod (volume : Measure I)) ∧
      MeasurePreserving e.symm
        ((volume : Measure I).prod (volume : Measure I)) (volume : Measure I) := by
  have : IsAtomless ((volume : Measure I).prod (volume : Measure I)) :=
    isAtomless_iff_nullSingletonClass.mpr inferInstance
  exact exists_measurableEquiv_measurePreserving_prob (volume : Measure I)
    ((volume : Measure I).prod (volume : Measure I))

end BorelIsomorphism

section Witnesses

/-- **Sharpness of equal total mass**: if $\mu(\Omega) \neq \mu'(\Omega')$, no measurable
equivalence can preserve $\mu$ and $\mu'$. -/
theorem not_exists_measurableEquiv_measurePreserving_of_ne {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (μ : Measure Ω) (μ' : Measure Ω') (hne : μ Set.univ ≠ μ' Set.univ) :
    ¬ ∃ e : Ω ≃ᵐ Ω', MeasurePreserving e μ μ' := by
  rintro ⟨e, he⟩
  have heq := he.measure_preimage_equiv Set.univ
  simp only [preimage_univ] at heq
  exact hne heq

/-- Concrete witness on $\mathbb{R}$ showing equal total mass cannot be dropped: Lebesgue measures
restricted to $[0, 1]$ and $[0, 2]$ are positive finite atomless measures on $\mathbb{R}$ admitting
no measure-preserving Borel equivalence. -/
theorem exists_atomless_ne_measure_univ_not_measurableEquiv_real :
    Nontrivial ℝ ∧ ∃ μ μ' : Measure ℝ,
      IsFiniteMeasure μ ∧ IsFiniteMeasure μ' ∧ IsAtomless μ ∧ IsAtomless μ' ∧
      0 < μ Set.univ ∧ 0 < μ' Set.univ ∧ μ Set.univ ≠ μ' Set.univ ∧
      ¬ ∃ e : ℝ ≃ᵐ ℝ, MeasurePreserving e μ μ' := by
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  let μ' : Measure ℝ := volume.restrict (Icc 0 2)
  have hμ : μ Set.univ = 1 := by simp [μ, Real.volume_Icc]
  have hμ' : μ' Set.univ = 2 := by simp [μ', Real.volume_Icc]
  have : IsFiniteMeasure μ := ⟨by simp [hμ]⟩
  have : IsFiniteMeasure μ' := ⟨by simp [hμ']⟩
  have : IsAtomless μ := IsAtomless.restrict measurableSet_Icc
  have : IsAtomless μ' := IsAtomless.restrict measurableSet_Icc
  have hne : μ Set.univ ≠ μ' Set.univ := by rw [hμ, hμ']; norm_num
  exact ⟨inferInstance, μ, μ', inferInstance, inferInstance, inferInstance, inferInstance,
    by simp [hμ], by simp [hμ'], hne, not_exists_measurableEquiv_measurePreserving_of_ne μ μ' hne⟩

/-- **Sharpness of atomlessness**: a Dirac point mass admits no measure-preserving measurable
equivalence to `(I, volume)`. -/
theorem not_exists_measurableEquiv_measurePreserving_dirac_volume {Ω : Type*} [MeasurableSpace Ω]
    (x : Ω) : ¬ ∃ e : Ω ≃ᵐ I, MeasurePreserving e (Measure.dirac x) (volume : Measure I) := by
  rintro ⟨e, he⟩
  have hmass := he.measure_preimage_equiv {e x}
  have hpre : e ⁻¹' {e x} = {x} := by ext z; simp
  rw [hpre, Measure.dirac_apply_of_mem (mem_singleton x), measure_singleton] at hmass
  exact one_ne_zero hmass

/-- Concrete witness on $\mathbb{R}$ showing atomlessness cannot be dropped: `Measure.dirac 0` and
`volume.restrict (Icc 0 1)` are both probability measures on $\mathbb{R}$, yet admit no
measure-preserving Borel equivalence. -/
theorem exists_dirac_volume_not_measurableEquiv_real :
    Nontrivial ℝ ∧ ∃ μ μ' : Measure ℝ,
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure μ' ∧ ¬ IsAtomless μ ∧ IsAtomless μ' ∧
      ¬ ∃ e : ℝ ≃ᵐ ℝ, MeasurePreserving e μ μ' := by
  let μ : Measure ℝ := Measure.dirac 0
  let μ' : Measure ℝ := volume.restrict (Icc 0 1)
  have : IsProbabilityMeasure μ' := ⟨by simp [μ', Real.volume_Icc]⟩
  have : IsAtomless μ' := IsAtomless.restrict measurableSet_Icc
  refine ⟨inferInstance, μ, μ', inferInstance, inferInstance, not_isAtomless_dirac_real 0,
    inferInstance, ?_⟩
  rintro ⟨e, he⟩
  have hmass := he.measure_preimage_equiv {e 0}
  have hpre : e ⁻¹' {e 0} = {0} := by ext z; simp
  rw [hpre, Measure.dirac_apply_of_mem (mem_singleton 0), Measure.restrict_apply
    (measurableSet_singleton _), measure_mono_null inter_subset_left (measure_singleton _)] at hmass
  exact one_ne_zero hmass

/-- **Sharpness of positivity (`0 < μ Set.univ`)**: the zero measures on `Bool` and `ℝ` are both
standard Borel, finite, and atomless with equal total mass `0`, yet admit no measurable
equivalence. -/
theorem not_exists_measurableEquiv_zero_bool_real :
    ¬ ∃ e : Bool ≃ᵐ ℝ, MeasurePreserving e (0 : Measure Bool) (0 : Measure ℝ) := by
  rintro ⟨e, _⟩
  have hR_un : ¬ Countable ℝ := fun _ ↦
    have : Countable (I : Set ℝ) := Set.countable_coe_iff.mp inferInstance
    have hI_pos : (volume : Measure I) Set.univ ≠ 0 := by simp
    have hI_un : ¬ Countable (I : Set ℝ) := by
      obtain ⟨C, _, hCun, _⟩ :=
        exists_uncountable_measurableSet_measure_eq_zero (volume : Measure I) hI_pos
      exact fun _ ↦ hCun (Set.countable_coe_iff.mp inferInstance)
    hI_un this
  exact hR_un (e.toEquiv.symm.injective.countable)

end Witnesses

end MeasureTheory
