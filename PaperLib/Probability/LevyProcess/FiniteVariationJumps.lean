module

public import PaperLib.Probability.LevyProcess.FiniteVariationProcess
public import TauCeti.Probability.PointProcess.Poisson.Finite

import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Exact Jump Analysis and Atomic Step Sums for Finite-Variation PRM Processes

Exact sample-path jump characterization, atomic space-time Dirac decomposition, Poisson jump-count
laws, and step-sum representations for `ProbabilityTheory.fvPrmProcess` and
`ProbabilityTheory.fvPrmD01` on `fvPrmGood` and `fvPrmTimeSimple` configurations.

## Main declarations

- `ProbabilityTheory.pathJump_fvPrmProcess_eq_of_good`,
  `ProbabilityTheory.jump_fvPrmD01_eq_pathJump`,
  `ProbabilityTheory.exists_atom_of_pathJump_ne_zero`,
  `ProbabilityTheory.abs_pathJump_fvPrmProcess_le`,
  `ProbabilityTheory.abs_jump_fvPrmD01_le`:
  exact evaluation of jumps from Poisson atoms and magnitude bounds on bounded jump bands.
- `ProbabilityTheory.restrict_Ioc_prod_eq_sum_dirac`,
  `ProbabilityTheory.jumpCountGt_fvPrmD01_eq`,
  `ProbabilityTheory.hasLaw_jumpCountGt_fvPrmD01`,
  `ProbabilityTheory.restrict_Ioc_one_eq_sum_dirac_jumpFinsetGt`,
  `ProbabilityTheory.fvPrmD01_eq_sum_jump`:
  finite atomic Dirac decomposition of large-jump strips, exact Poisson jump-count law on `[0, 1]`,
  and exact drift-plus-jump-sum path representation.

## References

* Viktor Khamzin, Mikhail Lifshits, *Estimates of $mm$-entropy of a stable Lévy process*,
  arXiv:2605.28204 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open TauCeti.Probability (IsPoissonRandomMeasure)
open scoped ENNReal NNReal ProbabilityTheory Real Topology unitInterval

namespace ProbabilityTheory

section JumpsAndAtomic

private lemma positiveSingletons_finite_of_finite {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] (hμ : μ.IsIntegerValued) :
    μ.positiveSingletons.Finite := by
  by_contra hinf
  have hinf' : Infinite μ.positiveSingletons := Set.infinite_coe_iff.mpr hinf
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq μ.positiveSingletons
    (⌊(μ Set.univ).toNNReal⌋₊ + 1)
  let T : Finset X := S.map (Function.Embedding.subtype _)
  have hT_card : T.card = ⌊(μ Set.univ).toNNReal⌋₊ + 1 := by simp [T, hS]
  have hle : (T.card : ℝ≥0∞) ≤ μ Set.univ := by
    calc (T.card : ℝ≥0∞)
        = ∑ _ ∈ T, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ x ∈ T, μ {x} := Finset.sum_le_sum fun x hx ↦ by
          obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
          exact hμ.one_le_apply ((Measure.mem_positiveSingletons_iff μ (y : X)).mp y.property)
      _ = μ (T : Set X) := MeasureTheory.sum_measure_singleton
      _ ≤ μ Set.univ := measure_mono (subset_univ _)
  have hlt : μ Set.univ < (T.card : ℝ≥0∞) := by
    rw [hT_card, ← ENNReal.coe_toNNReal (measure_ne_top μ Set.univ)]
    exact_mod_cast Nat.lt_floor_add_one (μ Set.univ).toNNReal
  exact hlt.not_ge hle

private lemma eq_dirac_of_isIntegerValued_univ_eq_one {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} (hμ : μ.IsIntegerValued) (h1 : μ Set.univ = 1) :
    ∃ p : X, μ = Measure.dirac p := by
  have : IsFiniteMeasure μ := ⟨by simp [h1]⟩
  have hfin := positiveSingletons_finite_of_finite hμ
  have hsum := hμ.eq_sum_smul_dirac
  let P : Finset X := hfin.toFinset
  have hne : P.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hp_empty : μ.positiveSingletons = ∅ := by
      ext x; constructor
      · intro hx; exfalso
        have hxP : x ∈ P := hfin.mem_toFinset.mpr hx
        rw [hemp] at hxP; exact Finset.notMem_empty _ hxP
      · intro hx; cases hx
    have h0 : μ Set.univ = 0 := by
      rw [hsum, Measure.sum_apply _ MeasurableSet.univ]
      simp [hp_empty]
    rw [h1] at h0; exact one_ne_zero h0
  obtain ⟨p, hpP⟩ := hne
  have hp_pos : p ∈ μ.positiveSingletons := hfin.mem_toFinset.mp hpP
  have hp1 : μ {p} = 1 := le_antisymm
    (h1 ▸ measure_mono (subset_univ _))
    (hμ.one_le_apply ((Measure.mem_positiveSingletons_iff μ p).mp hp_pos))
  have hp_eq : ∀ q ∈ μ.positiveSingletons, q = p := by
    intro q hq; by_contra hqp
    have hdisj : Disjoint ({q} : Set X) {p} := disjoint_singleton.mpr hqp
    have h2 : (2 : ℝ≥0∞) ≤ μ ({q} ∪ {p}) := by
      rw [measure_union hdisj (measurableSet_singleton p)]
      have hq1 := hμ.one_le_apply ((Measure.mem_positiveSingletons_iff μ q).mp hq)
      rw [hp1]
      calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
        _ ≤ μ {q} + 1 := add_le_add hq1 le_rfl
    have hle1 : μ ({q} ∪ {p}) ≤ 1 := h1 ▸ measure_mono (subset_univ _)
    exact (by norm_num : (1 : ℝ≥0∞) < 2).not_ge (h2.trans hle1)
  refine ⟨p, ?_⟩
  rw [hsum]
  ext A hA
  rw [Measure.sum_apply _ hA]
  have hsub : Subsingleton μ.positiveSingletons := ⟨fun x y ↦
    Subtype.ext ((hp_eq x.val x.property).trans (hp_eq y.val y.property).symm)⟩
  rw [tsum_eq_single ⟨p, hp_pos⟩ (fun x hx ↦ absurd (Subsingleton.elim x _) hx)]
  simp [hp1, Measure.dirac_apply' p hA]

private lemma tendsto_lintegral_Ioc_nhdsLT {ω : Measure (ℝ × ℝ)} {B : Set ℝ} (hB : MeasurableSet B)
    {g : ℝ × ℝ → ℝ≥0∞} (_hg : Measurable g) {t : ℝ} (ht : 0 < t)
    (hfin : ∫⁻ p in Ioc (0 : ℝ) t ×ˢ B, g p ∂ω < ∞) :
    Tendsto (fun s : ℝ ↦ (∫⁻ p in Ioc (0 : ℝ) s ×ˢ B, g p ∂ω).toReal) (𝓝[<] t)
      (𝓝 (∫⁻ p in Ioo (0 : ℝ) t ×ˢ B, g p ∂ω).toReal) := by
  let μ := ω.withDensity g
  have hμ (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) : μ A = ∫⁻ p in A, g p ∂ω :=
    withDensity_apply g hA
  have hoo_fin : μ (Ioo (0 : ℝ) t ×ˢ B) < ∞ := by
    rw [hμ _ (measurableSet_Ioo.prod hB)]
    exact (lintegral_mono_set (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl)).trans_lt hfin
  let u (k : ℕ) : ℝ := t * (1 - ((k : ℝ) + 2)⁻¹)
  have hu_pos (k : ℕ) : 0 < u k :=
    mul_pos ht (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])))
  have hu_lt (k : ℕ) : u k < t := mul_lt_of_lt_one_right ht (sub_lt_self 1 (by positivity))
  have hu_mono : Monotone u := fun m n hmn ↦ mul_le_mul_of_nonneg_left
    (sub_le_sub_left (inv_anti₀ (by positivity) (by gcongr)) 1) ht.le
  have hu_lim : Tendsto u atTop (𝓝 t) := by
    simpa [u] using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).const_mul t
  let C (k : ℕ) : Set (ℝ × ℝ) := Ioc (0 : ℝ) (u k) ×ˢ B
  have hunion : ⋃ k : ℕ, C k = Ioo (0 : ℝ) t ×ˢ B := by
    ext ⟨r, y⟩; simp only [C, mem_iUnion, mem_prod, mem_Ioc, mem_Ioo]
    refine ⟨fun ⟨k, ⟨hr0, hrk⟩, hy⟩ ↦ ⟨⟨hr0, hrk.trans_lt (hu_lt k)⟩, hy⟩,
      fun ⟨⟨hr0, hrt⟩, hy⟩ ↦ ?_⟩
    obtain ⟨k, hk⟩ := (hu_lim.eventually (lt_mem_nhds hrt)).exists
    exact ⟨k, ⟨hr0, hk.le⟩, hy⟩
  have hlim_seq : Tendsto (fun k : ℕ ↦ (μ (C k)).toReal) atTop
      (𝓝 (μ (Ioo (0 : ℝ) t ×ˢ B)).toReal) := by
    have hμ_seq := tendsto_measure_iUnion_atTop (μ := μ) (s := C)
      (fun m n hmn ↦ Set.prod_mono (Ioc_subset_Ioc_right (hu_mono hmn)) Subset.rfl)
    rw [hunion] at hμ_seq
    exact (ENNReal.continuousAt_toReal hoo_fin.ne).tendsto.comp hμ_seq
  have hm_eq (s : ℝ) :
      (∫⁻ p in Ioc (0 : ℝ) s ×ˢ B, g p ∂ω).toReal = (μ (Ioc (0 : ℝ) s ×ˢ B)).toReal := by
    rw [hμ _ (measurableSet_Ioc.prod hB)]
  simp_rw [hm_eq, ← hμ _ (measurableSet_Ioo.prod hB)]
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (hlim_seq.eventually (lt_mem_nhds ha)).exists
    filter_upwards [Ioo_mem_nhdsLT (hu_lt k)] with s hs
    have hle : (μ (C k)).toReal ≤ (μ (Ioc (0 : ℝ) s ×ˢ B)).toReal :=
      ENNReal.toReal_mono ((measure_mono (Set.prod_mono (Ioc_subset_Ioc_right hs.2.le)
        Subset.rfl)).trans_lt (hμ _ (measurableSet_Ioc.prod hB) ▸ hfin)).ne
        (measure_mono (Set.prod_mono (Ioc_subset_Ioc_right hs.1.le) Subset.rfl))
    exact hk.trans_le hle
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    have hle : (μ (Ioc (0 : ℝ) s ×ˢ B)).toReal ≤ (μ (Ioo (0 : ℝ) t ×ˢ B)).toReal :=
      ENNReal.toReal_mono hoo_fin.ne (measure_mono (Set.prod_mono
        (Ioc_subset_Ioo_right hs) Subset.rfl))
    exact hle.trans_lt hb

/-- Exact jump formula for `fvPrmProcess a S` at `t > 0` on `fvPrmGood` configurations. -/
theorem pathJump_fvPrmProcess_eq_of_good (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    {t : ℝ} (ht : 0 < t) {ω : Measure (ℝ × ℝ)} (hω : fvPrmGood ω) :
    pathJump (fvPrmProcess a S · ω) t =
      (∫⁻ p in ({t} : Set ℝ) ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂ω).toReal -
        (∫⁻ p in ({t} : Set ℝ) ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂ω).toReal := by
  have hpos_lim := tendsto_lintegral_Ioc_nhdsLT (ω := ω) (hS.inter measurableSet_Ioi)
    (ENNReal.measurable_ofReal.comp measurable_snd) ht hω.pos_lintegral_lt_top
  have hneg_lim := tendsto_lintegral_Ioc_nhdsLT (ω := ω) (hS.inter measurableSet_Iio)
    (ENNReal.measurable_ofReal.comp measurable_snd.neg) ht hω.neg_lintegral_lt_top
  have hdrift_lim : Tendsto (fun s : ℝ ↦ a * s) (𝓝[<] t) (𝓝 (a * t)) :=
    (continuous_const.mul continuous_id).tendsto t |>.mono_left nhdsWithin_le_nhds
  have hleft_lim : Tendsto (fvPrmProcess a S · ω) (𝓝[<] t) (𝓝 (a * t +
      (∫⁻ p in Ioo (0 : ℝ) t ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂ω).toReal -
      (∫⁻ p in Ioo (0 : ℝ) t ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂ω).toReal)) := by
    refine ((hdrift_lim.add hpos_lim).sub hneg_lim).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    exact (fvPrmProcess_pos hS hs.1.le hω).symm
  rw [pathJump_def, fvPrmProcess_pos hS ht.le hω, pathLeftLim_eq_of_tendsto ht hleft_lim]
  have hpos_split : Ioc (0 : ℝ) t ×ˢ (S ∩ Ioi 0) =
      (Ioo (0 : ℝ) t ×ˢ (S ∩ Ioi 0)) ∪ (({t} : Set ℝ) ×ˢ (S ∩ Ioi 0)) := by
    rw [← Set.union_prod]; ext ⟨s, u⟩
    simp only [mem_prod, mem_Ioc, mem_Ioo, mem_singleton_iff, mem_union]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨(lt_or_eq_of_le h2).imp (fun h ↦ ⟨h1, h⟩) id, h3⟩,
      fun ⟨h, h3⟩ ↦ ⟨h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩) fun h1 ↦ ⟨h1 ▸ ht, h1.le⟩, h3⟩⟩
  have hneg_split : Ioc (0 : ℝ) t ×ˢ (S ∩ Iio 0) =
      (Ioo (0 : ℝ) t ×ˢ (S ∩ Iio 0)) ∪ (({t} : Set ℝ) ×ˢ (S ∩ Iio 0)) := by
    rw [← Set.union_prod]; ext ⟨s, u⟩
    simp only [mem_prod, mem_Ioc, mem_Ioo, mem_singleton_iff, mem_union]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨(lt_or_eq_of_le h2).imp (fun h ↦ ⟨h1, h⟩) id, h3⟩,
      fun ⟨h, h3⟩ ↦ ⟨h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩) fun h1 ↦ ⟨h1 ▸ ht, h1.le⟩, h3⟩⟩
  have hpos_disj : Disjoint (Ioo (0 : ℝ) t ×ˢ (S ∩ Ioi 0)) (({t} : Set ℝ) ×ˢ (S ∩ Ioi 0)) :=
    Set.disjoint_prod.mpr (Or.inl (disjoint_left.mpr fun _ h1 (h2 : _ = t) ↦ h1.2.ne h2))
  have hneg_disj : Disjoint (Ioo (0 : ℝ) t ×ˢ (S ∩ Iio 0)) (({t} : Set ℝ) ×ˢ (S ∩ Iio 0)) :=
    Set.disjoint_prod.mpr (Or.inl (disjoint_left.mpr fun _ h1 (h2 : _ = t) ↦ h1.2.ne h2))
  have hpos_fin : ∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂ω ≠ ∞ :=
    hω.pos_lintegral_lt_top.ne
  have hneg_fin : ∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂ω ≠ ∞ :=
    hω.neg_lintegral_lt_top.ne
  rw [hpos_split, lintegral_union ((measurableSet_singleton t).prod (hS.inter measurableSet_Ioi))
      hpos_disj,
    ENNReal.toReal_add (fun h ↦ hpos_fin (by rw [hpos_split, lintegral_union
        ((measurableSet_singleton t).prod (hS.inter measurableSet_Ioi)) hpos_disj, h, top_add]))
      (fun h ↦ hpos_fin (by rw [hpos_split, lintegral_union
        ((measurableSet_singleton t).prod (hS.inter measurableSet_Ioi)) hpos_disj, h, add_top])),
    hneg_split, lintegral_union ((measurableSet_singleton t).prod (hS.inter measurableSet_Iio))
      hneg_disj,
    ENNReal.toReal_add (fun h ↦ hneg_fin (by rw [hneg_split, lintegral_union
        ((measurableSet_singleton t).prod (hS.inter measurableSet_Iio)) hneg_disj, h, top_add]))
      (fun h ↦ hneg_fin (by rw [hneg_split, lintegral_union
        ((measurableSet_singleton t).prod (hS.inter measurableSet_Iio)) hneg_disj, h, add_top]))]
  ring

/-- Equality between the `SkorokhodD01.jump` functional of `fvPrmD01 a S ω` and `pathJump`. -/
theorem jump_fvPrmD01_eq_pathJump (a : ℝ) (S : Set ℝ) (ω : Measure (ℝ × ℝ)) (t : I) :
    (fvPrmD01 a S ω).jump t = pathJump (fvPrmProcess a S · ω) (t : ℝ) := by
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht0 | ht0
  · have : t = 0 := ht0.symm
    rw [this, SkorokhodD01.jump_zero, show ((0 : I) : ℝ) = 0 from rfl, pathJump_zero]
  · have hleft : (fvPrmD01 a S ω).leftLim t = pathLeftLim (fvPrmProcess a S · ω) (t : ℝ) := by
      let ι : I → ℝ := Subtype.val
      have hsub : Tendsto (fvPrmProcess a S · ω) (𝓝[<] (t : ℝ))
          (𝓝 (pathLeftLim (fvPrmProcess a S · ω) (t : ℝ))) :=
        tendsto_pathLeftLim (isCadlag_fvPrmProcess a S ω) ht0
      have hmap : Tendsto ι (𝓝[<] t) (𝓝[<] (t : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ι
          ((continuous_subtypeVal.tendsto t).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun s hs ↦ hs)
      exact (fvPrmD01 a S ω).leftLim_eq_of_tendsto_nhdsLT ht0 (hsub.comp hmap)
    rw [SkorokhodD01.jump_def, pathJump_def, hleft, fvPrmD01_apply]

/-- For a `fvPrmGood` and `fvPrmTimeSimple` configuration `ω`, every positive time `t > 0` with
a nonzero jump of `fvPrmProcess a S · ω` arises from a unique unit-mass atom `(t, u)` of `ω`
with `u ∈ S \ {0}`. -/
theorem exists_atom_of_pathJump_ne_zero {a : ℝ} {S : Set ℝ} (hS : MeasurableSet S) {t : ℝ}
    (ht : 0 < t) {ω : Measure (ℝ × ℝ)} (hω : fvPrmGood ω) (hs : fvPrmTimeSimple ω)
    (hj : pathJump (fvPrmProcess a S · ω) t ≠ 0) :
    ∃ u ∈ S, u ≠ 0 ∧ ω ({(t, u)} : Set (ℝ × ℝ)) = 1 ∧
      ω.restrict (({t} : Set ℝ) ×ˢ Set.univ) = Measure.dirac (t, u) ∧
      pathJump (fvPrmProcess a S · ω) t = u := by
  have hzero_t : ω (({t} : Set ℝ) ×ˢ ({0} : Set ℝ)) = 0 :=
    le_antisymm ((measure_mono (Set.prod_mono (singleton_subset_iff.mpr ht) Subset.rfl)).trans_eq
      hs.2.1) zero_le
  have h1 : ω (({t} : Set ℝ) ×ˢ {u : ℝ | u ≠ 0}) ≤ 1 := hs.2.2 t ht
  have huniv_eq : ω (({t} : Set ℝ) ×ˢ Set.univ) = ω (({t} : Set ℝ) ×ˢ {u : ℝ | u ≠ 0}) := by
    have hun : ({t} : Set ℝ) ×ˢ (Set.univ : Set ℝ) =
        (({t} : Set ℝ) ×ˢ ({0} : Set ℝ)) ∪ (({t} : Set ℝ) ×ˢ {u : ℝ | u ≠ 0}) := by
      ext ⟨s, u⟩; simp; tauto
    have hm_ne : MeasurableSet (({t} : Set ℝ) ×ˢ {u : ℝ | u ≠ 0}) :=
      (measurableSet_singleton t).prod (measurableSet_singleton (0 : ℝ)).compl
    rw [hun, measure_union (Set.disjoint_prod.mpr (Or.inr (by simp))) hm_ne, hzero_t, zero_add]
  have hm : ω (({t} : Set ℝ) ×ˢ {u : ℝ | u ≠ 0}) ≠ 0 := by
    intro hz
    have h0 : ω (({t} : Set ℝ) ×ˢ Set.univ) = 0 := huniv_eq.trans hz
    have hp0 : ∫⁻ p in ({t} : Set ℝ) ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂ω = 0 :=
      setLIntegral_measure_zero _ _ (le_antisymm ((measure_mono (Set.prod_mono Subset.rfl
        (subset_univ _))).trans_eq h0) zero_le)
    have hn0 : ∫⁻ p in ({t} : Set ℝ) ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂ω = 0 :=
      setLIntegral_measure_zero _ _ (le_antisymm ((measure_mono (Set.prod_mono Subset.rfl
        (subset_univ _))).trans_eq h0) zero_le)
    rw [pathJump_fvPrmProcess_eq_of_good a hS ht hω, hp0, hn0, ENNReal.toReal_zero, sub_zero] at hj
    exact hj rfl
  have heq1 : ω (({t} : Set ℝ) ×ˢ Set.univ) = 1 := by
    rcases Measure.isIntegerValued_iff.mp hs.1 (({t} : Set ℝ) ×ˢ {u : ℝ | u ≠ 0})
        ((measurableSet_singleton t).prod (measurableSet_singleton 0).compl) with ⟨m, hmeq⟩ | htop
    · have hm_pos : 0 < m := by
        by_contra! hm0; have : m = 0 := Nat.le_zero.mp hm0
        rw [this, Nat.cast_zero] at hmeq; exact hm hmeq
      have hm_le : m ≤ 1 := by exact_mod_cast (hmeq ▸ h1 : (m : ℝ≥0∞) ≤ 1)
      have hm1 : m = 1 := by omega
      rw [huniv_eq, hmeq, hm1, Nat.cast_one]
    · exfalso; exact absurd htop ((h1.trans_lt (by norm_num : (1 : ℝ≥0∞) < ∞)).ne)
  let μ := ω.restrict (({t} : Set ℝ) ×ˢ Set.univ)
  obtain ⟨p, hp⟩ := eq_dirac_of_isIntegerValued_univ_eq_one (hs.1.restrict)
    (by simpa [μ] using heq1)
  have hm_ne : MeasurableSet (({t} : Set ℝ) ×ˢ {u : ℝ | u ≠ 0}) :=
    (measurableSet_singleton t).prod (measurableSet_singleton (0 : ℝ)).compl
  have hpt : μ (({t} : Set ℝ) ×ˢ {u : ℝ | u ≠ 0}) = 1 := by
    dsimp only [μ]
    rw [Measure.restrict_apply hm_ne, Set.prod_inter_prod, inter_self, Set.inter_univ]
    exact huniv_eq.symm.trans heq1
  dsimp only [μ] at hpt
  rw [hp, Measure.dirac_apply' p hm_ne] at hpt
  have hp_mem : p ∈ ({t} : Set ℝ) ×ˢ {u : ℝ | u ≠ 0} := by
    by_contra hnot; simp [Set.indicator_of_notMem hnot] at hpt
  have hp1 : p.1 = t := hp_mem.1
  have hp2 : p.2 ≠ 0 := hp_mem.2
  classical
  have hpeq : p = (t, p.2) := Prod.ext hp1 rfl
  have hp_mass : ω {(t, p.2)} = 1 := by
    have hsub : {(t, p.2)} ⊆ ({t} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
      intro x hx; simp only [mem_singleton_iff] at hx; simp [hx]
    have hres_eq : ω {(t, p.2)} = μ {(t, p.2)} := by
      dsimp only [μ]
      rw [Measure.restrict_apply (measurableSet_singleton _), inter_eq_left.mpr hsub]
    rw [hres_eq]; dsimp only [μ]
    rw [hp, hpeq, Measure.dirac_apply' _ (measurableSet_singleton _)]; simp
  have hjump_eval : pathJump (fvPrmProcess a S · ω) t = if p.2 ∈ S then p.2 else 0 := by
    rw [pathJump_fvPrmProcess_eq_of_good a hS ht hω]
    have hres (B : Set ℝ) (hBm : MeasurableSet B) (g : ℝ × ℝ → ℝ≥0∞) :
        ∫⁻ q in ({t} : Set ℝ) ×ˢ B, g q ∂ω =
          ∫⁻ q in ({t} : Set ℝ) ×ˢ B, g q ∂Measure.dirac (t, p.2) := by
      have hmB : MeasurableSet (({t} : Set ℝ) ×ˢ B) := (measurableSet_singleton t).prod hBm
      rw [← hpeq, ← hp]
      rw [Measure.restrict_restrict hmB, Set.prod_inter_prod, inter_self, Set.inter_univ]
    rw [hres (S ∩ Ioi 0) (hS.inter measurableSet_Ioi) (fun q ↦ ENNReal.ofReal q.2),
      hres (S ∩ Iio 0) (hS.inter measurableSet_Iio) (fun q ↦ ENNReal.ofReal (-q.2)),
      setLIntegral_dirac' (f := fun q : ℝ × ℝ ↦ ENNReal.ofReal q.2) (by fun_prop)
        ((measurableSet_singleton t).prod (hS.inter measurableSet_Ioi)),
      setLIntegral_dirac' (f := fun q : ℝ × ℝ ↦ ENNReal.ofReal (-q.2)) (by fun_prop)
        ((measurableSet_singleton t).prod (hS.inter measurableSet_Iio))]
    by_cases hpS : p.2 ∈ S
    · rcases lt_trichotomy p.2 0 with hlt | hz | hgt
      · have hp1' : (t, p.2) ∉ ({t} : Set ℝ) ×ˢ (S ∩ Ioi 0) := by simp [hlt.not_gt]
        have hp2' : (t, p.2) ∈ ({t} : Set ℝ) ×ˢ (S ∩ Iio 0) := by simp [hpS, hlt]
        simp [hpS, hp1', hp2', ENNReal.toReal_ofReal (by linarith : 0 ≤ -p.2)]
      · exact absurd hz hp2
      · have hp1' : (t, p.2) ∈ ({t} : Set ℝ) ×ˢ (S ∩ Ioi 0) := by simp [hpS, hgt]
        have hp2' : (t, p.2) ∉ ({t} : Set ℝ) ×ˢ (S ∩ Iio 0) := by simp [hgt.not_gt]
        simp [hpS, hp1', hp2', ENNReal.toReal_ofReal hgt.le]
    · have hp1' : (t, p.2) ∉ ({t} : Set ℝ) ×ˢ (S ∩ Ioi 0) := by simp [hpS]
      have hp2' : (t, p.2) ∉ ({t} : Set ℝ) ×ˢ (S ∩ Iio 0) := by simp [hpS]
      simp [hpS, hp1', hp2']
  have hpS : p.2 ∈ S := by
    by_contra hnot; simp [hjump_eval, hnot] at hj
  exact ⟨p.2, hpS, hp2, hp_mass, hpeq ▸ hp, by simpa [hpS] using hjump_eval⟩

/-- On `fvPrmGood` and `fvPrmTimeSimple` configurations, every jump of `fvPrmProcess a S`
with `S ⊆ {u | |u| ≤ r}` has magnitude at most `r`. -/
theorem abs_pathJump_fvPrmProcess_le {a r : ℝ} (hr : 0 ≤ r) {S : Set ℝ} (hS : MeasurableSet S)
    (hS_bd : S ⊆ {u : ℝ | |u| ≤ r}) (t : ℝ) {ω : Measure (ℝ × ℝ)} (hω : fvPrmGood ω)
    (hs : fvPrmTimeSimple ω) : |pathJump (fvPrmProcess a S · ω) t| ≤ r := by
  by_cases ht : 0 < t
  · by_cases hj : pathJump (fvPrmProcess a S · ω) t = 0
    · simpa [hj] using hr
    · obtain ⟨u, huS, _, _, _, heq⟩ := exists_atom_of_pathJump_ne_zero hS ht hω hs hj
      exact heq ▸ hS_bd huS
  · rw [pathJump_def, pathLeftLim_of_nonpos _ (not_lt.mp ht),
      fvPrmProcess_of_nonpos _ _ (not_lt.mp ht), fvPrmProcess_zero, sub_zero, abs_zero]
    exact hr

/-- On `fvPrmGood` and `fvPrmTimeSimple` configurations, every jump of `fvPrmD01 a S ω`
with `S ⊆ {u | |u| ≤ r}` has magnitude at most `r`. -/
theorem abs_jump_fvPrmD01_le {a r : ℝ} (hr : 0 ≤ r) {S : Set ℝ} (hS : MeasurableSet S)
    (hS_bd : S ⊆ {u : ℝ | |u| ≤ r}) (t : I) {ω : Measure (ℝ × ℝ)} (hω : fvPrmGood ω)
    (hs : fvPrmTimeSimple ω) : |(fvPrmD01 a S ω).jump t| ≤ r := by
  rw [jump_fvPrmD01_eq_pathJump]; exact abs_pathJump_fvPrmProcess_le hr hS hS_bd t.val hω hs

private lemma pathJump_fvPrmProcess_eq_of_singleton_one (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    {t u : ℝ} (ht : 0 < t) (huS : u ∈ S) (hu0 : u ≠ 0) {ω : Measure (ℝ × ℝ)}
    (hω : fvPrmGood ω) (hs : fvPrmTimeSimple ω) (hω_tu : ω {(t, u)} = 1) :
    pathJump (fvPrmProcess a S · ω) t = u := by
  classical
  have h1 : ω (({t} : Set ℝ) ×ˢ {v : ℝ | v ≠ 0}) ≤ 1 := hs.2.2 t ht
  have hsub : {(t, u)} ⊆ ({t} : Set ℝ) ×ˢ {v : ℝ | v ≠ 0} := by
    intro p hp; simp only [mem_singleton_iff] at hp; simp [hp, hu0]
  have heq1 : ω (({t} : Set ℝ) ×ˢ {v : ℝ | v ≠ 0}) = 1 :=
    le_antisymm h1 (hω_tu ▸ measure_mono hsub)
  have hzero_t : ω (({t} : Set ℝ) ×ˢ ({0} : Set ℝ)) = 0 :=
    le_antisymm ((measure_mono (Set.prod_mono (singleton_subset_iff.mpr ht) Subset.rfl)).trans_eq
      hs.2.1) zero_le
  have huniv_eq : ω (({t} : Set ℝ) ×ˢ Set.univ) = 1 := by
    have hun : ({t} : Set ℝ) ×ˢ (Set.univ : Set ℝ) =
        (({t} : Set ℝ) ×ˢ ({0} : Set ℝ)) ∪ (({t} : Set ℝ) ×ˢ {v : ℝ | v ≠ 0}) := by
      ext ⟨s, v⟩; simp; tauto
    have hm_ne : MeasurableSet (({t} : Set ℝ) ×ˢ {v : ℝ | v ≠ 0}) :=
      (measurableSet_singleton t).prod (measurableSet_singleton (0 : ℝ)).compl
    rw [hun, measure_union (Set.disjoint_prod.mpr (Or.inr (by simp))) hm_ne,
      hzero_t, zero_add, heq1]
  let μ := ω.restrict (({t} : Set ℝ) ×ˢ Set.univ)
  obtain ⟨p, hp⟩ := eq_dirac_of_isIntegerValued_univ_eq_one hs.1.restrict
    (by simpa [μ] using huniv_eq)
  have hpt : μ {(t, u)} = 1 := by
    have hsub' : {(t, u)} ⊆ ({t} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
      intro x hx; simp only [mem_singleton_iff] at hx; simp [hx]
    dsimp only [μ]
    rwa [Measure.restrict_apply (measurableSet_singleton (t, u)),
      inter_eq_left.mpr hsub']
  dsimp only [μ] at hpt
  rw [hp, Measure.dirac_apply' _ (measurableSet_singleton _)] at hpt
  have hpu : p = (t, u) := by
    by_contra hne
    rw [Set.indicator_of_notMem (show p ∉ ({(t, u)} : Set (ℝ × ℝ)) from hne)] at hpt
    exact zero_ne_one hpt
  subst hpu
  rw [pathJump_fvPrmProcess_eq_of_good a hS ht hω]
  have hres (B : Set ℝ) (hBm : MeasurableSet B) (g : ℝ × ℝ → ℝ≥0∞) :
      ∫⁻ q in ({t} : Set ℝ) ×ˢ B, g q ∂ω =
        ∫⁻ q in ({t} : Set ℝ) ×ˢ B, g q ∂Measure.dirac (t, u) := by
    have hmB : MeasurableSet (({t} : Set ℝ) ×ˢ B) := (measurableSet_singleton t).prod hBm
    rw [← hp]
    rw [Measure.restrict_restrict hmB, Set.prod_inter_prod, inter_self, Set.inter_univ]
  rw [hres (S ∩ Ioi 0) (hS.inter measurableSet_Ioi),
    hres (S ∩ Iio 0) (hS.inter measurableSet_Iio),
    setLIntegral_dirac' (f := fun q : ℝ × ℝ ↦ ENNReal.ofReal q.2) (by fun_prop)
      ((measurableSet_singleton t).prod (hS.inter measurableSet_Ioi)),
    setLIntegral_dirac' (f := fun q : ℝ × ℝ ↦ ENNReal.ofReal (-q.2)) (by fun_prop)
      ((measurableSet_singleton t).prod (hS.inter measurableSet_Iio))]
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · have hp1 : (t, u) ∉ ({t} : Set ℝ) ×ˢ (S ∩ Ioi 0) := by simp [hlt.not_gt]
    have hp2 : (t, u) ∈ ({t} : Set ℝ) ×ˢ (S ∩ Iio 0) := by simp [huS, hlt]
    simp [hp1, hp2, ENNReal.toReal_ofReal (by linarith : 0 ≤ -u)]
  · exact absurd rfl hu0
  · have hp1 : (t, u) ∈ ({t} : Set ℝ) ×ˢ (S ∩ Ioi 0) := by simp [huS, hgt]
    have hp2 : (t, u) ∉ ({t} : Set ℝ) ×ˢ (S ∩ Iio 0) := by simp [hgt.not_gt]
    simp [hp1, hp2, ENNReal.toReal_ofReal hgt.le]

/-- Atomic decomposition of `(0, t] × (S ∩ {|u| > r})` for `fvPrmGood` and `fvPrmTimeSimple`
configurations: `ω.restrict ((0, t] × (S ∩ {|u| > r}))` is a finite sum of unit Dirac masses at
distinct times. -/
theorem restrict_Ioc_prod_eq_sum_dirac {S : Set ℝ} (hS : MeasurableSet S) {t r : ℝ}
    (hr : 0 < r) {ω : Measure (ℝ × ℝ)} (hω : fvPrmGood ω) (hs : fvPrmTimeSimple ω) :
    ∃ P : Finset (ℝ × ℝ),
      ω.restrict (Ioc (0 : ℝ) t ×ˢ (S ∩ {u : ℝ | r < |u|})) = ∑ p ∈ P, Measure.dirac p ∧
      (∀ p ∈ P, p ∈ Ioc (0 : ℝ) t ×ˢ (S ∩ {u : ℝ | r < |u|}) ∧ ω {p} = 1) ∧
      (∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q) := by
  let B : Set (ℝ × ℝ) := Ioc (0 : ℝ) t ×ˢ (S ∩ {u : ℝ | r < |u|})
  have hBm : MeasurableSet B :=
    measurableSet_Ioc.prod (hS.inter (measurableSet_lt measurable_const continuous_abs.measurable))
  let μ : Measure (ℝ × ℝ) := ω.restrict B
  have hμ_fin : μ Set.univ < ∞ := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (Set.prod_mono Subset.rfl inter_subset_right)).trans_lt
      (hω.measure_abs_gt_lt_top hr)
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have hμ_int : μ.IsIntegerValued := hs.1.restrict
  have hfin := positiveSingletons_finite_of_finite hμ_int
  let P : Finset (ℝ × ℝ) := hfin.toFinset
  have hP_mem : ∀ p ∈ P, p ∈ B ∧ ω {p} = 1 := by
    intro p hpP
    have hp_mem : p ∈ μ.positiveSingletons := hfin.mem_toFinset.mp hpP
    have hq_pos : 0 < μ {p} :=
      pos_iff_ne_zero.mpr ((Measure.mem_positiveSingletons_iff μ p).mp hp_mem)
    have hqB : p ∈ B := by
      by_contra hnot
      have h0 : μ {p} = 0 := by
        rw [Measure.restrict_apply (measurableSet_singleton _), disjoint_iff_inter_eq_empty.mp
          (disjoint_singleton_left.mpr hnot), measure_empty]
      exact hq_pos.ne' h0
    have hq1_le : ω {p} ≤ 1 := (measure_mono (show {p} ⊆ ({p.1} : Set ℝ) ×ˢ {u : ℝ | u ≠ 0}
      from fun x hx ↦ by
        rw [mem_singleton_iff] at hx; subst hx
        exact ⟨rfl, abs_pos.mp (hr.trans hqB.2.2)⟩)).trans (hs.2.2 p.1 hqB.1.1)
    have hμ_eq : μ {p} = ω {p} := by
      rw [Measure.restrict_apply (measurableSet_singleton _),
        inter_eq_left.mpr (singleton_subset_iff.mpr hqB)]
    exact ⟨hqB, le_antisymm hq1_le (hμ_eq ▸ hμ_int.one_le_apply hq_pos.ne')⟩
  have hμ_sum : μ = ∑ p ∈ P, Measure.dirac p := by
    ext A hA
    have htsum : (∑' i : μ.positiveSingletons, (μ {↑i} • Measure.dirac ↑i) A) =
        ∑' p : ℝ × ℝ, μ.positiveSingletons.indicator (fun p ↦ (μ {p} • Measure.dirac p) A) p :=
      tsum_subtype μ.positiveSingletons (fun p : ℝ × ℝ ↦ (μ {p} • Measure.dirac p) A)
    rw [hμ_int.eq_sum_smul_dirac, Measure.sum_apply _ hA, FunLike.coe_sum, Finset.sum_apply, htsum,
      tsum_eq_sum (s := P) fun q hq ↦
        Set.indicator_of_notMem (fun h ↦ hq (hfin.mem_toFinset.mpr h)) _]
    refine Finset.sum_congr rfl fun q hqP ↦ ?_
    have hqB := (hP_mem q hqP).1
    have hq_eq : μ {q} = ω {q} := by
      rw [Measure.restrict_apply (measurableSet_singleton _),
        inter_eq_left.mpr (singleton_subset_iff.mpr hqB)]
    rw [Set.indicator_of_mem (hfin.mem_toFinset.mp hqP), hq_eq, (hP_mem q hqP).2, one_smul]
  refine ⟨P, hμ_sum, hP_mem, fun p hp q hq hpq1 ↦ ?_⟩
  by_contra hne
  have hpB := (hP_mem p hp).1; have hqB := (hP_mem q hq).1
  have hsub : {p, q} ⊆ ({p.1} : Set ℝ) ×ˢ {u : ℝ | u ≠ 0} := by
    intro x hx; rcases hx with rfl | rfl
    · exact ⟨rfl, abs_pos.mp (hr.trans hpB.2.2)⟩
    · exact ⟨hpq1.symm, abs_pos.mp (hr.trans hqB.2.2)⟩
  have h2 : (2 : ℝ≥0∞) ≤ ω {p, q} := by
    rw [← Set.singleton_union,
      measure_union (disjoint_singleton.mpr hne) (measurableSet_singleton q),
      (hP_mem p hp).2, (hP_mem q hq).2]; norm_num
  exact (by norm_num : (1 : ℝ≥0∞) < 2).not_ge
    (h2.trans ((measure_mono hsub).trans (hs.2.2 p.1 hpB.1.1)))

private lemma jump_bij_props (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S) {r : ℝ} (hr : 0 < r)
    {ω : Measure (ℝ × ℝ)} (hω : fvPrmGood ω) (hs : fvPrmTimeSimple ω)
    {P : Finset (ℝ × ℝ)}
    (hμ_sum : ω.restrict (Ioc (0 : ℝ) 1 ×ˢ (S ∩ {u : ℝ | r < |u|})) = ∑ p ∈ P, Measure.dirac p)
    (hP_mem : ∀ p ∈ P, p ∈ Ioc (0 : ℝ) 1 ×ˢ (S ∩ {u : ℝ | r < |u|}) ∧ ω {p} = 1) :
    (∀ p ∈ P, Set.projIcc 0 1 zero_le_one p.1 ∈ (fvPrmD01 a S ω).jumpFinsetGt r) ∧
    (∀ t ∈ (fvPrmD01 a S ω).jumpFinsetGt r, ((t : ℝ), (fvPrmD01 a S ω).jump t) ∈ P) ∧
    (∀ p ∈ P,
      (((Set.projIcc 0 1 zero_le_one p.1 : I) : ℝ),
        (fvPrmD01 a S ω).jump (Set.projIcc 0 1 zero_le_one p.1)) = p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hpP
    have hpB := (hP_mem p hpP).1
    rw [SkorokhodD01.mem_jumpFinsetGt _ hr, jump_fvPrmD01_eq_pathJump]
    simp only [Set.projIcc_of_mem zero_le_one ⟨hpB.1.1.le, hpB.1.2⟩]
    rw [pathJump_fvPrmProcess_eq_of_singleton_one a hS hpB.1.1 hpB.2.1
        (abs_pos.mp (hr.trans hpB.2.2)) hω hs (by simpa using (hP_mem p hpP).2)]
    exact hpB.2.2
  · intro t ht
    rw [SkorokhodD01.mem_jumpFinsetGt _ hr, jump_fvPrmD01_eq_pathJump] at ht
    have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 fun h ↦ by
      rw [← h, pathJump_zero, abs_zero] at ht; linarith
    have hjne : pathJump (fvPrmProcess a S · ω) (t : ℝ) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at ht; linarith
    obtain ⟨u, huS, _, hω_tu, _, heq⟩ :=
      exists_atom_of_pathJump_ne_zero hS ht0 hω hs hjne
    rw [heq] at ht
    have hpB : ((t : ℝ), u) ∈ Ioc (0 : ℝ) 1 ×ˢ (S ∩ {v : ℝ | r < |v|}) :=
      ⟨⟨ht0, t.property.2⟩, huS, ht⟩
    have hμ_pos : (ω.restrict (Ioc (0 : ℝ) 1 ×ˢ (S ∩ {v : ℝ | r < |v|}))) {((t : ℝ), u)} = 1 := by
      rw [Measure.restrict_apply (measurableSet_singleton _),
        inter_eq_left.mpr (singleton_subset_iff.mpr hpB)]
      exact hω_tu
    rw [hμ_sum, FunLike.coe_sum, Finset.sum_apply] at hμ_pos
    have hmem : ((t : ℝ), u) ∈ P := by
      by_contra hnot
      have h0 : ∑ p ∈ P, Measure.dirac p {((t : ℝ), u)} = 0 := Finset.sum_eq_zero fun p hp ↦ by
        have hne : ((t : ℝ), u) ≠ p := fun h ↦ hnot (h ▸ hp)
        rw [Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_notMem (by simpa [eq_comm] using hne)]
      rw [h0] at hμ_pos; exact zero_ne_one hμ_pos
    simpa [jump_fvPrmD01_eq_pathJump, heq] using hmem
  · intro p hpP
    have hpB := (hP_mem p hpP).1
    have hproj : (Set.projIcc 0 1 zero_le_one p.1 : ℝ) = p.1 :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hpB.1.1.le, hpB.1.2⟩)
    have hjump : (fvPrmD01 a S ω).jump (Set.projIcc 0 1 zero_le_one p.1) = p.2 := by
      rw [jump_fvPrmD01_eq_pathJump, hproj]
      exact pathJump_fvPrmProcess_eq_of_singleton_one a hS hpB.1.1 hpB.2.1
        (abs_pos.mp (hr.trans hpB.2.2)) hω hs (hP_mem p hpP).2
    exact Prod.ext hproj hjump

/-- Exact jump-count correspondence on `fvPrmGood` and `fvPrmTimeSimple` configurations:
`((fvPrmD01 a S ω).jumpCountGt r : ℝ≥0∞) = ω ((0, 1] × (S ∩ {|u| > r}))`. -/
theorem jumpCountGt_fvPrmD01_eq (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S) {r : ℝ} (hr : 0 < r)
    {ω : Measure (ℝ × ℝ)} (hω : fvPrmGood ω) (hs : fvPrmTimeSimple ω) :
    ((fvPrmD01 a S ω).jumpCountGt r : ℝ≥0∞) = ω (Ioc (0 : ℝ) 1 ×ˢ (S ∩ {u : ℝ | r < |u|})) := by
  obtain ⟨P, hμ_sum, hP_mem, _⟩ :=
    restrict_Ioc_prod_eq_sum_dirac hS (t := 1) hr hω hs
  have hωB : ω (Ioc (0 : ℝ) 1 ×ˢ (S ∩ {u : ℝ | r < |u|})) = P.card := by
    have h1 : ω.restrict (Ioc (0 : ℝ) 1 ×ˢ (S ∩ {u : ℝ | r < |u|})) Set.univ =
        ω (Ioc (0 : ℝ) 1 ×ˢ (S ∩ {u : ℝ | r < |u|})) := by simp
    rw [← h1, hμ_sum, FunLike.coe_sum, Finset.sum_apply]
    simp
  rw [hωB, SkorokhodD01.jumpCountGt_def]
  congr 1
  obtain ⟨h1, h2, h3⟩ := jump_bij_props a hS hr hω hs hμ_sum hP_mem
  have hbij : ((fvPrmD01 a S ω).jumpFinsetGt r).card = P.card :=
    Finset.card_nbij' (fun t : I ↦ ((t : ℝ), (fvPrmD01 a S ω).jump t))
      (fun p : ℝ × ℝ ↦ Set.projIcc 0 1 zero_le_one p.1)
      (fun t ht ↦ h2 t ht) (fun p hp ↦ h1 p hp) (fun t _ ↦ Set.projIcc_val zero_le_one t)
      (fun p hp ↦ h3 p hp)
  exact_mod_cast hbij

/-- Under `fvPrmLaw ν`, the jump count `(fvPrmD01 a S ω).jumpCountGt r` has a Poisson distribution
with rate `ν (S ∩ {u | r < |u|})`. -/
theorem hasLaw_jumpCountGt_fvPrmD01 {ν : Measure ℝ} [SigmaFinite ν]
    (hν : IsFiniteVariationLevyMeasure ν) (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    {r : ℝ} (hr : 0 < r) :
    HasLaw (fun ω : Measure (ℝ × ℝ) ↦ (fvPrmD01 a S ω).jumpCountGt r)
      (poissonMeasure (ν (S ∩ {u : ℝ | r < |u|})).toNNReal) (fvPrmLaw ν) := by
  let B : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ (S ∩ {u : ℝ | r < |u|})
  have hBm : MeasurableSet B :=
    measurableSet_Ioc.prod (hS.inter (measurableSet_lt measurable_const continuous_abs.measurable))
  have hν_fin : ν (S ∩ {u : ℝ | r < |u|}) < ∞ :=
    (measure_mono ((Set.inter_subset_right (s := S)).trans
      (show {u : ℝ | r < |u|} ⊆ {u : ℝ | r ≤ ‖u‖} from fun u (hu : r < |u|) ↦ by
        change r ≤ ‖u‖; rw [Real.norm_eq_abs]; exact hu.le))).trans_lt
      (hν.1.measure_norm_ge_lt_top hr)
  have hΛ_eq : fvPrmIntensity ν B = ν (S ∩ {u : ℝ | r < |u|}) := by
    rw [fvPrmIntensity_def, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_one, one_mul]
  have hΛ_fin : fvPrmIntensity ν B < ∞ := hΛ_eq ▸ hν_fin
  have hfloor := (isPoissonRandomMeasure_fvPrmLaw ν).hasLaw_natFloor hBm hΛ_fin
  rw [hΛ_eq] at hfloor
  have hm : Measurable (fun ω : Measure (ℝ × ℝ) ↦ (fvPrmD01 a S ω).jumpCountGt r) :=
    (SkorokhodD01.measurable_jumpCountGt hr).comp (measurable_fvPrmD01 a S)
  have hae : (fun ω : Measure (ℝ × ℝ) ↦ ⌊(ω B).toNNReal⌋₊) =ᵐ[fvPrmLaw ν]
      fun ω ↦ (fvPrmD01 a S ω).jumpCountGt r := by
    filter_upwards [ae_fvPrmGood hν, ae_fvPrmTimeSimple hν.1] with ω hω hs
    rw [← jumpCountGt_fvPrmD01_eq a hS hr hω hs]
    simp
  exact ⟨hm.aemeasurable, (Measure.map_congr hae.symm).trans hfloor.map_eq⟩

/-- Atomic Dirac decomposition of `ω.restrict (Ioc 0 1 ×ˢ (S ∩ {|u| > r}))` indexed explicitly by
the path jump times `(fvPrmD01 a S ω).jumpFinsetGt r`. -/
theorem restrict_Ioc_one_eq_sum_dirac_jumpFinsetGt (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    {r : ℝ} (hr : 0 < r) {ω : Measure (ℝ × ℝ)} (hω : fvPrmGood ω) (hs : fvPrmTimeSimple ω) :
    ω.restrict (Ioc (0 : ℝ) 1 ×ˢ (S ∩ {u : ℝ | r < |u|})) =
      ∑ t ∈ (fvPrmD01 a S ω).jumpFinsetGt r,
        Measure.dirac ((t : ℝ), (fvPrmD01 a S ω).jump t) := by
  obtain ⟨P, hμ_sum, hP_mem, _⟩ := restrict_Ioc_prod_eq_sum_dirac hS (t := 1) hr hω hs
  obtain ⟨h1, h2, h3⟩ := jump_bij_props a hS hr hω hs hμ_sum hP_mem
  rw [hμ_sum]
  exact Finset.sum_nbij' (fun p : ℝ × ℝ ↦ Set.projIcc 0 1 zero_le_one p.1)
    (fun t : I ↦ ((t : ℝ), (fvPrmD01 a S ω).jump t))
    (fun p hp ↦ h1 p hp) (fun t ht ↦ h2 t ht) (fun p hp ↦ h3 p hp)
    (fun t _ ↦ Set.projIcc_val zero_le_one t)
    fun p hp ↦ congrArg Measure.dirac (h3 p hp).symm

private lemma lintegral_finset_sum_dirac {ι X : Type*} [MeasurableSpace X] (F : Finset ι)
    (p : ι → X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(∑ i ∈ F, Measure.dirac (p i)) = ∑ i ∈ F, f (p i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lintegral_add_measure, lintegral_dirac' _ hf, ih,
      Finset.sum_insert ha]

/-- Exact drift-plus-jump-sum path representation of `fvPrmD01 a S ω` when `S ⊆ {u | r < |u|}`
(`0 < r`) on `fvPrmGood` and `fvPrmTimeSimple` configurations. -/
theorem fvPrmD01_eq_sum_jump (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S) {r : ℝ} (hr : 0 < r)
    (hS_bd : S ⊆ {u : ℝ | r < |u|}) {ω : Measure (ℝ × ℝ)} (hω : fvPrmGood ω)
    (hs : fvPrmTimeSimple ω) (t : I) :
    fvPrmD01 a S ω t =
      a * (t : ℝ) +
        ∑ s ∈ (fvPrmD01 a S ω).jumpFinsetGt r, if s ≤ t then (fvPrmD01 a S ω).jump s else 0 := by
  have hS_eq : S ∩ {u : ℝ | r < |u|} = S := inter_eq_left.mpr hS_bd
  have hres := restrict_Ioc_one_eq_sum_dirac_jumpFinsetGt a hS hr hω hs
  rw [hS_eq] at hres
  let F := (fvPrmD01 a S ω).jumpFinsetGt r
  have hj_mem : ∀ s ∈ F, (fvPrmD01 a S ω).jump s ∈ S ∧ 0 < (s : ℝ) ∧
      (fvPrmD01 a S ω).jump s ≠ 0 := by
    intro s hsF
    have hgt : r < |(fvPrmD01 a S ω).jump s| := (SkorokhodD01.mem_jumpFinsetGt _ hr s).mp hsF
    have hj_ne : pathJump (fvPrmProcess a S · ω) (s : ℝ) ≠ 0 := by
      rw [← jump_fvPrmD01_eq_pathJump]; intro h0; rw [h0, abs_zero] at hgt; linarith
    have hs0 : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 fun h ↦ by
      have : s = 0 := Subtype.ext h.symm
      rw [this, show ((0 : I) : ℝ) = 0 from rfl, pathJump_zero] at hj_ne; exact hj_ne rfl
    obtain ⟨u, huS, hu0, _, _, heq⟩ := exists_atom_of_pathJump_ne_zero hS hs0 hω hs hj_ne
    rw [jump_fvPrmD01_eq_pathJump, heq]
    exact ⟨huS, hs0, hu0⟩
  have hsub_pos : Ioc (0 : ℝ) (t : ℝ) ×ˢ (S ∩ Ioi 0) ⊆ Ioc (0 : ℝ) 1 ×ˢ S :=
    Set.prod_mono (Ioc_subset_Ioc_right t.property.2) inter_subset_left
  have hsub_neg : Ioc (0 : ℝ) (t : ℝ) ×ˢ (S ∩ Iio 0) ⊆ Ioc (0 : ℝ) 1 ×ˢ S :=
    Set.prod_mono (Ioc_subset_Ioc_right t.property.2) inter_subset_left
  have hm_pos : MeasurableSet (Ioc (0 : ℝ) (t : ℝ) ×ˢ (S ∩ Ioi 0)) :=
    measurableSet_Ioc.prod (hS.inter measurableSet_Ioi)
  have hm_neg : MeasurableSet (Ioc (0 : ℝ) (t : ℝ) ×ˢ (S ∩ Iio 0)) :=
    measurableSet_Ioc.prod (hS.inter measurableSet_Iio)
  have hpos_int :
      (∫⁻ p in Ioc (0 : ℝ) (t : ℝ) ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂ω).toReal =
        ∑ s ∈ F, if s ≤ t ∧ 0 < (fvPrmD01 a S ω).jump s then (fvPrmD01 a S ω).jump s else 0 := by
    rw [← inter_eq_left.mpr hsub_pos, ← Measure.restrict_restrict hm_pos, hres]
    rw [← lintegral_indicator hm_pos]
    have hg : Measurable ((Ioc (0 : ℝ) (t : ℝ) ×ˢ (S ∩ Ioi 0)).indicator
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2)) :=
      (ENNReal.measurable_ofReal.comp measurable_snd).indicator hm_pos
    rw [lintegral_finset_sum_dirac F (fun s ↦ ((s : ℝ), (fvPrmD01 a S ω).jump s)) hg,
      ENNReal.toReal_sum fun s _ ↦ by
        by_cases h : ((s : ℝ), (fvPrmD01 a S ω).jump s) ∈ Ioc (0 : ℝ) (t : ℝ) ×ˢ (S ∩ Ioi 0)
        · simp [h]
        · simp [h]]
    refine Finset.sum_congr rfl fun s hsF ↦ ?_
    obtain ⟨hjS, hs0, _⟩ := hj_mem s hsF
    by_cases hcond : s ≤ t ∧ 0 < (fvPrmD01 a S ω).jump s
    · have hmem : ((s : ℝ), (fvPrmD01 a S ω).jump s) ∈ Ioc (0 : ℝ) (t : ℝ) ×ˢ (S ∩ Ioi 0) :=
        ⟨⟨hs0, hcond.1⟩, hjS, hcond.2⟩
      simp [hcond, hmem, ENNReal.toReal_ofReal hcond.2.le]
    · have hnot : ((s : ℝ), (fvPrmD01 a S ω).jump s) ∉ Ioc (0 : ℝ) (t : ℝ) ×ˢ (S ∩ Ioi 0) := by
        intro hmem; exact hcond ⟨hmem.1.2, hmem.2.2⟩
      simp [hcond, hnot]
  have hneg_int :
      (∫⁻ p in Ioc (0 : ℝ) (t : ℝ) ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂ω).toReal =
        ∑ s ∈ F,
          if s ≤ t ∧ (fvPrmD01 a S ω).jump s < 0 then -((fvPrmD01 a S ω).jump s) else 0 := by
    rw [← inter_eq_left.mpr hsub_neg, ← Measure.restrict_restrict hm_neg, hres]
    rw [← lintegral_indicator hm_neg]
    have hg : Measurable ((Ioc (0 : ℝ) (t : ℝ) ×ˢ (S ∩ Iio 0)).indicator
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (-p.2))) :=
      (ENNReal.measurable_ofReal.comp measurable_snd.neg).indicator hm_neg
    rw [lintegral_finset_sum_dirac F (fun s ↦ ((s : ℝ), (fvPrmD01 a S ω).jump s)) hg,
      ENNReal.toReal_sum fun s _ ↦ by
        by_cases h : ((s : ℝ), (fvPrmD01 a S ω).jump s) ∈ Ioc (0 : ℝ) (t : ℝ) ×ˢ (S ∩ Iio 0)
        · simp [h]
        · simp [h]]
    refine Finset.sum_congr rfl fun s hsF ↦ ?_
    obtain ⟨hjS, hs0, _⟩ := hj_mem s hsF
    by_cases hcond : s ≤ t ∧ (fvPrmD01 a S ω).jump s < 0
    · have hmem : ((s : ℝ), (fvPrmD01 a S ω).jump s) ∈ Ioc (0 : ℝ) (t : ℝ) ×ˢ (S ∩ Iio 0) :=
        ⟨⟨hs0, hcond.1⟩, hjS, hcond.2⟩
      simp [hcond, hmem, ENNReal.toReal_ofReal
        (by linarith [hcond.2] : 0 ≤ -(fvPrmD01 a S ω).jump s)]
    · have hnot : ((s : ℝ), (fvPrmD01 a S ω).jump s) ∉ Ioc (0 : ℝ) (t : ℝ) ×ˢ (S ∩ Iio 0) := by
        intro hmem; exact hcond ⟨hmem.1.2, hmem.2.2⟩
      simp [hcond, hnot]
  rw [fvPrmD01_apply, fvPrmProcess_pos hS t.property.1 hω, hpos_int, hneg_int, add_sub_assoc]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s hsF ↦ ?_
  obtain ⟨_, _, hjne⟩ := hj_mem s hsF
  by_cases hst : s ≤ t
  · rcases lt_trichotomy ((fvPrmD01 a S ω).jump s) 0 with hlt | heq0 | hgt
    · simp [hst, hlt, hlt.not_gt]
    · exact absurd heq0 hjne
    · simp [hst, hgt, hgt.not_gt]
  · simp [hst]

end JumpsAndAtomic

end ProbabilityTheory
