module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Real

/-!
# Multiplicity-Two Interval Coverings and Quadratic Norm Sublevel Ratios

This module develops two pieces of one-dimensional real-variable covering geometry in Lean with
standard axioms:

1. **Multiplicity-two interval subcover pruning and measure-ratio transfer**:
   On any `[LinearOrder α]`, every finite family of closed intervals `Set.Icc (l i) (u i)` or open
   intervals `Set.Ioo (l i) (u i)` admits a subfamily with the exact same union and pointwise
   covering multiplicity at most `2`. Combined with a general `lintegral` multiplicity bound and
   inner regularity of Lebesgue measure on `ℝ`, any (possibly uncountable) open-interval cover of
   measurable `E ⊆ ℝ` with local ratios `volume.real (E ∩ I_i) ≤ c * volume.real (D ∩ I_i)`
   transfers to `volume.real E ≤ 2 * c * volume.real D` (and `2 * c * (b - a)` on `Set.Icc a b`).
2. **Quadratic norm sublevel intervals and endpoint ratio bounds**:
   In any real inner product space `E`, `quadSublevelClosed x y t R` and `quadSublevelOpen x y t r`
   are governed by `quadDiscriminant x y C`, `quadLeftRoot x y t C`, and `quadRightRoot x y t C`.
   For `y ≠ 0`, they coincide with `Set.Icc` and `Set.Ioo` between the roots, have Lebesgue
   measure at most `2 * C / ‖y‖`, and satisfy non-strict and strict endpoint-intersection measure
   ratio bounds whenever an endpoint of the outer interval lies in `Set.Icc a b`.
3. **Sharpness and non-vacuity witnesses**:
   A three-interval cover pruned to multiplicity `≤ 2`, a two-interval sharpness witness refuting
   multiplicity `1` on `[0, 3]`, and a `EuclideanSpace ℝ (Fin 2)` quadratic sublevel witness.

## Main declarations

- `MeasureTheory.exists_subset_biUnion_eq_and_card_le_two_Icc`,
  `MeasureTheory.exists_subset_biUnion_eq_and_card_le_two_Ioo`
- `MeasureTheory.sum_measure_inter_le_mul`,
  `MeasureTheory.sum_measureReal_inter_Ioo_le_two_mul`,
  `MeasureTheory.sum_measureReal_inter_Icc_le_two_mul_of_Ioo`,
  `MeasureTheory.sum_measureReal_inter_Icc_le_two_mul`
- `MeasureTheory.measure_le_two_mul_of_forall_mem_Ioo_cover_Ioo`,
  `MeasureTheory.measureReal_le_two_mul_of_forall_mem_Ioo_cover`,
  `MeasureTheory.measureReal_le_two_mul_of_forall_mem_Ioo_cover_Ioo`,
  `MeasureTheory.measureReal_le_two_mul_sub_of_forall_mem_Ioo_cover`,
  `MeasureTheory.measureReal_le_two_mul_sub_of_forall_mem_Ioo_cover_Ioo`
- `MeasureTheory.quadSublevelClosed`, `MeasureTheory.quadSublevelOpen`,
  `MeasureTheory.quadDiscriminant`, `MeasureTheory.quadLeftRoot`, `MeasureTheory.quadRightRoot`
- `MeasureTheory.quadDiscriminant_zero_nonpos`, `MeasureTheory.quadDiscriminant_eq_add`,
  `MeasureTheory.quadSublevelClosed_eq_Icc`, `MeasureTheory.quadRightRoot_sub_quadLeftRoot`,
  `MeasureTheory.quadLeftRoot_le_quadRightRoot`,
  `MeasureTheory.quadRightRoot_sub_quadLeftRoot_le`,
  `MeasureTheory.measureReal_quadSublevelClosed_le`,
  `MeasureTheory.measureReal_quadSublevelClosed_le_of_le_norm`,
  `MeasureTheory.quadSublevelOpen_eq_Ioo`,
  `MeasureTheory.mem_quadSublevelOpen_self_and_discriminant_pos`
- `MeasureTheory.measureReal_quadSublevelOpen_inter_Icc_le`,
  `MeasureTheory.measureReal_quadSublevelOpen_inter_Icc_lt`
- `MeasureTheory.exists_intervalSubcover_three_pruned_witness`,
  `MeasureTheory.not_exists_intervalSubcover_card_le_one_witness`,
  `MeasureTheory.exists_quadSublevel_euclidean_fin_two_witness`

## References

* Michael Landrigan, Matthew Powell, *Fine dimensional properties of spectral measures*,
  arXiv:2107.10883 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal RealInnerProductSpace
open Set

namespace MeasureTheory

/-! ### Multiplicity-two finite interval subcover pruning -/

section IntervalPruning

variable {ι α : Type*} [LinearOrder α]

private lemma exists_subset_biUnion_eq_and_card_le_two_aux
    (l u : ι → α) (I : ι → Set α) [∀ x i, Decidable (x ∈ I i)]
    (habsorb : ∀ x₀ i₁ i₂ j, x₀ ∈ I i₁ → x₀ ∈ I i₂ → l i₁ ≤ l j → u j ≤ u i₂ →
      I j ⊆ I i₁ ∪ I i₂)
    (F : Finset ι) :
    ∃ G ⊆ F, (⋃ i ∈ G, I i) = (⋃ i ∈ F, I i) ∧
      ∀ x : α, ({i ∈ G | x ∈ I i}).card ≤ 2 := by
  classical
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    by_cases hmult : ∀ x : α, ({i ∈ F | x ∈ I i}).card ≤ 2
    · exact ⟨F, Finset.Subset.refl F, rfl, hmult⟩
    · push Not at hmult
      rcases hmult with ⟨x₀, hx₀⟩
      set S : Finset ι := {i ∈ F | x₀ ∈ I i}
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i₁, hi₁S, hi₁_min⟩ := Finset.exists_min_image S l hS_ne
      obtain ⟨i₂, hi₂S, hi₂_max⟩ := Finset.exists_max_image S u hS_ne
      have hdiff_ne : (S \ ({i₁, i₂} : Finset ι)).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have := (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)).trans
          Finset.card_le_two
        omega
      obtain ⟨j, hj_sdiff⟩ := hdiff_ne
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hj_sdiff
      rcases hj_sdiff with ⟨hjS, hj_ne⟩
      push Not at hj_ne
      have hIj_sub : I j ⊆ I i₁ ∪ I i₂ :=
        habsorb x₀ i₁ i₂ j (Finset.mem_filter.mp hi₁S).2 (Finset.mem_filter.mp hi₂S).2
          (hi₁_min j hjS) (hi₂_max j hjS)
      obtain ⟨G, hGF', hG_union, hG_mult⟩ :=
        ih (F.erase j).card (hn ▸ Finset.card_erase_lt_of_mem (Finset.mem_filter.mp hjS).1)
          (F.erase j) rfl
      refine ⟨G, hGF'.trans (Finset.erase_subset j F), ?_, hG_mult⟩
      rw [hG_union]
      refine Subset.antisymm (biUnion_subset_biUnion_left (Finset.erase_subset j F))
        (iUnion₂_subset fun i hiF ↦ ?_)
      by_cases hij : i = j
      · subst hij
        exact hIj_sub.trans (union_subset
          (subset_biUnion_of_mem (Finset.mem_erase.mpr
            ⟨Ne.symm hj_ne.1, (Finset.mem_filter.mp hi₁S).1⟩))
          (subset_biUnion_of_mem (Finset.mem_erase.mpr
            ⟨Ne.symm hj_ne.2, (Finset.mem_filter.mp hi₂S).1⟩)))
      · exact subset_biUnion_of_mem (Finset.mem_erase.mpr ⟨hij, hiF⟩)

/-- **Exact multiplicity-two pruning of a finite closed-interval cover.**
On any linearly ordered type `α`, every finite family of closed intervals `Set.Icc (l i) (u i)`
admits a subfamily `G ⊆ F` with the exact same union and pointwise multiplicity at most `2`. -/
theorem exists_subset_biUnion_eq_and_card_le_two_Icc
    (F : Finset ι) (l u : ι → α) :
    ∃ G ⊆ F, (⋃ i ∈ G, Icc (l i) (u i)) = (⋃ i ∈ F, Icc (l i) (u i)) ∧
      ∀ x : α, ({i ∈ G | x ∈ Icc (l i) (u i)}).card ≤ 2 := by
  refine exists_subset_biUnion_eq_and_card_le_two_aux l u (fun i ↦ Icc (l i) (u i))
    (fun x₀ _ _ _ hi₁ hi₂ hle_l hle_u y hy ↦ ?_) F
  rcases le_total y x₀ with hyx | hxy
  · exact Or.inl ⟨hle_l.trans hy.1, hyx.trans hi₁.2⟩
  · exact Or.inr ⟨hi₂.1.trans hxy, hy.2.trans hle_u⟩

/-- **Exact multiplicity-two pruning of a finite open-interval cover.**
On any linearly ordered type `α`, every finite family of open intervals `Set.Ioo (l i) (u i)`
admits a subfamily `G ⊆ F` with the exact same union and pointwise multiplicity at most `2`. -/
theorem exists_subset_biUnion_eq_and_card_le_two_Ioo
    (F : Finset ι) (l u : ι → α) :
    ∃ G ⊆ F, (⋃ i ∈ G, Ioo (l i) (u i)) = (⋃ i ∈ F, Ioo (l i) (u i)) ∧
      ∀ x : α, ({i ∈ G | x ∈ Ioo (l i) (u i)}).card ≤ 2 := by
  refine exists_subset_biUnion_eq_and_card_le_two_aux l u (fun i ↦ Ioo (l i) (u i))
    (fun x₀ _ _ _ hi₁ hi₂ hle_l hle_u y hy ↦ ?_) F
  rcases le_total y x₀ with hyx | hxy
  · exact Or.inl ⟨lt_of_le_of_lt hle_l hy.1, lt_of_le_of_lt hyx hi₁.2⟩
  · exact Or.inr ⟨lt_of_lt_of_le hi₂.1 hxy, lt_of_lt_of_le hy.2 hle_u⟩

end IntervalPruning

/-! ### Finite-sum measure bounds under bounded multiplicity -/

section MultiplicityMeasureSum

/-- **Finite-sum measure bound under bounded pointwise multiplicity.**
For any measure `μ` on `α`, any set `D : Set α`, any finite family of measurable sets `A i`
(`i ∈ G`), and any `k : ℕ`, if every `x : α` belongs to at most `k` sets `A i`, then
`∑ i ∈ G, μ (D ∩ A i) ≤ k * μ D`. -/
theorem sum_measure_inter_le_mul {ι α : Type*} [MeasurableSpace α] (μ : Measure α)
    (G : Finset ι) (A : ι → Set α) [∀ x i, Decidable (x ∈ A i)]
    (hA : ∀ i ∈ G, MeasurableSet (A i)) (D : Set α) {k : ℕ}
    (hmult : ∀ x : α, ({i ∈ G | x ∈ A i}).card ≤ k) :
    ∑ i ∈ G, μ (D ∩ A i) ≤ (k : ℝ≥0∞) * μ D := by
  have hsum : ∑ i ∈ G, μ (D ∩ A i) =
      ∫⁻ x, (∑ i ∈ G, (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ∂(μ.restrict D) := by
    rw [lintegral_finsetSum _ fun i hi ↦ measurable_const.indicator (hA i hi)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [lintegral_indicator (hA i hi), setLIntegral_one, Measure.restrict_apply (hA i hi),
      inter_comm]
  rw [hsum]
  calc
    ∫⁻ x, (∑ i ∈ G, (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ∂(μ.restrict D)
        ≤ ∫⁻ _x, (k : ℝ≥0∞) ∂(μ.restrict D) := lintegral_mono fun x ↦ by
          have hind : ∑ i ∈ G, (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) x =
              (({i ∈ G | x ∈ A i}).card : ℝ≥0∞) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hx : x ∈ A i <;> simp [Set.indicator, hx]
          exact hind ▸ Nat.cast_le.mpr (hmult x)
    _ = (k : ℝ≥0∞) * μ D := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]

private lemma volume_inter_Icc_eq_Ioo (D : Set ℝ) (a b : ℝ) :
    volume (D ∩ Icc a b) = volume (D ∩ Ioo a b) :=
  measure_congr (ae_eq_set_inter .rfl Ioo_ae_eq_Icc.symm)

/-- **Finite-sum Lebesgue `Measure.real` bound for multiplicity-two open intervals.** -/
theorem sum_measureReal_inter_Ioo_le_two_mul {ι : Type*}
    (G : Finset ι) (l u : ι → ℝ) {D : Set ℝ} (hD_fin : volume D ≠ ⊤)
    (hmult : ∀ x : ℝ, ({i ∈ G | x ∈ Ioo (l i) (u i)}).card ≤ 2) :
    ∑ i ∈ G, volume.real (D ∩ Ioo (l i) (u i)) ≤ 2 * volume.real D := by
  have hle := sum_measure_inter_le_mul (volume : Measure ℝ) G (fun i ↦ Ioo (l i) (u i))
    (fun _ _ ↦ measurableSet_Ioo) D hmult
  have hfin : ∀ i ∈ G, volume (D ∩ Ioo (l i) (u i)) ≠ ⊤ := fun i _ ↦
    ne_top_of_le_ne_top hD_fin (measure_mono inter_subset_left)
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hD_fin) hle
  rw [ENNReal.toReal_sum hfin, ENNReal.toReal_mul] at htoReal
  simpa [Measure.real] using htoReal

/-- **Finite-sum Lebesgue `Measure.real` bound for closed intervals with multiplicity-two
interiors.** -/
theorem sum_measureReal_inter_Icc_le_two_mul_of_Ioo {ι : Type*}
    (G : Finset ι) (l u : ι → ℝ) {D : Set ℝ} (hD_fin : volume D ≠ ⊤)
    (hmult : ∀ x : ℝ, ({i ∈ G | x ∈ Ioo (l i) (u i)}).card ≤ 2) :
    ∑ i ∈ G, volume.real (D ∩ Icc (l i) (u i)) ≤ 2 * volume.real D := by
  have heq : ∑ i ∈ G, volume.real (D ∩ Icc (l i) (u i)) =
      ∑ i ∈ G, volume.real (D ∩ Ioo (l i) (u i)) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Measure.real, volume_inter_Icc_eq_Ioo]
  rw [heq]
  exact sum_measureReal_inter_Ioo_le_two_mul G l u hD_fin hmult

/-- **Finite-sum Lebesgue `Measure.real` bound for multiplicity-two closed intervals.** -/
theorem sum_measureReal_inter_Icc_le_two_mul {ι : Type*}
    (G : Finset ι) (l u : ι → ℝ) {D : Set ℝ} (hD_fin : volume D ≠ ⊤)
    (hmult : ∀ x : ℝ, ({i ∈ G | x ∈ Icc (l i) (u i)}).card ≤ 2) :
    ∑ i ∈ G, volume.real (D ∩ Icc (l i) (u i)) ≤ 2 * volume.real D :=
  sum_measureReal_inter_Icc_le_two_mul_of_Ioo G l u hD_fin fun x ↦
    (Finset.card_le_card fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, Ioo_subset_Icc_self hi.2⟩).trans (hmult x)

end MultiplicityMeasureSum

/-! ### Global measure-ratio transfer from open-interval covers -/

section OpenIntervalCoverTransfer

/-- **Global `ℝ≥0∞` measure-ratio transfer from an arbitrary open-interval cover on `ℝ`.**
If `E : Set ℝ` is measurable and every `x ∈ E` belongs to an open interval `Set.Ioo (l i) (u i)`
with `volume (E ∩ Set.Ioo (l i) (u i)) ≤ c * volume (D ∩ Set.Ioo (l i) (u i))`, then
`volume E ≤ 2 * c * volume D`. No finiteness assumption on `E` or `D` is required. -/
theorem measure_le_two_mul_of_forall_mem_Ioo_cover_Ioo {ι : Type*}
    {D E : Set ℝ} (hE : MeasurableSet E) {c : ℝ≥0∞} (l u : ι → ℝ)
    (hcov : ∀ x ∈ E, ∃ i : ι, x ∈ Ioo (l i) (u i) ∧
      volume (E ∩ Ioo (l i) (u i)) ≤ c * volume (D ∩ Ioo (l i) (u i))) :
    volume E ≤ 2 * c * volume D := by
  rw [hE.measure_eq_iSup_isCompact]
  refine iSup₂_le fun K hKE ↦ iSup_le fun hKc ↦ ?_
  classical
  let J : Set ι := {i : ι | volume (E ∩ Ioo (l i) (u i)) ≤ c * volume (D ∩ Ioo (l i) (u i))}
  obtain ⟨F₀, hKF₀⟩ := hKc.elim_finite_subcover (fun i : J ↦ Ioo (l i.val) (u i.val))
    (fun _ ↦ isOpen_Ioo) fun x hxK ↦ by
      obtain ⟨i, hxi, hratio⟩ := hcov x (hKE hxK)
      exact mem_iUnion.mpr ⟨⟨i, hratio⟩, hxi⟩
  let F : Finset ι := F₀.image Subtype.val
  have hF_mem : ∀ i ∈ F, i ∈ J := fun i hiF ↦ by
    rcases Finset.mem_image.mp hiF with ⟨j, _, rfl⟩; exact j.property
  have hKF : K ⊆ ⋃ i ∈ F, Ioo (l i) (u i) := fun x hxK ↦ by
    rcases mem_iUnion₂.mp (hKF₀ hxK) with ⟨j, hjF₀, hxj⟩
    exact mem_iUnion₂.mpr ⟨j.val, Finset.mem_image_of_mem Subtype.val hjF₀, hxj⟩
  obtain ⟨G, hGF, hG_union, hG_mult⟩ := exists_subset_biUnion_eq_and_card_le_two_Ioo F l u
  have hKG : K ⊆ ⋃ i ∈ G, (E ∩ Ioo (l i) (u i)) := fun x hxK ↦ by
    rcases mem_iUnion₂.mp (hG_union.symm ▸ hKF hxK) with ⟨i, hiG, hxi⟩
    exact mem_iUnion₂.mpr ⟨i, hiG, hKE hxK, hxi⟩
  calc
    volume K ≤ volume (⋃ i ∈ G, (E ∩ Ioo (l i) (u i))) := measure_mono hKG
    _ ≤ ∑ i ∈ G, volume (E ∩ Ioo (l i) (u i)) := measure_biUnion_finset_le G _
    _ ≤ ∑ i ∈ G, c * volume (D ∩ Ioo (l i) (u i)) :=
          Finset.sum_le_sum fun i hiG ↦ hF_mem i (hGF hiG)
    _ = c * ∑ i ∈ G, volume (D ∩ Ioo (l i) (u i)) := (Finset.mul_sum _ _ _).symm
    _ ≤ c * ((2 : ℕ) * volume D) := by
          gcongr
          exact sum_measure_inter_le_mul (volume : Measure ℝ) G (fun i ↦ Ioo (l i) (u i))
            (fun _ _ ↦ measurableSet_Ioo) D hG_mult
    _ = 2 * c * volume D := by rw [Nat.cast_ofNat, mul_left_comm, mul_assoc]

/-- **Global `Measure.real` ratio transfer from an arbitrary open-interval cover (`Set.Ioo`).**
Let `D E : Set ℝ` with `volume D ≠ ⊤`, `MeasurableSet E`, `volume E ≠ ⊤`, and `0 ≤ c`. Local
open-interval measure ratios along an open-interval cover of `E` yield
`volume.real E ≤ 2 * c * volume.real D`. -/
theorem measureReal_le_two_mul_of_forall_mem_Ioo_cover_Ioo {ι : Type*}
    {D E : Set ℝ} (hD_fin : volume D ≠ ⊤) (hE : MeasurableSet E) (hE_fin : volume E ≠ ⊤)
    {c : ℝ} (hc : 0 ≤ c) (l u : ι → ℝ)
    (hcov : ∀ x ∈ E, ∃ i : ι, x ∈ Ioo (l i) (u i) ∧
      volume.real (E ∩ Ioo (l i) (u i)) ≤ c * volume.real (D ∩ Ioo (l i) (u i))) :
    volume.real E ≤ 2 * c * volume.real D := by
  have hcov' : ∀ x ∈ E, ∃ i : ι, x ∈ Ioo (l i) (u i) ∧
      volume (E ∩ Ioo (l i) (u i)) ≤ ENNReal.ofReal c * volume (D ∩ Ioo (l i) (u i)) := by
    intro x hx
    obtain ⟨i, hxi, hle⟩ := hcov x hx
    refine ⟨i, hxi, ?_⟩
    have hEi : volume (E ∩ Ioo (l i) (u i)) ≠ ⊤ :=
      ne_top_of_le_ne_top hE_fin (measure_mono inter_subset_left)
    have hDi : volume (D ∩ Ioo (l i) (u i)) ≠ ⊤ :=
      ne_top_of_le_ne_top hD_fin (measure_mono inter_subset_left)
    rw [← ENNReal.ofReal_toReal hEi, ← ENNReal.ofReal_toReal hDi, ← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal hle
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hD_fin)
    (measure_le_two_mul_of_forall_mem_Ioo_cover_Ioo hE l u hcov')
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at htoReal
  simpa [Measure.real] using htoReal

/-- **Global `Measure.real` ratio transfer from an arbitrary open-interval cover (`Set.Icc`).**
Let `D E : Set ℝ` with `volume D ≠ ⊤`, `MeasurableSet E`, `volume E ≠ ⊤`, and `0 ≤ c`. Local
closed-interval measure ratios along an open-interval cover of `E` yield
`volume.real E ≤ 2 * c * volume.real D`. -/
theorem measureReal_le_two_mul_of_forall_mem_Ioo_cover {ι : Type*}
    {D E : Set ℝ} (hD_fin : volume D ≠ ⊤) (hE : MeasurableSet E) (hE_fin : volume E ≠ ⊤)
    {c : ℝ} (hc : 0 ≤ c) (l u : ι → ℝ)
    (hcov : ∀ x ∈ E, ∃ i : ι, x ∈ Ioo (l i) (u i) ∧
      volume.real (E ∩ Icc (l i) (u i)) ≤ c * volume.real (D ∩ Icc (l i) (u i))) :
    volume.real E ≤ 2 * c * volume.real D :=
  measureReal_le_two_mul_of_forall_mem_Ioo_cover_Ioo hD_fin hE hE_fin hc l u fun x hx ↦ by
    obtain ⟨i, hxi, hle⟩ := hcov x hx
    exact ⟨i, hxi, by simpa [Measure.real, volume_inter_Icc_eq_Ioo] using hle⟩

/-- **Interval specialization of the open-interval cover ratio transfer (`Set.Icc` ratios).**
For measurable `E ⊆ Set.Icc a b` (`a ≤ b`) and `0 ≤ c`, local closed-interval ratios along an
open-interval cover of `E` yield `volume.real E ≤ 2 * c * (b - a)`. -/
theorem measureReal_le_two_mul_sub_of_forall_mem_Ioo_cover {ι : Type*}
    {a b : ℝ} (hab : a ≤ b) {E : Set ℝ} (hE : MeasurableSet E) (hE_sub : E ⊆ Icc a b)
    {c : ℝ} (hc : 0 ≤ c) (l u : ι → ℝ)
    (hcov : ∀ x ∈ E, ∃ i : ι, x ∈ Ioo (l i) (u i) ∧
      volume.real (E ∩ Icc (l i) (u i)) ≤ c * volume.real (Icc a b ∩ Icc (l i) (u i))) :
    volume.real E ≤ 2 * c * (b - a) := by
  have hD_fin : volume (Icc a b) ≠ ⊤ := measure_Icc_lt_top.ne
  have hle := measureReal_le_two_mul_of_forall_mem_Ioo_cover hD_fin hE
    (ne_top_of_le_ne_top hD_fin (measure_mono hE_sub)) hc l u hcov
  rwa [Real.volume_real_Icc_of_le hab] at hle

/-- **Interval specialization of the open-interval cover ratio transfer (`Set.Ioo` ratios).**
For measurable `E ⊆ Set.Icc a b` (`a ≤ b`) and `0 ≤ c`, local open-interval ratios along an
open-interval cover of `E` yield `volume.real E ≤ 2 * c * (b - a)`. -/
theorem measureReal_le_two_mul_sub_of_forall_mem_Ioo_cover_Ioo {ι : Type*}
    {a b : ℝ} (hab : a ≤ b) {E : Set ℝ} (hE : MeasurableSet E) (hE_sub : E ⊆ Icc a b)
    {c : ℝ} (hc : 0 ≤ c) (l u : ι → ℝ)
    (hcov : ∀ x ∈ E, ∃ i : ι, x ∈ Ioo (l i) (u i) ∧
      volume.real (E ∩ Ioo (l i) (u i)) ≤ c * volume.real (Icc a b ∩ Ioo (l i) (u i))) :
    volume.real E ≤ 2 * c * (b - a) := by
  have hD_fin : volume (Icc a b) ≠ ⊤ := measure_Icc_lt_top.ne
  have hle := measureReal_le_two_mul_of_forall_mem_Ioo_cover_Ioo hD_fin hE
    (ne_top_of_le_ne_top hD_fin (measure_mono hE_sub)) hc l u hcov
  rwa [Real.volume_real_Icc_of_le hab] at hle

end OpenIntervalCoverTransfer

/-! ### Quadratic norm sublevel intervals in real inner product spaces -/

section QuadraticSublevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed sublevel set `{s : ℝ | ‖x + (s - t) • y‖ ≤ R}` along an affine line in `E`. -/
def quadSublevelClosed (x y : E) (t R : ℝ) : Set ℝ := {s : ℝ | ‖x + (s - t) • y‖ ≤ R}

/-- Open sublevel set `{s : ℝ | ‖x + (s - t) • y‖ < r}` along an affine line in `E`. -/
def quadSublevelOpen (x y : E) (t r : ℝ) : Set ℝ := {s : ℝ | ‖x + (s - t) • y‖ < r}

/-- Discriminant `4 * ⟪x, y⟫ ^ 2 - 4 * ‖y‖ ^ 2 * (‖x‖ ^ 2 - C ^ 2)` of the quadratic equation
`‖x + (s - t) • y‖ ^ 2 = C ^ 2`. -/
noncomputable def quadDiscriminant (x y : E) (C : ℝ) : ℝ :=
  4 * ⟪x, y⟫ ^ 2 - 4 * ‖y‖ ^ 2 * (‖x‖ ^ 2 - C ^ 2)

/-- Left root of the quadratic equation `‖x + (s - t) • y‖ ^ 2 = C ^ 2`. -/
noncomputable def quadLeftRoot (x y : E) (t C : ℝ) : ℝ :=
  t - ⟪x, y⟫ / ‖y‖ ^ 2 - Real.sqrt (quadDiscriminant x y C) / (2 * ‖y‖ ^ 2)

/-- Right root of the quadratic equation `‖x + (s - t) • y‖ ^ 2 = C ^ 2`. -/
noncomputable def quadRightRoot (x y : E) (t C : ℝ) : ℝ :=
  t - ⟪x, y⟫ / ‖y‖ ^ 2 + Real.sqrt (quadDiscriminant x y C) / (2 * ‖y‖ ^ 2)

lemma quadSublevelClosed_def (x y : E) (t R : ℝ) :
    quadSublevelClosed x y t R = {s : ℝ | ‖x + (s - t) • y‖ ≤ R} := rfl

lemma quadSublevelOpen_def (x y : E) (t r : ℝ) :
    quadSublevelOpen x y t r = {s : ℝ | ‖x + (s - t) • y‖ < r} := rfl

lemma quadDiscriminant_def (x y : E) (C : ℝ) :
    quadDiscriminant x y C = 4 * ⟪x, y⟫ ^ 2 - 4 * ‖y‖ ^ 2 * (‖x‖ ^ 2 - C ^ 2) := rfl

lemma quadLeftRoot_def (x y : E) (t C : ℝ) :
    quadLeftRoot x y t C =
      t - ⟪x, y⟫ / ‖y‖ ^ 2 - Real.sqrt (quadDiscriminant x y C) / (2 * ‖y‖ ^ 2) := rfl

lemma quadRightRoot_def (x y : E) (t C : ℝ) :
    quadRightRoot x y t C =
      t - ⟪x, y⟫ / ‖y‖ ^ 2 + Real.sqrt (quadDiscriminant x y C) / (2 * ‖y‖ ^ 2) := rfl

@[simp, grind =]
lemma mem_quadSublevelClosed_iff {x y : E} {t R s : ℝ} :
    s ∈ quadSublevelClosed x y t R ↔ ‖x + (s - t) • y‖ ≤ R := Iff.rfl

@[simp, grind =]
lemma mem_quadSublevelOpen_iff {x y : E} {t r s : ℝ} :
    s ∈ quadSublevelOpen x y t r ↔ ‖x + (s - t) • y‖ < r := Iff.rfl

/-- Cauchy–Schwarz inequality expressed as `quadDiscriminant x y 0 ≤ 0`. -/
theorem quadDiscriminant_zero_nonpos (x y : E) : quadDiscriminant x y 0 ≤ 0 := by
  rw [quadDiscriminant_def]
  have hsq : ⟪x, y⟫ ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 :=
    (sq_abs ⟪x, y⟫).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
  nlinarith

/-- Additive decomposition `quadDiscriminant x y C = quadDiscriminant x y 0 + 4 * ‖y‖ ^ 2 * C ^ 2`.
-/
theorem quadDiscriminant_eq_add (x y : E) (C : ℝ) :
    quadDiscriminant x y C = quadDiscriminant x y 0 + 4 * ‖y‖ ^ 2 * C ^ 2 := by
  rw [quadDiscriminant_def, quadDiscriminant_def]; ring

private lemma four_mul_norm_sq_mul_sub_sq (x y : E) (t C s : ℝ) :
    4 * ‖y‖ ^ 2 * (‖x + (s - t) • y‖ ^ 2 - C ^ 2) =
      (2 * ‖y‖ ^ 2 * (s - t) + 2 * ⟪x, y⟫) ^ 2 - quadDiscriminant x y C := by
  rw [quadDiscriminant_def, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

/-- Exact interval width `quadRightRoot x y t C - quadLeftRoot x y t C`. -/
theorem quadRightRoot_sub_quadLeftRoot (x y : E) (t C : ℝ) :
    quadRightRoot x y t C - quadLeftRoot x y t C =
      Real.sqrt (quadDiscriminant x y C) / ‖y‖ ^ 2 := by
  rw [quadRightRoot_def, quadLeftRoot_def]; ring

/-- Unconditional ordering `quadLeftRoot x y t C ≤ quadRightRoot x y t C`. -/
theorem quadLeftRoot_le_quadRightRoot (x y : E) (t C : ℝ) :
    quadLeftRoot x y t C ≤ quadRightRoot x y t C := by
  linarith [quadRightRoot_sub_quadLeftRoot x y t C,
    div_nonneg (Real.sqrt_nonneg (quadDiscriminant x y C)) (sq_nonneg ‖y‖)]

/-- Width bound `quadRightRoot x y t C - quadLeftRoot x y t C ≤ 2 * C / ‖y‖` for `y ≠ 0`, `0 ≤ C`.
-/
theorem quadRightRoot_sub_quadLeftRoot_le {x y : E} (hy : y ≠ 0) (t : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    quadRightRoot x y t C - quadLeftRoot x y t C ≤ 2 * C / ‖y‖ := by
  rw [quadRightRoot_sub_quadLeftRoot]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hD_le : quadDiscriminant x y C ≤ (2 * ‖y‖ * C) ^ 2 := by
    rw [quadDiscriminant_eq_add]; nlinarith [quadDiscriminant_zero_nonpos x y]
  have hdiv := div_le_div_of_nonneg_right
    ((Real.sqrt_le_sqrt hD_le).trans_eq (Real.sqrt_sq (by positivity))) (sq_nonneg ‖y‖)
  rwa [show (2 * ‖y‖ * C) / ‖y‖ ^ 2 = 2 * C / ‖y‖ by field_simp] at hdiv

private lemma norm_sq_sub_eq_mul_sq_sub {x y : E} (hy : y ≠ 0) (t : ℝ) {C : ℝ}
    (hD : 0 ≤ quadDiscriminant x y C) (s : ℝ) :
    ‖x + (s - t) • y‖ ^ 2 - C ^ 2 =
      ‖y‖ ^ 2 * ((s - (t - ⟪x, y⟫ / ‖y‖ ^ 2)) ^ 2 -
        (Real.sqrt (quadDiscriminant x y C) / (2 * ‖y‖ ^ 2)) ^ 2) := by
  have hy_ne : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hsq := Real.sq_sqrt hD
  have hcore := four_mul_norm_sq_mul_sub_sq x y t C s
  field_simp [hy_ne] at hcore ⊢
  nlinarith [hcore, hsq]

/-- **Closed quadratic sublevel interval characterization.**
When `y ≠ 0`, `0 ≤ C`, and `0 ≤ quadDiscriminant x y C`, `quadSublevelClosed x y t C` equals
`Set.Icc (quadLeftRoot x y t C) (quadRightRoot x y t C)`. -/
theorem quadSublevelClosed_eq_Icc {x y : E} (hy : y ≠ 0) (t : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hD : 0 ≤ quadDiscriminant x y C) :
    quadSublevelClosed x y t C = Icc (quadLeftRoot x y t C) (quadRightRoot x y t C) := by
  ext s
  have hy_sq : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  set m := t - ⟪x, y⟫ / ‖y‖ ^ 2
  set h := Real.sqrt (quadDiscriminant x y C) / (2 * ‖y‖ ^ 2)
  have hh : 0 ≤ h := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  rw [mem_quadSublevelClosed_iff, mem_Icc, quadLeftRoot_def, quadRightRoot_def]
  change ‖x + (s - t) • y‖ ≤ C ↔ m - h ≤ s ∧ s ≤ m + h
  rw [← sq_le_sq₀ (norm_nonneg _) hC]
  have hfac := norm_sq_sub_eq_mul_sq_sub hy t hD s
  have h2 : ‖x + (s - t) • y‖ ^ 2 ≤ C ^ 2 ↔ (s - m) ^ 2 ≤ h ^ 2 :=
    ⟨fun hle ↦ by
      have : (s - m) ^ 2 - h ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hy_sq
      linarith,
     fun hle ↦ by
      have : ‖y‖ ^ 2 * ((s - m) ^ 2 - h ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hy_sq.le (by linarith)
      linarith⟩
  rw [h2, ← sq_abs (s - m), sq_le_sq₀ (abs_nonneg _) hh, abs_le]
  exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma quadSublevelClosed_eq_empty_of_discriminant_neg {x y : E} (hy : y ≠ 0) (t C : ℝ)
    (hD : quadDiscriminant x y C < 0) : quadSublevelClosed x y t C = ∅ := by
  ext s
  simp only [mem_quadSublevelClosed_iff, mem_empty_iff_false, iff_false, not_le]
  by_contra hle; push Not at hle
  have hsq : ‖x + (s - t) • y‖ ^ 2 ≤ C ^ 2 := by nlinarith [norm_nonneg (x + (s - t) • y)]
  have hnonpos : 4 * ‖y‖ ^ 2 * (‖x + (s - t) • y‖ ^ 2 - C ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  nlinarith [four_mul_norm_sq_mul_sub_sq x y t C s, sq_nonneg (2 * ‖y‖ ^ 2 * (s - t) + 2 * ⟪x, y⟫)]

/-- **Lebesgue `Measure.real` bound for `quadSublevelClosed`.**
Whenever `y ≠ 0` and `0 ≤ C`, `volume.real (quadSublevelClosed x y t C) ≤ 2 * C / ‖y‖`. -/
theorem measureReal_quadSublevelClosed_le {x y : E} (hy : y ≠ 0) (t : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    volume.real (quadSublevelClosed x y t C) ≤ 2 * C / ‖y‖ := by
  by_cases hD : 0 ≤ quadDiscriminant x y C
  · rw [quadSublevelClosed_eq_Icc hy t hC hD,
      Real.volume_real_Icc_of_le (quadLeftRoot_le_quadRightRoot x y t C)]
    exact quadRightRoot_sub_quadLeftRoot_le hy t hC
  · push Not at hD
    rw [quadSublevelClosed_eq_empty_of_discriminant_neg hy t C hD, measureReal_empty]
    exact div_nonneg (by positivity) (norm_nonneg _)

/-- **Lower-norm Lebesgue `Measure.real` bound for `quadSublevelClosed`.**
Whenever `0 < δ₀ ≤ ‖y‖` and `0 ≤ C`, `volume.real (quadSublevelClosed x y t C) ≤ 2 * C / δ₀`. -/
theorem measureReal_quadSublevelClosed_le_of_le_norm {x y : E} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hy : δ₀ ≤ ‖y‖) (t : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    volume.real (quadSublevelClosed x y t C) ≤ 2 * C / δ₀ :=
  (measureReal_quadSublevelClosed_le (norm_pos_iff.mp (hδ₀.trans_le hy)) t hC).trans
    (div_le_div_of_nonneg_left (by positivity) hδ₀ hy)

/-- **Open quadratic sublevel interval characterization.**
Whenever `y ≠ 0` and `0 ≤ r`, `quadSublevelOpen x y t r` equals
`Set.Ioo (quadLeftRoot x y t r) (quadRightRoot x y t r)`. -/
theorem quadSublevelOpen_eq_Ioo {x y : E} (hy : y ≠ 0) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    quadSublevelOpen x y t r = Ioo (quadLeftRoot x y t r) (quadRightRoot x y t r) := by
  by_cases hD : 0 ≤ quadDiscriminant x y r
  · ext s
    have hy_sq : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
    set m := t - ⟪x, y⟫ / ‖y‖ ^ 2
    set h := Real.sqrt (quadDiscriminant x y r) / (2 * ‖y‖ ^ 2)
    have hh : 0 ≤ h := div_nonneg (Real.sqrt_nonneg _) (by positivity)
    rw [mem_quadSublevelOpen_iff, mem_Ioo, quadLeftRoot_def, quadRightRoot_def]
    change ‖x + (s - t) • y‖ < r ↔ m - h < s ∧ s < m + h
    rw [← sq_lt_sq₀ (norm_nonneg _) hr]
    have hfac := norm_sq_sub_eq_mul_sq_sub hy t hD s
    have h2 : ‖x + (s - t) • y‖ ^ 2 < r ^ 2 ↔ (s - m) ^ 2 < h ^ 2 :=
      ⟨fun hlt ↦ by
        have : (s - m) ^ 2 - h ^ 2 < 0 := neg_of_mul_neg_right (by linarith) hy_sq.le
        linarith,
       fun hlt ↦ by
        have : ‖y‖ ^ 2 * ((s - m) ^ 2 - h ^ 2) < 0 :=
          mul_neg_of_pos_of_neg hy_sq (by linarith)
        linarith⟩
    rw [h2, ← sq_abs (s - m), sq_lt_sq₀ (abs_nonneg _) hh, abs_lt]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · push Not at hD
    have hemp : quadSublevelOpen x y t r = ∅ := eq_empty_of_subset_empty <|
      (quadSublevelClosed_eq_empty_of_discriminant_neg hy t r hD) ▸
        fun _ hs ↦ le_of_lt (mem_quadSublevelOpen_iff.mp hs)
    rw [hemp, quadLeftRoot_def, quadRightRoot_def, Real.sqrt_eq_zero_of_nonpos hD.le, zero_div,
      sub_zero, add_zero, Ioo_self]

/-- If `y ≠ 0` and `‖x‖ < r`, then `t ∈ quadSublevelOpen x y t r` and
`0 < quadDiscriminant x y r`. -/
theorem mem_quadSublevelOpen_self_and_discriminant_pos {x y : E} (hy : y ≠ 0) (t : ℝ) {r : ℝ}
    (hx : ‖x‖ < r) : t ∈ quadSublevelOpen x y t r ∧ 0 < quadDiscriminant x y r := by
  refine ⟨by simpa [mem_quadSublevelOpen_iff] using hx, ?_⟩
  rw [quadDiscriminant_def]
  have hsq : ‖x‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg x]
  have hy_sq : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  have h2 : 4 * ‖y‖ ^ 2 * (‖x‖ ^ 2 - r ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith [sq_nonneg ⟪x, y⟫]

private lemma quadDiscriminant_pos_of_mem_quadSublevelOpen {x y : E} (hy : y ≠ 0) {t r s₀ : ℝ}
    (hs₀ : s₀ ∈ quadSublevelOpen x y t r) : 0 < quadDiscriminant x y r := by
  rw [mem_quadSublevelOpen_iff] at hs₀
  have hsq : ‖x + (s₀ - t) • y‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg (x + (s₀ - t) • y)]
  have hy_sq : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  have hneg : 4 * ‖y‖ ^ 2 * (‖x + (s₀ - t) • y‖ ^ 2 - r ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  nlinarith [four_mul_norm_sq_mul_sub_sq x y t r s₀,
    sq_nonneg (2 * ‖y‖ ^ 2 * (s₀ - t) + 2 * ⟪x, y⟫)]

private lemma norm_at_quadRoot {x y : E} (hy : y ≠ 0) (t : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hD : 0 ≤ quadDiscriminant x y C) {s : ℝ}
    (hs : s = quadLeftRoot x y t C ∨ s = quadRightRoot x y t C) :
    ‖x + (s - t) • y‖ = C := by
  have hfac := norm_sq_sub_eq_mul_sq_sub hy t hD s
  have hzero : ‖x + (s - t) • y‖ ^ 2 - C ^ 2 = 0 := by
    rcases hs with rfl | rfl
    · rw [hfac, quadLeftRoot_def]; ring
    · rw [hfac, quadRightRoot_def]; ring
  nlinarith [norm_nonneg (x + (s - t) • y)]

private lemma gap_lt_abs_of_norm_eq {x y : E} (hy : y ≠ 0) {t r₁ R' s₀ s : ℝ}
    (hs₀ : ‖x + (s₀ - t) • y‖ < r₁) (hs : ‖x + (s - t) • y‖ = R') :
    (R' - r₁) / ‖y‖ < |s - s₀| := by
  have hdecomp : x + (s - t) • y = (x + (s₀ - t) • y) + (s - s₀) • y := by
    rw [add_assoc, ← add_smul]; ring_nf
  have hle := norm_add_le (x + (s₀ - t) • y) ((s - s₀) • y)
  rw [← hdecomp, hs, norm_smul, Real.norm_eq_abs] at hle
  exact (div_lt_iff₀ (norm_pos_iff.mpr hy)).mpr (by linarith)

private lemma sub_div_norm_lt_measureReal_quadSublevelClosed_inter_Icc {x y : E} (hy : y ≠ 0)
    {t r₁ R' a b : ℝ} (hr : r₁ < R')
    (hne : (quadSublevelOpen x y t r₁ ∩ Icc a b).Nonempty)
    (hend : quadLeftRoot x y t R' ∈ Icc a b ∨ quadRightRoot x y t R' ∈ Icc a b) :
    (R' - r₁) / ‖y‖ < volume.real (quadSublevelClosed x y t R' ∩ Icc a b) := by
  rcases hne with ⟨s₀, hs₀_open, hs₀_Icc⟩
  have hr₁_pos : 0 < r₁ := (norm_nonneg _).trans_lt (mem_quadSublevelOpen_iff.mp hs₀_open)
  have hR'_pos : 0 < R' := hr₁_pos.trans hr
  have hD_r₁ := quadDiscriminant_pos_of_mem_quadSublevelOpen hy hs₀_open
  have hD_R' : 0 ≤ quadDiscriminant x y R' := by
    rw [quadDiscriminant_eq_add] at hD_r₁ ⊢
    have hsq : r₁ ^ 2 < R' ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hy)]
  have hclosed_eq := quadSublevelClosed_eq_Icc hy t hR'_pos.le hD_R'
  have hs₀_closed : s₀ ∈ Icc (quadLeftRoot x y t R') (quadRightRoot x y t R') :=
    hclosed_eq ▸ (le_of_lt (mem_quadSublevelOpen_iff.mp hs₀_open)).trans hr.le
  have hfin : volume (quadSublevelClosed x y t R' ∩ Icc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_right)
  rcases hend with hL_mem | hR_mem
  · have hgap := gap_lt_abs_of_norm_eq hy (mem_quadSublevelOpen_iff.mp hs₀_open)
      (norm_at_quadRoot hy t hR'_pos.le hD_R' (Or.inl rfl))
    rw [abs_of_nonpos (sub_nonpos.mpr hs₀_closed.1), neg_sub] at hgap
    have hsub : Icc (quadLeftRoot x y t R') s₀ ⊆ quadSublevelClosed x y t R' ∩ Icc a b :=
      fun _ hs ↦ ⟨hclosed_eq ▸ ⟨hs.1, hs.2.trans hs₀_closed.2⟩,
        ⟨hL_mem.1.trans hs.1, hs.2.trans hs₀_Icc.2⟩⟩
    exact hgap.trans_le ((Real.volume_real_Icc_of_le hs₀_closed.1) ▸ measureReal_mono hsub hfin)
  · have hgap := gap_lt_abs_of_norm_eq hy (mem_quadSublevelOpen_iff.mp hs₀_open)
      (norm_at_quadRoot hy t hR'_pos.le hD_R' (Or.inr rfl))
    rw [abs_of_nonneg (sub_nonneg.mpr hs₀_closed.2)] at hgap
    have hsub : Icc s₀ (quadRightRoot x y t R') ⊆ quadSublevelClosed x y t R' ∩ Icc a b :=
      fun _ hs ↦ ⟨hclosed_eq ▸ ⟨hs₀_closed.1.trans hs.1, hs.2⟩,
        ⟨hs₀_Icc.1.trans hs.1, hs.2.trans hR_mem.2⟩⟩
    exact hgap.trans_le ((Real.volume_real_Icc_of_le hs₀_closed.2) ▸ measureReal_mono hsub hfin)

/-- **Strict endpoint-intersection measure ratio bound for nested quadratic sublevel intervals.**
Let `y ≠ 0` and `r₁ < R'`. If `quadSublevelOpen x y t r₁ ∩ Set.Icc a b` is nonempty, an endpoint
`quadLeftRoot x y t R'` or `quadRightRoot x y t R'` lies in `Set.Icc a b`, and
`2 * r₁ / (R' - r₁) ≤ c`, then strictly `volume.real (quadSublevelOpen x y t r₁ ∩ Set.Icc a b) <
c * volume.real (quadSublevelClosed x y t R' ∩ Set.Icc a b)`. -/
theorem measureReal_quadSublevelOpen_inter_Icc_lt {x y : E} (hy : y ≠ 0)
    {t r₁ R' a b c : ℝ} (hr : r₁ < R')
    (hne : (quadSublevelOpen x y t r₁ ∩ Icc a b).Nonempty)
    (hend : quadLeftRoot x y t R' ∈ Icc a b ∨ quadRightRoot x y t R' ∈ Icc a b)
    (hc : 2 * r₁ / (R' - r₁) ≤ c) :
    volume.real (quadSublevelOpen x y t r₁ ∩ Icc a b) <
      c * volume.real (quadSublevelClosed x y t R' ∩ Icc a b) := by
  rcases hne with ⟨s₀, hs₀_open, hs₀_Icc⟩
  have hr₁_pos : 0 < r₁ := (norm_nonneg _).trans_lt (mem_quadSublevelOpen_iff.mp hs₀_open)
  have hgap := sub_div_norm_lt_measureReal_quadSublevelClosed_inter_Icc hy hr
    ⟨s₀, hs₀_open, hs₀_Icc⟩ hend
  have hfin_r₁ : volume (quadSublevelClosed x y t r₁) ≠ ⊤ := by
    rw [quadSublevelClosed_eq_Icc hy t hr₁_pos.le
      (quadDiscriminant_pos_of_mem_quadSublevelOpen hy hs₀_open).le]
    exact measure_Icc_lt_top.ne
  have hlhs_le : volume.real (quadSublevelOpen x y t r₁ ∩ Icc a b) ≤ 2 * r₁ / ‖y‖ :=
    (measureReal_mono (inter_subset_left.trans fun _ hs ↦
      le_of_lt (mem_quadSublevelOpen_iff.mp hs)) hfin_r₁).trans
      (measureReal_quadSublevelClosed_le hy t hr₁_pos.le)
  have hmul_eq : 2 * r₁ / ‖y‖ = (2 * r₁ / (R' - r₁)) * ((R' - r₁) / ‖y‖) := by
    have : R' - r₁ ≠ 0 := (sub_pos.mpr hr).ne'
    field_simp [this]
  calc
    volume.real (quadSublevelOpen x y t r₁ ∩ Icc a b)
        ≤ (2 * r₁ / (R' - r₁)) * ((R' - r₁) / ‖y‖) := hmul_eq ▸ hlhs_le
    _ < (2 * r₁ / (R' - r₁)) * volume.real (quadSublevelClosed x y t R' ∩ Icc a b) :=
          mul_lt_mul_of_pos_left hgap (div_pos (by positivity) (sub_pos.mpr hr))
    _ ≤ c * volume.real (quadSublevelClosed x y t R' ∩ Icc a b) :=
          mul_le_mul_of_nonneg_right hc measureReal_nonneg

/-- **Endpoint-intersection measure ratio bound for nested quadratic sublevel intervals.**
Let `y ≠ 0` and `0 ≤ r₁ < R'`. If either endpoint `quadLeftRoot x y t R'` or
`quadRightRoot x y t R'` lies in `Set.Icc a b`, then
`volume.real (quadSublevelOpen x y t r₁ ∩ Set.Icc a b) ≤
(2 * r₁ / (R' - r₁)) * volume.real (quadSublevelClosed x y t R' ∩ Set.Icc a b)`. -/
theorem measureReal_quadSublevelOpen_inter_Icc_le {x y : E} (hy : y ≠ 0)
    {t r₁ R' a b : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < R')
    (hend : quadLeftRoot x y t R' ∈ Icc a b ∨ quadRightRoot x y t R' ∈ Icc a b) :
    volume.real (quadSublevelOpen x y t r₁ ∩ Icc a b) ≤
      (2 * r₁ / (R' - r₁)) * volume.real (quadSublevelClosed x y t R' ∩ Icc a b) := by
  rcases (quadSublevelOpen x y t r₁ ∩ Icc a b).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, measureReal_empty]
    exact mul_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr hr.le)) measureReal_nonneg
  · exact (measureReal_quadSublevelOpen_inter_Icc_lt hy hr hne hend le_rfl).le

end QuadraticSublevel

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Positive three-interval pruning witness.**
The cover `{[0, 3], [1, 4], [2, 5]}` has multiplicity `3` at `5 / 2` and prunes to a subfamily with
the same union and pointwise multiplicity at most `2`. -/
theorem exists_intervalSubcover_three_pruned_witness :
    let l : Fin 3 → ℝ := ![0, 1, 2]
    let u : Fin 3 → ℝ := ![3, 4, 5]
    ({i ∈ (Finset.univ : Finset (Fin 3)) | (5 / 2 : ℝ) ∈ Icc (l i) (u i)}).card = 3 ∧
      ∃ G ⊆ (Finset.univ : Finset (Fin 3)),
        (⋃ i ∈ G, Icc (l i) (u i)) = (⋃ i ∈ (Finset.univ : Finset (Fin 3)), Icc (l i) (u i)) ∧
        ∀ x : ℝ, ({i ∈ G | x ∈ Icc (l i) (u i)}).card ≤ 2 := by
  intro l u
  refine ⟨?_, exists_subset_biUnion_eq_and_card_le_two_Icc Finset.univ l u⟩
  have hfilt : ({i ∈ (Finset.univ : Finset (Fin 3)) |
      (5 / 2 : ℝ) ∈ Icc (l i) (u i)}) = Finset.univ := by
    ext i; fin_cases i <;> simp [l, u] <;> norm_num
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- **Sharpness witness refuting multiplicity `1`.**
The two-interval cover `{[0, 2], [1, 3]}` of `[0, 3]` admits no subfamily with the same union and
pointwise multiplicity at most `1`. -/
theorem not_exists_intervalSubcover_card_le_one_witness :
    let l : Fin 2 → ℝ := ![0, 1]
    let u : Fin 2 → ℝ := ![2, 3]
    ¬ ∃ G ⊆ (Finset.univ : Finset (Fin 2)),
      (⋃ i ∈ G, Icc (l i) (u i)) = (⋃ i ∈ (Finset.univ : Finset (Fin 2)), Icc (l i) (u i)) ∧
      ∀ x : ℝ, ({i ∈ G | x ∈ Icc (l i) (u i)}).card ≤ 1 := by
  intro l u ⟨G, _, hG_union, hG_mult⟩
  have h0G : (0 : Fin 2) ∈ G := by
    rcases mem_iUnion₂.mp (hG_union ▸
      mem_iUnion₂.mpr ⟨(0 : Fin 2), Finset.mem_univ _, by simp [l, u]⟩ :
      (0 : ℝ) ∈ ⋃ i ∈ G, Icc (l i) (u i)) with ⟨i, hiG, hi0⟩
    fin_cases i
    · exact hiG
    · simp [l, u] at hi0; norm_num at hi0
  have h1G : (1 : Fin 2) ∈ G := by
    rcases mem_iUnion₂.mp (hG_union ▸
      mem_iUnion₂.mpr ⟨(1 : Fin 2), Finset.mem_univ _, by simp [l, u]⟩ :
      (3 : ℝ) ∈ ⋃ i ∈ G, Icc (l i) (u i)) with ⟨i, hiG, hi3⟩
    fin_cases i
    · simp [l, u] at hi3; norm_num at hi3
    · exact hiG
  have hG_univ : G = Finset.univ := by ext i; fin_cases i <;> simp [h0G, h1G]
  have hcard := hG_mult (3 / 2 : ℝ)
  have hfilt : ({i ∈ G | (3 / 2 : ℝ) ∈ Icc (l i) (u i)}) = Finset.univ := by
    rw [hG_univ]; ext i; fin_cases i <;> simp [l, u] <;> norm_num
  rw [hfilt, Finset.card_univ, Fintype.card_fin] at hcard; omega

/-- **Concrete `EuclideanSpace ℝ (Fin 2)` witness for quadratic norm sublevel sets.**
Taking `x = 0` and `y = e₀` in `EuclideanSpace ℝ (Fin 2)` at `t = 0`, `r₁ = 1`, `R' = 3` gives
`quadSublevelOpen x y 0 1 = Set.Ioo (-1) 1`, `quadSublevelClosed x y 0 3 = Set.Icc (-3) 3`,
separates membership (`0 ∈ quadSublevelOpen`, `4 ∉ quadSublevelClosed`), and strictly satisfies
the endpoint measure ratio bound on `Set.Icc (-4) 4`. -/
theorem exists_quadSublevel_euclidean_fin_two_witness :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      y ≠ 0 ∧
      quadSublevelOpen x y 0 1 = Ioo (-1) 1 ∧
      quadSublevelClosed x y 0 3 = Icc (-3) 3 ∧
      (0 : ℝ) ∈ quadSublevelOpen x y 0 1 ∧
      (4 : ℝ) ∉ quadSublevelClosed x y 0 3 ∧
      volume.real (quadSublevelOpen x y 0 1 ∩ Icc (-4) 4) <
        (2 * (1 : ℝ) / (3 - 1)) * volume.real (quadSublevelClosed x y 0 3 ∩ Icc (-4) 4) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hD1 : quadDiscriminant (0 : EuclideanSpace ℝ (Fin 2)) e₀ 1 = 4 := by
    rw [quadDiscriminant_def, inner_zero_left, norm_zero, he₀_norm]; norm_num
  have hD3 : quadDiscriminant (0 : EuclideanSpace ℝ (Fin 2)) e₀ 3 = 36 := by
    rw [quadDiscriminant_def, inner_zero_left, norm_zero, he₀_norm]; norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt36 : Real.sqrt 36 = 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hL1 : quadLeftRoot (0 : EuclideanSpace ℝ (Fin 2)) e₀ 0 1 = -1 := by
    rw [quadLeftRoot_def, inner_zero_left, he₀_norm, hD1, hsqrt4]; norm_num
  have hR1 : quadRightRoot (0 : EuclideanSpace ℝ (Fin 2)) e₀ 0 1 = 1 := by
    rw [quadRightRoot_def, inner_zero_left, he₀_norm, hD1, hsqrt4]; norm_num
  have hL3 : quadLeftRoot (0 : EuclideanSpace ℝ (Fin 2)) e₀ 0 3 = -3 := by
    rw [quadLeftRoot_def, inner_zero_left, he₀_norm, hD3, hsqrt36]; norm_num
  have hR3 : quadRightRoot (0 : EuclideanSpace ℝ (Fin 2)) e₀ 0 3 = 3 := by
    rw [quadRightRoot_def, inner_zero_left, he₀_norm, hD3, hsqrt36]; norm_num
  have hopen : quadSublevelOpen (0 : EuclideanSpace ℝ (Fin 2)) e₀ 0 1 = Ioo (-1) 1 := by
    rw [quadSublevelOpen_eq_Ioo he₀_ne 0 (by norm_num), hL1, hR1]
  have hclosed : quadSublevelClosed (0 : EuclideanSpace ℝ (Fin 2)) e₀ 0 3 = Icc (-3) 3 := by
    rw [quadSublevelClosed_eq_Icc he₀_ne 0 (by norm_num) (by linarith), hL3, hR3]
  refine ⟨0, e₀, he₀_ne, hopen, hclosed, by rw [hopen]; norm_num, by rw [hclosed]; norm_num, ?_⟩
  exact measureReal_quadSublevelOpen_inter_Icc_lt he₀_ne (by norm_num)
    ⟨0, by rw [hopen]; norm_num, by norm_num⟩ (Or.inl (by rw [hL3]; norm_num)) le_rfl

end Witnesses

end MeasureTheory
