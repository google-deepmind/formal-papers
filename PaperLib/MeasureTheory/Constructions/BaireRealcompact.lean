module

public import PaperLib.MeasureTheory.Constructions.BaireRegularity
public import PaperLib.MeasureTheory.Measure.SetUltrafilter
public import PaperLib.Topology.Compactification.Realcompact

/-!
# Zero-Set Ultrafilters and the Baire-Measure Characterization of Realcompactness

This module establishes the duality between $\{0, 1\}$-valued Baire probability measures,
zero-set ultrafilters with the countable intersection property (c.i.p.), and points of the Hewitt
realcompactification `TopologicalSpace.hewittRealcompactification` ($\upsilon X \subseteq \beta X$),
yielding the three-way characterization of realcompactness for Tychonoff ($T_{3\frac{1}{2}}$)
spaces:

- Trimmed restriction to `TauCeti.baire X` preserves `IsZeroOneMeasure`.
- For any $\{0, 1\}$-valued Baire probability measure $\mu$, `baireZeroSetUltrafilter μ`
  ($\{Z \in \mathscr{Z}(X) \mid \mu(Z) = 1\}$) is a $\sigma$-complete zero-set ultrafilter with
  c.i.p. whose intersection equals `baireMeasureSupport μ`.
- Every zero-set ultrafilter $\mathcal{U}$ on $X$ satisfies
  $\bigcap_{Z \in \mathcal{U}} \overline{\eta_X(Z)} = \{p\}$ for a unique $p \in \beta X$, which
  lies in $\upsilon X$ when $\mathcal{U}$ has c.i.p.; conversely, every $p \in \upsilon X$ induces
  a $\{0, 1\}$-valued Baire probability measure `baireMeasureOfHewittPoint p hp` with support
  $\eta_X^{-1}(\{p\})$.
- `MeasureTheory.isRealcompactSpace_baire_tfae` proves the equivalence of realcompactness,
  nonemptiness of Baire supports of $\{0, 1\}$-valued Baire probability measures, and fixedness of
  c.i.p. zero-set ultrafilters, with witnesses on $\mathbb{R}$ and `FirstUncountableOrdinal`.

## Main declarations

- `MeasureTheory.isZeroOneMeasure_baireMeasureRestrict`, `MeasureTheory.baireZeroSetUltrafilter`,
  `MeasureTheory.isSetUltrafilter_baireZeroSetUltrafilter`,
  `MeasureTheory.isSigmaCompleteSetFilter_baireZeroSetUltrafilter`,
  `MeasureTheory.hasCountableIntersectionProperty_baireZeroSetUltrafilter`,
  `MeasureTheory.sInter_baireZeroSetUltrafilter_eq_baireMeasureSupport`,
  `MeasureTheory.isFixedSetFilter_baireZeroSetUltrafilter_iff`: zero-set ultrafilters of
  $\{0, 1\}$-valued Baire probability measures and their Baire support identity.
- `MeasureTheory.existsUnique_mem_iInter_closure_stoneCechUnit_of_isSetUltrafilter`,
  `MeasureTheory.exists_iInter_closure_stoneCechUnit_eq_singleton`,
  `MeasureTheory.mem_hewittRealcompactification_of_mem_iInter_closure_stoneCechUnit`,
  `MeasureTheory.mem_sInter_of_stoneCechUnit_mem_iInter_closure`: Stone--Čech convergence of
  zero-set ultrafilters into $\upsilon X$.
- `MeasureTheory.baireUltrafilterOfHewittPoint`, `MeasureTheory.baireMeasureOfHewittPoint`,
  `MeasureTheory.isZeroOneMeasure_baireMeasureOfHewittPoint`,
  `MeasureTheory.isProbabilityMeasure_baireMeasureOfHewittPoint`,
  `MeasureTheory.baireMeasureOfHewittPoint_stoneCechUnit`,
  `MeasureTheory.baireMeasureSupport_baireMeasureOfHewittPoint`,
  `MeasureTheory.baireMeasureSupport_baireMeasureOfHewittPoint_nonempty_iff`: Baire
  $\{0, 1\}$-probability measures induced by points $p \in \upsilon X$.
- `MeasureTheory.isRealcompactSpace_baire_tfae`,
  `MeasureTheory.isRealcompactSpace_iff_forall_baireMeasureSupport_nonempty`,
  `MeasureTheory.isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets`,
  `MeasureTheory.baireMeasureSupport_nonempty_of_isRealcompactSpace`: Baire-measure and zero-set
  ultrafilter characterization of realcompactness.
- `MeasureTheory.baireMeasureSupport_nonempty_real`,
  `MeasureTheory.hasNoFreeCIPSetUltrafilter_zeroSets_real`,
  `MeasureTheory.exists_baireMeasureSupport_empty_firstUncountableOrdinal`,
  `MeasureTheory.not_hasNoFreeCIPSetUltrafilter_zeroSets_firstUncountableOrdinal`,
  `MeasureTheory.exists_nontrivial_forall_baireMeasureSupport_nonempty`,
  `MeasureTheory.exists_nontrivial_t35Space_baireMeasureSupport_empty`: positive and negative
  witnesses.
-/

@[expose] public section

open Set ContinuousMap TopologicalSpace
open scoped ENNReal

universe u

namespace MeasureTheory

/-! ### 1. Zero-one Baire restriction and zero-set ultrafilters of Baire measures -/

section BaireZeroSetUltrafilter

/-- Restricting a $\{0, 1\}$-valued measure $\nu$ on a space with measurable open sets to
`TauCeti.baire X` produces a $\{0, 1\}$-valued Baire measure. -/
theorem isZeroOneMeasure_baireMeasureRestrict {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure X) [IsZeroOneMeasure ν] :
    @IsZeroOneMeasure X (TauCeti.baire X) (baireMeasureRestrict ν) :=
  @IsZeroOneMeasure.mk X (TauCeti.baire X) (baireMeasureRestrict ν) fun s hs ↦ by
    rw [baireMeasureRestrict_apply ν hs]; exact ν.zero_one s

variable {X : Type*} [TopologicalSpace X]

/-- The family $\{Z \in \mathscr{Z}(X) \mid \mu(Z) = 1\}$ of zero sets of full $\mu$-measure
associated to a Baire measure $\mu$ on $X$. -/
def baireZeroSetUltrafilter (μ : @Measure X (TauCeti.baire X)) : Set (Set X) :=
  {Z ∈ zeroSets X | μ Z = 1}

/-- Definitional formula for `MeasureTheory.baireZeroSetUltrafilter`. -/
lemma baireZeroSetUltrafilter_def (μ : @Measure X (TauCeti.baire X)) :
    baireZeroSetUltrafilter μ = {Z ∈ zeroSets X | μ Z = 1} := rfl

/-- Membership characterization for `MeasureTheory.baireZeroSetUltrafilter`. -/
@[simp, grind =]
theorem mem_baireZeroSetUltrafilter_iff {μ : @Measure X (TauCeti.baire X)} {Z : Set X} :
    Z ∈ baireZeroSetUltrafilter μ ↔ Z ∈ zeroSets X ∧ μ Z = 1 := Iff.rfl

private theorem isSetFilterBase_baireZeroSetUltrafilter (μ : @Measure X (TauCeti.baire X))
    [@IsZeroOneMeasure X (TauCeti.baire X) μ] [@IsProbabilityMeasure X (TauCeti.baire X) μ] :
    IsSetFilterBase (zeroSets X) (baireZeroSetUltrafilter μ) := by
  let : MeasurableSpace X := TauCeti.baire X
  refine ⟨⟨univ, univ_mem_zeroSets, measure_univ⟩, fun _ h ↦ h.1, ?_⟩
  rintro A ⟨hAz, hA1⟩ B ⟨hBz, hB1⟩
  have hAB1 : μ (A ∩ B) = 1 := IsZeroOneMeasure.measure_inter_eq_one
    (measurableSet_baire_of_mem_zeroSets hAz) (measurableSet_baire_of_mem_zeroSets hBz) hA1 hB1
  refine ⟨A ∩ B, ⟨inter_mem_zeroSets hAz hBz, hAB1⟩,
    Set.ne_empty_iff_nonempty.mp fun h ↦ zero_ne_one (by rwa [h, measure_empty] at hAB1),
    Subset.rfl⟩

/-- For any $\{0, 1\}$-valued Baire probability measure $\mu$ on $X$,
`MeasureTheory.baireZeroSetUltrafilter μ` is an ultrafilter in `TopologicalSpace.zeroSets X`. -/
theorem isSetUltrafilter_baireZeroSetUltrafilter (μ : @Measure X (TauCeti.baire X))
    [@IsZeroOneMeasure X (TauCeti.baire X) μ] [@IsProbabilityMeasure X (TauCeti.baire X) μ] :
    IsSetUltrafilter (zeroSets X) (baireZeroSetUltrafilter μ) := by
  let : MeasurableSpace X := TauCeti.baire X
  rw [isSetUltrafilter_iff_forall_inter_nonempty (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB)
    (isSetFilterBase_baireZeroSetUltrafilter μ)]
  intro Z hZ hmeet
  refine ⟨hZ, (μ.zero_one Z).resolve_left fun hZ0 ↦ ?_⟩
  obtain ⟨f, rfl⟩ := mem_zeroSets_iff_exists_unitInterval.mp hZ
  let g : C(X, ℝ) := ⟨fun x ↦ (f x : ℝ), continuous_subtypeVal.comp f.continuous⟩
  let S : ℕ → Set X := fun n ↦ g ⁻¹' Set.Ici (1 / ((n : ℝ) + 1))
  have hSz : ∀ n, S n ∈ zeroSets X := fun n ↦ preimage_Ici_mem_zeroSets g (1 / ((n : ℝ) + 1))
  have hdisj : ∀ n, Disjoint (f ⁻¹' {0}) (S n) := fun n ↦
    Set.disjoint_left.mpr fun x hxZ hxS ↦ by
      have hfx : (f x : ℝ) = 0 := congrArg Subtype.val hxZ
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 0 := by simpa [S, g, hfx] using hxS
      exact (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).not_ge hle
  have hcompl : (f ⁻¹' {0})ᶜ = ⋃ n : ℕ, S n := by
    ext x
    simp only [mem_compl_iff, mem_preimage, mem_singleton_iff, mem_iUnion, mem_Ici, S, g,
      ContinuousMap.coe_mk]
    refine ⟨fun hne ↦ ?_, fun ⟨n, hn⟩ h0 ↦ ?_⟩
    · have hpos : (0 : ℝ) < (f x : ℝ) :=
        lt_of_le_of_ne (f x).property.1 (Subtype.coe_ne_coe.mpr hne).symm
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact ⟨n, hn.le⟩
    · have hfx : (f x : ℝ) = 0 := congrArg Subtype.val h0
      rw [hfx] at hn
      exact (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).not_ge hn
  have hZc1 : μ (f ⁻¹' {0})ᶜ = 1 := by
    rw [prob_compl_eq_one_sub (measurableSet_baire_of_mem_zeroSets hZ), hZ0, tsub_zero]
  have hex : ∃ n, μ (S n) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : μ (f ⁻¹' {0})ᶜ = 0 := by rw [hcompl]; exact measure_iUnion_null hall
    exact zero_ne_one (h0.symm.trans hZc1)
  obtain ⟨n, hn0⟩ := hex
  have hn1 : μ (S n) = 1 := (μ.zero_one (S n)).resolve_left hn0
  obtain ⟨x, hxZ, hxS⟩ := hmeet (S n) ⟨hSz n, hn1⟩
  exact Set.disjoint_left.mp (hdisj n) hxZ hxS

/-- For any $\{0, 1\}$-valued Baire probability measure $\mu$,
`MeasureTheory.baireZeroSetUltrafilter μ` is $\sigma$-complete. -/
theorem isSigmaCompleteSetFilter_baireZeroSetUltrafilter (μ : @Measure X (TauCeti.baire X))
    [@IsZeroOneMeasure X (TauCeti.baire X) μ] [@IsProbabilityMeasure X (TauCeti.baire X) μ] :
    IsSigmaCompleteSetFilter (baireZeroSetUltrafilter μ) := by
  let : MeasurableSpace X := TauCeti.baire X
  intro F hF
  refine ⟨iInter_mem_zeroSets fun n ↦ (hF n).1, ?_⟩
  exact (isSigmaCompleteSetFilter_ultrafilterOfMeasure μ F
    fun n ↦ ⟨measurableSet_baire_of_mem_zeroSets (hF n).1, (hF n).2⟩).2

/-- For any $\{0, 1\}$-valued Baire probability measure $\mu$,
`MeasureTheory.baireZeroSetUltrafilter μ` has the countable intersection property. -/
theorem hasCountableIntersectionProperty_baireZeroSetUltrafilter
    (μ : @Measure X (TauCeti.baire X)) [@IsZeroOneMeasure X (TauCeti.baire X) μ]
    [@IsProbabilityMeasure X (TauCeti.baire X) μ] :
    HasCountableIntersectionProperty (baireZeroSetUltrafilter μ) :=
  IsSetFilterBase.hasCountableIntersectionProperty_of_isSigmaCompleteSetFilter
    (isSetFilterBase_baireZeroSetUltrafilter μ)
    (isSigmaCompleteSetFilter_baireZeroSetUltrafilter μ)

/-- For any $\{0, 1\}$-valued Baire probability measure $\mu$, the intersection of its full-measure
zero sets coincides with its Baire support `MeasureTheory.baireMeasureSupport μ`. -/
theorem sInter_baireZeroSetUltrafilter_eq_baireMeasureSupport (μ : @Measure X (TauCeti.baire X))
    [@IsZeroOneMeasure X (TauCeti.baire X) μ] [@IsProbabilityMeasure X (TauCeti.baire X) μ] :
    ⋂₀ baireZeroSetUltrafilter μ = baireMeasureSupport μ := by
  let : MeasurableSpace X := TauCeti.baire X
  ext x
  simp only [mem_sInter, mem_baireZeroSetUltrafilter_iff, mem_baireMeasureSupport_iff, and_imp]
  refine ⟨fun hx U hU hxU ↦ ?_, fun hx Z hZ hZ1 ↦ ?_⟩
  · rcases μ.zero_one U with hU0 | hU1
    · have hUc1 : μ Uᶜ = 1 := by
        rw [prob_compl_eq_one_sub (measurableSet_baire_of_mem_cozeroSets hU), hU0, tsub_zero]
      exact False.elim (hx Uᶜ (compl_mem_zeroSets_iff.mpr hU) hUc1 hxU)
    · rw [hU1]; exact zero_lt_one
  · by_contra hxZ
    have hpos : 0 < μ Zᶜ := hx Zᶜ (compl_mem_cozeroSets_iff.mpr hZ) hxZ
    rw [prob_compl_eq_one_sub (measurableSet_baire_of_mem_zeroSets hZ), hZ1, tsub_self] at hpos
    exact lt_irrefl 0 hpos

/-- For any $\{0, 1\}$-valued Baire probability measure $\mu$, `baireZeroSetUltrafilter μ` is fixed
if and only if `baireMeasureSupport μ` is nonempty. -/
theorem isFixedSetFilter_baireZeroSetUltrafilter_iff (μ : @Measure X (TauCeti.baire X))
    [@IsZeroOneMeasure X (TauCeti.baire X) μ] [@IsProbabilityMeasure X (TauCeti.baire X) μ] :
    IsFixedSetFilter (baireZeroSetUltrafilter μ) ↔ (baireMeasureSupport μ).Nonempty := by
  rw [isFixedSetFilter_iff, sInter_baireZeroSetUltrafilter_eq_baireMeasureSupport μ]

end BaireZeroSetUltrafilter

/-! ### 2. Stone--Čech convergence of zero-set ultrafilters into $\upsilon X$ -/

section ZeroSetUltrafilterStoneCech

variable {X : Type u} [TopologicalSpace X]

/-- Every zero-set ultrafilter $\mathcal{U}$ on a topological space $X$ converges to a unique
point $p \in \beta X$ lying in $\bigcap_{Z \in \mathcal{U}} \overline{\eta_X(Z)}$. -/
theorem existsUnique_mem_iInter_closure_stoneCechUnit_of_isSetUltrafilter {𝒰 : Set (Set X)}
    (h𝒰 : IsSetUltrafilter (zeroSets X) 𝒰) :
    ∃! p : StoneCech X, ∀ Z ∈ 𝒰, p ∈ closure (stoneCechUnit '' Z) := by
  have hex : ∃ p : StoneCech X, ∀ Z ∈ 𝒰, p ∈ closure (stoneCechUnit '' Z) := by
    by_contra hno
    have hdisj : Disjoint (Set.univ : Set (StoneCech X))
        (⋂ Z : 𝒰, closure (stoneCechUnit '' Z.val)) := by
      rw [Set.disjoint_iff_inter_eq_empty, Set.univ_inter, Set.eq_empty_iff_forall_notMem]
      intro p hp
      exact hno ⟨p, fun Z hZ ↦ Set.mem_iInter.mp hp ⟨Z, hZ⟩⟩
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subfamily_closed
      (fun Z : 𝒰 ↦ closure (stoneCechUnit '' Z.val)) (fun _ ↦ isClosed_closure) hdisj
    have hinter_mem : (⋂ Z ∈ F, Z.val) ∈ 𝒰 :=
      h𝒰.1.biInter_mem (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB) univ_mem_zeroSets
        fun Z _ ↦ Z.property
    obtain ⟨x, hx⟩ := h𝒰.1.1.nonempty_of_mem hinter_mem
    have hmem : stoneCechUnit x ∈ ⋂ Z ∈ F, closure (stoneCechUnit '' Z.val) :=
      Set.mem_iInter₂.mpr fun Z hZF ↦ subset_closure ⟨x, Set.mem_iInter₂.mp hx Z hZF, rfl⟩
    exact Set.disjoint_left.mp hF (Set.mem_univ _) hmem
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  by_contra hqp
  have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
  obtain ⟨f, hf0, hf1, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    isClosed_singleton (disjoint_singleton.mpr hqp)
  have hfq : f q = 0 := hf0 (Set.mem_singleton q)
  have hfp : f p = 1 := hf1 (Set.mem_singleton p)
  have hcrit := (isSetUltrafilter_iff_forall_inter_nonempty
    (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB) h𝒰.1.1).mp h𝒰
  let Z₁ : Set X := stoneCechUnit ⁻¹' (f ⁻¹' Set.Iic (1 / 3))
  let Z₂ : Set X := stoneCechUnit ⁻¹' (f ⁻¹' Set.Ici (2 / 3))
  have hZ₁_mem : Z₁ ∈ 𝒰 := hcrit Z₁
    (preimage_mem_zeroSets_of_continuous continuous_stoneCechUnit (preimage_Iic_mem_zeroSets f _))
    fun A hA ↦ by
      have hqO : q ∈ f ⁻¹' Set.Iio (1 / 3) := by change f q < 1 / 3; rw [hfq]; norm_num
      obtain ⟨_, ⟨hxO, ⟨x, hxA, rfl⟩⟩⟩ := mem_closure_iff.mp (hq A hA)
        (f ⁻¹' Set.Iio (1 / 3)) (isOpen_Iio.preimage f.continuous) hqO
      exact ⟨x, hxO.le, hxA⟩
  have hZ₂_mem : Z₂ ∈ 𝒰 := hcrit Z₂
    (preimage_mem_zeroSets_of_continuous continuous_stoneCechUnit (preimage_Ici_mem_zeroSets f _))
    fun A hA ↦ by
      have hpO : p ∈ f ⁻¹' Set.Ioi (2 / 3) := by change (2 / 3 : ℝ) < f p; rw [hfp]; norm_num
      obtain ⟨_, ⟨hxO, ⟨x, hxA, rfl⟩⟩⟩ := mem_closure_iff.mp (hp A hA)
        (f ⁻¹' Set.Ioi (2 / 3)) (isOpen_Ioi.preimage f.continuous) hpO
      exact ⟨x, hxO.le, hxA⟩
  obtain ⟨x, hx₁, hx₂⟩ := h𝒰.1.1.inter_nonempty hZ₁_mem hZ₂_mem
  have hle : (2 / 3 : ℝ) ≤ 1 / 3 := le_trans hx₂ hx₁
  norm_num at hle

/-- For every zero-set ultrafilter $\mathcal{U}$ on $X$, the intersection
$\bigcap_{Z \in \mathcal{U}} \overline{\eta_X(Z)}$ in $\beta X$ is a singleton. -/
theorem exists_iInter_closure_stoneCechUnit_eq_singleton {𝒰 : Set (Set X)}
    (h𝒰 : IsSetUltrafilter (zeroSets X) 𝒰) :
    ∃ p : StoneCech X, (⋂ Z ∈ 𝒰, closure (stoneCechUnit '' Z)) = {p} := by
  obtain ⟨p, hp, huniq⟩ := existsUnique_mem_iInter_closure_stoneCechUnit_of_isSetUltrafilter h𝒰
  refine ⟨p, Set.ext fun q ↦ ?_⟩
  simp only [Set.mem_iInter, Set.mem_singleton_iff]
  exact ⟨fun hq ↦ huniq q hq, fun hq ↦ hq ▸ hp⟩

/-- If a zero-set ultrafilter $\mathcal{U}$ on $X$ has the countable intersection property, then
its unique Stone--Čech cluster point $p \in \bigcap_{Z \in \mathcal{U}} \overline{\eta_X(Z)}$ lies
in the Hewitt realcompactification $\upsilon X$. -/
theorem mem_hewittRealcompactification_of_mem_iInter_closure_stoneCechUnit {𝒰 : Set (Set X)}
    (h𝒰 : IsSetUltrafilter (zeroSets X) 𝒰) (hcip : HasCountableIntersectionProperty 𝒰)
    {p : StoneCech X} (hp : ∀ Z ∈ 𝒰, p ∈ closure (stoneCechUnit '' Z)) :
    p ∈ hewittRealcompactification X := by
  rw [mem_hewittRealcompactification_iff_forall_zeroSet]
  intro W hW hpW
  obtain ⟨f, rfl⟩ := mem_zeroSets_iff_exists_unitInterval.mp hW
  let g : C(StoneCech X, ℝ) := ⟨fun q ↦ (f q : ℝ), continuous_subtypeVal.comp f.continuous⟩
  let Z : ℕ → Set X := fun n ↦ stoneCechUnit ⁻¹' (g ⁻¹' Set.Iic (1 / ((n : ℝ) + 1)))
  have hcrit := (isSetUltrafilter_iff_forall_inter_nonempty
    (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB) h𝒰.1.1).mp h𝒰
  have hZ_mem : ∀ n, Z n ∈ 𝒰 := fun n ↦ hcrit (Z n)
    (preimage_mem_zeroSets_of_continuous continuous_stoneCechUnit (preimage_Iic_mem_zeroSets g _))
    fun A hA ↦ by
      have hgp : g p = 0 := congrArg Subtype.val hpW
      have hpO : p ∈ g ⁻¹' Set.Iio (1 / ((n : ℝ) + 1)) := by
        change g p < 1 / ((n : ℝ) + 1); rw [hgp]; positivity
      obtain ⟨_, ⟨hxO, ⟨x, hxA, rfl⟩⟩⟩ := mem_closure_iff.mp (hp A hA)
        (g ⁻¹' Set.Iio (1 / ((n : ℝ) + 1))) (isOpen_Iio.preimage g.continuous) hpO
      exact ⟨x, hxO.le, hxA⟩
  obtain ⟨x, hx⟩ := hcip Z hZ_mem
  refine ⟨stoneCechUnit x, ?_, ⟨x, rfl⟩⟩
  change f (stoneCechUnit x) = 0
  refine Subtype.ext (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (f _).property.1)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hxn : (f (stoneCechUnit x) : ℝ) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter.mp hx n
  exact hxn.trans (hn.le.trans (by simp))

/-- On a completely regular space $X$, if the Stone--Čech cluster point of a zero-set ultrafilter
$\mathcal{U}$ is $\eta_X(x)$, then $x \in \bigcap \mathcal{U}$. -/
theorem mem_sInter_of_stoneCechUnit_mem_iInter_closure [CompletelyRegularSpace X]
    {𝒰 : Set (Set X)} (h𝒰 : IsSetUltrafilter (zeroSets X) 𝒰) {x : X}
    (hx : ∀ Z ∈ 𝒰, stoneCechUnit x ∈ closure (stoneCechUnit '' Z)) :
    x ∈ ⋂₀ 𝒰 := by
  intro Z hZ
  by_contra hxZ
  have hZo : IsOpen Zᶜ := (isClosed_of_mem_zeroSets (h𝒰.1.1.2.1 hZ)).isOpen_compl
  obtain ⟨W, hWo, hW⟩ := isInducing_stoneCechUnit.isOpen_iff.mp hZo
  have hxW : stoneCechUnit x ∈ W := by change x ∈ stoneCechUnit ⁻¹' W; rw [hW]; exact hxZ
  obtain ⟨_, ⟨hyW, ⟨y, hyZ, rfl⟩⟩⟩ := mem_closure_iff.mp (hx Z hZ) W hWo hxW
  have hyZc : y ∈ Zᶜ := hW ▸ (hyW : y ∈ stoneCechUnit ⁻¹' W)
  exact hyZc hyZ

end ZeroSetUltrafilterStoneCech

/-! ### 3. Baire $\{0, 1\}$-probability measures from points of $\upsilon X$ -/

section HewittPointBaireMeasure

variable {X : Type u} [TopologicalSpace X]

/-- The family of Baire-measurable subsets $B \in \mathscr{B}^*(X)$ containing $\eta_X^{-1}(Z)$
for some zero set $Z \in \mathscr{Z}(\beta X)$ with $p \in Z$. -/
def baireUltrafilterOfHewittPoint (p : StoneCech X) : Set (Set X) :=
  {B : Set X | MeasurableSet[TauCeti.baire X] B ∧
    ∃ Z ∈ zeroSets (StoneCech X), p ∈ Z ∧ stoneCechUnit ⁻¹' Z ⊆ B}

/-- Definitional formula for `MeasureTheory.baireUltrafilterOfHewittPoint`. -/
lemma baireUltrafilterOfHewittPoint_def (p : StoneCech X) :
    baireUltrafilterOfHewittPoint p =
      {B : Set X | MeasurableSet[TauCeti.baire X] B ∧
        ∃ Z ∈ zeroSets (StoneCech X), p ∈ Z ∧ stoneCechUnit ⁻¹' Z ⊆ B} := rfl

/-- Membership characterization for `MeasureTheory.baireUltrafilterOfHewittPoint`. -/
@[simp, grind =]
theorem mem_baireUltrafilterOfHewittPoint_iff {p : StoneCech X} {B : Set X} :
    B ∈ baireUltrafilterOfHewittPoint p ↔
      MeasurableSet[TauCeti.baire X] B ∧
        ∃ Z ∈ zeroSets (StoneCech X), p ∈ Z ∧ stoneCechUnit ⁻¹' Z ⊆ B := Iff.rfl

private theorem mem_or_compl_mem_baireUltrafilterOfHewittPoint (p : StoneCech X) {B : Set X}
    (hB : MeasurableSet[TauCeti.baire X] B) :
    B ∈ baireUltrafilterOfHewittPoint p ∨ Bᶜ ∈ baireUltrafilterOfHewittPoint p := by
  let P : Set X → Prop :=
    fun S ↦ ∃ Z ∈ zeroSets (StoneCech X), p ∈ Z ∧ stoneCechUnit ⁻¹' Z ⊆ S
  let m : MeasurableSpace X :=
    { MeasurableSet' := fun S ↦ P S ∨ P Sᶜ
      measurableSet_empty := Or.inr ⟨univ, univ_mem_zeroSets, trivial, by simp⟩
      measurableSet_compl := fun S hS ↦ by rwa [compl_compl, or_comm]
      measurableSet_iUnion := fun f hf ↦ by
        by_cases hex : ∃ n, P (f n)
        · obtain ⟨n, Z, hZ, hpZ, hsub⟩ := hex
          exact Or.inl ⟨Z, hZ, hpZ, hsub.trans (subset_iUnion f n)⟩
        · push Not at hex
          choose Z hZ hpZ hsub using fun n ↦ (hf n).resolve_left (hex n)
          refine Or.inr ⟨⋂ n, Z n, iInter_mem_zeroSets hZ, Set.mem_iInter.mpr hpZ, ?_⟩
          rw [preimage_iInter, compl_iUnion]; exact Set.iInter_mono hsub }
  have hle : TauCeti.baire X ≤ m := by
    rw [← generateFrom_zeroSets_eq_baire X]
    refine MeasurableSpace.generateFrom_le fun F hF ↦ ?_
    obtain ⟨f, rfl⟩ := mem_zeroSets_iff_exists_unitInterval.mp hF
    let Fext : StoneCech X → unitInterval := stoneCechExtend f.continuous
    let g : C(StoneCech X, ℝ) :=
      ⟨fun q ↦ (Fext q : ℝ), continuous_subtypeVal.comp (continuous_stoneCechExtend f.continuous)⟩
    by_cases hp0 : Fext p = 0
    · refine Or.inl ⟨g ⁻¹' {0}, mem_zeroSets_iff_exists_preimage_singleton.mpr ⟨g, rfl⟩,
        congrArg Subtype.val hp0, fun x hx ↦ ?_⟩
      have hgx : (Fext (stoneCechUnit x) : ℝ) = 0 := hx
      dsimp only [Fext] at hgx; rw [stoneCechExtend_stoneCechUnit] at hgx
      exact Subtype.ext hgx
    · have hpos : (0 : ℝ) < (Fext p : ℝ) :=
        lt_of_le_of_ne (Fext p).property.1 (Subtype.coe_ne_coe.mpr hp0).symm
      refine Or.inr ⟨g ⁻¹' Set.Ici (Fext p : ℝ), preimage_Ici_mem_zeroSets g _, le_rfl,
        fun x hx hfx ↦ ?_⟩
      have hge : (Fext p : ℝ) ≤ (Fext (stoneCechUnit x) : ℝ) := hx
      dsimp only [Fext] at hge
      rw [stoneCechExtend_stoneCechUnit, congrArg Subtype.val hfx] at hge
      exact hpos.not_ge hge
  let : MeasurableSpace X := TauCeti.baire X
  rcases hle B hB with hPB | hPBc
  · exact Or.inl ⟨hB, hPB⟩
  · exact Or.inr ⟨hB.compl, hPBc⟩

/-- For any point $p \in \beta X$, `MeasureTheory.baireUltrafilterOfHewittPoint p` is
$\sigma$-complete. -/
theorem isSigmaCompleteSetFilter_baireUltrafilterOfHewittPoint (p : StoneCech X) :
    IsSigmaCompleteSetFilter (baireUltrafilterOfHewittPoint p) := by
  let : MeasurableSpace X := TauCeti.baire X
  intro F hF
  choose Z hZ hpZ hsub using fun n ↦ (hF n).2
  refine ⟨MeasurableSet.iInter fun n ↦ (hF n).1, ⋂ n, Z n, iInter_mem_zeroSets hZ,
    Set.mem_iInter.mpr hpZ, ?_⟩
  rw [preimage_iInter]; exact Set.iInter_mono hsub

private theorem isSetFilterBase_baireUltrafilterOfHewittPoint {p : StoneCech X}
    (hp : p ∈ hewittRealcompactification X) :
    IsSetFilterBase (@measurableSetFamily X (TauCeti.baire X))
      (baireUltrafilterOfHewittPoint p) := by
  let : MeasurableSpace X := TauCeti.baire X
  refine ⟨⟨univ, MeasurableSet.univ, univ, univ_mem_zeroSets, trivial, subset_univ _⟩,
    fun _ h ↦ h.1, ?_⟩
  rintro A ⟨hAm, Z₁, hZ₁, hpZ₁, hsub₁⟩ B ⟨hBm, Z₂, hZ₂, hpZ₂, hsub₂⟩
  have hZ : Z₁ ∩ Z₂ ∈ zeroSets (StoneCech X) := inter_mem_zeroSets hZ₁ hZ₂
  obtain ⟨_, hqZ, ⟨x, rfl⟩⟩ :=
    mem_hewittRealcompactification_iff_forall_zeroSet.mp hp (Z₁ ∩ Z₂) hZ ⟨hpZ₁, hpZ₂⟩
  exact ⟨A ∩ B, ⟨hAm.inter hBm, Z₁ ∩ Z₂, hZ, ⟨hpZ₁, hpZ₂⟩,
      fun y ⟨hy₁, hy₂⟩ ↦ ⟨hsub₁ hy₁, hsub₂ hy₂⟩⟩,
    ⟨x, hsub₁ hqZ.1, hsub₂ hqZ.2⟩, Subset.rfl⟩

/-- For any point $p \in \upsilon X$, `MeasureTheory.baireUltrafilterOfHewittPoint p` is an
ultrafilter in the Baire $\sigma$-algebra `TauCeti.baire X`. -/
theorem isSetUltrafilter_baireUltrafilterOfHewittPoint {p : StoneCech X}
    (hp : p ∈ hewittRealcompactification X) :
    IsSetUltrafilter (@measurableSetFamily X (TauCeti.baire X))
      (baireUltrafilterOfHewittPoint p) := by
  let : MeasurableSpace X := TauCeti.baire X
  rw [isSetUltrafilter_measurableSetFamily_iff (isSetFilterBase_baireUltrafilterOfHewittPoint hp)]
  intro B hBm hmeet
  rcases mem_or_compl_mem_baireUltrafilterOfHewittPoint p hBm with hB | hBc
  · exact hB
  · obtain ⟨_, hxB, hxBc⟩ := hmeet Bᶜ hBc; exact False.elim (hxBc hxB)

/-- For any point $p \in \upsilon X$, `MeasureTheory.baireUltrafilterOfHewittPoint p` has the
countable intersection property. -/
theorem hasCountableIntersectionProperty_baireUltrafilterOfHewittPoint {p : StoneCech X}
    (hp : p ∈ hewittRealcompactification X) :
    HasCountableIntersectionProperty (baireUltrafilterOfHewittPoint p) :=
  IsSetFilterBase.hasCountableIntersectionProperty_of_isSigmaCompleteSetFilter
    (isSetFilterBase_baireUltrafilterOfHewittPoint hp)
    (isSigmaCompleteSetFilter_baireUltrafilterOfHewittPoint p)

/-- The $\{0, 1\}$-valued Baire probability measure on $X$ induced by a point $p \in \upsilon X$
via `MeasureTheory.measureOfUltrafilter` applied to
`MeasureTheory.baireUltrafilterOfHewittPoint p`. -/
noncomputable def baireMeasureOfHewittPoint (p : StoneCech X)
    (hp : p ∈ hewittRealcompactification X) : @Measure X (TauCeti.baire X) :=
  @measureOfUltrafilter X (TauCeti.baire X) (baireUltrafilterOfHewittPoint p)
    (isSetUltrafilter_baireUltrafilterOfHewittPoint hp)
    (hasCountableIntersectionProperty_baireUltrafilterOfHewittPoint hp)

/-- Definitional formula for `MeasureTheory.baireMeasureOfHewittPoint`. -/
lemma baireMeasureOfHewittPoint_def (p : StoneCech X) (hp : p ∈ hewittRealcompactification X) :
    baireMeasureOfHewittPoint p hp =
      @measureOfUltrafilter X (TauCeti.baire X) (baireUltrafilterOfHewittPoint p)
        (isSetUltrafilter_baireUltrafilterOfHewittPoint hp)
        (hasCountableIntersectionProperty_baireUltrafilterOfHewittPoint hp) := rfl

/-- `MeasureTheory.baireMeasureOfHewittPoint p hp` is a $\{0, 1\}$-valued Baire measure. -/
theorem isZeroOneMeasure_baireMeasureOfHewittPoint (p : StoneCech X)
    (hp : p ∈ hewittRealcompactification X) :
    @IsZeroOneMeasure X (TauCeti.baire X) (baireMeasureOfHewittPoint p hp) :=
  @isZeroOneMeasure_measureOfUltrafilter X (TauCeti.baire X) _ _ _

/-- `MeasureTheory.baireMeasureOfHewittPoint p hp` is a Baire probability measure. -/
theorem isProbabilityMeasure_baireMeasureOfHewittPoint (p : StoneCech X)
    (hp : p ∈ hewittRealcompactification X) :
    @IsProbabilityMeasure X (TauCeti.baire X) (baireMeasureOfHewittPoint p hp) :=
  @isProbabilityMeasure_measureOfUltrafilter X (TauCeti.baire X) _ _ _

/-- Characterization of sets of measure $1$ for `MeasureTheory.baireMeasureOfHewittPoint`. -/
@[simp, grind =]
theorem baireMeasureOfHewittPoint_eq_one_iff (p : StoneCech X)
    (hp : p ∈ hewittRealcompactification X) {B : Set X} (hB : MeasurableSet[TauCeti.baire X] B) :
    baireMeasureOfHewittPoint p hp B = 1 ↔ B ∈ baireUltrafilterOfHewittPoint p :=
  @measureOfUltrafilter_eq_one_iff X (TauCeti.baire X) _ _ _ B hB

/-- Characterization of sets of measure $0$ for `MeasureTheory.baireMeasureOfHewittPoint`. -/
@[simp, grind =]
theorem baireMeasureOfHewittPoint_eq_zero_iff (p : StoneCech X)
    (hp : p ∈ hewittRealcompactification X) {B : Set X} (hB : MeasurableSet[TauCeti.baire X] B) :
    baireMeasureOfHewittPoint p hp B = 0 ↔ B ∉ baireUltrafilterOfHewittPoint p :=
  @measureOfUltrafilter_eq_zero_iff X (TauCeti.baire X) _ _ _ B hB

/-- At a point $\eta_X(x)$ in the image of $X$, `MeasureTheory.baireMeasureOfHewittPoint` is the
Baire Dirac measure $\delta_x$. -/
theorem baireMeasureOfHewittPoint_stoneCechUnit (x : X) :
    baireMeasureOfHewittPoint (stoneCechUnit x) (stoneCechUnit_mem_hewittRealcompactification x) =
      @Measure.dirac X (TauCeti.baire X) x := by
  let : MeasurableSpace X := TauCeti.baire X
  let hp := stoneCechUnit_mem_hewittRealcompactification x
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.dirac_apply' x hB]
  by_cases hxB : x ∈ B
  · rw [indicator_of_mem hxB, Pi.one_apply]
    refine (baireMeasureOfHewittPoint_eq_one_iff (stoneCechUnit x) hp hB).mpr
      ((mem_or_compl_mem_baireUltrafilterOfHewittPoint (stoneCechUnit x) hB).resolve_right ?_)
    rintro ⟨_, Z, _, hxZ, hsub⟩; exact hsub hxZ hxB
  · rw [indicator_of_notMem hxB]
    refine (baireMeasureOfHewittPoint_eq_zero_iff (stoneCechUnit x) hp hB).mpr ?_
    rintro ⟨_, Z, _, hxZ, hsub⟩; exact hxB (hsub hxZ)

/-- The Baire support of `MeasureTheory.baireMeasureOfHewittPoint p hp` is the fiber
$\eta_X^{-1}(\{p\})$. -/
theorem baireMeasureSupport_baireMeasureOfHewittPoint (p : StoneCech X)
    (hp : p ∈ hewittRealcompactification X) :
    baireMeasureSupport (baireMeasureOfHewittPoint p hp) = stoneCechUnit ⁻¹' {p} := by
  let : MeasurableSpace X := TauCeti.baire X
  ext x
  simp only [mem_baireMeasureSupport_iff, mem_preimage, mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hxp U hU hxU ↦ ?_⟩
  · by_contra hne
    have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
    obtain ⟨f, hf0, hf1, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
      isClosed_singleton (disjoint_singleton.mpr (Ne.symm hne))
    let Z : Set (StoneCech X) := f ⁻¹' Set.Iic (1 / 2)
    have hZ : Z ∈ zeroSets (StoneCech X) := preimage_Iic_mem_zeroSets f (1 / 2)
    let U : Set X := (stoneCechUnit ⁻¹' Z)ᶜ
    have hU : U ∈ cozeroSets X := compl_mem_cozeroSets_iff.mpr
      (preimage_mem_zeroSets_of_continuous continuous_stoneCechUnit hZ)
    have hxU : x ∈ U := by
      change ¬ f (stoneCechUnit x) ≤ 1 / 2; rw [hf1 (Set.mem_singleton _)]; norm_num
    have hUc_mem : Uᶜ ∈ baireUltrafilterOfHewittPoint p :=
      ⟨(measurableSet_baire_of_mem_cozeroSets hU).compl, Z, hZ,
        by change f p ≤ 1 / 2; rw [hf0 (Set.mem_singleton _)]; norm_num, by simp [U]⟩
    have hU_not : U ∉ baireUltrafilterOfHewittPoint p := fun hU_mem ↦ by
      obtain ⟨_, hyU, hyUc⟩ :=
        (isSetUltrafilter_baireUltrafilterOfHewittPoint hp).1.1.inter_nonempty hU_mem hUc_mem
      exact hyUc hyU
    have hpos : 0 < baireMeasureOfHewittPoint p hp U := hx U hU hxU
    rw [(baireMeasureOfHewittPoint_eq_zero_iff p hp
      (measurableSet_baire_of_mem_cozeroSets hU)).mpr hU_not] at hpos
    exact lt_irrefl 0 hpos
  · have hUm : MeasurableSet U := measurableSet_baire_of_mem_cozeroSets hU
    have hU_mem : U ∈ baireUltrafilterOfHewittPoint p := by
      refine (mem_or_compl_mem_baireUltrafilterOfHewittPoint p hUm).resolve_right ?_
      rintro ⟨_, Z, _, hpZ, hsub⟩
      exact hsub (by change stoneCechUnit x ∈ Z; rwa [hxp]) hxU
    rw [(baireMeasureOfHewittPoint_eq_one_iff p hp hUm).mpr hU_mem]; exact zero_lt_one

/-- The Baire support of `MeasureTheory.baireMeasureOfHewittPoint p hp` is nonempty if and only
if $p \in \mathrm{range}(\eta_X)$. -/
theorem baireMeasureSupport_baireMeasureOfHewittPoint_nonempty_iff (p : StoneCech X)
    (hp : p ∈ hewittRealcompactification X) :
    (baireMeasureSupport (baireMeasureOfHewittPoint p hp)).Nonempty ↔
      p ∈ Set.range (stoneCechUnit (α := X)) := by
  rw [baireMeasureSupport_baireMeasureOfHewittPoint p hp]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx⟩⟩

end HewittPointBaireMeasure

/-! ### 4. Baire-measure and zero-set ultrafilter characterization of realcompactness -/

section BaireRealcompactTFAE

/-- **Baire-measure and zero-set ultrafilter characterization of realcompactness**: for any
Tychonoff ($T_{3\frac{1}{2}}$) space $X$, the following are equivalent:
1. $X$ is realcompact;
2. every $\{0, 1\}$-valued Baire probability measure on $X$ has nonempty Baire support;
3. every zero-set ultrafilter in $\mathscr{Z}(X)$ with the countable intersection property is
   fixed. -/
theorem isRealcompactSpace_baire_tfae (X : Type u) [TopologicalSpace X] [T35Space X] :
    List.TFAE [
      IsRealcompactSpace X,
      ∀ (μ : @Measure X (TauCeti.baire X)),
        @IsZeroOneMeasure X (TauCeti.baire X) μ →
        @IsProbabilityMeasure X (TauCeti.baire X) μ →
        (baireMeasureSupport μ).Nonempty,
      ∀ 𝒰 : Set (Set X),
        IsSetUltrafilter (zeroSets X) 𝒰 →
        HasCountableIntersectionProperty 𝒰 →
        IsFixedSetFilter 𝒰
    ] := by
  tfae_have 1 → 3 := fun hX 𝒰 h𝒰 hcip ↦ by
    obtain ⟨p, hp, -⟩ := existsUnique_mem_iInter_closure_stoneCechUnit_of_isSetUltrafilter h𝒰
    have hpv : p ∈ hewittRealcompactification X :=
      mem_hewittRealcompactification_of_mem_iInter_closure_stoneCechUnit h𝒰 hcip hp
    rw [(isRealcompactSpace_iff_hewittRealcompactification_eq_range X).mp hX] at hpv
    obtain ⟨x, rfl⟩ := hpv
    exact ⟨x, mem_sInter_of_stoneCechUnit_mem_iInter_closure h𝒰 hp⟩
  tfae_have 3 → 2 := fun hfixed μ hzo hprob ↦ by
    exact (isFixedSetFilter_baireZeroSetUltrafilter_iff μ).mp
      (hfixed (baireZeroSetUltrafilter μ) (isSetUltrafilter_baireZeroSetUltrafilter μ)
        (hasCountableIntersectionProperty_baireZeroSetUltrafilter μ))
  tfae_have 2 → 1 := fun hsupp ↦ by
    refine (isRealcompactSpace_iff_hewittRealcompactification_eq_range X).mpr ?_
    refine Subset.antisymm (fun p hp ↦ ?_) (range_stoneCechUnit_subset_hewittRealcompactification X)
    exact (baireMeasureSupport_baireMeasureOfHewittPoint_nonempty_iff p hp).mp
      (hsupp (baireMeasureOfHewittPoint p hp)
        (isZeroOneMeasure_baireMeasureOfHewittPoint p hp)
        (isProbabilityMeasure_baireMeasureOfHewittPoint p hp))
  tfae_finish

/-- A Tychonoff space $X$ is realcompact if and only if every $\{0, 1\}$-valued Baire probability
measure on $X$ has nonempty Baire support. -/
theorem isRealcompactSpace_iff_forall_baireMeasureSupport_nonempty
    (X : Type u) [TopologicalSpace X] [T35Space X] :
    IsRealcompactSpace X ↔
      ∀ (μ : @Measure X (TauCeti.baire X)),
        @IsZeroOneMeasure X (TauCeti.baire X) μ →
        @IsProbabilityMeasure X (TauCeti.baire X) μ →
        (baireMeasureSupport μ).Nonempty :=
  (isRealcompactSpace_baire_tfae X).out 1 2

/-- A Tychonoff space $X$ is realcompact if and only if $\mathscr{Z}(X)$ admits no free
ultrafilter with the countable intersection property. -/
theorem isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets
    (X : Type u) [TopologicalSpace X] [T35Space X] :
    IsRealcompactSpace X ↔ HasNoFreeCIPSetUltrafilter (zeroSets X) :=
  ((isRealcompactSpace_baire_tfae X).out 1 3).trans
    (by
      rw [hasNoFreeCIPSetUltrafilter_iff]
      exact forall₃_congr fun _ _ _ ↦ not_isFreeSetFilter_iff_isFixedSetFilter.symm)

/-- Every $\{0, 1\}$-valued Baire probability measure on a realcompact space has nonempty Baire
support. -/
theorem baireMeasureSupport_nonempty_of_isRealcompactSpace {X : Type u} [TopologicalSpace X]
    (hX : IsRealcompactSpace X) (μ : @Measure X (TauCeti.baire X))
    [@IsZeroOneMeasure X (TauCeti.baire X) μ] [@IsProbabilityMeasure X (TauCeti.baire X) μ] :
    (baireMeasureSupport μ).Nonempty := by
  have : T35Space X := hX.t35Space
  exact ((isRealcompactSpace_iff_forall_baireMeasureSupport_nonempty X).mp hX) μ
    inferInstance inferInstance

end BaireRealcompactTFAE

/-! ### 5. Positive and negative witnesses -/

section Witnesses

/-- Every $\{0, 1\}$-valued Baire probability measure on $\mathbb{R}$ has nonempty Baire
support. -/
theorem baireMeasureSupport_nonempty_real (μ : @Measure ℝ (TauCeti.baire ℝ))
    [@IsZeroOneMeasure ℝ (TauCeti.baire ℝ) μ] [@IsProbabilityMeasure ℝ (TauCeti.baire ℝ) μ] :
    (baireMeasureSupport μ).Nonempty :=
  baireMeasureSupport_nonempty_of_isRealcompactSpace isRealcompactSpace_real μ

/-- The zero-set family $\mathscr{Z}(\mathbb{R})$ admits no free ultrafilter with the countable
intersection property. -/
theorem hasNoFreeCIPSetUltrafilter_zeroSets_real :
    HasNoFreeCIPSetUltrafilter (zeroSets ℝ) :=
  (isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets ℝ).mp isRealcompactSpace_real

/-- On the space of countable ordinals `TopologicalSpace.FirstUncountableOrdinal`, there exists a
$\{0, 1\}$-valued Baire probability measure with empty Baire support. -/
theorem exists_baireMeasureSupport_empty_firstUncountableOrdinal :
    ∃ (μ : @Measure FirstUncountableOrdinal (TauCeti.baire FirstUncountableOrdinal)),
      @IsZeroOneMeasure FirstUncountableOrdinal (TauCeti.baire FirstUncountableOrdinal) μ ∧
      @IsProbabilityMeasure FirstUncountableOrdinal (TauCeti.baire FirstUncountableOrdinal) μ ∧
      baireMeasureSupport μ = ∅ := by
  have : T5Space FirstUncountableOrdinal := t5Space_firstUncountableOrdinal
  have hnot := (isRealcompactSpace_iff_forall_baireMeasureSupport_nonempty
    FirstUncountableOrdinal).not.mp not_isRealcompactSpace_firstUncountableOrdinal
  push Not at hnot
  obtain ⟨μ, hzo, hprob, hemp⟩ := hnot
  exact ⟨μ, hzo, hprob, hemp⟩

/-- On the space of countable ordinals `TopologicalSpace.FirstUncountableOrdinal`, there exists a
free zero-set ultrafilter with the countable intersection property. -/
theorem not_hasNoFreeCIPSetUltrafilter_zeroSets_firstUncountableOrdinal :
    ¬ HasNoFreeCIPSetUltrafilter (zeroSets FirstUncountableOrdinal) := by
  have : T5Space FirstUncountableOrdinal := t5Space_firstUncountableOrdinal
  exact (isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets
    FirstUncountableOrdinal).not.mp not_isRealcompactSpace_firstUncountableOrdinal

/-- Positive non-vacuity witness: there exists a nontrivial Tychonoff space on which every
$\{0, 1\}$-valued Baire probability measure has nonempty Baire support. -/
theorem exists_nontrivial_forall_baireMeasureSupport_nonempty :
    ∃ (X : Type) (_ : Nontrivial X) (t : TopologicalSpace X),
      @T35Space X t ∧
      ∀ (μ : @Measure X (@TauCeti.baire X t)),
        @IsZeroOneMeasure X (@TauCeti.baire X t) μ →
        @IsProbabilityMeasure X (@TauCeti.baire X t) μ →
        (@baireMeasureSupport X t μ).Nonempty :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, fun μ hzo hprob ↦
    @baireMeasureSupport_nonempty_real μ hzo hprob⟩

/-- Negative non-tautology witness: there exists a nontrivial Tychonoff space carrying a
$\{0, 1\}$-valued Baire probability measure with empty Baire support. -/
theorem exists_nontrivial_t35Space_baireMeasureSupport_empty :
    ∃ (X : Type 1) (_ : Nontrivial X) (t : TopologicalSpace X),
      @T35Space X t ∧
      ∃ (μ : @Measure X (@TauCeti.baire X t)),
        @IsZeroOneMeasure X (@TauCeti.baire X t) μ ∧
        @IsProbabilityMeasure X (@TauCeti.baire X t) μ ∧
        @baireMeasureSupport X t μ = ∅ :=
  ⟨FirstUncountableOrdinal, inferInstance, inferInstance,
    have := t5Space_firstUncountableOrdinal; inferInstance,
    exists_baireMeasureSupport_empty_firstUncountableOrdinal⟩

end Witnesses

end MeasureTheory
