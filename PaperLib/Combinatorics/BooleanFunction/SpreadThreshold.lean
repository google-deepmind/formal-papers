module

public import PaperLib.Combinatorics.BooleanFunction.ExpectationThreshold
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Perm

/-!
# Spread Measures, Harris–Bollobás–Thomason Inequalities, and Park–Pham Corollaries

Structural API for $p$-biased product measures and expectation thresholds on finite set families:
minimal-generator decomposition of upper sets, $p$-smallness characterization via $q(\mathcal{F})$,
antitonicity and bijection equivariance, Harris's correlation inequality and Bollobás–Thomason
threshold amplification, $q$-spread measures and $q$-spread families with bipartite perfect
matching and general $H$-subgraph containment examples, and the principal corollaries of the
Park–Pham theorem (Talagrand's fractional equivalence, FKNP/ALWZ spread bounds, high-probability
Bollobás–Thomason amplification, perfect matching thresholds, and $H$-subgraph thresholds).

## Main declarations

- `BooleanFunction.upperClosureFamily_minimalElements`,
  `BooleanFunction.mem_upperClosureFamily_minimalElements_iff`,
  `BooleanFunction.isPSmall_iff_le_expectationThreshold`,
  `BooleanFunction.IsFractionallyPSmall.mono_right`,
  `BooleanFunction.IsFractionallyPSmall.anti_left`,
  `BooleanFunction.fractionalExpectationThreshold_pos`,
  `BooleanFunction.fractionalExpectationThreshold_lt_one`,
  `BooleanFunction.isFractionallyPSmall_of_lt_fractionalExpectationThreshold`,
  `BooleanFunction.thresholdProb_anti`, `BooleanFunction.criticalProb_anti`,
  `BooleanFunction.expectationThreshold_anti`,
  `BooleanFunction.fractionalExpectationThreshold_anti`
- `BooleanFunction.mapFamily`, `BooleanFunction.pBiasedMeasure_mapFamily`,
  `BooleanFunction.pBiasedCoordInf_mapFamily`, `BooleanFunction.pBiasedTotalInf_mapFamily`,
  `BooleanFunction.thresholdProb_mapFamily`, `BooleanFunction.criticalProb_mapFamily`,
  `BooleanFunction.expectationThreshold_mapFamily`,
  `BooleanFunction.fractionalExpectationThreshold_mapFamily`, `BooleanFunction.ellParam_mapFamily`
- `BooleanFunction.pBiasedMeasure_mul_le_pBiasedMeasure_inter`,
  `BooleanFunction.one_sub_pBiasedMeasure_one_sub_pow_le`,
  `BooleanFunction.one_sub_pBiasedMeasure_min_mul_le`,
  `BooleanFunction.bollobas_thomason_threshold_ratio`
- `BooleanFunction.IsSpreadMeasure`, `BooleanFunction.IsSpreadFamily`,
  `BooleanFunction.IsSpreadFamily.isSpreadMeasure_uniform`,
  `BooleanFunction.fractionalExpectationThreshold_le_of_isSpreadMeasure`,
  `BooleanFunction.expectationThreshold_le_of_isSpreadMeasure`,
  `BooleanFunction.fractionalExpectationThreshold_le_of_isSpreadFamily`,
  `BooleanFunction.expectationThreshold_le_of_isSpreadFamily`
- `BooleanFunction.permGraph`, `BooleanFunction.perfectMatchingGraphs`,
  `BooleanFunction.perfectMatchingFamily`,
  `BooleanFunction.isNontrivialUpperSet_perfectMatchingFamily`,
  `BooleanFunction.ellParam_perfectMatchingFamily`,
  `BooleanFunction.isSpreadFamily_perfectMatchingGraphs`,
  `BooleanFunction.fractionalExpectationThreshold_perfectMatchingFamily_le`,
  `BooleanFunction.subgraphFamily`, `BooleanFunction.isNontrivialUpperSet_subgraphFamily`,
  `BooleanFunction.ellParam_subgraphFamily_le`
- `BooleanFunction.criticalProb_div_log_le_expectationThreshold`,
  `BooleanFunction.exists_isPSmall_of_lt_criticalProb`,
  `BooleanFunction.exists_isPSmall_of_pBiasedMeasure_lt_half`,
  `BooleanFunction.fractionalExpectationThreshold_le_mul_expectationThreshold`,
  `BooleanFunction.talagrand_fractional_sandwich`, `BooleanFunction.talagrand_fractional_card`,
  `BooleanFunction.talagrand_fractional_upperClosure`,
  `BooleanFunction.one_half_le_pBiasedMeasure_of_talagrand`,
  `BooleanFunction.talagrand_fractional_cliqueFamily`,
  `BooleanFunction.park_pham_of_isSpreadMeasure`,
  `BooleanFunction.one_half_le_pBiasedMeasure_of_isSpreadMeasure`,
  `BooleanFunction.park_pham_of_isSpreadFamily`,
  `BooleanFunction.thresholdProb_le_park_pham`,
  `BooleanFunction.thresholdProb_one_sub_le_park_pham`,
  `BooleanFunction.one_sub_eps_le_pBiasedMeasure_of_park_pham`,
  `BooleanFunction.park_pham_perfectMatchingFamily`, `BooleanFunction.park_pham_subgraphFamily`

## References

* Eduard Inozemtsev, Andrey Kupavskii, *Frankl's diversity theorem for permutations*,
  arXiv:2602.11796 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

/-! ### Minimal-Generator Decomposition, Characterizations, and Antitonicity -/

section StructuralAPI
variable {X : Type*}

/-- Antitonicity of the integral expectation threshold in the set family $\mathcal{F}$. -/
theorem expectationThreshold_anti {ℱ₁ ℱ₂ : Set (Finset X)} (hSub : ℱ₁ ⊆ ℱ₂) :
    expectationThreshold ℱ₂ ≤ expectationThreshold ℱ₁ := by
  rw [expectationThreshold_def, expectationThreshold_def]
  by_cases hNe : ({p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ IsPSmall p ℱ₂}).Nonempty
  · exact csSup_le_csSup ⟨1, fun _ hp ↦ hp.1.2⟩ hNe fun p hp ↦ ⟨hp.1, hp.2.mono_right hSub⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hNe, Real.sSup_empty]
    exact Real.sSup_nonneg fun _ hp ↦ hp.1.1

variable [Fintype X]

/-- Every upper set on a finite ground type equals the upper closure of its minimal elements. -/
theorem upperClosureFamily_minimalElements {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) :
    upperClosureFamily (minimalElements ℱ) = ℱ := by
  classical
  ext A; simp only [mem_upperClosureFamily_iff, mem_minimalElements_iff]
  refine ⟨fun ⟨S, ⟨hS, _⟩, hSA⟩ ↦ hℱ hSA hS, fun hA ↦ ?_⟩
  obtain ⟨S, hS, hMin⟩ := Finset.exists_min_image (A.powerset.filter (· ∈ ℱ)) Finset.card
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self A, hA⟩⟩
  have hSA : S ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  refine ⟨S, ⟨(Finset.mem_filter.mp hS).2, fun T hT hTS ↦ Finset.eq_of_subset_of_card_le hTS <|
    hMin T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hTS.trans hSA), hT⟩)⟩, hSA⟩

/-- Membership in the upper closure of the minimal elements of an upper set $\mathcal{F}$ coincides
with membership in $\mathcal{F}$. -/
lemma mem_upperClosureFamily_minimalElements_iff {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    {A : Finset X} : A ∈ upperClosureFamily (minimalElements ℱ) ↔ A ∈ ℱ := by
  rw [upperClosureFamily_minimalElements hℱ]

/-- For a nontrivial upper set $\mathcal{F}$ and $p \in [0, 1]$, $\mathcal{F}$ is $p$-small iff
$p \le q(\mathcal{F})$. -/
theorem isPSmall_iff_le_expectationThreshold {ℱ : Set (Finset X)} (hℱ : IsNontrivialUpperSet ℱ)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : IsPSmall p ℱ ↔ p ≤ expectationThreshold ℱ :=
  ⟨le_expectationThreshold_of_isPSmall hp,
    fun hLe ↦ (isGreatest_expectationThreshold hℱ).1.2.anti_left hp.1 hLe⟩

/-- Any subfamily of a fractionally $p$-small family is fractionally $p$-small. -/
lemma IsFractionallyPSmall.mono_right {p : ℝ} {ℱ₁ ℱ₂ : Set (Finset X)} (hSub : ℱ₁ ⊆ ℱ₂)
    (h : IsFractionallyPSmall p ℱ₂) : IsFractionallyPSmall p ℱ₁ := by
  obtain ⟨g, hg0, hCov, hSum⟩ := h; exact ⟨g, hg0, fun A hA ↦ hCov A (hSub hA), hSum⟩

/-- Fractional $p$-smallness is downward closed in $p \ge 0$. -/
lemma IsFractionallyPSmall.anti_left {p₁ p₂ : ℝ} {ℱ : Set (Finset X)} (hp₁ : 0 ≤ p₁)
    (hLe : p₁ ≤ p₂) (h : IsFractionallyPSmall p₂ ℱ) : IsFractionallyPSmall p₁ ℱ := by
  obtain ⟨g, hg0, hCov, hSum⟩ := h
  exact ⟨g, hg0, hCov, (Finset.sum_le_sum fun S _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp₁ hLe S.card) (hg0 S)).trans hSum⟩

/-- Every nontrivial upper set has strictly positive fractional expectation threshold. -/
theorem fractionalExpectationThreshold_pos {ℱ : Set (Finset X)} (hℱ : IsNontrivialUpperSet ℱ) :
    0 < fractionalExpectationThreshold ℱ :=
  (expectationThreshold_pos hℱ).trans_le (expectationThreshold_le_fractionalExpectationThreshold ℱ)

/-- Every nontrivial upper set has fractional expectation threshold strictly less than $1$. -/
theorem fractionalExpectationThreshold_lt_one {ℱ : Set (Finset X)} (hℱ : IsNontrivialUpperSet ℱ) :
    fractionalExpectationThreshold ℱ < 1 :=
  (fractionalExpectationThreshold_le_criticalProb hℱ).trans_lt (criticalProb_lt_one hℱ)

/-- Every $p \in [0, q_f(\mathcal{F}))$ witnesses fractional $p$-smallness of a nontrivial upper
set $\mathcal{F}$. -/
theorem isFractionallyPSmall_of_lt_fractionalExpectationThreshold {ℱ : Set (Finset X)}
    (hℱ : IsNontrivialUpperSet ℱ) {p : ℝ} (hp0 : 0 ≤ p)
    (hlt : p < fractionalExpectationThreshold ℱ) : IsFractionallyPSmall p ℱ := by
  have hNe : ({q : ℝ | q ∈ Set.Icc (0 : ℝ) 1 ∧ IsFractionallyPSmall q ℱ}).Nonempty :=
    ⟨0, ⟨le_rfl, zero_le_one⟩,
      (isPSmall_zero_of_empty_notMem hℱ.empty_notMem).isFractionallyPSmall⟩
  obtain ⟨q, hq, hpq⟩ := exists_lt_of_lt_csSup hNe hlt
  exact hq.2.anti_left hp0 hpq.le

/-- Antitonicity of the $\alpha$-threshold probability in $\mathcal{F}$ for $\alpha \le 1$. -/
theorem thresholdProb_anti {ℱ₁ ℱ₂ : Set (Finset X)} (h₁ : IsNontrivialUpperSet ℱ₁)
    (hSub : ℱ₁ ⊆ ℱ₂) {α : ℝ} (hα : α ≤ 1) : thresholdProb α ℱ₂ ≤ thresholdProb α ℱ₁ := by
  classical
  rw [thresholdProb_def, thresholdProb_def]
  refine csInf_le_csInf ⟨0, fun _ hp ↦ hp.1.1⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    fun p hp ↦ ⟨hp.1, hp.2.trans (pBiasedMeasure_mono hp.1 hSub)⟩
  simpa [h₁.univ_mem] using hα

/-- Antitonicity of the critical probability in the set family $\mathcal{F}$. -/
theorem criticalProb_anti {ℱ₁ ℱ₂ : Set (Finset X)} (h₁ : IsNontrivialUpperSet ℱ₁)
    (hSub : ℱ₁ ⊆ ℱ₂) : criticalProb ℱ₂ ≤ criticalProb ℱ₁ := thresholdProb_anti h₁ hSub (by norm_num)

/-- Antitonicity of the fractional expectation threshold in the set family $\mathcal{F}$. -/
theorem fractionalExpectationThreshold_anti {ℱ₁ ℱ₂ : Set (Finset X)} (hSub : ℱ₁ ⊆ ℱ₂) :
    fractionalExpectationThreshold ℱ₂ ≤ fractionalExpectationThreshold ℱ₁ := by
  rw [fractionalExpectationThreshold_def, fractionalExpectationThreshold_def]
  by_cases hNe : ({p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ IsFractionallyPSmall p ℱ₂}).Nonempty
  · exact csSup_le_csSup ⟨1, fun _ hp ↦ hp.1.2⟩ hNe fun p hp ↦ ⟨hp.1, hp.2.mono_right hSub⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hNe, Real.sSup_empty]
    exact Real.sSup_nonneg fun _ hp ↦ hp.1.1
end StructuralAPI

/-! ### Bijection Equivariance -/

section BijectionEquivariance
variable {X Y : Type*}

/-- Pushforward of $\mathcal{F} \subseteq \mathcal{P}(X)$ along a bijection $e : X \simeq Y$. -/
def mapFamily (e : X ≃ Y) (ℱ : Set (Finset X)) : Set (Finset Y) :=
  {B | B.map e.symm.toEmbedding ∈ ℱ}

/-- Definitional unfolding of `BooleanFunction.mapFamily`. -/
lemma mapFamily_def (e : X ≃ Y) (ℱ : Set (Finset X)) :
    mapFamily e ℱ = {B | B.map e.symm.toEmbedding ∈ ℱ} := rfl

/-- Membership characterization for `BooleanFunction.mapFamily`. -/
@[simp, grind =] lemma mem_mapFamily_iff {e : X ≃ Y} {ℱ : Set (Finset X)} {B : Finset Y} :
    B ∈ mapFamily e ℱ ↔ B.map e.symm.toEmbedding ∈ ℱ := Iff.rfl

private lemma map_symm_map (e : X ≃ Y) (A : Finset X) :
    (A.map e.toEmbedding).map e.symm.toEmbedding = A := by ext x; simp

private lemma map_map_symm (e : X ≃ Y) (B : Finset Y) :
    (B.map e.symm.toEmbedding).map e.toEmbedding = B := by ext y; simp

private def finsetMapEquiv (e : X ≃ Y) : Finset X ≃ Finset Y :=
  ⟨fun A ↦ A.map e.toEmbedding, fun B ↦ B.map e.symm.toEmbedding, map_symm_map e, map_map_symm e⟩

/-- Pushing forward along $e$ and then $e^{-1}$ recovers the original set family. -/
lemma mapFamily_symm_mapFamily (e : X ≃ Y) (ℱ : Set (Finset X)) :
    mapFamily e.symm (mapFamily e ℱ) = ℱ := by
  ext A; simp only [mem_mapFamily_iff, Equiv.symm_symm, map_symm_map]

/-- Pushing forward along a bijection preserves upward closure. -/
lemma isUpperSet_mapFamily (e : X ≃ Y) {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) :
    IsUpperSet (mapFamily e ℱ) := fun _ _ hSub hA ↦ hℱ (Finset.map_subset_map.mpr hSub) hA

private lemma IsPSmall.mapFamily (e : X ≃ Y) {p : ℝ} {ℱ : Set (Finset X)} (h : IsPSmall p ℱ) :
    IsPSmall p (mapFamily e ℱ) := by
  obtain ⟨𝒢, hCov, hSum⟩ := h
  refine ⟨𝒢.map (finsetMapEquiv e).toEmbedding, fun B hB ↦ ?_, by
    rw [Finset.sum_map]; simpa [finsetMapEquiv] using hSum⟩
  obtain ⟨S, hS, hSub⟩ := hCov hB
  exact ⟨S.map e.toEmbedding, Finset.mem_map_of_mem _ hS, by
    simpa [map_map_symm] using Finset.map_subset_map (f := e.toEmbedding).mpr hSub⟩

/-- $p$-smallness is invariant under bijections of the ground type. -/
lemma isPSmall_mapFamily_iff (e : X ≃ Y) {p : ℝ} {ℱ : Set (Finset X)} :
    IsPSmall p (mapFamily e ℱ) ↔ IsPSmall p ℱ :=
  ⟨fun h ↦ by simpa [mapFamily_symm_mapFamily] using h.mapFamily e.symm, IsPSmall.mapFamily e⟩

/-- The integral expectation threshold is invariant under bijections of the ground type. -/
theorem expectationThreshold_mapFamily (e : X ≃ Y) (ℱ : Set (Finset X)) :
    expectationThreshold (mapFamily e ℱ) = expectationThreshold ℱ := by
  simp only [expectationThreshold_def, isPSmall_mapFamily_iff]

variable [Fintype X] [Fintype Y]

/-- Pushing forward along a bijection preserves `BooleanFunction.IsNontrivialUpperSet`. -/
lemma isNontrivialUpperSet_mapFamily (e : X ≃ Y) {ℱ : Set (Finset X)}
    (hℱ : IsNontrivialUpperSet ℱ) : IsNontrivialUpperSet (mapFamily e ℱ) := by
  refine (isNontrivialUpperSet_iff _).mpr ⟨isUpperSet_mapFamily e hℱ.isUpperSet,
    by simpa [mem_mapFamily_iff] using hℱ.empty_notMem, ?_⟩
  have hU : (Finset.univ : Finset Y).map e.symm.toEmbedding = Finset.univ := by ext x; simp
  simpa [mem_mapFamily_iff, hU] using hℱ.univ_mem

/-- The $p$-biased product measure is invariant under bijections of the ground type. -/
theorem pBiasedMeasure_mapFamily (e : X ≃ Y) (p : ℝ) (ℱ : Set (Finset X)) :
    pBiasedMeasure p (mapFamily e ℱ) = pBiasedMeasure p ℱ := by
  classical
  rw [pBiasedMeasure_def, pBiasedMeasure_def]
  refine Fintype.sum_equiv (finsetMapEquiv e.symm) _ _ fun B ↦ ?_
  have hW : pBiasedWeight p B = pBiasedWeight p (B.map e.symm.toEmbedding) := by
    simp [pBiasedWeight_def, Fintype.card_congr e]
  by_cases hB : B.map e.symm.toEmbedding ∈ ℱ <;> simp [finsetMapEquiv, mem_mapFamily_iff, hB, hW]

/-- Coordinate influence is equivariant under bijections of the ground type. -/
theorem pBiasedCoordInf_mapFamily (e : X ≃ Y) (p : ℝ) (x : X) (ℱ : Set (Finset X)) :
    pBiasedCoordInf p (e x) (mapFamily e ℱ) = pBiasedCoordInf p x ℱ := by
  classical
  rw [pBiasedCoordInf_def, pBiasedCoordInf_def, ← pBiasedMeasure_mapFamily e]
  congr 1; ext B
  have hIns : (insert (e x) B).map e.symm.toEmbedding = insert x (B.map e.symm.toEmbedding) := by
    ext z; simp
  have hEr : (B.erase (e x)).map e.symm.toEmbedding = (B.map e.symm.toEmbedding).erase x := by
    ext z; simp
  simp only [Set.mem_ofPred_eq, mem_mapFamily_iff, hIns, hEr]

/-- Total influence is invariant under bijections of the ground type. -/
theorem pBiasedTotalInf_mapFamily (e : X ≃ Y) (p : ℝ) (ℱ : Set (Finset X)) :
    pBiasedTotalInf p (mapFamily e ℱ) = pBiasedTotalInf p ℱ := by
  rw [pBiasedTotalInf_def, pBiasedTotalInf_def, ← e.sum_comp]
  exact Finset.sum_congr rfl fun x _ ↦ pBiasedCoordInf_mapFamily e p x ℱ

/-- The $\alpha$-threshold probability is invariant under bijections of the ground type. -/
theorem thresholdProb_mapFamily (e : X ≃ Y) (α : ℝ) (ℱ : Set (Finset X)) :
    thresholdProb α (mapFamily e ℱ) = thresholdProb α ℱ := by
  simp only [thresholdProb_def, pBiasedMeasure_mapFamily]

/-- The critical probability is invariant under bijections of the ground type. -/
theorem criticalProb_mapFamily (e : X ≃ Y) (ℱ : Set (Finset X)) :
    criticalProb (mapFamily e ℱ) = criticalProb ℱ := thresholdProb_mapFamily e (1 / 2) ℱ

private lemma IsFractionallyPSmall.mapFamily (e : X ≃ Y) {p : ℝ} {ℱ : Set (Finset X)}
    (h : IsFractionallyPSmall p ℱ) : IsFractionallyPSmall p (mapFamily e ℱ) := by
  obtain ⟨g, hg0, hCov, hSum⟩ := h
  refine ⟨fun T ↦ g (T.map e.symm.toEmbedding), fun _ ↦ hg0 _, fun B hB ↦ ?_,
    (Fintype.sum_equiv (finsetMapEquiv e.symm) _ _ fun _ ↦ by simp [finsetMapEquiv]).trans_le hSum⟩
  refine (hCov _ hB).trans_eq <| Finset.sum_nbij (fun S ↦ S.map e.toEmbedding)
    (fun S hS ↦ Finset.mem_powerset.mpr <| by
      simpa [map_map_symm] using Finset.map_subset_map (f := e.toEmbedding).mpr
        (Finset.mem_powerset.mp hS))
    (fun _ _ _ _ hEq ↦ (finsetMapEquiv e).injective hEq)
    (fun T hT ↦ ⟨T.map e.symm.toEmbedding,
      Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.map_subset_map.mpr
        (Finset.mem_powerset.mp (Finset.mem_coe.mp hT)))), map_map_symm e T⟩)
    (fun _ _ ↦ by simp [map_symm_map])

/-- Fractional $p$-smallness is invariant under bijections of the ground type. -/
lemma isFractionallyPSmall_mapFamily_iff (e : X ≃ Y) {p : ℝ} {ℱ : Set (Finset X)} :
    IsFractionallyPSmall p (mapFamily e ℱ) ↔ IsFractionallyPSmall p ℱ :=
  ⟨fun h ↦ by simpa [mapFamily_symm_mapFamily] using h.mapFamily e.symm,
    IsFractionallyPSmall.mapFamily e⟩

/-- The fractional expectation threshold is invariant under bijections of the ground type. -/
theorem fractionalExpectationThreshold_mapFamily (e : X ≃ Y) (ℱ : Set (Finset X)) :
    fractionalExpectationThreshold (mapFamily e ℱ) = fractionalExpectationThreshold ℱ := by
  simp only [fractionalExpectationThreshold_def, isFractionallyPSmall_mapFamily_iff]

private lemma maxMinimalCard_mapFamily_le (e : X ≃ Y) (ℱ : Set (Finset X)) :
    maxMinimalCard (mapFamily e ℱ) ≤ maxMinimalCard ℱ := by
  rw [maxMinimalCard_def, maxMinimalCard_def]
  refine Finset.sup_le fun S hS ↦ ?_
  obtain ⟨hSℱ, hSMin⟩ := mem_minimalElements_iff.mp hS
  have hMem : S.map e.symm.toEmbedding ∈ minimalElements ℱ := by
    rw [mem_minimalElements_iff]; refine ⟨hSℱ, fun T hT hSub ↦ ?_⟩
    have hT' : T.map e.toEmbedding ∈ mapFamily e ℱ := by
      simpa [mem_mapFamily_iff, map_symm_map] using hT
    have hSub' : T.map e.toEmbedding ⊆ S := by
      simpa [map_map_symm] using Finset.map_subset_map (f := e.toEmbedding).mpr hSub
    simpa [map_symm_map] using congrArg (Finset.map e.symm.toEmbedding) (hSMin _ hT' hSub')
  simpa using Finset.le_sup (f := Finset.card) hMem

/-- The floored minimal-element width is invariant under bijections of the ground type. -/
theorem ellParam_mapFamily (e : X ≃ Y) (ℱ : Set (Finset X)) :
    ellParam (mapFamily e ℱ) = ellParam ℱ := by
  have hEq : maxMinimalCard (mapFamily e ℱ) = maxMinimalCard ℱ :=
    le_antisymm (maxMinimalCard_mapFamily_le e ℱ)
      (by simpa [mapFamily_symm_mapFamily] using maxMinimalCard_mapFamily_le e.symm (mapFamily e ℱ))
  rw [ellParam_def, ellParam_def, hEq]
end BijectionEquivariance

/-! ### Harris's Correlation Inequality and Bollobás–Thomason Amplification -/

section HarrisAndBollobasThomason

private def sliceZero {n : ℕ} (ℱ : Set (Finset (Fin (n + 1)))) : Set (Finset (Fin n)) :=
  {A | A.map (Fin.succEmb n) ∈ ℱ}

private def sliceOne {n : ℕ} (ℱ : Set (Finset (Fin (n + 1)))) : Set (Finset (Fin n)) :=
  {A | insert 0 (A.map (Fin.succEmb n)) ∈ ℱ}

private lemma sum_finset_fin_succ {n : ℕ} (g : Finset (Fin (n + 1)) → ℝ) :
    ∑ B : Finset (Fin (n + 1)), g B =
      (∑ A : Finset (Fin n), g (A.map (Fin.succEmb n))) +
        ∑ A : Finset (Fin n), g (insert 0 (A.map (Fin.succEmb n))) := by
  let e : Finset (Fin n) ⊕ Finset (Fin n) ≃ Finset (Fin (n + 1)) :=
    ⟨Sum.elim (fun A ↦ A.map (Fin.succEmb n)) (fun A ↦ insert 0 (A.map (Fin.succEmb n))),
      fun B ↦ let A := Finset.univ.filter (fun i : Fin n ↦ i.succ ∈ B)
        if (0 : Fin (n + 1)) ∈ B then Sum.inr A else Sum.inl A,
      fun s ↦ by
        rcases s with A | A
        · have h0 : (0 : Fin (n + 1)) ∉ A.map (Fin.succEmb n) := by simp
          simp only [Sum.elim_inl, h0, ↓reduceIte, Sum.inl.injEq]; ext i; simp
        · simp only [Sum.elim_inr, Finset.mem_insert_self, ↓reduceIte, Sum.inr.injEq]; ext i; simp,
      fun B ↦ by
        by_cases h0 : (0 : Fin (n + 1)) ∈ B
        · simp only [h0, ↓reduceIte, Sum.elim_inr]; ext j
          exact Fin.cases (by simp [h0]) (fun _ ↦ by simp) j
        · simp only [h0, ↓reduceIte, Sum.elim_inl]; ext j
          exact Fin.cases (by simp [h0]) (fun _ ↦ by simp) j⟩
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]; rfl

private lemma pBiasedWeight_map_succ {n : ℕ} (p : ℝ) (A : Finset (Fin n)) :
    pBiasedWeight p (A.map (Fin.succEmb n)) = (1 - p) * pBiasedWeight p A := by
  rw [pBiasedWeight_def, pBiasedWeight_def, Finset.card_map, Fintype.card_fin, Fintype.card_fin,
    Nat.succ_sub ((Finset.card_le_univ A).trans_eq (Fintype.card_fin n)), pow_succ]; ring

private lemma pBiasedWeight_insert_zero_map_succ {n : ℕ} (p : ℝ) (A : Finset (Fin n)) :
    pBiasedWeight p (insert 0 (A.map (Fin.succEmb n))) = p * pBiasedWeight p A := by
  have h0 : (0 : Fin (n + 1)) ∉ A.map (Fin.succEmb n) := by simp
  rw [pBiasedWeight_def, pBiasedWeight_def, Finset.card_insert_of_notMem h0, Finset.card_map,
    Fintype.card_fin, Fintype.card_fin, Nat.succ_sub_succ, pow_succ]; ring

private lemma pBiasedMeasure_fin_succ {n : ℕ} (p : ℝ) (ℱ : Set (Finset (Fin (n + 1)))) :
    pBiasedMeasure p ℱ =
      (1 - p) * pBiasedMeasure p (sliceZero ℱ) + p * pBiasedMeasure p (sliceOne ℱ) := by
  classical
  rw [pBiasedMeasure_def, sum_finset_fin_succ, pBiasedMeasure_def, pBiasedMeasure_def,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hA : A.map (Fin.succEmb n) ∈ ℱ <;> simp [sliceZero, hA, pBiasedWeight_map_succ]
  · refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hA : insert 0 (A.map (Fin.succEmb n)) ∈ ℱ <;>
      simp [sliceOne, hA, pBiasedWeight_insert_zero_map_succ]

private lemma pBiasedMeasure_fin_zero (p : ℝ) (ℱ : Set (Finset (Fin 0))) [Decidable (∅ ∈ ℱ)] :
    pBiasedMeasure p ℱ = if ∅ ∈ ℱ then 1 else 0 := by
  classical
  rw [pBiasedMeasure_def, Finset.sum_eq_single ∅]
  · simp [pBiasedWeight_def]
  · intro A _ hNe; exact absurd (Subsingleton.elim A ∅) hNe
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma harris_fin : ∀ (n : ℕ) {ℱ 𝒢 : Set (Finset (Fin n))},
    IsUpperSet ℱ → IsUpperSet 𝒢 → ∀ {p : ℝ}, p ∈ Set.Icc (0 : ℝ) 1 →
    pBiasedMeasure p ℱ * pBiasedMeasure p 𝒢 ≤ pBiasedMeasure p (ℱ ∩ 𝒢)
  | 0, ℱ, 𝒢, _, _, p, _ => by
    classical
    rw [pBiasedMeasure_fin_zero, pBiasedMeasure_fin_zero, pBiasedMeasure_fin_zero]
    by_cases hF : (∅ : Finset (Fin 0)) ∈ ℱ <;> by_cases hG : (∅ : Finset (Fin 0)) ∈ 𝒢 <;>
      simp [hF, hG]
  | n + 1, ℱ, 𝒢, hℱ, h𝒢, p, hp => by
    have hF0 : IsUpperSet (sliceZero ℱ) := fun _ _ h hA ↦ hℱ (Finset.map_subset_map.mpr h) hA
    have hF1 : IsUpperSet (sliceOne ℱ) := fun _ _ h hA ↦
      hℱ (Finset.insert_subset_insert 0 (Finset.map_subset_map.mpr h)) hA
    have hG0 : IsUpperSet (sliceZero 𝒢) := fun _ _ h hA ↦ h𝒢 (Finset.map_subset_map.mpr h) hA
    have hG1 : IsUpperSet (sliceOne 𝒢) := fun _ _ h hA ↦
      h𝒢 (Finset.insert_subset_insert 0 (Finset.map_subset_map.mpr h)) hA
    have hA : pBiasedMeasure p (sliceZero ℱ) ≤ pBiasedMeasure p (sliceOne ℱ) :=
      pBiasedMeasure_mono hp fun _ h ↦ hℱ (Finset.subset_insert 0 _) h
    have hB : pBiasedMeasure p (sliceZero 𝒢) ≤ pBiasedMeasure p (sliceOne 𝒢) :=
      pBiasedMeasure_mono hp fun _ h ↦ h𝒢 (Finset.subset_insert 0 _) h
    have hCheb : 0 ≤ p * (1 - p) *
        (pBiasedMeasure p (sliceOne ℱ) - pBiasedMeasure p (sliceZero ℱ)) *
        (pBiasedMeasure p (sliceOne 𝒢) - pBiasedMeasure p (sliceZero 𝒢)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2)) (sub_nonneg.mpr hA))
        (sub_nonneg.mpr hB)
    rw [pBiasedMeasure_fin_succ p ℱ, pBiasedMeasure_fin_succ p 𝒢, pBiasedMeasure_fin_succ p (ℱ ∩ 𝒢)]
    have hI0 : sliceZero (ℱ ∩ 𝒢) = sliceZero ℱ ∩ sliceZero 𝒢 := rfl
    have hI1 : sliceOne (ℱ ∩ 𝒢) = sliceOne ℱ ∩ sliceOne 𝒢 := rfl
    rw [hI0, hI1]; nlinarith [harris_fin n hF0 hG0 hp, harris_fin n hF1 hG1 hp, hp.1, hp.2]

/-- **Harris's correlation inequality**: any two upper sets on a finite ground type are positively
correlated under every $p$-biased product measure ($p \in [0, 1]$). -/
theorem pBiasedMeasure_mul_le_pBiasedMeasure_inter {X : Type*} [Fintype X]
    {ℱ 𝒢 : Set (Finset X)} (hℱ : IsUpperSet ℱ) (h𝒢 : IsUpperSet 𝒢)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    pBiasedMeasure p ℱ * pBiasedMeasure p 𝒢 ≤ pBiasedMeasure p (ℱ ∩ 𝒢) := by
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  rw [← pBiasedMeasure_mapFamily e p ℱ, ← pBiasedMeasure_mapFamily e p 𝒢,
    ← pBiasedMeasure_mapFamily e p (ℱ ∩ 𝒢)]
  exact harris_fin (Fintype.card X) (isUpperSet_mapFamily e hℱ) (isUpperSet_mapFamily e h𝒢) hp

private lemma union_coupling_fin : ∀ (n : ℕ) (q p : ℝ) (ℱ : Set (Finset (Fin n)))
    [DecidablePred (· ∈ ℱ)],
    pBiasedMeasure (q + p - q * p) ℱ =
      ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        if A ∪ B ∈ ℱ then pBiasedWeight q A * pBiasedWeight p B else 0
  | 0, q, p, ℱ, _ => by
    rw [pBiasedMeasure_fin_zero, Finset.sum_eq_single ∅]
    · rw [Finset.sum_eq_single ∅]
      · simp [pBiasedWeight_def]
      · intro B _ hNe; exact absurd (Subsingleton.elim B ∅) hNe
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · intro A _ hNe; exact absurd (Subsingleton.elim A ∅) hNe
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  | n + 1, q, p, ℱ, _ => by
    classical
    rw [pBiasedMeasure_fin_succ, union_coupling_fin n q p (sliceZero ℱ),
      union_coupling_fin n q p (sliceOne ℱ), sum_finset_fin_succ]
    simp_rw [sum_finset_fin_succ, Finset.sum_add_distrib, Finset.insert_union, Finset.union_insert,
      Finset.insert_idem, ← Finset.map_union, pBiasedWeight_map_succ,
      pBiasedWeight_insert_zero_map_succ]
    have hTerm : ∀ (c : ℝ) (ℋ : Set (Finset (Fin n))) [DecidablePred (· ∈ ℋ)],
        c * ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
          (if A ∪ B ∈ ℋ then pBiasedWeight q A * pBiasedWeight p B else 0) =
        ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
          if A ∪ B ∈ ℋ then c * (pBiasedWeight q A * pBiasedWeight p B) else 0 := fun c ℋ _ ↦ by
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [hTerm, hTerm]; simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
    by_cases h0 : (A ∪ B).map (Fin.succEmb n) ∈ ℱ <;>
      by_cases h1 : insert 0 ((A ∪ B).map (Fin.succEmb n)) ∈ ℱ <;>
      simp only [sliceZero, sliceOne, Set.mem_ofPred_eq, h0, h1, ↓reduceIte] <;> ring

private lemma one_sub_pBiasedMeasure_union_fin {n : ℕ} {ℱ : Set (Finset (Fin n))}
    (hℱ : IsUpperSet ℱ) {q p : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    1 - pBiasedMeasure (q + p - q * p) ℱ ≤ (1 - pBiasedMeasure q ℱ) * (1 - pBiasedMeasure p ℱ) := by
  classical
  rw [← pBiasedMeasure_compl, ← pBiasedMeasure_compl, ← pBiasedMeasure_compl,
    union_coupling_fin n q p ℱᶜ, pBiasedMeasure_def, pBiasedMeasure_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun A _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun B _ ↦ ?_
  have hW : 0 ≤ pBiasedWeight q A * pBiasedWeight p B :=
    mul_nonneg (pBiasedWeight_nonneg hq A) (pBiasedWeight_nonneg hp B)
  by_cases hAB : A ∪ B ∈ ℱᶜ
  · have hA : A ∈ ℱᶜ := fun hM ↦ hAB (hℱ Finset.subset_union_left hM)
    have hB : B ∈ ℱᶜ := fun hM ↦ hAB (hℱ Finset.subset_union_right hM)
    simp only [hAB, hA, hB, ↓reduceIte, le_refl]
  · simp only [hAB, ↓reduceIte]
    by_cases hA : A ∈ ℱᶜ <;> by_cases hB : B ∈ ℱᶜ <;>
      simp only [hA, hB, ↓reduceIte, mul_zero, zero_mul, le_refl, hW]

private lemma one_sub_pow_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    1 - (1 - p) ^ k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1])),
    sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hp.2) k)⟩

private lemma one_sub_pow_le_mul {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    1 - (1 - p) ^ k ≤ (k : ℝ) * p := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hPowLe : (1 - p) ^ k ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1])
    push_cast; rw [pow_succ]; nlinarith [hp.1]

/-- **Bollobás–Thomason amplification (exact coupling form)**: for any upper set $\mathcal{F}$,
$p \in [0, 1]$, and $k \in \mathbb{N}$,
$1 - \mu_{1 - (1 - p)^k}(\mathcal{F}) \le (1 - \mu_p(\mathcal{F}))^k$. -/
theorem one_sub_pBiasedMeasure_one_sub_pow_le {X : Type*} [Fintype X] {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    1 - pBiasedMeasure (1 - (1 - p) ^ k) ℱ ≤ (1 - pBiasedMeasure p ℱ) ^ k := by
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  rw [← pBiasedMeasure_mapFamily e (1 - (1 - p) ^ k) ℱ, ← pBiasedMeasure_mapFamily e p ℱ]
  have hUp := isUpperSet_mapFamily e hℱ
  induction k with
  | zero =>
    simp only [pow_zero, sub_self]
    linarith [pBiasedMeasure_nonneg ⟨le_rfl, zero_le_one⟩ (mapFamily e ℱ)]
  | succ k ih =>
    have hAlg : (1 - (1 - p) ^ k) + p - (1 - (1 - p) ^ k) * p = 1 - (1 - p) ^ (k + 1) := by
      rw [pow_succ]; ring
    calc 1 - pBiasedMeasure (1 - (1 - p) ^ (k + 1)) (mapFamily e ℱ)
          = 1 - pBiasedMeasure ((1 - (1 - p) ^ k) + p - (1 - (1 - p) ^ k) * p) (mapFamily e ℱ) :=
            by rw [hAlg]
      _ ≤ (1 - pBiasedMeasure (1 - (1 - p) ^ k) (mapFamily e ℱ)) *
            (1 - pBiasedMeasure p (mapFamily e ℱ)) :=
          one_sub_pBiasedMeasure_union_fin hUp (one_sub_pow_mem_Icc hp k) hp
      _ ≤ (1 - pBiasedMeasure p (mapFamily e ℱ)) ^ k * (1 - pBiasedMeasure p (mapFamily e ℱ)) :=
          mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (pBiasedMeasure_le_one hp _))
      _ = (1 - pBiasedMeasure p (mapFamily e ℱ)) ^ (k + 1) := (pow_succ _ k).symm

/-- **Bollobás–Thomason amplification (linearized density form)**: for any upper set $\mathcal{F}$,
$p \in [0, 1]$, and $k \in \mathbb{N}$,
$1 - \mu_{\min(k p, 1)}(\mathcal{F}) \le (1 - \mu_p(\mathcal{F}))^k$. -/
theorem one_sub_pBiasedMeasure_min_mul_le {X : Type*} [Fintype X] {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    1 - pBiasedMeasure (min ((k : ℝ) * p) 1) ℱ ≤ (1 - pBiasedMeasure p ℱ) ^ k := by
  have hq := one_sub_pow_mem_Icc hp k
  have hMinIcc : min ((k : ℝ) * p) 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min (mul_nonneg (Nat.cast_nonneg k) hp.1) zero_le_one, min_le_right _ _⟩
  have hMono := monotoneOn_pBiasedMeasure hℱ hq hMinIcc (le_min (one_sub_pow_le_mul hp k) hq.2)
  linarith [one_sub_pBiasedMeasure_one_sub_pow_le hℱ hp k]

/-- **Bollobás–Thomason threshold ratio**: for a nontrivial upper set $\mathcal{F}$,
$0 < \alpha < \beta < 1$, and $k \in \mathbb{N}$ with $(1 - \alpha)^k \le 1 - \beta$,
$p_\beta(\mathcal{F}) \le 1 - (1 - p_\alpha(\mathcal{F}))^k \le k \, p_\alpha(\mathcal{F})$. -/
theorem bollobas_thomason_threshold_ratio {X : Type*} [Fintype X] {ℱ : Set (Finset X)}
    (hℱ : IsNontrivialUpperSet ℱ) {α β : ℝ} (hα0 : 0 < α) (hαβ : α < β) (hβ1 : β < 1)
    {k : ℕ} (hk : (1 - α) ^ k ≤ 1 - β) :
    thresholdProb β ℱ ≤ 1 - (1 - thresholdProb α ℱ) ^ k ∧
      thresholdProb β ℱ ≤ (k : ℝ) * thresholdProb α ℱ := by
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα0, hαβ.trans hβ1⟩
  have hβ : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα0.trans hαβ, hβ1⟩
  have hp := thresholdProb_mem_Ioo hℱ hα
  have hpIcc : thresholdProb α ℱ ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have hAmp := one_sub_pBiasedMeasure_one_sub_pow_le hℱ.isUpperSet hpIcc k
  rw [pBiasedMeasure_thresholdProb hℱ hα] at hAmp
  have hFirst : thresholdProb β ℱ ≤ 1 - (1 - thresholdProb α ℱ) ^ k :=
    (thresholdProb_le_iff hℱ hβ (one_sub_pow_mem_Icc hpIcc k)).mpr (by linarith)
  exact ⟨hFirst, hFirst.trans (one_sub_pow_le_mul hpIcc k)⟩
end HarrisAndBollobasThomason

/-! ### Spread Measures, Spread Families, and Witnesses -/

section SpreadMeasuresAndFamilies
variable {X : Type*} [DecidableEq X]

/-- A nonempty finite family $\mathcal{H} \subseteq \mathcal{P}(X)$ is $q$-spread ($q \ge 0$) if
$|\{A \in \mathcal{H} \mid S \subseteq A\}| \le q^{|S|}\,|\mathcal{H}|$ for all $S \subseteq X$. -/
def IsSpreadFamily (q : ℝ) (ℋ : Finset (Finset X)) : Prop :=
  0 ≤ q ∧ ℋ.Nonempty ∧
    ∀ S : Finset X, ((ℋ.filter (fun A ↦ S ⊆ A)).card : ℝ) ≤ q ^ S.card * (ℋ.card : ℝ)

/-- Definitional characterization of `BooleanFunction.IsSpreadFamily`. -/
lemma isSpreadFamily_def (q : ℝ) (ℋ : Finset (Finset X)) :
    IsSpreadFamily q ℋ ↔ 0 ≤ q ∧ ℋ.Nonempty ∧
      ∀ S : Finset X, ((ℋ.filter (fun A ↦ S ⊆ A)).card : ℝ) ≤ q ^ S.card * (ℋ.card : ℝ) := Iff.rfl

/-- Simp characterization of `BooleanFunction.IsSpreadFamily`. -/
@[simp, grind =] lemma isSpreadFamily_iff (q : ℝ) (ℋ : Finset (Finset X)) :
    IsSpreadFamily q ℋ ↔ 0 ≤ q ∧ ℋ.Nonempty ∧
      ∀ S : Finset X, ((ℋ.filter (fun A ↦ S ⊆ A)).card : ℝ) ≤ q ^ S.card * (ℋ.card : ℝ) := Iff.rfl

/-- The upper closure of a $q$-spread family has integral expectation threshold at most $q$. -/
theorem expectationThreshold_le_of_isSpreadFamily {q : ℝ} {ℋ : Finset (Finset X)}
    (hℋ : IsSpreadFamily q ℋ) : expectationThreshold (upperClosureFamily ℋ) ≤ q := by
  obtain ⟨hq0, hNe, hSp⟩ := hℋ
  have hCardPos : (0 : ℝ) < (ℋ.card : ℝ) := by exact_mod_cast hNe.card_pos
  refine expectationThreshold_le_of_not_isPSmall hq0 fun ⟨𝒢, hCov, hSum⟩ ↦ ?_
  have hSub : ℋ ⊆ 𝒢.biUnion (fun S ↦ ℋ.filter (fun A ↦ S ⊆ A)) := fun A hA ↦ by
    obtain ⟨S, hS, hSA⟩ := hCov ⟨A, hA, subset_rfl⟩
    exact Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_filter.mpr ⟨hA, hSA⟩⟩
  have hBound : (ℋ.card : ℝ) ≤ (1 / 2 : ℝ) * (ℋ.card : ℝ) := calc
    (ℋ.card : ℝ) ≤ ∑ S ∈ 𝒢, ((ℋ.filter (fun A ↦ S ⊆ A)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_biUnion_le
    _ ≤ ∑ S ∈ 𝒢, q ^ S.card * (ℋ.card : ℝ) := Finset.sum_le_sum fun S _ ↦ hSp S
    _ = (∑ S ∈ 𝒢, q ^ S.card) * (ℋ.card : ℝ) := (Finset.sum_mul ..).symm
    _ ≤ (1 / 2 : ℝ) * (ℋ.card : ℝ) := mul_le_mul_of_nonneg_right hSum hCardPos.le
  nlinarith

variable [Fintype X]

/-- A probability distribution $\mu$ supported on $\mathcal{F} \subseteq \mathcal{P}(X)$ is
$q$-spread ($q \ge 0$) if $\sum_{A \supseteq S} \mu(A) \le q^{|S|}$ for every $S \subseteq X$. -/
def IsSpreadMeasure (q : ℝ) (ℱ : Set (Finset X)) (μ : Finset X → ℝ) : Prop :=
  0 ≤ q ∧ (∀ A, 0 ≤ μ A) ∧ (∀ A, A ∉ ℱ → μ A = 0) ∧ (∑ A : Finset X, μ A = 1) ∧
    (∀ S : Finset X, ∑ A : Finset X with S ⊆ A, μ A ≤ q ^ S.card)

/-- Definitional characterization of `BooleanFunction.IsSpreadMeasure`. -/
lemma isSpreadMeasure_def (q : ℝ) (ℱ : Set (Finset X)) (μ : Finset X → ℝ) :
    IsSpreadMeasure q ℱ μ ↔
      0 ≤ q ∧ (∀ A, 0 ≤ μ A) ∧ (∀ A, A ∉ ℱ → μ A = 0) ∧ (∑ A : Finset X, μ A = 1) ∧
        (∀ S : Finset X, ∑ A : Finset X with S ⊆ A, μ A ≤ q ^ S.card) := Iff.rfl

/-- Simp characterization of `BooleanFunction.IsSpreadMeasure`. -/
@[simp, grind =] lemma isSpreadMeasure_iff (q : ℝ) (ℱ : Set (Finset X)) (μ : Finset X → ℝ) :
    IsSpreadMeasure q ℱ μ ↔
      0 ≤ q ∧ (∀ A, 0 ≤ μ A) ∧ (∀ A, A ∉ ℱ → μ A = 0) ∧ (∑ A : Finset X, μ A = 1) ∧
        (∀ S : Finset X, ∑ A : Finset X with S ⊆ A, μ A ≤ q ^ S.card) := Iff.rfl

/-- The uniform probability measure on a $q$-spread family $\mathcal{H}$ is a $q$-spread measure
supported on $\langle \mathcal{H} \rangle$. -/
theorem IsSpreadFamily.isSpreadMeasure_uniform {q : ℝ} {ℋ : Finset (Finset X)}
    (hℋ : IsSpreadFamily q ℋ) :
    IsSpreadMeasure q (upperClosureFamily ℋ)
      (fun A ↦ if A ∈ ℋ then (1 : ℝ) / (ℋ.card : ℝ) else 0) := by
  have hCardPos : (0 : ℝ) < (ℋ.card : ℝ) := by exact_mod_cast hℋ.2.1.card_pos
  refine ⟨hℋ.1, fun _ ↦ by dsimp only; split_ifs <;> positivity,
    fun A hNot ↦ by simp [show A ∉ ℋ from fun hM ↦ hNot ⟨A, hM, subset_rfl⟩],
    by simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
       field_simp,
    fun S ↦ ?_⟩
  have hFilt : (Finset.univ.filter (fun A : Finset X ↦ S ⊆ A)).filter (· ∈ ℋ) =
      ℋ.filter (fun A ↦ S ⊆ A) := by ext A; simp [and_comm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hFilt, Finset.sum_const, nsmul_eq_mul,
    mul_one_div, div_le_iff₀ hCardPos]; exact hℋ.2.2 S

/-- Any family supporting a $q$-spread measure has fractional expectation threshold at most $q$. -/
theorem fractionalExpectationThreshold_le_of_isSpreadMeasure {q : ℝ} {ℱ : Set (Finset X)}
    {μ : Finset X → ℝ} (hμ : IsSpreadMeasure q ℱ μ) : fractionalExpectationThreshold ℱ ≤ q := by
  obtain ⟨hq0, hμ0, hSupp, hTot, hSpread⟩ := hμ
  refine Real.sSup_le (fun p ⟨_, hFrac⟩ ↦ ?_) hq0
  by_contra hGt; push Not at hGt
  obtain ⟨g, hg0, hCov, hSum⟩ := (isFractionallyPSmall_iff_sum_ite p ℱ).mp hFrac
  have hOneLe : (1 : ℝ) ≤ ∑ S : Finset X, g S * p ^ S.card := calc
    (1 : ℝ) = ∑ A : Finset X, μ A := hTot.symm
    _ ≤ ∑ A : Finset X, μ A * ∑ S : Finset X, if S ⊆ A then g S else 0 := by
      refine Finset.sum_le_sum fun A _ ↦ ?_
      by_cases hA : A ∈ ℱ
      · simpa using mul_le_mul_of_nonneg_left (hCov A hA) (hμ0 A)
      · simp [hSupp A hA]
    _ = ∑ S : Finset X, g S * ∑ A : Finset X with S ⊆ A, μ A := by
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun A _ ↦ by split_ifs <;> ring
    _ ≤ ∑ S : Finset X, g S * q ^ S.card :=
      Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left (hSpread S) (hg0 S)
    _ ≤ ∑ S : Finset X, g S * p ^ S.card :=
      Finset.sum_le_sum fun S _ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hGt.le S.card) (hg0 S)
  linarith

/-- Any family supporting a $q$-spread measure has integral expectation threshold at most $q$. -/
theorem expectationThreshold_le_of_isSpreadMeasure {q : ℝ} {ℱ : Set (Finset X)}
    {μ : Finset X → ℝ} (hμ : IsSpreadMeasure q ℱ μ) : expectationThreshold ℱ ≤ q :=
  (expectationThreshold_le_fractionalExpectationThreshold ℱ).trans
    (fractionalExpectationThreshold_le_of_isSpreadMeasure hμ)

/-- The upper closure of a $q$-spread family has fractional expectation threshold at most $q$. -/
theorem fractionalExpectationThreshold_le_of_isSpreadFamily {q : ℝ} {ℋ : Finset (Finset X)}
    (hℋ : IsSpreadFamily q ℋ) : fractionalExpectationThreshold (upperClosureFamily ℋ) ≤ q :=
  fractionalExpectationThreshold_le_of_isSpreadMeasure hℋ.isSpreadMeasure_uniform
end SpreadMeasuresAndFamilies

section SpreadWitnesses

private lemma isSpreadFamily_singletons_fin_two :
    IsSpreadFamily (1 / 2 : ℝ) ({{(0 : Fin 2)}, {(1 : Fin 2)}} : Finset (Finset (Fin 2))) := by
  let ℋ : Finset (Finset (Fin 2)) := {{(0 : Fin 2)}, {(1 : Fin 2)}}
  refine ⟨by norm_num, ⟨{0}, by simp⟩, fun S ↦ ?_⟩
  have hCard : ℋ.card = 2 := by decide
  have hCases : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · exact Or.inr (Or.inr (Or.inr (by ext x; fin_cases x <;> simp [h0, h1])))
    · exact Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1]))
    · exact Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1])))
    · exact Or.inl (by ext x; fin_cases x <;> simp [h0, h1])
  rcases hCases with rfl | rfl | rfl | rfl
  · simp
  · rw [show (ℋ.filter (fun A ↦ ({(0 : Fin 2)} : Finset (Fin 2)) ⊆ A)).card = 1 by decide,
      hCard]; norm_num
  · rw [show (ℋ.filter (fun A ↦ ({(1 : Fin 2)} : Finset (Fin 2)) ⊆ A)).card = 1 by decide,
      hCard]; norm_num
  · rw [show (ℋ.filter (fun A ↦ ({(0 : Fin 2), 1} : Finset (Fin 2)) ⊆ A)).card = 0 by decide,
      hCard]; norm_num

/-- Positive non-vacuity witness for `IsSpreadFamily` on `Fin 2`. -/
lemma exists_isSpreadFamily_fin_two :
    ∃ ℋ : Finset (Finset (Fin 2)), IsSpreadFamily (1 / 2 : ℝ) ℋ :=
  ⟨{{0}, {1}}, isSpreadFamily_singletons_fin_two⟩

/-- Negative separation witness for `IsSpreadFamily` on `Fin 2`. -/
lemma exists_not_isSpreadFamily_fin_two :
    ∃ ℋ : Finset (Finset (Fin 2)), ℋ.Nonempty ∧ ¬ IsSpreadFamily (1 / 2 : ℝ) ℋ := by
  refine ⟨{{(0 : Fin 2)}}, ⟨{0}, Finset.mem_singleton_self _⟩, fun h ↦ ?_⟩
  have hS := h.2.2 {(0 : Fin 2)}
  rw [show (({{(0 : Fin 2)}} : Finset (Finset (Fin 2))).filter
      (fun A ↦ ({(0 : Fin 2)} : Finset (Fin 2)) ⊆ A)).card = 1 by decide] at hS; norm_num at hS

/-- Positive non-vacuity witness for `IsSpreadMeasure` on `Fin 2`. -/
lemma exists_isSpreadMeasure_fin_two :
    ∃ (ℱ : Set (Finset (Fin 2))) (μ : Finset (Fin 2) → ℝ),
      IsNontrivialUpperSet ℱ ∧ IsSpreadMeasure (1 / 2 : ℝ) ℱ μ :=
  ⟨upperClosureFamily ({{0}, {1}} : Finset (Finset (Fin 2))), _,
    isNontrivialUpperSet_upperClosureFamily isSpreadFamily_singletons_fin_two.2.1 (by decide),
    isSpreadFamily_singletons_fin_two.isSpreadMeasure_uniform⟩

/-- Negative separation witness for `IsSpreadMeasure` on `Fin 2`. -/
lemma exists_not_isSpreadMeasure_fin_two :
    ∃ (ℱ : Set (Finset (Fin 2))) (μ : Finset (Fin 2) → ℝ),
      IsNontrivialUpperSet ℱ ∧ (∀ A, 0 ≤ μ A) ∧ (∑ A : Finset (Fin 2), μ A = 1) ∧
        ¬ IsSpreadMeasure (1 / 2 : ℝ) ℱ μ := by
  let μ : Finset (Fin 2) → ℝ := fun A ↦ if A = {(0 : Fin 2)} then 1 else 0
  refine ⟨principalUpper {(0 : Fin 2)}, μ,
    isNontrivialUpperSet_principalUpper (Finset.singleton_nonempty 0),
    fun _ ↦ by dsimp only [μ]; split_ifs <;> norm_num, by simp [μ], fun h ↦ ?_⟩
  have hS := h.2.2.2.2 {(0 : Fin 2)}
  have hSum : (∑ A : Finset (Fin 2) with ({(0 : Fin 2)} : Finset (Fin 2)) ⊆ A, μ A) = 1 := by
    rw [Finset.sum_eq_single {(0 : Fin 2)}]
    · simp [μ]
    · intro A _ hNe; simp [μ, hNe]
    · intro hAbs; simp at hAbs
  rw [hSum, Finset.card_singleton, pow_one] at hS; norm_num at hS
end SpreadWitnesses

/-! ### Bipartite Perfect Matching and General $H$-Subgraph Containment Families -/

section PerfectMatchingFamily

/-- The graph $\{(i, \sigma(i)) \mid i \in \mathrm{Fin}\ n\}$ of a permutation $\sigma \in S_n$. -/
def permGraph (n : ℕ) (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.image (fun i ↦ (i, σ i))

/-- Definitional unfolding of `BooleanFunction.permGraph`. -/
lemma permGraph_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permGraph n σ = Finset.univ.image (fun i ↦ (i, σ i)) := rfl

/-- A pair $x = (i, j)$ belongs to `BooleanFunction.permGraph n σ` iff $\sigma(i) = j$. -/
@[simp, grind =] lemma mem_permGraph_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {x : Fin n × Fin n} :
    x ∈ permGraph n σ ↔ σ x.1 = x.2 := by
  simp only [permGraph_def, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hEq⟩ ↦ by cases x; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; rfl,
    fun hEq ↦ ⟨x.1, Prod.ext rfl hEq⟩⟩

/-- Every permutation graph on `Fin n` has exactly $n$ edges. -/
lemma card_permGraph (n : ℕ) (σ : Equiv.Perm (Fin n)) : (permGraph n σ).card = n := by
  rw [permGraph_def, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Finset.card_univ, Fintype.card_fin]

/-- Distinct permutations on `Fin n` have distinct permutation graphs. -/
lemma permGraph_injective (n : ℕ) : Function.Injective (permGraph n) := fun σ τ hEq ↦
  Equiv.ext fun i ↦ by
    have hMem : (i, σ i) ∈ permGraph n τ := hEq ▸ (mem_permGraph_iff (x := (i, σ i))).mpr rfl
    exact (mem_permGraph_iff.mp hMem).symm

/-- The finite family of all $n!$ bipartite perfect matching graphs on
$\mathrm{Fin}\ n \times \mathrm{Fin}\ n$. -/
def perfectMatchingGraphs (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  Finset.univ.image (permGraph n)

/-- Definitional unfolding of `BooleanFunction.perfectMatchingGraphs`. -/
lemma perfectMatchingGraphs_def (n : ℕ) :
    perfectMatchingGraphs n = Finset.univ.image (permGraph n) := rfl

/-- Membership characterization for `BooleanFunction.perfectMatchingGraphs`. -/
@[simp, grind =] lemma mem_perfectMatchingGraphs_iff {n : ℕ} {A : Finset (Fin n × Fin n)} :
    A ∈ perfectMatchingGraphs n ↔ ∃ σ : Equiv.Perm (Fin n), permGraph n σ = A := by
  simp [perfectMatchingGraphs_def]

/-- There are exactly $n!$ bipartite perfect matching graphs on `Fin n × Fin n`. -/
lemma card_perfectMatchingGraphs (n : ℕ) : (perfectMatchingGraphs n).card = n.factorial := by
  rw [perfectMatchingGraphs_def, Finset.card_image_of_injective _ (permGraph_injective n),
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Bipartite perfect matching containment family on $\mathrm{Fin}\ n \times \mathrm{Fin}\ n$. -/
def perfectMatchingFamily (n : ℕ) : Set (Finset (Fin n × Fin n)) :=
  upperClosureFamily (perfectMatchingGraphs n)

/-- Definitional unfolding of `BooleanFunction.perfectMatchingFamily`. -/
lemma perfectMatchingFamily_def (n : ℕ) :
    perfectMatchingFamily n = upperClosureFamily (perfectMatchingGraphs n) := rfl

/-- A bipartite edge set $A$ belongs to `BooleanFunction.perfectMatchingFamily n` iff it contains
the graph of some permutation $\sigma \in S_n$. -/
@[simp, grind =] lemma mem_perfectMatchingFamily_iff {n : ℕ} {A : Finset (Fin n × Fin n)} :
    A ∈ perfectMatchingFamily n ↔ ∃ σ : Equiv.Perm (Fin n), permGraph n σ ⊆ A := by
  simp only [perfectMatchingFamily_def, mem_upperClosureFamily_iff, mem_perfectMatchingGraphs_iff]
  exact ⟨fun ⟨_, ⟨σ, rfl⟩, hSub⟩ ↦ ⟨σ, hSub⟩, fun ⟨σ, hSub⟩ ↦ ⟨permGraph n σ, ⟨σ, rfl⟩, hSub⟩⟩

/-- For $n \ge 1$, the bipartite perfect matching family is a nontrivial upper set. -/
theorem isNontrivialUpperSet_perfectMatchingFamily {n : ℕ} (hn : 1 ≤ n) :
    IsNontrivialUpperSet (perfectMatchingFamily n) := by
  refine isNontrivialUpperSet_upperClosureFamily
    ⟨permGraph n 1, mem_perfectMatchingGraphs_iff.mpr ⟨1, rfl⟩⟩ ?_
  rw [mem_perfectMatchingGraphs_iff]; rintro ⟨σ, hEq⟩
  have hC := card_permGraph n σ; rw [hEq, Finset.card_empty] at hC; omega

/-- The floored minimal-element width of the bipartite perfect matching family is $\max(n, 2)$. -/
theorem ellParam_perfectMatchingFamily (n : ℕ) : ellParam (perfectMatchingFamily n) = max n 2 := by
  have hMax : maxMinimalCard (perfectMatchingFamily n) = n := by
    refine le_antisymm (maxMinimalCard_upperClosureFamily_le fun S hS ↦ ?_) ?_
    · obtain ⟨σ, rfl⟩ := mem_perfectMatchingGraphs_iff.mp hS; exact (card_permGraph n σ).le
    · have hMem : permGraph n 1 ∈ minimalElements (perfectMatchingFamily n) := by
        rw [mem_minimalElements_iff]
        refine ⟨mem_perfectMatchingFamily_iff.mpr ⟨1, subset_rfl⟩, fun T hT hSub ↦ ?_⟩
        obtain ⟨σ, hσ⟩ := mem_perfectMatchingFamily_iff.mp hT
        exact Finset.eq_of_subset_of_card_le hSub <| (card_permGraph n 1).trans_le
          ((card_permGraph n σ).symm.trans_le (Finset.card_le_card hσ))
      exact (card_permGraph n 1).symm.trans_le (Finset.le_sup (f := Finset.card) hMem)
  rw [ellParam_def, hMax]

private lemma falling_factorial_spread_bound {n s : ℕ} (hn : 1 ≤ n) (hs : s ≤ n) :
    ((n - s).factorial : ℝ) ≤ (Real.exp 1 / (n : ℝ)) ^ s * (n.factorial : ℝ) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hExpPos : 0 < Real.exp 1 := Real.exp_pos 1
  let h : ℕ → ℝ := fun t ↦ (n : ℝ) ^ t * ((n - t).factorial : ℝ) / Real.exp 1 ^ t
  have hStep : ∀ t < n, h (t + 1) = (n : ℝ) / (Real.exp 1 * ((n - t : ℕ) : ℝ)) * h t := by
    intro t ht
    have hSubPos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - t by omega)
    dsimp only [h]
    rw [show n - t = (n - (t + 1)) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, pow_succ,
      pow_succ]; field_simp
  have hDown : ∀ t ≤ n, (n : ℝ) ≤ Real.exp 1 * ((n - t : ℕ) : ℝ) → h t ≤ (n.factorial : ℝ) := by
    intro t; induction t with
    | zero => intro _ _; simp [h]
    | succ t ih =>
      intro ht hCond
      have hCast : ((n - (t + 1) : ℕ) : ℝ) ≤ ((n - t : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le_sub_left (Nat.le_succ t) n
      have hPrev : (n : ℝ) ≤ Real.exp 1 * ((n - t : ℕ) : ℝ) := by nlinarith [hExpPos]
      have hDenPos : 0 < Real.exp 1 * ((n - t : ℕ) : ℝ) :=
        mul_pos hExpPos (by exact_mod_cast (show 0 < n - t by omega))
      calc h (t + 1) = (n : ℝ) / (Real.exp 1 * ((n - t : ℕ) : ℝ)) * h t := hStep t (by omega)
        _ ≤ 1 * h t := mul_le_mul_of_nonneg_right ((div_le_one hDenPos).mpr hPrev) (by positivity)
        _ ≤ (n.factorial : ℝ) := by rw [one_mul]; exact ih (by omega) hPrev
  have hUp : ∀ k ≤ n, Real.exp 1 * (k : ℝ) ≤ (n : ℝ) → h (n - k) ≤ (n.factorial : ℝ) := by
    intro k; induction k with
    | zero =>
      intro _ _
      have hFacPos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      simp only [h, Nat.sub_zero, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
      rw [div_le_iff₀ (pow_pos hExpPos n), ← div_le_iff₀' hFacPos, ← Real.exp_natCast_mul, mul_one]
      exact (Finset.single_le_sum (f := fun j : ℕ ↦ (n : ℝ) ^ j / (j.factorial : ℝ))
        (fun j _ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg n) j) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
        (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1))
    | succ k ih =>
      intro hk hCond
      have hCast : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have hPrev : Real.exp 1 * (k : ℝ) ≤ (n : ℝ) := by nlinarith [hExpPos]
      have hStepK := hStep (n - (k + 1)) (by omega)
      rw [show n - (k + 1) + 1 = n - k by omega, show n - (n - (k + 1)) = k + 1 by omega] at hStepK
      have hGeOne : (1 : ℝ) ≤ (n : ℝ) / (Real.exp 1 * ((k + 1 : ℕ) : ℝ)) :=
        (one_le_div (by positivity)).mpr (by simpa using hCond)
      calc h (n - (k + 1)) = 1 * h (n - (k + 1)) := (one_mul _).symm
        _ ≤ (n : ℝ) / (Real.exp 1 * ((k + 1 : ℕ) : ℝ)) * h (n - (k + 1)) :=
            mul_le_mul_of_nonneg_right hGeOne (by positivity)
        _ ≤ (n.factorial : ℝ) := by rw [← hStepK]; exact ih (by omega) hPrev
  have hBound : h s ≤ (n.factorial : ℝ) := by
    rcases le_total (n : ℝ) (Real.exp 1 * ((n - s : ℕ) : ℝ)) with hLe | hGe
    · exact hDown s hs hLe
    · simpa [Nat.sub_sub_self hs] using hUp (n - s) (Nat.sub_le n s) hGe
  dsimp only [h] at hBound
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hnPos s)]
  rw [div_le_iff₀ (pow_pos hExpPos s)] at hBound; linarith

/-- The $n!$ bipartite perfect matching graphs ($n \ge 1$) form an $(e / n)$-spread family. -/
theorem isSpreadFamily_perfectMatchingGraphs {n : ℕ} (hn : 1 ≤ n) :
    IsSpreadFamily (Real.exp 1 / (n : ℝ)) (perfectMatchingGraphs n) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine ⟨by positivity, ⟨permGraph n 1, mem_perfectMatchingGraphs_iff.mpr ⟨1, rfl⟩⟩, fun S ↦ ?_⟩
  rw [card_perfectMatchingGraphs]
  set F := (perfectMatchingGraphs n).filter (fun A ↦ S ⊆ A)
  by_cases hF : F.Nonempty
  · obtain ⟨A₀, hA₀⟩ := hF
    obtain ⟨hA₀Mem, hSA₀⟩ := Finset.mem_filter.mp hA₀
    obtain ⟨σ₀, rfl⟩ := mem_perfectMatchingGraphs_iff.mp hA₀Mem
    let D : Finset (Fin n) := S.image Prod.fst
    have hDCard : D.card = S.card := Finset.card_image_of_injOn fun x hx y hy hEq ↦
      Prod.ext hEq (by rw [← mem_permGraph_iff.mp (hSA₀ hx), ← mem_permGraph_iff.mp (hSA₀ hy), hEq])
    have hSLe : S.card ≤ n := by
      rw [← hDCard]; exact (Finset.card_le_univ D).trans_eq (Fintype.card_fin n)
    let P : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun σ ↦ S ⊆ permGraph n σ)
    have hFCard : F.card = P.card := by
      have hEqF : F = P.image (permGraph n) := by
        ext A; simp only [F, P, Finset.mem_filter, mem_perfectMatchingGraphs_iff, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨σ, hEq⟩, hSub⟩ ↦ ⟨σ, hEq ▸ hSub, hEq⟩,
          fun ⟨σ, hSub, hEq⟩ ↦ ⟨⟨σ, hEq⟩, hEq ▸ hSub⟩⟩
      rw [hEqF, Finset.card_image_of_injective _ (permGraph_injective n)]
    let Q : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun τ ↦ ∀ i ∈ D, τ i = i)
    have hPCard : P.card ≤ Q.card := by
      refine Finset.card_le_card_of_injOn (fun σ ↦ σ₀⁻¹ * σ) (fun σ hσ ↦ ?_)
        (fun _ _ _ _ hEq ↦ mul_left_cancel hEq)
      simp only [Finset.mem_coe, P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro i hiD; obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hiD
      simp [Equiv.Perm.mul_apply, mem_permGraph_iff.mp (hσ hxS), ← mem_permGraph_iff.mp (hSA₀ hxS)]
    let φ : {τ : Equiv.Perm (Fin n) // τ ∈ Q} → Equiv.Perm {i : Fin n // i ∉ D} := fun ⟨τ, hτ⟩ ↦
      have hFix : ∀ i ∈ D, τ i = i := (Finset.mem_filter.mp hτ).2
      have hFixI : ∀ i ∈ D, τ⁻¹ i = i := fun i hi ↦ (Equiv.Perm.inv_eq_iff_eq).mpr (hFix i hi).symm
      ⟨fun x ↦ ⟨τ x.val, fun hM ↦ x.property (τ.injective (hFix (τ x.val) hM) ▸ hM)⟩,
       fun x ↦ ⟨τ⁻¹ x.val, fun hM ↦ x.property (τ⁻¹.injective (hFixI (τ⁻¹ x.val) hM) ▸ hM)⟩,
       fun x ↦ Subtype.ext (τ.symm_apply_apply x.val), fun x ↦ Subtype.ext
           (τ.apply_symm_apply x.val)⟩
    have hφInj : Function.Injective φ := fun ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩ hEq ↦ Subtype.ext <|
      Equiv.ext fun i ↦ if hi : i ∈ D then
          ((Finset.mem_filter.mp h₁).2 i hi).trans ((Finset.mem_filter.mp h₂).2 i hi).symm
        else congrArg Subtype.val (Equiv.congr_fun hEq ⟨i, hi⟩)
    have hQCard : Q.card ≤ (n - S.card).factorial := by
      have hCardSub : Fintype.card {i : Fin n // i ∉ D} = n - S.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hDCard]
      calc Q.card = Fintype.card {τ : Equiv.Perm (Fin n) // τ ∈ Q} := (Fintype.card_coe Q).symm
        _ ≤ Fintype.card (Equiv.Perm {i : Fin n // i ∉ D}) := Fintype.card_le_of_injective φ hφInj
        _ = (n - S.card).factorial := by rw [Fintype.card_perm, hCardSub]
    exact ((Nat.cast_le (α := ℝ)).mpr (by omega : F.card ≤ (n - S.card).factorial)).trans
      (falling_factorial_spread_bound hn hSLe)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty, Nat.cast_zero]; positivity

/-- For $n \ge 1$, the bipartite perfect matching family satisfies $q_f(\mathcal{M}_n) \le e/n$. -/
theorem fractionalExpectationThreshold_perfectMatchingFamily_le {n : ℕ} (hn : 1 ≤ n) :
    fractionalExpectationThreshold (perfectMatchingFamily n) ≤ Real.exp 1 / (n : ℝ) :=
  fractionalExpectationThreshold_le_of_isSpreadFamily (isSpreadFamily_perfectMatchingGraphs hn)

/-- The $H$-subgraph containment family on `GraphEdge V`: edge sets containing an injective copy
of $H$. -/
def subgraphFamily (V : Type*) {W : Type*} (H : SimpleGraph W) : Set (Finset (GraphEdge V)) :=
  {E | ∃ f : W ↪ V, ∀ ⦃u v : W⦄, (h : H.Adj u v) →
    (⟨s(f u, f v), by simp [f.injective.ne h.ne]⟩ : GraphEdge V) ∈ E}

/-- Definitional unfolding of `BooleanFunction.subgraphFamily`. -/
lemma subgraphFamily_def (V : Type*) {W : Type*} (H : SimpleGraph W) :
    subgraphFamily V H = {E | ∃ f : W ↪ V, ∀ ⦃u v : W⦄, (h : H.Adj u v) →
      (⟨s(f u, f v), by simp [f.injective.ne h.ne]⟩ : GraphEdge V) ∈ E} := rfl

/-- Membership characterization for `BooleanFunction.subgraphFamily`. -/
@[simp, grind =] lemma mem_subgraphFamily_iff {V W : Type*} {H : SimpleGraph W}
    {E : Finset (GraphEdge V)} :
    E ∈ subgraphFamily V H ↔ ∃ f : W ↪ V, ∀ ⦃u v : W⦄, (h : H.Adj u v) →
      (⟨s(f u, f v), by simp [f.injective.ne h.ne]⟩ : GraphEdge V) ∈ E := Iff.rfl

/-- Whenever $H$ has an edge and $|W| \le |V|$, `subgraphFamily V H` is a nontrivial upper set. -/
theorem isNontrivialUpperSet_subgraphFamily {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    {H : SimpleGraph W} (hEdge : ∃ u v, H.Adj u v) (hCard : Fintype.card W ≤ Fintype.card V) :
    IsNontrivialUpperSet (subgraphFamily V H) := by
  refine (isNontrivialUpperSet_iff _).mpr ⟨fun _ _ hSub ⟨f, hf⟩ ↦ ⟨f, fun _ _ h ↦ hSub (hf h)⟩,
    ?_, ?_⟩
  · rintro ⟨f, hf⟩; obtain ⟨u, v, huv⟩ := hEdge; exact Finset.notMem_empty _ (hf huv)
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hCard
    exact ⟨f, fun _ _ _ ↦ Finset.mem_univ _⟩

/-- The floored minimal-element width of `subgraphFamily V H` is at most $\max(|E(H)|, 2)$. -/
theorem ellParam_subgraphFamily_le {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    ellParam (subgraphFamily V H) ≤ max H.edgeFinset.card 2 := by
  classical
  refine ellParam_le_of_forall_minimal fun E hE ↦ ?_
  obtain ⟨⟨f, hf⟩, hMin⟩ := mem_minimalElements_iff.mp hE
  let embEdge : {e : Sym2 W // e ∈ H.edgeFinset} → GraphEdge V := fun ⟨e, he⟩ ↦
    ⟨Sym2.map f e, by
      have hNotDiag : ¬ e.IsDiag := H.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
      refine Sym2.ind (fun u v hD ↦ ?_) e hNotDiag
      simpa [Sym2.mk_isDiag_iff] using fun hEq ↦ hD (Sym2.mk_isDiag_iff.mpr (f.injective hEq))⟩
  let Ef : Finset (GraphEdge V) := H.edgeFinset.attach.image embEdge
  have hEfMem : Ef ∈ subgraphFamily V H := ⟨f, fun u v huv ↦ Finset.mem_image.mpr
    ⟨⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hEfSub : Ef ⊆ E := fun g hg ↦ by
    obtain ⟨⟨e, he⟩, _, rfl⟩ := Finset.mem_image.mp hg
    have hSet : e ∈ H.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    induction e using Sym2.ind with | _ u v => exact hf hSet
  rw [← hMin Ef hEfMem hEfSub]; exact Finset.card_image_le.trans_eq Finset.card_attach
end PerfectMatchingFamily

/-! ### Corollaries of the Park–Pham Theorem -/

section ParkPhamCorollaries

private lemma mul_log_ellParam_le {X : Type*} [Fintype X] (ℱ : Set (Finset X)) {c : ℝ}
    (hc : 0 ≤ c) {m : ℕ} (hm : ellParam ℱ ≤ m) :
    c * Real.log (ellParam ℱ : ℝ) ≤ c * Real.log (m : ℝ) :=
  mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (two_le_ellParam ℱ))
      (by exact_mod_cast hm)) hc

/-- Division form: $p_c(\mathcal{F}) / (K\,\log \ell(\mathcal{F})) \le q(\mathcal{F})$. -/
theorem criticalProb_div_log_le_expectationThreshold.{u} :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)), IsNontrivialUpperSet ℱ →
      criticalProb ℱ / (K * Real.log (ellParam ℱ : ℝ)) ≤ expectationThreshold ℱ := by
  obtain ⟨K, hK, hPP⟩ := park_pham_kahn_kalai.{u}
  refine ⟨K, hK, fun ℱ hℱ ↦ ?_⟩
  rw [div_le_iff₀ (mul_pos hK (log_ellParam_pos ℱ))]; linarith [hPP ℱ hℱ]

/-- Cover-existence contrapositive: if $0 \le p < p_c(\mathcal{F})$, then $\mathcal{F}$ is
$(p / (K \, \log \ell(\mathcal{F})))$-small. -/
theorem exists_isPSmall_of_lt_criticalProb.{u} :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)), IsNontrivialUpperSet ℱ →
      ∀ {p : ℝ}, 0 ≤ p → p < criticalProb ℱ →
        IsPSmall (p / (K * Real.log (ellParam ℱ : ℝ))) ℱ := by
  obtain ⟨K, hK, hDiv⟩ := criticalProb_div_log_le_expectationThreshold.{u}
  refine ⟨K, hK, fun {X} _ ℱ hℱ {p} hp0 hpLt ↦ ?_⟩
  have hDenPos : 0 < K * Real.log (ellParam ℱ : ℝ) := mul_pos hK (log_ellParam_pos ℱ)
  have hLeQ : p / (K * Real.log (ellParam ℱ : ℝ)) ≤ expectationThreshold ℱ :=
    (div_le_div_of_nonneg_right hpLt.le hDenPos.le).trans (hDiv ℱ hℱ)
  exact (isPSmall_iff_le_expectationThreshold hℱ
    ⟨div_nonneg hp0 hDenPos.le, hLeQ.trans (expectationThreshold_lt_one hℱ).le⟩).mpr hLeQ

/-- Measure-contrapositive cover existence: if $p \in [0, 1]$ and $\mu_p(\mathcal{F}) < 1/2$, then
$\mathcal{F}$ is $(p / (K \, \log \ell(\mathcal{F})))$-small. -/
theorem exists_isPSmall_of_pBiasedMeasure_lt_half.{u} :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)), IsNontrivialUpperSet ℱ →
      ∀ {p : ℝ}, p ∈ Set.Icc (0 : ℝ) 1 → pBiasedMeasure p ℱ < 1 / 2 →
        IsPSmall (p / (K * Real.log (ellParam ℱ : ℝ))) ℱ := by
  obtain ⟨K, hK, hCov⟩ := exists_isPSmall_of_lt_criticalProb.{u}
  refine ⟨K, hK, fun {X} _ ℱ hℱ {p} hp hLt ↦ hCov ℱ hℱ hp.1 ?_⟩
  have hPc := criticalProb_mem_Ioo hℱ
  have hIff := (strictMonoOn_pBiasedMeasure hℱ).lt_iff_lt hp ⟨hPc.1.le, hPc.2.le⟩
  rw [pBiasedMeasure_criticalProb hℱ] at hIff; exact hIff.mp hLt

/-- Talagrand's integral-vs-fractional equivalence:
$q_f(\mathcal{F}) \le K \, q(\mathcal{F}) \, \log \ell(\mathcal{F})$. -/
theorem fractionalExpectationThreshold_le_mul_expectationThreshold.{u} :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)), IsNontrivialUpperSet ℱ →
      fractionalExpectationThreshold ℱ ≤
        K * expectationThreshold ℱ * Real.log (ellParam ℱ : ℝ) := by
  obtain ⟨K, hK, hPP⟩ := park_pham_kahn_kalai.{u}
  exact ⟨K, hK, fun ℱ hℱ ↦ (fractionalExpectationThreshold_le_criticalProb hℱ).trans (hPP ℱ hℱ)⟩

/-- Two-sided fractional threshold sandwich:
$q_f(\mathcal{F}) \le p_c(\mathcal{F}) \le K \, q_f(\mathcal{F}) \, \log \ell(\mathcal{F})$. -/
theorem talagrand_fractional_sandwich.{u} :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)), IsNontrivialUpperSet ℱ →
      fractionalExpectationThreshold ℱ ≤ criticalProb ℱ ∧
        criticalProb ℱ ≤ K * fractionalExpectationThreshold ℱ * Real.log (ellParam ℱ : ℝ) := by
  obtain ⟨K, hK, hTal⟩ := talagrand_fractional_expectation_threshold.{u}
  exact ⟨K, hK, fun ℱ hℱ ↦ ⟨fractionalExpectationThreshold_le_criticalProb hℱ, hTal ℱ hℱ⟩⟩

/-- Universe-size form of Talagrand's fractional bound ($|X| \ge 2$). -/
theorem talagrand_fractional_card.{u} :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)),
      2 ≤ Fintype.card X → IsNontrivialUpperSet ℱ →
      criticalProb ℱ ≤ K * fractionalExpectationThreshold ℱ * Real.log (Fintype.card X : ℝ) := by
  obtain ⟨K, hK, hTal⟩ := talagrand_fractional_expectation_threshold.{u}
  exact ⟨K, hK, fun {X} _ ℱ hCard hℱ ↦ (hTal ℱ hℱ).trans <|
    mul_log_ellParam_le ℱ (mul_nonneg hK.le (fractionalExpectationThreshold_pos hℱ).le)
      ((ellParam_le_max_card ℱ).trans_eq (max_eq_left hCard))⟩

/-- Bounded-width upper-closure form of Talagrand's fractional bound. -/
theorem talagrand_fractional_upperClosure.{u} :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Type u} [Fintype X] (𝒢 : Finset (Finset X)) (k : ℕ),
      𝒢.Nonempty → ∅ ∉ 𝒢 → (∀ S ∈ 𝒢, S.card ≤ k) →
      criticalProb (upperClosureFamily 𝒢) ≤
        K * fractionalExpectationThreshold (upperClosureFamily 𝒢) * Real.log (max k 2 : ℝ) := by
  obtain ⟨K, hK, hTal⟩ := talagrand_fractional_expectation_threshold.{u}
  refine ⟨K, hK, fun 𝒢 k hNe hEmpty hk ↦ ?_⟩
  have hUp := isNontrivialUpperSet_upperClosureFamily hNe hEmpty
  simpa [Nat.cast_max] using (hTal (upperClosureFamily 𝒢) hUp).trans <|
    mul_log_ellParam_le (upperClosureFamily 𝒢)
      (mul_nonneg hK.le (fractionalExpectationThreshold_pos hUp).le)
      (max_le_max_right 2 (maxMinimalCard_upperClosureFamily_le hk))

/-- Measure lower bound from Talagrand's fractional theorem. -/
theorem one_half_le_pBiasedMeasure_of_talagrand.{u} :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)), IsNontrivialUpperSet ℱ →
      ∀ p ∈ Set.Icc (0 : ℝ) 1,
        K * fractionalExpectationThreshold ℱ * Real.log (ellParam ℱ : ℝ) ≤ p →
        (1 / 2 : ℝ) ≤ pBiasedMeasure p ℱ := by
  obtain ⟨K, hK, hTal⟩ := talagrand_fractional_expectation_threshold.{u}
  exact ⟨K, hK, fun ℱ hℱ p hp hLe ↦ (criticalProb_le_iff hℱ hp).mp ((hTal ℱ hℱ).trans hLe)⟩

/-- Talagrand's fractional threshold bound for $r$-clique containment ($3 \le r \le |V|$). -/
theorem talagrand_fractional_cliqueFamily.{u} :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] {r : ℕ},
      3 ≤ r → r ≤ Fintype.card V →
      criticalProb (cliqueFamily V r) ≤
        K * fractionalExpectationThreshold (cliqueFamily V r) *
          Real.log ((r.choose 2 : ℕ) : ℝ) := by
  obtain ⟨K, hK, hTal⟩ := talagrand_fractional_expectation_threshold.{u}
  refine ⟨K, hK, fun {V} _ _ {r} hr3 hrV ↦ ?_⟩
  simpa [ellParam_cliqueFamily_of_three_le hr3 hrV] using
    hTal (cliqueFamily V r) (isNontrivialUpperSet_cliqueFamily (V := V) (by omega) hrV)

/-- **Spread-measure Park–Pham bound**: $p_c(\mathcal{F}) \le K \, q \, \log \ell(\mathcal{F})$. -/
theorem park_pham_of_isSpreadMeasure.{u} :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Type u} [Fintype X] [DecidableEq X] {q : ℝ} {ℱ : Set (Finset X)}
      {μ : Finset X → ℝ}, IsNontrivialUpperSet ℱ → IsSpreadMeasure q ℱ μ →
      criticalProb ℱ ≤ K * q * Real.log (ellParam ℱ : ℝ) := by
  obtain ⟨K, hK, hTal⟩ := talagrand_fractional_expectation_threshold.{u}
  refine ⟨K, hK, fun {X} _ _ {q} {ℱ} {μ} hℱ hμ ↦ (hTal ℱ hℱ).trans ?_⟩
  have hLog : 0 ≤ Real.log (ellParam ℱ : ℝ) := (log_ellParam_pos ℱ).le
  gcongr; exact fractionalExpectationThreshold_le_of_isSpreadMeasure hμ

/-- Measure lower bound for a family supporting a $q$-spread measure. -/
theorem one_half_le_pBiasedMeasure_of_isSpreadMeasure.{u} :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Type u} [Fintype X] [DecidableEq X] {q : ℝ} {ℱ : Set (Finset X)}
      {μ : Finset X → ℝ}, IsNontrivialUpperSet ℱ → IsSpreadMeasure q ℱ μ →
      ∀ p ∈ Set.Icc (0 : ℝ) 1,
        K * q * Real.log (ellParam ℱ : ℝ) ≤ p → (1 / 2 : ℝ) ≤ pBiasedMeasure p ℱ := by
  obtain ⟨K, hK, hSp⟩ := park_pham_of_isSpreadMeasure.{u}
  exact ⟨K, hK, fun hℱ hμ p hp hLe ↦ (criticalProb_le_iff hℱ hp).mp ((hSp hℱ hμ).trans hLe)⟩

/-- **FKNP / ALWZ Spread Lemma**: $p_c(\langle \mathcal{H} \rangle) \le K \, q \, \log \max(k, 2)$
for any $q$-spread family $\mathcal{H}$ with $\emptyset \notin \mathcal{H}$ and $|S| \le k$. -/
theorem park_pham_of_isSpreadFamily.{u} :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Type u} [Fintype X] [DecidableEq X] {q : ℝ} {ℋ : Finset (Finset X)}
      {k : ℕ}, ∅ ∉ ℋ → (∀ S ∈ ℋ, S.card ≤ k) → IsSpreadFamily q ℋ →
      criticalProb (upperClosureFamily ℋ) ≤ K * q * Real.log (max k 2 : ℝ) := by
  obtain ⟨K, hK, hSp⟩ := park_pham_of_isSpreadMeasure.{u}
  refine ⟨K, hK, fun {X} _ _ {q} {ℋ} {k} hEmpty hk hℋ ↦ ?_⟩
  have hUp := isNontrivialUpperSet_upperClosureFamily hℋ.2.1 hEmpty
  simpa [Nat.cast_max] using (hSp hUp hℋ.isSpreadMeasure_uniform).trans <|
    mul_log_ellParam_le (upperClosureFamily ℋ) (mul_nonneg hK.le hℋ.1)
      (max_le_max_right 2 (maxMinimalCard_upperClosureFamily_le hk))

/-- Park–Pham upper bound for any lower threshold $\alpha \in (0, 1/2]$. -/
theorem thresholdProb_le_park_pham.{u} :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)), IsNontrivialUpperSet ℱ →
      ∀ {α : ℝ}, α ∈ Set.Ioc (0 : ℝ) (1 / 2) →
        thresholdProb α ℱ ≤ K * expectationThreshold ℱ * Real.log (ellParam ℱ : ℝ) := by
  obtain ⟨K, hK, hPP⟩ := park_pham_kahn_kalai.{u}
  refine ⟨K, hK, fun {X} _ ℱ hℱ {α} hα ↦ (?_ : thresholdProb α ℱ ≤ criticalProb ℱ).trans (hPP ℱ hℱ)⟩
  rcases hα.2.eq_or_lt with rfl | hLt
  · exact le_rfl
  · exact (thresholdProb_strictMono_alpha hℱ ⟨hα.1, by linarith⟩ ⟨by norm_num, by norm_num⟩ hLt).le

/-- High-probability Bollobás–Thomason amplification of Park–Pham: for $\varepsilon \in (0, 1/2]$,
$p_{1 - \varepsilon}(\mathcal{F}) \le K \, q(\mathcal{F}) \, \log \ell(\mathcal{F}) \,
\log(1 / \varepsilon)$. -/
theorem thresholdProb_one_sub_le_park_pham.{u} :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)), IsNontrivialUpperSet ℱ →
      ∀ {ε : ℝ}, ε ∈ Set.Ioc (0 : ℝ) (1 / 2) →
        thresholdProb (1 - ε) ℱ ≤
          K * expectationThreshold ℱ * Real.log (ellParam ℱ : ℝ) * Real.log (1 / ε) := by
  obtain ⟨K, hK, hPP⟩ := park_pham_kahn_kalai.{u}
  have hLog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨2 * K / Real.log 2, by positivity, fun {X} _ ℱ hℱ {ε} hε ↦ ?_⟩
  have hInvGe : (2 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε.1]; linarith [hε.2]
  have hRatioGe : (1 : ℝ) ≤ Real.log (1 / ε) / Real.log 2 :=
    (one_le_div hLog2).mpr (Real.log_le_log zero_lt_two hInvGe)
  rcases hε.2.eq_or_lt with rfl | hLt
  · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num,
      show 2 * K / Real.log 2 * expectationThreshold ℱ * Real.log (ellParam ℱ : ℝ) * Real.log 2 =
        2 * (K * expectationThreshold ℱ * Real.log (ellParam ℱ : ℝ)) by field_simp,
      ← criticalProb_def]
    linarith [hPP ℱ hℱ, mul_pos (mul_pos hK (expectationThreshold_pos hℱ)) (log_ellParam_pos ℱ)]
  · let k : ℕ := Nat.ceil (Real.log (1 / ε) / Real.log 2)
    have hkGe : Real.log (1 / ε) / Real.log 2 ≤ (k : ℝ) := Nat.le_ceil _
    have hkLe : (k : ℝ) ≤ 2 * (Real.log (1 / ε) / Real.log 2) := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ Real.log (1 / ε) / Real.log 2 by linarith)]
    have hPowLe : (1 - (1 / 2 : ℝ)) ^ k ≤ 1 - (1 - ε) := by
      rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, sub_sub_cancel, inv_pow,
        inv_le_comm₀ (pow_pos zero_lt_two k) hε.1, ← one_div]
      exact (Real.log_le_log_iff (by positivity) (pow_pos zero_lt_two k)).mp <| by
        rw [Real.log_pow]; exact (div_le_iff₀ hLog2).mp hkGe
    have hBT := (bollobas_thomason_threshold_ratio hℱ (by norm_num) (by linarith)
      (by linarith [hε.1]) hPowLe).2
    rw [← criticalProb_def] at hBT
    calc thresholdProb (1 - ε) ℱ ≤ (k : ℝ) * criticalProb ℱ := hBT
      _ ≤ (2 * (Real.log (1 / ε) / Real.log 2)) *
            (K * expectationThreshold ℱ * Real.log (ellParam ℱ : ℝ)) :=
          mul_le_mul hkLe (hPP ℱ hℱ) (criticalProb_pos hℱ).le (by positivity)
      _ = 2 * K / Real.log 2 * expectationThreshold ℱ * Real.log (ellParam ℱ : ℝ) *
            Real.log (1 / ε) := by ring

/-- High-probability measure lower bound: $\mu_p(\mathcal{F}) \ge 1 - \varepsilon$ once
$p \ge K \, q(\mathcal{F}) \, \log \ell(\mathcal{F}) \, \log(1 / \varepsilon)$. -/
theorem one_sub_eps_le_pBiasedMeasure_of_park_pham.{u} :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)), IsNontrivialUpperSet ℱ →
      ∀ {ε : ℝ}, ε ∈ Set.Ioc (0 : ℝ) (1 / 2) → ∀ {p : ℝ}, p ∈ Set.Icc (0 : ℝ) 1 →
        K * expectationThreshold ℱ * Real.log (ellParam ℱ : ℝ) * Real.log (1 / ε) ≤ p →
        1 - ε ≤ pBiasedMeasure p ℱ := by
  obtain ⟨K, hK, hAmp⟩ := thresholdProb_one_sub_le_park_pham.{u}
  exact ⟨K, hK, fun {X} _ ℱ hℱ {ε} hε {p} hp hLe ↦
    (thresholdProb_le_iff hℱ ⟨by linarith [hε.2], by linarith [hε.1]⟩ hp).mp
      ((hAmp ℱ hℱ hε).trans hLe)⟩

/-- Park–Pham threshold upper bound for bipartite perfect matchings ($n \ge 2$):
$p_c(\mathcal{M}_n) \le K \, (e / n) \, \log n$. -/
theorem park_pham_perfectMatchingFamily :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n →
      criticalProb (perfectMatchingFamily n) ≤ K * (Real.exp 1 / (n : ℝ)) * Real.log (n : ℝ) := by
  obtain ⟨K, hK, hSp⟩ := park_pham_of_isSpreadFamily.{0}
  refine ⟨K, hK, fun n hn ↦ ?_⟩
  have hEmpty : (∅ : Finset (Fin n × Fin n)) ∉ perfectMatchingGraphs n := by
    rw [mem_perfectMatchingGraphs_iff]; rintro ⟨σ, hEq⟩
    have hC := card_permGraph n σ; rw [hEq, Finset.card_empty] at hC; omega
  have hCard : ∀ S ∈ perfectMatchingGraphs n, S.card ≤ n := fun S hS ↦ by
    obtain ⟨σ, rfl⟩ := mem_perfectMatchingGraphs_iff.mp hS; exact (card_permGraph n σ).le
  simpa [perfectMatchingFamily_def, max_eq_left (by exact_mod_cast hn : (2 : ℝ) ≤ (n : ℝ))] using
    hSp hEmpty hCard (isSpreadFamily_perfectMatchingGraphs (by omega))

/-- Park–Pham threshold upper bound for general $H$-subgraph containment ($|E(H)| \ge 1$,
$|W| \le |V|$): $p_c(\mathcal{F}_H(V)) \le K \, q(\mathcal{F}_H(V)) \, \log \max(|E(H)|, 2)$. -/
theorem park_pham_subgraphFamily.{u, v} :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] {W : Type v} [Fintype W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      H.edgeFinset.Nonempty → Fintype.card W ≤ Fintype.card V →
      criticalProb (subgraphFamily V H) ≤
        K * expectationThreshold (subgraphFamily V H) *
          Real.log (max H.edgeFinset.card 2 : ℝ) := by
  obtain ⟨K, hK, hPP⟩ := park_pham_kahn_kalai.{u}
  refine ⟨K, hK, fun {V} _ _ {W} _ H _ hEdge hCard ↦ ?_⟩
  have hAdj : ∃ u v, H.Adj u v := by
    obtain ⟨e, he⟩ := hEdge
    have hSet : e ∈ H.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    induction e using Sym2.ind with | _ u v => exact ⟨u, v, hSet⟩
  have hUp := isNontrivialUpperSet_subgraphFamily (V := V) hAdj hCard
  simpa [Nat.cast_max] using (hPP (subgraphFamily V H) hUp).trans <|
    mul_log_ellParam_le (subgraphFamily V H) (mul_nonneg hK.le (expectationThreshold_pos hUp).le)
      (ellParam_subgraphFamily_le (V := V) H)
end ParkPhamCorollaries

end BooleanFunction
