module

public import PaperLib.Computability.AlgorithmicRandomness.TreeMartingale
public import PaperLib.Computability.AlgorithmicRandomness.UniversalTest

/-!
# Conditional Cylinder-Density Martingales and Ville–Martin-Löf Equivalence

This module develops conditional cylinder-density martingales, series test martingales for Solovay
and Martin-Löf tests, Ville's dyadic capital-threshold test, and the three-way Ville–Martin-Löf
martingale characterization of algorithmic randomness on binary Cantor space `ℕ → Bool`:

- **Conditional cylinder-density martingales**: `Computability.cylinderDensity U σ` measures the
  conditional fair-coin density `2 ^ σ.length * (fairCoinMeasure (U ∩ PiNat.wordCylinder σ)).toReal`
  on `[0, 1]`, equals `1` eventually along `prefixWord X` for open neighborhoods `U` of `X`, forms
  a tree martingale for measurable `U`, and is uniformly left-c.e. on `ℕ × List Bool` whenever `V`
  is a uniformly c.e. open sequence (`Computability.IsUniformCEOpenSeq.isLeftCE_cylinderDensity`).
- **Series test martingales**: `Computability.testMartingale V` sums `cylinderDensity (V m)` across
  levels `m : ℕ`; for every Solovay test (and hence every Martin-Löf test), it is a left-c.e.
  martingale (`Computability.isCEMartingale_testMartingale_of_isSolovayTest`, with root bound
  `testMartingale V [] ≤ 2` for Martin-Löf tests) succeeding on every infinitely-often captured
  sequence (`Computability.succeedsOn_testMartingale_of_capturesSolovay`).
- **Ville threshold test and randomness equivalence**: `Computability.villeThresholdTest` converts
  any left-c.e. supermartingale `d` with `d [] ≤ 2 ^ k` into a Martin-Löf test capturing every
  sequence on which `d` succeeds, yielding the three-way equivalence
  `Computability.ville_martin_lof_tfae` between Martin-Löf randomness, non-success of left-c.e.
  supermartingales, and non-success of
  left-c.e. martingales.

## Main declarations

- `Computability.cylinderDensity`, `Computability.cylinderDensity_le_one`,
  `Computability.eventually_cylinderDensity_prefixWord_eq_one_of_isOpen`,
  `Computability.isMartingale_cylinderDensity`,
  `Computability.IsUniformCEOpenSeq.isLeftCE_cylinderDensity`,
  `Computability.isCEMartingale_cylinderDensity`.
- `Computability.testMartingale`, `Computability.IsSolovayTest.summable_cylinderDensity`,
  `Computability.isCEMartingale_testMartingale_of_isSolovayTest`,
  `Computability.isCEMartingale_testMartingale`, `Computability.testMartingale_nil_le_two`,
  `Computability.succeedsOn_testMartingale_of_capturesSolovay`,
  `Computability.succeedsOn_testMartingale_of_mem_iInter`.
- `Computability.villeThresholdTest`, `Computability.isUniformCEOpenSeq_villeThresholdTest`,
  `Computability.fairCoinMeasure_villeThresholdTest_le`,
  `Computability.isMartinLofTest_villeThresholdTest`,
  `Computability.mem_iInter_villeThresholdTest_of_succeedsOn`.
- `Computability.IsMartinLofRandom.not_succeedsOn`,
  `Computability.isMartinLofRandom_iff_forall_isCESupermartingale`,
  `Computability.isMartinLofRandom_iff_forall_isCEMartingale`,
  `Computability.ville_martin_lof_tfae`, `Computability.exists_succeedsOn_isCEMartingale`,
  `Computability.exists_isCEMartingale_not_succeedsOn`.
-/

@[expose] public section

namespace Computability

open scoped ENNReal

section CylinderDensity

/-- Conditional fair-coin cylinder density
`2 ^ σ.length * (fairCoinMeasure (U ∩ PiNat.wordCylinder σ)).toReal` of `U : Set (ℕ → Bool)` on
`PiNat.wordCylinder σ` (finite since `fairCoinMeasure` is a probability measure, so `ENNReal.toReal`
never evaluates at `⊤`). -/
noncomputable def cylinderDensity (U : Set (ℕ → Bool)) (σ : List Bool) : ℝ :=
  (2 : ℝ) ^ σ.length * (fairCoinMeasure (U ∩ PiNat.wordCylinder σ)).toReal

/-- Definitional unfolding of `Computability.cylinderDensity`. -/
lemma cylinderDensity_def (U : Set (ℕ → Bool)) (σ : List Bool) :
    cylinderDensity U σ =
      (2 : ℝ) ^ σ.length * (fairCoinMeasure (U ∩ PiNat.wordCylinder σ)).toReal := rfl

/-- At the empty word `[]`, `cylinderDensity U []` equals `(fairCoinMeasure U).toReal`. -/
@[simp, grind =]
lemma cylinderDensity_nil (U : Set (ℕ → Bool)) :
    cylinderDensity U [] = (fairCoinMeasure U).toReal := by
  simp [cylinderDensity_def]

/-- At the empty word `[]`, `cylinderDensity U []` equals `fairCoinMeasure.real U`. -/
lemma cylinderDensity_nil_real (U : Set (ℕ → Bool)) :
    cylinderDensity U [] = fairCoinMeasure.real U := by
  rw [cylinderDensity_nil, MeasureTheory.measureReal_def]

/-- The conditional cylinder density of `∅` vanishes at every binary word `σ`. -/
@[simp, grind =]
lemma cylinderDensity_empty (σ : List Bool) : cylinderDensity ∅ σ = 0 := by
  simp [cylinderDensity_def]

/-- For every set `U : Set (ℕ → Bool)` and binary word `σ`, `0 ≤ cylinderDensity U σ`. -/
lemma cylinderDensity_nonneg (U : Set (ℕ → Bool)) (σ : List Bool) :
    0 ≤ cylinderDensity U σ := by
  rw [cylinderDensity_def]; positivity

/-- For every set `U : Set (ℕ → Bool)` and binary word `σ`, `cylinderDensity U σ ≤ 1`. -/
theorem cylinderDensity_le_one (U : Set (ℕ → Bool)) (σ : List Bool) :
    cylinderDensity U σ ≤ 1 := by
  rw [cylinderDensity_def]
  have hle : (fairCoinMeasure (U ∩ PiNat.wordCylinder σ)).toReal ≤ (2 : ℝ)⁻¹ ^ σ.length := by
    refine (ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _)
      (MeasureTheory.measure_mono Set.inter_subset_right)).trans_eq ?_
    rw [fairCoinMeasure_wordCylinder, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  calc (2 : ℝ) ^ σ.length * (fairCoinMeasure (U ∩ PiNat.wordCylinder σ)).toReal
      ≤ (2 : ℝ) ^ σ.length * (2 : ℝ)⁻¹ ^ σ.length :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]

/-- Whenever `PiNat.wordCylinder σ ⊆ U`, the conditional density `cylinderDensity U σ` equals `1`.
-/
theorem cylinderDensity_of_subset {U : Set (ℕ → Bool)} {σ : List Bool}
    (h : PiNat.wordCylinder σ ⊆ U) : cylinderDensity U σ = 1 := by
  rw [cylinderDensity_def, Set.inter_eq_right.mpr h, fairCoinMeasure_wordCylinder,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← mul_pow,
    mul_inv_cancel₀ two_ne_zero, one_pow]

/-- The conditional cylinder density of `Set.univ` is identically `1`. -/
@[simp, grind =]
lemma cylinderDensity_univ (σ : List Bool) : cylinderDensity Set.univ σ = 1 :=
  cylinderDensity_of_subset (Set.subset_univ _)

/-- If `U : Set (ℕ → Bool)` is open and `X ∈ U`, there exists `N : ℕ` such that
`cylinderDensity U (prefixWord X n) = 1` for all `n ≥ N`. -/
theorem exists_forall_ge_cylinderDensity_prefixWord_eq_one_of_isOpen {U : Set (ℕ → Bool)}
    {X : ℕ → Bool} (hU : IsOpen U) (hX : X ∈ U) :
    ∃ N : ℕ, ∀ n ≥ N, cylinderDensity U (prefixWord X n) = 1 := by
  obtain ⟨N, hN⟩ := exists_prefixWord_wordCylinder_subset hU hX
  exact ⟨N, fun n hn ↦
    cylinderDensity_of_subset ((prefixWord_isPrefix_iff.mpr hn).wordCylinder_subset.trans hN)⟩

/-- If `U : Set (ℕ → Bool)` is open and `X ∈ U`, then `cylinderDensity U (prefixWord X n) = 1`
eventually along `Filter.atTop`. -/
theorem eventually_cylinderDensity_prefixWord_eq_one_of_isOpen {U : Set (ℕ → Bool)}
    {X : ℕ → Bool} (hU : IsOpen U) (hX : X ∈ U) :
    ∀ᶠ n in Filter.atTop, cylinderDensity U (prefixWord X n) = 1 :=
  Filter.eventually_atTop.mpr (exists_forall_ge_cylinderDensity_prefixWord_eq_one_of_isOpen hU hX)

/-- For every measurable subset `U : Set (ℕ → Bool)`, `cylinderDensity U` is a tree martingale. -/
theorem isMartingale_cylinderDensity {U : Set (ℕ → Bool)} (hU : MeasurableSet U) :
    IsMartingale (cylinderDensity U) := by
  refine isMartingale_iff.mpr ⟨cylinderDensity_nonneg U, fun σ ↦ ?_⟩
  have hmeas : fairCoinMeasure (U ∩ PiNat.wordCylinder σ) =
      fairCoinMeasure (U ∩ PiNat.wordCylinder (σ ++ [false])) +
        fairCoinMeasure (U ∩ PiNat.wordCylinder (σ ++ [true])) := by
    rw [wordCylinder_eq_union_children σ, Set.inter_union_distrib_left,
      MeasureTheory.measure_union
        ((disjoint_wordCylinder_children σ).mono Set.inter_subset_right Set.inter_subset_right)
        (hU.inter (PiNat.measurableSet_wordCylinder (σ ++ [true])))]
  have hreal : (fairCoinMeasure (U ∩ PiNat.wordCylinder σ)).toReal =
      (fairCoinMeasure (U ∩ PiNat.wordCylinder (σ ++ [false]))).toReal +
        (fairCoinMeasure (U ∩ PiNat.wordCylinder (σ ++ [true]))).toReal := by
    rw [hmeas, ENNReal.toReal_add (MeasureTheory.measure_ne_top _ _)
      (MeasureTheory.measure_ne_top _ _)]
  simp only [cylinderDensity_def, List.length_append, List.length_singleton, pow_succ, hreal]
  ring

private def cylinderListDensityRat (L : List (List Bool)) (σ : List Bool) : ℚ :=
  let N := max σ.length (maxLenList L)
  1 - (2 : ℚ) ^ σ.length *
    ((coveredWordsOfLength (cylinderDiffList σ L) N).length : ℚ) * (2 : ℚ)⁻¹ ^ N

private lemma computable_cylinderListDensityRat : Computable₂ cylinderListDensityRat := by
  have hlen : Primrec (fun p : List (List Bool) × List Bool ↦ p.2.length) :=
    Primrec.list_length.comp Primrec.snd
  have hN : Primrec (fun p : List (List Bool) × List Bool ↦ max p.2.length (maxLenList p.1)) :=
    Primrec.nat_max.comp hlen (primrec_maxLenList.comp Primrec.fst)
  have hdiff : Primrec (fun p : List (List Bool) × List Bool ↦ cylinderDiffList p.2 p.1) :=
    primrec_cylinderDiffList.comp Primrec.snd Primrec.fst
  have hcnt : Computable (fun p : List (List Bool) × List Bool ↦
      ((coveredWordsOfLength (cylinderDiffList p.2 p.1)
        (max p.2.length (maxLenList p.1))).length : ℚ)) :=
    computable_rat_ofNat.comp
      (Primrec.list_length.comp (primrec_coveredWordsOfLength.comp hdiff hN)).to_comp
  exact Computable₂.mk <| computable_rat_sub.comp (Computable.const 1)
    (computable_rat_mul.comp
      (computable_rat_mul.comp
        (computable_rat_pow.comp (Computable.const 2) hlen.to_comp) hcnt)
      (computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) hN.to_comp))

private lemma cast_cylinderListDensityRat (L : List (List Bool)) (σ : List Bool) :
    (cylinderListDensityRat L σ : ℝ) =
      cylinderDensity (⋃ ρ ∈ L, PiNat.wordCylinder ρ) σ := by
  let U : Set (ℕ → Bool) := ⋃ ρ ∈ L, PiNat.wordCylinder ρ
  let N := max σ.length (maxLenList L)
  have hU : MeasurableSet U :=
    MeasurableSet.biUnion (Set.to_countable _) fun ρ _ ↦ PiNat.measurableSet_wordCylinder ρ
  have hpart : fairCoinMeasure (PiNat.wordCylinder σ) =
      fairCoinMeasure (U ∩ PiNat.wordCylinder σ) +
        fairCoinMeasure (PiNat.wordCylinder σ \ U) := by
    rw [Set.inter_comm U, ← MeasureTheory.measure_union disjoint_inf_sdiff
      ((PiNat.measurableSet_wordCylinder σ).diff hU), Set.inter_union_sdiff]
  have hreal : (fairCoinMeasure (PiNat.wordCylinder σ)).toReal =
      (fairCoinMeasure (U ∩ PiNat.wordCylinder σ)).toReal +
        (fairCoinMeasure (PiNat.wordCylinder σ \ U)).toReal := by
    rw [hpart, ENNReal.toReal_add (MeasureTheory.measure_ne_top _ _)
      (MeasureTheory.measure_ne_top _ _)]
  have hdiff_meas : fairCoinMeasure (PiNat.wordCylinder σ \ U) =
      ((coveredWordsOfLength (cylinderDiffList σ L) N).length : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N := by
    rw [wordCylinder_diff_biUnion_eq_cylinderDiffList σ L]
    exact fairCoinMeasure_biUnion_eq_coveredWordsOfLength
      fun τ hτ ↦ (length_mem_cylinderDiffList hτ).le
  have hcyl : (2 : ℝ) ^ σ.length * (fairCoinMeasure (PiNat.wordCylinder σ)).toReal = 1 := by
    rw [fairCoinMeasure_wordCylinder, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  have hdiff_real : (fairCoinMeasure (PiNat.wordCylinder σ \ U)).toReal =
      ((coveredWordsOfLength (cylinderDiffList σ L) N).length : ℝ) * (2 : ℝ)⁻¹ ^ N := by
    rw [hdiff_meas, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [cylinderDensity_def, cylinderListDensityRat]
  push_cast
  linarith [hcyl, congr_arg ((2 : ℝ) ^ σ.length * ·) (hreal.trans (by rw [hdiff_real]))]

private def codeStageWords (c : Nat.Partrec.Code) (m s : ℕ) : List (List Bool) :=
  ((List.range s).filter fun t ↦
    (c.evaln t.unpair.1 (Encodable.encode (m, stageProg t))).isSome).map stageProg

private lemma primrec_codeStageWords (c : Nat.Partrec.Code) : Primrec₂ (codeStageWords c) := by
  have hev : PrimrecRel (fun (t : ℕ) (ms : ℕ × ℕ) ↦
      (c.evaln t.unpair.1 (Encodable.encode (ms.1, stageProg t))).isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)).pair (Primrec.const c)).pair
        (Primrec.encode.comp
          ((Primrec.fst.comp Primrec.snd).pair (primrec_stageProg.comp Primrec.fst))))))
      (Primrec.const true)
  exact Primrec₂.mk <| (Primrec.list_map
    (hev.listFilter.comp (Primrec.list_range.comp Primrec.snd) Primrec.id)
    (primrec_stageProg.comp Primrec.snd).to₂).of_eq
    fun ⟨m, s⟩ ↦ by dsimp [codeStageWords]; congr 1

private lemma biUnion_codeStageWords_mono (c : Nat.Partrec.Code) (m : ℕ) {s₁ s₂ : ℕ}
    (hle : s₁ ≤ s₂) :
    (⋃ τ ∈ codeStageWords c m s₁, PiNat.wordCylinder τ) ⊆
      ⋃ τ ∈ codeStageWords c m s₂, PiNat.wordCylinder τ := by
  intro X hX
  rcases Set.mem_iUnion₂.mp hX with ⟨τ, hτ, hXτ⟩
  refine Set.mem_iUnion₂.mpr ⟨τ, ?_, hXτ⟩
  simp only [codeStageWords, List.mem_map, List.mem_filter, List.mem_range] at hτ ⊢
  obtain ⟨t, ⟨ht, hev⟩, rfl⟩ := hτ
  exact ⟨t, ⟨lt_of_lt_of_le ht hle, hev⟩, rfl⟩

private lemma iUnion_codeStageWords_eq (c : Nat.Partrec.Code) (m : ℕ) :
    (⋃ s : ℕ, ⋃ τ ∈ codeStageWords c m s, PiNat.wordCylinder τ) =
      ⋃ (τ : List Bool) (_ : (c.eval (Encodable.encode (m, τ))).Dom), PiNat.wordCylinder τ := by
  ext X
  simp only [codeStageWords, Set.mem_iUnion, List.mem_map, List.mem_filter, List.mem_range,
    exists_prop]
  refine ⟨fun ⟨_, _, ⟨t, ⟨_, hev⟩, hprog⟩, hX⟩ ↦ ?_, fun ⟨τ, hdom, hX⟩ ↦ ?_⟩
  · subst hprog
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hev
    exact ⟨stageProg t, Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩, hX⟩
  · obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    refine ⟨Nat.pair k (Encodable.encode τ) + 1, τ,
      ⟨Nat.pair k (Encodable.encode τ), ⟨Nat.lt_succ_self _, ?_⟩, stageProg_pair_encode k τ⟩, hX⟩
    rw [stageProg_pair_encode, Nat.unpair_pair, Option.isSome_iff_exists]
    exact ⟨y, hk⟩

private lemma exists_stageRat_cylinderDensity {V : ℕ → Set (ℕ → Bool)}
    (hV : IsUniformCEOpenSeq V) :
    ∃ g : ℕ → ℕ × List Bool → ℚ,
      Computable₂ g ∧
      (∀ s p, 0 ≤ g s p) ∧
      (∀ p, Monotone (fun s ↦ g s p)) ∧
      ∀ p, Filter.Tendsto (fun s ↦ (g s p : ℝ)) Filter.atTop
        (nhds (cylinderDensity (V p.1) p.2)) := by
  obtain ⟨R, hR, hVEq⟩ := isUniformCEOpenSeq_iff.mp hV
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hR
  have hdom : ∀ (m : ℕ) (τ : List Bool), R (m, τ) ↔ (c.eval (Encodable.encode (m, τ))).Dom := by
    intro m τ
    have ha := congr_fun hc (Encodable.encode (m, τ))
    simp only [Encodable.encodek] at ha
    rw [ha, Part.dom_iff_mem]
    simp
  let g : ℕ → ℕ × List Bool → ℚ := fun s p ↦
    cylinderListDensityRat (codeStageWords c p.1 s) p.2
  have hg : Computable₂ g :=
    Computable₂.mk <| computable_cylinderListDensityRat.comp
      ((primrec_codeStageWords c).comp (Primrec.fst.comp Primrec.snd) Primrec.fst).to_comp
      (Computable.snd.comp Computable.snd)
  refine ⟨g, hg, fun s ⟨m, σ⟩ ↦ ?_, fun ⟨m, σ⟩ s₁ s₂ hle ↦ ?_, fun ⟨m, σ⟩ ↦ ?_⟩
  · refine (Rat.cast_nonneg (K := ℝ)).mp ?_
    rw [cast_cylinderListDensityRat]
    exact cylinderDensity_nonneg _ σ
  · refine (Rat.cast_le (K := ℝ)).mp ?_
    rw [cast_cylinderListDensityRat, cast_cylinderListDensityRat,
      cylinderDensity_def, cylinderDensity_def]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _)
        (MeasureTheory.measure_mono
          (Set.inter_subset_inter_left _ (biUnion_codeStageWords_mono c m hle))))
      (by positivity)
  · have hVm : V m =
        ⋃ (τ : List Bool) (_ : (c.eval (Encodable.encode (m, τ))).Dom), PiNat.wordCylinder τ := by
      rw [hVEq m]; ext X; simp [hdom]
    have htmeas := MeasureTheory.tendsto_measure_iUnion_atTop (μ := fairCoinMeasure)
      (fun _ _ hle ↦
        Set.inter_subset_inter_left (PiNat.wordCylinder σ) (biUnion_codeStageWords_mono c m hle))
    rw [← Set.iUnion_inter, iUnion_codeStageWords_eq c m, ← hVm] at htmeas
    exact (((ENNReal.tendsto_toReal (MeasureTheory.measure_ne_top _ _)).comp htmeas).const_mul
      ((2 : ℝ) ^ σ.length)).congr fun s ↦ (cast_cylinderListDensityRat _ σ).symm

/-- For every uniformly c.e. open sequence `V : ℕ → Set (ℕ → Bool)`, the joint cylinder density
`(m, σ) ↦ cylinderDensity (V m) σ` is left-c.e. on `ℕ × List Bool`. -/
theorem IsUniformCEOpenSeq.isLeftCE_cylinderDensity {V : ℕ → Set (ℕ → Bool)}
    (hV : IsUniformCEOpenSeq V) :
    IsLeftCE (fun p : ℕ × List Bool ↦ cylinderDensity (V p.1) p.2) := by
  obtain ⟨g, hg, -, hmono, htend⟩ := exists_stageRat_cylinderDensity hV
  exact isLeftCE_of_tendsto_computable_rat g hg hmono htend

/-- For every uniformly c.e. open sequence `V` and level `m : ℕ`, `cylinderDensity (V m)` is a
left-c.e. martingale. -/
theorem isCEMartingale_cylinderDensity {V : ℕ → Set (ℕ → Bool)} (hV : IsUniformCEOpenSeq V)
    (m : ℕ) : IsCEMartingale (cylinderDensity (V m)) :=
  isCEMartingale_iff.mpr ⟨isMartingale_cylinderDensity (hV.measurableSet m),
    hV.isLeftCE_cylinderDensity.comp ((Computable.const m).pair Computable.id)⟩

end CylinderDensity

section TestMartingale

/-- Series test function `∑' m : ℕ, cylinderDensity (V m) σ` associated to a sequence of sets
`V : ℕ → Set (ℕ → Bool)` (summable at every `σ : List Bool` whenever `V` is a Solovay test; see
`Computability.IsSolovayTest.summable_cylinderDensity`). -/
noncomputable def testMartingale (V : ℕ → Set (ℕ → Bool)) (σ : List Bool) : ℝ :=
  ∑' m : ℕ, cylinderDensity (V m) σ

/-- Definitional unfolding of `Computability.testMartingale`. -/
lemma testMartingale_def (V : ℕ → Set (ℕ → Bool)) (σ : List Bool) :
    testMartingale V σ = ∑' m : ℕ, cylinderDensity (V m) σ := rfl

/-- For every sequence `V : ℕ → Set (ℕ → Bool)` and binary word `σ`, `0 ≤ testMartingale V σ`. -/
lemma testMartingale_nonneg (V : ℕ → Set (ℕ → Bool)) (σ : List Bool) :
    0 ≤ testMartingale V σ :=
  tsum_nonneg fun m ↦ cylinderDensity_nonneg (V m) σ

/-- For every Solovay test `V` and binary word `σ`, `m ↦ cylinderDensity (V m) σ` is summable in
`ℝ`. -/
theorem IsSolovayTest.summable_cylinderDensity {V : ℕ → Set (ℕ → Bool)} (hV : IsSolovayTest V)
    (σ : List Bool) : Summable (fun m : ℕ ↦ cylinderDensity (V m) σ) := by
  have hroot : Summable (fun m : ℕ ↦ cylinderDensity (V m) []) := by
    simpa [cylinderDensity_nil] using ENNReal.summable_toReal hV.tsum_measure_ne_top
  exact summable_apply_of_isMartingale
    (fun m ↦ isMartingale_cylinderDensity (hV.measurableSet m)) hroot σ

/-- For every Martin-Löf test `V` and binary word `σ`, `m ↦ cylinderDensity (V m) σ` is summable
in `ℝ`. -/
theorem IsMartinLofTest.summable_cylinderDensity {V : ℕ → Set (ℕ → Bool)}
    (hV : IsMartinLofTest V) (σ : List Bool) :
    Summable (fun m : ℕ ↦ cylinderDensity (V m) σ) :=
  hV.isSolovayTest.summable_cylinderDensity σ

private def partialSumStageRat (h : ℕ → ℕ × List Bool → ℚ) (s : ℕ) (σ : List Bool) : ℚ :=
  Nat.rec 0 (fun m acc ↦ acc + h s (m, σ)) s

private lemma partialSumStageRat_eq_sum (h : ℕ → ℕ × List Bool → ℚ) (s : ℕ) (σ : List Bool) :
    partialSumStageRat h s σ = ∑ m ∈ Finset.range s, h s (m, σ) := by
  dsimp only [partialSumStageRat]
  suffices ∀ k : ℕ, Nat.rec (0 : ℚ) (fun m acc ↦ acc + h s (m, σ)) k =
      ∑ m ∈ Finset.range k, h s (m, σ) from this s
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ← ih]

private lemma computable_partialSumStageRat {h : ℕ → ℕ × List Bool → ℚ} (hh : Computable₂ h) :
    Computable₂ (partialSumStageRat h) :=
  Computable₂.mk <| Computable.nat_rec (α := ℕ × List Bool) Computable.fst (Computable.const 0)
    (computable_rat_add.comp (Computable.snd.comp Computable.snd)
      (hh.comp (Computable.fst.comp Computable.fst)
        ((Computable.fst.comp Computable.snd).pair (Computable.snd.comp Computable.fst)))).to₂

/-- For every Solovay test `V`, the series test function `testMartingale V` is a left-c.e.
martingale. -/
theorem isCEMartingale_testMartingale_of_isSolovayTest {V : ℕ → Set (ℕ → Bool)}
    (hV : IsSolovayTest V) : IsCEMartingale (testMartingale V) := by
  refine isCEMartingale_iff.mpr
    ⟨isMartingale_tsum (fun m ↦ isMartingale_cylinderDensity (hV.measurableSet m))
      (hV.summable_cylinderDensity []), ?_⟩
  obtain ⟨g, hg, hnonneg, hmono, htend⟩ := exists_stageRat_cylinderDensity hV.isUniformCEOpenSeq
  have hG_mono : ∀ σ : List Bool, Monotone (fun s ↦ partialSumStageRat g s σ) :=
    fun σ s₁ s₂ hle ↦ by
      dsimp only
      rw [partialSumStageRat_eq_sum, partialSumStageRat_eq_sum]
      exact (Finset.sum_le_sum fun m _ ↦ hmono (m, σ) hle).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
          fun m _ _ ↦ hnonneg s₂ (m, σ))
  have hgle : ∀ (m s : ℕ) (σ : List Bool), (g s (m, σ) : ℝ) ≤ cylinderDensity (V m) σ :=
    fun m s σ ↦ ge_of_tendsto (htend (m, σ))
      (Filter.eventually_atTop.mpr ⟨s, fun _ hst ↦ Rat.cast_le.mpr (hmono (m, σ) hst)⟩)
  refine isLeftCE_of_tendsto_computable_rat (partialSumStageRat g)
    (computable_partialSumStageRat hg) hG_mono fun σ ↦ ?_
  have hfin : ∀ k : ℕ, Filter.Tendsto (fun s ↦ ∑ m ∈ Finset.range k, (g s (m, σ) : ℝ))
      Filter.atTop (nhds (∑ m ∈ Finset.range k, cylinderDensity (V m) σ)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (htend (k, σ))
  refine tendsto_order.mpr ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · rw [testMartingale_def] at hl
    obtain ⟨K, hK⟩ :=
      (((hV.summable_cylinderDensity σ).hasSum.tendsto_sum_nat).eventually (Ioi_mem_nhds hl)).exists
    filter_upwards [(hfin K).eventually (Ioi_mem_nhds hK), Filter.eventually_ge_atTop K]
      with s hs hKs
    rw [partialSumStageRat_eq_sum, Rat.cast_sum]
    exact hs.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKs)
      fun m _ _ ↦ Rat.cast_nonneg.mpr (hnonneg s (m, σ)))
  · refine Filter.Eventually.of_forall fun s ↦ ?_
    rw [partialSumStageRat_eq_sum, Rat.cast_sum]
    refine ((Finset.sum_le_sum fun m _ ↦ hgle m s σ).trans ?_).trans_lt hu
    rw [testMartingale_def]
    exact (hV.summable_cylinderDensity σ).sum_le_tsum (Finset.range s)
      fun m _ ↦ cylinderDensity_nonneg (V m) σ

/-- For every Martin-Löf test `V`, `testMartingale V` is a left-c.e. martingale. -/
theorem isCEMartingale_testMartingale {V : ℕ → Set (ℕ → Bool)} (hV : IsMartinLofTest V) :
    IsCEMartingale (testMartingale V) :=
  isCEMartingale_testMartingale_of_isSolovayTest hV.isSolovayTest

/-- For every Martin-Löf test `V`, the initial capital `testMartingale V []` is at most `2`. -/
theorem testMartingale_nil_le_two {V : ℕ → Set (ℕ → Bool)} (hV : IsMartinLofTest V) :
    testMartingale V [] ≤ 2 := by
  rw [testMartingale_def]
  simp_rw [cylinderDensity_nil]
  rw [← ENNReal.tsum_toReal_eq fun m ↦ MeasureTheory.measure_ne_top _ _]
  exact (ENNReal.toReal_mono ENNReal.ofNat_ne_top hV.tsum_measure_le_two).trans_eq (by norm_num)

/-- If `V` is a Solovay test that captures `X : ℕ → Bool` infinitely often, then `testMartingale V`
succeeds on `X`. -/
theorem succeedsOn_testMartingale_of_capturesSolovay {V : ℕ → Set (ℕ → Bool)}
    (hV : IsSolovayTest V) {X : ℕ → Bool} (hcap : CapturesSolovay V X) :
    SucceedsOn (testMartingale V) X := by
  rw [succeedsOn_iff_forall_nat_gt]
  intro k
  obtain ⟨F, hFsub, hFcard⟩ :=
    (capturesSolovay_iff_infinite.mp hcap).exists_subset_card_eq (k + 1)
  have hex : ∀ m ∈ F, ∃ N : ℕ, PiNat.wordCylinder (prefixWord X N) ⊆ V m := fun m hm ↦
    exists_prefixWord_wordCylinder_subset (hV.isOpen m) (hFsub hm)
  let nOf (m : ℕ) : ℕ := if hm : m ∈ F then (hex m hm).choose else 0
  let n : ℕ := F.sup nOf
  have h1 : ∀ m ∈ F, cylinderDensity (V m) (prefixWord X n) = 1 := fun m hm ↦ by
    have hle : (hex m hm).choose ≤ n := by
      simpa [n, nOf, hm] using Finset.le_sup (f := nOf) hm
    exact cylinderDensity_of_subset
      ((prefixWord_isPrefix_iff.mpr hle).wordCylinder_subset.trans (hex m hm).choose_spec)
  refine ⟨n, ?_⟩
  calc (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
    _ = ∑ m ∈ F, cylinderDensity (V m) (prefixWord X n) := by
        rw [Finset.sum_congr rfl h1, Finset.sum_const, hFcard, nsmul_one]
    _ ≤ testMartingale V (prefixWord X n) := by
        rw [testMartingale_def]
        exact (hV.summable_cylinderDensity (prefixWord X n)).sum_le_tsum F
          fun m _ ↦ cylinderDensity_nonneg (V m) _

/-- If `V` is a Martin-Löf test and `X ∈ ⋂ m : ℕ, V m`, then `testMartingale V` succeeds on `X`. -/
theorem succeedsOn_testMartingale_of_mem_iInter {V : ℕ → Set (ℕ → Bool)}
    (hV : IsMartinLofTest V) {X : ℕ → Bool} (hX : X ∈ ⋂ m : ℕ, V m) :
    SucceedsOn (testMartingale V) X :=
  succeedsOn_testMartingale_of_capturesSolovay hV.isSolovayTest
    (capturesSolovay_iff_forall_exists_ge.mpr fun N ↦ ⟨N, le_rfl, Set.mem_iInter.mp hX N⟩)

end TestMartingale

section VilleThresholdTest

/-- Ville's dyadic capital-threshold open set
`⋃ (σ : List Bool) (_ : (2 : ℝ) ^ (m + k) < d σ), PiNat.wordCylinder σ` at initial-capital shift
`k : ℕ` and test level `m : ℕ`. -/
def villeThresholdTest (d : List Bool → ℝ) (k m : ℕ) : Set (ℕ → Bool) :=
  ⋃ (σ : List Bool) (_ : (2 : ℝ) ^ (m + k) < d σ), PiNat.wordCylinder σ

/-- Definitional unfolding of `Computability.villeThresholdTest`. -/
lemma villeThresholdTest_def (d : List Bool → ℝ) (k m : ℕ) :
    villeThresholdTest d k m =
      ⋃ (σ : List Bool) (_ : (2 : ℝ) ^ (m + k) < d σ), PiNat.wordCylinder σ := rfl

/-- Membership characterization for `Computability.villeThresholdTest`. -/
@[simp, grind =]
lemma mem_villeThresholdTest_iff {d : List Bool → ℝ} {k m : ℕ} {X : ℕ → Bool} :
    X ∈ villeThresholdTest d k m ↔
      ∃ σ : List Bool, (2 : ℝ) ^ (m + k) < d σ ∧ X ∈ PiNat.wordCylinder σ := by
  simp [villeThresholdTest_def]

/-- For every left-c.e. function `d : List Bool → ℝ` and `k : ℕ`, `villeThresholdTest d k` is a
uniformly c.e. open sequence. -/
theorem isUniformCEOpenSeq_villeThresholdTest {d : List Bool → ℝ} (hd : IsLeftCE d) (k : ℕ) :
    IsUniformCEOpenSeq (villeThresholdTest d k) := by
  let R : ℕ × List Bool → Prop := fun p ↦ (((2 : ℚ) ^ (p.1 + k) : ℚ) : ℝ) < d p.2
  have hR : REPred R :=
    rePred_gt_rat_of_isLeftCE (hd.comp Computable.snd)
      (computable_rat_pow.comp (Computable.const (2 : ℚ))
        (Primrec.nat_add.comp Primrec.fst (Primrec.const k)).to_comp)
  refine isUniformCEOpenSeq_iff.mpr ⟨R, hR, fun m ↦ ?_⟩
  simp only [villeThresholdTest_def, R, Rat.cast_pow, Rat.cast_ofNat]

/-- For any tree supermartingale `d : List Bool → ℝ` with `d [] ≤ 2 ^ k`, Ville's prefix-free
threshold inequality bounds `fairCoinMeasure (villeThresholdTest d k m)` by `2⁻¹ ^ m`. -/
theorem fairCoinMeasure_villeThresholdTest_le {d : List Bool → ℝ} (hd : IsSupermartingale d)
    {k : ℕ} (hk : d [] ≤ (2 : ℝ) ^ k) (m : ℕ) :
    fairCoinMeasure (villeThresholdTest d k m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
  let S : Set (List Bool) := {σ : List Bool | (2 : ℝ) ^ (m + k) < d σ}
  let M : Set (List Bool) := minimalPrefixes S
  have hpf : InformationTheory.IsPrefixFree M := isPrefixFree_minimalPrefixes S
  have hEq : villeThresholdTest d k m = ⋃ σ ∈ M, PiNat.wordCylinder σ := by
    simpa [villeThresholdTest_def, S, M] using (biUnion_minimalPrefixes_wordCylinder S).symm
  have hge : ∀ σ ∈ M, (2 : ℝ) ^ (m + k) ≤ d σ := fun σ hσ ↦ (minimalPrefixes_subset S hσ).le
  rw [hEq, fairCoinMeasure_biUnion_of_isPrefixFree hpf]
  calc (∑' σ : M, (2 : ℝ≥0∞)⁻¹ ^ σ.val.length)
      ≤ ENNReal.ofReal (d [] / (2 : ℝ) ^ (m + k)) :=
        hd.tsum_ennreal_two_inv_pow_le_of_forall_ge hpf (by positivity) hge
    _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m) := ENNReal.ofReal_le_ofReal <| by
        rw [pow_add]
        refine (div_le_div_of_nonneg_right hk (by positivity)).trans_eq ?_
        nth_rw 1 [← one_mul ((2 : ℝ) ^ k)]
        rw [mul_div_mul_right _ _ (by positivity), one_div, inv_pow]
    _ = (2 : ℝ≥0∞)⁻¹ ^ m := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
          ENNReal.ofReal_ofNat]

/-- For every left-c.e. supermartingale `d : List Bool → ℝ` and `k : ℕ` with `d [] ≤ 2 ^ k`,
`villeThresholdTest d k` is a Martin-Löf test on `ℕ → Bool`. -/
theorem isMartinLofTest_villeThresholdTest {d : List Bool → ℝ} (hd : IsCESupermartingale d)
    {k : ℕ} (hk : d [] ≤ (2 : ℝ) ^ k) :
    IsMartinLofTest (villeThresholdTest d k) :=
  isMartinLofTest_iff.mpr
    ⟨isUniformCEOpenSeq_villeThresholdTest hd.isLeftCE k,
      fairCoinMeasure_villeThresholdTest_le hd.isSupermartingale hk⟩

/-- Every sequence `X : ℕ → Bool` on which `d` succeeds belongs to
`⋂ m : ℕ, villeThresholdTest d k m` for every `k : ℕ`. -/
theorem mem_iInter_villeThresholdTest_of_succeedsOn {d : List Bool → ℝ} {X : ℕ → Bool}
    (hsuc : SucceedsOn d X) (k : ℕ) :
    X ∈ ⋂ m : ℕ, villeThresholdTest d k m := by
  refine Set.mem_iInter.mpr fun m ↦ mem_villeThresholdTest_iff.mpr ?_
  obtain ⟨n, hn⟩ := succeedsOn_iff_forall_two_pow_gt.mp hsuc (m + k)
  exact ⟨prefixWord X n, hn, prefixWord_self_mem_wordCylinder X n⟩

end VilleThresholdTest

section VilleMartinLofEquivalence

/-- No left-c.e. supermartingale succeeds on a Martin-Löf random sequence `X : ℕ → Bool`. -/
theorem IsMartinLofRandom.not_succeedsOn {X : ℕ → Bool} (hX : IsMartinLofRandom X)
    {d : List Bool → ℝ} (hd : IsCESupermartingale d) : ¬ SucceedsOn d X := by
  intro hsuc
  let k : ℕ := ⌈d []⌉₊
  have hk : d [] ≤ (2 : ℝ) ^ k :=
    (Nat.le_ceil (d [])).trans (by exact_mod_cast k.lt_two_pow_self.le)
  exact isMartinLofRandom_iff.mp hX (villeThresholdTest d k)
    (isMartinLofTest_villeThresholdTest hd hk)
    (mem_iInter_villeThresholdTest_of_succeedsOn hsuc k)

/-- **Ville–Martin-Löf Equivalence (Supermartingale Form)**: `X : ℕ → Bool` is Martin-Löf random if
and only if no left-c.e. supermartingale succeeds on `X`. -/
theorem isMartinLofRandom_iff_forall_isCESupermartingale {X : ℕ → Bool} :
    IsMartinLofRandom X ↔ ∀ d : List Bool → ℝ, IsCESupermartingale d → ¬ SucceedsOn d X :=
  ⟨fun hX _ hd ↦ hX.not_succeedsOn hd,
    fun h ↦ isMartinLofRandom_iff.mpr fun V hV hmem ↦
      h (testMartingale V) (isCEMartingale_testMartingale hV).isCESupermartingale
        (succeedsOn_testMartingale_of_mem_iInter hV hmem)⟩

/-- **Ville–Martin-Löf Equivalence (Martingale Form)**: `X : ℕ → Bool` is Martin-Löf random if and
only if no left-c.e. martingale succeeds on `X`. -/
theorem isMartinLofRandom_iff_forall_isCEMartingale {X : ℕ → Bool} :
    IsMartinLofRandom X ↔ ∀ d : List Bool → ℝ, IsCEMartingale d → ¬ SucceedsOn d X :=
  ⟨fun hX _ hd ↦ hX.not_succeedsOn hd.isCESupermartingale,
    fun h ↦ isMartinLofRandom_iff.mpr fun V hV hmem ↦
      h (testMartingale V) (isCEMartingale_testMartingale hV)
        (succeedsOn_testMartingale_of_mem_iInter hV hmem)⟩

/-- **Three-Way Ville–Martin-Löf Equivalence**: for every sequence `X : ℕ → Bool`, Martin-Löf
randomness, failure of every left-c.e. supermartingale to succeed on `X`, and failure of every
left-c.e. martingale to succeed on `X` are pairwise equivalent. -/
theorem ville_martin_lof_tfae {X : ℕ → Bool} :
    List.TFAE
      [IsMartinLofRandom X,
        ∀ d : List Bool → ℝ, IsCESupermartingale d → ¬ SucceedsOn d X,
        ∀ d : List Bool → ℝ, IsCEMartingale d → ¬ SucceedsOn d X] :=
  List.tfae_cons_cons.mpr ⟨isMartinLofRandom_iff_forall_isCESupermartingale,
    List.tfae_cons_cons.mpr
      ⟨isMartinLofRandom_iff_forall_isCESupermartingale.symm.trans
        isMartinLofRandom_iff_forall_isCEMartingale,
      List.tfae_singleton _⟩⟩

/-- Active witness: there exist a left-c.e. martingale `d` and a sequence `X : ℕ → Bool` on which
`d` succeeds. -/
theorem exists_succeedsOn_isCEMartingale :
    ∃ (d : List Bool → ℝ) (X : ℕ → Bool), IsCEMartingale d ∧ SucceedsOn d X :=
  ⟨testMartingale universalMLTest, fun _ ↦ false,
    isCEMartingale_testMartingale isMartinLofTest_universalMLTest,
    succeedsOn_testMartingale_of_mem_iInter isMartinLofTest_universalMLTest
      (not_not.mp (mt isMartinLofRandom_iff_not_mem_universalMLTest.mpr
        (not_isMartinLofRandom_of_computable (Computable.const false))))⟩

/-- Non-tautology witness: there exist a left-c.e. martingale `d` (namely `testMartingale
universalMLTest`) and a sequence `X : ℕ → Bool` on which `d` does not succeed. -/
theorem exists_isCEMartingale_not_succeedsOn :
    ∃ (d : List Bool → ℝ) (X : ℕ → Bool), IsCEMartingale d ∧ ¬ SucceedsOn d X :=
  let ⟨X, hX⟩ := exists_isMartinLofRandom
  ⟨testMartingale universalMLTest, X,
    isCEMartingale_testMartingale isMartinLofTest_universalMLTest,
    hX.not_succeedsOn
      (isCEMartingale_testMartingale isMartinLofTest_universalMLTest).isCESupermartingale⟩

end VilleMartinLofEquivalence

end Computability
