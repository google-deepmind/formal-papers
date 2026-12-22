module

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Probability.Ergodic.StationaryProcess
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.InfinitePi

/-!
# Weak Dependence, Rosenblatt Strong Mixing, and Lipschitz Indicator Smoothing

Reusable Layer 3 theory for Doukhan–Louhichi weak dependence ($\alpha, \theta, \eta, \kappa,
\lambda$), Rosenblatt strong ($\alpha$-)mixing, $m$-dependence, marginal CDF concentration, and
Lipschitz smoothing of lower-threshold block-maximum indicators.

## Main declarations

- `l1Dist`, `IsBoundedMeasurableUnit`, `HasL1Lipschitz`, `l1LipConst`,
  `hasL1Lipschitz_iff_l1LipConst_le`: $\ell^1$-geometry and Lipschitz constants on `Fin s → ℝ`.
- `IsSeparatedIndexPair`, `pastSigmaAt`, `futureSigmaAt`, `rosenblattAlphaCoeff`, `IsAlphaMixing`,
  `IsAlphaMDependent`, `isAlphaMDependent_iff_forall_indep`,
  `isAlphaMDependent_zero_of_iIndepFun`: past/future $\sigma$-algebras, Rosenblatt strong mixing,
  and $m$-dependence.
- `HasAlphaMixingBound`, `HasThetaDepBound`, `HasEtaDepBound`, `HasKappaDepBound`,
  `HasLambdaDepBound`, `IsThetaWeaklyDependent`, `IsEtaWeaklyDependent`,
  `IsKappaWeaklyDependent`, `IsLambdaWeaklyDependent`: Doukhan–Louhichi weak dependence.
- `abs_covariance_le_four_mul_rosenblattAlphaCoeff`, `hasAlphaMixingBound_rosenblattAlphaCoeff`,
  `rosenblattAlphaCoeff_le_of_hasAlphaMixingBound`, `isAlphaMixing_iff_exists_hasAlphaMixingBound`:
  Davydov–Rio covariance inequality and equivalence with Rosenblatt $\alpha$-mixing.
- `HasCdfConcentration`, `HasCdfConcentration.continuous`, `HasCdfConcentration.le_one`,
  `hasCdfConcentration_of_bounded_density`: CDF concentration assumption and sharpness `b ≤ 1`.
- `smoothThresholdFun`, `smoothBlockMaxFun`, `hasL1Lipschitz_smoothBlockMaxFun`,
  `integral_abs_smoothBlockMaxFun_sub_indicator_le`,
  `HasThetaDepBound.abs_covariance_indicator_le`, `HasEtaDepBound.abs_covariance_indicator_le`,
  `HasKappaDepBound.abs_covariance_indicator_le`, `HasLambdaDepBound.abs_covariance_indicator_le`:
  Lipschitz indicator smoothing and smoothed covariance transfer bounds (plus `_opt` variants).
- `isAlphaMDependent_zero_realCoinFlip`, `isAlphaMixing_realCoinFlip`,
  `not_isAlphaMixing_constRealBool`, `exists_nontrivial_isAlphaMixing`,
  `exists_nontrivial_not_isAlphaMixing`: positive and negative separation witnesses.

## References

* Henryk Zähle, *A definition of qualitative robustness for general point estimators, and
  examples*, arXiv:1406.7711 (2014) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology symmDiff

noncomputable section

namespace ProbabilityTheory

/-! ### Bounded measurable functions and $\ell^1$-Lipschitz constants -/

section L1Lipschitz

/-- The $\ell^1$ distance between two finite real tuples `x, y : Fin s → ℝ`. -/
def l1Dist {s : ℕ} (x y : Fin s → ℝ) : ℝ := ∑ i : Fin s, |x i - y i|

lemma l1Dist_def {s : ℕ} (x y : Fin s → ℝ) : l1Dist x y = ∑ i : Fin s, |x i - y i| := rfl

@[simp, grind =]
lemma l1Dist_self {s : ℕ} (x : Fin s → ℝ) : l1Dist x x = 0 := by simp [l1Dist]

lemma l1Dist_comm {s : ℕ} (x y : Fin s → ℝ) : l1Dist x y = l1Dist y x := by
  simp only [l1Dist, abs_sub_comm]

lemma l1Dist_nonneg {s : ℕ} (x y : Fin s → ℝ) : 0 ≤ l1Dist x y :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma l1Dist_eq_zero_iff {s : ℕ} {x y : Fin s → ℝ} : l1Dist x y = 0 ↔ x = y := by
  rw [l1Dist, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  exact ⟨fun h ↦ funext fun i ↦ sub_eq_zero.mp (abs_eq_zero.mp (h i (Finset.mem_univ i))),
    fun h i _ ↦ by simp [h]⟩

lemma l1Dist_pos_iff {s : ℕ} {x y : Fin s → ℝ} : 0 < l1Dist x y ↔ x ≠ y := by
  rw [lt_iff_le_and_ne, and_iff_right (l1Dist_nonneg x y), ne_comm, ne_eq, l1Dist_eq_zero_iff]

/-- A real-valued function on `Fin s → ℝ` is bounded measurable with uniform bound `1`. -/
def IsBoundedMeasurableUnit {s : ℕ} (f : (Fin s → ℝ) → ℝ) : Prop :=
  Measurable f ∧ ∀ x, |f x| ≤ 1

@[simp, grind =]
lemma isBoundedMeasurableUnit_iff {s : ℕ} {f : (Fin s → ℝ) → ℝ} :
    IsBoundedMeasurableUnit f ↔ Measurable f ∧ ∀ x, |f x| ≤ 1 := Iff.rfl

/-- A function `f : (Fin s → ℝ) → ℝ` is `L`-Lipschitz with respect to `l1Dist` (with `0 ≤ L`). -/
def HasL1Lipschitz {s : ℕ} (f : (Fin s → ℝ) → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x y, |f x - f y| ≤ L * l1Dist x y

@[simp, grind =]
lemma hasL1Lipschitz_iff {s : ℕ} {f : (Fin s → ℝ) → ℝ} {L : ℝ} :
    HasL1Lipschitz f L ↔ 0 ≤ L ∧ ∀ x y, |f x - f y| ≤ L * l1Dist x y := Iff.rfl

lemma HasL1Lipschitz.mono {s : ℕ} {f : (Fin s → ℝ) → ℝ} {L₁ L₂ : ℝ}
    (hf : HasL1Lipschitz f L₁) (hL : L₁ ≤ L₂) : HasL1Lipschitz f L₂ :=
  ⟨hf.1.trans hL, fun x y ↦ (hf.2 x y).trans (mul_le_mul_of_nonneg_right hL (l1Dist_nonneg x y))⟩

/-- The extended-nonnegative $\ell^1$-Lipschitz constant of `f : (Fin s → ℝ) → ℝ`. -/
def l1LipConst {s : ℕ} (f : (Fin s → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ (x : Fin s → ℝ) (y : Fin s → ℝ), ENNReal.ofReal (|f x - f y| / l1Dist x y)

lemma l1LipConst_def {s : ℕ} (f : (Fin s → ℝ) → ℝ) :
    l1LipConst f = ⨆ (x : Fin s → ℝ) (y : Fin s → ℝ),
      ENNReal.ofReal (|f x - f y| / l1Dist x y) := rfl

/-- Exact equivalence between `HasL1Lipschitz f L` and `l1LipConst f ≤ ENNReal.ofReal L` for
nonnegative `L`. -/
theorem hasL1Lipschitz_iff_l1LipConst_le {s : ℕ} {f : (Fin s → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) :
    HasL1Lipschitz f L ↔ l1LipConst f ≤ ENNReal.ofReal L := by
  rw [hasL1Lipschitz_iff, l1LipConst_def, and_iff_right hL, iSup_le_iff]
  refine ⟨fun hf x ↦ iSup_le fun y ↦ ENNReal.ofReal_le_ofReal ?_, fun h x y ↦ ?_⟩
  · by_cases hxy : x = y
    · subst hxy; simp [hL]
    · exact (div_le_iff₀ (l1Dist_pos_iff.mpr hxy)).mpr (hf x y)
  · by_cases hxy : x = y
    · subst hxy; simp
    · have hle : ENNReal.ofReal (|f x - f y| / l1Dist x y) ≤ ENNReal.ofReal L :=
        le_trans (le_iSup (fun y' ↦ ENNReal.ofReal (|f x - f y'| / l1Dist x y')) y) (h x)
      exact (div_le_iff₀ (l1Dist_pos_iff.mpr hxy)).mp ((ENNReal.ofReal_le_ofReal_iff hL).mp hle)

end L1Lipschitz

/-! ### Separated index pairs, past/future $\sigma$-algebras, and Rosenblatt strong mixing -/

section SeparatedAndSigmas

/-- A pair of non-decreasing index tuples `I : Fin s → ℕ` and `J : Fin t → ℕ` separated by a gap
of at least `r`: every index in `I` is at least `r` below every index in `J`. -/
def IsSeparatedIndexPair (r : ℕ) {s t : ℕ} (I : Fin s → ℕ) (J : Fin t → ℕ) : Prop :=
  Monotone I ∧ Monotone J ∧ ∀ (a : Fin s) (b : Fin t), I a + r ≤ J b

@[simp, grind =]
lemma isSeparatedIndexPair_iff {r s t : ℕ} {I : Fin s → ℕ} {J : Fin t → ℕ} :
    IsSeparatedIndexPair r I J ↔
      Monotone I ∧ Monotone J ∧ ∀ (a : Fin s) (b : Fin t), I a + r ≤ J b := Iff.rfl

lemma IsSeparatedIndexPair.mono_gap {r₁ r₂ s t : ℕ} {I : Fin s → ℕ} {J : Fin t → ℕ}
    (h : IsSeparatedIndexPair r₂ I J) (hr : r₁ ≤ r₂) : IsSeparatedIndexPair r₁ I J :=
  ⟨h.1, h.2.1, fun a b ↦ le_trans (Nat.add_le_add_left hr (I a)) (h.2.2 a b)⟩

variable {Ω : Type*}

/-- The past $\sigma$-algebra generated by coordinates `X i` with `i ≤ k`. -/
@[instance_reducible]
def pastSigmaAt (X : ℕ → Ω → ℝ) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ (i : ℕ) (_ : i ≤ k), MeasurableSpace.comap (X i) inferInstance

lemma pastSigmaAt_def (X : ℕ → Ω → ℝ) (k : ℕ) :
    pastSigmaAt X k = ⨆ (i : ℕ) (_ : i ≤ k), MeasurableSpace.comap (X i) inferInstance := rfl

/-- The future $\sigma$-algebra generated by coordinates `X j` with `k ≤ j`. -/
@[instance_reducible]
def futureSigmaAt (X : ℕ → Ω → ℝ) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ (j : ℕ) (_ : k ≤ j), MeasurableSpace.comap (X j) inferInstance

lemma futureSigmaAt_def (X : ℕ → Ω → ℝ) (k : ℕ) :
    futureSigmaAt X k = ⨆ (j : ℕ) (_ : k ≤ j), MeasurableSpace.comap (X j) inferInstance := rfl

lemma pastSigmaAt_mono (X : ℕ → Ω → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    pastSigmaAt X k₁ ≤ pastSigmaAt X k₂ := iSup₂_le fun i hi ↦ le_iSup₂_of_le i (hi.trans hk) le_rfl

lemma futureSigmaAt_anti (X : ℕ → Ω → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    futureSigmaAt X k₂ ≤ futureSigmaAt X k₁ :=
  iSup₂_le fun j hj ↦ le_iSup₂_of_le j (hk.trans hj) le_rfl

private lemma exists_cylinder_past {X : ℕ → Ω → ℝ} (k : ℕ) {A : Set Ω}
    (hA : MeasurableSet[pastSigmaAt X k] A) :
    ∃ (E : Set (Fin (k + 1) → ℝ)), MeasurableSet E ∧
      A = (fun ω (a : Fin (k + 1)) ↦ X a.val ω) ⁻¹' E := by
  let φ : Ω → Fin (k + 1) → ℝ := fun ω a ↦ X a.val ω
  have hle : pastSigmaAt X k ≤ MeasurableSpace.comap φ inferInstance :=
    iSup₂_le fun i hi ↦ by
      have hi' : i < k + 1 := Nat.lt_succ_of_le hi
      rw [show X i = (fun u : Fin (k + 1) → ℝ ↦ u ⟨i, hi'⟩) ∘ φ from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply (⟨i, hi'⟩ : Fin (k + 1))).comap_le
  obtain ⟨E, hE, hAE⟩ := hle A hA; exact ⟨E, hE, hAE.symm⟩

end SeparatedAndSigmas

section RosenblattMixing

variable {Ω : Type*} [MeasurableSpace Ω]

lemma pastSigmaAt_le (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n)) (k : ℕ) :
    pastSigmaAt X k ≤ ‹MeasurableSpace Ω› := iSup₂_le fun i _ ↦ (hX i).comap_le

lemma futureSigmaAt_le (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n)) (k : ℕ) :
    futureSigmaAt X k ≤ ‹MeasurableSpace Ω› := iSup₂_le fun j _ ↦ (hX j).comap_le

/-- The Rosenblatt strong ($\alpha$-)mixing coefficient at lag `r`:
`sup_{k, A ∈ pastSigmaAt X k, B ∈ futureSigmaAt X (k + r)} |P(A ∩ B) - P(A) P(B)|`. -/
def rosenblattAlphaCoeff (X : ℕ → Ω → ℝ) (P : Measure Ω) (r : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ (k : ℕ) (A B : Set Ω),
    MeasurableSet[pastSigmaAt X k] A ∧ MeasurableSet[futureSigmaAt X (k + r)] B ∧
      d = |P.real (A ∩ B) - P.real A * P.real B|}

lemma rosenblattAlphaCoeff_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (r : ℕ) :
    rosenblattAlphaCoeff X P r =
      sSup {d : ℝ | ∃ (k : ℕ) (A B : Set Ω),
        MeasurableSet[pastSigmaAt X k] A ∧ MeasurableSet[futureSigmaAt X (k + r)] B ∧
          d = |P.real (A ∩ B) - P.real A * P.real B|} := rfl

/-- A real process `X` is Rosenblatt strong ($\alpha$-)mixing under `P` if its Rosenblatt mixing
coefficients tend to `0` as the lag tends to `∞`. -/
def IsAlphaMixing (X : ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  Tendsto (rosenblattAlphaCoeff X P) atTop (𝓝 0)

@[simp, grind =]
lemma isAlphaMixing_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} :
    IsAlphaMixing X P ↔ Tendsto (rosenblattAlphaCoeff X P) atTop (𝓝 0) := Iff.rfl

/-- A real process `X` is `m`-dependent under `P` if its Rosenblatt mixing coefficient vanishes
at lag `m + 1`. -/
def IsAlphaMDependent (X : ℕ → Ω → ℝ) (P : Measure Ω) (m : ℕ) : Prop :=
  rosenblattAlphaCoeff X P (m + 1) = 0

@[simp, grind =]
lemma isAlphaMDependent_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} {m : ℕ} :
    IsAlphaMDependent X P m ↔ rosenblattAlphaCoeff X P (m + 1) = 0 := Iff.rfl

private lemma measureReal_le_one_of_prob (P : Measure Ω) [IsProbabilityMeasure P] (s : Set Ω) :
    P.real s ≤ 1 := (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

private lemma abs_prob_inter_sub_mul_le_one (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω) : |P.real (A ∩ B) - P.real A * P.real B| ≤ 1 := by
  have hAB : 0 ≤ P.real (A ∩ B) := measureReal_nonneg
  have hAB1 : P.real (A ∩ B) ≤ 1 := measureReal_le_one_of_prob P (A ∩ B)
  have hA : 0 ≤ P.real A := measureReal_nonneg
  have hA1 : P.real A ≤ 1 := measureReal_le_one_of_prob P A
  have hB : 0 ≤ P.real B := measureReal_nonneg
  have hB1 : P.real B ≤ 1 := measureReal_le_one_of_prob P B
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg hA hB]

lemma rosenblattAlphaCoeff_bddAbove (X : ℕ → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (r : ℕ) :
    BddAbove {d : ℝ | ∃ (k : ℕ) (A B : Set Ω),
      MeasurableSet[pastSigmaAt X k] A ∧ MeasurableSet[futureSigmaAt X (k + r)] B ∧
        d = |P.real (A ∩ B) - P.real A * P.real B|} :=
  ⟨1, by rintro d ⟨_, A, B, _, _, rfl⟩; exact abs_prob_inter_sub_mul_le_one P A B⟩

lemma rosenblattAlphaCoeff_nonneg (X : ℕ → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (r : ℕ) : 0 ≤ rosenblattAlphaCoeff X P r :=
  le_csSup (rosenblattAlphaCoeff_bddAbove X P r)
    ⟨0, ∅, ∅, @MeasurableSet.empty _ (pastSigmaAt X 0),
      @MeasurableSet.empty _ (futureSigmaAt X (0 + r)), by simp⟩

lemma abs_measureReal_inter_sub_mul_le_rosenblattAlphaCoeff
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {k r : ℕ} {A B : Set Ω}
    (hA : MeasurableSet[pastSigmaAt X k] A) (hB : MeasurableSet[futureSigmaAt X (k + r)] B) :
    |P.real (A ∩ B) - P.real A * P.real B| ≤ rosenblattAlphaCoeff X P r :=
  le_csSup (rosenblattAlphaCoeff_bddAbove X P r) ⟨k, A, B, hA, hB, rfl⟩

lemma rosenblattAlphaCoeff_le_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ} {c : ℝ} :
    rosenblattAlphaCoeff X P r ≤ c ↔
      ∀ (k : ℕ) (A B : Set Ω),
        MeasurableSet[pastSigmaAt X k] A → MeasurableSet[futureSigmaAt X (k + r)] B →
          |P.real (A ∩ B) - P.real A * P.real B| ≤ c := by
  refine ⟨fun h k A B hA hB ↦ (abs_measureReal_inter_sub_mul_le_rosenblattAlphaCoeff hA hB).trans h,
    fun h ↦ csSup_le ⟨0, 0, ∅, ∅, @MeasurableSet.empty _ (pastSigmaAt X 0),
      @MeasurableSet.empty _ (futureSigmaAt X (0 + r)), by simp⟩ ?_⟩
  rintro d ⟨k, A, B, hA, hB, rfl⟩; exact h k A B hA hB

lemma rosenblattAlphaCoeff_antitone (X : ℕ → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] :
    Antitone (rosenblattAlphaCoeff X P) := fun _ _ hr ↦
  rosenblattAlphaCoeff_le_iff.mpr fun k _ _ hA hB ↦
    abs_measureReal_inter_sub_mul_le_rosenblattAlphaCoeff hA
      (futureSigmaAt_anti X (Nat.add_le_add_left hr k) _ hB)

/-- `IsAlphaMDependent X P m` is equivalent to independence of `pastSigmaAt X k` and
`futureSigmaAt X (k + m + 1)` for every `k : ℕ`. -/
theorem isAlphaMDependent_iff_forall_indep {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ n, Measurable (X n)) {m : ℕ} :
    IsAlphaMDependent X P m ↔ ∀ k, Indep (pastSigmaAt X k) (futureSigmaAt X (k + (m + 1))) P := by
  rw [isAlphaMDependent_iff]
  constructor
  · intro h0 k; rw [indep_iff_forall_indepSet]; intro A B hA hB
    rw [indepSet_iff_measure_inter_eq_mul (pastSigmaAt_le X hX k A hA)
      (futureSigmaAt_le X hX (k + (m + 1)) B hB) P]
    have hreal : P.real (A ∩ B) = P.real A * P.real B :=
      sub_eq_zero.mp (abs_nonpos_iff.mp
        (h0 ▸ abs_measureReal_inter_sub_mul_le_rosenblattAlphaCoeff hA hB))
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (A ∩ B)),
      ← ENNReal.ofReal_toReal (measure_ne_top P A),
      ← ENNReal.ofReal_toReal (measure_ne_top P B),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    simpa only [measureReal_def] using congrArg ENNReal.ofReal hreal
  · intro hind
    refine le_antisymm (rosenblattAlphaCoeff_le_iff.mpr fun k A B hA hB ↦ ?_)
      (rosenblattAlphaCoeff_nonneg X P (m + 1))
    have hmul : P (A ∩ B) = P A * P B :=
      ((hind k).indepSet_of_measurableSet hA hB).measure_inter_eq_mul
    simp [measureReal_def, hmul, ENNReal.toReal_mul]

/-- Every `m`-dependent process is Rosenblatt $\alpha$-mixing. -/
theorem IsAlphaMDependent.isAlphaMixing {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} (hm : IsAlphaMDependent X P m) : IsAlphaMixing X P :=
  tendsto_atTop_of_eventually_const (i₀ := m + 1) fun r hr ↦
    le_antisymm ((rosenblattAlphaCoeff_antitone X P hr).trans hm.le)
      (rosenblattAlphaCoeff_nonneg X P r)

/-- Any mutually independent sequence of measurable real random variables is `0`-dependent. -/
theorem isAlphaMDependent_zero_of_iIndepFun {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P) : IsAlphaMDependent X P 0 := by
  rw [isAlphaMDependent_iff_forall_indep hX]; intro k
  have hdisj : Disjoint (Iic k) (Ici (k + 1)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [mem_Iic, mem_Ici] at h1 h2; omega
  simpa only [pastSigmaAt_def, futureSigmaAt_def, mem_Iic, mem_Ici] using
    indep_iSup_of_disjoint (fun i ↦ (hX i).comap_le) hind.iIndep hdisj

end RosenblattMixing

/-! ### Davydov–Rio covariance bound and Doukhan–Louhichi weak dependence predicates -/

section DavydovRioAndWeakDep

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma memLp_two_of_abs_le_one {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hYm : Measurable Y) (hYb : ∀ ω, |Y ω| ≤ 1) : MemLp Y 2 P :=
  MemLp.of_bound hYm.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using hYb ω)

private lemma abs_covariance_nonneg_le_rosenblattAlphaCoeff {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) {k r : ℕ}
    {Y Z : Ω → ℝ} (hYm : Measurable[pastSigmaAt X k] Y)
    (hZm : Measurable[futureSigmaAt X (k + r)] Z)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZ1 : ∀ ω, Z ω ≤ 1) :
    |cov[Y, Z; P]| ≤ rosenblattAlphaCoeff X P r := by
  have hYm' : Measurable Y := hYm.mono (pastSigmaAt_le X hX k) le_rfl
  have hZm' : Measurable Z := hZm.mono (futureSigmaAt_le X hX (k + r)) le_rfl
  have hY2 : MemLp Y 2 P :=
    memLp_two_of_abs_le_one hYm' fun ω ↦ abs_le.mpr ⟨by linarith [hY0 ω], hY1 ω⟩
  have hZ2 : MemLp Z 2 P :=
    memLp_two_of_abs_le_one hZm' fun ω ↦ abs_le.mpr ⟨by linarith [hZ0 ω], hZ1 ω⟩
  let μI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hμI_prob : IsProbabilityMeasure μI := ⟨by simp [μI, Real.volume_Ioc]⟩
  have hEY : ∫ ω, Y ω ∂P = ∫ t, P.real {ω | t ≤ Y ω} ∂μI :=
    (hY2.integrable one_le_two).integral_eq_integral_Ioc_meas_le
      (Eventually.of_forall hY0) (Eventually.of_forall hY1)
  have hEZ : ∫ ω, Z ω ∂P = ∫ s, P.real {ω | s ≤ Z ω} ∂μI :=
    (hZ2.integrable one_le_two).integral_eq_integral_Ioc_meas_le
      (Eventually.of_forall hZ0) (Eventually.of_forall hZ1)
  let g : (ℝ × ℝ) → Ω → ℝ := fun p ω ↦
    (Ioc (0 : ℝ) (Y ω)).indicator (fun _ ↦ (1 : ℝ)) p.1 *
      (Ioc (0 : ℝ) (Z ω)).indicator (fun _ ↦ (1 : ℝ)) p.2
  have hg_meas : Measurable (Function.uncurry g) := by
    have mkInd : ∀ (W : Ω → ℝ), Measurable W → ∀ (π : ℝ × ℝ → ℝ), Measurable π →
        Measurable (fun q : (ℝ × ℝ) × Ω ↦
          (Ioc (0 : ℝ) (W q.2)).indicator (fun _ ↦ (1 : ℝ)) (π q.1)) := fun W hW π hπ ↦ by
      have hs : MeasurableSet {q : (ℝ × ℝ) × Ω | (0 : ℝ) < π q.1 ∧ π q.1 ≤ W q.2} :=
        (measurableSet_lt measurable_const (hπ.comp measurable_fst)).inter
          (measurableSet_le (hπ.comp measurable_fst) (hW.comp measurable_snd))
      have hfn : (fun q : (ℝ × ℝ) × Ω ↦ (Ioc (0 : ℝ) (W q.2)).indicator (fun _ ↦ (1 : ℝ)) (π q.1)) =
          {q : (ℝ × ℝ) × Ω | (0 : ℝ) < π q.1 ∧ π q.1 ≤ W q.2}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext q; simp [Set.indicator, Set.mem_Ioc]
      rw [hfn]; exact measurable_const.indicator hs
    exact (mkInd Y hYm' Prod.fst measurable_fst).mul (mkInd Z hZm' Prod.snd measurable_snd)
  have hg_int : Integrable (Function.uncurry g) ((μI.prod μI).prod P) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall fun q ↦ ?_)
    have h1 : |(Ioc (0 : ℝ) (Y q.2)).indicator (fun _ ↦ (1 : ℝ)) q.1.1| ≤ 1 := by
      by_cases h : q.1.1 ∈ Ioc (0 : ℝ) (Y q.2) <;> simp [h]
    have h2 : |(Ioc (0 : ℝ) (Z q.2)).indicator (fun _ ↦ (1 : ℝ)) q.1.2| ≤ 1 := by
      by_cases h : q.1.2 ∈ Ioc (0 : ℝ) (Z q.2) <;> simp [h]
    change |g q.1 q.2| ≤ 1; dsimp only [g]; rw [abs_mul]
    nlinarith [abs_nonneg ((Ioc (0 : ℝ) (Y q.2)).indicator (fun _ ↦ (1 : ℝ)) q.1.1),
      abs_nonneg ((Ioc (0 : ℝ) (Z q.2)).indicator (fun _ ↦ (1 : ℝ)) q.1.2)]
  have hlayer : ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      ∫ t, (Ioc (0 : ℝ) c).indicator (fun _ ↦ (1 : ℝ)) t ∂μI = c := fun c hc0 hc1 ↦ by
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Ioc_subset_Ioc_right hc1), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hc0]
  have hEYZ_eq : ∫ ω, Y ω * Z ω ∂P = ∫ p : ℝ × ℝ, ∫ ω, g p ω ∂P ∂(μI.prod μI) := by
    rw [integral_integral_swap hg_int]; congr 1; ext ω
    rw [integral_prod_mul (μ := μI) (ν := μI), hlayer _ (hY0 ω) (hY1 ω), hlayer _ (hZ0 ω) (hZ1 ω)]
  have hg_left : Integrable (fun p : ℝ × ℝ ↦ ∫ ω, g p ω ∂P) (μI.prod μI) :=
    hg_int.integral_prod_left
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ P.real {ω | p.1 ≤ Y ω} * P.real {ω | p.2 ≤ Z ω})
      (μI.prod μI) := by
    have hm : ∀ W : Ω → ℝ, Measurable (fun t : ℝ ↦ P.real {ω | t ≤ W ω}) := fun W ↦
      Measurable.ennreal_toReal
        (Antitone.measurable fun _ _ h ↦ measure_mono fun _ hω ↦ h.trans hω)
    refine Integrable.of_bound
      (((hm Y).comp measurable_fst).mul ((hm Z).comp measurable_snd)).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
    nlinarith [measureReal_le_one_of_prob P {ω | p.1 ≤ Y ω},
      measureReal_le_one_of_prob P {ω | p.2 ≤ Z ω},
      measureReal_nonneg (μ := P) (s := {ω | p.1 ≤ Y ω}),
      measureReal_nonneg (μ := P) (s := {ω | p.2 ≤ Z ω})]
  have hcov_eq : cov[Y, Z; P] =
      ∫ p : ℝ × ℝ,
        (∫ ω, g p ω ∂P - P.real {ω | p.1 ≤ Y ω} * P.real {ω | p.2 ≤ Z ω}) ∂(μI.prod μI) := by
    rw [covariance_eq_sub hY2 hZ2]
    change ∫ ω, Y ω * Z ω ∂P - (∫ ω, Y ω ∂P) * (∫ ω, Z ω ∂P) = _
    rw [hEYZ_eq, hEY, hEZ, ← integral_prod_mul, ← integral_sub hg_left hprod_int]
  have hae_pos : ∀ᵐ p : ℝ × ℝ ∂(μI.prod μI), 0 < p.1 ∧ 0 < p.2 := by
    have h1 : ∀ᵐ t ∂μI, 0 < t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using ht.1
    exact (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h1).and
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h1)
  rw [hcov_eq]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae
    (hg_left.sub hprod_int).abs (integrable_const _) ?_).trans_eq
    (by rw [integral_const, probReal_univ, one_smul]))
  filter_upwards [hae_pos] with p ⟨hp1, hp2⟩
  have hfun : (fun ω ↦ g p ω) =
      ({ω | p.1 ≤ Y ω} ∩ {ω | p.2 ≤ Z ω}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases hYω : p.1 ≤ Y ω <;> by_cases hZω : p.2 ≤ Z ω <;>
      simp [g, Set.indicator, Set.mem_Ioc, hp1, hp2, hYω, hZω]
  have hS : MeasurableSet ({ω | p.1 ≤ Y ω} ∩ {ω | p.2 ≤ Z ω}) :=
    (measurableSet_le measurable_const hYm').inter (measurableSet_le measurable_const hZm')
  change |∫ ω, g p ω ∂P - P.real {ω | p.1 ≤ Y ω} * P.real {ω | p.2 ≤ Z ω}| ≤ _
  rw [hfun, integral_indicator_const _ hS, smul_eq_mul, mul_one]
  exact abs_measureReal_inter_sub_mul_le_rosenblattAlphaCoeff
    (hYm measurableSet_Ici) (hZm measurableSet_Ici)

/-- **Davydov–Rio covariance inequality for bounded measurable observables.** If `Y` is
`pastSigmaAt X k`-measurable, `Z` is `futureSigmaAt X (k + r)`-measurable, and both are uniformly
bounded by `1`, then `|cov[Y, Z; P]| ≤ 4 * rosenblattAlphaCoeff X P r`. -/
theorem abs_covariance_le_four_mul_rosenblattAlphaCoeff {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) {k r : ℕ}
    {Y Z : Ω → ℝ}
    (hYm : Measurable[pastSigmaAt X k] Y) (hZm : Measurable[futureSigmaAt X (k + r)] Z)
    (hYb : ∀ ω, |Y ω| ≤ 1) (hZb : ∀ ω, |Z ω| ≤ 1) :
    |cov[Y, Z; P]| ≤ 4 * rosenblattAlphaCoeff X P r := by
  let Yp : Ω → ℝ := fun ω ↦ max (Y ω) 0; let Ym : Ω → ℝ := fun ω ↦ max (-Y ω) 0
  let Zp : Ω → ℝ := fun ω ↦ max (Z ω) 0; let Zm : Ω → ℝ := fun ω ↦ max (-Z ω) 0
  have hYpm : Measurable[pastSigmaAt X k] Yp := hYm.max measurable_const
  have hYmm : Measurable[pastSigmaAt X k] Ym := hYm.neg.max measurable_const
  have hZpm : Measurable[futureSigmaAt X (k + r)] Zp := hZm.max measurable_const
  have hZmm : Measurable[futureSigmaAt X (k + r)] Zm := hZm.neg.max measurable_const
  have hYp1 : ∀ ω, Yp ω ≤ 1 := fun ω ↦ max_le (abs_le.mp (hYb ω)).2 zero_le_one
  have hYm1 : ∀ ω, Ym ω ≤ 1 := fun ω ↦ max_le (by linarith [(abs_le.mp (hYb ω)).1]) zero_le_one
  have hZp1 : ∀ ω, Zp ω ≤ 1 := fun ω ↦ max_le (abs_le.mp (hZb ω)).2 zero_le_one
  have hZm1 : ∀ ω, Zm ω ≤ 1 := fun ω ↦ max_le (by linarith [(abs_le.mp (hZb ω)).1]) zero_le_one
  have mkLp : ∀ {W : Ω → ℝ}, Measurable W → (∀ ω, 0 ≤ W ω) → (∀ ω, W ω ≤ 1) → MemLp W 2 P :=
    fun hW h0 h1 ↦ memLp_two_of_abs_le_one hW fun ω ↦ abs_le.mpr ⟨by linarith [h0 ω], h1 ω⟩
  have hpn : ∀ u : ℝ, u = max u 0 - max (-u) 0 := fun u ↦ by
    rcases le_total u 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  rw [show Y = Yp - Ym from funext fun ω ↦ hpn (Y ω),
    show Z = Zp - Zm from funext fun ω ↦ hpn (Z ω),
    covariance_sub_sub
      (mkLp (hYpm.mono (pastSigmaAt_le X hX k) le_rfl) (fun _ ↦ le_max_right _ _) hYp1)
      (mkLp (hYmm.mono (pastSigmaAt_le X hX k) le_rfl) (fun _ ↦ le_max_right _ _) hYm1)
      (mkLp (hZpm.mono (futureSigmaAt_le X hX (k + r)) le_rfl) (fun _ ↦ le_max_right _ _) hZp1)
      (mkLp (hZmm.mono (futureSigmaAt_le X hX (k + r)) le_rfl) (fun _ ↦ le_max_right _ _) hZm1)]
  have h1 := abs_covariance_nonneg_le_rosenblattAlphaCoeff (P := P) hX hYpm hZpm
    (fun _ ↦ le_max_right _ _) hYp1 (fun _ ↦ le_max_right _ _) hZp1
  have h2 := abs_covariance_nonneg_le_rosenblattAlphaCoeff (P := P) hX hYpm hZmm
    (fun _ ↦ le_max_right _ _) hYp1 (fun _ ↦ le_max_right _ _) hZm1
  have h3 := abs_covariance_nonneg_le_rosenblattAlphaCoeff (P := P) hX hYmm hZpm
    (fun _ ↦ le_max_right _ _) hYm1 (fun _ ↦ le_max_right _ _) hZp1
  have h4 := abs_covariance_nonneg_le_rosenblattAlphaCoeff (P := P) hX hYmm hZmm
    (fun _ ↦ le_max_right _ _) hYm1 (fun _ ↦ le_max_right _ _) hZm1
  linarith [abs_add_le (cov[Yp, Zp; P] - cov[Yp, Zm; P] - cov[Ym, Zp; P]) cov[Ym, Zm; P],
    abs_sub (cov[Yp, Zp; P] - cov[Yp, Zm; P]) cov[Ym, Zp; P], abs_sub cov[Yp, Zp; P] cov[Yp, Zm; P]]

/-- Doukhan–Louhichi $\alpha$-mixing covariance bound with rate `α : ℕ → ℝ`. -/
def HasAlphaMixingBound (X : ℕ → Ω → ℝ) (P : Measure Ω) (α : ℕ → ℝ) : Prop :=
  ∀ r s t (I : Fin s → ℕ) (J : Fin t → ℕ), IsSeparatedIndexPair r I J →
    ∀ (f : (Fin s → ℝ) → ℝ) (g : (Fin t → ℝ) → ℝ),
      IsBoundedMeasurableUnit f → IsBoundedMeasurableUnit g →
        |cov[fun ω ↦ f (fun a ↦ X (I a) ω), fun ω ↦ g (fun b ↦ X (J b) ω); P]| ≤ 4 * α r

/-- Doukhan–Louhichi causal $\theta$-weak dependence bound with rate `θ : ℕ → ℝ`. -/
def HasThetaDepBound (X : ℕ → Ω → ℝ) (P : Measure Ω) (θ : ℕ → ℝ) : Prop :=
  ∀ r s t (I : Fin s → ℕ) (J : Fin t → ℕ), IsSeparatedIndexPair r I J →
    ∀ (f : (Fin s → ℝ) → ℝ) (g : (Fin t → ℝ) → ℝ) (Lg : ℝ),
      IsBoundedMeasurableUnit f → IsBoundedMeasurableUnit g → HasL1Lipschitz g Lg →
        |cov[fun ω ↦ f (fun a ↦ X (I a) ω), fun ω ↦ g (fun b ↦ X (J b) ω); P]| ≤
          θ r * ((t : ℝ) * Lg)

/-- Doukhan–Louhichi non-causal $\eta$-weak dependence bound with rate `η : ℕ → ℝ`. -/
def HasEtaDepBound (X : ℕ → Ω → ℝ) (P : Measure Ω) (η : ℕ → ℝ) : Prop :=
  ∀ r s t (I : Fin s → ℕ) (J : Fin t → ℕ), IsSeparatedIndexPair r I J →
    ∀ (f : (Fin s → ℝ) → ℝ) (g : (Fin t → ℝ) → ℝ) (Lf Lg : ℝ),
      IsBoundedMeasurableUnit f → IsBoundedMeasurableUnit g →
        HasL1Lipschitz f Lf → HasL1Lipschitz g Lg →
          |cov[fun ω ↦ f (fun a ↦ X (I a) ω), fun ω ↦ g (fun b ↦ X (J b) ω); P]| ≤
            η r * ((s : ℝ) * Lf + (t : ℝ) * Lg)

/-- Doukhan–Louhichi non-causal $\kappa$-weak dependence bound with rate `κ : ℕ → ℝ`. -/
def HasKappaDepBound (X : ℕ → Ω → ℝ) (P : Measure Ω) (κ : ℕ → ℝ) : Prop :=
  ∀ r s t (I : Fin s → ℕ) (J : Fin t → ℕ), IsSeparatedIndexPair r I J →
    ∀ (f : (Fin s → ℝ) → ℝ) (g : (Fin t → ℝ) → ℝ) (Lf Lg : ℝ),
      IsBoundedMeasurableUnit f → IsBoundedMeasurableUnit g →
        HasL1Lipschitz f Lf → HasL1Lipschitz g Lg →
          |cov[fun ω ↦ f (fun a ↦ X (I a) ω), fun ω ↦ g (fun b ↦ X (J b) ω); P]| ≤
            κ r * ((s : ℝ) * (t : ℝ) * Lf * Lg)

/-- Doukhan–Louhichi non-causal $\lambda$-weak dependence bound with rate `lam : ℕ → ℝ`. -/
def HasLambdaDepBound (X : ℕ → Ω → ℝ) (P : Measure Ω) (lam : ℕ → ℝ) : Prop :=
  ∀ r s t (I : Fin s → ℕ) (J : Fin t → ℕ), IsSeparatedIndexPair r I J →
    ∀ (f : (Fin s → ℝ) → ℝ) (g : (Fin t → ℝ) → ℝ) (Lf Lg : ℝ),
      IsBoundedMeasurableUnit f → IsBoundedMeasurableUnit g →
        HasL1Lipschitz f Lf → HasL1Lipschitz g Lg →
          |cov[fun ω ↦ f (fun a ↦ X (I a) ω), fun ω ↦ g (fun b ↦ X (J b) ω); P]| ≤
            lam r * ((s : ℝ) * Lf + (t : ℝ) * Lg + (s : ℝ) * (t : ℝ) * Lf * Lg)

/-- A process `X` is $\theta$-weakly dependent under `P` if `HasThetaDepBound X P θ` holds for
some sequence `θ` tending to `0`. -/
def IsThetaWeaklyDependent (X : ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 0) ∧ HasThetaDepBound X P θ

@[simp, grind =]
lemma isThetaWeaklyDependent_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} :
    IsThetaWeaklyDependent X P ↔
      ∃ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 0) ∧ HasThetaDepBound X P θ := Iff.rfl

/-- A process `X` is $\eta$-weakly dependent under `P` if `HasEtaDepBound X P η` holds for some
sequence `η` tending to `0`. -/
def IsEtaWeaklyDependent (X : ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ HasEtaDepBound X P η

@[simp, grind =]
lemma isEtaWeaklyDependent_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} :
    IsEtaWeaklyDependent X P ↔
      ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ HasEtaDepBound X P η := Iff.rfl

/-- A process `X` is $\kappa$-weakly dependent under `P` if `HasKappaDepBound X P κ` holds for
some sequence `κ` tending to `0`. -/
def IsKappaWeaklyDependent (X : ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ κ : ℕ → ℝ, Tendsto κ atTop (𝓝 0) ∧ HasKappaDepBound X P κ

@[simp, grind =]
lemma isKappaWeaklyDependent_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} :
    IsKappaWeaklyDependent X P ↔
      ∃ κ : ℕ → ℝ, Tendsto κ atTop (𝓝 0) ∧ HasKappaDepBound X P κ := Iff.rfl

/-- A process `X` is $\lambda$-weakly dependent under `P` if `HasLambdaDepBound X P lam` holds
for some sequence `lam` tending to `0`. -/
def IsLambdaWeaklyDependent (X : ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ lam : ℕ → ℝ, Tendsto lam atTop (𝓝 0) ∧ HasLambdaDepBound X P lam

@[simp, grind =]
lemma isLambdaWeaklyDependent_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} :
    IsLambdaWeaklyDependent X P ↔
      ∃ lam : ℕ → ℝ, Tendsto lam atTop (𝓝 0) ∧ HasLambdaDepBound X P lam := Iff.rfl

/-- The Rosenblatt $\alpha$-mixing coefficient satisfies the Doukhan–Louhichi
`HasAlphaMixingBound` inequality. -/
theorem hasAlphaMixingBound_rosenblattAlphaCoeff {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) :
    HasAlphaMixingBound X P (rosenblattAlphaCoeff X P) := by
  intro r s t I J hsep f g hf hg
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [show (fun ω ↦ f (fun a : Fin 0 ↦ X (I a) ω)) = fun _ ↦ f Fin.elim0 from
      funext fun _ ↦ congrArg f (funext fun a ↦ Fin.elim0 a), covariance_const_left, abs_zero]
    linarith [rosenblattAlphaCoeff_nonneg X P r]
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [show (fun ω ↦ g (fun b : Fin 0 ↦ X (J b) ω)) = fun _ ↦ g Fin.elim0 from
        funext fun _ ↦ congrArg g (funext fun b ↦ Fin.elim0 b), covariance_const_right, abs_zero]
      linarith [rosenblattAlphaCoeff_nonneg X P r]
    · let k : ℕ := I ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
      have hf_meas : Measurable[pastSigmaAt X k] (fun ω ↦ f (fun a ↦ X (I a) ω)) :=
        hf.1.comp (@Measurable.of_eval Ω (Fin s) (fun _ ↦ ℝ) (pastSigmaAt X k) _ _ fun a ↦
          (comap_measurable (X (I a))).mono
            (le_iSup₂_of_le (I a) (hsep.1 (Nat.le_sub_one_of_lt a.isLt)) le_rfl) le_rfl)
      have hg_meas : Measurable[futureSigmaAt X (k + r)] (fun ω ↦ g (fun b ↦ X (J b) ω)) :=
        hg.1.comp (@Measurable.of_eval Ω (Fin t) (fun _ ↦ ℝ) (futureSigmaAt X (k + r)) _ _ fun b ↦
          (comap_measurable (X (J b))).mono
            (le_iSup₂_of_le (J b) (hsep.2.2 ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ b) le_rfl) le_rfl)
      exact abs_covariance_le_four_mul_rosenblattAlphaCoeff hX hf_meas hg_meas
        (fun _ ↦ hf.2 _) (fun _ ↦ hg.2 _)

private lemma exists_approx_cylinder_future {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) (m : ℕ) {B : Set Ω}
    (hB : MeasurableSet[futureSigmaAt X m] B) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (t : ℕ) (E : Set (Fin t → ℝ)), MeasurableSet E ∧
      P (((fun ω (b : Fin t) ↦ X (m + b.val) ω) ⁻¹' E) ∆ B) < ε := by
  let C : Set (Set Ω) :=
    {S : Set Ω | ∃ (t : ℕ) (E : Set (Fin t → ℝ)), MeasurableSet E ∧
      S = (fun ω (b : Fin t) ↦ X (m + b.val) ω) ⁻¹' E}
  have hC_lift : ∀ {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {E : Set (Fin t₁ → ℝ)}, MeasurableSet E →
      ∃ E' : Set (Fin t₂ → ℝ), MeasurableSet E' ∧
        (fun ω (b : Fin t₁) ↦ X (m + b.val) ω) ⁻¹' E =
          (fun ω (b : Fin t₂) ↦ X (m + b.val) ω) ⁻¹' E' := by
    intro t₁ t₂ ht E hE
    exact ⟨(fun (u : Fin t₂ → ℝ) b ↦ u ⟨b.val, lt_of_lt_of_le b.isLt ht⟩) ⁻¹' E,
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _) hE, rfl⟩
  have hC_ring : IsSetRing C := by
    refine ⟨⟨0, ∅, MeasurableSet.empty, by simp⟩, ?_, ?_⟩
    · rintro _ _ ⟨t₁, E₁, hE₁, rfl⟩ ⟨t₂, E₂, hE₂, rfl⟩
      obtain ⟨E₁', hE₁', h1⟩ := hC_lift (le_max_left t₁ t₂) hE₁
      obtain ⟨E₂', hE₂', h2⟩ := hC_lift (le_max_right t₁ t₂) hE₂
      exact ⟨max t₁ t₂, E₁' ∪ E₂', hE₁'.union hE₂', by rw [h1, h2]; rfl⟩
    · rintro _ _ ⟨t₁, E₁, hE₁, rfl⟩ ⟨t₂, E₂, hE₂, rfl⟩
      obtain ⟨E₁', hE₁', h1⟩ := hC_lift (le_max_left t₁ t₂) hE₁
      obtain ⟨E₂', hE₂', h2⟩ := hC_lift (le_max_right t₁ t₂) hE₂
      exact ⟨max t₁ t₂, E₁' \ E₂', hE₁'.diff hE₂', by rw [h1, h2]; rfl⟩
  have hgen : futureSigmaAt X m = MeasurableSpace.generateFrom C := by
    refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro _ ⟨U, hU, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨j - m + 1, (fun u : Fin (j - m + 1) → ℝ ↦ u ⟨j - m, Nat.lt_succ_self _⟩) ⁻¹' U,
          measurable_pi_apply (⟨j - m, Nat.lt_succ_self _⟩ : Fin (j - m + 1)) hU,
          by ext ω; simp [Nat.add_sub_of_le hj]⟩
    · rintro _ ⟨t, E, hE, rfl⟩
      exact (@Measurable.of_eval Ω (Fin t) (fun _ ↦ ℝ) (futureSigmaAt X m) _ _ fun b ↦
        (comap_measurable (X (m + b.val))).mono
          (le_iSup₂_of_le (m + b.val) (Nat.le_add_right m b.val) le_rfl) le_rfl) hE
  let P' : @Measure Ω (futureSigmaAt X m) := P.trim (futureSigmaAt_le X hX m)
  have hP'_fin : @IsFiniteMeasure Ω (futureSigmaAt X m) P' :=
    ⟨by rw [trim_measurableSet_eq (futureSigmaAt_le X hX m)
          (@MeasurableSet.univ _ (futureSigmaAt X m))]
        exact measure_lt_top P Set.univ⟩
  have hcover : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ C ∧ P' (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.mpr ⟨0, Set.univ, MeasurableSet.univ, by simp⟩, by simp⟩
  obtain ⟨S, ⟨t, E, hE, rfl⟩, hlt⟩ :=
    @exists_measure_symmDiff_lt_of_generateFrom_isSetRing Ω (futureSigmaAt X m) P' hP'_fin C
      hC_ring hcover hgen B hB ε hε
  refine ⟨t, E, hE, ?_⟩
  have hS_meas : MeasurableSet[futureSigmaAt X m] ((fun ω (b : Fin t) ↦ X (m + b.val) ω) ⁻¹' E) :=
    hgen.symm ▸ MeasurableSpace.measurableSet_generateFrom ⟨t, E, hE, rfl⟩
  rwa [trim_measurableSet_eq (futureSigmaAt_le X hX m) (hS_meas.symmDiff hB)] at hlt

private lemma abs_measureReal_sub_le_symmDiff {P : Measure Ω} [IsProbabilityMeasure P]
    (S T : Set Ω) : |P.real S - P.real T| ≤ P.real (T ∆ S) := by
  classical
  have h1 : P.real S - P.real T ≤ P.real (T ∆ S) := by
    have hsub : S ⊆ T ∪ (T ∆ S) := fun ω hω ↦
      if h : ω ∈ T then Or.inl h else Or.inr (Or.inr ⟨hω, h⟩)
    linarith [(measureReal_mono (μ := P) hsub).trans (measureReal_union_le T (T ∆ S))]
  have h2 : P.real T - P.real S ≤ P.real (T ∆ S) := by
    have hsub : T ⊆ S ∪ (T ∆ S) := fun ω hω ↦
      if h : ω ∈ S then Or.inl h else Or.inr (Or.inl ⟨hω, h⟩)
    linarith [(measureReal_mono (μ := P) hsub).trans (measureReal_union_le S (T ∆ S))]
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- **Converse Rosenblatt mixing bound.** Any process satisfying `HasAlphaMixingBound X P α`
has Rosenblatt mixing coefficient bounded by `α r` at every lag `r`. -/
theorem rosenblattAlphaCoeff_le_of_hasAlphaMixingBound {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) {α : ℕ → ℝ}
    (hα : HasAlphaMixingBound X P α) (r : ℕ) :
    rosenblattAlphaCoeff X P r ≤ α r := by
  refine rosenblattAlphaCoeff_le_iff.mpr fun k A B hA hB ↦ ?_
  obtain ⟨E, hE, rfl⟩ := exists_cylinder_past k hA
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨t, F, hF, hsymm⟩ :=
    exists_approx_cylinder_future (P := P) hX (k + r) hB
      (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 2))
  let I : Fin (k + 1) → ℕ := fun a ↦ a.val
  let J : Fin t → ℕ := fun b ↦ k + r + b.val
  have hsep : IsSeparatedIndexPair r I J :=
    ⟨fun _ _ h ↦ h, fun _ _ h ↦ Nat.add_le_add_left h (k + r), fun a b ↦ by
      have ha : a.val ≤ k := Nat.le_of_lt_succ a.isLt; dsimp only [I, J]; omega⟩
  let A' : Set Ω := (fun ω (a : Fin (k + 1)) ↦ X (I a) ω) ⁻¹' E
  let B' : Set Ω := (fun ω (b : Fin t) ↦ X (J b) ω) ⁻¹' F
  let f : (Fin (k + 1) → ℝ) → ℝ := fun u ↦ 2 * E.indicator (fun _ ↦ (1 : ℝ)) u - 1
  let g : (Fin t → ℝ) → ℝ := fun v ↦ 2 * F.indicator (fun _ ↦ (1 : ℝ)) v - 1
  have hbound := hα r (k + 1) t I J hsep f g
    ⟨((measurable_const.indicator hE).const_mul 2).sub measurable_const,
      fun u ↦ by by_cases hu : u ∈ E <;> simp [f, hu]; norm_num⟩
    ⟨((measurable_const.indicator hF).const_mul 2).sub measurable_const,
      fun v ↦ by by_cases hv : v ∈ F <;> simp [g, hv]; norm_num⟩
  have hA'_meas : MeasurableSet A' := (Measurable.of_eval fun a ↦ hX (I a)) hE
  have hB'_meas : MeasurableSet B' := (Measurable.of_eval fun b ↦ hX (J b)) hF
  have h1A_mem : MemLp (A'.indicator (fun _ ↦ (1 : ℝ))) 2 P :=
    memLp_two_of_abs_le_one (measurable_const.indicator hA'_meas) fun ω ↦ by
      by_cases h : ω ∈ A' <;> simp [h]
  have h1B_mem : MemLp (B'.indicator (fun _ ↦ (1 : ℝ))) 2 P :=
    memLp_two_of_abs_le_one (measurable_const.indicator hB'_meas) fun ω ↦ by
      by_cases h : ω ∈ B' <;> simp [h]
  have hcov_ind : cov[fun ω ↦ f (fun a ↦ X (I a) ω), fun ω ↦ g (fun b ↦ X (J b) ω); P] =
      4 * (P.real (A' ∩ B') - P.real A' * P.real B') := by
    have hf_eq : (fun ω ↦ f (fun a ↦ X (I a) ω)) =
        fun ω ↦ 2 * A'.indicator (fun _ ↦ (1 : ℝ)) ω - 1 := funext fun ω ↦ by
      by_cases h : (fun a ↦ X (I a) ω) ∈ E <;> simp [f, A', h]
    have hg_eq : (fun ω ↦ g (fun b ↦ X (J b) ω)) =
        fun ω ↦ 2 * B'.indicator (fun _ ↦ (1 : ℝ)) ω - 1 := funext fun ω ↦ by
      by_cases h : (fun b ↦ X (J b) ω) ∈ F <;> simp [g, B', h]
    rw [hf_eq, hg_eq, covariance_sub_const_left ((h1A_mem.integrable one_le_two).const_mul 2),
      covariance_sub_const_right ((h1B_mem.integrable one_le_two).const_mul 2),
      covariance_const_mul_left, covariance_const_mul_right, covariance_eq_sub h1A_mem h1B_mem]
    have hmul : A'.indicator (fun _ ↦ (1 : ℝ)) * B'.indicator (fun _ ↦ (1 : ℝ)) =
        (A' ∩ B').indicator (fun _ ↦ (1 : ℝ)) :=
      funext fun ω ↦ by by_cases h1 : ω ∈ A' <;> by_cases h2 : ω ∈ B' <;> simp [h1, h2]
    change 2 * (2 * (∫ ω, (A'.indicator (fun _ ↦ (1 : ℝ)) *
      B'.indicator (fun _ ↦ (1 : ℝ))) ω ∂P -
      (∫ ω, A'.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) * (∫ ω, B'.indicator (fun _ ↦ (1 : ℝ)) ω ∂P))) = _
    rw [hmul, integral_indicator_const _ (hA'_meas.inter hB'_meas),
      integral_indicator_const _ hA'_meas, integral_indicator_const _ hB'_meas]
    simp only [smul_eq_mul, mul_one]; ring
  rw [hcov_ind, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hbound
  have hsymm_real : P.real (B' ∆ B) ≤ ε / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by linarith) hsymm.le
  have hdiff_B : |P.real B - P.real B'| ≤ ε / 2 :=
    (abs_measureReal_sub_le_symmDiff B B').trans hsymm_real
  have hdiff_AB : |P.real (A' ∩ B) - P.real (A' ∩ B')| ≤ ε / 2 := by
    refine (abs_measureReal_sub_le_symmDiff (A' ∩ B) (A' ∩ B')).trans
      ((measureReal_mono ?_).trans hsymm_real)
    rintro ω (⟨⟨_, h1⟩, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · exact Or.inl ⟨h1, fun hBω ↦ h2 ⟨‹_›, hBω⟩⟩
    · exact Or.inr ⟨h2, fun hB'ω ↦ h3 ⟨h1, hB'ω⟩⟩
  have hmul_le : |P.real A' * (P.real B - P.real B')| ≤ ε / 2 := by
    rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    nlinarith [measureReal_le_one_of_prob P A', abs_nonneg (P.real B - P.real B')]
  change |P.real (A' ∩ B) - P.real A' * P.real B| ≤ α r + ε
  rw [show P.real (A' ∩ B) - P.real A' * P.real B =
      (P.real (A' ∩ B') - P.real A' * P.real B') + (P.real (A' ∩ B) - P.real (A' ∩ B')) -
        P.real A' * (P.real B - P.real B') by ring]
  linarith [abs_sub ((P.real (A' ∩ B') - P.real A' * P.real B') +
    (P.real (A' ∩ B) - P.real (A' ∩ B'))) (P.real A' * (P.real B - P.real B')),
    abs_add_le (P.real (A' ∩ B') - P.real A' * P.real B') (P.real (A' ∩ B) - P.real (A' ∩ B'))]

/-- Equivalence between `IsAlphaMixing X P` and existence of a vanishing Doukhan–Louhichi
$\alpha$-mixing bound `HasAlphaMixingBound X P α`. -/
theorem isAlphaMixing_iff_exists_hasAlphaMixingBound {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) :
    IsAlphaMixing X P ↔ ∃ α : ℕ → ℝ, Tendsto α atTop (𝓝 0) ∧ HasAlphaMixingBound X P α :=
  ⟨fun h ↦ ⟨rosenblattAlphaCoeff X P, h, hasAlphaMixingBound_rosenblattAlphaCoeff hX⟩,
    fun ⟨_, hlim, hα⟩ ↦ squeeze_zero (rosenblattAlphaCoeff_nonneg X P)
      (rosenblattAlphaCoeff_le_of_hasAlphaMixingBound hX hα) hlim⟩

/-- Every $\eta$-weakly dependent process with nonnegative rate `η` is $\lambda$-weakly dependent
with the same rate. -/
theorem HasEtaDepBound.hasLambdaDepBound {X : ℕ → Ω → ℝ} {P : Measure Ω} {η : ℕ → ℝ}
    (hη : HasEtaDepBound X P η) (hη0 : ∀ r, 0 ≤ η r) : HasLambdaDepBound X P η :=
  fun r s t I J hsep f g Lf Lg hf hg hLf hLg ↦
    (hη r s t I J hsep f g Lf Lg hf hg hLf hLg).trans (mul_le_mul_of_nonneg_left
      (by linarith [mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) s)
        (Nat.cast_nonneg (α := ℝ) t)) hLf.1) hLg.1]) (hη0 r))

/-- Every $\kappa$-weakly dependent process with nonnegative rate `κ` is $\lambda$-weakly dependent
with the same rate. -/
theorem HasKappaDepBound.hasLambdaDepBound {X : ℕ → Ω → ℝ} {P : Measure Ω} {κ : ℕ → ℝ}
    (hκ : HasKappaDepBound X P κ) (hκ0 : ∀ r, 0 ≤ κ r) : HasLambdaDepBound X P κ :=
  fun r s t I J hsep f g Lf Lg hf hg hLf hLg ↦
    (hκ r s t I J hsep f g Lf Lg hf hg hLf hLg).trans (mul_le_mul_of_nonneg_left
      (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) hLf.1,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hLg.1]) (hκ0 r))

/-- Every `IsEtaWeaklyDependent` process is `IsLambdaWeaklyDependent`. -/
theorem IsEtaWeaklyDependent.isLambdaWeaklyDependent {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsEtaWeaklyDependent X P) : IsLambdaWeaklyDependent X P := by
  obtain ⟨η, hlim, hη⟩ := h
  refine ⟨fun r ↦ max (η r) 0,
    by simpa only [max_self] using hlim.max (tendsto_const_nhds (x := (0 : ℝ))), ?_⟩
  exact HasEtaDepBound.hasLambdaDepBound (fun r s t I J hsep f g Lf Lg hf hg hLf hLg ↦
    (hη r s t I J hsep f g Lf Lg hf hg hLf hLg).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg s) hLf.1) (mul_nonneg (Nat.cast_nonneg t) hLg.1))))
    (fun r ↦ le_max_right _ _)

/-- Every `IsKappaWeaklyDependent` process is `IsLambdaWeaklyDependent`. -/
theorem IsKappaWeaklyDependent.isLambdaWeaklyDependent {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsKappaWeaklyDependent X P) : IsLambdaWeaklyDependent X P := by
  obtain ⟨κ, hlim, hκ⟩ := h
  refine ⟨fun r ↦ max (κ r) 0,
    by simpa only [max_self] using hlim.max (tendsto_const_nhds (x := (0 : ℝ))), ?_⟩
  exact HasKappaDepBound.hasLambdaDepBound (fun r s t I J hsep f g Lf Lg hf hg hLf hLg ↦
    (hκ r s t I J hsep f g Lf Lg hf hg hLf hLg).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg t)) hLf.1) hLg.1)))
    (fun r ↦ le_max_right _ _)

/-- For a mutually independent sequence of measurable real random variables, the covariance of any
two bounded measurable functions of disjoint index tuples (gap `r ≥ 1`) vanishes. -/
theorem covariance_eq_zero_of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    {r s t : ℕ} (hr : 1 ≤ r) {I : Fin s → ℕ} {J : Fin t → ℕ} (hsep : IsSeparatedIndexPair r I J)
    {f : (Fin s → ℝ) → ℝ} {g : (Fin t → ℝ) → ℝ}
    (hf : IsBoundedMeasurableUnit f) (hg : IsBoundedMeasurableUnit g) :
    cov[fun ω ↦ f (fun a ↦ X (I a) ω), fun ω ↦ g (fun b ↦ X (J b) ω); P] = 0 := by
  have hm0 : IsAlphaMDependent X P 0 := isAlphaMDependent_zero_of_iIndepFun hX hind
  have hα0 : rosenblattAlphaCoeff X P r = 0 :=
    le_antisymm ((rosenblattAlphaCoeff_antitone X P hr).trans hm0.le)
      (rosenblattAlphaCoeff_nonneg X P r)
  have hbound := hasAlphaMixingBound_rosenblattAlphaCoeff (P := P) hX r s t I J hsep f g hf hg
  rw [hα0, mul_zero] at hbound
  exact abs_eq_zero.mp (le_antisymm hbound (abs_nonneg _))

/-- A mutually independent sequence of measurable real random variables satisfies
`HasAlphaMixingBound` with rate `fun r ↦ if r = 0 then 1 else 0`. -/
theorem hasAlphaMixingBound_of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P) :
    HasAlphaMixingBound X P (fun r ↦ if r = 0 then 1 else 0) := by
  intro r s t I J hsep f g hf hg
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [↓reduceIte, mul_one]
    have hbound := hasAlphaMixingBound_rosenblattAlphaCoeff (P := P) hX 0 s t I J hsep f g hf hg
    have hle1 : rosenblattAlphaCoeff X P 0 ≤ 1 :=
      rosenblattAlphaCoeff_le_iff.mpr fun _ A B _ _ ↦ abs_prob_inter_sub_mul_le_one P A B
    linarith
  · simp only [Nat.ne_of_gt hr, ↓reduceIte, mul_zero]
    rw [covariance_eq_zero_of_iIndepFun hX hind hr hsep hf hg, abs_zero]

end DavydovRioAndWeakDep

/-! ### Marginal CDF concentration assumption -/

section CdfConcentration

/-- **CDF Concentration Assumption.** A function `F : ℝ → ℝ` satisfies the `(B, b)`-concentration
bound if `0 < B`, `0 < b`, and `F (x + u) - F x ≤ B * u ^ b` for all `x ∈ ℝ` and `u > 0`. -/
def HasCdfConcentration (F : ℝ → ℝ) (B b : ℝ) : Prop :=
  0 < B ∧ 0 < b ∧ ∀ x u : ℝ, 0 < u → F (x + u) - F x ≤ B * u ^ b

@[simp, grind =]
lemma hasCdfConcentration_iff {F : ℝ → ℝ} {B b : ℝ} :
    HasCdfConcentration F B b ↔
      0 < B ∧ 0 < b ∧ ∀ x u : ℝ, 0 < u → F (x + u) - F x ≤ B * u ^ b := Iff.rfl

/-- Any cumulative distribution function satisfying `HasCdfConcentration F B b` is continuous on
`ℝ`. -/
theorem HasCdfConcentration.continuous {F : ℝ → ℝ} {B b : ℝ} [hF : IsCdf F]
    (hc : HasCdfConcentration F B b) : Continuous F := by
  rcases hc with ⟨hB, hb, hconc⟩
  rw [Metric.continuous_iff]; intro x ε hε
  have hεB : 0 < ε / (2 * B) := div_pos hε (by linarith)
  let δ : ℝ := (ε / (2 * B)) ^ (1 / b)
  refine ⟨δ, Real.rpow_pos_of_pos hεB _, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  rcases eq_or_ne x y with rfl | hxy
  · simpa using hε
  · have hstep : ∀ a c : ℝ, a < c → c - a < δ → |F c - F a| < ε := fun a c hac hca ↦ by
      have hpos : 0 < c - a := sub_pos.mpr hac
      rw [abs_of_nonneg (sub_nonneg.mpr (hF.monotone hac.le))]
      have h1 : F c - F a ≤ B * (c - a) ^ b := by simpa [add_sub_cancel] using hconc a (c - a) hpos
      have h3 : δ ^ b = ε / (2 * B) := by
        dsimp only [δ]; rw [← Real.rpow_mul hεB.le, one_div_mul_cancel hb.ne', Real.rpow_one]
      have h4 : B * (c - a) ^ b ≤ B * (ε / (2 * B)) :=
        h3 ▸ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le hca.le hb.le) hB.le
      have h5 : B * (ε / (2 * B)) = ε / 2 := by field_simp
      linarith
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact hstep x y hlt (by rwa [abs_of_pos (sub_pos.mpr hlt)] at hy)
    · rw [abs_sub_comm]
      exact hstep y x hgt (by rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hgt)] at hy)

/-- **Sharpness of the concentration exponent:** for any cumulative distribution function `F`,
`HasCdfConcentration F B b` implies `b ≤ 1`. -/
theorem HasCdfConcentration.le_one {F : ℝ → ℝ} {B b : ℝ} [hF : IsCdf F]
    (hc : HasCdfConcentration F B b) : b ≤ 1 := by
  rcases hc with ⟨hB, hb, hconc⟩
  by_contra hgt; push Not at hgt
  obtain ⟨a, ha⟩ := eventually_atBot.mp
    (hF.tendsto_atBot.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨c0, hc0⟩ := eventually_atTop.mp
    (hF.tendsto_atTop.eventually (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)))
  let c : ℝ := max c0 (a + 1)
  have hac : a < c := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hgap : 1 / 2 < F c - F a := by linarith [hc0 c (le_max_left _ _), ha a le_rfl]
  have hbound : ∀ n : ℕ, 0 < n → F c - F a ≤ B * (c - a) ^ b * (n : ℝ) ^ (1 - b) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let u : ℝ := (c - a) / n
    have htele : F c - F a = ∑ k ∈ Finset.range n, (F (a + (k + 1 : ℕ) * u) - F (a + k * u)) := by
      have h := Finset.sum_range_sub (fun k : ℕ ↦ F (a + (k : ℝ) * u)) n
      rw [Nat.cast_zero, zero_mul, add_zero, mul_div_cancel₀ _ hn_pos.ne', add_sub_cancel] at h
      simpa [Nat.cast_add, Nat.cast_one] using h.symm
    rw [htele]
    calc
      ∑ k ∈ Finset.range n, (F (a + (k + 1 : ℕ) * u) - F (a + k * u))
        ≤ ∑ _k ∈ Finset.range n, B * u ^ b := Finset.sum_le_sum fun k _ ↦ by
          rw [show a + ((k + 1 : ℕ) : ℝ) * u = (a + (k : ℝ) * u) + u by push_cast; ring]
          exact hconc (a + (k : ℝ) * u) u (div_pos (sub_pos.mpr hac) hn_pos)
      _ = B * (c - a) ^ b * (n : ℝ) ^ (1 - b) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [u]
          rw [Real.div_rpow (sub_nonneg.mpr hac.le) hn_pos.le, Real.rpow_sub hn_pos, Real.rpow_one]
          ring
  have hlim : Tendsto (fun n : ℕ ↦ B * (c - a) ^ b * (n : ℝ) ^ (1 - b)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - b)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < b - 1)).comp tendsto_natCast_atTop_atTop).congr
        fun n ↦ by simp only [Function.comp_apply]; congr 1; ring
    simpa using hpow.const_mul (B * (c - a) ^ b)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  linarith [hbound (max N 1) (lt_of_lt_of_le Nat.one_pos (le_max_right _ _)),
    hN (max N 1) (le_max_left _ _)]

/-- If a real probability measure `μ` is given by `volume.withDensity (ENNReal.ofReal ∘ p)` with a
density `p` bounded above by `B > 0`, then `cdf μ` satisfies `HasCdfConcentration` with constants
`(B, 1)`. -/
theorem hasCdfConcentration_of_bounded_density {p : ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hp_le : ∀ x, p x ≤ B)
    [IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (p x)))] :
    HasCdfConcentration (cdf (volume.withDensity (fun x ↦ ENNReal.ofReal (p x)))) B 1 := by
  refine ⟨hB, zero_lt_one, fun x u hu ↦ ?_⟩
  rw [Real.rpow_one, cdf_eq_real, cdf_eq_real]
  have hdisj : Disjoint (Iic x) (Ioc x (x + u)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [mem_Iic, mem_Ioc] at h1 h2; linarith
  rw [(Iic_union_Ioc_eq_Iic (by linarith)).symm, measureReal_union hdisj measurableSet_Ioc,
    add_sub_cancel_left]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hB.le hu.le) ?_
  rw [withDensity_apply _ measurableSet_Ioc]
  exact (lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (hp_le t)).trans_eq
    (by rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_mul hB.le])

end CdfConcentration

/-! ### Lipschitz smoothing of lower-threshold indicators and covariance transfer -/

section IndicatorSmoothing

/-- The piecewise-linear `1 / u`-Lipschitz smoothing of `1_{x ≤ v}`: equal to `1` on `(-∞, v]`,
linearly decreasing from `1` to `0` on `[v, v + u]`, and equal to `0` on `[v + u, ∞)`. -/
def smoothThresholdFun (v u : ℝ) (x : ℝ) : ℝ := max 0 (min 1 ((v + u - x) / u))

lemma smoothThresholdFun_def (v u x : ℝ) :
    smoothThresholdFun v u x = max 0 (min 1 ((v + u - x) / u)) := rfl

lemma smoothThresholdFun_mem_Icc (v u x : ℝ) : smoothThresholdFun v u x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma smoothThresholdFun_of_le {v u x : ℝ} (hu : 0 < u) (hx : x ≤ v) :
    smoothThresholdFun v u x = 1 := by
  have h1 : 1 ≤ (v + u - x) / u := (le_div_iff₀ hu).mpr (by linarith)
  simp [smoothThresholdFun, min_eq_left h1]

lemma smoothThresholdFun_of_ge {v u x : ℝ} (hu : 0 < u) (hx : v + u ≤ x) :
    smoothThresholdFun v u x = 0 := by
  have h0 : (v + u - x) / u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hu.le
  rw [smoothThresholdFun, min_eq_right (h0.trans zero_le_one), max_eq_left h0]

lemma indicator_Iic_le_smoothThresholdFun {v u : ℝ} (hu : 0 < u) (x : ℝ) :
    (Iic v).indicator (fun _ ↦ (1 : ℝ)) x ≤ smoothThresholdFun v u x := by
  by_cases hx : x ≤ v
  · rw [Set.indicator_of_mem hx, smoothThresholdFun_of_le hu hx]
  · rw [Set.indicator_of_notMem hx]; exact (smoothThresholdFun_mem_Icc v u x).1

lemma smoothThresholdFun_le_indicator_Iic_add {v u : ℝ} (hu : 0 < u) (x : ℝ) :
    smoothThresholdFun v u x ≤ (Iic (v + u)).indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ≤ v + u
  · rw [Set.indicator_of_mem hx]; exact (smoothThresholdFun_mem_Icc v u x).2
  · rw [Set.indicator_of_notMem hx, smoothThresholdFun_of_ge hu (le_of_not_ge hx)]

lemma smoothThresholdFun_sub_indicator_le {v u : ℝ} (hu : 0 < u) (x : ℝ) :
    smoothThresholdFun v u x - (Iic v).indicator (fun _ ↦ (1 : ℝ)) x ≤
      (Ioc v (v + u)).indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases h1 : x ≤ v
  · rw [Set.indicator_of_mem h1, smoothThresholdFun_of_le hu h1, sub_self]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  · push Not at h1
    by_cases h2 : x ≤ v + u
    · have hmem : x ∈ Ioc v (v + u) := ⟨h1, h2⟩
      rw [Set.indicator_of_notMem (not_le.mpr h1), sub_zero, Set.indicator_of_mem hmem]
      exact (smoothThresholdFun_mem_Icc v u x).2
    · push Not at h2
      rw [Set.indicator_of_notMem (not_le.mpr h1), smoothThresholdFun_of_ge hu h2.le, sub_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

lemma continuous_smoothThresholdFun (v u : ℝ) : Continuous (smoothThresholdFun v u) :=
  continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const u))

lemma abs_smoothThresholdFun_sub_le {v u : ℝ} (hu : 0 < u) (x y : ℝ) :
    |smoothThresholdFun v u x - smoothThresholdFun v u y| ≤ (1 / u) * |x - y| := by
  have hclamp : ∀ a b : ℝ, |max (0 : ℝ) (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := fun a b ↦ by
    have hmax : |max (0 : ℝ) (min 1 a) - max 0 (min 1 b)| ≤ |min 1 a - min 1 b| := by
      simpa [max_comm] using abs_max_sub_max_le_abs (min (1 : ℝ) a) (min 1 b) 0
    have hmin : |min (1 : ℝ) a - min 1 b| ≤ |a - b| := by
      rw [abs_le]
      rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
      · rw [min_eq_left ha, min_eq_left hb, sub_self]; constructor <;> linarith [abs_nonneg (a - b)]
      · rw [min_eq_left ha, min_eq_right hb]
        constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
      · rw [min_eq_right ha, min_eq_left hb]
        constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
      · rw [min_eq_right ha, min_eq_right hb]; exact abs_le.mp le_rfl
    exact hmax.trans hmin
  refine (hclamp _ _).trans ?_
  rw [show (v + u - x) / u - (v + u - y) / u = -(x - y) / u by ring,
    abs_div, abs_neg, abs_of_pos hu, one_div, inv_mul_eq_div]

/-- The smooth block-maximum indicator `x ↦ ∏ i : Fin s, smoothThresholdFun v u (x i)`,
approximating `1_{∀ i, x i ≤ v}` with dimension-free $\ell^1$-Lipschitz constant `1 / u`. -/
def smoothBlockMaxFun (v u : ℝ) {s : ℕ} (x : Fin s → ℝ) : ℝ :=
  ∏ i : Fin s, smoothThresholdFun v u (x i)

lemma smoothBlockMaxFun_def (v u : ℝ) {s : ℕ} (x : Fin s → ℝ) :
    smoothBlockMaxFun v u x = ∏ i : Fin s, smoothThresholdFun v u (x i) := rfl

lemma smoothBlockMaxFun_mem_Icc (v u : ℝ) {s : ℕ} (x : Fin s → ℝ) :
    smoothBlockMaxFun v u x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i _ ↦ (smoothThresholdFun_mem_Icc v u (x i)).1,
    Finset.prod_le_one₀ (fun i _ ↦ (smoothThresholdFun_mem_Icc v u (x i)).1)
      (fun i _ ↦ (smoothThresholdFun_mem_Icc v u (x i)).2)⟩

lemma isBoundedMeasurableUnit_smoothBlockMaxFun (v u : ℝ) (s : ℕ) :
    IsBoundedMeasurableUnit (smoothBlockMaxFun v u (s := s)) :=
  ⟨Finset.measurable_prod _ fun i _ ↦
      (continuous_smoothThresholdFun v u).measurable.comp (measurable_pi_apply i),
    fun x ↦ abs_le.mpr ⟨by linarith [(smoothBlockMaxFun_mem_Icc v u x).1],
      (smoothBlockMaxFun_mem_Icc v u x).2⟩⟩

private lemma abs_finset_prod_sub_prod_le {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (ha0 : ∀ i ∈ S, 0 ≤ a i) (ha1 : ∀ i ∈ S, a i ≤ 1)
    (hb0 : ∀ i ∈ S, 0 ≤ b i) (hb1 : ∀ i ∈ S, b i ≤ 1) :
    |∏ i ∈ S, a i - ∏ i ∈ S, b i| ≤ ∑ i ∈ S, |a i - b i| := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
      show a i * ∏ j ∈ S, a j - b i * ∏ j ∈ S, b j =
        (a i - b i) * ∏ j ∈ S, a j + b i * (∏ j ∈ S, a j - ∏ j ∈ S, b j) by ring]
    have ha_p0 : 0 ≤ ∏ j ∈ S, a j :=
      Finset.prod_nonneg fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj)
    have ha_p1 : ∏ j ∈ S, a j ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ ha1 j (Finset.mem_insert_of_mem hj))
    have hb_i0 : 0 ≤ b i := hb0 i (Finset.mem_insert_self i S)
    have hb_i1 : b i ≤ 1 := hb1 i (Finset.mem_insert_self i S)
    have hih := ih (fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ ha1 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hb0 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hb1 j (Finset.mem_insert_of_mem hj))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha_p0, abs_of_nonneg hb_i0]
    nlinarith [abs_nonneg (a i - b i), abs_nonneg (∏ j ∈ S, a j - ∏ j ∈ S, b j)]

/-- **Dimension-free Lipschitz bound:** for any `u > 0` and `s : ℕ`, `smoothBlockMaxFun v u` is
`(1 / u)`-Lipschitz with respect to `l1Dist` on `Fin s → ℝ`, independently of `s`. -/
theorem hasL1Lipschitz_smoothBlockMaxFun {v u : ℝ} (hu : 0 < u) (s : ℕ) :
    HasL1Lipschitz (smoothBlockMaxFun v u (s := s)) (1 / u) := by
  refine ⟨by positivity, fun x y ↦ ?_⟩
  calc
    |smoothBlockMaxFun v u x - smoothBlockMaxFun v u y|
      ≤ ∑ i : Fin s, |smoothThresholdFun v u (x i) - smoothThresholdFun v u (y i)| :=
        abs_finset_prod_sub_prod_le Finset.univ _ _
          (fun i _ ↦ (smoothThresholdFun_mem_Icc v u (x i)).1)
          (fun i _ ↦ (smoothThresholdFun_mem_Icc v u (x i)).2)
          (fun i _ ↦ (smoothThresholdFun_mem_Icc v u (y i)).1)
          (fun i _ ↦ (smoothThresholdFun_mem_Icc v u (y i)).2)
    _ ≤ ∑ i : Fin s, (1 / u) * |x i - y i| :=
        Finset.sum_le_sum fun i _ ↦ abs_smoothThresholdFun_sub_le hu (x i) (y i)
    _ = (1 / u) * l1Dist x y := by rw [← Finset.mul_sum, l1Dist_def]

lemma abs_smoothBlockMaxFun_sub_indicator_le {v u : ℝ} (hu : 0 < u) {s : ℕ} (x : Fin s → ℝ) :
    |smoothBlockMaxFun v u x - ({y : Fin s → ℝ | ∀ i, y i ≤ v}).indicator (fun _ ↦ (1 : ℝ)) x| ≤
      ∑ i : Fin s, (Ioc v (v + u)).indicator (fun _ ↦ (1 : ℝ)) (x i) := by
  have hind_prod : ({y : Fin s → ℝ | ∀ i, y i ≤ v}).indicator (fun _ ↦ (1 : ℝ)) x =
      ∏ i : Fin s, (Iic v).indicator (fun _ ↦ (1 : ℝ)) (x i) := by
    by_cases hx : ∀ i, x i ≤ v
    · have hmem : x ∈ {y : Fin s → ℝ | ∀ i, y i ≤ v} := hx
      rw [Set.indicator_of_mem hmem]
      exact (Finset.prod_eq_one fun i _ ↦
        Set.indicator_of_mem (s := Iic v) (hx i) (fun _ ↦ (1 : ℝ))).symm
    · have hnot : x ∉ {y : Fin s → ℝ | ∀ i, y i ≤ v} := hx
      rw [Set.indicator_of_notMem hnot]
      push Not at hx; obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (Set.indicator_of_notMem (s := Iic v) (not_le.mpr hi) (fun _ ↦ (1 : ℝ)))).symm
  rw [hind_prod]
  calc
    |∏ i : Fin s, smoothThresholdFun v u (x i) -
        ∏ i : Fin s, (Iic v).indicator (fun _ ↦ (1 : ℝ)) (x i)|
      ≤ ∑ i : Fin s, |smoothThresholdFun v u (x i) - (Iic v).indicator (fun _ ↦ (1 : ℝ)) (x i)| :=
        abs_finset_prod_sub_prod_le Finset.univ _ _
          (fun i _ ↦ (smoothThresholdFun_mem_Icc v u (x i)).1)
          (fun i _ ↦ (smoothThresholdFun_mem_Icc v u (x i)).2)
          (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (fun i _ ↦ by by_cases h : x i ≤ v <;> simp [h])
    _ ≤ ∑ i : Fin s, (Ioc v (v + u)).indicator (fun _ ↦ (1 : ℝ)) (x i) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [abs_of_nonneg (sub_nonneg.mpr (indicator_Iic_le_smoothThresholdFun hu (x i)))]
          exact smoothThresholdFun_sub_indicator_le hu (x i)

/-- **$L^1$ indicator approximation error:** if every coordinate `X (I i)` has marginal CDF `F`
under `P`, then for any `u > 0`,
`∫ ω, |smoothBlockMaxFun v u (X_I ω) - 1_{∀ i, X (I i) ω ≤ v}| ∂P ≤ s * (F (v + u) - F v)`. -/
theorem integral_abs_smoothBlockMaxFun_sub_indicator_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    {F : ℝ → ℝ} (hF : ∀ n x, P.real {ω | X n ω ≤ x} = F x)
    {s : ℕ} (I : Fin s → ℕ) {v u : ℝ} (hu : 0 < u) :
    ∫ ω, |smoothBlockMaxFun v u (fun i ↦ X (I i) ω) -
        ({ω | ∀ i, X (I i) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)) ω| ∂P ≤
      (s : ℝ) * (F (v + u) - F v) := by
  have hmeas_sm : Measurable (fun ω ↦ smoothBlockMaxFun v u (fun i ↦ X (I i) ω)) :=
    (isBoundedMeasurableUnit_smoothBlockMaxFun v u s).1.comp (Measurable.of_eval fun i ↦ hX (I i))
  have hset_meas : MeasurableSet {ω | ∀ i : Fin s, X (I i) ω ≤ v} := by
    rw [show {ω | ∀ i : Fin s, X (I i) ω ≤ v} = ⋂ i : Fin s, {ω | X (I i) ω ≤ v} by ext; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (hX (I i)) measurable_const
  have hint_lhs : Integrable (fun ω ↦ |smoothBlockMaxFun v u (fun i ↦ X (I i) ω) -
      ({ω | ∀ i, X (I i) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)) ω|) P := by
    refine Integrable.of_bound
      (continuous_abs.measurable.comp
        (hmeas_sm.sub (measurable_const.indicator hset_meas))).aestronglyMeasurable 2
      (Eventually.of_forall fun ω ↦ ?_)
    have h1 := (isBoundedMeasurableUnit_smoothBlockMaxFun v u s).2 (fun i ↦ X (I i) ω)
    have h2 : |({ω | ∀ i, X (I i) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
      by_cases h : ∀ i, X (I i) ω ≤ v <;> simp [h]
    rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith)
  have hint_term : ∀ i : Fin s,
      Integrable (fun ω ↦ (Ioc v (v + u)).indicator (fun _ ↦ (1 : ℝ)) (X (I i) ω)) P := fun i ↦
    Integrable.of_bound
      ((measurable_const.indicator measurableSet_Ioc).comp (hX (I i))).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; by_cases h : X (I i) ω ∈ Ioc v (v + u) <;> simp [h])
  refine (integral_mono hint_lhs (integrable_finsetSum Finset.univ fun i _ ↦ hint_term i)
    fun ω ↦ ?_).trans_eq ?_
  · have h := abs_smoothBlockMaxFun_sub_indicator_le (v := v) hu (fun i ↦ X (I i) ω)
    have hind_eq : ({y : Fin s → ℝ | ∀ i, y i ≤ v}).indicator (fun _ ↦ (1 : ℝ))
        (fun i ↦ X (I i) ω) = ({ω | ∀ i, X (I i) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)) ω := by
      by_cases hω : ∀ i, X (I i) ω ≤ v <;> simp [hω]
    rwa [hind_eq] at h
  · rw [integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
    trans ∑ _i : Fin s, (F (v + u) - F v)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hset_eq : (fun ω ↦ (Ioc v (v + u)).indicator (fun _ ↦ (1 : ℝ)) (X (I i) ω)) =
          (X (I i) ⁻¹' Ioc v (v + u)).indicator (fun _ ↦ (1 : ℝ)) :=
        funext fun ω ↦ by by_cases h : X (I i) ω ∈ Ioc v (v + u) <;> simp [h]
      rw [hset_eq, integral_indicator_const _ (hX (I i) measurableSet_Ioc), smul_eq_mul, mul_one]
      have hsplit : {ω | X (I i) ω ≤ v + u} =
          {ω | X (I i) ω ≤ v} ∪ (X (I i) ⁻¹' Ioc v (v + u)) := by
        ext ω; simp only [mem_ofPred_eq, mem_union, mem_preimage, mem_Ioc]
        exact ⟨fun h ↦ if hv : X (I i) ω ≤ v then Or.inl hv else Or.inr ⟨lt_of_not_ge hv, h⟩,
          fun h ↦ by rcases h with h | ⟨_, h⟩ <;> linarith⟩
      have hdisj : Disjoint {ω | X (I i) ω ≤ v} (X (I i) ⁻¹' Ioc v (v + u)) :=
        Set.disjoint_left.mpr fun ω h1 h2 ↦ by
          simp only [mem_ofPred_eq, mem_preimage, mem_Ioc] at h1 h2; linarith
      have hadd := measureReal_union (μ := P) hdisj (hX (I i) measurableSet_Ioc)
      rw [← hsplit, hF (I i) (v + u), hF (I i) v] at hadd; linarith
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma abs_covariance_le_integral_abs_of_mem_Icc_left {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y Z : Ω → ℝ} (hYm : Measurable Y) (hZm : Measurable Z)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZ1 : ∀ ω, Z ω ≤ 1) :
    |cov[Y, Z; P]| ≤ ∫ ω, Z ω ∂P := by
  have hY2 := memLp_two_of_abs_le_one (P := P) hYm fun ω ↦ abs_le.mpr ⟨by linarith [hY0 ω], hY1 ω⟩
  have hZ2 := memLp_two_of_abs_le_one (P := P) hZm fun ω ↦ abs_le.mpr ⟨by linarith [hZ0 ω], hZ1 ω⟩
  have hEY0 : 0 ≤ ∫ ω, Y ω ∂P := integral_nonneg hY0
  have hEZ0 : 0 ≤ ∫ ω, Z ω ∂P := integral_nonneg hZ0
  have hEY1 : ∫ ω, Y ω ∂P ≤ 1 :=
    (integral_mono (hY2.integrable one_le_two) (integrable_const _) hY1).trans (by simp)
  rw [covariance_eq_sub hY2 hZ2]
  change |∫ ω, Y ω * Z ω ∂P - (∫ ω, Y ω ∂P) * (∫ ω, Z ω ∂P)| ≤ ∫ ω, Z ω ∂P
  have hYZ_nn : 0 ≤ ∫ ω, Y ω * Z ω ∂P := integral_nonneg fun ω ↦ mul_nonneg (hY0 ω) (hZ0 ω)
  have hYZ_le : ∫ ω, Y ω * Z ω ∂P ≤ ∫ ω, Z ω ∂P :=
    integral_mono (hY2.integrable_mul hZ2) (hZ2.integrable one_le_two) fun ω ↦ by
      nlinarith [hY1 ω, hZ0 ω]
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg hEY0 hEZ0]

private lemma abs_covariance_smooth_step {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    {F : ℝ → ℝ} (hF : ∀ n x, P.real {ω | X n ω ≤ x} = F x)
    {Y : Ω → ℝ} (hYm : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1)
    {t : ℕ} (J : Fin t → ℕ) (v : ℝ) {u : ℝ} (hu : 0 < u) :
    |cov[Y, ({ω | ∀ b, X (J b) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)); P]| ≤
      |cov[Y, fun ω ↦ smoothBlockMaxFun v u (fun b ↦ X (J b) ω); P]| +
        (t : ℝ) * (F (v + u) - F v) := by
  let Z : Ω → ℝ := ({ω | ∀ b, X (J b) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ))
  let Zs : Ω → ℝ := fun ω ↦ smoothBlockMaxFun v u (fun b ↦ X (J b) ω)
  have hSJ : MeasurableSet {ω | ∀ b : Fin t, X (J b) ω ≤ v} := by
    rw [show {ω | ∀ b : Fin t, X (J b) ω ≤ v} = ⋂ b : Fin t, {ω | X (J b) ω ≤ v} by ext; simp]
    exact MeasurableSet.iInter fun b ↦ measurableSet_le (hX (J b)) measurable_const
  have hZm : Measurable Z := measurable_const.indicator hSJ
  have hZsm : Measurable Zs :=
    (isBoundedMeasurableUnit_smoothBlockMaxFun v u t).1.comp (Measurable.of_eval fun b ↦ hX (J b))
  have hY2 := memLp_two_of_abs_le_one (P := P) hYm fun ω ↦ abs_le.mpr ⟨by linarith [hY0 ω], hY1 ω⟩
  have hZ2 := memLp_two_of_abs_le_one (P := P) hZm fun ω ↦ by
    by_cases h : ∀ b, X (J b) ω ≤ v <;> simp [Z, h]
  have hZs2 := memLp_two_of_abs_le_one (P := P) hZsm fun ω ↦
    (isBoundedMeasurableUnit_smoothBlockMaxFun v u t).2 _
  have hcov_split : cov[Y, Z; P] = cov[Y, Zs; P] - cov[Y, Zs - Z; P] := by
    conv_lhs => rw [show Z = Zs - (Zs - Z) from funext fun _ ↦ by simp]
    exact covariance_sub_right hY2 hZs2 (hZs2.sub hZ2)
  have hdiff0 : ∀ ω, 0 ≤ (Zs - Z) ω := fun ω ↦ sub_nonneg.mpr <| by
    by_cases h : ∀ b, X (J b) ω ≤ v
    · simp only [Z, Set.indicator_of_mem (show ω ∈ {ω | ∀ b, X (J b) ω ≤ v} from h),
        Zs, smoothBlockMaxFun]
      rw [Finset.prod_eq_one fun b _ ↦ smoothThresholdFun_of_le hu (h b)]
    · simp only [Z, Set.indicator_of_notMem (show ω ∉ {ω | ∀ b, X (J b) ω ≤ v} from h)]
      exact (smoothBlockMaxFun_mem_Icc v u _).1
  have hdiff1 : ∀ ω, (Zs - Z) ω ≤ 1 := fun ω ↦ by
    change Zs ω - Z ω ≤ 1
    linarith [(smoothBlockMaxFun_mem_Icc v u (fun b ↦ X (J b) ω)).2,
      Set.indicator_nonneg (s := {ω | ∀ b, X (J b) ω ≤ v})
        (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) ω]
  have hdiff_bound : |cov[Y, Zs - Z; P]| ≤ (t : ℝ) * (F (v + u) - F v) := by
    have h1 := abs_covariance_le_integral_abs_of_mem_Icc_left (P := P) hYm (hZsm.sub hZm) hY0 hY1
      hdiff0 hdiff1
    have h2 : ∫ ω, (Zs - Z) ω ∂P = ∫ ω, |Zs ω - Z ω| ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ (abs_of_nonneg (hdiff0 ω)).symm)
    exact h1.trans (h2 ▸ integral_abs_smoothBlockMaxFun_sub_indicator_le hX hF J hu)
  rw [hcov_split]; exact (abs_sub _ _).trans (add_le_add_right hdiff_bound _)

private lemma abs_covariance_indicator_le_of_smooth_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    {F : ℝ → ℝ} {B b : ℝ} (hF : ∀ n x, P.real {ω | X n ω ≤ x} = F x)
    (hconc : HasCdfConcentration F B b)
    {s t : ℕ} (I : Fin s → ℕ) (J : Fin t → ℕ) (v : ℝ) {u C : ℝ} (hu : 0 < u)
    (hcov : |cov[fun ω ↦ smoothBlockMaxFun v u (fun a ↦ X (I a) ω),
      fun ω ↦ smoothBlockMaxFun v u (fun b ↦ X (J b) ω); P]| ≤ C) :
    |cov[({ω | ∀ a, X (I a) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)),
        ({ω | ∀ b, X (J b) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)); P]| ≤
      ((s : ℝ) + (t : ℝ)) * B * u ^ b + C := by
  have hSI : MeasurableSet {ω | ∀ a : Fin s, X (I a) ω ≤ v} := by
    rw [show {ω | ∀ a : Fin s, X (I a) ω ≤ v} = ⋂ a : Fin s, {ω | X (I a) ω ≤ v} by ext; simp]
    exact MeasurableSet.iInter fun a ↦ measurableSet_le (hX (I a)) measurable_const
  have h1 := abs_covariance_smooth_step hX hF (measurable_const.indicator hSI)
    (fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    (fun ω ↦ by by_cases h : ∀ a, X (I a) ω ≤ v <;> simp [h]) J v hu
  have hZsm : Measurable (fun ω ↦ smoothBlockMaxFun v u (fun b ↦ X (J b) ω)) :=
    (isBoundedMeasurableUnit_smoothBlockMaxFun v u t).1.comp (Measurable.of_eval fun b ↦ hX (J b))
  have h2 := abs_covariance_smooth_step hX hF hZsm
    (fun ω ↦ (smoothBlockMaxFun_mem_Icc v u _).1) (fun ω ↦ (smoothBlockMaxFun_mem_Icc v u _).2)
    I v hu
  rw [covariance_comm,
    covariance_comm (fun ω ↦ smoothBlockMaxFun v u (fun b ↦ X (J b) ω))] at h2
  have h3 := mul_le_mul_of_nonneg_left (hconc.2.2 v u hu)
    (add_nonneg (Nat.cast_nonneg (α := ℝ) s) (Nat.cast_nonneg (α := ℝ) t))
  linarith

/-- **Smoothed covariance transfer under $\theta$-weak dependence (arbitrary `u > 0`).** -/
theorem HasThetaDepBound.abs_covariance_indicator_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    {F : ℝ → ℝ} {B b : ℝ} (hF : ∀ n x, P.real {ω | X n ω ≤ x} = F x)
    (hconc : HasCdfConcentration F B b) {θ : ℕ → ℝ} (hθ : HasThetaDepBound X P θ)
    {r s t : ℕ} {I : Fin s → ℕ} {J : Fin t → ℕ} (hsep : IsSeparatedIndexPair r I J)
    {v u : ℝ} (hu : 0 < u) :
    |cov[({ω | ∀ a, X (I a) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)),
        ({ω | ∀ b, X (J b) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)); P]| ≤
      (t : ℝ) * (B * u ^ b + θ r / u) := by
  have hSI : MeasurableSet {ω | ∀ a : Fin s, X (I a) ω ≤ v} := by
    rw [show {ω | ∀ a : Fin s, X (I a) ω ≤ v} = ⋂ a : Fin s, {ω | X (I a) ω ≤ v} by ext; simp]
    exact MeasurableSet.iInter fun a ↦ measurableSet_le (hX (I a)) measurable_const
  have h1 := abs_covariance_smooth_step hX hF (measurable_const.indicator hSI)
    (fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    (fun ω ↦ by by_cases h : ∀ a, X (I a) ω ≤ v <;> simp [h]) J v hu
  let f : (Fin s → ℝ) → ℝ := ({y : Fin s → ℝ | ∀ a, y a ≤ v}).indicator (fun _ ↦ (1 : ℝ))
  have hf_set : MeasurableSet {y : Fin s → ℝ | ∀ a : Fin s, y a ≤ v} := by
    rw [show {y : Fin s → ℝ | ∀ a : Fin s, y a ≤ v} = ⋂ a : Fin s, {y | y a ≤ v} by ext; simp]
    exact MeasurableSet.iInter fun a ↦ measurableSet_le (measurable_pi_apply a) measurable_const
  have h2 := hθ r s t I J hsep f (smoothBlockMaxFun v u) (1 / u)
    ⟨measurable_const.indicator hf_set, fun y ↦ by by_cases h : ∀ a, y a ≤ v <;> simp [f, h]⟩
    (isBoundedMeasurableUnit_smoothBlockMaxFun v u t) (hasL1Lipschitz_smoothBlockMaxFun hu t)
  rw [show (fun ω ↦ f (fun a ↦ X (I a) ω)) =
    ({ω | ∀ a, X (I a) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)) from
    funext fun ω ↦ by by_cases h : ∀ a, X (I a) ω ≤ v <;> simp [f, h]] at h2
  have h3 := mul_le_mul_of_nonneg_left (hconc.2.2 v u hu) (Nat.cast_nonneg (α := ℝ) t)
  have h4 : θ r * ((t : ℝ) * (1 / u)) = (t : ℝ) * (θ r / u) := by ring
  linarith

private lemma opt_rpow_transfer {x A D b k c : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hk : 0 < k)
    (hc : 0 ≤ c) (h0 : A = 0 → c = 0 → x ≤ 0)
    (hbound : ∀ u > 0, x ≤ A * u ^ b + D * (c / u ^ k)) :
    x ≤ (A + D) * c ^ (b / (k + b)) := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · rw [Real.zero_rpow (div_pos hb (by linarith)).ne', mul_zero]
    rcases eq_or_lt_of_le hA with rfl | hApos
    · exact h0 rfl rfl
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have h1 := hbound _ (Real.rpow_pos_of_pos (div_pos hε hApos) (1 / b))
      rw [zero_div, mul_zero, add_zero, ← Real.rpow_mul (div_pos hε hApos).le,
        one_div_mul_cancel hb.ne', Real.rpow_one, mul_div_cancel₀ _ hApos.ne'] at h1
      exact h1
  · have h1 := hbound _ (Real.rpow_pos_of_pos hpos (1 / (k + b)))
    have hub : (c ^ (1 / (k + b))) ^ b = c ^ (b / (k + b)) := by
      rw [← Real.rpow_mul hpos.le, one_div_mul_eq_div]
    have hdiv : c / (c ^ (1 / (k + b))) ^ k = c ^ (b / (k + b)) := by
      rw [← Real.rpow_mul hpos.le, one_div_mul_eq_div]
      have hsub : c ^ (1 : ℝ) / c ^ (k / (k + b)) = c ^ ((1 : ℝ) - k / (k + b)) :=
        (Real.rpow_sub hpos 1 (k / (k + b))).symm
      rw [Real.rpow_one] at hsub; rw [hsub]; congr 1
      have hne : k + b ≠ 0 := by linarith
      field_simp; ring
    rw [hub, hdiv] at h1; linarith

private lemma abs_covariance_indicator_le_zero_of_add_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {s t : ℕ}
    (I : Fin s → ℕ) (J : Fin t → ℕ) (v : ℝ) {B : ℝ}
    (hB : 0 < B) (hstB : ((s : ℝ) + (t : ℝ)) * B = 0) :
    |cov[({ω | ∀ a, X (I a) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)),
        ({ω | ∀ b, X (J b) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)); P]| ≤ 0 := by
  have hst0 : (s : ℝ) + (t : ℝ) = 0 := (mul_eq_zero.mp hstB).resolve_right hB.ne'
  have hs0 : s = 0 := by
    have : (s : ℝ) = 0 := le_antisymm (by linarith [Nat.cast_nonneg (α := ℝ) t]) (Nat.cast_nonneg s)
    exact Nat.cast_eq_zero.mp this
  subst hs0
  rw [show ({ω | ∀ a : Fin 0, X (I a) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 by
    ext; simp, covariance_const_left, abs_zero]

/-- **Optimized smoothed covariance transfer under $\theta$-weak dependence.** For `θ r ≥ 0`,
optimizing `u = (θ r) ^ (1 / (1 + b))` yields `(t : ℝ) * (1 + B) * (θ r) ^ (b / (1 + b))`. -/
theorem HasThetaDepBound.abs_covariance_indicator_le_opt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    {F : ℝ → ℝ} {B b : ℝ} (hF : ∀ n x, P.real {ω | X n ω ≤ x} = F x)
    (hconc : HasCdfConcentration F B b) {θ : ℕ → ℝ} (hθ : HasThetaDepBound X P θ)
    {r s t : ℕ} {I : Fin s → ℕ} {J : Fin t → ℕ} (hsep : IsSeparatedIndexPair r I J)
    (hθr : 0 ≤ θ r) (v : ℝ) :
    |cov[({ω | ∀ a, X (I a) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)),
        ({ω | ∀ b, X (J b) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)); P]| ≤
      (t : ℝ) * (1 + B) * (θ r) ^ (b / (1 + b)) := by
  have h := opt_rpow_transfer
    (x := |cov[({ω | ∀ a, X (I a) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)),
      ({ω | ∀ b, X (J b) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)); P]|)
    (A := (t : ℝ) * B) (D := (t : ℝ)) (k := 1)
    (mul_nonneg (Nat.cast_nonneg t) hconc.1.le) hconc.2.1 zero_lt_one hθr
    (fun htB _ ↦ by
      have ht0 : t = 0 := Nat.cast_eq_zero.mp ((mul_eq_zero.mp htB).resolve_right hconc.1.ne')
      subst ht0
      rw [show ({ω | ∀ b : Fin 0, X (J b) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 by
        ext; simp, covariance_const_right, abs_zero])
    (fun u hu ↦ by
      have h1 := hθ.abs_covariance_indicator_le hX hF hconc hsep (v := v) hu
      rw [Real.rpow_one]; linarith)
  linarith

/-- **Smoothed covariance transfer under $\eta$-weak dependence (arbitrary `u > 0`).** -/
theorem HasEtaDepBound.abs_covariance_indicator_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    {F : ℝ → ℝ} {B b : ℝ} (hF : ∀ n x, P.real {ω | X n ω ≤ x} = F x)
    (hconc : HasCdfConcentration F B b) {η : ℕ → ℝ} (hη : HasEtaDepBound X P η)
    {r s t : ℕ} {I : Fin s → ℕ} {J : Fin t → ℕ} (hsep : IsSeparatedIndexPair r I J)
    {v u : ℝ} (hu : 0 < u) :
    |cov[({ω | ∀ a, X (I a) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)),
        ({ω | ∀ b, X (J b) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)); P]| ≤
      ((s : ℝ) + (t : ℝ)) * (B * u ^ b + η r / u) := by
  have h := abs_covariance_indicator_le_of_smooth_bound hX hF hconc I J v hu
    (hη r s t I J hsep (smoothBlockMaxFun v u) (smoothBlockMaxFun v u) (1 / u) (1 / u)
      (isBoundedMeasurableUnit_smoothBlockMaxFun v u s)
      (isBoundedMeasurableUnit_smoothBlockMaxFun v u t)
      (hasL1Lipschitz_smoothBlockMaxFun hu s) (hasL1Lipschitz_smoothBlockMaxFun hu t))
  have hrw : η r * ((s : ℝ) * (1 / u) + (t : ℝ) * (1 / u)) = ((s : ℝ) + (t : ℝ)) * (η r / u) := by
    ring
  linarith

/-- **Optimized smoothed covariance transfer under $\eta$-weak dependence.** -/
theorem HasEtaDepBound.abs_covariance_indicator_le_opt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    {F : ℝ → ℝ} {B b : ℝ} (hF : ∀ n x, P.real {ω | X n ω ≤ x} = F x)
    (hconc : HasCdfConcentration F B b) {η : ℕ → ℝ} (hη : HasEtaDepBound X P η)
    {r s t : ℕ} {I : Fin s → ℕ} {J : Fin t → ℕ} (hsep : IsSeparatedIndexPair r I J)
    (hηr : 0 ≤ η r) (v : ℝ) :
    |cov[({ω | ∀ a, X (I a) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)),
        ({ω | ∀ b, X (J b) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)); P]| ≤
      ((s : ℝ) + (t : ℝ)) * (1 + B) * (η r) ^ (b / (1 + b)) := by
  have h := opt_rpow_transfer
    (x := |cov[({ω | ∀ a, X (I a) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)),
      ({ω | ∀ b, X (J b) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)); P]|)
    (A := ((s : ℝ) + (t : ℝ)) * B) (D := (s : ℝ) + (t : ℝ)) (k := 1)
    (mul_nonneg (add_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg t)) hconc.1.le)
    hconc.2.1 zero_lt_one hηr
    (fun hstB _ ↦ abs_covariance_indicator_le_zero_of_add_eq_zero I J v hconc.1 hstB)
    (fun u hu ↦ by
      have h1 := hη.abs_covariance_indicator_le hX hF hconc hsep (v := v) hu
      rw [Real.rpow_one]; linarith)
  linarith

/-- **Smoothed covariance transfer under $\kappa$-weak dependence (arbitrary `u > 0`).** -/
theorem HasKappaDepBound.abs_covariance_indicator_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    {F : ℝ → ℝ} {B b : ℝ} (hF : ∀ n x, P.real {ω | X n ω ≤ x} = F x)
    (hconc : HasCdfConcentration F B b) {κ : ℕ → ℝ} (hκ : HasKappaDepBound X P κ)
    {r s t : ℕ} {I : Fin s → ℕ} {J : Fin t → ℕ} (hsep : IsSeparatedIndexPair r I J)
    {v u : ℝ} (hu : 0 < u) :
    |cov[({ω | ∀ a, X (I a) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)),
        ({ω | ∀ b, X (J b) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)); P]| ≤
      ((s : ℝ) + (t : ℝ)) * B * u ^ b + (s : ℝ) * (t : ℝ) * κ r / u ^ 2 := by
  have h := abs_covariance_indicator_le_of_smooth_bound hX hF hconc I J v hu
    (hκ r s t I J hsep (smoothBlockMaxFun v u) (smoothBlockMaxFun v u) (1 / u) (1 / u)
      (isBoundedMeasurableUnit_smoothBlockMaxFun v u s)
      (isBoundedMeasurableUnit_smoothBlockMaxFun v u t)
      (hasL1Lipschitz_smoothBlockMaxFun hu s) (hasL1Lipschitz_smoothBlockMaxFun hu t))
  have hrw : κ r * ((s : ℝ) * (t : ℝ) * (1 / u) * (1 / u)) =
      (s : ℝ) * (t : ℝ) * κ r / u ^ 2 := by ring
  linarith

/-- **Optimized smoothed covariance transfer under $\kappa$-weak dependence.** -/
theorem HasKappaDepBound.abs_covariance_indicator_le_opt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    {F : ℝ → ℝ} {B b : ℝ} (hF : ∀ n x, P.real {ω | X n ω ≤ x} = F x)
    (hconc : HasCdfConcentration F B b) {κ : ℕ → ℝ} (hκ : HasKappaDepBound X P κ)
    {r s t : ℕ} {I : Fin s → ℕ} {J : Fin t → ℕ} (hsep : IsSeparatedIndexPair r I J)
    (hκr : 0 ≤ κ r) (v : ℝ) :
    |cov[({ω | ∀ a, X (I a) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)),
        ({ω | ∀ b, X (J b) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)); P]| ≤
      (((s : ℝ) + (t : ℝ)) * B + (s : ℝ) * (t : ℝ)) * (κ r) ^ (b / (2 + b)) :=
  opt_rpow_transfer
    (A := ((s : ℝ) + (t : ℝ)) * B) (D := (s : ℝ) * (t : ℝ)) (k := 2)
    (mul_nonneg (add_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg t)) hconc.1.le)
    hconc.2.1 (by norm_num) hκr
    (fun hstB _ ↦ abs_covariance_indicator_le_zero_of_add_eq_zero I J v hconc.1 hstB)
    (fun u hu ↦ by
      have h1 := hκ.abs_covariance_indicator_le hX hF hconc hsep (v := v) hu
      rw [show u ^ (2 : ℝ) = u ^ (2 : ℕ) from Real.rpow_natCast u 2, ← mul_div_assoc]
      exact h1)

/-- **Smoothed covariance transfer under $\lambda$-weak dependence (arbitrary `u > 0`).** -/
theorem HasLambdaDepBound.abs_covariance_indicator_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    {F : ℝ → ℝ} {B b : ℝ} (hF : ∀ n x, P.real {ω | X n ω ≤ x} = F x)
    (hconc : HasCdfConcentration F B b) {lam : ℕ → ℝ} (hlam : HasLambdaDepBound X P lam)
    {r s t : ℕ} {I : Fin s → ℕ} {J : Fin t → ℕ} (hsep : IsSeparatedIndexPair r I J)
    {v u : ℝ} (hu : 0 < u) :
    |cov[({ω | ∀ a, X (I a) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)),
        ({ω | ∀ b, X (J b) ω ≤ v}).indicator (fun _ ↦ (1 : ℝ)); P]| ≤
      ((s : ℝ) + (t : ℝ)) * B * u ^ b +
        lam r * (((s : ℝ) + (t : ℝ)) / u + (s : ℝ) * (t : ℝ) / u ^ 2) := by
  have h := abs_covariance_indicator_le_of_smooth_bound hX hF hconc I J v hu
    (hlam r s t I J hsep (smoothBlockMaxFun v u) (smoothBlockMaxFun v u) (1 / u) (1 / u)
      (isBoundedMeasurableUnit_smoothBlockMaxFun v u s)
      (isBoundedMeasurableUnit_smoothBlockMaxFun v u t)
      (hasL1Lipschitz_smoothBlockMaxFun hu s) (hasL1Lipschitz_smoothBlockMaxFun hu t))
  have hrw : lam r * ((s : ℝ) * (1 / u) + (t : ℝ) * (1 / u) +
      (s : ℝ) * (t : ℝ) * (1 / u) * (1 / u)) =
      lam r * (((s : ℝ) + (t : ℝ)) / u + (s : ℝ) * (t : ℝ) / u ^ 2) := by ring
  linarith

end IndicatorSmoothing

/-! ### Positive and negative separation witnesses -/

section SeparationWitnesses

/-- The real-valued fair-coin coordinate process `fun n (ω : ℕ → Bool) ↦ if ω n then 1 else 0`
under `Measure.infinitePi fun _ ↦ uniformBoolMeasure` is `0`-dependent. -/
theorem isAlphaMDependent_zero_realCoinFlip :
    IsAlphaMDependent (fun n (ω : ℕ → Bool) ↦ if ω n then (1 : ℝ) else 0)
      (Measure.infinitePi fun _ ↦ uniformBoolMeasure) 0 := by
  let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
  exact isAlphaMDependent_zero_of_iIndepFun
    (fun n ↦ (measurable_of_countable φ).comp (measurable_pi_apply n))
    ((iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id).comp
      (fun _ ↦ φ) (fun _ ↦ measurable_of_countable φ))

/-- The real-valued fair-coin coordinate process is Rosenblatt $\alpha$-mixing. -/
theorem isAlphaMixing_realCoinFlip :
    IsAlphaMixing (fun n (ω : ℕ → Bool) ↦ if ω n then (1 : ℝ) else 0)
      (Measure.infinitePi fun _ ↦ uniformBoolMeasure) :=
  isAlphaMDependent_zero_realCoinFlip.isAlphaMixing

/-- Under `uniformBoolMeasure` on `Bool`, the constant real Bernoulli process
`fun _ b ↦ if b then 1 else 0` has Rosenblatt mixing coefficient at least `1 / 4` at every lag,
and is therefore *not* $\alpha$-mixing. -/
theorem not_isAlphaMixing_constRealBool :
    ¬ IsAlphaMixing (fun _ (b : Bool) ↦ if b then (1 : ℝ) else 0) uniformBoolMeasure := by
  let X : ℕ → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have hlower : ∀ r : ℕ, (1 / 4 : ℝ) ≤ rosenblattAlphaCoeff X uniformBoolMeasure r := fun r ↦ by
    let A : Set Bool := X 0 ⁻¹' {1}
    have hA_past : MeasurableSet[pastSigmaAt X 0] A :=
      (le_iSup₂_of_le (0 : ℕ) (le_rfl : 0 ≤ 0) le_rfl :
        MeasurableSpace.comap (X 0) inferInstance ≤ pastSigmaAt X 0) A
        ⟨{1}, MeasurableSet.singleton 1, rfl⟩
    have hA_fut : MeasurableSet[futureSigmaAt X (0 + r)] A :=
      (le_iSup₂_of_le (0 + r) (le_rfl : 0 + r ≤ 0 + r) le_rfl :
        MeasurableSpace.comap (X (0 + r)) inferInstance ≤ futureSigmaAt X (0 + r)) A
        ⟨{1}, MeasurableSet.singleton 1, rfl⟩
    have hbound := abs_measureReal_inter_sub_mul_le_rosenblattAlphaCoeff
      (X := X) (P := uniformBoolMeasure) (k := 0) (r := r) hA_past hA_fut
    have hmeas : uniformBoolMeasure.real A = 1 / 2 := by
      rw [show A = {true} by ext b; cases b <;> simp [A, X],
        measureReal_def, uniformBoolMeasure_singleton]; norm_num
    rw [Set.inter_self, hmeas] at hbound; norm_num at hbound; exact hbound
  exact fun hmix ↦ by linarith [ge_of_tendsto hmix (Eventually.of_forall hlower)]

/-- Nontrivial positive witness: there exists a nontrivial probability space carrying a measurable
strictly stationary real process that is `0`-dependent and Rosenblatt $\alpha$-mixing. -/
theorem exists_nontrivial_isAlphaMixing :
    ∃ (P : Measure (ℕ → Bool)) (X : ℕ → (ℕ → Bool) → ℝ),
      Nontrivial (ℕ → Bool) ∧ IsProbabilityMeasure P ∧ (∀ n, Measurable (X n)) ∧
        IsStationaryProcess X P ∧ IsAlphaMDependent X P 0 ∧ IsAlphaMixing X P := by
  let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
  exact ⟨Measure.infinitePi fun _ ↦ uniformBoolMeasure, fun n ω ↦ φ (ω n),
    inferInstance, inferInstance, fun n ↦ (measurable_of_countable φ).comp (measurable_pi_apply n),
    isStationaryProcess_coinFlip.comp_measurable (measurable_of_countable φ),
    isAlphaMDependent_zero_realCoinFlip, isAlphaMixing_realCoinFlip⟩

/-- Nontrivial negative witness: on the nontrivial probability space `(Bool, uniformBoolMeasure)`,
there exists a measurable strictly stationary real process that is *not* $\alpha$-mixing. -/
theorem exists_nontrivial_not_isAlphaMixing :
    ∃ (P : Measure Bool) (X : ℕ → Bool → ℝ),
      Nontrivial Bool ∧ IsProbabilityMeasure P ∧ (∀ n, Measurable (X n)) ∧
        IsStationaryProcess X P ∧ ¬ IsAlphaMixing X P :=
  ⟨uniformBoolMeasure, fun _ b ↦ if b then (1 : ℝ) else 0, inferInstance, inferInstance,
    fun _ ↦ measurable_of_countable _,
    isStationaryProcess_constBool.comp_measurable (measurable_of_countable _),
    not_isAlphaMixing_constRealBool⟩

end SeparationWitnesses

end ProbabilityTheory
