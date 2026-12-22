module

public import PaperLib.Probability.CentralLimitTheorem.PsiMixingBlocking
public import PaperLib.Probability.Ergodic.StationaryProcess
public import PaperLib.Statistics.TimeSeries.MixingMoments
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.Process.PathLaw.Shift
public import TauCeti.Probability.Process.Tail.Basic
public import TauCeti.Topology.Instances.CantorSpace
import Mathlib.Probability.Independence.InfinitePi

/-!
# $\phi$- and $\psi$-Mixing Processes, Symbolic Cylinders, Hitting Times, and Cylinder Decay
Uniform ($\phi$-) and multiplicative ($\psi$-) mixing for discrete-time processes, symbolic
cylinders, first hitting times, shortest return times, the potential well parameter, and
exponential cylinder decay for stationary $\phi$-mixing processes on measurable alphabets with
measurable singletons.

## Main declarations
- `ProbabilityTheory.processPastSigma`, `processFutureSigma`, `phiMixingCoeff`,
  `psiMixingCoeff`, `IsProcessPhiMixing`, `IsSummableProcessPhiMixing`, `IsProcessPsiMixing`,
  `psiMixingDelay`, quantitative mixing inequalities, bridges to `natPastSigma`/`natFutureSigma`/
  `natProcessPhiMixing`/`IsPsiMixing`, and i.i.d. vanishing
  (`phiMixingCoeff_infinitePi_eq_zero`, `psiMixingCoeff_infinitePi_eq_zero`,
  `isProcessPsiMixing_infinitePi`, `isSummableProcessPhiMixing_infinitePi`).
- `SymbolicDynamics.wordCylinder`, `prefixCylinder`, `suffixCylinder`,
  `wordCylinder_eq_PiNat_wordCylinder`, `prefixCylinder_eq_PiNat_wordCylinder_reverse_res`,
  `ProbabilityTheory.hittingTime`, `shortestReturn`, `potentialWell`,
  `measureReal_hittingTime_le_le`, `measureReal_hittingTime_eq_eq`,
  `measureReal_hittingTime_gt_eq_prod`, `shortestReturn_pos`,
  `measureReal_inter_shortestReturn_pos`, `cond_hittingTime_ge_shortestReturn`,
  `one_sub_potentialWell_eq`.
- `ProbabilityTheory.measureReal_wordCylinder_le_exp`,
  `ProbabilityTheory.exists_dirac_isProcessPsiMixing_wordCylinder_eq_one`.

## References

* Miguel Abadi, Vitor G. de Amorim, Sandro Gallo, *Potential well in Poincaré recurrence*,
  arXiv:2101.12381 (2021) (source licensed under CC BY 4.0).
-/

public section
open Filter Function MeasureTheory Set
open PaperLib.ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section

namespace ProbabilityTheory
/-! ### Past and future $\sigma$-algebras for discrete-time processes -/
section ProcessSigmas
variable {Ω α : Type*} [MeasurableSpace α]
/-- Past $\sigma$-algebra $\sigma(X_k : k \le i)$, reusing `natPastSigma`. -/
@[instance_reducible] def processPastSigma (X : ℕ → Ω → α) (i : ℕ) : MeasurableSpace Ω :=
  natPastSigma X i

/-- Definitional unfolding of `ProbabilityTheory.processPastSigma`. -/
lemma processPastSigma_def (X : ℕ → Ω → α) (i : ℕ) :
    processPastSigma X i = natPastSigma X i := by rfl

/-- Equivalence between `processPastSigma X i` and `TauCeti.Probability.blockSigma X (Icc 0 i)`. -/
lemma processPastSigma_eq_blockSigma (X : ℕ → Ω → α) (i : ℕ) :
    processPastSigma X i = TauCeti.Probability.blockSigma X (Set.Icc 0 i) := by
  rw [processPastSigma_def]
  exact le_antisymm
    (by rw [natPastSigma_def]; exact sSup_le fun _ ⟨k, hk, hm⟩ ↦ hm ▸
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) (S := Set.Icc 0 i)
        ⟨Nat.zero_le k, hk⟩).comap_le)
    ((TauCeti.Probability.blockSigma_le_iff (Z := X) (S := Set.Icc 0 i)
      (m := natPastSigma X i)).mpr fun _ hk ↦ measurable_natPastSigma_of_le X hk.2)

/-- Universal property of `ProbabilityTheory.processPastSigma`. -/
lemma processPastSigma_le_iff {X : ℕ → Ω → α} {i : ℕ} {m : MeasurableSpace Ω} :
    processPastSigma X i ≤ m ↔ ∀ k ≤ i, Measurable[m] (X k) := by
  rw [processPastSigma_def, natPastSigma_def]
  exact ⟨fun h _ hk ↦ (measurable_natPastSigma_of_le X hk).mono h le_rfl,
    fun h ↦ sSup_le fun _ ⟨_, hk, hm⟩ ↦ hm ▸ (h _ hk).comap_le⟩

/-- Every coordinate `X k` with `k ≤ i` is measurable with respect to `processPastSigma X i`. -/
lemma measurable_processPastSigma_of_le (X : ℕ → Ω → α) {k i : ℕ} (hki : k ≤ i) :
    Measurable[processPastSigma X i] (X k) := measurable_natPastSigma_of_le X hki

/-- `processPastSigma X` is monotone in the time horizon `i`. -/
lemma processPastSigma_mono (X : ℕ → Ω → α) : Monotone (processPastSigma X) :=
  natPastSigma_mono X

/-- Ambient measurability upper bound for `ProbabilityTheory.processPastSigma`. -/
lemma processPastSigma_le_ambient [MeasurableSpace Ω] {X : ℕ → Ω → α} {i : ℕ}
    (hX : ∀ k ≤ i, Measurable (X k)) : processPastSigma X i ≤ ‹MeasurableSpace Ω› :=
  processPastSigma_le_iff.mpr hX

/-- Future $\sigma$-algebra $\sigma(X_k : m \le k)$, reusing `natFutureSigma`. -/
@[instance_reducible] def processFutureSigma (X : ℕ → Ω → α) (m : ℕ) : MeasurableSpace Ω :=
  natFutureSigma X m

/-- Definitional unfolding of `ProbabilityTheory.processFutureSigma`. -/
lemma processFutureSigma_def (X : ℕ → Ω → α) (m : ℕ) :
    processFutureSigma X m = natFutureSigma X m := by rfl

/-- Equivalence between `processFutureSigma X m` and `TauCeti.Probability.tailFamily X m`. -/
lemma processFutureSigma_eq_tailFamily (X : ℕ → Ω → α) (m : ℕ) :
    processFutureSigma X m = TauCeti.Probability.tailFamily X m := by
  rw [processFutureSigma_def, natFutureSigma_def]
  exact le_antisymm
    (sSup_le fun _ ⟨_, hmk, hm⟩ ↦ hm ▸
      (TauCeti.Probability.measurable_tailFamily_of_le (X := X) hmk).comap_le)
    (TauCeti.Probability.tailFamily_le_iff.mpr fun _ hmk ↦ measurable_natFutureSigma_of_le X hmk)

/-- Universal property of `ProbabilityTheory.processFutureSigma`. -/
lemma processFutureSigma_le_iff {X : ℕ → Ω → α} {m : ℕ} {m' : MeasurableSpace Ω} :
    processFutureSigma X m ≤ m' ↔ ∀ k, m ≤ k → Measurable[m'] (X k) := by
  rw [processFutureSigma_eq_tailFamily]; exact TauCeti.Probability.tailFamily_le_iff

/-- Every coordinate `X k` with `m ≤ k` is measurable with respect to `processFutureSigma X m`. -/
lemma measurable_processFutureSigma_of_le (X : ℕ → Ω → α) {m k : ℕ} (hmk : m ≤ k) :
    Measurable[processFutureSigma X m] (X k) := measurable_natFutureSigma_of_le X hmk

/-- `processFutureSigma X` is antitone in the starting time `m`. -/
lemma processFutureSigma_anti (X : ℕ → Ω → α) : Antitone (processFutureSigma X) :=
  natFutureSigma_anti X

/-- Ambient measurability upper bound for `ProbabilityTheory.processFutureSigma`. -/
lemma processFutureSigma_le_ambient [MeasurableSpace Ω] {X : ℕ → Ω → α} {m : ℕ}
    (hX : ∀ k, m ≤ k → Measurable (X k)) : processFutureSigma X m ≤ ‹MeasurableSpace Ω› :=
  processFutureSigma_le_iff.mpr hX

/-- `processFutureSigma X m` equals the `comap` $\sigma$-algebra of the `m`-shifted trajectory. -/
lemma processFutureSigma_eq_comap_shift (X : ℕ → Ω → α) (m : ℕ) :
    processFutureSigma X m = MeasurableSpace.comap (fun ω n ↦ X (m + n) ω) inferInstance := by
  rw [processFutureSigma_eq_tailFamily]; exact TauCeti.Probability.tailFamily_eq_comap_shift X m

/-- On `ℕ → α`, `processFutureSigma` of coordinates is `comap ((shift α)^[m])`. -/
lemma processFutureSigma_coord_eq_comap_shift (m : ℕ) :
    processFutureSigma (fun k (y : ℕ → α) ↦ y k) m =
      MeasurableSpace.comap ((TauCeti.Probability.shift α)^[m]) inferInstance := by
  rw [processFutureSigma_eq_comap_shift]; congr 1; funext y n
  rw [TauCeti.Probability.shift_iterate_apply, Nat.add_comm]
end ProcessSigmas

/-! ### $\phi$- and $\psi$-mixing coefficients, delay, and quantitative bounds -/
section PhiPsiMixingDefs
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
/-- Uniform ($\phi$-) mixing coefficient at lag `n`, reusing `natProcessPhiMixing`. -/
def phiMixingCoeff (X : ℕ → Ω → α) (μ : Measure Ω) (n : ℕ) : ℝ := natProcessPhiMixing X μ n

/-- Definitional unfolding of `ProbabilityTheory.phiMixingCoeff`. -/
lemma phiMixingCoeff_def (X : ℕ → Ω → α) (μ : Measure Ω) (n : ℕ) :
    phiMixingCoeff X μ n = natProcessPhiMixing X μ n := by rfl

private lemma bddAbove_phiMixingCoeff_range (X : ℕ → Ω → α) (μ : Measure Ω)
    [IsFiniteMeasure μ] (n : ℕ) : BddAbove (Set.range fun t : ℕ ↦
      phiMixing (natPastSigma X t) (natFutureSigma X (t + n)) μ) := by
  refine ⟨1 + μ.real Set.univ, ?_⟩; rintro _ ⟨t, rfl⟩
  by_cases hμ : μ = 0
  · subst hμ; dsimp only; rw [phiMixing_zero_measure]; positivity
  · have hne : {r : ℝ | ∃ A B : Set Ω, MeasurableSet[natPastSigma X t] A ∧ 0 < μ.real A ∧
        MeasurableSet[natFutureSigma X (t + n)] B ∧
        r = |μ.real (A ∩ B) / μ.real A - μ.real B|}.Nonempty :=
      ⟨0, Set.univ, ∅, MeasurableSet.univ, ENNReal.toReal_pos
        (fun h0 ↦ hμ (Measure.measure_univ_eq_zero.mp h0)) (measure_ne_top μ _),
        @MeasurableSet.empty _ (natFutureSigma X (t + n)), by simp⟩
    refine csSup_le hne ?_; rintro _ ⟨A, B, _, hApos, _, rfl⟩
    have hdiv0 : 0 ≤ μ.real (A ∩ B) / μ.real A := div_nonneg measureReal_nonneg hApos.le
    have hdiv1 : μ.real (A ∩ B) / μ.real A ≤ 1 :=
      (div_le_one hApos).mpr (measureReal_mono Set.inter_subset_left)
    have hB0 : 0 ≤ μ.real B := measureReal_nonneg
    have hB : μ.real B ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Least-upper-bound characterization of `ProbabilityTheory.phiMixingCoeff X μ n ≤ c`. -/
lemma phiMixingCoeff_le_iff {X : ℕ → Ω → α} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {c : ℝ} : phiMixingCoeff X μ n ≤ c ↔ ∀ (i : ℕ) (A B : Set Ω),
      MeasurableSet[processPastSigma X i] A → μ A ≠ 0 →
      MeasurableSet[processFutureSigma X (i + n)] B →
      |μ.real (A ∩ B) / μ.real A - μ.real B| ≤ c := by
  rw [phiMixingCoeff_def, natProcessPhiMixing_le_iff]
  refine ⟨fun h i A B hA hA0 hB ↦ phiMixing_le_iff.mp (h i) A B hA
    (ENNReal.toReal_pos hA0 (measure_ne_top μ A)) hB, fun h i ↦ phiMixing_le_iff.mpr
    fun A B hA hApos hB ↦ h i A B hA (fun h0 ↦ by simp [measureReal_def, h0] at hApos) hB⟩

/-- Nonnegativity of `ProbabilityTheory.phiMixingCoeff`. -/
lemma phiMixingCoeff_nonneg (X : ℕ → Ω → α) (μ : Measure Ω) (n : ℕ) :
    0 ≤ phiMixingCoeff X μ n := natProcessPhiMixing_nonneg X μ n

/-- On a probability space, `phiMixingCoeff X μ n ≤ 1`. -/
lemma phiMixingCoeff_le_one (X : ℕ → Ω → α) (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    phiMixingCoeff X μ n ≤ 1 := natProcessPhiMixing_le_one X μ n

/-- `phiMixingCoeff X μ` is antitone in the lag `n` for any finite measure `μ`. -/
lemma phiMixingCoeff_antitone (X : ℕ → Ω → α) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Antitone (phiMixingCoeff X μ) := fun m _ hmn ↦
  csSup_le (Set.range_nonempty _) fun _ ⟨t, hr⟩ ↦ hr ▸
    (phiMixing_mono le_rfl (natFutureSigma_anti X (Nat.add_le_add_left hmn t))).trans
      (le_csSup (bddAbove_phiMixingCoeff_range X μ m) ⟨t, rfl⟩)

/-- `phiMixingCoeff X μ` is antitone on positive lags `1 ≤ m ≤ n`. -/
lemma phiMixingCoeff_antitone_on_pos (X : ℕ → Ω → α) (μ : Measure Ω) [IsFiniteMeasure μ]
    {m n : ℕ} (_hm : 1 ≤ m) (hmn : m ≤ n) : phiMixingCoeff X μ n ≤ phiMixingCoeff X μ m :=
  phiMixingCoeff_antitone X μ hmn

/-- Multiplicative ($\psi$-) mixing coefficient at lag `n` for `X : ℕ → Ω → α` under `μ`. -/
def psiMixingCoeff (X : ℕ → Ω → α) (μ : Measure Ω) (n : ℕ) : ℝ≥0∞ :=
  ⨆ (i : ℕ) (A : Set Ω) (_ : MeasurableSet[processPastSigma X i] A) (_ : μ A ≠ 0)
    (B : Set Ω) (_ : MeasurableSet[processFutureSigma X (i + n)] B) (_ : μ B ≠ 0),
    ENNReal.ofReal |μ.real (A ∩ B) / (μ.real A * μ.real B) - 1|

/-- Definitional unfolding of `ProbabilityTheory.psiMixingCoeff`. -/
lemma psiMixingCoeff_def (X : ℕ → Ω → α) (μ : Measure Ω) (n : ℕ) : psiMixingCoeff X μ n =
    ⨆ (i : ℕ) (A : Set Ω) (_ : MeasurableSet[processPastSigma X i] A) (_ : μ A ≠ 0)
      (B : Set Ω) (_ : MeasurableSet[processFutureSigma X (i + n)] B) (_ : μ B ≠ 0),
      ENNReal.ofReal |μ.real (A ∩ B) / (μ.real A * μ.real B) - 1| := by rfl

private lemma le_psiMixingCoeff {X : ℕ → Ω → α} {μ : Measure Ω} {i n : ℕ} {A B : Set Ω}
    (hA : MeasurableSet[processPastSigma X i] A) (hA0 : μ A ≠ 0)
    (hB : MeasurableSet[processFutureSigma X (i + n)] B) (hB0 : μ B ≠ 0) :
    ENNReal.ofReal |μ.real (A ∩ B) / (μ.real A * μ.real B) - 1| ≤ psiMixingCoeff X μ n := by
  rw [psiMixingCoeff_def]
  exact le_iSup_of_le i <| le_iSup_of_le A <| le_iSup_of_le hA <| le_iSup_of_le hA0 <|
    le_iSup_of_le B <| le_iSup_of_le hB <| le_iSup_of_le hB0 le_rfl

/-- `psiMixingCoeff X μ` is antitone on positive lags `1 ≤ m ≤ n`. -/
lemma psiMixingCoeff_antitone_on_pos (X : ℕ → Ω → α) (μ : Measure Ω) {m n : ℕ}
    (_hm : 1 ≤ m) (hmn : m ≤ n) : psiMixingCoeff X μ n ≤ psiMixingCoeff X μ m := by
  simp only [psiMixingCoeff_def, iSup_le_iff]; exact fun i A hA hA0 B hB hB0 ↦
    le_psiMixingCoeff hA hA0 (processFutureSigma_anti X (Nat.add_le_add_left hmn i) B hB) hB0

/-- On a probability space, `ENNReal.ofReal (phiMixingCoeff X μ n) ≤ psiMixingCoeff X μ n`. -/
lemma coe_phiMixingCoeff_le_psiMixingCoeff (X : ℕ → Ω → α) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) :
    ENNReal.ofReal (phiMixingCoeff X μ n) ≤ psiMixingCoeff X μ n := by
  by_cases htop : psiMixingCoeff X μ n = ⊤
  · rw [htop]; exact le_top
  · set c : ℝ := (psiMixingCoeff X μ n).toReal; have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
    have hc_eq : ENNReal.ofReal c = psiMixingCoeff X μ n := ENNReal.ofReal_toReal htop
    rw [← hc_eq]; refine ENNReal.ofReal_le_ofReal (phiMixingCoeff_le_iff.mpr ?_)
    intro i A B hA hA0 hB; by_cases hB0 : μ B = 0
    · simp [measureReal_def, hB0, measure_mono_null Set.inter_subset_right hB0, hc0]
    · have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
      have hBpos : 0 < μ.real B := ENNReal.toReal_pos hB0 (measure_ne_top μ B)
      have hle_c : |μ.real (A ∩ B) / (μ.real A * μ.real B) - 1| ≤ c :=
        (ENNReal.ofReal_le_ofReal_iff hc0).mp (hc_eq.symm ▸ le_psiMixingCoeff hA hA0 hB hB0)
      have hmul : μ.real (A ∩ B) / μ.real A - μ.real B =
          μ.real B * (μ.real (A ∩ B) / (μ.real A * μ.real B) - 1) := by field_simp
      rw [hmul, abs_mul, abs_of_pos hBpos]; exact (mul_le_of_le_one_left (abs_nonneg _)
        ((measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ)).trans hle_c

/-- A discrete-time process `X` is $\phi$-mixing under `μ` if `phiMixingCoeff X μ (n + 1) → 0`. -/
def IsProcessPhiMixing (X : ℕ → Ω → α) (μ : Measure Ω) : Prop :=
  Tendsto (fun n ↦ phiMixingCoeff X μ (n + 1)) atTop (𝓝 0)

/-- Definitional unfolding of `ProbabilityTheory.IsProcessPhiMixing`. -/
lemma isProcessPhiMixing_def (X : ℕ → Ω → α) (μ : Measure Ω) : IsProcessPhiMixing X μ =
    Tendsto (fun n ↦ phiMixingCoeff X μ (n + 1)) atTop (𝓝 0) := by rfl

/-- Characterization of `ProbabilityTheory.IsProcessPhiMixing`. -/
@[simp, grind =] lemma isProcessPhiMixing_iff {X : ℕ → Ω → α} {μ : Measure Ω} :
    IsProcessPhiMixing X μ ↔ Tendsto (fun n ↦ phiMixingCoeff X μ (n + 1)) atTop (𝓝 0) := by
  exact Iff.rfl

/-- A discrete-time process `X` is summably $\phi$-mixing under `μ`. -/
def IsSummableProcessPhiMixing (X : ℕ → Ω → α) (μ : Measure Ω) : Prop :=
  IsProcessPhiMixing X μ ∧ Summable (fun n ↦ phiMixingCoeff X μ (n + 1))

/-- Definitional unfolding of `ProbabilityTheory.IsSummableProcessPhiMixing`. -/
lemma isSummableProcessPhiMixing_def (X : ℕ → Ω → α) (μ : Measure Ω) :
    IsSummableProcessPhiMixing X μ =
      (IsProcessPhiMixing X μ ∧ Summable (fun n ↦ phiMixingCoeff X μ (n + 1))) := by rfl

/-- Characterization of `ProbabilityTheory.IsSummableProcessPhiMixing`. -/
@[simp, grind =] lemma isSummableProcessPhiMixing_iff {X : ℕ → Ω → α} {μ : Measure Ω} :
    IsSummableProcessPhiMixing X μ ↔
      IsProcessPhiMixing X μ ∧ Summable (fun n ↦ phiMixingCoeff X μ (n + 1)) := by
  exact Iff.rfl

/-- A discrete-time process `X` is $\psi$-mixing under `μ` if `psiMixingCoeff X μ (n + 1) → 0`. -/
def IsProcessPsiMixing (X : ℕ → Ω → α) (μ : Measure Ω) : Prop :=
  Tendsto (fun n ↦ psiMixingCoeff X μ (n + 1)) atTop (𝓝 0)

/-- Definitional unfolding of `ProbabilityTheory.IsProcessPsiMixing`. -/
lemma isProcessPsiMixing_def (X : ℕ → Ω → α) (μ : Measure Ω) : IsProcessPsiMixing X μ =
    Tendsto (fun n ↦ psiMixingCoeff X μ (n + 1)) atTop (𝓝 0) := by rfl

/-- Characterization of `ProbabilityTheory.IsProcessPsiMixing`. -/
@[simp, grind =] lemma isProcessPsiMixing_iff {X : ℕ → Ω → α} {μ : Measure Ω} :
    IsProcessPsiMixing X μ ↔ Tendsto (fun n ↦ psiMixingCoeff X μ (n + 1)) atTop (𝓝 0) := by
  exact Iff.rfl

/-- Delay `g₀ - 1` where `g₀ ≥ 1` is the first positive lag at which `psiMixingCoeff X μ g₀ < ⊤`. -/
def psiMixingDelay (X : ℕ → Ω → α) (μ : Measure Ω) : ℕ :=
  sInf {g : ℕ | 1 ≤ g ∧ psiMixingCoeff X μ g < ⊤} - 1

/-- Definitional unfolding of `ProbabilityTheory.psiMixingDelay`. -/
lemma psiMixingDelay_def (X : ℕ → Ω → α) (μ : Measure Ω) : psiMixingDelay X μ =
    sInf {g : ℕ | 1 ≤ g ∧ psiMixingCoeff X μ g < ⊤} - 1 := by rfl

/-- Every $\psi$-mixing process on a probability space is $\phi$-mixing. -/
theorem IsProcessPsiMixing.isProcessPhiMixing {X : ℕ → Ω → α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hψ : IsProcessPsiMixing X μ) : IsProcessPhiMixing X μ := by
  rw [isProcessPhiMixing_iff]
  have hofReal : Tendsto (fun n ↦ ENNReal.ofReal (phiMixingCoeff X μ (n + 1))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hψ
      (fun _ ↦ bot_le) (fun n ↦ coe_phiMixingCoeff_le_psiMixingCoeff X μ (n + 1))
  have htoReal : Tendsto (fun n ↦ (ENNReal.ofReal (phiMixingCoeff X μ (n + 1))).toReal)
      atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hofReal
  simpa [ENNReal.toReal_ofReal (phiMixingCoeff_nonneg X μ _)] using htoReal

/-- For a $\psi$-mixing process, `psiMixingCoeff X μ (psiMixingDelay X μ + 1) < ⊤`. -/
theorem IsProcessPsiMixing.psiMixingCoeff_delay_succ_lt_top {X : ℕ → Ω → α} {μ : Measure Ω}
    (hψ : IsProcessPsiMixing X μ) : psiMixingCoeff X μ (psiMixingDelay X μ + 1) < ⊤ := by
  obtain ⟨N, hN⟩ := ((tendsto_order.1 hψ).2 ⊤ ENNReal.zero_lt_top).exists
  have hmem := Nat.sInf_mem (s := {g : ℕ | 1 ≤ g ∧ psiMixingCoeff X μ g < ⊤})
    ⟨N + 1, Nat.succ_pos N, hN⟩
  rw [psiMixingDelay_def, Nat.sub_add_cancel hmem.1]; exact hmem.2

/-- Any $\psi$-mixing process eventually has `psiMixingCoeff X μ n < 1`. -/
theorem IsProcessPsiMixing.exists_cutoff_psiMixingCoeff_lt_one {X : ℕ → Ω → α} {μ : Measure Ω}
    (hψ : IsProcessPsiMixing X μ) : ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, psiMixingCoeff X μ n < 1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 hψ).2 1 zero_lt_one)
  refine ⟨N + 1, Nat.succ_pos N, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  exact hN m (by omega)
end PhiPsiMixingDefs
section MixingInequalities
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
private lemma cond_measureReal_eq_div (μ : Measure Ω) {A B : Set Ω} (hAm : MeasurableSet A) :
    (μ[|A]).real B = μ.real (A ∩ B) / μ.real A := by
  rw [measureReal_def, cond_apply hAm μ B, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_inv_mul, ← measureReal_def, ← measureReal_def]

/-- Division-free $\phi$-mixing inequality (valid even when `μ A = 0`). -/
theorem abs_measureReal_inter_sub_mul_le_phiMixingCoeff {X : ℕ → Ω → α} {μ : Measure Ω}
    [IsFiniteMeasure μ] {i n : ℕ} {A B : Set Ω} (hA : MeasurableSet[processPastSigma X i] A)
    (hB : MeasurableSet[processFutureSigma X (i + n)] B) :
    |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ phiMixingCoeff X μ n * μ.real A :=
  (mul_le_phiMixing_mul (μ := μ) hA hB).trans
    (mul_le_mul_of_nonneg_right
      (le_csSup (bddAbove_phiMixingCoeff_range X μ n) ⟨i, rfl⟩) measureReal_nonneg)

/-- Conditional probability $\phi$-mixing bound. -/
theorem abs_cond_sub_le_phiMixingCoeff {X : ℕ → Ω → α} {μ : Measure Ω} [IsFiniteMeasure μ]
    {i n : ℕ} {A B : Set Ω} (hA : MeasurableSet[processPastSigma X i] A) (hAm : MeasurableSet A)
    (hA0 : μ A ≠ 0) (hB : MeasurableSet[processFutureSigma X (i + n)] B) :
    |(μ[|A]).real B - μ.real B| ≤ phiMixingCoeff X μ n :=
  (cond_measureReal_eq_div μ hAm ▸ le_phiMixing_of_pos (μ := μ) hA
    (ENNReal.toReal_pos hA0 (measure_ne_top μ A)) hB).trans
    (le_csSup (bddAbove_phiMixingCoeff_range X μ n) ⟨i, rfl⟩)

/-- Division-free $\psi$-mixing discrepancy bound (valid even when `μ A = 0` or `μ B = 0`). -/
theorem abs_measureReal_inter_sub_mul_le_psiMixingCoeff {X : ℕ → Ω → α} {μ : Measure Ω}
    [IsFiniteMeasure μ] {i n : ℕ} {A B : Set Ω} (hψ : psiMixingCoeff X μ n < ⊤)
    (hA : MeasurableSet[processPastSigma X i] A)
    (hB : MeasurableSet[processFutureSigma X (i + n)] B) :
    |μ.real (A ∩ B) - μ.real A * μ.real B| ≤
      (psiMixingCoeff X μ n).toReal * μ.real A * μ.real B := by
  by_cases hA0 : μ A = 0
  · simp [measureReal_def, hA0, measure_mono_null Set.inter_subset_left hA0]
  by_cases hB0 : μ B = 0
  · simp [measureReal_def, hB0, measure_mono_null Set.inter_subset_right hB0]
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have hBpos : 0 < μ.real B := ENNReal.toReal_pos hB0 (measure_ne_top μ B)
  have hle : |μ.real (A ∩ B) / (μ.real A * μ.real B) - 1| ≤ (psiMixingCoeff X μ n).toReal := by
    have h1 := ENNReal.toReal_mono hψ.ne (le_psiMixingCoeff hA hA0 hB hB0)
    rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h1
  have hmul : μ.real (A ∩ B) - μ.real A * μ.real B =
      (μ.real (A ∩ B) / (μ.real A * μ.real B) - 1) * (μ.real A * μ.real B) := by field_simp
  rw [hmul, abs_mul, abs_of_pos (mul_pos hApos hBpos)]
  exact (mul_le_mul_of_nonneg_right hle (mul_pos hApos hBpos).le).trans_eq (by ring)

/-- Multiplicative upper $\psi$-mixing bound. -/
theorem measureReal_inter_le_psiMixingCoeff_mul {X : ℕ → Ω → α} {μ : Measure Ω}
    [IsFiniteMeasure μ] {i n : ℕ} {A B : Set Ω} (hψ : psiMixingCoeff X μ n < ⊤)
    (hA : MeasurableSet[processPastSigma X i] A)
    (hB : MeasurableSet[processFutureSigma X (i + n)] B) :
    μ.real (A ∩ B) ≤ ((psiMixingCoeff X μ n).toReal + 1) * μ.real A * μ.real B := by
  linarith [(abs_le.mp (abs_measureReal_inter_sub_mul_le_psiMixingCoeff hψ hA hB)).2]

/-- Multiplicative lower $\psi$-mixing bound. -/
theorem le_measureReal_inter_psiMixingCoeff_mul {X : ℕ → Ω → α} {μ : Measure Ω}
    [IsFiniteMeasure μ] {i n : ℕ} {A B : Set Ω} (hψ : psiMixingCoeff X μ n < ⊤)
    (hA : MeasurableSet[processPastSigma X i] A)
    (hB : MeasurableSet[processFutureSigma X (i + n)] B) :
    (1 - (psiMixingCoeff X μ n).toReal) * μ.real A * μ.real B ≤ μ.real (A ∩ B) := by
  linarith [(abs_le.mp (abs_measureReal_inter_sub_mul_le_psiMixingCoeff hψ hA hB)).1]

/-- Conditional probability $\psi$-mixing upper bound. -/
theorem cond_measureReal_le_psiMixingCoeff_mul {X : ℕ → Ω → α} {μ : Measure Ω}
    [IsFiniteMeasure μ] {i n : ℕ} {A B : Set Ω} (hψ : psiMixingCoeff X μ n < ⊤)
    (hA : MeasurableSet[processPastSigma X i] A) (hAm : MeasurableSet A)
    (hB : MeasurableSet[processFutureSigma X (i + n)] B) :
    (μ[|A]).real B ≤ ((psiMixingCoeff X μ n).toReal + 1) * μ.real B := by
  by_cases hA0 : μ A = 0
  · rw [cond_eq_zero_of_meas_eq_zero hA0]
    simp only [FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, measureReal_def]
    exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  · have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
    rw [cond_measureReal_eq_div μ hAm, div_le_iff₀ hApos]
    exact (measureReal_inter_le_psiMixingCoeff_mul hψ hA hB).trans_eq (by ring)

/-- Forward bridge to `ProbabilityTheory.IsPsiMixing`: when `psiMixingCoeff X μ n < ⊤` for all
positive lags `1 ≤ n`, `X` satisfies `IsPsiMixing X μ (fun n ↦ (psiMixingCoeff X μ n).toReal)`. -/
theorem isPsiMixing_of_forall_psiMixingCoeff_lt_top {X : ℕ → Ω → α} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hlt : ∀ n : ℕ, 1 ≤ n → psiMixingCoeff X μ n < ⊤) :
    IsPsiMixing X μ (fun n ↦ (psiMixingCoeff X μ n).toReal) := by
  rw [isPsiMixing_iff]
  intro a b c d _ hbc _ A B hA hB
  have hA' : MeasurableSet[processPastSigma X b] A :=
    (processPastSigma_eq_blockSigma X b ▸ TauCeti.Probability.blockSigma_mono
      (Set.Icc_subset_Icc_left (Nat.zero_le a))) A hA
  have hB' : MeasurableSet[processFutureSigma X (b + (c - b))] B := by
    rw [show b + (c - b) = c by omega]
    exact ((TauCeti.Probability.blockSigma_le_iff (Z := X) (S := Set.Icc c d)
      (m := processFutureSigma X c)).mpr fun _ hk ↦
        measurable_processFutureSigma_of_le X hk.1) B hB
  exact abs_measureReal_inter_sub_mul_le_psiMixingCoeff (hlt (c - b) (by omega)) hA' hB'

private lemma exists_blockSigma_measure_symmDiff_lt {X : ℕ → Ω → α} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hX : ∀ k, Measurable (X k)) (c : ℕ) {B : Set Ω}
    (hB : MeasurableSet[processFutureSigma X c] B) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ d ≥ c, ∃ B' : Set Ω,
      MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc c d)] B' ∧
        μ (symmDiff B B') < ε := by
  let P : Set Ω → Prop := fun s ↦ MeasurableSet[processFutureSigma X c] s ∧
    ∀ δ : ℝ≥0∞, 0 < δ → ∃ d ≥ c, ∃ t : Set Ω,
      MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc c d)] t ∧ μ (symmDiff s t) < δ
  let 𝓜 : MeasurableSpace Ω :=
    { MeasurableSet' := P
      measurableSet_empty := ⟨@MeasurableSet.empty _ (processFutureSigma X c), fun _ hδ ↦
        ⟨c, le_rfl, ∅, @MeasurableSet.empty _ (TauCeti.Probability.blockSigma X (Set.Icc c c)),
          by simp [hδ]⟩⟩
      measurableSet_compl := fun s ⟨hs1, hs2⟩ ↦ ⟨hs1.compl, fun δ hδ ↦
        let ⟨d, hdc, t, ht, hlt⟩ := hs2 δ hδ
        ⟨d, hdc, tᶜ, ht.compl, by simpa [compl_symmDiff_compl] using hlt⟩⟩
      measurableSet_iUnion := fun f hf ↦ ⟨MeasurableSet.iUnion fun k ↦ (hf k).1, fun δ hδ ↦ by
        have hfm : ∀ k, MeasurableSet (f k) := fun k ↦
          processFutureSigma_le_ambient (fun k _ ↦ hX k) _ (hf k).1
        let δ' : ℝ≥0∞ := min δ 1
        have hδ'pos : 0 < δ' := lt_min hδ zero_lt_one
        have hδ'le : δ' ≤ δ := min_le_left δ 1
        have hδ'top : δ' ≠ ⊤ := (min_le_right δ 1).trans_lt ENNReal.one_lt_top |>.ne
        have hhalf_lt : δ' / 2 < δ' := ENNReal.half_lt_self hδ'pos.ne' hδ'top
        by_cases hUle : μ (⋃ k, f k) ≤ δ' / 2
        · refine ⟨c, le_rfl, ∅,
            @MeasurableSet.empty _ (TauCeti.Probability.blockSigma X (Set.Icc c c)), ?_⟩
          rw [show symmDiff (⋃ k, f k) ∅ = ⋃ k, f k by simp [symmDiff_def]]
          exact hUle.trans_lt (hhalf_lt.trans_le hδ'le)
        · have hUgt : δ' / 2 < μ (⋃ k, f k) := lt_of_not_ge hUle
          have hsub_lt : μ (⋃ k, f k) - δ' / 2 < μ (⋃ k, f k) :=
            ENNReal.sub_lt_self (measure_ne_top μ _)
              ((ENNReal.half_pos hδ'pos.ne').trans hUgt).ne'
              (ENNReal.half_pos hδ'pos.ne').ne'
          let S : ℕ → Set Ω := fun N ↦ ⋃ k ∈ Finset.range N, f k
          have hSmono : Monotone S := fun _ _ h ↦ Set.biUnion_subset_biUnion_left
            (Finset.range_mono h)
          have hSU : (⋃ N, S N) = ⋃ k, f k := Set.Subset.antisymm
            (Set.iUnion_subset fun _ ↦ Set.iUnion₂_subset fun _ _ ↦ Set.subset_iUnion f _)
            (Set.iUnion_subset fun k _ hx ↦ Set.mem_iUnion.mpr ⟨k + 1,
              Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self k)) hx⟩)
          have htend : Tendsto (fun N ↦ μ (S N)) atTop (𝓝 (μ (⋃ k, f k))) :=
            hSU ▸ tendsto_measure_iUnion_atTop (μ := μ) hSmono
          obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 htend).1 _ hsub_lt)
          have hN0 : N ≠ 0 := by
            rintro rfl
            have hS0 : S 0 = ∅ := by simp [S]
            have h0 := hN 0 le_rfl
            rw [hS0, measure_empty] at h0
            exact not_lt_of_ge zero_le h0
          have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
          have hS_sub : S N ⊆ ⋃ k, f k := Set.iUnion₂_subset fun k _ ↦ Set.subset_iUnion f k
          have hS_meas : MeasurableSet (S N) :=
            MeasurableSet.biUnion (Finset.countable_toSet (Finset.range N)) fun k _ ↦ hfm k
          have hhalf_top : δ' / 2 ≠ ⊤ := ENNReal.div_ne_top hδ'top (by norm_num)
          have hdiff_lt : μ ((⋃ k, f k) \ S N) < δ' / 2 := by
            rw [measure_sdiff hS_sub hS_meas.nullMeasurableSet (measure_ne_top μ (S N))]
            have hUtop : μ (⋃ k, f k) ≠ ⊤ := measure_ne_top μ _
            have h1r := ENNReal.toReal_strict_mono (measure_ne_top μ (S N)) (hN N le_rfl)
            rw [ENNReal.toReal_sub_of_le hUgt.le hUtop] at h1r
            refine (ENNReal.toReal_lt_toReal (ENNReal.sub_ne_top hUtop) hhalf_top).mp ?_
            rw [ENNReal.toReal_sub_of_le (measure_mono hS_sub) hUtop]
            linarith
          have hδk : 0 < δ' / (2 * (N : ℝ≥0∞)) :=
            ENNReal.div_pos hδ'pos.ne' (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
              (ENNReal.natCast_ne_top N))
          choose dk hdk tk htk ht_lt using fun k : ℕ ↦ (hf k).2 (δ' / (2 * (N : ℝ≥0∞))) hδk
          let d := max c ((Finset.range N).sup dk)
          let t := ⋃ k ∈ Finset.range N, tk k
          have ht_meas : MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc c d)] t :=
            MeasurableSet.biUnion (Finset.countable_toSet (Finset.range N)) fun k hk ↦
              TauCeti.Probability.blockSigma_mono (Set.Icc_subset_Icc_right
                ((Finset.le_sup hk).trans (le_max_right c _))) _ (htk k)
          have hsub_sd : symmDiff (⋃ k, f k) t ⊆ ((⋃ k, f k) \ S N) ∪
              (⋃ k ∈ Finset.range N, symmDiff (f k) (tk k)) := by
            rintro x (⟨hxU, hxt⟩ | ⟨hxt, hxU⟩)
            · by_cases hxS : x ∈ S N
              · obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hxS
                exact Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk, Or.inl ⟨hxk, fun htk' ↦
                  hxt (Set.mem_iUnion₂.mpr ⟨k, hk, htk'⟩)⟩⟩)
              · exact Or.inl ⟨hxU, hxS⟩
            · obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hxt
              exact Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk, Or.inr ⟨hxk, fun hfk ↦
                hxU (Set.mem_iUnion.mpr ⟨k, hfk⟩)⟩⟩)
          have hsum_lt : (∑ k ∈ Finset.range N, μ (symmDiff (f k) (tk k))) < δ' / 2 := by
            have hq_top : δ' / (2 * (N : ℝ≥0∞)) ≠ ⊤ :=
              ENNReal.div_ne_top hδ'top
                (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hN0))
            have hsum_top : (∑ k ∈ Finset.range N, μ (symmDiff (f k) (tk k))) ≠ ⊤ :=
              ENNReal.sum_ne_top.mpr fun k _ ↦ measure_ne_top μ _
            refine (ENNReal.toReal_lt_toReal hsum_top hhalf_top).mp ?_
            rw [ENNReal.toReal_sum (fun k _ ↦ measure_ne_top μ _)]
            have hle_sum : (∑ k ∈ Finset.range N, (μ (symmDiff (f k) (tk k))).toReal) <
                ∑ _k ∈ Finset.range N, (δ' / (2 * (N : ℝ≥0∞))).toReal :=
              Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hNpos⟩ fun k _ ↦
                ENNReal.toReal_strict_mono hq_top (ht_lt k)
            refine hle_sum.trans_eq ?_
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.toReal_div,
              ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
            have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
            field_simp
          refine ⟨d, le_max_left c _, t, ht_meas, ((measure_mono hsub_sd).trans
            (measure_union_le _ _)).trans_lt ?_⟩
          refine ((ENNReal.add_lt_add hdiff_lt ((measure_biUnion_finset_le _ _).trans_lt
            hsum_lt)).trans_eq ?_).trans_le hδ'le
          exact ENNReal.add_halves δ'⟩ }
  exact (((processFutureSigma_le_iff (X := X) (m := c) (m' := 𝓜)).mpr fun k hck s hs ↦
    show P (X k ⁻¹' s) from
      ⟨measurable_processFutureSigma_of_le X hck hs, fun δ hδ ↦ ⟨k, hck, X k ⁻¹' s,
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) (S := Set.Icc c k)
          ⟨hck, le_rfl⟩) hs, by simp [hδ]⟩⟩)
    B hB).2 ε hε

private lemma abs_measureReal_sub_le_symmDiff {μ : Measure Ω} [IsFiniteMeasure μ]
    {s t : Set Ω} : |μ.real s - μ.real t| ≤ (μ (symmDiff s t)).toReal := by
  classical
  rw [abs_sub_le_iff]; refine ⟨?_, ?_⟩
  · have h1 : s ⊆ t ∪ symmDiff s t := fun x hx ↦
      if h : x ∈ t then Or.inl h else Or.inr (Or.inl ⟨hx, h⟩)
    linarith [(measureReal_mono h1 (measure_ne_top μ _)).trans
      (measureReal_union_le (μ := μ) t (symmDiff s t)), measureReal_def μ (symmDiff s t)]
  · have h2 : t ⊆ s ∪ symmDiff s t := fun x hx ↦
      if h : x ∈ s then Or.inl h else Or.inr (Or.inr ⟨hx, h⟩)
    linarith [(measureReal_mono h2 (measure_ne_top μ _)).trans
      (measureReal_union_le (μ := μ) s (symmDiff s t)), measureReal_def μ (symmDiff s t)]

/-- Reverse bridge from `ProbabilityTheory.IsPsiMixing`: if every coordinate `X k` is
measurable and `IsPsiMixing X μ ψ`, then `psiMixingCoeff X μ n ≤ ENNReal.ofReal (ψ n)` for
all positive lags `1 ≤ n`. -/
theorem psiMixingCoeff_le_of_isPsiMixing {X : ℕ → Ω → α} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX : ∀ k, Measurable (X k)) {ψ : ℕ → ℝ} (hmix : IsPsiMixing X μ ψ)
    {n : ℕ} (hn : 1 ≤ n) : psiMixingCoeff X μ n ≤ ENNReal.ofReal (ψ n) := by
  simp only [psiMixingCoeff_def, iSup_le_iff]; intro i A hA hA0 B hB hB0
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have hBpos : 0 < μ.real B := ENNReal.toReal_pos hB0 (measure_ne_top μ B)
  have hA' : MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc 0 i)] A :=
    processPastSigma_eq_blockSigma X i ▸ hA
  have hmain : |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ ψ n * μ.real A * μ.real B := by
    have hε : ∀ m : ℕ, 0 < (ENNReal.ofReal ((1 : ℝ) / (m + 1))) := fun m ↦
      ENNReal.ofReal_pos.mpr (by positivity)
    choose dm hdm Bm hBm hlt using fun m : ℕ ↦
      exists_blockSigma_measure_symmDiff_lt (μ := μ) hX (i + n) hB (hε m)
    have hbd : ∀ m : ℕ, |μ.real (A ∩ B) - μ.real A * μ.real B| ≤
        ψ n * μ.real A * μ.real B + (1 + |ψ n| * μ.real A + μ.real A) / ((m : ℝ) + 1) := by
      intro m
      have hm_lt : (μ (symmDiff B (Bm m))).toReal < 1 / ((m : ℝ) + 1) :=
        (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hlt m)).trans_eq
          (ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) by positivity))
      have hB_sub : |μ.real B - μ.real (Bm m)| ≤ (μ (symmDiff B (Bm m))).toReal :=
        abs_measureReal_sub_le_symmDiff
      have hAB_sd : symmDiff (A ∩ B) (A ∩ Bm m) ⊆ symmDiff B (Bm m) := by
        rintro x (⟨⟨hxA, hxB⟩, hnot⟩ | ⟨⟨hxA, hxBm⟩, hnot⟩)
        · exact Or.inl ⟨hxB, fun hxBm ↦ hnot ⟨hxA, hxBm⟩⟩
        · exact Or.inr ⟨hxBm, fun hxB ↦ hnot ⟨hxA, hxB⟩⟩
      have hAB_sub : |μ.real (A ∩ B) - μ.real (A ∩ Bm m)| ≤ (μ (symmDiff B (Bm m))).toReal :=
        abs_measureReal_sub_le_symmDiff.trans
          (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hAB_sd))
      have hmix_m := isPsiMixing_iff.mp hmix (Nat.zero_le i) (by omega : i < i + n) (hdm m)
        hA' (hBm m)
      rw [show i + n - i = n by omega] at hmix_m
      have h1 : |μ.real (A ∩ B) - μ.real A * μ.real B| ≤
          |μ.real (A ∩ Bm m) - μ.real A * μ.real (Bm m)| +
            |μ.real (A ∩ B) - μ.real (A ∩ Bm m)| +
            μ.real A * |μ.real B - μ.real (Bm m)| := by
        have hid : μ.real (A ∩ B) - μ.real A * μ.real B =
            (μ.real (A ∩ Bm m) - μ.real A * μ.real (Bm m)) +
              (μ.real (A ∩ B) - μ.real (A ∩ Bm m)) -
              μ.real A * (μ.real B - μ.real (Bm m)) := by ring
        rw [hid]
        calc |(μ.real (A ∩ Bm m) - μ.real A * μ.real (Bm m)) +
              (μ.real (A ∩ B) - μ.real (A ∩ Bm m)) - μ.real A * (μ.real B - μ.real (Bm m))|
            ≤ |(μ.real (A ∩ Bm m) - μ.real A * μ.real (Bm m)) +
                (μ.real (A ∩ B) - μ.real (A ∩ Bm m))| +
                |μ.real A * (μ.real B - μ.real (Bm m))| := abs_sub _ _
          _ ≤ |μ.real (A ∩ Bm m) - μ.real A * μ.real (Bm m)| +
                |μ.real (A ∩ B) - μ.real (A ∩ Bm m)| +
                μ.real A * |μ.real B - μ.real (Bm m)| := by
                rw [abs_mul, abs_of_nonneg measureReal_nonneg]
                exact add_le_add (abs_add_le _ _) le_rfl
      have h2 : ψ n * μ.real A * μ.real (Bm m) ≤
          ψ n * μ.real A * μ.real B + |ψ n| * μ.real A / ((m : ℝ) + 1) := by
        have hd : |ψ n * μ.real A * (μ.real (Bm m) - μ.real B)| ≤
            |ψ n| * μ.real A / ((m : ℝ) + 1) := by
          rw [abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg, abs_sub_comm]
          exact (mul_le_mul_of_nonneg_left (hB_sub.trans hm_lt.le) (by positivity)).trans_eq
            (by ring)
        linarith [(abs_le.mp hd).2]
      calc |μ.real (A ∩ B) - μ.real A * μ.real B|
          ≤ ψ n * μ.real A * μ.real (Bm m) + 1 / ((m : ℝ) + 1) +
              μ.real A * (1 / ((m : ℝ) + 1)) := by
              nlinarith [hAB_sub, hB_sub, hm_lt, measureReal_nonneg (μ := μ) (s := A)]
        _ ≤ ψ n * μ.real A * μ.real B + (1 + |ψ n| * μ.real A + μ.real A) / ((m : ℝ) + 1) := by
              linarith [show (1 : ℝ) / ((m : ℝ) + 1) + μ.real A * (1 / ((m : ℝ) + 1)) +
                |ψ n| * μ.real A / ((m : ℝ) + 1) =
                (1 + |ψ n| * μ.real A + μ.real A) / ((m : ℝ) + 1) from by ring]
    have htend : Tendsto (fun m : ℕ ↦ ψ n * μ.real A * μ.real B +
        (1 + |ψ n| * μ.real A + μ.real A) / ((m : ℝ) + 1)) atTop
        (𝓝 (ψ n * μ.real A * μ.real B + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa only [add_zero] using le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbd
  refine ENNReal.ofReal_le_ofReal ?_
  have hmul : μ.real (A ∩ B) / (μ.real A * μ.real B) - 1 =
      (μ.real (A ∩ B) - μ.real A * μ.real B) / (μ.real A * μ.real B) := by field_simp
  rw [hmul, abs_div, abs_of_pos (mul_pos hApos hBpos), div_le_iff₀ (mul_pos hApos hBpos)]
  exact hmain.trans_eq (by ring)

/-- Every `IsPsiMixing X μ ψ` process with measurable coordinates and `ψ (n + 1) → 0` satisfies
`IsProcessPsiMixing X μ`. -/
theorem isProcessPsiMixing_of_isPsiMixing {X : ℕ → Ω → α} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX : ∀ k, Measurable (X k)) {ψ : ℕ → ℝ} (hmix : IsPsiMixing X μ ψ)
    (htend : Tendsto (fun n ↦ ψ (n + 1)) atTop (𝓝 0)) : IsProcessPsiMixing X μ := by
  rw [isProcessPsiMixing_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp htend)
    (fun _ ↦ bot_le) fun n ↦ psiMixingCoeff_le_of_isPsiMixing hX hmix (Nat.succ_pos n)
end MixingInequalities
section InfinitePiWitness
variable {α : Type*} [MeasurableSpace α]
private lemma measure_inter_infinitePi_eq_mul (ν : Measure α) [IsProbabilityMeasure ν]
    {i n : ℕ} (_hn : 1 ≤ n) {A B : Set (ℕ → α)}
    (hA : MeasurableSet[processPastSigma (fun k (y : ℕ → α) ↦ y k) i] A)
    (hB : MeasurableSet[processFutureSigma (fun k (y : ℕ → α) ↦ y k) (i + n)] B) :
    (Measure.infinitePi fun _ : ℕ ↦ ν) (A ∩ B) =
      (Measure.infinitePi fun _ : ℕ ↦ ν) A * (Measure.infinitePi fun _ : ℕ ↦ ν) B := by
  have hind : iIndepFun (fun k (y : ℕ → α) ↦ y k) (Measure.infinitePi fun _ : ℕ ↦ ν) := by
    simpa using iIndepFun_infinitePi (X := fun _ (x : α) ↦ x) fun _ ↦ measurable_id
  have hdisj : Disjoint (Set.Iic i) (Set.Ici (i + n)) := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [Set.mem_Iic, Set.mem_Ici] at h1 h2; omega
  have h1 : processPastSigma (fun k (y : ℕ → α) ↦ y k) i =
      ⨆ k ∈ Set.Iic i, MeasurableSpace.comap (fun y : ℕ → α ↦ y k) inferInstance :=
    le_antisymm
      (processPastSigma_le_iff.mpr fun k hk ↦ (comap_measurable _).mono
        (le_biSup (fun j : ℕ ↦ MeasurableSpace.comap (fun y : ℕ → α ↦ y j) inferInstance) hk)
        le_rfl)
      (iSup₂_le fun k hk ↦ (measurable_processPastSigma_of_le (fun m (y : ℕ → α) ↦ y m)
        hk).comap_le)
  have h2 : processFutureSigma (fun k (y : ℕ → α) ↦ y k) (i + n) =
      ⨆ k ∈ Set.Ici (i + n), MeasurableSpace.comap (fun y : ℕ → α ↦ y k) inferInstance := by
    rw [processFutureSigma_eq_tailFamily, TauCeti.Probability.tailFamily_eq_iSup_comap]
    simp only [iSup_subtype, Set.mem_Ici]
  have hindep : Indep (processPastSigma (fun k (y : ℕ → α) ↦ y k) i)
      (processFutureSigma (fun k (y : ℕ → α) ↦ y k) (i + n))
      (Measure.infinitePi fun _ : ℕ ↦ ν) := by
    rw [h1, h2]; exact indep_iSup_of_disjoint (fun k ↦ (measurable_pi_apply k).comap_le) hind hdisj
  simpa using hindep A B hA hB

/-- Positive-lag $\phi$-mixing coefficients vanish for `Measure.infinitePi fun _ ↦ ν`. -/
theorem phiMixingCoeff_infinitePi_eq_zero (ν : Measure α) [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 1 ≤ n) :
    phiMixingCoeff (fun k (y : ℕ → α) ↦ y k) (Measure.infinitePi fun _ : ℕ ↦ ν) n = 0 :=
  natProcessPhiMixing_eq_zero_of_iIndepFun (fun k ↦ measurable_pi_apply k)
    (by simpa using iIndepFun_infinitePi (X := fun _ (x : α) ↦ x) fun _ ↦ measurable_id) hn

/-- Positive-lag $\psi$-mixing coefficients vanish for `Measure.infinitePi fun _ ↦ ν`. -/
theorem psiMixingCoeff_infinitePi_eq_zero (ν : Measure α) [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 1 ≤ n) :
    psiMixingCoeff (fun k (y : ℕ → α) ↦ y k) (Measure.infinitePi fun _ : ℕ ↦ ν) n = 0 := by
  let μ := Measure.infinitePi fun _ : ℕ ↦ ν
  refine le_antisymm ?_ bot_le; simp only [psiMixingCoeff_def, iSup_le_iff]
  intro i A hA hA0 B hB hB0
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have hBpos : 0 < μ.real B := ENNReal.toReal_pos hB0 (measure_ne_top μ B)
  rw [measureReal_def, measure_inter_infinitePi_eq_mul ν hn hA hB, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, div_self (mul_pos hApos hBpos).ne', sub_self,
    abs_zero, ENNReal.ofReal_zero]

/-- Every i.i.d. product probability measure `Measure.infinitePi fun _ ↦ ν` is $\psi$-mixing. -/
theorem isProcessPsiMixing_infinitePi (ν : Measure α) [IsProbabilityMeasure ν] :
    IsProcessPsiMixing (fun k (y : ℕ → α) ↦ y k) (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  rw [isProcessPsiMixing_iff]; simp_rw [psiMixingCoeff_infinitePi_eq_zero ν (Nat.succ_pos _)]
  exact tendsto_const_nhds

/-- Every i.i.d. product probability measure `Measure.infinitePi fun _ ↦ ν` is summably
$\phi$-mixing. -/
theorem isSummableProcessPhiMixing_infinitePi (ν : Measure α) [IsProbabilityMeasure ν] :
    IsSummableProcessPhiMixing (fun k (y : ℕ → α) ↦ y k) (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  refine ⟨(isProcessPsiMixing_infinitePi ν).isProcessPhiMixing, ?_⟩
  simp_rw [phiMixingCoeff_infinitePi_eq_zero ν (Nat.succ_pos _)]; exact summable_zero
end InfinitePiWitness
end ProbabilityTheory

/-! ### Symbolic cylinders on sequence space `ℕ → α` -/

namespace SymbolicDynamics
section Cylinders
variable {α : Type*}
/-- Word cylinder `[w] = PiNat.wordCylinder (List.ofFn w)` of length `n`. -/
def wordCylinder {n : ℕ} (w : Fin n → α) : Set (ℕ → α) := PiNat.wordCylinder (List.ofFn w)

/-- Definitional unfolding of `SymbolicDynamics.wordCylinder`. -/
lemma wordCylinder_def {n : ℕ} (w : Fin n → α) :
    wordCylinder w = PiNat.wordCylinder (List.ofFn w) := by rfl

/-- Bridge between `SymbolicDynamics.wordCylinder` and `PiNat.wordCylinder`. -/
lemma wordCylinder_eq_PiNat_wordCylinder {n : ℕ} (w : Fin n → α) :
    wordCylinder w = PiNat.wordCylinder (List.ofFn w) := by rfl

/-- Membership characterization of `SymbolicDynamics.wordCylinder`. -/
@[simp, grind =] lemma mem_wordCylinder_iff {n : ℕ} {w : Fin n → α} {y : ℕ → α} :
    y ∈ wordCylinder w ↔ ∀ i : Fin n, y i.val = w i := by
  rw [wordCylinder_def, PiNat.mem_wordCylinder_iff]
  exact ⟨fun h i ↦ by simpa using h i.val (by simp),
    fun h i hi ↦ by simp only [List.length_ofFn] at hi; simpa using h ⟨i, hi⟩⟩

/-- Length-`0` word cylinder equals `Set.univ`. -/
@[simp] lemma wordCylinder_zero (w : Fin 0 → α) : wordCylinder w = Set.univ := by
  rw [wordCylinder_def, List.ofFn_zero, PiNat.wordCylinder_nil]

/-- Prefix cylinder of length `n` around `x : ℕ → α`, defined via `FullShift.cylinder`. -/
def prefixCylinder (x : ℕ → α) (n : ℕ) : Set (ℕ → α) := FullShift.cylinder (Finset.range n) x

/-- Definitional unfolding of `SymbolicDynamics.prefixCylinder`. -/
lemma prefixCylinder_def (x : ℕ → α) (n : ℕ) :
    prefixCylinder x n = FullShift.cylinder (Finset.range n) x := by rfl

/-- Membership characterization of `SymbolicDynamics.prefixCylinder`. -/
@[simp, grind =] lemma mem_prefixCylinder_iff {x y : ℕ → α} {n : ℕ} :
    y ∈ prefixCylinder x n ↔ ∀ i < n, y i = x i := by
  simp only [prefixCylinder_def, FullShift.mem_cylinder, Finset.mem_range]

/-- `wordCylinder` of the length-`n` prefix of `x` coincides with `prefixCylinder x n`. -/
lemma wordCylinder_eq_prefixCylinder (x : ℕ → α) (n : ℕ) :
    wordCylinder (fun i : Fin n ↦ x i.val) = prefixCylinder x n := by
  ext y; simp only [mem_wordCylinder_iff, mem_prefixCylinder_iff]
  exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.val i.isLt⟩

/-- Bridge between `prefixCylinder x n` and `PiNat.wordCylinder (PiNat.res x n).reverse`. -/
lemma prefixCylinder_eq_PiNat_wordCylinder_reverse_res (x : ℕ → α) (n : ℕ) :
    prefixCylinder x n = PiNat.wordCylinder (PiNat.res x n).reverse := by
  rw [← wordCylinder_eq_prefixCylinder, wordCylinder_eq_PiNat_wordCylinder, PiNat.reverse_res]

/-- Suffix cylinder matching the last `min k n` letters of the `n`-prefix of `x`. -/
def suffixCylinder (x : ℕ → α) (n k : ℕ) : Set (ℕ → α) :=
  {y | ∀ i : Fin (min k n), y i.val = x (n - min k n + i.val)}

/-- Definitional unfolding of `SymbolicDynamics.suffixCylinder`. -/
lemma suffixCylinder_def (x : ℕ → α) (n k : ℕ) :
    suffixCylinder x n k = {y | ∀ i : Fin (min k n), y i.val = x (n - min k n + i.val)} := by rfl

/-- Membership characterization of `SymbolicDynamics.suffixCylinder`. -/
@[simp, grind =] lemma mem_suffixCylinder_iff {x y : ℕ → α} {n k : ℕ} :
    y ∈ suffixCylinder x n k ↔ ∀ i : Fin (min k n), y i.val = x (n - min k n + i.val) := by
  exact Iff.rfl

/-- Shifting by `n - min k n` maps the prefix word cylinder into `suffixCylinder x n k`. -/
lemma wordCylinder_subset_preimage_shift_suffixCylinder (x : ℕ → α) (n k : ℕ) :
    wordCylinder (fun i : Fin n ↦ x i.val) ⊆
      (TauCeti.Probability.shift α)^[n - min k n] ⁻¹' suffixCylinder x n k := by
  intro y hy
  simp only [Set.mem_preimage, mem_suffixCylinder_iff, TauCeti.Probability.shift_iterate_apply]
  intro i; have hi_lt : i.val < min k n := i.isLt; have hmin : min k n ≤ n := Nat.min_le_right k n
  have hlt : i.val + (n - min k n) < n := by omega
  rw [mem_wordCylinder_iff.mp hy ⟨i.val + (n - min k n), hlt⟩]; dsimp only; congr 1; omega

/-- Shifting by `n - min k n` maps `prefixCylinder x n` into `suffixCylinder x n k`. -/
lemma prefixCylinder_subset_preimage_shift_suffixCylinder (x : ℕ → α) (n k : ℕ) :
    prefixCylinder x n ⊆
      (TauCeti.Probability.shift α)^[n - min k n] ⁻¹' suffixCylinder x n k := by
  rw [← wordCylinder_eq_prefixCylinder]
  exact wordCylinder_subset_preimage_shift_suffixCylinder x n k
variable [MeasurableSpace α] [MeasurableSingletonClass α]
/-- Every `wordCylinder w` is measurable in `ℕ → α`. -/
lemma measurableSet_wordCylinder {n : ℕ} (w : Fin n → α) : MeasurableSet (wordCylinder w) :=
  PiNat.measurableSet_wordCylinder (List.ofFn w)

/-- Every `prefixCylinder x n` is measurable in `ℕ → α`. -/
lemma measurableSet_prefixCylinder (x : ℕ → α) (n : ℕ) : MeasurableSet (prefixCylinder x n) :=
  (wordCylinder_eq_prefixCylinder x n).symm ▸ measurableSet_wordCylinder _

/-- Every `suffixCylinder x n k` is measurable in `ℕ → α`. -/
lemma measurableSet_suffixCylinder (x : ℕ → α) (n k : ℕ) :
    MeasurableSet (suffixCylinder x n k) := by
  have heq : suffixCylinder x n k =
      ⋂ i : Fin (min k n), (fun y : ℕ → α ↦ y i.val) ⁻¹' {x (n - min k n + i.val)} := by
    ext y; simp [mem_suffixCylinder_iff]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i.val) (measurableSet_singleton _)
end Cylinders
end SymbolicDynamics


/-! ### Path-space cylinder measurability, hitting times, shortest return, and decay -/

namespace ProbabilityTheory
section CylinderAndHittingTime
variable {α : Type*}
/-- First positive hitting time `inf {k ≥ 1 | (shift α)^[k] y ∈ A}` in `ℕ∞`. -/
def hittingTime (A : Set (ℕ → α)) (y : ℕ → α) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | 1 ≤ k ∧ (TauCeti.Probability.shift α)^[k] y ∈ A})

/-- Definitional unfolding of `ProbabilityTheory.hittingTime`. -/
lemma hittingTime_def (A : Set (ℕ → α)) (y : ℕ → α) : hittingTime A y = sInf ((Nat.cast : ℕ → ℕ∞) ''
    {k : ℕ | 1 ≤ k ∧ (TauCeti.Probability.shift α)^[k] y ∈ A}) := by rfl

private lemma exists_mem_of_hittingTime_ne_top {A : Set (ℕ → α)} {y : ℕ → α}
    (hne : hittingTime A y ≠ ⊤) :
    ∃ k : ℕ, 1 ≤ k ∧ (TauCeti.Probability.shift α)^[k] y ∈ A ∧ hittingTime A y = k := by
  let S : Set ℕ := {k : ℕ | 1 ≤ k ∧ (TauCeti.Probability.shift α)^[k] y ∈ A}
  have hdef : hittingTime A y = sInf ((Nat.cast : ℕ → ℕ∞) '' S) := rfl
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [hdef, Set.not_nonempty_iff_eq_empty.mp hempty, Set.image_empty, sInf_empty] at hne
    exact hne rfl
  have hmem := Nat.sInf_mem hS_ne
  refine ⟨sInf S, hmem.1, hmem.2, le_antisymm (hdef ▸ sInf_le ⟨sInf S, hmem, rfl⟩) ?_⟩
  rw [hdef]; refine le_sInf ?_; rintro _ ⟨j, hj, rfl⟩; exact Nat.cast_le.mpr (Nat.sInf_le hj)

/-- Every positive hitting time satisfies `1 ≤ hittingTime A y`. -/
lemma hittingTime_pos (A : Set (ℕ → α)) (y : ℕ → α) : 1 ≤ hittingTime A y := by
  rw [hittingTime_def]; refine le_sInf ?_; rintro _ ⟨k, ⟨hk, _⟩, rfl⟩; exact Nat.one_le_cast.mpr hk

/-- Characterization of `(k : ℕ∞) < hittingTime A y`: no hit occurs at steps `1, …, k`. -/
lemma hittingTime_gt_iff {A : Set (ℕ → α)} {y : ℕ → α} {k : ℕ} : (k : ℕ∞) < hittingTime A y ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ k → (TauCeti.Probability.shift α)^[j] y ∉ A := by
  rw [hittingTime_def, sInf_image, ← ENat.add_one_le_iff (ENat.natCast_ne_top k), ← Nat.cast_succ]
  simp only [le_iInf_iff, Set.mem_ofPred_eq, Nat.cast_le]
  exact ⟨fun h j hj1 hjk hjA ↦ by have := h j ⟨hj1, hjA⟩; omega,
    fun h j ⟨hj1, hjA⟩ ↦ by by_contra hlt; exact h j hj1 (by omega) hjA⟩

/-- Characterization of `hittingTime A y = (k : ℕ∞)`. -/
lemma hittingTime_eq_iff {A : Set (ℕ → α)} {y : ℕ → α} {k : ℕ} : hittingTime A y = (k : ℕ∞) ↔
      1 ≤ k ∧ (TauCeti.Probability.shift α)^[k] y ∈ A ∧
        ∀ j : ℕ, 1 ≤ j → j < k → (TauCeti.Probability.shift α)^[j] y ∉ A := by
  refine ⟨fun heq ↦ ?_, fun ⟨hk1, hkA, hprev⟩ ↦ ?_⟩
  · obtain ⟨m, hm1, hmA, hcast⟩ := exists_mem_of_hittingTime_ne_top (heq ▸ ENat.natCast_ne_top k)
    obtain rfl : m = k := Nat.cast_injective (hcast.symm.trans heq); exact ⟨hm1, hmA,
      fun j hj1 hjk ↦ (hittingTime_gt_iff.mp (heq ▸ Nat.cast_lt.mpr hjk)) j hj1 le_rfl⟩
  · refine le_antisymm (by rw [hittingTime_def]; exact sInf_le ⟨k, ⟨hk1, hkA⟩, rfl⟩) ?_
    rw [hittingTime_def]; refine le_sInf ?_; rintro _ ⟨j, ⟨hj1, hjA⟩, rfl⟩
    exact Nat.cast_le.mpr (not_lt.mp fun hlt ↦ hprev j hj1 hlt hjA)
variable [MeasurableSpace α]
/-- Every `wordCylinder w` of length `n` is `processPastSigma (n - 1)`-measurable. -/
lemma measurableSet_processPastSigma_wordCylinder [MeasurableSingletonClass α]
    {n : ℕ} (w : Fin n → α) : MeasurableSet[processPastSigma (fun k (y : ℕ → α) ↦ y k) (n - 1)]
      (SymbolicDynamics.wordCylinder w) := by
  rcases n with _ | m
  · rw [SymbolicDynamics.wordCylinder_zero]; exact MeasurableSet.univ
  · have heq : SymbolicDynamics.wordCylinder w =
        ⋂ i : Fin (m + 1), (fun y : ℕ → α ↦ y i.val) ⁻¹' {w i} := by
      ext y; simp [SymbolicDynamics.mem_wordCylinder_iff]
    rw [heq]; exact MeasurableSet.iInter fun i ↦ (measurable_processPastSigma_of_le
      (fun k (y : ℕ → α) ↦ y k) (Nat.lt_succ_iff.mp i.isLt)) (measurableSet_singleton (w i))

/-- `(shift α)^[m] ⁻¹' S` is measurable with respect to `processFutureSigma _ m`. -/
lemma measurableSet_processFutureSigma_preimage_shift (m : ℕ) {S : Set (ℕ → α)}
    (hS : MeasurableSet S) : MeasurableSet[processFutureSigma (fun k (y : ℕ → α) ↦ y k) m]
      ((TauCeti.Probability.shift α)^[m] ⁻¹' S) := by
  rw [processFutureSigma_coord_eq_comap_shift]; exact ⟨S, hS, rfl⟩

/-- Under a shift-preserving finite measure, prefix word cylinder measure ≤ suffix cylinder. -/
lemma measureReal_wordCylinder_le_suffixCylinder [MeasurableSingletonClass α]
    {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hmp : MeasurePreserving (TauCeti.Probability.shift α) μ μ) (x : ℕ → α) (n k : ℕ) :
    μ.real (SymbolicDynamics.wordCylinder fun i : Fin n ↦ x i.val) ≤
      μ.real (SymbolicDynamics.suffixCylinder x n k) :=
  (measureReal_mono (SymbolicDynamics.wordCylinder_subset_preimage_shift_suffixCylinder
    x n k)).trans_eq ((hmp.iterate (n - min k n)).measureReal_preimage
      (SymbolicDynamics.measurableSet_suffixCylinder x n k).nullMeasurableSet)

/-- For measurable `A`, `{y | (k : ℕ∞) < hittingTime A y}` is measurable. -/
lemma measurableSet_hittingTime_gt {A : Set (ℕ → α)} (hA : MeasurableSet A) (k : ℕ) :
    MeasurableSet {y | (k : ℕ∞) < hittingTime A y} := by
  have heq : {y | (k : ℕ∞) < hittingTime A y} =
      ⋂ j ∈ Finset.Icc 1 k, ((TauCeti.Probability.shift α)^[j] ⁻¹' A)ᶜ := by
    ext y; simp only [Set.mem_ofPred_eq, hittingTime_gt_iff, Set.mem_iInter, Finset.mem_Icc,
      Set.mem_compl_iff, Set.mem_preimage, and_imp]
  rw [heq]; exact MeasurableSet.biInter (Finset.countable_toSet (Finset.Icc 1 k)) fun j _ ↦
    (hA.preimage (TauCeti.Probability.measurable_shift_iterate j)).compl

/-- For measurable `A`, `{y | hittingTime A y = (k : ℕ∞)}` is measurable. -/
lemma measurableSet_hittingTime_eq {A : Set (ℕ → α)} (hA : MeasurableSet A) (k : ℕ) :
    MeasurableSet {y | hittingTime A y = (k : ℕ∞)} := by
  rcases k with _ | m
  · have hempty : {y | hittingTime A y = ((0 : ℕ) : ℕ∞)} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Nat.cast_zero, Set.mem_empty_iff_false, iff_false]
      exact fun h0 ↦ not_lt_of_ge (h0 ▸ hittingTime_pos A y) (by decide : (0 : ℕ∞) < 1)
    rw [hempty]; exact MeasurableSet.empty
  · have heq : {y | hittingTime A y = ((m + 1 : ℕ) : ℕ∞)} =
        ((TauCeti.Probability.shift α)^[m + 1] ⁻¹' A) ∩ {y | (m : ℕ∞) < hittingTime A y} := by
      ext y; simp only [Set.mem_ofPred_eq, hittingTime_eq_iff, Set.mem_inter_iff, Set.mem_preimage,
        hittingTime_gt_iff, Nat.le_add_left, true_and, Nat.lt_succ_iff]
    rw [heq]; exact (hA.preimage (TauCeti.Probability.measurable_shift_iterate (m + 1))).inter
      (measurableSet_hittingTime_gt hA m)

/-- `{y | k < hittingTime (wordCylinder w) y}` is `processPastSigma (n - 1 + k)`-measurable. -/
lemma measurableSet_processPastSigma_hittingTime_gt_wordCylinder [MeasurableSingletonClass α]
    {n : ℕ} (w : Fin n → α) (k : ℕ) :
    MeasurableSet[processPastSigma (fun m (y : ℕ → α) ↦ y m) (n - 1 + k)]
      {y | (k : ℕ∞) < hittingTime (SymbolicDynamics.wordCylinder w) y} := by
  have heq : {y | (k : ℕ∞) < hittingTime (SymbolicDynamics.wordCylinder w) y} =
      ⋂ j ∈ Finset.Icc 1 k, ⋃ i : Fin n, ((fun y : ℕ → α ↦ y (i.val + j)) ⁻¹' {w i})ᶜ := by
    ext y; simp only [Set.mem_ofPred_eq, hittingTime_gt_iff, Set.mem_iInter, Finset.mem_Icc,
      Set.mem_iUnion, Set.mem_compl_iff, Set.mem_preimage, SymbolicDynamics.mem_wordCylinder_iff,
      TauCeti.Probability.shift_iterate_apply, Set.mem_singleton_iff, not_forall, and_imp]
  rw [heq]; refine MeasurableSet.biInter (Finset.countable_toSet (Finset.Icc 1 k)) fun j hj ↦
    MeasurableSet.iUnion fun i ↦ ((measurable_processPastSigma_of_le (fun m (y : ℕ → α) ↦ y m)
      (by have := (Finset.mem_Icc.mp hj).2; have := i.isLt; omega))
      (measurableSet_singleton (w i))).compl

/-- **Kac union bound** for hitting times: `μ.real {y | hittingTime A y ≤ k} ≤ k * μ.real A`. -/
theorem measureReal_hittingTime_le_le {μ : Measure (ℕ → α)}
    (hmp : MeasurePreserving (TauCeti.Probability.shift α) μ μ)
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (k : ℕ) :
    μ.real {y | hittingTime A y ≤ (k : ℕ∞)} ≤ (k : ℝ) * μ.real A := by
  have heq : {y | hittingTime A y ≤ (k : ℕ∞)} =
      ⋃ j ∈ Finset.Icc 1 k, (TauCeti.Probability.shift α)^[j] ⁻¹' A := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, Set.mem_preimage]
    refine ⟨fun hle ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨j, hj1, hjA, hcast⟩ :=
        exists_mem_of_hittingTime_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle)
      exact ⟨j, ⟨hj1, Nat.cast_le.mp (hcast ▸ hle)⟩, hjA⟩
    · obtain ⟨j, ⟨hj1, hjk⟩, hjA⟩ := h; rw [hittingTime_def]
      exact (sInf_le (s := (Nat.cast : ℕ → ℕ∞) ''
        {m : ℕ | 1 ≤ m ∧ (TauCeti.Probability.shift α)^[m] y ∈ A})
        ⟨j, ⟨hj1, hjA⟩, rfl⟩).trans (Nat.cast_le.mpr hjk)
  rw [heq]; refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  rw [Finset.sum_congr rfl fun j _ ↦ (hmp.iterate j).measureReal_preimage hA.nullMeasurableSet]
  simp [Nat.card_Icc]

/-- **Stationarity return-time reversibility**: for any `m : ℕ`,
`μ.real {y | hittingTime A y = m + 1} = μ.real (A ∩ {y | m < hittingTime A y})`. -/
theorem measureReal_hittingTime_eq_succ_eq {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hmp : MeasurePreserving (TauCeti.Probability.shift α) μ μ)
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (m : ℕ) :
    μ.real {y | hittingTime A y = ((m + 1 : ℕ) : ℕ∞)} =
      μ.real (A ∩ {y | (m : ℕ∞) < hittingTime A y}) := by
  let T := TauCeti.Probability.shift α
  let B : ℕ → Set (ℕ → α) := fun r ↦ {y | (r : ℕ∞) < hittingTime A y}
  let E : ℕ → Set (ℕ → α) := fun r ↦ {y | hittingTime A y = ((r + 1 : ℕ) : ℕ∞)}
  change μ.real (E m) = μ.real (A ∩ B m); induction m with
  | zero =>
    have hE0 : E 0 = T ⁻¹' A := by
      ext y; simp only [E, T, Set.mem_ofPred_eq, zero_add, hittingTime_eq_iff, le_rfl,
        Function.iterate_one, true_and, Set.mem_preimage]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ _ ↦ by omega⟩⟩
    have hB0 : B 0 = Set.univ := by
      ext y; simp only [B, Set.mem_ofPred_eq, hittingTime_gt_iff, Set.mem_univ, iff_true]
      exact fun _ _ _ ↦ by omega
    rw [hE0, hB0, Set.inter_univ, hmp.measureReal_preimage hA.nullMeasurableSet]
  | succ r ih =>
    have hsplit_B : B r = E r ∪ B (r + 1) := by
      ext y; simp only [B, E, Set.mem_ofPred_eq, hittingTime_gt_iff, Set.mem_union,
        hittingTime_eq_iff, Nat.le_add_left, true_and, Nat.lt_succ_iff]
      by_cases hr1 : T^[r + 1] y ∈ A
      · exact ⟨fun h ↦ Or.inl ⟨hr1, h⟩,
          fun h ↦ h.elim And.right fun h ↦ absurd hr1 (h (r + 1) (by omega) le_rfl)⟩
      · exact ⟨fun h ↦ Or.inr fun j hj1 hjr ↦ (Nat.lt_or_eq_of_le hjr).elim
            (fun hlt ↦ h j hj1 (Nat.lt_succ_iff.mp hlt)) (fun heq ↦ heq ▸ hr1),
          fun h ↦ h.elim (fun ⟨h, _⟩ ↦ absurd h hr1) fun h j hj1 hjr ↦ h j hj1 (by omega)⟩
    have hdisj_B : Disjoint (E r) (B (r + 1)) := Set.disjoint_left.mpr fun _ hE hB ↦
      (hittingTime_gt_iff.mp hB) (r + 1) (Nat.le_add_left 1 r) le_rfl (hittingTime_eq_iff.mp hE).2.1
    have hEr_meas := measurableSet_hittingTime_eq hA (r + 1)
    have hm_AB : μ.real (A ∩ B r) = μ.real (A ∩ E r) + μ.real (A ∩ B (r + 1)) :=
      (hsplit_B ▸ Set.inter_union_distrib_left A (E r) (B (r + 1))).symm ▸ measureReal_union
        (hdisj_B.mono Set.inter_subset_right Set.inter_subset_right)
        (hA.inter (measurableSet_hittingTime_gt hA (r + 1)))
    have hm_E : μ.real (E r) = μ.real (A ∩ E r) + μ.real (Aᶜ ∩ E r) := by
      conv_lhs => rw [← Set.inter_union_compl (E r) A, Set.inter_comm (E r) A, Set.inter_comm _ Aᶜ]
      exact measureReal_union (disjoint_compl_right.mono Set.inter_subset_left
        Set.inter_subset_left) (hA.compl.inter hEr_meas)
    have hpre : E (r + 1) = T ⁻¹' (Aᶜ ∩ E r) := by
      ext y; simp only [E, Set.mem_ofPred_eq, hittingTime_eq_iff, Set.mem_preimage,
        Set.mem_inter_iff, Set.mem_compl_iff]
      refine ⟨fun ⟨_, hr2, hprev⟩ ↦ ⟨hprev 1 le_rfl (by omega), Nat.le_add_left 1 r,
          by rw [← Function.iterate_succ_apply]; exact hr2, fun j hj1 hjr ↦
          by rw [← Function.iterate_succ_apply]; exact hprev (j + 1) (by omega) (by omega)⟩,
        fun ⟨hy1, _, hr2, hprev⟩ ↦ ⟨Nat.le_add_left 1 (r + 1),
          by rw [Function.iterate_succ_apply]; exact hr2, fun j hj1 hjr ↦ ?_⟩⟩
      rcases eq_or_lt_of_le hj1 with rfl | hj2
      · exact hy1
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, (Nat.sub_add_cancel hj1).symm⟩
        rw [Function.iterate_succ_apply]; exact hprev j' (by omega) (by omega)
    rw [hpre, hmp.measureReal_preimage (hA.compl.inter hEr_meas).nullMeasurableSet]; linarith

/-- **Stationarity return-time reversibility**: for any `1 ≤ i`,
`μ.real {y | hittingTime A y = i} = μ.real (A ∩ {y | i - 1 < hittingTime A y})`. -/
theorem measureReal_hittingTime_eq_eq {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hmp : MeasurePreserving (TauCeti.Probability.shift α) μ μ)
    {A : Set (ℕ → α)} (hA : MeasurableSet A) {i : ℕ} (hi : 1 ≤ i) :
    μ.real {y | hittingTime A y = (i : ℕ∞)} =
      μ.real (A ∩ {y | ((i - 1 : ℕ) : ℕ∞) < hittingTime A y}) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, (Nat.sub_add_cancel hi).symm⟩
  simpa using measureReal_hittingTime_eq_succ_eq hmp hA m

/-- **Conditional survival product telescope**. -/
theorem measureReal_hittingTime_gt_eq_prod {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (k : ℕ) : μ.real {y | (k : ℕ∞) < hittingTime A y} =
      ∏ i ∈ Finset.range k,
        (1 - (μ[|{y | (i : ℕ∞) < hittingTime A y}]).real
          {y | hittingTime A y = ((i + 1 : ℕ) : ℕ∞)}) := by
  let B : ℕ → Set (ℕ → α) := fun r ↦ {y | (r : ℕ∞) < hittingTime A y}
  let E : ℕ → Set (ℕ → α) := fun r ↦ {y | hittingTime A y = ((r + 1 : ℕ) : ℕ∞)}
  change μ.real (B k) = ∏ i ∈ Finset.range k, (1 - (μ[|B i]).real (E i)); induction k with
  | zero =>
    have hB0 : B 0 = Set.univ := by
      ext y; simp only [B, Set.mem_ofPred_eq, hittingTime_gt_iff, Set.mem_univ, iff_true]
      exact fun _ _ _ ↦ by omega
    rw [Finset.prod_range_zero, hB0, probReal_univ]
  | succ r ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hsub : B (r + 1) ⊆ B r := fun y hy ↦ by
      simp only [B, Set.mem_ofPred_eq, hittingTime_gt_iff] at hy ⊢
      exact fun j hj1 hjr ↦ hy j hj1 (Nat.le_succ_of_le hjr)
    by_cases hBr0 : μ (B r) = 0
    · simp [measureReal_def, hBr0, measure_mono_null hsub hBr0]
    · have hBr_meas := measurableSet_hittingTime_gt hA r
      have hBr_pos : 0 < μ.real (B r) := ENNReal.toReal_pos hBr0 (measure_ne_top μ (B r))
      have hdiff : B r \ B (r + 1) = E r := by
        ext y; simp only [B, E, Set.mem_sdiff, Set.mem_ofPred_eq, hittingTime_gt_iff,
          hittingTime_eq_iff, not_forall, not_not, Nat.le_add_left, true_and, Nat.lt_succ_iff]
        exact ⟨fun ⟨h1, j, hj1, hjr, hjA⟩ ↦ (Nat.lt_or_eq_of_le hjr).elim
            (fun hlt ↦ absurd hjA (h1 j hj1 (Nat.lt_succ_iff.mp hlt))) (fun heq ↦ ⟨heq ▸ hjA, h1⟩),
          fun ⟨hr1, hprev⟩ ↦ ⟨hprev, r + 1, Nat.le_add_left 1 r, le_rfl, hr1⟩⟩
      have hsdiff : μ.real (E r) = μ.real (B r) - μ.real (B (r + 1)) :=
        hdiff ▸ measureReal_sdiff hsub (measurableSet_hittingTime_gt hA (r + 1))
      have hinter : B r ∩ E r = E r := Set.inter_eq_right.mpr fun y hy ↦ (hdiff ▸ hy).1
      rw [cond_measureReal_eq_div μ hBr_meas, hinter, hsdiff]
      dsimp [B] at hBr_pos ⊢; field_simp; ring
end CylinderAndHittingTime
section ShortestReturnAndPotentialWell
variable {α : Type*} [MeasurableSpace α]
/-- Shortest positive return time `inf {k ≥ 1 | 0 < (μ[|A]).real ((shift α)^[k] ⁻¹' A)}`. -/
def shortestReturn (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ 0 < (μ[|A]).real ((TauCeti.Probability.shift α)^[k] ⁻¹' A)}

/-- Definitional unfolding of `ProbabilityTheory.shortestReturn`. -/
lemma shortestReturn_def (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) : shortestReturn μ A =
    sInf {k : ℕ | 1 ≤ k ∧ 0 < (μ[|A]).real ((TauCeti.Probability.shift α)^[k] ⁻¹' A)} := by rfl

/-- Potential well parameter `(μ[|A]).real {y | shortestReturn μ A < hittingTime A y}`. -/
def potentialWell (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) : ℝ :=
  (μ[|A]).real {y | (shortestReturn μ A : ℕ∞) < hittingTime A y}

/-- Definitional unfolding of `ProbabilityTheory.potentialWell`. -/
lemma potentialWell_def (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) : potentialWell μ A =
    (μ[|A]).real {y | (shortestReturn μ A : ℕ∞) < hittingTime A y} := by rfl

private lemma biUnion_Ico_succ {Ω : Type*} (f : ℕ → Set Ω) {a m : ℕ} (hle : a ≤ m) :
    (⋃ j ∈ Finset.Ico a (m + 1), f j) = (⋃ j ∈ Finset.Ico a m, f j) ∪ f m := by
  ext x; simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_union]
  exact ⟨fun ⟨j, ⟨h1, h2⟩, hx⟩ ↦ (Nat.lt_succ_iff.mp h2).lt_or_eq.elim
      (fun h ↦ Or.inl ⟨j, ⟨h1, h⟩, hx⟩) (fun h ↦ Or.inr (h ▸ hx)),
    fun h ↦ h.elim (fun ⟨j, ⟨h1, h2⟩, hx⟩ ↦ ⟨j, ⟨h1, Nat.lt_succ_of_lt h2⟩, hx⟩)
      fun hx ↦ ⟨m, ⟨hle, Nat.lt_succ_self m⟩, hx⟩⟩

private lemma measureReal_biUnion_Ico_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℕ → Set Ω) (a b : ℕ)
    (hf0 : ∀ j, a ≤ j → j < b → μ.real (f j) = 0) : μ.real (⋃ j ∈ Finset.Ico a b, f j) = 0 := by
  induction b with
  | zero => simp
  | succ m ih =>
    rcases lt_or_ge m a with hlt | hle
    · rw [Finset.Ico_eq_empty_of_le (by omega)]; simp
    · rw [biUnion_Ico_succ f hle]
      exact le_antisymm ((measureReal_union_le _ _).trans (by
        rw [ih fun j h1 h2 ↦ hf0 j h1 (Nat.lt_succ_of_lt h2),
          hf0 m hle (Nat.lt_succ_self m), add_zero])) measureReal_nonneg

private lemma poincare_recurrence_exists_pos {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hmp : MeasurePreserving T μ μ)
    {A : Set Ω} (hA : MeasurableSet A) (hA0 : μ A ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ 0 < (μ[|A]).real (T^[k] ⁻¹' A) := by
  by_contra hnone; push Not at hnone
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have hinter0 : ∀ k : ℕ, 1 ≤ k → μ.real (A ∩ T^[k] ⁻¹' A) = 0 := fun k hk ↦ by
    have h0 : (μ[|A]).real (T^[k] ⁻¹' A) = 0 := le_antisymm (hnone k hk) measureReal_nonneg
    rw [cond_measureReal_eq_div μ hA, div_eq_zero_iff] at h0; exact h0.resolve_right hApos.ne'
  let E : ℕ → Set Ω := fun n ↦ T^[n] ⁻¹' A
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦ hA.preimage (hmp.iterate n).measurable
  have hdisj_ae : ∀ m n : ℕ, m < n → μ.real (E m ∩ E n) = 0 := fun m n hmn ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, (Nat.add_sub_cancel' hmn.le).symm⟩
    have hpre : E m ∩ E (m + k) = T^[m] ⁻¹' (A ∩ T^[k] ⁻¹' A) := by
      ext ω; simp only [E, Set.mem_inter_iff, Set.mem_preimage]
      rw [← Function.comp_apply (f := T^[k]), ← Function.iterate_add, Nat.add_comm k m]
    rw [hpre, (hmp.iterate m).measureReal_preimage (hA.inter (hE_meas k)).nullMeasurableSet]
    exact hinter0 k (by omega)
  have hsum : ∀ N : ℕ, μ.real (⋃ n ∈ Finset.Ico 0 N, E n) = (N : ℝ) * μ.real A := by
    intro N; induction N with
    | zero => simp
    | succ M ih =>
      have hinterU0 : μ.real ((⋃ n ∈ Finset.Ico 0 M, E n) ∩ E M) = 0 :=
        Set.iUnion₂_inter _ _ ▸ measureReal_biUnion_Ico_eq_zero μ (fun n ↦ E n ∩ E M) 0 M
          fun n _ hn ↦ hdisj_ae n M hn
      have hadd := measureReal_union_add_inter (μ := μ)
        (s := ⋃ n ∈ Finset.Ico 0 M, E n) (hE_meas M) (measure_ne_top μ _)
      rw [← biUnion_Ico_succ E (Nat.zero_le M), ih,
        (hmp.iterate M).measureReal_preimage hA.nullMeasurableSet, hinterU0, add_zero] at hadd
      exact hadd.trans (by push_cast; ring)
  obtain ⟨N, hN⟩ := exists_nat_gt (μ.real Set.univ / μ.real A)
  exact absurd ((div_lt_iff₀ hApos).mp hN)
    (not_lt.mpr ((hsum N).symm.trans_le (measureReal_mono (Set.subset_univ _))))

private lemma shortestReturn_mem_set {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hmp : MeasurePreserving (TauCeti.Probability.shift α) μ μ)
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (hA0 : μ A ≠ 0) : 1 ≤ shortestReturn μ A ∧
      0 < (μ[|A]).real ((TauCeti.Probability.shift α)^[shortestReturn μ A] ⁻¹' A) := by
  obtain ⟨k, hk1, hkpos⟩ := poincare_recurrence_exists_pos hmp hA hA0; exact Nat.sInf_mem
    (s := {k : ℕ | 1 ≤ k ∧ 0 < (μ[|A]).real ((TauCeti.Probability.shift α)^[k] ⁻¹' A)})
    ⟨k, hk1, hkpos⟩

/-- **Poincaré recurrence positivity**: `1 ≤ shortestReturn μ A`. -/
theorem shortestReturn_pos {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hmp : MeasurePreserving (TauCeti.Probability.shift α) μ μ)
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (hA0 : μ A ≠ 0) :
    1 ≤ shortestReturn μ A := (shortestReturn_mem_set hmp hA hA0).1

/-- Return intersection at `shortestReturn μ A` has strictly positive measure. -/
theorem measureReal_inter_shortestReturn_pos {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hmp : MeasurePreserving (TauCeti.Probability.shift α) μ μ)
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (hA0 : μ A ≠ 0) :
    0 < μ.real (A ∩ (TauCeti.Probability.shift α)^[shortestReturn μ A] ⁻¹' A) := by
  have hpos := (shortestReturn_mem_set hmp hA hA0).2
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  rw [cond_measureReal_eq_div μ hA, div_pos_iff_of_pos_right hApos] at hpos; exact hpos

private lemma cond_measureReal_biUnion_Ico_shortestReturn_eq_zero (μ : Measure (ℕ → α))
    (A : Set (ℕ → α)) :
    (μ[|A]).real (⋃ j ∈ Finset.Ico 1 (shortestReturn μ A),
      (TauCeti.Probability.shift α)^[j] ⁻¹' A) = 0 := by
  have : IsFiniteMeasure μ[|A] := inferInstance
  refine measureReal_biUnion_Ico_eq_zero μ[|A] _ 1 (shortestReturn μ A) fun j hj1 hjs ↦ ?_
  by_contra hne
  exact not_le_of_gt hjs (Nat.sInf_le ⟨hj1, lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)⟩)

/-- Under `μ[|A]`, `hittingTime A y ≥ shortestReturn μ A` almost everywhere. -/
theorem cond_hittingTime_ge_shortestReturn (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) :
    ∀ᵐ y ∂μ[|A], (shortestReturn μ A : ℕ∞) ≤ hittingTime A y := by
  rw [ae_iff]; simp only [not_le]
  have hsub : {y | hittingTime A y < (shortestReturn μ A : ℕ∞)} ⊆
      ⋃ j ∈ Finset.Ico 1 (shortestReturn μ A), (TauCeti.Probability.shift α)^[j] ⁻¹' A := by
    intro y hy; have hy' : hittingTime A y < (shortestReturn μ A : ℕ∞) := hy
    obtain ⟨j, hj1, hjA, hcast⟩ := exists_mem_of_hittingTime_ne_top (ne_top_of_lt hy')
    rw [hcast, Nat.cast_lt] at hy'
    simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_preimage]; exact ⟨j, ⟨hj1, hy'⟩, hjA⟩
  exact (measureReal_eq_zero_iff (measure_ne_top μ[|A] _)).mp (le_antisymm
    ((measureReal_mono hsub (measure_ne_top μ[|A] _)).trans_eq
      (cond_measureReal_biUnion_Ico_shortestReturn_eq_zero μ A)) measureReal_nonneg)

/-- Nonnegativity of `ProbabilityTheory.potentialWell`. -/
lemma potentialWell_nonneg (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) : 0 ≤ potentialWell μ A :=
  measureReal_nonneg

/-- Upper bound `potentialWell μ A ≤ 1`. -/
lemma potentialWell_le_one (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) : potentialWell μ A ≤ 1 := by
  have h2 : μ[|A] Set.univ ≤ 1 := by
    rw [cond_apply' MeasurableSet.univ, Set.inter_univ]; exact ENNReal.inv_mul_le_one (μ A)
  exact (ENNReal.toReal_mono ENNReal.one_ne_top
    ((measure_mono (Set.subset_univ _)).trans h2)).trans_eq ENNReal.toReal_one

/-- Complement identity for the potential well parameter. -/
theorem one_sub_potentialWell_eq {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hmp : MeasurePreserving (TauCeti.Probability.shift α) μ μ)
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (hA0 : μ A ≠ 0) : 1 - potentialWell μ A =
      μ.real (A ∩ (TauCeti.Probability.shift α)^[shortestReturn μ A] ⁻¹' A) / μ.real A := by
  have : IsProbabilityMeasure μ[|A] := cond_isProbabilityMeasure hA0
  let s := shortestReturn μ A; have hs1 : 1 ≤ s := shortestReturn_pos hmp hA hA0
  let E_gt : Set (ℕ → α) := {y | (s : ℕ∞) < hittingTime A y}
  let E_lt : Set (ℕ → α) := {y | hittingTime A y < (s : ℕ∞)}
  let E_eq : Set (ℕ → α) := {y | hittingTime A y = (s : ℕ∞)}
  let R : Set (ℕ → α) := (TauCeti.Probability.shift α)^[s] ⁻¹' A
  have hcompl : E_gtᶜ = E_lt ∪ E_eq := by ext y; simp [E_gt, E_lt, E_eq, not_lt, le_iff_lt_or_eq]
  have hElt0 : μ[|A] E_lt = 0 := by
    simpa only [E_lt, not_le] using ae_iff.mp (cond_hittingTime_ge_shortestReturn μ A)
  have h1_eq_Eeq : 1 - potentialWell μ A = (μ[|A]).real E_eq := by
    rw [potentialWell_def, ← probReal_compl_eq_one_sub (measurableSet_hittingTime_gt hA s)]
    change (μ[|A]).real E_gtᶜ = (μ[|A]).real E_eq
    rw [hcompl, measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ ne_of_lt h1 h2)
      (measurableSet_hittingTime_eq hA s), measureReal_def, hElt0, ENNReal.toReal_zero, zero_add]
  have hEeq_eq_R : (μ[|A]).real E_eq = (μ[|A]).real R := by
    have hdiff_sub : R \ E_eq ⊆ ⋃ j ∈ Finset.Ico 1 s, (TauCeti.Probability.shift α)^[j] ⁻¹' A := by
      intro y ⟨hyR, hyE⟩
      simp only [E_eq, R, Set.mem_ofPred_eq, Set.mem_preimage, hittingTime_eq_iff, hs1,
        true_and] at hyR hyE
      by_contra hnone
      simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_preimage, not_exists] at hnone
      exact hyE ⟨hyR, fun j hj1 hjs ↦ hnone j ⟨hj1, hjs⟩⟩
    have hsub_R : E_eq ⊆ R := fun y hy ↦ (hittingTime_eq_iff.mp hy).2.1
    have hdiff0 : (μ[|A]).real (R \ E_eq) = 0 :=
      le_antisymm ((measureReal_mono hdiff_sub (measure_ne_top μ[|A] _)).trans_eq
        (cond_measureReal_biUnion_Ico_shortestReturn_eq_zero μ A)) measureReal_nonneg
    linarith [measureReal_sdiff (μ := μ[|A]) hsub_R (measurableSet_hittingTime_eq hA s)]
  rw [h1_eq_Eeq, hEeq_eq_R, cond_measureReal_eq_div μ hA]
end ShortestReturnAndPotentialWell
section CylinderDecay
/-- **Exponential cylinder decay for stationary $\phi$-mixing processes**. -/
theorem measureReal_wordCylinder_le_exp {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : IsStationaryProcess (fun k (y : ℕ → α) ↦ y k) μ)
    (hphi : IsProcessPhiMixing (fun k (y : ℕ → α) ↦ y k) μ)
    (hatom : ∀ a : α, μ {y | y 0 = a} < 1) : ∃ C > 0, ∃ c > 0, ∀ (n : ℕ) (w : Fin n → α),
      μ.real (SymbolicDynamics.wordCylinder w) ≤ C * Real.exp (-c * n) := by
  let p : α → ℝ := fun a ↦ μ.real {y | y 0 = a}; have hp_lt : ∀ a : α, p a < 1 := fun a ↦ by
    simpa [p, measureReal_def] using ENNReal.toReal_strict_mono ENNReal.one_ne_top (hatom a)
  obtain ⟨θ, hθ0, hθ1, hθ_le⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ a : α, p a ≤ θ := by
    by_cases hhalf : ∃ a₀ : α, (1 / 2 : ℝ) < p a₀
    · obtain ⟨a₀, ha₀⟩ := hhalf; refine ⟨p a₀, measureReal_nonneg, hp_lt a₀, fun a ↦ ?_⟩
      rcases eq_or_ne a a₀ with rfl | hne
      · exact le_rfl
      · have hdisj : Disjoint {y : ℕ → α | y 0 = a₀} {y : ℕ → α | y 0 = a} :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h2.symm.trans h1)
        have hma : MeasurableSet {y : ℕ → α | y 0 = a} :=
          (measurableSet_singleton a).preimage (measurable_pi_apply 0)
        have hle1 : p a₀ + p a ≤ 1 := by
          rw [← measureReal_union hdisj hma]
          exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        linarith
    · push Not at hhalf; exact ⟨1 / 2, by norm_num, by norm_num, hhalf⟩
  let X : ℕ → (ℕ → α) → α := fun k y ↦ y k
  obtain ⟨N, hN⟩ := ((tendsto_order.1 hphi).2 ((1 - θ) / 2) (by linarith)).exists
  let g : ℕ := N + 1; have hg_pos : 0 < g := Nat.succ_pos N
  have hg_phi : phiMixingCoeff X μ g ≤ (1 - θ) / 2 := hN.le
  let r : ℝ := (1 + θ) / 2; have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hstep : ∀ (k : ℕ) (w : Fin (1 + k * g) → α),
      μ.real (SymbolicDynamics.wordCylinder w) ≤ r ^ k := by
    intro k; induction k with
    | zero =>
      intro w; rw [pow_zero]; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    | succ k ih =>
      intro w; let m : ℕ := 1 + k * g; have hmg : 1 + (k + 1) * g = m + g := by ring
      let w_pre : Fin m → α := fun i ↦ w ⟨i.val, by have := i.isLt; omega⟩
      let A : Set (ℕ → α) := SymbolicDynamics.wordCylinder w_pre
      let j₀ : ℕ := m - 1 + g; have hj₀_lt : j₀ < 1 + (k + 1) * g := by omega
      let B : Set (ℕ → α) := {y : ℕ → α | y j₀ = w ⟨j₀, hj₀_lt⟩}
      have hsub : SymbolicDynamics.wordCylinder w ⊆ A ∩ B := fun y hy ↦
        ⟨SymbolicDynamics.mem_wordCylinder_iff.mpr fun i ↦
          SymbolicDynamics.mem_wordCylinder_iff.mp hy ⟨i.val, _⟩,
         SymbolicDynamics.mem_wordCylinder_iff.mp hy ⟨j₀, hj₀_lt⟩⟩
      have hB_le : μ.real B ≤ θ := by
        have hB_eq : B = (TauCeti.Probability.shift α)^[j₀] ⁻¹'
            {y : ℕ → α | y 0 = w ⟨j₀, hj₀_lt⟩} := by
          ext y; simp [B, TauCeti.Probability.shift_iterate_apply]
        have hpath : TauCeti.Probability.pathLaw μ X = μ := by
          rw [TauCeti.Probability.pathLaw_def]; exact Measure.map_id
        have hmp : MeasurePreserving (TauCeti.Probability.shift α)^[j₀] μ μ := by
          simpa [hpath] using hstat.measurePreserving_shift_iterate j₀
        have hm0 : MeasurableSet {y : ℕ → α | y 0 = w ⟨j₀, hj₀_lt⟩} :=
          (measurableSet_singleton _).preimage (measurable_pi_apply 0)
        rw [hB_eq, hmp.measureReal_preimage hm0.nullMeasurableSet]; exact hθ_le _
      have hphi_bd := abs_measureReal_inter_sub_mul_le_phiMixingCoeff (μ := μ) (n := g) (B := B)
        (measurableSet_processPastSigma_wordCylinder w_pre)
        ((measurable_processFutureSigma_of_le X le_rfl) (measurableSet_singleton _))
      have hAB_le : μ.real (A ∩ B) ≤ r * μ.real A := by
        have h1 := sub_le_iff_le_add'.mp (abs_le.mp hphi_bd).2
        have h2 := mul_le_mul_of_nonneg_left hB_le (measureReal_nonneg (μ := μ) (s := A))
        have h3 := mul_le_mul_of_nonneg_right hg_phi (measureReal_nonneg (μ := μ) (s := A))
        dsimp [r]; linarith
      exact (measureReal_mono hsub).trans (hAB_le.trans
        ((mul_le_mul_of_nonneg_left (ih w_pre) hr_pos.le).trans_eq (pow_succ' r k).symm))
  refine ⟨r⁻¹, inv_pos.mpr hr_pos, -Real.log r / (g : ℝ),
    div_pos (neg_pos.mpr (Real.log_neg hr_pos hr_lt)) (Nat.cast_pos.mpr hg_pos), ?_⟩
  intro n w; rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]; exact ((measureReal_mono
      (Set.subset_univ _)).trans_eq probReal_univ).trans ((one_le_inv₀ hr_pos).mpr hr_lt.le)
  · let k : ℕ := (n - 1) / g
    have hk_le : 1 + k * g ≤ n := by have := Nat.div_mul_le_self (n - 1) g; dsimp [k]; omega
    let w_pre : Fin (1 + k * g) → α := fun i ↦ w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk_le⟩
    have hsub : SymbolicDynamics.wordCylinder w ⊆ SymbolicDynamics.wordCylinder w_pre :=
      fun y hy ↦ SymbolicDynamics.mem_wordCylinder_iff.mpr fun i ↦
        SymbolicDynamics.mem_wordCylinder_iff.mp hy ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk_le⟩
    have hcyl_le : μ.real (SymbolicDynamics.wordCylinder w) ≤ r ^ k :=
      (measureReal_mono hsub).trans (hstep k w_pre)
    have hn_le_succ : n ≤ (k + 1) * g := by
      have h1 : n - 1 < ((n - 1) / g + 1) * g := mul_comm g _ ▸ Nat.lt_mul_div_succ _ hg_pos
      dsimp [k]; omega
    have hk_real : (n : ℝ) / (g : ℝ) - 1 ≤ (k : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.mpr hg_pos)]; exact_mod_cast hn_le_succ
    have h1 : ((n : ℝ) / (g : ℝ) - 1) * Real.log r =
        -Real.log r + (-(-Real.log r / (g : ℝ)) * (n : ℝ)) := by field_simp; ring
    have hexp_le : (k : ℝ) * Real.log r ≤ -Real.log r + (-(-Real.log r / (g : ℝ)) * (n : ℝ)) :=
      h1 ▸ mul_le_mul_of_nonpos_right hk_real (Real.log_neg hr_pos hr_lt).le
    calc μ.real (SymbolicDynamics.wordCylinder w) ≤ r ^ k := hcyl_le
      _ = Real.exp ((k : ℝ) * Real.log r) := by
          rw [← Real.rpow_natCast r k, Real.rpow_def_of_pos hr_pos, mul_comm]
      _ ≤ Real.exp (-Real.log r + (-(-Real.log r / (g : ℝ)) * (n : ℝ))) :=
          Real.exp_le_exp.mpr hexp_le
      _ = r⁻¹ * Real.exp (-(-Real.log r / (g : ℝ)) * (n : ℝ)) := by
          rw [Real.exp_add, Real.exp_neg, Real.exp_log hr_pos]

/-- **Sharpness witness**: for the Dirac point mass `μ = Measure.dirac (fun _ : ℕ ↦ a)`, the
coordinate process is strictly stationary and $\psi$-mixing, yet `hatom` fails and every word
cylinder along `fun _ ↦ a` has measure `1`. -/
theorem exists_dirac_isProcessPsiMixing_wordCylinder_eq_one {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a : α) :
    let μ : Measure (ℕ → α) := Measure.dirac (fun _ : ℕ ↦ a)
    let X : ℕ → (ℕ → α) → α := fun k y ↦ y k
    IsProbabilityMeasure μ ∧ IsStationaryProcess X μ ∧ IsProcessPsiMixing X μ ∧
      ∀ n : ℕ, μ.real (SymbolicDynamics.wordCylinder (fun _ : Fin n ↦ a)) = 1 := by
  intro μ X; have : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have hreal1 : ∀ S : Set (ℕ → α), (fun _ : ℕ ↦ a) ∈ S → μ.real S = 1 := fun S hS ↦ by
    refine le_antisymm ((measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ) ?_
    have hle : (1 : ℝ) = μ.real {(fun _ : ℕ ↦ a)} := by
      rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _)]; simp
    exact hle ▸ measureReal_mono (Set.singleton_subset_iff.mpr hS)
  refine ⟨inferInstance, ⟨fun k ↦ (measurable_pi_apply k).aemeasurable,
      ⟨TauCeti.Probability.measurable_shift, ?_⟩⟩, ?_,
    fun n ↦ hreal1 _ (SymbolicDynamics.mem_wordCylinder_iff.mpr fun _ ↦ rfl)⟩
  · have hpath : TauCeti.Probability.pathLaw μ X = μ := by
      rw [TauCeti.Probability.pathLaw_def]; exact Measure.map_id
    rw [hpath]; exact Measure.map_dirac' TauCeti.Probability.measurable_shift _
  · rw [isProcessPsiMixing_iff]
    have h0 : ∀ n : ℕ, psiMixingCoeff X μ n = 0 := fun n ↦ le_antisymm (by
      simp only [psiMixingCoeff_def, iSup_le_iff]; intro i A _ hA0 B _ hB0
      have hc0 : μ {(fun _ : ℕ ↦ a)}ᶜ = 0 := by
        rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp
      have haA : (fun _ : ℕ ↦ a) ∈ A :=
        by_contra fun hnot ↦ hA0 (measure_mono_null (Set.subset_compl_singleton_iff.mpr hnot) hc0)
      have haB : (fun _ : ℕ ↦ a) ∈ B :=
        by_contra fun hnot ↦ hB0 (measure_mono_null (Set.subset_compl_singleton_iff.mpr hnot) hc0)
      rw [hreal1 (A ∩ B) ⟨haA, haB⟩, hreal1 A haA, hreal1 B haB]; simp) bot_le
    simp_rw [h0]; exact tendsto_const_nhds
end CylinderDecay
end ProbabilityTheory
end
