module

public import PaperLib.InformationTheory.RateDistortion.BitMeasures
public import PaperLib.InformationTheory.RateDistortion.Markov
public import PaperLib.InformationTheory.RateDistortion.SideInfo

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Channel Simplex Compactness and Markov-Triple Characterization of `sideInfoRD`

Compactness of the row-stochastic discrete channel polytope `channelSimplex`, continuity of the
mutual-information and expected side-information distortion functionals, extreme-value attainment of
`sideInfoRD`, and equivalence with the infimum over discrete Markov triples `S ↔ X ↔ X̂`.

## Main declarations

- `InformationTheory.channelSimplex`, `InformationTheory.channelSimplex_def`,
  `InformationTheory.mem_channelSimplex_iff`, `InformationTheory.isClosed_channelSimplex`,
  `InformationTheory.isCompact_channelSimplex`, `InformationTheory.channelToMatrix`,
  `InformationTheory.channelToMatrix_def`, `InformationTheory.channelToMatrix_mem_channelSimplex`,
  `InformationTheory.matrixToChannel`, `InformationTheory.matrixToChannel_def`,
  `InformationTheory.channelToMatrix_matrixToChannel`,
  `InformationTheory.channelMutualInfoMatrix`, `InformationTheory.channelMutualInfoMatrix_def`,
  `InformationTheory.continuous_channelMutualInfoMatrix`,
  `InformationTheory.channelMutualInfoMatrix_channelToMatrix`,
  `InformationTheory.sideInfoDistortionMatrix`, `InformationTheory.sideInfoDistortionMatrix_def`,
  `InformationTheory.continuous_sideInfoDistortionMatrix`,
  `InformationTheory.sideInfoDistortionMatrix_channelToMatrix`,
  `InformationTheory.exists_channel_sideInfoRD_eq`,
  `InformationTheory.sideInfoRD_lt_top_of_feasible`,
  `InformationTheory.sideInfoRD_le_iff_exists_channel`.
- `InformationTheory.IsMarkovTriplePMF`, `InformationTheory.isMarkovTriplePMF_def`,
  `InformationTheory.isMarkovTriplePMF_iff_subsigmaCondIndep`,
  `InformationTheory.isMarkovTriplePMF_sideInfoJointPMF`,
  `InformationTheory.exists_channel_of_isMarkovTriplePMF`,
  `InformationTheory.sideInfoRD_le_bitMutualInfo_of_markovPMF`,
  `InformationTheory.sideInfoRD_le_bitMutualInfoRV_of_markov`,
  `InformationTheory.sideInfoRD_eq_sInf_markov`.

## References

* Jiakun Liu, H. Vincent Poor, Iickho Song, Wenyi Zhang, *A Rate-Distortion Analysis for
  Composite Sources Under Subsource-Dependent Fidelity Criteria*, arXiv:2405.11818 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-- Real matrix representation of a `DiscreteChannel X Xhat`. -/
def channelToMatrix {X Xhat : Type*} (W : DiscreteChannel X Xhat) : X → Xhat → ℝ :=
  fun x xhat ↦ (W x xhat).toReal

/-- Definitional unfolding of `channelToMatrix`. -/
lemma channelToMatrix_def {X Xhat : Type*} (W : DiscreteChannel X Xhat) :
    channelToMatrix W = fun x xhat ↦ (W x xhat).toReal := by rfl

section SimplexCompactness

/-- The compact product simplex of row-stochastic matrices `X → Xhat → ℝ`. -/
def channelSimplex (X Xhat : Type*) [Fintype Xhat] : Set (X → Xhat → ℝ) :=
  {W : X → Xhat → ℝ | (∀ x xhat, 0 ≤ W x xhat) ∧ ∀ x, ∑ xhat : Xhat, W x xhat = 1}

/-- Definitional unfolding of `channelSimplex`. -/
lemma channelSimplex_def (X Xhat : Type*) [Fintype Xhat] :
    channelSimplex X Xhat =
      {W : X → Xhat → ℝ | (∀ x xhat, 0 ≤ W x xhat) ∧ ∀ x, ∑ xhat : Xhat, W x xhat = 1} := by rfl

variable {S X Xhat Λ : Type*} [Fintype Xhat]

/-- Membership characterization for `channelSimplex`. -/
@[simp, grind =]
theorem mem_channelSimplex_iff {W : X → Xhat → ℝ} :
    W ∈ channelSimplex X Xhat ↔ (∀ x xhat, 0 ≤ W x xhat) ∧ ∀ x, ∑ xhat : Xhat, W x xhat = 1 := by
  rfl

/-- `channelSimplex X Xhat` is closed in `X → Xhat → ℝ`. -/
theorem isClosed_channelSimplex : IsClosed (channelSimplex X Xhat) := by
  have heq : channelSimplex X Xhat =
      (⋂ x : X, ⋂ xhat : Xhat, {W : X → Xhat → ℝ | 0 ≤ W x xhat}) ∩
        (⋂ x : X, {W : X → Xhat → ℝ | ∑ xhat : Xhat, W x xhat = 1}) := by
    ext W
    simp [channelSimplex]
  rw [heq]
  refine (isClosed_iInter fun x ↦ isClosed_iInter fun xhat ↦ ?_).inter
    (isClosed_iInter fun x ↦ ?_)
  · exact isClosed_le continuous_const ((continuous_apply xhat).comp (continuous_apply x))
  · exact isClosed_eq (by fun_prop) continuous_const

/-- `channelSimplex X Xhat` is compact in `X → Xhat → ℝ`. -/
theorem isCompact_channelSimplex : IsCompact (channelSimplex X Xhat) := by
  have hsub : channelSimplex X Xhat ⊆ Set.Icc (0 : X → Xhat → ℝ) 1 := by
    rintro W ⟨h0, h1⟩
    refine ⟨h0, fun x xhat ↦ ?_⟩
    exact (Finset.single_le_sum (fun y _ ↦ h0 x y) (Finset.mem_univ xhat)).trans_eq (h1 x)
  exact isCompact_Icc.of_isClosed_subset isClosed_channelSimplex hsub

/-- `channelToMatrix W` lies in `channelSimplex X Xhat`. -/
theorem channelToMatrix_mem_channelSimplex (W : DiscreteChannel X Xhat) :
    channelToMatrix W ∈ channelSimplex X Xhat :=
  ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ (W x).sum_toReal_eq_one⟩

/-- Reconstruct a `DiscreteChannel X Xhat` from a matrix `W ∈ channelSimplex X Xhat`. -/
def matrixToChannel {W : X → Xhat → ℝ} (hW : W ∈ channelSimplex X Xhat) :
    DiscreteChannel X Xhat :=
  fun x ↦ PMF.ofFintype (fun xhat ↦ ENNReal.ofReal (W x xhat)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun xhat _ ↦ hW.1 x xhat), hW.2 x, ENNReal.ofReal_one])

/-- Definitional unfolding of `matrixToChannel`. -/
lemma matrixToChannel_def {W : X → Xhat → ℝ} (hW : W ∈ channelSimplex X Xhat) (x : X)
    (xhat : Xhat) :
    matrixToChannel hW x xhat = ENNReal.ofReal (W x xhat) := by
  exact PMF.ofFintype_apply _ _

@[simp]
theorem channelToMatrix_matrixToChannel {W : X → Xhat → ℝ} (hW : W ∈ channelSimplex X Xhat) :
    channelToMatrix (matrixToChannel hW) = W := by
  ext x xhat
  simp [channelToMatrix, matrixToChannel, ENNReal.toReal_ofReal (hW.1 x xhat)]

variable [Fintype S] [Fintype X]

/-- Real-valued mutual-information functional on `X → Xhat → ℝ` for fixed input law `pX`. -/
def channelMutualInfoMatrix (pX : PMF X) (W : X → Xhat → ℝ) : ℝ :=
  ((∑ xhat : Xhat, Real.negMulLog (∑ x : X, (pX x).toReal * W x xhat)) -
    ∑ x : X, (pX x).toReal * ∑ xhat : Xhat, Real.negMulLog (W x xhat)) / Real.log 2

/-- Definitional unfolding of `channelMutualInfoMatrix`. -/
lemma channelMutualInfoMatrix_def (pX : PMF X) (W : X → Xhat → ℝ) :
    channelMutualInfoMatrix pX W =
      ((∑ xhat : Xhat, Real.negMulLog (∑ x : X, (pX x).toReal * W x xhat)) -
        ∑ x : X, (pX x).toReal * ∑ xhat : Xhat, Real.negMulLog (W x xhat)) / Real.log 2 := by
  rfl

/-- Continuity of `channelMutualInfoMatrix pX` on `X → Xhat → ℝ`. -/
theorem continuous_channelMutualInfoMatrix (pX : PMF X) :
    Continuous (channelMutualInfoMatrix (Xhat := Xhat) pX) := by
  change Continuous fun W : X → Xhat → ℝ ↦
    ((∑ xhat : Xhat, Real.negMulLog (∑ x : X, (pX x).toReal * W x xhat)) -
      ∑ x : X, (pX x).toReal * ∑ xhat : Xhat, Real.negMulLog (W x xhat)) / Real.log 2
  fun_prop

/-- Agreement of `channelMutualInfoMatrix pX` with `channelMutualInfo pX`. -/
theorem channelMutualInfoMatrix_channelToMatrix (pX : PMF X) (W : DiscreteChannel X Xhat) :
    channelMutualInfoMatrix pX (channelToMatrix W) = channelMutualInfo pX W := by
  dsimp [channelMutualInfoMatrix, channelToMatrix]
  rw [channelMutualInfo_def, pmfShannonEntropyReal_def]
  simp_rw [← toReal_channelOutputPMF_apply, pmfShannonEntropyReal_def]

/-- Real-valued expected distortion functional on `X → Xhat → ℝ`. -/
def sideInfoDistortionMatrix (pSX : PMF (S × X)) (d : S → X → Xhat → ℝ) (W : X → Xhat → ℝ) : ℝ :=
  ∑ s : S, ∑ x : X, ∑ xhat : Xhat, (pSX (s, x)).toReal * W x xhat * d s x xhat

/-- Definitional unfolding of `sideInfoDistortionMatrix`. -/
lemma sideInfoDistortionMatrix_def (pSX : PMF (S × X)) (d : S → X → Xhat → ℝ)
    (W : X → Xhat → ℝ) :
    sideInfoDistortionMatrix pSX d W =
      ∑ s : S, ∑ x : X, ∑ xhat : Xhat, (pSX (s, x)).toReal * W x xhat * d s x xhat := by rfl

/-- Continuity of `sideInfoDistortionMatrix pSX d` on `X → Xhat → ℝ`. -/
theorem continuous_sideInfoDistortionMatrix (pSX : PMF (S × X)) (d : S → X → Xhat → ℝ) :
    Continuous (sideInfoDistortionMatrix pSX d) := by
  change Continuous fun W : X → Xhat → ℝ ↦
    ∑ s : S, ∑ x : X, ∑ xhat : Xhat, (pSX (s, x)).toReal * W x xhat * d s x xhat
  fun_prop

/-- Agreement of `sideInfoDistortionMatrix pSX d` with `sideInfoDistortion pSX`. -/
theorem sideInfoDistortionMatrix_channelToMatrix (pSX : PMF (S × X)) (W : DiscreteChannel X Xhat)
    (d : S → X → Xhat → ℝ) :
    sideInfoDistortionMatrix pSX d (channelToMatrix W) = sideInfoDistortion pSX W d := by
  rw [sideInfoDistortionMatrix_def, sideInfoDistortion_def, channelToMatrix_def]

/-- **Extreme-value attainment of `sideInfoRD`**: whenever the admissible channel set is
nonempty, `sideInfoRD pSX d D` is attained by a discrete channel `W : DiscreteChannel X Xhat`. -/
theorem exists_channel_sideInfoRD_eq (pSX : PMF (S × X)) (d : Λ → S → X → Xhat → ℝ) (D : Λ → ℝ)
    (hfeas : ∃ W : DiscreteChannel X Xhat, ∀ l : Λ, sideInfoDistortion pSX W (d l) ≤ D l) :
    ∃ W : DiscreteChannel X Xhat, (∀ l : Λ, sideInfoDistortion pSX W (d l) ≤ D l) ∧
      sideInfoRD pSX d D = ENNReal.ofReal (channelMutualInfo (pSX.map Prod.snd) W) := by
  let pX : PMF X := pSX.map Prod.snd
  let K : Set (X → Xhat → ℝ) :=
    channelSimplex X Xhat ∩ ⋂ l : Λ, {W | sideInfoDistortionMatrix pSX (d l) W ≤ D l}
  have hK_closed : IsClosed K :=
    isClosed_channelSimplex.inter
      (isClosed_iInter fun l ↦ isClosed_le (continuous_sideInfoDistortionMatrix pSX (d l))
        continuous_const)
  have hK_comp : IsCompact K :=
    isCompact_channelSimplex.of_isClosed_subset hK_closed Set.inter_subset_left
  obtain ⟨W₀, hW₀⟩ := hfeas
  have hK_ne : K.Nonempty := ⟨channelToMatrix W₀, channelToMatrix_mem_channelSimplex W₀,
    Set.mem_iInter.mpr fun l ↦ by
      rw [Set.mem_ofPred_eq, sideInfoDistortionMatrix_channelToMatrix]
      exact hW₀ l⟩
  obtain ⟨M₀, ⟨hM₀_sim, hM₀_d⟩, hM₀_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_channelMutualInfoMatrix pX).continuousOn
  let W_opt : DiscreteChannel X Xhat := matrixToChannel hM₀_sim
  have hW_opt_d : ∀ l : Λ, sideInfoDistortion pSX W_opt (d l) ≤ D l := by
    intro l
    rw [← sideInfoDistortionMatrix_channelToMatrix, channelToMatrix_matrixToChannel]
    exact Set.mem_iInter.mp hM₀_d l
  refine ⟨W_opt, hW_opt_d, le_antisymm ?_ ?_⟩
  · rw [sideInfoRD_def]
    exact sInf_le ⟨W_opt, hW_opt_d, rfl⟩
  · rw [sideInfoRD_def]
    refine le_sInf ?_
    rintro r ⟨W, hWd, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← channelMutualInfoMatrix_channelToMatrix pX W,
      ← channelMutualInfoMatrix_channelToMatrix pX W_opt, channelToMatrix_matrixToChannel]
    exact hM₀_min ⟨channelToMatrix_mem_channelSimplex W, Set.mem_iInter.mpr fun l ↦ by
      rw [Set.mem_ofPred_eq, sideInfoDistortionMatrix_channelToMatrix]
      exact hWd l⟩

/-- Finiteness of `sideInfoRD pSX d D` whenever the feasible channel set is nonempty. -/
theorem sideInfoRD_lt_top_of_feasible (pSX : PMF (S × X)) (d : Λ → S → X → Xhat → ℝ) (D : Λ → ℝ)
    (hfeas : ∃ W : DiscreteChannel X Xhat, ∀ l : Λ, sideInfoDistortion pSX W (d l) ≤ D l) :
    sideInfoRD pSX d D < ⊤ := by
  obtain ⟨W, _, hEq⟩ := exists_channel_sideInfoRD_eq pSX d D hfeas
  rw [hEq]
  exact ENNReal.ofReal_lt_top

/-- Equivalence `sideInfoRD pSX d D ≤ ENNReal.ofReal r` with existence of a feasible channel of
mutual information at most `r` (for `0 ≤ r`). -/
theorem sideInfoRD_le_iff_exists_channel (pSX : PMF (S × X)) (d : Λ → S → X → Xhat → ℝ)
    (D : Λ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    sideInfoRD pSX d D ≤ ENNReal.ofReal r ↔
      ∃ W : DiscreteChannel X Xhat, (∀ l : Λ, sideInfoDistortion pSX W (d l) ≤ D l) ∧
        channelMutualInfo (pSX.map Prod.snd) W ≤ r := by
  constructor
  · intro hle
    have hne : {s : ℝ≥0∞ | ∃ (W : DiscreteChannel X Xhat),
        (∀ l : Λ, sideInfoDistortion pSX W (d l) ≤ D l) ∧
        s = ENNReal.ofReal (channelMutualInfo (pSX.map Prod.snd) W)}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [sideInfoRD_def, hemp, sInf_empty] at hle
      exact not_lt_of_ge hle ENNReal.ofReal_lt_top
    obtain ⟨_, W, hWd, rfl⟩ := hne
    obtain ⟨W_opt, hW_opt_d, hEq⟩ := exists_channel_sideInfoRD_eq pSX d D ⟨W, hWd⟩
    refine ⟨W_opt, hW_opt_d, ?_⟩
    rw [hEq] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hr).mp hle
  · rintro ⟨W, hWd, hmi⟩
    rw [sideInfoRD_def]
    refine (sInf_le ?_).trans (ENNReal.ofReal_le_ofReal hmi)
    exact ⟨W, hWd, rfl⟩

end SimplexCompactness

section MarkovCharacterization

variable {S X Xhat Λ : Type*} [Fintype S] [Fintype Xhat]

/-- Discrete Markov chain predicate `S ↔ X ↔ X̂` for a joint `PMF (S × X × Xhat)`. -/
def IsMarkovTriplePMF (π : PMF (S × X × Xhat)) : Prop :=
  ∀ (s : S) (x : X) (xhat : Xhat),
    π (s, x, xhat) * (∑ s' : S, ∑ xhat' : Xhat, π (s', x, xhat')) =
      (∑ xhat' : Xhat, π (s, x, xhat')) * (∑ s' : S, π (s', x, xhat))

/-- Definitional unfolding of `IsMarkovTriplePMF`. -/
lemma isMarkovTriplePMF_def (π : PMF (S × X × Xhat)) :
    IsMarkovTriplePMF π =
      (∀ (s : S) (x : X) (xhat : Xhat),
        π (s, x, xhat) * (∑ s' : S, ∑ xhat' : Xhat, π (s', x, xhat')) =
          (∑ xhat' : Xhat, π (s, x, xhat')) * (∑ s' : S, π (s', x, xhat))) := by rfl

/-- `sideInfoJointPMF pSX W` always satisfies `IsMarkovTriplePMF`. -/
theorem isMarkovTriplePMF_sideInfoJointPMF (pSX : PMF (S × X)) (W : DiscreteChannel X Xhat) :
    IsMarkovTriplePMF (sideInfoJointPMF pSX W) := by
  intro s x xhat
  simp only [sideInfoJointPMF_apply]
  have hWsum : ∑ xhat' : Xhat, W x xhat' = 1 := (tsum_fintype _).symm.trans (W x).tsum_coe
  have h1 : (∑ s' : S, ∑ xhat' : Xhat, pSX (s', x) * W x xhat') =
      ∑ s' : S, pSX (s', x) := by
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [← Finset.mul_sum, hWsum, mul_one]
  have h2 : (∑ xhat' : Xhat, pSX (s, x) * W x xhat') = pSX (s, x) := by
    rw [← Finset.mul_sum, hWsum, mul_one]
  have h3 : (∑ s' : S, pSX (s', x) * W x xhat) = (∑ s' : S, pSX (s', x)) * W x xhat := by
    rw [← Finset.sum_mul]
  rw [h1, h2, h3]
  ring

private lemma pmf_toMeasure_apply_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (a : α) :
    p.toMeasure {a} = p a := by
  rw [PMF.toMeasure_apply_singleton p a (measurableSet_singleton a)]

private lemma pmf_toMeasure_real_preimage {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (f : α → β) [DecidableEq β] (b : β) :
    p.toMeasure.real (f ⁻¹' {b}) = (∑ a : α with f a = b, p a).toReal := by
  rw [Measure.real, PMF.toMeasure_apply_fintype p (f ⁻¹' {b})]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hfa : f a = b <;> simp [hfa]

/-- Equivalence between `IsMarkovTriplePMF π` and `SubsigmaCondIndep` on `S × X × Xhat`. -/
theorem isMarkovTriplePMF_iff_subsigmaCondIndep [Finite X] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat] (π : PMF (S × X × Xhat)) :
    IsMarkovTriplePMF π ↔
      SubsigmaCondIndep (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.1) ‹_›)
        (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.1) ‹_›)
        (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.2) ‹_›)
        π.toMeasure := by
  classical
  have : Fintype X := Fintype.ofFinite X
  rw [subsigmaCondIndep_iff_measureReal_factor measurable_fst measurable_snd.fst
    measurable_snd.snd]
  have h_sxx : ∀ (s : S) (x : X) (xhat : Xhat),
      π.toMeasure.real ((fun t : S × X × Xhat ↦ t.1) ⁻¹' {s} ∩
        ((fun t : S × X × Xhat ↦ t.2.1) ⁻¹' {x} ∩
          (fun t : S × X × Xhat ↦ t.2.2) ⁻¹' {xhat})) = (π (s, x, xhat)).toReal := by
    intro s x xhat
    have hset : ((fun t : S × X × Xhat ↦ t.1) ⁻¹' {s} ∩
        ((fun t : S × X × Xhat ↦ t.2.1) ⁻¹' {x} ∩
          (fun t : S × X × Xhat ↦ t.2.2) ⁻¹' {xhat})) = {(s, x, xhat)} := by
      ext ⟨s', x', xhat'⟩
      simp [Prod.ext_iff]
    rw [hset, Measure.real, pmf_toMeasure_apply_singleton]
  have h_x : ∀ x : X,
      π.toMeasure.real ((fun t : S × X × Xhat ↦ t.2.1) ⁻¹' {x}) =
        (∑ s' : S, ∑ xhat' : Xhat, π (s', x, xhat')).toReal := by
    intro x
    rw [pmf_toMeasure_real_preimage]
    congr 1
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun xhat' _ ↦ ?_
      simp [hx']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ x))
  have h_sx : ∀ (s : S) (x : X),
      π.toMeasure.real ((fun t : S × X × Xhat ↦ t.1) ⁻¹' {s} ∩
        (fun t : S × X × Xhat ↦ t.2.1) ⁻¹' {x}) =
        (∑ xhat' : Xhat, π (s, x, xhat')).toReal := by
    intro s x
    have hset : ((fun t : S × X × Xhat ↦ t.1) ⁻¹' {s} ∩
        (fun t : S × X × Xhat ↦ t.2.1) ⁻¹' {x}) =
        (fun t : S × X × Xhat ↦ (t.1, t.2.1)) ⁻¹' {(s, x)} := by
      ext ⟨s', x', xhat'⟩
      simp [Prod.ext_iff]
    rw [hset, pmf_toMeasure_real_preimage]
    congr 1
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'
        refine Finset.sum_eq_zero fun xhat' _ ↦ ?_
        simp [hx']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ x))
    · intro s' _ hs'
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun x' _ ↦ Finset.sum_eq_zero fun xhat' _ ↦ ?_
      simp [hs']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ s))
  have h_xx : ∀ (x : X) (xhat : Xhat),
      π.toMeasure.real ((fun t : S × X × Xhat ↦ t.2.1) ⁻¹' {x} ∩
        (fun t : S × X × Xhat ↦ t.2.2) ⁻¹' {xhat}) =
        (∑ s' : S, π (s', x, xhat)).toReal := by
    intro x xhat
    have hset : ((fun t : S × X × Xhat ↦ t.2.1) ⁻¹' {x} ∩
        (fun t : S × X × Xhat ↦ t.2.2) ⁻¹' {xhat}) =
        (fun t : S × X × Xhat ↦ (t.2.1, t.2.2)) ⁻¹' {(x, xhat)} := by
      ext ⟨s', x', xhat'⟩
      simp [Prod.ext_iff]
    rw [hset, pmf_toMeasure_real_preimage]
    congr 1
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single xhat]
      · simp
      · intro xhat' _ hxhat'; simp [hxhat']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ xhat))
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun xhat' _ ↦ ?_
      simp [hx']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ x))
  constructor
  · intro h s x xhat
    rw [h_sxx, h_x, h_sx, h_xx, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul, h s x xhat]
  · intro h s x xhat
    have hreal := h s x xhat
    rw [h_sxx, h_x, h_sx, h_xx, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul] at hreal
    have hfin1 : π (s, x, xhat) * (∑ s' : S, ∑ xhat' : Xhat, π (s', x, xhat')) ≠ ⊤ :=
      ENNReal.mul_ne_top (π.apply_ne_top _)
        (ENNReal.sum_ne_top.mpr fun s' _ ↦ ENNReal.sum_ne_top.mpr fun xhat' _ ↦ π.apply_ne_top _)
    have hfin2 : (∑ xhat' : Xhat, π (s, x, xhat')) * (∑ s' : S, π (s', x, xhat)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.sum_ne_top.mpr fun xhat' _ ↦ π.apply_ne_top _)
        (ENNReal.sum_ne_top.mpr fun s' _ ↦ π.apply_ne_top _)
    exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp hreal

/-- Factoring a Markov joint `PMF (S × X × Xhat)` as `sideInfoJointPMF pSX W`. -/
theorem exists_channel_of_isMarkovTriplePMF [Finite X] (pSX : PMF (S × X))
    (π : PMF (S × X × Xhat)) (hmarg : π.map (fun t ↦ (t.1, t.2.1)) = pSX)
    (hmarkov : IsMarkovTriplePMF π) :
    ∃ W : DiscreteChannel X Xhat, sideInfoJointPMF pSX W = π := by
  classical
  have : Fintype X := Fintype.ofFinite X
  obtain ⟨⟨_, _, xhat₀⟩, _⟩ := π.support_nonempty
  let pX : PMF X := pSX.map Prod.snd
  have hpX_eq : ∀ x : X, pX x = ∑ s' : S, ∑ xhat' : Xhat, π (s', x, xhat') := fun x ↦ by
    dsimp only [pX]
    rw [← hmarg, PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl fun xhat' _ ↦ ?_
      simp
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun xhat' _ ↦ ?_
      simp [Ne.symm hx']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ x))
  have hpSX_eq : ∀ (s : S) (x : X), pSX (s, x) = ∑ xhat' : Xhat, π (s, x, xhat') := fun s x ↦ by
    rw [← hmarg, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun xhat' _ ↦ ?_
        simp
      · intro x' _ hx'
        refine Finset.sum_eq_zero fun xhat' _ ↦ ?_
        simp [Prod.ext_iff, Ne.symm hx']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ x))
    · intro s' _ hs'
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun x' _ ↦ Finset.sum_eq_zero fun xhat' _ ↦ ?_
      simp [Prod.ext_iff, Ne.symm hs']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ s))
  let W : DiscreteChannel X Xhat := fun x ↦
    if hx : pX x = 0 then PMF.pure xhat₀
    else PMF.ofFintype (fun xhat ↦ (∑ s' : S, π (s', x, xhat)) / pX x) (by
      rw [← ENNReal.sum_div, Finset.sum_comm, ← hpX_eq x]
      exact ENNReal.div_self hx (pX.apply_ne_top x))
  refine ⟨W, ?_⟩
  ext ⟨s, x, xhat⟩
  rw [sideInfoJointPMF_apply]
  dsimp [W]
  split_ifs with hx
  · have hsum0 : (∑ s' : S, ∑ xhat' : Xhat, π (s', x, xhat')) = 0 := by rwa [← hpX_eq x]
    have hπ0 : π (s, x, xhat) = 0 := by
      have hle : π (s, x, xhat) ≤ ∑ s' : S, ∑ xhat' : Xhat, π (s', x, xhat') :=
        (Finset.single_le_sum (f := fun xhat' : Xhat ↦ π (s, x, xhat'))
          (fun _ _ ↦ zero_le) (Finset.mem_univ xhat)).trans
          (Finset.single_le_sum (f := fun s' : S ↦ ∑ xhat' : Xhat, π (s', x, xhat'))
            (fun _ _ ↦ zero_le) (Finset.mem_univ s))
      rw [hsum0] at hle
      exact le_bot_iff.mp hle
    have hpSX0 : pSX (s, x) = 0 := by
      rw [hpSX_eq s x]
      exact Finset.sum_eq_zero fun xhat' _ ↦ by
        have hle : π (s, x, xhat') ≤ ∑ s' : S, ∑ xhat'' : Xhat, π (s', x, xhat'') :=
          (Finset.single_le_sum (f := fun xhat'' : Xhat ↦ π (s, x, xhat''))
            (fun _ _ ↦ zero_le) (Finset.mem_univ xhat')).trans
            (Finset.single_le_sum (f := fun s' : S ↦ ∑ xhat'' : Xhat, π (s', x, xhat''))
              (fun _ _ ↦ zero_le) (Finset.mem_univ s))
        rw [hsum0] at hle
        exact le_bot_iff.mp hle
    rw [hpSX0, zero_mul, hπ0]
  · rw [PMF.ofFintype_apply, hpSX_eq s x, ← mul_div_assoc, ← hmarkov s x xhat, ← hpX_eq x]
    exact ENNReal.mul_div_cancel_right hx (pX.apply_ne_top x)

/-- Lower bound `sideInfoRD pSX d D ≤ bitMutualInfo (π.map Prod.snd)` for any Markov joint
`PMF (S × X × Xhat)` meeting the distortion thresholds. -/
theorem sideInfoRD_le_bitMutualInfo_of_markovPMF [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat]
    (pSX : PMF (S × X)) (π : PMF (S × X × Xhat))
    (hmarg : π.map (fun t ↦ (t.1, t.2.1)) = pSX) (hmarkov : IsMarkovTriplePMF π)
    (d : Λ → S → X → Xhat → ℝ) (D : Λ → ℝ)
    (hdist : ∀ l : Λ,
      (∑ s : S, ∑ x : X, ∑ xhat : Xhat, (π (s, x, xhat)).toReal * d l s x xhat) ≤ D l) :
    sideInfoRD pSX d D ≤ bitMutualInfo (π.map Prod.snd).toMeasure := by
  obtain ⟨W, rfl⟩ := exists_channel_of_isMarkovTriplePMF pSX π hmarg hmarkov
  have hd : ∀ l : Λ, sideInfoDistortion pSX W (d l) ≤ D l := by
    intro l
    rw [sideInfoDistortion_def]
    refine (Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun xhat _ ↦ ?_).trans_le (hdist l)
    rw [sideInfoJointPMF_apply, ENNReal.toReal_mul]
  rw [map_snd_sideInfoJointPMF, bitMutualInfo_channelJointPMF, sideInfoRD_def]
  refine sInf_le ?_
  exact ⟨W, hd, rfl⟩

/-- Lower bound `sideInfoRD pSX d D ≤ bitMutualInfoRV X_rv Xhat_rv P` for any Markov triple
`(S_rv, X_rv, Xhat_rv)` on a probability space `(Ω, P)` with `(S_rv, X_rv) ~ pSX`. -/
theorem sideInfoRD_le_bitMutualInfoRV_of_markov [Fintype X] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S_rv : Ω → S} {X_rv : Ω → X} {Xhat_rv : Ω → Xhat}
    (hS : Measurable S_rv) (hX : Measurable X_rv) (hXhat : Measurable Xhat_rv)
    (pSX : PMF (S × X)) (hmarg : P.map (fun ω ↦ (S_rv ω, X_rv ω)) = pSX.toMeasure)
    (hCI : SubsigmaCondIndep (MeasurableSpace.comap X_rv ‹_›)
      (MeasurableSpace.comap S_rv ‹_›) (MeasurableSpace.comap Xhat_rv ‹_›) P)
    (d : Λ → S → X → Xhat → ℝ) (D : Λ → ℝ)
    (hdist : ∀ l : Λ, (∫ ω, d l (S_rv ω) (X_rv ω) (Xhat_rv ω) ∂P) ≤ D l) :
    sideInfoRD pSX d D ≤ bitMutualInfoRV X_rv Xhat_rv P := by
  let φ : Ω → S × X × Xhat := fun ω ↦ (S_rv ω, X_rv ω, Xhat_rv ω)
  have hφ : Measurable φ := hS.prodMk (hX.prodMk hXhat)
  let π : PMF (S × X × Xhat) := (P.map φ).toPMF
  have hπ_meas : π.toMeasure = P.map φ := Measure.toPMF_toMeasure (P.map φ)
  have hπ_marg : π.map (fun t ↦ (t.1, t.2.1)) = pSX := by
    apply PMF.toMeasure_injective
    rw [← PMF.toMeasure_map _ _ (measurable_fst.prodMk measurable_snd.fst), hπ_meas,
      Measure.map_map (measurable_fst.prodMk measurable_snd.fst) hφ]
    exact hmarg
  have hπ_markov : IsMarkovTriplePMF π := by
    rw [isMarkovTriplePMF_iff_subsigmaCondIndep, hπ_meas]
    exact (subsigmaCondIndep_map_triple_iff hS hX hXhat).mp hCI
  have hπ_dist : ∀ l : Λ,
      (∑ s : S, ∑ x : X, ∑ xhat : Xhat, (π (s, x, xhat)).toReal * d l s x xhat) ≤ D l := by
    intro l
    have hint_eq : (∫ ω, d l (S_rv ω) (X_rv ω) (Xhat_rv ω) ∂P) =
        ∑ s : S, ∑ x : X, ∑ xhat : Xhat, (π (s, x, xhat)).toReal * d l s x xhat := by
      have hmeas_d : Measurable (fun t : S × X × Xhat ↦ d l t.1 t.2.1 t.2.2) :=
        measurable_of_finite _
      rw [← integral_map hφ.aemeasurable hmeas_d.aestronglyMeasurable, ← hπ_meas,
        integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun xhat _ ↦ ?_
      rw [smul_eq_mul, Measure.real, pmf_toMeasure_apply_singleton]
    rw [← hint_eq]
    exact hdist l
  have hmi_eq : bitMutualInfo (π.map Prod.snd).toMeasure = bitMutualInfoRV X_rv Xhat_rv P := by
    rw [← PMF.toMeasure_map _ _ measurable_snd, hπ_meas, Measure.map_map measurable_snd hφ,
      bitMutualInfoRV_def]
    rfl
  rw [← hmi_eq]
  exact sideInfoRD_le_bitMutualInfo_of_markovPMF pSX π hπ_marg hπ_markov d D hπ_dist

/-- Characterization of `sideInfoRD pSX d D` as the infimum of `bitMutualInfo` over Markov
joint distributions `π : PMF (S × X × Xhat)` with `(S, X)`-marginal `pSX`. -/
theorem sideInfoRD_eq_sInf_markov [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat]
    (pSX : PMF (S × X)) (d : Λ → S → X → Xhat → ℝ) (D : Λ → ℝ) :
    sideInfoRD pSX d D =
      sInf {r : ℝ≥0∞ | ∃ π : PMF (S × X × Xhat),
        π.map (fun t ↦ (t.1, t.2.1)) = pSX ∧ IsMarkovTriplePMF π ∧
        (∀ l : Λ,
          (∑ s : S, ∑ x : X, ∑ xhat : Xhat, (π (s, x, xhat)).toReal * d l s x xhat) ≤ D l) ∧
        r = bitMutualInfo (π.map Prod.snd).toMeasure} := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨π, hmarg, hmarkov, hdist, rfl⟩
    exact sideInfoRD_le_bitMutualInfo_of_markovPMF pSX π hmarg hmarkov d D hdist
  · rw [sideInfoRD_def]
    refine le_sInf ?_
    rintro _ ⟨W, hWd, rfl⟩
    refine sInf_le ⟨sideInfoJointPMF pSX W, map_fst_snd_sideInfoJointPMF pSX W,
      isMarkovTriplePMF_sideInfoJointPMF pSX W, ?_, ?_⟩
    · intro l
      have hWdl := hWd l
      rw [sideInfoDistortion_def] at hWdl
      refine (Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun x _ ↦
        Finset.sum_congr rfl fun xhat _ ↦ ?_).trans_le hWdl
      rw [sideInfoJointPMF_apply, ENNReal.toReal_mul]
    · rw [map_snd_sideInfoJointPMF, bitMutualInfo_channelJointPMF]

end MarkovCharacterization

end InformationTheory

end
