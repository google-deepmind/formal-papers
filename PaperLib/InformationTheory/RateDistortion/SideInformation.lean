module

public import PaperLib.InformationTheory.RateDistortion.Defs

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.RateDistortion.Duality
import Mathlib.Analysis.Convex.Function
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Two-Sided Side-Information Rate-Distortion Theory

Conditional single-letter rate-distortion theory for discrete finite-alphabet sources with
identical side information $(U, S) \sim p_{U,S}$ available at both encoder and decoder. This module
develops the expected single-letter conditional distortion `siExpectedDistortion`, conditional
channel mutual information `siChannelMutualInfoNat` / `siChannelMutualInfo`, feasible test
channel sets `siRdFeasibleChannels`, the side-information rate-distortion function
$R_{\mathrm{SI}}(p_{U,S}, d, D)$ in nats and bits, compact attainment, nonnegativity, monotonicity,
convexity, variational fiber decomposition $R_{\mathrm{SI}}(p_{U,S}, d, D) =
\inf_{\sum p_S(s) D_s \le D} \sum_s p_S(s) R(p_{U \mid S=s}, d, D_s)$, and zero-rate
characterization.

## Main declarations

- `InformationTheory.siExpectedDistortion`, `InformationTheory.siRdFeasibleChannels`,
  `InformationTheory.siChannelMutualInfoNat`, `InformationTheory.siChannelMutualInfo`,
  `InformationTheory.siRateDistortionNat`, `InformationTheory.siRateDistortion`.
- `InformationTheory.siRateDistortionNat_attained`, `InformationTheory.siRateDistortion_attained`,
  `InformationTheory.siRateDistortionNat_convexOn`, `InformationTheory.siRateDistortion_convexOn`,
  `InformationTheory.siRateDistortion_nonneg`, `InformationTheory.siRateDistortion_anti`,
  `InformationTheory.siRateDistortion_le_condEntropy`,
  `InformationTheory.siRateDistortion_le_rateDistortion`,
  `InformationTheory.siRateDistortion_eq_sum_fiber`,
  `InformationTheory.siRateDistortion_eq_zero_iff`.

## References

* Sravan Kumar Ankireddy, S. Ashwin Hebbar, Yihan Jiang, Hyeji Kim, Pramod Viswanath,
  *Compressed Error HARQ: Feedback Communication on Noise-Asymmetric Channels*, arXiv:2302.10170
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

private lemma log_two_pos_si : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma mix_toReal_apply_si {α : Type*} {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF α)
    (x : α) :
    (p.mix hab q x).toReal = (a : ℝ) * (p x).toReal + (b : ℝ) * (q x).toReal := by
  rw [PMF.mix_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top x))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (q.apply_ne_top x)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

private lemma discrete_dite_eq_left {P : Prop} [Decidable P] {α : Type*}
    {f : P → α} {g : ¬P → α} (h : P) : (if hp : P then f hp else g hp) = f h := by
  simp [h]

/-! ### Conditional source fibers, distortion, and single-letter SI rate-distortion -/

section Definitions

variable {U S V : Type*}

/-- Marginal side-information probability mass function `p_S = p_US.map Prod.snd`. -/
def siMarginal (pUS : PMF (U × S)) : PMF S :=
  pUS.map Prod.snd

/-- Definitional unfolding of `siMarginal`. -/
lemma siMarginal_def (pUS : PMF (U × S)) : siMarginal pUS = pUS.map Prod.snd := rfl

/-- Real marginal mass of side-information symbol `s`. -/
theorem toReal_siMarginal_apply [Finite U] (pUS : PMF (U × S)) (s : S) :
    (siMarginal pUS s).toReal =
      @Finset.sum U ℝ _ (@Finset.univ U (Fintype.ofFinite U)) fun u ↦ (pUS (u, s)).toReal := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  rw [siMarginal_def, PMF.map_snd_apply_fintype,
    ENNReal.toReal_sum fun u _ ↦ pUS.apply_ne_top (u, s)]

/-- Real marginal mass of side-information symbol `s` (for `[Fintype U]`). -/
theorem toReal_siMarginal_apply_fintype [Fintype U] (pUS : PMF (U × S)) (s : S) :
    (siMarginal pUS s).toReal = ∑ u : U, (pUS (u, s)).toReal := by
  rw [siMarginal_def, PMF.map_snd_apply_fintype,
    ENNReal.toReal_sum fun u _ ↦ pUS.apply_ne_top (u, s)]

/-- Conditional source PMF `p(u | s)` on `U` given an active side-information symbol
`s : S` (`siMarginal pUS s ≠ 0`). -/
def siFiberSourcePMF (pUS : PMF (U × S)) (s : S) (hs : siMarginal pUS s ≠ 0) : PMF U :=
  (pUS.fiberCond Prod.snd s hs).map Prod.fst

/-- Definitional unfolding of `siFiberSourcePMF`. -/
lemma siFiberSourcePMF_def (pUS : PMF (U × S)) (s : S) (hs : siMarginal pUS s ≠ 0) :
    siFiberSourcePMF pUS s hs = (pUS.fiberCond Prod.snd s hs).map Prod.fst := rfl

/-- Pointwise evaluation of `siFiberSourcePMF pUS s hs` at `u : U`. -/
@[simp, grind =]
theorem siFiberSourcePMF_apply (pUS : PMF (U × S)) (s : S) (hs : siMarginal pUS s ≠ 0)
    (u : U) :
    siFiberSourcePMF pUS s hs u = pUS (u, s) * (siMarginal pUS s)⁻¹ := by
  classical
  have hs' : (pUS.map Prod.snd) s ≠ 0 := hs
  change ((pUS.fiberCond Prod.snd s hs').map Prod.fst) u = _
  rw [PMF.map_apply, tsum_eq_single (u, s)]
  · simp [PMF.fiberCond_apply, siMarginal_def]
  · intro z hz
    by_cases h1 : u = z.1
    · have h2 : z.2 ≠ s := fun hs2 ↦ hz (Prod.ext h1.symm hs2)
      simp [h1, PMF.fiberCond_apply, h2]
    · simp [h1]

/-- Real-valued pointwise formula
`(siMarginal pUS s).toReal * (siFiberSourcePMF pUS s hs u).toReal = (pUS (u, s)).toReal`. -/
theorem toReal_siMarginal_mul_siFiberSourcePMF (pUS : PMF (U × S)) (s : S)
    (hs : siMarginal pUS s ≠ 0) (u : U) :
    (siMarginal pUS s).toReal * (siFiberSourcePMF pUS s hs u).toReal = (pUS (u, s)).toReal := by
  rw [siFiberSourcePMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    mul_left_comm, mul_inv_cancel₀ (ENNReal.toReal_pos hs (PMF.apply_ne_top _ _)).ne', mul_one]

/-- Expected single-letter distortion
$D_{\mathrm{SI}}(p_{U,S}, W, d) = \sum_{u, s, v} p_{U,S}(u, s)\, W(v \mid u, s)\, d(u, v)$
for a joint source-side-information distribution `pUS : PMF (U × S)` and conditional test channel
`W : DiscreteChannel (U × S) V`. -/
def siExpectedDistortion [Fintype U] [Fintype S] [Fintype V] (pUS : PMF (U × S))
    (W : DiscreteChannel (U × S) V) (d : U → V → ℝ) : ℝ :=
  ∑ u : U, ∑ s : S, ∑ v : V, (pUS (u, s)).toReal * (W (u, s) v).toReal * d u v

/-- Definitional unfolding of `siExpectedDistortion`. -/
lemma siExpectedDistortion_def [Fintype U] [Fintype S] [Fintype V] (pUS : PMF (U × S))
    (W : DiscreteChannel (U × S) V) (d : U → V → ℝ) :
    siExpectedDistortion pUS W d =
      ∑ u : U, ∑ s : S, ∑ v : V, (pUS (u, s)).toReal * (W (u, s) v).toReal * d u v := rfl

/-- Bridge expressing `siExpectedDistortion` as `expectedDistortion` on `(U × S)` with lifted
distortion `fun z v ↦ d z.1 v`. -/
theorem siExpectedDistortion_eq_expectedDistortion [Fintype U] [Fintype S] [Fintype V]
    (pUS : PMF (U × S)) (W : DiscreteChannel (U × S) V) (d : U → V → ℝ) :
    siExpectedDistortion pUS W d = expectedDistortion pUS W (fun z v ↦ d z.1 v) := by
  rw [siExpectedDistortion_def, expectedDistortion_def, Fintype.sum_prod_type]

/-- Fiberwise decomposition of `siExpectedDistortion` over active side-information symbols `s`. -/
theorem siExpectedDistortion_eq_sum_fiber [Fintype U] [Fintype S] [Fintype V]
    (pUS : PMF (U × S)) (W : DiscreteChannel (U × S) V) (d : U → V → ℝ) :
    siExpectedDistortion pUS W d =
      ∑ s : S, if hs : siMarginal pUS s ≠ 0 then
        (siMarginal pUS s).toReal * expectedDistortion (siFiberSourcePMF pUS s hs)
          (fun u ↦ W (u, s)) d else 0 := by
  classical
  rw [siExpectedDistortion_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : siMarginal pUS s = 0
  · simp only [hs, ne_eq, not_true_eq_false, ↓reduceDIte]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    have hsum : ∑ u' : U, (pUS (u', s)).toReal = 0 := by
      rw [← toReal_siMarginal_apply_fintype, hs]; simp
    have hu0 : (pUS (u, s)).toReal = 0 :=
      le_antisymm ((Finset.single_le_sum (f := fun u' ↦ (pUS (u', s)).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ u)).trans_eq hsum)
        ENNReal.toReal_nonneg
    simp [hu0]
  · simp only [hs, ne_eq, not_false_eq_true, ↓reduceDIte, expectedDistortion_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    have hmul := toReal_siMarginal_mul_siFiberSourcePMF pUS s hs u
    calc (pUS (u, s)).toReal * (W (u, s) v).toReal * d u v
        = ((siMarginal pUS s).toReal * (siFiberSourcePMF pUS s hs u).toReal) *
            (W (u, s) v).toReal * d u v := by rw [hmul]
      _ = (siMarginal pUS s).toReal *
            ((siFiberSourcePMF pUS s hs u).toReal * (W (u, s) v).toReal * d u v) := by ring

/-- Set of distortion-`D`-feasible conditional test channels
`siRdFeasibleChannels pUS d D = {W | siExpectedDistortion pUS W d ≤ D}`. -/
def siRdFeasibleChannels [Fintype U] [Fintype S] [Fintype V] (pUS : PMF (U × S))
    (d : U → V → ℝ) (D : ℝ) : Set (DiscreteChannel (U × S) V) :=
  {W | siExpectedDistortion pUS W d ≤ D}

/-- Definitional unfolding of `siRdFeasibleChannels`. -/
lemma siRdFeasibleChannels_def [Fintype U] [Fintype S] [Fintype V] (pUS : PMF (U × S))
    (d : U → V → ℝ) (D : ℝ) :
    siRdFeasibleChannels pUS d D = {W | siExpectedDistortion pUS W d ≤ D} := rfl

/-- Membership characterization for `siRdFeasibleChannels`. -/
@[simp, grind =]
theorem mem_siRdFeasibleChannels_iff [Fintype U] [Fintype S] [Fintype V]
    {pUS : PMF (U × S)} {d : U → V → ℝ} {D : ℝ} {W : DiscreteChannel (U × S) V} :
    W ∈ siRdFeasibleChannels pUS d D ↔ siExpectedDistortion pUS W d ≤ D := Iff.rfl

/-- Bridge to `rdFeasibleChannels` with lifted distortion `fun z v ↦ d z.1 v`. -/
theorem siRdFeasibleChannels_eq_rdFeasibleChannels [Fintype U] [Fintype S] [Fintype V]
    (pUS : PMF (U × S)) (d : U → V → ℝ) (D : ℝ) :
    siRdFeasibleChannels pUS d D = rdFeasibleChannels pUS (fun z v ↦ d z.1 v) D := by
  ext W; simp [siExpectedDistortion_eq_expectedDistortion]

/-- Conditional mutual information $I_{\mathrm{nat}}(U; V \mid S)$ (in nats) of a conditional test
channel `W : DiscreteChannel (U × S) V` under joint source-SI law `pUS : PMF (U × S)`. -/
def siChannelMutualInfoNat [Fintype U] [Fintype S] [Fintype V] (pUS : PMF (U × S))
    (W : DiscreteChannel (U × S) V) : ℝ :=
  ∑ s : S, if hs : siMarginal pUS s ≠ 0 then
    (siMarginal pUS s).toReal *
      channelMutualInfoNat (siFiberSourcePMF pUS s hs) (fun u ↦ W (u, s))
  else 0

/-- Definitional unfolding of `siChannelMutualInfoNat`. -/
lemma siChannelMutualInfoNat_def [Fintype U] [Fintype S] [Fintype V] (pUS : PMF (U × S))
    (W : DiscreteChannel (U × S) V) :
    siChannelMutualInfoNat pUS W =
      ∑ s : S, if hs : siMarginal pUS s ≠ 0 then
        (siMarginal pUS s).toReal *
          channelMutualInfoNat (siFiberSourcePMF pUS s hs) (fun u ↦ W (u, s))
      else 0 := rfl

/-- Base-$2$ conditional mutual information $I(U; V \mid S)$ (in bits) of a conditional test
channel `W : DiscreteChannel (U × S) V` under joint source-SI law `pUS : PMF (U × S)`. -/
def siChannelMutualInfo [Fintype U] [Fintype S] [Fintype V] (pUS : PMF (U × S))
    (W : DiscreteChannel (U × S) V) : ℝ :=
  siChannelMutualInfoNat pUS W / Real.log 2

/-- Definitional unfolding of `siChannelMutualInfo`. -/
lemma siChannelMutualInfo_def [Fintype U] [Fintype S] [Fintype V] (pUS : PMF (U × S))
    (W : DiscreteChannel (U × S) V) :
    siChannelMutualInfo pUS W = siChannelMutualInfoNat pUS W / Real.log 2 := rfl

/-- Two-sided side-information rate-distortion function (in nats):
$R_{\mathrm{SI},\mathrm{nat}}(p_{U,S}, d, D) =
\inf_{W \in \mathcal{W}_{\mathrm{SI}}(p_{U,S}, d, D)} I_{\mathrm{nat}}(U; V \mid S)$. -/
def siRateDistortionNat [Fintype U] [Fintype S] [Fintype V] (pUS : PMF (U × S))
    (d : U → V → ℝ) (D : ℝ) : ℝ :=
  sInf (siChannelMutualInfoNat pUS '' siRdFeasibleChannels pUS d D)

/-- Definitional unfolding of `siRateDistortionNat`. -/
lemma siRateDistortionNat_def [Fintype U] [Fintype S] [Fintype V] (pUS : PMF (U × S))
    (d : U → V → ℝ) (D : ℝ) :
    siRateDistortionNat pUS d D =
      sInf (siChannelMutualInfoNat pUS '' siRdFeasibleChannels pUS d D) := rfl

/-- Two-sided side-information rate-distortion function (in bits):
$R_{\mathrm{SI}}(p_{U,S}, d, D) =
\inf_{W \in \mathcal{W}_{\mathrm{SI}}(p_{U,S}, d, D)} I(U; V \mid S)$. -/
def siRateDistortion [Fintype U] [Fintype S] [Fintype V] (pUS : PMF (U × S))
    (d : U → V → ℝ) (D : ℝ) : ℝ :=
  sInf (siChannelMutualInfo pUS '' siRdFeasibleChannels pUS d D)

/-- Definitional unfolding of `siRateDistortion`. -/
lemma siRateDistortion_def [Fintype U] [Fintype S] [Fintype V] (pUS : PMF (U × S))
    (d : U → V → ℝ) (D : ℝ) :
    siRateDistortion pUS d D =
      sInf (siChannelMutualInfo pUS '' siRdFeasibleChannels pUS d D) := rfl

end Definitions

/-! ### Conditional mutual information bridge, bounds, convexity, and attainment -/

section ConditionalMutualInfoBridge

variable {U S V : Type*} [Fintype U] [Fintype S] [Fintype V]

/-- Joint law `(pUS ⋉ W)` on `(U × S) × V` satisfies
`siChannelMutualInfoNat pUS W = condMutualInfoRVReal (fun z ↦ z.1.1) Prod.snd (fun z ↦ z.1.2) P`. -/
theorem siChannelMutualInfoNat_eq_condMutualInfoRVReal
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (pUS : PMF (U × S)) (W : DiscreteChannel (U × S) V) :
    siChannelMutualInfoNat pUS W =
      condMutualInfoRVReal (fun z : (U × S) × V ↦ z.1.1) Prod.snd
        (fun z : (U × S) × V ↦ z.1.2) (channelJointPMF pUS W).toMeasure := by
  classical
  let ρ := (channelJointPMF pUS W).toMeasure
  let μ := ρ.map fun z : (U × S) × V ↦ ((z.1.1, z.2), z.1.2)
  have hρ_prob : IsProbabilityMeasure ρ := PMF.toMeasure.isProbabilityMeasure _
  have hU_meas : Measurable (fun z : (U × S) × V ↦ z.1.1) := measurable_fst.fst
  have hV_meas : Measurable (Prod.snd : (U × S) × V → V) := measurable_snd
  have hS_meas : Measurable (fun z : (U × S) × V ↦ z.1.2) := measurable_fst.snd
  have hU_ae : AEMeasurable (fun z : (U × S) × V ↦ z.1.1) ρ := hU_meas.aemeasurable
  have hV_ae : AEMeasurable (Prod.snd : (U × S) × V → V) ρ := hV_meas.aemeasurable
  have hS_ae : AEMeasurable (fun z : (U × S) × V ↦ z.1.2) ρ := hS_meas.aemeasurable
  have hμ_sing : ∀ (u : U) (v : V) (s : S),
      μ.real {((u, v), s)} = (pUS (u, s)).toReal * (W (u, s) v).toReal := by
    intro u v s
    dsimp [μ, ρ]
    rw [Measure.real, Measure.map_apply (by fun_prop) (measurableSet_singleton _),
      show ((fun z : (U × S) × V ↦ ((z.1.1, z.2), z.1.2)) ⁻¹' {((u, v), s)}) = {((u, s), v)} by
        ext ⟨⟨u', s'⟩, v'⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff]
        tauto,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      channelJointPMF_apply, ENNReal.toReal_mul]
  have hμ_snd : ∀ s : S, μ.snd.real {s} = (siMarginal pUS s).toReal := by
    intro s
    rw [Measure.real, Measure.snd_apply (measurableSet_singleton s)]
    dsimp [μ, ρ]
    rw [Measure.map_apply (by fun_prop)
      ((measurable_snd : Measurable (Prod.snd : (U × V) × S → S)) (measurableSet_singleton s))]
    have hpre : (fun z : (U × S) × V ↦ z.1.2) ⁻¹' {s} =
        ⋃ (u : U) (v : V), {((u, s), v)} := by
      ext ⟨⟨u', s'⟩, v'⟩; simp [eq_comm]
    have hdisj :
        Pairwise (Function.onFun Disjoint fun u : U ↦ ⋃ v : V, ({((u, s), v)} : Set _)) := by
      intro u₁ u₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨⟨u', s'⟩, v'⟩ h1 h2
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, Prod.ext_iff] at h1 h2
      obtain ⟨v₁, ⟨hu₁, _⟩, _⟩ := h1
      obtain ⟨v₂, ⟨hu₂, _⟩, _⟩ := h2
      exact hne (hu₁.symm.trans hu₂)
    have hmeas : ∀ u : U, MeasurableSet (⋃ v : V, {((u, s), v)}) := fun u ↦
      MeasurableSet.iUnion fun _ ↦ measurableSet_singleton _
    change ((channelJointPMF pUS W).toMeasure
      ((fun z : (U × S) × V ↦ z.1.2) ⁻¹' {s})).toReal = _
    rw [hpre, measure_iUnion hdisj hmeas, tsum_fintype,
      ENNReal.toReal_sum fun u _ ↦ measure_ne_top _ _]
    have hu_term : ∀ u : U,
        ((channelJointPMF pUS W).toMeasure (⋃ v : V, {((u, s), v)})).toReal =
          (pUS (u, s)).toReal := fun u ↦ by
      have hdisj_v : Pairwise (Function.onFun Disjoint fun v : V ↦
          ({((u, s), v)} : Set ((U × S) × V))) :=
        fun v₁ v₂ hne ↦ Set.disjoint_singleton.mpr
          (by intro h; exact hne (Prod.ext_iff.mp h).2)
      rw [measure_iUnion hdisj_v fun _ ↦ measurableSet_singleton _, tsum_fintype,
        ENNReal.toReal_sum fun v _ ↦ measure_ne_top _ _]
      simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        channelJointPMF_apply, ENNReal.toReal_mul, ← Finset.mul_sum,
        (W (u, s)).sum_toReal_eq_one, mul_one]
    simp_rw [hu_term, toReal_siMarginal_apply_fintype]
  have hcond_eq : condMutualInfoRVReal (fun z : (U × S) × V ↦ z.1.1) Prod.snd
      (fun z : (U × S) × V ↦ z.1.2) ρ =
      ∑ s : S, if hs : siMarginal pUS s ≠ 0 then
        (siMarginal pUS s).toReal *
          channelMutualInfoNat (siFiberSourcePMF pUS s hs) (fun u ↦ W (u, s)) else 0 := by
    rw [condMutualInfoRVReal_eq_joint hU_ae hV_ae hS_ae]
    have hmap_us : ρ.map (fun z : (U × S) × V ↦ (z.1.1, z.1.2)) = pUS.toMeasure := by
      have hid : (fun z : (U × S) × V ↦ (z.1.1, z.1.2)) = Prod.fst := rfl
      rw [hid, show ρ.map Prod.fst = ρ.fst from rfl]
      dsimp [ρ]
      rw [Measure.fst, PMF.toMeasure_map Prod.fst _ measurable_fst, map_fst_channelJointPMF]
    have hUS_ent : shannonEntropyRVReal (fun z : (U × S) × V ↦ (z.1.1, z.1.2)) ρ =
        ∑ s : S, ∑ u : U, Real.negMulLog (pUS (u, s)).toReal := by
      rw [shannonEntropyRVReal_def, hmap_us, shannonEntropyReal_toMeasure,
        pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
    have hVS_ent : shannonEntropyRVReal (fun z : (U × S) × V ↦ (z.2, z.1.2)) ρ =
        ∑ s : S, ∑ v : V, Real.negMulLog
          (∑ u : U, (pUS (u, s)).toReal * (W (u, s) v).toReal) := by
      rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_prod_type,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      have hvs_eq : (ρ.map fun z : (U × S) × V ↦ (z.2, z.1.2)).real {(v, s)} =
          ∑ u : U, (pUS (u, s)).toReal * (W (u, s) v).toReal := by
        rw [Measure.real, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
        have hpre : (fun z : (U × S) × V ↦ (z.2, z.1.2)) ⁻¹' {(v, s)} =
            ⋃ u : U, {((u, s), v)} := by
          ext ⟨⟨u', s'⟩, v'⟩; simp [eq_comm, and_comm]
        have hdisj : Pairwise (Function.onFun Disjoint fun u : U ↦
            ({((u, s), v)} : Set ((U × S) × V))) :=
          fun u₁ u₂ hne ↦ Set.disjoint_singleton.mpr
            (by intro h; exact hne (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).1)
        change ((channelJointPMF pUS W).toMeasure
          ((fun z : (U × S) × V ↦ (z.2, z.1.2)) ⁻¹' {(v, s)})).toReal = _
        rw [hpre, measure_iUnion hdisj fun _ ↦ measurableSet_singleton _, tsum_fintype,
          ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          channelJointPMF_apply, ENNReal.toReal_mul]
      rw [hvs_eq]
    have hUVS_ent :
        shannonEntropyRVReal (fun z : (U × S) × V ↦ ((z.1.1, z.2), z.1.2)) ρ =
        ∑ s : S, ∑ u : U, ∑ v : V,
          Real.negMulLog ((pUS (u, s)).toReal * (W (u, s) v).toReal) := by
      rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_prod_type,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      change Real.negMulLog (μ.real {((u, v), s)}) = _
      rw [hμ_sing]
    have hS_ent : shannonEntropyRVReal (fun z : (U × S) × V ↦ z.1.2) ρ =
        ∑ s : S, Real.negMulLog (siMarginal pUS s).toReal := by
      rw [shannonEntropyRVReal_def, shannonEntropyReal_def]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs_eq :
          (ρ.map fun z : (U × S) × V ↦ z.1.2).real {s} = (siMarginal pUS s).toReal := by
        rw [← hμ_snd s]
        dsimp [μ, Measure.real]
        rw [Measure.snd_apply (measurableSet_singleton s),
          Measure.map_apply (by fun_prop)
            ((measurable_snd : Measurable (Prod.snd : (U × V) × S → S))
              (measurableSet_singleton s)),
          Measure.map_apply (by fun_prop) (measurableSet_singleton s)]
        rfl
      rw [hs_eq]
    have hsub_s : ∀ s : S,
        (∑ u : U, Real.negMulLog (pUS (u, s)).toReal) +
          (∑ v : V, Real.negMulLog (∑ u : U, (pUS (u, s)).toReal * (W (u, s) v).toReal)) -
            (∑ u : U, ∑ v : V,
              Real.negMulLog ((pUS (u, s)).toReal * (W (u, s) v).toReal)) -
              Real.negMulLog (siMarginal pUS s).toReal =
        if hs : siMarginal pUS s ≠ 0 then
          (siMarginal pUS s).toReal *
            channelMutualInfoNat (siFiberSourcePMF pUS s hs) (fun u ↦ W (u, s))
        else 0 := by
      intro s
      by_cases hs : siMarginal pUS s = 0
      · simp only [hs, ne_eq, not_true_eq_false, ↓reduceDIte]
        have hsum0 : ∑ u : U, (pUS (u, s)).toReal = 0 := by
          rw [← toReal_siMarginal_apply_fintype, hs, ENNReal.toReal_zero]
        have hu0 : ∀ u : U, (pUS (u, s)).toReal = 0 := fun u ↦
          le_antisymm ((Finset.single_le_sum (f := fun u' ↦ (pUS (u', s)).toReal)
            (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ u)).trans_eq hsum0)
            ENNReal.toReal_nonneg
        simp [hu0]
      · simp only [hs, ne_eq, not_false_eq_true, ↓reduceDIte]
        rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, mul_sub]
        have hU_term : (∑ u : U, Real.negMulLog (pUS (u, s)).toReal) =
            Real.negMulLog (siMarginal pUS s).toReal +
              (siMarginal pUS s).toReal *
                pmfShannonEntropyReal (siFiberSourcePMF pUS s hs) := by
          rw [pmfShannonEntropyReal_def, Finset.mul_sum]
          have h1 : ∀ u : U, Real.negMulLog (pUS (u, s)).toReal =
              (siFiberSourcePMF pUS s hs u).toReal * Real.negMulLog (siMarginal pUS s).toReal +
                (siMarginal pUS s).toReal *
                  Real.negMulLog (siFiberSourcePMF pUS s hs u).toReal :=
            fun u ↦ by
              rw [← toReal_siMarginal_mul_siFiberSourcePMF pUS s hs u, Real.negMulLog_mul]
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul,
            (siFiberSourcePMF pUS s hs).sum_toReal_eq_one, one_mul]
        have hV_term : (∑ v : V,
              Real.negMulLog (∑ u : U, (pUS (u, s)).toReal * (W (u, s) v).toReal)) =
            Real.negMulLog (siMarginal pUS s).toReal +
              (siMarginal pUS s).toReal *
                pmfShannonEntropyReal (channelOutputPMF (siFiberSourcePMF pUS s hs)
                  (fun u ↦ W (u, s))) := by
          rw [pmfShannonEntropyReal_def, Finset.mul_sum]
          have hsum_v : ∀ v : V,
              (∑ u : U, (pUS (u, s)).toReal * (W (u, s) v).toReal) =
              (siMarginal pUS s).toReal *
                (channelOutputPMF (siFiberSourcePMF pUS s hs) (fun u ↦ W (u, s)) v).toReal :=
            fun v ↦ by
              rw [toReal_channelOutputPMF_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [← mul_assoc, toReal_siMarginal_mul_siFiberSourcePMF]
          simp_rw [hsum_v, Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
            (channelOutputPMF (siFiberSourcePMF pUS s hs) (fun u ↦ W (u, s))).sum_toReal_eq_one,
            one_mul]
        have hUV_term : (∑ u : U, ∑ v : V,
              Real.negMulLog ((pUS (u, s)).toReal * (W (u, s) v).toReal)) =
            (∑ u : U, Real.negMulLog (pUS (u, s)).toReal) +
              (siMarginal pUS s).toReal *
                ∑ u : U, (siFiberSourcePMF pUS s hs u).toReal *
                  pmfShannonEntropyReal (W (u, s)) := by
          have h1 : ∀ u : U,
              (∑ v : V, Real.negMulLog ((pUS (u, s)).toReal * (W (u, s) v).toReal)) =
              Real.negMulLog (pUS (u, s)).toReal +
                (pUS (u, s)).toReal * pmfShannonEntropyReal (W (u, s)) := fun u ↦ by
            simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
              (W (u, s)).sum_toReal_eq_one, one_mul, ← Finset.mul_sum, ← pmfShannonEntropyReal_def]
          simp_rw [h1, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← mul_assoc, toReal_siMarginal_mul_siFiberSourcePMF]
        rw [hUV_term, hU_term, hV_term]
        ring
    rw [hUS_ent, hVS_ent, hUVS_ent, hS_ent]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← hsub_s]
  exact hcond_eq.symm

/-- Conditioning on side information cannot increase mutual information: if `W` ignores `s`
(`W (u, s) = W₀ u`), then
`siChannelMutualInfoNat pUS W ≤ channelMutualInfoNat (pUS.map Prod.fst) W₀`. -/
theorem siChannelMutualInfoNat_comp_fst_le (pUS : PMF (U × S)) (W₀ : DiscreteChannel U V) :
    siChannelMutualInfoNat pUS (fun z ↦ W₀ z.1) ≤
      channelMutualInfoNat (pUS.map Prod.fst) W₀ := by
  classical
  let _ : MeasurableSpace U := ⊤
  let _ : MeasurableSpace S := ⊤
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  let ρ := (channelJointPMF pUS (fun z : U × S ↦ W₀ z.1)).toMeasure
  have hρ_prob : IsProbabilityMeasure ρ := PMF.toMeasure.isProbabilityMeasure _
  have hU_meas : Measurable (fun z : (U × S) × V ↦ z.1.1) := measurable_fst.fst
  have hV_meas : Measurable (Prod.snd : (U × S) × V → V) := measurable_snd
  have hS_meas : Measurable (fun z : (U × S) × V ↦ z.1.2) := measurable_fst.snd
  have hU : AEMeasurable (fun z : (U × S) × V ↦ z.1.1) ρ := hU_meas.aemeasurable
  have hV : AEMeasurable (Prod.snd : (U × S) × V → V) ρ := hV_meas.aemeasurable
  have hS : AEMeasurable (fun z : (U × S) × V ↦ z.1.2) ρ := hS_meas.aemeasurable
  rw [siChannelMutualInfoNat_eq_condMutualInfoRVReal]
  have hcomm : condMutualInfoRVReal (fun z : (U × S) × V ↦ z.1.1) Prod.snd
      (fun z : (U × S) × V ↦ z.1.2) ρ =
      condEntropyRVReal Prod.snd (fun z : (U × S) × V ↦ z.1.2) ρ -
        condEntropyRVReal Prod.snd (fun z : (U × S) × V ↦ (z.1.1, z.1.2)) ρ := by
    rw [condMutualInfoRVReal_comm hU hV hS, condMutualInfoRVReal_eq_cond_sub hV hU hS]
  have hdrop : condEntropyRVReal Prod.snd (fun z : (U × S) × V ↦ z.1.1) ρ =
      condEntropyRVReal Prod.snd (fun z : (U × S) × V ↦ (z.1.1, z.1.2)) ρ := by
    have hcmi0 : condMutualInfoRVReal Prod.snd (fun z : (U × S) × V ↦ z.1.2)
        (fun z : (U × S) × V ↦ z.1.1) ρ = 0 := by
      rw [condMutualInfoRVReal_eq_zero_iff hV hS hU]
      intro v s u
      have hp1 : ρ.real (Prod.snd ⁻¹' {v} ∩ ((fun z : (U × S) × V ↦ z.1.2) ⁻¹' {s} ∩
          (fun z : (U × S) × V ↦ z.1.1) ⁻¹' {u})) = (pUS (u, s)).toReal * (W₀ u v).toReal := by
        rw [show Prod.snd ⁻¹' {v} ∩ ((fun z : (U × S) × V ↦ z.1.2) ⁻¹' {s} ∩
            (fun z : (U × S) × V ↦ z.1.1) ⁻¹' {u}) = ({((u, s), v)} : Set ((U × S) × V)) by
          ext ⟨⟨u', s'⟩, v'⟩; simp [Prod.ext_iff, and_comm],
          Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          channelJointPMF_apply, ENNReal.toReal_mul]
      have hp2 :
          ρ.real ((fun z : (U × S) × V ↦ z.1.1) ⁻¹' {u}) = (pUS.map Prod.fst u).toReal := by
        rw [Measure.real, ← Measure.map_apply hU_meas (measurableSet_singleton u)]
        have hmap : ρ.map (fun z : (U × S) × V ↦ z.1.1) = (pUS.map Prod.fst).toMeasure := by
          dsimp [ρ]
          rw [PMF.toMeasure_map (fun z : (U × S) × V ↦ z.1.1) _ hU_meas,
            show (channelJointPMF pUS (fun z ↦ W₀ z.1)).map (fun z : (U × S) × V ↦ z.1.1) =
              ((channelJointPMF pUS (fun z ↦ W₀ z.1)).map Prod.fst).map Prod.fst from
              (PMF.map_comp _ _ _).symm,
            map_fst_channelJointPMF]
        rw [hmap, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton u)]
      have hp3 : ρ.real (Prod.snd ⁻¹' {v} ∩ (fun z : (U × S) × V ↦ z.1.1) ⁻¹' {u}) =
          (pUS.map Prod.fst u).toReal * (W₀ u v).toReal := by
        have hpre : Prod.snd ⁻¹' {v} ∩ (fun z : (U × S) × V ↦ z.1.1) ⁻¹' {u} =
            ⋃ s' : S, {((u, s'), v)} := by
          ext ⟨⟨u', s'⟩, v'⟩; simp [eq_comm, and_comm]
        have hdisj : Pairwise (Function.onFun Disjoint fun s' : S ↦
            ({((u, s'), v)} : Set ((U × S) × V))) := fun s₁ s₂ hne ↦
          Set.disjoint_singleton.mpr
            (by intro h; exact hne (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).2)
        dsimp [ρ]
        rw [Measure.real, hpre, measure_iUnion hdisj fun _ ↦ measurableSet_singleton _,
          tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
        simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          channelJointPMF_apply, ENNReal.toReal_mul]
        rw [← Finset.sum_mul, ← ENNReal.toReal_sum fun s' _ ↦ pUS.apply_ne_top (u, s'),
          ← PMF.map_fst_apply_fintype pUS u]
      have hp4 : ρ.real ((fun z : (U × S) × V ↦ z.1.2) ⁻¹' {s} ∩
          (fun z : (U × S) × V ↦ z.1.1) ⁻¹' {u}) = (pUS (u, s)).toReal := by
        have hpre : (fun z : (U × S) × V ↦ z.1.2) ⁻¹' {s} ∩
            (fun z : (U × S) × V ↦ z.1.1) ⁻¹' {u} = ⋃ v' : V, {((u, s), v')} := by
          ext ⟨⟨u', s'⟩, v'⟩; simp [eq_comm, and_comm]
        have hdisj : Pairwise (Function.onFun Disjoint fun v' : V ↦
            ({((u, s), v')} : Set ((U × S) × V))) := fun v₁ v₂ hne ↦
          Set.disjoint_singleton.mpr (by intro h; exact hne (Prod.ext_iff.mp h).2)
        dsimp [ρ]
        rw [Measure.real, hpre, measure_iUnion hdisj fun _ ↦ measurableSet_singleton _,
          tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
        simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          channelJointPMF_apply, ENNReal.toReal_mul]
        rw [← Finset.mul_sum, (W₀ u).sum_toReal_eq_one, mul_one]
      rw [hp1, hp2, hp3, hp4]; ring
    rw [condMutualInfoRVReal_eq_cond_sub hV hS hU] at hcmi0
    have hcomp_swap : condEntropyRVReal Prod.snd (fun z : (U × S) × V ↦ (z.1.2, z.1.1)) ρ =
        condEntropyRVReal Prod.snd (fun z : (U × S) × V ↦ (z.1.1, z.1.2)) ρ := by
      change condEntropyRVReal Prod.snd
          (MeasurableEquiv.prodComm ∘ fun z : (U × S) × V ↦ (z.1.1, z.1.2)) ρ = _
      exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hV (hU.prodMk hS)
    linarith
  have hmi_eq : channelMutualInfoNat (pUS.map Prod.fst) W₀ =
      shannonEntropyRVReal (Prod.snd : (U × S) × V → V) ρ -
        condEntropyRVReal (Prod.snd : (U × S) × V → V) (fun z : (U × S) × V ↦ z.1.1) ρ := by
    have hmap : ρ.map (fun z : (U × S) × V ↦ (z.1.1, z.2)) =
        (channelJointPMF (pUS.map Prod.fst) W₀).toMeasure := by
      dsimp [ρ]
      rw [PMF.toMeasure_map (fun z : (U × S) × V ↦ (z.1.1, z.2)) _ (hU_meas.prodMk hV_meas)]
      congr 1; ext ⟨u, v⟩
      rw [PMF.map_apply, tsum_fintype, channelJointPMF_apply, PMF.map_fst_apply_fintype,
        Finset.sum_mul]
      have hpre : ∑ a : (U × S) × V,
          (if (u, v) = (a.1.1, a.2) then channelJointPMF pUS (fun z ↦ W₀ z.1) a else 0) =
          ∑ s : S, pUS (u, s) * W₀ u v := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single u]
        · refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_eq_single v]
          · simp [channelJointPMF_apply]
          · intro v' _ hv'; simp [hv'.symm]
          · intro hv; exact False.elim (hv (Finset.mem_univ v))
        · intro u' _ hu'
          refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun v' _ ↦ ?_
          simp [hu'.symm]
        · intro hu; exact False.elim (hu (Finset.mem_univ u))
      convert hpre
    have hmi_bridge := toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat
      (pUS.map Prod.fst) W₀
    have hprob_uv : IsProbabilityMeasure (channelJointPMF (pUS.map Prod.fst) W₀).toMeasure :=
      PMF.toMeasure.isProbabilityMeasure _
    have hmi_sub := toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (P := ρ) hV hU
    have hswap : (mutualInfoRV (Prod.snd : (U × S) × V → V)
        (fun z : (U × S) × V ↦ z.1.1) ρ).toReal =
        (mutualInfo (channelJointPMF (pUS.map Prod.fst) W₀).toMeasure).toReal := by
      rw [mutualInfoRV_comm hV hU, mutualInfoRV_def, hmap]
    linarith
  have hcond_le := condEntropyRVReal_le_shannonEntropyRVReal hV hS
  linarith

end ConditionalMutualInfoBridge

section PropertiesAndAttainment

variable {U S V : Type*} [Fintype U] [Fintype S] [Fintype V]

/-- Nonnegativity of `siChannelMutualInfoNat`. -/
theorem siChannelMutualInfoNat_nonneg (pUS : PMF (U × S)) (W : DiscreteChannel (U × S) V) :
    0 ≤ siChannelMutualInfoNat pUS W := by
  rw [siChannelMutualInfoNat_def]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  split_ifs with hs
  · exact mul_nonneg ENNReal.toReal_nonneg (channelMutualInfoNat_nonneg _ _)
  · exact le_rfl

/-- Nonnegativity of `siChannelMutualInfo`. -/
theorem siChannelMutualInfo_nonneg (pUS : PMF (U × S)) (W : DiscreteChannel (U × S) V) :
    0 ≤ siChannelMutualInfo pUS W :=
  div_nonneg (siChannelMutualInfoNat_nonneg pUS W) log_two_pos_si.le

/-- `siChannelMutualInfoNat` vanishes on any channel depending only on the side information `s`. -/
theorem siChannelMutualInfoNat_comp_snd (pUS : PMF (U × S)) (g : S → PMF V) :
    siChannelMutualInfoNat pUS (fun z ↦ g z.2) = 0 := by
  rw [siChannelMutualInfoNat_def]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  split_ifs with hs
  · have hconst :
        channelMutualInfoNat (siFiberSourcePMF pUS s hs) (fun _ : U ↦ g s) = 0 := by
      rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, channelOutputPMF_def,
        PMF.bind_const, ← Finset.sum_mul, (siFiberSourcePMF pUS s hs).sum_toReal_eq_one,
        one_mul, sub_self]
    rw [hconst, mul_zero]
  · rfl

/-- `siChannelMutualInfo` vanishes on any channel depending only on the side information `s`. -/
theorem siChannelMutualInfo_comp_snd (pUS : PMF (U × S)) (g : S → PMF V) :
    siChannelMutualInfo pUS (fun z ↦ g z.2) = 0 := by
  rw [siChannelMutualInfo_def, siChannelMutualInfoNat_comp_snd, zero_div]

/-- Convexity of `siChannelMutualInfoNat pUS` in the conditional channel kernel `W`. -/
theorem siChannelMutualInfoNat_channelMix_le {a b : ℝ≥0} (hab : a + b = 1) (pUS : PMF (U × S))
    (W₁ W₂ : DiscreteChannel (U × S) V) :
    siChannelMutualInfoNat pUS (channelMix hab W₁ W₂) ≤
      (a : ℝ) * siChannelMutualInfoNat pUS W₁ + (b : ℝ) * siChannelMutualInfoNat pUS W₂ := by
  rw [siChannelMutualInfoNat_def, siChannelMutualInfoNat_def, siChannelMutualInfoNat_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  split_ifs with hs
  · have hmix := channelMutualInfoNat_channelMix_le hab (siFiberSourcePMF pUS s hs)
      (fun u ↦ W₁ (u, s)) (fun u ↦ W₂ (u, s))
    have heq : (fun u ↦ channelMix hab W₁ W₂ (u, s)) =
        channelMix hab (fun u ↦ W₁ (u, s)) (fun u ↦ W₂ (u, s)) := rfl
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hmix (ENNReal.toReal_nonneg (a := siMarginal pUS s))
    linarith
  · simp

/-- `siChannelMutualInfoNat` is bounded above by the conditional Shannon entropy `H(U | S)`
(in nats). -/
theorem siChannelMutualInfoNat_le_condEntropy (pUS : PMF (U × S))
    (W : DiscreteChannel (U × S) V) :
    siChannelMutualInfoNat pUS W ≤
      ∑ s : S, if hs : siMarginal pUS s ≠ 0 then
        (siMarginal pUS s).toReal * pmfShannonEntropyReal (siFiberSourcePMF pUS s hs) else 0 := by
  rw [siChannelMutualInfoNat_def]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  split_ifs with hs
  · exact mul_le_mul_of_nonneg_left (channelMutualInfoNat_le_pmfShannonEntropyReal _ _)
      ENNReal.toReal_nonneg
  · exact le_rfl

/-- `siChannelMutualInfoNat` is bounded above by `Real.log (Fintype.card U)`. -/
theorem siChannelMutualInfoNat_le_log_card_left (pUS : PMF (U × S))
    (W : DiscreteChannel (U × S) V) :
    siChannelMutualInfoNat pUS W ≤ Real.log (Fintype.card U) := by
  rw [siChannelMutualInfoNat_def]
  calc ∑ s : S, (if hs : siMarginal pUS s ≠ 0 then
          (siMarginal pUS s).toReal *
            channelMutualInfoNat (siFiberSourcePMF pUS s hs) (fun u ↦ W (u, s)) else 0)
      ≤ ∑ s : S, (siMarginal pUS s).toReal * Real.log (Fintype.card U) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        split_ifs with hs
        · exact mul_le_mul_of_nonneg_left (channelMutualInfoNat_le_log_card_left _ _)
            ENNReal.toReal_nonneg
        · have hs0 : (siMarginal pUS s).toReal = 0 := by
            simp [not_not.mp hs]
          simp [hs0]
    _ = Real.log (Fintype.card U) := by
        rw [← Finset.sum_mul, (siMarginal pUS).sum_toReal_eq_one, one_mul]

/-- The image of any set of conditional channels under `siChannelMutualInfoNat pUS` is
bounded below by `0`. -/
theorem bddBelow_image_siChannelMutualInfoNat (pUS : PMF (U × S))
    (T : Set (DiscreteChannel (U × S) V)) :
    BddBelow (siChannelMutualInfoNat pUS '' T) :=
  ⟨0, by rintro _ ⟨W, _, rfl⟩; exact siChannelMutualInfoNat_nonneg pUS W⟩

/-- The image of any set of conditional channels under `siChannelMutualInfo pUS` is
bounded below by `0`. -/
theorem bddBelow_image_siChannelMutualInfo (pUS : PMF (U × S))
    (T : Set (DiscreteChannel (U × S) V)) :
    BddBelow (siChannelMutualInfo pUS '' T) :=
  ⟨0, by rintro _ ⟨W, _, rfl⟩; exact siChannelMutualInfo_nonneg pUS W⟩

/-- Monotonicity of `siRdFeasibleChannels` in the distortion threshold `D`. -/
theorem siRdFeasibleChannels_mono (pUS : PMF (U × S)) (d : U → V → ℝ) {D₁ D₂ : ℝ}
    (hD : D₁ ≤ D₂) :
    siRdFeasibleChannels pUS d D₁ ⊆ siRdFeasibleChannels pUS d D₂ :=
  fun _ hW ↦ le_trans hW hD

/-- Any feasible conditional channel bounds `siRateDistortionNat` from above. -/
theorem siRateDistortionNat_le_of_mem {pUS : PMF (U × S)} {d : U → V → ℝ} {D : ℝ}
    {W : DiscreteChannel (U × S) V} (hW : W ∈ siRdFeasibleChannels pUS d D) :
    siRateDistortionNat pUS d D ≤ siChannelMutualInfoNat pUS W :=
  csInf_le (bddBelow_image_siChannelMutualInfoNat pUS _) ⟨W, hW, rfl⟩

/-- Any feasible conditional channel bounds `siRateDistortion` from above. -/
theorem siRateDistortion_le_of_mem {pUS : PMF (U × S)} {d : U → V → ℝ} {D : ℝ}
    {W : DiscreteChannel (U × S) V} (hW : W ∈ siRdFeasibleChannels pUS d D) :
    siRateDistortion pUS d D ≤ siChannelMutualInfo pUS W :=
  csInf_le (bddBelow_image_siChannelMutualInfo pUS _) ⟨W, hW, rfl⟩

omit [Fintype U] [Fintype S] in
private lemma siChannelPolytope_isCompact :
    IsCompact {w : (U × S) → V → ℝ |
      (∀ z v, 0 ≤ w z v) ∧ ∀ z, ∑ v : V, w z v = 1} := by
  have hK_eq : {w : (U × S) → V → ℝ | (∀ z v, 0 ≤ w z v) ∧ ∀ z, ∑ v : V, w z v = 1} =
      (⋂ z : U × S, ⋂ v : V, {w : (U × S) → V → ℝ | 0 ≤ w z v}) ∩
        (⋂ z : U × S, {w : (U × S) → V → ℝ | ∑ v : V, w z v = 1}) := by ext w; simp
  have hK_closed :
      IsClosed {w : (U × S) → V → ℝ | (∀ z v, 0 ≤ w z v) ∧ ∀ z, ∑ v : V, w z v = 1} := by
    rw [hK_eq]
    exact (isClosed_iInter fun z ↦ isClosed_iInter fun v ↦
      isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun z ↦ isClosed_eq (by fun_prop) continuous_const)
  exact isCompact_Icc.of_isClosed_subset hK_closed fun w ⟨hw0, hw1⟩ ↦
    ⟨hw0, fun z v ↦ (Finset.single_le_sum (fun v' _ ↦ hw0 z v') (Finset.mem_univ v)).trans_eq
      (hw1 z)⟩

omit [Fintype U] [Fintype S] in
private lemma siChannel_of_polytope {w : (U × S) → V → ℝ}
    (hw0 : ∀ z v, 0 ≤ w z v) (hw1 : ∀ z, ∑ v : V, w z v = 1) :
    ∃ W : DiscreteChannel (U × S) V, ∀ z v, (W z v).toReal = w z v :=
  ⟨fun z ↦ PMF.ofFintype (fun v ↦ ENNReal.ofReal (w z v)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ hw0 z v, hw1 z, ENNReal.ofReal_one]),
    fun z v ↦ by rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw0 z v)]⟩

private def siPolyDist (pUS : PMF (U × S)) (d : U → V → ℝ) (w : (U × S) → V → ℝ) : ℝ :=
  ∑ u : U, ∑ s : S, ∑ v : V, (pUS (u, s)).toReal * w (u, s) v * d u v

private def siPolyMutualInfoNat (pUS : PMF (U × S)) (w : (U × S) → V → ℝ) : ℝ :=
  ∑ s : S, if hs : siMarginal pUS s ≠ 0 then
    (siMarginal pUS s).toReal *
      ((∑ v : V, Real.negMulLog (∑ u : U, (siFiberSourcePMF pUS s hs u).toReal * w (u, s) v)) -
        ∑ u : U, (siFiberSourcePMF pUS s hs u).toReal *
          ∑ v : V, Real.negMulLog (w (u, s) v))
  else 0

private lemma continuous_siPolyDist (pUS : PMF (U × S)) (d : U → V → ℝ) :
    Continuous (siPolyDist pUS d) := by unfold siPolyDist; fun_prop

private lemma continuous_siPolyMutualInfoNat (pUS : PMF (U × S)) :
    Continuous (siPolyMutualInfoNat (V := V) pUS) := by
  classical
  unfold siPolyMutualInfoNat
  have hterm : ∀ s : S, Continuous (fun w : (U × S) → V → ℝ ↦
      if hs : siMarginal pUS s ≠ 0 then
        (siMarginal pUS s).toReal *
          ((∑ v : V, Real.negMulLog (∑ u : U, (siFiberSourcePMF pUS s hs u).toReal * w (u, s) v)) -
            ∑ u : U, (siFiberSourcePMF pUS s hs u).toReal *
              ∑ v : V, Real.negMulLog (w (u, s) v))
      else 0) := by
    intro s
    by_cases hs : siMarginal pUS s = 0
    · simp only [hs, ne_eq, not_true_eq_false, ↓reduceDIte]
      exact continuous_const
    · simp only [hs, ne_eq, not_false_eq_true, ↓reduceDIte]
      fun_prop
  suffices hfin : ∀ T : Finset S, Continuous (fun w : (U × S) → V → ℝ ↦
      ∑ s ∈ T, if hs : siMarginal pUS s ≠ 0 then
        (siMarginal pUS s).toReal *
          ((∑ v : V, Real.negMulLog (∑ u : U, (siFiberSourcePMF pUS s hs u).toReal * w (u, s) v)) -
            ∑ u : U, (siFiberSourcePMF pUS s hs u).toReal *
              ∑ v : V, Real.negMulLog (w (u, s) v))
      else 0) from hfin Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert s T hnot ih =>
    simp_rw [Finset.sum_insert hnot]
    exact (hterm s).add ih

private lemma siPolyMutualInfoNat_channel (pUS : PMF (U × S))
    (W : DiscreteChannel (U × S) V) :
    siPolyMutualInfoNat pUS (fun z v ↦ (W z v).toReal) = siChannelMutualInfoNat pUS W := by
  unfold siPolyMutualInfoNat
  rw [siChannelMutualInfoNat_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs with hs
  · congr 1
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, pmfShannonEntropyReal_def]
    simp_rw [← toReal_channelOutputPMF_apply, pmfShannonEntropyReal_def]
  · rfl

/-- **Compact simplex attainment of `siRateDistortionNat`**: whenever `siRdFeasibleChannels pUS d D`
is nonempty, there exists a feasible conditional test channel attaining
`siChannelMutualInfoNat pUS W = siRateDistortionNat pUS d D`. -/
theorem siRateDistortionNat_attained {pUS : PMF (U × S)} {d : U → V → ℝ} {D : ℝ}
    (hfeas : (siRdFeasibleChannels pUS d D).Nonempty) :
    ∃ W ∈ siRdFeasibleChannels pUS d D,
      siChannelMutualInfoNat pUS W = siRateDistortionNat pUS d D := by
  obtain ⟨W₁, hW₁⟩ := hfeas
  have hV_ne : Nonempty V := by
    obtain ⟨z₀, _⟩ := pUS.support_nonempty
    exact (W₁ z₀).support_nonempty.nonempty
  let KD : Set ((U × S) → V → ℝ) :=
    {w | (∀ z v, 0 ≤ w z v) ∧ ∀ z, ∑ v : V, w z v = 1} ∩ {w | siPolyDist pUS d w ≤ D}
  have hKD_compact : IsCompact KD :=
    (siChannelPolytope_isCompact (U := U) (S := S) (V := V)).of_isClosed_subset
      ((siChannelPolytope_isCompact (U := U) (S := S) (V := V)).isClosed.inter
        (isClosed_le (continuous_siPolyDist pUS d) continuous_const)) Set.inter_subset_left
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hKD_compact.exists_isMinOn
    ⟨fun z v ↦ (W₁ z v).toReal,
      ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun z ↦ (W₁ z).sum_toReal_eq_one⟩, hW₁⟩
    (continuous_siPolyMutualInfoNat (V := V) pUS).continuousOn
  obtain ⟨W₀, hW₀⟩ := siChannel_of_polytope hw₀_mem.1.1 hw₀_mem.1.2
  have hw₀_eq : (fun z v ↦ (W₀ z v).toReal) = w₀ := funext fun z ↦ funext (hW₀ z)
  have hW₀_dist : W₀ ∈ siRdFeasibleChannels pUS d D := by
    change siPolyDist pUS d (fun z v ↦ (W₀ z v).toReal) ≤ D; exact hw₀_eq ▸ hw₀_mem.2
  refine ⟨W₀, hW₀_dist, le_antisymm ?_ (siRateDistortionNat_le_of_mem hW₀_dist)⟩
  refine le_csInf ⟨siChannelMutualInfoNat pUS W₀, W₀, hW₀_dist, rfl⟩ ?_
  rintro _ ⟨W, hW, rfl⟩
  rw [← siPolyMutualInfoNat_channel pUS W₀, ← siPolyMutualInfoNat_channel pUS W, hw₀_eq]
  exact hw₀_min ⟨⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun z ↦ (W z).sum_toReal_eq_one⟩, hW⟩

/-- **Scaling identity**: `siRateDistortionNat pUS d D = Real.log 2 * siRateDistortion pUS d D`
whenever `siRdFeasibleChannels pUS d D` is nonempty. -/
theorem siRateDistortionNat_eq_log_two_mul {pUS : PMF (U × S)} {d : U → V → ℝ} {D : ℝ}
    (hfeas : (siRdFeasibleChannels pUS d D).Nonempty) :
    siRateDistortionNat pUS d D = Real.log 2 * siRateDistortion pUS d D := by
  obtain ⟨W₀, hW₀_feas, hW₀_eq⟩ := siRateDistortionNat_attained hfeas
  have hlog2 := log_two_pos_si
  refine le_antisymm ?_ ?_
  · rw [siRateDistortion_def, mul_comm, ← div_le_iff₀ hlog2]
    refine le_csInf (hfeas.image _) ?_
    rintro _ ⟨W, hW, rfl⟩
    rw [siChannelMutualInfo_def]
    exact div_le_div_of_nonneg_right (siRateDistortionNat_le_of_mem hW) hlog2.le
  · rw [← hW₀_eq]
    have hle : siRateDistortion pUS d D ≤ siChannelMutualInfo pUS W₀ :=
      siRateDistortion_le_of_mem hW₀_feas
    rw [siChannelMutualInfo_def, le_div_iff₀ hlog2] at hle
    simpa [mul_comm] using hle

/-- **Compact simplex attainment of base-$2$ `siRateDistortion`**: whenever
`siRdFeasibleChannels pUS d D` is nonempty, there exists a feasible conditional test channel
attaining `siChannelMutualInfo pUS W = siRateDistortion pUS d D`. -/
theorem siRateDistortion_attained {pUS : PMF (U × S)} {d : U → V → ℝ} {D : ℝ}
    (hfeas : (siRdFeasibleChannels pUS d D).Nonempty) :
    ∃ W ∈ siRdFeasibleChannels pUS d D,
      siChannelMutualInfo pUS W = siRateDistortion pUS d D := by
  obtain ⟨W₀, hW₀_feas, hW₀_eq⟩ := siRateDistortionNat_attained hfeas
  refine ⟨W₀, hW₀_feas, ?_⟩
  rw [siChannelMutualInfo_def, hW₀_eq, siRateDistortionNat_eq_log_two_mul hfeas,
    mul_div_cancel_left₀ _ log_two_pos_si.ne']

/-- Nonnegativity of `siRateDistortionNat` whenever `siRdFeasibleChannels pUS d D` is nonempty. -/
theorem siRateDistortionNat_nonneg {pUS : PMF (U × S)} {d : U → V → ℝ} {D : ℝ}
    (hfeas : (siRdFeasibleChannels pUS d D).Nonempty) :
    0 ≤ siRateDistortionNat pUS d D :=
  le_csInf (hfeas.image _) (by rintro _ ⟨W, _, rfl⟩; exact siChannelMutualInfoNat_nonneg pUS W)

/-- Nonnegativity of `siRateDistortion` whenever `siRdFeasibleChannels pUS d D` is nonempty. -/
theorem siRateDistortion_nonneg {pUS : PMF (U × S)} {d : U → V → ℝ} {D : ℝ}
    (hfeas : (siRdFeasibleChannels pUS d D).Nonempty) :
    0 ≤ siRateDistortion pUS d D :=
  le_csInf (hfeas.image _) (by rintro _ ⟨W, _, rfl⟩; exact siChannelMutualInfo_nonneg pUS W)

/-- Antitonicity of `siRateDistortionNat pUS d` on its feasible distortion domain. -/
theorem siRateDistortionNat_anti (pUS : PMF (U × S)) (d : U → V → ℝ) {D₁ D₂ : ℝ}
    (hfeas₁ : (siRdFeasibleChannels pUS d D₁).Nonempty) (hD : D₁ ≤ D₂) :
    siRateDistortionNat pUS d D₂ ≤ siRateDistortionNat pUS d D₁ :=
  csInf_le_csInf (bddBelow_image_siChannelMutualInfoNat pUS _) (hfeas₁.image _)
    (Set.image_mono (siRdFeasibleChannels_mono pUS d hD))

/-- Antitonicity of `siRateDistortion pUS d` on its feasible distortion domain. -/
theorem siRateDistortion_anti (pUS : PMF (U × S)) (d : U → V → ℝ) {D₁ D₂ : ℝ}
    (hfeas₁ : (siRdFeasibleChannels pUS d D₁).Nonempty) (hD : D₁ ≤ D₂) :
    siRateDistortion pUS d D₂ ≤ siRateDistortion pUS d D₁ :=
  csInf_le_csInf (bddBelow_image_siChannelMutualInfo pUS _) (hfeas₁.image _)
    (Set.image_mono (siRdFeasibleChannels_mono pUS d hD))

private lemma siExpectedDistortion_channelMix {a b : ℝ≥0} (hab : a + b = 1)
    (pUS : PMF (U × S)) (W₁ W₂ : DiscreteChannel (U × S) V) (d : U → V → ℝ) :
    siExpectedDistortion pUS (channelMix hab W₁ W₂) d =
      (a : ℝ) * siExpectedDistortion pUS W₁ d + (b : ℝ) * siExpectedDistortion pUS W₂ d := by
  simp only [siExpectedDistortion_eq_expectedDistortion, expectedDistortion_channelMix]

private lemma channelMix_mem_siRdFeasibleChannels {pUS : PMF (U × S)} {d : U → V → ℝ}
    {D₁ D₂ : ℝ} {a b : ℝ≥0} (hab : a + b = 1) {W₁ W₂ : DiscreteChannel (U × S) V}
    (hW₁ : W₁ ∈ siRdFeasibleChannels pUS d D₁) (hW₂ : W₂ ∈ siRdFeasibleChannels pUS d D₂) :
    channelMix hab W₁ W₂ ∈ siRdFeasibleChannels pUS d ((a : ℝ) * D₁ + (b : ℝ) * D₂) := by
  rw [mem_siRdFeasibleChannels_iff, siExpectedDistortion_channelMix]
  exact add_le_add (mul_le_mul_of_nonneg_left hW₁ a.coe_nonneg)
    (mul_le_mul_of_nonneg_left hW₂ b.coe_nonneg)

/-- Mixture convexity inequality for `siRateDistortionNat`. -/
theorem siRateDistortionNat_mix_le (pUS : PMF (U × S)) (d : U → V → ℝ) {D₁ D₂ : ℝ}
    (hfeas₁ : (siRdFeasibleChannels pUS d D₁).Nonempty)
    (hfeas₂ : (siRdFeasibleChannels pUS d D₂).Nonempty)
    {a b : ℝ≥0} (hab : a + b = 1) :
    siRateDistortionNat pUS d ((a : ℝ) * D₁ + (b : ℝ) * D₂) ≤
      (a : ℝ) * siRateDistortionNat pUS d D₁ + (b : ℝ) * siRateDistortionNat pUS d D₂ := by
  obtain ⟨W₁, hW₁, rfl_W₁⟩ := siRateDistortionNat_attained hfeas₁
  obtain ⟨W₂, hW₂, rfl_W₂⟩ := siRateDistortionNat_attained hfeas₂
  rw [← rfl_W₁, ← rfl_W₂]
  exact (siRateDistortionNat_le_of_mem
    (channelMix_mem_siRdFeasibleChannels hab hW₁ hW₂)).trans
    (siChannelMutualInfoNat_channelMix_le hab pUS W₁ W₂)

/-- **Convexity of `siRateDistortionNat pUS d`** on its feasible distortion domain. -/
theorem siRateDistortionNat_convexOn (pUS : PMF (U × S)) (d : U → V → ℝ) :
    ConvexOn ℝ {D : ℝ | (siRdFeasibleChannels pUS d D).Nonempty}
      (siRateDistortionNat pUS d) := by
  refine ⟨?_, ?_⟩
  · rintro D₁ ⟨W₁, hW₁⟩ D₂ ⟨W₂, hW₂⟩ a b ha hb hab
    let a' : ℝ≥0 := ⟨a, ha⟩; let b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := Nonneg.ext hab
    exact ⟨channelMix hab' W₁ W₂, channelMix_mem_siRdFeasibleChannels hab' hW₁ hW₂⟩
  · rintro D₁ hfeas₁ D₂ hfeas₂ a b ha hb hab
    let a' : ℝ≥0 := ⟨a, ha⟩; let b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := Nonneg.ext hab
    exact siRateDistortionNat_mix_le pUS d hfeas₁ hfeas₂ hab'

/-- **Convexity of `siRateDistortion pUS d`** on its feasible distortion domain. -/
theorem siRateDistortion_convexOn (pUS : PMF (U × S)) (d : U → V → ℝ) :
    ConvexOn ℝ {D : ℝ | (siRdFeasibleChannels pUS d D).Nonempty} (siRateDistortion pUS d) := by
  refine ⟨(siRateDistortionNat_convexOn pUS d).1, ?_⟩
  rintro D₁ hfeas₁ D₂ hfeas₂ a b ha hb hab
  let a' : ℝ≥0 := ⟨a, ha⟩; let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := Nonneg.ext hab
  have hfeas₁₂ : (siRdFeasibleChannels pUS d (a * D₁ + b * D₂)).Nonempty :=
    (siRateDistortionNat_convexOn pUS d).1 hfeas₁ hfeas₂ ha hb hab
  have hmix := siRateDistortionNat_mix_le pUS d hfeas₁ hfeas₂ hab'
  have h0 : (a' : ℝ) * D₁ + (b' : ℝ) * D₂ = a * D₁ + b * D₂ := rfl
  rw [h0, siRateDistortionNat_eq_log_two_mul hfeas₁₂, siRateDistortionNat_eq_log_two_mul hfeas₁,
    siRateDistortionNat_eq_log_two_mul hfeas₂] at hmix
  have hlog2 := log_two_pos_si
  have hle : Real.log 2 * siRateDistortion pUS d (a * D₁ + b * D₂) ≤
      Real.log 2 * (a * siRateDistortion pUS d D₁ + b * siRateDistortion pUS d D₂) := by
    calc Real.log 2 * siRateDistortion pUS d (a * D₁ + b * D₂)
        ≤ (a' : ℝ) * (Real.log 2 * siRateDistortion pUS d D₁) +
            (b' : ℝ) * (Real.log 2 * siRateDistortion pUS d D₂) := hmix
      _ = Real.log 2 * (a * siRateDistortion pUS d D₁ + b * siRateDistortion pUS d D₂) := by
          change a * (Real.log 2 * siRateDistortion pUS d D₁) +
            b * (Real.log 2 * siRateDistortion pUS d D₂) = _
          ring
  exact le_of_mul_le_mul_left hle hlog2

/-- Conditional entropy upper bound when zero distortion is feasible:
`siRateDistortion pUS d 0 ≤ H(U | S) / log 2`. -/
theorem siRateDistortion_le_condEntropy {pUS : PMF (U × S)} {d : U → V → ℝ}
    {W₀ : DiscreteChannel (U × S) V} (hW : W₀ ∈ siRdFeasibleChannels pUS d 0) :
    siRateDistortion pUS d 0 ≤
      (∑ s : S, if hs : siMarginal pUS s ≠ 0 then
        (siMarginal pUS s).toReal * pmfShannonEntropyReal (siFiberSourcePMF pUS s hs) else 0) /
        Real.log 2 := by
  have hle : siRateDistortion pUS d 0 ≤ siChannelMutualInfo pUS W₀ :=
    siRateDistortion_le_of_mem hW
  exact hle.trans (div_le_div_of_nonneg_right (siChannelMutualInfoNat_le_condEntropy pUS W₀)
    log_two_pos_si.le)

/-- Side information never increases the rate-distortion function:
`siRateDistortion pUS d D ≤ rateDistortion (pUS.map Prod.fst) d D / Real.log 2`. -/
theorem siRateDistortion_le_rateDistortion (pUS : PMF (U × S)) (d : U → V → ℝ) (D : ℝ)
    (hfeas : (rdFeasibleChannels (pUS.map Prod.fst) d D).Nonempty) :
    siRateDistortion pUS d D ≤ rateDistortion (pUS.map Prod.fst) d D / Real.log 2 := by
  obtain ⟨W₀, hW₀_feas, hW₀_eq⟩ := rateDistortion_attained hfeas
  let W_si : DiscreteChannel (U × S) V := fun z ↦ W₀ z.1
  have hW_si_feas : W_si ∈ siRdFeasibleChannels pUS d D := by
    rw [mem_siRdFeasibleChannels_iff, siExpectedDistortion_def]
    have hsum : (∑ u : U, ∑ s : S, ∑ v : V,
        (pUS (u, s)).toReal * (W_si (u, s) v).toReal * d u v) =
        expectedDistortion (pUS.map Prod.fst) W₀ d := by
      rw [expectedDistortion_def]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp_rw [← Finset.sum_mul, W_si]
      have hu : (∑ s : S, (pUS (u, s)).toReal) = (pUS.map Prod.fst u).toReal := by
        rw [PMF.map_fst_apply_fintype,
          ENNReal.toReal_sum fun s _ ↦ pUS.apply_ne_top (u, s)]
      rw [← Finset.sum_mul, hu]
    rw [hsum]
    exact hW₀_feas
  have hmi : siChannelMutualInfoNat pUS W_si ≤ channelMutualInfoNat (pUS.map Prod.fst) W₀ :=
    siChannelMutualInfoNat_comp_fst_le pUS W₀
  refine (siRateDistortion_le_of_mem hW_si_feas).trans ?_
  rw [siChannelMutualInfo_def, ← hW₀_eq]
  exact div_le_div_of_nonneg_right hmi log_two_pos_si.le

/-- **Variational fiber decomposition**: whenever `siRdFeasibleChannels pUS d D` is nonempty
(noting `PMF (U × S)` guarantees `S` is nonempty), `siRateDistortion pUS d D` equals the infimum
of `∑ s : p_S(s) ≠ 0, p_S(s) * R(p_{U | S=s}, d, D_s) / log 2` over feasible fiber budgets `D_s`
with `∑ s : p_S(s) ≠ 0, p_S(s) * D_s ≤ D`. -/
theorem siRateDistortion_eq_sum_fiber (pUS : PMF (U × S)) (d : U → V → ℝ) (D : ℝ)
    (hfeas : (siRdFeasibleChannels pUS d D).Nonempty) :
    siRateDistortion pUS d D =
      sInf ((fun D_f : S → ℝ ↦
        (∑ s : S, if hs : siMarginal pUS s ≠ 0 then
          (siMarginal pUS s).toReal *
            rateDistortion (siFiberSourcePMF pUS s hs) d (D_f s) else 0) / Real.log 2) ''
        {D_f : S → ℝ |
          (∀ s (hs : siMarginal pUS s ≠ 0),
            (rdFeasibleChannels (siFiberSourcePMF pUS s hs) d (D_f s)).Nonempty) ∧
          (∑ s : S, if _hs : siMarginal pUS s ≠ 0 then
            (siMarginal pUS s).toReal * D_f s else 0) ≤ D}) := by
  classical
  let F : Set (S → ℝ) := {D_f : S → ℝ |
    (∀ s (hs : siMarginal pUS s ≠ 0),
      (rdFeasibleChannels (siFiberSourcePMF pUS s hs) d (D_f s)).Nonempty) ∧
    (∑ s : S, if _hs : siMarginal pUS s ≠ 0 then
      (siMarginal pUS s).toReal * D_f s else 0) ≤ D}
  let g : (S → ℝ) → ℝ := fun D_f ↦
    (∑ s : S, if hs : siMarginal pUS s ≠ 0 then
      (siMarginal pUS s).toReal * rateDistortion (siFiberSourcePMF pUS s hs) d (D_f s)
    else 0) / Real.log 2
  have hbdd : BddBelow (g '' F) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨D_f, hDf, rfl⟩
    refine div_nonneg (Finset.sum_nonneg fun s _ ↦ ?_) log_two_pos_si.le
    split_ifs with hs
    · exact mul_nonneg ENNReal.toReal_nonneg (rateDistortion_nonneg (hDf.1 s hs))
    · exact le_rfl
  obtain ⟨W₀, hW₀_feas, hW₀_eq⟩ := siRateDistortion_attained hfeas
  let D₀ : S → ℝ := fun s ↦ if hs : siMarginal pUS s ≠ 0 then
    expectedDistortion (siFiberSourcePMF pUS s hs) (fun u ↦ W₀ (u, s)) d else 0
  have hD₀_mem : D₀ ∈ F := by
    refine ⟨fun s hs ↦ ⟨fun u ↦ W₀ (u, s), ?_⟩, ?_⟩
    · simp [D₀, hs]
    · have hsum : (∑ s : S, if _hs : siMarginal pUS s ≠ 0 then
          (siMarginal pUS s).toReal * D₀ s else 0) = siExpectedDistortion pUS W₀ d := by
        rw [siExpectedDistortion_eq_sum_fiber]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs with hs
        · simp [D₀, hs]
        · rfl
      exact hsum.le.trans hW₀_feas
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨g D₀, D₀, hD₀_mem, rfl⟩ ?_
    rintro _ ⟨D_f, hDf, rfl⟩
    have hfib : ∀ s : S, ∃ W_s : DiscreteChannel U V,
        ∀ hs : siMarginal pUS s ≠ 0,
          W_s ∈ rdFeasibleChannels (siFiberSourcePMF pUS s hs) d (D_f s) ∧
            channelMutualInfoNat (siFiberSourcePMF pUS s hs) W_s =
              rateDistortion (siFiberSourcePMF pUS s hs) d (D_f s) := by
      intro s
      by_cases hs : siMarginal pUS s = 0
      · obtain ⟨W_any, _⟩ := hfeas
        exact ⟨fun u ↦ W_any (u, s), fun hne ↦ False.elim (hne hs)⟩
      · obtain ⟨W_s, hW_s_feas, hW_s_eq⟩ := rateDistortion_attained (hDf.1 s hs)
        exact ⟨W_s, fun _ ↦ ⟨hW_s_feas, hW_s_eq⟩⟩
    choose W_f hW_f using hfib
    let W_comb : DiscreteChannel (U × S) V := fun z ↦ W_f z.2 z.1
    have hW_comb_feas : W_comb ∈ siRdFeasibleChannels pUS d D := by
      rw [mem_siRdFeasibleChannels_iff, siExpectedDistortion_eq_sum_fiber]
      calc ∑ s : S, (if hs : siMarginal pUS s ≠ 0 then
              (siMarginal pUS s).toReal *
                expectedDistortion (siFiberSourcePMF pUS s hs) (fun u ↦ W_comb (u, s)) d else 0)
          ≤ ∑ s : S, (if _hs : siMarginal pUS s ≠ 0 then
              (siMarginal pUS s).toReal * D_f s else 0) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            split_ifs with hs
            · exact mul_le_mul_of_nonneg_left (hW_f s hs).1 ENNReal.toReal_nonneg
            · exact le_rfl
        _ ≤ D := hDf.2
    have hmi_eq : siChannelMutualInfo pUS W_comb = g D_f := by
      rw [siChannelMutualInfo_def, siChannelMutualInfoNat_def]
      dsimp only [g]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hs
      · rw [(hW_f s hs).2]
      · rfl
    exact (siRateDistortion_le_of_mem hW_comb_feas).trans_eq hmi_eq
  · have hle_gD₀ : sInf (g '' F) ≤ g D₀ := csInf_le hbdd ⟨D₀, hD₀_mem, rfl⟩
    refine le_trans hle_gD₀ ?_
    dsimp only [g]
    rw [← hW₀_eq, siChannelMutualInfo_def, siChannelMutualInfoNat_def]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ ↦ ?_) log_two_pos_si.le
    split_ifs with hs
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact rateDistortion_le_of_mem_rdFeasibleChannels (by simp [D₀, hs])
    · exact le_rfl

/-- **Zero-rate characterization**: `siRateDistortion pUS d D = 0` holds if and only if there
exists a deterministic map `g : S → V` achieving expected distortion at most `D`. -/
theorem siRateDistortion_eq_zero_iff (pUS : PMF (U × S)) (d : U → V → ℝ) (D : ℝ)
    (hfeas : (siRdFeasibleChannels pUS d D).Nonempty) :
    siRateDistortion pUS d D = 0 ↔
      ∃ g : S → V, ∑ u : U, ∑ s : S, (pUS (u, s)).toReal * d u (g s) ≤ D := by
  classical
  refine ⟨fun h0 ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · obtain ⟨W₀, hW₀_feas, hW₀_eq⟩ := siRateDistortion_attained hfeas
    have hmi_nat0 : siChannelMutualInfoNat pUS W₀ = 0 := by
      have hmi0 : siChannelMutualInfo pUS W₀ = 0 := hW₀_eq.trans h0
      rw [siChannelMutualInfo_def, div_eq_zero_iff] at hmi0
      exact hmi0.resolve_right log_two_pos_si.ne'
    have hfiber0 : ∀ s : S, ∀ hs : siMarginal pUS s ≠ 0,
        channelMutualInfoNat (siFiberSourcePMF pUS s hs) (fun u ↦ W₀ (u, s)) = 0 := by
      rw [siChannelMutualInfoNat_def] at hmi_nat0
      have hnn : ∀ s : S, 0 ≤ if hs : siMarginal pUS s ≠ 0 then
          (siMarginal pUS s).toReal *
            channelMutualInfoNat (siFiberSourcePMF pUS s hs) (fun u ↦ W₀ (u, s))
          else 0 := fun s ↦ by
        split_ifs with hs
        · exact mul_nonneg ENNReal.toReal_nonneg (channelMutualInfoNat_nonneg _ _)
        · exact le_rfl
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ hnn s).1 hmi_nat0
      intro s hs
      have hs0 := hall s (Finset.mem_univ s)
      rw [discrete_dite_eq_left hs, mul_eq_zero] at hs0
      exact hs0.resolve_left (ENNReal.toReal_pos hs (PMF.apply_ne_top _ _)).ne'
    have hV_ne : Nonempty V := by
      obtain ⟨z₀, _⟩ := pUS.support_nonempty
      exact (W₀ z₀).support_nonempty.nonempty
    let v_opt : S → V := fun s ↦
      (Finset.univ.exists_min_image (fun v : V ↦ ∑ u : U, (pUS (u, s)).toReal * d u v)
        Finset.univ_nonempty).choose
    have hv_opt_spec : ∀ (s : S) (v : V),
        ∑ u : U, (pUS (u, s)).toReal * d u (v_opt s) ≤
          ∑ u : U, (pUS (u, s)).toReal * d u v := fun s v ↦
      (Finset.univ.exists_min_image (fun v' : V ↦ ∑ u : U, (pUS (u, s)).toReal * d u v')
        Finset.univ_nonempty).choose_spec.2 v (Finset.mem_univ v)
    refine ⟨v_opt, ?_⟩
    have hfiber_le : ∀ s : S, (∑ u : U, (pUS (u, s)).toReal * d u (v_opt s)) ≤
        ∑ u : U, ∑ v : V, (pUS (u, s)).toReal * (W₀ (u, s) v).toReal * d u v := by
      intro s
      by_cases hs : siMarginal pUS s = 0
      · have hsum0 : ∑ u : U, (pUS (u, s)).toReal = 0 := by
          rw [← toReal_siMarginal_apply_fintype, hs, ENNReal.toReal_zero]
        have hu0 : ∀ u : U, (pUS (u, s)).toReal = 0 := fun u ↦
          le_antisymm ((Finset.single_le_sum (f := fun u' ↦ (pUS (u', s)).toReal)
            (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ u)).trans_eq hsum0)
            ENNReal.toReal_nonneg
        simp [hu0]
      · have hmi := hfiber0 s hs
        let _ : MeasurableSpace U := ⊤
        let _ : MeasurableSpace V := ⊤
        have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
        have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
        let J := channelJointPMF (siFiberSourcePMF pUS s hs) (fun u ↦ W₀ (u, s))
        have hmi_zero : mutualInfo J.toMeasure = 0 := by
          have htr := toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat
            (siFiberSourcePMF pUS s hs) (fun u ↦ W₀ (u, s))
          rw [hmi] at htr
          exact ((ENNReal.toReal_eq_zero_iff _).1 htr).resolve_right
            (mutualInfo_ne_top_of_fintype _)
        have hJ_prod := mutualInfo_eq_zero_iff.1 hmi_zero
        let q_s : PMF V := channelOutputPMF (siFiberSourcePMF pUS s hs) (fun u ↦ W₀ (u, s))
        have hW₀_indep : ∀ u v, (siFiberSourcePMF pUS s hs u).toReal * (W₀ (u, s) v).toReal =
            (siFiberSourcePMF pUS s hs u).toReal * (q_s v).toReal := by
          intro u v
          have hsing := congrArg (fun m : Measure (U × V) ↦ m.real {(u, v)}) hJ_prod
          rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
            channelJointPMF_apply, ENNReal.toReal_mul] at hsing
          have hfst : J.toMeasure.fst = (siFiberSourcePMF pUS s hs).toMeasure := by
            rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_channelJointPMF]
          have hsnd : J.toMeasure.snd = q_s.toMeasure := by
            rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, map_snd_channelJointPMF]
          rw [← Set.singleton_prod_singleton, Measure.real, Measure.prod_prod,
            ENNReal.toReal_mul, hfst, hsnd,
            PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
            PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hsing
          exact hsing
        have hmult : ∀ u v, (pUS (u, s)).toReal * (W₀ (u, s) v).toReal =
            (pUS (u, s)).toReal * (q_s v).toReal := fun u v ↦ by
          calc (pUS (u, s)).toReal * (W₀ (u, s) v).toReal
              = (siMarginal pUS s).toReal *
                  ((siFiberSourcePMF pUS s hs u).toReal * (W₀ (u, s) v).toReal) := by
                rw [← mul_assoc, toReal_siMarginal_mul_siFiberSourcePMF]
            _ = (siMarginal pUS s).toReal *
                  ((siFiberSourcePMF pUS s hs u).toReal * (q_s v).toReal) := by
                rw [hW₀_indep u v]
            _ = (pUS (u, s)).toReal * (q_s v).toReal := by
                rw [← mul_assoc, toReal_siMarginal_mul_siFiberSourcePMF]
        calc ∑ u : U, (pUS (u, s)).toReal * d u (v_opt s)
            = ∑ v : V, (q_s v).toReal * ∑ u : U, (pUS (u, s)).toReal * d u (v_opt s) := by
              rw [← Finset.sum_mul, q_s.sum_toReal_eq_one, one_mul]
          _ ≤ ∑ v : V, (q_s v).toReal * ∑ u : U, (pUS (u, s)).toReal * d u v :=
              Finset.sum_le_sum fun v _ ↦
                mul_le_mul_of_nonneg_left (hv_opt_spec s v) ENNReal.toReal_nonneg
          _ = ∑ u : U, ∑ v : V, (pUS (u, s)).toReal * (W₀ (u, s) v).toReal * d u v := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
              have hm := hmult u v
              calc (q_s v).toReal * ((pUS (u, s)).toReal * d u v)
                  = ((pUS (u, s)).toReal * (q_s v).toReal) * d u v := by ring
                _ = ((pUS (u, s)).toReal * (W₀ (u, s) v).toReal) * d u v := by rw [← hm]
    calc ∑ u : U, ∑ s : S, (pUS (u, s)).toReal * d u (v_opt s)
        = ∑ s : S, ∑ u : U, (pUS (u, s)).toReal * d u (v_opt s) := Finset.sum_comm
      _ ≤ ∑ s : S, ∑ u : U, ∑ v : V, (pUS (u, s)).toReal * (W₀ (u, s) v).toReal * d u v :=
          Finset.sum_le_sum fun s _ ↦ hfiber_le s
      _ = siExpectedDistortion pUS W₀ d := by rw [siExpectedDistortion_def, Finset.sum_comm]
      _ ≤ D := hW₀_feas
  · let Wg : DiscreteChannel (U × S) V := fun z ↦ PMF.pure (g z.2)
    have hWg_feas : Wg ∈ siRdFeasibleChannels pUS d D := by
      rw [mem_siRdFeasibleChannels_iff, siExpectedDistortion_def]
      have hsum : (∑ u : U, ∑ s : S, ∑ v : V,
          (pUS (u, s)).toReal * (Wg (u, s) v).toReal * d u v) =
          ∑ u : U, ∑ s : S, (pUS (u, s)).toReal * d u (g s) := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_eq_single (g s)]
        · simp [Wg, PMF.pure_apply]
        · intro v _ hv; simp [Wg, PMF.pure_apply, hv]
        · intro hgs; exact False.elim (hgs (Finset.mem_univ _))
      rwa [hsum]
    have hmi0 : siChannelMutualInfo pUS Wg = 0 :=
      siChannelMutualInfo_comp_snd pUS (fun s ↦ PMF.pure (g s))
    exact le_antisymm ((siRateDistortion_le_of_mem hWg_feas).trans_eq hmi0)
      (siRateDistortion_nonneg hfeas)

end PropertiesAndAttainment

end InformationTheory

end
