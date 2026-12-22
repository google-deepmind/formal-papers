module

public import PaperLib.InformationTheory.Entropy.BinaryMarkov
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Finite.BinaryEntropy
public import PaperLib.InformationTheory.Entropy.Pinning
public import PaperLib.InformationTheory.RateDistortion.InformationBottleneck.SideInformation
public import Mathlib.Probability.Independence.Conditional

/-!
# Finite-Alphabet Markov Chains, Data Processing, and Binary Fano in Bits

Three-variable discrete-time Markov chains $X - Y - Z$, equivalence of the Markov property with
vanishing conditional mutual information, the conditional-independence bridge on standard Borel
spaces, the data-processing inequality for mutual information in nats and bits, and the binary
Fano inequality in bits.

## Main declarations

- `InformationTheory.IsMarkovChain`, `InformationTheory.isMarkovChain_def`,
  `InformationTheory.isMarkovChain_iff`: three-variable Markov chain predicate $X - Y - Z$ via
  cylinder-probability factorization.
- `InformationTheory.mutualInfoRVBase2_eq_sub_condEntropyRVTwo`,
  `InformationTheory.condMutualInfoRVBase2_eq_cond_sub`: base-$2$ entropy-reduction and
  entropy-drop bridge identities connecting `mutualInfoRVBase2`, `condMutualInfoRVBase2`,
  `shannonEntropyRVTwo`, and `condEntropyRVTwo`.
- `InformationTheory.isMarkovChain_iff_condMutualInfoRVReal_eq_zero`,
  `InformationTheory.isMarkovChain_iff_condMutualInfoRVBase2_eq_zero`,
  `InformationTheory.IsMarkovChain.symm`, `InformationTheory.isMarkovChain_comm`,
  `InformationTheory.isMarkovChain_comp`, `InformationTheory.IsMarkovChain.of_condIndepFun`:
  characterizations, symmetry, deterministic post-processing, and standard-Borel conditional
  independence bridge.
- `InformationTheory.IsMarkovChain.mutualInfoRV_le`,
  `InformationTheory.IsMarkovChain.mutualInfoRVBase2_le`: data-processing inequalities in nats and
  bits.
- `InformationTheory.shannonEntropyRVTwo_eq_one_of_card_two`,
  `InformationTheory.condEntropyRVTwo_le_realBinaryEntropyBits_of_card_two`,
  `InformationTheory.sub_realBinaryEntropyBits_le_mutualInfoRVBase2`: binary Fano inequalities in
  bits.
- `InformationTheory.exists_bool_isMarkovChain_and_not_isMarkovChain`: concrete positive and
  negative Markov-chain witnesses on `Bool`.

## References

* Chenyang Sun, *Noise Quantification and Control in Circuits via Strong Data-Processing
  Inequalities*, arXiv:2507.15108 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set PaperLib.InformationTheory

namespace InformationTheory

section Definitions

/-- Discrete-time three-variable Markov chain $X - Y - Z$ under a measure $P$: for every
$(x, y, z) \in X \times Y \times Z$,
$P(\{X = x\} \cap \{Y = y\} \cap \{Z = z\}) P(\{Y = y\}) =
P(\{X = x\} \cap \{Y = y\}) P(\{Z = z\} \cap \{Y = y\})$. -/
@[expose] def IsMarkovChain {Ω X Y Z : Type*} [MeasurableSpace Ω]
    (X_rv : Ω → X) (Y_rv : Ω → Y) (Z_rv : Ω → Z) (P : Measure Ω) : Prop :=
  ∀ (x : X) (y : Y) (z : Z),
    P.real (X_rv ⁻¹' {x} ∩ (Y_rv ⁻¹' {y} ∩ Z_rv ⁻¹' {z})) * P.real (Y_rv ⁻¹' {y}) =
      P.real (X_rv ⁻¹' {x} ∩ Y_rv ⁻¹' {y}) * P.real (Z_rv ⁻¹' {z} ∩ Y_rv ⁻¹' {y})

/-- Definitional unfolding of `IsMarkovChain`. -/
theorem isMarkovChain_def {Ω X Y Z : Type*} [MeasurableSpace Ω]
    (X_rv : Ω → X) (Y_rv : Ω → Y) (Z_rv : Ω → Z) (P : Measure Ω) :
    IsMarkovChain X_rv Y_rv Z_rv P ↔
      ∀ (x : X) (y : Y) (z : Z),
        P.real (X_rv ⁻¹' {x} ∩ (Y_rv ⁻¹' {y} ∩ Z_rv ⁻¹' {z})) * P.real (Y_rv ⁻¹' {y}) =
          P.real (X_rv ⁻¹' {x} ∩ Y_rv ⁻¹' {y}) * P.real (Z_rv ⁻¹' {z} ∩ Y_rv ⁻¹' {y}) :=
  Iff.rfl

/-- Pointwise cylinder-probability characterization of `IsMarkovChain`. -/
@[simp, grind =]
theorem isMarkovChain_iff {Ω X Y Z : Type*} [MeasurableSpace Ω]
    (X_rv : Ω → X) (Y_rv : Ω → Y) (Z_rv : Ω → Z) (P : Measure Ω) :
    IsMarkovChain X_rv Y_rv Z_rv P ↔
      ∀ (x : X) (y : Y) (z : Z),
        P.real (X_rv ⁻¹' {x} ∩ (Y_rv ⁻¹' {y} ∩ Z_rv ⁻¹' {z})) * P.real (Y_rv ⁻¹' {y}) =
          P.real (X_rv ⁻¹' {x} ∩ Y_rv ⁻¹' {y}) * P.real (Z_rv ⁻¹' {z} ∩ Y_rv ⁻¹' {y}) :=
  Iff.rfl

end Definitions

section Base2Bridges

/-- Base-$2$ entropy-reduction identity: $I_2(U; V) = H_2(U) - H_2(U \mid V)$. -/
theorem mutualInfoRVBase2_eq_sub_condEntropyRVTwo {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRVBase2 U V P = shannonEntropyRVTwo U P - condEntropyRVTwo U V P := by
  rw [mutualInfoRVBase2_def, shannonEntropyRVTwo_def, condEntropyRVTwo_def,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV, sub_div]

/-- Base-$2$ entropy-drop identity: $I_2(U; V \mid W) = H_2(U \mid W) - H_2(U \mid V, W)$. -/
theorem condMutualInfoRVBase2_eq_cond_sub {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRVBase2 U V W P =
      condEntropyRVTwo U W P - condEntropyRVTwo U (fun ω ↦ (V ω, W ω)) P := by
  rw [condMutualInfoRVBase2_eq_div hU hV hW, condEntropyRVTwo_def, condEntropyRVTwo_def,
    condMutualInfoRVReal_eq_cond_sub hU hV hW, sub_div]

end Base2Bridges

section MarkovChainsAndDPI

/-- A triple $(U, V, W)$ forms a Markov chain $U - V - W$ if and only if
$I_{P,\mathbb{R}}(U; W \mid V) = 0$. -/
theorem isMarkovChain_iff_condMutualInfoRVReal_eq_zero {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    IsMarkovChain U V W P ↔ condMutualInfoRVReal U W V P = 0 := by
  rw [isMarkovChain_def, condMutualInfoRVReal_eq_zero_iff hU hW hV]
  refine forall_congr' fun x ↦ ?_
  rw [forall_comm]
  refine forall_congr' fun z ↦ forall_congr' fun y ↦ ?_
  rw [Set.inter_comm (V ⁻¹' {y}) (W ⁻¹' {z})]

/-- A triple $(U, V, W)$ forms a Markov chain $U - V - W$ if and only if $I_2(U; W \mid V) = 0$.
-/
theorem isMarkovChain_iff_condMutualInfoRVBase2_eq_zero {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Finite X] [Fintype Y] [Finite Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    IsMarkovChain U V W P ↔ condMutualInfoRVBase2 U W V P = 0 := by
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Z := Fintype.ofFinite Z
  rw [isMarkovChain_iff_condMutualInfoRVReal_eq_zero hU hV hW,
    condMutualInfoRVBase2_eq_div hU hW hV, div_eq_zero_iff,
    or_iff_left (Real.log_pos one_lt_two).ne']

/-- Reversibility of Markov chains: if $U - V - W$, then $W - V - U$. -/
theorem IsMarkovChain.symm {Ω X Y Z : Type*} [MeasurableSpace Ω]
    {X_rv : Ω → X} {Y_rv : Ω → Y} {Z_rv : Ω → Z} {P : Measure Ω}
    (h : IsMarkovChain X_rv Y_rv Z_rv P) : IsMarkovChain Z_rv Y_rv X_rv P := by
  intro z y x
  have hinter : Z_rv ⁻¹' {z} ∩ (Y_rv ⁻¹' {y} ∩ X_rv ⁻¹' {x}) =
      X_rv ⁻¹' {x} ∩ (Y_rv ⁻¹' {y} ∩ Z_rv ⁻¹' {z}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    tauto
  rw [hinter, h x y z, mul_comm]

/-- Symmetry of the Markov chain relation: $U - V - W$ holds if and only if $W - V - U$. -/
theorem isMarkovChain_comm {Ω X Y Z : Type*} [MeasurableSpace Ω]
    (X_rv : Ω → X) (Y_rv : Ω → Y) (Z_rv : Ω → Z) (P : Measure Ω) :
    IsMarkovChain X_rv Y_rv Z_rv P ↔ IsMarkovChain Z_rv Y_rv X_rv P :=
  ⟨IsMarkovChain.symm, IsMarkovChain.symm⟩

/-- Deterministic post-processing forms a Markov chain $U - V - f(V)$ for any map $f$. -/
theorem isMarkovChain_comp {Ω X Y Z : Type*} [MeasurableSpace Ω]
    (U : Ω → X) (V : Ω → Y) (f : Y → Z) (P : Measure Ω) :
    IsMarkovChain U V (f ∘ V) P := by
  intro x y z
  by_cases hfy : f y = z
  · have h1 : V ⁻¹' {y} ∩ (f ∘ V) ⁻¹' {z} = V ⁻¹' {y} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hfy⟩⟩
    have h2 : (f ∘ V) ⁻¹' {z} ∩ V ⁻¹' {y} = V ⁻¹' {y} := by rw [Set.inter_comm, h1]
    rw [h1, h2]
  · have h1 : V ⁻¹' {y} ∩ (f ∘ V) ⁻¹' {z} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hy hfz
      exact hfy (hy ▸ hfz)
    have h2 : (f ∘ V) ⁻¹' {z} ∩ V ⁻¹' {y} = ∅ := by rw [Set.inter_comm, h1]
    rw [h1, Set.inter_empty, h2, measureReal_empty, zero_mul, mul_zero]

private lemma measureReal_inter_fiber_eq_mul_condExp {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (P : Measure Ω) [IsFiniteMeasure P]
    {V : Ω → Y} (hV : Measurable V) {A : Set Ω} (hA : MeasurableSet A)
    {y : Y} {ω₀ : Ω} (hω₀ : ω₀ ∈ V ⁻¹' {y}) :
    P.real (V ⁻¹' {y} ∩ A) =
      P.real (V ⁻¹' {y}) * (P⟦A | MeasurableSpace.comap V inferInstance⟧) ω₀ := by
  have hE_m' : MeasurableSet[MeasurableSpace.comap V inferInstance] (V ⁻¹' {y}) :=
    ⟨{y}, measurableSet_singleton y, rfl⟩
  have hE : MeasurableSet (V ⁻¹' {y}) := hV.comap_le _ hE_m'
  have hg_meas : Measurable[MeasurableSpace.comap V inferInstance]
      (P⟦A | MeasurableSpace.comap V inferInstance⟧) :=
    stronglyMeasurable_condExp.measurable
  have hg_const : ∀ ω ∈ V ⁻¹' {y},
      (P⟦A | MeasurableSpace.comap V inferInstance⟧) ω =
        (P⟦A | MeasurableSpace.comap V inferInstance⟧) ω₀ := by
    intro ω hω
    obtain ⟨s, _, hs⟩ := hg_meas
      (measurableSet_singleton ((P⟦A | MeasurableSpace.comap V inferInstance⟧) ω₀))
    have hω₀_pre : ω₀ ∈ V ⁻¹' s := by
      rw [hs]
      rfl
    have hys : y ∈ s := by
      have hy₀ : V ω₀ = y := hω₀
      rwa [← hy₀]
    have hω_pre : ω ∈ V ⁻¹' s := by
      have hy : V ω = y := hω
      simpa [hy] using hys
    rw [hs] at hω_pre
    exact hω_pre
  have hint : Integrable (A.indicator fun _ ↦ (1 : ℝ)) P :=
    (integrable_indicator_iff hA).2 integrableOn_const
  calc P.real (V ⁻¹' {y} ∩ A)
      = ∫ _ω in V ⁻¹' {y} ∩ A, (1 : ℝ) ∂P := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ ω in V ⁻¹' {y}, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
        (setIntegral_indicator hA).symm
    _ = ∫ ω in V ⁻¹' {y}, (P⟦A | MeasurableSpace.comap V inferInstance⟧) ω ∂P :=
        (setIntegral_condExp hV.comap_le hint hE_m').symm
    _ = ∫ _ω in V ⁻¹' {y}, (P⟦A | MeasurableSpace.comap V inferInstance⟧) ω₀ ∂P :=
        setIntegral_congr_fun hE hg_const
    _ = P.real (V ⁻¹' {y}) * (P⟦A | MeasurableSpace.comap V inferInstance⟧) ω₀ := by
        rw [setIntegral_const, smul_eq_mul]

/-- **Standard-Borel conditional independence bridge**: if $U$ and $W$ are conditionally
independent given $V$ on a standard Borel space $(\Omega, \mathcal{F})$, then $U - V - W$ forms a
Markov chain. -/
theorem IsMarkovChain.of_condIndepFun {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : Measurable U) {hV : Measurable V} (hW : Measurable W)
    (h : U ⟂ᵢ[V, hV; P] W) : IsMarkovChain U V W P := by
  intro x y z
  by_cases hy0 : P (V ⁻¹' {y}) = 0
  · have hy_real : P.real (V ⁻¹' {y}) = 0 := by simp [Measure.real, hy0]
    have hUV_real : P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) = 0 := by
      rw [Measure.real, measure_mono_null Set.inter_subset_right hy0, ENNReal.toReal_zero]
    rw [hy_real, hUV_real, mul_zero, zero_mul]
  · have hae := (condIndepFun_iff_condExp_inter_preimage_eq_mul hU hW).1 h
      {x} {z} (measurableSet_singleton x) (measurableSet_singleton z)
    have hN0 : P {ω | (P⟦U ⁻¹' {x} ∩ W ⁻¹' {z} | MeasurableSpace.comap V inferInstance⟧) ω ≠
        (P⟦U ⁻¹' {x} | MeasurableSpace.comap V inferInstance⟧) ω *
          (P⟦W ⁻¹' {z} | MeasurableSpace.comap V inferInstance⟧) ω} = 0 := ae_iff.1 hae
    have hnot_sub : ¬ (V ⁻¹' {y} ⊆ {ω |
        (P⟦U ⁻¹' {x} ∩ W ⁻¹' {z} | MeasurableSpace.comap V inferInstance⟧) ω ≠
          (P⟦U ⁻¹' {x} | MeasurableSpace.comap V inferInstance⟧) ω *
            (P⟦W ⁻¹' {z} | MeasurableSpace.comap V inferInstance⟧) ω}) :=
      fun hsub ↦ hy0 (measure_mono_null hsub hN0)
    obtain ⟨ω₀, hω₀, hω₀_eq⟩ := Set.not_subset.1 hnot_sub
    rw [Set.mem_ofPred_eq, not_ne_iff] at hω₀_eq
    have hUx : MeasurableSet (U ⁻¹' {x}) := hU (measurableSet_singleton x)
    have hWz : MeasurableSet (W ⁻¹' {z}) := hW (measurableSet_singleton z)
    have h1 := measureReal_inter_fiber_eq_mul_condExp P hV (hUx.inter hWz) hω₀
    have h2 := measureReal_inter_fiber_eq_mul_condExp P hV hUx hω₀
    have h3 := measureReal_inter_fiber_eq_mul_condExp P hV hWz hω₀
    have hinter : U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ W ⁻¹' {z}) = V ⁻¹' {y} ∩ (U ⁻¹' {x} ∩ W ⁻¹' {z}) := by
      ext ω
      simp only [Set.mem_inter_iff]
      tauto
    rw [hinter, Set.inter_comm (U ⁻¹' {x}) (V ⁻¹' {y}),
      Set.inter_comm (W ⁻¹' {z}) (V ⁻¹' {y}), h1, h2, h3, hω₀_eq]
    ring

/-- **Data-processing inequality in nats**: if $U - V - W$ forms a Markov chain, then
$(I_P(U; W))_{\mathbb{R}} \le (I_P(U; V))_{\mathbb{R}}$. -/
theorem IsMarkovChain.mutualInfoRV_le {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Finite X] [Finite Y] [Finite Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmk : IsMarkovChain U V W P)
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    (mutualInfoRV U W P).toReal ≤ (mutualInfoRV U V P).toReal := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let _ : Fintype Z := Fintype.ofFinite Z
  have hcmi0 : condMutualInfoRVReal U W V P = 0 :=
    (isMarkovChain_iff_condMutualInfoRVReal_eq_zero hU hV hW).1 hmk
  have hcmi_nn : 0 ≤ condMutualInfoRVReal U V W P :=
    condMutualInfoRVReal_nonneg hU hV hW
  have h1 := toReal_mutualInfoRV_prod_eq_add hU hV hW
  have h2 := toReal_mutualInfoRV_prod_eq_add_swap hU hV hW
  linarith

/-- **Data-processing inequality in bits**: if $U - V - W$ forms a Markov chain, then
$I_2(U; W) \le I_2(U; V)$. -/
theorem IsMarkovChain.mutualInfoRVBase2_le {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Finite X] [Finite Y] [Finite Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmk : IsMarkovChain U V W P)
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    mutualInfoRVBase2 U W P ≤ mutualInfoRVBase2 U V P := by
  rw [mutualInfoRVBase2_def, mutualInfoRVBase2_def]
  exact div_le_div_of_nonneg_right (hmk.mutualInfoRV_le hU hV hW) (Real.log_pos one_lt_two).le

end MarkovChainsAndDPI

section BinaryFano

/-- For a uniformly distributed random variable $U$ on an alphabet of cardinality $2$,
$H_2(U) = 1$ bit. -/
theorem shannonEntropyRVTwo_eq_one_of_card_two {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (hcard : Fintype.card X = 2)
    {U : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    (hunif : ∀ x : X, (P.map U) {x} = (Fintype.card X : ℝ≥0∞)⁻¹) :
    shannonEntropyRVTwo U P = 1 := by
  rw [shannonEntropyRVTwo_eq_logb_card_of_uniform hunif, hcard, Nat.cast_two,
    Real.logb_self_eq_one one_lt_two]

/-- **Binary Fano inequality in bits**: when $|X| = 2$,
$H_2(U \mid V) \le h_2\bigl(P(\hat{g}(V) \neq U)\bigr)$. -/
theorem condEntropyRVTwo_le_realBinaryEntropyBits_of_card_two {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (hcard : Fintype.card X = 2) {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {gHat : Y → X} (hg : Measurable gHat) :
    condEntropyRVTwo U V P ≤ realBinaryEntropyBits (P.real {ω | gHat (V ω) ≠ U ω}) := by
  rw [condEntropyRVTwo_def, realBinaryEntropyBits_def, realBinaryEntropy_eq_binEntropy]
  exact div_le_div_of_nonneg_right
    (condEntropyRVReal_le_binEntropy_of_card_two hcard hU hV hg) (Real.log_pos one_lt_two).le

/-- **Uniform-prior binary Fano mutual-information bound in bits**: for $U$ uniformly distributed
on $|X| = 2$ and estimator error probability $P(\hat{g}(V) \neq U) \le \delta \le 1/2$,
$1 - h_2(\delta) \le I_2(U; V)$. -/
theorem sub_realBinaryEntropyBits_le_mutualInfoRVBase2 {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [Finite Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (hcard : Fintype.card X = 2) {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hunif : ∀ x : X, (P.map U) {x} = (Fintype.card X : ℝ≥0∞)⁻¹)
    {gHat : Y → X} (hg : Measurable gHat) {δ : ℝ}
    (herr : P.real {ω | gHat (V ω) ≠ U ω} ≤ δ) (hδ : δ ≤ 1 / 2) :
    1 - realBinaryEntropyBits δ ≤ mutualInfoRVBase2 U V P := by
  let _ : Fintype Y := Fintype.ofFinite Y
  have hmi : mutualInfoRVBase2 U V P = 1 - condEntropyRVTwo U V P := by
    rw [mutualInfoRVBase2_eq_sub_condEntropyRVTwo hU hV,
      shannonEntropyRVTwo_eq_one_of_card_two hcard hunif]
  have hfano := condEntropyRVTwo_le_realBinaryEntropyBits_of_card_two hcard hU hV hg
  have hpe_nn : 0 ≤ P.real {ω | gHat (V ω) ≠ U ω} := measureReal_nonneg
  have hmono : realBinaryEntropyBits (P.real {ω | gHat (V ω) ≠ U ω}) ≤
      realBinaryEntropyBits δ := by
    rcases eq_or_lt_of_le herr with rfl | hlt
    · exact le_rfl
    · exact (strictMonoOn_realBinaryEntropyBits
        ⟨hpe_nn, herr.trans hδ⟩ ⟨hpe_nn.trans herr, hδ⟩ hlt).le
  linarith

end BinaryFano

section Witnesses

/-- On `Bool`, deterministic post-processing of a fair coin flip forms a Markov chain, whereas
independent fair coin flips conditioned on their XOR parity do not form a Markov chain. -/
theorem exists_bool_isMarkovChain_and_not_isMarkovChain :
    (∃ (P : Measure (Bool × Bool)) (U V W : Bool × Bool → Bool),
      IsProbabilityMeasure P ∧ Measurable U ∧ Measurable V ∧ Measurable W ∧
        IsMarkovChain U V W P) ∧
    (∃ (P : Measure (Bool × Bool)) (U V W : Bool × Bool → Bool),
      IsProbabilityMeasure P ∧ Measurable U ∧ Measurable V ∧ Measurable W ∧
        ¬ IsMarkovChain U V W P) := by
  let P₀ : Measure (Bool × Bool) :=
    (PMF.uniformFintype Bool).toMeasure.prod (PMF.uniformFintype Bool).toMeasure
  let Vxor : Bool × Bool → Bool := fun z ↦ bne z.1 z.2
  have hVxor : Measurable Vxor := Measurable.of_discrete
  refine ⟨⟨P₀, Prod.fst, Prod.fst, (fun b : Bool ↦ !b) ∘ Prod.fst, inferInstance, measurable_fst,
      measurable_fst, Measurable.of_discrete, isMarkovChain_comp Prod.fst Prod.fst _ P₀⟩,
    ⟨P₀, Prod.fst, Vxor, Prod.snd, inferInstance, measurable_fst, hVxor, measurable_snd, ?_⟩⟩
  intro hmk
  have hcmi0 : condMutualInfoRVReal Prod.fst Prod.snd Vxor P₀ = 0 :=
    (isMarkovChain_iff_condMutualInfoRVReal_eq_zero measurable_fst.aemeasurable
      hVxor.aemeasurable measurable_snd.aemeasurable).1 hmk
  have hspec := (condMutualInfoRVReal_eq_zero_iff measurable_fst.aemeasurable
    measurable_snd.aemeasurable hVxor.aemeasurable).1 hcmi0 true true false
  have hsing : ∀ z : Bool × Bool, P₀.real {z} = 4⁻¹ := fun ⟨a, b⟩ ↦ by
    rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_bool]
    norm_num
  have hreal_sum : ∀ S : Set (Bool × Bool),
      P₀.real S = ∑ z : Bool × Bool, S.indicator (fun x ↦ P₀.real {x}) z := fun S ↦ by
    classical
    conv_lhs => rw [show S = ((Finset.univ.filter (· ∈ S) : Finset (Bool × Bool)) :
      Set (Bool × Bool)) by ext z; simp]
    rw [Measure.real, ← sum_measure_singleton,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P₀ _, Finset.sum_filter]
    exact Finset.sum_congr rfl fun z _ ↦ by by_cases hz : z ∈ S <;> simp [hz, Measure.real]
  rw [hreal_sum, hreal_sum, hreal_sum, hreal_sum] at hspec
  simp [Fintype.sum_prod_type, hsing, Vxor] at hspec

end Witnesses

end InformationTheory

end
