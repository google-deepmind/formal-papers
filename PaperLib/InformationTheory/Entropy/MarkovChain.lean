module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Polymatroid
public import PaperLib.Probability.GraphicalModel.Graphoid
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Conditional Independence, Discrete Markov Chains, and Independent Blocks

Information-theoretic characterization of measure-theoretic conditional independence via vanishing
conditional mutual information and conditional entropy invariance, coordinate-block conditioning
calculus, discrete finite-horizon Markov chains and the Markov entropy chain rule, and partition
entropy additivity for independent coordinate blocks.

## Main declarations

- `InformationTheory.subsigmaCondIndep_comap_iff_condMutualInfoRVReal_eq_zero`,
  `InformationTheory.condEntropyRVReal_prod_right_eq_iff_subsigmaCondIndep`,
  `InformationTheory.condEntropyRVReal_eq_of_subsigmaCondIndep`,
  `InformationTheory.condIndepFun_iff_condMutualInfoRVReal_eq_zero`,
  `InformationTheory.condEntropyRVReal_eq_of_condIndepFun`.
- `InformationTheory.coordBlock`, `InformationTheory.coordBlock_def`,
  `InformationTheory.coordBlock_apply`, `InformationTheory.measurable_coordBlock`,
  `InformationTheory.aemeasurable_coordBlock`,
  `InformationTheory.condEntropyRVReal_coordBlock_empty`,
  `InformationTheory.condEntropyRVReal_coordBlock_singleton`,
  `InformationTheory.condEntropyRVReal_coordBlock_mono`,
  `InformationTheory.blockCondIndep_singleton_iff_condEntropyRVReal_coordBlock_eq`,
  `InformationTheory.condEntropyRVReal_coordBlock_eq_of_blockCondIndep`.
- `InformationTheory.IsDiscreteMarkovChain`, `InformationTheory.isDiscreteMarkovChain_def`,
  `InformationTheory.isDiscreteMarkovChain_iff`,
  `InformationTheory.IsDiscreteMarkovChain.condEntropyRVReal_Iio_eq`,
  `InformationTheory.shannonEntropyRVReal_eq_of_isDiscreteMarkovChain`,
  `InformationTheory.shannonEntropyRVReal_eq_of_isDiscreteMarkovChain_erase_zero`,
  `InformationTheory.isDiscreteMarkovChain_of_iIndepFun`.
- `InformationTheory.shannonEntropyRVReal_eq_sum_of_iIndepFun`,
  `InformationTheory.exists_fin_three_bool_isDiscreteMarkovChain_pos`.

## References

* Benjamin Rosen, Adnan M. Abu-Mahfouz, Ling Cheng, *A Note on Slepian-Wolf Bounds for Several
  Node Grouping Configurations*, arXiv:2104.09925 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Function
open MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace InformationTheory

/-! ### 1. Conditional independence, conditional mutual information, and entropy reduction -/

section CondIndepEntropy

private lemma eq_of_measurable_comap {Ω Z : Type*} {mZ : MeasurableSpace Z} {W : Ω → Z}
    {g : Ω → ℝ} (hg : Measurable[MeasurableSpace.comap W mZ] g) {ω₁ ω₂ : Ω}
    (hW : W ω₁ = W ω₂) : g ω₁ = g ω₂ := by
  obtain ⟨B, -, hB⟩ := hg (measurableSet_singleton (g ω₁))
  have h1 : W ω₁ ∈ B := (Set.ext_iff.mp hB ω₁).mpr rfl
  have h2 : W ω₂ ∈ B := hW ▸ h1
  exact ((Set.ext_iff.mp hB ω₂).mp h2).symm

private lemma condExp_indicator_fiber_mul {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {W : Ω → Z} (P : Measure Ω) [IsFiniteMeasure P]
    (hW : Measurable W) {s : Set Ω} (hs : MeasurableSet s) {w : Z} {ω₀ : Ω}
    (hω₀ : W ω₀ = w) :
    P.real (W ⁻¹' {w}) *
        (P[s.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap W inferInstance]) ω₀ =
      P.real (s ∩ W ⁻¹' {w}) := by
  set g := P[s.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap W inferInstance]
  have hcongr : ∫ ω in W ⁻¹' {w}, g ω ∂P = ∫ _ in W ⁻¹' {w}, g ω₀ ∂P :=
    setIntegral_congr_fun (hW (measurableSet_singleton w)) fun ω hω ↦
      eq_of_measurable_comap stronglyMeasurable_condExp.measurable (hω.trans hω₀.symm)
  have hint : ∫ ω in W ⁻¹' {w}, g ω ∂P = P.real (s ∩ W ⁻¹' {w}) := by
    rw [setIntegral_condExp hW.comap_le ((integrable_const (1 : ℝ)).indicator hs)
        ⟨{w}, measurableSet_singleton w, rfl⟩,
      setIntegral_indicator hs, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  rw [← hint, hcongr, setIntegral_const, smul_eq_mul]

private lemma measureReal_preimage_finset_inter_fiber {Ω X Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {U : Ω → X} {W : Ω → Z} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : Measurable U) (hW : Measurable W) (sA : Finset X) (w : Z) :
    P.real (U ⁻¹' (sA : Set X) ∩ W ⁻¹' {w}) =
      ∑ x ∈ sA, P.real (U ⁻¹' {x} ∩ W ⁻¹' {w}) := by
  have hunion : U ⁻¹' (sA : Set X) ∩ W ⁻¹' {w} = ⋃ x ∈ sA, (U ⁻¹' {x} ∩ W ⁻¹' {w}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Finset.mem_coe, Set.mem_singleton_iff,
      Set.mem_iUnion]
    exact ⟨fun ⟨hA, hWw⟩ ↦ ⟨U ω, hA, rfl, hWw⟩, fun ⟨x, hxA, hUx, hWw⟩ ↦ ⟨hUx ▸ hxA, hWw⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑sA : Set X) fun x ↦ U ⁻¹' {x} ∩ W ⁻¹' {w} :=
    fun x₁ _ x₂ _ hne ↦ Set.disjoint_left.mpr fun ω ⟨h1, _⟩ ⟨h2, _⟩ ↦ hne (h1.symm.trans h2)
  rw [hunion, measureReal_biUnion_finset hdisj fun x _ ↦
    (hU (measurableSet_singleton x)).inter (hW (measurableSet_singleton w))]

private lemma measureReal_preimage_finset_inter_inter_fiber {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (sA : Finset X) (sB : Finset Y) (w : Z) :
    P.real ((U ⁻¹' (sA : Set X) ∩ V ⁻¹' (sB : Set Y)) ∩ W ⁻¹' {w}) =
      ∑ x ∈ sA, ∑ y ∈ sB, P.real (U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ W ⁻¹' {w})) := by
  have hunion : (U ⁻¹' (sA : Set X) ∩ V ⁻¹' (sB : Set Y)) ∩ W ⁻¹' {w} =
      ⋃ p ∈ sA ×ˢ sB, (U ⁻¹' {p.1} ∩ (V ⁻¹' {p.2} ∩ W ⁻¹' {w})) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Finset.mem_coe, Set.mem_singleton_iff,
      Set.mem_iUnion, Finset.mem_product]
    exact ⟨fun ⟨⟨hA, hB⟩, hWw⟩ ↦ ⟨(U ω, V ω), ⟨hA, hB⟩, rfl, rfl, hWw⟩,
      fun ⟨⟨x, y⟩, ⟨hx, hy⟩, hUx, hVy, hWw⟩ ↦ ⟨⟨hUx ▸ hx, hVy ▸ hy⟩, hWw⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(sA ×ˢ sB) : Set (X × Y))
      fun p ↦ U ⁻¹' {p.1} ∩ (V ⁻¹' {p.2} ∩ W ⁻¹' {w}) :=
    fun p₁ _ p₂ _ hne ↦ Set.disjoint_left.mpr fun ω ⟨hx1, hy1, _⟩ ⟨hx2, hy2, _⟩ ↦
      hne (Prod.ext (hx1.symm.trans hx2) (hy1.symm.trans hy2))
  rw [hunion, measureReal_biUnion_finset hdisj fun p _ ↦
      (hU (measurableSet_singleton p.1)).inter
        ((hV (measurableSet_singleton p.2)).inter (hW (measurableSet_singleton w))),
    Finset.sum_product]

/-- **Measure-theoretic characterization of conditional independence**: for finite-alphabet
measurable random variables `U`, `V`, `W` on a probability space `(Ω, P)`, `SubsigmaCondIndep` of
the generated σ-algebras `σ(U)` and `σ(V)` given `σ(W)` holds if and only if
`condMutualInfoRVReal U V W P = 0`. -/
theorem subsigmaCondIndep_comap_iff_condMutualInfoRVReal_eq_zero
    {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    SubsigmaCondIndep (MeasurableSpace.comap W inferInstance)
      (MeasurableSpace.comap U inferInstance)
      (MeasurableSpace.comap V inferInstance) P ↔
      condMutualInfoRVReal U V W P = 0 := by
  classical
  rw [condMutualInfoRVReal_eq_zero_iff hU.aemeasurable hV.aemeasurable hW.aemeasurable]
  refine ⟨fun hCI x y w ↦ ?_, fun hprod t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  · by_cases hw : P (W ⁻¹' {w}) = 0
    · have hw0 : P.real (W ⁻¹' {w}) = 0 := by simp [Measure.real, hw]
      have huw0 : P.real (U ⁻¹' {x} ∩ W ⁻¹' {w}) = 0 :=
        measureReal_mono_null Set.inter_subset_right hw0
      simp [hw0, huw0]
    · have ht₁U : MeasurableSet[MeasurableSpace.comap U inferInstance] (U ⁻¹' {x}) :=
        ⟨{x}, measurableSet_singleton x, rfl⟩
      have ht₂V : MeasurableSet[MeasurableSpace.comap V inferInstance] (V ⁻¹' {y}) :=
        ⟨{y}, measurableSet_singleton y, rfl⟩
      have hex : ∃ ω₀ ∈ W ⁻¹' {w},
          (P[(U ⁻¹' {x} ∩ V ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) |
              MeasurableSpace.comap W inferInstance]) ω₀ =
            (P[(U ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) |
                MeasurableSpace.comap W inferInstance]) ω₀ *
              (P[(V ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) |
                  MeasurableSpace.comap W inferInstance]) ω₀ := by
        by_contra! hne
        exact hw (measure_mono_null (fun ω hω ↦ hne ω hω) (ae_iff.mp (hCI ht₁U ht₂V)))
      obtain ⟨ω₀, hω₀, heq⟩ := hex
      have h12 := condExp_indicator_fiber_mul P hW
        ((hU (measurableSet_singleton x)).inter (hV (measurableSet_singleton y))) hω₀
      have h1 := condExp_indicator_fiber_mul P hW (hU (measurableSet_singleton x)) hω₀
      have h2 := condExp_indicator_fiber_mul P hW (hV (measurableSet_singleton y)) hω₀
      rw [← Set.inter_assoc, ← h12, ← h1, ← h2, heq]
      ring
  · obtain ⟨A, hA, rfl⟩ := ht₁
    obtain ⟨B, hB, rfl⟩ := ht₂
    let sA : Finset X := Finset.univ.filter (· ∈ A)
    let sB : Finset Y := Finset.univ.filter (· ∈ B)
    have hsA : (sA : Set X) = A := by ext x; simp [sA]
    have hsB : (sB : Set Y) = B := by ext y; simp [sB]
    have hABw : ∀ w : Z,
        P.real ((U ⁻¹' A ∩ V ⁻¹' B) ∩ W ⁻¹' {w}) * P.real (W ⁻¹' {w}) =
          P.real (U ⁻¹' A ∩ W ⁻¹' {w}) * P.real (V ⁻¹' B ∩ W ⁻¹' {w}) := fun w ↦ by
      rw [← hsA, ← hsB, measureReal_preimage_finset_inter_fiber hU hW sA w,
        measureReal_preimage_finset_inter_fiber hV hW sB w,
        measureReal_preimage_finset_inter_inter_fiber hU hV hW sA sB w,
        Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ hprod x y w
    set g₁₂ := P[(U ⁻¹' A ∩ V ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap W inferInstance]
    set g₁ := P[(U ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap W inferInstance]
    set g₂ := P[(V ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap W inferInstance]
    have hpt : ∀ ω : Ω, P (W ⁻¹' {W ω}) ≠ 0 → g₁₂ ω = g₁ ω * g₂ ω := fun ω hw ↦ by
      have hP_pos : 0 < P.real (W ⁻¹' {W ω}) := ENNReal.toReal_pos hw (measure_ne_top P _)
      have h12 := condExp_indicator_fiber_mul P hW ((hU hA).inter (hV hB)) (rfl : W ω = W ω)
      have h1 := condExp_indicator_fiber_mul P hW (hU hA) (rfl : W ω = W ω)
      have h2 := condExp_indicator_fiber_mul P hW (hV hB) (rfl : W ω = W ω)
      have hmul : (P.real (W ⁻¹' {W ω}) * P.real (W ⁻¹' {W ω})) * g₁₂ ω =
          (P.real (W ⁻¹' {W ω}) * P.real (W ⁻¹' {W ω})) * (g₁ ω * g₂ ω) := by
        calc
          (P.real (W ⁻¹' {W ω}) * P.real (W ⁻¹' {W ω})) * g₁₂ ω
            = (P.real (W ⁻¹' {W ω}) * g₁₂ ω) * P.real (W ⁻¹' {W ω}) := by ring
          _ = P.real (U ⁻¹' A ∩ W ⁻¹' {W ω}) * P.real (V ⁻¹' B ∩ W ⁻¹' {W ω}) := by
              rw [h12, hABw (W ω)]
          _ = (P.real (W ⁻¹' {W ω}) * P.real (W ⁻¹' {W ω})) * (g₁ ω * g₂ ω) := by
              rw [← h1, ← h2]; ring
      exact mul_left_cancel₀ (mul_ne_zero hP_pos.ne' hP_pos.ne') hmul
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null
      (t := ⋃ w ∈ Finset.univ.filter (fun w : Z ↦ P (W ⁻¹' {w}) = 0), W ⁻¹' {w})
      (fun ω hω ↦ ?_) ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun w hw ↦
        (Finset.mem_filter.mp hw).2)
    by_cases hw : P (W ⁻¹' {W ω}) = 0
    · exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (W ω), hw⟩) rfl
    · exact False.elim (hω (hpt ω hw))

/-- **Conditional entropy reduction characterization**: for finite-alphabet measurable random
variables `U`, `V`, `W` on `(Ω, P)`, `H_{P,ℝ}(U ∣ V, W) = H_{P,ℝ}(U ∣ W)` holds if and only if
`σ(U)` and `σ(V)` are conditionally independent given `σ(W)` (`SubsigmaCondIndep`). -/
theorem condEntropyRVReal_prod_right_eq_iff_subsigmaCondIndep
    {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P = condEntropyRVReal U W P ↔
      SubsigmaCondIndep (MeasurableSpace.comap W inferInstance)
        (MeasurableSpace.comap U inferInstance)
        (MeasurableSpace.comap V inferInstance) P := by
  rw [subsigmaCondIndep_comap_iff_condMutualInfoRVReal_eq_zero hU hV hW,
    condMutualInfoRVReal_eq_cond_sub hU.aemeasurable hV.aemeasurable hW.aemeasurable,
    sub_eq_zero, eq_comm]

/-- Conditional independence of `σ(U)` and `σ(V)` given `σ(W)` implies
`H_{P,ℝ}(U ∣ V, W) = H_{P,ℝ}(U ∣ W)`. -/
theorem condEntropyRVReal_eq_of_subsigmaCondIndep
    {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (h : SubsigmaCondIndep (MeasurableSpace.comap W inferInstance)
      (MeasurableSpace.comap U inferInstance)
      (MeasurableSpace.comap V inferInstance) P) :
    condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P = condEntropyRVReal U W P :=
  (condEntropyRVReal_prod_right_eq_iff_subsigmaCondIndep hU hV hW).mpr h

/-- On a standard Borel space, `U ⟂ᵢ[W, hW; P] V` holds if and only if
`condMutualInfoRVReal U V W P = 0`. -/
theorem condIndepFun_iff_condMutualInfoRVReal_eq_zero
    {Ω X Y Z : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z]
    [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    U ⟂ᵢ[W, hW; P] V ↔ condMutualInfoRVReal U V W P = 0 := by
  rw [condIndepFun_iff_condIndep,
    ← subsigmaCondIndep_iff_condIndep hW.comap_le hU.comap_le hV.comap_le]
  exact subsigmaCondIndep_comap_iff_condMutualInfoRVReal_eq_zero hU hV hW

/-- On a standard Borel space, `U ⟂ᵢ[W, hW; P] V` implies
`H_{P,ℝ}(U ∣ V, W) = H_{P,ℝ}(U ∣ W)`. -/
theorem condEntropyRVReal_eq_of_condIndepFun
    {Ω X Y Z : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z]
    [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (h : U ⟂ᵢ[W, hW; P] V) :
    condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P = condEntropyRVReal U W P := by
  rw [condIndepFun_iff_condIndep,
    ← subsigmaCondIndep_iff_condIndep hW.comap_le hU.comap_le hV.comap_le] at h
  exact condEntropyRVReal_eq_of_subsigmaCondIndep hU hV hW h

end CondIndepEntropy

/-! ### 2. Coordinate-block conditioning calculus -/

section CoordBlock

/-- Restriction of a coordinate family `X : ∀ i : I, Ω → α i` to a finite coordinate subset
`S : Finset I`, mapping `ω ↦ (fun i : S ↦ X i.1 ω)`. -/
def coordBlock {Ω I : Type*} {α : I → Type*} (X : ∀ i : I, Ω → α i) (S : Finset I)
    (ω : Ω) : ∀ i : S, α i.val :=
  fun i ↦ X i.val ω

/-- Definitional unfolding of `coordBlock`. -/
lemma coordBlock_def {Ω I : Type*} {α : I → Type*} (X : ∀ i : I, Ω → α i) (S : Finset I) :
    coordBlock X S = fun ω (i : S) ↦ X i.val ω := rfl

/-- Coordinate evaluation of `coordBlock`. -/
@[simp, grind =] lemma coordBlock_apply {Ω I : Type*} {α : I → Type*}
    (X : ∀ i : I, Ω → α i) (S : Finset I) (ω : Ω) (i : S) :
    coordBlock X S ω i = X i.val ω := rfl

/-- Measurability of `coordBlock X S` when every coordinate `X i` is measurable. -/
lemma measurable_coordBlock {Ω I : Type*} [MeasurableSpace Ω] {α : I → Type*}
    [∀ i, MeasurableSpace (α i)] {X : ∀ i : I, Ω → α i} (hX : ∀ i, Measurable (X i))
    (S : Finset I) : Measurable (coordBlock X S) :=
  measurable_pi_iff.mpr fun i ↦ hX i.val

/-- Almost-everywhere measurability of `coordBlock X S` when every coordinate `X i` is
a.e.-measurable. -/
lemma aemeasurable_coordBlock {Ω I : Type*} [MeasurableSpace Ω] {α : I → Type*}
    [∀ i, MeasurableSpace (α i)] {X : ∀ i : I, Ω → α i} {P : Measure Ω}
    (hX : ∀ i, AEMeasurable (X i) P) (S : Finset I) : AEMeasurable (coordBlock X S) P :=
  AEMeasurable.of_eval fun i ↦ hX i.val

/-- Conditioning on the empty coordinate block `coordBlock X ∅` leaves conditional Shannon entropy
equal to the unconditional Shannon entropy `shannonEntropyRVReal U P`. -/
@[simp] theorem condEntropyRVReal_coordBlock_empty {Ω I Y : Type*} [MeasurableSpace Ω]
    [DecidableEq I] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    {U : Ω → Y} (X : ∀ i : I, Ω → α i) {P : Measure Ω} (hU : AEMeasurable U P)
    [IsProbabilityMeasure P] :
    condEntropyRVReal U (coordBlock X ∅) P = shannonEntropyRVReal U P := by
  have hsing : MeasurableSingletonClass (∀ i : (∅ : Finset I), α i.val) :=
    { measurableSet_singleton := fun x ↦ by
        rw [Subsingleton.eq_univ_of_nonempty (Set.singleton_nonempty x)]
        exact MeasurableSet.univ }
  let c : ∀ i : (∅ : Finset I), α i.val := fun i ↦ False.elim (Finset.notMem_empty _ i.property)
  rw [show coordBlock X ∅ = fun _ : Ω ↦ c by funext ω; exact Subsingleton.elim _ _]
  exact condEntropyRVReal_const_right c hU

/-- Conditioning on a singleton coordinate block `coordBlock X {j}` agrees with conditioning on
the single coordinate `X j`. -/
@[simp] theorem condEntropyRVReal_coordBlock_singleton {Ω I Y : Type*} [MeasurableSpace Ω]
    [DecidableEq I] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)]
    {U : Ω → Y} (X : ∀ i : I, Ω → α i) (j : I) {P : Measure Ω}
    (hU : AEMeasurable U P) (hXj : AEMeasurable (X j) P) :
    condEntropyRVReal U (coordBlock X {j}) P = condEntropyRVReal U (X j) P := by
  let e : (∀ r : ({j} : Finset I), α r.val) ≃ᵐ α j :=
    { toEquiv :=
        { toFun := fun f ↦ f ⟨j, Finset.mem_singleton_self j⟩
          invFun := fun y r ↦ (Finset.mem_singleton.mp r.property).symm ▸ y
          left_inv := fun f ↦ by ext ⟨r, hr⟩; obtain rfl := Finset.mem_singleton.mp hr; rfl
          right_inv := fun _ ↦ rfl }
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hcomp : e ∘ coordBlock X {j} = X j := rfl
  have hae : AEMeasurable (coordBlock X {j}) P := by
    refine AEMeasurable.of_eval ?_
    rintro ⟨r, hr⟩
    obtain rfl := Finset.mem_singleton.mp hr
    exact hXj
  rw [← hcomp]
  exact (condEntropyRVReal_comp_equiv_right e hU hae).symm

/-- Enlarging the conditioning coordinate block cannot increase conditional Shannon entropy:
for `S₁ ⊆ S₂`, `H_{P,ℝ}(X_i ∣ X_{S₂}) ≤ H_{P,ℝ}(X_i ∣ X_{S₁})`. -/
theorem condEntropyRVReal_coordBlock_mono {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
    {α : I → Type*} [∀ j, Fintype (α j)] [∀ j, MeasurableSpace (α j)]
    [∀ j, MeasurableSingletonClass (α j)]
    {X : ∀ j : I, Ω → α j} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ j, Measurable (X j)) (i : I) {S₁ S₂ : Finset I} (hS : S₁ ⊆ S₂) :
    condEntropyRVReal (X i) (coordBlock X S₂) P ≤
      condEntropyRVReal (X i) (coordBlock X S₁) P := by
  have hcomp :
      coordBlock X S₁ = Finset.restrict₂ (π := fun j : I ↦ α j) hS ∘ coordBlock X S₂ := rfl
  have hres : Measurable (Finset.restrict₂ (π := fun j : I ↦ α j) hS) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (⟨j.val, hS j.property⟩ : ↥S₂)
  rw [hcomp]
  exact condEntropyRVReal_le_comp_right (hX i).aemeasurable
    (measurable_coordBlock hX S₂).aemeasurable hres

private lemma blockSigma_singleton_eq_comap {Ω I : Type*} {α : I → Type*}
    [∀ j, MeasurableSpace (α j)] (X : ∀ j : I, Ω → α j) (i : I) :
    blockSigma X ({i} : Set I) = MeasurableSpace.comap (X i) inferInstance := by
  refine le_antisymm (blockSigma_le_iff.mpr ?_)
    (measurable_blockSigma_of_mem (Set.mem_singleton i)).comap_le
  rintro j rfl
  exact comap_measurable (X j)

private def coordBlockSdiffEquiv {I : Type*} [DecidableEq I] {α : I → Type*}
    [∀ j, Fintype (α j)] [∀ j, MeasurableSpace (α j)] [∀ j, MeasurableSingletonClass (α j)]
    {S₁ S₂ : Finset I} (hS : S₁ ⊆ S₂) :
    (∀ j : S₂, α j.val) ≃ᵐ (∀ j : ↥(S₂ \ S₁), α j.val) × (∀ j : S₁, α j.val) where
  toEquiv :=
    { toFun := fun f ↦
        (fun j ↦ f ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩, fun j ↦ f ⟨j.val, hS j.property⟩)
      invFun := fun p j ↦
        if hj : j.val ∈ S₁ then p.2 ⟨j.val, hj⟩
        else p.1 ⟨j.val, Finset.mem_sdiff.mpr ⟨j.property, hj⟩⟩
      left_inv := fun f ↦ by ext ⟨j, hj⟩; by_cases hj1 : j ∈ S₁ <;> simp [hj1]
      right_inv := fun ⟨_, _⟩ ↦ by
        ext1
        · ext ⟨j, hj⟩; obtain ⟨_, hj1⟩ := Finset.mem_sdiff.mp hj; simp [hj1]
        · ext ⟨j, hj⟩; simp [hj] }
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

/-- **Block conditional independence via conditional entropy invariance**: for `S₁ ⊆ S₂`,
`blockCondIndep X P {i} (S₂ \ S₁) S₁` holds if and only if
`H_{P,ℝ}(X_i ∣ X_{S₂}) = H_{P,ℝ}(X_i ∣ X_{S₁})`. -/
theorem blockCondIndep_singleton_iff_condEntropyRVReal_coordBlock_eq
    {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
    {α : I → Type*} [∀ j, Fintype (α j)] [∀ j, MeasurableSpace (α j)]
    [∀ j, MeasurableSingletonClass (α j)]
    {X : ∀ j : I, Ω → α j} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ j, Measurable (X j)) (i : I) {S₁ S₂ : Finset I} (hS : S₁ ⊆ S₂) :
    blockCondIndep X P {i} ((S₂ \ S₁ : Finset I) : Set I) (S₁ : Set I) ↔
      condEntropyRVReal (X i) (coordBlock X S₂) P =
        condEntropyRVReal (X i) (coordBlock X S₁) P := by
  have hcoe : ∀ S : Finset I,
      blockSigma X (S : Set I) = MeasurableSpace.comap (coordBlock X S) inferInstance :=
    fun S ↦ blockSigma_coe_eq_comap_finset_restrict X S
  rw [blockCondIndep_iff, blockSigma_singleton_eq_comap, hcoe (S₂ \ S₁), hcoe S₁,
    ← condEntropyRVReal_prod_right_eq_iff_subsigmaCondIndep
      (hX i) (measurable_coordBlock hX (S₂ \ S₁)) (measurable_coordBlock hX S₁)]
  have hcomp :
      (coordBlockSdiffEquiv (α := α) hS) ∘ coordBlock X S₂ =
        fun ω ↦ (coordBlock X (S₂ \ S₁) ω, coordBlock X S₁ ω) := rfl
  rw [← hcomp, condEntropyRVReal_comp_equiv_right (coordBlockSdiffEquiv (α := α) hS)
    (hX i).aemeasurable (measurable_coordBlock hX S₂).aemeasurable]

/-- One-way deduction of conditional entropy equality
`H_{P,ℝ}(X_i ∣ X_{S₂}) = H_{P,ℝ}(X_i ∣ X_{S₁})` from `blockCondIndep X P {i} (S₂ \ S₁) S₁`
for `S₁ ⊆ S₂`. -/
theorem condEntropyRVReal_coordBlock_eq_of_blockCondIndep
    {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
    {α : I → Type*} [∀ j, Fintype (α j)] [∀ j, MeasurableSpace (α j)]
    [∀ j, MeasurableSingletonClass (α j)]
    {X : ∀ j : I, Ω → α j} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ j, Measurable (X j)) (i : I) {S₁ S₂ : Finset I} (hS : S₁ ⊆ S₂)
    (h : blockCondIndep X P {i} ((S₂ \ S₁ : Finset I) : Set I) (S₁ : Set I)) :
    condEntropyRVReal (X i) (coordBlock X S₂) P =
      condEntropyRVReal (X i) (coordBlock X S₁) P :=
  (blockCondIndep_singleton_iff_condEntropyRVReal_coordBlock_eq hX i hS).mp h

end CoordBlock

/-! ### 3. Discrete finite-horizon Markov chains and the Markov entropy chain rule -/

section DiscreteMarkovChain

/-- A finite-horizon process `X : ∀ i : Fin n, Ω → α i` is a *discrete Markov chain* under `P` if
for every step `k + 1 < n`, `X_{k+1}` is conditionally independent of the strict past
`{j : j < k}` given the immediate predecessor `X_k` (`blockCondIndep`). -/
def IsDiscreteMarkovChain {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (X : ∀ i : Fin n, Ω → α i) (P : Measure Ω) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < n),
    blockCondIndep X P {⟨k + 1, hk⟩}
      ((Finset.univ.filter fun j : Fin n ↦ j.val < k : Finset (Fin n)) : Set (Fin n))
      {⟨k, Nat.lt_of_succ_lt hk⟩}

/-- Definitional unfolding of `IsDiscreteMarkovChain`. -/
lemma isDiscreteMarkovChain_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (X : ∀ i : Fin n, Ω → α i) (P : Measure Ω) :
    IsDiscreteMarkovChain X P =
      (∀ (k : ℕ) (hk : k + 1 < n),
        blockCondIndep X P {⟨k + 1, hk⟩}
          ((Finset.univ.filter fun j : Fin n ↦ j.val < k : Finset (Fin n)) : Set (Fin n))
          {⟨k, Nat.lt_of_succ_lt hk⟩}) := rfl

/-- Characterization of `IsDiscreteMarkovChain X P` by one-step Markov conditional independence. -/
@[simp, grind =] lemma isDiscreteMarkovChain_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)] {X : ∀ i : Fin n, Ω → α i}
    {P : Measure Ω} :
    IsDiscreteMarkovChain X P ↔
      ∀ (k : ℕ) (hk : k + 1 < n),
        blockCondIndep X P {⟨k + 1, hk⟩}
          ((Finset.univ.filter fun j : Fin n ↦ j.val < k : Finset (Fin n)) : Set (Fin n))
          {⟨k, Nat.lt_of_succ_lt hk⟩} := Iff.rfl

private lemma iio_sdiff_singleton_eq_filter {n k : ℕ} (hk : k + 1 < n) :
    Finset.Iio ⟨k + 1, hk⟩ \ {⟨k, Nat.lt_of_succ_lt hk⟩} =
      Finset.univ.filter fun j : Fin n ↦ j.val < k := by
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_Iio, Finset.mem_singleton, Finset.mem_filter,
    Finset.mem_univ, true_and, Fin.lt_def, Fin.ext_iff]
  omega

/-- Under `IsDiscreteMarkovChain X P`, conditioning `X_{k+1}` on the entire prefix `Iio (k + 1)`
reduces to conditioning on the single predecessor `X_k`. -/
theorem IsDiscreteMarkovChain.condEntropyRVReal_Iio_eq
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X : ∀ i : Fin n, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hMC : IsDiscreteMarkovChain X P) (hX : ∀ i, Measurable (X i))
    (k : ℕ) (hk : k + 1 < n) :
    condEntropyRVReal (X ⟨k + 1, hk⟩) (coordBlock X (Finset.Iio ⟨k + 1, hk⟩)) P =
      condEntropyRVReal (X ⟨k + 1, hk⟩) (X ⟨k, Nat.lt_of_succ_lt hk⟩) P := by
  have hsub : ({⟨k, Nat.lt_of_succ_lt hk⟩} : Finset (Fin n)) ⊆ Finset.Iio ⟨k + 1, hk⟩ :=
    Finset.singleton_subset_iff.mpr (Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
  have hstep := hMC k hk
  have hcoe :
      (({⟨k, Nat.lt_of_succ_lt hk⟩} : Finset (Fin n)) : Set (Fin n)) =
        {⟨k, Nat.lt_of_succ_lt hk⟩} := Finset.coe_singleton _
  rw [← iio_sdiff_singleton_eq_filter hk, ← hcoe] at hstep
  rw [condEntropyRVReal_coordBlock_eq_of_blockCondIndep hX ⟨k + 1, hk⟩ hsub hstep]
  exact condEntropyRVReal_coordBlock_singleton X ⟨k, Nat.lt_of_succ_lt hk⟩
    (hX ⟨k + 1, hk⟩).aemeasurable (hX ⟨k, Nat.lt_of_succ_lt hk⟩).aemeasurable

private lemma condEntropyRVReal_prefix_eq_Iio {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {α : Fin n → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {X : ∀ i : Fin n, Ω → α i} {P : Measure Ω}
    (hX : ∀ i, Measurable (X i)) (k : Fin n) :
    condEntropyRVReal (X k) (fun ω (j : Fin k.val) ↦ X ⟨j.val, j.isLt.trans k.isLt⟩ ω) P =
      condEntropyRVReal (X k) (coordBlock X (Finset.Iio k)) P := by
  let e : (∀ j : Fin k.val, α ⟨j.val, j.isLt.trans k.isLt⟩) ≃ᵐ
      (∀ j : ↥(Finset.Iio k), α j.val) :=
    { toEquiv :=
        { toFun := fun f j ↦ f ⟨j.val.val, Fin.lt_def.mp (Finset.mem_Iio.mp j.property)⟩
          invFun := fun g j ↦ g ⟨⟨j.val, j.isLt.trans k.isLt⟩, Finset.mem_Iio.mpr j.isLt⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hcomp :
      e ∘ (fun ω (j : Fin k.val) ↦ X ⟨j.val, j.isLt.trans k.isLt⟩ ω) =
        coordBlock X (Finset.Iio k) := rfl
  rw [← hcomp]
  exact (condEntropyRVReal_comp_equiv_right e (hX k).aemeasurable
    (AEMeasurable.of_eval fun j : Fin k.val ↦
      (hX ⟨j.val, j.isLt.trans k.isLt⟩).aemeasurable)).symm

/-- **Markov Entropy Chain Rule**: for a discrete Markov chain `X : ∀ i : Fin n, Ω → α i` (`n ≥ 1`),
`H_{P,ℝ}(X_0, …, X_{n-1}) = H_{P,ℝ}(X_0) + ∑_{k=0}^{n-2} H_{P,ℝ}(X_{k+1} ∣ X_k)`. -/
theorem shannonEntropyRVReal_eq_of_isDiscreteMarkovChain
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n] {α : Fin n → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X : ∀ i : Fin n, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (hMC : IsDiscreteMarkovChain X P) :
    shannonEntropyRVReal (fun ω i ↦ X i ω) P =
      shannonEntropyRVReal (X ⟨0, NeZero.pos n⟩) P +
        ∑ k : Fin (n - 1),
          condEntropyRVReal (X ⟨k.val + 1, by omega⟩) (X ⟨k.val, by omega⟩) P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [shannonEntropyRVReal_pi_fin fun k ↦ (hX k).aemeasurable]
  simp_rw [condEntropyRVReal_prefix_eq_Iio hX]
  rw [Fin.sum_univ_succ]
  congr 1
  · have hiio : Finset.Iio (0 : Fin (m + 1)) = ∅ := by ext j; simp
    rw [hiio]
    exact condEntropyRVReal_coordBlock_empty X (hX ⟨0, NeZero.pos (m + 1)⟩).aemeasurable
  · exact Finset.sum_congr rfl fun k _ ↦ hMC.condEntropyRVReal_Iio_eq hX k.val k.succ.isLt

/-- **Markov Entropy Chain Rule (`Finset.univ.erase 0` form)**:
`H_{P,ℝ}(X_0, …, X_{n-1}) = H_{P,ℝ}(X_0) + ∑_{i ∈ univ.erase 0} H_{P,ℝ}(X_i ∣ X_{i-1})`. -/
theorem shannonEntropyRVReal_eq_of_isDiscreteMarkovChain_erase_zero
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n] {α : Fin n → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X : ∀ i : Fin n, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (hMC : IsDiscreteMarkovChain X P) :
    shannonEntropyRVReal (fun ω i ↦ X i ω) P =
      shannonEntropyRVReal (X 0) P +
        ∑ i ∈ Finset.univ.erase (0 : Fin n),
          condEntropyRVReal (X i)
            (X ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩) P := by
  rw [shannonEntropyRVReal_eq_of_isDiscreteMarkovChain hX hMC]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  let f : Fin (m + 1) → ℝ := fun i ↦
    condEntropyRVReal (X i)
      (X ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩) P
  have h1 : ∑ i : Fin (m + 1), f i = f 0 + ∑ k : Fin m, f k.succ := Fin.sum_univ_succ f
  have h2 : ∑ i : Fin (m + 1), f i = f 0 + ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), f i :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : Fin (m + 1)))).symm
  have hsum : ∑ k : Fin m, f k.succ = ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), f i := by
    linarith
  exact congrArg (shannonEntropyRVReal (X 0) P + ·) hsum

/-- Any mutually independent finite family `X : ∀ i : Fin n, Ω → α i` (`iIndepFun X P`) is a
discrete Markov chain (`IsDiscreteMarkovChain X P`). -/
theorem isDiscreteMarkovChain_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X : ∀ i : Fin n, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) :
    IsDiscreteMarkovChain X P := by
  let _ := fun i ↦ Fintype.ofFinite (α i)
  rw [isDiscreteMarkovChain_iff]
  intro k hk
  have hsub : ({⟨k, Nat.lt_of_succ_lt hk⟩} : Finset (Fin n)) ⊆ Finset.Iio ⟨k + 1, hk⟩ :=
    Finset.singleton_subset_iff.mpr (Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
  have hcoe :
      (({⟨k, Nat.lt_of_succ_lt hk⟩} : Finset (Fin n)) : Set (Fin n)) =
        {⟨k, Nat.lt_of_succ_lt hk⟩} := Finset.coe_singleton _
  rw [← iio_sdiff_singleton_eq_filter hk, ← hcoe,
    blockCondIndep_singleton_iff_condEntropyRVReal_coordBlock_eq hX ⟨k + 1, hk⟩ hsub]
  have hind_block : ∀ S : Finset (Fin n), ⟨k + 1, hk⟩ ∉ S →
      condEntropyRVReal (X ⟨k + 1, hk⟩) (coordBlock X S) P =
        shannonEntropyRVReal (X ⟨k + 1, hk⟩) P := fun S hiS ↦ by
    have hind_set := hind.indepFun_set {⟨k + 1, hk⟩} (S : Set (Fin n))
      (Set.disjoint_singleton_left.mpr hiS) hX
    let φ : (∀ r : ({⟨k + 1, hk⟩} : Set (Fin n)), α r.val) → α ⟨k + 1, hk⟩ :=
      fun z ↦ z ⟨⟨k + 1, hk⟩, Set.mem_singleton _⟩
    let ψ : (∀ r : (S : Set (Fin n)), α r.val) → (∀ r : S, α r.val) :=
        fun z r ↦ z ⟨r.val, r.property⟩
    exact (condEntropyRVReal_eq_shannonEntropyRVReal_iff (hX ⟨k + 1, hk⟩).aemeasurable
      (measurable_coordBlock hX S).aemeasurable).mpr
      (hind_set.comp (φ := φ) (ψ := ψ) (measurable_pi_apply _)
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
  rw [hind_block (Finset.Iio ⟨k + 1, hk⟩) Finset.notMem_Iio_self,
    hind_block {⟨k, Nat.lt_of_succ_lt hk⟩} (Finset.notMem_singleton.mpr (by simp [Fin.ext_iff]))]

end DiscreteMarkovChain

/-! ### 4. Independent coordinate blocks and partition entropy additivity -/

section IndependentBlocks

private def piPartitionEquiv {I : Type*} [DecidableEq I] [Fintype I] {α : I → Type*}
    {k : ℕ} (T : Fin k → Finset I) (hdisj : Pairwise (Disjoint on T))
    (hcov : Finset.univ.biUnion T = Finset.univ) :
    (∀ i : I, α i) ≃ (∀ r : Fin k, ∀ j : T r, α j.val) :=
  let rOf : I → Fin k := fun i ↦ (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ i)).choose
  let hrOf : ∀ i : I, i ∈ T (rOf i) := fun i ↦
    (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ i)).choose_spec.2
  { toFun := fun f r j ↦ f j.val
    invFun := fun g i ↦ g (rOf i) ⟨i, hrOf i⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun g ↦ by
      funext r ⟨j, hj⟩
      have hrr : rOf j = r := by
        by_contra hne
        exact Set.disjoint_left.mp (Finset.disjoint_coe.mpr (hdisj hne)) (hrOf j) hj
      subst hrr
      rfl }

private lemma shannonEntropyRVReal_pi_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {β : Fin k → Type*} [∀ r, Fintype (β r)] [∀ r, MeasurableSpace (β r)]
    [∀ r, MeasurableSingletonClass (β r)] {Y : ∀ r : Fin k, Ω → β r} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : ∀ r, Measurable (Y r)) (hind : iIndepFun Y P) :
    shannonEntropyRVReal (fun ω (r : Fin k) ↦ Y r ω) P =
      ∑ r : Fin k, shannonEntropyRVReal (Y r) P := by
  rw [shannonEntropyRVReal_pi_fin fun r ↦ (hY r).aemeasurable]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hind_set := hind.indepFun_set {r} {j : Fin k | j.val < r.val}
    (Set.disjoint_singleton_left.mpr (Nat.lt_irrefl r.val)) hY
  let φ : (∀ i : ({r} : Set (Fin k)), β i.val) → β r := fun z ↦ z ⟨r, Set.mem_singleton r⟩
  let ψ : (∀ i : {j : Fin k | j.val < r.val}, β i.val) →
      (∀ j : Fin r.val, β ⟨j.val, j.isLt.trans r.isLt⟩) :=
    fun z j ↦ z ⟨⟨j.val, j.isLt.trans r.isLt⟩, j.isLt⟩
  exact (condEntropyRVReal_eq_shannonEntropyRVReal_iff (hY r).aemeasurable
    (AEMeasurable.of_eval fun j ↦ (hY _).aemeasurable)).mpr
    (hind_set.comp (φ := φ) (ψ := ψ) (measurable_pi_apply _)
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))

/-- **Partition entropy additivity for independent coordinate blocks**: if `T : Fin k → Finset I`
partitions a finite index type `I` (`Pairwise (Disjoint on T)` and `univ.biUnion T = univ`) and
the block random variables `coordBlock X (T r)` are mutually independent (`iIndepFun`), then
`H_{P,ℝ}((X_i)_{i ∈ I}) = ∑ r : Fin k, H_{P,ℝ}(X_{T r})`. -/
theorem shannonEntropyRVReal_eq_sum_of_iIndepFun
    {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I] [Fintype I]
    {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)]
    {X : ∀ i : I, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) {k : ℕ} (T : Fin k → Finset I)
    (hdisj : Pairwise (Disjoint on T)) (hcov : Finset.univ.biUnion T = Finset.univ)
    (hind : iIndepFun (fun r : Fin k ↦ coordBlock X (T r)) P) :
    shannonEntropyRVReal (fun ω i ↦ X i ω) P =
      ∑ r : Fin k, shannonEntropyRVReal (coordBlock X (T r)) P := by
  let e : (∀ i : I, α i) ≃ᵐ (∀ r : Fin k, ∀ j : T r, α j.val) :=
    ⟨piPartitionEquiv T hdisj hcov, Measurable.of_discrete, Measurable.of_discrete⟩
  have hcomp : e ∘ (fun ω i ↦ X i ω) = fun ω (r : Fin k) ↦ coordBlock X (T r) ω := rfl
  rw [← shannonEntropyRVReal_comp_equiv e (AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable),
    hcomp]
  exact shannonEntropyRVReal_pi_of_iIndepFun (fun r ↦ measurable_coordBlock hX (T r)) hind

end IndependentBlocks

/-! ### 5. Non-vacuity and sharpness witnesses on `Fin 3 → Bool` -/

section Witnesses

/-- Non-vacuity and sharpness witness on `Fin 3 → Bool`: an i.i.d. uniform binary process of
length `3` is a discrete Markov chain (`IsDiscreteMarkovChain`) with strictly positive joint entropy
`3 * log 2`, whereas repeating the initial bit at step `2` violates `IsDiscreteMarkovChain`. -/
theorem exists_fin_three_bool_isDiscreteMarkovChain_pos :
    (∃ (P : Measure (Fin 3 → Bool)) (X : Fin 3 → (Fin 3 → Bool) → Bool),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (X i)) ∧ IsDiscreteMarkovChain X P ∧
        0 < shannonEntropyRVReal (fun ω i ↦ X i ω) P) ∧
    (∃ (P : Measure (Bool × Bool)) (Y : Fin 3 → Bool × Bool → Bool),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (Y i)) ∧ ¬ IsDiscreteMarkovChain Y P) := by
  let P : Measure (Fin 3 → Bool) := Measure.pi fun _ : Fin 3 ↦ (PMF.uniformFintype Bool).toMeasure
  let X : Fin 3 → (Fin 3 → Bool) → Bool := fun i ω ↦ ω i
  have hX : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hind : iIndepFun X P :=
    iIndepFun_pi fun i ↦ (measurable_id : Measurable (fun b : Bool ↦ b)).aemeasurable
  have hpos : 0 < shannonEntropyRVReal (fun ω i ↦ X i ω) P := by
    let T : Fin 3 → Finset (Fin 3) := fun r ↦ {r}
    have hind_blk : iIndepFun (fun r : Fin 3 ↦ coordBlock X (T r)) P := by
      have hcomp : (fun r : Fin 3 ↦ coordBlock X (T r)) = fun r ω (_ : T r) ↦ X r ω := by
        funext r ω ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; rfl
      rw [hcomp]
      exact hind.comp (fun r (b : Bool) (_ : T r) ↦ b)
        fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_id
    rw [shannonEntropyRVReal_eq_sum_of_iIndepFun hX T
      (fun i j hij ↦ Finset.disjoint_singleton.mpr hij) (by ext i; simp [T]) hind_blk]
    refine Finset.sum_pos (fun r _ ↦ ?_) Finset.univ_nonempty
    let e : (∀ j : ({r} : Finset (Fin 3)), Bool) ≃ᵐ Bool :=
      { toEquiv :=
          { toFun := fun f ↦ f ⟨r, Finset.mem_singleton_self r⟩
            invFun := fun b _ ↦ b
            left_inv := fun f ↦ by ext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; rfl
            right_inv := fun _ ↦ rfl }
        measurable_toFun := Measurable.of_discrete
        measurable_invFun := Measurable.of_discrete }
    have heq : e ∘ coordBlock X (T r) = X r := rfl
    rw [← shannonEntropyRVReal_comp_equiv e (measurable_coordBlock hX (T r)).aemeasurable, heq,
      shannonEntropyRVReal_def, (measurePreserving_eval _ r).map_eq, shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl, Fintype.card_bool]
    exact Real.log_pos (by norm_num)
  let P₀ : Measure (Bool × Bool) :=
    (PMF.uniformFintype Bool).toMeasure.prod (PMF.uniformFintype Bool).toMeasure
  let Y : Fin 3 → Bool × Bool → Bool := ![Prod.fst, Prod.snd, Prod.fst]
  have hY : ∀ i, Measurable (Y i) := fun i ↦ by
    fin_cases i <;> [exact measurable_fst; exact measurable_snd; exact measurable_fst]
  refine ⟨⟨P, X, inferInstance, hX, isDiscreteMarkovChain_of_iIndepFun hX hind, hpos⟩,
    ⟨P₀, Y, inferInstance, hY, fun hMC₀ ↦ ?_⟩⟩
  have hstep : condEntropyRVReal (Y 2) (coordBlock Y (Finset.Iio 2)) P₀ =
      condEntropyRVReal (Y 2) (Y 1) P₀ := hMC₀.condEntropyRVReal_Iio_eq hY 1 (by omega)
  have hmono : condEntropyRVReal (Y 2) (coordBlock Y (Finset.Iio 2)) P₀ ≤
      condEntropyRVReal (Y 2) (coordBlock Y {0}) P₀ :=
    condEntropyRVReal_coordBlock_mono hY 2
      (Finset.singleton_subset_iff.mpr (by decide : (0 : Fin 3) ∈ Finset.Iio 2))
  rw [condEntropyRVReal_coordBlock_singleton Y 0 (hY 2).aemeasurable (hY 0).aemeasurable] at hmono
  have hzero : condEntropyRVReal (Y 2) (Y 0) P₀ = 0 :=
    condEntropyRVReal_comp_self (g := id) measurable_id (hY 0).aemeasurable
  have hlog2 : condEntropyRVReal (Y 2) (Y 1) P₀ = Real.log 2 := by
    rw [(condEntropyRVReal_eq_shannonEntropyRVReal_iff (hY 2).aemeasurable
      (hY 1).aemeasurable).mpr (indepFun_prod measurable_id measurable_id),
      shannonEntropyRVReal_def]
    have hmap : P₀.map (Y 2) = (PMF.uniformFintype Bool).toMeasure := by
      change ((PMF.uniformFintype Bool).toMeasure.prod
        (PMF.uniformFintype Bool).toMeasure).map Prod.fst = _
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [hmap, shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl]
    simp only [Fintype.card_bool, Nat.cast_ofNat]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end Witnesses

end InformationTheory

end
