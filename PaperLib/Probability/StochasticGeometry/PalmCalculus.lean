module

public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.FactorialMoment
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic

import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Palm Kernels, Reduced Slivnyak–Mecke Calculus, and Slivnyak's Characterization

This module develops Palm and reduced Palm kernels for random measures, proves the joint Giry
measurability of single-point Dirac erasure on configurations finite along a countable measurable
cover on countably generated singleton-measurable spaces, establishes the reduced Slivnyak–Mecke
identity and the Dirac-insertion bridge on standard Borel spaces, proves Slivnyak's
characterization of Poisson random measures, and exhibits the diffuse Lebesgue restriction
counterexample showing the sharpness of almost-sure integer-valuedness in Slivnyak's converse.

## Main declarations

- `ProbabilityTheory.Kernel.addDirac`: Dirac-insertion kernel pushing each fiber `κ x` forward along
  `ν ↦ ν + Measure.dirac x`.
- `ProbabilityTheory.IsPalmKernel`, `ProbabilityTheory.IsReducedPalmKernel`: functional Campbell
  disintegration predicates for Palm and reduced Palm kernels, with rectangle specializations,
  almost-everywhere congruence, and `ProbabilityTheory.IdentDistrib` invariance.
- `MeasureTheory.Measure.measurable_apply_sdiff_singleton`,
  `MeasureTheory.Measure.measurable_indicator_forall_lt_top_sub_dirac`,
  `MeasureTheory.Measure.measurable_sub_dirac_forall_lt_top`: Giry measurability of single-point
  Dirac erasure on configurations finite along a countable measurable cover.
- `MeasureTheory.Measure.IsIntegerValued.measure_apply_singleton_lt_one_eq_zero`,
  `MeasureTheory.Measure.IsIntegerValued.ae_one_le_apply_singleton`,
  `MeasureTheory.Measure.IsIntegerValued.ae_sub_dirac_add_dirac`,
  `ProbabilityTheory.IsReducedPalmKernel.isPalmKernel_addDirac`: unit-atom recovery and
  Dirac-insertion bridge on standard Borel spaces.
- `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_reduced_mecke`,
  `TauCeti.Probability.IsPoissonRandomMeasure.isReducedPalmKernel_const_map`,
  `TauCeti.Probability.IsPoissonRandomMeasure.isPalmKernel_addDirac_const_map`,
  `TauCeti.Probability.isPoissonRandomMeasure_iff_isReducedPalmKernel_const_map`,
  `TauCeti.Probability.isPoissonRandomMeasure_iff_lintegral_reduced_mecke`: reduced Slivnyak–Mecke
  formula and Slivnyak's characterization theorem.
- `TauCeti.Probability.restrict_Icc_volume_sub_dirac`,
  `TauCeti.Probability.isReducedPalmKernel_const_restrict_Icc_volume`,
  `TauCeti.Probability.not_isIntegerValued_restrict_Icc_volume`,
  `TauCeti.Probability.not_isPoissonRandomMeasure_const_restrict_Icc_volume`: diffuse Lebesgue
  counterexample on `ℝ` and Palm / reduced Palm separation witnesses.

## References

* Mohammad Taha Shah, Gourab Ghatak, Shobha Sundar Ram, *Fine Grained Analysis and Optimization
  of Large Scale Automotive Radar Networks*, arXiv:2412.00441 (2024) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Giry measurability of Dirac erasure -/

namespace MeasureTheory.Measure

section ErasureMeasurability

variable {X : Type*} [MeasurableSpace X]

section CountablyGenerated

variable [MeasurableSpace.CountablyGenerated X]

private lemma antitone_countablePartitionSet (x : X) :
    Antitone fun m ↦ MeasurableSpace.countablePartitionSet m x := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  classical
  change memPartitionSet _ (m + 1) x ⊆ memPartitionSet _ m x
  rw [memPartitionSet_succ]
  split_ifs
  · exact inter_subset_left
  · exact sdiff_subset

private lemma measurable_eval_countablePartitionSet_fun (m : ℕ) {F : Set X → Measure X → ℝ≥0∞}
    (hF : ∀ D ∈ MeasurableSpace.countablePartition X m, Measurable (F D)) :
    Measurable fun p : X × Measure X ↦ F (MeasurableSpace.countablePartitionSet m p.1) p.2 := by
  classical
  let P : Finset (Set X) := (MeasurableSpace.finite_countablePartition X m).toFinset
  have heq : (fun p : X × Measure X ↦ F (MeasurableSpace.countablePartitionSet m p.1) p.2) =
      fun p : X × Measure X ↦ ∑ D ∈ P, D.indicator 1 p.1 * F D p.2 := by
    ext ⟨x, μ⟩
    rw [Finset.sum_eq_single (MeasurableSpace.countablePartitionSet m x)]
    · simp [MeasurableSpace.mem_countablePartitionSet m x]
    · intro D hDP hne
      have hD := (MeasurableSpace.finite_countablePartition X m).mem_toFinset.mp hDP
      simp [show x ∉ D from fun hx ↦ hne (MeasurableSpace.countablePartitionSet_of_mem hD hx).symm]
    · intro hnot
      exact False.elim (hnot ((MeasurableSpace.finite_countablePartition X m).mem_toFinset.mpr
        (MeasurableSpace.countablePartitionSet_mem m x)))
  rw [heq]
  refine Finset.measurable_sum P fun D hDP ↦ ?_
  have hD := (MeasurableSpace.finite_countablePartition X m).mem_toFinset.mp hDP
  exact ((measurable_one.indicator
    (MeasurableSpace.measurableSet_countablePartition m hD)).comp measurable_fst).mul
      ((hF D hD).comp measurable_snd)

section MeasurableSingleton

variable [MeasurableSingletonClass X]

private lemma iInter_countablePartitionSet (x : X) :
    (⋂ m, MeasurableSpace.countablePartitionSet m x) = {x} := by
  refine Subset.antisymm (fun y hy ↦ ?_)
    (subset_iInter fun m ↦ singleton_subset_iff.mpr (MeasurableSpace.mem_countablePartitionSet m x))
  rw [mem_singleton_iff]
  apply (MeasurableSpace.injective_mapNatBool X ?_).symm
  funext m
  have hym : y ∈ MeasurableSpace.countablePartitionSet (m + 1) x := mem_iInter.mp hy (m + 1)
  classical
  change y ∈ memPartitionSet (MeasurableSpace.natGeneratingSequence X) (m + 1) x at hym
  rw [memPartitionSet_succ] at hym
  by_cases hx : x ∈ MeasurableSpace.natGeneratingSequence X m <;>
    simp_all [MeasurableSpace.mapNatBool]

/-- On a countably generated measurable space with measurable singletons, `(x, μ) ↦ μ (A \ {x})`
is jointly measurable for every measurable set `A`, without finiteness assumptions on `μ`. -/
theorem measurable_apply_sdiff_singleton {A : Set X} (hA : MeasurableSet A) :
    Measurable fun p : X × Measure X ↦ p.2 (A \ {p.1}) := by
  have heq : (fun p : X × Measure X ↦ p.2 (A \ {p.1})) =
      fun p : X × Measure X ↦ ⨆ m : ℕ, p.2 (A \ MeasurableSpace.countablePartitionSet m p.1) := by
    ext ⟨x, μ⟩
    have hmono : Monotone fun m ↦ A \ MeasurableSpace.countablePartitionSet m x :=
      fun _ _ hij ↦ sdiff_le_sdiff_left (antitone_countablePartitionSet x hij)
    rw [← show (⋃ m, A \ MeasurableSpace.countablePartitionSet m x) = A \ {x} by
      rw [← sdiff_iInter, iInter_countablePartitionSet], hmono.measure_iUnion]
  rw [heq]
  exact Measurable.iSup fun m ↦ measurable_eval_countablePartitionSet_fun m fun D hD ↦
    measurable_coe (hA.diff (MeasurableSpace.measurableSet_countablePartition m hD))

private lemma measurable_indicator_forall_lt_top_apply_singleton {E : ℕ → Set X}
    (hE : ∀ n, MeasurableSet (E n)) (hcover : ⋃ n, E n = univ) :
    Measurable fun p : X × Measure X ↦
      {q : X × Measure X | ∀ n, q.2 (E n) < ∞}.indicator (fun q ↦ q.2 {q.1}) p := by
  let K : ℕ → Set X := disjointed E
  have hKm (n : ℕ) : MeasurableSet (K n) := MeasurableSet.disjointed hE n
  have hKcov : ⋃ n, K n = univ := (iUnion_disjointed (f := E)).trans hcover
  let S : Set (X × Measure X) := {q | ∀ n, q.2 (E n) < ∞}
  have hSm : MeasurableSet S := by
    have hE' : MeasurableSet {μ : Measure X | ∀ n, μ (E n) < ∞} := by
      simpa only [lt_top_iff_ne_top] using measurableSet_setOf_forall_ne_top hE
    exact hE'.preimage measurable_snd
  have heq : (fun p : X × Measure X ↦ S.indicator (fun q ↦ q.2 {q.1}) p) =
      S.indicator fun p : X × Measure X ↦ ∑' n, (K n).indicator 1 p.1 *
        ⨅ m : ℕ, p.2 (MeasurableSpace.countablePartitionSet m p.1 ∩ K n) := by
    ext ⟨x, μ⟩
    by_cases hp : (x, μ) ∈ S
    · simp only [hp, indicator_of_mem]
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp (hKcov ▸ mem_univ x)
      rw [tsum_eq_single n₀]
      · simp only [hn₀, indicator_of_mem, Pi.one_apply, one_mul]
        have hanti : Antitone fun m ↦ MeasurableSpace.countablePartitionSet m x ∩ K n₀ :=
          fun _ _ hij ↦ inter_subset_inter_left _ (antitone_countablePartitionSet x hij)
        have hmeas (m : ℕ) :=
          ((MeasurableSpace.measurableSet_countablePartitionSet m x).inter
            (hKm n₀)).nullMeasurableSet (μ := μ)
        have hfin : ∃ m, μ (MeasurableSpace.countablePartitionSet m x ∩ K n₀) ≠ ∞ :=
          ⟨0, ((measure_mono (inter_subset_right.trans (disjointed_subset E n₀))).trans_lt
            (hp n₀)).ne⟩
        rw [← show (⋂ m, MeasurableSpace.countablePartitionSet m x ∩ K n₀) = {x} by
          rw [← iInter_inter, iInter_countablePartitionSet,
            inter_eq_left.mpr (singleton_subset_iff.mpr hn₀)], hanti.measure_iInter hmeas hfin]
      · intro n hne
        simp [show x ∉ K n from fun hxn ↦ (disjoint_disjointed E hne).le_bot ⟨hxn, hn₀⟩]
    · simp [hp]
  rw [heq]
  refine (Measurable.tsum fun n ↦ ?_).indicator hSm
  refine ((measurable_one.indicator (hKm n)).comp measurable_fst).mul (Measurable.iInf fun m ↦ ?_)
  exact measurable_eval_countablePartitionSet_fun m fun D hD ↦
    measurable_coe ((MeasurableSpace.measurableSet_countablePartition m hD).inter (hKm n))

/-- Indicator-truncated single-point Dirac erasure on `X × Measure X` is jointly measurable on any
countably generated singleton-measurable space with countable measurable cover `E` of `X`. -/
theorem measurable_indicator_forall_lt_top_sub_dirac {E : ℕ → Set X}
    (hE : ∀ n, MeasurableSet (E n)) (hcover : ⋃ n, E n = univ) :
    Measurable fun p : X × Measure X ↦
      {q : X × Measure X | ∀ n, q.2 (E n) < ∞}.indicator (fun q ↦ q.2 - Measure.dirac q.1) p := by
  let S : Set (X × Measure X) := {q | ∀ n, q.2 (E n) < ∞}
  have hSm : MeasurableSet S := by
    have hE' : MeasurableSet {μ : Measure X | ∀ n, μ (E n) < ∞} := by
      simpa only [lt_top_iff_ne_top] using measurableSet_setOf_forall_ne_top hE
    exact hE'.preimage measurable_snd
  refine measurable_of_measurable_coe _ fun A hA ↦ ?_
  have heq : (fun p : X × Measure X ↦ (S.indicator (fun q ↦ q.2 - Measure.dirac q.1) p) A) =
      S.indicator (fun p : X × Measure X ↦ p.2 (A \ {p.1}) +
        (S.indicator (fun q ↦ q.2 {q.1}) p - 1) * A.indicator 1 p.1) := by
    ext ⟨x, μ⟩
    by_cases hp : (x, μ) ∈ S
    · simp only [hp, indicator_of_mem]
      rw [sub_dirac_eq_restrict_add_smul, add_apply, restrict_apply hA, smul_apply,
        dirac_apply' _ hA, smul_eq_mul, sdiff_eq]
    · simp [hp]
  rw [heq]
  exact ((measurable_apply_sdiff_singleton hA).add
    (((measurable_indicator_forall_lt_top_apply_singleton hE hcover).sub measurable_const).mul
      ((measurable_one.indicator hA).comp measurable_fst))).indicator hSm

/-- On a countably generated singleton-measurable space, `(x, μ) ↦ μ - Measure.dirac x` is jointly
measurable on `X × {μ | ∀ n, μ (E n) < ∞}` for any countable measurable cover `E` of `X`. -/
theorem measurable_sub_dirac_forall_lt_top {E : ℕ → Set X}
    (hE : ∀ n, MeasurableSet (E n)) (hcover : ⋃ n, E n = univ) :
    Measurable fun p : X × {μ : Measure X | ∀ n, μ (E n) < ∞} ↦
      (p.2 : Measure X) - Measure.dirac p.1 := by
  have hm := (measurable_indicator_forall_lt_top_sub_dirac hE hcover).comp
    (measurable_id.prodMap (measurable_subtypeVal :
      Measurable (Subtype.val : {μ : Measure X | ∀ n, μ (E n) < ∞} → Measure X)))
  have heq : (fun p : X × {μ : Measure X | ∀ n, μ (E n) < ∞} ↦
      (p.2 : Measure X) - Measure.dirac p.1) =
      (fun p : X × Measure X ↦
        {q : X × Measure X | ∀ n, q.2 (E n) < ∞}.indicator (fun q ↦ q.2 - Measure.dirac q.1) p) ∘
        Prod.map id Subtype.val := by
    ext ⟨x, μ, hμ⟩
    simp [Function.comp_apply, Prod.map_apply, mem_ofPred_eq.mp hμ]
  rwa [heq]

end MeasurableSingleton
end CountablyGenerated
end ErasureMeasurability

section AtomicRecovery

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [SigmaFinite μ]

/-- Every sigma-finite integer-valued measure on a standard Borel space assigns zero mass to
`{x | μ {x} < 1}`. -/
theorem IsIntegerValued.measure_apply_singleton_lt_one_eq_zero (hμ : μ.IsIntegerValued) :
    μ {x | μ {x} < 1} = 0 := by
  have heq : {x : X | μ {x} < 1} = (μ.positiveSingletons)ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_positiveSingletons_iff, not_ne_iff]
    exact ⟨fun h ↦ by_contra fun hne ↦ h.not_ge (hμ.one_le_apply hne), fun h ↦ by simp [h]⟩
  calc μ {x | μ {x} < 1} = μ (μ.positiveSingletons)ᶜ := by rw [heq]
    _ = μ.atomicPart (μ.positiveSingletons)ᶜ := by rw [hμ.atomicPart_eq_self]
    _ = 0 := μ.atomicPart_apply_compl

/-- For a sigma-finite integer-valued `μ` on a standard Borel space, `∀ᵐ x ∂μ, 1 ≤ μ {x}`. -/
theorem IsIntegerValued.ae_one_le_apply_singleton (hμ : μ.IsIntegerValued) :
    ∀ᵐ x ∂μ, 1 ≤ μ {x} := by
  rw [ae_iff]
  simpa only [compl_ofPred, not_le] using hμ.measure_apply_singleton_lt_one_eq_zero

/-- Under a sigma-finite integer-valued measure `μ` on a standard Borel space,
`μ - Measure.dirac x + Measure.dirac x = μ` holds `μ`-almost everywhere. -/
theorem IsIntegerValued.ae_sub_dirac_add_dirac (hμ : μ.IsIntegerValued) :
    ∀ᵐ x ∂μ, μ - Measure.dirac x + Measure.dirac x = μ :=
  hμ.ae_one_le_apply_singleton.mono fun _ hx ↦ μ.sub_dirac_add_dirac_of_one_le hx

end AtomicRecovery

end MeasureTheory.Measure

/-! ### Dirac-insertion kernel -/

namespace ProbabilityTheory.Kernel

section AddDirac

variable {X : Type*} [MeasurableSpace X]

/-- The Dirac-insertion kernel pushing each fiber `κ x` forward along `ν ↦ ν + Measure.dirac x`,
via `(Kernel.id ×ₖ κ).map (fun p ↦ p.2 + Measure.dirac p.1)` (`0` if `¬ IsSFiniteKernel κ`). -/
def addDirac (κ : Kernel X (Measure X)) : Kernel X (Measure X) :=
  (Kernel.id ×ₖ κ).map fun p : X × Measure X ↦ p.2 + Measure.dirac p.1

/-- Defining equation for `ProbabilityTheory.Kernel.addDirac`. -/
theorem addDirac_def (κ : Kernel X (Measure X)) :
    κ.addDirac = (Kernel.id ×ₖ κ).map fun p : X × Measure X ↦ p.2 + Measure.dirac p.1 := (rfl)

/-- Applying `Kernel.addDirac` to the zero kernel yields the zero kernel. -/
@[simp, grind =]
theorem addDirac_zero : (0 : Kernel X (Measure X)).addDirac = 0 := by simp [addDirac_def]

/-- When `κ` is not s-finite, `κ.addDirac = 0` via the totalized default of `Kernel.prod`. -/
theorem addDirac_of_not_isSFiniteKernel (κ : Kernel X (Measure X)) (h : ¬ IsSFiniteKernel κ) :
    κ.addDirac = 0 := by simp [addDirac_def, h]

/-- `Kernel.addDirac` always produces an s-finite kernel. -/
instance instIsSFiniteKernelAddDirac (κ : Kernel X (Measure X)) :
    IsSFiniteKernel κ.addDirac := by rw [addDirac_def]; infer_instance

/-- `Kernel.addDirac` preserves finite kernels. -/
instance instIsFiniteKernelAddDirac (κ : Kernel X (Measure X)) [IsFiniteKernel κ] :
    IsFiniteKernel κ.addDirac := by rw [addDirac_def]; infer_instance

/-- `Kernel.addDirac` preserves zero-or-Markov kernels. -/
instance instIsZeroOrMarkovKernelAddDirac (κ : Kernel X (Measure X)) [IsZeroOrMarkovKernel κ] :
    IsZeroOrMarkovKernel κ.addDirac := by rw [addDirac_def]; infer_instance

/-- `Kernel.addDirac` sends every Markov kernel to a Markov kernel. -/
instance instIsMarkovKernelAddDirac (κ : Kernel X (Measure X)) [IsMarkovKernel κ] :
    IsMarkovKernel κ.addDirac :=
  IsMarkovKernel.map (Kernel.id ×ₖ κ) Measure.measurable_add_dirac

/-- Fiber evaluation of `κ.addDirac` for an s-finite kernel `κ` as a Dirac-insertion pushforward. -/
@[simp, grind =]
theorem addDirac_apply (κ : Kernel X (Measure X)) [IsSFiniteKernel κ] (x : X) :
    κ.addDirac x = (κ x).map (· + Measure.dirac x) := by
  have hm : Measurable fun ν : Measure X ↦ ν + Measure.dirac x := by fun_prop
  ext s hs
  rw [addDirac_def, map_apply' _ Measure.measurable_add_dirac x hs,
    id_prod_apply' κ x (Measure.measurable_add_dirac hs), Measure.map_apply hm hs]
  rfl

/-- Set evaluation of `κ.addDirac` for an s-finite kernel `κ`. -/
theorem addDirac_apply' (κ : Kernel X (Measure X)) [IsSFiniteKernel κ] (x : X)
    {s : Set (Measure X)} (hs : MeasurableSet s) :
    κ.addDirac x s = κ x ((· + Measure.dirac x) ⁻¹' s) := by
  rw [addDirac_apply, Measure.map_apply (by fun_prop : Measurable (· + Measure.dirac x)) hs]

/-- Lebesgue integration against a fiber `κ.addDirac x` of an s-finite kernel `κ`. -/
theorem lintegral_addDirac (κ : Kernel X (Measure X)) [IsSFiniteKernel κ] (x : X)
    {f : Measure X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ μ, f μ ∂κ.addDirac x = ∫⁻ ν, f (ν + Measure.dirac x) ∂κ x := by
  rw [addDirac_apply,
    MeasureTheory.lintegral_map hf (by fun_prop : Measurable (· + Measure.dirac x))]

end AddDirac

end ProbabilityTheory.Kernel

/-! ### Palm and reduced Palm kernels -/

namespace ProbabilityTheory

section Helpers

variable {Ω Ω' X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
  {P : Measure Ω} {Q : Measure Ω'} {N : Ω → Measure X} {M : Ω' → Measure X} {Λ : Measure X}

private lemma lintegral_kernel_prod_indicator_eq (κ : Kernel X (Measure X))
    {A : Set X} (hA : MeasurableSet A) {B : Set (Measure X)} (hB : MeasurableSet B) :
    (∫⁻ x, ∫⁻ μ, (A ×ˢ B).indicator (1 : X × Measure X → ℝ≥0∞) (x, μ) ∂κ x ∂Λ) =
      ∫⁻ x in A, κ x B ∂Λ := by
  rw [← lintegral_indicator hA]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · have hsec : (fun μ ↦ (A ×ˢ B).indicator (1 : X × Measure X → ℝ≥0∞) (x, μ)) = B.indicator 1 :=
      funext fun μ ↦ by by_cases hμ : μ ∈ B <;> simp [hx, hμ]
    simp [hx, hsec, lintegral_indicator_one hB]
  · simp [hx]

private lemma ae_disjointed_spanningSets_lt_top_of_identDistrib [SigmaFinite Λ]
    (hId : IdentDistrib N M P Q)
    (hmean : ∀ n, ∫⁻ ω, N ω (disjointed (spanningSets Λ) n) ∂P =
      Λ (disjointed (spanningSets Λ) n)) :
    (∀ᵐ ω ∂P, ∀ n, N ω (disjointed (spanningSets Λ) n) < ∞) ∧
      (∀ᵐ ω' ∂Q, ∀ n, M ω' (disjointed (spanningSets Λ) n) < ∞) := by
  let D : ℕ → Set X := disjointed (spanningSets Λ)
  have hDm (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.disjointed (measurableSet_spanningSets Λ) n
  have hDlt (n : ℕ) : Λ (D n) < ∞ :=
    (measure_mono (disjointed_subset _ n)).trans_lt (measure_spanningSets_lt_top Λ n)
  refine ⟨ae_all_iff.mpr fun n ↦ ?_, ae_all_iff.mpr fun n ↦ ?_⟩
  · exact ae_lt_top' ((Measure.measurable_coe (hDm n)).comp_aemeasurable hId.aemeasurable_fst)
      ((hmean n).trans_lt (hDlt n)).ne
  · have heqM : ∫⁻ ω', M ω' (D n) ∂Q = Λ (D n) :=
      (hId.comp (Measure.measurable_coe (hDm n))).lintegral_eq.symm.trans (hmean n)
    exact ae_lt_top' ((Measure.measurable_coe (hDm n)).comp_aemeasurable hId.aemeasurable_snd)
      (heqM.trans_lt (hDlt n)).ne

private lemma lintegral_lintegral_eq_of_identDistrib [SigmaFinite Λ] (hId : IdentDistrib N M P Q)
    (haeN : ∀ᵐ ω ∂P, ∀ n, N ω (disjointed (spanningSets Λ) n) < ∞)
    (haeM : ∀ᵐ ω' ∂Q, ∀ n, M ω' (disjointed (spanningSets Λ) n) < ∞)
    {g : X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω', ∫⁻ x, g (x, M ω') ∂M ω' ∂Q = ∫⁻ ω, ∫⁻ x, g (x, N ω) ∂N ω ∂P := by
  let D : ℕ → Set X := disjointed (spanningSets Λ)
  have hDm (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.disjointed (measurableSet_spanningSets Λ) n
  let Ψ : Measure X → ℝ≥0∞ := fun μ ↦
    ∑' n, {μ : Measure X | μ (D n) < ∞}.indicator (fun μ ↦ ∫⁻ x in D n, g (x, μ) ∂μ) μ
  have hΨ_meas : Measurable Ψ :=
    Measurable.tsum fun n ↦ Measure.measurable_indicator_lt_top_setLIntegral (hDm n) hg
  have hΨ_eq (μ : Measure X) (hμ : ∀ n, μ (D n) < ∞) : Ψ μ = ∫⁻ x, g (x, μ) ∂μ := by
    have hterm (n : ℕ) :
        {ν : Measure X | ν (D n) < ∞}.indicator (fun ν ↦ ∫⁻ x in D n, g (x, ν) ∂ν) μ =
          ∫⁻ x in D n, g (x, μ) ∂μ := by simp [hμ n]
    dsimp [Ψ]; simp_rw [hterm]
    rw [← lintegral_sum_measure, ← Measure.restrict_iUnion (disjoint_disjointed _) hDm,
      iUnion_disjointed, iUnion_spanningSets, Measure.restrict_univ]
  calc ∫⁻ ω', ∫⁻ x, g (x, M ω') ∂M ω' ∂Q
      = ∫⁻ ω', Ψ (M ω') ∂Q :=
        lintegral_congr_ae (haeM.mono fun ω' hω' ↦ (hΨ_eq (M ω') hω').symm)
    _ = ∫⁻ ω, Ψ (N ω) ∂P := (hId.comp hΨ_meas).lintegral_eq.symm
    _ = ∫⁻ ω, ∫⁻ x, g (x, N ω) ∂N ω ∂P :=
        lintegral_congr_ae (haeN.mono fun ω hω ↦ hΨ_eq (N ω) hω)

end Helpers

section PalmKernel

variable {Ω Ω' X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
  {P : Measure Ω} {Q : Measure Ω'} {N N' : Ω → Measure X} {M : Ω' → Measure X}
  {Λ : Measure X} {κ κ' : Kernel X (Measure X)}

/-- A Markov kernel `κ` is a Palm kernel of `N` under `P` relative to `Λ` if it disintegrates the
Campbell functional `g ↦ ∫⁻ ω, ∫⁻ x, g (x, N ω) ∂N ω ∂P` over `Λ`. -/
def IsPalmKernel (P : Measure Ω) (N : Ω → Measure X) (Λ : Measure X)
    (κ : Kernel X (Measure X)) : Prop :=
  IsMarkovKernel κ ∧ ∀ ⦃g : X × Measure X → ℝ≥0∞⦄, Measurable g →
    ∫⁻ ω, ∫⁻ x, g (x, N ω) ∂N ω ∂P = ∫⁻ x, ∫⁻ μ, g (x, μ) ∂κ x ∂Λ

/-- Defining equation for `ProbabilityTheory.IsPalmKernel`. -/
theorem isPalmKernel_def (P : Measure Ω) (N : Ω → Measure X) (Λ : Measure X)
    (κ : Kernel X (Measure X)) :
    IsPalmKernel P N Λ κ = (IsMarkovKernel κ ∧ ∀ ⦃g : X × Measure X → ℝ≥0∞⦄, Measurable g →
      ∫⁻ ω, ∫⁻ x, g (x, N ω) ∂N ω ∂P = ∫⁻ x, ∫⁻ μ, g (x, μ) ∂κ x ∂Λ) := (rfl)

/-- Characterization of `IsPalmKernel` via the Markov property and Campbell disintegration. -/
@[simp, grind =]
theorem isPalmKernel_iff :
    IsPalmKernel P N Λ κ ↔ IsMarkovKernel κ ∧ ∀ ⦃g : X × Measure X → ℝ≥0∞⦄, Measurable g →
      ∫⁻ ω, ∫⁻ x, g (x, N ω) ∂N ω ∂P = ∫⁻ x, ∫⁻ μ, g (x, μ) ∂κ x ∂Λ := Iff.rfl

/-- Every Palm kernel is a Markov kernel. -/
theorem IsPalmKernel.isMarkovKernel (h : IsPalmKernel P N Λ κ) : IsMarkovKernel κ := h.1

/-- Functional Campbell disintegration identity of a Palm kernel. -/
theorem IsPalmKernel.lintegral_eq (h : IsPalmKernel P N Λ κ) {g : X × Measure X → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω, ∫⁻ x, g (x, N ω) ∂N ω ∂P = ∫⁻ x, ∫⁻ μ, g (x, μ) ∂κ x ∂Λ := h.2 hg

/-- Set-integral rectangle specialization of a Palm kernel on `A ×ˢ B`. -/
theorem IsPalmKernel.setLIntegral_indicator_eq (h : IsPalmKernel P N Λ κ)
    {A : Set X} (hA : MeasurableSet A) {B : Set (Measure X)} (hB : MeasurableSet B) :
    ∫⁻ ω, ∫⁻ _ in A, B.indicator 1 (N ω) ∂N ω ∂P = ∫⁻ x in A, κ x B ∂Λ := by
  have hrect := h.lintegral_eq (measurable_one.indicator (hA.prod hB))
  have hlhs (ω : Ω) :
      (∫⁻ x, (A ×ˢ B).indicator (1 : X × Measure X → ℝ≥0∞) (x, N ω) ∂N ω) =
        ∫⁻ _ in A, B.indicator 1 (N ω) ∂N ω := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A <;> by_cases hω : N ω ∈ B <;> simp [hx, hω]
  simpa only [hlhs, lintegral_kernel_prod_indicator_eq κ hA hB] using hrect

/-- Product-indicator rectangle disintegration of the Campbell measure `∫ N ω A * 1_B(N ω) ∂P`. -/
theorem IsPalmKernel.lintegral_mul_indicator_eq (h : IsPalmKernel P N Λ κ)
    {A : Set X} (hA : MeasurableSet A) {B : Set (Measure X)} (hB : MeasurableSet B) :
    ∫⁻ ω, N ω A * B.indicator 1 (N ω) ∂P = ∫⁻ x in A, κ x B ∂Λ := by
  rw [← h.setLIntegral_indicator_eq hA hB]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : N ω ∈ B <;> simp [hω]

/-- First-moment identity `∫⁻ ω, N ω A ∂P = Λ A` forced by a Palm kernel relative to `Λ`. -/
theorem IsPalmKernel.lintegral_apply_eq (h : IsPalmKernel P N Λ κ)
    {A : Set X} (hA : MeasurableSet A) :
    ∫⁻ ω, N ω A ∂P = Λ A := by
  let := h.isMarkovKernel
  simpa using h.lintegral_mul_indicator_eq hA MeasurableSet.univ

/-- `IsPalmKernel` is invariant under `P`-almost-everywhere modification of `N`. -/
theorem IsPalmKernel.congr_ae (h : IsPalmKernel P N Λ κ) (hNN' : N =ᵐ[P] N') :
    IsPalmKernel P N' Λ κ :=
  ⟨h.isMarkovKernel, fun _ hg ↦
    (lintegral_congr_ae (hNN'.mono fun _ hω ↦ by simp_rw [← hω])).trans (h.lintegral_eq hg)⟩

/-- `IsPalmKernel` is invariant under `Λ`-almost-everywhere modification of `κ`. -/
theorem IsPalmKernel.congr_kernel_ae (h : IsPalmKernel P N Λ κ) (hκ' : IsMarkovKernel κ')
    (hκ : κ =ᵐ[Λ] κ') :
    IsPalmKernel P N Λ κ' :=
  ⟨hκ', fun _ hg ↦
    (h.lintegral_eq hg).trans (lintegral_congr_ae (hκ.mono fun _ hx ↦ by dsimp only; rw [hx]))⟩

private lemma IdentDistrib.isPalmKernel_imp [SigmaFinite Λ] (hId : IdentDistrib N M P Q)
    (h : IsPalmKernel P N Λ κ) : IsPalmKernel Q M Λ κ := by
  obtain ⟨haeN, haeM⟩ := ae_disjointed_spanningSets_lt_top_of_identDistrib (Λ := Λ) hId
    fun n ↦ h.lintegral_apply_eq (MeasurableSet.disjointed (measurableSet_spanningSets Λ) n)
  exact ⟨h.isMarkovKernel, fun g hg ↦
    (lintegral_lintegral_eq_of_identDistrib hId haeN haeM hg).trans (h.lintegral_eq hg)⟩

/-- Under `[SigmaFinite Λ]`, `IsPalmKernel` depends only on the distribution of `N`. -/
theorem IdentDistrib.isPalmKernel_iff [SigmaFinite Λ] (hId : IdentDistrib N M P Q) :
    IsPalmKernel P N Λ κ ↔ IsPalmKernel Q M Λ κ :=
  ⟨hId.isPalmKernel_imp, hId.symm.isPalmKernel_imp⟩

end PalmKernel

section ReducedPalmKernel

variable {Ω Ω' X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
  {P : Measure Ω} {Q : Measure Ω'} {N N' : Ω → Measure X} {M : Ω' → Measure X}
  {Λ : Measure X} {κ κ' : Kernel X (Measure X)}

/-- A Markov kernel `κ` is a reduced Palm kernel of `N` under `P` relative to `Λ` if it
disintegrates `g ↦ ∫⁻ ω, ∫⁻ x, g (x, N ω - Measure.dirac x) ∂N ω ∂P` over `Λ`. -/
def IsReducedPalmKernel (P : Measure Ω) (N : Ω → Measure X)
    (Λ : Measure X) (κ : Kernel X (Measure X)) : Prop :=
  IsMarkovKernel κ ∧ ∀ ⦃g : X × Measure X → ℝ≥0∞⦄, Measurable g →
    ∫⁻ ω, ∫⁻ x, g (x, N ω - Measure.dirac x) ∂N ω ∂P = ∫⁻ x, ∫⁻ ν, g (x, ν) ∂κ x ∂Λ

/-- Defining equation for `ProbabilityTheory.IsReducedPalmKernel`. -/
theorem isReducedPalmKernel_def (P : Measure Ω) (N : Ω → Measure X) (Λ : Measure X)
    (κ : Kernel X (Measure X)) :
    IsReducedPalmKernel P N Λ κ =
      (IsMarkovKernel κ ∧ ∀ ⦃g : X × Measure X → ℝ≥0∞⦄, Measurable g →
        ∫⁻ ω, ∫⁻ x, g (x, N ω - Measure.dirac x) ∂N ω ∂P = ∫⁻ x, ∫⁻ ν, g (x, ν) ∂κ x ∂Λ) := (rfl)

/-- Characterization of `IsReducedPalmKernel` via the Markov property and reduced disintegration. -/
@[simp, grind =]
theorem isReducedPalmKernel_iff :
    IsReducedPalmKernel P N Λ κ ↔
      IsMarkovKernel κ ∧ ∀ ⦃g : X × Measure X → ℝ≥0∞⦄, Measurable g →
        ∫⁻ ω, ∫⁻ x, g (x, N ω - Measure.dirac x) ∂N ω ∂P = ∫⁻ x, ∫⁻ ν, g (x, ν) ∂κ x ∂Λ :=
  Iff.rfl

/-- Every reduced Palm kernel is a Markov kernel. -/
theorem IsReducedPalmKernel.isMarkovKernel (h : IsReducedPalmKernel P N Λ κ) : IsMarkovKernel κ :=
  h.1

/-- Functional reduced Campbell disintegration identity of a reduced Palm kernel. -/
theorem IsReducedPalmKernel.lintegral_eq (h : IsReducedPalmKernel P N Λ κ)
    {g : X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, ∫⁻ x, g (x, N ω - Measure.dirac x) ∂N ω ∂P = ∫⁻ x, ∫⁻ ν, g (x, ν) ∂κ x ∂Λ := h.2 hg

/-- Rectangle disintegration of a reduced Palm kernel on `A ×ˢ B`. -/
theorem IsReducedPalmKernel.setLIntegral_indicator_eq (h : IsReducedPalmKernel P N Λ κ)
    {A : Set X} (hA : MeasurableSet A) {B : Set (Measure X)} (hB : MeasurableSet B) :
    ∫⁻ ω, ∫⁻ x in A, B.indicator 1 (N ω - Measure.dirac x) ∂N ω ∂P = ∫⁻ x in A, κ x B ∂Λ := by
  have hrect := h.lintegral_eq (measurable_one.indicator (hA.prod hB))
  have hlhs (ω : Ω) :
      (∫⁻ x, (A ×ˢ B).indicator (1 : X × Measure X → ℝ≥0∞)
          (x, N ω - Measure.dirac x) ∂N ω) =
        ∫⁻ x in A, B.indicator 1 (N ω - Measure.dirac x) ∂N ω := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A <;> by_cases hω : N ω - Measure.dirac x ∈ B <;> simp [hx, hω]
  simpa only [hlhs, lintegral_kernel_prod_indicator_eq κ hA hB] using hrect

/-- First-moment identity `∫⁻ ω, N ω A ∂P = Λ A` forced by a reduced Palm kernel relative to `Λ`. -/
theorem IsReducedPalmKernel.lintegral_apply_eq (h : IsReducedPalmKernel P N Λ κ)
    {A : Set X} (hA : MeasurableSet A) :
    ∫⁻ ω, N ω A ∂P = Λ A := by
  let := h.isMarkovKernel
  simpa using h.setLIntegral_indicator_eq hA MeasurableSet.univ

/-- `IsReducedPalmKernel` is invariant under `P`-almost-everywhere modification of `N`. -/
theorem IsReducedPalmKernel.congr_ae (h : IsReducedPalmKernel P N Λ κ) (hNN' : N =ᵐ[P] N') :
    IsReducedPalmKernel P N' Λ κ :=
  ⟨h.isMarkovKernel, fun _ hg ↦
    (lintegral_congr_ae (hNN'.mono fun _ hω ↦ by simp_rw [← hω])).trans (h.lintegral_eq hg)⟩

/-- `IsReducedPalmKernel` is invariant under `Λ`-almost-everywhere modification of `κ`. -/
theorem IsReducedPalmKernel.congr_kernel_ae (h : IsReducedPalmKernel P N Λ κ)
    (hκ' : IsMarkovKernel κ') (hκ : κ =ᵐ[Λ] κ') :
    IsReducedPalmKernel P N Λ κ' :=
  ⟨hκ', fun _ hg ↦
    (h.lintegral_eq hg).trans (lintegral_congr_ae (hκ.mono fun _ hx ↦ by dsimp only; rw [hx]))⟩

private lemma IdentDistrib.isReducedPalmKernel_imp [MeasurableSpace.CountablyGenerated X]
    [MeasurableSingletonClass X] [SigmaFinite Λ] (hId : IdentDistrib N M P Q)
    (h : IsReducedPalmKernel P N Λ κ) :
    IsReducedPalmKernel Q M Λ κ := by
  set D : ℕ → Set X := disjointed (spanningSets Λ)
  have hDm (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.disjointed (measurableSet_spanningSets Λ) n
  have hDcov : ⋃ n, D n = univ :=
    (iUnion_disjointed (f := spanningSets Λ)).trans (iUnion_spanningSets Λ)
  obtain ⟨haeN, haeM⟩ := ae_disjointed_spanningSets_lt_top_of_identDistrib (Λ := Λ) hId
    fun n ↦ h.lintegral_apply_eq (hDm n)
  refine ⟨h.isMarkovKernel, fun g hg ↦ ?_⟩
  let gRed : X × Measure X → ℝ≥0∞ := fun p ↦
    g (p.1, {q : X × Measure X | ∀ n, q.2 (D n) < ∞}.indicator (fun q ↦ q.2 - Measure.dirac q.1) p)
  have hgRed : Measurable gRed :=
    hg.comp (measurable_fst.prodMk (Measure.measurable_indicator_forall_lt_top_sub_dirac hDm hDcov))
  have hQ : ∫⁻ ω', ∫⁻ x, g (x, M ω' - Measure.dirac x) ∂M ω' ∂Q =
      ∫⁻ ω', ∫⁻ x, gRed (x, M ω') ∂M ω' ∂Q :=
    lintegral_congr_ae (haeM.mono fun ω' (hω' : ∀ n, M ω' (D n) < ∞) ↦
      lintegral_congr fun x ↦ by simp [gRed, hω'])
  have hP : ∫⁻ ω, ∫⁻ x, gRed (x, N ω) ∂N ω ∂P =
      ∫⁻ ω, ∫⁻ x, g (x, N ω - Measure.dirac x) ∂N ω ∂P :=
    lintegral_congr_ae (haeN.mono fun ω (hω : ∀ n, N ω (D n) < ∞) ↦
      lintegral_congr fun x ↦ by simp [gRed, hω])
  rw [hQ, lintegral_lintegral_eq_of_identDistrib hId haeN haeM hgRed, hP, h.lintegral_eq hg]

/-- On a countably generated singleton-measurable space with `[SigmaFinite Λ]`,
`IsReducedPalmKernel` depends only on the distribution of `N`. -/
theorem IdentDistrib.isReducedPalmKernel_iff [MeasurableSpace.CountablyGenerated X]
    [MeasurableSingletonClass X] [SigmaFinite Λ] (hId : IdentDistrib N M P Q) :
    IsReducedPalmKernel P N Λ κ ↔ IsReducedPalmKernel Q M Λ κ :=
  ⟨hId.isReducedPalmKernel_imp, hId.symm.isReducedPalmKernel_imp⟩

end ReducedPalmKernel

section PalmBridge

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [StandardBorelSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} {κ : Kernel X (Measure X)}

/-- **Dirac-insertion bridge from reduced Palm kernels to Palm kernels.** On a standard Borel space,
if `N ω` is `P`-almost surely sigma-finite and integer-valued, then `κ.addDirac` is a Palm kernel of
`N` relative to `Λ` whenever `κ` is a reduced Palm kernel of `N` relative to `Λ`. -/
theorem IsReducedPalmKernel.isPalmKernel_addDirac (h : IsReducedPalmKernel P N Λ κ)
    (hsf : ∀ᵐ ω ∂P, SigmaFinite (N ω)) (hint : ∀ᵐ ω ∂P, (N ω).IsIntegerValued) :
    IsPalmKernel P N Λ κ.addDirac := by
  let := h.isMarkovKernel
  refine ⟨inferInstance, fun g hg ↦ ?_⟩
  have hred := h.lintegral_eq (hg.comp (measurable_fst.prodMk Measure.measurable_add_dirac))
  have hlhs :
      (∫⁻ ω, ∫⁻ x, g (x, N ω - Measure.dirac x + Measure.dirac x) ∂N ω ∂P) =
        ∫⁻ ω, ∫⁻ x, g (x, N ω) ∂N ω ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hsf, hint] with ω hω_sf hω_int
    let := hω_sf
    exact lintegral_congr_ae (hω_int.ae_sub_dirac_add_dirac.mono fun x hx ↦ by dsimp only; rw [hx])
  have hrhs :
      (∫⁻ x, ∫⁻ ν, g (x, ν + Measure.dirac x) ∂κ x ∂Λ) =
        ∫⁻ x, ∫⁻ μ, g (x, μ) ∂κ.addDirac x ∂Λ :=
    lintegral_congr fun x ↦
      (Kernel.lintegral_addDirac κ x (by fun_prop : Measurable fun μ ↦ g (x, μ))).symm
  exact hlhs.symm.trans (hred.trans hrhs)

end PalmBridge

end ProbabilityTheory

/-! ### Reduced Slivnyak–Mecke identity and Slivnyak's characterization theorem -/

namespace TauCeti.Probability

section ReducedMecke

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- For any Poisson random measure `N` with sigma-finite intensity `Λ`,
`(Kernel.const X (P.map N)).addDirac` is a Palm kernel of `N` relative to `Λ`. -/
theorem IsPoissonRandomMeasure.isPalmKernel_addDirac_const_map [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) :
    IsPalmKernel P N Λ (Kernel.const X (P.map N)).addDirac := by
  let := h.isProbabilityMeasure
  refine ⟨inferInstance, fun g hg ↦ ?_⟩
  rw [h.lintegral_mecke hg]
  refine lintegral_congr fun x ↦ ?_
  have hg_x : Measurable fun μ : Measure X ↦ g (x, μ) := by fun_prop
  have hg_add : Measurable fun ν : Measure X ↦ g (x, ν + Measure.dirac x) := by fun_prop
  rw [Kernel.lintegral_addDirac _ x hg_x, Kernel.const_apply, lintegral_map hg_add h.measurable]

section CountablyGenerated

variable [MeasurableSpace.CountablyGenerated X] [MeasurableSingletonClass X]

/-- **Reduced Slivnyak–Mecke identity.** On a countably generated singleton-measurable space, for
any Poisson random measure `N` with sigma-finite intensity `Λ` and jointly measurable
`g`, `∫⁻ ω, ∫⁻ x, g (x, N ω - δ_x) ∂N ω ∂P = ∫⁻ x, ∫⁻ ω, g (x, N ω) ∂P ∂Λ`. -/
theorem IsPoissonRandomMeasure.lintegral_reduced_mecke [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) {g : X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, ∫⁻ x, g (x, N ω - Measure.dirac x) ∂N ω ∂P = ∫⁻ x, ∫⁻ ω, g (x, N ω) ∂P ∂Λ := by
  let E : ℕ → Set X := spanningSets Λ
  let Ψ : X × Measure X → Measure X := fun p ↦
    {q : X × Measure X | ∀ n, q.2 (E n) < ∞}.indicator (fun q ↦ q.2 - Measure.dirac q.1) p
  have hΨ : Measurable Ψ := Measure.measurable_indicator_forall_lt_top_sub_dirac
    (measurableSet_spanningSets Λ) (iUnion_spanningSets Λ)
  let g' : X × Measure X → ℝ≥0∞ := fun p ↦ g (p.1, Ψ p)
  have hae : ∀ᵐ ω ∂P, ∀ n, N ω (E n) < ∞ :=
    ae_all_iff.mpr fun n ↦
      h.ae_lt_top (measurableSet_spanningSets Λ n) (measure_spanningSets_lt_top Λ n)
  have hm := h.lintegral_mecke (hg.comp (measurable_fst.prodMk hΨ))
  have hlhs : (∫⁻ ω, ∫⁻ x, g' (x, N ω) ∂N ω ∂P) =
      ∫⁻ ω, ∫⁻ x, g (x, N ω - Measure.dirac x) ∂N ω ∂P :=
    lintegral_congr_ae (hae.mono fun ω hω ↦ lintegral_congr fun x ↦ by simp [g', Ψ, hω])
  have hrhs : (∫⁻ x, ∫⁻ ω, g' (x, N ω + Measure.dirac x) ∂P ∂Λ) =
      ∫⁻ x, ∫⁻ ω, g (x, N ω) ∂P ∂Λ := by
    refine lintegral_congr fun x ↦ lintegral_congr_ae (hae.mono fun ω hω ↦ ?_)
    have hadd : (x, N ω + Measure.dirac x) ∈ {q : X × Measure X | ∀ n, q.2 (E n) < ∞} := fun n ↦ by
      rw [add_apply]
      exact ENNReal.add_lt_top.mpr ⟨hω n, (measure_mono (subset_univ _)).trans_lt (by simp)⟩
    dsimp only [g', Ψ]
    rw [indicator_of_mem hadd, Measure.add_sub_cancel]
  exact hlhs.symm.trans (hm.trans hrhs)

/-- For any Poisson random measure `N` with sigma-finite intensity `Λ` on a countably generated
singleton-measurable space, `Kernel.const X (P.map N)` is a reduced Palm kernel of `N`. -/
theorem IsPoissonRandomMeasure.isReducedPalmKernel_const_map [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) :
    IsReducedPalmKernel P N Λ (Kernel.const X (P.map N)) := by
  let := h.isProbabilityMeasure
  refine ⟨inferInstance, fun g hg ↦ ?_⟩
  rw [h.lintegral_reduced_mecke hg]
  refine lintegral_congr fun x ↦ ?_
  have hg_x : Measurable fun ν : Measure X ↦ g (x, ν) := by fun_prop
  rw [Kernel.const_apply, lintegral_map hg_x h.measurable]

end CountablyGenerated
end ReducedMecke

section Slivnyak

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [StandardBorelSpace X]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]

/-- **Slivnyak's converse theorem (kernel form).** On a standard Borel space, if a measurable random
measure `N` on a probability space is almost surely integer-valued and admits
`Kernel.const X (P.map N)` as a reduced Palm kernel relative to `Λ`, then `N` is Poisson with
intensity `Λ`. -/
theorem isPoissonRandomMeasure_of_isReducedPalmKernel_const_map (hN : Measurable N)
    (hint : ∀ᵐ ω ∂P, (N ω).IsIntegerValued)
    (hpalm : IsReducedPalmKernel P N Λ (Kernel.const X (P.map N))) :
    IsPoissonRandomMeasure P N Λ := by
  have hsf : ∀ᵐ ω ∂P, SigmaFinite (N ω) := by
    have hfin (n : ℕ) : ∀ᵐ ω ∂P, N ω (spanningSets Λ n) < ∞ :=
      MeasureTheory.ae_lt_top ((Measure.measurable_coe (measurableSet_spanningSets Λ n)).comp hN)
        ((hpalm.lintegral_apply_eq (measurableSet_spanningSets Λ n)).trans_lt
          (measure_spanningSets_lt_top Λ n)).ne
    filter_upwards [ae_all_iff.mpr hfin] with ω hω
    exact ⟨⟨⟨spanningSets Λ, fun _ ↦ mem_univ _, hω, iUnion_spanningSets Λ⟩⟩⟩
  have hfull : IsPalmKernel P N Λ (Kernel.const X (P.map N)).addDirac :=
    hpalm.isPalmKernel_addDirac hsf hint
  refine isPoissonRandomMeasure_of_lintegral_mecke hN fun g hg ↦ ?_
  rw [hfull.lintegral_eq hg]
  refine lintegral_congr fun x ↦ ?_
  have hg_x : Measurable fun μ : Measure X ↦ g (x, μ) := by fun_prop
  have hg_add : Measurable fun ν : Measure X ↦ g (x, ν + Measure.dirac x) := by fun_prop
  rw [Kernel.lintegral_addDirac _ x hg_x, Kernel.const_apply, lintegral_map hg_add hN]

/-- **Slivnyak's characterization theorem (kernel form).** On a standard Borel space, a measurable
random measure `N` on a probability space is Poisson with sigma-finite intensity `Λ` if and only if
`N ω` is almost surely integer-valued and `Kernel.const X (P.map N)` is a reduced Palm kernel of `N`
relative to `Λ`. -/
theorem isPoissonRandomMeasure_iff_isReducedPalmKernel_const_map (hN : Measurable N) :
    IsPoissonRandomMeasure P N Λ ↔
      (∀ᵐ ω ∂P, (N ω).IsIntegerValued) ∧
        IsReducedPalmKernel P N Λ (Kernel.const X (P.map N)) :=
  ⟨fun h ↦ ⟨h.ae_isIntegerValued, h.isReducedPalmKernel_const_map⟩,
    fun ⟨hint, hpalm⟩ ↦ isPoissonRandomMeasure_of_isReducedPalmKernel_const_map hN hint hpalm⟩

/-- **Slivnyak's converse theorem (functional integral form).** -/
theorem isPoissonRandomMeasure_of_lintegral_reduced_mecke (hN : Measurable N)
    (hint : ∀ᵐ ω ∂P, (N ω).IsIntegerValued)
    (hred : ∀ g : X × Measure X → ℝ≥0∞, Measurable g →
      ∫⁻ ω, ∫⁻ x, g (x, N ω - Measure.dirac x) ∂N ω ∂P = ∫⁻ x, ∫⁻ ω, g (x, N ω) ∂P ∂Λ) :
    IsPoissonRandomMeasure P N Λ := by
  refine isPoissonRandomMeasure_of_isReducedPalmKernel_const_map hN hint ⟨inferInstance, ?_⟩
  intro g hg
  rw [hred g hg]
  refine lintegral_congr fun x ↦ ?_
  have hg_x : Measurable fun ν : Measure X ↦ g (x, ν) := by fun_prop
  rw [Kernel.const_apply, lintegral_map hg_x hN]

/-- **Slivnyak's characterization theorem (functional integral form).** -/
theorem isPoissonRandomMeasure_iff_lintegral_reduced_mecke (hN : Measurable N) :
    IsPoissonRandomMeasure P N Λ ↔
      (∀ᵐ ω ∂P, (N ω).IsIntegerValued) ∧
        ∀ g : X × Measure X → ℝ≥0∞, Measurable g →
          ∫⁻ ω, ∫⁻ x, g (x, N ω - Measure.dirac x) ∂N ω ∂P = ∫⁻ x, ∫⁻ ω, g (x, N ω) ∂P ∂Λ :=
  ⟨fun h ↦ ⟨h.ae_isIntegerValued, fun _ hg ↦ h.lintegral_reduced_mecke hg⟩,
    fun ⟨hint, hred⟩ ↦ isPoissonRandomMeasure_of_lintegral_reduced_mecke hN hint hred⟩

end Slivnyak

/-! ### Diffuse Lebesgue counterexample and Palm / reduced Palm witnesses on `ℝ` -/

section CounterexampleAndWitnesses

/-- Dirac erasure leaves `(volume : Measure ℝ).restrict (Icc 0 1)` unchanged at every `x : ℝ`. -/
theorem restrict_Icc_volume_sub_dirac (x : ℝ) :
    (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) - Measure.dirac x =
      (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) := by
  apply Measure.sub_dirac_eq_self_of_apply_singleton_eq_zero
  rw [Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null inter_subset_left (measure_singleton x)

/-- On any probability space `(Ω, P)`, `P.map (fun _ ↦ volume.restrict (Icc 0 1)) = δ_{μ₀}`. -/
theorem map_const_restrict_Icc_volume {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    P.map (fun _ : Ω ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) =
      Measure.dirac ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := by
  simp [Measure.map_const]

/-- **Diffuse counterexample to Slivnyak's converse without integer-valuedness (positive half).** -/
theorem isReducedPalmKernel_const_restrict_Icc_volume {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    IsReducedPalmKernel P
      (fun _ : Ω ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
      ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
      (Kernel.const ℝ (P.map fun _ : Ω ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))) := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  refine ⟨inferInstance, fun g hg ↦ ?_⟩
  simp_rw [restrict_Icc_volume_sub_dirac, lintegral_const, measure_univ, mul_one,
    map_const_restrict_Icc_volume P, Kernel.const_apply]
  exact lintegral_congr fun x ↦
    (lintegral_dirac' μ₀ (by fun_prop : Measurable fun ν ↦ g (x, ν))).symm

/-- Lebesgue measure restricted to `[0, 1]` on `ℝ` is not integer-valued (`μ₀([0, 1/2]) = 1/2`). -/
theorem not_isIntegerValued_restrict_Icc_volume :
    ¬ ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).IsIntegerValued := by
  intro hμ
  have hval : ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) (1 / 2)) =
      ENNReal.ofReal (1 / 2) := by
    rw [Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num)), Real.volume_Icc]
    norm_num
  have hne : ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) (1 / 2)) ≠ 0 :=
    hval ▸ (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hlt : ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) (1 / 2)) < 1 :=
    hval ▸ ENNReal.ofReal_lt_one.mpr (by norm_num)
  exact hlt.not_ge (hμ.one_le_apply hne)

/-- **Diffuse counterexample to Slivnyak's converse without integer-valuedness (negative half).** -/
theorem not_isPoissonRandomMeasure_const_restrict_Icc_volume {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Λ : Measure ℝ) :
    ¬ IsPoissonRandomMeasure P
      (fun _ : Ω ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) Λ := by
  intro h
  let := h.isProbabilityMeasure
  have hΛ : Λ = (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) := by
    simpa [Measure.bind_const] using h.bind_eq.symm
  subst hΛ
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Icc])
  exact not_isIntegerValued_restrict_Icc_volume (eventually_const.mp h.ae_isIntegerValued)

private def unitBoxCountProd (p : ℝ × Measure ℝ) : ℝ≥0∞ :=
  (Icc (0 : ℝ) 1).indicator 1 p.1 * p.2 (Icc (0 : ℝ) 1)

private lemma measurable_unitBoxCountProd : Measurable unitBoxCountProd :=
  ((measurable_one.indicator measurableSet_Icc).comp measurable_fst).mul
    ((Measure.measurable_coe measurableSet_Icc).comp measurable_snd)

private lemma lintegral_Icc_poissonLaw_real :
    ∫⁻ μ, μ (Icc (0 : ℝ) 1) ∂(volume : Measure ℝ).poissonLaw = 1 := by
  have hm := (isPoissonRandomMeasure_poissonLaw (volume : Measure ℝ)).lintegral_lintegral_eq
    (measurable_one.indicator (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1)))
  simpa [id, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc] using hm

/-- Positive witness for `IsReducedPalmKernel` and negative witness for `IsPalmKernel` on `ℝ`. -/
theorem isReducedPalmKernel_and_not_isPalmKernel_const_poissonLaw_real :
    IsReducedPalmKernel (volume : Measure ℝ).poissonLaw id (volume : Measure ℝ)
        (Kernel.const ℝ (volume : Measure ℝ).poissonLaw) ∧
      ¬ IsPalmKernel (volume : Measure ℝ).poissonLaw id (volume : Measure ℝ)
          (Kernel.const ℝ (volume : Measure ℝ).poissonLaw) := by
  set P : Measure (Measure ℝ) := (volume : Measure ℝ).poissonLaw
  have hP : IsPoissonRandomMeasure P id (volume : Measure ℝ) :=
    isPoissonRandomMeasure_poissonLaw (volume : Measure ℝ)
  refine ⟨by simpa [Measure.map_id] using hP.isReducedPalmKernel_const_map, fun hpalm ↦ ?_⟩
  let A : Set ℝ := Icc (0 : ℝ) 1
  have hvolA : (volume : Measure ℝ) A = 1 := by simp [A, Real.volume_Icc]
  have heq := hpalm.lintegral_eq measurable_unitBoxCountProd
  have hlhs : (∫⁻ ω, ∫⁻ x, unitBoxCountProd (x, id ω) ∂id ω ∂P) = 2 := by
    have hpt (ω : Measure ℝ) :
        (∫⁻ x, unitBoxCountProd (x, id ω) ∂id ω) = (∫⁻ x, A.indicator 1 x ∂id ω) ^ 2 := by
      dsimp [unitBoxCountProd, A, id]
      rw [lintegral_mul_const _ (measurable_one.indicator measurableSet_Icc),
        lintegral_indicator_one measurableSet_Icc, sq]
    simp_rw [hpt]
    rw [hP.lintegral_sq_lintegral (measurable_one.indicator measurableSet_Icc)]
    have hsqA : (fun x : ℝ ↦ (A.indicator (1 : ℝ → ℝ≥0∞) x) ^ 2) = A.indicator 1 := by
      ext x; by_cases hx : x ∈ A <;> simp [hx]
    rw [hsqA, lintegral_indicator_one measurableSet_Icc, hvolA]; norm_num
  have hrhs :
      (∫⁻ x, ∫⁻ μ, unitBoxCountProd (x, μ) ∂(Kernel.const ℝ P) x ∂(volume : Measure ℝ)) = 1 := by
    have hpt (x : ℝ) : (∫⁻ μ, unitBoxCountProd (x, μ) ∂(Kernel.const ℝ P) x) = A.indicator 1 x := by
      rw [Kernel.const_apply]; dsimp [unitBoxCountProd, A]
      rw [lintegral_const_mul _ (Measure.measurable_coe measurableSet_Icc),
        lintegral_Icc_poissonLaw_real, mul_one]
    simp_rw [hpt]; rw [lintegral_indicator_one measurableSet_Icc, hvolA]
  rw [hlhs, hrhs] at heq
  exact absurd heq (by norm_num)

/-- Positive witness for `IsPalmKernel` and negative witness for `IsReducedPalmKernel` on `ℝ`. -/
theorem isPalmKernel_and_not_isReducedPalmKernel_addDirac_poissonLaw_real :
    IsPalmKernel (volume : Measure ℝ).poissonLaw id (volume : Measure ℝ)
        (Kernel.const ℝ (volume : Measure ℝ).poissonLaw).addDirac ∧
      ¬ IsReducedPalmKernel (volume : Measure ℝ).poissonLaw id (volume : Measure ℝ)
          (Kernel.const ℝ (volume : Measure ℝ).poissonLaw).addDirac := by
  set P : Measure (Measure ℝ) := (volume : Measure ℝ).poissonLaw
  have hP : IsPoissonRandomMeasure P id (volume : Measure ℝ) :=
    isPoissonRandomMeasure_poissonLaw (volume : Measure ℝ)
  let := hP.isProbabilityMeasure
  refine ⟨by simpa [Measure.map_id] using hP.isPalmKernel_addDirac_const_map, fun hred ↦ ?_⟩
  let A : Set ℝ := Icc (0 : ℝ) 1
  have hvolA : (volume : Measure ℝ) A = 1 := by simp [A, Real.volume_Icc]
  have heq := hred.lintegral_eq measurable_unitBoxCountProd
  have hlhs : (∫⁻ ω, ∫⁻ x, unitBoxCountProd (x, id ω - Measure.dirac x) ∂id ω ∂P) = 1 := by
    rw [hP.lintegral_reduced_mecke measurable_unitBoxCountProd]
    have hpt (x : ℝ) : (∫⁻ ν, unitBoxCountProd (x, id ν) ∂P) = A.indicator 1 x := by
      dsimp [unitBoxCountProd, A, id]
      rw [lintegral_const_mul _ (Measure.measurable_coe measurableSet_Icc),
        lintegral_Icc_poissonLaw_real, mul_one]
    simp_rw [hpt]; rw [lintegral_indicator_one measurableSet_Icc, hvolA]
  have hrhs :
      (∫⁻ x, ∫⁻ ν, unitBoxCountProd (x, ν) ∂(Kernel.const ℝ P).addDirac x
        ∂(volume : Measure ℝ)) = 2 := by
    have hpt (x : ℝ) :
        (∫⁻ ν, unitBoxCountProd (x, ν) ∂(Kernel.const ℝ P).addDirac x) =
          A.indicator (fun _ ↦ (2 : ℝ≥0∞)) x := by
      have hg_x : Measurable fun ν : Measure ℝ ↦ unitBoxCountProd (x, ν) :=
        measurable_unitBoxCountProd.comp (measurable_const.prodMk measurable_id)
      rw [Kernel.lintegral_addDirac _ x hg_x, Kernel.const_apply]
      by_cases hx : x ∈ A
      · have hval (ν : Measure ℝ) : unitBoxCountProd (x, ν + Measure.dirac x) = ν A + 1 := by
          simp [unitBoxCountProd, A, hx, Measure.dirac_apply' _ measurableSet_Icc]
        simp_rw [hval]
        rw [lintegral_add_right _ measurable_const, lintegral_Icc_poissonLaw_real,
          lintegral_const, measure_univ, one_mul]
        norm_num [hx]
      · simp [unitBoxCountProd, A, hx]
    simp_rw [hpt]; rw [lintegral_indicator_const measurableSet_Icc, hvolA, mul_one]
  rw [hlhs, hrhs] at heq
  exact absurd heq (by norm_num)

end CounterexampleAndWitnesses

end TauCeti.Probability
