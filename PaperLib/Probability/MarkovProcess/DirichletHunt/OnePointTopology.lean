module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Order.Cadlag
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UrysohnsLemma

/-!
# One-Point Compactification Topology, Compactly Supported Functions, and Laplace Uniqueness

This module develops reusable topological, measure-theoretic, functional-analytic, and
Laplace-transform foundations on locally compact, Hausdorff, second-countable spaces $E$ and
their one-point compactifications $\mathrm{OnePoint}(E)$:

1. **Compact exhaustion and Polish / standard Borel structure on $\mathrm{OnePoint}(E)$**:
   existence of an increasing compact exhaustion $K_n \subseteq \mathrm{int}(K_{n+1})$
   covering $E$, second-countability, metrizability, Polishness, and standard Borel structure of
   $\mathrm{OnePoint}(E)$ (stated as theorems rather than global instances), together with Borel
   measurability and image characterization of the embedding
   $E \hookrightarrow \mathrm{OnePoint}(E)$.
2. **Continuous extension $C_c(E, \mathbb{R}) \to C(\mathrm{OnePoint}(E), \mathbb{R})$**:
   extending compactly supported continuous functions by $0$ at $\infty$, shift-and-truncate
   cutoffs, separability (existence of a countable uniformly dense subset of $C_c(E, \mathbb{R})$),
   density of constants plus extended $C_c(E, \mathbb{R})$ functions in
   $C(\mathrm{OnePoint}(E), \mathbb{R})$, point separation, and monotone approximation of open-set
   indicators.
3. **Laplace-transform uniqueness for bounded right-continuous functions on $[0, \infty)$**:
   extending Lerch's uniqueness theorem from continuous functions to bounded right-continuous
   functions on $\mathbb{R}_{\ge 0}$, both from integer Laplace shifts and from all positive
   exponents.

All results are proved under standard Lean axioms with zero external axioms.

## References

* Chiara Amorino, Arnaud Gloter, *Factorization by extremal privacy mechanisms: new insights
  into efficiency*, arXiv:2507.21769 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped CompactlySupported NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Compact exhaustion and Polish / standard Borel structure on `OnePoint E` -/

section OnePointStructure

variable {E : Type u} [TopologicalSpace E]

/-- Every locally compact, Hausdorff, second-countable space admits an increasing compact
exhaustion $K : \mathbb{N} \to \mathcal{P}(E)$ with $K_n \subseteq \mathrm{int}(K_{n+1})$ and
$\bigcup_n K_n = E$. -/
theorem exists_compact_exhaustion
    [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] :
    ∃ K : ℕ → Set E,
      (∀ n, IsCompact (K n)) ∧
      (∀ n, K n ⊆ interior (K (n + 1))) ∧
      (⋃ n, K n) = Set.univ := by
  by_cases hE : Nonempty E
  · obtain ⟨b, hb_count, _, hb_basis⟩ := TopologicalSpace.exists_countable_basis E
    let b' : Set (Set E) := {U ∈ b | IsCompact (closure U)}
    have hb'_count : b'.Countable := hb_count.mono fun _ h ↦ h.1
    have hb'_cover : ∀ x : E, ∃ U ∈ b', x ∈ U := by
      intro x
      obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds x
      obtain ⟨U, hUb, hxU, hUC⟩ := hb_basis.mem_nhds_iff.mp hC_nhds
      refine ⟨U, ⟨hUb, ?_⟩, hxU⟩
      exact hC_comp.of_isClosed_subset isClosed_closure
        (closure_minimal hUC hC_comp.isClosed)
    have hb'_ne : b'.Nonempty := by
      obtain ⟨x⟩ := hE
      obtain ⟨U, hU, _⟩ := hb'_cover x
      exact ⟨U, hU⟩
    obtain ⟨U, hU_range⟩ := hb'_count.exists_eq_range hb'_ne
    have hU_mem : ∀ n, U n ∈ b' := fun n ↦ hU_range ▸ mem_range_self n
    have hU_open : ∀ n, IsOpen (U n) := fun n ↦ hb_basis.isOpen (hU_mem n).1
    have hU_comp : ∀ n, IsCompact (closure (U n)) := fun n ↦ (hU_mem n).2
    have hU_union : (⋃ n, U n) = Set.univ := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨V, hV, hxV⟩ := hb'_cover x
      rw [hU_range] at hV
      obtain ⟨n, rfl⟩ := hV
      exact ⟨n, hxV⟩
    have hstep : ∀ (C : Set E), IsCompact C →
        ∃ m : ℕ, C ⊆ ⋃ i ∈ Finset.range m, U i := by
      intro C hC
      have hcov : C ⊆ ⋃ n, U n := by rw [hU_union]; exact subset_univ C
      obtain ⟨s, hs⟩ := hC.elim_finite_subcover U hU_open hcov
      obtain ⟨m, hm⟩ := s.exists_nat_subset_range
      refine ⟨m, hs.trans ?_⟩
      intro x hx
      simp only [mem_iUnion] at hx ⊢
      obtain ⟨i, hi, hxi⟩ := hx
      exact ⟨i, hm hi, hxi⟩
    let nextCompact : ℕ → {C : Set E // IsCompact C} → {C : Set E // IsCompact C} :=
      fun n prev ↦
        let target : Set E := prev.val ∪ closure (U n)
        have htarget : IsCompact target := prev.property.union (hU_comp n)
        let m : ℕ := Classical.choose (hstep target htarget)
        ⟨⋃ i ∈ Finset.range m, closure (U i),
          (Finset.range m).isCompact_biUnion fun i _ ↦ hU_comp i⟩
    let Kpair : ℕ → {C : Set E // IsCompact C} :=
      Nat.rec ⟨closure (U 0), hU_comp 0⟩ nextCompact
    refine ⟨fun n ↦ (Kpair n).val, fun n ↦ (Kpair n).property, ?_, ?_⟩
    · intro n
      let target : Set E := (Kpair n).val ∪ closure (U n)
      have htarget : IsCompact target := (Kpair n).property.union (hU_comp n)
      let m : ℕ := Classical.choose (hstep target htarget)
      have hm : target ⊆ ⋃ i ∈ Finset.range m, U i :=
        Classical.choose_spec (hstep target htarget)
      have hopen : IsOpen (⋃ i ∈ Finset.range m, U i) :=
        isOpen_biUnion fun i _ ↦ hU_open i
      have hsub : (⋃ i ∈ Finset.range m, U i) ⊆ (Kpair (n + 1)).val := by
        intro x hx
        change x ∈ ⋃ i ∈ Finset.range m, closure (U i)
        simp only [mem_iUnion] at hx ⊢
        obtain ⟨i, hi, hxi⟩ := hx
        exact ⟨i, hi, subset_closure hxi⟩
      exact subset_union_left.trans (hm.trans (interior_maximal hsub hopen))
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      have hx : x ∈ ⋃ n, U n := by rw [hU_union]; trivial
      obtain ⟨n, hxn⟩ := mem_iUnion.mp hx
      let target : Set E := (Kpair n).val ∪ closure (U n)
      have htarget : IsCompact target := (Kpair n).property.union (hU_comp n)
      let m : ℕ := Classical.choose (hstep target htarget)
      have hm : target ⊆ ⋃ i ∈ Finset.range m, U i :=
        Classical.choose_spec (hstep target htarget)
      have hx' : x ∈ ⋃ i ∈ Finset.range m, U i := hm (Or.inr (subset_closure hxn))
      refine ⟨n + 1, ?_⟩
      change x ∈ ⋃ i ∈ Finset.range m, closure (U i)
      simp only [mem_iUnion] at hx' ⊢
      obtain ⟨i, hi, hxi⟩ := hx'
      exact ⟨i, hi, subset_closure hxi⟩
  · refine ⟨fun _ ↦ ∅, fun _ ↦ isCompact_empty, fun _ ↦ empty_subset _, ?_⟩
    ext x
    exact (hE ⟨x⟩).elim

/-- The one-point compactification of a locally compact, Hausdorff, second-countable space is
second-countable. -/
theorem onePoint_secondCountableTopology
    [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] :
    SecondCountableTopology (OnePoint E) := by
  obtain ⟨b, hb_count, _, hb_basis⟩ := TopologicalSpace.exists_countable_basis E
  obtain ⟨K, hK_comp, hK_int, hK_univ⟩ := exists_compact_exhaustion (E := E)
  let B₁ : Set (Set (OnePoint E)) := (fun U : Set E ↦ OnePoint.some '' U) '' b
  let B₂ : Set (Set (OnePoint E)) := range fun n : ℕ ↦ (OnePoint.some '' K n)ᶜ
  let B : Set (Set (OnePoint E)) := B₁ ∪ B₂
  have hB_count : B.Countable := (hb_count.image _).union (countable_range _)
  have hB_open : ∀ s ∈ B, IsOpen s := by
    rintro s (⟨U, hUb, rfl⟩ | ⟨n, rfl⟩)
    · exact OnePoint.isOpen_image_coe.mpr (hb_basis.isOpen hUb)
    · exact OnePoint.isOpen_compl_image_coe.mpr ⟨(hK_comp n).isClosed, hK_comp n⟩
  have hB_basis : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds hB_open ?_
    intro x W hxW hW
    cases x with
    | infty =>
      have hcomp : IsCompact ((OnePoint.some ⁻¹' W)ᶜ : Set E) :=
        (OnePoint.isOpen_iff_of_mem hxW).mp hW |>.2
      have hcov : ((OnePoint.some ⁻¹' W)ᶜ : Set E) ⊆ ⋃ n, interior (K (n + 1)) := by
        intro a _
        have ha : a ∈ ⋃ n, K n := by rw [hK_univ]; trivial
        obtain ⟨n, han⟩ := mem_iUnion.mp ha
        exact mem_iUnion.mpr ⟨n, hK_int n han⟩
      obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover (fun n ↦ interior (K (n + 1)))
        (fun _ ↦ isOpen_interior) hcov
      have hmono : Monotone K :=
        monotone_nat_of_le_succ fun n ↦ (hK_int n).trans interior_subset
      let N : ℕ := s.sup id + 1
      have hC_sub : ((OnePoint.some ⁻¹' W)ᶜ : Set E) ⊆ K N := by
        intro a ha
        obtain ⟨n, hn, han⟩ := mem_iUnion₂.mp (hs ha)
        have hle : n + 1 ≤ N := Nat.succ_le_succ (Finset.le_sup (f := id) hn)
        exact hmono hle (interior_subset han)
      refine ⟨(OnePoint.some '' K N)ᶜ, Or.inr ⟨N, rfl⟩, ?_, ?_⟩
      · exact OnePoint.infty_notMem_image_coe
      · intro y hy
        cases y with
        | infty => exact hxW
        | coe a =>
          by_contra haW
          have haK : a ∈ K N := hC_sub haW
          exact hy ⟨a, haK, rfl⟩
    | coe a =>
      have hpre_open : IsOpen (OnePoint.some ⁻¹' W) := hW.preimage OnePoint.continuous_coe
      obtain ⟨U, hUb, haU, hUW⟩ :=
        hb_basis.isOpen_iff.mp hpre_open a hxW
      refine ⟨OnePoint.some '' U, Or.inl ⟨U, hUb, rfl⟩, ⟨a, haU, rfl⟩, ?_⟩
      rintro _ ⟨b, hbU, rfl⟩
      exact hUW hbU
  exact hB_basis.secondCountableTopology hB_count

/-- The one-point compactification of a locally compact, Hausdorff, second-countable space is
metrizable. -/
theorem onePoint_metrizableSpace
    [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] :
    MetrizableSpace (OnePoint E) := by
  have : SecondCountableTopology (OnePoint E) := onePoint_secondCountableTopology
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable (OnePoint E)

/-- The one-point compactification of a locally compact, Hausdorff, second-countable space is
Polish. -/
theorem onePoint_polishSpace
    [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] :
    PolishSpace (OnePoint E) := by
  have : SecondCountableTopology (OnePoint E) := onePoint_secondCountableTopology
  have : MetrizableSpace (OnePoint E) := onePoint_metrizableSpace
  let _ : MetricSpace (OnePoint E) := TopologicalSpace.metrizableSpaceMetric (OnePoint E)
  have : CompleteSpace (OnePoint E) :=
    completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  have : IsCompletelyMetrizableSpace (OnePoint E) := inferInstance
  exact ⟨⟩

/-- The Borel $\sigma$-algebra on the one-point compactification of a locally compact, Hausdorff,
second-countable space is a standard Borel space. -/
theorem onePoint_standardBorelSpace
    [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] :
    @StandardBorelSpace (OnePoint E) (borel (OnePoint E)) := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  exact ⟨inferInstance, ⟨rfl⟩, onePoint_polishSpace⟩

/-- The canonical inclusion `OnePoint.some : E → OnePoint E` is Borel measurable. -/
theorem measurable_onePoint_some [MeasurableSpace E] [BorelSpace E] :
    @Measurable E (OnePoint E) _ (borel (OnePoint E)) OnePoint.some := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have : BorelSpace (OnePoint E) := ⟨rfl⟩
  exact OnePoint.continuous_coe.measurable

/-- A subset of $E$ is Borel measurable if and only if its image under `OnePoint.some` is Borel
measurable in `OnePoint E`. -/
theorem measurableSet_onePoint_some_image_iff [MeasurableSpace E] [hB : BorelSpace E] {s : Set E} :
    MeasurableSet[borel (OnePoint E)] (OnePoint.some '' s) ↔ MeasurableSet s := by
  constructor
  · intro hs
    have hpre : OnePoint.some ⁻¹' (OnePoint.some '' s) = s :=
      Set.preimage_image_eq s OnePoint.coe_injective
    rw [← hpre]
    exact measurable_onePoint_some hs
  · intro hs
    have hs_borel : MeasurableSet[borel E] s := by
      rwa [← hB.measurable_eq]
    let m : MeasurableSpace E :=
      { MeasurableSet' := fun t ↦ MeasurableSet[borel (OnePoint E)] (OnePoint.some '' t)
        measurableSet_empty := by
          rw [Set.image_empty]
          exact @MeasurableSet.empty _ (borel (OnePoint E))
        measurableSet_compl := fun t ht ↦ by
          have heq : OnePoint.some '' tᶜ =
              (range (OnePoint.some : E → OnePoint E)) \ (OnePoint.some '' t) := by
            ext y
            cases y with
            | infty =>
              simp
            | coe a =>
              simp [OnePoint.coe_injective.eq_iff]
          rw [heq]
          have hrange : MeasurableSet[borel (OnePoint E)]
              (range (OnePoint.some : E → OnePoint E)) :=
            MeasurableSpace.measurableSet_generateFrom OnePoint.isOpen_range_coe
          exact @MeasurableSet.diff _ (borel (OnePoint E)) _ _ hrange ht
        measurableSet_iUnion := fun f hf ↦ by
          rw [Set.image_iUnion]
          exact @MeasurableSet.iUnion _ _ (borel (OnePoint E)) _ _ hf }
    have hle : borel E ≤ m := by
      refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
      exact MeasurableSpace.measurableSet_generateFrom (OnePoint.isOpen_image_coe.mpr hU)
    exact hle s hs_borel

/-- The complement in `OnePoint E` of the embedded image of an open subset of $E$ is compact. -/
theorem isCompact_onePoint_compl_image_open {U : Set E} (hU : IsOpen U) :
    IsCompact ((OnePoint.some '' U)ᶜ : Set (OnePoint E)) :=
  (OnePoint.isOpen_image_coe.mpr hU).isClosed_compl.isCompact

end OnePointStructure

/-! ### Section 2: Extension of `C_c(E, ℝ)` to `C(OnePoint E, ℝ)` and approximation -/

section CompactlySupportedExtension

variable {E : Type u} [TopologicalSpace E]

/-- Extends a compactly supported continuous function $f \in C_c(E, \mathbb{R})$ to a continuous
function on `OnePoint E` by setting its value to $0$ at `OnePoint.infty`. -/
def onePointExtendCc (f : C_c(E, ℝ)) : C(OnePoint E, ℝ) :=
  OnePoint.continuousMapMk f.toContinuousMap 0 <| by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [f.hasCompactSupport.compl_mem_coclosedCompact_of_isClosed
      (isClosed_tsupport f)] with x hx
    exact (image_eq_zero_of_notMem_tsupport hx).symm

/-- Function-level unfolding of `onePointExtendCc`. -/
theorem onePointExtendCc_def (f : C_c(E, ℝ)) :
    (onePointExtendCc f : OnePoint E → ℝ) = fun x ↦ Option.elim x 0 f := by
  ext x
  cases x <;> rfl

/-- Pointwise evaluation of `onePointExtendCc` via `Option.elim`. -/
theorem onePointExtendCc_eq_option_elim (f : C_c(E, ℝ)) (x : OnePoint E) :
    onePointExtendCc f x = Option.elim x 0 f := by
  cases x <;> rfl

/-- Value of `onePointExtendCc f` at a finite point `OnePoint.some x`. -/
@[simp]
theorem onePointExtendCc_some (f : C_c(E, ℝ)) (x : E) :
    onePointExtendCc f (OnePoint.some x) = f x := by
  rfl

/-- Value of `onePointExtendCc f` at infinity. -/
@[simp]
theorem onePointExtendCc_infty (f : C_c(E, ℝ)) :
    onePointExtendCc f OnePoint.infty = 0 := by
  rfl

/-- `onePointExtendCc` sends `0` to `0`. -/
theorem onePointExtendCc_zero :
    onePointExtendCc (0 : C_c(E, ℝ)) = 0 := by
  ext x
  cases x <;> simp

/-- `onePointExtendCc` preserves addition. -/
theorem onePointExtendCc_add (f g : C_c(E, ℝ)) :
    onePointExtendCc (f + g) = onePointExtendCc f + onePointExtendCc g := by
  ext x
  cases x <;> simp

/-- `onePointExtendCc` preserves subtraction. -/
theorem onePointExtendCc_sub (f g : C_c(E, ℝ)) :
    onePointExtendCc (f - g) = onePointExtendCc f - onePointExtendCc g := by
  ext x
  cases x <;> simp

/-- `onePointExtendCc` preserves negation. -/
theorem onePointExtendCc_neg (f : C_c(E, ℝ)) :
    onePointExtendCc (-f) = -onePointExtendCc f := by
  ext x
  cases x <;> simp

/-- `onePointExtendCc` preserves scalar multiplication. -/
theorem onePointExtendCc_smul (c : ℝ) (f : C_c(E, ℝ)) :
    onePointExtendCc (c • f) = c • onePointExtendCc f := by
  ext x
  cases x <;> simp

/-- `onePointExtendCc` preserves multiplication. -/
theorem onePointExtendCc_mul (f g : C_c(E, ℝ)) :
    onePointExtendCc (f * g) = onePointExtendCc f * onePointExtendCc g := by
  ext x
  cases x <;> simp

/-- `onePointExtendCc` preserves pointwise supremum. -/
theorem onePointExtendCc_sup (f g : C_c(E, ℝ)) :
    onePointExtendCc (f ⊔ g) = onePointExtendCc f ⊔ onePointExtendCc g := by
  ext x
  cases x <;> simp

/-- `onePointExtendCc` preserves pointwise infimum. -/
theorem onePointExtendCc_inf (f g : C_c(E, ℝ)) :
    onePointExtendCc (f ⊓ g) = onePointExtendCc f ⊓ onePointExtendCc g := by
  ext x
  cases x <;> simp

/-- Positive-part downward shift $x \mapsto \max(f(x) - c, 0)$ of a compactly supported continuous
function $f$ by a strictly positive threshold $c > 0$. -/
def compactlySupportedShiftPos (f : C_c(E, ℝ)) (c : ℝ) (hc : 0 < c) : C_c(E, ℝ) :=
  ⟨⟨fun x ↦ max (f x - c) 0, (f.continuous.sub continuous_const).max continuous_const⟩, by
    refine f.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal ?_ (isClosed_tsupport f)
    intro x hx
    by_contra hnot
    have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hnot
    apply hx
    change max (f x - c) 0 = 0
    rw [hfx, zero_sub]
    exact max_eq_right (by linarith)⟩

/-- Function-level unfolding of `compactlySupportedShiftPos`. -/
theorem compactlySupportedShiftPos_def (f : C_c(E, ℝ)) (c : ℝ) (hc : 0 < c) :
    (compactlySupportedShiftPos f c hc : E → ℝ) = fun x ↦ max (f x - c) 0 := by
  rfl

/-- Pointwise evaluation of `compactlySupportedShiftPos`. -/
@[simp]
theorem compactlySupportedShiftPos_apply (f : C_c(E, ℝ)) (c : ℝ) (hc : 0 < c) (x : E) :
    compactlySupportedShiftPos f c hc x = max (f x - c) 0 := by
  rfl

/-- The topological support of `compactlySupportedShiftPos f c hc` is contained in `tsupport f`. -/
theorem tsupport_compactlySupportedShiftPos_subset (f : C_c(E, ℝ)) (c : ℝ) (hc : 0 < c) :
    tsupport (compactlySupportedShiftPos f c hc) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro x hx
  by_contra hnot
  have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hnot
  apply hx
  rw [compactlySupportedShiftPos_apply, hfx, zero_sub]
  exact max_eq_right (by linarith)

/-- Clamping of a compactly supported continuous function to $[0, 1]$ via
$x \mapsto \min(\max(f(x), 0), 1)$. -/
def compactlySupportedMinOne (f : C_c(E, ℝ)) : C_c(E, ℝ) :=
  ⟨⟨fun x ↦ min (max (f x) 0) 1,
      (f.continuous.max continuous_const).min continuous_const⟩, by
    refine f.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal ?_ (isClosed_tsupport f)
    intro x hx
    by_contra hnot
    have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hnot
    apply hx
    change min (max (f x) 0) 1 = 0
    simp [hfx]⟩

/-- Function-level unfolding of `compactlySupportedMinOne`. -/
theorem compactlySupportedMinOne_def (f : C_c(E, ℝ)) :
    (compactlySupportedMinOne f : E → ℝ) = fun x ↦ min (max (f x) 0) 1 := by
  rfl

/-- Pointwise evaluation of `compactlySupportedMinOne`. -/
@[simp]
theorem compactlySupportedMinOne_apply (f : C_c(E, ℝ)) (x : E) :
    compactlySupportedMinOne f x = min (max (f x) 0) 1 := by
  rfl

private theorem onePointExtendCc_injective :
    Function.Injective (onePointExtendCc (E := E)) := by
  intro f g h
  ext x
  have hx := DFunLike.congr_fun h (OnePoint.some x)
  simpa using hx

/-- On a locally compact, Hausdorff, second-countable space $E$, there exists a countable subset
of $C_c(E, \mathbb{R})$ that is uniformly dense in $C_c(E, \mathbb{R})$. -/
theorem exists_countable_uniformlyDense_cc
    [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] :
    ∃ D : Set C_c(E, ℝ),
      D.Countable ∧
      ∀ (f : C_c(E, ℝ)) {ε : ℝ}, 0 < ε → ∃ g ∈ D, ∀ x : E, |g x - f x| < ε := by
  have : SecondCountableTopology (OnePoint E) := onePoint_secondCountableTopology
  have : SecondCountableTopology C(OnePoint E, ℝ) := inferInstance
  let R : Set C(OnePoint E, ℝ) := range (onePointExtendCc (E := E))
  have : SeparableSpace R := inferInstance
  obtain ⟨S₀, hS₀_count, hS₀_dense⟩ := TopologicalSpace.exists_countable_dense R
  let S : Set C(OnePoint E, ℝ) := Subtype.val '' S₀
  have hS_count : S.Countable := hS₀_count.image _
  let D : Set C_c(E, ℝ) := onePointExtendCc ⁻¹' S
  refine ⟨D, hS_count.preimage onePointExtendCc_injective, ?_⟩
  intro f ε hε
  let F : R := ⟨onePointExtendCc f, mem_range_self f⟩
  have hopen : IsOpen {G : R | dist G.val (onePointExtendCc f) < ε} :=
    (Metric.isOpen_ball (x := onePointExtendCc f) (ε := ε)).preimage continuous_subtypeVal
  have hmem : F ∈ {G : R | dist G.val (onePointExtendCc f) < ε} := by
    change dist (onePointExtendCc f) (onePointExtendCc f) < ε
    simpa using hε
  obtain ⟨G, hG_ball, hG_S₀⟩ :=
    (Dense.inter_open_nonempty hS₀_dense _ hopen ⟨F, hmem⟩)
  obtain ⟨g, hg⟩ := G.property
  refine ⟨g, ?_, ?_⟩
  · change onePointExtendCc g ∈ S
    rw [hg]
    exact ⟨G, hG_S₀, rfl⟩
  · intro x
    have hdist : dist (onePointExtendCc g) (onePointExtendCc f) < ε := by
      simpa [hg] using hG_ball
    have hpt := (ContinuousMap.dist_lt_iff hε).mp hdist (OnePoint.some x)
    simpa [Real.dist_eq] using hpt

/-- If $S \subseteq C_c(E, \mathbb{R})$ is uniformly dense in $C_c(E, \mathbb{R})$, then constants
plus extended elements of $S$ are uniformly dense in $C(\mathrm{OnePoint}(E), \mathbb{R})$. -/
theorem dense_const_add_onePointExtendCc_of_uniformlyDense
    [LocallyCompactSpace E] [T2Space E]
    {S : Set C_c(E, ℝ)}
    (hS : ∀ (f : C_c(E, ℝ)) {ε : ℝ}, 0 < ε → ∃ g ∈ S, ∀ x : E, |g x - f x| < ε)
    (F : C(OnePoint E, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℝ) (g : C_c(E, ℝ)),
      g ∈ S ∧ ∀ y : OnePoint E, |c + onePointExtendCc g y - F y| < ε := by
  let c : ℝ := F OnePoint.infty
  let G : C(OnePoint E, ℝ) := F - ContinuousMap.const (OnePoint E) c
  have hG_infty : G OnePoint.infty = 0 := by simp [G, c]
  let U : Set (OnePoint E) := {y : OnePoint E | |G y| < ε / 2}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_abs.comp G.continuous) continuous_const
  have hU_mem : OnePoint.infty ∈ U := by
    simp [U, hG_infty, half_pos hε]
  have hK_comp : IsCompact ((OnePoint.some ⁻¹' U)ᶜ : Set E) :=
    (OnePoint.isOpen_iff_of_mem hU_mem).mp hU_open |>.2
  obtain ⟨χ, hχ_one, hχ_comp, _, hχ_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK_comp isOpen_univ (subset_univ _)
  let f : C_c(E, ℝ) :=
    ⟨⟨fun x ↦ χ x * G (OnePoint.some x),
        χ.continuous.mul (G.continuous.comp OnePoint.continuous_coe)⟩, by
      refine hχ_comp.of_isClosed_subset (isClosed_tsupport _) ?_
      refine closure_minimal ?_ (isClosed_tsupport χ)
      intro x hx
      by_contra hnot
      have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      apply hx
      change χ x * G (OnePoint.some x) = 0
      simp [hχx]⟩
  obtain ⟨g, hgS, hgf⟩ := hS f (half_pos hε)
  refine ⟨c, g, hgS, ?_⟩
  intro y
  have hdiff : c + onePointExtendCc g y - F y = onePointExtendCc g y - G y := by
    simp [G]
    ring
  rw [hdiff]
  cases y with
  | infty =>
    simp [hG_infty, hε]
  | coe x =>
    have hfG : |f x - G (OnePoint.some x)| < ε / 2 := by
      by_cases hx : x ∈ (OnePoint.some ⁻¹' U)ᶜ
      · have hχ1 : χ x = 1 := hχ_one hx
        have hfx : f x = G (OnePoint.some x) := by
          change χ x * G (OnePoint.some x) = G (OnePoint.some x)
          rw [hχ1, one_mul]
        rw [hfx, sub_self, abs_zero]
        exact half_pos hε
      · have hxU : |G (OnePoint.some x)| < ε / 2 := by
          simpa [U] using hx
        have hχ0 : 0 ≤ χ x := (hχ_Icc x).1
        have hχ1 : χ x ≤ 1 := (hχ_Icc x).2
        have hfx : f x - G (OnePoint.some x) = (χ x - 1) * G (OnePoint.some x) := by
          change χ x * G (OnePoint.some x) - G (OnePoint.some x) =
            (χ x - 1) * G (OnePoint.some x)
          ring
        rw [hfx, abs_mul, abs_of_nonpos (by linarith)]
        have hsub : -(χ x - 1) = 1 - χ x := by ring
        rw [hsub]
        calc (1 - χ x) * |G (OnePoint.some x)|
          _ ≤ 1 * |G (OnePoint.some x)| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ = |G (OnePoint.some x)| := one_mul _
          _ < ε / 2 := hxU
    calc |onePointExtendCc g (OnePoint.some x) - G (OnePoint.some x)|
      _ = |(g x - f x) + (f x - G (OnePoint.some x))| := by
        rw [onePointExtendCc_some]; ring_nf
      _ ≤ |g x - f x| + |f x - G (OnePoint.some x)| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hgf x) hfG
      _ = ε := add_halves ε

/-- A uniformly dense subset of $C_c(E, \mathbb{R})$ separates points of `OnePoint E` via
`onePointExtendCc`. -/
theorem eq_of_forall_onePointExtendCc_eq
    [LocallyCompactSpace E] [T2Space E]
    {S : Set C_c(E, ℝ)}
    (hS : ∀ (f : C_c(E, ℝ)) {ε : ℝ}, 0 < ε → ∃ g ∈ S, ∀ x : E, |g x - f x| < ε)
    {x y : OnePoint E}
    (h : ∀ g ∈ S, onePointExtendCc g x = onePointExtendCc g y) :
    x = y := by
  by_contra hne
  obtain ⟨F, hFx, hFy, _⟩ :=
    exists_continuous_zero_one_of_isClosed (X := OnePoint E)
      isClosed_singleton isClosed_singleton (disjoint_singleton.mpr hne)
  obtain ⟨c, g, hgS, happrox⟩ :=
    dense_const_add_onePointExtendCc_of_uniformlyDense hS F (by norm_num : (0 : ℝ) < 1 / 2)
  have h1 : |c + onePointExtendCc g x - F x| < 1 / 2 := happrox x
  have h2 : |c + onePointExtendCc g y - F y| < 1 / 2 := happrox y
  have hFx0 : F x = 0 := hFx rfl
  have hFy1 : F y = 1 := hFy rfl
  rw [hFx0, sub_zero] at h1
  rw [hFy1, ← h g hgS] at h2
  have htri : |(c + onePointExtendCc g x) - (c + onePointExtendCc g x - 1)| ≤
      |c + onePointExtendCc g x| + |c + onePointExtendCc g x - 1| := abs_sub _ _
  have h1eq : (c + onePointExtendCc g x) - (c + onePointExtendCc g x - 1) = 1 := by ring
  rw [h1eq, abs_one] at htri
  linarith

/-- Given a uniformly dense family $S \subseteq C_c(E, \mathbb{R})$ closed under positive rational
downward shifts, binary suprema, $[0, 1]$-clamping, and containing $0$, every open set
$W \subseteq E$ has its indicator approximated monotonically from below by a sequence in $S$. -/
theorem exists_monotone_tendsto_indicator_open
    [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
    {S : Set C_c(E, ℝ)}
    (hS_dense : ∀ (f : C_c(E, ℝ)) {ε : ℝ}, 0 < ε → ∃ g ∈ S, ∀ x : E, |g x - f x| < ε)
    (hS_cut : ∀ g ∈ S, ∀ (c : ℚ) (hc : 0 < c),
      compactlySupportedShiftPos g (c : ℝ) (Rat.cast_pos.mpr hc) ∈ S)
    (hS_sup : ∀ g₁ ∈ S, ∀ g₂ ∈ S, g₁ ⊔ g₂ ∈ S)
    (hS_min1 : ∀ g ∈ S, compactlySupportedMinOne g ∈ S)
    (hS_zero : (0 : C_c(E, ℝ)) ∈ S)
    {W : Set E} (hW : IsOpen W) :
    ∃ φ : ℕ → C_c(E, ℝ),
      (∀ n, φ n ∈ S) ∧
      Monotone φ ∧
      (∀ n x, 0 ≤ φ n x ∧ φ n x ≤ W.indicator (fun _ ↦ (1 : ℝ)) x) ∧
      ∀ x : E, Tendsto (fun n ↦ φ n x) atTop (𝓝 (W.indicator (fun _ ↦ (1 : ℝ)) x)) := by
  by_cases hW_ne : W.Nonempty
  · obtain ⟨b, hb_count, _, hb_basis⟩ := TopologicalSpace.exists_countable_basis E
    let bW : Set (Set E) := {U ∈ b | IsCompact (closure U) ∧ closure U ⊆ W}
    have hbW_count : bW.Countable := hb_count.mono fun _ h ↦ h.1
    have hbW_cover : ∀ x ∈ W, ∃ U ∈ bW, x ∈ U := by
      intro x hxW
      obtain ⟨C, hC_comp, hx_int, hC_sub⟩ := exists_compact_subset hW hxW
      have hC_nhds : C ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx_int
      obtain ⟨U, hUb, hxU, hUC⟩ := hb_basis.mem_nhds_iff.mp hC_nhds
      have hcl_sub_C : closure U ⊆ C := closure_minimal hUC hC_comp.isClosed
      refine ⟨U, ⟨hUb, hC_comp.of_isClosed_subset isClosed_closure hcl_sub_C,
        hcl_sub_C.trans hC_sub⟩, hxU⟩
    have hbW_ne : bW.Nonempty := by
      obtain ⟨x, hxW⟩ := hW_ne
      obtain ⟨U, hU, _⟩ := hbW_cover x hxW
      exact ⟨U, hU⟩
    obtain ⟨U, hU_range⟩ := hbW_count.exists_eq_range hbW_ne
    have hU_mem : ∀ k, U k ∈ bW := fun k ↦ hU_range ▸ mem_range_self k
    have hstep : ∀ k : ℕ, ∃ ψ ∈ S,
        (∀ x, 0 ≤ ψ x ∧ ψ x ≤ W.indicator (fun _ ↦ (1 : ℝ)) x) ∧
        (∀ x ∈ closure (U k), ψ x = 1) := by
      intro k
      obtain ⟨f₀, hf₀_one, hf₀_comp, hf₀_sub, _⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen (hU_mem k).2.1 hW (hU_mem k).2.2
      let f : C_c(E, ℝ) := (2 : ℝ) • ⟨f₀, hf₀_comp⟩
      obtain ⟨g, hgS, hgf⟩ := hS_dense f (by norm_num : (0 : ℝ) < 1 / 2)
      let c : ℚ := 1 / 2
      have hc : (0 : ℚ) < c := by norm_num [c]
      let h₁ : C_c(E, ℝ) := compactlySupportedShiftPos g (c : ℝ) (Rat.cast_pos.mpr hc)
      have hh₁S : h₁ ∈ S := hS_cut g hgS c hc
      let ψ : C_c(E, ℝ) := compactlySupportedMinOne h₁
      have hψS : ψ ∈ S := hS_min1 h₁ hh₁S
      have hc_val : (c : ℝ) = 1 / 2 := by norm_num [c]
      refine ⟨ψ, hψS, ?_, ?_⟩
      · intro x
        have hψ_nonneg : 0 ≤ ψ x := by
          simp [ψ, h₁]
        refine ⟨hψ_nonneg, ?_⟩
        by_cases hxW : x ∈ W
        · simp [hxW, ψ, h₁]
        · have hf0 : f₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hx ↦ hxW (hf₀_sub hx)
          have hfx : f x = 0 := by
            change (2 : ℝ) * f₀ x = 0
            rw [hf0, mul_zero]
          have hgx : g x < 1 / 2 := by
            have := hgf x
            rw [hfx, sub_zero] at this
            exact (abs_lt.mp this).2
          have hh1x : h₁ x = 0 := by
            rw [compactlySupportedShiftPos_apply, hc_val]
            exact max_eq_right (by linarith)
          simp [hxW, ψ, hh1x]
      · intro x hxU
        have hf0 : f₀ x = 1 := hf₀_one hxU
        have hfx : f x = 2 := by
          change (2 : ℝ) * f₀ x = 2
          rw [hf0, mul_one]
        have hgx : 3 / 2 < g x := by
          have := hgf x
          rw [hfx] at this
          linarith [(abs_lt.mp this).1]
        have hh1x : 1 < h₁ x := by
          rw [compactlySupportedShiftPos_apply, hc_val]
          exact lt_max_of_lt_left (by linarith)
        rw [compactlySupportedMinOne_apply, max_eq_left (by linarith), min_eq_right (by linarith)]
    choose ψ hψS hψ_bnd hψ_one using hstep
    let φ : ℕ → C_c(E, ℝ) := Nat.rec 0 fun n prev ↦ prev ⊔ ψ n
    refine ⟨φ, ?_, ?_, ?_, ?_⟩
    · intro n
      induction n with
      | zero => exact hS_zero
      | succ n ih => exact hS_sup _ ih _ (hψS n)
    · exact monotone_nat_of_le_succ fun n ↦ le_sup_left
    · intro n x
      induction n with
      | zero =>
        refine ⟨le_rfl, ?_⟩
        by_cases hxW : x ∈ W <;> simp [φ, hxW]
      | succ n ih =>
        refine ⟨le_trans ih.1 le_sup_left, ?_⟩
        exact sup_le ih.2 (hψ_bnd n x).2
    · intro x
      by_cases hxW : x ∈ W
      · obtain ⟨V, hVbW, hxV⟩ := hbW_cover x hxW
        rw [hU_range] at hVbW
        obtain ⟨k, rfl⟩ := hVbW
        have hmono : Monotone φ := monotone_nat_of_le_succ fun n ↦ le_sup_left
        have hbound : ∀ n, φ n x ≤ 1 := by
          intro n
          induction n with
          | zero => simp [φ]
          | succ n ih =>
            have h1 : ψ n x ≤ 1 := by
              simpa [hxW] using (hψ_bnd n x).2
            exact sup_le ih h1
        have hev : ∀ n ≥ k + 1, φ n x = 1 := by
          intro n hn
          have hge : 1 ≤ φ n x := by
            calc (1 : ℝ) = ψ k x := (hψ_one k x (subset_closure hxV)).symm
              _ ≤ φ (k + 1) x := le_sup_right
              _ ≤ φ n x := hmono hn x
          exact le_antisymm (hbound n) hge
        rw [indicator_of_mem hxW]
        exact tendsto_atTop_of_eventually_const hev
      · have hev : ∀ n, φ n x = 0 := by
          intro n
          induction n with
          | zero => simp [φ]
          | succ n ih =>
            have h0 : ψ n x = 0 := by
              have hb := hψ_bnd n x
              rw [indicator_of_notMem hxW] at hb
              exact le_antisymm hb.2 hb.1
            change φ n x ⊔ ψ n x = 0
            simp [ih, h0]
        rw [indicator_of_notMem hxW]
        exact tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ hev n
  · have hW_empty : W = ∅ := Set.not_nonempty_iff_eq_empty.mp hW_ne
    refine ⟨fun _ ↦ 0, fun _ ↦ hS_zero, monotone_const, ?_, ?_⟩
    · intro n x
      simp [hW_empty]
    · intro x
      simp [hW_empty]

end CompactlySupportedExtension

/-! ### Section 3: Uniqueness of Laplace transforms for bounded right-continuous functions -/

section LaplaceUniquenessRightContinuous

private lemma measurable_of_isRightContinuous_nnreal {f : ℝ≥0 → ℝ}
    (hf : IsRightContinuous f) : Measurable f := by
  let approx : ℕ → ℝ≥0 → ℝ := fun k t ↦
    f (((⌊(t : ℝ) * (k + 1 : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0))
  have hmeas_approx : ∀ k : ℕ, Measurable (approx k) := fun k ↦ by
    have hidx : Measurable fun t : ℝ≥0 ↦ ⌊(t : ℝ) * (k + 1 : ℝ)⌋₊ :=
      (NNReal.continuous_coe.measurable.mul_const _).nat_floor
    exact (measurable_from_nat (f := fun m : ℕ ↦
      f (((m + 1 : ℕ) : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0)))).comp hidx
  refine measurable_of_tendsto_metrizable hmeas_approx (tendsto_pi_nhds.mpr fun t ↦ ?_)
  have harg : Tendsto
      (fun k : ℕ ↦ (((⌊(t : ℝ) * (k + 1 : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0)))
      atTop (𝓝[>] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [← NNReal.tendsto_coe]
      have hupper : Tendsto (fun k : ℕ ↦ (t : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
        simpa only [add_zero] using
          tendsto_const_nhds (x := (t : ℝ)).add tendsto_one_div_add_atTop_nhds_zero_nat
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
      · intro k
        have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hdiv : (t : ℝ) < ((⌊(t : ℝ) * ((k : ℝ) + 1)⌋₊ : ℝ) + 1) / ((k : ℝ) + 1) :=
          (lt_div_iff₀ hk).mpr (Nat.lt_floor_add_one _)
        simpa [NNReal.coe_div, Nat.cast_add, Nat.cast_one] using hdiv.le
      · intro k
        have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h1 : (⌊(t : ℝ) * ((k : ℝ) + 1)⌋₊ : ℝ) / ((k : ℝ) + 1) ≤ (t : ℝ) :=
          (div_le_iff₀ hk).mpr (Nat.floor_le (by positivity))
        have hdiv : ((⌊(t : ℝ) * ((k : ℝ) + 1)⌋₊ : ℝ) + 1) / ((k : ℝ) + 1) ≤
            (t : ℝ) + 1 / ((k : ℝ) + 1) := by
          rw [add_div]; linarith
        simpa [NNReal.coe_div, Nat.cast_add, Nat.cast_one] using hdiv
    · refine Eventually.of_forall fun k ↦ ?_
      change t < (((⌊(t : ℝ) * (k + 1 : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0))
      rw [← NNReal.coe_lt_coe]
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      simpa [NNReal.coe_div, Nat.cast_add, Nat.cast_one] using
        (lt_div_iff₀ hk).mpr (Nat.lt_floor_add_one ((t : ℝ) * ((k : ℝ) + 1)))
  exact (hf t).tendsto.comp harg

private lemma integrableOn_exp_neg_mul_bdd_isRightContinuous {f : ℝ≥0 → ℝ} {C a : ℝ}
    (hf_rc : IsRightContinuous f) (hf_bdd : ∀ t, |f t| ≤ C) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(a * t)) * f t.toNNReal) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-(a * t)) * f t.toNNReal)
      (volume.restrict (Ioi 0)) := by
    have h1 : Measurable (fun t : ℝ ↦ Real.exp (-(a * t))) := by fun_prop
    have h2 : Measurable (fun t : ℝ ↦ f t.toNNReal) :=
      (measurable_of_isRightContinuous_nnreal hf_rc).comp continuous_real_toNNReal.measurable
    exact (h1.mul h2).aestronglyMeasurable
  have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  refine (hexp.const_mul (max C 0)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← neg_mul]
  calc Real.exp (-a * t) * |f t.toNNReal|
    _ ≤ Real.exp (-a * t) * max C 0 :=
      mul_le_mul_of_nonneg_left ((hf_bdd _).trans (le_max_left C 0)) (Real.exp_pos _).le
    _ = max C 0 * Real.exp (-a * t) := mul_comm _ _

private lemma le_of_laplace_eq_nat_of_isRightContinuous
    {f g : ℝ≥0 → ℝ} {C : ℝ}
    (hf_rc : IsRightContinuous f) (hg_rc : IsRightContinuous g)
    (hf_bdd : ∀ t, |f t| ≤ C) (hg_bdd : ∀ t, |g t| ≤ C)
    (hlap : ∀ n : ℕ,
      ∫ t in Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1) * t)) * f t.toNNReal =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1) * t)) * g t.toNNReal) :
    ∀ t₀ : ℝ≥0, f t₀ ≤ g t₀ := by
  let h : ℝ → ℝ := fun t ↦ f t.toNNReal - g t.toNNReal
  have hint_f : ∀ n : ℕ,
      IntegrableOn (fun t : ℝ ↦ Real.exp (-(((n : ℝ) + 1) * t)) * f t.toNNReal) (Ioi 0) :=
    fun n ↦ integrableOn_exp_neg_mul_bdd_isRightContinuous hf_rc hf_bdd (by positivity)
  have hint_g : ∀ n : ℕ,
      IntegrableOn (fun t : ℝ ↦ Real.exp (-(((n : ℝ) + 1) * t)) * g t.toNNReal) (Ioi 0) :=
    fun n ↦ integrableOn_exp_neg_mul_bdd_isRightContinuous hg_rc hg_bdd (by positivity)
  have hint_h : IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 * t)) * h t) (Ioi 0) := by
    convert (hint_f 0).sub (hint_g 0) using 1
    ext t
    simp [h, mul_sub]
  have hlap_h : ∀ n : ℕ,
      ∫ t in Ioi (0 : ℝ), Real.exp (-(((1 : ℝ) + n) * t)) * h t = 0 := by
    intro n
    have heq : (fun t : ℝ ↦ Real.exp (-(((1 : ℝ) + n) * t)) * h t) =
        (fun t : ℝ ↦ Real.exp (-(((n : ℝ) + 1) * t)) * f t.toNNReal -
          Real.exp (-(((n : ℝ) + 1) * t)) * g t.toNNReal) := by
      ext t
      simp [h, add_comm, mul_sub]
    rw [heq, integral_sub (hint_f n) (hint_g n), hlap n, sub_self]
  intro t₀
  by_contra! hlt
  have hd : 0 < f t₀ - g t₀ := sub_pos.mpr hlt
  have hfg_rc : IsRightContinuous (fun s : ℝ≥0 ↦ f s - g s) :=
    hf_rc.continuous_comp₂ hg_rc continuous_sub
  have h_toNNReal : Tendsto Real.toNNReal (𝓝[>] (t₀ : ℝ)) (𝓝[>] t₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa [Real.toNNReal_coe] using
        (continuous_real_toNNReal.tendsto (t₀ : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change t₀ < t.toNNReal
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal t (le_trans t₀.coe_nonneg (le_of_lt ht))]
      exact ht
  have h_ev : {t : ℝ | 0 < h t} ∈ 𝓝[>] (t₀ : ℝ) :=
    ((hfg_rc t₀).tendsto.comp h_toNNReal).eventually (Ioi_mem_nhds hd)
  obtain ⟨b, hb_gt, hb_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h_ev
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-(1 * t)) * laplaceBump (t₀ : ℝ) b (Real.exp (-t)) * h t
  have hφ_int : IntegrableOn φ (Ioi 0) :=
    integrableOn_exp_neg_mul_comp_exp_of_continuous (continuous_laplaceBump (t₀ : ℝ) b) hint_h
  have hφ_zero : ∫ t in Ioi (0 : ℝ), φ t = 0 :=
    integral_exp_neg_mul_comp_exp_eq_zero_of_continuous
      (continuous_laplaceBump (t₀ : ℝ) b) hint_h hlap_h
  have hφ_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] φ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    by_cases ht : t ∈ Ioo (t₀ : ℝ) b
    · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (laplaceBump_nonneg _ _ _))
        (hb_sub ht).le
    · simp only [Pi.zero_apply, φ,
        laplaceBump_exp_eq_zero_of_notMem_Ioo hb_gt.le ht, mul_zero, zero_mul, le_refl]
  have hφ_ae : φ =ᵐ[volume.restrict (Ioi 0)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hφ_nn hφ_int).mp hφ_zero
  have hsub_Ioi : Ioo (t₀ : ℝ) b ⊆ Ioi (0 : ℝ) :=
    fun t ht ↦ lt_of_le_of_lt t₀.coe_nonneg ht.1
  have h_false_ae : ∀ᵐ t ∂(volume.restrict (Ioo (t₀ : ℝ) b)), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ioi hφ_ae,
      ae_restrict_mem measurableSet_Ioo] with t ht0 htIoo
    have hpos : 0 < φ t :=
      mul_pos (mul_pos (Real.exp_pos _) (laplaceBump_exp_pos_of_mem_Ioo htIoo)) (hb_sub htIoo)
    rw [ht0] at hpos
    exact lt_irrefl 0 hpos
  have hvol_zero : volume (Ioo (t₀ : ℝ) b) = 0 := by
    rw [ae_iff] at h_false_ae
    simpa [Measure.restrict_apply_univ] using h_false_ae
  rw [Real.volume_Ioo] at hvol_zero
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hb_gt)).ne' hvol_zero

/-- Uniqueness of Laplace transforms at positive integer exponents for bounded right-continuous
functions on $\mathbb{R}_{\ge 0}$. -/
theorem eq_of_laplace_eq_nat_of_isRightContinuous
    {f g : ℝ≥0 → ℝ} {C : ℝ}
    (hf_rc : IsRightContinuous f) (hg_rc : IsRightContinuous g)
    (hf_bdd : ∀ t, |f t| ≤ C) (hg_bdd : ∀ t, |g t| ≤ C)
    (hlap : ∀ n : ℕ,
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1) * t)) * f t.toNNReal =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1) * t)) * g t.toNNReal) :
    f = g := by
  ext t₀
  exact le_antisymm
    (le_of_laplace_eq_nat_of_isRightContinuous hf_rc hg_rc hf_bdd hg_bdd hlap t₀)
    (le_of_laplace_eq_nat_of_isRightContinuous hg_rc hf_rc hg_bdd hf_bdd
      (fun n ↦ (hlap n).symm) t₀)

/-- Uniqueness of Laplace transforms on $(0, \infty)$ for bounded right-continuous functions on
$\mathbb{R}_{\ge 0}$. -/
theorem eq_of_laplace_eq_of_isRightContinuous
    {f g : ℝ≥0 → ℝ} {C : ℝ}
    (hf_rc : IsRightContinuous f) (hg_rc : IsRightContinuous g)
    (hf_bdd : ∀ t, |f t| ≤ C) (hg_bdd : ∀ t, |g t| ≤ C)
    (hlap : ∀ α : ℝ, 0 < α →
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * f t.toNNReal =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * g t.toNNReal) :
    f = g := by
  refine eq_of_laplace_eq_nat_of_isRightContinuous hf_rc hg_rc hf_bdd hg_bdd fun n ↦ ?_
  have h := hlap ((n : ℝ) + 1) (by positivity)
  simpa only [neg_mul] using h

end LaplaceUniquenessRightContinuous

end PaperLib.ProbabilityTheory
