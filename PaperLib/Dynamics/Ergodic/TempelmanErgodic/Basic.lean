/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Group.FoelnerFilter
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Group.Foelner.Int

/-!
# Tempelman's Ergodic Theorem, Shift-Invariant $\sigma$-Algebras, and Dominated Pointwise Averaging

Foundational ergodic theory for jointly measurable measure-preserving additive group actions
$\gamma : G \to \Omega \to \Omega$ on probability spaces $(\Omega, \mathcal{F}, P)$:

1. **Shift-invariant mod-$P$ $\sigma$-algebras and ergodicity**: invariant $\sigma$-algebra
   `addActionInvariantSigma`, measure-preserving additive actions, metric transitivity, and
   wide-sense $L^2$ ergodicity.
2. **Weighted and set action averages and averaging sequences**: action averages along measures
   and sets, pointwise and $L^2$ mean averaging predicates, and asymptotic translation invariance.
3. **$L^2$ mean ergodic theorems**: pointwise averaging and asymptotic translation invariance
   (including every additive Følner sequence `IsAddFoelner G μ atTop T`) imply $L^2$ mean averaging.
4. **Nontrivial witnesses**: parity-flip ergodic vs. trivial non-ergodic $\mathbb{Z}$-actions on
   `(Fin 2, finTwoFlipProb)`, $L^2$ mean averaging of `Set.Ico (0 : ℤ) (n + 1)` and its uniform
   distributions on $(\mathbb{Z}, \mathrm{count})$, and refutation of $L^2$ mean averaging for
   constant `{0}` and `Measure.dirac 0` on $\mathbb{Z}$.

## Main declarations

- `PaperLib.MeasureTheory.addActionInvariantSigma`,
  `PaperLib.MeasureTheory.IsMeasurePreservingAddAction`,
  `PaperLib.MeasureTheory.IsErgodicAddAction`, `PaperLib.MeasureTheory.IsWideSenseErgodicAddAction`.
- `PaperLib.MeasureTheory.addActionMeasureAvg`, `PaperLib.MeasureTheory.addActionSetAvg`,
  `PaperLib.MeasureTheory.IsPointwiseAveragingMeasureSeq`,
  `PaperLib.MeasureTheory.IsPointwiseAveragingSetSeq`,
  `PaperLib.MeasureTheory.IsMeanAveragingMeasureSeq`,
  `PaperLib.MeasureTheory.IsMeanAveragingSetSeq`,
  `PaperLib.MeasureTheory.IsAsymptoticallyAddInvariantMeasureSeq`.
- `PaperLib.MeasureTheory.IsPointwiseAveragingMeasureSeq.isMeanAveragingMeasureSeq`,
  `PaperLib.MeasureTheory.IsPointwiseAveragingSetSeq.isMeanAveragingSetSeq`,
  `PaperLib.MeasureTheory.IsAsymptoticallyAddInvariantMeasureSeq.isMeanAveragingMeasureSeq`,
  `PaperLib.MeasureTheory.IsAsymptoticallyAddInvariantMeasureSeq.exists_ae_tendsto_l1_approx`,
  `PaperLib.MeasureTheory.isMeanAveragingSetSeq_of_isAddFoelner`.
- `PaperLib.MeasureTheory.finTwoFlipProb`, `PaperLib.MeasureTheory.finTwoFlipAction`,
  `PaperLib.MeasureTheory.isMeasurePreservingAddAction_finTwoFlip`,
  `PaperLib.MeasureTheory.isErgodicAddAction_finTwoFlip`,
  `PaperLib.MeasureTheory.isWideSenseErgodicAddAction_finTwoFlip`,
  `PaperLib.MeasureTheory.not_isErgodicAddAction_trivial_finTwoFlip`,
  `PaperLib.MeasureTheory.not_isWideSenseErgodicAddAction_trivial_finTwoFlip`,
  `PaperLib.MeasureTheory.isMeanAveragingSetSeq_int_Ico`,
  `PaperLib.MeasureTheory.isMeanAveragingMeasureSeq_int_Ico`,
  `PaperLib.MeasureTheory.not_isMeanAveragingSetSeq_int_singleton_zero`,
  `PaperLib.MeasureTheory.not_isMeanAveragingMeasureSeq_dirac_zero`.

## References

- A. A. Tempel'man, *Ergodic theorems for general dynamical systems*, Trudy Moskov. Mat. Obshch.
  **26** (1972), 95–132.
- A. Tempelman, *Ergodic Theorems for Group Actions*, Kluwer Academic Publishers, 1992.
- U. Krengel, *Ergodic Theorems*, Walter de Gruyter, Berlin, 1985.
- E. Lindenstrauss, *Pointwise theorems for amenable groups*, Invent. Math. **146** (2001), 259–295.
* Sebastian Andres, Xin Chen, Martin Slowik, Kun Yin, *Anchored Nash inequalities and heat
  kernel bounds for a class of random conductance models with long-range jumps*,
  arXiv:2607.14718 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Pointwise symmDiff Topology

namespace PaperLib.MeasureTheory

universe u v

/-! ### 1. Shift-Invariant $\sigma$-Algebras, Additive Actions, and Ergodicity -/

section InvariantSigma

private lemma iUnion_symmDiff_iUnion_subset {α ι : Type*} (A B : ι → Set α) :
    (⋃ i, A i) ∆ (⋃ i, B i) ⊆ ⋃ i, A i ∆ B i := fun _ hx ↦
  hx.elim
    (fun ⟨hA, hB⟩ ↦ let ⟨i, hi⟩ := mem_iUnion.mp hA
      mem_iUnion.mpr ⟨i, Or.inl ⟨hi, fun hiB ↦ hB (mem_iUnion.mpr ⟨i, hiB⟩)⟩⟩)
    (fun ⟨hB, hA⟩ ↦ let ⟨i, hi⟩ := mem_iUnion.mp hB
      mem_iUnion.mpr ⟨i, Or.inr ⟨hi, fun hiA ↦ hA (mem_iUnion.mpr ⟨i, hiA⟩)⟩⟩)

/-- The shift-invariant mod-$P$ sub-$\sigma$-algebra
$\mathcal{I}_\gamma = \{\Lambda \in \mathcal{F} \mid
\forall g \in G,\, P(\Lambda \triangle \gamma_g^{-1}(\Lambda)) = 0\}$. -/
@[expose, instance_reducible]
def addActionInvariantSigma {G Ω : Type*} [mΩ : MeasurableSpace Ω]
    (γ : G → Ω → Ω) (P : Measure Ω) : MeasurableSpace Ω where
  MeasurableSet' s := MeasurableSet[mΩ] s ∧ ∀ g : G, P (s ∆ (γ g ⁻¹' s)) = 0
  measurableSet_empty := ⟨.empty, fun _ ↦ by simp⟩
  measurableSet_compl s hs := ⟨hs.1.compl, fun g ↦ by
    change P (sᶜ ∆ (γ g ⁻¹' s)ᶜ) = 0; rw [compl_symmDiff_compl]; exact hs.2 g⟩
  measurableSet_iUnion f hf := ⟨.iUnion fun n ↦ (hf n).1, fun g ↦ by
    rw [preimage_iUnion]
    exact measure_mono_null (iUnion_symmDiff_iUnion_subset f fun n ↦ γ g ⁻¹' f n)
      (measure_iUnion_null fun n ↦ (hf n).2 g)⟩

section SigmaProps

variable {G Ω : Type*} [mΩ : MeasurableSpace Ω] {γ : G → Ω → Ω} {P : Measure Ω}

lemma measurableSet_addActionInvariantSigma_def (γ : G → Ω → Ω) (P : Measure Ω) (s : Set Ω) :
    MeasurableSet[addActionInvariantSigma γ P] s =
      (MeasurableSet[mΩ] s ∧ ∀ g : G, P (s ∆ (γ g ⁻¹' s)) = 0) := rfl

lemma measurableSet_addActionInvariantSigma_iff {s : Set Ω} :
    MeasurableSet[addActionInvariantSigma γ P] s ↔
      MeasurableSet[mΩ] s ∧ ∀ g : G, P (s ∆ (γ g ⁻¹' s)) = 0 := Iff.rfl

/-- `addActionInvariantSigma γ P` is a sub-$\sigma$-algebra of the ambient measurable space. -/
lemma addActionInvariantSigma_le (γ : G → Ω → Ω) (P : Measure Ω) :
    addActionInvariantSigma γ P ≤ mΩ := fun _ hs ↦ hs.1

/-- Pulling back an action family along a surjective map preserves `addActionInvariantSigma`. -/
lemma addActionInvariantSigma_comp_of_surjective {G' : Type*} {π : G' → G} (hπ : Surjective π) :
    addActionInvariantSigma (γ ∘ π) P = addActionInvariantSigma γ P := by
  ext s; simp only [measurableSet_addActionInvariantSigma_iff, comp_apply, hπ.forall]

private lemma set_ae_eq_iff_symmDiff {s t : Set Ω} : (s : Set Ω) =ᵐ[P] t ↔ P (s ∆ t) = 0 := by
  rw [ae_eq_set, symmDiff_def, measure_union_null_iff]

/-- Every set in `addActionInvariantSigma γ P` has $P$-a.e. invariant preimages. -/
lemma preimage_ae_eq_of_measurableSet_addActionInvariantSigma {s : Set Ω}
    (hs : MeasurableSet[addActionInvariantSigma γ P] s) (g : G) :
    (γ g ⁻¹' s : Set Ω) =ᵐ[P] s := by
  rw [set_ae_eq_iff_symmDiff, symmDiff_comm]; exact hs.2 g

/-- An ambient-measurable set with $P$-a.e. invariant preimages belongs to
`addActionInvariantSigma γ P`. -/
lemma measurableSet_addActionInvariantSigma_of_preimage_ae_eq {s : Set Ω} (hs : MeasurableSet s)
    (hinv : ∀ g : G, (γ g ⁻¹' s : Set Ω) =ᵐ[P] s) :
    MeasurableSet[addActionInvariantSigma γ P] s :=
  ⟨hs, fun g ↦ by rw [symmDiff_comm, ← set_ae_eq_iff_symmDiff]; exact hinv g⟩

/-- Any ambient-measurable map $f : \Omega \to E$ satisfying $f \circ \gamma_g = f$ $P$-a.e. for
all $g \in G$ is directly measurable with respect to `addActionInvariantSigma γ P`. -/
theorem measurable_addActionInvariantSigma_of_comp_ae_eq {E : Type*} [MeasurableSpace E]
    {f : Ω → E} (hf : Measurable[mΩ] f) (hinv : ∀ g : G, (fun ω ↦ f (γ g ω)) =ᵐ[P] f) :
    Measurable[addActionInvariantSigma γ P] f := by
  intro B hB; refine ⟨hf hB, fun g ↦ measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (hinv g))⟩
  change f (γ g ω) ≠ f ω; intro heq; rcases hω with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact h2 (show f (γ g ω) ∈ B by rw [heq]; exact h1)
  · exact h1 (show f ω ∈ B by rw [← heq]; exact h2)

/-- Every real function measurable for `addActionInvariantSigma γ P` is $P$-a.e. invariant. -/
theorem comp_ae_eq_of_measurable_addActionInvariantSigma {f : Ω → ℝ}
    (hf : Measurable[addActionInvariantSigma γ P] f) (g : G) :
    (fun ω ↦ f (γ g ω)) =ᵐ[P] f := by
  change ∀ᵐ ω ∂P, f (γ g ω) = f ω; rw [ae_iff]
  refine measure_mono_null (fun ω (hne : f (γ g ω) ≠ f ω) ↦ ?_)
    (measure_iUnion_null fun q : ℚ ↦ (hf (measurableSet_Iic (a := (q : ℝ)))).2 g)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    exact mem_iUnion.mpr ⟨q, Or.inr ⟨hq1.le, not_le.mpr hq2⟩⟩
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
    exact mem_iUnion.mpr ⟨q, Or.inl ⟨hq1.le, not_le.mpr hq2⟩⟩

/-- For quasi-measure-preserving $\gamma_g$, an ambient-$P$-a.e. strongly measurable real function
is `addActionInvariantSigma γ P`-$P$-a.e. strongly measurable iff $f \circ \gamma_g = f$ $P$-a.e. -/
theorem aestronglyMeasurable_addActionInvariantSigma_iff
    (hmp : ∀ g : G, QuasiMeasurePreserving (γ g) P P)
    {f : Ω → ℝ} (hf : AEStronglyMeasurable[mΩ] f P) :
    AEStronglyMeasurable[addActionInvariantSigma γ P] f P ↔
      ∀ g : G, (fun ω ↦ f (γ g ω)) =ᵐ[P] f := by
  refine ⟨fun hf_inv g ↦ ((hmp g).ae_eq_comp hf_inv.ae_eq_mk).trans
    ((comp_ae_eq_of_measurable_addActionInvariantSigma hf_inv.stronglyMeasurable_mk.measurable g)
      |>.trans hf_inv.ae_eq_mk.symm), fun hinv ↦ ?_⟩
  have hη_inv : ∀ g : G, (fun ω ↦ hf.mk f (γ g ω)) =ᵐ[P] hf.mk f := fun g ↦
    ((hmp g).ae_eq_comp hf.ae_eq_mk.symm).trans ((hinv g).trans hf.ae_eq_mk)
  exact (measurable_addActionInvariantSigma_of_comp_ae_eq
    hf.stronglyMeasurable_mk.measurable hη_inv).stronglyMeasurable.aestronglyMeasurable.congr
      hf.ae_eq_mk.symm

/-- Conditional expectation given `addActionInvariantSigma γ P` is $P$-a.e. shift-invariant. -/
theorem condExp_addActionInvariantSigma_comp_ae_eq (γ : G → Ω → Ω) (P : Measure Ω)
    (f : Ω → ℝ) (g : G) :
    (fun ω ↦ P[f | addActionInvariantSigma γ P] (γ g ω)) =ᵐ[P]
      P[f | addActionInvariantSigma γ P] :=
  comp_ae_eq_of_measurable_addActionInvariantSigma stronglyMeasurable_condExp.measurable g

end SigmaProps

/-- A jointly measurable $P$-preserving additive action $\gamma : G \to \Omega \to \Omega$ of a
measurable additive monoid $G$ on $(\Omega, \mathcal{F}, P)$. -/
@[expose] def IsMeasurePreservingAddAction {G Ω : Type*} [AddMonoid G] [MeasurableSpace G]
    [MeasurableSpace Ω] (γ : G → Ω → Ω) (P : Measure Ω) : Prop :=
  (∀ ω : Ω, γ 0 ω = ω) ∧ (∀ g h : G, ∀ ω : Ω, γ (g + h) ω = γ g (γ h ω)) ∧
  Measurable (uncurry γ) ∧ (∀ g : G, MeasurePreserving (γ g) P P)

lemma isMeasurePreservingAddAction_def {G Ω : Type*} [AddMonoid G] [MeasurableSpace G]
    [MeasurableSpace Ω] (γ : G → Ω → Ω) (P : Measure Ω) :
    IsMeasurePreservingAddAction γ P =
      ((∀ ω : Ω, γ 0 ω = ω) ∧ (∀ g h : G, ∀ ω : Ω, γ (g + h) ω = γ g (γ h ω)) ∧
       Measurable (uncurry γ) ∧ (∀ g : G, MeasurePreserving (γ g) P P)) := rfl

@[grind =] lemma isMeasurePreservingAddAction_iff {G Ω : Type*} [AddMonoid G] [MeasurableSpace G]
    [MeasurableSpace Ω] {γ : G → Ω → Ω} {P : Measure Ω} :
    IsMeasurePreservingAddAction γ P ↔
      (∀ ω : Ω, γ 0 ω = ω) ∧ (∀ g h : G, ∀ ω : Ω, γ (g + h) ω = γ g (γ h ω)) ∧
      Measurable (uncurry γ) ∧ (∀ g : G, MeasurePreserving (γ g) P P) := Iff.rfl

namespace IsMeasurePreservingAddAction

variable {G Ω : Type*} [AddMonoid G] [MeasurableSpace G] [MeasurableSpace Ω]
  {γ : G → Ω → Ω} {P : Measure Ω}

/-- Evaluation at $0 \in G$ acts as the identity. -/
theorem map_zero (hγ : IsMeasurePreservingAddAction γ P) (ω : Ω) : γ 0 ω = ω := hγ.1 ω

/-- Additivity $\gamma_{g + h} \omega = \gamma_g(\gamma_h \omega)$ of the action. -/
theorem map_add (hγ : IsMeasurePreservingAddAction γ P) (g h : G) (ω : Ω) :
    γ (g + h) ω = γ g (γ h ω) := hγ.2.1 g h ω

/-- Joint measurability of $(g, \omega) \mapsto \gamma_g \omega$. -/
theorem measurable_uncurry (hγ : IsMeasurePreservingAddAction γ P) :
    Measurable (uncurry γ) := hγ.2.2.1

/-- Each $\gamma_g$ preserves $P$. -/
theorem measurePreserving (hγ : IsMeasurePreservingAddAction γ P) (g : G) :
    MeasurePreserving (γ g) P P := hγ.2.2.2 g

/-- Each $\gamma_g$ is quasi-measure-preserving for $P$. -/
theorem quasiMeasurePreserving (hγ : IsMeasurePreservingAddAction γ P) (g : G) :
    QuasiMeasurePreserving (γ g) P P := (hγ.measurePreserving g).quasiMeasurePreserving

/-- Each $\gamma_g$ is measurable. -/
theorem measurable_apply (hγ : IsMeasurePreservingAddAction γ P) (g : G) :
    Measurable (γ g) := (hγ.measurePreserving g).measurable

/-- Pulling back a $P$-preserving additive action along a measurable `AddMonoidHom`. -/
theorem comp_addMonoidHom {G' : Type*} [AddMonoid G'] [MeasurableSpace G']
    (hγ : IsMeasurePreservingAddAction γ P) {π : G' →+ G} (hπ : Measurable π) :
    IsMeasurePreservingAddAction (γ ∘ π) P :=
  ⟨fun ω ↦ by simp [hγ.map_zero], fun g h ω ↦ by simp [hγ.map_add],
   hγ.measurable_uncurry.comp (hπ.prodMap measurable_id), fun g ↦ hγ.measurePreserving (π g)⟩

end IsMeasurePreservingAddAction

/-- Bridge from `[AddAction G Ω] [MeasurableVAdd₂ G Ω] [VAddInvariantMeasure G Ω P]` to
`IsMeasurePreservingAddAction`. -/
theorem IsMeasurePreservingAddAction.of_vaddInvariantMeasure (G : Type*) {Ω : Type*} [AddMonoid G]
    [MeasurableSpace G] [MeasurableSpace Ω] [AddAction G Ω] [MeasurableVAdd₂ G Ω]
    (P : Measure Ω) [VAddInvariantMeasure G Ω P] :
    IsMeasurePreservingAddAction (fun (g : G) (ω : Ω) ↦ g +ᵥ ω) P :=
  ⟨zero_vadd G, add_vadd, measurable_vadd, fun g ↦
    ⟨measurable_const_vadd g, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply (measurable_const_vadd g) hs,
        VAddInvariantMeasure.measure_preimage_vadd g hs]⟩⟩

section Ergodicity

variable {G Ω : Type*} [MeasurableSpace Ω] {γ : G → Ω → Ω} {P : Measure Ω}

/-- Metric transitivity (ergodicity) of $\gamma : G \to \Omega \to \Omega$ with respect to $P$. -/
@[expose] def IsErgodicAddAction (γ : G → Ω → Ω) (P : Measure Ω) : Prop :=
  ∀ ⦃s : Set Ω⦄, MeasurableSet[addActionInvariantSigma γ P] s → P s = 0 ∨ P sᶜ = 0

lemma isErgodicAddAction_def (γ : G → Ω → Ω) (P : Measure Ω) :
    IsErgodicAddAction γ P =
      (∀ ⦃s : Set Ω⦄, MeasurableSet[addActionInvariantSigma γ P] s → P s = 0 ∨ P sᶜ = 0) := rfl

@[grind =] lemma isErgodicAddAction_iff :
    IsErgodicAddAction γ P ↔
      ∀ ⦃s : Set Ω⦄, MeasurableSet s → (∀ g : G, P (s ∆ (γ g ⁻¹' s)) = 0) →
        P s = 0 ∨ P sᶜ = 0 := by
  simp only [IsErgodicAddAction, measurableSet_addActionInvariantSigma_iff, and_imp]

/-- On a probability space, metric transitivity means $\forall \Lambda \in \mathcal{I}_\gamma$,
$P(\Lambda) = 0 \lor P(\Lambda) = 1$. -/
theorem isErgodicAddAction_iff_prob [IsProbabilityMeasure P] :
    IsErgodicAddAction γ P ↔
      ∀ ⦃s : Set Ω⦄, MeasurableSet[addActionInvariantSigma γ P] s → P s = 0 ∨ P s = 1 :=
  ⟨fun h _ hs ↦ (h hs).imp id (prob_compl_eq_zero_iff hs.1).mp,
   fun h _ hs ↦ (h hs).imp id (prob_compl_eq_zero_iff hs.1).mpr⟩

/-- Equivalence between `ErgodicVAdd G Ω P` and `IsErgodicAddAction`. -/
theorem ergodicVAdd_iff_isErgodicAddAction (G : Type*) [VAdd G Ω] [VAddInvariantMeasure G Ω P] :
    ErgodicVAdd G Ω P ↔ IsErgodicAddAction (fun (g : G) (ω : Ω) ↦ g +ᵥ ω) P := by
  rw [ergodicVAdd_iff]
  refine ⟨fun ⟨_, h⟩ s hs ↦ ?_, fun h ↦ ⟨inferInstance, fun {s} hs hinv ↦ ?_⟩⟩
  · rcases eventuallyEmptyOrUniv_iff'.mp
      (h hs.1 fun g ↦ preimage_ae_eq_of_measurableSet_addActionInvariantSigma hs g) with h0 | h1
    · exact Or.inl (ae_eq_empty.mp h0)
    · exact Or.inr (ae_eq_univ.mp h1)
  · rcases h (measurableSet_addActionInvariantSigma_of_preimage_ae_eq hs hinv) with h0 | h1
    · exact eventuallyEmptyOrUniv_iff'.mpr (Or.inl (ae_eq_empty.mpr h0))
    · exact eventuallyEmptyOrUniv_iff'.mpr (Or.inr (ae_eq_univ.mpr h1))

/-- Under metric transitivity on a probability space, $\mathbb{E}_P[f \mid \mathcal{I}_\gamma]$
collapses $P$-a.e. to $\int_\Omega f\,\mathrm{d}P$. -/
theorem IsErgodicAddAction.condExp_ae_eq_integral [IsProbabilityMeasure P]
    (herg : IsErgodicAddAction γ P) {f : Ω → ℝ} (hf : Integrable f P) :
    P[f | addActionInvariantSigma γ P] =ᵐ[P] fun _ ↦ ∫ ω, f ω ∂P := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (addActionInvariantSigma_le γ P) hf
    (fun _ _ _ ↦ (integrable_const _).integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  rcases herg hs with h0 | h1
  · rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure, integral_zero_measure]
  · have hsu : (s : Set Ω) =ᵐ[P] univ := ae_eq_univ.mpr h1
    rw [setIntegral_congr_set hsu, setIntegral_congr_set hsu]; simp

/-- Wide-sense ergodicity of $\gamma : G \to \Omega \to \Omega$: every mod-$P$ invariant $L^2(P)$
observable is $P$-a.e. constant. -/
@[expose] def IsWideSenseErgodicAddAction (γ : G → Ω → Ω) (P : Measure Ω) : Prop :=
  ∀ ⦃f : Ω → ℝ⦄, MemLp f 2 P → (∀ g : G, (fun ω ↦ f (γ g ω)) =ᵐ[P] f) → ∃ c : ℝ, f =ᵐ[P] fun _ ↦ c

lemma isWideSenseErgodicAddAction_def (γ : G → Ω → Ω) (P : Measure Ω) :
    IsWideSenseErgodicAddAction γ P =
      (∀ ⦃f : Ω → ℝ⦄, MemLp f 2 P → (∀ g : G, (fun ω ↦ f (γ g ω)) =ᵐ[P] f) →
        ∃ c : ℝ, f =ᵐ[P] fun _ ↦ c) := rfl

@[grind =] lemma isWideSenseErgodicAddAction_iff :
    IsWideSenseErgodicAddAction γ P ↔
      ∀ ⦃f : Ω → ℝ⦄, MemLp f 2 P → (∀ g : G, (fun ω ↦ f (γ g ω)) =ᵐ[P] f) →
        ∃ c : ℝ, f =ᵐ[P] fun _ ↦ c := Iff.rfl

/-- Under wide-sense ergodicity on a probability space, $\mathbb{E}_P[f \mid \mathcal{I}_\gamma]$
equals $\int_\Omega f\,\mathrm{d}P$ $P$-a.e. for $f \in L^2(P)$. -/
theorem IsWideSenseErgodicAddAction.condExp_ae_eq_integral [IsProbabilityMeasure P]
    (hwse : IsWideSenseErgodicAddAction γ P) {f : Ω → ℝ} (hf : MemLp f 2 P) :
    P[f | addActionInvariantSigma γ P] =ᵐ[P] fun _ ↦ ∫ ω, f ω ∂P := by
  have hm := addActionInvariantSigma_le γ P
  have hce_lp : MemLp (P[f | addActionInvariantSigma γ P]) 2 P :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
      ((eLpNorm_condExp_le_eLpNorm f one_le_two).trans_lt hf.eLpNorm_lt_top)
  obtain ⟨c, hc⟩ := hwse hce_lp (condExp_addActionInvariantSigma_comp_ae_eq γ P f)
  have hint : ∫ ω, P[f | addActionInvariantSigma γ P] ω ∂P = c := by rw [integral_congr_ae hc]; simp
  rwa [← hint, integral_condExp hm] at hc

/-- On a probability space with quasi-measure-preserving $\gamma_g$, metric transitivity is
equivalent to wide-sense ergodicity on $L^2(\Omega, \mathcal{F}, P)$. -/
theorem isErgodicAddAction_iff_isWideSenseErgodicAddAction [IsProbabilityMeasure P]
    (hmp : ∀ g : G, QuasiMeasurePreserving (γ g) P P) :
    IsErgodicAddAction γ P ↔ IsWideSenseErgodicAddAction γ P := by
  refine ⟨fun herg f hf hinv ↦ ⟨∫ ω, f ω ∂P,
    (condExp_of_aestronglyMeasurable' (addActionInvariantSigma_le γ P)
      ((aestronglyMeasurable_addActionInvariantSigma_iff hmp hf.aestronglyMeasurable).mpr hinv)
      (hf.integrable one_le_two)).symm.trans
      (herg.condExp_ae_eq_integral (hf.integrable one_le_two))⟩,
    fun hwse s hs ↦ ?_⟩
  have hinv : ∀ g : G, (fun ω ↦ s.indicator (1 : Ω → ℝ) (γ g ω)) =ᵐ[P] s.indicator 1 := fun g ↦ by
    filter_upwards [preimage_ae_eq_of_measurableSet_addActionInvariantSigma hs g] with ω hω
    change (γ g ⁻¹' s).indicator (1 : Ω → ℝ) ω = s.indicator (1 : Ω → ℝ) ω
    by_cases hms : ω ∈ s <;> [have hp : ω ∈ γ g ⁻¹' s := hω.mpr hms;
      have hp : ω ∉ γ g ⁻¹' s := fun h ↦ hms (hω.mp h)] <;> simp [hms, hp]
  have hs_lp : MemLp (s.indicator (1 : Ω → ℝ)) 2 P :=
    MemLp.of_bound (measurable_const.indicator hs.1).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ s <;> simp [hω])
  obtain ⟨c, hc⟩ := hwse hs_lp hinv
  by_cases hs0 : P s = 0
  · exact Or.inl hs0
  · right
    have hc1 : c = 1 := by
      have hne : (s ∩ {ω | s.indicator (1 : Ω → ℝ) ω = c}).Nonempty := by
        rw [← ne_empty_iff_nonempty]; intro hemp
        refine hs0 (measure_mono_null ?_ (ae_iff.mp hc))
        intro ω hω heq; exact eq_empty_iff_forall_notMem.mp hemp ω ⟨hω, heq⟩
      obtain ⟨ω, hωs, hωc⟩ := hne
      simpa [hωs] using hωc.symm
    exact measure_mono_null (fun ω (hω : ω ∉ s) ↦ by simp [hω, hc1]) (ae_iff.mp hc)

end Ergodicity

end InvariantSigma

/-! ### 2. Weighted and Set Action Averages and Averaging Predicates -/

section ActionAverages

section BasicAvg

variable {G Ω : Type*} [MeasurableSpace G]

/-- Weighted action average $A_\nu^\gamma f(\omega) = \int_G f(\gamma_g \omega)\,\mathrm{d}\nu(g)$.
-/
@[expose]
noncomputable def addActionMeasureAvg (ν : Measure G) (γ : G → Ω → Ω) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ g, f (γ g ω) ∂ν

lemma addActionMeasureAvg_def (ν : Measure G) (γ : G → Ω → Ω) (f : Ω → ℝ) (ω : Ω) :
    addActionMeasureAvg ν γ f ω = ∫ g, f (γ g ω) ∂ν := rfl

@[simp, grind =] lemma addActionMeasureAvg_zero_measure (γ : G → Ω → Ω) (f : Ω → ℝ) (ω : Ω) :
    addActionMeasureAvg (0 : Measure G) γ f ω = 0 := by simp [addActionMeasureAvg]

@[simp, grind =] lemma addActionMeasureAvg_zero_fun (ν : Measure G) (γ : G → Ω → Ω) (ω : Ω) :
    addActionMeasureAvg ν γ (0 : Ω → ℝ) ω = 0 := by simp [addActionMeasureAvg]

@[simp, grind =] lemma addActionMeasureAvg_smul (ν : Measure G) (γ : G → Ω → Ω) (c : ℝ)
    (f : Ω → ℝ) (ω : Ω) :
    addActionMeasureAvg ν γ (c • f) ω = c * addActionMeasureAvg ν γ f ω := by
  simp [addActionMeasureAvg, integral_const_mul]

@[simp, grind =] lemma addActionMeasureAvg_neg (ν : Measure G) (γ : G → Ω → Ω)
    (f : Ω → ℝ) (ω : Ω) :
    addActionMeasureAvg ν γ (-f) ω = -addActionMeasureAvg ν γ f ω := by
  simp [addActionMeasureAvg, integral_neg]

lemma addActionMeasureAvg_const (ν : Measure G) [IsProbabilityMeasure ν]
    (γ : G → Ω → Ω) (c : ℝ) (ω : Ω) :
    addActionMeasureAvg ν γ (fun _ ↦ c) ω = c := by simp [addActionMeasureAvg]

lemma addActionMeasureAvg_dirac (g : G) (γ : G → Ω → Ω)
    (f : Ω → ℝ) (ω : Ω) (hmeas : StronglyMeasurable (fun x ↦ f (γ x ω))) :
    addActionMeasureAvg (Measure.dirac g) γ f ω = f (γ g ω) :=
  integral_dirac' _ g hmeas

/-- Set action average
$A_F^\gamma f(\omega) = \mu(F)^{-1} \int_F f(\gamma_g \omega)\,\mathrm{d}\mu(g)$. -/
@[expose]
noncomputable def addActionSetAvg (μ : Measure G) (F : Set G) (γ : G → Ω → Ω) (f : Ω → ℝ) (ω : Ω) :
    ℝ := ⨍ g in F, f (γ g ω) ∂μ

lemma addActionSetAvg_def (μ : Measure G) (F : Set G) (γ : G → Ω → Ω) (f : Ω → ℝ) (ω : Ω) :
    addActionSetAvg μ F γ f ω = ⨍ g in F, f (γ g ω) ∂μ := rfl

/-- `addActionSetAvg` over $F$ equals `addActionMeasureAvg` along $(\mu(F))^{-1} \cdot \mu|_F$. -/
lemma addActionSetAvg_eq_addActionMeasureAvg (μ : Measure G) (F : Set G) (γ : G → Ω → Ω)
    (f : Ω → ℝ) (ω : Ω) :
    addActionSetAvg μ F γ f ω = addActionMeasureAvg ((μ F)⁻¹ • μ.restrict F) γ f ω := by
  simp only [addActionSetAvg, addActionMeasureAvg, average, Measure.restrict_apply_univ]

@[simp, grind =] lemma addActionSetAvg_empty (μ : Measure G) (γ : G → Ω → Ω) (f : Ω → ℝ) (ω : Ω) :
    addActionSetAvg μ ∅ γ f ω = 0 := by simp [addActionSetAvg]

@[simp, grind =] lemma addActionSetAvg_zero_fun (μ : Measure G) (F : Set G)
    (γ : G → Ω → Ω) (ω : Ω) :
    addActionSetAvg μ F γ (0 : Ω → ℝ) ω = 0 := by simp [addActionSetAvg]

@[simp, grind =] lemma addActionSetAvg_smul (μ : Measure G) (F : Set G) (γ : G → Ω → Ω) (c : ℝ)
    (f : Ω → ℝ) (ω : Ω) :
    addActionSetAvg μ F γ (c • f) ω = c * addActionSetAvg μ F γ f ω := by
  rw [addActionSetAvg_eq_addActionMeasureAvg, addActionSetAvg_eq_addActionMeasureAvg,
    addActionMeasureAvg_smul]

private lemma isProbabilityMeasure_inv_smul_restrict {μ : Measure G} {F : Set G}
    (h0 : μ F ≠ 0) (htop : μ F ≠ ∞) :
    IsProbabilityMeasure ((μ F)⁻¹ • μ.restrict F) :=
  ⟨by simp [ENNReal.inv_mul_cancel h0 htop]⟩

end BasicAvg

section FubiniProperties

variable {G Ω : Type*} [AddMonoid G] [MeasurableSpace G] [MeasurableSpace Ω]
  {ν : Measure G} {P : Measure Ω} {γ : G → Ω → Ω}

private lemma ae_prod_comp_of_ae (ν : Measure G) [SFinite P]
    (hγ : IsMeasurePreservingAddAction γ P) {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) :
    ∀ᵐ q : G × Ω ∂(ν.prod P), p (γ q.1 q.2) := by
  let N := toMeasurable P {ω | ¬ p ω}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable P _
  let B : Set (G × Ω) := {q : G × Ω | γ q.1 q.2 ∈ N}
  have hB_meas : MeasurableSet B := hγ.measurable_uncurry hN_meas
  have hnull : (ν.prod P) B = 0 := by
    rw [Measure.prod_apply hB_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hB_meas)).mpr
      (Eventually.of_forall fun x ↦ ?_)
    change P (γ x ⁻¹' N) = 0
    rw [(hγ.measurePreserving x).measure_preimage hN_meas.nullMeasurableSet, measure_toMeasurable]
    exact ae_iff.mp hp
  have hae : ∀ᵐ q : G × Ω ∂(ν.prod P), q ∉ B := by rw [ae_iff]; simpa [B] using hnull
  exact hae.mono fun q hq ↦ by_contra fun hnp ↦ hq (subset_toMeasurable P {ω | ¬ p ω} hnp)

/-- If $f = g$ $P$-a.e., the orbit slices agree $\nu$-a.e. for $P$-a.e. $\omega$. -/
theorem ae_ae_eq_comp_of_ae_eq (ν : Measure G) [SFinite ν] [SFinite P]
    (hγ : IsMeasurePreservingAddAction γ P) {f g : Ω → ℝ} (hfg : f =ᵐ[P] g) :
    ∀ᵐ ω ∂P, (fun x ↦ f (γ x ω)) =ᵐ[ν] fun x ↦ g (γ x ω) :=
  Measure.ae_ae_of_ae_prod <|
    (Measure.measurePreserving_swap (μ := P) (ν := ν)).quasiMeasurePreserving.ae
      (ae_prod_comp_of_ae ν hγ hfg)

/-- `addActionMeasureAvg` respects $P$-a.e. equality of observables. -/
theorem addActionMeasureAvg_congr_ae [SFinite ν] [SFinite P]
    (hγ : IsMeasurePreservingAddAction γ P) {f g : Ω → ℝ} (hfg : f =ᵐ[P] g) :
    addActionMeasureAvg ν γ f =ᵐ[P] addActionMeasureAvg ν γ g :=
  (ae_ae_eq_comp_of_ae_eq ν hγ hfg).mono fun _ hω ↦ integral_congr_ae hω

/-- Joint Fubini integrability of $(g, \omega) \mapsto f(\gamma_g \omega)$ on $\nu \otimes P$. -/
theorem integrable_uncurry_of_integrable (ν : Measure G) [IsFiniteMeasure ν] [SFinite P]
    (hγ : IsMeasurePreservingAddAction γ P) {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable (fun p : G × Ω ↦ f (γ p.1 p.2)) (ν.prod P) := by
  let f₀ := hf.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_int : Integrable f₀ P := hf.congr hf.aestronglyMeasurable.ae_eq_mk
  have h_lint : ∫⁻ p : G × Ω, ‖f₀ (γ p.1 p.2)‖ₑ ∂(ν.prod P) < ∞ := by
    have hswap := lintegral_prod (μ := ν) (ν := P) (f := fun p : G × Ω ↦ ‖f₀ (γ p.1 p.2)‖ₑ)
      (hf₀_meas.comp hγ.measurable_uncurry).eNorm.aemeasurable
    rw [hswap]
    have h_in : ∀ x : G, ∫⁻ ω, ‖f₀ (γ x ω)‖ₑ ∂P = ∫⁻ ω, ‖f₀ ω‖ₑ ∂P := fun x ↦ by
      rw [← lintegral_map hf₀_meas.eNorm (hγ.measurable_apply x), (hγ.measurePreserving x).map_eq]
    simp_rw [h_in, lintegral_const]
    exact ENNReal.mul_lt_top hf₀_int.hasFiniteIntegral (measure_lt_top ν univ)
  exact Integrable.congr
    ⟨(hf₀_meas.comp hγ.measurable_uncurry).stronglyMeasurable.aestronglyMeasurable, h_lint⟩
    (ae_prod_comp_of_ae ν hγ hf.aestronglyMeasurable.ae_eq_mk.symm)

/-- For $f \in L^1(P)$ and finite $\nu$, $g \mapsto f(\gamma_g \omega)$ is $\nu$-integrable
$P$-a.e. -/
theorem ae_integrable_slice_of_integrable (ν : Measure G) [IsFiniteMeasure ν] [SFinite P]
    (hγ : IsMeasurePreservingAddAction γ P) {f : Ω → ℝ} (hf : Integrable f P) :
    ∀ᵐ ω ∂P, Integrable (fun g ↦ f (γ g ω)) ν :=
  (integrable_uncurry_of_integrable ν hγ hf).prod_left_ae

/-- Almost-everywhere additivity of `addActionMeasureAvg` on $L^1(P)$. -/
theorem addActionMeasureAvg_add_ae [IsFiniteMeasure ν] [SFinite P]
    (hγ : IsMeasurePreservingAddAction γ P) {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) :
    addActionMeasureAvg ν γ (f + g) =ᵐ[P]
      addActionMeasureAvg ν γ f + addActionMeasureAvg ν γ g := by
  filter_upwards [ae_integrable_slice_of_integrable ν hγ hf,
    ae_integrable_slice_of_integrable ν hγ hg] with _ hfω hgω using integral_add hfω hgω

/-- Almost-everywhere subtraction linearity of `addActionMeasureAvg` on $L^1(P)$. -/
theorem addActionMeasureAvg_sub_ae [IsFiniteMeasure ν] [SFinite P]
    (hγ : IsMeasurePreservingAddAction γ P) {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) :
    addActionMeasureAvg ν γ (f - g) =ᵐ[P]
      addActionMeasureAvg ν γ f - addActionMeasureAvg ν γ g := by
  filter_upwards [ae_integrable_slice_of_integrable ν hγ hf,
    ae_integrable_slice_of_integrable ν hγ hg] with _ hfω hgω using integral_sub hfω hgω

/-- `addActionMeasureAvg ν γ f` is $P$-a.e. strongly measurable. -/
theorem aestronglyMeasurable_addActionMeasureAvg [SFinite ν] [SFinite P]
    (hγ : IsMeasurePreservingAddAction γ P) {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    AEStronglyMeasurable (addActionMeasureAvg ν γ f) P :=
  (hf.stronglyMeasurable_mk.measurable.comp
    (hγ.measurable_uncurry.comp measurable_swap)).stronglyMeasurable.integral_prod_right'
    |>.aestronglyMeasurable.congr (addActionMeasureAvg_congr_ae hγ hf.ae_eq_mk).symm

/-- `addActionMeasureAvg ν γ f` is $P$-integrable for finite $\nu$ and $f \in L^1(P)$. -/
theorem integrable_addActionMeasureAvg [IsFiniteMeasure ν] [SFinite P]
    (hγ : IsMeasurePreservingAddAction γ P) {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable (addActionMeasureAvg ν γ f) P :=
  (integrable_uncurry_of_integrable ν hγ hf).swap.integral_prod_left

/-- $L^1(P)$-contractivity of `addActionMeasureAvg` with respect to a probability measure $\nu$. -/
theorem integral_abs_addActionMeasureAvg_le [IsProbabilityMeasure ν] [SFinite P]
    (hγ : IsMeasurePreservingAddAction γ P) {f : Ω → ℝ} (hf : Integrable f P) :
    ∫ ω, |addActionMeasureAvg ν γ f ω| ∂P ≤ ∫ ω, |f ω| ∂P := by
  calc ∫ ω, |addActionMeasureAvg ν γ f ω| ∂P
      ≤ ∫ ω, addActionMeasureAvg ν γ (|f|) ω ∂P :=
        integral_mono_ae (integrable_addActionMeasureAvg hγ hf).abs
          (integrable_addActionMeasureAvg hγ hf.abs) (Eventually.of_forall fun ω ↦ by
            change |∫ g, f (γ g ω) ∂ν| ≤ ∫ g, |f (γ g ω)| ∂ν
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun g ↦ f (γ g ω)))
    _ = ∫ g, ∫ ω, |f (γ g ω)| ∂P ∂ν :=
        (integral_integral_swap (integrable_uncurry_of_integrable ν hγ hf.abs)).symm
    _ = ∫ _g, ∫ ω, |f ω| ∂P ∂ν := integral_congr_ae (Eventually.of_forall fun g ↦ by
        have hmap := (hγ.measurePreserving g).map_eq
        have htr := integral_map (μ := P) (φ := γ g) (hγ.measurable_apply g).aemeasurable
          (f := fun y ↦ |f y|) (by rw [hmap]; exact hf.abs.aestronglyMeasurable)
        rw [hmap] at htr; exact htr.symm)
    _ = ∫ ω, |f ω| ∂P := by simp

/-- $L^2(P)$-contractivity of `addActionMeasureAvg` with respect to a probability measure $\nu$. -/
theorem eLpNorm_two_addActionMeasureAvg_le [IsProbabilityMeasure ν] [SFinite P]
    (hγ : IsMeasurePreservingAddAction γ P) {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    eLpNorm (addActionMeasureAvg ν γ f) 2 P ≤ eLpNorm f 2 P := by
  let f₀ := hf.mk f
  have hf₀_meas : Measurable f₀ := hf.stronglyMeasurable_mk.measurable
  rw [eLpNorm_congr_ae (addActionMeasureAvg_congr_ae hγ hf.ae_eq_mk), eLpNorm_congr_ae hf.ae_eq_mk,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.coe_ne_top
      (aestronglyMeasurable_addActionMeasureAvg hγ hf₀_meas.aestronglyMeasurable),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.coe_ne_top
      hf₀_meas.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hcs : ∀ ω : Ω, ‖addActionMeasureAvg ν γ f₀ ω‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ g, ‖f₀ (γ g ω)‖ₑ ^ (2 : ℝ) ∂ν := fun ω ↦ by
    have hmeas_w : AEMeasurable (fun g ↦ ‖f₀ (γ g ω)‖ₑ) ν :=
      (hf₀_meas.comp (hγ.measurable_uncurry.comp (measurable_id.prodMk measurable_const)))
        |>.eNorm.aemeasurable
    have h2 : ∫⁻ g, ‖f₀ (γ g ω)‖ₑ ∂ν ≤ (∫⁻ g, ‖f₀ (γ g ω)‖ₑ ^ (2 : ℝ) ∂ν) ^ (2⁻¹ : ℝ) := by
      simpa [one_div] using ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
        hmeas_w aemeasurable_const (g := fun _ ↦ (1 : ℝ≥0∞))
    exact ((ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (by positivity)).trans
      (ENNReal.rpow_le_rpow h2 (by positivity))).trans_eq
      (by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one])
  calc ∫⁻ ω, ‖addActionMeasureAvg ν γ f₀ ω‖ₑ ^ (2 : ℝ) ∂P
      ≤ ∫⁻ ω, ∫⁻ g, ‖f₀ (γ g ω)‖ₑ ^ (2 : ℝ) ∂ν ∂P := lintegral_mono hcs
    _ = ∫⁻ g, ∫⁻ ω, ‖f₀ (γ g ω)‖ₑ ^ (2 : ℝ) ∂P ∂ν := lintegral_lintegral_swap
        (((hf₀_meas.comp (hγ.measurable_uncurry.comp measurable_swap)).eNorm.pow_const _)
          |>.aemeasurable)
    _ = ∫⁻ _g, ∫⁻ ω, ‖f₀ ω‖ₑ ^ (2 : ℝ) ∂P ∂ν := lintegral_congr fun g ↦ by
        rw [← lintegral_map (hf₀_meas.eNorm.pow_const _) (hγ.measurable_apply g),
          (hγ.measurePreserving g).map_eq]
    _ = ∫⁻ ω, ‖f₀ ω‖ₑ ^ (2 : ℝ) ∂P := by simp

/-- `addActionMeasureAvg ν γ f` belongs to $L^2(P)$ for probability $\nu$ and $f \in L^2(P)$. -/
theorem memLp_two_addActionMeasureAvg [IsProbabilityMeasure ν] [SFinite P]
    (hγ : IsMeasurePreservingAddAction γ P) {f : Ω → ℝ} (hf : MemLp f 2 P) :
    MemLp (addActionMeasureAvg ν γ f) 2 P :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
    ((eLpNorm_two_addActionMeasureAvg_le hγ hf.aestronglyMeasurable).trans_lt hf.eLpNorm_lt_top)

/-- Every `addActionInvariantSigma γ P`-$P$-a.e. strongly measurable observable is fixed $P$-a.e.
by `addActionMeasureAvg ν γ` for any probability measure $\nu$ on $G$. -/
theorem addActionMeasureAvg_ae_eq_self_of_invariant [IsProbabilityMeasure ν] [SFinite P]
    (hγ : IsMeasurePreservingAddAction γ P) {f : Ω → ℝ}
    (hf : AEStronglyMeasurable[addActionInvariantSigma γ P] f P) :
    addActionMeasureAvg ν γ f =ᵐ[P] f := by
  let f₀ := hf.mk f
  have hf₀_inv : Measurable[addActionInvariantSigma γ P] f₀ := hf.stronglyMeasurable_mk.measurable
  have hf₀_meas : Measurable f₀ := hf₀_inv.mono (addActionInvariantSigma_le γ P) le_rfl
  have h_l : Measurable fun p : Ω × G ↦ f₀ (γ p.2 p.1) :=
    hf₀_meas.comp (hγ.measurable_uncurry.comp measurable_swap)
  have h_r : Measurable fun p : Ω × G ↦ f₀ p.1 := hf₀_meas.comp measurable_fst
  let D : Set (Ω × G) := {p : Ω × G | f₀ (γ p.2 p.1) < f₀ p.1} ∪
    {p : Ω × G | f₀ p.1 < f₀ (γ p.2 p.1)}
  have hD_meas : MeasurableSet D := (measurableSet_lt h_l h_r).union (measurableSet_lt h_r h_l)
  have h_prod_null : (P.prod ν) D = 0 := by
    rw [Measure.prod_apply_symm hD_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hD_meas)).mpr
      (Eventually.of_forall fun g ↦ measure_mono_null (fun ω hω ↦ ?_)
        (ae_iff.mp (comp_ae_eq_of_measurable_addActionInvariantSigma hf₀_inv g)))
    rcases hω with hlt | hgt <;> [exact hlt.ne; exact hgt.ne']
  have hcompl : {p : Ω × G | ¬ p ∉ D} = D := by ext p; simp
  have hae_prod : ∀ᵐ p : Ω × G ∂(P.prod ν), p ∉ D := by rw [ae_iff, hcompl]; exact h_prod_null
  have h_f₀ : addActionMeasureAvg ν γ f₀ =ᵐ[P] f₀ := by
    filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with ω hω
    change ∫ g, f₀ (γ g ω) ∂ν = f₀ ω
    have hconst : (fun g ↦ f₀ (γ g ω)) =ᵐ[ν] fun _ ↦ f₀ ω := hω.mono fun g hg ↦ by
      simp only [D, mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hg; linarith
    rw [integral_congr_ae hconst, integral_const]; simp
  exact (addActionMeasureAvg_congr_ae hγ hf.ae_eq_mk).trans (h_f₀.trans hf.ae_eq_mk.symm)

end FubiniProperties

section AveragingSeqs

variable {G : Type v} [AddMonoid G] [MeasurableSpace G]

/-- Pointwise averaging sequence of probability measures $(\nu_n)$ on $G$ (at universe `u`). -/
@[expose] def IsPointwiseAveragingMeasureSeq (ν : ℕ → Measure G) : Prop :=
  (∀ᶠ n in atTop, IsProbabilityMeasure (ν n)) ∧
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (γ : G → Ω → Ω),
    IsMeasurePreservingAddAction γ P → ∀ f : Ω → ℝ, Integrable f P →
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ addActionMeasureAvg (ν n) γ f ω) atTop
        (𝓝 (P[f | addActionInvariantSigma γ P] ω))

lemma isPointwiseAveragingMeasureSeq_def (ν : ℕ → Measure G) :
    IsPointwiseAveragingMeasureSeq.{u, v} ν = ((∀ᶠ n in atTop, IsProbabilityMeasure (ν n)) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (γ : G → Ω → Ω),
        IsMeasurePreservingAddAction γ P → ∀ f : Ω → ℝ, Integrable f P →
          ∀ᵐ ω ∂P, Tendsto (fun n ↦ addActionMeasureAvg (ν n) γ f ω) atTop
            (𝓝 (P[f | addActionInvariantSigma γ P] ω))) := rfl

@[grind =] lemma isPointwiseAveragingMeasureSeq_iff {ν : ℕ → Measure G} :
    IsPointwiseAveragingMeasureSeq.{u, v} ν ↔ (∀ᶠ n in atTop, IsProbabilityMeasure (ν n)) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (γ : G → Ω → Ω),
        IsMeasurePreservingAddAction γ P → ∀ f : Ω → ℝ, Integrable f P →
          ∀ᵐ ω ∂P, Tendsto (fun n ↦ addActionMeasureAvg (ν n) γ f ω) atTop
            (𝓝 (P[f | addActionInvariantSigma γ P] ω)) := Iff.rfl

/-- Pointwise averaging sequence of sets $(T_n)$ on $(G, \mu)$ (at universe `u`). -/
@[expose] def IsPointwiseAveragingSetSeq (μ : Measure G) (T : ℕ → Set G) : Prop :=
  (∀ᶠ n in atTop, MeasurableSet (T n) ∧ μ (T n) ≠ 0 ∧ μ (T n) ≠ ∞) ∧
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (γ : G → Ω → Ω),
    IsMeasurePreservingAddAction γ P → ∀ f : Ω → ℝ, Integrable f P →
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ addActionSetAvg μ (T n) γ f ω) atTop
        (𝓝 (P[f | addActionInvariantSigma γ P] ω))

lemma isPointwiseAveragingSetSeq_def (μ : Measure G) (T : ℕ → Set G) :
    IsPointwiseAveragingSetSeq.{u, v} μ T =
      ((∀ᶠ n in atTop, MeasurableSet (T n) ∧ μ (T n) ≠ 0 ∧ μ (T n) ≠ ∞) ∧
       ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (γ : G → Ω → Ω),
         IsMeasurePreservingAddAction γ P → ∀ f : Ω → ℝ, Integrable f P →
           ∀ᵐ ω ∂P, Tendsto (fun n ↦ addActionSetAvg μ (T n) γ f ω) atTop
             (𝓝 (P[f | addActionInvariantSigma γ P] ω))) := rfl

@[grind =] lemma isPointwiseAveragingSetSeq_iff {μ : Measure G} {T : ℕ → Set G} :
    IsPointwiseAveragingSetSeq.{u, v} μ T ↔
      (∀ᶠ n in atTop, MeasurableSet (T n) ∧ μ (T n) ≠ 0 ∧ μ (T n) ≠ ∞) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (γ : G → Ω → Ω),
        IsMeasurePreservingAddAction γ P → ∀ f : Ω → ℝ, Integrable f P →
          ∀ᵐ ω ∂P, Tendsto (fun n ↦ addActionSetAvg μ (T n) γ f ω) atTop
            (𝓝 (P[f | addActionInvariantSigma γ P] ω)) := Iff.rfl

/-- Bridge between `IsPointwiseAveragingSetSeq` and `IsPointwiseAveragingMeasureSeq`. -/
theorem isPointwiseAveragingSetSeq_iff_measureSeq {μ : Measure G} {T : ℕ → Set G}
    (hT : ∀ᶠ n in atTop, MeasurableSet (T n) ∧ μ (T n) ≠ 0 ∧ μ (T n) ≠ ∞) :
    IsPointwiseAveragingSetSeq.{u, v} μ T ↔
      IsPointwiseAveragingMeasureSeq.{u, v} (fun n ↦ (μ (T n))⁻¹ • μ.restrict (T n)) := by
  simp only [IsPointwiseAveragingSetSeq, IsPointwiseAveragingMeasureSeq,
    addActionSetAvg_eq_addActionMeasureAvg]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hT.mono fun _ hn ↦ isProbabilityMeasure_inv_smul_restrict hn.2.1 hn.2.2, h⟩,
    fun ⟨_, h⟩ ↦ ⟨hT, h⟩⟩

/-- $L^2$ mean averaging sequence of probability measures $(\nu_n)$ on $G$ (at universe `u`). -/
@[expose] def IsMeanAveragingMeasureSeq (ν : ℕ → Measure G) : Prop :=
  (∀ᶠ n in atTop, IsProbabilityMeasure (ν n)) ∧
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (γ : G → Ω → Ω),
    IsMeasurePreservingAddAction γ P → ∀ f : Ω → ℝ, MemLp f 2 P →
      Tendsto (fun n ↦ eLpNorm
        (fun ω ↦ addActionMeasureAvg (ν n) γ f ω - P[f | addActionInvariantSigma γ P] ω) 2 P)
        atTop (𝓝 0)

lemma isMeanAveragingMeasureSeq_def (ν : ℕ → Measure G) :
    IsMeanAveragingMeasureSeq.{u, v} ν = ((∀ᶠ n in atTop, IsProbabilityMeasure (ν n)) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (γ : G → Ω → Ω),
        IsMeasurePreservingAddAction γ P → ∀ f : Ω → ℝ, MemLp f 2 P →
          Tendsto (fun n ↦ eLpNorm
            (fun ω ↦ addActionMeasureAvg (ν n) γ f ω - P[f | addActionInvariantSigma γ P] ω) 2 P)
            atTop (𝓝 0)) := rfl

@[grind =] lemma isMeanAveragingMeasureSeq_iff {ν : ℕ → Measure G} :
    IsMeanAveragingMeasureSeq.{u, v} ν ↔ (∀ᶠ n in atTop, IsProbabilityMeasure (ν n)) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (γ : G → Ω → Ω),
        IsMeasurePreservingAddAction γ P → ∀ f : Ω → ℝ, MemLp f 2 P →
          Tendsto (fun n ↦ eLpNorm
            (fun ω ↦ addActionMeasureAvg (ν n) γ f ω - P[f | addActionInvariantSigma γ P] ω) 2 P)
            atTop (𝓝 0) := Iff.rfl

/-- $L^2$ mean averaging sequence of sets $(T_n)$ on $(G, \mu)$ (at universe `u`). -/
@[expose] def IsMeanAveragingSetSeq (μ : Measure G) (T : ℕ → Set G) : Prop :=
  (∀ᶠ n in atTop, MeasurableSet (T n) ∧ μ (T n) ≠ 0 ∧ μ (T n) ≠ ∞) ∧
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (γ : G → Ω → Ω),
    IsMeasurePreservingAddAction γ P → ∀ f : Ω → ℝ, MemLp f 2 P →
      Tendsto (fun n ↦ eLpNorm
        (fun ω ↦ addActionSetAvg μ (T n) γ f ω - P[f | addActionInvariantSigma γ P] ω) 2 P)
        atTop (𝓝 0)

lemma isMeanAveragingSetSeq_def (μ : Measure G) (T : ℕ → Set G) :
    IsMeanAveragingSetSeq.{u, v} μ T =
      ((∀ᶠ n in atTop, MeasurableSet (T n) ∧ μ (T n) ≠ 0 ∧ μ (T n) ≠ ∞) ∧
       ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (γ : G → Ω → Ω),
         IsMeasurePreservingAddAction γ P → ∀ f : Ω → ℝ, MemLp f 2 P →
           Tendsto (fun n ↦ eLpNorm
             (fun ω ↦ addActionSetAvg μ (T n) γ f ω - P[f | addActionInvariantSigma γ P] ω) 2 P)
             atTop (𝓝 0)) := rfl

@[grind =] lemma isMeanAveragingSetSeq_iff {μ : Measure G} {T : ℕ → Set G} :
    IsMeanAveragingSetSeq.{u, v} μ T ↔
      (∀ᶠ n in atTop, MeasurableSet (T n) ∧ μ (T n) ≠ 0 ∧ μ (T n) ≠ ∞) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (γ : G → Ω → Ω),
        IsMeasurePreservingAddAction γ P → ∀ f : Ω → ℝ, MemLp f 2 P →
          Tendsto (fun n ↦ eLpNorm
            (fun ω ↦ addActionSetAvg μ (T n) γ f ω - P[f | addActionInvariantSigma γ P] ω) 2 P)
            atTop (𝓝 0) := Iff.rfl

/-- Bridge between `IsMeanAveragingSetSeq` and `IsMeanAveragingMeasureSeq`. -/
theorem isMeanAveragingSetSeq_iff_measureSeq {μ : Measure G} {T : ℕ → Set G}
    (hT : ∀ᶠ n in atTop, MeasurableSet (T n) ∧ μ (T n) ≠ 0 ∧ μ (T n) ≠ ∞) :
    IsMeanAveragingSetSeq.{u, v} μ T ↔
      IsMeanAveragingMeasureSeq.{u, v} (fun n ↦ (μ (T n))⁻¹ • μ.restrict (T n)) := by
  simp only [IsMeanAveragingSetSeq, IsMeanAveragingMeasureSeq,
    addActionSetAvg_eq_addActionMeasureAvg]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hT.mono fun _ hn ↦ isProbabilityMeasure_inv_smul_restrict hn.2.1 hn.2.2, h⟩,
    fun ⟨_, h⟩ ↦ ⟨hT, h⟩⟩

end AveragingSeqs

/-- Asymptotic translation invariance of $(\nu_n)$ on a measurable additive group $G$. -/
@[expose] def IsAsymptoticallyAddInvariantMeasureSeq {G : Type*} [Add G] [MeasurableSpace G]
    (ν : ℕ → Measure G) : Prop :=
  ∀ g : G, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    ∀ u : G → ℝ, Measurable u → (∀ x, |u x| ≤ 1) → |∫ x, u (x + g) ∂(ν n) - ∫ x, u x ∂(ν n)| ≤ δ n

lemma isAsymptoticallyAddInvariantMeasureSeq_def {G : Type*} [Add G] [MeasurableSpace G]
    (ν : ℕ → Measure G) :
    IsAsymptoticallyAddInvariantMeasureSeq ν = (∀ g : G, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ u : G → ℝ, Measurable u → (∀ x, |u x| ≤ 1) →
        |∫ x, u (x + g) ∂(ν n) - ∫ x, u x ∂(ν n)| ≤ δ n) := rfl

@[grind =] lemma isAsymptoticallyAddInvariantMeasureSeq_iff {G : Type*} [Add G]
    [MeasurableSpace G] {ν : ℕ → Measure G} :
    IsAsymptoticallyAddInvariantMeasureSeq ν ↔ ∀ g : G, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ u : G → ℝ, Measurable u → (∀ x, |u x| ≤ 1) →
        |∫ x, u (x + g) ∂(ν n) - ∫ x, u x ∂(ν n)| ≤ δ n := Iff.rfl

end ActionAverages

/-! ### 3. $L^2$ Mean Ergodic Theorems for Pointwise Averaging and Følner Sequences -/

section MeanErgodic

private def realClamp (M : ℕ) (x : ℝ) : ℝ := max (-(M : ℝ)) (min (M : ℝ) x)

private lemma abs_realClamp_le (M : ℕ) (x : ℝ) : |realClamp M x| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩

private lemma abs_realClamp_sub_le (M : ℕ) (x : ℝ) : |realClamp M x - x| ≤ |x| := by
  simp only [realClamp]
  rcases lt_trichotomy x (-(M : ℝ)) with hlt | rfl | hgt
  · rw [min_eq_right (by linarith), max_eq_left hlt.le,
      abs_of_pos (by linarith), abs_of_neg (by linarith)]; linarith
  · rw [min_eq_right (by linarith), max_self, sub_self, abs_zero]; exact abs_nonneg _
  · rcases le_or_gt x (M : ℝ) with hle | hgtM
    · rw [min_eq_right hle, max_eq_right hgt.le, sub_self, abs_zero]; exact abs_nonneg x
    · rw [min_eq_left hgtM.le, max_eq_right (by linarith),
        abs_of_neg (by linarith), abs_of_pos (by linarith)]; linarith

private lemma tendsto_realClamp (x : ℝ) : Tendsto (fun M : ℕ ↦ realClamp M x) atTop (𝓝 x) := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge |x|
  refine tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM ↦ ?_
  obtain ⟨h1, h2⟩ := abs_le.mp (hM₀.trans (Nat.cast_le.mpr hM))
  simp only [realClamp, min_eq_right h2, max_eq_right h1]

private lemma eLpNorm_two_avg_sub_condExp_approx {G Ω : Type*} [AddMonoid G] [MeasurableSpace G]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure G}
    [IsProbabilityMeasure ν] {γ : G → Ω → Ω} (hγ : IsMeasurePreservingAddAction γ P)
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    eLpNorm (fun ω ↦ addActionMeasureAvg ν γ f ω - P[f | addActionInvariantSigma γ P] ω) 2 P ≤
      2 * eLpNorm (f - g) 2 P +
      eLpNorm (fun ω ↦ addActionMeasureAvg ν γ g ω - P[g | addActionInvariantSigma γ P] ω) 2 P := by
  have hf_int := hf.integrable one_le_two
  have hg_int := hg.integrable one_le_two
  have hsplit : (fun ω ↦ addActionMeasureAvg ν γ f ω - P[f | addActionInvariantSigma γ P] ω) =ᵐ[P]
      (addActionMeasureAvg ν γ (f - g) + P[g - f | addActionInvariantSigma γ P]) +
      fun ω ↦ addActionMeasureAvg ν γ g ω - P[g | addActionInvariantSigma γ P] ω := by
    filter_upwards [addActionMeasureAvg_sub_ae (ν := ν) hγ hf_int hg_int,
      condExp_sub hg_int hf_int (addActionInvariantSigma γ P)] with _ h1 h2
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢; linarith
  rw [eLpNorm_congr_ae hsplit]
  calc eLpNorm ((addActionMeasureAvg ν γ (f - g) + P[g - f | addActionInvariantSigma γ P]) +
          fun ω ↦ addActionMeasureAvg ν γ g ω - P[g | addActionInvariantSigma γ P] ω) 2 P
      ≤ (eLpNorm (addActionMeasureAvg ν γ (f - g)) 2 P +
          eLpNorm (P[g - f | addActionInvariantSigma γ P]) 2 P) +
        eLpNorm (fun ω ↦ addActionMeasureAvg ν γ g ω - P[g | addActionInvariantSigma γ P] ω) 2 P :=
        (eLpNorm_add_le one_le_two).trans (add_le_add (eLpNorm_add_le one_le_two) le_rfl)
    _ ≤ (eLpNorm (f - g) 2 P + eLpNorm (g - f) 2 P) + _ :=
        add_le_add (add_le_add
          (eLpNorm_two_addActionMeasureAvg_le hγ (hf.sub hg).aestronglyMeasurable)
          (eLpNorm_condExp_le_eLpNorm _ one_le_two)) le_rfl
    _ = 2 * eLpNorm (f - g) 2 P + _ := by rw [eLpNorm_sub_comm g f, two_mul]

/-- Every pointwise averaging sequence of probability measures is $L^2$ mean averaging. -/
theorem IsPointwiseAveragingMeasureSeq.isMeanAveragingMeasureSeq {G : Type v} [AddMonoid G]
    [MeasurableSpace G] {ν : ℕ → Measure G} (hν : IsPointwiseAveragingMeasureSeq.{u, v} ν) :
    IsMeanAveragingMeasureSeq.{u, v} ν := by
  refine ⟨hν.1, fun {Ω} _ P _ γ hγ f hf ↦ ?_⟩
  let fM : ℕ → Ω → ℝ := fun M ω ↦ realClamp M (f ω)
  have hfM_meas : ∀ M, AEStronglyMeasurable (fM M) P := fun M ↦
    (continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
      hf.aestronglyMeasurable
  have hfM_lp : ∀ M, MemLp (fM M) 2 P := fun M ↦
    MemLp.of_bound (hfM_meas M) M (Eventually.of_forall fun ω ↦ abs_realClamp_le M (f ω))
  have hfM_tendsto : Tendsto (fun M ↦ eLpNorm (fM M - f) 2 P) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.coe_ne_top (Eventually.of_forall hfM_meas)
      hf (C := 1) (Eventually.of_forall fun M ↦ Eventually.of_forall fun ω ↦ by
        simpa [Real.eNorm_eq_ofReal_abs] using
          ENNReal.ofReal_le_ofReal (abs_realClamp_sub_le M (f ω)))
      (Eventually.of_forall fun ω ↦ tendsto_realClamp (f ω))
  have h_mid : ∀ M : ℕ, Tendsto (fun n ↦ eLpNorm
      (addActionMeasureAvg (ν n) γ (fM M) - P[fM M | addActionInvariantSigma γ P]) 2 P)
      atTop (𝓝 0) := fun M ↦ by
    have hce_bdd : ∀ᵐ ω ∂P, |P[fM M | addActionInvariantSigma γ P] ω| ≤ (M : ℝ) :=
      ae_bdd_abs_condExp_of_ae_bdd_abs (Eventually.of_forall fun ω ↦ abs_realClamp_le M (f ω))
    exact TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (q := 2) ENNReal.coe_ne_top
      (hν.1.mono fun n _ ↦ aestronglyMeasurable_addActionMeasureAvg (ν := ν n) hγ (hfM_meas M))
      (memLp_const (1 : ℝ) : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P) (C := 2 * (M : ℝ≥0))
      (hν.1.mono fun n _ ↦ hce_bdd.mono fun ω hω ↦ by
        have h1 : |addActionMeasureAvg (ν n) γ (fM M) ω| ≤ ∫ g, |fM M (γ g ω)| ∂(ν n) := by
          change |∫ g, fM M (γ g ω) ∂(ν n)| ≤ ∫ g, |fM M (γ g ω)| ∂(ν n)
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun g ↦ fM M (γ g ω))
        have h2 : ∫ g, |fM M (γ g ω)| ∂(ν n) ≤ (M : ℝ) :=
          (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const (M : ℝ))
            (Eventually.of_forall fun g ↦ abs_realClamp_le M (f (γ g ω)))).trans_eq (by simp)
        have htri : |addActionMeasureAvg (ν n) γ (fM M) ω -
            P[fM M | addActionInvariantSigma γ P] ω| ≤ 2 * (M : ℝ) := by
          linarith [abs_sub (addActionMeasureAvg (ν n) γ (fM M) ω)
            (P[fM M | addActionInvariantSigma γ P] ω), h1.trans h2]
        simp only [ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_natCast,
          Real.eNorm_eq_ofReal_abs, abs_one, ENNReal.ofReal_one, mul_one]
        exact (ENNReal.ofReal_le_ofReal htri).trans_eq (by simp [ENNReal.ofReal_mul]))
      (hν.2 P γ hγ (fM M) ((hfM_lp M).integrable one_le_two))
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨M, hM⟩ := ((ENNReal.tendsto_nhds_zero.mp hfM_tendsto) (ε / 3) hε3).exists
  filter_upwards [hν.1, (ENNReal.tendsto_nhds_zero.mp (h_mid M)) (ε / 3) hε3] with n _ hmid_n
  calc eLpNorm (fun ω ↦ addActionMeasureAvg (ν n) γ f ω -
          P[f | addActionInvariantSigma γ P] ω) 2 P
      ≤ 2 * eLpNorm (f - fM M) 2 P + eLpNorm (fun ω ↦ addActionMeasureAvg (ν n) γ (fM M) ω -
          P[fM M | addActionInvariantSigma γ P] ω) 2 P :=
        eLpNorm_two_avg_sub_condExp_approx hγ hf (hfM_lp M)
    _ ≤ 2 * (ε / 3) + ε / 3 := add_le_add (by rw [eLpNorm_sub_comm]; gcongr) hmid_n
    _ = ε := by rw [two_mul, ENNReal.add_thirds]

/-- Every pointwise averaging sequence of sets is $L^2$ mean averaging. -/
theorem IsPointwiseAveragingSetSeq.isMeanAveragingSetSeq {G : Type v} [AddMonoid G]
    [MeasurableSpace G] {μ : Measure G} {T : ℕ → Set G}
    (hT : IsPointwiseAveragingSetSeq.{u, v} μ T) :
    IsMeanAveragingSetSeq.{u, v} μ T :=
  (isMeanAveragingSetSeq_iff_measureSeq hT.1).mpr
    (((isPointwiseAveragingSetSeq_iff_measureSeq hT.1).mp hT).isMeanAveragingMeasureSeq)

section CoboundaryDecomposition

private lemma memLp_two_coboundary {G Ω : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {γ : G → Ω → Ω}
    (hγ : IsMeasurePreservingAddAction γ P) (g : G)
    {h : Ω → ℝ} {M : ℝ} (hh : Measurable h) (hbdd : ∀ ω, |h ω| ≤ M) :
    MemLp (fun ω ↦ h ω - h (γ g ω)) 2 P :=
  MemLp.of_bound (hh.sub (hh.comp (hγ.measurable_apply g))).aestronglyMeasurable (2 * M)
    (Eventually.of_forall fun ω ↦ by
      change |h ω - h (γ g ω)| ≤ 2 * M
      linarith [abs_sub (h ω) (h (γ g ω)), hbdd ω, hbdd (γ g ω)])

private noncomputable def coboundarySubmoduleL2 {G Ω : Type*} [MeasurableSpace Ω]
    (γ : G → Ω → Ω) (P : Measure Ω) : Submodule ℝ (Lp ℝ 2 P) :=
  Submodule.span ℝ {v : Lp ℝ 2 P | ∃ (g : G) (h : Ω → ℝ) (M : ℝ),
    Measurable h ∧ (∀ ω, |h ω| ≤ M) ∧ (v : Ω → ℝ) =ᵐ[P] fun ω ↦ h ω - h (γ g ω)}

private theorem topologicalClosure_sup_coboundarySubmoduleL2_eq_top {G Ω : Type*}
    [AddCommGroup G] [MeasurableSpace G] [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : G → Ω → Ω} (hγ : IsMeasurePreservingAddAction γ P) :
    ((lpMeas ℝ ℝ (addActionInvariantSigma γ P) 2 P) ⊔ coboundarySubmoduleL2 γ P).topologicalClosure
      = ⊤ := by
  set W :=
    ((lpMeas ℝ ℝ (addActionInvariantSigma γ P) 2 P) ⊔ coboundarySubmoduleL2 γ P).topologicalClosure
  have : IsClosed (W : Set (Lp ℝ 2 P)) := Submodule.isClosed_topologicalClosure _
  have : W.HasOrthogonalProjection := inferInstance
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]; intro ξ hξ
  have hξ_int : Integrable (ξ : Ω → ℝ) P := (Lp.memLp ξ).integrable one_le_two
  have hξ_inv : ∀ g : G, (fun ω ↦ (ξ : Ω → ℝ) (γ g ω)) =ᵐ[P] (ξ : Ω → ℝ) := fun g ↦ by
    have hcomp_eq : ∀ s : Set Ω, MeasurableSet s →
        ∫ ω in s, (ξ : Ω → ℝ) (γ g ω) ∂P = ∫ ω in s, (ξ : Ω → ℝ) ω ∂P := fun s hs ↦ by
      let h : Ω → ℝ := s.indicator 1
      have hh_meas : Measurable h := measurable_const.indicator hs
      have hh_bdd : ∀ ω, |h ω| ≤ (1 : ℝ) := fun ω ↦ by by_cases hω : ω ∈ s <;> simp [h, hω]
      have hlp := memLp_two_coboundary hγ (-g) hh_meas hh_bdd
      let v : Lp ℝ 2 P := hlp.toLp (fun ω ↦ h ω - h (γ (-g) ω))
      have hv_mem : v ∈ W := Submodule.le_topologicalClosure _ <|
        Submodule.mem_sup_right <| Submodule.subset_span ⟨-g, h, 1, hh_meas, hh_bdd, hlp.coeFn_toLp⟩
      have h_orth : inner ℝ ξ v = 0 := by
        rw [real_inner_comm]; exact (Submodule.mem_orthogonal W ξ).mp hξ v hv_mem
      have h_int0 : ∫ ω, (ξ : Ω → ℝ) ω * (v : Ω → ℝ) ω ∂P = 0 := by
        simpa [L2.inner_def, mul_comm] using h_orth
      have hmul_lhs : (fun ω ↦ (ξ : Ω → ℝ) ω * h ω) = s.indicator (ξ : Ω → ℝ) := by
        ext ω; by_cases hω : ω ∈ s <;> simp [h, hω]
      have hmul_rhs : (fun ω ↦ (ξ : Ω → ℝ) ω * h (γ (-g) ω)) =
          (γ (-g) ⁻¹' s).indicator (ξ : Ω → ℝ) := by
        ext ω; by_cases hω : γ (-g) ω ∈ s <;> simp [h, hω]
      have hint_eq : ∫ ω, (ξ : Ω → ℝ) ω * (v : Ω → ℝ) ω ∂P =
          ∫ ω, (ξ : Ω → ℝ) ω * h ω ∂P - ∫ ω, (ξ : Ω → ℝ) ω * h (γ (-g) ω) ∂P := by
        have hcongr : (fun ω ↦ (ξ : Ω → ℝ) ω * (v : Ω → ℝ) ω) =ᵐ[P]
            fun ω ↦ (ξ : Ω → ℝ) ω * h ω - (ξ : Ω → ℝ) ω * h (γ (-g) ω) :=
          hlp.coeFn_toLp.mono fun ω hω ↦ by dsimp only [v]; rw [hω, mul_sub]
        rw [integral_congr_ae hcongr, integral_sub]
        · rw [hmul_lhs]; exact hξ_int.indicator hs
        · rw [hmul_rhs]; exact hξ_int.indicator (hγ.measurable_apply (-g) hs)
      have h_sub : ∫ ω in s, (ξ : Ω → ℝ) ω ∂P = ∫ ω, (ξ : Ω → ℝ) ω * h (γ (-g) ω) ∂P := by
        rw [← integral_indicator hs, ← hmul_lhs]; exact sub_eq_zero.mp (hint_eq.symm.trans h_int0)
      have hmap : Measure.map (γ g) P = P := (hγ.measurePreserving g).map_eq
      have htr := integral_map (μ := P) (φ := γ g) (hγ.measurable_apply g).aemeasurable
        (f := fun y ↦ (ξ : Ω → ℝ) y * h (γ (-g) y)) (by
          rw [hmap]; exact (Lp.aestronglyMeasurable ξ).mul
            (hh_meas.comp (hγ.measurable_apply (-g))).aestronglyMeasurable)
      rw [hmap] at htr
      have hcomp_ind : (fun ω ↦ (ξ : Ω → ℝ) (γ g ω) * h (γ (-g) (γ g ω))) =
          s.indicator (fun ω ↦ (ξ : Ω → ℝ) (γ g ω)) := by
        ext ω; rw [← hγ.map_add, neg_add_cancel, hγ.map_zero]; by_cases hω : ω ∈ s <;> simp [h, hω]
      rw [h_sub, htr, hcomp_ind, integral_indicator hs]
    exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' le_rfl
      (fun _ _ _ ↦ ((hγ.measurePreserving g).integrable_comp_of_integrable hξ_int).integrableOn)
      (fun _ _ _ ↦ hξ_int.integrableOn) (fun s hs _ ↦ hcomp_eq s hs)
      ((Lp.aestronglyMeasurable ξ).comp_quasiMeasurePreserving (hγ.quasiMeasurePreserving g))
      (Lp.aestronglyMeasurable ξ)
  exact inner_self_eq_zero.mp <| (Submodule.mem_orthogonal W ξ).mp hξ ξ <|
    Submodule.le_topologicalClosure _ <| Submodule.mem_sup_left <|
    mem_lpMeas_iff_aestronglyMeasurable.mpr <|
    (aestronglyMeasurable_addActionInvariantSigma_iff (fun g ↦ hγ.quasiMeasurePreserving g)
      (Lp.aestronglyMeasurable ξ)).mpr hξ_inv

private lemma condExp_coboundary_ae_eq_zero {G Ω : Type*} [AddMonoid G] [MeasurableSpace G]
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {γ : G → Ω → Ω}
    (hγ : IsMeasurePreservingAddAction γ P) (g : G) {h : Ω → ℝ} (hh : Integrable h P) :
    P[(fun ω ↦ h ω - h (γ g ω)) | addActionInvariantSigma γ P] =ᵐ[P] 0 := by
  have hh_comp : Integrable (fun ω ↦ h (γ g ω)) P :=
    (hγ.measurePreserving g).integrable_comp_of_integrable hh
  refine (ae_eq_condExp_of_forall_setIntegral_eq (addActionInvariantSigma_le γ P) (hh.sub hh_comp)
    (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_) aestronglyMeasurable_zero).symm
  rw [integral_zero]; change 0 = ∫ x in s, (h x - h (γ g x)) ∂P
  rw [integral_sub hh.integrableOn hh_comp.integrableOn, eq_comm, sub_eq_zero]
  have hmap := (hγ.measurePreserving g).map_eq
  have htr : ∫ x in s, h x ∂(Measure.map (γ g) P) = ∫ x in γ g ⁻¹' s, h (γ g x) ∂P :=
    setIntegral_map hs.1 (by rw [hmap]; exact hh.aestronglyMeasurable)
      (hγ.measurable_apply g).aemeasurable
  rw [hmap] at htr
  rw [htr, setIntegral_congr_set (preimage_ae_eq_of_measurableSet_addActionInvariantSigma hs g)]

private lemma tendsto_addActionMeasureAvg_coboundary_uniform {G Ω : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableSpace Ω] {P : Measure Ω} {ν : ℕ → Measure G}
    (hν_prob : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n))
    (hν_asymp : IsAsymptoticallyAddInvariantMeasureSeq ν) {γ : G → Ω → Ω}
    (hγ : IsMeasurePreservingAddAction γ P) (g : G) {h : Ω → ℝ} {M : ℝ}
    (hh : Measurable h) (hbdd : ∀ ω, |h ω| ≤ M) :
    ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ ω : Ω,
      |addActionMeasureAvg (ν n) γ (fun ω' ↦ h ω' - h (γ g ω')) ω| ≤ B n := by
  obtain ⟨δ, hδ_lim, hδ⟩ := hν_asymp g
  set K : ℝ := max M 1
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_right M 1)
  refine ⟨fun n ↦ K * δ n, by simpa using hδ_lim.const_mul K,
    (hν_prob.and hδ).mono fun n ⟨_, hn⟩ ω ↦ ?_⟩
  let u : G → ℝ := fun x ↦ K⁻¹ * h (γ x ω)
  have hu_meas : Measurable u := measurable_const.mul
    (hh.comp (hγ.measurable_uncurry.comp (measurable_id.prodMk measurable_const)))
  have hu_bdd : ∀ x, |u x| ≤ 1 := fun x ↦ by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hK_pos)]
    exact (mul_le_mul_of_nonneg_left ((hbdd _).trans (le_max_left M 1))
      (inv_pos.mpr hK_pos).le).trans_eq (inv_mul_cancel₀ hK_pos.ne')
  have h_est := hn u hu_meas hu_bdd
  simp_rw [show ∀ x, u (x + g) = K⁻¹ * h (γ g (γ x ω)) from
    fun x ↦ by simp only [u, add_comm x g, hγ.map_add g x ω], u, integral_const_mul] at h_est
  have h_int_sub : ∫ x, (h (γ x ω) - h (γ g (γ x ω))) ∂(ν n) =
      ∫ x, h (γ x ω) ∂(ν n) - ∫ x, h (γ g (γ x ω)) ∂(ν n) :=
    integral_sub
      (Integrable.of_bound (hh.comp (hγ.measurable_uncurry.comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable K
        (Eventually.of_forall fun _ ↦ (hbdd _).trans (le_max_left M 1)))
      (Integrable.of_bound ((hh.comp (hγ.measurable_apply g)).comp
        (hγ.measurable_uncurry.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        K (Eventually.of_forall fun _ ↦ (hbdd _).trans (le_max_left M 1)))
  change |∫ x, (h (γ x ω) - h (γ g (γ x ω))) ∂(ν n)| ≤ K * δ n
  rw [h_int_sub, abs_sub_comm]
  exact (inv_mul_le_iff₀ hK_pos).mp
    (by simpa only [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hK_pos)] using h_est)

private lemma condExp_ae_eq_self_of_mem_lpMeas {G Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : G → Ω → Ω} {v : Lp ℝ 2 P}
    (hv : v ∈ lpMeas ℝ ℝ (addActionInvariantSigma γ P) 2 P) :
    P[(v : Ω → ℝ) | addActionInvariantSigma γ P] =ᵐ[P] (v : Ω → ℝ) := by
  have hv_meas := mem_lpMeas_iff_aestronglyMeasurable.mp hv
  exact (condExp_congr_ae hv_meas.ae_eq_mk).trans <|
    (EventuallyEq.of_eq <| condExp_of_stronglyMeasurable (addActionInvariantSigma_le γ P)
      hv_meas.stronglyMeasurable_mk
      (((Lp.memLp v).integrable one_le_two).congr hv_meas.ae_eq_mk)).trans hv_meas.ae_eq_mk.symm

private lemma exists_ae_bound_on_coboundarySubmoduleL2 {G Ω : Type*} [AddCommGroup G]
    [MeasurableSpace G] [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : ℕ → Measure G} (hν_prob : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n))
    (hν_asymp : IsAsymptoticallyAddInvariantMeasureSeq ν) {γ : G → Ω → Ω}
    (hγ : IsMeasurePreservingAddAction γ P) {w : Lp ℝ 2 P}
    (hw : w ∈ coboundarySubmoduleL2 γ P) :
    P[(w : Ω → ℝ) | addActionInvariantSigma γ P] =ᵐ[P] 0 ∧
    ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ᵐ ω ∂P, |addActionMeasureAvg (ν n) γ w ω| ≤ B n := by
  let S : Submodule ℝ (Lp ℝ 2 P) :=
    { carrier := {w : Lp ℝ 2 P | P[(w : Ω → ℝ) | addActionInvariantSigma γ P] =ᵐ[P] 0 ∧
        ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧
          ∀ᶠ n in atTop, ∀ᵐ ω ∂P, |addActionMeasureAvg (ν n) γ w ω| ≤ B n}
      zero_mem' :=
        ⟨(condExp_congr_ae (Lp.coeFn_zero ℝ 2 P)).trans (EventuallyEq.of_eq condExp_zero),
        fun _ ↦ 0, tendsto_const_nhds, hν_prob.mono fun n _ ↦ by
          filter_upwards [(addActionMeasureAvg_congr_ae (ν := ν n) hγ (Lp.coeFn_zero ℝ 2 P)).trans
            (Eventually.of_forall fun _ ↦ addActionMeasureAvg_zero_fun _ _ _)] with ω hω
          change |addActionMeasureAvg (ν n) γ (0 : Lp ℝ 2 P) ω| ≤ 0; rw [hω]; simp⟩
      add_mem' := fun {w₁ w₂} ⟨hce₁, B₁, hB₁_lim, hB₁⟩ ⟨hce₂, B₂, hB₂_lim, hB₂⟩ ↦ by
        have hw₁_int := (Lp.memLp w₁).integrable one_le_two
        have hw₂_int := (Lp.memLp w₂).integrable one_le_two
        have hcoe := Lp.coeFn_add w₁ w₂
        refine ⟨(condExp_congr_ae hcoe).trans <| (condExp_add hw₁_int hw₂_int
            (addActionInvariantSigma γ P)).trans <| by
            filter_upwards [hce₁, hce₂] with _ h1 h2; simp [h1, h2],
          fun n ↦ B₁ n + B₂ n, by simpa using hB₁_lim.add hB₂_lim, ?_⟩
        filter_upwards [hν_prob, hB₁, hB₂] with n _ h1n h2n
        filter_upwards [(addActionMeasureAvg_congr_ae (ν := ν n) hγ hcoe).trans
          (addActionMeasureAvg_add_ae hγ hw₁_int hw₂_int), h1n, h2n] with ω ha hb1 hb2
        change |addActionMeasureAvg (ν n) γ (w₁ + w₂ : Lp ℝ 2 P) ω| ≤ B₁ n + B₂ n
        rw [ha, Pi.add_apply]; exact (abs_add_le _ _).trans (add_le_add hb1 hb2)
      smul_mem' := fun c {w₀} ⟨hce, B, hB_lim, hB⟩ ↦ by
        have hcoe := Lp.coeFn_smul c w₀
        refine ⟨(condExp_congr_ae hcoe).trans <| (condExp_smul c (w₀ : Ω → ℝ)
            (addActionInvariantSigma γ P)).trans <| by
            filter_upwards [hce] with _ h1; simp [h1],
          fun n ↦ |c| * B n, by simpa using hB_lim.const_mul |c|, ?_⟩
        filter_upwards [hν_prob, hB] with n _ hBn
        filter_upwards [(addActionMeasureAvg_congr_ae (ν := ν n) hγ hcoe).trans
          (Eventually.of_forall fun ω ↦ addActionMeasureAvg_smul _ _ c _ ω), hBn] with ω ha hb
        change |addActionMeasureAvg (ν n) γ (c • w₀ : Lp ℝ 2 P) ω| ≤ |c| * B n
        rw [ha, abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg c) }
  have hle : coboundarySubmoduleL2 γ P ≤ S :=
    Submodule.span_le.mpr fun w₀ ⟨g, h, M, hh, hbdd, hw_eq⟩ ↦ by
    obtain ⟨B, hB_lim, hB⟩ :=
      tendsto_addActionMeasureAvg_coboundary_uniform hν_prob hν_asymp hγ g hh hbdd
    have hh_int : Integrable h P :=
      Integrable.of_bound hh.aestronglyMeasurable M (Eventually.of_forall hbdd)
    refine ⟨(condExp_congr_ae hw_eq).trans (condExp_coboundary_ae_eq_zero hγ g hh_int),
      B, hB_lim, ?_⟩
    filter_upwards [hν_prob, hB] with n _ hBn
    filter_upwards [addActionMeasureAvg_congr_ae (ν := ν n) hγ hw_eq] with ω hω
    rw [hω]; exact hBn ω
  exact hle hw

private lemma exists_ae_bound_on_sup_coboundary {G Ω : Type*} [AddCommGroup G]
    [MeasurableSpace G] [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : ℕ → Measure G} (hν_prob : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n))
    (hν_asymp : IsAsymptoticallyAddInvariantMeasureSeq ν) {γ : G → Ω → Ω}
    (hγ : IsMeasurePreservingAddAction γ P) {u : Lp ℝ 2 P}
    (hu : u ∈ (lpMeas ℝ ℝ (addActionInvariantSigma γ P) 2 P) ⊔ coboundarySubmoduleL2 γ P) :
    ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
      |addActionMeasureAvg (ν n) γ u ω - P[u | addActionInvariantSigma γ P] ω| ≤ B n := by
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨hce_w, B, hB_lim, hB⟩ := exists_ae_bound_on_coboundarySubmoduleL2 hν_prob hν_asymp hγ hw
  have hv_int := (Lp.memLp v).integrable one_le_two
  have hw_int := (Lp.memLp w).integrable one_le_two
  have hcoe := Lp.coeFn_add v w
  have hv_meas := mem_lpMeas_iff_aestronglyMeasurable.mp hv
  have hce : P[((v + w : Lp ℝ 2 P) : Ω → ℝ) | addActionInvariantSigma γ P] =ᵐ[P] (v : Ω → ℝ) := by
    filter_upwards [(condExp_congr_ae hcoe).trans
      (condExp_add hv_int hw_int (addActionInvariantSigma γ P)),
      condExp_ae_eq_self_of_mem_lpMeas hv, hce_w] with ω h1 h2 h3
    simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 h3 ⊢; linarith
  refine ⟨B, hB_lim, ?_⟩
  filter_upwards [hν_prob, hB] with n _ hBn
  filter_upwards [(addActionMeasureAvg_congr_ae (ν := ν n) hγ hcoe).trans
    (addActionMeasureAvg_add_ae hγ hv_int hw_int),
    addActionMeasureAvg_ae_eq_self_of_invariant (ν := ν n) hγ hv_meas, hce, hBn]
    with ω havg hv_fix hce_vw hb
  change |addActionMeasureAvg (ν n) γ (v + w : Lp ℝ 2 P) ω -
    P[(v + w : Lp ℝ 2 P) | addActionInvariantSigma γ P] ω| ≤ B n
  rw [havg, Pi.add_apply, hv_fix, hce_vw, add_sub_cancel_left]; exact hb

private theorem ae_tendsto_on_sup_coboundary {G Ω : Type*} [AddCommGroup G]
    [MeasurableSpace G] [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : ℕ → Measure G} (hν_prob : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n))
    (hν_asymp : IsAsymptoticallyAddInvariantMeasureSeq ν) {γ : G → Ω → Ω}
    (hγ : IsMeasurePreservingAddAction γ P) {u : Lp ℝ 2 P}
    (hu : u ∈ (lpMeas ℝ ℝ (addActionInvariantSigma γ P) 2 P) ⊔ coboundarySubmoduleL2 γ P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ addActionMeasureAvg (ν n) γ u ω) atTop
      (𝓝 (P[u | addActionInvariantSigma γ P] ω)) := by
  obtain ⟨B, hB_lim, hB⟩ := exists_ae_bound_on_sup_coboundary hν_prob hν_asymp hγ hu
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hB
  filter_upwards [ae_all_iff.mpr fun k ↦ hn₀ (k + n₀) (Nat.le_add_left _ _)] with ω hω
  rw [← tendsto_sub_nhds_zero_iff, ← tendsto_add_atTop_iff_nat n₀]
  exact squeeze_zero_norm (fun k ↦ by simpa [Real.norm_eq_abs] using hω k)
    ((tendsto_add_atTop_iff_nat n₀).mpr hB_lim)

private theorem eLpNorm_tendsto_on_sup_coboundary {G Ω : Type*} [AddCommGroup G]
    [MeasurableSpace G] [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : ℕ → Measure G} (hν_prob : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n))
    (hν_asymp : IsAsymptoticallyAddInvariantMeasureSeq ν) {γ : G → Ω → Ω}
    (hγ : IsMeasurePreservingAddAction γ P) {u : Lp ℝ 2 P}
    (hu : u ∈ (lpMeas ℝ ℝ (addActionInvariantSigma γ P) 2 P) ⊔ coboundarySubmoduleL2 γ P) :
    Tendsto (fun n ↦ eLpNorm
      (fun ω ↦ addActionMeasureAvg (ν n) γ u ω - P[u | addActionInvariantSigma γ P] ω) 2 P)
      atTop (𝓝 0) := by
  obtain ⟨B, hB_lim, hB⟩ := exists_ae_bound_on_sup_coboundary hν_prob hν_asymp hγ hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal hB_lim.abs)
    (Eventually.of_forall fun _ ↦ _root_.zero_le) ((hν_prob.and hB).mono fun n ⟨_, hBn⟩ ↦ ?_)
  have hm : AEStronglyMeasurable
      (fun ω ↦ addActionMeasureAvg (ν n) γ u ω - P[u | addActionInvariantSigma γ P] ω) P :=
    (aestronglyMeasurable_addActionMeasureAvg hγ (Lp.aestronglyMeasurable u)).sub
      ((stronglyMeasurable_condExp (μ := P) (m := addActionInvariantSigma γ P)
        (f := u)).mono (addActionInvariantSigma_le γ P)).aestronglyMeasurable
  exact (eLpNorm_le_of_ae_bound hm (hBn.mono fun _ hω ↦ by
    rw [Real.norm_eq_abs]; exact hω.trans (le_abs_self _))).trans_eq (by simp)

/-- Every asymptotically translation-invariant sequence of probability measures on a measurable
additive commutative group is $L^2$ mean averaging. -/
theorem IsAsymptoticallyAddInvariantMeasureSeq.isMeanAveragingMeasureSeq {G : Type v}
    [AddCommGroup G] [MeasurableSpace G] {ν : ℕ → Measure G}
    (hν_prob : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n))
    (hν : IsAsymptoticallyAddInvariantMeasureSeq ν) :
    IsMeanAveragingMeasureSeq.{u, v} ν := by
  refine ⟨hν_prob, fun {Ω} _ P _ γ hγ f hf ↦ ?_⟩
  let u₀ : Lp ℝ 2 P := hf.toLp f
  have hdense : u₀ ∈ ((lpMeas ℝ ℝ (addActionInvariantSigma γ P) 2 P) ⊔
      coboundarySubmoduleL2 γ P).topologicalClosure := by
    rw [topologicalClosure_sup_coboundarySubmoduleL2_eq_top hγ]; trivial
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  have hε3_real : 0 < (min (ε / 3) 1).toReal :=
    ENNReal.toReal_pos (lt_min hε3 one_pos).ne' ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  obtain ⟨u, hu_mem, hu_dist⟩ := Metric.mem_closure_iff.mp hdense (min (ε / 3) 1).toReal hε3_real
  have hu_lp : eLpNorm (f - (u : Ω → ℝ)) 2 P ≤ ε / 3 := by
    have hfin := ((Lp.memLp u₀).sub (Lp.memLp u)).eLpNorm_lt_top.ne
    have h1 : eLpNorm ((u₀ : Ω → ℝ) - (u : Ω → ℝ)) 2 P = ENNReal.ofReal (dist u₀ u) := by
      rw [Lp.dist_edist, Lp.edist_def, ENNReal.ofReal_toReal hfin]
    rw [eLpNorm_congr_ae (hf.coeFn_toLp.symm.sub (EventuallyEq.refl _ _)), h1]
    exact (ENNReal.ofReal_le_ofReal hu_dist.le).trans
      ((ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne).le.trans
        (min_le_left _ _))
  filter_upwards [hν_prob, (ENNReal.tendsto_nhds_zero.mp
    (eLpNorm_tendsto_on_sup_coboundary hν_prob hν hγ hu_mem)) (ε / 3) hε3] with n _ hun
  calc eLpNorm (fun ω ↦ addActionMeasureAvg (ν n) γ f ω -
          P[f | addActionInvariantSigma γ P] ω) 2 P
      ≤ 2 * eLpNorm (f - (u : Ω → ℝ)) 2 P + eLpNorm (fun ω ↦ addActionMeasureAvg (ν n) γ u ω -
          P[u | addActionInvariantSigma γ P] ω) 2 P :=
        eLpNorm_two_avg_sub_condExp_approx hγ hf (Lp.memLp u)
    _ ≤ 2 * (ε / 3) + ε / 3 := by gcongr
    _ = ε := by rw [two_mul, ENNReal.add_thirds]

private lemma ofReal_integral_abs_eq_eLpNorm_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → ℝ} (hg : Integrable g P) : ENNReal.ofReal (∫ ω, |g ω| ∂P) = eLpNorm g 1 P := by
  rw [eLpNorm_one_eq_lintegral_eNorm,
    ofReal_integral_eq_lintegral_ofReal hg.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  · exact lintegral_congr fun ω ↦ by simp [Real.eNorm_eq_ofReal_abs]
  · exact hg.aestronglyMeasurable

/-- For any asymptotically translation-invariant sequence of probability measures $(\nu_n)$ on an
additive commutative group, any jointly measurable $P$-preserving action $\gamma$, and any
$f \in L^1(P)$, there exist functions $u \in L^1(P)$ arbitrarily close to $f$ in $L^1(P)$ for which
$A_{\nu_n}^\gamma u$ converges $P$-a.e. to $\mathbb{E}_P[u \mid \mathcal{I}_\gamma]$. -/
theorem IsAsymptoticallyAddInvariantMeasureSeq.exists_ae_tendsto_l1_approx {G : Type*}
    [AddCommGroup G] [MeasurableSpace G] {ν : ℕ → Measure G}
    (hν_prob : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n))
    (hν : IsAsymptoticallyAddInvariantMeasureSeq ν) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : G → Ω → Ω}
    (hγ : IsMeasurePreservingAddAction γ P) {f : Ω → ℝ} (hf : Integrable f P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Ω → ℝ, Integrable u P ∧ (∫ ω, |f ω - u ω| ∂P) < ε ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ addActionMeasureAvg (ν n) γ u ω) atTop
        (𝓝 (P[u | addActionInvariantSigma γ P] ω)) := by
  let fM : ℕ → Ω → ℝ := fun M ω ↦ realClamp M (f ω)
  have hfM_meas : ∀ M, AEStronglyMeasurable (fM M) P := fun M ↦
    (continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
      hf.aestronglyMeasurable
  have hfM_tendsto : Tendsto (fun M ↦ eLpNorm (fM M - f) 1 P) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.one_ne_top (Eventually.of_forall hfM_meas)
      (memLp_one_iff_integrable.mpr hf) (C := 1)
      (Eventually.of_forall fun M ↦ Eventually.of_forall fun ω ↦ by
        simpa [Real.eNorm_eq_ofReal_abs] using
          ENNReal.ofReal_le_ofReal (abs_realClamp_sub_le M (f ω)))
      (Eventually.of_forall fun ω ↦ tendsto_realClamp (f ω))
  obtain ⟨M, hM_lt⟩ := ((ENNReal.tendsto_nhds_zero.mp hfM_tendsto) (ENNReal.ofReal (ε / 4))
    (ENNReal.ofReal_pos.mpr (by linarith))).exists
  have hfM_lp : MemLp (fM M) 2 P :=
    MemLp.of_bound (hfM_meas M) M (Eventually.of_forall fun ω ↦ abs_realClamp_le M (f ω))
  have hfM_int : Integrable (fM M) P := hfM_lp.integrable one_le_two
  have hM_int_lt : ∫ ω, |f ω - fM M ω| ∂P < ε / 2 := by
    have h_eq := ofReal_integral_abs_eq_eLpNorm_one (hf.sub hfM_int)
    rw [eLpNorm_sub_comm] at h_eq
    exact ((ENNReal.ofReal_le_ofReal_iff (by linarith)).mp (h_eq ▸ hM_lt)).trans_lt (by linarith)
  let u₀ : Lp ℝ 2 P := hfM_lp.toLp (fM M)
  have hdense : u₀ ∈ ((lpMeas ℝ ℝ (addActionInvariantSigma γ P) 2 P) ⊔
      coboundarySubmoduleL2 γ P).topologicalClosure := by
    rw [topologicalClosure_sup_coboundarySubmoduleL2_eq_top hγ]; trivial
  obtain ⟨u, hu_mem, hu_dist⟩ := Metric.mem_closure_iff.mp hdense (ε / 2) (half_pos hε)
  have hu_int : Integrable (u : Ω → ℝ) P := (Lp.memLp u).integrable one_le_two
  have h_l1_le_l2 : ∫ ω, |fM M ω - (u : Ω → ℝ) ω| ∂P ≤ dist u₀ u := by
    have hcongr : (fun ω ↦ |fM M ω - (u : Ω → ℝ) ω|) =ᵐ[P]
        fun ω ↦ |(u₀ : Ω → ℝ) ω - (u : Ω → ℝ) ω| :=
      (hfM_lp.coeFn_toLp.symm.sub (EventuallyEq.refl _ _)).mono fun _ hω ↦ congrArg abs hω
    have h1 := ofReal_integral_abs_eq_eLpNorm_one
      (((Lp.memLp u₀).sub (Lp.memLp u)).integrable one_le_two)
    have h2 : eLpNorm ((u₀ : Ω → ℝ) - (u : Ω → ℝ)) 1 P ≤
        eLpNorm ((u₀ : Ω → ℝ) - (u : Ω → ℝ)) 2 P := eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    have h3 : ENNReal.ofReal (dist u₀ u) = eLpNorm ((u₀ : Ω → ℝ) - (u : Ω → ℝ)) 2 P := by
      rw [Lp.dist_edist, Lp.edist_def,
        ENNReal.ofReal_toReal ((Lp.memLp u₀).sub (Lp.memLp u)).eLpNorm_lt_top.ne]
    rw [integral_congr_ae hcongr]
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp (h1.trans_le (h2.trans_eq h3.symm))
  refine ⟨u, hu_int, ?_, ae_tendsto_on_sup_coboundary hν_prob hν hγ hu_mem⟩
  calc ∫ ω, |f ω - (u : Ω → ℝ) ω| ∂P
      ≤ ∫ ω, (|f ω - fM M ω| + |fM M ω - (u : Ω → ℝ) ω|) ∂P :=
        integral_mono (hf.sub hu_int).abs ((hf.sub hfM_int).abs.add (hfM_int.sub hu_int).abs)
          fun _ ↦ abs_sub_le _ _ _
    _ = ∫ ω, |f ω - fM M ω| ∂P + ∫ ω, |fM M ω - (u : Ω → ℝ) ω| ∂P :=
        integral_add (hf.sub hfM_int).abs (hfM_int.sub hu_int).abs
    _ < ε / 2 + ε / 2 :=
        add_lt_add hM_int_lt (h_l1_le_l2.trans_lt (by simpa [dist_comm] using hu_dist))
    _ = ε := add_halves ε

/-- Normalized restrictions to an additive Følner sequence on $(G, \mu)$ are asymptotically
translation invariant. -/
theorem isAsymptoticallyAddInvariantMeasureSeq_of_isAddFoelner {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd G] {μ : Measure G} [μ.IsAddLeftInvariant]
    {T : ℕ → Set G} (hT : IsAddFoelner G μ atTop T) :
    IsAsymptoticallyAddInvariantMeasureSeq (fun n ↦ (μ (T n))⁻¹ • μ.restrict (T n)) := by
  intro g
  refine ⟨fun n ↦ (μ ((g +ᵥ T n) ∆ T n) / μ (T n)).toReal,
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hT.tendsto_meas_vadd_symmDiff g), ?_⟩
  filter_upwards [hT.eventually_measurableSet, hT.eventually_meas_ne_zero,
    hT.eventually_meas_ne_top] with n hn_meas hn_zero hn_top u hu_meas hu_bdd
  have hgT_eq : g +ᵥ T n = ((-g) + ·) ⁻¹' T n := by ext x; simp [mem_vadd_set_iff_neg_vadd_mem]
  have hgT_meas : MeasurableSet (g +ᵥ T n) := hgT_eq ▸ (measurable_const_add (-g)) hn_meas
  have hgT_meas_eq : μ (g +ᵥ T n) = μ (T n) := by rw [hgT_eq, measure_preimage_add]
  have h_shift : ∫ x in T n, u (x + g) ∂μ = ∫ y in g +ᵥ T n, u y ∂μ := by
    rw [← integral_indicator hn_meas, ← integral_indicator hgT_meas]
    have hfun : (fun x ↦ (T n).indicator (fun y ↦ u (y + g)) x) =
        fun x ↦ (g +ᵥ T n).indicator u (g + x) := by
      ext x; by_cases hx : x ∈ T n
      · simp [hx, show g + x ∈ g +ᵥ T n from ⟨x, hx, rfl⟩, add_comm]
      · simp [hx, show g + x ∉ g +ᵥ T n from fun ⟨_, hy, hyx⟩ ↦ hx (add_left_cancel hyx ▸ hy)]
    rw [hfun, integral_add_left_eq_self]
  have hu_int : ∀ s : Set G, μ s ≠ ∞ → IntegrableOn u s μ := fun s hs ↦ by
    have : IsFiniteMeasure (μ.restrict s) := ⟨by simp [hs.lt_top]⟩
    exact Integrable.of_bound hu_meas.aestronglyMeasurable 1 (Eventually.of_forall hu_bdd)
  have hdiff_le : |∫ y in g +ᵥ T n, u y ∂μ - ∫ x in T n, u x ∂μ| ≤
      (μ ((g +ᵥ T n) ∆ T n)).toReal := by
    rw [← integral_indicator hgT_meas, ← integral_indicator hn_meas,
      ← integral_sub ((integrable_indicator_iff hgT_meas).mpr (hu_int _ (hgT_meas_eq ▸ hn_top)))
        ((integrable_indicator_iff hn_meas).mpr (hu_int _ hn_top))]
    have hsym_meas : MeasurableSet ((g +ᵥ T n) ∆ T n) := hgT_meas.symmDiff hn_meas
    have hsym_lt : μ ((g +ᵥ T n) ∆ T n) < ∞ :=
      ((measure_mono symmDiff_subset_union).trans (measure_union_le _ _)).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hgT_meas_eq ▸ hn_top.lt_top, hn_top.lt_top⟩)
    calc |∫ y, ((g +ᵥ T n).indicator u y - (T n).indicator u y) ∂μ|
        ≤ ∫ y, |((g +ᵥ T n).indicator u y - (T n).indicator u y)| ∂μ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y ↦ (g +ᵥ T n).indicator u y - (T n).indicator u y)
      _ ≤ ∫ y, ((g +ᵥ T n) ∆ T n).indicator (1 : G → ℝ) y ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            ((integrable_indicator_iff hsym_meas).mpr (integrableOn_const hsym_lt.ne))
            (Eventually.of_forall fun y ↦ by
              by_cases h1 : y ∈ g +ᵥ T n <;> by_cases h2 : y ∈ T n <;>
                simp [Set.mem_symmDiff, h1, h2, hu_bdd y])
      _ = (μ ((g +ᵥ T n) ∆ T n)).toReal := by rw [integral_indicator hsym_meas]; simp [Measure.real]
  simp only [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
  rw [h_shift, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (ENNReal.toReal_pos hn_zero hn_top)),
    ENNReal.toReal_div, div_eq_mul_inv, mul_comm _ ((μ (T n)).toReal)⁻¹]
  exact mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr ENNReal.toReal_nonneg)

/-- **Følner $L^2$ Mean Ergodic Theorem**: every additive Følner sequence on $(G, \mu)$ is an $L^2$
mean averaging sequence of sets. -/
theorem isMeanAveragingSetSeq_of_isAddFoelner {G : Type v} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd G] {μ : Measure G} [μ.IsAddLeftInvariant]
    {T : ℕ → Set G} (hT : IsAddFoelner G μ atTop T) :
    IsMeanAveragingSetSeq.{u, v} μ T := by
  have hT_ev : ∀ᶠ n in atTop, MeasurableSet (T n) ∧ μ (T n) ≠ 0 ∧ μ (T n) ≠ ∞ :=
    hT.eventually_measurableSet.and (hT.eventually_meas_ne_zero.and hT.eventually_meas_ne_top)
  exact (isMeanAveragingSetSeq_iff_measureSeq hT_ev).mpr
    ((isAsymptoticallyAddInvariantMeasureSeq_of_isAddFoelner hT).isMeanAveragingMeasureSeq
      (hT_ev.mono fun _ hn ↦ isProbabilityMeasure_inv_smul_restrict hn.2.1 hn.2.2))

end CoboundaryDecomposition

end MeanErgodic

/-! ### 4. Concrete `[Nontrivial]` Witnesses and Hypothesis Sharpness -/

section Witnesses

/-- Uniform probability measure on `Fin 2`. -/
@[expose] noncomputable def finTwoFlipProb : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count

lemma finTwoFlipProb_def :
    finTwoFlipProb = (2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 2)) := rfl

@[expose] instance instIsProbabilityMeasureFinTwoFlipProb : IsProbabilityMeasure finTwoFlipProb :=
  ⟨by
    rw [finTwoFlipProb, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- Parity-flip action of `ℤ` on `Fin 2`. -/
@[expose] def finTwoFlipAction : ℤ → Fin 2 → Fin 2 := fun k x ↦ if Even k then x else x + 1

@[grind =] lemma finTwoFlipAction_apply (k : ℤ) (x : Fin 2) :
    finTwoFlipAction k x = if Even k then x else x + 1 := rfl

/-- The parity-flip action on `(Fin 2, finTwoFlipProb)` is jointly measurable and preserves
`finTwoFlipProb`. -/
theorem isMeasurePreservingAddAction_finTwoFlip :
    IsMeasurePreservingAddAction finTwoFlipAction finTwoFlipProb := by
  refine ⟨fun x ↦ by simp [finTwoFlipAction_apply], fun k l x ↦ ?_, measurable_of_countable _,
    fun k ↦ ⟨measurable_of_finite _, ?_⟩⟩
  · by_cases hk : Even k <;> by_cases hl : Even l <;> fin_cases x <;>
      simp [finTwoFlipAction_apply, Int.even_add, hk, hl]
  · rw [finTwoFlipProb, Measure.map_smul _ (measurable_of_finite _).aemeasurable]
    congr 1; ext s hs
    have hm : Measurable (finTwoFlipAction k) := measurable_of_finite _
    rw [Measure.map_apply hm hs, Measure.count_apply (hs.preimage hm), Measure.count_apply hs]
    let e : Fin 2 ≃ Fin 2 := Equiv.addRight (if Even k then (0 : Fin 2) else 1)
    have hfun : finTwoFlipAction k = e := by
      ext x; by_cases hk : Even k <;> simp [finTwoFlipAction_apply, e, hk]
    rw [hfun, ← e.injective.encard_image, e.surjective.image_preimage]

/-- The parity-flip action on `(Fin 2, finTwoFlipProb)` is metrically transitive (ergodic). -/
theorem isErgodicAddAction_finTwoFlip :
    IsErgodicAddAction finTwoFlipAction finTwoFlipProb := by
  rw [isErgodicAddAction_iff]; intro s _ hinv
  have h_empty : s ∆ (finTwoFlipAction 1 ⁻¹' s) = ∅ := by
    by_contra hne; obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.mp hne
    have hpos : 0 < finTwoFlipProb (s ∆ (finTwoFlipAction 1 ⁻¹' s)) :=
      lt_of_lt_of_le (by simp [finTwoFlipProb]) (measure_mono (singleton_subset_iff.mpr hx))
    exact hpos.ne' (hinv 1)
  have h01 : (0 : Fin 2) ∈ s ↔ (1 : Fin 2) ∈ s := by
    simpa [finTwoFlipAction_apply] using Set.ext_iff.mp (symmDiff_eq_empty.mp h_empty) 0
  by_cases h0 : (0 : Fin 2) ∈ s
  · right; have huniv : sᶜ = ∅ := by ext x; fin_cases x <;> simp [h0, h01.mp h0]
    simp [huniv]
  · left; have hemp : s = ∅ := by ext x; fin_cases x <;> simp [h0, mt h01.mpr h0]
    simp [hemp]

/-- The parity-flip action on `(Fin 2, finTwoFlipProb)` is wide-sense ergodic. -/
theorem isWideSenseErgodicAddAction_finTwoFlip :
    IsWideSenseErgodicAddAction finTwoFlipAction finTwoFlipProb :=
  (isErgodicAddAction_iff_isWideSenseErgodicAddAction
    isMeasurePreservingAddAction_finTwoFlip.quasiMeasurePreserving).mp
    isErgodicAddAction_finTwoFlip

/-- The trivial `ℤ`-action on `(Fin 2, finTwoFlipProb)` is not metrically transitive. -/
theorem not_isErgodicAddAction_trivial_finTwoFlip :
    ¬ IsErgodicAddAction (fun (_ : ℤ) (x : Fin 2) ↦ x) finTwoFlipProb := by
  intro herg
  rcases isErgodicAddAction_iff.mp herg (measurableSet_singleton (1 : Fin 2))
    (fun _ ↦ by simp) with h0 | h1
  · simp [finTwoFlipProb] at h0
  · have hcompl : ({1} : Set (Fin 2))ᶜ = {0} := by ext x; fin_cases x <;> simp
    simp [hcompl, finTwoFlipProb] at h1

/-- The trivial `ℤ`-action on `(Fin 2, finTwoFlipProb)` is not wide-sense ergodic. -/
theorem not_isWideSenseErgodicAddAction_trivial_finTwoFlip :
    ¬ IsWideSenseErgodicAddAction (fun (_ : ℤ) (x : Fin 2) ↦ x) finTwoFlipProb :=
  fun hwse ↦ not_isErgodicAddAction_trivial_finTwoFlip
    ((isErgodicAddAction_iff_isWideSenseErgodicAddAction
      (fun _ ↦ QuasiMeasurePreserving.id finTwoFlipProb)).mpr hwse)

/-- Expanding `[0, n + 1)` intervals form an additive Følner sequence on `(ℤ, Measure.count)`. -/
theorem isAddFoelner_int_Ico :
    IsAddFoelner ℤ Measure.count atTop (fun n : ℕ ↦ Set.Ico (0 : ℤ) (n + 1)) := by
  have heq : (fun n : ℕ ↦ Set.Ico (0 : ℤ) (n + 1)) =
      fun n : ℕ ↦ (Finset.Icc 0 (n : ℤ) : Set ℤ) := by
    ext n x; simp only [Finset.coe_Icc, mem_Ico, mem_Icc]; omega
  rw [heq]; exact TauCeti.isAddFoelner_int_Icc

/-- Expanding `[0, n + 1)` intervals are $L^2$ mean averaging on `(ℤ, Measure.count)`. -/
theorem isMeanAveragingSetSeq_int_Ico :
    IsMeanAveragingSetSeq.{u, 0} Measure.count (fun n : ℕ ↦ Set.Ico (0 : ℤ) (n + 1)) :=
  isMeanAveragingSetSeq_of_isAddFoelner isAddFoelner_int_Ico

/-- Uniform distributions on `[0, n + 1)` are $L^2$ mean averaging on `ℤ`. -/
theorem isMeanAveragingMeasureSeq_int_Ico :
    IsMeanAveragingMeasureSeq.{u, 0}
      (fun n : ℕ ↦ (Measure.count (Set.Ico (0 : ℤ) (n + 1)))⁻¹ •
        Measure.count.restrict (Set.Ico (0 : ℤ) (n + 1))) :=
  (isMeanAveragingSetSeq_iff_measureSeq <| isAddFoelner_int_Ico.eventually_measurableSet.and
    (isAddFoelner_int_Ico.eventually_meas_ne_zero.and
      isAddFoelner_int_Ico.eventually_meas_ne_top)).mp isMeanAveragingSetSeq_int_Ico

/-- The constant Dirac sequence `ν n = Measure.dirac 0` on `ℤ` fails $L^2$ mean averaging. -/
theorem not_isMeanAveragingMeasureSeq_dirac_zero :
    ¬ IsMeanAveragingMeasureSeq.{0, 0} (fun _ : ℕ ↦ Measure.dirac (0 : ℤ)) := by
  intro hmean
  let f : Fin 2 → ℝ := fun x ↦ if x = 1 then 1 else 0
  have hf_lp : MemLp f 2 finTwoFlipProb := MemLp.of_bound
    (measurable_of_finite _).aestronglyMeasurable 1 <|
    Eventually.of_forall fun x ↦ by fin_cases x <;> simp [f]
  have hint_eq : ∫ x, f x ∂finTwoFlipProb = (1 : ℝ) / 2 := by
    rw [finTwoFlipProb, integral_smul_measure, smul_eq_mul, integral_count]; simp [f]
  have hce : finTwoFlipProb[f | addActionInvariantSigma finTwoFlipAction finTwoFlipProb] =ᵐ[
      finTwoFlipProb] fun _ ↦ (1 : ℝ) / 2 := by
    simpa [hint_eq] using isErgodicAddAction_finTwoFlip.condExp_ae_eq_integral
      (hf_lp.integrable one_le_two)
  have havg : ∀ x : Fin 2,
      addActionMeasureAvg (Measure.dirac (0 : ℤ)) finTwoFlipAction f x = f x := fun x ↦ by
    rw [addActionMeasureAvg_dirac 0 _ _ _ (measurable_of_countable _).stronglyMeasurable,
      finTwoFlipAction_apply]; simp
  have hlow : ∀ _n : ℕ, ENNReal.ofReal (1 / 2) ≤ eLpNorm (fun ω ↦ addActionMeasureAvg
      (Measure.dirac (0 : ℤ)) finTwoFlipAction f ω - finTwoFlipProb[f | addActionInvariantSigma
      finTwoFlipAction finTwoFlipProb] ω) 2 finTwoFlipProb := fun _ ↦ by
    rw [show ENNReal.ofReal (1 / 2) = eLpNorm (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 2 finTwoFlipProb by
      rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero finTwoFlipProb)]
      simp [Real.eNorm_eq_ofReal_abs]]
    refine eLpNorm_mono_ae aestronglyMeasurable_const ?_
    filter_upwards [hce] with ω hω; rw [havg ω, hω]; fin_cases ω <;> simp [f]; norm_num
  have hzero : ENNReal.ofReal (1 / 2) ≤ 0 :=
    ge_of_tendsto (hmean.2 finTwoFlipProb finTwoFlipAction isMeasurePreservingAddAction_finTwoFlip
      f hf_lp) (Eventually.of_forall hlow)
  norm_num at hzero

/-- The constant singleton sequence `S n = {0}` on `(ℤ, Measure.count)` fails $L^2$ mean
averaging. -/
theorem not_isMeanAveragingSetSeq_int_singleton_zero :
    ¬ IsMeanAveragingSetSeq.{0, 0} Measure.count (fun _ : ℕ ↦ ({0} : Set ℤ)) := fun hmean ↦
  not_isMeanAveragingMeasureSeq_dirac_zero <|
    (show (fun _ : ℕ ↦ (Measure.count ({0} : Set ℤ))⁻¹ •
        Measure.count.restrict ({0} : Set ℤ)) = fun _ : ℕ ↦ Measure.dirac (0 : ℤ) by
      ext _ _; simp) ▸
      (isMeanAveragingSetSeq_iff_measureSeq <| Eventually.of_forall fun _ ↦
        ⟨measurableSet_singleton 0, by simp,
          by rw [Measure.count_singleton]; exact ENNReal.one_ne_top⟩).mp hmean

end Witnesses

end PaperLib.MeasureTheory
