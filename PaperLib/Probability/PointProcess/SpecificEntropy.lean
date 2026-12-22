module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.Measure.Measurability
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Window Relative Entropy and Specific Relative Entropy Rate of Random Measures

This module develops finite-window relative entropy and asymptotic specific relative entropy per
unit reference volume for random-measure laws on an arbitrary measurable space, together with exact
Kullback–Leibler divergence formulas for scalar Poisson laws, finite Poisson sampling laws, and
rescaled sigma-finite Poisson random-measure laws.

## Main declarations

- `MeasureTheory.Measure.poissonLaw_congr`, `MeasureTheory.Measure.map_restrict_poissonLaw`:
  intensity congruence and identification of restricted canonical Poisson laws with
  `(Λ.restrict W).finitePoissonLawOf`.
- `ProbabilityTheory.windowRelativeEntropy`, `ProbabilityTheory.specificRelativeEntropy`: window
  and asymptotic specific relative entropy of random-measure laws.
- `ProbabilityTheory.windowRelativeEntropy_eq_zero_iff`,
  `ProbabilityTheory.windowRelativeEntropy_mono`,
  `ProbabilityTheory.windowRelativeEntropy_union_eq_klDiv_map_prod`,
  `ProbabilityTheory.windowRelativeEntropy_union_of_indepFun`,
  `ProbabilityTheory.windowRelativeEntropy_biUnion_of_iIndepFun`,
  `ProbabilityTheory.specificRelativeEntropy_eq_of_tendsto`: definiteness, monotonicity, disjoint
  independent additivity, and limit evaluation.
- `ProbabilityTheory.klDiv_poissonMeasure`, `ProbabilityTheory.klDiv_finitePoissonLaw`,
  `ProbabilityTheory.klDiv_finitePoissonLawOf`,
  `ProbabilityTheory.windowRelativeEntropy_poissonLaw_smul`,
  `ProbabilityTheory.specificRelativeEntropy_poissonLaw_smul`: exact Poisson Kullback–Leibler and
  specific relative entropy formulas, plus nontrivial real-line witnesses.
-/

public section

noncomputable section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- Canonical sigma-finite Poisson laws depend only on the intensity measure, not on the choice of
`SigmaFinite` instance. -/
theorem poissonLaw_congr {Λ₁ Λ₂ : Measure X} [SigmaFinite Λ₁] [SigmaFinite Λ₂]
    (h : Λ₁ = Λ₂) : Λ₁.poissonLaw = Λ₂.poissonLaw := by
  have heq := map_eq_of_laplaceFunctional_eq (P := Λ₁.poissonLaw) (Q := Λ₂.poissonLaw)
    measurable_id.aemeasurable measurable_id.aemeasurable fun _ hf ↦ by
      rw [laplaceFunctional_poissonLaw _ hf, laplaceFunctional_poissonLaw _ hf, h]
  simpa only [map_id] using heq

/-- Scaling a sigma-finite intensity by `1 : ℝ≥0` leaves `Measure.poissonLaw` unchanged. -/
theorem poissonLaw_one_smul (μ : Measure X) [SigmaFinite μ] :
    ((1 : ℝ≥0) • μ).poissonLaw = μ.poissonLaw := poissonLaw_congr (one_smul _ _)

/-- Scaling a sigma-finite intensity by `0 : ℝ≥0` yields `(0 : Measure X).poissonLaw`. -/
theorem poissonLaw_zero_smul (μ : Measure X) [SigmaFinite μ] :
    ((0 : ℝ≥0) • μ).poissonLaw = (0 : Measure X).poissonLaw := poissonLaw_congr (zero_smul _ _)

/-- Pushing `Λ.poissonLaw` forward along restriction to a measurable window `W` of finite `Λ`-mass
yields the normalized finite Poisson sampling law `(Λ.restrict W).finitePoissonLawOf`. -/
theorem map_restrict_poissonLaw (Λ : Measure X) [SigmaFinite Λ] {W : Set X}
    (hW : MeasurableSet W) (hfin : Λ W ≠ ∞) :
    Λ.poissonLaw.map (fun ν ↦ ν.restrict W) = (Λ.restrict W).finitePoissonLawOf := by
  let : IsFiniteMeasure (Λ.restrict W) := isFiniteMeasure_restrict.mpr hfin
  let : IsProbabilityMeasure (Λ.poissonLaw.map fun ν ↦ ν.restrict W) :=
    (isProbabilityMeasure_map_iff (measurable_restrict hW).aemeasurable).mpr inferInstance
  have heq := map_eq_of_laplaceFunctional_eq (P := Λ.poissonLaw.map fun ν ↦ ν.restrict W)
    (Q := (Λ.restrict W).finitePoissonLawOf) measurable_id.aemeasurable
    measurable_id.aemeasurable fun f hf ↦ by
      rw [laplaceFunctional_map _ (measurable_restrict hW) measurable_id hf,
        show (id ∘ fun ν : Measure X ↦ ν.restrict W) = fun ν ↦ ν.restrict W from rfl,
        laplaceFunctional_restrict _ _ hW]
      change Λ.poissonLaw.laplaceFunctional id (W.indicator f) = _
      rw [laplaceFunctional_poissonLaw Λ (hf.indicator hW),
        laplaceFunctional_finitePoissonLawOf _ hf]
      congr 2; rw [← lintegral_indicator hW]
      exact lintegral_congr fun x ↦ by by_cases hx : x ∈ W <;> simp [hx]
  simpa only [map_id] using heq

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### Window relative entropy and specific relative entropy -/

section General

variable {X : Type*} [MeasurableSpace X]

/-- The **window relative entropy** of `Q₁` with respect to `Q₂` on `W : Set X`, defined as the
Kullback–Leibler divergence between their pushforwards under `ν ↦ ν.restrict W`. -/
def windowRelativeEntropy (W : Set X) (Q₁ Q₂ : Measure (Measure X)) : ℝ≥0∞ :=
  klDiv (Q₁.map fun ν ↦ ν.restrict W) (Q₂.map fun ν ↦ ν.restrict W)

/-- Defining equation for `ProbabilityTheory.windowRelativeEntropy`. -/
theorem windowRelativeEntropy_def (W : Set X) (Q₁ Q₂ : Measure (Measure X)) :
    windowRelativeEntropy W Q₁ Q₂ =
      klDiv (Q₁.map fun ν ↦ ν.restrict W) (Q₂.map fun ν ↦ ν.restrict W) := (rfl)

/-- The window relative entropy of any finite random-measure law with respect to itself vanishes. -/
@[simp, grind =]
theorem windowRelativeEntropy_self (W : Set X) (Q : Measure (Measure X)) [IsFiniteMeasure Q] :
    windowRelativeEntropy W Q Q = 0 := by rw [windowRelativeEntropy_def, klDiv_self]

/-- On the empty window, restriction collapses every probability law on `Measure X` to `dirac 0`,
so the window relative entropy vanishes. -/
@[simp, grind =]
theorem windowRelativeEntropy_empty (Q₁ Q₂ : Measure (Measure X))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] :
    windowRelativeEntropy ∅ Q₁ Q₂ = 0 := by
  have hres : (fun ν : Measure X ↦ ν.restrict ∅) = fun _ ↦ (0 : Measure X) := by ext ν; simp
  rw [windowRelativeEntropy_def, hres, Measure.map_const, Measure.map_const]; simp

/-- On the whole space `univ`, window relative entropy coincides with the full Kullback–Leibler
divergence `klDiv Q₁ Q₂`. -/
@[simp, grind =]
theorem windowRelativeEntropy_univ (Q₁ Q₂ : Measure (Measure X)) :
    windowRelativeEntropy univ Q₁ Q₂ = klDiv Q₁ Q₂ := by
  have hres : (fun ν : Measure X ↦ ν.restrict univ) = id := by ext ν; simp
  rw [windowRelativeEntropy_def, hres, Measure.map_id, Measure.map_id]

/-- For a measurable window `W` and finite `Q₂`, the window relative entropy of the zero measure
with respect to `Q₂` equals the total mass `Q₂ univ`. -/
@[simp, grind =]
theorem windowRelativeEntropy_zero_left {W : Set X} (Q₂ : Measure (Measure X))
    [IsFiniteMeasure Q₂] (hW : MeasurableSet W) :
    windowRelativeEntropy W 0 Q₂ = Q₂ univ := by
  rw [windowRelativeEntropy_def, Measure.map_zero, klDiv_zero_left,
    Measure.map_apply (Measure.measurable_restrict hW) .univ]; simp

/-- For a measurable window `W` and nonzero `Q₁`, the window relative entropy of `Q₁` with respect
to the zero measure is `∞`. -/
@[simp, grind =]
theorem windowRelativeEntropy_zero_right {W : Set X} (Q₁ : Measure (Measure X))
    [NeZero Q₁] (hW : MeasurableSet W) :
    windowRelativeEntropy W Q₁ 0 = ∞ := by
  have hne : Q₁.map (fun ν ↦ ν.restrict W) ≠ 0 := fun h0 ↦ by
    have huniv := congrArg (fun M : Measure (Measure X) ↦ M univ) h0
    rw [Measure.map_apply (Measure.measurable_restrict hW) .univ, preimage_univ,
      FunLike.coe_zero, Pi.zero_apply, Measure.measure_univ_eq_zero] at huniv
    exact NeZero.ne Q₁ huniv
  let : NeZero (Q₁.map fun ν ↦ ν.restrict W) := ⟨hne⟩
  rw [windowRelativeEntropy_def, Measure.map_zero, klDiv_zero_right]

/-- The **specific relative entropy** of `Q₁` with respect to `Q₂` along windows `W : ℕ → Set X`
relative to `μ : Measure X`, defined as `limsup_{n → ∞} windowRelativeEntropy (W n) Q₁ Q₂ / μ (W n)`
in `ℝ≥0∞`. -/
def specificRelativeEntropy (μ : Measure X) (W : ℕ → Set X) (Q₁ Q₂ : Measure (Measure X)) : ℝ≥0∞ :=
  limsup (fun n ↦ windowRelativeEntropy (W n) Q₁ Q₂ / μ (W n)) atTop

/-- Defining equation for `ProbabilityTheory.specificRelativeEntropy`. -/
theorem specificRelativeEntropy_def (μ : Measure X) (W : ℕ → Set X) (Q₁ Q₂ : Measure (Measure X)) :
    specificRelativeEntropy μ W Q₁ Q₂ =
      limsup (fun n ↦ windowRelativeEntropy (W n) Q₁ Q₂ / μ (W n)) atTop := (rfl)

/-- The specific relative entropy of any finite random-measure law with respect to itself vanishes
along every window sequence and reference measure. -/
@[simp, grind =]
theorem specificRelativeEntropy_self (μ : Measure X) (W : ℕ → Set X)
    (Q : Measure (Measure X)) [IsFiniteMeasure Q] :
    specificRelativeEntropy μ W Q Q = 0 := by simp [specificRelativeEntropy_def]

/-- Along the constant empty window sequence, the specific relative entropy between any two
probability laws on `Measure X` vanishes. -/
@[simp, grind =]
theorem specificRelativeEntropy_const_empty (μ : Measure X)
    (Q₁ Q₂ : Measure (Measure X)) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] :
    specificRelativeEntropy μ (fun _ ↦ ∅) Q₁ Q₂ = 0 := by simp [specificRelativeEntropy_def]

/-! ### Window monotonicity, disjoint independent additivity, and limit characterization -/

/-- For finite random-measure laws `Q₁, Q₂`, the window relative entropy on `W` vanishes if and
only if `Q₁` and `Q₂` have identical restricted laws on `W`. -/
theorem windowRelativeEntropy_eq_zero_iff {W : Set X} {Q₁ Q₂ : Measure (Measure X)}
    [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂] :
    windowRelativeEntropy W Q₁ Q₂ = 0 ↔
      Q₁.map (fun ν ↦ ν.restrict W) = Q₂.map (fun ν ↦ ν.restrict W) := by
  rw [windowRelativeEntropy_def, klDiv_eq_zero_iff]

/-- **Window monotonicity of relative entropy.** Enlarging a measurable observation window from
`W₁` to `W₂` (`W₁ ⊆ W₂`) cannot decrease window relative entropy between finite random-measure
laws. -/
theorem windowRelativeEntropy_mono {W₁ W₂ : Set X} {Q₁ Q₂ : Measure (Measure X)}
    [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂]
    (hW₁ : MeasurableSet W₁) (hW₂ : MeasurableSet W₂) (hsub : W₁ ⊆ W₂) :
    windowRelativeEntropy W₁ Q₁ Q₂ ≤ windowRelativeEntropy W₂ Q₁ Q₂ := by
  have hcomp : ((fun ν : Measure X ↦ ν.restrict W₁) ∘ fun ν : Measure X ↦ ν.restrict W₂) =
      fun ν : Measure X ↦ ν.restrict W₁ := by
    ext ν A hA; rw [Function.comp_apply, Measure.restrict_restrict hW₁, inter_eq_left.mpr hsub]
  rw [windowRelativeEntropy_def, windowRelativeEntropy_def, ← hcomp,
    ← Measure.map_map (Measure.measurable_restrict hW₁) (Measure.measurable_restrict hW₂),
    ← Measure.map_map (Measure.measurable_restrict hW₁) (Measure.measurable_restrict hW₂)]
  exact klDiv_map_le _ _ (Measure.measurable_restrict hW₁)

/-- For disjoint measurable windows `W₁` and `W₂` and finite random-measure laws `Q₁, Q₂`, the
window relative entropy on `W₁ ∪ W₂` equals the Kullback–Leibler divergence between the joint pair
pushforwards along `ν ↦ (ν.restrict W₁, ν.restrict W₂)`. -/
theorem windowRelativeEntropy_union_eq_klDiv_map_prod {W₁ W₂ : Set X}
    {Q₁ Q₂ : Measure (Measure X)} [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂]
    (hW₁ : MeasurableSet W₁) (hW₂ : MeasurableSet W₂) (hdisj : Disjoint W₁ W₂) :
    windowRelativeEntropy (W₁ ∪ W₂) Q₁ Q₂ =
      klDiv (Q₁.map fun ν ↦ (ν.restrict W₁, ν.restrict W₂))
        (Q₂.map fun ν ↦ (ν.restrict W₁, ν.restrict W₂)) := by
  let Φ : Measure X → Measure X × Measure X := fun ν ↦ (ν.restrict W₁, ν.restrict W₂)
  let addMeas : Measure X × Measure X → Measure X := fun p ↦ p.1 + p.2
  have hΦ : Measurable Φ :=
    (Measure.measurable_restrict hW₁).prodMk (Measure.measurable_restrict hW₂)
  have hW₁₂ : Measurable fun ν : Measure X ↦ ν.restrict (W₁ ∪ W₂) :=
    Measure.measurable_restrict (hW₁.union hW₂)
  have hsum_comp : addMeas ∘ Φ = fun ν : Measure X ↦ ν.restrict (W₁ ∪ W₂) :=
    funext fun _ ↦ (Measure.restrict_union hdisj hW₂).symm
  have hpair_comp : (Φ ∘ fun ν : Measure X ↦ ν.restrict (W₁ ∪ W₂)) = Φ := funext fun ν ↦ by
    dsimp only [Function.comp_apply, Φ]
    exact Prod.ext (by rw [Measure.restrict_restrict hW₁, inter_eq_left.mpr subset_union_left])
      (by rw [Measure.restrict_restrict hW₂, inter_eq_left.mpr subset_union_right])
  rw [windowRelativeEntropy_def]
  change _ = klDiv (Q₁.map Φ) (Q₂.map Φ)
  refine le_antisymm ?_ ?_
  · rw [← hsum_comp, ← Measure.map_map measurable_add hΦ, ← Measure.map_map measurable_add hΦ]
    exact klDiv_map_le _ _ measurable_add
  · rw [← hpair_comp, ← Measure.map_map hΦ hW₁₂, ← Measure.map_map hΦ hW₁₂]
    exact klDiv_map_le _ _ hΦ

/-- **Binary disjoint independent additivity of window relative entropy.** If `W₁` and `W₂` are
disjoint measurable windows and `ν ↦ ν.restrict W₁` and `ν ↦ ν.restrict W₂` are independent under
both probability laws `Q₁` and `Q₂`, then window relative entropy is additive over `W₁ ∪ W₂`. -/
theorem windowRelativeEntropy_union_of_indepFun {W₁ W₂ : Set X}
    {Q₁ Q₂ : Measure (Measure X)} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hW₁ : MeasurableSet W₁) (hW₂ : MeasurableSet W₂) (hdisj : Disjoint W₁ W₂)
    (hind₁ : IndepFun (fun ν : Measure X ↦ ν.restrict W₁) (fun ν ↦ ν.restrict W₂) Q₁)
    (hind₂ : IndepFun (fun ν : Measure X ↦ ν.restrict W₁) (fun ν ↦ ν.restrict W₂) Q₂) :
    windowRelativeEntropy (W₁ ∪ W₂) Q₁ Q₂ =
      windowRelativeEntropy W₁ Q₁ Q₂ + windowRelativeEntropy W₂ Q₁ Q₂ := by
  have hm₁ : Measurable fun ν : Measure X ↦ ν.restrict W₁ := Measure.measurable_restrict hW₁
  have hm₂ : Measurable fun ν : Measure X ↦ ν.restrict W₂ := Measure.measurable_restrict hW₂
  let : IsProbabilityMeasure (Q₁.map fun ν ↦ ν.restrict W₁) :=
    (Measure.isProbabilityMeasure_map_iff hm₁.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (Q₁.map fun ν ↦ ν.restrict W₂) :=
    (Measure.isProbabilityMeasure_map_iff hm₂.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (Q₂.map fun ν ↦ ν.restrict W₂) :=
    (Measure.isProbabilityMeasure_map_iff hm₂.aemeasurable).mpr inferInstance
  rw [windowRelativeEntropy_union_eq_klDiv_map_prod hW₁ hW₂ hdisj,
    (indepFun_iff_map_prod_eq_prod_map_map hm₁.aemeasurable hm₂.aemeasurable).mp hind₁,
    (indepFun_iff_map_prod_eq_prod_map_map hm₁.aemeasurable hm₂.aemeasurable).mp hind₂,
    TauCeti.klDiv_prod_prod, ← windowRelativeEntropy_def, ← windowRelativeEntropy_def]

private lemma disjoint_biUnion_of_insert {α ι : Type*} [DecidableEq ι] {a : ι} {t : Finset ι}
    (hat : a ∉ t) {A : ι → Set α}
    (hdisj : ((insert a t : Finset ι) : Set ι).PairwiseDisjoint A) :
    Disjoint (A a) (⋃ i ∈ t, A i) :=
  disjoint_iUnion₂_right.mpr fun _ hi ↦
    hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi) fun hai ↦ hat (hai ▸ hi)

private lemma restrict_biUnion_finset_eq_sum {ι : Type*} (s : Finset ι) {A : ι → Set X}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (hdisj : (s : Set ι).PairwiseDisjoint A)
    (ν : Measure X) : ν.restrict (⋃ i ∈ s, A i) = ∑ i ∈ s, ν.restrict (A i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hAt : ∀ i ∈ t, MeasurableSet (A i) := fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biUnion_insert,
      Measure.restrict_union (disjoint_biUnion_of_insert hat hdisj) (t.measurableSet_biUnion hAt),
      ih hAt (hdisj.subset (Finset.subset_insert a t)), Finset.sum_insert hat]

private lemma indepFun_restrict_union_of_iIndepFun_insert {ι : Type*} [DecidableEq ι]
    {a : ι} {t : Finset ι} (hat : a ∉ t) {A : ι → Set X} {Q : Measure (Measure X)}
    (hA : ∀ i ∈ insert a t, MeasurableSet (A i))
    (hdisj : ((insert a t : Finset ι) : Set ι).PairwiseDisjoint A)
    (hind : iIndepFun (fun (i : ↥(insert a t)) (ν : Measure X) ↦ ν.restrict (A i.val)) Q) :
    IndepFun (fun ν : Measure X ↦ ν.restrict (A a))
      (fun ν : Measure X ↦ ν.restrict (⋃ i ∈ t, A i)) Q := by
  let aSub : ↥(insert a t) := ⟨a, Finset.mem_insert_self a t⟩
  let emb : ↥t ↪ ↥(insert a t) :=
    ⟨fun j ↦ ⟨j.val, Finset.mem_insert_of_mem j.property⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let S₁ : Finset ↥(insert a t) := {aSub}
  let S₂ : Finset ↥(insert a t) := t.attach.map emb
  have hST : Disjoint S₁ S₂ := Finset.disjoint_singleton_left.mpr fun hmem ↦ by
    rcases Finset.mem_map.mp hmem with ⟨⟨j, hj⟩, _, hjeq⟩
    exact hat ((Subtype.mk.inj hjeq) ▸ hj)
  have hpair :=
    hind.indepFun_finset S₁ S₂ hST fun i ↦ Measure.measurable_restrict (hA i.val i.property)
  let evalLeft : (↥S₁ → Measure X) → Measure X :=
    fun u ↦ u ⟨aSub, Finset.mem_singleton_self aSub⟩
  let sumRight : (↥S₂ → Measure X) → Measure X := fun u ↦ ∑ j : ↥S₂, u j
  have hsum_meas : Measurable sumRight :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
  have hcomp := hpair.comp (show Measurable evalLeft from measurable_pi_apply _) hsum_meas
  have hleft : (evalLeft ∘ fun (ν : Measure X) (j : ↥S₁) ↦ ν.restrict (A j.val.val)) =
      fun ν : Measure X ↦ ν.restrict (A a) := rfl
  have hright : (sumRight ∘ fun (ν : Measure X) (j : ↥S₂) ↦ ν.restrict (A j.val.val)) =
      fun ν : Measure X ↦ ν.restrict (⋃ i ∈ t, A i) := funext fun ν ↦ by
    simp only [Function.comp_apply, sumRight]
    rw [restrict_biUnion_finset_eq_sum t (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))
      (hdisj.subset (Finset.subset_insert a t)) ν, ← Finset.sum_attach t]
    exact (Finset.sum_coe_sort S₂ fun x : ↥(insert a t) ↦ ν.restrict (A x.val)).trans
      (Finset.sum_map t.attach emb fun x ↦ ν.restrict (A x.val))
  rwa [hleft, hright] at hcomp

/-- **Finite pairwise-disjoint independent additivity of window relative entropy.** Over any finite
family `I : Finset ι` of pairwise disjoint measurable windows whose restrictions are mutually
independent under both probability laws `Q₁` and `Q₂`, window relative entropy over `⋃ i ∈ I, A i`
equals the sum of the individual window relative entropies. -/
theorem windowRelativeEntropy_biUnion_of_iIndepFun {ι : Type*} (I : Finset ι) {A : ι → Set X}
    {Q₁ Q₂ : Measure (Measure X)} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hA : ∀ i ∈ I, MeasurableSet (A i)) (hdisj : (I : Set ι).PairwiseDisjoint A)
    (hind₁ : iIndepFun (fun (i : ↥I) (ν : Measure X) ↦ ν.restrict (A i.val)) Q₁)
    (hind₂ : iIndepFun (fun (i : ↥I) (ν : Measure X) ↦ ν.restrict (A i.val)) Q₂) :
    windowRelativeEntropy (⋃ i ∈ I, A i) Q₁ Q₂ =
      ∑ i ∈ I, windowRelativeEntropy (A i) Q₁ Q₂ := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hAt : ∀ i ∈ t, MeasurableSet (A i) := fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    let incl : ↥t → ↥(insert a t) := fun j ↦ ⟨j.val, Finset.mem_insert_of_mem j.property⟩
    have hincl : Injective incl := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    rw [Finset.set_biUnion_insert,
      windowRelativeEntropy_union_of_indepFun (hA a (Finset.mem_insert_self a t))
        (t.measurableSet_biUnion hAt) (disjoint_biUnion_of_insert hat hdisj)
        (indepFun_restrict_union_of_iIndepFun_insert hat hA hdisj hind₁)
        (indepFun_restrict_union_of_iIndepFun_insert hat hA hdisj hind₂),
      ih hAt (hdisj.subset (Finset.subset_insert a t))
        (hind₁.precomp hincl) (hind₂.precomp hincl), Finset.sum_insert hat]

/-- Finite-index specialization of `windowRelativeEntropy_biUnion_of_iIndepFun` on a `Fintype`
index type `ι`. -/
theorem windowRelativeEntropy_iUnion_of_iIndepFun {ι : Type*} [Fintype ι] {A : ι → Set X}
    {Q₁ Q₂ : Measure (Measure X)} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hA : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Disjoint on A))
    (hind₁ : iIndepFun (fun i (ν : Measure X) ↦ ν.restrict (A i)) Q₁)
    (hind₂ : iIndepFun (fun i (ν : Measure X) ↦ ν.restrict (A i)) Q₂) :
    windowRelativeEntropy (⋃ i, A i) Q₁ Q₂ =
      ∑ i, windowRelativeEntropy (A i) Q₁ Q₂ := by
  simpa using windowRelativeEntropy_biUnion_of_iIndepFun Finset.univ (fun i _ ↦ hA i)
    (fun _ _ _ _ hij ↦ hdisj hij)
    (hind₁.precomp Subtype.val_injective) (hind₂.precomp Subtype.val_injective)

/-- Whenever `windowRelativeEntropy (W n) Q₁ Q₂ / μ (W n)` converges to `h` in `ℝ≥0∞`, the specific
relative entropy `specificRelativeEntropy μ W Q₁ Q₂` equals `h`. -/
theorem specificRelativeEntropy_eq_of_tendsto {μ : Measure X} {W : ℕ → Set X}
    {Q₁ Q₂ : Measure (Measure X)} {h : ℝ≥0∞}
    (htend : Tendsto (fun n ↦ windowRelativeEntropy (W n) Q₁ Q₂ / μ (W n)) atTop (𝓝 h)) :
    specificRelativeEntropy μ W Q₁ Q₂ = h := by
  rw [specificRelativeEntropy_def]; exact htend.limsup_eq

end General

/-! ### Exact Kullback–Leibler divergence of Poisson distributions and sampling laws -/

section PoissonKullbackLeibler

/-- For `r₁ : ℝ≥0` and `r₂ > 0`, `klDiv (poissonMeasure r₁) (poissonMeasure r₂)` equals
`ENNReal.ofReal (r₂ * klFun (r₁ / r₂))`. -/
theorem klDiv_poissonMeasure_of_pos (r₁ : ℝ≥0) {r₂ : ℝ≥0} (hr₂ : 0 < r₂) :
    klDiv (poissonMeasure r₁) (poissonMeasure r₂) =
      ENNReal.ofReal ((r₂ : ℝ) * klFun ((r₁ : ℝ) / (r₂ : ℝ))) := by
  have hr₂_sing (n : ℕ) : poissonMeasure r₂ {n} ≠ 0 :=
    (poissonMeasure_singleton_ne_zero_iff r₂ n).mpr (Or.inl hr₂.ne')
  have hac : poissonMeasure r₁ ≪ poissonMeasure r₂ :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hr₂_sing
  by_cases hr₁ : r₁ = 0
  · subst hr₁
    rw [poissonMeasure_zero] at hac ⊢
    rw [klDiv_of_ac_of_integrable hac (integrable_dirac (by simp)), integral_dirac,
      Measure.llr_eq_log_real_div_real_singleton _ _ 0 (hr₂_sing 0) (measure_ne_top _ _)]
    simp [poissonMeasure_real_singleton, klFun_zero]
  · have hr₁_pos : 0 < (r₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr₁)
    have hr₂_pos : 0 < (r₂ : ℝ) := NNReal.coe_pos.mpr hr₂
    have hllr : llr (poissonMeasure r₁) (poissonMeasure r₂) =
        fun n : ℕ ↦ ((r₂ : ℝ) - (r₁ : ℝ)) + (n : ℝ) * Real.log ((r₁ : ℝ) / (r₂ : ℝ)) := by
      ext n
      rw [Measure.llr_eq_log_real_div_real_singleton _ _ n (hr₂_sing n) (measure_ne_top _ _),
        poissonMeasure_real_singleton, poissonMeasure_real_singleton]
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hquot : (Real.exp (-(r₁ : ℝ)) * (r₁ : ℝ) ^ n / (n.factorial : ℝ)) /
            (Real.exp (-(r₂ : ℝ)) * (r₂ : ℝ) ^ n / (n.factorial : ℝ)) =
          Real.exp ((r₂ : ℝ) - (r₁ : ℝ)) * ((r₁ : ℝ) / (r₂ : ℝ)) ^ n := by
        rw [div_div_div_cancel_right₀ hfac, mul_div_mul_comm, ← Real.exp_sub, neg_sub_neg,
          ← div_pow]
      rw [hquot, Real.log_mul (Real.exp_pos _).ne' (pow_pos (div_pos hr₁_pos hr₂_pos) n).ne',
        Real.log_exp, Real.log_pow]
    have hint_id : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r₁) := by
      simpa only [Real.rpow_one] using integrable_natCast_rpow_poissonMeasure r₁ 1
    have hint : Integrable (llr (poissonMeasure r₁) (poissonMeasure r₂)) (poissonMeasure r₁) := by
      rw [hllr]; exact (integrable_const _).add (hint_id.mul_const _)
    rw [klDiv_of_ac_of_integrable hac hint, probReal_univ, probReal_univ, add_sub_cancel_right,
      hllr, integral_add (integrable_const _) (hint_id.mul_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_mul_const, integral_natCast_poissonMeasure]
    congr 1; rw [klFun_apply]; field_simp [hr₂_pos.ne']; ring

/-- A positive-rate scalar Poisson law is not absolutely continuous with respect to
`poissonMeasure 0 = dirac 0`, so their Kullback–Leibler divergence is `∞`. -/
theorem klDiv_poissonMeasure_zero_right_of_pos {r₁ : ℝ≥0} (hr₁ : 0 < r₁) :
    klDiv (poissonMeasure r₁) (poissonMeasure 0) = ∞ :=
  klDiv_of_not_ac fun hac ↦
    (poissonMeasure_singleton_ne_zero_iff r₁ 1).mpr (Or.inl hr₁.ne')
      (hac (by simp [poissonMeasure_zero]))

/-- Complete closed-form Kullback–Leibler divergence between any two scalar Poisson laws
`poissonMeasure r₁` and `poissonMeasure r₂`. -/
theorem klDiv_poissonMeasure (r₁ r₂ : ℝ≥0) :
    klDiv (poissonMeasure r₁) (poissonMeasure r₂) =
      if r₂ = 0 then if r₁ = 0 then 0 else ∞
      else ENNReal.ofReal ((r₂ : ℝ) * klFun ((r₁ : ℝ) / (r₂ : ℝ))) := by
  by_cases hr₂ : r₂ = 0
  · subst hr₂; rw [ite_eq_left rfl]
    by_cases hr₁ : r₁ = 0
    · subst hr₁; simp
    · rw [ite_eq_right hr₁]
      exact klDiv_poissonMeasure_zero_right_of_pos (pos_iff_ne_zero.mpr hr₁)
  · rw [ite_eq_right hr₂]
    exact klDiv_poissonMeasure_of_pos r₁ (pos_iff_ne_zero.mpr hr₂)

section PoissonLaws

variable {X : Type*} [MeasurableSpace X]

/-- For any rates `r₁, r₂ : ℝ≥0` and location probability measure `Q` on `X`, the Kullback–Leibler
divergence between `finitePoissonLaw r₁ Q` and `finitePoissonLaw r₂ Q` equals
`klDiv (poissonMeasure r₁) (poissonMeasure r₂)`. -/
theorem klDiv_finitePoissonLaw (r₁ r₂ : ℝ≥0) (Q : Measure X) [IsProbabilityMeasure Q] :
    klDiv (finitePoissonLaw r₁ Q) (finitePoissonLaw r₂ Q) =
      klDiv (poissonMeasure r₁) (poissonMeasure r₂) := by
  let P_Q : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ Q
  let Ψ : ℕ × (ℕ → X) → Measure X := fun p ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)
  have hΨ : Measurable Ψ := measurable_from_prod_countable_right fun n ↦
    Finset.measurable_sum (Finset.range n) fun i _ ↦
      Measure.measurable_dirac.comp (measurable_pi_apply i)
  refine le_antisymm ?_ ?_
  · rw [finitePoissonLaw_eq_map_prod_infinitePi r₁ Q, finitePoissonLaw_eq_map_prod_infinitePi r₂ Q]
    exact (klDiv_map_le _ _ hΨ).trans_eq
      (by rw [Measure.klDiv_prod_left P_Q, measure_univ, one_mul])
  · let fl : ℝ≥0∞ → ℕ := fun x ↦ ⌊x.toNNReal⌋₊
    have hfl : Measurable fl := by fun_prop
    let κ : Measure X → ℕ := fl ∘ fun ξ ↦ ξ univ
    have hmap (r : ℝ≥0) : (finitePoissonLaw r Q).map κ = poissonMeasure r := by
      rw [← Measure.map_map hfl (Measure.measurable_coe .univ), map_mass_finitePoissonLaw r Q,
        Measure.map_map hfl Measurable.of_discrete,
        show (fl ∘ (Nat.cast : ℕ → ℝ≥0∞)) = id by ext n; simp [fl], Measure.map_id]
    have hκ : Measurable κ := hfl.comp (Measure.measurable_coe .univ)
    rw [← hmap r₁, ← hmap r₂]
    exact klDiv_map_le _ _ hκ

/-- Positive-reference-rate formula for `klDiv (finitePoissonLaw r₁ Q) (finitePoissonLaw r₂ Q)`. -/
theorem klDiv_finitePoissonLaw_of_pos (r₁ : ℝ≥0) {r₂ : ℝ≥0} (hr₂ : 0 < r₂)
    (Q : Measure X) [IsProbabilityMeasure Q] :
    klDiv (finitePoissonLaw r₁ Q) (finitePoissonLaw r₂ Q) =
      ENNReal.ofReal ((r₂ : ℝ) * klFun ((r₁ : ℝ) / (r₂ : ℝ))) := by
  rw [klDiv_finitePoissonLaw, klDiv_poissonMeasure_of_pos r₁ hr₂]

private lemma finitePoissonLawOf_smul_eq (c : ℝ≥0) (μ : Measure X) :
    (c • μ).finitePoissonLawOf =
      finitePoissonLaw (c * (μ univ).toNNReal) ((μ univ)⁻¹ • μ) := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Measure.finitePoissonLawOf_def]
    have hmass : (c • μ) univ = (c : ℝ≥0∞) * μ univ := by simp
    have htoNN : ((c • μ) univ).toNNReal = c * (μ univ).toNNReal := by
      rw [hmass, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
    have hnorm : ((c • μ) univ)⁻¹ • (c • μ) = (μ univ)⁻¹ • μ := by
      rw [hmass, ENNReal.smul_def c μ, smul_smul,
        ENNReal.mul_inv (Or.inl (ENNReal.coe_ne_zero.mpr hc)) (Or.inl ENNReal.coe_ne_top),
        mul_assoc, mul_comm (μ univ)⁻¹ (c : ℝ≥0∞), ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top, one_mul]
    rw [htoNN, hnorm]

/-- For any finite measure `μ` on `X` and `c₁, c₂ : ℝ≥0`, the Kullback–Leibler divergence between
`(c₁ • μ).finitePoissonLawOf` and `(c₂ • μ).finitePoissonLawOf` reduces to the scalar Poisson
divergence with rates `c₁ * (μ univ).toNNReal` and `c₂ * (μ univ).toNNReal`. -/
theorem klDiv_finitePoissonLawOf (c₁ c₂ : ℝ≥0) (μ : Measure X) [IsFiniteMeasure μ] :
    klDiv (c₁ • μ).finitePoissonLawOf (c₂ • μ).finitePoissonLawOf =
      klDiv (poissonMeasure (c₁ * (μ univ).toNNReal))
        (poissonMeasure (c₂ * (μ univ).toNNReal)) := by
  by_cases hμ : μ = 0
  · subst hμ; simp
  · let : NeZero μ := ⟨hμ⟩
    rw [finitePoissonLawOf_smul_eq c₁ μ, finitePoissonLawOf_smul_eq c₂ μ, klDiv_finitePoissonLaw]

/-- For any finite measure `μ`, `c₁ : ℝ≥0`, and `c₂ > 0`, the Kullback–Leibler divergence between
`(c₁ • μ).finitePoissonLawOf` and `(c₂ • μ).finitePoissonLawOf` equals
`ENNReal.ofReal (c₂ * klFun (c₁ / c₂)) * μ univ`. -/
theorem klDiv_finitePoissonLawOf_of_pos (c₁ : ℝ≥0) {c₂ : ℝ≥0} (hc₂ : 0 < c₂)
    (μ : Measure X) [IsFiniteMeasure μ] :
    klDiv (c₁ • μ).finitePoissonLawOf (c₂ • μ).finitePoissonLawOf =
      ENNReal.ofReal ((c₂ : ℝ) * klFun ((c₁ : ℝ) / (c₂ : ℝ))) * μ univ := by
  rw [klDiv_finitePoissonLawOf]
  by_cases hμ0 : μ univ = 0
  · simp [hμ0]
  · have hμ_fin : μ univ ≠ ∞ := measure_ne_top μ univ
    have hm_pos : 0 < (μ univ).toNNReal := ENNReal.toNNReal_pos hμ0 hμ_fin
    rw [klDiv_poissonMeasure_of_pos _ (mul_pos hc₂ hm_pos)]
    have hdiv : ((c₁ * (μ univ).toNNReal : ℝ≥0) : ℝ) /
        ((c₂ * (μ univ).toNNReal : ℝ≥0) : ℝ) = (c₁ : ℝ) / (c₂ : ℝ) := by
      push_cast; exact mul_div_mul_right (c₁ : ℝ) (c₂ : ℝ) (NNReal.coe_pos.mpr hm_pos).ne'
    have hnonneg : 0 ≤ (c₂ : ℝ) * klFun ((c₁ : ℝ) / (c₂ : ℝ)) :=
      mul_nonneg (NNReal.coe_nonneg c₂) (klFun_nonneg (by positivity))
    rw [hdiv]
    calc ENNReal.ofReal (((c₂ * (μ univ).toNNReal : ℝ≥0) : ℝ) * klFun ((c₁ : ℝ) / (c₂ : ℝ)))
        = ENNReal.ofReal (((c₂ : ℝ) * klFun ((c₁ : ℝ) / (c₂ : ℝ))) *
            ((μ univ).toNNReal : ℝ)) := by push_cast; ring_nf
      _ = ENNReal.ofReal ((c₂ : ℝ) * klFun ((c₁ : ℝ) / (c₂ : ℝ))) *
            ENNReal.ofReal ((μ univ).toNNReal : ℝ) := ENNReal.ofReal_mul hnonneg
      _ = ENNReal.ofReal ((c₂ : ℝ) * klFun ((c₁ : ℝ) / (c₂ : ℝ))) * μ univ := by
          rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hμ_fin]

/-! ### Exact window and specific relative entropy of rescaled sigma-finite Poisson laws -/

/-- **Exact finite-window relative entropy of rescaled Poisson laws (`klFun` form).** For any
sigma-finite measure `μ`, measurable window `W` with `μ W ≠ ∞`, `c₁ : ℝ≥0`, and `c₂ > 0`,
`windowRelativeEntropy W (c₁ • μ).poissonLaw (c₂ • μ).poissonLaw` equals
`ENNReal.ofReal (c₂ * klFun (c₁ / c₂)) * μ W`. -/
theorem windowRelativeEntropy_poissonLaw_smul (μ : Measure X) [SigmaFinite μ]
    {W : Set X} (hW : MeasurableSet W) (hfin : μ W ≠ ∞)
    (c₁ : ℝ≥0) {c₂ : ℝ≥0} (hc₂ : 0 < c₂) :
    windowRelativeEntropy W (c₁ • μ).poissonLaw (c₂ • μ).poissonLaw =
      ENNReal.ofReal ((c₂ : ℝ) * klFun ((c₁ : ℝ) / (c₂ : ℝ))) * μ W := by
  let : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.mpr hfin
  have hfin_smul (c : ℝ≥0) : (c • μ) W ≠ ∞ := by
    simpa [Measure.nnreal_smul_coe_apply] using ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
  rw [windowRelativeEntropy_def, Measure.map_restrict_poissonLaw (c₁ • μ) hW (hfin_smul c₁),
    Measure.map_restrict_poissonLaw (c₂ • μ) hW (hfin_smul c₂), Measure.restrict_smul,
    Measure.restrict_smul, klDiv_finitePoissonLawOf_of_pos c₁ hc₂ (μ.restrict W),
    Measure.restrict_apply_univ]

/-- Piecewise logarithmic form of `windowRelativeEntropy_poissonLaw_smul`, separating `c₁ = 0`
from `c₁ > 0`. -/
theorem windowRelativeEntropy_poissonLaw_smul_eq_ite (μ : Measure X) [SigmaFinite μ]
    {W : Set X} (hW : MeasurableSet W) (hfin : μ W ≠ ∞)
    (c₁ : ℝ≥0) {c₂ : ℝ≥0} (hc₂ : 0 < c₂) :
    windowRelativeEntropy W (c₁ • μ).poissonLaw (c₂ • μ).poissonLaw =
      if c₁ = 0 then (c₂ : ℝ≥0∞) * μ W
      else ENNReal.ofReal
        ((c₁ : ℝ) * Real.log ((c₁ : ℝ) / (c₂ : ℝ)) - (c₁ : ℝ) + (c₂ : ℝ)) * μ W := by
  rw [windowRelativeEntropy_poissonLaw_smul μ hW hfin c₁ hc₂]
  split_ifs with hc₁
  · subst hc₁; simp [klFun_zero]
  · congr 2; rw [klFun_apply]; field_simp [NNReal.coe_ne_zero.mpr hc₂.ne']; ring

/-- Explicit logarithmic formula for `windowRelativeEntropy_poissonLaw_smul` when `c₁ > 0` and
`c₂ > 0`. -/
theorem windowRelativeEntropy_poissonLaw_smul_of_pos (μ : Measure X) [SigmaFinite μ]
    {W : Set X} (hW : MeasurableSet W) (hfin : μ W ≠ ∞)
    {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    windowRelativeEntropy W (c₁ • μ).poissonLaw (c₂ • μ).poissonLaw =
      ENNReal.ofReal
        ((c₁ : ℝ) * Real.log ((c₁ : ℝ) / (c₂ : ℝ)) - (c₁ : ℝ) + (c₂ : ℝ)) * μ W := by
  rw [windowRelativeEntropy_poissonLaw_smul_eq_ite μ hW hfin c₁ hc₂, ite_eq_right hc₁.ne']

/-- Explicit formula for the window relative entropy of the zero-intensity Poisson law against
`(c₂ • μ).poissonLaw`, valid for every `c₂ : ℝ≥0` (including `c₂ = 0`). -/
theorem windowRelativeEntropy_poissonLaw_zero_smul (μ : Measure X) [SigmaFinite μ]
    {W : Set X} (hW : MeasurableSet W) (hfin : μ W ≠ ∞) (c₂ : ℝ≥0) :
    windowRelativeEntropy W ((0 : ℝ≥0) • μ).poissonLaw (c₂ • μ).poissonLaw =
      (c₂ : ℝ≥0∞) * μ W := by
  by_cases hc₂ : c₂ = 0
  · subst hc₂; simp
  · rw [windowRelativeEntropy_poissonLaw_smul_eq_ite μ hW hfin 0 (pos_iff_ne_zero.mpr hc₂),
      ite_eq_left rfl]

/-- Along any sequence of measurable windows `W : ℕ → Set X` with `0 < μ (W n)` and
`μ (W n) ≠ ⊤` eventually, the volume-normalized window relative entropies between
`(c₁ • μ).poissonLaw` and `(c₂ • μ).poissonLaw` (`c₂ > 0`) converge to
`ENNReal.ofReal (c₂ * klFun (c₁ / c₂))`. -/
theorem tendsto_windowRelativeEntropy_div_poissonLaw_smul (μ : Measure X) [SigmaFinite μ]
    {W : ℕ → Set X} (hW : ∀ n, MeasurableSet (W n))
    (hμ : ∀ᶠ n in atTop, 0 < μ (W n) ∧ μ (W n) ≠ ⊤)
    (c₁ : ℝ≥0) {c₂ : ℝ≥0} (hc₂ : 0 < c₂) :
    Tendsto
      (fun n ↦ windowRelativeEntropy (W n) (c₁ • μ).poissonLaw (c₂ • μ).poissonLaw / μ (W n))
      atTop (𝓝 (ENNReal.ofReal ((c₂ : ℝ) * klFun ((c₁ : ℝ) / (c₂ : ℝ))))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hμ] with n ⟨hpos, hfin⟩
  rw [windowRelativeEntropy_poissonLaw_smul μ (hW n) hfin c₁ hc₂,
    ENNReal.mul_div_cancel_right hpos.ne' hfin]

/-- **Exact specific relative entropy of rescaled sigma-finite Poisson laws.** Whenever `W n` is
measurable for each `n` and `0 < μ (W n) < ⊤` holds eventually along `atTop`, the specific
relative entropy of `(c₁ • μ).poissonLaw` with respect to `(c₂ • μ).poissonLaw` (`c₂ > 0`) equals
`ENNReal.ofReal (c₂ * klFun (c₁ / c₂))`. -/
theorem specificRelativeEntropy_poissonLaw_smul (μ : Measure X) [SigmaFinite μ]
    {W : ℕ → Set X} (hW : ∀ n, MeasurableSet (W n))
    (hμ : ∀ᶠ n in atTop, 0 < μ (W n) ∧ μ (W n) ≠ ⊤)
    (c₁ : ℝ≥0) {c₂ : ℝ≥0} (hc₂ : 0 < c₂) :
    specificRelativeEntropy μ W (c₁ • μ).poissonLaw (c₂ • μ).poissonLaw =
      ENNReal.ofReal ((c₂ : ℝ) * klFun ((c₁ : ℝ) / (c₂ : ℝ))) :=
  specificRelativeEntropy_eq_of_tendsto
    (tendsto_windowRelativeEntropy_div_poissonLaw_smul μ hW hμ c₁ hc₂)

/-- Explicit logarithmic formula for `specificRelativeEntropy_poissonLaw_smul` when `c₁ > 0` and
`c₂ > 0`. -/
theorem specificRelativeEntropy_poissonLaw_smul_of_pos (μ : Measure X) [SigmaFinite μ]
    {W : ℕ → Set X} (hW : ∀ n, MeasurableSet (W n))
    (hμ : ∀ᶠ n in atTop, 0 < μ (W n) ∧ μ (W n) ≠ ⊤)
    {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    specificRelativeEntropy μ W (c₁ • μ).poissonLaw (c₂ • μ).poissonLaw =
      ENNReal.ofReal ((c₁ : ℝ) * Real.log ((c₁ : ℝ) / (c₂ : ℝ)) - (c₁ : ℝ) + (c₂ : ℝ)) := by
  refine specificRelativeEntropy_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [hμ] with n ⟨hpos, hfin⟩
  rw [windowRelativeEntropy_poissonLaw_smul_of_pos μ (hW n) hfin hc₁ hc₂,
    ENNReal.mul_div_cancel_right hpos.ne' hfin]

/-- Specific relative entropy of the zero-intensity Poisson law against `(c₂ • μ).poissonLaw`,
valid for all `c₂ : ℝ≥0`. -/
theorem specificRelativeEntropy_poissonLaw_zero_smul (μ : Measure X) [SigmaFinite μ]
    {W : ℕ → Set X} (hW : ∀ n, MeasurableSet (W n))
    (hμ : ∀ᶠ n in atTop, 0 < μ (W n) ∧ μ (W n) ≠ ⊤) (c₂ : ℝ≥0) :
    specificRelativeEntropy μ W ((0 : ℝ≥0) • μ).poissonLaw (c₂ • μ).poissonLaw =
      (c₂ : ℝ≥0∞) := by
  refine specificRelativeEntropy_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [hμ] with n ⟨hpos, hfin⟩
  rw [windowRelativeEntropy_poissonLaw_zero_smul μ (hW n) hfin c₂,
    ENNReal.mul_div_cancel_right hpos.ne' hfin]

end PoissonLaws

end PoissonKullbackLeibler

/-! ### Concrete nontrivial witnesses on `ℝ` -/

section RealWitnesses

/-- Exact window relative entropy on `W n = Set.Icc (-(n + 1 : ℝ)) (n + 1)` between
`((2 : ℝ≥0) • volume).poissonLaw` and `volume.poissonLaw` on `ℝ`. -/
theorem windowRelativeEntropy_poissonLaw_two_smul_volume_Icc_real (n : ℕ) :
    windowRelativeEntropy (Icc (-(n + 1 : ℝ)) (n + 1))
        (((2 : ℝ≥0) • (volume : Measure ℝ)).poissonLaw) (volume : Measure ℝ).poissonLaw =
      ENNReal.ofReal (2 * Real.log 2 - 1) * ENNReal.ofReal (2 * ((n : ℝ) + 1)) := by
  have hvol : (volume : Measure ℝ) (Icc (-(n + 1 : ℝ)) (n + 1)) =
      ENNReal.ofReal (2 * ((n : ℝ) + 1)) := by rw [Real.volume_Icc]; ring_nf
  have hfin : (volume : Measure ℝ) (Icc (-(n + 1 : ℝ)) (n + 1)) ≠ ∞ :=
    hvol ▸ ENNReal.ofReal_ne_top
  rw [← Measure.poissonLaw_one_smul (volume : Measure ℝ),
    windowRelativeEntropy_poissonLaw_smul_of_pos volume measurableSet_Icc hfin
      (by norm_num : (0 : ℝ≥0) < 2) zero_lt_one, hvol]
  congr 2; norm_num; ring

/-- Concrete evaluation of the specific relative entropy along
`W n = Set.Icc (-(n + 1 : ℝ)) (n + 1)` on `ℝ` between `((2 : ℝ≥0) • volume).poissonLaw` and
`volume.poissonLaw`. -/
theorem specificRelativeEntropy_poissonLaw_two_smul_volume_real :
    specificRelativeEntropy (volume : Measure ℝ) (fun n : ℕ ↦ Icc (-(n + 1 : ℝ)) (n + 1))
        (((2 : ℝ≥0) • (volume : Measure ℝ)).poissonLaw) (volume : Measure ℝ).poissonLaw =
      ENNReal.ofReal (2 * Real.log 2 - 1) := by
  have hμ : ∀ᶠ n : ℕ in atTop, 0 < (volume : Measure ℝ) (Icc (-(n + 1 : ℝ)) (n + 1)) ∧
      (volume : Measure ℝ) (Icc (-(n + 1 : ℝ)) (n + 1)) ≠ ⊤ :=
    Eventually.of_forall fun n ↦ by
      rw [Real.volume_Icc]; exact ⟨ENNReal.ofReal_pos.mpr (by linarith), ENNReal.ofReal_ne_top⟩
  rw [← Measure.poissonLaw_one_smul (volume : Measure ℝ),
    specificRelativeEntropy_poissonLaw_smul_of_pos volume (fun _ ↦ measurableSet_Icc) hμ
      (by norm_num : (0 : ℝ≥0) < 2) zero_lt_one]
  congr 1; norm_num; ring

/-- Non-degeneracy witness on `ℝ`: the specific relative entropy between
`((2 : ℝ≥0) • volume).poissonLaw` and `volume.poissonLaw` along `Set.Icc (-(n + 1 : ℝ)) (n + 1)`
is strictly positive and finite. -/
theorem specificRelativeEntropy_poissonLaw_two_smul_volume_real_pos :
    0 < specificRelativeEntropy (volume : Measure ℝ) (fun n : ℕ ↦ Icc (-(n + 1 : ℝ)) (n + 1))
        (((2 : ℝ≥0) • (volume : Measure ℝ)).poissonLaw) (volume : Measure ℝ).poissonLaw ∧
      specificRelativeEntropy (volume : Measure ℝ) (fun n : ℕ ↦ Icc (-(n + 1 : ℝ)) (n + 1))
        (((2 : ℝ≥0) • (volume : Measure ℝ)).poissonLaw) (volume : Measure ℝ).poissonLaw < ⊤ := by
  rw [specificRelativeEntropy_poissonLaw_two_smul_volume_real]
  have hpos : 0 < 2 * Real.log 2 - 1 := by
    rw [show 2 * Real.log 2 - 1 = klFun 2 by rw [klFun_apply]; ring]
    exact lt_of_le_of_ne (klFun_nonneg (by positivity))
      (Ne.symm ((klFun_eq_zero_iff (by positivity)).not.mpr (by norm_num)))
  exact ⟨ENNReal.ofReal_pos.mpr hpos, ENNReal.ofReal_lt_top⟩

/-- Singular-reference witness on `ℝ`: `volume.poissonLaw` has infinite specific relative entropy
with respect to `(0 : Measure ℝ).poissonLaw` along `Set.Icc (-(n + 1 : ℝ)) (n + 1)`. -/
theorem specificRelativeEntropy_poissonLaw_volume_zero_real :
    specificRelativeEntropy (volume : Measure ℝ) (fun n : ℕ ↦ Icc (-(n + 1 : ℝ)) (n + 1))
        (volume : Measure ℝ).poissonLaw (0 : Measure ℝ).poissonLaw = ⊤ := by
  refine specificRelativeEntropy_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  refine Eventually.of_forall fun n ↦ ?_
  dsimp only
  have hvol : (volume : Measure ℝ) (Icc (-(n + 1 : ℝ)) (n + 1)) =
      ENNReal.ofReal (2 * ((n : ℝ) + 1)) := by rw [Real.volume_Icc]; ring_nf
  have hfin : (volume : Measure ℝ) (Icc (-(n + 1 : ℝ)) (n + 1)) ≠ ⊤ :=
    hvol ▸ ENNReal.ofReal_ne_top
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (-(n + 1 : ℝ)) (n + 1))) :=
    isFiniteMeasure_restrict.mpr hfin
  have htop : windowRelativeEntropy (Icc (-(n + 1 : ℝ)) (n + 1))
      (volume : Measure ℝ).poissonLaw (0 : Measure ℝ).poissonLaw = ⊤ := by
    rw [← Measure.poissonLaw_one_smul (volume : Measure ℝ),
      ← Measure.poissonLaw_zero_smul (volume : Measure ℝ), windowRelativeEntropy_def,
      Measure.map_restrict_poissonLaw ((1 : ℝ≥0) • (volume : Measure ℝ)) measurableSet_Icc
        (by simp),
      Measure.map_restrict_poissonLaw ((0 : ℝ≥0) • (volume : Measure ℝ)) measurableSet_Icc
        (by simp),
      Measure.restrict_smul, Measure.restrict_smul,
      klDiv_finitePoissonLawOf 1 0 ((volume : Measure ℝ).restrict (Icc (-(n + 1 : ℝ)) (n + 1)))]
    simp only [one_mul, zero_mul, Measure.restrict_apply_univ]
    exact klDiv_poissonMeasure_zero_right_of_pos <| ENNReal.toNNReal_pos
      (by rw [hvol]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne') hfin
  rw [htop, ENNReal.top_div_of_lt_top hfin.lt_top]

end RealWitnesses

end ProbabilityTheory
