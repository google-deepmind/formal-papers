module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.InformationTheory.Entropy.Polymatroid

import PaperLib.InformationTheory.Entropy.SourceCoding
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Polymatroid Cones, Conditional Rank Calculus, and Acyclic Entropic Realizability

Conditional polymatroid rank calculus, entropic polymatroid rank functions realized by
finite-alphabet joint probability distributions and discrete random variables, restriction and
zero-entropy extension operations, continuous Shannon-entropy realization via convex mixtures,
modular entropic realizability, and modular entropic minorant realization under acyclic functional
dependencies.

## Main definitions

- `PaperLib.InformationTheory.condRank`: conditional polymatroid rank
  $f(A \mid B) = f(A \cup B) - f(B)$.
- `PaperLib.InformationTheory.IsEntropicRank`: entropic polymatroid rank functions realized by
  finite-alphabet joint probability distributions.

## Main results

- `PaperLib.InformationTheory.IsPolymatroidRank.condRank_nonneg`,
  `PaperLib.InformationTheory.condRank_union_left`,
  `PaperLib.InformationTheory.IsPolymatroidRank.condRank_union_right_le`,
  `PaperLib.InformationTheory.IsPolymatroidRank.condRank_mono_right`,
  `PaperLib.InformationTheory.IsPolymatroidRank.condRank_subst_left`,
  `PaperLib.InformationTheory.IsPolymatroidRank.condRank_subst_right`.
- `PaperLib.InformationTheory.IsEntropicRank.isPolymatroidRank`,
  `PaperLib.InformationTheory.isEntropicRank_iff_exists_fintype`,
  `PaperLib.InformationTheory.isEntropicRank_iff_exists_rv`,
  `PaperLib.InformationTheory.IsEntropicRank.subtype`,
  `PaperLib.InformationTheory.IsEntropicRank.extend_const`.
- `PaperLib.InformationTheory.exists_pmf_shannonEntropyReal_eq`,
  `PaperLib.InformationTheory.isEntropicRank_modular`,
  `PaperLib.InformationTheory.IsPolymatroidRank.exists_isEntropicRank_of_acyclic`.
- `PaperLib.InformationTheory.exists_fin_two_isEntropicRank_nonmodular`,
  `PaperLib.InformationTheory.exists_fin_two_condRank_subst_strict`.

## References

- S. Fujishige, *Polymatroidal dependence structure of a set of random variables*,
  Information and Control 39 (1978), 55–72, DOI: `10.1016/s0019-9958(78)91063-x`.
- R. W. Yeung, *A framework for linear information inequalities*,
  IEEE Trans. Inform. Theory 43 (1997), 1924–1934, DOI: `10.1109/18.641556`.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011.
* Stefan Mengel, Andrei Romashchenko, *Size Bounds for CQs Under Acyclic Constraints*,
  arXiv:2608.26775 (2026) (source licensed under CC BY 4.0).
-/

namespace PaperLib.InformationTheory

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory _root_.InformationTheory

/-! ### Conditional polymatroid rank and substitution calculus -/

section ConditionalRank

variable {I : Type*} [DecidableEq I]

/-- Conditional rank $f(A \mid B) = f(A \cup B) - f(B)$ of a set function `f : Finset I → ℝ`. -/
def condRank (f : Finset I → ℝ) (A B : Finset I) : ℝ :=
  f (A ∪ B) - f B

/-- Definitional unfolding of `condRank`. -/
lemma condRank_def (f : Finset I → ℝ) (A B : Finset I) :
    condRank f A B = f (A ∪ B) - f B := by rfl

/-- Conditioning on the empty set on the left yields zero: `condRank f ∅ B = 0`. -/
@[simp, grind =] lemma condRank_empty_left (f : Finset I → ℝ) (B : Finset I) :
    condRank f ∅ B = 0 := by
  rw [condRank_def, Finset.empty_union, sub_self]

/-- Conditioning on the empty set on the right reduces to `f A - f ∅`. -/
@[simp, grind =] lemma condRank_empty_right (f : Finset I → ℝ) (A : Finset I) :
    condRank f A ∅ = f A - f ∅ := by
  rw [condRank_def, Finset.union_empty]

/-- Conditioning any subset on itself yields zero: `condRank f A A = 0`. -/
@[simp, grind =] lemma condRank_self (f : Finset I → ℝ) (A : Finset I) :
    condRank f A A = 0 := by
  rw [condRank_def, Finset.union_self, sub_self]

/-- Conditional rank of a polymatroid rank function is nonnegative: `0 ≤ condRank f A B`. -/
theorem IsPolymatroidRank.condRank_nonneg {f : Finset I → ℝ} (hf : IsPolymatroidRank f)
    (A B : Finset I) : 0 ≤ condRank f A B := by
  rw [condRank_def]
  exact sub_nonneg.mpr (hf.mono Finset.subset_union_right)

/-- For a polymatroid rank function `f`, `condRank f A ∅ = f A`. -/
lemma IsPolymatroidRank.condRank_empty_right_eq {f : Finset I → ℝ} (hf : IsPolymatroidRank f)
    (A : Finset I) : condRank f A ∅ = f A := by
  rw [condRank_empty_right, hf.map_empty, sub_zero]

/-- Chain rule for conditional rank: `condRank f (A ∪ B) C = condRank f B C + condRank f A (B ∪ C)`.
-/
theorem condRank_union_left (f : Finset I → ℝ) (A B C : Finset I) :
    condRank f (A ∪ B) C = condRank f B C + condRank f A (B ∪ C) := by
  rw [condRank_def, condRank_def, condRank_def, Finset.union_assoc]
  ring

/-- Submodularity bound on conditioning enlargement: `condRank f A (B ∪ C) ≤ condRank f A B`. -/
theorem IsPolymatroidRank.condRank_union_right_le {f : Finset I → ℝ} (hf : IsPolymatroidRank f)
    (A B C : Finset I) : condRank f A (B ∪ C) ≤ condRank f A B := by
  rw [condRank_def, condRank_def]
  have hsub := hf.submodular (A ∪ B) (B ∪ C)
  have hunion : (A ∪ B) ∪ (B ∪ C) = A ∪ (B ∪ C) := by
    ext x
    simp only [Finset.mem_union]
    tauto
  have hinter : B ⊆ (A ∪ B) ∩ (B ∪ C) :=
    Finset.subset_inter Finset.subset_union_right Finset.subset_union_left
  have hmono := hf.mono hinter
  rw [hunion] at hsub
  linarith

/-- Antitonicity of conditional polymatroid rank in the conditioning set:
`B ⊆ C → condRank f A C ≤ condRank f A B`. -/
theorem IsPolymatroidRank.condRank_mono_right {f : Finset I → ℝ} (hf : IsPolymatroidRank f)
    (A : Finset I) {B C : Finset I} (hBC : B ⊆ C) : condRank f A C ≤ condRank f A B := by
  rw [← Finset.union_eq_right.mpr hBC]
  exact IsPolymatroidRank.condRank_union_right_le hf A B C

/-- Conditioning reduces rank: `condRank f A B ≤ f A` for any polymatroid rank function `f`. -/
theorem IsPolymatroidRank.condRank_le_left {f : Finset I → ℝ} (hf : IsPolymatroidRank f)
    (A B : Finset I) : condRank f A B ≤ f A := by
  simpa [IsPolymatroidRank.condRank_empty_right_eq hf A] using
    IsPolymatroidRank.condRank_mono_right hf A (Finset.empty_subset B)

/-- Monotonicity of conditional polymatroid rank in the first argument:
`A ⊆ B → condRank f A C ≤ condRank f B C`. -/
theorem IsPolymatroidRank.condRank_mono_left {f : Finset I → ℝ} (hf : IsPolymatroidRank f)
    {A B : Finset I} (hAB : A ⊆ B) (C : Finset I) : condRank f A C ≤ condRank f B C := by
  rw [condRank_def, condRank_def]
  exact sub_le_sub_right (hf.mono (Finset.union_subset_union_left hAB)) (f C)

/-- Subadditivity of conditional polymatroid rank in the first argument:
`condRank f (A ∪ B) C ≤ condRank f A C + condRank f B C`. -/
theorem IsPolymatroidRank.condRank_union_left_le {f : Finset I → ℝ} (hf : IsPolymatroidRank f)
    (A B C : Finset I) : condRank f (A ∪ B) C ≤ condRank f A C + condRank f B C := by
  rw [condRank_union_left, Finset.union_comm B C]
  linarith [IsPolymatroidRank.condRank_union_right_le hf A C B]

private lemma IsPolymatroidRank.map_insert_eq_of_condRank_eq_zero {f : Finset I → ℝ}
    (hf : IsPolymatroidRank f) {z z' : I} (hz : condRank f {z'} {z} = 0) {U : Finset I}
    (hzU : z ∈ U) : f (insert z' U) = f U := by
  have hge : 0 ≤ f (insert z' U) - f U := sub_nonneg.mpr (hf.mono (Finset.subset_insert z' U))
  have hle : f (insert z' U) - f U ≤ f (insert z' {z}) - f {z} :=
    hf.insert_sub_le_insert_sub (Finset.singleton_subset_iff.mpr hzU) z'
  have hz_eq : f (insert z' {z}) - f {z} = 0 := by
    simpa [condRank_def, Finset.singleton_union] using hz
  linarith

/-- Left functional-determination substitution identity for polymatroid rank functions:
if `condRank f {z'} {z} = 0`, then
`condRank f (insert z L) M - condRank f (insert z' L) M = condRank f {z} (insert z' (L ∪ M))`. -/
theorem IsPolymatroidRank.condRank_subst_left {f : Finset I → ℝ} (hf : IsPolymatroidRank f)
    {z z' : I} (hz : condRank f {z'} {z} = 0) (L M : Finset I) :
    condRank f (insert z L) M - condRank f (insert z' L) M =
      condRank f {z} (insert z' (L ∪ M)) := by
  rw [condRank_def, condRank_def, condRank_def, Finset.insert_union, Finset.insert_union,
    Finset.singleton_union, Finset.insert_comm z z' (L ∪ M)]
  have hins : f (insert z' (insert z (L ∪ M))) = f (insert z (L ∪ M)) :=
    IsPolymatroidRank.map_insert_eq_of_condRank_eq_zero hf hz (Finset.mem_insert_self z (L ∪ M))
  rw [hins]
  ring

/-- Left functional-determination substitution inequality: if `condRank f {z'} {z} = 0`, then
`condRank f (insert z' L) M ≤ condRank f (insert z L) M`. -/
theorem IsPolymatroidRank.condRank_subst_left_le {f : Finset I → ℝ} (hf : IsPolymatroidRank f)
    {z z' : I} (hz : condRank f {z'} {z} = 0) (L M : Finset I) :
    condRank f (insert z' L) M ≤ condRank f (insert z L) M := by
  have hdiff := IsPolymatroidRank.condRank_subst_left hf hz L M
  have hnn := IsPolymatroidRank.condRank_nonneg hf {z} (insert z' (L ∪ M))
  linarith

/-- Right functional-determination substitution inequality for polymatroid rank functions:
if `condRank f {z'} {z} = 0`, then `condRank f L (insert z M) ≤ condRank f L (insert z' M)`. -/
theorem IsPolymatroidRank.condRank_subst_right {f : Finset I → ℝ} (hf : IsPolymatroidRank f)
    {z z' : I} (hz : condRank f {z'} {z} = 0) (L M : Finset I) :
    condRank f L (insert z M) ≤ condRank f L (insert z' M) := by
  rw [condRank_def, condRank_def]
  have hsub : insert z' M ⊆ insert z' (L ∪ M) :=
    Finset.insert_subset_insert z' Finset.subset_union_right
  have hdim := hf.insert_sub_le_insert_sub hsub z
  have h1 : f (insert z (insert z' (L ∪ M))) = f (L ∪ insert z M) := by
    rw [Finset.insert_comm, ← Finset.union_insert]
    exact IsPolymatroidRank.map_insert_eq_of_condRank_eq_zero hf hz
      (Finset.mem_union_right L (Finset.mem_insert_self z M))
  have h2 : f (insert z (insert z' M)) = f (insert z M) := by
    rw [Finset.insert_comm]
    exact IsPolymatroidRank.map_insert_eq_of_condRank_eq_zero hf hz (Finset.mem_insert_self z M)
  have h3 : insert z' (L ∪ M) = L ∪ insert z' M := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union]
    tauto
  rw [h1, h2, h3] at hdim
  linarith

end ConditionalRank

/-! ### Entropic polymatroids and closure under restriction and zero-entropy extension -/

section EntropicRank

/-- A set function `h : Finset I → ℝ` is an *entropic polymatroid rank function* if there exist
`0 < n` and a probability mass function `p : PMF (I → Fin n)` realizing `h S` as the joint
Shannon entropy `subsetEntropyReal p.toMeasure S` for every `S : Finset I`. -/
def IsEntropicRank {I : Type*} (h : Finset I → ℝ) : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (p : PMF (I → Fin n)),
    ∀ S : Finset I, h S = subsetEntropyReal p.toMeasure S

/-- Definitional unfolding of `IsEntropicRank`. -/
lemma isEntropicRank_def {I : Type*} (h : Finset I → ℝ) :
    IsEntropicRank h =
      (∃ (n : ℕ) (_ : 0 < n) (p : PMF (I → Fin n)),
        ∀ S : Finset I, h S = subsetEntropyReal p.toMeasure S) := by rfl

/-- Equivalence characterization of `IsEntropicRank`. -/
@[grind =] lemma isEntropicRank_iff {I : Type*} {h : Finset I → ℝ} :
    IsEntropicRank h ↔
      ∃ (n : ℕ) (_ : 0 < n) (p : PMF (I → Fin n)),
        ∀ S : Finset I, h S = subsetEntropyReal p.toMeasure S := by rfl

/-- Every entropic rank function is a polymatroid rank function by Fujishige's theorem. -/
theorem IsEntropicRank.isPolymatroidRank {I : Type*} [DecidableEq I] {h : Finset I → ℝ}
    (hh : IsEntropicRank h) : IsPolymatroidRank h := by
  obtain ⟨n, _, p, hp⟩ := hh
  have hfun : h = subsetEntropyReal p.toMeasure := funext hp
  rw [hfun]
  exact isPolymatroidRank_subsetEntropyReal p.toMeasure

/-- Every entropic rank function is nonnegative on all finite subsets. -/
theorem IsEntropicRank.nonneg {I : Type*} {h : Finset I → ℝ}
    (hh : IsEntropicRank h) (S : Finset I) : 0 ≤ h S := by
  classical
  exact hh.isPolymatroidRank.nonneg S

/-- Every entropic rank function vanishes on `∅`. -/
theorem IsEntropicRank.map_empty {I : Type*} {h : Finset I → ℝ}
    (hh : IsEntropicRank h) : h ∅ = 0 := by
  classical
  exact hh.isPolymatroidRank.map_empty

/-- Every entropic rank function is monotone under subset inclusion. -/
theorem IsEntropicRank.mono {I : Type*} {h : Finset I → ℝ}
    (hh : IsEntropicRank h) : Monotone h := by
  classical
  exact hh.isPolymatroidRank.mono

/-- Every entropic rank function is submodular. -/
theorem IsEntropicRank.submodular {I : Type*} [DecidableEq I] {h : Finset I → ℝ}
    (hh : IsEntropicRank h) (S T : Finset I) : h (S ∪ T) + h (S ∩ T) ≤ h S + h T :=
  hh.isPolymatroidRank.submodular S T

/-- Conditional rank of an entropic rank function is nonnegative. -/
theorem IsEntropicRank.condRank_nonneg {I : Type*} [DecidableEq I] {h : Finset I → ℝ}
    (hh : IsEntropicRank h) (A B : Finset I) : 0 ≤ condRank h A B :=
  IsPolymatroidRank.condRank_nonneg hh.isPolymatroidRank A B

private lemma subsetEntropyReal_map_piCongrRight {I : Type*}
    {α β : Type*} [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (e : α ≃ β) (p : PMF (I → α)) (S : Finset I) :
    subsetEntropyReal (p.map (Equiv.piCongrRight fun _ : I ↦ e)).toMeasure S =
      subsetEntropyReal p.toMeasure S := by
  classical
  let E : (I → α) ≃ (I → β) := Equiv.piCongrRight fun _ ↦ e
  let ES : (∀ _ : S, α) ≃ (∀ _ : S, β) := Equiv.piCongrRight fun _ ↦ e
  have hE_meas : Measurable E :=
    measurable_pi_iff.mpr fun i ↦ Measurable.of_discrete.comp (measurable_pi_apply i)
  have hES_meas : Measurable ES := Measurable.of_discrete
  have hES_symm : Measurable ES.symm := Measurable.of_discrete
  let eS : (∀ _ : S, α) ≃ᵐ (∀ _ : S, β) := ⟨ES, hES_meas, hES_symm⟩
  have hS_meas : Measurable (S.restrict : (I → α) → (∀ _ : S, α)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hSb_meas : Measurable (S.restrict : (I → β) → (∀ _ : S, β)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hmap : (p.map E).toMeasure.map S.restrict = (p.toMeasure.map S.restrict).map eS := by
    rw [← PMF.toMeasure_map E p hE_meas, Measure.map_map hSb_meas hE_meas,
      Measure.map_map eS.measurable hS_meas]
    rfl
  rw [subsetEntropyReal_eq_shannonEntropyReal, subsetEntropyReal_eq_shannonEntropyReal,
    show (p.map (Equiv.piCongrRight fun _ : I ↦ e)).toMeasure = (p.map E).toMeasure from rfl,
    hmap, shannonEntropyReal_map_equiv eS]

/-- Characterization of `IsEntropicRank` via probability mass functions on `I → D` for an
arbitrary finite nonempty measurable singleton alphabet `D : Type`. -/
theorem isEntropicRank_iff_exists_fintype {I : Type*} {h : Finset I → ℝ} :
    IsEntropicRank h ↔
      ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (_ : MeasurableSpace D)
        (_ : MeasurableSingletonClass D) (p : PMF (I → D)),
        ∀ S : Finset I, h S = subsetEntropyReal p.toMeasure S := by
  constructor
  · rintro ⟨n, hn, p, hp⟩
    exact ⟨Fin n, inferInstance, ⟨⟨0, hn⟩⟩, inferInstance, inferInstance, p, hp⟩
  · rintro ⟨D, _, _, _, _, p, hp⟩
    refine ⟨Fintype.card D, Fintype.card_pos,
      p.map (Equiv.piCongrRight fun _ ↦ Fintype.equivFin D), fun S ↦ ?_⟩
    rw [hp S, subsetEntropyReal_map_piCongrRight]

/-- Characterization of `IsEntropicRank` on a finite index type `I` via a family of discrete
random variables `V : I → Ω → D` on a probability space `(Ω, P)`. -/
theorem isEntropicRank_iff_exists_rv {I : Type*} [Finite I] {h : Finset I → ℝ} :
    IsEntropicRank h ↔
      ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (_ : MeasurableSpace D)
        (_ : MeasurableSingletonClass D) (Ω : Type) (_ : MeasurableSpace Ω)
        (P : Measure Ω) (_ : IsProbabilityMeasure P) (V : I → Ω → D),
        (∀ i, Measurable (V i)) ∧ ∀ S : Finset I, h S = subsetEntropyRVReal V P S := by
  rw [isEntropicRank_iff_exists_fintype]
  constructor
  · rintro ⟨D, _, _, _, _, p, hp⟩
    let _ := Fintype.ofFinite I
    let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    let φ : (I → D) → (Fin (Fintype.card I) → D) := fun f j ↦ f (eI.symm j)
    have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (eI.symm j)
    let q : PMF (Fin (Fintype.card I) → D) := p.map φ
    let V : I → (Fin (Fintype.card I) → D) → D := fun i ω ↦ ω (eI i)
    have hV : ∀ i : I, Measurable (V i) := fun i ↦ measurable_pi_apply (eI i)
    refine ⟨D, inferInstance, inferInstance, inferInstance, inferInstance,
      Fin (Fintype.card I) → D, inferInstance, q.toMeasure, inferInstance, V, hV, fun S ↦ ?_⟩
    have hcomp : (fun ω (i : I) ↦ V i ω) ∘ φ = id := by
      ext f i
      simp [V, φ]
    have hmap_q : q.toMeasure = p.toMeasure.map φ := (PMF.toMeasure_map φ p hφ_meas).symm
    rw [hp S, subsetEntropyRVReal_eq_subsetEntropyReal_map hV q.toMeasure S, hmap_q,
      Measure.map_map (measurable_pi_iff.mpr hV) hφ_meas, hcomp, Measure.map_id]
  · rintro ⟨D, _, _, _, _, Ω, _, P, _, V, hV, hp⟩
    let μ : Measure (I → D) := P.map (fun ω i ↦ V i ω)
    have hμ_prob : IsProbabilityMeasure μ :=
      ⟨by rw [Measure.map_apply (measurable_pi_iff.mpr hV) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    refine ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, μ.toPMF, fun S ↦ ?_⟩
    rw [hp S, subsetEntropyRVReal_eq_subsetEntropyReal_map hV P S, μ.toPMF_toMeasure]

private lemma shannonEntropyReal_map_pmf {α β : Type*} [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) {f : α → β} (hf : Measurable f) :
    shannonEntropyReal (p.toMeasure.map f) = pmfShannonEntropyReal (p.map f) := by
  rw [PMF.toMeasure_map f p hf, shannonEntropyReal_toMeasure]

/-- Restricting an entropic rank function `h : Finset I → ℝ` to subsets of `X : Finset I` via
`S.image Subtype.val` preserves `IsEntropicRank`. -/
theorem IsEntropicRank.subtype {I : Type*} [DecidableEq I] {h : Finset I → ℝ}
    (hh : IsEntropicRank h) (X : Finset I) :
    IsEntropicRank (fun S : Finset ↥X ↦ h (S.image Subtype.val)) := by
  obtain ⟨n, hn, p, hp⟩ := hh
  let proj : (I → Fin n) → (↥X → Fin n) := fun f i ↦ f i.val
  refine ⟨n, hn, p.map proj, fun S ↦ ?_⟩
  dsimp only
  rw [hp (S.image Subtype.val)]
  have hmem : ∀ i : ↥(S.image Subtype.val), ∃ hx : i.val ∈ X, (⟨i.val, hx⟩ : ↥X) ∈ S := by
    rintro ⟨x, hx⟩
    obtain ⟨⟨y, hyX⟩, hyS, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨hyX, hyS⟩
  let ψ : (∀ _ : S, Fin n) ≃ (∀ _ : S.image Subtype.val, Fin n) :=
    { toFun := fun g i ↦ g ⟨⟨i.val, (hmem i).1⟩, (hmem i).2⟩
      invFun := fun f j ↦ f ⟨j.val.val, Finset.mem_image_of_mem Subtype.val j.property⟩
      left_inv := fun g ↦ by ext ⟨⟨x, hx⟩, hS⟩; rfl
      right_inv := fun f ↦ by ext ⟨x, hx⟩; rfl }
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hS_meas : Measurable (S.restrict : (↥X → Fin n) → (∀ _ : S, Fin n)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hSI_meas : Measurable ((S.image Subtype.val).restrict :
      (I → Fin n) → (∀ _ : S.image Subtype.val, Fin n)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  rw [subsetEntropyReal_eq_shannonEntropyReal, subsetEntropyReal_eq_shannonEntropyReal,
    ← PMF.toMeasure_map proj p hproj_meas, Measure.map_map hS_meas hproj_meas,
    shannonEntropyReal_map_pmf p (hS_meas.comp hproj_meas),
    shannonEntropyReal_map_pmf p hSI_meas,
    show (S.image Subtype.val).restrict = ψ ∘ (S.restrict ∘ proj) from rfl,
    ← PMF.map_comp]
  exact pmfShannonEntropyReal_map_of_injective _ ψ.injective

/-- Extending an entropic rank function `h : Finset ↥X → ℝ` to `Finset I` via
`S ↦ h (S.subtype (· ∈ X))` preserves `IsEntropicRank` by padding coordinates outside `X` with
a deterministic constant `0 : Fin n`. -/
theorem IsEntropicRank.extend_const {I : Type*} [DecidableEq I] {X : Finset I}
    {h : Finset ↥X → ℝ} (hh : IsEntropicRank h) :
    IsEntropicRank (fun S : Finset I ↦ h (S.subtype (· ∈ X))) := by
  obtain ⟨n, hn, p, hp⟩ := hh
  let extend : (↥X → Fin n) → (I → Fin n) :=
    fun f i ↦ if hi : i ∈ X then f ⟨i, hi⟩ else ⟨0, hn⟩
  refine ⟨n, hn, p.map extend, fun S ↦ ?_⟩
  dsimp only
  rw [hp (S.subtype (· ∈ X))]
  let φ : (∀ _ : S.subtype (· ∈ X), Fin n) → (∀ _ : S, Fin n) :=
    fun g i ↦ if hi : i.val ∈ X then g ⟨⟨i.val, hi⟩, Finset.mem_subtype.mpr i.property⟩ else ⟨0, hn⟩
  have hφ_inj : Function.Injective φ := fun g₁ g₂ heq ↦ by
    funext ⟨⟨j, hjX⟩, hjS⟩
    have hj : j ∈ S := Finset.mem_subtype.mp hjS
    have hval := congrFun heq ⟨j, hj⟩
    simpa [φ, hjX] using hval
  have hext_meas : Measurable extend := measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i ∈ X
    · have heq : (fun f : ↥X → Fin n ↦ extend f i) = fun f ↦ f ⟨i, hi⟩ := by
        ext f
        simp [extend, hi]
      rw [heq]
      exact measurable_pi_apply (⟨i, hi⟩ : ↥X)
    · have heq : (fun f : ↥X → Fin n ↦ extend f i) = fun _ ↦ (⟨0, hn⟩ : Fin n) := by
        ext f
        simp [extend, hi]
      rw [heq]
      exact measurable_const
  have hS_meas : Measurable (S.restrict : (I → Fin n) → (∀ _ : S, Fin n)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hSX_meas : Measurable ((S.subtype (· ∈ X)).restrict :
      (↥X → Fin n) → (∀ _ : S.subtype (· ∈ X), Fin n)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hcomp : S.restrict ∘ extend = φ ∘ (S.subtype (· ∈ X)).restrict := by
    ext f ⟨i, hi⟩
    by_cases hiX : i ∈ X <;> simp [extend, φ, hiX]
  rw [subsetEntropyReal_eq_shannonEntropyReal, subsetEntropyReal_eq_shannonEntropyReal,
    ← PMF.toMeasure_map extend p hext_meas, Measure.map_map hS_meas hext_meas,
    shannonEntropyReal_map_pmf p (hS_meas.comp hext_meas),
    shannonEntropyReal_map_pmf p hSX_meas,
    hcomp, ← PMF.map_comp]
  exact (pmfShannonEntropyReal_map_of_injective _ hφ_inj).symm

/-- The identically zero set function on `Finset I` is an entropic rank function. -/
theorem IsEntropicRank.zero {I : Type*} :
    IsEntropicRank (fun _ : Finset I ↦ (0 : ℝ)) := by
  classical
  refine ⟨1, Nat.one_pos, PMF.pure (fun _ ↦ (0 : Fin 1)), fun S ↦ ?_⟩
  have hmap : (PMF.pure (fun _ : I ↦ (0 : Fin 1))).toMeasure.map S.restrict =
      Measure.dirac (S.restrict fun _ : I ↦ (0 : Fin 1)) := by
    rw [PMF.toMeasure_pure, Measure.map_dirac]
  dsimp only
  rw [subsetEntropyReal_eq_shannonEntropyReal, hmap, shannonEntropyReal_dirac]

end EntropicRank

/-! ### Continuous Shannon-entropy realization, modular rank, and acyclic realization -/

section AcyclicModular

private lemma continuous_finset_sum_real {α X : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- **Continuous Shannon-entropy realization**: for every `2 ≤ n` and every real target
`0 ≤ c ≤ Real.log n`, there exists a probability mass function `p : PMF (Fin n)` with
`pmfShannonEntropyReal p = c`. -/
theorem exists_pmf_shannonEntropyReal_eq {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc0 : 0 ≤ c)
    (hcn : c ≤ Real.log n) : ∃ p : PMF (Fin n), pmfShannonEntropyReal p = c := by
  have hn_pos : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let x₀ : Fin n := ⟨0, hn_pos⟩
  let p₀ : PMF (Fin n) := PMF.pure x₀
  let p₁ : PMF (Fin n) := PMF.uniformFintype (Fin n)
  let u : ℝ → ℝ := fun t ↦ min 1 (max 0 t)
  have hu_nn : ∀ t : ℝ, 0 ≤ u t := fun t ↦ le_min zero_le_one (le_max_left 0 t)
  have hu_le : ∀ t : ℝ, u t ≤ 1 := fun t ↦ min_le_left 1 _
  have hab : ∀ t : ℝ, (1 - u t).toNNReal + (u t).toNNReal = 1 := fun t ↦ by
    ext
    simp [max_eq_left (sub_nonneg.mpr (hu_le t)), max_eq_left (hu_nn t)]
  let q : ℝ → PMF (Fin n) := fun t ↦ p₀.mix (hab t) p₁
  let g : ℝ → ℝ := fun t ↦ pmfShannonEntropyReal (q t)
  have hg0 : g 0 = 0 := by
    have hq0 : q 0 = p₀ := by
      ext x
      have hu0 : u 0 = 0 := by simp [u]
      simp [q, PMF.mix_apply, hu0]
    rw [show g 0 = pmfShannonEntropyReal (q 0) from rfl, hq0, pmfShannonEntropyReal_pure]
  have hg1 : g 1 = Real.log n := by
    have hq1 : q 1 = p₁ := by
      ext x
      have hu1 : u 1 = 1 := by simp [u]
      simp [q, PMF.mix_apply, hu1]
    have hlog1 : pmfShannonEntropyReal p₁ = Real.log (Fintype.card (Fin n)) :=
      (pmfShannonEntropyReal_eq_log_card_iff p₁).mpr rfl
    rw [show g 1 = pmfShannonEntropyReal (q 1) from rfl, hq1, hlog1, Fintype.card_fin]
  have hg_cont : Continuous g := by
    have hsum : g = fun t ↦ ∑ x : Fin n, Real.negMulLog (q t x).toReal := by
      ext t
      exact pmfShannonEntropyReal_def (q t)
    rw [hsum]
    refine continuous_finset_sum_real Finset.univ fun x _ ↦ Real.continuous_negMulLog.comp ?_
    have hterm : (fun t ↦ (q t x).toReal) =
        fun t ↦ (1 - u t) * (p₀ x).toReal + u t * (p₁ x).toReal := by
      ext t
      rw [PMF.mix_apply,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₀.apply_ne_top x))
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₁.apply_ne_top x)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
        Real.coe_toNNReal _ (sub_nonneg.mpr (hu_le t)), Real.coe_toNNReal _ (hu_nn t)]
    rw [hterm]
    have hu_cont : Continuous u := continuous_const.min (continuous_const.max continuous_id)
    exact ((continuous_const.sub hu_cont).mul continuous_const).add (hu_cont.mul continuous_const)
  have hmem : c ∈ Set.Icc (g 0) (g 1) := by
    rw [hg0, hg1]
    exact ⟨hc0, hcn⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont.continuousOn hmem
  exact ⟨q t, ht⟩

private lemma pmfShannonEntropyReal_eq_log_mul_pmfEntropyBase {X : Type*} [Fintype X]
    {n : ℕ} (hn : 2 ≤ n) (p : PMF X) :
    pmfShannonEntropyReal p = Real.log n * pmfEntropyBase n p := by
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hnn : 0 ≤ Real.log n * pmfEntropyBase n p :=
    mul_nonneg hlog_pos.le (pmfEntropyBase_nonneg n p)
  rw [← toReal_pmfShannonEntropy p, pmfShannonEntropy_eq_ofReal_log_mul_pmfEntropyBase hn p,
    ENNReal.toReal_ofReal hnn]

private lemma pmf_pi_map_restrict {I : Type*} [Fintype I]
    {α : I → Type*} [∀ i, Finite (α i)] (q : ∀ i, PMF (α i)) (S : Finset I) :
    (PMF.pi q).map S.restrict = PMF.pi (fun i : S ↦ q i.val) := by
  classical
  let _ := fun i ↦ Fintype.ofFinite (α i)
  let T : Type _ := {i : I // i ∉ S}
  let splitEquiv : (∀ i : S, α i.val) × (∀ i : T, α i.val) ≃ (∀ i : I, α i) :=
    { toFun := fun ⟨g, h⟩ i ↦ if hi : i ∈ S then g ⟨i, hi⟩ else h ⟨i, hi⟩
      invFun := fun f ↦ (S.restrict f, fun i ↦ f i.val)
      left_inv := fun ⟨g, h⟩ ↦ by
        ext1
        · ext ⟨i, hi⟩
          simp [hi]
        · ext ⟨i, hi⟩
          simp [hi]
      right_inv := fun f ↦ by
        ext i
        by_cases hi : i ∈ S <;> simp [hi] }
  let allEquiv : S ⊕ T ≃ I :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i ↦ if hi : i ∈ S then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, hi⟩
      left_inv := fun x ↦ by
        rcases x with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simp [hi]
      right_inv := fun i ↦ by
        by_cases hi : i ∈ S <;> simp [hi] }
  ext g
  rw [PMF.map_apply, tsum_fintype, ← splitEquiv.sum_comp, Fintype.sum_prod_type]
  have hrestrict : ∀ (g' : ∀ i : S, α i.val) (h : ∀ i : T, α i.val),
      S.restrict (splitEquiv (g', h)) = g' := fun g' h ↦ by
    ext ⟨i, hi⟩
    simp [splitEquiv, hi]
  simp_rw [hrestrict]
  rw [Finset.sum_eq_single g]
  · simp only [↓reduceIte, PMF.pi_apply]
    have hprod : ∀ h : ∀ i : T, α i.val,
        (∏ i : I, q i (splitEquiv (g, h) i)) =
          (∏ i : S, q i.val (g i)) * ∏ i : T, q i.val (h i) := fun h ↦ by
      rw [← allEquiv.prod_comp, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
        simp [allEquiv, splitEquiv, hi]
        rfl
      · refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
        simp [allEquiv, splitEquiv, hi]
        rfl
    simp_rw [hprod, ← Finset.mul_sum]
    have hsum_T : (∑ h : ∀ i : T, α i.val, ∏ i : T, q i.val (h i)) = 1 := by
      have htsum : (∑' h : ∀ i : T, α i.val, PMF.pi (fun i : T ↦ q i.val) h) = 1 :=
        (PMF.pi (fun i : T ↦ q i.val)).tsum_coe
      rw [tsum_fintype] at htsum
      refine (Finset.sum_congr rfl fun h _ ↦ ?_).trans htsum
      exact (PMF.pi_apply (fun i : T ↦ q i.val) h).symm
    rw [hsum_T, mul_one]
  · intro g' _ hg'
    exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim (hg' heq.symm)
  · intro hg
    exact False.elim (hg (Finset.mem_univ g))

/-- **Modular entropic realizability**: every nonnegative weight vector `w : I → ℝ` on a finite
index type `I` defines an entropic polymatroid rank function `S ↦ ∑ i ∈ S, w i`. -/
theorem isEntropicRank_modular {I : Type*} [Finite I] (w : I → ℝ)
    (hw : ∀ i : I, 0 ≤ w i) :
    IsEntropicRank (fun S : Finset I ↦ ∑ i ∈ S, w i) := by
  classical
  let _ := Fintype.ofFinite I
  let W : ℝ := ∑ i : I, w i
  let n : ℕ := max 2 (Nat.ceil (Real.exp W))
  have hn2 : 2 ≤ n := le_max_left 2 _
  have hn_pos : 0 < n := by omega
  have hW_le : W ≤ Real.log n := by
    have hexp_le : Real.exp W ≤ (n : ℝ) :=
      (Nat.le_ceil (Real.exp W)).trans (Nat.cast_le.mpr (le_max_right 2 _))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos W) hexp_le
  have hexists : ∀ i : I, ∃ qi : PMF (Fin n), pmfShannonEntropyReal qi = w i := fun i ↦
    exists_pmf_shannonEntropyReal_eq hn2 (hw i)
      ((Finset.single_le_sum (fun j _ ↦ hw j) (Finset.mem_univ i)).trans hW_le)
  let q : I → PMF (Fin n) := fun i ↦ Classical.choose (hexists i)
  have hq : ∀ i : I, pmfShannonEntropyReal (q i) = w i :=
    fun i ↦ Classical.choose_spec (hexists i)
  refine ⟨n, hn_pos, PMF.pi q, fun S ↦ ?_⟩
  have hS_meas : Measurable (S.restrict : (I → Fin n) → (∀ _ : S, Fin n)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  dsimp only
  rw [subsetEntropyReal_eq_shannonEntropyReal, PMF.toMeasure_map S.restrict (PMF.pi q) hS_meas,
    shannonEntropyReal_toMeasure, pmf_pi_map_restrict,
    pmfShannonEntropyReal_eq_log_mul_pmfEntropyBase hn2,
    pmfEntropyBase_pi, Finset.mul_sum]
  have hterm : ∑ i : S, Real.log n * pmfEntropyBase n (q i.val) = ∑ i : S, w i.val :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← pmfShannonEntropyReal_eq_log_mul_pmfEntropyBase hn2, hq i.val]
  rw [hterm, Finset.sum_coe_sort S w]

/-- **Acyclic modular minorant theorem**: for any polymatroid rank function `h : Finset I → ℝ` on
a finite index type `I` and any finite family `deps` of zero-conditional-rank pairs `(d.1, d.2)`
(`condRank h d.2 d.1 = 0`) whose dependency digraph `u → v` (`∃ d ∈ deps, u ∈ d.1 ∧ v ∈ d.2`) is
acyclic, there exists a modular entropic rank function `h' ≤ h` agreeing with `h` on `Finset.univ`
and preserving `condRank h' d.2 d.1 = 0` for all `d ∈ deps`. -/
theorem IsPolymatroidRank.exists_isEntropicRank_of_acyclic {I : Type*} [Fintype I] [DecidableEq I]
    {h : Finset I → ℝ} (hh : IsPolymatroidRank h) (deps : Finset (Finset I × Finset I))
    (hacyc : (⟨fun u v : I ↦ ∃ d ∈ deps, u ∈ d.1 ∧ v ∈ d.2⟩ : Digraph I).IsAcyclic)
    (hdeps : ∀ d ∈ deps, condRank h d.2 d.1 = 0) :
    ∃ h' : Finset I → ℝ, IsEntropicRank h' ∧ h' Finset.univ = h Finset.univ ∧
      (∀ S : Finset I, h' S ≤ h S) ∧ (∀ d ∈ deps, condRank h' d.2 d.1 = 0) := by
  let D : Digraph I := ⟨fun u v ↦ ∃ d ∈ deps, u ∈ d.1 ∧ v ∈ d.2⟩
  obtain ⟨e, he⟩ := (D.isAcyclic_iff_exists_equiv_fin).mp hacyc
  let n : ℕ := Fintype.card I
  let P : Fin n → Finset I := fun r ↦ (Finset.univ.filter (· < r)).image e.symm
  let Q : Fin n → Finset I := fun r ↦ (Finset.univ.filter (· ≤ r)).image e.symm
  have hQP : ∀ r : Fin n, Q r = insert (e.symm r) (P r) := fun r ↦ by
    have hins : Finset.univ.filter (· ≤ r) = insert r (Finset.univ.filter (· < r)) := by
      ext j
      simp [le_iff_eq_or_lt]
    dsimp only [Q, P]
    rw [hins, Finset.image_insert]
  let w : I → ℝ := fun i ↦ h (Q (e i)) - h (P (e i))
  have hw : ∀ i : I, 0 ≤ w i := fun i ↦ by
    dsimp only [w]
    rw [hQP (e i)]
    exact sub_nonneg.mpr (hh.mono (Finset.subset_insert _ _))
  let h' : Finset I → ℝ := fun S ↦ ∑ i ∈ S, w i
  have himg_univ : Finset.univ.image (e.symm : Fin n → I) = Finset.univ := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨e i, e.symm_apply_apply i⟩
  have huniv : h' Finset.univ = h Finset.univ := by
    have htele := hh.eq_sum_fin_insert_sub e.symm
    rw [himg_univ] at htele
    rw [htele, ← e.sum_comp]
  have hle : ∀ S : Finset I, h' S ≤ h S := fun S ↦ by
    let g : Finset I → ℝ := fun A ↦ h (S ∩ A)
    have hg : IsPolymatroidRank g :=
      ⟨by simp [g, hh.map_empty],
        fun A B hAB ↦ hh.mono (Finset.inter_subset_inter_left hAB), fun A B ↦ by
          dsimp only [g]
          rw [Finset.inter_union_distrib_left, Finset.inter_inter_distrib_left]
          exact hh.submodular (S ∩ A) (S ∩ B)⟩
    have htele := hg.eq_sum_fin_insert_sub e.symm
    rw [himg_univ] at htele
    change ∑ i ∈ S, w i ≤ h S
    rw [show g Finset.univ = h S by simp [g], ← e.sum_comp] at htele
    have hS_ite : ∑ i ∈ S, w i = ∑ i : I, if i ∈ S then w i else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    rw [htele, hS_ite]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    dsimp only [g]
    have hQeq : Finset.image e.symm {x | x ≤ e i} = insert i (P (e i)) := by
      simpa [Q] using hQP (e i)
    have hPeq : Finset.image e.symm {x | x < e i} = P (e i) := rfl
    rw [hQeq, hPeq]
    by_cases hiS : i ∈ S
    · rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hiS), Finset.inter_insert_of_mem hiS]
      dsimp only [w]
      rw [show Q (e i) = insert i (P (e i)) by simpa [Q] using hQP (e i)]
      exact hh.insert_sub_le_insert_sub Finset.inter_subset_right i
    · rw [ite_eq_right_iff.mpr fun hmem ↦ False.elim (hiS hmem),
        Finset.inter_insert_of_notMem hiS, sub_self]
  have hdeps' : ∀ d ∈ deps, condRank h' d.2 d.1 = 0 := fun d hd ↦ by
    have hcond0 : condRank h d.2 d.1 = 0 := hdeps d hd
    have hw_zero : ∀ v ∈ d.2 \ d.1, w v = 0 := fun v hv ↦ by
      obtain ⟨hv2, hv1⟩ := Finset.mem_sdiff.mp hv
      have hd1_sub : d.1 ⊆ P (e v) := fun u hu ↦ by
        have hadj : D.Adj u v := ⟨d, hd, hu, hv2⟩
        have hlt : e u < e v := he hadj
        exact Finset.mem_image.mpr
          ⟨e u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, e.symm_apply_apply u⟩
      have hQPi : Q (e v) = insert v (P (e v)) := by simpa using hQP (e v)
      have hle_d1 : w v ≤ h (insert v d.1) - h d.1 := by
        dsimp only [w]
        rw [hQPi]
        exact hh.insert_sub_le_insert_sub hd1_sub v
      have hins_sub : insert v d.1 ⊆ d.2 ∪ d.1 :=
        Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left d.1 hv2, Finset.subset_union_right⟩
      have hle_cond : h (insert v d.1) - h d.1 ≤ condRank h d.2 d.1 := by
        rw [condRank_def]
        exact sub_le_sub_right (hh.mono hins_sub) (h d.1)
      linarith [hw v]
    have hunion_split : d.2 ∪ d.1 = (d.2 \ d.1) ∪ d.1 := (Finset.sdiff_union_self_eq_union).symm
    rw [condRank_def]
    dsimp only [h']
    rw [hunion_split, Finset.sum_union Finset.sdiff_disjoint, add_sub_cancel_right]
    exact Finset.sum_eq_zero hw_zero
  exact ⟨h', isEntropicRank_modular w hw, huniv, hle, hdeps'⟩

end AcyclicModular

/-! ### Non-vacuity and separation witnesses on `[Nontrivial]` carriers -/

section Witnesses

/-- Witness on `Fin 2` of an entropic polymatroid rank function that is strictly submodular
(`h ({0} ∪ {1}) + h ({0} ∩ {1}) < h {0} + h {1}`) and hence nonmodular: the joint entropy of two
identical fair bits takes values `h ∅ = 0` and `h {0} = h {1} = h {0, 1} = log 2`. -/
theorem exists_fin_two_isEntropicRank_nonmodular :
    ∃ h : Finset (Fin 2) → ℝ, IsEntropicRank h ∧
      h ({0} ∪ {1}) + h ({0} ∩ {1}) < h {0} + h {1} ∧
      ¬ ∃ w : Fin 2 → ℝ, ∀ S : Finset (Fin 2), h S = ∑ i ∈ S, w i := by
  let diag : Bool → (Fin 2 → Fin 2) := fun b _ ↦ if b then 1 else 0
  let p : PMF (Fin 2 → Fin 2) := (PMF.uniformFintype Bool).map diag
  let h : Finset (Fin 2) → ℝ := subsetEntropyReal p.toMeasure
  have hent : IsEntropicRank h := ⟨2, by norm_num, p, fun _ ↦ rfl⟩
  have heval : ∀ S : Finset (Fin 2), (0 : Fin 2) ∈ S ∨ (1 : Fin 2) ∈ S → h S = Real.log 2 := by
    intro S hmem
    have hS_meas : Measurable (S.restrict : (Fin 2 → Fin 2) → (∀ _ : S, Fin 2)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
    have hinj : Function.Injective (S.restrict ∘ diag) := by
      intro b₁ b₂ heq
      rcases hmem with h0 | h1
      · have hval := congrFun heq ⟨0, h0⟩
        cases b₁ <;> cases b₂ <;> simp [diag] at hval ⊢
      · have hval := congrFun heq ⟨1, h1⟩
        cases b₁ <;> cases b₂ <;> simp [diag] at hval ⊢
    have hlog : pmfShannonEntropyReal (PMF.uniformFintype Bool) = Real.log (Fintype.card Bool) :=
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl
    rw [show h S = subsetEntropyReal p.toMeasure S from rfl,
      subsetEntropyReal_eq_shannonEntropyReal, PMF.toMeasure_map S.restrict p hS_meas,
      shannonEntropyReal_toMeasure,
      show p.map S.restrict = (PMF.uniformFintype Bool).map (S.restrict ∘ diag) from
        PMF.map_comp _ _ _,
      pmfShannonEntropyReal_map_of_injective _ hinj, hlog, Fintype.card_bool]
    norm_num
  have h0 : h {0} = Real.log 2 := heval {0} (Or.inl (Finset.mem_singleton_self 0))
  have h1 : h {1} = Real.log 2 := heval {1} (Or.inr (Finset.mem_singleton_self 1))
  have h01 : h ({0} ∪ {1}) = Real.log 2 :=
    heval ({0} ∪ {1}) (Or.inl (Finset.mem_union_left {1} (Finset.mem_singleton_self 0)))
  have hinter : ({0} ∩ {1} : Finset (Fin 2)) = ∅ := by decide
  have h01_inter : h ({0} ∩ {1}) = 0 := by rw [hinter, hent.map_empty]
  have hstrict : h ({0} ∪ {1}) + h ({0} ∩ {1}) < h {0} + h {1} := by
    rw [h01, h01_inter, h0, h1]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  refine ⟨h, hent, hstrict, ?_⟩
  rintro ⟨w, hw⟩
  have hdisj : Disjoint ({0} : Finset (Fin 2)) {1} := by decide
  have hu : h ({0} ∪ {1}) = w 0 + w 1 := by
    rw [hw ({0} ∪ {1}), Finset.sum_union hdisj, Finset.sum_singleton, Finset.sum_singleton]
  have hi : h ({0} ∩ {1}) = 0 := by rw [hinter, hw ∅, Finset.sum_empty]
  have hw0 : h {0} = w 0 := by rw [hw {0}, Finset.sum_singleton]
  have hw1 : h {1} = w 1 := by rw [hw {1}, Finset.sum_singleton]
  linarith

/-- Witness on `Fin 2` showing strictness of both left and right functional-determination
substitution inequalities when `condRank f {1} {0} = 0` holds without the symmetric relation
`condRank f {0} {1} = 0`. -/
theorem exists_fin_two_condRank_subst_strict :
    ∃ f : Finset (Fin 2) → ℝ, IsPolymatroidRank f ∧
      condRank f {1} {0} = 0 ∧
      condRank f (insert 1 ∅) ∅ < condRank f (insert 0 ∅) ∅ ∧
      condRank f {0} (insert 0 ∅) < condRank f {0} (insert 1 ∅) := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ if (0 : Fin 2) ∈ S then 1 else 0
  have hf : IsPolymatroidRank f := by
    refine ⟨by simp [f], fun A B hAB ↦ ?_, fun A B ↦ ?_⟩
    · dsimp only [f]
      by_cases hA : (0 : Fin 2) ∈ A
      · simp [hA, hAB hA]
      · simp only [hA, ↓reduceIte]
        split_ifs <;> norm_num
    · dsimp only [f]
      by_cases hA : (0 : Fin 2) ∈ A <;> by_cases hB : (0 : Fin 2) ∈ B <;>
        simp [hA, hB]
  have h10 : condRank f {1} {0} = 0 := by
    have hunion : ({1} ∪ {0} : Finset (Fin 2)) = {0, 1} := by decide
    simp [condRank_def, hunion, f]
  have hleft : condRank f (insert 1 ∅) ∅ < condRank f (insert 0 ∅) ∅ := by
    simp [condRank_def, f]
  have hright : condRank f {0} (insert 0 ∅) < condRank f {0} (insert 1 ∅) := by
    simp [condRank_def, f]
  exact ⟨f, hf, h10, hleft, hright⟩

end Witnesses

end

end

end PaperLib.InformationTheory
