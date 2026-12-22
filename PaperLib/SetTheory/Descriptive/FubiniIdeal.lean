/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Baire.CategoryQuantifier

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Topology.Baire.KuratowskiUlam

/-!
# Bundled $\sigma$-Ideals, Fubini Products, and Mendez Mixed Measure--Category Ideals

This module formalizes bundled $\sigma$-ideals, the measurable-envelope Fubini product
$\mathcal{I} \otimes \mathcal{J}$, Fubini and Kuratowski--Ulam product identifications, and
Mendez's mixed measure--category $\sigma$-ideals on Borel product spaces and $\mathbb{R}^2$,
all unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Descriptive.SigmaIdeal`, `Descriptive.SigmaIdeal.IsProper`,
  `Descriptive.SigmaIdeal.instCompleteLattice`: bundled $\sigma$-ideals on an arbitrary type $X$,
  properness ($X \notin \mathcal{I}$), and their complete lattice under inclusion (with binary join
  $\mathcal{I} \sqcup \mathcal{J} = \{A \cup B \mid A \in \mathcal{I},\; B \in \mathcal{J}\}$).
- `Descriptive.SigmaIdeal.meagre`, `Descriptive.SigmaIdeal.measureNull`: canonical meagre
  $\mathcal{M}(X)$ and $\mu$-null $\mathcal{N}(\mu)$ $\sigma$-ideals.
- `Descriptive.SigmaIdeal.nonIdealSections`, `Descriptive.SigmaIdeal.fubiniProd`: the
  non-$\mathcal{J}$ horizontal section locus $\Phi_{\mathcal{J}}(B) = \{x \in X \mid
  B_x \notin \mathcal{J}\}$ and the measurable-envelope Fubini product $\mathcal{I} \otimes
  \mathcal{J}$.
- `Descriptive.SigmaIdeal.mendezMeagreNull`, `Descriptive.SigmaIdeal.mendezNullMeagre`,
  `Descriptive.SigmaIdeal.realMeagreMeagre`, `Descriptive.SigmaIdeal.realNullNull`,
  `Descriptive.SigmaIdeal.realMeagreNull`, `Descriptive.SigmaIdeal.realNullMeagre`,
  `Descriptive.SigmaIdeal.realPlaneIdeals`: Mendez's mixed measure--category $\sigma$-ideals and
  the four canonical Fubini-product $\sigma$-ideals on $\mathbb{R}^2$.
- `Descriptive.SigmaIdeal.shearedDiffSet`: the sheared difference set
  $\{(x, y) \in \mathbb{R}^2 \mid y - x \in S\}$.

## Main results

- `MeasurableSet.nonIdealSections_meagre`, `MeasurableSet.nonIdealSections_measureNull`,
  `MeasurableSet.mem_fubiniProd_iff`, `Descriptive.SigmaIdeal.mem_fubiniProd_prod_iff`,
  `Descriptive.SigmaIdeal.isProper_fubiniProd_iff`: Borel/Tonelli measurability of section loci,
  exact measurable criterion $D \in \mathcal{I} \otimes \mathcal{J} \iff \Phi_{\mathcal{J}}(D) \in
  \mathcal{I}$, rectangle membership rules, and preservation of properness.
- `Descriptive.SigmaIdeal.measureNull_fubiniProd_measureNull`,
  `Descriptive.SigmaIdeal.meagre_fubiniProd_meagre`: Fubini--Tonelli identification
  $\mathcal{N}(\mu) \otimes \mathcal{N}(\nu) = \mathcal{N}(\mu \times \nu)$ and Kuratowski--Ulam
  identification $\mathcal{M}(X) \otimes \mathcal{M}(Y) = \mathcal{M}(X \times Y)$.
- `Descriptive.SigmaIdeal.exists_disjoint_borel_strip_mendez_univ`,
  `Descriptive.SigmaIdeal.exists_disjoint_borel_pure_and_mendez_univ`,
  `Descriptive.SigmaIdeal.realMeagreNull_sup_realNullMeagre`,
  `Descriptive.SigmaIdeal.realPure_sup_realMixed_eq_top`: Mendez's two orthogonal Borel
  decompositions of $\mathbb{R}^2$ and the resulting top-join identities.
- `Descriptive.SigmaIdeal.exists_measurableSet_mem_and_notMem_of_mem_realPlaneIdeals`,
  `Descriptive.SigmaIdeal.not_le_of_mem_realPlaneIdeals`: all twelve pairwise Borel non-inclusions
  among the four canonical Fubini-product $\sigma$-ideals on $\mathbb{R}^2$.
- `Descriptive.SigmaIdeal.exists_measurableSet_mem_meagre_fubiniProd_measureNull_swap_notMem`,
  `Descriptive.SigmaIdeal.exists_measurableSet_mem_measureNull_fubiniProd_meagre_swap_notMem`:
  coordinate-swap asymmetry between $\mathcal{M}(\mathbb{R}) \otimes \mathcal{N}(\lambda)$ and
  $\mathcal{N}(\lambda) \otimes \mathcal{M}(\mathbb{R})$.

## References

- C. G. Mendez, *On sigma-ideals of sets*, Proc. Amer. Math. Soc. **60** (1976), 124--128,
  doi:10.1090/s0002-9939-1976-0417359-8.
- C. G. Mendez, *On the sigma-ideals of sets*, Proc. Amer. Math. Soc. **72** (1978), 159--162,
  doi:10.1090/s0002-9939-1978-0499091-1.
- J. C. Oxtoby, *Measure and Category*, Graduate Texts in Mathematics **2**, Springer-Verlag,
  New York, 1980, doi:10.1007/978-1-4684-9339-9.
- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer-Verlag, New York, 1995, doi:10.1007/978-1-4612-4190-4, ISBN 0-387-94374-9.
- I. Recław and P. Zakrzewski, *Fubini properties of ideals*, Real Anal. Exchange **25** (1999),
  no. 1, 565--578, doi:10.2307/44154014.
- M. Balcerzak and S. Głąb, *Ideals without Darboux property*, Acta Math. Hungar. **126** (2010),
  241--252, doi:10.1007/s10474-009-9039-y.
* Marek Balcerzak, Michał Popławski, *Extending Theorems of Boros and Menzer*, arXiv:2603.25609
  (2026) (source licensed under CC BY 4.0).

## Tags

sigma-ideal, Fubini product, Kuratowski--Ulam, Mendez ideal, Baire category, descriptive set theory
-/

public section

open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal

namespace Descriptive

/-! ### Bundled $\sigma$-Ideals, Properness, and Complete Lattice Structure -/

/-- A bundled **$\sigma$-ideal** on $X$ is a family `sets` of subsets of $X$ containing $\emptyset$,
closed downward under subsets, and closed under countable unions indexed by $\mathbb{N}$. -/
structure SigmaIdeal (X : Type*) where
  /-- Underlying family of negligible subsets of $X$. -/
  sets : Set (Set X)
  /-- The empty set belongs to a $\sigma$-ideal. -/
  empty_mem' : ∅ ∈ sets
  /-- Downward closure of a $\sigma$-ideal under subsets. -/
  subset_mem' : ∀ ⦃A B : Set X⦄, A ⊆ B → B ∈ sets → A ∈ sets
  /-- Closure of a $\sigma$-ideal under countable unions indexed by $\mathbb{N}$. -/
  iUnion_mem' : ∀ ⦃f : ℕ → Set X⦄, (∀ n, f n ∈ sets) → (⋃ n, f n) ∈ sets

namespace SigmaIdeal

section Basic

variable {X : Type*}

/-- `SetLike` instance viewing `I : SigmaIdeal X` as a predicate on `Set X`. -/
instance instSetLike : SetLike (SigmaIdeal X) (Set X) where
  coe := SigmaIdeal.sets
  coe_injective I J h := by cases I; cases J; congr

/-- Partial order by set inclusion on `SigmaIdeal X`. -/
instance instPartialOrder : PartialOrder (SigmaIdeal X) := .ofSetLike (SigmaIdeal X)

@[simp] lemma sets_eq_coe (I : SigmaIdeal X) : I.sets = (I : Set (Set X)) := rfl

@[simp, grind =] lemma mem_mk {S : Set (Set X)} {he hs hu} {A : Set X} :
    A ∈ (⟨S, he, hs, hu⟩ : SigmaIdeal X) ↔ A ∈ S := Iff.rfl

@[grind =] lemma mem_sets {I : SigmaIdeal X} {A : Set X} : A ∈ I.sets ↔ A ∈ I := Iff.rfl

/-- Extensionality of $\sigma$-ideals via subset membership. -/
@[ext] theorem ext {I J : SigmaIdeal X} (h : ∀ A : Set X, A ∈ I ↔ A ∈ J) : I = J := SetLike.ext h

/-- The empty set belongs to every $\sigma$-ideal. -/
@[simp] theorem empty_mem (I : SigmaIdeal X) : (∅ : Set X) ∈ I := I.empty_mem'

/-- Downward closure: any subset of a member of `I` belongs to `I`. -/
theorem subset_mem {I : SigmaIdeal X} {A B : Set X} (hAB : A ⊆ B) (hB : B ∈ I) : A ∈ I :=
  I.subset_mem' hAB hB

/-- Receiver-first alias of `subset_mem`. -/
theorem mono (I : SigmaIdeal X) {A B : Set X} (hAB : A ⊆ B) (hB : B ∈ I) : A ∈ I :=
  I.subset_mem' hAB hB

/-- Binary union closure for a $\sigma$-ideal. -/
theorem union_mem {I : SigmaIdeal X} {A B : Set X} (hA : A ∈ I) (hB : B ∈ I) : A ∪ B ∈ I := by
  let f : ℕ → Set X := fun n ↦ if n = 0 then A else B
  have hunion : (⋃ n, f n) = A ∪ B := by
    ext x
    simp only [mem_iUnion, mem_union, f]
    exact ⟨fun ⟨n, hn⟩ ↦ by split_ifs at hn <;> [exact Or.inl hn; exact Or.inr hn],
      fun h ↦ h.elim (fun hx ↦ ⟨0, by simpa using hx⟩) (fun hx ↦ ⟨1, by simpa using hx⟩)⟩
  exact hunion ▸ I.iUnion_mem' fun n ↦ by dsimp [f]; split_ifs <;> assumption

@[simp] theorem union_mem_iff {I : SigmaIdeal X} {A B : Set X} : A ∪ B ∈ I ↔ A ∈ I ∧ B ∈ I :=
  ⟨fun h ↦ ⟨I.subset_mem subset_union_left h, I.subset_mem subset_union_right h⟩,
    fun ⟨hA, hB⟩ ↦ I.union_mem hA hB⟩

/-- Finite union closure over a `Finset` for a $\sigma$-ideal. -/
theorem biUnion_finset_mem {ι : Type*} {I : SigmaIdeal X} {s : Finset ι} {f : ι → Set X}
    (hf : ∀ i ∈ s, f i ∈ I) : (⋃ i ∈ s, f i) ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact I.union_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Countable union closure over any countable index type `ι`. -/
theorem iUnion_mem {ι : Sort*} [Countable ι] {I : SigmaIdeal X} {f : ι → Set X}
    (hf : ∀ i, f i ∈ I) : (⋃ i, f i) ∈ I := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  · obtain ⟨g, hg⟩ := exists_surjective_nat ι
    exact hg.iUnion_comp f ▸ I.iUnion_mem' fun n ↦ hf (g n)

theorem iUnion_mem_iff {ι : Sort*} [Countable ι] {I : SigmaIdeal X} {f : ι → Set X} :
    (⋃ i, f i) ∈ I ↔ ∀ i, f i ∈ I :=
  ⟨fun h i ↦ I.subset_mem (subset_iUnion f i) h, I.iUnion_mem⟩

/-- Closure under set difference. -/
theorem sdiff_mem {I : SigmaIdeal X} {A B : Set X} (hA : A ∈ I) : A \ B ∈ I :=
  I.subset_mem sdiff_subset hA

/-- Left intersection rule. -/
theorem inter_left_mem {I : SigmaIdeal X} {A : Set X} (hA : A ∈ I) (B : Set X) : A ∩ B ∈ I :=
  I.subset_mem inter_subset_left hA

/-- Right intersection rule. -/
theorem inter_right_mem {I : SigmaIdeal X} (A : Set X) {B : Set X} (hB : B ∈ I) : A ∩ B ∈ I :=
  I.subset_mem inter_subset_right hB

/-- A $\sigma$-ideal `I` on $X$ is **proper** if `Set.univ ∉ I`. -/
@[expose]
def IsProper (I : SigmaIdeal X) : Prop := (Set.univ : Set X) ∉ I

lemma isProper_def (I : SigmaIdeal X) : I.IsProper = ((Set.univ : Set X) ∉ I) := rfl

@[simp, grind =] lemma isProper_iff {I : SigmaIdeal X} : I.IsProper ↔ (Set.univ : Set X) ∉ I :=
  Iff.rfl

/-- If `I` is proper and $A \in I$, then $A^c \notin I$. -/
theorem compl_notMem_of_isProper {I : SigmaIdeal X} (hI : I.IsProper) {A : Set X} (hA : A ∈ I) :
    Aᶜ ∉ I := fun hAc ↦ hI (by simpa only [union_compl_self] using I.union_mem hA hAc)

/-- The improper $\sigma$-ideal $\top = \mathcal{P}(X)$. -/
instance instTop : Top (SigmaIdeal X) :=
  ⟨⟨Set.univ, trivial, fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩⟩

@[simp] lemma mem_top (A : Set X) : A ∈ (⊤ : SigmaIdeal X) := trivial

@[simp] lemma coe_top : ((⊤ : SigmaIdeal X) : Set (Set X)) = Set.univ := rfl

/-- The trivial $\sigma$-ideal $\bot = \{\emptyset\}$. -/
instance instBot : Bot (SigmaIdeal X) :=
  ⟨⟨{∅}, rfl, fun _ _ hAB hB ↦ eq_empty_of_subset (hB ▸ hAB) rfl,
    fun _ hf ↦ iUnion_eq_empty.mpr hf⟩⟩

@[simp, grind =] lemma mem_bot_iff {A : Set X} : A ∈ (⊥ : SigmaIdeal X) ↔ A = ∅ := Iff.rfl

@[simp] lemma coe_bot : ((⊥ : SigmaIdeal X) : Set (Set X)) = {∅} := rfl

/-- `SigmaIdeal X` is inhabited by $\bot$. -/
instance instInhabited : Inhabited (SigmaIdeal X) := ⟨⊥⟩

/-- Binary intersection $\mathcal{I} \sqcap \mathcal{J}$ of two $\sigma$-ideals. -/
instance instMin : Min (SigmaIdeal X) where
  min I J :=
    { sets := (I : Set (Set X)) ∩ J
      empty_mem' := ⟨I.empty_mem, J.empty_mem⟩
      subset_mem' := fun _ _ hAB ⟨hI, hJ⟩ ↦ ⟨I.subset_mem hAB hI, J.subset_mem hAB hJ⟩
      iUnion_mem' := fun _ hf ↦
        ⟨I.iUnion_mem' fun n ↦ (hf n).1, J.iUnion_mem' fun n ↦ (hf n).2⟩ }

/-- Binary join $\mathcal{I} \sqcup \mathcal{J} = \{A \cup B \mid A \in \mathcal{I},\;
B \in \mathcal{J}\}$ of two $\sigma$-ideals. -/
instance instMax : Max (SigmaIdeal X) where
  max I J :=
    { sets := {C : Set X | ∃ A ∈ I, ∃ B ∈ J, C = A ∪ B}
      empty_mem' := ⟨∅, I.empty_mem, ∅, J.empty_mem, (empty_union ∅).symm⟩
      subset_mem' := fun D _ hDC ⟨A, hA, B, hB, hCAB⟩ ↦
        ⟨D ∩ A, I.inter_right_mem D hA, D ∩ B, J.inter_right_mem D hB, by
          rw [← inter_union_distrib_left, ← hCAB, inter_eq_left.mpr hDC]⟩
      iUnion_mem' := fun _ hf ↦
        ⟨⋃ n, (hf n).choose, I.iUnion_mem' fun n ↦ (hf n).choose_spec.1,
          ⋃ n, (hf n).choose_spec.2.choose,
          J.iUnion_mem' fun n ↦ (hf n).choose_spec.2.choose_spec.1, by
            rw [← iUnion_union_distrib]
            exact iUnion_congr fun n ↦ (hf n).choose_spec.2.choose_spec.2⟩ }

/-- Arbitrary intersection $\bigsqcap \mathcal{S}$ of a set of $\sigma$-ideals on $X$. -/
instance instInfSet : InfSet (SigmaIdeal X) where
  sInf S :=
    { sets := ⋂ I ∈ S, (I : Set (Set X))
      empty_mem' := mem_iInter₂.mpr fun I _ ↦ I.empty_mem
      subset_mem' := fun _ _ hAB hB ↦
        mem_iInter₂.mpr fun I hI ↦ I.subset_mem hAB (mem_iInter₂.mp hB I hI)
      iUnion_mem' := fun _ hf ↦
        mem_iInter₂.mpr fun I hI ↦ I.iUnion_mem' fun n ↦ mem_iInter₂.mp (hf n) I hI }

lemma mem_sInf_iff {S : Set (SigmaIdeal X)} {A : Set X} :
    A ∈ sInf S ↔ ∀ I ∈ S, A ∈ I := mem_iInter₂

@[simp] lemma coe_sInf (S : Set (SigmaIdeal X)) :
    ((sInf S : SigmaIdeal X) : Set (Set X)) = ⋂ I ∈ S, (I : Set (Set X)) := rfl

/-- `CompleteLattice` structure on `SigmaIdeal X` under subset inclusion. -/
instance instCompleteLattice : CompleteLattice (SigmaIdeal X) :=
  { completeLatticeOfInf (SigmaIdeal X) fun _ ↦
      .of_image SetLike.coe_subset_coe isGLB_biInf with
    le := (· ≤ ·), lt := (· < ·)
    bot := ⊥, bot_le := fun I _ hA ↦ hA.symm ▸ I.empty_mem
    top := ⊤, le_top := fun _ _ _ ↦ trivial
    inf := (· ⊓ ·), le_inf := fun _ _ _ h₁ h₂ _ hA ↦ ⟨h₁ hA, h₂ hA⟩
    inf_le_left := fun _ _ _ hA ↦ hA.1, inf_le_right := fun _ _ _ hA ↦ hA.2
    sup := (· ⊔ ·)
    le_sup_left := fun _ J A hA ↦ ⟨A, hA, ∅, J.empty_mem, (union_empty A).symm⟩
    le_sup_right := fun I _ B hB ↦ ⟨∅, I.empty_mem, B, hB, (empty_union B).symm⟩
    sup_le := fun _ _ K hIK hJK _ ⟨_, hA, _, hB, hC⟩ ↦ hC ▸ K.union_mem (hIK hA) (hJK hB)
    sInf := InfSet.sInf }

@[simp, grind =] lemma mem_inf_iff {I J : SigmaIdeal X} {A : Set X} :
    A ∈ I ⊓ J ↔ A ∈ I ∧ A ∈ J := Iff.rfl

@[simp] lemma coe_inf (I J : SigmaIdeal X) :
    ((I ⊓ J : SigmaIdeal X) : Set (Set X)) = (I : Set (Set X)) ∩ J := rfl

/-- Explicit elementwise characterization of the join $\mathcal{I} \sqcup \mathcal{J}$. -/
theorem mem_sup_iff {I J : SigmaIdeal X} {C : Set X} :
    C ∈ I ⊔ J ↔ ∃ A ∈ I, ∃ B ∈ J, C = A ∪ B := Iff.rfl

/-- Binary union rule for $\mathcal{I} \sqcup \mathcal{J}$. -/
theorem union_mem_sup {I J : SigmaIdeal X} {A B : Set X} (hA : A ∈ I) (hB : B ∈ J) :
    A ∪ B ∈ I ⊔ J := ⟨A, hA, B, hB, rfl⟩

lemma mem_iInf_iff {ι : Sort*} {S : ι → SigmaIdeal X} {A : Set X} :
    A ∈ ⨅ i, S i ↔ ∀ i, A ∈ S i := by simp only [iInf, mem_sInf_iff, forall_mem_range]

/-- A $\sigma$-ideal `I` is proper if and only if `I ≠ ⊤`. -/
theorem isProper_iff_ne_top {I : SigmaIdeal X} : I.IsProper ↔ I ≠ ⊤ := by
  refine ⟨fun h htop ↦ h (htop ▸ mem_top Set.univ), fun hne hU ↦ hne ?_⟩
  ext A; exact ⟨fun _ ↦ trivial, fun _ ↦ I.subset_mem (subset_univ A) hU⟩

end Basic

/-! ### Canonical Meagre and Measure-Null $\sigma$-Ideals -/

section CanonicalInstances

/-- The **meagre $\sigma$-ideal** $\mathcal{M}(X)$ of a topological space $X$. -/
@[expose]
def meagre (X : Type*) [TopologicalSpace X] : SigmaIdeal X :=
  ⟨{A : Set X | IsMeagre A}, IsMeagre.empty, fun _ _ hAB hB ↦ hB.mono hAB,
    fun _ hf ↦ isMeagre_iUnion hf⟩

lemma meagre_def (X : Type*) [TopologicalSpace X] :
    (meagre X : Set (Set X)) = {A : Set X | IsMeagre A} := rfl

@[simp, grind =] lemma mem_meagre_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    A ∈ meagre X ↔ IsMeagre A := Iff.rfl

/-- In a nonempty Baire space $X$, $\mathcal{M}(X)$ is proper. -/
theorem isProper_meagre (X : Type*) [TopologicalSpace X] [BaireSpace X] [Nonempty X] :
    (meagre X).IsProper := not_isMeagre_of_isOpen isOpen_univ univ_nonempty

/-- In a Borel space $X$, every member of `meagre X` has a Borel superset in `meagre X`. -/
theorem exists_measurableSet_superset_meagre {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {A : Set X} (hA : A ∈ meagre X) :
    ∃ B : Set X, MeasurableSet B ∧ A ⊆ B ∧ B ∈ meagre X :=
  IsMeagre.exists_measurableSet_superset hA

/-- The **$\mu$-null $\sigma$-ideal** $\mathcal{N}(\mu)$ of a measure $\mu$ on $X$. -/
@[expose]
def measureNull {X : Type*} [MeasurableSpace X] (μ : Measure X) : SigmaIdeal X :=
  ⟨{A : Set X | μ A = 0}, measure_empty, fun _ _ hAB hB ↦ measure_mono_null hAB hB,
    fun _ hf ↦ measure_iUnion_null_iff.mpr hf⟩

lemma measureNull_def {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    (measureNull μ : Set (Set X)) = {A : Set X | μ A = 0} := rfl

@[simp, grind =] lemma mem_measureNull_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : Set X} : A ∈ measureNull μ ↔ μ A = 0 := Iff.rfl

/-- Characterization of properness of $\mathcal{N}(\mu)$ by $\mu(X) \ne 0$. -/
@[grind =] theorem isProper_measureNull_iff {X : Type*} [MeasurableSpace X] {μ : Measure X} :
    (measureNull μ).IsProper ↔ μ Set.univ ≠ 0 := Iff.rfl

/-- When $\mu(X) \ne 0$, $\mathcal{N}(\mu)$ is proper. -/
theorem isProper_measureNull {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (hμ : μ Set.univ ≠ 0) : (measureNull μ).IsProper := hμ

/-- Every member of `measureNull μ` has a measurable superset in `measureNull μ`. -/
theorem exists_measurableSet_superset_measureNull {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : Set X} (hA : A ∈ measureNull μ) :
    ∃ B : Set X, MeasurableSet B ∧ A ⊆ B ∧ B ∈ measureNull μ :=
  let ⟨B, hAB, hBm, hB0⟩ := exists_measurable_superset_of_null hA; ⟨B, hBm, hAB, hB0⟩

end CanonicalInstances

/-! ### Non-Ideal Horizontal Section Locus $\Phi_{\mathcal{J}}$ and Measurability -/

section NonIdealSections

variable {X Y : Type*}

/-- The **non-$\mathcal{J}$ horizontal section locus** $\Phi_{\mathcal{J}}(B) := \{x \in X \mid
B_x \notin \mathcal{J}\}$. -/
@[expose]
def nonIdealSections (J : SigmaIdeal Y) (B : Set (X × Y)) : Set X :=
  {x : X | Prod.mk x ⁻¹' B ∉ J}

lemma nonIdealSections_def (J : SigmaIdeal Y) (B : Set (X × Y)) :
    J.nonIdealSections B = {x : X | Prod.mk x ⁻¹' B ∉ J} := rfl

@[simp, grind =] lemma mem_nonIdealSections_iff {J : SigmaIdeal Y} {B : Set (X × Y)} {x : X} :
    x ∈ J.nonIdealSections B ↔ Prod.mk x ⁻¹' B ∉ J := Iff.rfl

@[simp] theorem nonIdealSections_empty (J : SigmaIdeal Y) :
    J.nonIdealSections (∅ : Set (X × Y)) = ∅ := by ext x; simp [J.empty_mem]

/-- Monotonicity of `nonIdealSections` with respect to $B \subseteq X \times Y$. -/
@[gcongr]
theorem nonIdealSections_mono (J : SigmaIdeal Y) {B₁ B₂ : Set (X × Y)} (hB : B₁ ⊆ B₂) :
    J.nonIdealSections B₁ ⊆ J.nonIdealSections B₂ := fun _ hx h₂ ↦
  hx (J.subset_mem (preimage_mono hB) h₂)

/-- Antitonicity of `nonIdealSections` with respect to `J : SigmaIdeal Y`. -/
@[gcongr]
theorem nonIdealSections_anti {J₁ J₂ : SigmaIdeal Y} (hJ : J₁ ≤ J₂) (B : Set (X × Y)) :
    J₂.nonIdealSections B ⊆ J₁.nonIdealSections B := fun _ hx h₁ ↦ hx (hJ h₁)

/-- `nonIdealSections` commutes with binary unions. -/
theorem nonIdealSections_union (J : SigmaIdeal Y) (B₁ B₂ : Set (X × Y)) :
    J.nonIdealSections (B₁ ∪ B₂) = J.nonIdealSections B₁ ∪ J.nonIdealSections B₂ := by
  ext x; simp only [mem_nonIdealSections_iff, preimage_union, J.union_mem_iff, mem_union]; tauto

/-- `nonIdealSections` commutes with countable unions. -/
theorem nonIdealSections_iUnion {ι : Sort*} [Countable ι] (J : SigmaIdeal Y)
    (f : ι → Set (X × Y)) :
    J.nonIdealSections (⋃ i, f i) = ⋃ i, J.nonIdealSections (f i) := by
  ext x; simp only [mem_nonIdealSections_iff, preimage_iUnion, J.iUnion_mem_iff, mem_iUnion]
  push Not; rfl

end NonIdealSections

end SigmaIdeal

section SectionMeasurability

/-- **Borel measurability of $\Phi_{\mathcal{M}(Y)}(D)$** via the Novikov--Montgomery theorem. -/
@[measurability]
theorem _root_.MeasurableSet.nonIdealSections_meagre {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [BaireSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {D : Set (X × Y)} (hD : MeasurableSet D) :
    MeasurableSet ((SigmaIdeal.meagre Y).nonIdealSections D) :=
  hD.not_isMeagre_prodMk_left

/-- **Tonelli measurability of $\Phi_{\mathcal{N}(\nu)}(D)$** for $s$-finite measures $\nu$. -/
@[measurability]
theorem _root_.MeasurableSet.nonIdealSections_measureNull {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    {D : Set (X × Y)} (hD : MeasurableSet D) :
    MeasurableSet ((SigmaIdeal.measureNull ν).nonIdealSections D) :=
  (measurable_measure_prodMk_left hD) (measurableSet_singleton (0 : ℝ≥0∞)).compl

/-- Specialization of `MeasurableSet.nonIdealSections_measureNull` to $\sigma$-finite measures. -/
theorem _root_.MeasurableSet.nonIdealSections_measureNull_of_sigmaFinite {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    {D : Set (X × Y)} (hD : MeasurableSet D) :
    MeasurableSet ((SigmaIdeal.measureNull ν).nonIdealSections D) :=
  hD.nonIdealSections_measureNull ν

end SectionMeasurability

namespace SigmaIdeal

/-! ### The Measurable-Envelope Fubini Product $\mathcal{I} \otimes \mathcal{J}$ -/

section FubiniProd

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The **measurable-envelope Fubini product** $\mathcal{I} \otimes \mathcal{J}$ on $X \times Y$. -/
@[expose]
def fubiniProd (I : SigmaIdeal X) (J : SigmaIdeal Y) : SigmaIdeal (X × Y) where
  sets := {A : Set (X × Y) | ∃ B : Set (X × Y), MeasurableSet B ∧ A ⊆ B ∧ J.nonIdealSections B ∈ I}
  empty_mem' := ⟨∅, MeasurableSet.empty, Subset.rfl, by simp [I.empty_mem]⟩
  subset_mem' := fun _ _ hAB ⟨C, hCm, hBC, hCI⟩ ↦ ⟨C, hCm, hAB.trans hBC, hCI⟩
  iUnion_mem' := fun _ hf ↦ by
    choose B hBm hsub hBI using hf
    refine ⟨⋃ n, B n, MeasurableSet.iUnion hBm, iUnion_mono hsub, ?_⟩
    rw [J.nonIdealSections_iUnion]; exact I.iUnion_mem hBI

lemma fubiniProd_def (I : SigmaIdeal X) (J : SigmaIdeal Y) :
    (I.fubiniProd J : Set (Set (X × Y))) =
      {A : Set (X × Y) | ∃ B : Set (X × Y), MeasurableSet B ∧ A ⊆ B ∧ J.nonIdealSections B ∈ I} :=
  rfl

lemma mem_fubiniProd_iff {I : SigmaIdeal X} {J : SigmaIdeal Y}
    {A : Set (X × Y)} : A ∈ I.fubiniProd J ↔
      ∃ B : Set (X × Y), MeasurableSet B ∧ A ⊆ B ∧ J.nonIdealSections B ∈ I := Iff.rfl

/-- Monotonicity of `fubiniProd` in both $\sigma$-ideal arguments. -/
@[gcongr]
theorem fubiniProd_mono {I₁ I₂ : SigmaIdeal X} {J₁ J₂ : SigmaIdeal Y}
    (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) : I₁.fubiniProd J₁ ≤ I₂.fubiniProd J₂ :=
  fun _ ⟨B, hBm, hAB, hB⟩ ↦ ⟨B, hBm, hAB, hI (I₁.subset_mem (nonIdealSections_anti hJ B) hB)⟩

/-- Left vertical-strip rule: $E \times Y \in \mathcal{I} \otimes \mathcal{J}$ when $E \subseteq
E'$ for measurable $E' \in \mathcal{I}$. -/
theorem prod_univ_mem_fubiniProd {I : SigmaIdeal X} (J : SigmaIdeal Y) {E E' : Set X}
    (hE'm : MeasurableSet E') (hEE' : E ⊆ E') (hE'I : E' ∈ I) :
    E ×ˢ (Set.univ : Set Y) ∈ I.fubiniProd J := by
  refine ⟨E' ×ˢ Set.univ, hE'm.prod MeasurableSet.univ, prod_mono hEE' Subset.rfl, ?_⟩
  refine I.subset_mem (fun x hx ↦ by_contra fun hxE' ↦ ?_) hE'I
  have hempty : Prod.mk x ⁻¹' (E' ×ˢ (Set.univ : Set Y)) = ∅ := by ext y; simp [hxE']
  exact hx (hempty ▸ J.empty_mem)

/-- Right horizontal-strip rule: $X \times F \in \mathcal{I} \otimes \mathcal{J}$ when $F \subseteq
F'$ for measurable $F' \in \mathcal{J}$. -/
theorem univ_prod_mem_fubiniProd (I : SigmaIdeal X) {J : SigmaIdeal Y} {F F' : Set Y}
    (hF'm : MeasurableSet F') (hFF' : F ⊆ F') (hF'J : F' ∈ J) :
    (Set.univ : Set X) ×ˢ F ∈ I.fubiniProd J := by
  refine ⟨Set.univ ×ˢ F', MeasurableSet.univ.prod hF'm, prod_mono Subset.rfl hFF', ?_⟩
  have hempty : J.nonIdealSections ((Set.univ : Set X) ×ˢ F') = ∅ := by
    ext x; simp only [mem_nonIdealSections_iff, mem_empty_iff_false, iff_false, Classical.not_not]
    have hsec : Prod.mk x ⁻¹' ((Set.univ : Set X) ×ˢ F') = F' := by ext y; simp
    rwa [hsec]
  rw [hempty]; exact I.empty_mem

/-- Left rectangle rule: if $E$ is measurable in `I`, then $E \times F \in I.fubiniProd J$. -/
theorem prod_mem_fubiniProd_left {I : SigmaIdeal X} (J : SigmaIdeal Y) {E : Set X}
    (hEm : MeasurableSet E) (hEI : E ∈ I) (F : Set Y) : E ×ˢ F ∈ I.fubiniProd J :=
  (I.fubiniProd J).subset_mem (prod_mono Subset.rfl (subset_univ F))
    (prod_univ_mem_fubiniProd J hEm Subset.rfl hEI)

/-- Right rectangle rule: if $F$ is measurable in `J`, then $E \times F \in I.fubiniProd J$. -/
theorem prod_mem_fubiniProd_right (I : SigmaIdeal X) {J : SigmaIdeal Y} (E : Set X) {F : Set Y}
    (hFm : MeasurableSet F) (hFJ : F ∈ J) : E ×ˢ F ∈ I.fubiniProd J :=
  (I.fubiniProd J).subset_mem (prod_mono (subset_univ E) Subset.rfl)
    (univ_prod_mem_fubiniProd I hFm Subset.rfl hFJ)

end FubiniProd

end SigmaIdeal

section MeasurableCharacterization

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Exact section characterization of `fubiniProd` on measurable sets**: for measurable
$D \subseteq X \times Y$, $D \in \mathcal{I} \otimes \mathcal{J} \iff \Phi_{\mathcal{J}}(D) \in
\mathcal{I}$. -/
theorem _root_.MeasurableSet.mem_fubiniProd_iff {I : SigmaIdeal X} {J : SigmaIdeal Y}
    {D : Set (X × Y)} (hD : MeasurableSet D) :
    D ∈ I.fubiniProd J ↔ J.nonIdealSections D ∈ I :=
  ⟨fun ⟨_, _, hDB, hBI⟩ ↦ I.subset_mem (J.nonIdealSections_mono hDB) hBI,
    fun hDI ↦ ⟨D, hD, Subset.rfl, hDI⟩⟩

/-- Negated form of `MeasurableSet.mem_fubiniProd_iff`. -/
theorem _root_.MeasurableSet.notMem_fubiniProd_iff {I : SigmaIdeal X} {J : SigmaIdeal Y}
    {D : Set (X × Y)} (hD : MeasurableSet D) :
    D ∉ I.fubiniProd J ↔ J.nonIdealSections D ∉ I :=
  not_congr hD.mem_fubiniProd_iff

end MeasurableCharacterization

namespace SigmaIdeal

section RectangleAndProper

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Exact membership characterization for measurable rectangles $E \times F \subseteq X \times Y$:
$E \times F \in \mathcal{I} \otimes \mathcal{J} \iff E \in \mathcal{I} \vee F \in \mathcal{J}$. -/
theorem mem_fubiniProd_prod_iff {I : SigmaIdeal X} {J : SigmaIdeal Y} {E : Set X} {F : Set Y}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    E ×ˢ F ∈ I.fubiniProd J ↔ E ∈ I ∨ F ∈ J := by
  refine ⟨fun hEF ↦ ?_, ?_⟩
  · by_cases hFJ : F ∈ J
    · exact Or.inr hFJ
    · have hsub : E ⊆ J.nonIdealSections (E ×ˢ F) := fun x hxE hxsec ↦ by
        have hsec : Prod.mk x ⁻¹' (E ×ˢ F) = F := by ext y; simp [hxE]
        exact hFJ (hsec ▸ hxsec)
      exact Or.inl (I.subset_mem hsub ((hE.prod hF).mem_fubiniProd_iff.mp hEF))
  · rintro (hEI | hFJ)
    · exact prod_mem_fubiniProd_left J hE hEI F
    · exact prod_mem_fubiniProd_right I E hF hFJ

/-- `I.fubiniProd J` is proper if and only if both `I` and `J` are proper. -/
theorem isProper_fubiniProd_iff {I : SigmaIdeal X} {J : SigmaIdeal Y} :
    (I.fubiniProd J).IsProper ↔ I.IsProper ∧ J.IsProper := by
  rw [isProper_iff, ← univ_prod_univ,
    mem_fubiniProd_prod_iff MeasurableSet.univ MeasurableSet.univ, not_or]
  rfl

/-- If `I` and `J` are proper $\sigma$-ideals, then `I.fubiniProd J` is proper. -/
theorem IsProper.fubiniProd {I : SigmaIdeal X} {J : SigmaIdeal Y}
    (hI : I.IsProper) (hJ : J.IsProper) : (I.fubiniProd J).IsProper :=
  isProper_fubiniProd_iff.mpr ⟨hI, hJ⟩

end RectangleAndProper

/-! ### Fubini and Kuratowski--Ulam Product Identifications -/

section FubiniAndKuratowskiUlam

/-- **Fubini--Tonelli identification**: for any measure $\mu$ on $X$ and any $s$-finite (in
particular $\sigma$-finite) measure $\nu$ on $Y$,
$\mathcal{N}(\mu) \otimes \mathcal{N}(\nu) = \mathcal{N}(\mu \times \nu)$. -/
theorem measureNull_fubiniProd_measureNull {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [SFinite ν] :
    (measureNull μ).fubiniProd (measureNull ν) = measureNull (μ.prod ν) := by
  ext A; simp only [mem_fubiniProd_iff, mem_measureNull_iff]
  refine ⟨fun ⟨B, hBm, hAB, hBsec⟩ ↦ ?_, fun hA0 ↦ ?_⟩
  · have hae : (fun x : X ↦ ν (Prod.mk x ⁻¹' B)) =ᵐ[μ] 0 := by
      rw [Filter.EventuallyEq, ae_iff]; exact hBsec
    exact measure_mono_null hAB ((Measure.measure_prod_null hBm).mpr hae)
  · obtain ⟨B, hAB, hBm, hB0⟩ := exists_measurable_superset_of_null hA0
    have hae : (fun x : X ↦ ν (Prod.mk x ⁻¹' B)) =ᵐ[μ] 0 := (Measure.measure_prod_null hBm).mp hB0
    rw [Filter.EventuallyEq, ae_iff] at hae; exact ⟨B, hBm, hAB, hae⟩

/-- **Kuratowski--Ulam identification for meagre $\sigma$-ideals**: when $X \times Y$ carries its
Borel $\sigma$-algebra with respect to the product measurable space and $Y$ is second countable,
$\mathcal{M}(X) \otimes \mathcal{M}(Y) = \mathcal{M}(X \times Y)$. -/
theorem meagre_fubiniProd_meagre_of_borelSpace_prod (X Y : Type*)
    [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [BorelSpace (X × Y)] :
    (meagre X).fubiniProd (meagre Y) = meagre (X × Y) := by
  ext A; simp only [mem_fubiniProd_iff, mem_meagre_iff]
  refine ⟨fun ⟨B, hBm, hAB, hBsec⟩ ↦ ?_, fun hAm ↦ ?_⟩
  · have hres : ∀ᵇ x : X, IsMeagre (Prod.mk x ⁻¹' B) := by
      rw [IsMeagre] at hBsec; filter_upwards [hBsec] with x hx; simpa [nonIdealSections] using hx
    exact (hBm.baireMeasurableSet.eventually_isMeagre_curry_left_iff_isMeagre.mp hres).mono hAB
  · obtain ⟨B, hBm, hAB, hBmeagre⟩ := hAm.exists_measurableSet_superset
    refine ⟨B, hBm, hAB, ?_⟩; rw [IsMeagre]
    filter_upwards [hBmeagre.eventually_isMeagre_curry_left] with x hx
    simpa [nonIdealSections] using hx

/-- **Kuratowski--Ulam identification on Borel spaces**: when $X$ and $Y$ carry Borel
$\sigma$-algebras and $Y$ is second countable,
$\mathcal{M}(X) \otimes \mathcal{M}(Y) = \mathcal{M}(X \times Y)$. -/
theorem meagre_fubiniProd_meagre (X Y : Type*)
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] :
    (meagre X).fubiniProd (meagre Y) = meagre (X × Y) :=
  meagre_fubiniProd_meagre_of_borelSpace_prod X Y

end FubiniAndKuratowskiUlam

/-! ### Mendez Mixed Measure--Category $\sigma$-Ideals, Plane Decompositions, and Non-Inclusions -/

section MendezIdeals

/-- **Mendez's meagre--null mixed $\sigma$-ideal** $\mathcal{M}(X) \otimes \mathcal{N}(\nu)$. -/
@[expose]
def mendezMeagreNull (X : Type*) {Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure Y) :
    SigmaIdeal (X × Y) := (meagre X).fubiniProd (measureNull ν)

lemma mendezMeagreNull_def (X : Type*) {Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure Y) :
    mendezMeagreNull X ν = (meagre X).fubiniProd (measureNull ν) := rfl

lemma mem_mendezMeagreNull_iff {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure Y}
    {A : Set (X × Y)} : A ∈ mendezMeagreNull X ν ↔
      ∃ B : Set (X × Y), MeasurableSet B ∧ A ⊆ B ∧ IsMeagre {x : X | ν (Prod.mk x ⁻¹' B) ≠ 0} :=
  Iff.rfl

/-- **Mendez's null--meagre mixed $\sigma$-ideal** $\mathcal{N}(\mu) \otimes \mathcal{M}(Y)$. -/
@[expose]
def mendezNullMeagre {X : Type*} [MeasurableSpace X] (μ : Measure X) (Y : Type*)
    [TopologicalSpace Y] [MeasurableSpace Y] :
    SigmaIdeal (X × Y) := (measureNull μ).fubiniProd (meagre Y)

lemma mendezNullMeagre_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (Y : Type*)
    [TopologicalSpace Y] [MeasurableSpace Y] :
    mendezNullMeagre μ Y = (measureNull μ).fubiniProd (meagre Y) := rfl

lemma mem_mendezNullMeagre_iff {X Y : Type*}
    [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] {μ : Measure X}
    {A : Set (X × Y)} : A ∈ mendezNullMeagre μ Y ↔
      ∃ B : Set (X × Y), MeasurableSet B ∧ A ⊆ B ∧
        μ {x : X | ¬ IsMeagre (Prod.mk x ⁻¹' B)} = 0 := Iff.rfl

/-- The pure category Fubini product $\mathcal{M}(\mathbb{R}) \otimes \mathcal{M}(\mathbb{R})$. -/
@[expose]
def realMeagreMeagre : SigmaIdeal (ℝ × ℝ) := (meagre ℝ).fubiniProd (meagre ℝ)

lemma realMeagreMeagre_def : realMeagreMeagre = (meagre ℝ).fubiniProd (meagre ℝ) := rfl

/-- Identification of `realMeagreMeagre` with $\mathcal{M}(\mathbb{R} \times \mathbb{R})$. -/
theorem realMeagreMeagre_eq_meagre : realMeagreMeagre = meagre (ℝ × ℝ) :=
  meagre_fubiniProd_meagre ℝ ℝ

@[simp, grind =] theorem mem_realMeagreMeagre_iff {A : Set (ℝ × ℝ)} :
    A ∈ realMeagreMeagre ↔ IsMeagre A := by rw [realMeagreMeagre_eq_meagre, mem_meagre_iff]

/-- The pure Lebesgue-null Fubini product $\mathcal{N}(\lambda) \otimes \mathcal{N}(\lambda)$. -/
@[expose]
noncomputable def realNullNull : SigmaIdeal (ℝ × ℝ) :=
  (measureNull (volume : Measure ℝ)).fubiniProd (measureNull (volume : Measure ℝ))

lemma realNullNull_def : realNullNull =
    (measureNull (volume : Measure ℝ)).fubiniProd (measureNull (volume : Measure ℝ)) := rfl

/-- Identification of `realNullNull` with planar Lebesgue-null $\mathcal{N}(\lambda_2)$. -/
theorem realNullNull_eq_measureNull : realNullNull = measureNull (volume : Measure (ℝ × ℝ)) := by
  rw [realNullNull_def, measureNull_fubiniProd_measureNull, ← Measure.volume_eq_prod]

@[simp, grind =] theorem mem_realNullNull_iff {A : Set (ℝ × ℝ)} :
    A ∈ realNullNull ↔ volume A = 0 := by rw [realNullNull_eq_measureNull, mem_measureNull_iff]

/-- Mendez's meagre--null plane $\sigma$-ideal $\mathcal{M}(\mathbb{R}) \otimes
\mathcal{N}(\lambda)$. -/
@[expose]
noncomputable def realMeagreNull : SigmaIdeal (ℝ × ℝ) := mendezMeagreNull ℝ (volume : Measure ℝ)

lemma realMeagreNull_def : realMeagreNull = mendezMeagreNull ℝ (volume : Measure ℝ) := rfl

@[simp, grind =] lemma mem_realMeagreNull_iff {A : Set (ℝ × ℝ)} :
    A ∈ realMeagreNull ↔ A ∈ mendezMeagreNull ℝ (volume : Measure ℝ) := Iff.rfl

/-- Mendez's null--meagre plane $\sigma$-ideal $\mathcal{N}(\lambda) \otimes
\mathcal{M}(\mathbb{R})$. -/
@[expose]
noncomputable def realNullMeagre : SigmaIdeal (ℝ × ℝ) := mendezNullMeagre (volume : Measure ℝ) ℝ

lemma realNullMeagre_def : realNullMeagre = mendezNullMeagre (volume : Measure ℝ) ℝ := rfl

@[simp, grind =] lemma mem_realNullMeagre_iff {A : Set (ℝ × ℝ)} :
    A ∈ realNullMeagre ↔ A ∈ mendezNullMeagre (volume : Measure ℝ) ℝ := Iff.rfl

private lemma volume_real_univ_ne_zero : (volume : Measure ℝ) Set.univ ≠ 0 :=
  ne_of_gt <| (by simp : (0 : ℝ≥0∞) < volume (Set.Ioo (0 : ℝ) 1)).trans_le
    (measure_mono (subset_univ _))

/-- The Lebesgue-null $\sigma$-ideal on $\mathbb{R}$ is proper. -/
theorem isProper_measureNull_real_volume : (measureNull (volume : Measure ℝ)).IsProper :=
  isProper_measureNull volume_real_univ_ne_zero

/-- Properness of $\mathcal{M}(\mathbb{R}) \otimes \mathcal{M}(\mathbb{R})$. -/
theorem isProper_realMeagreMeagre : realMeagreMeagre.IsProper :=
  (isProper_meagre ℝ).fubiniProd (isProper_meagre ℝ)

/-- Properness of $\mathcal{N}(\lambda) \otimes \mathcal{N}(\lambda)$. -/
theorem isProper_realNullNull : realNullNull.IsProper :=
  isProper_measureNull_real_volume.fubiniProd isProper_measureNull_real_volume

/-- Properness of Mendez's $\mathcal{M}(\mathbb{R}) \otimes \mathcal{N}(\lambda)$. -/
theorem isProper_realMeagreNull : realMeagreNull.IsProper :=
  (isProper_meagre ℝ).fubiniProd isProper_measureNull_real_volume

/-- Properness of Mendez's $\mathcal{N}(\lambda) \otimes \mathcal{M}(\mathbb{R})$. -/
theorem isProper_realNullMeagre : realNullMeagre.IsProper := by
  rw [realNullMeagre_def, mendezNullMeagre_def]
  exact isProper_measureNull_real_volume.fubiniProd (isProper_meagre ℝ)

/-- **Mendez's vertical-strip plane decomposition (given any disjoint Borel decomposition of
$\mathbb{R}$)**: $(A \times \mathbb{R}) \sqcup (B \times \mathbb{R}) = \mathbb{R}^2$ with
$A \times \mathbb{R} \in (\mathcal{M} \otimes \mathcal{M}) \cap (\mathcal{M} \otimes \mathcal{N})$
and $B \times \mathbb{R} \in (\mathcal{N} \otimes \mathcal{N}) \cap (\mathcal{N} \otimes
\mathcal{M})$. -/
theorem mendez_strip_decomposition_of_disjoint_borel {A B : Set ℝ}
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) (hdisj : Disjoint A B)
    (hunion : A ∪ B = Set.univ) (hAmeagre : IsMeagre A) (hBnull : volume B = 0) :
    MeasurableSet (A ×ˢ (Set.univ : Set ℝ)) ∧ MeasurableSet (B ×ˢ (Set.univ : Set ℝ)) ∧
      Disjoint (A ×ˢ (Set.univ : Set ℝ)) (B ×ˢ (Set.univ : Set ℝ)) ∧
      (A ×ˢ (Set.univ : Set ℝ)) ∪ (B ×ˢ (Set.univ : Set ℝ)) = Set.univ ∧
      A ×ˢ (Set.univ : Set ℝ) ∈ realMeagreMeagre ⊓ realMeagreNull ∧
      B ×ˢ (Set.univ : Set ℝ) ∈ realNullNull ⊓ realNullMeagre := by
  have hAM : A ∈ meagre ℝ := hAmeagre
  have hBN : B ∈ measureNull (volume : Measure ℝ) := hBnull
  refine ⟨hAm.prod MeasurableSet.univ, hBm.prod MeasurableSet.univ,
    disjoint_left.mpr fun p hpA hpB ↦ disjoint_left.mp hdisj hpA.1 hpB.1,
    by rw [← union_prod, hunion, univ_prod_univ],
    ⟨prod_mem_fubiniProd_left (meagre ℝ) hAm hAM Set.univ,
      prod_mem_fubiniProd_left (measureNull (volume : Measure ℝ)) hAm hAM Set.univ⟩,
    ⟨prod_mem_fubiniProd_left (measureNull (volume : Measure ℝ)) hBm hBN Set.univ,
      prod_mem_fubiniProd_left (meagre ℝ) hBm hBN Set.univ⟩⟩

/-- **Mendez's first Borel decomposition of $\mathbb{R} \times \mathbb{R}$**. -/
theorem exists_disjoint_borel_strip_mendez_univ :
    ∃ A B : Set ℝ, MeasurableSet A ∧ MeasurableSet B ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
      Disjoint (A ×ˢ (Set.univ : Set ℝ)) (B ×ˢ (Set.univ : Set ℝ)) ∧
      (A ×ˢ (Set.univ : Set ℝ)) ∪ (B ×ˢ (Set.univ : Set ℝ)) = Set.univ ∧
      A ×ˢ (Set.univ : Set ℝ) ∈ realMeagreMeagre ⊓ realMeagreNull ∧
      B ×ˢ (Set.univ : Set ℝ) ∈ realNullNull ⊓ realNullMeagre := by
  obtain ⟨A, B, hAm, hBm, hdisj, hunion, hAmeagre, hBnull⟩ :=
    exists_disjoint_borel_isMeagre_and_volume_zero_univ
  obtain ⟨-, -, hdisjP, hunionP, hAP, hBP⟩ :=
    mendez_strip_decomposition_of_disjoint_borel hAm hBm hdisj hunion hAmeagre hBnull
  exact ⟨A, B, hAm, hBm, hdisj, hunion, hdisjP, hunionP, hAP, hBP⟩

/-- Join of the two mixed Mendez plane $\sigma$-ideals equals $\top = \mathcal{P}(\mathbb{R}^2)$. -/
theorem realMeagreNull_sup_realNullMeagre : realMeagreNull ⊔ realNullMeagre = ⊤ := by
  rw [eq_top_iff]; intro S _
  obtain ⟨A, B, -, -, -, -, -, hunionP, hAP, hBP⟩ := exists_disjoint_borel_strip_mendez_univ
  exact (realMeagreNull ⊔ realNullMeagre).subset_mem (subset_univ S)
    (hunionP ▸ union_mem_sup hAP.2 hBP.2)

/-- **Mendez's pure-versus-mixed Borel decomposition of $\mathbb{R} \times \mathbb{R}$ (given any
disjoint Borel decomposition of $\mathbb{R}$)**: $C = (A \times B) \cup (B \times A) \in
(\mathcal{M} \otimes \mathcal{M}) \cap (\mathcal{N} \otimes \mathcal{N})$ and
$H = (A \times A) \cup (B \times B) \in (\mathcal{M} \otimes \mathcal{N}) \cap (\mathcal{N} \otimes
\mathcal{M})$ are disjoint Borel sets covering $\mathbb{R}^2$. -/
theorem mendez_pure_and_mixed_decomposition_of_disjoint_borel {A B : Set ℝ}
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) (hdisj : Disjoint A B)
    (hunion : A ∪ B = Set.univ) (hAmeagre : IsMeagre A) (hBnull : volume B = 0) :
    let C : Set (ℝ × ℝ) := (A ×ˢ B) ∪ (B ×ˢ A)
    let H : Set (ℝ × ℝ) := (A ×ˢ A) ∪ (B ×ˢ B)
    MeasurableSet C ∧ MeasurableSet H ∧ Disjoint C H ∧ C ∪ H = Set.univ ∧
      C ∈ realMeagreMeagre ⊓ realNullNull ∧ H ∈ realMeagreNull ⊓ realNullMeagre := by
  intro C H
  have hAM : A ∈ meagre ℝ := hAmeagre
  have hBN : B ∈ measureNull (volume : Measure ℝ) := hBnull
  -- Step 1: Verify that `C` and `H` form a disjoint cover of `ℝ × ℝ`.
  have hdisjCH : Disjoint C H := by
    rw [disjoint_left]
    rintro ⟨x, y⟩ (⟨hxA, hyB⟩ | ⟨hxB, hyA⟩) (⟨hxA', hyA'⟩ | ⟨hxB', hyB'⟩)
    · exact disjoint_left.mp hdisj hyA' hyB
    · exact disjoint_left.mp hdisj hxA hxB'
    · exact disjoint_left.mp hdisj hxA' hxB
    · exact disjoint_left.mp hdisj hyA hyB'
  have hunionCH : C ∪ H = Set.univ := by
    ext ⟨x, y⟩; simp only [mem_union, mem_prod, mem_univ, iff_true, C, H]
    rcases (hunion ▸ mem_univ x : x ∈ A ∪ B) with hxA | hxB <;>
      rcases (hunion ▸ mem_univ y : y ∈ A ∪ B) with hyA | hyB
    · exact Or.inr (Or.inl ⟨hxA, hyA⟩)
    · exact Or.inl (Or.inl ⟨hxA, hyB⟩)
    · exact Or.inl (Or.inr ⟨hxB, hyA⟩)
    · exact Or.inr (Or.inr ⟨hxB, hyB⟩)
  -- Step 2: Evaluate membership of `C` and `H` via the left and right rectangle rules.
  have hH_NM : H ∈ realNullMeagre := by
    rw [mem_realNullMeagre_iff, mendezNullMeagre_def]
    exact ((measureNull (volume : Measure ℝ)).fubiniProd (meagre ℝ)).union_mem
      (prod_mem_fubiniProd_right (measureNull (volume : Measure ℝ)) A hAm hAM)
      (prod_mem_fubiniProd_left (meagre ℝ) hBm hBN B)
  exact ⟨(hAm.prod hBm).union (hBm.prod hAm), (hAm.prod hAm).union (hBm.prod hBm),
    hdisjCH, hunionCH,
    ⟨realMeagreMeagre.union_mem (prod_mem_fubiniProd_left (meagre ℝ) hAm hAM B)
        (prod_mem_fubiniProd_right (meagre ℝ) B hAm hAM),
      realNullNull.union_mem
        (prod_mem_fubiniProd_right (measureNull (volume : Measure ℝ)) A hBm hBN)
        (prod_mem_fubiniProd_left (measureNull (volume : Measure ℝ)) hBm hBN A)⟩,
    ⟨realMeagreNull.union_mem
        (prod_mem_fubiniProd_left (measureNull (volume : Measure ℝ)) hAm hAM A)
        (prod_mem_fubiniProd_right (meagre ℝ) B hBm hBN),
      hH_NM⟩⟩

/-- **Mendez's second Borel decomposition of $\mathbb{R} \times \mathbb{R}$**. -/
theorem exists_disjoint_borel_pure_and_mendez_univ :
    ∃ C H : Set (ℝ × ℝ), MeasurableSet C ∧ MeasurableSet H ∧ Disjoint C H ∧ C ∪ H = Set.univ ∧
      C ∈ realMeagreMeagre ⊓ realNullNull ∧ H ∈ realMeagreNull ⊓ realNullMeagre := by
  obtain ⟨A, B, hAm, hBm, hdisj, hunion, hAmeagre, hBnull⟩ :=
    exists_disjoint_borel_isMeagre_and_volume_zero_univ
  obtain ⟨hCm, hHm, hdisjCH, hunionCH, hC, hH⟩ :=
    mendez_pure_and_mixed_decomposition_of_disjoint_borel hAm hBm hdisj hunion hAmeagre hBnull
  exact ⟨(A ×ˢ B) ∪ (B ×ˢ A), (A ×ˢ A) ∪ (B ×ˢ B), hCm, hHm, hdisjCH, hunionCH, hC, hH⟩

/-- Join of `realMeagreMeagre ⊓ realNullNull` and `realMeagreNull ⊓ realNullMeagre` equals $\top$.
-/
theorem realPure_sup_realMixed_eq_top :
    (realMeagreMeagre ⊓ realNullNull) ⊔ (realMeagreNull ⊓ realNullMeagre) = ⊤ := by
  rw [eq_top_iff]; intro S _
  obtain ⟨C, H, -, -, -, hunion, hC, hH⟩ := exists_disjoint_borel_pure_and_mendez_univ
  exact ((realMeagreMeagre ⊓ realNullNull) ⊔ (realMeagreNull ⊓ realNullMeagre)).subset_mem
    (subset_univ S) (hunion ▸ union_mem_sup hC hH)

/-- The canonical four-element set of Fubini-product plane $\sigma$-ideals on $\mathbb{R}^2$:
$\{\mathcal{M} \otimes \mathcal{M},\; \mathcal{N} \otimes \mathcal{N},\;
\mathcal{M} \otimes \mathcal{N},\; \mathcal{N} \otimes \mathcal{M}\}$. -/
@[expose]
noncomputable def realPlaneIdeals : Set (SigmaIdeal (ℝ × ℝ)) :=
  {realMeagreMeagre, realNullNull, realMeagreNull, realNullMeagre}

lemma realPlaneIdeals_def :
    realPlaneIdeals = {realMeagreMeagre, realNullNull, realMeagreNull, realNullMeagre} := rfl

@[simp, grind =] lemma mem_realPlaneIdeals_iff {I : SigmaIdeal (ℝ × ℝ)} :
    I ∈ realPlaneIdeals ↔
      I = realMeagreMeagre ∨ I = realNullNull ∨ I = realMeagreNull ∨ I = realNullMeagre := by
  simp [realPlaneIdeals_def]

/-- **Simultaneous Borel separation from each of the four plane $\sigma$-ideals**: for every
$J \in \mathrm{realPlaneIdeals}$, there exists a Borel rectangle $D \notin J$ belonging
simultaneously to the other three members of `realPlaneIdeals`. -/
theorem exists_measurableSet_notMem_and_mem_other_realPlaneIdeals :
    (∃ D, MeasurableSet D ∧ D ∉ realMeagreMeagre ∧
      D ∈ realNullNull ∧ D ∈ realMeagreNull ∧ D ∈ realNullMeagre) ∧
    (∃ D, MeasurableSet D ∧ D ∉ realNullNull ∧
      D ∈ realMeagreMeagre ∧ D ∈ realMeagreNull ∧ D ∈ realNullMeagre) ∧
    (∃ D, MeasurableSet D ∧ D ∉ realMeagreNull ∧
      D ∈ realMeagreMeagre ∧ D ∈ realNullNull ∧ D ∈ realNullMeagre) ∧
    (∃ D, MeasurableSet D ∧ D ∉ realNullMeagre ∧
      D ∈ realMeagreMeagre ∧ D ∈ realNullNull ∧ D ∈ realMeagreNull) := by
  -- Step 1: Extract a Borel partition `ℝ = A ⊔ B` with `A` meagre non-null and `B` null non-meagre.
  obtain ⟨A, B, hAm, hBm, -, hunion, hAmeagre, hBnull⟩ :=
    exists_disjoint_borel_isMeagre_and_volume_zero_univ
  have hAM : A ∈ meagre ℝ := hAmeagre
  have hBN : B ∈ measureNull (volume : Measure ℝ) := hBnull
  have hAnull : volume A ≠ 0 := fun hA0 ↦ isProper_measureNull_real_volume
    (hunion ▸ (measureNull (volume : Measure ℝ)).union_mem hA0 hBnull)
  have hBmeagre : ¬ IsMeagre B := fun hBm' ↦
    isProper_meagre ℝ (hunion ▸ (meagre ℝ).union_mem hAmeagre hBm')
  -- Step 2: Separate each ideal via the Borel rectangles `B ×ˢ B`, `A ×ˢ A`, `B ×ˢ A`, `A ×ˢ B`.
  have hBB_NM : B ×ˢ B ∈ realNullMeagre := by
    rw [mem_realNullMeagre_iff, mendezNullMeagre_def]
    exact prod_mem_fubiniProd_left (meagre ℝ) hBm hBN B
  have hAA_NM : A ×ˢ A ∈ realNullMeagre := by
    rw [mem_realNullMeagre_iff, mendezNullMeagre_def]
    exact prod_mem_fubiniProd_right (measureNull (volume : Measure ℝ)) A hAm hAM
  have hBA_NM : B ×ˢ A ∈ realNullMeagre := by
    rw [mem_realNullMeagre_iff, mendezNullMeagre_def]
    exact prod_mem_fubiniProd_left (meagre ℝ) hBm hBN A
  refine ⟨⟨B ×ˢ B, hBm.prod hBm, ?_,
      prod_mem_fubiniProd_left (measureNull (volume : Measure ℝ)) hBm hBN B,
      prod_mem_fubiniProd_right (meagre ℝ) B hBm hBN, hBB_NM⟩,
    ⟨A ×ˢ A, hAm.prod hAm, ?_,
      prod_mem_fubiniProd_left (meagre ℝ) hAm hAM A,
      prod_mem_fubiniProd_left (measureNull (volume : Measure ℝ)) hAm hAM A, hAA_NM⟩,
    ⟨B ×ˢ A, hBm.prod hAm, ?_,
      prod_mem_fubiniProd_right (meagre ℝ) B hAm hAM,
      prod_mem_fubiniProd_left (measureNull (volume : Measure ℝ)) hBm hBN A, hBA_NM⟩,
    ⟨A ×ˢ B, hAm.prod hBm, ?_,
      prod_mem_fubiniProd_left (meagre ℝ) hAm hAM B,
      prod_mem_fubiniProd_right (measureNull (volume : Measure ℝ)) A hBm hBN,
      prod_mem_fubiniProd_left (measureNull (volume : Measure ℝ)) hAm hAM B⟩⟩
  · rw [realMeagreMeagre_def, mem_fubiniProd_prod_iff hBm hBm]; simp [hBmeagre]
  · rw [realNullNull_def, mem_fubiniProd_prod_iff hAm hAm]; simp [hAnull]
  · rw [realMeagreNull_def, mendezMeagreNull_def, mem_fubiniProd_prod_iff hBm hAm]
    simp [hBmeagre, hAnull]
  · rw [realNullMeagre_def, mendezNullMeagre_def, mem_fubiniProd_prod_iff hAm hBm]
    simp [hAnull, hBmeagre]

/-- All four canonical plane $\sigma$-ideals $\mathcal{M} \otimes \mathcal{M}$,
$\mathcal{N} \otimes \mathcal{N}$, $\mathcal{M} \otimes \mathcal{N}$, and
$\mathcal{N} \otimes \mathcal{M}$ are pairwise distinct. -/
theorem pairwise_ne_realPlaneIdeals :
    realMeagreMeagre ≠ realNullNull ∧ realMeagreMeagre ≠ realMeagreNull ∧
      realMeagreMeagre ≠ realNullMeagre ∧ realNullNull ≠ realMeagreNull ∧
      realNullNull ≠ realNullMeagre ∧ realMeagreNull ≠ realNullMeagre := by
  obtain ⟨⟨_, _, hMM, h1, h2, h3⟩, ⟨_, _, hNN, _, h4, h5⟩, ⟨_, _, hMN, _, _, h6⟩, -⟩ :=
    exists_measurableSet_notMem_and_mem_other_realPlaneIdeals
  exact ⟨fun h ↦ hMM (h ▸ h1), fun h ↦ hMM (h ▸ h2), fun h ↦ hMM (h ▸ h3),
    fun h ↦ hNN (h ▸ h4), fun h ↦ hNN (h ▸ h5), fun h ↦ hMN (h ▸ h6)⟩

/-- **Complete pairwise Borel non-inclusion theorem**: every distinct pair $(I, J)$ chosen from
`realPlaneIdeals` admits a Borel set $D \subseteq \mathbb{R}^2$ with $D \in I$ and $D \notin J$. -/
theorem exists_measurableSet_mem_and_notMem_of_mem_realPlaneIdeals
    {I J : SigmaIdeal (ℝ × ℝ)} (hI : I ∈ realPlaneIdeals) (hJ : J ∈ realPlaneIdeals)
    (hne : I ≠ J) :
    ∃ D : Set (ℝ × ℝ), MeasurableSet D ∧ D ∈ I ∧ D ∉ J := by
  obtain ⟨⟨D₁, m₁, n₁, a₁, b₁, c₁⟩, ⟨D₂, m₂, n₂, a₂, b₂, c₂⟩,
    ⟨D₃, m₃, n₃, a₃, b₃, c₃⟩, ⟨D₄, m₄, n₄, a₄, b₄, c₄⟩⟩ :=
    exists_measurableSet_notMem_and_mem_other_realPlaneIdeals
  rcases mem_realPlaneIdeals_iff.mp hJ with rfl | rfl | rfl | rfl <;>
    rcases mem_realPlaneIdeals_iff.mp hI with rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · exact ⟨D₁, m₁, a₁, n₁⟩
  · exact ⟨D₁, m₁, b₁, n₁⟩
  · exact ⟨D₁, m₁, c₁, n₁⟩
  · exact ⟨D₂, m₂, a₂, n₂⟩
  · exact False.elim (hne rfl)
  · exact ⟨D₂, m₂, b₂, n₂⟩
  · exact ⟨D₂, m₂, c₂, n₂⟩
  · exact ⟨D₃, m₃, a₃, n₃⟩
  · exact ⟨D₃, m₃, b₃, n₃⟩
  · exact False.elim (hne rfl)
  · exact ⟨D₃, m₃, c₃, n₃⟩
  · exact ⟨D₄, m₄, a₄, n₄⟩
  · exact ⟨D₄, m₄, b₄, n₄⟩
  · exact ⟨D₄, m₄, c₄, n₄⟩
  · exact False.elim (hne rfl)

/-- No distinct pair $(I, J)$ among the four canonical plane $\sigma$-ideals satisfies $I \le J$.
-/
theorem not_le_of_mem_realPlaneIdeals {I J : SigmaIdeal (ℝ × ℝ)}
    (hI : I ∈ realPlaneIdeals) (hJ : J ∈ realPlaneIdeals) (hne : I ≠ J) : ¬ (I ≤ J) :=
  let ⟨_, _, hDI, hDJ⟩ := exists_measurableSet_mem_and_notMem_of_mem_realPlaneIdeals hI hJ hne
  fun hle ↦ hDJ (hle hDI)

/-! #### Coordinate-Swap Asymmetry of the Mendez Mixed $\sigma$-Ideals -/

/-- The sheared difference set $D_S := \{(x, y) \in \mathbb{R}^2 \mid y - x \in S\}$. -/
@[expose]
def shearedDiffSet (S : Set ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 - p.1 ∈ S}

lemma shearedDiffSet_def (S : Set ℝ) : shearedDiffSet S = {p : ℝ × ℝ | p.2 - p.1 ∈ S} := rfl

@[simp, grind =] lemma mem_shearedDiffSet_iff {S : Set ℝ} {p : ℝ × ℝ} :
    p ∈ shearedDiffSet S ↔ p.2 - p.1 ∈ S := Iff.rfl

/-- If $S \subseteq \mathbb{R}$ is Borel measurable, then `shearedDiffSet S` is Borel measurable. -/
@[measurability]
theorem measurableSet_shearedDiffSet {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (shearedDiffSet S) := hS.preimage (measurable_snd.sub measurable_fst)

/-- Horizontal section of `shearedDiffSet S` at $x \in \mathbb{R}$. -/
theorem prodMk_preimage_shearedDiffSet (S : Set ℝ) (x : ℝ) :
    Prod.mk x ⁻¹' shearedDiffSet S = (fun y : ℝ ↦ -x + y) ⁻¹' S := by
  ext y; simp [sub_eq_add_neg, add_comm]

/-- Horizontal section of `Prod.swap ⁻¹' shearedDiffSet S` at $u \in \mathbb{R}$. -/
theorem prodMk_preimage_swap_shearedDiffSet (S : Set ℝ) (u : ℝ) :
    Prod.mk u ⁻¹' (Prod.swap ⁻¹' shearedDiffSet S) = (Homeomorph.subLeft u) ⁻¹' S := rfl

/-- For Borel Lebesgue-null $B \subseteq \mathbb{R}$, `shearedDiffSet B` belongs to both
`realMeagreNull` and `realNullNull`. -/
theorem shearedDiffSet_mem_mendezMeagreNull {B : Set ℝ} (hBm : MeasurableSet B)
    (hBnull : volume B = 0) :
    shearedDiffSet B ∈ realMeagreNull ∧ shearedDiffSet B ∈ realNullNull := by
  have hDm : MeasurableSet (shearedDiffSet B) := measurableSet_shearedDiffSet hBm
  have hsec0 : ∀ x : ℝ, volume (Prod.mk x ⁻¹' shearedDiffSet B) = 0 := fun x ↦ by
    rw [prodMk_preimage_shearedDiffSet, measure_preimage_add, hBnull]
  have hempty : (measureNull (volume : Measure ℝ)).nonIdealSections (shearedDiffSet B) = ∅ := by
    ext x; simp [hsec0 x]
  refine ⟨?_, ?_⟩
  · rw [mem_realMeagreNull_iff, mendezMeagreNull_def, hDm.mem_fubiniProd_iff, hempty]
    exact (meagre ℝ).empty_mem
  · rw [realNullNull_def, hDm.mem_fubiniProd_iff, hempty]
    exact (measureNull (volume : Measure ℝ)).empty_mem

/-- For Borel residual $B \subseteq \mathbb{R}$, `Prod.swap ⁻¹' shearedDiffSet B` does not belong to
`realNullMeagre`. -/
theorem swap_preimage_shearedDiffSet_notMem_mendezNullMeagre {B : Set ℝ}
    (hBm : MeasurableSet B) (hBres : B ∈ residual ℝ) :
    Prod.swap ⁻¹' shearedDiffSet B ∉ realNullMeagre := by
  have hSm : MeasurableSet (Prod.swap ⁻¹' shearedDiffSet B) :=
    (measurableSet_shearedDiffSet hBm).preimage measurable_swap
  rw [mem_realNullMeagre_iff, mendezNullMeagre_def, hSm.notMem_fubiniProd_iff]
  have huniv : (meagre ℝ).nonIdealSections (Prod.swap ⁻¹' shearedDiffSet B) = Set.univ := by
    ext u; simp only [mem_nonIdealSections_iff, mem_meagre_iff, mem_univ, iff_true,
      prodMk_preimage_swap_shearedDiffSet]
    exact not_isMeagre_of_mem_residual (tendsto_residual_of_isOpenMap
      (Homeomorph.subLeft u).continuous (Homeomorph.subLeft u).isOpenMap hBres)
  rw [huniv]; exact isProper_measureNull_real_volume

/-- **Coordinate-swap asymmetry of Mendez's mixed plane $\sigma$-ideals**: there exists a Borel set
$D \subseteq \mathbb{R} \times \mathbb{R}$ in $\mathcal{M}(\mathbb{R}) \otimes
\mathcal{N}(\lambda)$ whose coordinate swap `Prod.swap ⁻¹' D` does not belong to
$\mathcal{N}(\lambda) \otimes \mathcal{M}(\mathbb{R})$. -/
theorem exists_measurableSet_mem_meagre_fubiniProd_measureNull_swap_notMem :
    ∃ D : Set (ℝ × ℝ), MeasurableSet D ∧
      D ∈ (meagre ℝ).fubiniProd (measureNull (volume : Measure ℝ)) ∧
      Prod.swap ⁻¹' D ∉ (measureNull (volume : Measure ℝ)).fubiniProd (meagre ℝ) := by
  obtain ⟨B, hBgδ, -, hBres, hBvol⟩ := exists_dense_isGDelta_mem_residual_volume_zero
  have hBm : MeasurableSet B := hBgδ.measurableSet
  exact ⟨shearedDiffSet B, measurableSet_shearedDiffSet hBm,
    by simpa [realMeagreNull_def, mendezMeagreNull_def] using
      (shearedDiffSet_mem_mendezMeagreNull hBm hBvol).1,
    by simpa [realNullMeagre_def, mendezNullMeagre_def] using
      swap_preimage_shearedDiffSet_notMem_mendezNullMeagre hBm hBres⟩

/-- **Dual coordinate-swap asymmetry**: there exists a Borel set $D' \subseteq \mathbb{R} \times
\mathbb{R}$ in $\mathcal{N}(\lambda) \otimes \mathcal{M}(\mathbb{R})$ whose coordinate swap
`Prod.swap ⁻¹' D'` does not belong to $\mathcal{M}(\mathbb{R}) \otimes \mathcal{N}(\lambda)$. -/
theorem exists_measurableSet_mem_measureNull_fubiniProd_meagre_swap_notMem :
    ∃ D' : Set (ℝ × ℝ), MeasurableSet D' ∧
      D' ∈ (measureNull (volume : Measure ℝ)).fubiniProd (meagre ℝ) ∧
      Prod.swap ⁻¹' D' ∉ (meagre ℝ).fubiniProd (measureNull (volume : Measure ℝ)) := by
  obtain ⟨A, B, hAm, -, -, hunion, hAmeagre, hBnull⟩ :=
    exists_disjoint_borel_isMeagre_and_volume_zero_univ
  have hAnull : volume A ≠ 0 := fun hA0 ↦ isProper_measureNull_real_volume
    (hunion ▸ (measureNull (volume : Measure ℝ)).union_mem hA0 hBnull)
  have hDm : MeasurableSet (shearedDiffSet A) := measurableSet_shearedDiffSet hAm
  have hSm : MeasurableSet (Prod.swap ⁻¹' shearedDiffSet A) := hDm.preimage measurable_swap
  refine ⟨shearedDiffSet A, hDm, hDm.mem_fubiniProd_iff.mpr ?_, hSm.notMem_fubiniProd_iff.mpr ?_⟩
  · -- Step 1: Every horizontal section of `shearedDiffSet A` is a translate of meagre `A`.
    have hempty : (meagre ℝ).nonIdealSections (shearedDiffSet A) = ∅ := by
      ext x; simp only [mem_nonIdealSections_iff, mem_meagre_iff, mem_empty_iff_false, iff_false,
        Classical.not_not, prodMk_preimage_shearedDiffSet]
      exact hAmeagre.preimage_of_isOpenMap (Homeomorph.addLeft (-x)).continuous
        (Homeomorph.addLeft (-x)).isOpenMap
    rw [hempty]; exact (measureNull (volume : Measure ℝ)).empty_mem
  · -- Step 2: Every swapped section is a reflected translate of non-null `A`.
    have huniv : (measureNull (volume : Measure ℝ)).nonIdealSections
        (Prod.swap ⁻¹' shearedDiffSet A) = Set.univ := by
      ext u; simp only [mem_nonIdealSections_iff, mem_measureNull_iff, mem_univ, iff_true,
        prodMk_preimage_swap_shearedDiffSet]
      change volume ((fun v : ℝ ↦ u - v) ⁻¹' A) ≠ 0
      have hsub_eq : (fun v : ℝ ↦ u - v) ⁻¹' A = (fun v : ℝ ↦ -u + v) ⁻¹' (Neg.neg ⁻¹' A) := by
        ext v; simp [sub_eq_add_neg, neg_add_rev, add_comm]
      rw [hsub_eq, measure_preimage_add, Measure.measure_preimage_neg]; exact hAnull
    rw [huniv]; exact isProper_meagre ℝ

end MendezIdeals

end SigmaIdeal

end Descriptive

end
