/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Cardinal.IrreducibleMap

import Mathlib.Topology.Order.Compact

/-!
# Quasiopen Sets, Quasicontinuous Maps, and Selections of Irreducible Surjections

A subset $A$ of a topological space $X$ is **quasiopen** (or *semi-open*, Kempisty 1932; Levine
1963) if $A \subseteq \mathrm{cl}(\mathrm{int}(A))$ (`TopologicalSpace.IsQuasiopen`). A map
$f : X \to Y$ between topological spaces is **quasicontinuous**
(`TopologicalSpace.IsQuasicontinuous`, Kempisty 1932; Neubrunn 1988) if $f^{-1}(V)$ is quasiopen
in $X$ for every open set $V \subseteq Y$.

This module develops quasiopen sets, quasicontinuous maps, and quasicontinuous selections of
irreducible continuous surjections under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `TopologicalSpace.IsQuasiopen`: a subset $A \subseteq X$ satisfying
  $A \subseteq \mathrm{cl}(\mathrm{int}(A))$.
- `TopologicalSpace.IsQuasicontinuous`: a map $f : X \to Y$ whose preimage of every open subset
  of $Y$ is quasiopen in $X$.

## Main results

- `IsOpen.isQuasiopen`, `TopologicalSpace.IsQuasiopen.closure_eq_closure_interior`,
  `TopologicalSpace.IsQuasiopen.mono_closure`,
  `TopologicalSpace.isQuasiopen_iff_exists_isOpen_subset_closure`,
  `TopologicalSpace.isQuasiopen_sUnion`, `IsOpen.inter_isQuasiopen`,
  `TopologicalSpace.IsQuasiopen.preimage_of_isOpenMap`: calculus of quasiopen sets, Levine's
  closure-sandwich permanence, arbitrary union stability, Kempisty's open-intersection lemma, and
  stability under preimages of continuous open maps.
- `Continuous.isQuasicontinuous`, `TopologicalSpace.isQuasicontinuous_iff_forall_open_nhds`,
  `TopologicalSpace.IsQuasicontinuous.comp_continuous`,
  `TopologicalSpace.IsQuasicontinuous.comp_isOpenMap`,
  `Topology.IsOpenEmbedding.isQuasicontinuous_comp`,
  `TopologicalSpace.IsQuasicontinuous.domRestrict_isOpen`,
  `TopologicalSpace.IsQuasicontinuous.eq_of_continuous_of_eqOn_dense`: pointwise
  open-neighborhood characterization, composition and open-restriction permanence, and Hausdorff
  dense uniqueness against continuous maps.
- `TopologicalSpace.IsIrreducibleMap.isQuasicontinuous_of_rightInverse`,
  `TopologicalSpace.IsIrreducibleMap.isQuasicontinuous_surjInv`,
  `TopologicalSpace.IsIrreducibleMap.exists_isQuasicontinuous_rightInverse`: every right inverse
  of an irreducible continuous surjection from a compact space onto a Hausdorff space is
  quasicontinuous.
- `TopologicalSpace.isQuasiopen_Ico_zero_one`, `TopologicalSpace.not_isOpen_Ico_zero_one`,
  `TopologicalSpace.not_isQuasiopen_singleton_zero_real`,
  `TopologicalSpace.isQuasicontinuous_ite_le_zero`, `TopologicalSpace.not_continuous_ite_le_zero`,
  `TopologicalSpace.not_isQuasicontinuous_indicator_singleton_zero`,
  `TopologicalSpace.isQuasicontinuous_of_rightInverse_gluedIntervalMap`,
  `TopologicalSpace.not_continuous_of_rightInverse_gluedIntervalMap`: concrete separating
  witnesses on $\mathbb{R}$ and on `TopologicalSpace.gluedIntervalMap`.

## References

- S. Kempisty, *Sur les fonctions quasicontinues*, Fundamenta Mathematicae **19** (1932),
  184–197, doi:10.4064/fm-19-1-184-197.
- N. Levine, *Semi-Open Sets and Semi-Continuity in Topological Spaces*, The American Mathematical
  Monthly **70** (1963), no. 1, 36–41, doi:10.1080/00029890.1963.11990039.
- T. Neubrunn, *Quasi-continuity*, Real Analysis Exchange **14** (1988), no. 2, 259–306,
  doi:10.2307/44151947.
- R. Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics **6**, Heldermann
  Verlag, Berlin, 1989, ISBN 3-88538-006-4, MR1039321, Zbl 0684.54001.
* Vrej Zarikian, *A Generalization of Whyburn's Theorem, and Aperiodicity for Abelian
  C*-Inclusions*, arXiv:2011.13460 (2020) (source licensed under CC BY 4.0).

## Tags

quasiopen set, semi-open set, quasicontinuous map, Kempisty lemma, irreducible map, right inverse
-/

public section

open Function Set

namespace TopologicalSpace

/-! ### Quasiopen sets and quasicontinuous maps -/

/-- A subset $A$ of a topological space $X$ is *quasiopen* (or *semi-open*) if
$A \subseteq \mathrm{cl}(\mathrm{int}(A))$. -/
@[expose]
def IsQuasiopen {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  A ⊆ closure (interior A)

/-- Equational unfolding of `TopologicalSpace.IsQuasiopen`. -/
lemma isQuasiopen_def {X : Type*} [TopologicalSpace X] (A : Set X) :
    IsQuasiopen A = (A ⊆ closure (interior A)) := rfl

theorem isQuasiopen_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    IsQuasiopen A ↔ A ⊆ closure (interior A) := Iff.rfl

/-- A map $f : X \to Y$ between topological spaces is *quasicontinuous* if $f^{-1}(U)$ is
quasiopen in $X$ for every open set $U \subseteq Y$. -/
@[expose]
def IsQuasicontinuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop := ∀ U : Set Y, IsOpen U → IsQuasiopen (f ⁻¹' U)

/-- Equational unfolding of `TopologicalSpace.IsQuasicontinuous`. -/
lemma isQuasicontinuous_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :
    IsQuasicontinuous f = ∀ U : Set Y, IsOpen U → IsQuasiopen (f ⁻¹' U) := rfl

theorem isQuasicontinuous_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} : IsQuasicontinuous f ↔ ∀ U : Set Y, IsOpen U → IsQuasiopen (f ⁻¹' U) := Iff.rfl

end TopologicalSpace

/-- Every open subset of a topological space is quasiopen. -/
theorem IsOpen.isQuasiopen {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsOpen A) :
    TopologicalSpace.IsQuasiopen A :=
  TopologicalSpace.isQuasiopen_iff.mpr (hA.interior_eq.symm ▸ subset_closure)

/-- Kempisty's intersection lemma: the intersection $U \cap A$ of an open set $U$ with a
quasiopen set $A$ is quasiopen. -/
theorem IsOpen.inter_isQuasiopen {X : Type*} [TopologicalSpace X] {U A : Set X} (hU : IsOpen U)
    (hA : TopologicalSpace.IsQuasiopen A) : TopologicalSpace.IsQuasiopen (U ∩ A) := by
  rw [TopologicalSpace.isQuasiopen_iff] at hA ⊢
  calc U ∩ A
      ⊆ U ∩ closure (interior A) := inter_subset_inter_right U hA
    _ ⊆ closure (U ∩ interior A) := hU.inter_closure
    _ = closure (interior (U ∩ A)) := by rw [interior_inter, hU.interior_eq]

/-- Every continuous map between topological spaces is quasicontinuous. -/
theorem Continuous.isQuasicontinuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) : TopologicalSpace.IsQuasicontinuous f :=
  fun _ hU ↦ (hU.preimage hf).isQuasiopen

/-- Postcomposing a quasicontinuous map with a continuous map preserves quasicontinuity. -/
theorem Continuous.comp_isQuasicontinuous {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {g : Y → Z} (hg : Continuous g) {f : X → Y}
    (hf : TopologicalSpace.IsQuasicontinuous f) : TopologicalSpace.IsQuasicontinuous (g ∘ f) :=
  fun U hU ↦ TopologicalSpace.isQuasicontinuous_iff.mp hf (g ⁻¹' U) (hU.preimage hg)

namespace TopologicalSpace

section QuasiopenCalculus

variable {X : Type*} [TopologicalSpace X]

/-- The empty set is quasiopen in every topological space. -/
@[simp]
theorem isQuasiopen_empty : IsQuasiopen (∅ : Set X) := isOpen_empty.isQuasiopen

/-- The whole space is quasiopen in every topological space. -/
@[simp]
theorem isQuasiopen_univ : IsQuasiopen (Set.univ : Set X) := isOpen_univ.isQuasiopen

/-- Every nonempty quasiopen subset has nonempty interior. -/
theorem IsQuasiopen.nonempty_interior {A : Set X} (hA : IsQuasiopen A) (hne : A.Nonempty) :
    (interior A).Nonempty :=
  closure_nonempty_iff.mp (hne.mono (isQuasiopen_iff.mp hA))

/-- If $A$ is quasiopen, then $\mathrm{cl}(A) = \mathrm{cl}(\mathrm{int}(A))$. -/
theorem IsQuasiopen.closure_eq_closure_interior {A : Set X} (hA : IsQuasiopen A) :
    closure A = closure (interior A) :=
  Subset.antisymm (closure_minimal (isQuasiopen_iff.mp hA) isClosed_closure)
    (closure_mono interior_subset)

/-- Levine's closure-sandwich property: if $A$ is quasiopen and $A \subseteq B \subseteq
\mathrm{cl}(A)$, then $B$ is quasiopen. -/
theorem IsQuasiopen.mono_closure {A B : Set X} (hA : IsQuasiopen A) (hAB : A ⊆ B)
    (hB : B ⊆ closure A) : IsQuasiopen B :=
  isQuasiopen_iff.mpr <| hB.trans <|
    hA.closure_eq_closure_interior.subset.trans (closure_mono (interior_mono hAB))

/-- The closure of any quasiopen set is quasiopen. -/
theorem IsQuasiopen.closure {A : Set X} (hA : IsQuasiopen A) : IsQuasiopen (closure A) :=
  hA.mono_closure subset_closure Subset.rfl

/-- Dense open subset characterization: $A \subseteq X$ is quasiopen if and only if there exists
an open set $O \subseteq A$ with $A \subseteq \mathrm{cl}(O)$. -/
theorem isQuasiopen_iff_exists_isOpen_subset_closure {A : Set X} :
    IsQuasiopen A ↔ ∃ O : Set X, IsOpen O ∧ O ⊆ A ∧ A ⊆ closure O :=
  ⟨fun hA ↦ ⟨interior A, isOpen_interior, interior_subset, isQuasiopen_iff.mp hA⟩,
    fun ⟨_, hO, hOA, hAcl⟩ ↦ hO.isQuasiopen.mono_closure hOA hAcl⟩

/-- Arbitrary set-theoretic unions of quasiopen sets are quasiopen. -/
theorem isQuasiopen_sUnion {S : Set (Set X)} (hS : ∀ A ∈ S, IsQuasiopen A) :
    IsQuasiopen (⋃₀ S) :=
  isQuasiopen_iff.mpr fun _ ⟨A, hAS, hxA⟩ ↦
    closure_mono (interior_mono (subset_sUnion_of_mem hAS)) (isQuasiopen_iff.mp (hS A hAS) hxA)

/-- Arbitrary indexed unions of quasiopen sets are quasiopen. -/
theorem isQuasiopen_iUnion {ι : Sort*} {f : ι → Set X} (hf : ∀ i, IsQuasiopen (f i)) :
    IsQuasiopen (⋃ i, f i) :=
  isQuasiopen_iff.mpr fun _ hx ↦
    let ⟨i, hxi⟩ := mem_iUnion.mp hx
    closure_mono (interior_mono (subset_iUnion f i)) (isQuasiopen_iff.mp (hf i) hxi)

/-- Bounded indexed unions of quasiopen sets are quasiopen. -/
theorem isQuasiopen_biUnion {ι : Type*} {s : Set ι} {f : ι → Set X}
    (hf : ∀ i ∈ s, IsQuasiopen (f i)) : IsQuasiopen (⋃ i ∈ s, f i) :=
  isQuasiopen_iUnion fun i ↦ isQuasiopen_iUnion fun hi ↦ hf i hi

/-- The union of two quasiopen sets is quasiopen. -/
theorem IsQuasiopen.union {A B : Set X} (hA : IsQuasiopen A) (hB : IsQuasiopen B) :
    IsQuasiopen (A ∪ B) := by
  rw [isQuasiopen_iff] at hA hB ⊢
  exact union_subset (hA.trans (closure_mono (interior_mono subset_union_left)))
    (hB.trans (closure_mono (interior_mono subset_union_right)))

/-- The intersection $A \cap U$ of a quasiopen set $A$ with an open set $U$ is quasiopen. -/
theorem IsQuasiopen.inter_isOpen {A U : Set X} (hA : IsQuasiopen A) (hU : IsOpen U) :
    IsQuasiopen (A ∩ U) :=
  inter_comm A U ▸ hU.inter_isQuasiopen hA

/-- Preimages of quasiopen sets under continuous open maps are quasiopen. -/
theorem IsQuasiopen.preimage_of_isOpenMap {Z : Type*} [TopologicalSpace Z] {A : Set X}
    (hA : IsQuasiopen A) {g : Z → X} (hg_cont : Continuous g) (hg_open : IsOpenMap g) :
    IsQuasiopen (g ⁻¹' A) := by
  rw [isQuasiopen_iff] at hA ⊢
  intro z hz
  rw [mem_closure_iff]
  intro W hW hzW
  rcases mem_closure_iff.mp (hA hz) (g '' W) (hg_open W hW) (mem_image_of_mem g hzW) with
    ⟨_, ⟨z', hz'W, rfl⟩, hgz'⟩
  exact ⟨z', hz'W,
    interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage hg_cont) hgz'⟩

end QuasiopenCalculus

end TopologicalSpace

/-- The closure of any open set is quasiopen. -/
theorem IsOpen.isQuasiopen_closure {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U) :
    TopologicalSpace.IsQuasiopen (closure U) :=
  hU.isQuasiopen.closure

/-- Preimages of quasiopen sets under open embeddings are quasiopen. -/
theorem Topology.IsOpenEmbedding.isQuasiopen_preimage {Z X : Type*} [TopologicalSpace Z]
    [TopologicalSpace X] {e : Z → X} (he : Topology.IsOpenEmbedding e) {A : Set X}
    (hA : TopologicalSpace.IsQuasiopen A) : TopologicalSpace.IsQuasiopen (e ⁻¹' A) :=
  hA.preimage_of_isOpenMap he.continuous he.isOpenMap

/-- Precomposing a quasicontinuous map with an open embedding preserves quasicontinuity. -/
theorem Topology.IsOpenEmbedding.isQuasicontinuous_comp {Z X Y : Type*} [TopologicalSpace Z]
    [TopologicalSpace X] [TopologicalSpace Y] {e : Z → X} (he : Topology.IsOpenEmbedding e)
    {f : X → Y} (hf : TopologicalSpace.IsQuasicontinuous f) :
    TopologicalSpace.IsQuasicontinuous (f ∘ e) :=
  fun U hU ↦ he.isQuasiopen_preimage (TopologicalSpace.isQuasicontinuous_iff.mp hf U hU)

namespace TopologicalSpace

section QuasicontinuousCalculus

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The identity map on any topological space is quasicontinuous. -/
theorem isQuasicontinuous_id : IsQuasicontinuous (id : X → X) := continuous_id.isQuasicontinuous

/-- Every constant map between topological spaces is quasicontinuous. -/
theorem isQuasicontinuous_const {y : Y} : IsQuasicontinuous (fun _ : X ↦ y) :=
  continuous_const.isQuasicontinuous

/-- Pointwise open-neighborhood characterization of quasicontinuity (Kempisty–Neubrunn):
$f : X \to Y$ is quasicontinuous if and only if for every $x \in X$, every open set
$U \subseteq X$ with $x \in U$, and every open set $V \subseteq Y$ with $f(x) \in V$, there
exists a nonempty open subset $W \subseteq U$ such that $f(W) \subseteq V$. -/
theorem isQuasicontinuous_iff_forall_open_nhds {f : X → Y} :
    IsQuasicontinuous f ↔
      ∀ (x : X) (U : Set X) (V : Set Y), IsOpen U → x ∈ U → IsOpen V → f x ∈ V →
        ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧ f '' W ⊆ V := by
  constructor
  · intro hf x U V hU hxU hV hfxV
    have hxcl : x ∈ closure (interior (f ⁻¹' V)) :=
      isQuasiopen_iff.mp (isQuasicontinuous_iff.mp hf V hV) hfxV
    exact ⟨U ∩ interior (f ⁻¹' V), hU.inter isOpen_interior,
      mem_closure_iff.mp hxcl U hU hxU, inter_subset_left,
      image_subset_iff.mpr (inter_subset_right.trans interior_subset)⟩
  · intro h
    refine isQuasicontinuous_iff.mpr fun V hV ↦ isQuasiopen_iff.mpr fun x hxV ↦
      mem_closure_iff.mpr fun U hU hxU ↦ ?_
    rcases h x U V hU hxU hV hxV with ⟨W, hW_open, hW_ne, hWU, hfWV⟩
    exact hW_ne.mono (subset_inter hWU (interior_maximal (image_subset_iff.mp hfWV) hW_open))

/-- Postcomposing a quasicontinuous map with a continuous map yields a quasicontinuous map. -/
theorem IsQuasicontinuous.comp_continuous {f : X → Y} (hf : IsQuasicontinuous f) {g : Y → Z}
    (hg : Continuous g) : IsQuasicontinuous (g ∘ f) := hg.comp_isQuasicontinuous hf

/-- Precomposing a quasicontinuous map with a continuous open map yields a quasicontinuous map. -/
theorem IsQuasicontinuous.comp_isOpenMap {f : X → Y} (hf : IsQuasicontinuous f) {g : Z → X}
    (hg_cont : Continuous g) (hg_open : IsOpenMap g) : IsQuasicontinuous (f ∘ g) :=
  fun U hU ↦ (isQuasicontinuous_iff.mp hf U hU).preimage_of_isOpenMap hg_cont hg_open

/-- Restricting the domain of a quasicontinuous map to an open subset preserves
quasicontinuity. -/
theorem IsQuasicontinuous.domRestrict_isOpen {f : X → Y} (hf : IsQuasicontinuous f) {U : Set X}
    (hU : IsOpen U) : IsQuasicontinuous (U.domRestrict f) :=
  hU.isOpenEmbedding_subtypeVal.isQuasicontinuous_comp hf

/-- If a quasicontinuous map $g : X \to Y$ and a continuous map $f : X \to Y$ into a Hausdorff
space $Y$ agree on a dense subset $D \subseteq X$, then $g = f$. -/
theorem IsQuasicontinuous.eq_of_continuous_of_eqOn_dense [T2Space Y] {g f : X → Y}
    (hg : IsQuasicontinuous g) (hf : Continuous f) {D : Set X} (hD : Dense D) (heq : EqOn g f D) :
    g = f := by
  ext x
  by_contra hne
  rcases t2_separation hne with ⟨V₁, V₂, hV₁, hV₂, hgx, hfx, hdisj⟩
  rcases isQuasicontinuous_iff_forall_open_nhds.mp hg x (f ⁻¹' V₂) V₁ (hV₂.preimage hf) hfx hV₁
      hgx with ⟨W, hW_open, hW_ne, hWU, hgWV₁⟩
  rcases hD.inter_open_nonempty W hW_open hW_ne with ⟨d, hdW, hdD⟩
  have hgd : g d ∈ V₁ := hgWV₁ (mem_image_of_mem g hdW)
  have hfd : g d ∈ V₂ := heq hdD ▸ hWU hdW
  exact hdisj.le_bot ⟨hgd, hfd⟩

end QuasicontinuousCalculus

/-! ### Quasicontinuous selections of irreducible continuous surjections -/

/-- Every right inverse $\alpha : X \to K$ of an irreducible continuous surjection $\pi : K \to X$
from a compact space $K$ onto a Hausdorff space $X$ is quasicontinuous. -/
theorem IsIrreducibleMap.isQuasicontinuous_of_rightInverse {K X : Type*} [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace X] [T2Space X] {π : K → X} (hπ : IsIrreducibleMap π)
    {α : X → K} (hα : Function.RightInverse α π) : IsQuasicontinuous α := by
  rw [isQuasicontinuous_iff]
  intro V hV
  rw [isQuasiopen_iff]
  have hU_int : smallImage π V ⊆ interior (α ⁻¹' V) :=
    interior_maximal (fun x hx ↦ mem_smallImage_iff.mp hx (α x) (hα x)) (hπ.isOpen_smallImage hV)
  intro x hxV
  refine closure_mono hU_int (mem_closure_iff.mpr fun N hN hxN ↦ ?_)
  have hW_open : IsOpen (V ∩ π ⁻¹' N) := hV.inter (hN.preimage hπ.continuous)
  have hW_ne : (V ∩ π ⁻¹' N).Nonempty := ⟨α x, hxV, mem_preimage.mpr ((hα x).symm ▸ hxN)⟩
  rcases hπ.nonempty_smallImage hW_open hW_ne with ⟨z, hz⟩
  rcases hπ.surjective z with ⟨k, rfl⟩
  exact ⟨π k, (mem_smallImage_iff.mp hz k rfl).2, smallImage_mono inter_subset_left hz⟩

/-- The canonical choice right inverse `Function.surjInv hπ.surjective` of an irreducible
continuous surjection $\pi : K \to X$ from a compact space $K$ onto a Hausdorff space $X$ is
quasicontinuous. -/
theorem IsIrreducibleMap.isQuasicontinuous_surjInv {K X : Type*} [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace X] [T2Space X] {π : K → X} (hπ : IsIrreducibleMap π) :
    IsQuasicontinuous (Function.surjInv hπ.surjective) :=
  hπ.isQuasicontinuous_of_rightInverse (Function.rightInverse_surjInv hπ.surjective)

/-- Every irreducible continuous surjection $\pi : K \to X$ from a compact space $K$ onto a
Hausdorff space $X$ admits a quasicontinuous right inverse $\alpha : X \to K$. -/
theorem IsIrreducibleMap.exists_isQuasicontinuous_rightInverse {K X : Type*} [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace X] [T2Space X] {π : K → X} (hπ : IsIrreducibleMap π) :
    ∃ α : X → K, Function.RightInverse α π ∧ IsQuasicontinuous α :=
  ⟨Function.surjInv hπ.surjective, Function.rightInverse_surjInv hπ.surjective,
    hπ.isQuasicontinuous_surjInv⟩

/-! ### Separating witnesses -/

/-- Every half-open interval $[a, b) \subseteq \mathbb{R}$ is quasiopen. -/
theorem isQuasiopen_Ico (a b : ℝ) : IsQuasiopen (Set.Ico a b) := by
  by_cases hab : a < b
  · rw [isQuasiopen_iff, interior_Ico, closure_Ioo hab.ne]
    exact Ico_subset_Icc_self
  · rw [Ico_eq_empty hab]
    exact isQuasiopen_empty

/-- Every closed lower ray $(-\infty, a] \subseteq \mathbb{R}$ is quasiopen. -/
theorem isQuasiopen_Iic (a : ℝ) : IsQuasiopen (Set.Iic a) := by
  rw [isQuasiopen_iff, interior_Iic, closure_Iio]

/-- The half-open unit interval $[0, 1) \subseteq \mathbb{R}$ is quasiopen. -/
theorem isQuasiopen_Ico_zero_one : IsQuasiopen (Set.Ico (0 : ℝ) 1) :=
  isQuasiopen_Ico 0 1

/-- The half-open unit interval $[0, 1) \subseteq \mathbb{R}$ is not open. -/
theorem not_isOpen_Ico_zero_one : ¬ IsOpen (Set.Ico (0 : ℝ) 1) := by
  intro h
  have heq : Set.Ioo (0 : ℝ) 1 = Set.Ico (0 : ℝ) 1 := by rw [← interior_Ico, h.interior_eq]
  have hmem : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := heq ▸ ⟨le_rfl, zero_lt_one⟩
  exact lt_irrefl (0 : ℝ) hmem.1

/-- The singleton $\{0\} \subseteq \mathbb{R}$ is not quasiopen. -/
theorem not_isQuasiopen_singleton_zero_real : ¬ IsQuasiopen ({(0 : ℝ)} : Set ℝ) := by
  intro h
  have hne := h.nonempty_interior (singleton_nonempty 0)
  rw [interior_singleton] at hne
  exact not_nonempty_empty hne

/-- The step function $x \mapsto 0$ ($x \le 0$), $1$ ($x > 0$) on $\mathbb{R}$ is
quasicontinuous. -/
theorem isQuasicontinuous_ite_le_zero :
    IsQuasicontinuous (fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else 1) := by
  rw [isQuasicontinuous_iff]
  intro U _
  by_cases h0 : (0 : ℝ) ∈ U <;> by_cases h1 : (1 : ℝ) ∈ U
  · have hpre : (fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else 1) ⁻¹' U = Set.univ := by
      ext x; simp only [mem_preimage, mem_univ, iff_true]; split_ifs <;> assumption
    exact hpre ▸ isQuasiopen_univ
  · have hpre : (fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else 1) ⁻¹' U = Set.Iic 0 := by
      ext x; simp only [mem_preimage, mem_Iic]
      split_ifs with hx
      · exact iff_of_true h0 hx
      · exact iff_of_false h1 hx
    exact hpre ▸ isQuasiopen_Iic 0
  · have hpre : (fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else 1) ⁻¹' U = Set.Ioi 0 := by
      ext x; simp only [mem_preimage, mem_Ioi]
      split_ifs with hx
      · exact iff_of_false h0 (not_lt.mpr hx)
      · exact iff_of_true h1 (not_le.mp hx)
    exact hpre ▸ isOpen_Ioi.isQuasiopen
  · have hpre : (fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else 1) ⁻¹' U = ∅ := by
      ext x; simp only [mem_preimage, mem_empty_iff_false, iff_false]; split_ifs <;> assumption
    exact hpre ▸ isQuasiopen_empty

/-- The step function $x \mapsto 0$ ($x \le 0$), $1$ ($x > 0$) on $\mathbb{R}$ is not
continuous. -/
theorem not_continuous_ite_le_zero :
    ¬ Continuous (fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else 1) := by
  intro hf
  have hopen : IsOpen ((fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else 1) ⁻¹' Set.Iio (1 / 2 : ℝ)) :=
    isOpen_Iio.preimage hf
  have hpre : (fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else 1) ⁻¹' Set.Iio (1 / 2 : ℝ) = Set.Iic 0 := by
    ext x; simp only [mem_preimage, mem_Iio, mem_Iic]
    split_ifs with hx
    · exact iff_of_true (by norm_num) hx
    · exact iff_of_false (by norm_num) hx
  rw [hpre] at hopen
  have heq : Set.Iio (0 : ℝ) = Set.Iic (0 : ℝ) := by rw [← interior_Iic, hopen.interior_eq]
  have hmem : (0 : ℝ) ∈ Set.Iio (0 : ℝ) := by rw [heq]; exact le_rfl
  exact lt_irrefl (0 : ℝ) hmem

/-- The indicator function $\mathbf{1}_{\{0\}} : \mathbb{R} \to \mathbb{R}$ is not
quasicontinuous. -/
theorem not_isQuasicontinuous_indicator_singleton_zero :
    ¬ IsQuasicontinuous (Set.indicator ({(0 : ℝ)} : Set ℝ) (fun _ ↦ (1 : ℝ))) := by
  intro hg
  have hq := isQuasicontinuous_iff.mp hg (Set.Ioi 0) isOpen_Ioi
  have hpre : Set.indicator ({(0 : ℝ)} : Set ℝ) (fun _ ↦ (1 : ℝ)) ⁻¹' Set.Ioi 0 = {(0 : ℝ)} := by
    ext x; by_cases hx : x = 0 <;> simp [hx]
  exact not_isQuasiopen_singleton_zero_real (hpre ▸ hq)

/-- Every right inverse of `TopologicalSpace.gluedIntervalMap` is quasicontinuous. -/
theorem isQuasicontinuous_of_rightInverse_gluedIntervalMap
    {α : Set.Icc (0 : ℝ) 2 → Set.Icc (0 : ℝ) 1 ⊕ Set.Icc (1 : ℝ) 2}
    (hα : Function.RightInverse α gluedIntervalMap) : IsQuasicontinuous α :=
  isIrreducibleMap_gluedIntervalMap.isQuasicontinuous_of_rightInverse hα

/-- No right inverse of `TopologicalSpace.gluedIntervalMap` is continuous on $[0, 2]$, showing
that `TopologicalSpace.IsIrreducibleMap.exists_isQuasicontinuous_rightInverse` cannot be
strengthened to continuous selections. -/
theorem not_continuous_of_rightInverse_gluedIntervalMap
    {α : Set.Icc (0 : ℝ) 2 → Set.Icc (0 : ℝ) 1 ⊕ Set.Icc (1 : ℝ) 2}
    (hα : Function.RightInverse α gluedIntervalMap) : ¬ Continuous α := by
  intro hcont
  have hconn : PreconnectedSpace (Set.Icc (0 : ℝ) 2) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  let p0 : Set.Icc (0 : ℝ) 2 := ⟨0, ⟨le_rfl, by norm_num⟩⟩
  let p2 : Set.Icc (0 : ℝ) 2 := ⟨2, ⟨by norm_num, le_rfl⟩⟩
  have hclopen : IsClopen (α ⁻¹' Set.range Sum.inl) :=
    ⟨isClosed_range_inl.preimage hcont, isOpen_range_inl.preimage hcont⟩
  have hp0 : p0 ∈ α ⁻¹' Set.range Sum.inl := by
    rcases hp : α p0 with x | y
    · exact ⟨x, hp.symm⟩
    · have hval : (gluedIntervalMap (α p0)).val = 0 := congrArg Subtype.val (hα p0)
      rw [hp, gluedIntervalMap_inr_val] at hval
      linarith [y.property.1]
  have hp2 : p2 ∉ α ⁻¹' Set.range Sum.inl := by
    rintro ⟨x, hx⟩
    have hval : (gluedIntervalMap (α p2)).val = 2 := congrArg Subtype.val (hα p2)
    rw [← hx, gluedIntervalMap_inl_val] at hval
    linarith [x.property.2]
  exact hp2 (hclopen.eq_univ ⟨p0, hp0⟩ ▸ mem_univ p2)

end TopologicalSpace
