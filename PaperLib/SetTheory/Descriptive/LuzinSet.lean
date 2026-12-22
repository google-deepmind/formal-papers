module

public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Perfect

import PaperLib.SetTheory.Descriptive.BernsteinSet
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.SetTheory.Descriptive.PerfectSet

/-!
# Luzin Sets in Topological and Polish Spaces

This module formalizes Luzin sets in general topological spaces, separable pseudometric spaces,
Polish spaces, complete metric spaces, and the real line $\mathbb{R}$. A subset $L \subseteq X$ of
a topological space $X$ is a **Luzin set** (`Descriptive.IsLuzinSet`) if its intersection $L \cap A$
with every meager subset $A \subseteq X$ is countable.

## Main declarations

- `Descriptive.IsLuzinSet`, `Descriptive.isLuzinSet_iff`,
  `Descriptive.isLuzinSet_iff_forall_mem_residual`,
  `Descriptive.isLuzinSet_iff_forall_isNowhereDense`,
  `Descriptive.isLuzinSet_iff_forall_isClosed_isNowhereDense`,
  `Descriptive.isLuzinSet_iff_forall_isClosed_interior_eq_empty`,
  `Descriptive.isLuzinSet_iff_forall_isOpen_dense`, `Descriptive.isLuzinSet_tfae`: definition and
  equivalent characterizations of Luzin sets.
- `Descriptive.IsLuzinSet.mono`, `Descriptive.isLuzinSet_empty`, `Set.Countable.isLuzinSet`,
  `Descriptive.IsLuzinSet.union`, `Descriptive.IsLuzinSet.iUnion`, `Descriptive.IsLuzinSet.sdiff`,
  `Descriptive.IsLuzinSet.exists_isOpen_symmDiff_inter_countable`,
  `Descriptive.IsLuzinSet.image_of_continuous_isOpenMap`, `Homeomorph.isLuzinSet_image_iff`,
  `Homeomorph.isLuzinSet_preimage_iff`: $\sigma$-ideal closure, Kuratowski Baire-property
  decomposition, and topological invariance.
- `Descriptive.IsLuzinSet.exists_subset_iUnion_ball`,
  `Descriptive.IsLuzinSet.exists_isBounded_diam_lt_cover`,
  `Descriptive.IsLuzinSet.countable_of_baireMeasurableSet`,
  `Descriptive.IsLuzinSet.not_baireMeasurableSet_of_not_countable`: Sierpiński–Rothberger strong
  measure zero ball-covering property and Kuratowski's theorem that uncountable Luzin sets in
  Polish spaces without isolated points lack the property of Baire.
- `Descriptive.affineHomeomorphReal`, `Descriptive.isLuzinSet_image_add_left_iff`,
  `Descriptive.isLuzinSet_image_add_right_iff`, `Descriptive.isLuzinSet_image_affine_real_iff`,
  `Descriptive.isLuzinSet_preimage_affine_real_iff`: group translation and real affine
  homeomorphism invariance.
- `Descriptive.IsLuzinSet.not_subset_of_perfect_nonempty_isMeagre`,
  `Descriptive.isNowhereDense_cantorSet`, `Descriptive.not_isLuzinSet_cantorSet`,
  `Descriptive.IsLuzinSet.interior_eq_empty_real`, `Descriptive.isLuzinSet_range_ratCast_real`:
  perfect meager obstructions, middle-thirds Cantor set obstruction, empty interior on $\mathbb{R}$,
  and `[Nontrivial]` witnesses.
-/

@[expose] public section

namespace Descriptive

section CharacterizationsAndClosure

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset $L$ of a topological space $X$ is a **Luzin set** if its intersection $L \cap A$ with
every meager subset $A \subseteq X$ is countable. -/
def IsLuzinSet (L : Set X) : Prop :=
  ∀ A : Set X, IsMeagre A → (L ∩ A).Countable

/-- Definitional equality unfolding `IsLuzinSet`. -/
lemma isLuzinSet_def (L : Set X) :
    IsLuzinSet L = (∀ A : Set X, IsMeagre A → (L ∩ A).Countable) := rfl

/-- Defining equivalence for `IsLuzinSet`. -/
@[simp, grind =] theorem isLuzinSet_iff {L : Set X} :
    IsLuzinSet L ↔ ∀ A : Set X, IsMeagre A → (L ∩ A).Countable := Iff.rfl

/-- Every meager subset $A \subseteq X$ has countable intersection $L \cap A$ with a Luzin set
$L \subseteq X$. -/
lemma IsLuzinSet.inter_countable {L A : Set X} (hL : IsLuzinSet L) (hA : IsMeagre A) :
    (L ∩ A).Countable := hL A hA

/-- Every nowhere-dense subset $A \subseteq X$ has countable intersection $L \cap A$ with a Luzin
set $L \subseteq X$. -/
lemma IsLuzinSet.inter_countable_of_isNowhereDense {L A : Set X} (hL : IsLuzinSet L)
    (hA : IsNowhereDense A) : (L ∩ A).Countable :=
  hL.inter_countable hA.isMeagre

/-- A subset $L \subseteq X$ is a Luzin set if and only if $L \setminus R$ is countable for every
residual subset $R \in \mathrm{residual}(X)$. -/
theorem isLuzinSet_iff_forall_mem_residual {L : Set X} :
    IsLuzinSet L ↔ ∀ R ∈ residual X, (L \ R).Countable := by
  refine ⟨fun hL R hR ↦ ?_, fun h A hA ↦ ?_⟩
  · have hRc : IsMeagre Rᶜ := by rwa [IsMeagre, compl_compl]
    exact hL.inter_countable hRc
  · simpa only [sdiff_eq, compl_compl] using h Aᶜ hA

/-- Characterization of Luzin sets via nowhere-dense subsets. -/
theorem isLuzinSet_iff_forall_isNowhereDense {L : Set X} :
    IsLuzinSet L ↔ ∀ A : Set X, IsNowhereDense A → (L ∩ A).Countable := by
  refine ⟨fun hL _ hA ↦ hL.inter_countable_of_isNowhereDense hA, fun h A hA ↦ ?_⟩
  obtain ⟨S, hS_nd, hS_cnt, hA_sub⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hA
  have hcov : L ∩ A ⊆ ⋃ t ∈ S, L ∩ t := by
    intro x ⟨hxL, hxA⟩
    obtain ⟨t, htS, hxt⟩ := mem_sUnion.mp (hA_sub hxA)
    exact mem_biUnion htS ⟨hxL, hxt⟩
  exact (hS_cnt.biUnion fun t htS ↦ h t (hS_nd t htS)).mono hcov

/-- Characterization of Luzin sets via closed nowhere-dense subsets. -/
theorem isLuzinSet_iff_forall_isClosed_isNowhereDense {L : Set X} :
    IsLuzinSet L ↔ ∀ F : Set X, IsClosed F → IsNowhereDense F → (L ∩ F).Countable := by
  rw [isLuzinSet_iff_forall_isNowhereDense]
  refine ⟨fun h F _ hFnd ↦ h F hFnd, fun h A hAnd ↦ ?_⟩
  exact (h (closure A) isClosed_closure hAnd.closure).mono
    (inter_subset_inter_right L subset_closure)

/-- Characterization of Luzin sets via closed sets with empty interior. -/
theorem isLuzinSet_iff_forall_isClosed_interior_eq_empty {L : Set X} :
    IsLuzinSet L ↔ ∀ F : Set X, IsClosed F → interior F = ∅ → (L ∩ F).Countable := by
  rw [isLuzinSet_iff_forall_isClosed_isNowhereDense]
  exact forall₂_congr fun F hF ↦ by rw [hF.isNowhereDense_iff]

/-- Characterization of Luzin sets via dense open subsets. -/
theorem isLuzinSet_iff_forall_isOpen_dense {L : Set X} :
    IsLuzinSet L ↔ ∀ U : Set X, IsOpen U → Dense U → (L \ U).Countable := by
  rw [isLuzinSet_iff_forall_isClosed_isNowhereDense]
  refine ⟨fun h U hUo hUd ↦ ?_, fun h F hFc hFnd ↦ ?_⟩
  · have hUc : IsClosed Uᶜ ∧ IsNowhereDense Uᶜ :=
      isClosed_isNowhereDense_iff_compl.mpr (by simpa only [compl_compl] using ⟨hUo, hUd⟩)
    exact h Uᶜ hUc.1 hUc.2
  · obtain ⟨hFo, hFd⟩ := isClosed_isNowhereDense_iff_compl.mp ⟨hFc, hFnd⟩
    simpa only [sdiff_eq, compl_compl] using h Fᶜ hFo hFd

/-- Equivalence of the five standard characterizations of a Luzin subset $L \subseteq X$. -/
theorem isLuzinSet_tfae {L : Set X} :
    [IsLuzinSet L,
      ∀ R ∈ residual X, (L \ R).Countable,
      ∀ A : Set X, IsNowhereDense A → (L ∩ A).Countable,
      ∀ F : Set X, IsClosed F → interior F = ∅ → (L ∩ F).Countable,
      ∀ U : Set X, IsOpen U → Dense U → (L \ U).Countable].TFAE := by
  tfae_have 1 ↔ 2 := isLuzinSet_iff_forall_mem_residual
  tfae_have 1 ↔ 3 := isLuzinSet_iff_forall_isNowhereDense
  tfae_have 1 ↔ 4 := isLuzinSet_iff_forall_isClosed_interior_eq_empty
  tfae_have 1 ↔ 5 := isLuzinSet_iff_forall_isOpen_dense
  tfae_finish

/-- Every meager subset $A$ contained in a Luzin set $L \subseteq X$ is countable. -/
theorem IsLuzinSet.countable_of_isMeagre_of_subset {L A : Set X} (hL : IsLuzinSet L)
    (hA : IsMeagre A) (hsub : A ⊆ L) : A.Countable := by
  have heq : L ∩ A = A := inter_eq_self_of_subset_right hsub
  exact heq ▸ hL.inter_countable hA

/-- Every nowhere-dense subset $A$ contained in a Luzin set $L \subseteq X$ is countable. -/
theorem IsLuzinSet.countable_of_isNowhereDense_of_subset {L A : Set X} (hL : IsLuzinSet L)
    (hA : IsNowhereDense A) (hsub : A ⊆ L) : A.Countable :=
  hL.countable_of_isMeagre_of_subset hA.isMeagre hsub

/-- Any uncountable Luzin subset $L \subseteq X$ is non-meager in $X$. -/
theorem IsLuzinSet.not_isMeagre_of_not_countable {L : Set X} (hL : IsLuzinSet L)
    (hnc : ¬ L.Countable) : ¬ IsMeagre L :=
  fun hLm ↦ hnc (hL.countable_of_isMeagre_of_subset hLm Subset.rfl)

/-- Every subset of a Luzin set is a Luzin set. -/
@[gcongr] theorem IsLuzinSet.mono {L₁ L₂ : Set X} (hsub : L₁ ⊆ L₂) (hL₂ : IsLuzinSet L₂) :
    IsLuzinSet L₁ :=
  fun A hA ↦ (hL₂.inter_countable hA).mono (inter_subset_inter_left A hsub)

/-- Every countable subset $L \subseteq X$ is a Luzin set in $X$. -/
theorem _root_.Set.Countable.isLuzinSet {L : Set X} (hL : L.Countable) : IsLuzinSet L :=
  fun _ _ ↦ hL.mono inter_subset_left

/-- The empty subset of any topological space $X$ is a Luzin set. -/
@[grind .] theorem isLuzinSet_empty : IsLuzinSet (∅ : Set X) :=
  countable_empty.isLuzinSet

/-- The union of two Luzin subsets of $X$ is a Luzin subset of $X$. -/
theorem IsLuzinSet.union {L₁ L₂ : Set X} (h₁ : IsLuzinSet L₁) (h₂ : IsLuzinSet L₂) :
    IsLuzinSet (L₁ ∪ L₂) := by
  intro A hA
  rw [union_inter_distrib_right]
  exact (h₁.inter_countable hA).union (h₂.inter_countable hA)

/-- A countable indexed union of Luzin subsets of $X$ is a Luzin subset of $X$. -/
theorem IsLuzinSet.iUnion {ι : Sort*} [Countable ι] {f : ι → Set X}
    (hf : ∀ i, IsLuzinSet (f i)) : IsLuzinSet (⋃ i, f i) := by
  intro A hA
  rw [iUnion_inter]
  exact countable_iUnion fun i ↦ (hf i).inter_countable hA

/-- Removing an arbitrary subset $S$ from a Luzin set $L$ yields a Luzin set $L \setminus S$. -/
theorem IsLuzinSet.sdiff {L : Set X} (hL : IsLuzinSet L) (S : Set X) : IsLuzinSet (L \ S) :=
  hL.mono sdiff_subset

/-- If $L_1 \subseteq X$ is a Luzin set and $L_2 \setminus L_1$ is countable, then $L_2$ is a
Luzin set. -/
theorem IsLuzinSet.of_diff_countable {L₁ L₂ : Set X} (hL₁ : IsLuzinSet L₁)
    (hcnt : (L₂ \ L₁).Countable) : IsLuzinSet L₂ := by
  refine (hL₁.union hcnt.isLuzinSet).mono fun x hx ↦ ?_
  by_cases hx₁ : x ∈ L₁
  · exact Or.inl hx₁
  · exact Or.inr ⟨hx, hx₁⟩

/-- The Luzin property is invariant under countable symmetric difference. -/
theorem isLuzinSet_congr_symmDiff_countable {L₁ L₂ : Set X}
    (hcnt : (symmDiff L₁ L₂).Countable) : IsLuzinSet L₁ ↔ IsLuzinSet L₂ :=
  ⟨fun h ↦ h.of_diff_countable (hcnt.mono fun _ hx ↦ mem_symmDiff.mpr (Or.inr hx)),
    fun h ↦ h.of_diff_countable (hcnt.mono fun _ hx ↦ mem_symmDiff.mpr (Or.inl hx))⟩

/-- Kuratowski Baire-property decomposition on a Luzin set: for any Luzin subset $L \subseteq X$
and any Baire-measurable subset $B \subseteq X$, there exists an open subset $U \subseteq X$ such
that $(L \cap B) \triangle (L \cap U)$ is countable. -/
theorem IsLuzinSet.exists_isOpen_symmDiff_inter_countable {L B : Set X} (hL : IsLuzinSet L)
    (hB : BaireMeasurableSet B) :
    ∃ U : Set X, IsOpen U ∧ (symmDiff (L ∩ B) (L ∩ U)).Countable := by
  obtain ⟨U, hUo, hBU⟩ := hB.residualEq_isOpen
  have hm : IsMeagre (symmDiff B U) := by
    rw [Filter.eventuallyEqSet_iff] at hBU
    refine Filter.mem_of_superset hBU fun x hx ↦ ?_
    simp only [mem_ofPred_eq] at hx
    simp only [mem_compl_iff, mem_symmDiff]
    tauto
  refine ⟨U, hUo, (hL.inter_countable hm).mono fun x hx ↦ ?_⟩
  rcases mem_symmDiff.mp hx with ⟨⟨hxL, hxB⟩, hxLU⟩ | ⟨⟨hxL, hxU⟩, hxLB⟩
  · exact ⟨hxL, mem_symmDiff.mpr (Or.inl ⟨hxB, fun hxU ↦ hxLU ⟨hxL, hxU⟩⟩)⟩
  · exact ⟨hxL, mem_symmDiff.mpr (Or.inr ⟨hxU, fun hxB ↦ hxLB ⟨hxL, hxB⟩⟩)⟩

/-- Forward invariance of Luzin sets under continuous open maps. -/
theorem IsLuzinSet.image_of_continuous_isOpenMap {f : X → Y} (hf : Continuous f)
    (ho : IsOpenMap f) {L : Set X} (hL : IsLuzinSet L) : IsLuzinSet (f '' L) := by
  intro A hA
  have hpre : (L ∩ f ⁻¹' A).Countable := hL.inter_countable (hA.preimage_of_isOpenMap hf ho)
  refine (hpre.image f).mono ?_
  rintro y ⟨⟨x, hxL, rfl⟩, hfxA⟩
  exact ⟨x, ⟨hxL, hfxA⟩, rfl⟩

/-- Preimage invariance of Luzin sets along topological embeddings. -/
theorem _root_.Topology.IsEmbedding.isLuzinSet_preimage {f : X → Y} (hf : Topology.IsEmbedding f)
    {M : Set Y} (hM : IsLuzinSet M) : IsLuzinSet (f ⁻¹' M) := by
  intro A hA
  have himg : (M ∩ f '' A).Countable := hM.inter_countable (hf.isInducing.isMeagre_image hA)
  have hmaps : MapsTo f (f ⁻¹' M ∩ A) (M ∩ f '' A) :=
    fun x ⟨hxM, hxA⟩ ↦ ⟨hxM, x, hxA, rfl⟩
  exact hmaps.countable_of_injOn hf.injective.injOn himg

/-- Descending the Luzin property from the image of a topological embedding. -/
theorem _root_.Topology.IsEmbedding.isLuzinSet_of_image {f : X → Y} (hf : Topology.IsEmbedding f)
    {L : Set X} (hL : IsLuzinSet (f '' L)) : IsLuzinSet L := by
  have hpre := hf.isLuzinSet_preimage hL
  rwa [preimage_image_eq L hf.injective] at hpre

/-- Homeomorphism invariance of Luzin sets (image form). -/
@[grind =] theorem _root_.Homeomorph.isLuzinSet_image_iff (e : X ≃ₜ Y) {L : Set X} :
    IsLuzinSet (e '' L) ↔ IsLuzinSet L :=
  ⟨e.isEmbedding.isLuzinSet_of_image,
    IsLuzinSet.image_of_continuous_isOpenMap e.continuous e.isOpenMap⟩

/-- Homeomorphism invariance of Luzin sets (preimage form). -/
@[grind =] theorem _root_.Homeomorph.isLuzinSet_preimage_iff (e : X ≃ₜ Y) {M : Set Y} :
    IsLuzinSet (e ⁻¹' M) ↔ IsLuzinSet M := by
  rw [← e.image_symm, e.symm.isLuzinSet_image_iff]

end CharacterizationsAndClosure

section BaireRothbergerAndPolishProperties

open Filter MeasureTheory Set TopologicalSpace
open scoped Cardinal Topology

/-- In a $T_1$ space $X$, any point $x \in X$ whose singleton $\{x\}$ is not open forms a
nowhere-dense singleton $\{x\}$. -/
theorem isNowhereDense_singleton_of_not_isOpen {X : Type*} [TopologicalSpace X] [T1Space X]
    {x : X} (hx : ¬ IsOpen ({x} : Set X)) : IsNowhereDense ({x} : Set X) := by
  rw [isClosed_singleton.isNowhereDense_iff, eq_empty_iff_forall_notMem]
  intro y hy
  have hyx : y = x := mem_singleton_iff.mp (interior_subset hy)
  have hsub : ({x} : Set X) ⊆ interior ({x} : Set X) :=
    singleton_subset_iff.mpr (hyx ▸ hy)
  exact hx (interior_eq_iff_isOpen.mp (Subset.antisymm interior_subset hsub))

/-- In a $T_1$ space $X$ without open singletons, every countable subset $C \subseteq X$ is meager
in $X$. -/
theorem isMeagre_of_countable_of_forall_not_isOpen_singleton {X : Type*} [TopologicalSpace X]
    [T1Space X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X)) {C : Set X} (hC : C.Countable) :
    IsMeagre C := by
  rw [← biUnion_of_singleton C]
  exact isMeagre_biUnion hC fun x _ ↦ (isNowhereDense_singleton_of_not_isOpen (hno x)).isMeagre

/-- In a $T_1$ space $X$ without open singletons, a subset $A$ of a Luzin set $L \subseteq X$ is
meager in $X$ if and only if $A$ is countable. -/
theorem IsLuzinSet.isMeagre_iff_countable_of_subset {X : Type*} [TopologicalSpace X] [T1Space X]
    (hno : ∀ x : X, ¬ IsOpen ({x} : Set X)) {L A : Set X} (hL : IsLuzinSet L) (hsub : A ⊆ L) :
    IsMeagre A ↔ A.Countable :=
  ⟨fun hA ↦ hL.countable_of_isMeagre_of_subset hA hsub,
    fun hA ↦ isMeagre_of_countable_of_forall_not_isOpen_singleton hno hA⟩

/-- In a $T_1$ Baire space $X$ without open singletons, every nonempty open subset $U \subseteq X$
is uncountable. -/
theorem not_countable_of_isOpen_nonempty {X : Type*} [TopologicalSpace X] [T1Space X]
    [BaireSpace X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X)) {U : Set X} (hUo : IsOpen U)
    (hne : U.Nonempty) : ¬ U.Countable :=
  fun hcnt ↦ not_isMeagre_of_isOpen hUo hne
    (isMeagre_of_countable_of_forall_not_isOpen_singleton hno hcnt)

/-- **Sierpiński–Rothberger theorem** (open-ball form): in any nonempty separable pseudometric
space $X$, every Luzin subset $L \subseteq X$ can be covered by open balls of any prescribed
positive radii $\varepsilon : \mathbb{N} \to (0, \infty)$. -/
theorem IsLuzinSet.exists_subset_iUnion_ball {X : Type*} [PseudoMetricSpace X] [SeparableSpace X]
    [Nonempty X] {L : Set X} (hL : IsLuzinSet L) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) :
    ∃ c : ℕ → X, L ⊆ ⋃ n : ℕ, Metric.ball (c n) (ε n) := by
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq X
  let U : Set X := ⋃ k : ℕ, Metric.ball (d k) (ε (2 * k))
  have hUo : IsOpen U := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hUd : Dense U := fun x ↦ closure_mono
    (range_subset_iff.mpr fun k ↦ mem_iUnion.mpr ⟨k, Metric.mem_ball_self (hε (2 * k))⟩)
    (hd_dense x)
  have hcnt : (L \ U).Countable := (isLuzinSet_iff_forall_isOpen_dense.mp hL) U hUo hUd
  rcases (L \ U).eq_empty_or_nonempty with hempty | hne
  · refine ⟨fun n ↦ if n % 2 = 0 then d (n / 2) else d 0, fun x hxL ↦ ?_⟩
    have hxU : x ∈ U := by
      by_contra hxnot
      have hx_mem : x ∈ L \ U := ⟨hxL, hxnot⟩
      rw [hempty] at hx_mem
      exact hx_mem
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hxU
    refine mem_iUnion.mpr ⟨2 * k, ?_⟩
    simpa using hxk
  · obtain ⟨g, hg_eq⟩ := hcnt.exists_eq_range hne
    refine ⟨fun n ↦ if n % 2 = 0 then d (n / 2) else g (n / 2), fun x hxL ↦ ?_⟩
    by_cases hxU : x ∈ U
    · obtain ⟨k, hxk⟩ := mem_iUnion.mp hxU
      refine mem_iUnion.mpr ⟨2 * k, ?_⟩
      simpa using hxk
    · have hx_rg : x ∈ range g := hg_eq ▸ ⟨hxL, hxU⟩
      obtain ⟨k, rfl⟩ := hx_rg
      refine mem_iUnion.mpr ⟨2 * k + 1, ?_⟩
      simpa [Nat.add_mod, Nat.mul_add_div] using Metric.mem_ball_self (x := g k) (hε (2 * k + 1))

/-- **Sierpiński–Rothberger theorem** (strong measure zero form): in any separable pseudometric
space $X$, every Luzin subset $L \subseteq X$ has Borel strong measure zero. -/
theorem IsLuzinSet.exists_isBounded_diam_lt_cover {X : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] {L : Set X} (hL : IsLuzinSet L) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) :
    ∃ U : ℕ → Set X,
      (∀ n, Bornology.IsBounded (U n) ∧ Metric.diam (U n) < ε n) ∧ L ⊆ ⋃ n : ℕ, U n := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ ↦ ∅, fun n ↦ ⟨Bornology.isBounded_empty, by simp [hε n]⟩,
      by simp [eq_empty_of_isEmpty L]⟩
  · have hε3 : ∀ n, 0 < ε n / 3 := fun n ↦ div_pos (hε n) (by norm_num)
    obtain ⟨c, hc⟩ := hL.exists_subset_iUnion_ball hε3
    refine ⟨fun n ↦ Metric.ball (c n) (ε n / 3), fun n ↦ ⟨Metric.isBounded_ball, ?_⟩, hc⟩
    calc Metric.diam (Metric.ball (c n) (ε n / 3))
        ≤ 2 * (ε n / 3) := Metric.diam_ball (hε3 n).le
      _ < ε n := by linarith [hε n]

/-- **Kuratowski's theorem**: in any Polish space $X$ without isolated points, every Luzin subset
$L \subseteq X$ having the property of Baire (`BaireMeasurableSet L`) is countable. -/
theorem IsLuzinSet.countable_of_baireMeasurableSet {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [PerfectSpace X] {L : Set X} (hL : IsLuzinSet L) (hBm : BaireMeasurableSet L) :
    L.Countable := by
  obtain ⟨U, hUo, hLU⟩ := hBm.residualEq_isOpen
  have hR₀ : {x : X | x ∈ L ↔ x ∈ U} ∈ residual X := Filter.eventuallyEqSet_iff.mp hLU
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · have hLm : IsMeagre L := Filter.mem_of_superset hR₀ fun x hx ↦ by simpa using hx
    exact hL.countable_of_isMeagre_of_subset hLm Subset.rfl
  · exfalso
    have hno : ∀ x : X, ¬ IsOpen ({x} : Set X) := fun x hopen ↦ by
      have hacc : AccPt x (𝓟 univ) := PerfectSpace.univ_preperfect x (mem_univ x)
      rw [accPt_iff_nhds] at hacc
      obtain ⟨z, ⟨hzx, _⟩, hne⟩ := hacc {x} (hopen.mem_nhds (mem_singleton x))
      exact hne (mem_singleton_iff.mp hzx)
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
    have hD_meagre : IsMeagre D :=
      isMeagre_of_countable_of_forall_not_isOpen_singleton hno hD_cnt
    have hR : {x : X | x ∈ L ↔ x ∈ U} ∩ Dᶜ ∈ residual X := Filter.inter_mem hR₀ hD_meagre
    obtain ⟨G, hGR, hG_gδ, hG_dense⟩ := mem_residual.mp hR
    let S : Set X := U ∩ G
    have : PolishSpace S := (hUo.isGδ.inter hG_gδ).polishSpace
    have hS_ana : AnalyticSet S := by
      rw [← Subtype.range_val (s := S), ← image_univ]
      exact isClosed_univ.analyticSet.image_of_continuous continuous_subtypeVal
    have hS_unc : ¬ S.Countable := by
      intro hcnt
      have hGc_meagre : IsMeagre Gᶜ := by
        rw [IsMeagre, compl_compl]
        exact residual_of_dense_Gδ hG_gδ hG_dense
      have hU_sub : U ⊆ S ∪ Gᶜ := fun x hx ↦ by
        by_cases hxG : x ∈ G
        · exact Or.inl ⟨hx, hxG⟩
        · exact Or.inr hxG
      exact not_isMeagre_of_isOpen hUo hUne
        (((isMeagre_of_countable_of_forall_not_isOpen_singleton hno hcnt).union hGc_meagre).mono
          hU_sub)
    obtain ⟨f, hfS, hf_cont, hf_inj⟩ := hS_ana.exists_nat_bool_injection_of_not_countable hS_unc
    let K : Set X := range f
    have hK_closed : IsClosed K := (isCompact_range hf_cont).isClosed
    have hKL : K ⊆ L := fun x hx ↦ by
      obtain ⟨hxU, hxG⟩ := hfS hx
      exact (hGR hxG).1.mpr hxU
    have hKDc : K ⊆ Dᶜ := fun x hx ↦ (hGR (hfS hx).2).2
    have hK_int : interior K = ∅ := by
      rw [← subset_empty_iff]
      calc interior K
          ⊆ interior Dᶜ := interior_mono hKDc
        _ = (closure D)ᶜ := interior_compl
        _ = ∅ := by rw [hD_dense.closure_eq, compl_univ]
    have hK_cnt : K.Countable :=
      hL.countable_of_isNowhereDense_of_subset (hK_closed.isNowhereDense_iff.mpr hK_int) hKL
    have huniv_cnt : (univ : Set (ℕ → Bool)).Countable :=
      (mapsTo_image f univ).countable_of_injOn hf_inj.injOn (by simpa [K] using hK_cnt)
    have hle : #(ℕ → Bool) ≤ ℵ₀ := by simpa using huniv_cnt.le_aleph0
    simp only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_uzero,
      Cardinal.two_power_aleph0] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

/-- In any Polish space $X$ without isolated points, no uncountable Luzin subset $L \subseteq X$
has the property of Baire (`BaireMeasurableSet`). -/
theorem IsLuzinSet.not_baireMeasurableSet_of_not_countable {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [PerfectSpace X] {L : Set X} (hL : IsLuzinSet L) (hnc : ¬ L.Countable) :
    ¬ BaireMeasurableSet L :=
  fun hBm ↦ hnc (hL.countable_of_baireMeasurableSet hBm)

end BaireRothbergerAndPolishProperties

section TranslationAndAffineInvariance

/-- Left-translation image invariance of Luzin sets in a topological additive group with
separately continuous addition. -/
theorem isLuzinSet_image_add_left_iff {G : Type*} [TopologicalSpace G] [AddGroup G]
    [SeparatelyContinuousAdd G] (c : G) {L : Set G} :
    IsLuzinSet ((fun x ↦ c + x) '' L) ↔ IsLuzinSet L :=
  (Homeomorph.addLeft c).isLuzinSet_image_iff

/-- Right-translation image invariance of Luzin sets in a topological additive group with
separately continuous addition. -/
theorem isLuzinSet_image_add_right_iff {G : Type*} [TopologicalSpace G] [AddGroup G]
    [SeparatelyContinuousAdd G] (c : G) {L : Set G} :
    IsLuzinSet ((fun x ↦ x + c) '' L) ↔ IsLuzinSet L :=
  (Homeomorph.addRight c).isLuzinSet_image_iff

/-- The canonical affine homeomorphism $x \mapsto a x + b$ of the real line $\mathbb{R}$ for
$a \neq 0$ and $b \in \mathbb{R}$. -/
noncomputable def affineHomeomorphReal {a : ℝ} (ha : a ≠ 0) (b : ℝ) : ℝ ≃ₜ ℝ :=
  (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)

/-- Definitional equality unfolding `affineHomeomorphReal`. -/
lemma affineHomeomorphReal_def {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    affineHomeomorphReal ha b = (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b) := rfl

/-- Evaluation formula for `affineHomeomorphReal`. -/
@[simp, grind =] theorem affineHomeomorphReal_apply {a : ℝ} (ha : a ≠ 0) (b x : ℝ) :
    affineHomeomorphReal ha b x = a * x + b := rfl

/-- Evaluation formula for the inverse of `affineHomeomorphReal`. -/
@[simp, grind =] theorem affineHomeomorphReal_symm_apply {a : ℝ} (ha : a ≠ 0) (b y : ℝ) :
    (affineHomeomorphReal ha b).symm y = a⁻¹ * (y - b) := by
  rw [← (affineHomeomorphReal ha b).injective.eq_iff,
    (affineHomeomorphReal ha b).apply_symm_apply, affineHomeomorphReal_apply, ← mul_assoc,
    mul_inv_cancel₀ ha, one_mul, sub_add_cancel]

/-- Affine image invariance of Luzin subsets of $\mathbb{R}$. -/
theorem isLuzinSet_image_affine_real_iff {a : ℝ} (ha : a ≠ 0) (b : ℝ) {L : Set ℝ} :
    IsLuzinSet ((fun x : ℝ ↦ a * x + b) '' L) ↔ IsLuzinSet L :=
  (affineHomeomorphReal ha b).isLuzinSet_image_iff

/-- Affine preimage invariance of Luzin subsets of $\mathbb{R}$. -/
theorem isLuzinSet_preimage_affine_real_iff {a : ℝ} (ha : a ≠ 0) (b : ℝ) {L : Set ℝ} :
    IsLuzinSet ((fun x : ℝ ↦ a * x + b) ⁻¹' L) ↔ IsLuzinSet L :=
  (affineHomeomorphReal ha b).isLuzinSet_preimage_iff

end TranslationAndAffineInvariance

section PerfectAndCantorObstructions

open Set Filter Cardinal
open scoped Cardinal

/-- Perfect meager subset obstruction in complete metric spaces. -/
theorem IsLuzinSet.not_subset_of_perfect_nonempty_isMeagre {X : Type*} [MetricSpace X]
    [CompleteSpace X] {L P : Set X} (hL : IsLuzinSet L)
    (hP : Perfect P) (hne : P.Nonempty) (hPm : IsMeagre P) : ¬ P ⊆ L :=
  fun hsub ↦ not_countable_of_perfect_nonempty hP hne (hL.countable_of_isMeagre_of_subset hPm hsub)

/-- Perfect nowhere-dense subset obstruction in complete metric spaces. -/
theorem IsLuzinSet.not_subset_of_perfect_nonempty_isNowhereDense {X : Type*} [MetricSpace X]
    [CompleteSpace X] {L P : Set X} (hL : IsLuzinSet L)
    (hP : Perfect P) (hne : P.Nonempty) (hPnd : IsNowhereDense P) : ¬ P ⊆ L :=
  hL.not_subset_of_perfect_nonempty_isMeagre hP hne hPnd.isMeagre

private lemma not_mem_preCantorSet_succ_of_mem_Ioo (n : ℕ) {y : ℝ} (h1 : 1 / 3 < y)
    (h2 : y < 2 / 3) : y ∉ preCantorSet (n + 1) := by
  rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
  · linarith [(preCantorSet_subset_unitInterval hw).2]
  · linarith [(preCantorSet_subset_unitInterval hw).1]

private lemma exists_mem_Icc_not_mem_preCantorSet_succ (n : ℕ) (a : ℝ) :
    ∃ y ∈ Icc a (a + (1 / 3 : ℝ) ^ n), y ∉ preCantorSet (n + 1) := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero]
    by_cases ha : a ≤ 1 / 2
    · by_cases ha' : -1 / 2 ≤ a
      · exact ⟨1 / 2, ⟨by linarith, by linarith⟩,
          not_mem_preCantorSet_succ_of_mem_Ioo 0 (by norm_num) (by norm_num)⟩
      · refine ⟨a, ⟨le_rfl, by linarith⟩, fun h ↦ ?_⟩
        linarith [(preCantorSet_subset_unitInterval h).1]
    · refine ⟨a + 1, ⟨by linarith, le_rfl⟩, fun h ↦ ?_⟩
      linarith [(preCantorSet_subset_unitInterval h).2]
  | succ n ih =>
    have hpow_le : (1 / 3 : ℝ) ^ (n + 1) ≤ 1 / 3 := by
      simpa using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 3) (by norm_num)
        (Nat.succ_pos n)
    have hpow_pos : (0 : ℝ) < (1 / 3 : ℝ) ^ (n + 1) := by positivity
    by_cases ha1 : a ≤ 1 / 3
    · by_cases ha2 : 1 / 3 < a + (1 / 3 : ℝ) ^ (n + 1)
      · refine ⟨(1 / 3 + (a + (1 / 3 : ℝ) ^ (n + 1))) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        exact not_mem_preCantorSet_succ_of_mem_Ioo (n + 1) (by linarith) (by linarith)
      · obtain ⟨z, hzIcc, hznot⟩ := ih (3 * a)
        refine ⟨z / 3, ⟨by linarith [hzIcc.1], ?_⟩, ?_⟩
        · have hstep : (1 / 3 : ℝ) ^ (n + 1) = (1 / 3 : ℝ) ^ n / 3 := by ring
          linarith [hzIcc.2]
        · rintro (⟨w, hw, hweq⟩ | ⟨w, hw, hweq⟩)
          · have hwez : w = z := by linarith
            exact hznot (hwez ▸ hw)
          · have hw0 := (preCantorSet_subset_unitInterval hw).1
            have hstep : (1 / 3 : ℝ) ^ (n + 1) = (1 / 3 : ℝ) ^ n / 3 := by ring
            linarith [hzIcc.2]
    · by_cases ha3 : a < 2 / 3
      · exact ⟨a, ⟨le_rfl, by linarith⟩,
          not_mem_preCantorSet_succ_of_mem_Ioo (n + 1) (by linarith) ha3⟩
      · obtain ⟨z, hzIcc, hznot⟩ := ih (3 * a - 2)
        refine ⟨(2 + z) / 3, ⟨by linarith [hzIcc.1], ?_⟩, ?_⟩
        · have hstep : (1 / 3 : ℝ) ^ (n + 1) = (1 / 3 : ℝ) ^ n / 3 := by ring
          linarith [hzIcc.2]
        · rintro (⟨w, hw, hweq⟩ | ⟨w, hw, hweq⟩)
          · have hw1 := (preCantorSet_subset_unitInterval hw).2
            linarith [hzIcc.1]
          · have hwez : w = z := by linarith
            exact hznot (hwez ▸ hw)

private lemma interior_cantorSet_eq_empty : interior cantorSet = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have htend : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  obtain ⟨y, hyIcc, hynot⟩ := exists_mem_Icc_not_mem_preCantorSet_succ n x
  have hyball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hn' : (1 / 3 : ℝ) ^ n < ε := hn
    constructor <;> linarith [hyIcc.1, hyIcc.2]
  exact hynot (mem_iInter.mp (hball hyball) (n + 1))

private lemma injective_ofDigits_bool :
    Function.Injective (fun f : ℕ → Bool ↦ Real.ofDigits (fun i ↦ cond (f i) (2 : Fin 3) 0)) := by
  intro f g hfg
  have hne : ∀ (b : ℕ → Bool) (n : ℕ), (cond (b n) (2 : Fin 3) 0) ≠ 1 := by
    intro b n
    cases b n <;> decide
  have heq := ofDigits_zero_two_sequence_unique (hne f) (hne g) hfg
  funext n
  have hn := congrFun heq n
  cases hf : f n <;> cases hg : g n
  · rfl
  · rw [hf, hg] at hn
    exact absurd hn (by decide)
  · rw [hf, hg] at hn
    exact absurd hn (by decide)
  · rfl

/-- The middle-thirds Cantor set `cantorSet` has cardinality equal to the continuum
$\mathfrak{c}$. -/
theorem card_cantorSet : #cantorSet = 𝔠 := by
  apply le_antisymm
  · exact TauCeti.mk_le_continuum_of_secondCountableTopology cantorSet
  · let g : (ℕ → Bool) → cantorSet :=
      fun f ↦ ⟨Real.ofDigits (fun i ↦ cond (f i) (2 : Fin 3) 0),
        ofDigits_bool_to_fin_three_mem_cantorSet f⟩
    have hg : Function.Injective g :=
      fun _ _ h ↦ injective_ofDigits_bool (congrArg Subtype.val h)
    simpa only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_uzero,
      Cardinal.two_power_aleph0] using Cardinal.mk_le_of_injective hg

/-- The middle-thirds Cantor set `cantorSet` is nowhere dense in $\mathbb{R}$. -/
theorem isNowhereDense_cantorSet : IsNowhereDense cantorSet :=
  isClosed_cantorSet.isNowhereDense_iff.mpr interior_cantorSet_eq_empty

/-- The middle-thirds Cantor set `cantorSet` is meager in $\mathbb{R}$. -/
theorem isMeagre_cantorSet : IsMeagre cantorSet :=
  isNowhereDense_cantorSet.isMeagre

/-- The middle-thirds Cantor set `cantorSet` is uncountable. -/
theorem not_countable_cantorSet : ¬ cantorSet.Countable := by
  intro hcnt
  have hle : #cantorSet ≤ ℵ₀ := hcnt.le_aleph0
  rw [card_cantorSet] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

/-- The middle-thirds Cantor set `cantorSet` is not a Luzin set in $\mathbb{R}$. -/
theorem not_isLuzinSet_cantorSet : ¬ IsLuzinSet cantorSet :=
  fun hL ↦ hL.not_isMeagre_of_not_countable not_countable_cantorSet isMeagre_cantorSet

/-- The closed unit interval $[0, 1] \subseteq \mathbb{R}$ is not a Luzin set in $\mathbb{R}$. -/
theorem not_isLuzinSet_Icc_zero_one : ¬ IsLuzinSet (Icc (0 : ℝ) 1) :=
  fun hL ↦ not_isLuzinSet_cantorSet (hL.mono cantorSet_subset_unitInterval)

/-- No nondegenerate closed interval $[a, b] \subseteq \mathbb{R}$ ($a < b$) is a Luzin set in
$\mathbb{R}$. -/
theorem not_isLuzinSet_Icc_of_lt {a b : ℝ} (hab : a < b) : ¬ IsLuzinSet (Icc a b) := by
  intro hL
  have hsub : (fun x : ℝ ↦ (b - a) * x + a) '' Icc (0 : ℝ) 1 ⊆ Icc a b := by
    rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
    exact ⟨by nlinarith, by nlinarith⟩
  have himg : IsLuzinSet ((fun x : ℝ ↦ (b - a) * x + a) '' Icc (0 : ℝ) 1) := hL.mono hsub
  exact not_isLuzinSet_Icc_zero_one
    ((isLuzinSet_image_affine_real_iff (sub_ne_zero.mpr hab.ne') a).mp himg)

/-- No nonempty open interval $(a, b) \subseteq \mathbb{R}$ ($a < b$) is a Luzin set in
$\mathbb{R}$. -/
theorem not_isLuzinSet_Ioo_of_lt {a b : ℝ} (hab : a < b) : ¬ IsLuzinSet (Ioo a b) := by
  intro hL
  have hlt : (2 * a + b) / 3 < (a + 2 * b) / 3 := by linarith
  have hsub : Icc ((2 * a + b) / 3) ((a + 2 * b) / 3) ⊆ Ioo a b :=
    fun x ⟨hx1, hx2⟩ ↦ ⟨by linarith, by linarith⟩
  exact not_isLuzinSet_Icc_of_lt hlt (hL.mono hsub)

/-- Every Luzin subset $L \subseteq \mathbb{R}$ has empty interior in $\mathbb{R}$. -/
theorem IsLuzinSet.interior_eq_empty_real {L : Set ℝ} (hL : IsLuzinSet L) : interior L = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hlt : x - ε / 2 < x + ε / 2 := by linarith
  have hsub : Ioo (x - ε / 2) (x + ε / 2) ⊆ L := by
    intro y ⟨hy1, hy2⟩
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact not_isLuzinSet_Ioo_of_lt hlt (hL.mono hsub)

/-- The complement $L^\complement$ of every Luzin subset $L \subseteq \mathbb{R}$ is dense in
$\mathbb{R}$. -/
theorem IsLuzinSet.dense_compl_real {L : Set ℝ} (hL : IsLuzinSet L) : Dense Lᶜ :=
  interior_eq_empty_iff_dense_compl.mp hL.interior_eq_empty_real

/-- The full real line $\mathbb{R}$ is not a Luzin set in $\mathbb{R}$. -/
theorem not_isLuzinSet_univ_real : ¬ IsLuzinSet (univ : Set ℝ) :=
  fun hL ↦ not_isLuzinSet_cantorSet (hL.mono (subset_univ cantorSet))

/-- The countable dense subset $\mathbb{Q} \subseteq \mathbb{R}$ is a Luzin set in $\mathbb{R}$. -/
theorem isLuzinSet_range_ratCast_real : IsLuzinSet (range ((↑) : ℚ → ℝ)) :=
  (countable_range ((↑) : ℚ → ℝ)).isLuzinSet

/-- Non-vacuity witness for `IsLuzinSet` on the nontrivial topological space $\mathbb{R}$. -/
lemma exists_nontrivial_isLuzinSet :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (L : Set X), IsLuzinSet L :=
  ⟨ℝ, inferInstance, inferInstance, range ((↑) : ℚ → ℝ), isLuzinSet_range_ratCast_real⟩

/-- Non-tautology witness for `IsLuzinSet` on the nontrivial topological space $\mathbb{R}$. -/
lemma exists_nontrivial_not_isLuzinSet :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (L : Set X), ¬ IsLuzinSet L :=
  ⟨ℝ, inferInstance, inferInstance, univ, not_isLuzinSet_univ_real⟩

end PerfectAndCantorObstructions

end Descriptive
