module

public import PaperLib.Order.Filter.Character.Uniform
public import PaperLib.SetTheory.Cardinal.ContinuumInvariants
public import PaperLib.Topology.Compactness.Metacompact
public import PaperLib.Topology.Metrizable.CardinalInvariants
public import Mathlib.Topology.Defs.Sequences

import PaperLib.SetTheory.Cardinal.Characteristics
import PaperLib.Topology.SelectionPrinciples.BaireCardinals
import PaperLib.Topology.SelectionPrinciples.LuzinFamily
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Sequences

/-!
# Selective Separability, $H$-Separability, and $mH$-Separability

Definitions, hierarchy, homeomorphism invariance, and cardinal/sequential criteria for
$M$-separable (selectively separable), $H$-separable, and $mH$-separable ($wH$-separable)
topological spaces.

## Main declarations

- `Topology.IsMSeparableSpace`, `Topology.IsHSeparableSpace`, `Topology.IsMHSeparableSpace`,
  `Topology.IsWHSeparableSpace`.
- `Topology.IsHSeparableSpace.isMHSeparableSpace`,
  `Topology.IsMHSeparableSpace.isMSeparableSpace`,
  `Topology.IsHSeparableSpace.isMSeparableSpace`,
  `Topology.IsMSeparableSpace.separableSpace`.
- `Homeomorph.isMSeparableSpace_iff`, `Homeomorph.isHSeparableSpace_iff`,
  `Homeomorph.isMHSeparableSpace_iff`, `Homeomorph.isWHSeparableSpace_iff`.
- `Topology.pseudointersectionNumber_le_boundingNumber`,
  `Topology.IsHSeparableSpace.of_countable_piWeight_lt_boundingNumber`,
  `Topology.IsMHSeparableSpace.of_countable_frechetUrysohnSpace`,
  `FrechetUrysohnSpace.of_countable_topologicalWeight_lt_pseudointersectionNumber`.
- `Topology.isHSeparableSpace_nat`, `Topology.not_isMSeparableSpace_firstUncountableOrdinal`.

## References

* Alan Dow, Hayden Pecoraro, *New examples in the study of selectively separable spaces*,
  arXiv:2509.22590 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Cardinal Topology

namespace Topology

section Definitions

variable (X : Type*) [TopologicalSpace X]

/-- A topological space $X$ is *$M$-separable* (or *selectively separable*) if for every
sequence $\langle D_n \rangle_{n \in \mathbb{N}}$ of dense subsets of $X$, there exist finite
subsets $F_n \subseteq D_n$ such that $\bigcup_{n \in \mathbb{N}} F_n$ is dense in $X$. -/
@[expose]
def IsMSeparableSpace : Prop :=
  ∀ D : ℕ → Set X, (∀ n, Dense (D n)) →
    ∃ F : ℕ → Set X, (∀ n, F n ⊆ D n ∧ (F n).Finite) ∧ Dense (⋃ n, F n)

/-- A topological space $X$ is *$H$-separable* if for every sequence
$\langle D_n \rangle_{n \in \mathbb{N}}$ of dense subsets of $X$, there exist finite subsets
$F_n \subseteq D_n$ such that for every infinite set $A \subseteq \mathbb{N}$,
$\bigcup_{n \in A} F_n$ is dense in $X$. -/
@[expose]
def IsHSeparableSpace : Prop :=
  ∀ D : ℕ → Set X, (∀ n, Dense (D n)) →
    ∃ F : ℕ → Set X, (∀ n, F n ⊆ D n ∧ (F n).Finite) ∧
      ∀ A : Set ℕ, A.Infinite → Dense (⋃ n ∈ A, F n)

/-- A topological space $X$ is *$mH$-separable* if for every antitone sequence
$D_0 \supseteq D_1 \supseteq \cdots$ of dense subsets of $X$, there exist finite subsets
$F_n \subseteq D_n$ such that for every infinite set $A \subseteq \mathbb{N}$,
$\bigcup_{n \in A} F_n$ is dense in $X$. -/
@[expose]
def IsMHSeparableSpace : Prop :=
  ∀ D : ℕ → Set X, Antitone D → (∀ n, Dense (D n)) →
    ∃ F : ℕ → Set X, (∀ n, F n ⊆ D n ∧ (F n).Finite) ∧
      ∀ A : Set ℕ, A.Infinite → Dense (⋃ n ∈ A, F n)

/-- A topological space $X$ is *$wH$-separable* if it is $mH$-separable. -/
@[expose]
def IsWHSeparableSpace : Prop :=
  IsMHSeparableSpace X

end Definitions

section Unfoldings

variable (X : Type*) [TopologicalSpace X]

theorem isMSeparableSpace_def :
    IsMSeparableSpace X =
      (∀ D : ℕ → Set X, (∀ n, Dense (D n)) →
        ∃ F : ℕ → Set X, (∀ n, F n ⊆ D n ∧ (F n).Finite) ∧ Dense (⋃ n, F n)) :=
  rfl

@[simp, grind =]
theorem isMSeparableSpace_iff :
    IsMSeparableSpace X ↔
      ∀ D : ℕ → Set X, (∀ n, Dense (D n)) →
        ∃ F : ℕ → Set X, (∀ n, F n ⊆ D n ∧ (F n).Finite) ∧ Dense (⋃ n, F n) :=
  Iff.rfl

theorem isHSeparableSpace_def :
    IsHSeparableSpace X =
      (∀ D : ℕ → Set X, (∀ n, Dense (D n)) →
        ∃ F : ℕ → Set X, (∀ n, F n ⊆ D n ∧ (F n).Finite) ∧
          ∀ A : Set ℕ, A.Infinite → Dense (⋃ n ∈ A, F n)) :=
  rfl

@[simp, grind =]
theorem isHSeparableSpace_iff :
    IsHSeparableSpace X ↔
      ∀ D : ℕ → Set X, (∀ n, Dense (D n)) →
        ∃ F : ℕ → Set X, (∀ n, F n ⊆ D n ∧ (F n).Finite) ∧
          ∀ A : Set ℕ, A.Infinite → Dense (⋃ n ∈ A, F n) :=
  Iff.rfl

theorem isMHSeparableSpace_def :
    IsMHSeparableSpace X =
      (∀ D : ℕ → Set X, Antitone D → (∀ n, Dense (D n)) →
        ∃ F : ℕ → Set X, (∀ n, F n ⊆ D n ∧ (F n).Finite) ∧
          ∀ A : Set ℕ, A.Infinite → Dense (⋃ n ∈ A, F n)) :=
  rfl

@[simp, grind =]
theorem isMHSeparableSpace_iff :
    IsMHSeparableSpace X ↔
      ∀ D : ℕ → Set X, Antitone D → (∀ n, Dense (D n)) →
        ∃ F : ℕ → Set X, (∀ n, F n ⊆ D n ∧ (F n).Finite) ∧
          ∀ A : Set ℕ, A.Infinite → Dense (⋃ n ∈ A, F n) :=
  Iff.rfl

theorem isWHSeparableSpace_def :
    IsWHSeparableSpace X = IsMHSeparableSpace X :=
  rfl

@[simp, grind =]
theorem isWHSeparableSpace_iff :
    IsWHSeparableSpace X ↔ IsMHSeparableSpace X :=
  Iff.rfl

end Unfoldings

section Hierarchy

variable {X : Type*} [TopologicalSpace X]

/-- Every $H$-separable space is $mH$-separable. -/
theorem IsHSeparableSpace.isMHSeparableSpace (h : IsHSeparableSpace X) :
    IsMHSeparableSpace X :=
  fun D _ hD ↦ h D hD

/-- Every $mH$-separable space is $M$-separable. -/
theorem IsMHSeparableSpace.isMSeparableSpace (h : IsMHSeparableSpace X) :
    IsMSeparableSpace X := by
  classical
  intro D hD
  let E : ℕ → Set X := fun n ↦ ⋃ k ≥ n, D k
  have hE_anti : Antitone E := by
    intro m n hmn x hx
    simp only [E, Set.mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨k, hmk, hxk⟩ := hx
    exact ⟨k, hmn.trans hmk, hxk⟩
  have hE_dense : ∀ n, Dense (E n) := fun n ↦
    (hD n).mono (Set.subset_iUnion₂_of_subset n (le_refl n) Set.Subset.rfl)
  obtain ⟨G, hG, hG_dense⟩ := h E hE_anti hE_dense
  let F : ℕ → Set X := fun k ↦ D k ∩ ⋃ n ∈ Finset.range (k + 1), G n
  refine ⟨F, fun k ↦ ⟨Set.inter_subset_left,
    ((Finset.finite_toSet (Finset.range (k + 1))).biUnion fun n _ ↦ (hG n).2).subset
      Set.inter_subset_right⟩, ?_⟩
  have hsub : (⋃ n, G n) ⊆ ⋃ k, F k := by
    intro x hx
    obtain ⟨n, hxG⟩ := Set.mem_iUnion.mp hx
    have hxE : x ∈ E n := (hG n).1 hxG
    simp only [E, Set.mem_iUnion, exists_prop] at hxE
    obtain ⟨k, hnk, hxkD⟩ := hxE
    exact Set.mem_iUnion.mpr ⟨k, hxkD, Set.mem_iUnion₂.mpr
      ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hnk)), hxG⟩⟩
  have hU_univ : (⋃ n ∈ (Set.univ : Set ℕ), G n) = ⋃ n, G n := by simp
  exact (hU_univ ▸ hG_dense Set.univ Set.infinite_univ).mono hsub

/-- Every $H$-separable space is $M$-separable. -/
theorem IsHSeparableSpace.isMSeparableSpace (h : IsHSeparableSpace X) :
    IsMSeparableSpace X :=
  h.isMHSeparableSpace.isMSeparableSpace

/-- Every $M$-separable space is separable. -/
theorem IsMSeparableSpace.separableSpace (h : IsMSeparableSpace X) :
    TopologicalSpace.SeparableSpace X := by
  obtain ⟨F, hF, hdense⟩ := h (fun _ ↦ Set.univ) (fun _ ↦ dense_univ)
  exact ⟨⟨⋃ n, F n, Set.countable_iUnion fun n ↦ (hF n).2.countable, hdense⟩⟩

end Hierarchy

end Topology

section HomeomorphInvariance

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma dense_preimage_homeomorph (f : X ≃ₜ Y) {s : Set Y} (hs : Dense s) :
    Dense (f ⁻¹' s) :=
  hs.preimage f.isOpenMap

private lemma dense_image_homeomorph (f : X ≃ₜ Y) {s : Set X} (hs : Dense s) :
    Dense (f '' s) := by
  rw [dense_iff_closure_eq, ← f.image_closure, hs.closure_eq, Set.image_univ,
    f.surjective.range_eq]

/-- $M$-separability is invariant under homeomorphisms. -/
theorem Homeomorph.isMSeparableSpace_iff (e : X ≃ₜ Y) :
    Topology.IsMSeparableSpace X ↔ Topology.IsMSeparableSpace Y := by
  refine ⟨fun hX D hD ↦ ?_, fun hY D hD ↦ ?_⟩
  · obtain ⟨F, hF, hdense⟩ := hX (fun n ↦ e ⁻¹' D n) fun n ↦ dense_preimage_homeomorph e (hD n)
    refine ⟨fun n ↦ e '' F n, fun n ↦ ⟨Set.image_subset_iff.mpr (hF n).1, (hF n).2.image e⟩, ?_⟩
    rw [← Set.image_iUnion]
    exact dense_image_homeomorph e hdense
  · obtain ⟨F, hF, hdense⟩ :=
      hY (fun n ↦ e.symm ⁻¹' D n) fun n ↦ dense_preimage_homeomorph e.symm (hD n)
    refine ⟨fun n ↦ e.symm '' F n,
      fun n ↦ ⟨Set.image_subset_iff.mpr (hF n).1, (hF n).2.image e.symm⟩, ?_⟩
    rw [← Set.image_iUnion]
    exact dense_image_homeomorph e.symm hdense

/-- $H$-separability is invariant under homeomorphisms. -/
theorem Homeomorph.isHSeparableSpace_iff (e : X ≃ₜ Y) :
    Topology.IsHSeparableSpace X ↔ Topology.IsHSeparableSpace Y := by
  refine ⟨fun hX D hD ↦ ?_, fun hY D hD ↦ ?_⟩
  · obtain ⟨F, hF, hdense⟩ := hX (fun n ↦ e ⁻¹' D n) fun n ↦ dense_preimage_homeomorph e (hD n)
    refine ⟨fun n ↦ e '' F n, fun n ↦ ⟨Set.image_subset_iff.mpr (hF n).1, (hF n).2.image e⟩, ?_⟩
    intro A hA
    have himg : (⋃ n ∈ A, e '' F n) = e '' (⋃ n ∈ A, F n) := by
      ext y; simp only [Set.mem_iUnion, Set.mem_image, exists_prop]; tauto
    rw [himg]
    exact dense_image_homeomorph e (hdense A hA)
  · obtain ⟨F, hF, hdense⟩ :=
      hY (fun n ↦ e.symm ⁻¹' D n) fun n ↦ dense_preimage_homeomorph e.symm (hD n)
    refine ⟨fun n ↦ e.symm '' F n,
      fun n ↦ ⟨Set.image_subset_iff.mpr (hF n).1, (hF n).2.image e.symm⟩, ?_⟩
    intro A hA
    have himg : (⋃ n ∈ A, e.symm '' F n) = e.symm '' (⋃ n ∈ A, F n) := by
      ext y; simp only [Set.mem_iUnion, Set.mem_image, exists_prop]; tauto
    rw [himg]
    exact dense_image_homeomorph e.symm (hdense A hA)

/-- $mH$-separability is invariant under homeomorphisms. -/
theorem Homeomorph.isMHSeparableSpace_iff (e : X ≃ₜ Y) :
    Topology.IsMHSeparableSpace X ↔ Topology.IsMHSeparableSpace Y := by
  refine ⟨fun hX D hDanti hD ↦ ?_, fun hY D hDanti hD ↦ ?_⟩
  · obtain ⟨F, hF, hdense⟩ := hX (fun n ↦ e ⁻¹' D n) (fun _ _ hmn ↦ Set.preimage_mono (hDanti hmn))
      (fun n ↦ dense_preimage_homeomorph e (hD n))
    refine ⟨fun n ↦ e '' F n, fun n ↦ ⟨Set.image_subset_iff.mpr (hF n).1, (hF n).2.image e⟩, ?_⟩
    intro A hA
    have himg : (⋃ n ∈ A, e '' F n) = e '' (⋃ n ∈ A, F n) := by
      ext y; simp only [Set.mem_iUnion, Set.mem_image, exists_prop]; tauto
    rw [himg]
    exact dense_image_homeomorph e (hdense A hA)
  · obtain ⟨F, hF, hdense⟩ :=
      hY (fun n ↦ e.symm ⁻¹' D n) (fun _ _ hmn ↦ Set.preimage_mono (hDanti hmn))
        (fun n ↦ dense_preimage_homeomorph e.symm (hD n))
    refine ⟨fun n ↦ e.symm '' F n,
      fun n ↦ ⟨Set.image_subset_iff.mpr (hF n).1, (hF n).2.image e.symm⟩, ?_⟩
    intro A hA
    have himg : (⋃ n ∈ A, e.symm '' F n) = e.symm '' (⋃ n ∈ A, F n) := by
      ext y; simp only [Set.mem_iUnion, Set.mem_image, exists_prop]; tauto
    rw [himg]
    exact dense_image_homeomorph e.symm (hdense A hA)

/-- $wH$-separability is invariant under homeomorphisms. -/
theorem Homeomorph.isWHSeparableSpace_iff (e : X ≃ₜ Y) :
    Topology.IsWHSeparableSpace X ↔ Topology.IsWHSeparableSpace Y :=
  e.isMHSeparableSpace_iff

end HomeomorphInvariance

section CardinalCriteria

open Filter TopologicalSpace

private def cumMaxSeq (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (f 0) fun n prev ↦ max prev (f (n + 1))

private lemma le_cumMaxSeq (f : ℕ → ℕ) (n : ℕ) : f n ≤ cumMaxSeq f n := by
  cases n with
  | zero => exact le_rfl
  | succ m => exact le_max_right _ _

private lemma monotone_cumMaxSeq (f : ℕ → ℕ) : Monotone (cumMaxSeq f) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- The pseudointersection number is at most the bounding number:
$\mathfrak{p} \le \mathfrak{b}$. -/
theorem Topology.pseudointersectionNumber_le_boundingNumber :
    PaperLib.Cardinal.pseudointersectionNumber ≤ Cardinal.boundingNumber := by
  refine Cardinal.le_boundingNumber_iff.mpr fun ℱ hℱ ↦ ?_
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · exfalso
    exact hℱ (Topology.isEventuallyBoundedSeq_iff.mpr ⟨fun _ ↦ 0, by simp⟩)
  by_contra! hlt
  let ι := ℱ × ℕ
  let A : ι → Set ℕ := fun p ↦
    {c : ℕ | p.2 ≤ (Nat.unpair c).1 ∧
      cumMaxSeq p.1.val (Nat.unpair c).1 ≤ (Nat.unpair c).2}
  have hsfip : ∀ I : Finset ι, (⋂ i ∈ I, A i).Infinite := by
    intro I
    refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
    let m : ℕ := max (N + 1) (I.sup fun p ↦ p.2)
    let k : ℕ := I.sup fun p ↦ cumMaxSeq p.1.val m
    let c : ℕ := Nat.pair m k
    refine ⟨c, ?_, ?_⟩
    · simp only [Set.mem_iInter, A, Set.mem_ofPred_eq, Nat.unpair_pair, c]
      intro p hp
      exact ⟨le_trans (Finset.le_sup (f := fun q : ι ↦ q.2) hp) (le_max_right _ _),
        Finset.le_sup (f := fun q : ι ↦ cumMaxSeq q.1.val m) hp⟩
    · have hm : N < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _)
      exact hm.trans_le (Nat.left_le_pair m k)
  have hι_lt : #ι < Cardinal.lift.{0} PaperLib.Cardinal.pseudointersectionNumber := by
    rw [Cardinal.lift_id, Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id]
    have h1 : #ℱ * Cardinal.aleph0 ≤ max #ℱ Cardinal.aleph0 * max #ℱ Cardinal.aleph0 :=
      mul_le_mul' (le_max_left _ _) (le_max_right _ _)
    rw [Cardinal.mul_eq_self (le_max_right _ _)] at h1
    exact h1.trans_lt (max_lt hlt Cardinal.aleph0_lt_pseudointersectionNumber)
  obtain ⟨P, hP_inf, hP_pseudo⟩ :=
    Cardinal.exists_isPseudointersection_range_of_lt_pseudointersectionNumber hsfip hι_lt
  have hP_above : ∀ n : ℕ, ∃ c ∈ P, n ≤ (Nat.unpair c).1 := by
    intro n
    have hdiff : (P \ A (⟨f₀, hf₀⟩, n)).Finite := hP_pseudo _ (Set.mem_range_self _)
    obtain ⟨c, hcP, hcA⟩ := (hP_inf.sdiff hdiff).nonempty
    have hcA' : c ∈ A (⟨f₀, hf₀⟩, n) := by
      by_contra hnot
      exact hcA ⟨hcP, hnot⟩
    exact ⟨c, hcP, hcA'.1⟩
  choose c_seq hc_mem hc_ge using hP_above
  let g : ℕ → ℕ := fun n ↦ (Nat.unpair (c_seq n)).2
  refine hℱ (Topology.isEventuallyBoundedSeq_iff.mpr ⟨g, fun f hf ↦ ?_⟩)
  have hdiff : (P \ A (⟨f, hf⟩, 0)).Finite := hP_pseudo _ (Set.mem_range_self _)
  let N : ℕ := (hdiff.toFinset.image fun c ↦ (Nat.unpair c).1).sup id + 1
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  have hcn_not_diff : c_seq n ∉ P \ A (⟨f, hf⟩, 0) := by
    intro hmem
    have hle : (Nat.unpair (c_seq n)).1 < N :=
      Nat.lt_succ_of_le (Finset.le_sup (f := id)
        (Finset.mem_image.mpr ⟨c_seq n, hdiff.mem_toFinset.mpr hmem, rfl⟩))
    exact not_lt_of_ge (hn.trans (hc_ge n)) hle
  have hcn_A : c_seq n ∈ A (⟨f, hf⟩, 0) := by
    by_contra hnot
    exact hcn_not_diff ⟨hc_mem n, hnot⟩
  calc f n ≤ cumMaxSeq f n := le_cumMaxSeq f n
    _ ≤ cumMaxSeq f (Nat.unpair (c_seq n)).1 := monotone_cumMaxSeq f (hc_ge n)
    _ ≤ (Nat.unpair (c_seq n)).2 := hcn_A.2

/-- Every countable topological space with $\pi(X) < \mathfrak{b}$ is $H$-separable. -/
theorem Topology.IsHSeparableSpace.of_countable_piWeight_lt_boundingNumber
    {X : Type*} [TopologicalSpace X] [Countable X]
    (hpi : TopologicalSpace.piWeight X < Cardinal.lift.{_, 0} Cardinal.boundingNumber) :
    Topology.IsHSeparableSpace X := by
  intro D hD
  rcases isEmpty_or_nonempty X with hemp | hne
  · refine ⟨fun _ ↦ ∅, fun _ ↦ ⟨Set.empty_subset _, Set.finite_empty⟩, fun A _ ↦ ?_⟩
    rw [dense_iff_inter_open]
    intro U _ ⟨x, _⟩
    exact hemp.elim x
  · obtain ⟨e, he⟩ := exists_surjective_nat X
    obtain ⟨P, hP, hP_card⟩ := TopologicalSpace.exists_isPiBase_card_eq_piWeight X
    have hidx : ∀ (U : P) (n : ℕ), ∃ k : ℕ, e k ∈ D n ∩ U.val := by
      intro U n
      obtain ⟨x, hxU, hxD⟩ :=
          (hD n).inter_open_nonempty U.val (hP.isOpen U.property) (hP.nonempty U.property)
      obtain ⟨k, rfl⟩ := he x
      exact ⟨k, hxD, hxU⟩
    choose g hg using hidx
    have hP_lt : #P < Cardinal.lift.{_} Cardinal.boundingNumber := by
      rw [hP_card]
      exact hpi
    obtain ⟨f, hf⟩ := Cardinal.exists_eventually_le_of_mk_lt_boundingNumber g hP_lt
    let F : ℕ → Set X := fun n ↦ D n ∩ (e '' Set.Iic (f n))
    refine ⟨F, fun n ↦ ⟨Set.inter_subset_left,
      ((Set.finite_Iic (f n)).image e).subset Set.inter_subset_right⟩, fun A hA ↦ ?_⟩
    rw [dense_iff_inter_open]
    intro W hW hWne
    obtain ⟨U, hU, hUW⟩ := hP.exists_subset hW hWne
    have hfreq : ∃ n ∈ A, g ⟨U, hU⟩ n ≤ f n :=
      ((Nat.frequently_atTop_iff_infinite.mpr hA).and_eventually (hf ⟨U, hU⟩)).exists
    obtain ⟨n, hnA, hgn⟩ := hfreq
    obtain ⟨hgD, hgU⟩ := hg ⟨U, hU⟩ n
    refine ⟨e (g ⟨U, hU⟩ n), hUW hgU, Set.mem_iUnion₂.mpr ⟨n, hnA, hgD, ?_⟩⟩
    exact Set.mem_image_of_mem e hgn

/-- Every countable Hausdorff Fréchet–Urysohn space is $mH$-separable. -/
theorem Topology.IsMHSeparableSpace.of_countable_frechetUrysohnSpace
    {X : Type*} [TopologicalSpace X] [Countable X] [T2Space X] [FrechetUrysohnSpace X] :
    Topology.IsMHSeparableSpace X := by
  classical
  intro D hD_anti hD_dense
  rcases isEmpty_or_nonempty X with hemp | hne
  · refine ⟨fun _ ↦ ∅, fun _ ↦ ⟨Set.empty_subset _, Set.finite_empty⟩, fun A _ ↦ ?_⟩
    rw [dense_iff_inter_open]
    intro U _ ⟨x, _⟩
    exact hemp.elim x
  · obtain ⟨e, he⟩ := exists_surjective_nat X
    have hseq : ∀ x : X, ∃ d : ℕ → X, (∀ n, d n ∈ D n) ∧ Tendsto d atTop (𝓝 x) := by
      intro x
      by_cases hx_all : ∀ n : ℕ, x ∈ D n
      · exact ⟨fun _ ↦ x, hx_all, tendsto_const_nhds⟩
      · push Not at hx_all
        obtain ⟨N₀, hN₀⟩ := hx_all
        have hx_cl : x ∈ closure ({x}ᶜ : Set X) :=
          closure_mono (Set.subset_compl_singleton_iff.mpr hN₀)
            ((hD_dense N₀).closure_eq ▸ Set.mem_univ x)
        obtain ⟨s, hs_ne, hs_tend⟩ := FrechetUrysohnSpace.closure_subset_seqClosure _ hx_cl
        have hsep : ∀ k : ℕ,
            ∃ (W O : Set X), IsOpen W ∧ IsOpen O ∧ s k ∈ W ∧ x ∈ O ∧ Disjoint W O :=
          fun k ↦ t2_separation (hs_ne k)
        choose W_seq O_seq hW_open hO_open hsW hxO hdisj using hsep
        let S : Set X := ⋃ k : ℕ, W_seq k ∩ D k
        have hxS : x ∈ closure S := by
          rw [mem_closure_iff]
          intro U hU_open hxU
          obtain ⟨k, hkU⟩ := Filter.eventually_atTop.mp (tendsto_nhds.mp hs_tend U hU_open hxU)
          obtain ⟨y, ⟨hyU, hyW⟩, hyD⟩ := (hD_dense k).inter_open_nonempty
            (U ∩ W_seq k) (hU_open.inter (hW_open k)) ⟨s k, hkU k le_rfl, hsW k⟩
          exact ⟨y, hyU, Set.mem_iUnion.mpr ⟨k, hyW, hyD⟩⟩
        obtain ⟨u, huS, hu_tend⟩ := FrechetUrysohnSpace.closure_subset_seqClosure S hxS
        have h_ev : ∀ K : ℕ, ∃ M : ℕ, ∀ m ≥ M, u m ∈ D K := by
          intro K
          let O_fin : Set X := ⋂ k ∈ Finset.range K, O_seq k
          have hO_fin_open : IsOpen O_fin := isOpen_biInter_finset fun k _ ↦ hO_open k
          have hxO_fin : x ∈ O_fin := Set.mem_iInter₂.mpr fun k _ ↦ hxO k
          obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
            ((tendsto_nhds.mp hu_tend) O_fin hO_fin_open hxO_fin)
          refine ⟨M, fun m hm ↦ ?_⟩
          obtain ⟨k, hmkW, hmkD⟩ := Set.mem_iUnion.mp (huS m)
          have hKk : K ≤ k := by
            by_contra! hkK
            exact Set.disjoint_left.mp (hdisj k) hmkW
              (Set.mem_iInter₂.mp (hM m hm) k (Finset.mem_range.mpr hkK))
          exact hD_anti hKk hmkD
        choose M_fn hM_fn using h_ev
        let idx : ℕ → ℕ := Nat.rec (M_fn 0) fun K prev ↦ max (prev + 1) (M_fn (K + 1))
        have hidx_ge : ∀ K : ℕ, M_fn K ≤ idx K := fun K ↦ match K with
          | 0 => le_rfl
          | _ + 1 => le_max_right _ _
        have hidx_strict : StrictMono idx :=
          strictMono_nat_of_lt_succ fun _ ↦
            Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
        exact ⟨u ∘ idx, fun K ↦ hM_fn K (idx K) (hidx_ge K),
          hu_tend.comp hidx_strict.tendsto_atTop⟩
    choose d hd_mem hd_tend using hseq
    let F : ℕ → Set X := fun n ↦ (fun k ↦ d (e k) n) '' (Finset.range (n + 1) : Set ℕ)
    refine ⟨F, fun n ↦ ⟨?_, (Finset.finite_toSet _).image _⟩, fun A hA ↦ ?_⟩
    · rintro _ ⟨k, _, rfl⟩
      exact hd_mem (e k) n
    · rw [dense_iff_inter_open]
      intro U hU_open ⟨x, hxU⟩
      obtain ⟨k, rfl⟩ := he x
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((tendsto_nhds.mp (hd_tend (e k))) U hU_open hxU)
      obtain ⟨n, hnA, hnk⟩ := hA.exists_gt (max N k)
      have hnN : N ≤ n := (le_max_left N k).trans hnk.le
      have hkn : k < n + 1 := Nat.lt_succ_of_le ((le_max_right N k).trans hnk.le)
      exact ⟨d (e k) n, hN n hnN,
        Set.mem_iUnion₂.mpr ⟨n, hnA, k, Finset.mem_coe.mpr (Finset.mem_range.mpr hkn), rfl⟩⟩

/-- Every countable topological space with weight $w(X) < \mathfrak{p}$ is Fréchet–Urysohn. -/
theorem FrechetUrysohnSpace.of_countable_topologicalWeight_lt_pseudointersectionNumber
    {X : Type*} [TopologicalSpace X] [Countable X]
    (hw : TopologicalSpace.topologicalWeight X <
      Cardinal.lift.{_, 0} PaperLib.Cardinal.pseudointersectionNumber) :
    FrechetUrysohnSpace X := by
  classical
  refine ⟨fun A x hxA ↦ ?_⟩
  by_cases hx_mem : x ∈ A
  · exact subset_seqClosure hx_mem
  by_cases hpt : ∃ y ∈ A, x ∈ closure ({y} : Set X)
  · obtain ⟨y, hyA, hxy⟩ := hpt
    refine ⟨fun _ ↦ y, fun _ ↦ hyA, tendsto_nhds.mpr fun U hU hxU ↦ ?_⟩
    have hyU : y ∈ U := by
      by_contra hy_not
      have hsub : ({y} : Set X) ⊆ Uᶜ := Set.singleton_subset_iff.mpr hy_not
      exact (hU.isClosed_compl.closure_subset_iff.mpr hsub hxy) hxU
    exact Filter.Eventually.of_forall fun _ ↦ hyU
  · push Not at hpt
    obtain ⟨ℬ, hℬ, hℬ_card⟩ :=
      TopologicalSpace.exists_isTopologicalBasis_card_eq_topologicalWeight X
    let ι := { U : Set X // U ∈ ℬ ∧ x ∈ U }
    obtain ⟨instEnc⟩ : Nonempty (Encodable X) := ⟨Encodable.ofCountable X⟩
    let enc : X ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
    let S : ι → Set ℕ := fun U ↦ enc '' (A ∩ U.val)
    have hsfip : ∀ I : Finset ι, (⋂ U ∈ I, S U).Infinite := by
      intro I
      let W : Set X := ⋂ U ∈ I, U.val
      have hW_open : IsOpen W := isOpen_biInter_finset fun U _ ↦ hℬ.isOpen U.property.1
      have hxW : x ∈ W := Set.mem_iInter₂.mpr fun U _ ↦ U.property.2
      have hAW_inf : (A ∩ W).Infinite := by
        intro hfin
        let F : Set X := ⋃ y ∈ A ∩ W, closure ({y} : Set X)
        have hF_closed : IsClosed F := hfin.isClosed_biUnion fun _ _ ↦ isClosed_closure
        have hxF : x ∉ F := by
          simp only [F, Set.mem_iUnion, exists_prop]
          rintro ⟨y, ⟨hyA, _⟩, hxy⟩
          exact hpt y hyA hxy
        have hopen_nbhd : IsOpen (W \ F) := hW_open.sdiff hF_closed
        obtain ⟨y, ⟨hyW, hyF⟩, hyA⟩ :=
          mem_closure_iff.mp hxA (W \ F) hopen_nbhd ⟨hxW, hxF⟩
        exact hyF (Set.mem_iUnion₂.mpr ⟨y, ⟨hyA, hyW⟩, subset_closure (Set.mem_singleton y)⟩)
      have hsub : enc '' (A ∩ W) ⊆ ⋂ U ∈ I, S U := by
        rintro _ ⟨y, ⟨hyA, hyW⟩, rfl⟩
        exact Set.mem_iInter₂.mpr fun U hUI ↦
          Set.mem_image_of_mem enc ⟨hyA, Set.mem_iInter₂.mp hyW U hUI⟩
      exact (hAW_inf.image enc.injective.injOn).mono hsub
    have hι_lt : #ι < Cardinal.lift.{_} PaperLib.Cardinal.pseudointersectionNumber := by
      have hle : #ι ≤ Cardinal.lift.{_} #ℬ := by
        have hsub : Cardinal.mk { U : Set X // U ∈ ℬ ∧ x ∈ U } ≤ Cardinal.mk ℬ :=
          Cardinal.mk_subtype_le_of_subset fun _ h ↦ h.1
        simpa using hsub
      exact hle.trans_lt (by rw [Cardinal.lift_id, hℬ_card]; exact hw)
    obtain ⟨P, hP_inf, hP_pseudo⟩ :=
      Cardinal.exists_isPseudointersection_range_of_lt_pseudointersectionNumber hsfip hι_lt
    obtain ⟨U₀, hU₀, hxU₀, _⟩ := hℬ.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    let u₀ : ι := ⟨U₀, hU₀, hxU₀⟩
    have hQ_inf : (P ∩ enc '' A).Infinite := by
      have hdiff : (P \ S u₀).Finite := hP_pseudo _ (Set.mem_range_self u₀)
      refine (hP_inf.sdiff hdiff).mono fun n hn ↦ ?_
      have hnS : n ∈ S u₀ := by
        by_contra hnot
        exact hn.2 ⟨hn.1, hnot⟩
      obtain ⟨y, ⟨hyA, _⟩, rfl⟩ := hnS
      exact ⟨hn.1, Set.mem_image_of_mem enc hyA⟩
    let idx : ℕ → ℕ := Nat.nth (· ∈ P ∩ enc '' A)
    have hidx_mem : ∀ n, idx n ∈ P ∩ enc '' A := fun n ↦ Nat.nth_mem_of_infinite hQ_inf n
    have hidx_inj : Function.Injective idx := Nat.nth_injective hQ_inf
    have hex_pt : ∀ n, ∃ y ∈ A, enc y = idx n := fun n ↦ (hidx_mem n).2
    choose u huA hu_enc using hex_pt
    refine ⟨u, huA, tendsto_nhds.mpr fun V hV hxV ↦ ?_⟩
    obtain ⟨U, hU, hxU, hUV⟩ := hℬ.exists_subset_of_mem_open hxV hV
    let u_it : ι := ⟨U, hU, hxU⟩
    have hdiff : (P \ S u_it).Finite := hP_pseudo _ (Set.mem_range_self u_it)
    have hfin_pre : { n : ℕ | idx n ∈ P \ S u_it }.Finite :=
      hdiff.preimage hidx_inj.injOn
    obtain ⟨N, hN⟩ := hfin_pre.bddAbove
    change ∀ᶠ n in Filter.atTop, u n ∈ V
    rw [Filter.eventually_atTop]
    refine ⟨N + 1, fun n hn ↦ hUV ?_⟩
    have hnot : idx n ∉ P \ S u_it := fun hmem ↦
      not_lt_of_ge (hN hmem) (Nat.lt_of_succ_le hn)
    have hmemS : idx n ∈ S u_it := by
      by_contra hnotS
      exact hnot ⟨(hidx_mem n).1, hnotS⟩
    obtain ⟨y, ⟨_, hyU⟩, hy_enc⟩ := hmemS
    have hyu : y = u n := enc.injective (hy_enc.trans (hu_enc n).symm)
    rwa [← hyu]

end CardinalCriteria

section Witnesses

open Filter TopologicalSpace

/-- The countable discrete space $\mathbb{N}$ is $H$-separable. -/
theorem Topology.isHSeparableSpace_nat : Topology.IsHSeparableSpace ℕ := by
  intro D hD
  have hD_univ : ∀ n, D n = Set.univ := fun n ↦ by
    ext k
    simp only [Set.mem_univ, iff_true]
    have hd : Dense (D n) := hD n
    rw [dense_iff_inter_open] at hd
    obtain ⟨m, hm_eq, hmD⟩ := hd {k} (isOpen_discrete _) (Set.singleton_nonempty k)
    have : m = k := Set.mem_singleton_iff.mp hm_eq
    rwa [this] at hmD
  refine ⟨fun n ↦ (Finset.range (n + 1) : Set ℕ),
    fun n ↦ ⟨by simp [hD_univ n], Finset.finite_toSet _⟩, fun A hA ↦ ?_⟩
  have huniv : (⋃ n ∈ A, (Finset.range (n + 1) : Set ℕ)) = Set.univ := by
    ext k
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, exists_prop, Set.mem_univ,
      iff_true]
    obtain ⟨n, hnA, hkn⟩ := hA.exists_gt k
    exact ⟨n, hnA, Nat.lt_succ_of_le hkn.le⟩
  rw [huniv]
  exact dense_univ

/-- The first uncountable ordinal $\omega_1$ with the order topology is not $M$-separable. -/
theorem Topology.not_isMSeparableSpace_firstUncountableOrdinal :
    ¬ Topology.IsMSeparableSpace TopologicalSpace.FirstUncountableOrdinal := by
  intro hM
  have hsep : SeparableSpace TopologicalSpace.FirstUncountableOrdinal := hM.separableSpace
  obtain ⟨D, hD_ctbl, hD_dense⟩ := hsep
  obtain ⟨α, hα⟩ := TopologicalSpace.countable_iff_bddAbove_firstUncountableOrdinal.mp hD_ctbl
  have hlim : Order.IsSuccLimit (Cardinal.aleph 1).ord :=
    Cardinal.isSuccLimit_ord (Cardinal.aleph0_lt_aleph_one.le)
  let α' : TopologicalSpace.FirstUncountableOrdinal :=
    ⟨α.val + 1, hlim.add_one_lt α.property⟩
  have hopen : IsOpen (Set.Ioi α) := isOpen_Ioi
  have hne : (Set.Ioi α).Nonempty := ⟨α', lt_add_of_pos_right α.val zero_lt_one⟩
  obtain ⟨β, hβ_gt, hβ_mem⟩ := hD_dense.inter_open_nonempty (Set.Ioi α) hopen hne
  exact not_lt_of_ge (hα hβ_mem) hβ_gt

end Witnesses
