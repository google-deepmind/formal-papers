module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Semibiorthogonal
public import PaperLib.Topology.Compactness.CountablyParacompact
public import PaperLib.Topology.Compactness.LimitPointCompact
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Perfect

/-!
# The Feebly Compact Hierarchy, Lipparini's Theorem, and Classical Permanence

This module develops the classical hierarchy of compact-like spaces between compactness and feeble
compactness, quasiregular spaces (`TopologicalSpace.IsQuasiregularSpace`), Lipparini's
separation-free pairwise-disjoint characterization of sequential feeble compactness, forward and
backward classical implications, permanence under dense-range maps, dense embeddings, continuous
surjections, and homeomorphisms, and nontrivial witnesses on `unitInterval`, `ℝ`, and
`CofiniteTopology ℕ`.

## Main declarations

- `TopologicalSpace.IsQuasiregularSpace`, `OmegaBoundedSpace`, `TotallyCountablyCompactSpace`,
  `CountablyPracompactSpace`, `FeeblyOmegaBoundedSpace`,
  `SelectivelySequentiallyFeeblyCompactSpace`, `SelectivelyFeeblyCompactSpace`,
  `SequentiallyFeeblyCompactSpace`, their `@[simp, grind =]` `_iff` APIs,
  `TotallyCountablyCompactSpace.isCompact_closure_singleton`, and `Homeomorph.*_iff` invariance.
- `feeblyCompactSpace_iff_exists_clusterPt_open`,
  `feeblyCompactSpace_iff_exists_clusterPt_iUnion_tail`,
  `sequentiallyFeeblyCompactSpace_iff_forall_nhds`,
  `sequentiallyFeeblyCompactSpace_iff_pairwise_disjoint`: cluster-point and Lipparini theorems.
- Forward implications from `CompactSpace` down to `FeeblyCompactSpace`, and classical backward
  implications (`seqCompactSpace_of_sequentialSpace_countablyCompactSpace`,
  `seqCompactSpace_of_t3Space_isScatteredSpace_countablyCompactSpace`,
  `TotallyCountablyCompactSpace.of_compactlyGenerated_t2`,
  `sequentiallyFeeblyCompactSpace_of_frechetUrysohnSpace_feeblyCompactSpace`,
  `SelectivelySequentiallyFeeblyCompactSpace.of_frechetUrysohn_isQuasiregular`).
- Dense-range, dense-embedding, and surjection permanence theorems, plus positive and negative
  witnesses on `unitInterval`, `ℝ`, and `CofiniteTopology ℕ`.
-/

@[expose] public section

open Filter Function Set Topology

private lemma exists_strictMono_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, φ k ∈ S := by
  classical
  have hpred : (Set.ofPred (· ∈ S)).Infinite :=
    (show Set.ofPred (· ∈ S) = S by ext n; exact iff_of_eq Set.mem_ofPred_eq).symm ▸ hS
  exact ⟨Nat.nth (· ∈ S), Nat.nth_strictMono hpred, fun k ↦ Nat.nth_mem_of_infinite hpred k⟩

private lemma exists_infinite_preimage_of_finite_range {α : Type*} {u : ℕ → α}
    (hfin : (range u).Finite) : ∃ y : α, (u ⁻¹' {y}).Infinite := by
  have : Finite (range u) := hfin.to_subtype
  obtain ⟨z, hz⟩ := Finite.exists_infinite_fiber (rangeFactorization u)
  refine ⟨z.val, (Set.infinite_coe_iff.mp hz).mono fun n hn ↦ ?_⟩
  exact congrArg Subtype.val (hn : rangeFactorization u n = z)

private lemma infinite_of_frequently_atTop {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) :
    {n : ℕ | P n}.Infinite := fun hfin ↦ by
  obtain ⟨N, hN⟩ := hfin.bddAbove
  obtain ⟨n, hnN, hPn⟩ := frequently_atTop.mp h (N + 1)
  exact Nat.not_le.mpr hnN (hN hPn)

private lemma frequently_atTop_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ᶠ n in atTop, n ∈ S :=
  frequently_atTop.mpr fun N ↦
    let ⟨n, hnS, hnN⟩ := (hS.sdiff (finite_lt_nat N)).nonempty
    ⟨n, Nat.le_of_not_lt hnN, hnS⟩

private lemma infinite_preimage_of_inter_range_infinite {α : Type*} {u : ℕ → α} {K : Set α}
    (h : (K ∩ range u).Infinite) : (u ⁻¹' K).Infinite := fun hfin ↦
  h ((hfin.image u).subset fun _ ⟨hyK, n, hn⟩ ↦ ⟨n, mem_preimage.mpr (hn.symm ▸ hyK), hn⟩)

/-! ### Definitions and basic API -/

section Definitions

namespace TopologicalSpace

/-- A space $X$ is *quasiregular* if every nonempty open subset contains the closure of some
nonempty open subset. -/
def IsQuasiregularSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ closure V ⊆ U

/-- Definitional unfolding of `TopologicalSpace.IsQuasiregularSpace`. -/
theorem isQuasiregularSpace_def (X : Type*) [TopologicalSpace X] :
    IsQuasiregularSpace X =
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ closure V ⊆ U := rfl

/-- Characterization of `TopologicalSpace.IsQuasiregularSpace`. -/
@[simp, grind =] theorem isQuasiregularSpace_iff {X : Type*} [TopologicalSpace X] :
    IsQuasiregularSpace X ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ closure V ⊆ U :=
  Iff.rfl

/-- Every regular topological space is quasiregular. -/
theorem IsQuasiregularSpace.of_regularSpace {X : Type*} [TopologicalSpace X] [RegularSpace X] :
    IsQuasiregularSpace X := fun U hUo ⟨x, hxU⟩ ↦ by
  obtain ⟨F, hFx, hFc, hFU⟩ := exists_mem_nhds_isClosed_subset (hUo.mem_nhds hxU)
  exact ⟨interior F, isOpen_interior, ⟨x, mem_interior_iff_mem_nhds.mpr hFx⟩,
    (closure_mono interior_subset).trans (hFc.closure_eq.le.trans hFU)⟩

end TopologicalSpace

/-- A space $X$ is *$\omega$-bounded* if every countable subset has compact closure. -/
class OmegaBoundedSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every countable subset of $X$ has compact closure. -/
  isCompact_closure_of_countable : ∀ A : Set X, A.Countable → IsCompact (closure A)

/-- Unfolding characterization of `OmegaBoundedSpace`. -/
@[simp, grind =] theorem omegaBoundedSpace_iff {X : Type*} [TopologicalSpace X] :
    OmegaBoundedSpace X ↔ ∀ A : Set X, A.Countable → IsCompact (closure A) :=
  ⟨fun h ↦ h.isCompact_closure_of_countable, fun h ↦ ⟨h⟩⟩

/-- A space $X$ is *totally countably compact* if every sequence in $X$ admits a subsequence whose
range has compact closure in $X$. -/
class TotallyCountablyCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every sequence in $X$ has a subsequence whose range has compact closure in $X$. -/
  exists_strictMono_isCompact_closure :
    ∀ u : ℕ → X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsCompact (closure (range (u ∘ φ)))

/-- Unfolding characterization of `TotallyCountablyCompactSpace`. -/
@[simp, grind =] theorem totallyCountablyCompactSpace_iff {X : Type*} [TopologicalSpace X] :
    TotallyCountablyCompactSpace X ↔
      ∀ u : ℕ → X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsCompact (closure (range (u ∘ φ))) :=
  ⟨fun h ↦ h.exists_strictMono_isCompact_closure, fun h ↦ ⟨h⟩⟩

/-- In a totally countably compact space, every singleton has compact closure. -/
theorem TotallyCountablyCompactSpace.isCompact_closure_singleton {X : Type*} [TopologicalSpace X]
    [TotallyCountablyCompactSpace X] (x : X) : IsCompact (closure ({x} : Set X)) := by
  obtain ⟨φ, -, hK⟩ :=
    TotallyCountablyCompactSpace.exists_strictMono_isCompact_closure (fun _ : ℕ ↦ x)
  have hrange : range ((fun _ : ℕ ↦ x) ∘ φ) = {x} := by
    ext y; simp [eq_comm]
  rwa [hrange] at hK

/-- A Hausdorff space is totally countably compact iff every infinite subset meets some compact
subset in an infinite set. -/
theorem totallyCountablyCompactSpace_iff_exists_isCompact_infinite_inter_of_t2
    {X : Type*} [TopologicalSpace X] [T2Space X] :
    TotallyCountablyCompactSpace X ↔
      ∀ A : Set X, A.Infinite → ∃ K : Set X, IsCompact K ∧ (K ∩ A).Infinite := by
  classical
  refine ⟨fun h A hA ↦ ?_, fun h ↦ ⟨fun u ↦ ?_⟩⟩
  · let e := hA.natEmbedding
    obtain ⟨φ, hφ, hK⟩ := h.exists_strictMono_isCompact_closure (Subtype.val ∘ e)
    exact ⟨closure (range ((Subtype.val ∘ e) ∘ φ)), hK,
      (infinite_range_of_injective
        ((Subtype.val_injective.comp e.injective).comp hφ.injective)).mono
        (by rintro _ ⟨k, rfl⟩; exact ⟨subset_closure ⟨k, rfl⟩, (e (φ k)).property⟩)⟩
  · by_cases hfin : (range u).Finite
    · obtain ⟨y, hpre⟩ := exists_infinite_preimage_of_finite_range hfin
      obtain ⟨φ, hφ, hmem⟩ := exists_strictMono_of_infinite hpre
      have hsub : range (u ∘ φ) = {y} := by
        ext z; exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ hmem k, fun hz ↦ ⟨0, (hmem 0 : u (φ 0) = y).trans hz.symm⟩⟩
      exact ⟨φ, hφ, by rw [hsub, isClosed_singleton.closure_eq]; exact isCompact_singleton⟩
    · obtain ⟨K, hK, hKA⟩ := h (range u) hfin
      obtain ⟨φ, hφ, hmem⟩ :=
        exists_strictMono_of_infinite (infinite_preimage_of_inter_range_infinite hKA)
      exact ⟨φ, hφ, hK.of_isClosed_subset isClosed_closure
        (closure_minimal (range_subset_iff.mpr hmem) hK.isClosed)⟩

/-- A space $X$ is *countably pracompact* if it admits a dense relatively limit point compact
subset. -/
class CountablyPracompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- There exists a dense relatively limit point compact subset of $X$. -/
  exists_dense_isRelLimitPointCompact : ∃ D : Set X, Dense D ∧ IsRelLimitPointCompact D

/-- Unfolding characterization of `CountablyPracompactSpace`. -/
@[simp, grind =] theorem countablyPracompactSpace_iff {X : Type*} [TopologicalSpace X] :
    CountablyPracompactSpace X ↔ ∃ D : Set X, Dense D ∧ IsRelLimitPointCompact D :=
  ⟨fun h ↦ h.exists_dense_isRelLimitPointCompact, fun h ↦ ⟨h⟩⟩

/-- A space $X$ is *feebly $\omega$-bounded* if every sequence of nonempty open subsets is met by a
single compact subset of $X$. -/
class FeeblyOmegaBoundedSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every sequence of nonempty open sets is met by a single compact set. -/
  exists_isCompact_inter_nonempty :
    ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) →
      ∃ K : Set X, IsCompact K ∧ ∀ n, (K ∩ U n).Nonempty

/-- Unfolding characterization of `FeeblyOmegaBoundedSpace`. -/
@[simp, grind =] theorem feeblyOmegaBoundedSpace_iff {X : Type*} [TopologicalSpace X] :
    FeeblyOmegaBoundedSpace X ↔
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) →
        ∃ K : Set X, IsCompact K ∧ ∀ n, (K ∩ U n).Nonempty :=
  ⟨fun h ↦ h.exists_isCompact_inter_nonempty, fun h ↦ ⟨h⟩⟩

/-- A space $X$ is *selectively sequentially feebly compact* if every sequence of nonempty open
sets admits a selection with a convergent subsequence. -/
class SelectivelySequentiallyFeeblyCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every sequence of nonempty open sets admits a selection with a convergent subsequence. -/
  exists_strictMono_tendsto :
    ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) →
      ∃ x : ℕ → X, (∀ n, x n ∈ U n) ∧
        ∃ (y : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 y)

/-- Unfolding characterization of `SelectivelySequentiallyFeeblyCompactSpace`. -/
@[simp, grind =] theorem selectivelySequentiallyFeeblyCompactSpace_iff
    {X : Type*} [TopologicalSpace X] :
    SelectivelySequentiallyFeeblyCompactSpace X ↔
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) →
        ∃ x : ℕ → X, (∀ n, x n ∈ U n) ∧
          ∃ (y : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 y) :=
  ⟨fun h ↦ h.exists_strictMono_tendsto, fun h ↦ ⟨h⟩⟩

/-- A space $X$ is *selectively feebly compact* if every sequence of nonempty open sets admits a
selection with a cluster point in $X$. -/
class SelectivelyFeeblyCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every sequence of nonempty open sets admits a selection with a cluster point. -/
  exists_clusterPt :
    ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) →
      ∃ x : ℕ → X, (∀ n, x n ∈ U n) ∧ ∃ y : X, MapClusterPt y atTop x

/-- Unfolding characterization of `SelectivelyFeeblyCompactSpace`. -/
@[simp, grind =] theorem selectivelyFeeblyCompactSpace_iff {X : Type*} [TopologicalSpace X] :
    SelectivelyFeeblyCompactSpace X ↔
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) →
        ∃ x : ℕ → X, (∀ n, x n ∈ U n) ∧ ∃ y : X, MapClusterPt y atTop x :=
  ⟨fun h ↦ h.exists_clusterPt, fun h ↦ ⟨h⟩⟩

/-- A space $X$ is *sequentially feebly compact* if every sequence of nonempty open subsets admits
a point $y \in X$ and a strictly increasing subsequence eventually met by every open neighborhood
of $y$. -/
class SequentiallyFeeblyCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every sequence of nonempty open sets has a subsequence eventually met by every open
  neighborhood of some point. -/
  exists_tendsto_of_open_nonempty :
    ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) →
      ∃ (y : X) (φ : ℕ → ℕ), StrictMono φ ∧
        ∀ W : Set X, IsOpen W → y ∈ W → ∀ᶠ k in atTop, (W ∩ U (φ k)).Nonempty

/-- Unfolding characterization of `SequentiallyFeeblyCompactSpace`. -/
@[simp, grind =] theorem sequentiallyFeeblyCompactSpace_iff {X : Type*} [TopologicalSpace X] :
    SequentiallyFeeblyCompactSpace X ↔
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) →
        ∃ (y : X) (φ : ℕ → ℕ), StrictMono φ ∧
          ∀ W : Set X, IsOpen W → y ∈ W → ∀ᶠ k in atTop, (W ∩ U (φ k)).Nonempty :=
  ⟨fun h ↦ h.exists_tendsto_of_open_nonempty, fun h ↦ ⟨h⟩⟩

end Definitions

/-! ### Lipparini and classical characterizations -/

section LippariniCharacterizations

variable {X : Type*} [TopologicalSpace X]

private lemma forall_open_infinite_inter_iff_forall_mem_closure_iUnion
    (U : ℕ → Set X) (y : X) :
    (∀ W : Set X, IsOpen W → y ∈ W → {n : ℕ | (W ∩ U n).Nonempty}.Infinite) ↔
      ∀ N : ℕ, y ∈ closure (⋃ n ≥ N, U n) := by
  refine ⟨fun h N ↦ mem_closure_iff.mpr fun W hWo hyW ↦ ?_, fun h W hWo hyW hfin ↦ ?_⟩
  · obtain ⟨n, ⟨x, hxW, hxU⟩, hnN⟩ := ((h W hWo hyW).sdiff (finite_lt_nat N)).nonempty
    exact ⟨x, hxW, mem_iUnion₂.mpr ⟨n, Nat.le_of_not_lt hnN, hxU⟩⟩
  · obtain ⟨N, hN⟩ := hfin.bddAbove
    obtain ⟨x, hxW, hxU⟩ := mem_closure_iff.mp (h (N + 1)) W hWo hyW
    obtain ⟨n, hn, hxUn⟩ := mem_iUnion₂.mp hxU
    exact Nat.not_le.mpr hn (hN ⟨x, hxW, hxUn⟩)

/-- A space $X$ is feebly compact iff every sequence of nonempty open sets admits a point whose
every open neighborhood meets infinitely many terms. -/
theorem feeblyCompactSpace_iff_exists_clusterPt_open :
    FeeblyCompactSpace X ↔
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) →
        ∃ y : X, ∀ W : Set X, IsOpen W → y ∈ W → {n : ℕ | (W ∩ U n).Nonempty}.Infinite := by
  refine ⟨fun h U hUo hUne ↦ ?_, fun h ↦ feeblyCompactSpace_iff.mpr fun U hUo hUlf ↦ ?_⟩
  · obtain ⟨y, hy⟩ := feeblyCompactSpace_iff_antitone_open_closure_nonempty.mp h
      (fun n ↦ ⋃ k ≥ n, U k) (fun _ ↦ isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ hUo k)
      (fun n ↦ (hUne n).mono fun _ hx ↦ mem_iUnion₂.mpr ⟨n, le_rfl, hx⟩)
      (fun _ _ hmn _ hx ↦ let ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx;
        mem_iUnion₂.mpr ⟨k, hmn.trans hk, hxk⟩)
    exact ⟨y, (forall_open_infinite_inter_iff_forall_mem_closure_iUnion U y).mpr (mem_iInter.mp hy)⟩
  · by_contra hinf
    change {n : ℕ | (U n).Nonempty}.Infinite at hinf
    let e := hinf.natEmbedding
    obtain ⟨y, hy⟩ := h (U ∘ Subtype.val ∘ e) (fun n ↦ hUo (e n).val) (fun n ↦ (e n).property)
    obtain ⟨t, hty, htfin⟩ := hUlf.comp_injective (Subtype.val_injective.comp e.injective) y
    obtain ⟨W, hWt, hWo, hyW⟩ := mem_nhds_iff.mp hty
    exact hy W hWo hyW (htfin.subset fun _ ⟨x, hxW, hxU⟩ ↦ ⟨x, hxU, hWt hxW⟩)

/-- A space $X$ is feebly compact iff for every sequence $(U_n)$ of nonempty open sets there exists
$y \in X$ lying in $\overline{\bigcup_{n \ge N} U_n}$ for all $N$. -/
theorem feeblyCompactSpace_iff_exists_clusterPt_iUnion_tail :
    FeeblyCompactSpace X ↔
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) →
        ∃ y : X, ∀ N : ℕ, y ∈ closure (⋃ n ≥ N, U n) := by
  rw [feeblyCompactSpace_iff_exists_clusterPt_open]
  exact forall₃_congr fun U _ _ ↦ exists_congr fun y ↦
    forall_open_infinite_inter_iff_forall_mem_closure_iUnion U y

/-- A space $X$ is sequentially feebly compact iff every sequence of nonempty open sets has a
subsequence eventually met by every neighborhood of some point $y \in X$. -/
theorem sequentiallyFeeblyCompactSpace_iff_forall_nhds :
    SequentiallyFeeblyCompactSpace X ↔
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) →
        ∃ (y : X) (φ : ℕ → ℕ), StrictMono φ ∧
          ∀ s ∈ 𝓝 y, ∀ᶠ k in atTop, (s ∩ U (φ k)).Nonempty := by
  rw [sequentiallyFeeblyCompactSpace_iff]
  refine forall₃_congr fun U _ _ ↦ exists₂_congr fun y φ ↦ and_congr_right fun _ ↦
    ⟨fun h s hs ↦ ?_, fun h W hWo hyW ↦ h W (hWo.mem_nhds hyW)⟩
  obtain ⟨W, hWs, hWo, hyW⟩ := mem_nhds_iff.mp hs
  exact (h W hWo hyW).mono fun _ hne ↦ hne.mono (inter_subset_inter_left _ hWs)

/-- **Lipparini's theorem** (separation-free): a space $X$ is sequentially feebly compact iff every
pairwise disjoint sequence of nonempty open subsets admits a point $y \in X$ and a strictly
increasing subsequence eventually met by every open neighborhood of $y$. -/
theorem sequentiallyFeeblyCompactSpace_iff_pairwise_disjoint :
    SequentiallyFeeblyCompactSpace X ↔
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) → Pairwise (Disjoint on U) →
        ∃ (y : X) (φ : ℕ → ℕ), StrictMono φ ∧
          ∀ W : Set X, IsOpen W → y ∈ W → ∀ᶠ k in atTop, (W ∩ U (φ k)).Nonempty := by
  classical
  rw [sequentiallyFeeblyCompactSpace_iff]
  refine ⟨fun h U hUo hUne _ ↦ h U hUo hUne, fun hpd U hUo hUne ↦ ?_⟩
  by_contra hfail
  let Inv : ℕ × Set X × Set ℕ → Prop := fun p ↦
    IsOpen p.2.1 ∧ p.2.1.Nonempty ∧ p.2.1 ⊆ U p.1 ∧ p.2.2.Infinite ∧
      ∀ n ∈ p.2.2, p.1 < n ∧ Disjoint p.2.1 (U n)
  have hstep : ∀ (S : Set ℕ), S.Infinite → ∀ m ∈ S,
      ∃ p : Subtype Inv, p.val.1 = m ∧ p.val.2.2 ⊆ S := fun S hS m _ ↦ by
    obtain ⟨x, hxm⟩ := hUne m
    obtain ⟨ψ, hψ_mono, hψ_mem⟩ := exists_strictMono_of_infinite hS
    have hnot : ¬ ∀ W : Set X, IsOpen W → x ∈ W → ∀ᶠ k in atTop, (W ∩ U (ψ k)).Nonempty :=
      fun hall ↦ hfail ⟨x, ψ, hψ_mono, hall⟩
    push Not at hnot
    obtain ⟨W, hWo, hxW, hfreq⟩ := hnot
    have hdisj : {k : ℕ | Disjoint W (U (ψ k))}.Infinite :=
      (infinite_of_frequently_atTop hfreq).mono fun _ hk ↦ disjoint_iff_inter_eq_empty.mpr hk
    refine ⟨⟨(m, W ∩ U m, (ψ '' {k : ℕ | Disjoint W (U (ψ k))}) \ {n : ℕ | n ≤ m}),
      hWo.inter (hUo m), ⟨x, hxW, hxm⟩, inter_subset_right,
      (hdisj.image hψ_mono.injective.injOn).sdiff (finite_le_nat m),
      by rintro n ⟨⟨k, hk, rfl⟩, hle⟩
         exact ⟨Nat.lt_of_not_ge hle, hk.mono_left inter_subset_left⟩⟩,
      rfl, by rintro _ ⟨⟨k, -, rfl⟩, -⟩; exact hψ_mem k⟩
  let next : Subtype Inv → Subtype Inv := fun p ↦
    (hstep p.val.2.2 p.property.2.2.2.1 p.property.2.2.2.1.nonempty.some
        p.property.2.2.2.1.nonempty.some_mem).choose
  have hnext_mem : ∀ p : Subtype Inv, (next p).val.1 ∈ p.val.2.2 := fun p ↦
    (hstep p.val.2.2 p.property.2.2.2.1 _ p.property.2.2.2.1.nonempty.some_mem).choose_spec.1 ▸
      p.property.2.2.2.1.nonempty.some_mem
  have hnext_sub : ∀ p : Subtype Inv, (next p).val.2.2 ⊆ p.val.2.2 := fun p ↦
    (hstep p.val.2.2 p.property.2.2.2.1 _ p.property.2.2.2.1.nonempty.some_mem).choose_spec.2
  let seq : ℕ → Subtype Inv :=
    Nat.rec (hstep univ infinite_univ 0 (mem_univ 0)).choose fun _ p ↦ next p
  have hseq_sub : ∀ {i j}, i ≤ j → (seq j).val.2.2 ⊆ (seq i).val.2.2 := fun {i j} hij ↦ by
    induction hij with
    | refl => exact Subset.rfl
    | step _ ih => exact (hnext_sub _).trans ih
  have hseq_mem : ∀ {i j}, i < j → (seq j).val.1 ∈ (seq i).val.2.2 := fun {i j} hij ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    exact hseq_sub (Nat.le_add_right i k) (hnext_mem (seq (i + k)))
  have hm_mono : StrictMono fun k ↦ (seq k).val.1 :=
    fun i j hij ↦ ((seq i).property.2.2.2.2 (seq j).val.1 (hseq_mem hij)).1
  have hV_disj : Pairwise (Disjoint on fun k ↦ (seq k).val.2.1) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ((seq i).property.2.2.2.2 (seq j).val.1 (hseq_mem hlt)).2.mono_right
        (seq j).property.2.2.1
    · exact (((seq j).property.2.2.2.2 (seq i).val.1 (hseq_mem hgt)).2.mono_right
        (seq i).property.2.2.1).symm
  obtain ⟨y, ψ, hψ_mono, hy⟩ :=
    hpd (fun k ↦ (seq k).val.2.1) (fun k ↦ (seq k).property.1) (fun k ↦
        (seq k).property.2.1) hV_disj
  exact hfail ⟨y, (fun k ↦ (seq k).val.1) ∘ ψ, hm_mono.comp hψ_mono, fun W hWo hyW ↦
    (hy W hWo hyW).mono fun k hne ↦ hne.mono (inter_subset_inter_right _ (seq
        (ψ k)).property.2.2.1)⟩

end LippariniCharacterizations

/-! ### Classical implication hierarchy -/

section ClassicalHierarchy

variable {X : Type*} [TopologicalSpace X]

private lemma exists_strictMono_comp_of_unbounded {idx : ℕ → ℕ}
    (hunb : ∀ B : ℕ, ∃ k : ℕ, B < idx k) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ StrictMono (idx ∘ r) := by
  classical
  have hstep : ∀ n : ℕ, ∃ m : ℕ, n < m ∧ idx n < idx m := fun n ↦ by
    obtain ⟨m, hm⟩ := hunb (max (idx n) ((Finset.range (n + 1)).sup idx))
    refine ⟨m, ?_, lt_of_le_of_lt (le_max_left _ _) hm⟩
    by_contra hle
    exact not_lt_of_ge ((Finset.le_sup
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle)))).trans (le_max_right _ _)) hm
  let r : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (hstep prev).choose
  exact ⟨r, strictMono_nat_of_lt_succ fun k ↦ (hstep (r k)).choose_spec.1,
    strictMono_nat_of_lt_succ fun k ↦ (hstep (r k)).choose_spec.2⟩

private lemma exists_subseq_mem_tendsto_of_finite_closure [FrechetUrysohnSpace X]
    {U : ℕ → Set X} {y : X}
    (hy : ∀ W : Set X, IsOpen W → y ∈ W → {n : ℕ | (W ∩ U n).Nonempty}.Infinite)
    (hfin : {n : ℕ | y ∈ closure (U n)}.Finite) :
    ∃ (w : ℕ → X) (φ : ℕ → ℕ),
      StrictMono φ ∧ (∀ k, w k ∈ U (φ k)) ∧ Tendsto w atTop (𝓝 y) := by
  classical
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨z, hzT, hzlim⟩ := FrechetUrysohnSpace.closure_subset_seqClosure _
    ((forall_open_infinite_inter_iff_forall_mem_closure_iUnion U y).mp hy (M + 1))
  have hex : ∀ k, ∃ n, M + 1 ≤ n ∧ z k ∈ U n := fun k ↦
    let ⟨n, hn, hmem⟩ := mem_iUnion₂.mp (hzT k); ⟨n, hn, hmem⟩
  choose idx hidx_ge hidx_mem using hex
  have hfiber_fin : ∀ m : ℕ, {k : ℕ | idx k = m}.Finite := fun m ↦ by
    by_cases hm : m ≤ M
    · exact finite_empty.subset fun k (hk : idx k = m) ↦ by have := hidx_ge k; omega
    · obtain ⟨K, hK⟩ := eventually_atTop.mp
        (hzlim.eventually (isClosed_closure.isOpen_compl.mem_nhds fun hcl ↦ hm (hM hcl)))
      refine (finite_lt_nat K).subset fun k (hk : idx k = m) ↦ ?_
      by_contra hge; exact hK k (not_lt.mp hge) (subset_closure (hk ▸ hidx_mem k))
  have hunb : ∀ B : ℕ, ∃ k : ℕ, B < idx k := fun B ↦ by
    by_contra hle; push Not at hle
    exact infinite_univ (((Finset.range (B + 1)).finite_toSet.biUnion fun m _ ↦
      hfiber_fin m).subset fun k _ ↦
        mem_iUnion₂.mpr ⟨idx k, Finset.mem_range.mpr (Nat.lt_succ_of_le (hle k)), rfl⟩)
  obtain ⟨r, hr_mono, hφ_mono⟩ := exists_strictMono_comp_of_unbounded hunb
  exact ⟨z ∘ r, idx ∘ r, hφ_mono, fun k ↦ hidx_mem (r k), hzlim.comp hr_mono.tendsto_atTop⟩

/-- Every compact space is $\omega$-bounded. -/
theorem CompactSpace.toOmegaBoundedSpace [CompactSpace X] : OmegaBoundedSpace X :=
  ⟨fun _ _ ↦ isClosed_closure.isCompact⟩

/-- Every $\omega$-bounded space is totally countably compact. -/
theorem OmegaBoundedSpace.toTotallyCountablyCompactSpace [OmegaBoundedSpace X] :
    TotallyCountablyCompactSpace X :=
  ⟨fun u ↦ ⟨id, strictMono_id,
    OmegaBoundedSpace.isCompact_closure_of_countable _ (countable_range u)⟩⟩

/-- Every $\omega$-bounded space is feebly $\omega$-bounded. -/
theorem OmegaBoundedSpace.toFeeblyOmegaBoundedSpace [OmegaBoundedSpace X] :
    FeeblyOmegaBoundedSpace X := ⟨fun U _ hUne ↦ by
  choose x hx using hUne
  exact ⟨closure (range x), OmegaBoundedSpace.isCompact_closure_of_countable _ (countable_range x),
    fun n ↦ ⟨x n, subset_closure (mem_range_self n), hx n⟩⟩⟩

/-- Every Hausdorff sequentially compact space is totally countably compact. -/
theorem SeqCompactSpace.toTotallyCountablyCompactSpace [T2Space X] [SeqCompactSpace X] :
    TotallyCountablyCompactSpace X := ⟨fun u ↦ by
  obtain ⟨y, -, φ, hφ, hlim⟩ := isSeqCompact_univ (fun n ↦ mem_univ (u n))
  have hK : IsCompact (insert y (range (u ∘ φ))) := hlim.isCompact_insert_range
  exact ⟨φ, hφ, hK.of_isClosed_subset isClosed_closure
    (closure_minimal (subset_insert y _) hK.isClosed)⟩⟩

/-- Every totally countably compact space is countably compact (with no separation axioms). -/
theorem TotallyCountablyCompactSpace.toCountablyCompactSpace [TotallyCountablyCompactSpace X] :
    CountablyCompactSpace X := by
  classical
  rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_countable_open_cover]
  intro U hUo hcov; by_contra hnofin; push Not at hnofin
  have hex : ∀ n : ℕ, ∃ x : X, x ∉ ⋃ k ∈ Finset.range (n + 1), U k := fun n ↦
    let ⟨x, _, hx⟩ := not_subset.mp (hnofin (Finset.range (n + 1))); ⟨x, hx⟩
  choose x hx using hex
  obtain ⟨φ, hφ, hK⟩ :=
    TotallyCountablyCompactSpace.exists_strictMono_isCompact_closure x
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo ((subset_univ _).trans hcov)
  obtain ⟨n, hnt, hxn⟩ := mem_iUnion₂.mp (ht (subset_closure (mem_range_self (t.sup id))))
  exact hx (φ (t.sup id)) (mem_iUnion₂.mpr
    ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hnt).trans (hφ.id_le _))),
      hxn⟩)

/-- Every sequentially compact space is selectively sequentially feebly compact. -/
theorem SeqCompactSpace.toSelectivelySequentiallyFeeblyCompactSpace [SeqCompactSpace X] :
    SelectivelySequentiallyFeeblyCompactSpace X := ⟨fun U _ hUne ↦ by
  choose x hx using hUne
  obtain ⟨y, -, φ, hφ, hlim⟩ := isSeqCompact_univ (fun n ↦ mem_univ (x n))
  exact ⟨x, hx, y, φ, hφ, hlim⟩⟩

/-- Every countably compact space is countably pracompact. -/
theorem CountablyCompactSpace.toCountablyPracompactSpace [CountablyCompactSpace X] :
    CountablyPracompactSpace X :=
  ⟨univ, dense_univ,
    CountablyCompactSpace.isCountablyCompact_univ.isLimitPointCompact.isRelLimitPointCompact⟩

/-- Every countably compact space is selectively feebly compact. -/
theorem CountablyCompactSpace.toSelectivelyFeeblyCompactSpace [CountablyCompactSpace X] :
    SelectivelyFeeblyCompactSpace X := ⟨fun U _ hUne ↦ by
  choose x hx using hUne
  obtain ⟨y, -, hy⟩ := CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt x
    (Eventually.of_forall fun _ ↦ mem_univ _)
  exact ⟨x, hx, y, hy⟩⟩

/-- Every $T_1$ countably pracompact space is selectively feebly compact. -/
theorem CountablyPracompactSpace.toSelectivelyFeeblyCompactSpace [T1Space X]
    [CountablyPracompactSpace X] : SelectivelyFeeblyCompactSpace X := by
  classical
  obtain ⟨D, hD_dense, hD_rel⟩ :=
    CountablyPracompactSpace.exists_dense_isRelLimitPointCompact (X := X)
  refine ⟨fun U hUo hUne ↦ ?_⟩
  choose x hxU hxD using fun n ↦ hD_dense.inter_open_nonempty (U n) (hUo n) (hUne n)
  refine ⟨x, hxU, ?_⟩
  by_cases hfin : (range x).Finite
  · obtain ⟨y, hpre⟩ := exists_infinite_preimage_of_finite_range hfin
    exact ⟨y, mapClusterPt_iff_frequently.mpr fun s hs ↦ (frequently_atTop_of_infinite hpre).mono
      fun _ hxn ↦ (mem_singleton_iff.mp hxn).symm ▸ mem_of_mem_nhds hs⟩
  · obtain ⟨y, hy⟩ := hD_rel (range x) (range_subset_iff.mpr hxD) hfin
    exact ⟨y, mapClusterPt_iff_frequently.mpr fun s hs ↦ frequently_atTop_of_infinite <|
      infinite_preimage_of_inter_range_infinite (Set.Infinite.of_accPt (AccPt.nhds_inter hy hs))⟩

/-- Every feebly $\omega$-bounded space is selectively feebly compact. -/
theorem FeeblyOmegaBoundedSpace.toSelectivelyFeeblyCompactSpace [FeeblyOmegaBoundedSpace X] :
    SelectivelyFeeblyCompactSpace X := ⟨fun U hUo hUne ↦ by
  obtain ⟨K, hK, hKU⟩ := FeeblyOmegaBoundedSpace.exists_isCompact_inter_nonempty U hUo hUne
  choose x hxK hxU using hKU
  obtain ⟨y, -, hy⟩ := hK.isCountablyCompact.seq_clusterPt x (Eventually.of_forall hxK)
  exact ⟨x, hxU, y, hy⟩⟩

/-- Every selectively sequentially feebly compact space is selectively feebly compact. -/
theorem SelectivelySequentiallyFeeblyCompactSpace.toSelectivelyFeeblyCompactSpace
    [SelectivelySequentiallyFeeblyCompactSpace X] : SelectivelyFeeblyCompactSpace X :=
  ⟨fun U hUo hUne ↦ by
    obtain ⟨x, hxU, y, φ, hφ, hlim⟩ :=
      SelectivelySequentiallyFeeblyCompactSpace.exists_strictMono_tendsto U hUo hUne
    refine ⟨x, hxU, y, mapClusterPt_iff_frequently.mpr fun s hs ↦ ?_⟩
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim.eventually hs)
    exact frequently_atTop.mpr fun N ↦
      ⟨φ (max K N), (le_max_right K N).trans (hφ.id_le _), hK _ (le_max_left K N)⟩⟩

/-- Every selectively sequentially feebly compact space is sequentially feebly compact. -/
theorem SelectivelySequentiallyFeeblyCompactSpace.toSequentiallyFeeblyCompactSpace
    [SelectivelySequentiallyFeeblyCompactSpace X] : SequentiallyFeeblyCompactSpace X :=
  ⟨fun U hUo hUne ↦ by
    obtain ⟨x, hxU, y, φ, hφ, hlim⟩ :=
      SelectivelySequentiallyFeeblyCompactSpace.exists_strictMono_tendsto U hUo hUne
    exact ⟨y, φ, hφ, fun W hWo hyW ↦
      (hlim.eventually (hWo.mem_nhds hyW)).mono fun k hxk ↦ ⟨x (φ k), hxk, hxU (φ k)⟩⟩⟩

/-- Every selectively feebly compact space is feebly compact. -/
theorem SelectivelyFeeblyCompactSpace.toFeeblyCompactSpace [SelectivelyFeeblyCompactSpace X] :
    FeeblyCompactSpace X := feeblyCompactSpace_iff_exists_clusterPt_open.mpr fun U hUo hUne ↦ by
  obtain ⟨x, hxU, y, hy⟩ := SelectivelyFeeblyCompactSpace.exists_clusterPt U hUo hUne
  exact ⟨y, fun W hWo hyW ↦
    (infinite_of_frequently_atTop (mapClusterPt_iff_frequently.mp hy W (hWo.mem_nhds hyW))).mono
      fun n hxn ↦ ⟨x n, hxn, hxU n⟩⟩

/-- Every sequentially feebly compact space is feebly compact. -/
theorem SequentiallyFeeblyCompactSpace.toFeeblyCompactSpace [SequentiallyFeeblyCompactSpace X] :
    FeeblyCompactSpace X := feeblyCompactSpace_iff_exists_clusterPt_open.mpr fun U hUo hUne ↦ by
  obtain ⟨y, φ, hφ, hy⟩ := SequentiallyFeeblyCompactSpace.exists_tendsto_of_open_nonempty U hUo hUne
  refine ⟨y, fun W hWo hyW ↦ ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hy W hWo hyW)
  exact ((Set.Ici_infinite K).image hφ.injective.injOn).mono (by
    rintro _ ⟨k, hk, rfl⟩; exact hK k hk)

/-- Every sequential countably compact space is sequentially compact (with no separation axioms). -/
theorem seqCompactSpace_of_sequentialSpace_countablyCompactSpace
    [SequentialSpace X] [CountablyCompactSpace X] : SeqCompactSpace X := by
  classical
  refine ⟨fun u _ ↦ ?_⟩
  by_contra hfail
  let E : ℕ → Set X := fun n ↦ ⋃ k ≥ n, closure ({u k} : Set X)
  have hE_seq : ∀ n, IsSeqClosed (E n) := fun n v z hv hlim ↦ by
    have hex : ∀ m, ∃ k, n ≤ k ∧ v m ∈ closure ({u k} : Set X) := fun m ↦
      let ⟨k, hk, hmem⟩ := mem_iUnion₂.mp (hv m); ⟨k, hk, hmem⟩
    choose k hk_ge hk_mem using hex
    by_cases hbdd : ∃ M : ℕ, ∀ m, k m ≤ M
    · obtain ⟨M, hM⟩ := hbdd
      obtain ⟨k₀, hpre⟩ := exists_infinite_preimage_of_finite_range
        ((finite_le_nat M).subset (range_subset_iff.mpr hM))
      obtain ⟨m₀, hm₀⟩ := hpre.nonempty
      have hfreq : ∃ᶠ m in atTop, v m ∈ closure ({u k₀} : Set X) :=
        (frequently_atTop_of_infinite hpre).mono fun m hkm ↦ (mem_singleton_iff.mp hkm) ▸ hk_mem m
      exact mem_iUnion₂.mpr ⟨k₀, (mem_singleton_iff.mp hm₀) ▸ hk_ge m₀,
        isClosed_closure.mem_of_frequently_of_tendsto hfreq hlim⟩
    · push Not at hbdd
      obtain ⟨r, hr_mono, hφ_mono⟩ := exists_strictMono_comp_of_unbounded hbdd
      refine False.elim (hfail ⟨z, mem_univ z, k ∘ r, hφ_mono, tendsto_nhds.mpr fun W hWo hzW ↦ ?_⟩)
      filter_upwards [(hlim.comp hr_mono.tendsto_atTop).eventually (hWo.mem_nhds hzW)] with j hj
      obtain ⟨w, hwW, hw_sing⟩ := mem_closure_iff.mp (hk_mem (r j)) W hWo hj
      exact mem_preimage.mpr ((mem_singleton_iff.mp hw_sing : w = (u ∘ k ∘ r) j) ▸ hwW)
  obtain ⟨z, hz⟩ := countablyCompactSpace_iff_nested_closed_iInter_nonempty.mp inferInstance E
    (fun n ↦ ⟨u n, mem_iUnion₂.mpr ⟨n, le_rfl, subset_closure (mem_singleton (u n))⟩⟩)
    (fun n ↦ (hE_seq n).isClosed)
    (fun n _ hx ↦ let ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx;
      mem_iUnion₂.mpr ⟨k, (Nat.le_succ n).trans hk, hxk⟩)
  have hstep : ∀ n, ∃ k, n ≤ k ∧ z ∈ closure ({u k} : Set X) := fun n ↦
    let ⟨k, hk, hmem⟩ := mem_iUnion₂.mp (mem_iInter.mp hz n); ⟨k, hk, hmem⟩
  let φ : ℕ → ℕ := Nat.rec (hstep 0).choose fun _ prev ↦ (hstep (prev + 1)).choose
  have hφ_cl : ∀ j, z ∈ closure ({u (φ j)} : Set X) := fun j ↦ by
    cases j with
    | zero => exact (hstep 0).choose_spec.2
    | succ j => exact (hstep (φ j + 1)).choose_spec.2
  refine hfail ⟨z, mem_univ z, φ,
    strictMono_nat_of_lt_succ fun j ↦ Nat.lt_of_succ_le (hstep (φ j + 1)).choose_spec.1,
    tendsto_nhds.mpr fun W hWo hzW ↦ Eventually.of_forall fun j ↦ ?_⟩
  obtain ⟨w, hwW, hw_sing⟩ := mem_closure_iff.mp (hφ_cl j) W hWo hzW
  exact (mem_singleton_iff.mp hw_sing : w = (u ∘ φ) j) ▸ hwW

/-- Every $T_3$ scattered countably compact space is sequentially compact. -/
theorem seqCompactSpace_of_t3Space_isScatteredSpace_countablyCompactSpace
    [T3Space X] [CountablyCompactSpace X] (hs : TopologicalSpace.IsScatteredSpace X) :
    SeqCompactSpace X := by
  classical
  refine ⟨fun u _ ↦ ?_⟩
  let C : Set X := {y : X | MapClusterPt y atTop u}
  have hC_ne : C.Nonempty := by
    obtain ⟨y, -, hy⟩ := CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt u
      (Eventually.of_forall fun _ ↦ mem_univ _)
    exact ⟨y, hy⟩
  obtain ⟨y, hyC, U, hUo, hUC⟩ := hs C hC_ne
  obtain ⟨F, hFy, hFc, hFU⟩ :=
    exists_mem_nhds_isClosed_subset (hUo.mem_nhds (hUC.symm ▸ mem_singleton y : y ∈ U ∩ C).1)
  have hclV : closure (interior F) ⊆ U :=
    (closure_mono interior_subset).trans (hFc.closure_eq.le.trans hFU)
  have hV_nhds : interior F ∈ 𝓝 y := isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hFy)
  obtain ⟨φ, hφ_mono, hφ_mem⟩ := exists_strictMono_of_infinite <|
    infinite_of_frequently_atTop (mapClusterPt_iff_frequently.mp hyC _ hV_nhds)
  refine ⟨y, mem_univ y, φ, hφ_mono, tendsto_nhds.mpr fun W hWo hyW ↦ ?_⟩
  by_contra hnot
  obtain ⟨ψ, hψ_mono, hψ_mem⟩ :=
    exists_strictMono_of_infinite (infinite_of_frequently_atTop (not_eventually.mp hnot))
  obtain ⟨z, -, hz⟩ := CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt
    (u ∘ φ ∘ ψ) (Eventually.of_forall fun _ ↦ mem_univ _)
  have hz_clV : z ∈ closure (interior F) := mem_closure_iff.mpr fun O hOo hzO ↦
    let ⟨j, _, hj⟩ := frequently_atTop.mp (mapClusterPt_iff_frequently.mp hz O (hOo.mem_nhds hzO)) 0
    ⟨u (φ (ψ j)), hj, hφ_mem (ψ j)⟩
  have hz_notW : z ∉ W := fun hzW ↦
    let ⟨j, _, hj⟩ := frequently_atTop.mp (mapClusterPt_iff_frequently.mp hz W (hWo.mem_nhds hzW)) 0
    hψ_mem j hj
  have hzC : z ∈ C := mapClusterPt_iff_frequently.mpr fun s hs ↦
    frequently_atTop.mpr fun N ↦
      let ⟨j, hjN, hj⟩ := frequently_atTop.mp (mapClusterPt_iff_frequently.mp hz s hs) N
      ⟨φ (ψ j), hjN.trans ((hφ_mono.comp hψ_mono).id_le j), hj⟩
  exact hz_notW ((mem_singleton_iff.mp (hUC ▸ ⟨hclV hz_clV, hzC⟩) : z = y) ▸ hyW)

/-- Every compactly generated Hausdorff countably compact space (a countably compact $k$-space) is
totally countably compact. -/
theorem TotallyCountablyCompactSpace.of_compactlyGenerated_t2
    [T2Space X] [CompactlyGeneratedSpace X] [CountablyCompactSpace X] :
    TotallyCountablyCompactSpace X :=
  totallyCountablyCompactSpace_iff_exists_isCompact_infinite_inter_of_t2.mpr fun A hA ↦ by
    by_contra hno; push Not at hno
    obtain ⟨a, -, ha⟩ :=
      CountablyCompactSpace.isCountablyCompact_univ.exists_accPt_of_infinite (subset_univ A) hA
    let S : Set X := A \ {a}
    have hS_closed : IsClosed S := CompactlyGeneratedSpace.isClosed fun K hK ↦
      ((hno K hK).subset (show S ∩ K ⊆ K ∩ A from fun _ hx ↦ ⟨hx.2, hx.1.1⟩)).isClosed
    have ha_cl : a ∈ closure S := mem_closure_iff_nhds.mpr fun U hU ↦
      let ⟨y, ⟨hyU, hyA⟩, hyne⟩ := accPt_iff_nhds.mp ha U hU; ⟨y, hyU, ⟨hyA, hyne⟩⟩
    exact (hS_closed.closure_eq ▸ ha_cl : a ∈ S).2 rfl

/-- Every Fréchet--Urysohn feebly compact space is sequentially feebly compact. -/
theorem sequentiallyFeeblyCompactSpace_of_frechetUrysohnSpace_feeblyCompactSpace
    [FrechetUrysohnSpace X] [FeeblyCompactSpace X] : SequentiallyFeeblyCompactSpace X := by
  classical
  refine ⟨fun U hUo hUne ↦ ?_⟩
  obtain ⟨y, hy⟩ := feeblyCompactSpace_iff_exists_clusterPt_open.mp inferInstance U hUo hUne
  by_cases hinf : {n : ℕ | y ∈ closure (U n)}.Infinite
  · obtain ⟨φ, hφ, hmem⟩ := exists_strictMono_of_infinite hinf
    exact ⟨y, φ, hφ, fun W hWo hyW ↦
      Eventually.of_forall fun k ↦ mem_closure_iff.mp (hmem k) W hWo hyW⟩
  · obtain ⟨w, φ, hφ, hwU, hwlim⟩ :=
      exists_subseq_mem_tendsto_of_finite_closure hy (not_infinite.mp hinf)
    exact ⟨y, φ, hφ, fun W hWo hyW ↦
      (hwlim.eventually (hWo.mem_nhds hyW)).mono fun k hwk ↦ ⟨w k, hwk, hwU k⟩⟩

/-- Every Fréchet--Urysohn quasiregular feebly compact space is selectively sequentially feebly
compact. -/
theorem SelectivelySequentiallyFeeblyCompactSpace.of_frechetUrysohn_isQuasiregular
    [FrechetUrysohnSpace X] [FeeblyCompactSpace X] (hq : TopologicalSpace.IsQuasiregularSpace X) :
    SelectivelySequentiallyFeeblyCompactSpace X := by
  classical
  refine ⟨fun U hUo hUne ↦ ?_⟩
  choose V hVo hVne hVcl using fun n ↦ hq (U n) (hUo n) (hUne n)
  obtain ⟨y, hy⟩ := feeblyCompactSpace_iff_exists_clusterPt_open.mp inferInstance V hVo hVne
  by_cases hinf : {n : ℕ | y ∈ closure (V n)}.Infinite
  · obtain ⟨φ, hφ, hmem⟩ := exists_strictMono_of_infinite hinf
    let x : ℕ → X := fun n ↦ if y ∈ U n then y else (hUne n).some
    refine ⟨x, fun n ↦ by dsimp only [x]; split_ifs with h; exacts [h, (hUne n).some_mem],
      y, φ, hφ, ?_⟩
    have hconst : x ∘ φ = fun _ ↦ y := funext fun k ↦ by
      have hyU : y ∈ U (φ k) := hVcl (φ k) (hmem k); simp [x, hyU]
    exact hconst.symm ▸ tendsto_const_nhds
  · obtain ⟨w, φ, hφ, hwV, hwlim⟩ :=
      exists_subseq_mem_tendsto_of_finite_closure hy (not_infinite.mp hinf)
    let x : ℕ → X := fun n ↦ if h : ∃ k, φ k = n then w h.choose else (hUne n).some
    refine ⟨x, fun n ↦ ?_, y, φ, hφ, ?_⟩
    · dsimp only [x]; split_ifs with h
      · exact hVcl n (subset_closure (by simpa [h.choose_spec] using hwV h.choose))
      · exact (hUne n).some_mem
    · have hcomp : x ∘ φ = w := funext fun j ↦ by
        have hex : ∃ k, φ k = φ j := ⟨j, rfl⟩
        have hch : hex.choose = j := hφ.injective hex.choose_spec
        simp [x, hex, hch]
      exact hcomp.symm ▸ hwlim

end ClassicalHierarchy

/-! ### Permanence properties -/

section Permanence

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Continuous maps with dense range preserve feeble $\omega$-boundedness. -/
theorem FeeblyOmegaBoundedSpace.of_denseRange [FeeblyOmegaBoundedSpace Y] {f : Y → X}
    (hcont : Continuous f) (hdense : DenseRange f) : FeeblyOmegaBoundedSpace X :=
  ⟨fun U hUo hUne ↦ by
    obtain ⟨K, hK, hKU⟩ := FeeblyOmegaBoundedSpace.exists_isCompact_inter_nonempty
      (fun n ↦ f ⁻¹' U n) (fun n ↦ (hUo n).preimage hcont)
      (fun n ↦ hdense.exists_mem_open (hUo n) (hUne n))
    exact ⟨f '' K, hK.image hcont, fun n ↦ let ⟨y, hyK, hyU⟩ := hKU n; ⟨f y, ⟨y, hyK, rfl⟩, hyU⟩⟩⟩

/-- Continuous maps with dense range preserve selective sequential feeble compactness. -/
theorem SelectivelySequentiallyFeeblyCompactSpace.of_denseRange
    [SelectivelySequentiallyFeeblyCompactSpace Y] {f : Y → X} (hcont : Continuous f)
    (hdense : DenseRange f) : SelectivelySequentiallyFeeblyCompactSpace X :=
  ⟨fun U hUo hUne ↦ by
    obtain ⟨y, hyU, a, φ, hφ, hlim⟩ :=
      SelectivelySequentiallyFeeblyCompactSpace.exists_strictMono_tendsto (fun n ↦ f ⁻¹' U n)
        (fun n ↦ (hUo n).preimage hcont) (fun n ↦ hdense.exists_mem_open (hUo n) (hUne n))
    exact ⟨f ∘ y, hyU, f a, φ, hφ, (hcont.tendsto a).comp hlim⟩⟩

/-- Continuous maps with dense range preserve selective feeble compactness. -/
theorem SelectivelyFeeblyCompactSpace.of_denseRange [SelectivelyFeeblyCompactSpace Y]
    {f : Y → X} (hcont : Continuous f) (hdense : DenseRange f) :
    SelectivelyFeeblyCompactSpace X := ⟨fun U hUo hUne ↦ by
  obtain ⟨y, hyU, a, ha⟩ := SelectivelyFeeblyCompactSpace.exists_clusterPt (fun n ↦ f ⁻¹' U n)
    (fun n ↦ (hUo n).preimage hcont) (fun n ↦ hdense.exists_mem_open (hUo n) (hUne n))
  exact ⟨f ∘ y, hyU, f a, mapClusterPt_iff_frequently.mpr fun s hs ↦
    mapClusterPt_iff_frequently.mp ha (f ⁻¹' s) (hcont.continuousAt.preimage_mem_nhds hs)⟩⟩

/-- Continuous maps with dense range preserve sequential feeble compactness. -/
theorem SequentiallyFeeblyCompactSpace.of_denseRange [SequentiallyFeeblyCompactSpace Y]
    {f : Y → X} (hcont : Continuous f) (hdense : DenseRange f) :
    SequentiallyFeeblyCompactSpace X := ⟨fun U hUo hUne ↦ by
  obtain ⟨a, φ, hφ, ha⟩ := SequentiallyFeeblyCompactSpace.exists_tendsto_of_open_nonempty
    (fun n ↦ f ⁻¹' U n) (fun n ↦ (hUo n).preimage hcont)
    (fun n ↦ hdense.exists_mem_open (hUo n) (hUne n))
  exact ⟨f a, φ, hφ, fun W hWo hfaW ↦
    (ha (f ⁻¹' W) (hWo.preimage hcont) hfaW).mono fun _ ⟨y, hyW, hyU⟩ ↦ ⟨f y, hyW, hyU⟩⟩⟩

/-- Continuous maps with dense range preserve feeble compactness. -/
theorem FeeblyCompactSpace.of_denseRange [FeeblyCompactSpace Y] {f : Y → X}
    (hcont : Continuous f) (hdense : DenseRange f) : FeeblyCompactSpace X :=
  feeblyCompactSpace_iff.mpr fun U hUo hUlf ↦
    (FeeblyCompactSpace.finite_nonempty_of_locallyFinite_nat (fun n ↦ f ⁻¹' U n)
      (fun n ↦ (hUo n).preimage hcont) (hUlf.preimage_continuous hcont)).subset
      fun n hne ↦ hdense.exists_mem_open (hUo n) hne

/-- Dense embeddings preserve countable pracompactness (with no separation axioms). -/
theorem CountablyPracompactSpace.of_isDenseEmbedding [CountablyPracompactSpace Y] {f : Y → X}
    (hf : IsDenseEmbedding f) : CountablyPracompactSpace X := by
  obtain ⟨D, hD_dense, hD_rel⟩ :=
    CountablyPracompactSpace.exists_dense_isRelLimitPointCompact (X := Y)
  refine ⟨f '' D, hf.dense_image.mpr hD_dense, fun B hBD hBinf ↦ ?_⟩
  have hpre_img : f '' (f ⁻¹' B ∩ D) = B := by rw [image_preimage_inter, inter_eq_left.mpr hBD]
  obtain ⟨a, ha⟩ := hD_rel (f ⁻¹' B ∩ D) inter_subset_right
    (fun hfin ↦ hBinf (hpre_img ▸ hfin.image f))
  refine ⟨f a, accPt_iff_nhds.mpr fun U hU ↦ ?_⟩
  obtain ⟨y, ⟨hyU, hyB, _⟩, hyne⟩ :=
    accPt_iff_nhds.mp ha (f ⁻¹' U) (hf.continuous.continuousAt.preimage_mem_nhds hU)
  exact ⟨f y, ⟨hyU, hyB⟩, hf.injective.ne hyne⟩

/-- A space containing a dense countably pracompact subspace is countably pracompact. -/
theorem CountablyPracompactSpace.of_dense {s : Set X} (hs : Dense s)
    [CountablyPracompactSpace s] : CountablyPracompactSpace X :=
  CountablyPracompactSpace.of_isDenseEmbedding ({ Topology.IsEmbedding.subtypeVal with
    dense := by simpa [DenseRange] using hs } : IsDenseEmbedding ((↑) : s → X))

/-- Continuous surjections onto Hausdorff spaces preserve $\omega$-boundedness. -/
theorem OmegaBoundedSpace.of_surjective [T2Space X] [OmegaBoundedSpace Y] {f : Y → X}
    (hcont : Continuous f) (hf : Surjective f) : OmegaBoundedSpace X := ⟨fun A hA ↦ by
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  have hK : IsCompact (f '' closure (g '' A)) :=
    (OmegaBoundedSpace.isCompact_closure_of_countable (g '' A) (hA.image g)).image hcont
  exact hK.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hxA ↦ ⟨g x, subset_closure ⟨x, hxA, rfl⟩, hg x⟩) hK.isClosed)⟩

/-- Continuous surjections onto a Hausdorff space preserve total countable compactness. -/
theorem TotallyCountablyCompactSpace.of_surjective [T2Space X] [TotallyCountablyCompactSpace Y]
    {f : Y → X} (hcont : Continuous f) (hf : Surjective f) : TotallyCountablyCompactSpace X :=
  ⟨fun u ↦ by
    choose v hv using fun n ↦ hf (u n)
    obtain ⟨φ, hφ, hK⟩ := TotallyCountablyCompactSpace.exists_strictMono_isCompact_closure v
    have himg : IsCompact (f '' closure (range (v ∘ φ))) := hK.image hcont
    exact ⟨φ, hφ, himg.of_isClosed_subset isClosed_closure (closure_minimal
      (range_subset_iff.mpr fun k ↦ ⟨v (φ k), subset_closure (mem_range_self k), hv (φ k)⟩)
      himg.isClosed)⟩⟩

/-- Continuous surjections from a $T_1$ space preserve countable pracompactness (with no separation
axioms on the codomain). -/
theorem CountablyPracompactSpace.of_surjective [T1Space Y] [CountablyPracompactSpace Y]
    {f : Y → X} (hcont : Continuous f) (hf : Surjective f) : CountablyPracompactSpace X := by
  obtain ⟨D, hD_dense, hD_rel⟩ :=
    CountablyPracompactSpace.exists_dense_isRelLimitPointCompact (X := Y)
  have hfD_dense : Dense (f '' D) := dense_iff_inter_open.mpr fun U hUo ⟨x, hxU⟩ ↦ by
    obtain ⟨y, rfl⟩ := hf x
    obtain ⟨d, hdU, hdD⟩ := hD_dense.inter_open_nonempty (f ⁻¹' U) (hUo.preimage hcont) ⟨y, hxU⟩
    exact ⟨f d, hdU, mem_image_of_mem f hdD⟩
  refine ⟨f '' D, hfD_dense, fun B hBD hBinf ↦ ?_⟩
  choose g hgD hgf using fun b : B ↦ hBD b.property
  have hfA : f '' range g = B := by
    ext x; exact ⟨fun ⟨_, ⟨b, rfl⟩, hx⟩ ↦ hx ▸ hgf b ▸ b.property,
      fun hxB ↦ ⟨g ⟨x, hxB⟩, mem_range_self _, hgf ⟨x, hxB⟩⟩⟩
  have hf_injOn : InjOn f (range g) := by
    rintro _ ⟨b₁, rfl⟩ _ ⟨b₂, rfl⟩ heq
    rw [show b₁ = b₂ from Subtype.ext (by rwa [hgf b₁, hgf b₂] at heq)]
  obtain ⟨a, ha⟩ := hD_rel (range g) (range_subset_iff.mpr hgD)
    (fun hfin ↦ hBinf (hfA ▸ hfin.image f))
  refine ⟨f a, accPt_iff_nhds.mpr fun U hU ↦ ?_⟩
  have hinf_img : (f '' (f ⁻¹' U ∩ range g)).Infinite :=
    (Set.Infinite.of_accPt (AccPt.nhds_inter ha (hcont.continuousAt.preimage_mem_nhds hU))).image
      (hf_injOn.mono inter_subset_right)
  have hsub : f '' (f ⁻¹' U ∩ range g) ⊆ U ∩ B := fun _ ⟨y, ⟨hyU, hyA⟩, hy⟩ ↦
    hy ▸ ⟨hyU, hfA ▸ mem_image_of_mem f hyA⟩
  exact ((hinf_img.mono hsub).sdiff (finite_singleton (f a))).nonempty

/-- Continuous surjections preserve feeble $\omega$-boundedness. -/
theorem FeeblyOmegaBoundedSpace.of_surjective [FeeblyOmegaBoundedSpace Y] {f : Y → X}
    (hcont : Continuous f) (hf : Surjective f) : FeeblyOmegaBoundedSpace X :=
  of_denseRange hcont hf.denseRange

/-- Continuous surjections preserve selective sequential feeble compactness. -/
theorem SelectivelySequentiallyFeeblyCompactSpace.of_surjective
    [SelectivelySequentiallyFeeblyCompactSpace Y] {f : Y → X} (hcont : Continuous f)
    (hf : Surjective f) : SelectivelySequentiallyFeeblyCompactSpace X :=
  of_denseRange hcont hf.denseRange

/-- Continuous surjections preserve selective feeble compactness. -/
theorem SelectivelyFeeblyCompactSpace.of_surjective [SelectivelyFeeblyCompactSpace Y]
    {f : Y → X} (hcont : Continuous f) (hf : Surjective f) : SelectivelyFeeblyCompactSpace X :=
  of_denseRange hcont hf.denseRange

/-- Continuous surjections preserve sequential feeble compactness. -/
theorem SequentiallyFeeblyCompactSpace.of_surjective [SequentiallyFeeblyCompactSpace Y]
    {f : Y → X} (hcont : Continuous f) (hf : Surjective f) : SequentiallyFeeblyCompactSpace X :=
  of_denseRange hcont hf.denseRange

private lemma isQuasiregularSpace_of_homeomorph (e : X ≃ₜ Y)
    (hX : TopologicalSpace.IsQuasiregularSpace X) : TopologicalSpace.IsQuasiregularSpace Y := by
  intro U hUo ⟨y, hyU⟩
  obtain ⟨V, hVo, ⟨x, hxV⟩, hVcl⟩ :=
    hX (e ⁻¹' U) (hUo.preimage e.continuous) ⟨e.symm y, by simpa using hyU⟩
  refine ⟨e '' V, e.isOpen_image.mpr hVo, ⟨e x, mem_image_of_mem e hxV⟩, ?_⟩
  rw [← e.image_closure]; rintro _ ⟨z, hz, rfl⟩; exact hVcl hz

/-- Quasiregularity is invariant under homeomorphisms. -/
theorem Homeomorph.isQuasiregularSpace_iff (e : X ≃ₜ Y) :
    TopologicalSpace.IsQuasiregularSpace X ↔ TopologicalSpace.IsQuasiregularSpace Y :=
  ⟨isQuasiregularSpace_of_homeomorph e, isQuasiregularSpace_of_homeomorph e.symm⟩

private lemma omegaBoundedSpace_of_homeomorph (e : X ≃ₜ Y) [OmegaBoundedSpace X] :
    OmegaBoundedSpace Y := ⟨fun A hA ↦ by
  have hK : IsCompact (e '' closure (e ⁻¹' A)) :=
    (OmegaBoundedSpace.isCompact_closure_of_countable (e ⁻¹' A) (hA.preimage e.injective)).image
      e.continuous
  rwa [e.image_closure, e.image_preimage] at hK⟩

/-- $\omega$-boundedness is invariant under homeomorphisms. -/
theorem Homeomorph.omegaBoundedSpace_iff (e : X ≃ₜ Y) :
    OmegaBoundedSpace X ↔ OmegaBoundedSpace Y :=
  ⟨fun _ ↦ omegaBoundedSpace_of_homeomorph e, fun _ ↦ omegaBoundedSpace_of_homeomorph e.symm⟩

private lemma totallyCountablyCompactSpace_of_homeomorph (e : X ≃ₜ Y)
    [TotallyCountablyCompactSpace X] : TotallyCountablyCompactSpace Y := ⟨fun u ↦ by
  obtain ⟨φ, hφ, hK⟩ :=
    TotallyCountablyCompactSpace.exists_strictMono_isCompact_closure (e.symm ∘ u)
  have himg : IsCompact (e '' closure (range ((e.symm ∘ u) ∘ φ))) := hK.image e.continuous
  rw [e.image_closure, ← range_comp] at himg
  have hcomp : e ∘ (e.symm ∘ u) ∘ φ = u ∘ φ := by ext k; simp
  exact ⟨φ, hφ, hcomp ▸ himg⟩⟩

/-- Total countable compactness is invariant under homeomorphisms. -/
theorem Homeomorph.totallyCountablyCompactSpace_iff (e : X ≃ₜ Y) :
    TotallyCountablyCompactSpace X ↔ TotallyCountablyCompactSpace Y :=
  ⟨fun _ ↦ totallyCountablyCompactSpace_of_homeomorph e,
    fun _ ↦ totallyCountablyCompactSpace_of_homeomorph e.symm⟩

/-- Countable pracompactness is invariant under homeomorphisms. -/
theorem Homeomorph.countablyPracompactSpace_iff (e : X ≃ₜ Y) :
    CountablyPracompactSpace X ↔ CountablyPracompactSpace Y :=
  ⟨fun _ ↦ .of_isDenseEmbedding ({ e.isEmbedding with dense := e.surjective.denseRange } : _),
    fun _ ↦ .of_isDenseEmbedding
      ({ e.symm.isEmbedding with dense := e.symm.surjective.denseRange } : _)⟩

/-- Feeble $\omega$-boundedness is invariant under homeomorphisms. -/
theorem Homeomorph.feeblyOmegaBoundedSpace_iff (e : X ≃ₜ Y) :
    FeeblyOmegaBoundedSpace X ↔ FeeblyOmegaBoundedSpace Y :=
  ⟨fun _ ↦ .of_surjective e.continuous e.surjective,
    fun _ ↦ .of_surjective e.symm.continuous e.symm.surjective⟩

/-- Selective sequential feeble compactness is invariant under homeomorphisms. -/
theorem Homeomorph.selectivelySequentiallyFeeblyCompactSpace_iff (e : X ≃ₜ Y) :
    SelectivelySequentiallyFeeblyCompactSpace X ↔ SelectivelySequentiallyFeeblyCompactSpace Y :=
  ⟨fun _ ↦ .of_surjective e.continuous e.surjective,
    fun _ ↦ .of_surjective e.symm.continuous e.symm.surjective⟩

/-- Selective feeble compactness is invariant under homeomorphisms. -/
theorem Homeomorph.selectivelyFeeblyCompactSpace_iff (e : X ≃ₜ Y) :
    SelectivelyFeeblyCompactSpace X ↔ SelectivelyFeeblyCompactSpace Y :=
  ⟨fun _ ↦ .of_surjective e.continuous e.surjective,
    fun _ ↦ .of_surjective e.symm.continuous e.symm.surjective⟩

/-- Sequential feeble compactness is invariant under homeomorphisms. -/
theorem Homeomorph.sequentiallyFeeblyCompactSpace_iff (e : X ≃ₜ Y) :
    SequentiallyFeeblyCompactSpace X ↔ SequentiallyFeeblyCompactSpace Y :=
  ⟨fun _ ↦ .of_surjective e.continuous e.surjective,
    fun _ ↦ .of_surjective e.symm.continuous e.symm.surjective⟩

end Permanence

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- `unitInterval` is quasiregular. -/
theorem TopologicalSpace.isQuasiregularSpace_unitInterval :
    TopologicalSpace.IsQuasiregularSpace unitInterval := .of_regularSpace

/-- `unitInterval` is $\omega$-bounded. -/
theorem omegaBoundedSpace_unitInterval : OmegaBoundedSpace unitInterval :=
  CompactSpace.toOmegaBoundedSpace

/-- `unitInterval` is totally countably compact. -/
theorem totallyCountablyCompactSpace_unitInterval : TotallyCountablyCompactSpace unitInterval :=
  have := omegaBoundedSpace_unitInterval; OmegaBoundedSpace.toTotallyCountablyCompactSpace

/-- `unitInterval` is countably pracompact. -/
theorem countablyPracompactSpace_unitInterval : CountablyPracompactSpace unitInterval :=
  CountablyCompactSpace.toCountablyPracompactSpace

/-- `unitInterval` is feebly $\omega$-bounded. -/
theorem feeblyOmegaBoundedSpace_unitInterval : FeeblyOmegaBoundedSpace unitInterval :=
  have := omegaBoundedSpace_unitInterval; OmegaBoundedSpace.toFeeblyOmegaBoundedSpace

/-- `unitInterval` is selectively sequentially feebly compact. -/
theorem selectivelySequentiallyFeeblyCompactSpace_unitInterval :
    SelectivelySequentiallyFeeblyCompactSpace unitInterval :=
  SeqCompactSpace.toSelectivelySequentiallyFeeblyCompactSpace

/-- `unitInterval` is selectively feebly compact. -/
theorem selectivelyFeeblyCompactSpace_unitInterval : SelectivelyFeeblyCompactSpace unitInterval :=
  CountablyCompactSpace.toSelectivelyFeeblyCompactSpace

/-- `unitInterval` is sequentially feebly compact. -/
theorem sequentiallyFeeblyCompactSpace_unitInterval : SequentiallyFeeblyCompactSpace unitInterval :=
  have := selectivelySequentiallyFeeblyCompactSpace_unitInterval
  SelectivelySequentiallyFeeblyCompactSpace.toSequentiallyFeeblyCompactSpace

/-- $\mathbb{R}$ is not sequentially feebly compact. -/
theorem Real.not_sequentiallyFeeblyCompactSpace : ¬ SequentiallyFeeblyCompactSpace ℝ :=
  fun _ ↦ Real.not_feeblyCompactSpace SequentiallyFeeblyCompactSpace.toFeeblyCompactSpace

/-- $\mathbb{R}$ is not selectively feebly compact. -/
theorem Real.not_selectivelyFeeblyCompactSpace : ¬ SelectivelyFeeblyCompactSpace ℝ :=
  fun _ ↦ Real.not_feeblyCompactSpace SelectivelyFeeblyCompactSpace.toFeeblyCompactSpace

/-- $\mathbb{R}$ is not selectively sequentially feebly compact. -/
theorem Real.not_selectivelySequentiallyFeeblyCompactSpace :
    ¬ SelectivelySequentiallyFeeblyCompactSpace ℝ := fun _ ↦
  Real.not_selectivelyFeeblyCompactSpace
    SelectivelySequentiallyFeeblyCompactSpace.toSelectivelyFeeblyCompactSpace

/-- $\mathbb{R}$ is not feebly $\omega$-bounded. -/
theorem Real.not_feeblyOmegaBoundedSpace : ¬ FeeblyOmegaBoundedSpace ℝ := fun _ ↦
  Real.not_selectivelyFeeblyCompactSpace FeeblyOmegaBoundedSpace.toSelectivelyFeeblyCompactSpace

/-- $\mathbb{R}$ is not countably pracompact. -/
theorem Real.not_countablyPracompactSpace : ¬ CountablyPracompactSpace ℝ := fun _ ↦
  Real.not_selectivelyFeeblyCompactSpace CountablyPracompactSpace.toSelectivelyFeeblyCompactSpace

/-- $\mathbb{R}$ is not totally countably compact. -/
theorem Real.not_totallyCountablyCompactSpace : ¬ TotallyCountablyCompactSpace ℝ := fun _ ↦
  Real.not_feeblyCompactSpace (@CountablyCompactSpace.toFeeblyCompactSpace ℝ _
    TotallyCountablyCompactSpace.toCountablyCompactSpace)

/-- $\mathbb{R}$ is not $\omega$-bounded. -/
theorem Real.not_omegaBoundedSpace : ¬ OmegaBoundedSpace ℝ := fun _ ↦
  Real.not_feeblyOmegaBoundedSpace OmegaBoundedSpace.toFeeblyOmegaBoundedSpace

/-- `CofiniteTopology ℕ` is not quasiregular: every nonempty open set is dense, so its closure
is the whole space and cannot lie inside a proper nonempty open subset. -/
theorem TopologicalSpace.not_isQuasiregularSpace_cofiniteNat :
    ¬ TopologicalSpace.IsQuasiregularSpace (CofiniteTopology ℕ) := by
  intro hq
  let U : Set (CofiniteTopology ℕ) := {CofiniteTopology.of 0}ᶜ
  have hUo : IsOpen U := CofiniteTopology.isOpen_iff.mpr fun _ ↦ by simp [U]
  have hUne : U.Nonempty := ⟨CofiniteTopology.of 1, fun h ↦
    Nat.one_ne_zero (CofiniteTopology.of.injective (mem_singleton_iff.mp h))⟩
  obtain ⟨V, hVo, hVne, hVcl⟩ := hq U hUo hUne
  have hV_inf : V.Infinite := fun hVfin ↦ infinite_univ <|
    (union_compl_self V ▸ hVfin.union (CofiniteTopology.isOpen_iff.mp hVo hVne) :
      (univ : Set (CofiniteTopology ℕ)).Finite).preimage CofiniteTopology.of.injective.injOn
  rcases CofiniteTopology.isClosed_iff.mp (isClosed_closure (s := V)) with hcl_univ | hcl_fin
  · exact (hcl_univ ▸ hVcl : univ ⊆ U) (mem_univ (CofiniteTopology.of 0)) rfl
  · exact hV_inf (hcl_fin.subset subset_closure)

end Witnesses
