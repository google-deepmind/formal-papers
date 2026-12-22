/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Infinitary.VaughtTransform
public import PaperLib.SetTheory.Combinatorics.CantorIdeal.Basic
public import PaperLib.SetTheory.Combinatorics.CantorIdeal.Talagrand

import PaperLib.SetTheory.Descriptive.PolishGroupBaire
import Mathlib.Data.Nat.Pairing
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Transfinite Borel Hierarchy on Cantor Space and Borel Free Ideals of Arbitrarily High Rank

This module packages universal $\boldsymbol{\Sigma}^0_\alpha$ sets on Cantor space `ℕ → Bool`
(from `PaperLib.SetTheory.Descriptive.PolishGroupBaire`) and proves the Calbrix–Zafrany–van
Engelen theorem on the existence of Cantor-Borel free ideals on `ℕ` of arbitrarily high countable
Borel rank, unconditionally under standard Lean axioms:

1. **Universal $\boldsymbol{\Sigma}^0_\alpha$ sets on Cantor space
   (`PaperLib.Descriptive.exists_universal_isBorelSigma_cantor`)**:
   instantiates `Descriptive.universalBorelSigma α (ℕ → Bool)` from
   `PaperLib.SetTheory.Descriptive.PolishGroupBaire` to provide, for every
   $1 \le \alpha < \omega_1$, a $\boldsymbol{\Sigma}^0_\alpha$ set $U \subseteq
   \{0, 1\}^{\mathbb{N}} \times \{0, 1\}^{\mathbb{N}}$ universal for all
   $\boldsymbol{\Sigma}^0_\alpha$ subsets of $\{0, 1\}^{\mathbb{N}}$.
2. **Fubini operations on ideals on `ℕ` (`PaperLib.Descriptive.directSumIdeal`,
   `PaperLib.Descriptive.finFubiniIdeal`)**:
   the direct-sum ideal $\varnothing \otimes (\mathcal{I}_n)$ and the finite-Fubini ideal
   $\mathrm{Fin} \otimes (\mathcal{I}_n)$ encoded along Cantor's pairing bijection `Nat.pair`,
   preserving both free ideals (`PaperLib.SetTheory.CantorIdeal.IsFreeIdeal`) and Cantor-Borel
   measurability (`PaperLib.SetTheory.CantorIdeal.IsCantorBorel`).
3. **Wadge hardness and the Calbrix–Zafrany–van Engelen theorem
   (`PaperLib.Descriptive.IsBorelSigmaHardCantor`, `PaperLib.Descriptive.IsBorelPiHardCantor`,
   `PaperLib.Descriptive.exists_isFreeIdeal_isCantorBorel_hard`,
   `PaperLib.Descriptive.exists_isFreeIdeal_isCantorBorel_not_isBorelSigma`)**:
   the Fréchet ideal `PaperLib.SetTheory.CantorIdeal.frechetIdeal ℕ` is both
   $\boldsymbol{\Sigma}^0_1$-hard and $\boldsymbol{\Pi}^0_1$-hard under continuous reductions on
   Cantor space. Iterating `finFubiniIdeal` and `directSumIdeal` along monotone countable cofinal
   sequences below $\alpha < \omega_1$ constructs Cantor-Borel free ideals that are
   $\boldsymbol{\Sigma}^0_\alpha$-hard and $\boldsymbol{\Pi}^0_\alpha$-hard at every countable
   level $1 \le \alpha < \omega_1$. Pulling back the non-$\boldsymbol{\Sigma}^0_\alpha$ diagonal
   set shows that for every $\alpha < \omega_1$ there exists a Cantor-Borel free ideal on `ℕ`
   outside $\boldsymbol{\Sigma}^0_\alpha$.

## Main definitions

* `PaperLib.Descriptive.directSumIdeal`, `PaperLib.Descriptive.finFubiniIdeal`: direct-sum and
  finite-Fubini operations on sequences of ideals on `ℕ`.
* `PaperLib.Descriptive.IsBorelSigmaHardCantor`, `PaperLib.Descriptive.IsBorelPiHardCantor`:
  Wadge $\boldsymbol{\Sigma}^0_\alpha$-hardness and $\boldsymbol{\Pi}^0_\alpha$-hardness on Cantor
  space `ℕ → Bool`.

## Main results

* `PaperLib.Descriptive.exists_universal_isBorelSigma_cantor`: existence of universal
  $\boldsymbol{\Sigma}^0_\alpha$ subsets of `(ℕ → Bool) × (ℕ → Bool)` for $1 \le \alpha <
  \omega_1$.
* `PaperLib.Descriptive.isFreeIdeal_directSumIdeal`,
  `PaperLib.Descriptive.isFreeIdeal_finFubiniIdeal`,
  `PaperLib.Descriptive.isCantorBorel_directSumIdeal`,
  `PaperLib.Descriptive.isCantorBorel_finFubiniIdeal`: preservation of free ideals and
  Cantor-Borel measurability under `directSumIdeal` and `finFubiniIdeal`.
* `PaperLib.Descriptive.isBorelSigmaHardCantor_one_frechetIdeal`,
  `PaperLib.Descriptive.isBorelPiHardCantor_one_frechetIdeal`,
  `PaperLib.Descriptive.not_isBorelSigma_one_frechetIdeal`,
  `PaperLib.Descriptive.isBorelSigma_two_frechetIdeal`: level-$1$ hardness and exact
  $\boldsymbol{\Sigma}^0_2 \setminus \boldsymbol{\Sigma}^0_1$ complexity of
  `PaperLib.SetTheory.CantorIdeal.frechetIdeal ℕ`.
* `PaperLib.Descriptive.exists_isFreeIdeal_isCantorBorel_hard`,
  `PaperLib.Descriptive.exists_isFreeIdeal_isCantorBorel_not_isBorelSigma`: the
  Calbrix–Zafrany–van Engelen hardness and unbounded-Borel-rank theorems for Cantor-Borel free
  ideals on `ℕ`.

## Implementation notes

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without
additional assumptions. Countable cofinal sequences below a countable ordinal $\alpha > 1$ are
built from `Cardinal.countable_Iio_of_lt_omega_one`, and countable products of Cantor space are
coded continuously via `Nat.pair` and `Nat.unpair`.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer-Verlag, New York, 1995, `doi:10.1007/978-1-4612-4190-4`, `ISBN 0-387-94374-9`.
* I. Farah, *Analytic quotients: theory of liftings for quotients over analytic ideals on the
  integers*, Mem. Amer. Math. Soc. **148** (2000), no. 702, `doi:10.1090/memo/0702`.
* S. Zafrany, *On analytic filters and prefilters*, J. Symbolic Logic **55** (1990), no. 1,
  315–322, `doi:10.2307/2274970`.
* F. van Engelen, *Homogeneous zero-dimensional absolute Borel sets*, CWI Tract **27**,
  Centrum voor Wiskunde en Informatica, Amsterdam, 1986.
* Pratulananda Das, Rafał Filipów, Szymon Głąb, Jacek Tryba, *Ideals generated by families of
  sequences of natural numbers*, arXiv:2011.03777 (2020) (source licensed under CC BY 4.0).

## Tags

Borel hierarchy, Cantor space, free ideals, Fubini product, Wadge hardness, descriptive set theory
-/

public section

namespace PaperLib.Descriptive

open Set Filter Topology
open PaperLib.SetTheory.CantorIdeal
open scoped Ordinal

section PrivateHelpers

private lemma exists_monotone_cofinal_Ico {α : Ordinal.{0}} (hα : 1 < α) (hαω : α < ω₁) :
    ∃ δ : ℕ → Ordinal.{0}, Monotone δ ∧ (∀ n, 1 ≤ δ n ∧ δ n < α) ∧
      (∀ β, 1 ≤ β → β < α → ∃ n, β ≤ δ n) := by
  let S : Set Ordinal.{0} := Set.Ico 1 α
  have hcnt : Countable S :=
    ((Cardinal.countable_Iio_of_lt_omega_one hαω).mono Set.Ico_subset_Iio_self).to_subtype
  have hne : Nonempty S := ⟨⟨1, le_rfl, hα⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat S
  let δ : ℕ → Ordinal.{0} := Nat.rec (e 0).val (fun n d ↦ max d (e (n + 1)).val)
  have hmono : Monotone δ := monotone_nat_of_le_succ fun n ↦ le_max_left _ _
  have hbdd : ∀ n, 1 ≤ δ n ∧ δ n < α := by
    intro n
    induction n with
    | zero => exact (e 0).property
    | succ n ih => exact ⟨ih.1.trans (le_max_left _ _), max_lt ih.2 (e (n + 1)).property.2⟩
  have hle : ∀ n, (e n).val ≤ δ n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  refine ⟨δ, hmono, hbdd, fun β hβ1 hβα ↦ ?_⟩
  obtain ⟨n, hn⟩ := he ⟨β, hβ1, hβα⟩
  refine ⟨n, ?_⟩
  have hval : (e n).val = β := congrArg Subtype.val hn
  exact hval ▸ hle n

private def splitCantor (x : ℕ → Bool) (n : ℕ) : ℕ → Bool :=
  fun k ↦ x (Nat.pair n k)

private lemma continuous_splitCantor (n : ℕ) :
    Continuous (fun x : ℕ → Bool ↦ splitCantor x n) :=
  continuous_pi fun k ↦ continuous_apply (Nat.pair n k)

private def joinCantor (xs : ℕ → ℕ → Bool) : ℕ → Bool :=
  fun m ↦ xs (Nat.unpair m).1 (Nat.unpair m).2

private lemma splitCantor_joinCantor (xs : ℕ → ℕ → Bool) (n : ℕ) :
    splitCantor (joinCantor xs) n = xs n := by
  funext k
  simp [splitCantor, joinCantor]

private lemma continuous_joinCantor_comp {X : Type*} [TopologicalSpace X]
    {g : ℕ → X → (ℕ → Bool)} (hg : ∀ n, Continuous (g n)) :
    Continuous (fun x ↦ joinCantor (fun n ↦ g n x)) :=
  continuous_pi fun m ↦ (continuous_apply (Nat.unpair m).2).comp (hg (Nat.unpair m).1)

private def basicOpen (n : ℕ) : Set (ℕ → Bool) :=
  match Encodable.decode (α := List Bool) n with
  | some w => PiNat.wordCylinder w
  | none => ∅

private lemma isClopen_basicOpen (n : ℕ) : IsClopen (basicOpen n) := by
  unfold basicOpen
  cases h : Encodable.decode (α := List Bool) n with
  | none => exact isClopen_empty
  | some w => exact PiNat.isClopen_wordCylinder w

private lemma exists_basicOpen_subset_of_isOpen {U : Set (ℕ → Bool)} (hU : IsOpen U)
    {x : ℕ → Bool} (hx : x ∈ U) :
    ∃ n : ℕ, x ∈ basicOpen n ∧ basicOpen n ⊆ U := by
  rw [isOpen_pi_iff] at hU
  obtain ⟨I, u, hu, hsub⟩ := hU x hx
  let N : ℕ := I.sup (fun i ↦ i + 1)
  let w : List Bool := List.ofFn (fun i : Fin N ↦ x i)
  have hxw : x ∈ PiNat.wordCylinder w := by
    rw [PiNat.mem_wordCylinder_iff]
    intro i hi
    simp [w]
  have hwU : PiNat.wordCylinder w ⊆ U := by
    intro y hy
    apply hsub
    intro i hi
    have hi_mem : i ∈ I := Finset.mem_coe.mp hi
    have hiN : i < N := Nat.lt_of_succ_le (Finset.le_sup (f := fun j ↦ j + 1) hi_mem)
    have hlen : i < w.length := by simpa [w] using hiN
    have hyi : y i = x i := by
      have h1 := (PiNat.mem_wordCylinder_iff.mp hy) i hlen
      simpa [w, hiN] using h1
    rw [hyi]
    exact (hu i hi_mem).2
  refine ⟨Encodable.encode w, ?_, ?_⟩
  · simpa [basicOpen, Encodable.encodek] using hxw
  · simpa [basicOpen, Encodable.encodek] using hwU

private lemma exists_monotone_isClopen_iUnion_eq {U : Set (ℕ → Bool)} (hU : IsOpen U) :
    ∃ W : ℕ → Set (ℕ → Bool), Monotone W ∧ (∀ n, IsClopen (W n)) ∧ U = ⋃ n, W n := by
  classical
  let W : ℕ → Set (ℕ → Bool) :=
    fun n ↦ ⋃ k ∈ (Finset.range (n + 1)).filter (fun k ↦ basicOpen k ⊆ U), basicOpen k
  have hmono : Monotone W := by
    intro m n hmn x hx
    simp only [W, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range] at hx ⊢
    obtain ⟨k, ⟨hkm, hkU⟩, hxk⟩ := hx
    exact ⟨k, ⟨lt_of_lt_of_le hkm (Nat.add_le_add_right hmn 1), hkU⟩, hxk⟩
  have hclopen : ∀ n, IsClopen (W n) := by
    intro n
    refine ⟨?_, ?_⟩
    · exact isClosed_biUnion_finset fun k _ ↦ (isClopen_basicOpen k).isClosed
    · exact isOpen_biUnion fun k _ ↦ (isClopen_basicOpen k).isOpen
  have heq : U = ⋃ n, W n := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hxk, hkU⟩ := exists_basicOpen_subset_of_isOpen hU hx
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      simp only [W, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
      exact ⟨k, ⟨Nat.lt_succ_self k, hkU⟩, hxk⟩
    · intro hx
      simp only [W, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨_, k, ⟨_, hkU⟩, hxk⟩ := hx
      exact hkU hxk
  exact ⟨W, hmono, hclopen, heq⟩

private lemma continuous_decide_mem {A : Set (ℕ → Bool)} (hA : IsClopen A) :
    Continuous (fun x : ℕ → Bool ↦ @decide (x ∈ A) (Classical.propDecidable _)) := by
  rw [continuous_discrete_rng]
  intro b
  cases b with
  | false =>
    have hpre : (fun x : ℕ → Bool ↦ @decide (x ∈ A) (Classical.propDecidable _)) ⁻¹' {false} =
        Aᶜ := by
      ext x
      simp
    rw [hpre]
    exact hA.isClosed.isOpen_compl
  | true =>
    have hpre : (fun x : ℕ → Bool ↦ @decide (x ∈ A) (Classical.propDecidable _)) ⁻¹' {true} =
        A := by
      ext x
      simp
    rw [hpre]
    exact hA.isOpen

private lemma exists_monotone_isBorelPi_iUnion_eq {α : Ordinal.{0}} (hα : 1 < α)
    {δ : ℕ → Ordinal.{0}} (hδ_mono : Monotone δ) (hδ1 : ∀ n, 1 ≤ δ n)
    (hδ_cof : ∀ β, 1 ≤ β → β < α → ∃ n, β ≤ δ n)
    {S : Set (ℕ → Bool)} (hS : TopologicalSpace.IsBorelSigma α S) :
    ∃ Q : ℕ → Set (ℕ → Bool), Monotone Q ∧
      (∀ n, TopologicalSpace.IsBorelPi (δ n) (Q n)) ∧ S = ⋃ n, Q n := by
  classical
  obtain ⟨β, C, hβC, hS_eq⟩ := hS.exists_eq_iUnion_isBorelPi_lt hα
  let Q : ℕ → Set (ℕ → Bool) :=
    fun n ↦ ⋃ k ∈ (Finset.range (n + 1)).filter (fun k ↦ β k ≤ δ n), C k
  have hmono : Monotone Q := by
    intro m n hmn x hx
    simp only [Q, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range] at hx ⊢
    obtain ⟨k, ⟨hkm, hkδ⟩, hxk⟩ := hx
    exact ⟨k, ⟨lt_of_lt_of_le hkm (Nat.add_le_add_right hmn 1), hkδ.trans (hδ_mono hmn)⟩, hxk⟩
  have hpi : ∀ n, TopologicalSpace.IsBorelPi (δ n) (Q n) := by
    intro n
    have hfin : ∀ s : Finset ℕ, (∀ k ∈ s, β k ≤ δ n) →
        TopologicalSpace.IsBorelPi (δ n) (⋃ k ∈ s, C k) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty =>
        simpa using TopologicalSpace.IsBorelPi.empty (X := ℕ → Bool) (hδ1 n)
      | @insert a s _ ih =>
        rw [Finset.set_biUnion_insert]
        refine ((hβC a).2.2.mono (hs a (Finset.mem_insert_self a s))).union ?_
        exact ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
    exact hfin _ fun k hk ↦ (Finset.mem_filter.mp hk).2
  have heq : S = ⋃ n, Q n := by
    ext x
    constructor
    · intro hx
      rw [hS_eq] at hx
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
      obtain ⟨m, hm⟩ := hδ_cof (β k) (hβC k).1 (hβC k).2.1
      refine Set.mem_iUnion.mpr ⟨max k m, ?_⟩
      simp only [Q, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
      exact ⟨k, ⟨Nat.lt_succ_of_le (le_max_left k m), hm.trans (hδ_mono (le_max_right k m))⟩, hxk⟩
    · intro hx
      rw [hS_eq]
      simp only [Q, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨_, k, _, hxk⟩ := hx
      exact Set.mem_iUnion.mpr ⟨k, hxk⟩
  exact ⟨Q, hmono, hpi, heq⟩

private lemma pair_injective_right (n : ℕ) : Function.Injective (Nat.pair n) :=
  fun _ _ h ↦ (Nat.pair_eq_pair.mp h).2

private lemma mem_charSeqEquiv_directSumIdeal_iff {ℐ : ℕ → Set (Set ℕ)} {x : ℕ → Bool} :
    x ∈ charSeqEquiv ℕ '' {A : Set ℕ | ∀ n : ℕ, {k : ℕ | Nat.pair n k ∈ A} ∈ ℐ n} ↔
      ∀ n : ℕ, splitCantor x n ∈ charSeqEquiv ℕ '' ℐ n := by
  simp only [image_charSeqEquiv_eq_preimage, Set.mem_preimage, Set.mem_ofPred_eq,
    charSeqEquiv_symm_apply]
  rfl

private lemma mem_charSeqEquiv_finFubiniIdeal_iff {ℐ : ℕ → Set (Set ℕ)} {x : ℕ → Bool} :
    x ∈ charSeqEquiv ℕ ''
        {A : Set ℕ | ∀ᶠ n in Filter.atTop, {k : ℕ | Nat.pair n k ∈ A} ∈ ℐ n} ↔
      ∀ᶠ n in Filter.atTop, splitCantor x n ∈ charSeqEquiv ℕ '' ℐ n := by
  simp only [image_charSeqEquiv_eq_preimage, Set.mem_preimage, Set.mem_ofPred_eq,
    charSeqEquiv_symm_apply]
  rfl

end PrivateHelpers

section UniversalBorel

/-- For every countable ordinal $1 \le \alpha < \omega_1$, there exists a universal
$\boldsymbol{\Sigma}^0_\alpha$ subset $U \subseteq (\mathbb{N} \to \mathrm{Bool}) \times
(\mathbb{N} \to \mathrm{Bool})$ whose vertical sections exhaust all
$\boldsymbol{\Sigma}^0_\alpha$ subsets of Cantor space `ℕ → Bool`. -/
theorem exists_universal_isBorelSigma_cantor {α : Ordinal.{0}} (hα1 : 1 ≤ α) (hα : α < ω₁) :
    ∃ U : Set ((ℕ → Bool) × (ℕ → Bool)),
      TopologicalSpace.IsBorelSigma α U ∧
      ∀ S : Set (ℕ → Bool), TopologicalSpace.IsBorelSigma α S →
        ∃ x : ℕ → Bool, S = {y : ℕ → Bool | (x, y) ∈ U} := by
  refine ⟨_root_.Descriptive.universalBorelSigma α (ℕ → Bool),
    _root_.Descriptive.isBorelSigma_universalBorelSigma hα1 hα, fun S hS ↦ ?_⟩
  obtain ⟨x, hx⟩ := _root_.Descriptive.exists_section_universalBorelSigma_eq hα1 hα
    (_root_.Descriptive.isBorelSigma_iff.mpr hS)
  exact ⟨x, hx.symm⟩

end UniversalBorel

section FubiniIdeals

/-- The direct-sum ideal $\varnothing \otimes (\mathcal{I}_n)$ on `ℕ` encoded along Cantor's
pairing bijection `Nat.pair`: a subset $A \subseteq \mathbb{N}$ belongs to `directSumIdeal ℐ` iff
every vertical slice $\{k \mid \mathrm{pair}(n, k) \in A\}$ belongs to $\mathcal{I}_n$. -/
def directSumIdeal (ℐ : ℕ → Set (Set ℕ)) : Set (Set ℕ) :=
  {A : Set ℕ | ∀ n : ℕ, {k : ℕ | Nat.pair n k ∈ A} ∈ ℐ n}

/-- Definitional unfolding of `directSumIdeal`. -/
theorem directSumIdeal_def (ℐ : ℕ → Set (Set ℕ)) :
    directSumIdeal ℐ = {A : Set ℕ | ∀ n : ℕ, {k : ℕ | Nat.pair n k ∈ A} ∈ ℐ n} := by
  rfl

/-- Membership characterization for `directSumIdeal`. -/
theorem mem_directSumIdeal_iff {ℐ : ℕ → Set (Set ℕ)} {A : Set ℕ} :
    A ∈ directSumIdeal ℐ ↔ ∀ n : ℕ, {k : ℕ | Nat.pair n k ∈ A} ∈ ℐ n := Iff.rfl

/-- The finite-Fubini ideal $\mathrm{Fin} \otimes (\mathcal{I}_n)$ on `ℕ` encoded along Cantor's
pairing bijection `Nat.pair`: a subset $A \subseteq \mathbb{N}$ belongs to `finFubiniIdeal ℐ` iff
all but finitely many vertical slices $\{k \mid \mathrm{pair}(n, k) \in A\}$ belong to
$\mathcal{I}_n$. -/
def finFubiniIdeal (ℐ : ℕ → Set (Set ℕ)) : Set (Set ℕ) :=
  {A : Set ℕ | ∀ᶠ n in Filter.atTop, {k : ℕ | Nat.pair n k ∈ A} ∈ ℐ n}

/-- Definitional unfolding of `finFubiniIdeal`. -/
theorem finFubiniIdeal_def (ℐ : ℕ → Set (Set ℕ)) :
    finFubiniIdeal ℐ = {A : Set ℕ | ∀ᶠ n in Filter.atTop, {k : ℕ | Nat.pair n k ∈ A} ∈ ℐ n} := by
  rfl

/-- Membership characterization for `finFubiniIdeal`. -/
theorem mem_finFubiniIdeal_iff {ℐ : ℕ → Set (Set ℕ)} {A : Set ℕ} :
    A ∈ finFubiniIdeal ℐ ↔ ∀ᶠ n in Filter.atTop, {k : ℕ | Nat.pair n k ∈ A} ∈ ℐ n := Iff.rfl

/-- The empty set belongs to `directSumIdeal ℐ` whenever each `ℐ n` contains `∅`. -/
theorem empty_mem_directSumIdeal {ℐ : ℕ → Set (Set ℕ)} (hℐ : ∀ n, ∅ ∈ ℐ n) :
    ∅ ∈ directSumIdeal ℐ :=
  fun n ↦ by simpa using hℐ n

/-- The direct-sum ideal `directSumIdeal ℐ` is contained in `finFubiniIdeal ℐ`. -/
theorem directSumIdeal_subset_finFubiniIdeal (ℐ : ℕ → Set (Set ℕ)) :
    directSumIdeal ℐ ⊆ finFubiniIdeal ℐ :=
  fun _ hA ↦ Filter.Eventually.of_forall hA

/-- Monotonicity of `directSumIdeal` with respect to pointwise family inclusion. -/
@[gcongr]
theorem directSumIdeal_mono {ℐ 𝒥 : ℕ → Set (Set ℕ)} (h : ∀ n, ℐ n ⊆ 𝒥 n) :
    directSumIdeal ℐ ⊆ directSumIdeal 𝒥 :=
  fun _ hA n ↦ h n (hA n)

/-- Monotonicity of `finFubiniIdeal` with respect to pointwise family inclusion. -/
@[gcongr]
theorem finFubiniIdeal_mono {ℐ 𝒥 : ℕ → Set (Set ℕ)} (h : ∀ n, ℐ n ⊆ 𝒥 n) :
    finFubiniIdeal ℐ ⊆ finFubiniIdeal 𝒥 :=
  fun _ hA ↦ hA.mono fun n hn ↦ h n hn

/-- Every vertical slice of a set in `directSumIdeal ℐ` belongs to the corresponding `ℐ n`. -/
theorem slice_mem_of_mem_directSumIdeal {ℐ : ℕ → Set (Set ℕ)} {A : Set ℕ}
    (hA : A ∈ directSumIdeal ℐ) (n : ℕ) :
    {k : ℕ | Nat.pair n k ∈ A} ∈ ℐ n :=
  hA n

/-- Constant `{∅}` sequence yields `{∅}` under `directSumIdeal`. -/
@[simp]
theorem directSumIdeal_const_singleton_empty :
    directSumIdeal (fun _ ↦ ({∅} : Set (Set ℕ))) = {∅} := by
  ext A
  simp only [mem_directSumIdeal_iff, Set.mem_singleton_iff]
  constructor
  · intro hA
    ext m
    have hm := congrArg (fun S ↦ (Nat.unpair m).2 ∈ S) (hA (Nat.unpair m).1)
    simpa [Nat.pair_unpair] using hm
  · rintro rfl n
    ext k
    simp

/-- The direct sum of a sequence of free ideals on `ℕ` is a free ideal on `ℕ`. -/
theorem isFreeIdeal_directSumIdeal {ℐ : ℕ → Set (Set ℕ)} (hℐ : ∀ n, IsFreeIdeal (ℐ n)) :
    IsFreeIdeal (directSumIdeal ℐ) := by
  rw [isFreeIdeal_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B hA hB n
    exact (hℐ n).union_mem (hA n) (hB n)
  · intro A B hAB hB n
    exact (hℐ n).subset_mem (Set.preimage_mono (f := Nat.pair n) hAB) (hB n)
  · intro F hF n
    have hfin : {k : ℕ | Nat.pair n k ∈ F}.Finite :=
      hF.preimage (pair_injective_right n).injOn
    exact (hℐ n).finite_mem hfin
  · intro huniv
    exact (hℐ 0).univ_notMem (huniv 0)

/-- The finite-Fubini product of a sequence of free ideals on `ℕ` is a free ideal on `ℕ`. -/
theorem isFreeIdeal_finFubiniIdeal {ℐ : ℕ → Set (Set ℕ)} (hℐ : ∀ n, IsFreeIdeal (ℐ n)) :
    IsFreeIdeal (finFubiniIdeal ℐ) := by
  rw [isFreeIdeal_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B hA hB
    rw [mem_finFubiniIdeal_iff] at hA hB ⊢
    filter_upwards [hA, hB] with n hnA hnB
    exact (hℐ n).union_mem hnA hnB
  · intro A B hAB hB
    rw [mem_finFubiniIdeal_iff] at hB ⊢
    filter_upwards [hB] with n hnB
    exact (hℐ n).subset_mem (Set.preimage_mono (f := Nat.pair n) hAB) hnB
  · intro F hF
    rw [mem_finFubiniIdeal_iff]
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have hfin : {k : ℕ | Nat.pair n k ∈ F}.Finite :=
      hF.preimage (pair_injective_right n).injOn
    exact (hℐ n).finite_mem hfin
  · intro huniv
    rw [mem_finFubiniIdeal_iff] at huniv
    obtain ⟨n, hn⟩ := huniv.exists
    exact (hℐ n).univ_notMem hn

/-- The direct sum of a sequence of Cantor-Borel families on `ℕ` is Cantor-Borel. -/
theorem isCantorBorel_directSumIdeal {ℐ : ℕ → Set (Set ℕ)}
    (hℐ : ∀ n, IsCantorBorel (ℐ n)) :
    IsCantorBorel (directSumIdeal ℐ) := by
  rw [isCantorBorel_iff]
  have heq : charSeqEquiv ℕ '' directSumIdeal ℐ =
      ⋂ n : ℕ, (fun x : ℕ → Bool ↦ splitCantor x n) ⁻¹' (charSeqEquiv ℕ '' ℐ n) := by
    ext x
    rw [directSumIdeal_def, mem_charSeqEquiv_directSumIdeal_iff, Set.mem_iInter]
    rfl
  rw [heq]
  exact MeasurableSet.iInter fun n ↦
    (isCantorBorel_iff.mp (hℐ n)).preimage (continuous_splitCantor n).measurable

/-- The finite-Fubini product of a sequence of Cantor-Borel families on `ℕ` is Cantor-Borel. -/
theorem isCantorBorel_finFubiniIdeal {ℐ : ℕ → Set (Set ℕ)}
    (hℐ : ∀ n, IsCantorBorel (ℐ n)) :
    IsCantorBorel (finFubiniIdeal ℐ) := by
  rw [isCantorBorel_iff]
  have heq : charSeqEquiv ℕ '' finFubiniIdeal ℐ =
      ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        (fun x : ℕ → Bool ↦ splitCantor x n) ⁻¹' (charSeqEquiv ℕ '' ℐ n) := by
    ext x
    rw [finFubiniIdeal_def, mem_charSeqEquiv_finFubiniIdeal_iff, Filter.eventually_atTop]
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage]
  rw [heq]
  exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ ↦
      (isCantorBorel_iff.mp (hℐ n)).preimage (continuous_splitCantor n).measurable

end FubiniIdeals

section WadgeHardness

/-- A subset $T \subseteq (\mathbb{N} \to \mathrm{Bool})$ is *$\boldsymbol{\Sigma}^0_\alpha$-hard*
(in the Wadge sense on Cantor space) if every $\boldsymbol{\Sigma}^0_\alpha$ subset of
`ℕ → Bool` is a continuous preimage of $T$. -/
def IsBorelSigmaHardCantor (α : Ordinal.{0}) (T : Set (ℕ → Bool)) : Prop :=
  ∀ S : Set (ℕ → Bool), TopologicalSpace.IsBorelSigma α S →
    ∃ f : (ℕ → Bool) → (ℕ → Bool), Continuous f ∧ S = f ⁻¹' T

/-- Definitional unfolding of `IsBorelSigmaHardCantor`. -/
theorem isBorelSigmaHardCantor_def (α : Ordinal.{0}) (T : Set (ℕ → Bool)) :
    IsBorelSigmaHardCantor α T =
      (∀ S : Set (ℕ → Bool), TopologicalSpace.IsBorelSigma α S →
        ∃ f : (ℕ → Bool) → (ℕ → Bool), Continuous f ∧ S = f ⁻¹' T) := by
  rfl

/-- Characterization of `IsBorelSigmaHardCantor`. -/
theorem isBorelSigmaHardCantor_iff {α : Ordinal.{0}} {T : Set (ℕ → Bool)} :
    IsBorelSigmaHardCantor α T ↔
      ∀ S : Set (ℕ → Bool), TopologicalSpace.IsBorelSigma α S →
        ∃ f : (ℕ → Bool) → (ℕ → Bool), Continuous f ∧ S = f ⁻¹' T := Iff.rfl

/-- A subset $T \subseteq (\mathbb{N} \to \mathrm{Bool})$ is *$\boldsymbol{\Pi}^0_\alpha$-hard*
(in the Wadge sense on Cantor space) if every $\boldsymbol{\Pi}^0_\alpha$ subset of `ℕ → Bool`
is a continuous preimage of $T$. -/
def IsBorelPiHardCantor (α : Ordinal.{0}) (T : Set (ℕ → Bool)) : Prop :=
  ∀ S : Set (ℕ → Bool), TopologicalSpace.IsBorelPi α S →
    ∃ f : (ℕ → Bool) → (ℕ → Bool), Continuous f ∧ S = f ⁻¹' T

/-- Definitional unfolding of `IsBorelPiHardCantor`. -/
theorem isBorelPiHardCantor_def (α : Ordinal.{0}) (T : Set (ℕ → Bool)) :
    IsBorelPiHardCantor α T =
      (∀ S : Set (ℕ → Bool), TopologicalSpace.IsBorelPi α S →
        ∃ f : (ℕ → Bool) → (ℕ → Bool), Continuous f ∧ S = f ⁻¹' T) := by
  rfl

/-- Characterization of `IsBorelPiHardCantor`. -/
theorem isBorelPiHardCantor_iff {α : Ordinal.{0}} {T : Set (ℕ → Bool)} :
    IsBorelPiHardCantor α T ↔
      ∀ S : Set (ℕ → Bool), TopologicalSpace.IsBorelPi α S →
        ∃ f : (ℕ → Bool) → (ℕ → Bool), Continuous f ∧ S = f ⁻¹' T := Iff.rfl

/-- Complement duality for Wadge hardness on Cantor space: $T$ is $\boldsymbol{\Pi}^0_\alpha$-hard
iff $T^{\mathsf{c}}$ is $\boldsymbol{\Sigma}^0_\alpha$-hard. -/
@[simp]
theorem isBorelSigmaHardCantor_compl_iff {α : Ordinal.{0}} {T : Set (ℕ → Bool)} :
    IsBorelSigmaHardCantor α Tᶜ ↔ IsBorelPiHardCantor α T := by
  constructor
  · intro hT S hS
    obtain ⟨f, hf, hpre⟩ := hT Sᶜ (TopologicalSpace.isBorelPi_iff.mp hS)
    refine ⟨f, hf, ?_⟩
    rw [← compl_compl S, hpre, Set.preimage_compl, compl_compl]
  · intro hT S hS
    obtain ⟨f, hf, hpre⟩ := hT Sᶜ (TopologicalSpace.isBorelPi_compl_iff.mpr hS)
    refine ⟨f, hf, ?_⟩
    rw [← compl_compl S, hpre, Set.preimage_compl]

/-- Complement duality for Wadge hardness on Cantor space: $T^{\mathsf{c}}$ is
$\boldsymbol{\Pi}^0_\alpha$-hard iff $T$ is $\boldsymbol{\Sigma}^0_\alpha$-hard. -/
@[simp]
theorem isBorelPiHardCantor_compl_iff {α : Ordinal.{0}} {T : Set (ℕ → Bool)} :
    IsBorelPiHardCantor α Tᶜ ↔ IsBorelSigmaHardCantor α T := by
  rw [← isBorelSigmaHardCantor_compl_iff, compl_compl]

/-- Downward monotonicity of $\boldsymbol{\Sigma}^0_\alpha$-hardness in the ordinal level. -/
@[gcongr]
theorem isBorelSigmaHardCantor_mono {α β : Ordinal.{0}} (hαβ : α ≤ β) {T : Set (ℕ → Bool)}
    (hT : IsBorelSigmaHardCantor β T) : IsBorelSigmaHardCantor α T :=
  fun S hS ↦ hT S (hS.mono hαβ)

/-- Downward monotonicity of $\boldsymbol{\Pi}^0_\alpha$-hardness in the ordinal level. -/
@[gcongr]
theorem isBorelPiHardCantor_mono {α β : Ordinal.{0}} (hαβ : α ≤ β) {T : Set (ℕ → Bool)}
    (hT : IsBorelPiHardCantor β T) : IsBorelPiHardCantor α T :=
  fun S hS ↦ hT S (hS.mono hαβ)

/-- Continuous preimages preserve $\boldsymbol{\Sigma}^0_\alpha$-hardness downward. -/
theorem IsBorelSigmaHardCantor.of_preimage {α : Ordinal.{0}} {T U : Set (ℕ → Bool)}
    (hT : IsBorelSigmaHardCantor α T) {g : (ℕ → Bool) → (ℕ → Bool)} (hg : Continuous g)
    (hTU : T = g ⁻¹' U) : IsBorelSigmaHardCantor α U := by
  intro S hS
  obtain ⟨f, hf, hpre⟩ := hT S hS
  refine ⟨g ∘ f, hg.comp hf, ?_⟩
  simpa [Set.preimage_comp, hTU] using hpre

/-- Continuous preimages preserve $\boldsymbol{\Pi}^0_\alpha$-hardness downward. -/
theorem IsBorelPiHardCantor.of_preimage {α : Ordinal.{0}} {T U : Set (ℕ → Bool)}
    (hT : IsBorelPiHardCantor α T) {g : (ℕ → Bool) → (ℕ → Bool)} (hg : Continuous g)
    (hTU : T = g ⁻¹' U) : IsBorelPiHardCantor α U := by
  intro S hS
  obtain ⟨f, hf, hpre⟩ := hT S hS
  refine ⟨g ∘ f, hg.comp hf, ?_⟩
  simpa [Set.preimage_comp, hTU] using hpre

/-- The Fréchet ideal of finite subsets of `ℕ` is $\boldsymbol{\Sigma}^0_1$-hard in Cantor space. -/
theorem isBorelSigmaHardCantor_one_frechetIdeal :
    IsBorelSigmaHardCantor 1 (charSeqEquiv ℕ '' frechetIdeal ℕ) := by
  intro S hS
  have hS_open : IsOpen S := TopologicalSpace.isBorelSigma_one_iff.mp hS
  obtain ⟨W, hW_mono, hW_clopen, hS_eq⟩ := exists_monotone_isClopen_iUnion_eq hS_open
  let f : (ℕ → Bool) → (ℕ → Bool) :=
    fun x n ↦ !@decide (x ∈ W n) (Classical.propDecidable _)
  have hf_cont : Continuous f :=
    continuous_pi fun n ↦
      (continuous_of_discreteTopology (f := not)).comp (continuous_decide_mem (hW_clopen n))
  refine ⟨f, hf_cont, ?_⟩
  ext x
  simp only [Set.mem_preimage, image_charSeqEquiv_eq_preimage, mem_frechetIdeal_iff,
    charSeqEquiv_symm_apply]
  have hset : {a : ℕ | f x a = true} = {n : ℕ | x ∉ W n} := by
    ext n
    simp [f]
  rw [hset, hS_eq]
  constructor
  · intro hx
    obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hx
    refine (Set.finite_Iio N).subset fun n hn ↦ ?_
    by_contra hge
    exact hn (hW_mono (Nat.le_of_not_lt hge) hN)
  · intro hfin
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset hfin.toFinset
    have hxn : x ∈ W n := by
      by_contra hnot
      exact hn (hfin.mem_toFinset.mpr hnot)
    exact Set.mem_iUnion.mpr ⟨n, hxn⟩

/-- The Fréchet ideal of finite subsets of `ℕ` is $\boldsymbol{\Pi}^0_1$-hard in Cantor space. -/
theorem isBorelPiHardCantor_one_frechetIdeal :
    IsBorelPiHardCantor 1 (charSeqEquiv ℕ '' frechetIdeal ℕ) := by
  intro C hC
  have hCc_open : IsOpen Cᶜ :=
    TopologicalSpace.isBorelSigma_one_iff.mp (TopologicalSpace.isBorelPi_iff.mp hC)
  obtain ⟨W, _, hW_clopen, hCc_eq⟩ := exists_monotone_isClopen_iUnion_eq hCc_open
  let f : (ℕ → Bool) → (ℕ → Bool) :=
    fun x k ↦ @decide (x ∈ W (Nat.unpair k).1) (Classical.propDecidable _)
  have hf_cont : Continuous f :=
    continuous_pi fun k ↦ continuous_decide_mem (hW_clopen (Nat.unpair k).1)
  refine ⟨f, hf_cont, ?_⟩
  ext x
  simp only [Set.mem_preimage, image_charSeqEquiv_eq_preimage, mem_frechetIdeal_iff,
    charSeqEquiv_symm_apply]
  have hset : {k : ℕ | f x k = true} = {k : ℕ | x ∈ W (Nat.unpair k).1} := by
    ext k
    simp [f]
  rw [hset]
  constructor
  · intro hxC
    have hx_not : ∀ n, x ∉ W n := by
      intro n hxn
      have : x ∈ Cᶜ := by
        rw [hCc_eq]
        exact Set.mem_iUnion.mpr ⟨n, hxn⟩
      exact this hxC
    have hempty : {k : ℕ | x ∈ W (Nat.unpair k).1} = ∅ := by
      ext k
      simp [hx_not]
    rw [hempty]
    exact Set.finite_empty
  · intro hfin
    by_contra hxC
    have hxCc : x ∈ ⋃ n, W n := hCc_eq ▸ hxC
    obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hxCc
    have hinf : (Set.range (Nat.pair n₀)).Infinite :=
      Set.infinite_range_of_injective (pair_injective_right n₀)
    have hsub : Set.range (Nat.pair n₀) ⊆ {k : ℕ | x ∈ W (Nat.unpair k).1} := by
      rintro _ ⟨m, rfl⟩
      simpa using hn₀
    exact hinf (hfin.subset hsub)

/-- **Calbrix–Zafrany–van Engelen Hardness Theorem**: for every countable ordinal
$1 \le \alpha < \omega_1$, there exist Cantor-Borel free ideals $\mathcal{A}$ and $\mathcal{B}$
on `ℕ` whose characteristic images in Cantor space are $\boldsymbol{\Sigma}^0_\alpha$-hard and
$\boldsymbol{\Pi}^0_\alpha$-hard, respectively. -/
theorem exists_isFreeIdeal_isCantorBorel_hard {α : Ordinal.{0}} (hα1 : 1 ≤ α) (hα : α < ω₁) :
    (∃ 𝒜 : Set (Set ℕ), IsFreeIdeal 𝒜 ∧ IsCantorBorel 𝒜 ∧
      IsBorelSigmaHardCantor α (charSeqEquiv ℕ '' 𝒜)) ∧
    (∃ ℬ : Set (Set ℕ), IsFreeIdeal ℬ ∧ IsCantorBorel ℬ ∧
      IsBorelPiHardCantor α (charSeqEquiv ℕ '' ℬ)) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rcases hα1.eq_or_lt with rfl | hα_gt
    · exact ⟨⟨frechetIdeal ℕ, isFreeIdeal_frechetIdeal, isCantorBorel_frechetIdeal,
        isBorelSigmaHardCantor_one_frechetIdeal⟩,
        ⟨frechetIdeal ℕ, isFreeIdeal_frechetIdeal, isCantorBorel_frechetIdeal,
        isBorelPiHardCantor_one_frechetIdeal⟩⟩
    · -- Step 1: obtain a monotone cofinal sequence below α and apply the IH at each level δ n
      obtain ⟨δ, hδ_mono, hδ_bdd, hδ_cof⟩ := exists_monotone_cofinal_Ico hα_gt hα
      have hih : ∀ n,
          (∃ 𝒜 : Set (Set ℕ), IsFreeIdeal 𝒜 ∧ IsCantorBorel 𝒜 ∧
            IsBorelSigmaHardCantor (δ n) (charSeqEquiv ℕ '' 𝒜)) ∧
          (∃ ℬ : Set (Set ℕ), IsFreeIdeal ℬ ∧ IsCantorBorel ℬ ∧
            IsBorelPiHardCantor (δ n) (charSeqEquiv ℕ '' ℬ)) :=
        fun n ↦ ih (δ n) (hδ_bdd n).2 (hδ_bdd n).1 ((hδ_bdd n).2.trans hα)
      choose 𝒜₀ h𝒜₀_free h𝒜₀_borel h𝒜₀_hard using fun n ↦ (hih n).1
      choose ℬ₀ hℬ₀_free hℬ₀_borel hℬ₀_hard using fun n ↦ (hih n).2
      refine ⟨?_, ?_⟩
      · -- Step 2: Σ⁰_α-hardness via Fin ⊗ (ℬ₀ n)
        refine ⟨finFubiniIdeal ℬ₀, isFreeIdeal_finFubiniIdeal hℬ₀_free,
          isCantorBorel_finFubiniIdeal hℬ₀_borel, fun S hS ↦ ?_⟩
        obtain ⟨Q, hQ_mono, hQ_pi, hS_eq⟩ :=
          exists_monotone_isBorelPi_iUnion_eq hα_gt hδ_mono (fun n ↦ (hδ_bdd n).1) hδ_cof hS
        choose g hg_cont hg_eq using fun n ↦ hℬ₀_hard n (Q n) (hQ_pi n)
        let f : (ℕ → Bool) → (ℕ → Bool) := fun x ↦ joinCantor (fun n ↦ g n x)
        refine ⟨f, continuous_joinCantor_comp hg_cont, ?_⟩
        ext x
        rw [Set.mem_preimage, finFubiniIdeal_def, mem_charSeqEquiv_finFubiniIdeal_iff]
        have hslice : ∀ n, splitCantor (f x) n ∈ charSeqEquiv ℕ '' ℬ₀ n ↔ x ∈ Q n := by
          intro n
          simp only [f, splitCantor_joinCantor]
          rw [hg_eq n]
          rfl
        simp only [hslice, hS_eq, Set.mem_iUnion]
        exact ⟨fun ⟨N, hN⟩ ↦ Filter.eventually_atTop.mpr ⟨N, fun _ hn ↦ hQ_mono hn hN⟩,
          fun hev ↦ hev.exists⟩
      · -- Step 3: Π⁰_α-hardness via ∅ ⊗ (𝒜₀ n)
        refine ⟨directSumIdeal 𝒜₀, isFreeIdeal_directSumIdeal h𝒜₀_free,
          isCantorBorel_directSumIdeal h𝒜₀_borel, fun C hC ↦ ?_⟩
        have hCc_sig : TopologicalSpace.IsBorelSigma α Cᶜ :=
          TopologicalSpace.isBorelPi_iff.mp hC
        obtain ⟨Q, _, hQ_pi, hCc_eq⟩ :=
          exists_monotone_isBorelPi_iUnion_eq hα_gt hδ_mono (fun n ↦ (hδ_bdd n).1) hδ_cof hCc_sig
        have hD_sig : ∀ n, TopologicalSpace.IsBorelSigma (δ n) (Q n)ᶜ :=
          fun n ↦ TopologicalSpace.isBorelPi_iff.mp (hQ_pi n)
        choose g hg_cont hg_eq using fun n ↦ h𝒜₀_hard n (Q n)ᶜ (hD_sig n)
        let f : (ℕ → Bool) → (ℕ → Bool) := fun x ↦ joinCantor (fun n ↦ g n x)
        refine ⟨f, continuous_joinCantor_comp hg_cont, ?_⟩
        ext x
        rw [Set.mem_preimage, directSumIdeal_def, mem_charSeqEquiv_directSumIdeal_iff]
        have hslice : ∀ n, splitCantor (f x) n ∈ charSeqEquiv ℕ '' 𝒜₀ n ↔ x ∈ (Q n)ᶜ := by
          intro n
          simp only [f, splitCantor_joinCantor]
          rw [hg_eq n]
          rfl
        simp only [hslice, Set.mem_compl_iff]
        have hC_eq : C = (⋃ n, Q n)ᶜ := by
          rw [← hCc_eq, compl_compl]
        rw [hC_eq, Set.mem_compl_iff, Set.mem_iUnion]
        push Not
        rfl

/-- **Calbrix–Zafrany–van Engelen Theorem**: for every countable ordinal $\alpha < \omega_1$,
there exists a Cantor-Borel free ideal on `ℕ` whose characteristic image in Cantor space does not
belong to $\boldsymbol{\Sigma}^0_\alpha$. -/
theorem exists_isFreeIdeal_isCantorBorel_not_isBorelSigma {α : Ordinal.{0}} (hα : α < ω₁) :
    ∃ 𝒜 : Set (Set ℕ), IsFreeIdeal 𝒜 ∧ IsCantorBorel 𝒜 ∧
      ¬ TopologicalSpace.IsBorelSigma α (charSeqEquiv ℕ '' 𝒜) := by
  rcases eq_or_ne α 0 with rfl | hα0
  · exact ⟨frechetIdeal ℕ, isFreeIdeal_frechetIdeal, isCantorBorel_frechetIdeal,
      TopologicalSpace.not_isBorelSigma_zero⟩
  · have hα1 : 1 ≤ α := by
      simpa using Order.succ_le_of_lt (pos_iff_ne_zero.mpr hα0)
    obtain ⟨ℬ, hℬ_free, hℬ_borel, hℬ_hard⟩ :=
      (exists_isFreeIdeal_isCantorBorel_hard hα1 hα).2
    obtain ⟨D, hD_pi, hD_not_sig⟩ :=
      _root_.Descriptive.exists_isBorelPi_not_isBorelSigma_cantor hα1 hα
    refine ⟨ℬ, hℬ_free, hℬ_borel, fun hℬ_sig ↦ ?_⟩
    obtain ⟨f, hf_cont, hD_eq⟩ := hℬ_hard D (_root_.Descriptive.isBorelPi_iff.mp hD_pi)
    exact hD_not_sig (_root_.Descriptive.isBorelSigma_iff.mpr (hD_eq ▸ hℬ_sig.preimage hf_cont))

end WadgeHardness

section SeparationWitnesses

/-- Separation witness at level $1$: the characteristic image of
`PaperLib.SetTheory.CantorIdeal.frechetIdeal ℕ` is not open,
hence does not belong to $\boldsymbol{\Sigma}^0_1$. -/
theorem not_isBorelSigma_one_frechetIdeal :
    ¬ TopologicalSpace.IsBorelSigma 1 (charSeqEquiv ℕ '' frechetIdeal ℕ) := by
  intro hsig
  obtain ⟨f, hf_cont, hpre⟩ := isBorelPiHardCantor_one_frechetIdeal
    ({fun _ : ℕ ↦ false} : Set (ℕ → Bool)) TopologicalSpace.cantorFalseSingleton_isBorelPi_one
  exact TopologicalSpace.not_cantorFalseSingleton_isBorelSigma_one (hpre ▸ hsig.preimage hf_cont)

/-- Upper bound witness at level $2$: the characteristic image of
`PaperLib.SetTheory.CantorIdeal.frechetIdeal ℕ` is
$F_\sigma$, hence belongs to $\boldsymbol{\Sigma}^0_2$. -/
theorem isBorelSigma_two_frechetIdeal :
    TopologicalSpace.IsBorelSigma 2 (charSeqEquiv ℕ '' frechetIdeal ℕ) := by
  have heq : charSeqEquiv ℕ '' frechetIdeal ℕ =
      ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), (fun x : ℕ → Bool ↦ x n) ⁻¹' {false} := by
    ext x
    simp only [image_charSeqEquiv_eq_preimage, Set.mem_preimage, mem_frechetIdeal_iff,
      charSeqEquiv_symm_apply, Set.mem_iUnion, Set.mem_iInter, Set.mem_singleton_iff]
    constructor
    · intro hfin
      obtain ⟨N, hN⟩ := hfin.bddAbove
      refine ⟨N + 1, fun n hn ↦ ?_⟩
      cases hxn : x n with
      | false => rfl
      | true =>
        have hle : n ≤ N := hN hxn
        omega
    · rintro ⟨N, hN⟩
      refine (Set.finite_Iio N).subset fun n hn ↦ ?_
      by_contra hge
      have hfalse : x n = false := hN n (Nat.le_of_not_lt hge)
      simp [hfalse] at hn
  rw [heq]
  refine TopologicalSpace.IsBorelSigma.iUnion fun N ↦ ?_
  have hclosed : IsClosed (⋂ n : ℕ, ⋂ (_ : N ≤ n), (fun x : ℕ → Bool ↦ x n) ⁻¹' {false}) :=
    isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
      (isClosed_discrete ({false} : Set Bool)).preimage (continuous_apply n)
  exact TopologicalSpace.IsBorelSigma.of_isBorelPi_lt le_rfl one_lt_two
    (hclosed.isBorelPi le_rfl)

end SeparationWitnesses

end PaperLib.Descriptive
