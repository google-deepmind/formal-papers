/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.SetTheory.Descriptive.BaireOne
public import Mathlib.Topology.Instances.CantorSet

import PaperLib.SetTheory.IteratedProperForcing.MartinsAxiomConsequences
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Existence of Uncountable Q-Sets in $\mathbb{R}$ under Martin's Axiom

This module develops basic topological properties of Q-sets (`PaperLib.Descriptive.IsQSet`) and
proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that Martin's Axiom
at $\aleph_1$ (`Cardinal.MartinsAxiom.{0} (Cardinal.aleph 1)`, and in particular
`Cardinal.MartinsAxiomFull.{0}` together with `¬ Cardinal.ContinuumHypothesis`) implies the
existence of an uncountable subset $X \subseteq \mathbb{R}$ (a **Q-set**) every subset of which
is $F_\sigma$ (`Descriptive.IsBoldfaceSigma0 2`) in the subspace topology of $X$. It also records
that every countable $T_1$ space is a Q-set and that the Cantor set `cantorSet ⊆ ℝ` is not a
Q-set.

## Main definitions

- `PaperLib.Descriptive.IsQSet`: predicate asserting that every subset of `X` is $F_\sigma$
  (`Descriptive.IsBoldfaceSigma0 2`) in the subspace topology of `X`.

## Main results

- `PaperLib.Descriptive.isQSet_iff_forall_isGδ`, `PaperLib.Descriptive.IsQSet.isBaireOne`,
  `PaperLib.Descriptive.isQSet_of_countable`, `PaperLib.Descriptive.IsQSet.of_isEmbedding`,
  `PaperLib.Descriptive.isQSet_iff_of_homeomorph`: $G_\delta$ and Baire-class-1 characterizations,
  countable $T_1$ base cases, and invariance under embeddings, subspaces, and homeomorphisms.
- `PaperLib.Descriptive.exists_uncountable_qSet_real_of_martinsAxiom_aleph_one`: construction of
  an uncountable Q-set $X \subseteq \mathbb{R}$ from
  `Cardinal.MartinsAxiom.{0} (Cardinal.aleph 1)` via almost-disjoint coding.
- `PaperLib.Descriptive.exists_uncountable_qSet_real_of_martinsAxiomFull_not_ch`: corollary under
  `Cardinal.MartinsAxiomFull.{0}` and `¬ Cardinal.ContinuumHypothesis`.
- `PaperLib.Descriptive.not_isQSet_cantorSet`: explicit witness that `cantorSet ⊆ ℝ` is not a
  Q-set.

## References

- D. A. Martin and R. M. Solovay, *Internal Cohen extensions*, Ann. Math. Logic **2** (1970),
  no. 2, 143–178, doi:10.1016/0003-4843(70)90009-4.
- A. W. Miller, *Special subsets of the real line*, in *Handbook of Set-Theoretic Topology*,
  North-Holland, Amsterdam, 1984, pp. 201–233, doi:10.1016/b978-0-444-86580-9.50008-2.
- K. Kunen, *Set Theory: An Introduction to Independence Proofs*, Studies in Logic and the
  Foundations of Mathematics **102**, North-Holland, Amsterdam, 1980, ISBN 0-444-85401-0.
* Marek Balcerzak, Ľubica Holá, Olena Karlova, Piotr Szuca, *Borel 1 type mappings and the
  respective equi-families*, arXiv:2512.15912 (2025) (source licensed under CC BY 4.0).

## Tags

Q-set, Martin's axiom, almost-disjoint coding, descriptive set theory, F-sigma
-/

public section

open Descriptive Filter Set TopologicalSpace Topology
open scoped Cardinal

namespace PaperLib.Descriptive

section Basic

/-- A topological space `X` is a **Q-set** (`PaperLib.Descriptive.IsQSet X`) if every subset
`Y : Set X` is an $F_\sigma$-set (`Descriptive.IsBoldfaceSigma0 2 Y`) in `X`. -/
@[expose]
def IsQSet (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ Y : Set X, IsBoldfaceSigma0 2 Y

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Characterization of `PaperLib.Descriptive.IsQSet` asserting that every subset is
$\boldsymbol{\Sigma}^0_2$. -/
theorem isQSet_iff :
    IsQSet X ↔ ∀ Y : Set X, IsBoldfaceSigma0 2 Y :=
  Iff.rfl

/-- Every subset of a Q-set is $\boldsymbol{\Sigma}^0_2$ ($F_\sigma$). -/
theorem IsQSet.isBoldfaceSigma0_two (hX : IsQSet X) (S : Set X) :
    IsBoldfaceSigma0 2 S :=
  hX S

/-- Every subset of a Q-set is $\boldsymbol{\Pi}^0_2$ ($G_\delta$). -/
theorem IsQSet.isBoldfacePi0_two (hX : IsQSet X) (S : Set X) :
    IsBoldfacePi0 2 S :=
  isBoldfaceSigma0_compl_iff.mp (hX Sᶜ)

/-- Every subset of a Q-set is $\boldsymbol{\Delta}^0_2$. -/
theorem IsQSet.isBoldfaceDelta0_two (hX : IsQSet X) (S : Set X) :
    IsBoldfaceDelta0 2 S :=
  ⟨hX S, hX.isBoldfacePi0_two S⟩

/-- Every subset of a Q-set is $G_\delta$. -/
theorem IsQSet.isGδ (hX : IsQSet X) (S : Set X) : IsGδ S :=
  isBoldfacePi0_two_iff_isGδ.mp (hX.isBoldfacePi0_two S)

/-- A topological space is a Q-set if and only if every subset is $G_\delta$. -/
theorem isQSet_iff_forall_isGδ : IsQSet X ↔ ∀ S : Set X, IsGδ S :=
  ⟨fun hX S ↦ hX.isGδ S, fun h S ↦ by
    simpa only [compl_compl] using isBoldfaceSigma0_compl_iff.mpr
      (isBoldfacePi0_two_iff_isGδ.mpr (h Sᶜ))⟩

/-- Every function from a Q-set to any topological space is Baire class 1
($F_\sigma$-measurable). -/
theorem IsQSet.isBaireOne (hX : IsQSet X) (f : X → Y) : IsBaireOne f :=
  isBaireOne_iff.mpr fun V _ ↦ hX (f ⁻¹' V)

/-- Every subsingleton topological space is a Q-set. -/
theorem isQSet_of_subsingleton [Subsingleton X] : IsQSet X := by
  intro S
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact IsBoldfaceSigma0.empty
  · have hS : S = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
    rw [hS]
    exact IsBoldfaceSigma0.univ

/-- Every countable $T_1$ topological space is a Q-set. -/
theorem isQSet_of_countable [Countable X] [T1Space X] : IsQSet X := by
  intro S
  have hS : S = ⋃ x : S, ({(x : X)} : Set X) := by
    ext z
    simp only [mem_iUnion, mem_singleton_iff, Subtype.exists]
    exact ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨_, hy, hzy⟩ ↦ hzy ▸ hy⟩
  rw [hS]
  exact IsBoldfaceSigma0.iUnion fun _ ↦
    (isBoldfacePi0_one_iff.mpr isClosed_singleton).isBoldfaceSigma0_succ

/-- The Q-set property transfers backward along topological embeddings. -/
theorem IsQSet.of_isEmbedding {f : X → Y} (hf : Topology.IsEmbedding f) (hY : IsQSet Y) :
    IsQSet X := by
  intro S
  rw [← hf.injective.preimage_image S]
  exact (hY (f '' S)).preimage hf.continuous

/-- Every subspace of a Q-set is a Q-set. -/
theorem IsQSet.subtype (hX : IsQSet X) (s : Set X) : IsQSet s :=
  hX.of_isEmbedding IsEmbedding.subtypeVal

/-- Being a Q-set is a topological invariant (preserved by homeomorphisms). -/
theorem isQSet_iff_of_homeomorph (e : X ≃ₜ Y) : IsQSet X ↔ IsQSet Y :=
  ⟨fun h ↦ h.of_isEmbedding e.symm.isEmbedding, fun h ↦ h.of_isEmbedding e.isEmbedding⟩

end Basic

/-- Under `Cardinal.MartinsAxiom.{0} (Cardinal.aleph 1)`, there exists an uncountable subset
`X : Set ℝ` such that `IsQSet X` holds (every subset of `X` is $F_\sigma$ in `X`). -/
theorem exists_uncountable_qSet_real_of_martinsAxiom_aleph_one
    (hma1 : Cardinal.MartinsAxiom.{0} (Cardinal.aleph 1)) :
    ∃ X : Set ℝ, ¬ X.Countable ∧ IsQSet X := by
  classical
  -- Step 1: Extract an almost-disjoint family `A₀ ⊆ 𝒫(ℕ)` of cardinality `ℵ₁`.
  obtain ⟨𝒜, hAD, h𝒜card⟩ := Forcing.exists_continuum_almostDisjointFamily
  have haleph1_le : Cardinal.aleph 1 ≤ Cardinal.mk (Set.univ : Set 𝒜) := by
    rw [Cardinal.mk_univ, h𝒜card]
    exact Cardinal.aleph_one_le_continuum
  obtain ⟨B₀, _, hB₀card⟩ := Cardinal.le_mk_iff_exists_subset.mp haleph1_le
  let A₀ : Set (Set ℕ) := (Subtype.val : 𝒜 → Set ℕ) '' B₀
  have hA₀_sub : A₀ ⊆ 𝒜 := by rintro _ ⟨a, _, rfl⟩; exact a.property
  have hA₀_ad : Forcing.IsAlmostDisjointFamily A₀ :=
    ⟨fun a ha ↦ hAD.1 a (hA₀_sub ha), hAD.2.mono hA₀_sub⟩
  have hA₀_card : Cardinal.mk A₀ = Cardinal.aleph 1 := by
    rw [← hB₀card]
    exact Cardinal.mk_image_eq Subtype.val_injective
  -- Step 2: Embed `A₀` into `cantorSet ⊆ ℝ` via indicator sequences to obtain `X`.
  let ind (a : Set ℕ) : ℕ → Bool := fun n ↦ decide (n ∈ a)
  have hind_inj : Function.Injective ind := by
    intro a b hab
    ext n
    have hn : ind a n = ind b n := congrFun hab n
    simp only [ind, decide_eq_decide] at hn
    exact hn
  let e : cantorSet ≃ₜ (ℕ → Bool) := cantorSetHomeomorphNatToBool
  let φ : Set ℕ → ℝ := fun a ↦ (e.symm (ind a)).val
  have hφ_inj : Function.Injective φ :=
    Subtype.val_injective.comp (e.symm.injective.comp hind_inj)
  let X : Set ℝ := φ '' A₀
  have hX_unc : ¬ X.Countable := by
    intro hcnt
    have hle : Cardinal.mk X ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr hcnt
    rw [Cardinal.mk_image_eq hφ_inj, hA₀_card] at hle
    exact not_le_of_gt Cardinal.aleph0_lt_aleph_one hle
  have hX_cantor : X ⊆ cantorSet := by
    rintro _ ⟨a, _, rfl⟩
    exact (e.symm (ind a)).property
  -- Step 3: For any `Y : Set X`, code `Y` by `S : Set ℕ` via Martin's Axiom.
  refine ⟨X, hX_unc, fun Y ↦ ?_⟩
  let Y_A : Set A₀ := {a : A₀ | ⟨φ a.val, mem_image_of_mem φ a.property⟩ ∈ Y}
  obtain ⟨S, hS_code⟩ := Forcing.exists_almostDisjoint_coding_of_martinsAxiom hma1 hA₀_ad
    (by simp [hA₀_card]) Y_A
  let codeOf (x : X) : A₀ :=
    ⟨(mem_image _ _ _).mp x.property |>.choose, (mem_image _ _ _).mp x.property |>.choose_spec.1⟩
  have hcodeOf_eq (x : X) : φ (codeOf x).val = x.val :=
    ((mem_image _ _ _).mp x.property).choose_spec.2
  have hx_mem_Y_iff (x : X) : x ∈ Y ↔ (S ∩ (codeOf x).val).Finite := by
    rw [hS_code (codeOf x)]
    simp only [Y_A, Set.mem_ofPred_eq]
    have hsub_eq : (⟨φ (codeOf x).val, mem_image_of_mem φ (codeOf x).property⟩ : X) = x :=
      Subtype.ext (hcodeOf_eq x)
    rw [hsub_eq]
  -- Step 4: Express `Yᶜ` as a countable intersection of open sets in `X`, hence `Y` is `F_σ`.
  let bitMap (m : ℕ) : X → Bool :=
    fun x ↦ (e ⟨x.val, hX_cantor x.property⟩) m
  have hbitMap_cont (m : ℕ) : Continuous (bitMap m) := by
    have h1 : Continuous (fun x : X ↦ (⟨x.val, hX_cantor x.property⟩ : cantorSet)) :=
      continuous_subtypeVal.subtype_mk _
    exact (continuous_apply m).comp (e.continuous.comp h1)
  have hbit_iff (m : ℕ) (x : X) : bitMap m x = true ↔ m ∈ (codeOf x).val := by
    have hx_eq : (⟨x.val, hX_cantor x.property⟩ : cantorSet) = e.symm (ind (codeOf x).val) :=
      Subtype.ext (hcodeOf_eq x).symm
    simp only [bitMap, hx_eq, e.apply_symm_apply, ind, decide_eq_true_eq]
  let clopenBit (m : ℕ) : Set X := bitMap m ⁻¹' {true}
  have hclopenBit_open (m : ℕ) : IsOpen (clopenBit m) :=
    (isOpen_discrete _).preimage (hbitMap_cont m)
  have hYc_eq : Yᶜ = ⋂ N : ℕ, ⋃ m : {m : ℕ // N ≤ m ∧ m ∈ S}, clopenBit m.val := by
    ext x
    simp only [mem_compl_iff, hx_mem_Y_iff, mem_iInter, mem_iUnion, clopenBit, mem_preimage,
      mem_singleton_iff, hbit_iff, Subtype.exists]
    rw [← Set.not_infinite, not_not]
    constructor
    · intro hinf N
      obtain ⟨m, ⟨hmS, hma⟩, hmn⟩ := hinf.exists_gt N
      exact ⟨m, ⟨hmn.le, hmS⟩, hma⟩
    · intro hall
      refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
      obtain ⟨m, ⟨hmn, hmS⟩, hma⟩ := hall (N + 1)
      exact ⟨m, ⟨hmS, hma⟩, Nat.lt_of_succ_le hmn⟩
  have hGδ : IsGδ Yᶜ :=
    isGδ_iff_eq_iInter_nat.mpr ⟨fun N ↦ ⋃ m : {m : ℕ // N ≤ m ∧ m ∈ S}, clopenBit m.val,
      fun N ↦ isOpen_iUnion fun m ↦ hclopenBit_open m.val, hYc_eq⟩
  simpa only [compl_compl] using isBoldfaceSigma0_compl_iff.mpr
    (isBoldfacePi0_two_iff_isGδ.mpr hGδ)

/-- Under `Cardinal.MartinsAxiomFull.{0}` and `¬ Cardinal.ContinuumHypothesis`, there exists an
uncountable Q-set `X : Set ℝ`. -/
theorem exists_uncountable_qSet_real_of_martinsAxiomFull_not_ch
    (hma : Cardinal.MartinsAxiomFull.{0}) (hnc : ¬ Cardinal.ContinuumHypothesis) :
    ∃ X : Set ℝ, ¬ X.Countable ∧ IsQSet X :=
  exists_uncountable_qSet_real_of_martinsAxiom_aleph_one
    (hma.martinsAxiom_aleph_one_of_not_continuumHypothesis hnc)

private lemma dense_eventually_eq_bool (b : Bool) :
    Dense {s : ℕ → Bool | ∃ N : ℕ, ∀ n ≥ N, s n = b} := by
  rw [dense_iff_inter_open]
  intro W hWo ⟨t, htW⟩
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hWo t htW
  let N : ℕ := I.sup id + 1
  let s : ℕ → Bool := fun n ↦ if n < N then t n else b
  refine ⟨s, hsub fun i hi ↦ ?_, ⟨N, fun n hn ↦ ?_⟩⟩
  · have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have hsi : s i = t i := ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hiN)
    rw [hsi]
    exact (hu i hi).2
  · exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (not_lt.mpr hn hlt)

/-- Sharpness witness: the Cantor set `cantorSet ⊆ ℝ` is uncountable and fails to be a Q-set
(a countable dense subset of `cantorSet` is not $G_\delta$ in `cantorSet`, so its complement is
not $F_\sigma$). -/
theorem not_isQSet_cantorSet : ¬ IsQSet cantorSet := by
  intro hQ
  let e : cantorSet ≃ₜ (ℕ → Bool) := cantorSetHomeomorphNatToBool
  let E : Set (ℕ → Bool) := {s : ℕ → Bool | ∃ N : ℕ, ∀ n ≥ N, s n = false}
  let A : Set cantorSet := e ⁻¹' E
  have hGδ : IsGδ A := hQ.isGδ A
  -- Step 1: Show `A` is countable and both `A` and `Aᶜ` are dense in `cantorSet`.
  have hE_cnt : E.Countable := by
    have heq : E = ⋃ N : ℕ, {s : ℕ → Bool | ∀ n ≥ N, s n = false} := by
      ext s
      simp only [E, Set.mem_ofPred_eq, mem_iUnion]
    rw [heq]
    refine Set.countable_iUnion fun N ↦ ?_
    let proj : {s : ℕ → Bool | ∀ n ≥ N, s n = false} → (Fin N → Bool) := fun s i ↦ s.val i.val
    have hinj : Function.Injective proj := by
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ h
      ext n
      by_cases hn : n < N
      · exact congrFun h ⟨n, hn⟩
      · exact (hs₁ n (not_lt.mp hn)).trans (hs₂ n (not_lt.mp hn)).symm
    exact Set.countable_coe_iff.mp hinj.countable
  have hA_cnt : A.Countable := hE_cnt.preimage e.injective
  have hE_dense : Dense E := dense_eventually_eq_bool false
  have hEc_dense : Dense Eᶜ := by
    refine (dense_eventually_eq_bool true).mono ?_
    rintro s ⟨N, hN⟩ ⟨M, hM⟩
    have h1 : s (max M N) = true := hN (max M N) (le_max_right M N)
    have h2 : s (max M N) = false := hM (max M N) (le_max_left M N)
    exact Bool.noConfusion (h1.symm.trans h2)
  have hA_dense : Dense A := hE_dense.preimage e.isOpenMap
  have hAc_dense : Dense Aᶜ := hEc_dense.preimage e.isOpenMap
  -- Step 2: Deduce `A` is meagre in the compact Hausdorff (hence Baire) space `cantorSet`.
  have hcomp : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have hne : Nonempty cantorSet := ⟨⟨0, zero_mem_cantorSet⟩⟩
  have hbaire : BaireSpace cantorSet := BaireSpace.of_t2Space_locallyCompactSpace
  have hsingleton_nd : ∀ z : cantorSet, IsNowhereDense ({z} : Set cantorSet) := by
    intro z
    rw [isClosed_singleton.isNowhereDense_iff, eq_empty_iff_forall_notMem]
    intro w hw
    have hweq : w = z := mem_singleton_iff.mp (interior_subset hw)
    subst hweq
    by_cases hz : w ∈ A
    · obtain ⟨u, hu_int, huc⟩ :=
        hAc_dense.inter_open_nonempty (interior ({w} : Set cantorSet)) isOpen_interior ⟨w, hw⟩
      exact huc (mem_singleton_iff.mp (interior_subset hu_int) ▸ hz)
    · obtain ⟨u, hu_int, hu⟩ :=
        hA_dense.inter_open_nonempty (interior ({w} : Set cantorSet)) isOpen_interior ⟨w, hw⟩
      exact hz (mem_singleton_iff.mp (interior_subset hu_int) ▸ hu)
  have hA_meagre : IsMeagre A := by
    rcases A.eq_empty_or_nonempty with hemp | hneA
    · rw [hemp]; exact IsMeagre.empty
    · obtain ⟨seq, hseq⟩ := hA_cnt.exists_eq_range hneA
      rw [hseq, ← Set.iUnion_singleton_eq_range]
      exact isMeagre_iUnion fun n ↦ (hsingleton_nd (seq n)).isMeagre
  -- Step 3: Being dense `G_δ`, `A` is also residual, contradicting Baire category.
  obtain ⟨U₀, hU₀o, hGδ_eq⟩ := isGδ_iff_eq_iInter_nat.mp hGδ
  have hres : A ∈ residual cantorSet := by
    rw [hGδ_eq]
    refine countable_iInter_mem.mpr fun n ↦
      residual_of_dense_open (hU₀o n) (hA_dense.mono (hGδ_eq ▸ iInter_subset U₀ n))
  have hres_both : (A ∩ Aᶜ) ∈ residual cantorSet := inter_mem hres hA_meagre
  rw [inter_compl_self] at hres_both
  exact (dense_of_mem_residual hres_both).nonempty.ne_empty rfl

end PaperLib.Descriptive
