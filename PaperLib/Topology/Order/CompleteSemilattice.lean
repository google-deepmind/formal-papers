/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Order.Hypercontinuous

/-!
# Complete Semilattices, Lawson Compactness, and the Flat Countable Domain

This module develops complete semilattices (`Order.IsCompleteSemilattice`, i.e., bounded-complete
directed-complete preorders), proves compactness and $T_1$ separation of the Lawson topology on
every complete semilattice via Alexander's subbasis theorem, and constructs the flat countably
infinite domain `Order.FlatNat` as a nontrivial continuous complete semilattice without binary
joins that separates continuity from hypercontinuity.

## Main definitions

* `Order.IsCompleteSemilattice`: typeclass mixin on preorders asserting directed completeness
  (`Order.IsDirectedComplete`) and existence of greatest lower bounds for all nonempty subsets.
* `Order.nonemptyInf`: chosen greatest lower bound of a nonempty subset in a complete semilattice.
* `Order.FlatNat`: flat countably infinite domain $\{\bot\} \cup \{e_n \mid n \in \mathbb{N}\}$.

## Main results

* `Order.isCompleteSemilattice_iff`, `Order.isGLB_nonemptyInf`,
  `Order.instIsCompleteSemilatticeOfCompleteLattice`,
  `Order.IsCompleteSemilattice.exists_isLUB_of_bddAbove`: basic API and bounded-above suprema for
  complete semilattices.
* `Topology.IsLawson.compactSpace_of_isCompleteSemilattice`,
  `Topology.IsLawson.compact_and_t1_of_isCompleteSemilattice`,
  `Topology.WithLawson.instIsCompleteSemilattice`,
  `Topology.WithLawson.compactSpace_of_isCompleteSemilattice`: Lawson compactness and $T_1$
  separation of complete semilattices.
* `Order.FlatNat.instPartialOrder`, `Order.FlatNat.instNontrivial`,
  `Order.FlatNat.instCompleteSemilattice`, `Order.FlatNat.isCompactElement`,
  `Order.FlatNat.instIsContinuousPreorder`, `Order.FlatNat.not_bddAbove_pair`,
  `Order.FlatNat.not_bddAbove_pair_elem`, `Order.FlatNat.not_upperBelow_elem`,
  `Order.FlatNat.not_isHypercontinuous`, `Topology.not_isCSpace_withUpper_flatNat`,
  `Topology.WithLawson.compact_and_t1_flatNat`: concrete non-lattice complete semilattice
  separating `Order.IsContinuousPreorder` from `Order.IsHypercontinuous` and illustrating Lawson
  compactness beyond complete lattices.

## References

* G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott,
  *A Compendium of Continuous Lattices*, Springer-Verlag, Berlin, 1980, ISBN 3-540-10111-X,
  doi:10.1007/978-3-642-67678-9.
* J. Goubault-Larrecq, *Non-Hausdorff Topology and Domain Theory*, New Mathematical Monographs,
  Cambridge University Press, 2013, doi:10.1017/cbo9781139524438.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, doi:10.1017/cbo9780511809088.
* Yinglong Song, Jinbo Yang, *Strongly Continuous Domains*, arXiv:2211.07163 (2022) (source
  licensed under CC BY 4.0).

## Tags

complete semilattice, bounded-complete dcpo, Lawson topology, Alexander subbasis theorem,
flat domain, continuous poset, hypercontinuous poset
-/

public section

open Set Filter TopologicalSpace
open scoped Topology

/-! ### 1. Complete Semilattices -/

namespace Order

section CompleteSemilattice

/-- A preorder `P` is a *complete semilattice* (or *bounded-complete dcpo*) if it is
directed-complete (`Order.IsDirectedComplete P`) and every nonempty subset `S : Set P` admits a
greatest lower bound. -/
class IsCompleteSemilattice (P : Type*) [Preorder P] : Prop extends IsDirectedComplete P where
  /-- Every nonempty subset has a greatest lower bound. -/
  exists_isGLB : ∀ ⦃S : Set P⦄, S.Nonempty → ∃ m : P, IsGLB S m

/-- Unfolding characterization of `Order.IsCompleteSemilattice`. -/
theorem isCompleteSemilattice_iff {P : Type*} [Preorder P] :
    IsCompleteSemilattice P ↔
      IsDirectedComplete P ∧ ∀ ⦃S : Set P⦄, S.Nonempty → ∃ m : P, IsGLB S m :=
  ⟨fun h ↦ ⟨h.toIsDirectedComplete, h.exists_isGLB⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsDirectedComplete := h₁, exists_isGLB := h₂ }⟩

/-- Choose a greatest lower bound of a nonempty subset in a complete semilattice. -/
noncomputable def nonemptyInf {P : Type*} [Preorder P] [IsCompleteSemilattice P]
    (S : Set P) (hne : S.Nonempty) : P :=
  (IsCompleteSemilattice.exists_isGLB hne).choose

/-- `Order.nonemptyInf S hne` is a greatest lower bound of `S`. -/
theorem isGLB_nonemptyInf {P : Type*} [Preorder P] [IsCompleteSemilattice P]
    {S : Set P} (hne : S.Nonempty) : IsGLB S (nonemptyInf S hne) :=
  (IsCompleteSemilattice.exists_isGLB hne).choose_spec

/-- Every complete lattice is a complete semilattice. -/
instance instIsCompleteSemilatticeOfCompleteLattice {L : Type*} [CompleteLattice L] :
    IsCompleteSemilattice L where
  exists_isGLB S _ := ⟨sInf S, isGLB_sInf S⟩

/-- In a complete semilattice `P`, every bounded-above subset `S : Set P` admits a least upper
bound (obtained as the greatest lower bound of the nonempty set `upperBounds S`). -/
theorem IsCompleteSemilattice.exists_isLUB_of_bddAbove {P : Type*} [Preorder P]
    [IsCompleteSemilattice P] {S : Set P} (hbdd : BddAbove S) : ∃ u : P, IsLUB S u := by
  obtain ⟨m, hm⟩ := IsCompleteSemilattice.exists_isGLB hbdd
  exact ⟨m, fun s hs ↦ hm.2 fun b hb ↦ hb hs, fun b hb ↦ hm.1 hb⟩

end CompleteSemilattice

end Order

/-! ### 2. Lawson Compactness of Complete Semilattices -/

namespace Topology

namespace IsLawson

/-- **Lawson Compactness of Complete Semilattices**: every complete semilattice equipped with the
Lawson topology is compact, proved via Alexander's subbasis theorem. -/
theorem compactSpace_of_isCompleteSemilattice (L : Type*) [PartialOrder L]
    [Order.IsCompleteSemilattice L] [TopologicalSpace L] [IsLawson L] : CompactSpace L := by
  rcases isEmpty_or_nonempty L with hEmp | _hNe
  · exact Finite.compactSpace
  -- Step 1: Express the Lawson topology via the Alexander subbasis `{L \ ↑a} ∪ σ(L)`.
  let S : Set (Set L) := {s | ∃ a : L, (Ici a)ᶜ = s} ∪ {u | IsOpen[scott L univ] u}
  have hTS : ‹TopologicalSpace L› = generateFrom S := by
    calc ‹TopologicalSpace L› = lawson L := IsLawson.topology_eq_lawson (α := L)
      _ = generateFrom {s | ∃ a : L, (Ici a)ᶜ = s} ⊓
            generateFrom {u | IsOpen[scott L univ] u} := by
          rw [lawson, lower, generateFrom_setOfPred_isOpen (scott L univ)]
      _ = generateFrom S := (generateFrom_union _ _).symm
  refine compactSpace_generateFrom hTS fun P hPS hPcov ↦ ?_
  by_contra! hnofin
  let A : Set L := {a : L | (Ici a)ᶜ ∈ P}
  let ℬ : Set (Set L) := {F : Set L | Fᶜ ∈ P ∧ IsOpen[scott L univ] Fᶜ}
  -- Step 2: Scott-closed sets in `ℬ` are lower sets closed under directed suprema.
  have hscott : ∀ {F : Set L}, F ∈ ℬ → IsLowerSet F ∧ DirSupClosed F := by
    intro F hF
    let tS : TopologicalSpace L := scott L univ
    have hIS : @IsScott L univ _ tS := ⟨rfl⟩
    have hFcl : IsClosed[tS] F := isOpen_compl_iff.mp hF.2
    exact (@IsScott.isClosed_iff_isLowerSet_and_dirSupClosed L _ tS F hIS).mp hFcl
  -- Step 3: Finite subsets of `A` are bounded above and their suprema lie in every `F ∈ ℬ`.
  have hfin_bdd : ∀ {A₀ : Set L}, A₀ ⊆ A → A₀.Finite → BddAbove A₀ := by
    intro A₀ hA₀ hA₀fin
    let Q : Set (Set L) := (fun a : L ↦ (Ici a)ᶜ) '' A₀
    have hQP : Q ⊆ P := by
      rintro _ ⟨a, ha, rfl⟩
      exact hA₀ ha
    obtain ⟨w, hw⟩ := nonempty_compl.mpr (hnofin Q hQP (hA₀fin.image _))
    rw [mem_compl_iff, mem_sUnion, not_exists] at hw
    refine ⟨w, fun a ha ↦ ?_⟩
    by_contra haw
    exact hw (Ici a)ᶜ ⟨⟨a, ha, rfl⟩, haw⟩
  have hfin_mem : ∀ {A₀ : Set L} {u : L} {F : Set L},
      A₀ ⊆ A → A₀.Finite → IsLUB A₀ u → F ∈ ℬ → u ∈ F := by
    intro A₀ u F hA₀ hA₀fin hlub hF
    let Q : Set (Set L) := insert Fᶜ ((fun a : L ↦ (Ici a)ᶜ) '' A₀)
    have hQP : Q ⊆ P := by
      refine insert_subset hF.1 ?_
      rintro _ ⟨a, ha, rfl⟩
      exact hA₀ ha
    have hQfin : Q.Finite := (hA₀fin.image _).insert _
    obtain ⟨w, hw⟩ := nonempty_compl.mpr (hnofin Q hQP hQfin)
    rw [mem_compl_iff, mem_sUnion, not_exists] at hw
    have hwF : w ∈ F := by
      by_contra hwF'
      exact hw Fᶜ ⟨mem_insert _ _, hwF'⟩
    have huw : u ≤ w := hlub.2 fun a ha ↦ by
      by_contra haw
      exact hw (Ici a)ᶜ ⟨mem_insert_of_mem _ ⟨a, ha, rfl⟩, haw⟩
    exact (hscott hF).1 huw hwF
  -- Step 4: Take `x = sup D` of finite suprema of `A` and contradict `x ∈ ⋃₀ P`.
  let D : Set L := {u : L | ∃ A₀ : Set L, A₀ ⊆ A ∧ A₀.Finite ∧ IsLUB A₀ u}
  have hDne : D.Nonempty := by
    obtain ⟨b, hb⟩ :=
      Order.IsCompleteSemilattice.exists_isLUB_of_bddAbove (P := L)
        (S := (∅ : Set L)) (hfin_bdd (empty_subset A) finite_empty)
    exact ⟨b, ∅, empty_subset A, finite_empty, hb⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro u₁ ⟨A₁, hA₁, hfin₁, hlub₁⟩ u₂ ⟨A₂, hA₂, hfin₂, hlub₂⟩
    obtain ⟨u, hlub⟩ :=
      Order.IsCompleteSemilattice.exists_isLUB_of_bddAbove (P := L)
        (hfin_bdd (union_subset hA₁ hA₂) (hfin₁.union hfin₂))
    refine ⟨u, ⟨A₁ ∪ A₂, union_subset hA₁ hA₂, hfin₁.union hfin₂, hlub⟩,
      hlub₁.2 fun a ha ↦ hlub.1 (Or.inl ha), hlub₂.2 fun a ha ↦ hlub.1 (Or.inr ha)⟩
  obtain ⟨x, hxlub⟩ := Order.IsDirectedComplete.exists_isLUB hDne hDdir
  have hAx : ∀ a ∈ A, a ≤ x := fun a ha ↦
    hxlub.1 ⟨{a}, singleton_subset_iff.mpr ha, finite_singleton a, isLUB_singleton⟩
  have hxP : x ∈ ⋃₀ P := hPcov ▸ mem_univ x
  obtain ⟨W, hWP, hxW⟩ := mem_sUnion.mp hxP
  rcases hPS hWP with ⟨a, rfl⟩ | hWscott
  · exact hxW (hAx a hWP)
  · have hWc_mem : Wᶜ ∈ ℬ := ⟨(compl_compl W).symm ▸ hWP, (compl_compl W).symm ▸ hWscott⟩
    have hDsub : D ⊆ Wᶜ := by
      rintro u ⟨A₀, hA₀, hfin₀, hlub₀⟩
      exact hfin_mem hA₀ hfin₀ hlub₀ hWc_mem
    have hxWc : x ∈ Wᶜ := (hscott hWc_mem).2 hDsub hDne hDdir hxlub
    exact hxWc hxW

/-- Every complete semilattice equipped with the Lawson topology is both compact and $T_1$. -/
theorem compact_and_t1_of_isCompleteSemilattice (L : Type*) [PartialOrder L]
    [Order.IsCompleteSemilattice L] [TopologicalSpace L] [IsLawson L] :
    CompactSpace L ∧ T1Space L :=
  ⟨compactSpace_of_isCompleteSemilattice L, inferInstance⟩

end IsLawson

namespace WithLawson

/-- `Topology.WithLawson L` inherits `Order.IsCompleteSemilattice` from `L`. -/
instance instIsCompleteSemilattice {L : Type*} [Preorder L] [Order.IsCompleteSemilattice L] :
    Order.IsCompleteSemilattice (WithLawson L) :=
  ‹Order.IsCompleteSemilattice L›

/-- Every complete semilattice equipped with `Topology.WithLawson` is compact. -/
theorem compactSpace_of_isCompleteSemilattice (L : Type*) [PartialOrder L]
    [Order.IsCompleteSemilattice L] : CompactSpace (WithLawson L) :=
  IsLawson.compactSpace_of_isCompleteSemilattice (WithLawson L)

end WithLawson

end Topology

/-! ### 3. The Flat Countable Complete Semilattice `Order.FlatNat` -/

namespace Order

/-- The flat domain `FlatNat` consisting of a least element `bot` and pairwise incomparable elements
`elem n` (`n : ℕ`): a nontrivial continuous complete semilattice without binary joins that is not
hypercontinuous. -/
inductive FlatNat : Type
  /-- Least element $\bot$. -/
  | bot : FlatNat
  /-- Countably infinite antichain elements $e_n$ above $\bot$. -/
  | elem : ℕ → FlatNat
  deriving DecidableEq

namespace FlatNat

/-- Partial order on `FlatNat`: `bot` lies below every element, and `elem m ≤ elem n ↔ m = n`. -/
instance instPartialOrder : PartialOrder FlatNat where
  le a b := a = bot ∨ a = b
  le_refl _ := Or.inr rfl
  le_trans _ _ _ hab hbc := by
    rcases hab with rfl | rfl
    · exact Or.inl rfl
    · exact hbc
  le_antisymm _ _ hab hba := by
    rcases hab with rfl | rfl
    · rcases hba with h | h <;> exact h.symm
    · rfl

/-- Unfolding characterization of `≤` on `Order.FlatNat`. -/
@[grind =]
theorem le_iff {a b : FlatNat} : a ≤ b ↔ a = bot ∨ a = b :=
  Iff.rfl

/-- `bot` is a least element in `Order.FlatNat`. -/
instance instOrderBot : OrderBot FlatNat where
  bot := bot
  bot_le _ := Or.inl rfl

/-- Simplification: `(⊥ : Order.FlatNat)` equals `FlatNat.bot`. -/
@[simp]
theorem bot_eq : (⊥ : FlatNat) = bot :=
  rfl

private theorem bot_le_priv (a : FlatNat) : bot ≤ a :=
  Or.inl rfl

private theorem le_bot_iff_priv {a : FlatNat} : a ≤ bot ↔ a = bot :=
  ⟨fun h ↦ h.elim id id, fun h ↦ Or.inl h⟩

private theorem elem_ne_bot_priv (n : ℕ) : elem n ≠ bot :=
  FlatNat.noConfusion

private theorem bot_ne_elem_priv (n : ℕ) : bot ≠ elem n :=
  FlatNat.noConfusion

/-- `elem m ≤ x` in `Order.FlatNat` holds if and only if `x = elem m`. -/
@[simp]
theorem elem_le_iff {m : ℕ} {x : FlatNat} : elem m ≤ x ↔ x = elem m :=
  ⟨fun h ↦ h.elim (fun h' ↦ False.elim (FlatNat.noConfusion h')) Eq.symm, fun h ↦ Or.inr h.symm⟩

/-- `FlatNat` is nontrivial (`bot ≠ elem 0`). -/
instance instNontrivial : Nontrivial FlatNat :=
  ⟨⟨bot, elem 0, bot_ne_elem_priv 0⟩⟩

/-- Any two distinct antichain elements `elem m` and `elem n` have no upper bound in
`Order.FlatNat`, so `Order.FlatNat` is neither a join-semilattice nor a complete lattice. -/
theorem not_bddAbove_pair {m n : ℕ} (hmn : m ≠ n) :
    ¬ BddAbove ({elem m, elem n} : Set FlatNat) := by
  rintro ⟨u, hu⟩
  have hm : u = elem m := elem_le_iff.mp (hu (Or.inl rfl))
  have hn : u = elem n := elem_le_iff.mp (hu (Or.inr rfl))
  exact hmn (FlatNat.elem.inj (hm.symm.trans hn))

/-- Distinct antichain elements `elem 0` and `elem 1` have no upper bound in `Order.FlatNat`, so
`Order.FlatNat` is neither a join-semilattice nor a complete lattice. -/
theorem not_bddAbove_pair_elem : ¬ BddAbove ({elem 0, elem 1} : Set FlatNat) :=
  not_bddAbove_pair Nat.zero_ne_one

/-- Every nonempty directed subset of `FlatNat` has a maximum element (hence a least upper bound),
and every nonempty subset of `FlatNat` has a greatest lower bound. -/
instance instCompleteSemilattice : IsCompleteSemilattice FlatNat where
  exists_isLUB D hDne hDdir := by
    by_cases hex : ∃ n : ℕ, elem n ∈ D
    · obtain ⟨n, hnD⟩ := hex
      refine ⟨elem n, fun d hdD ↦ ?_, fun b hb ↦ hb hnD⟩
      obtain ⟨c, _, hnc, hdc⟩ := hDdir (elem n) hnD d hdD
      rcases hnc with h | rfl
      · exact False.elim (elem_ne_bot_priv n h)
      · exact hdc
    · push Not at hex
      have hDbot : ∀ d ∈ D, d = bot := fun d hdD ↦ by
        cases d with
        | bot => rfl
        | elem n => exact absurd hdD (hex n)
      obtain ⟨d₀, hd₀⟩ := hDne
      exact ⟨bot, fun d hd ↦ Or.inl (hDbot d hd), fun b hb ↦ (hDbot d₀ hd₀) ▸ hb hd₀⟩
  exists_isGLB S hSne := by
    by_cases hsub : ∃ x : FlatNat, ∀ s ∈ S, s = x
    · obtain ⟨x, hx⟩ := hsub
      obtain ⟨s₀, hs₀⟩ := hSne
      exact ⟨x, fun s hs ↦ Or.inr (hx s hs).symm, fun b hb ↦ (hx s₀ hs₀) ▸ hb hs₀⟩
    · refine ⟨bot, fun _ _ ↦ bot_le_priv _, fun b hb ↦ ?_⟩
      cases b with
      | bot => exact bot_le_priv _
      | elem n =>
        exfalso
        apply hsub
        refine ⟨elem n, fun s hs ↦ ?_⟩
        exact elem_le_iff.mp (hb hs)

/-- Every element of `FlatNat` is compact (`IsCompactElement`), so `FlatNat` is a continuous
preorder. -/
theorem isCompactElement (a : FlatNat) : IsCompactElement a := by
  intro D u hDne _hDdir hDlub hau
  cases a with
  | bot =>
    obtain ⟨d, hdD⟩ := hDne
    exact ⟨d, hdD, bot_le_priv d⟩
  | elem n =>
    have hu : u = elem n := elem_le_iff.mp hau
    subst hu
    by_contra! hnot
    have hDbot : ∀ d ∈ D, d ≤ bot := fun d hdD ↦ by
      cases d with
      | bot => exact bot_le_priv bot
      | elem m =>
        have heq : elem n = elem m := elem_le_iff.mp (hDlub.1 hdD)
        cases heq
        exact absurd le_rfl (hnot (elem n) hdD)
    exact absurd (le_bot_iff_priv.mp (hDlub.2 hDbot)) (elem_ne_bot_priv n)

/-- `FlatNat` is a continuous preorder. -/
instance instIsContinuousPreorder : IsContinuousPreorder FlatNat where
  nonempty_wayBelow a := ⟨a, (isCompactElement a).wayBelow_of_le le_rfl⟩
  directedOn_wayBelow a _ hx _ hy :=
    ⟨a, (isCompactElement a).wayBelow_of_le le_rfl, hx.le_of_preorder, hy.le_of_preorder⟩
  isLUB_wayBelow a :=
    ⟨fun _ hx ↦ hx.le_of_preorder, fun _ hb ↦ hb ((isCompactElement a).wayBelow_of_le le_rfl)⟩

/-- In `FlatNat`, no `elem m` is upper-below `elem n`, because every nonempty upper-open subset is
cofinite on `{elem k | k : ℕ}`. -/
theorem not_upperBelow_elem (m n : ℕ) : ¬ UpperBelow (elem m) (elem n) := by
  intro h
  obtain ⟨U, hUopen, hnU, hUsub⟩ := upperBelow_iff.mp h
  let instTop : TopologicalSpace FlatNat := Topology.upper FlatNat
  have instUpper : Topology.IsUpper FlatNat := ⟨rfl⟩
  obtain ⟨B, ⟨F, hFfin, rfl⟩, _hnB, hBU⟩ :=
    (@Topology.IsUpper.isTopologicalBasis FlatNat _ instTop instUpper).isOpen_iff.mp
      hUopen (elem n) hnU
  have hFimg : (Set.image elem (univ : Set ℕ)).Infinite :=
    Set.infinite_univ.image fun _ _ _ _ h ↦ FlatNat.elem.inj h
  have hFins : (insert (elem m) F).Finite := hFfin.insert (elem m)
  obtain ⟨x, ⟨k, _, rfl⟩, hxnot⟩ := (hFimg.sdiff hFins).nonempty
  have hk_ne_m : k ≠ m := fun hkm ↦ hxnot (hkm ▸ mem_insert (elem m) F)
  have hk_not_F : elem k ∉ F := fun hkF ↦ hxnot (mem_insert_of_mem (elem m) hkF)
  have hkB : elem k ∈ (lowerClosure F : Set FlatNat)ᶜ := by
    intro hlow
    obtain ⟨b, hbF, hkb⟩ := mem_lowerClosure.mp hlow
    cases elem_le_iff.mp hkb
    exact hk_not_F hbF
  have hmk : elem m ≤ elem k := hUsub (hBU hkB)
  exact hk_ne_m (FlatNat.elem.inj (elem_le_iff.mp hmk))

/-- `FlatNat` is a continuous complete semilattice that is not hypercontinuous, separating
`Order.IsContinuousPreorder` from `Order.IsHypercontinuous`. -/
theorem not_isHypercontinuous : ¬ IsHypercontinuous FlatNat := by
  intro h
  have hle : elem 0 ≤ bot := (h.isLUB_upperBelow (elem 0)).2 fun x hx ↦ by
    cases x with
    | bot => exact bot_le_priv _
    | elem m => exact absurd hx (not_upperBelow_elem m 0)
  exact elem_ne_bot_priv 0 (le_bot_iff_priv.mp hle)

end FlatNat

end Order

namespace Topology

/-- `Topology.WithUpper Order.FlatNat` is not a $C$-space. -/
theorem not_isCSpace_withUpper_flatNat : ¬ IsCSpace (WithUpper Order.FlatNat) :=
  fun h ↦ Order.FlatNat.not_isHypercontinuous (WithUpper.isCSpace_iff_isHypercontinuous.mp h)

/-- `Topology.WithLawson Order.FlatNat` is compact and $T_1$, providing an example of a
Lawson-compact complete semilattice without a top element or binary joins. -/
theorem WithLawson.compact_and_t1_flatNat :
    CompactSpace (WithLawson Order.FlatNat) ∧ T1Space (WithLawson Order.FlatNat) :=
  IsLawson.compact_and_t1_of_isCompleteSemilattice (WithLawson Order.FlatNat)

end Topology
