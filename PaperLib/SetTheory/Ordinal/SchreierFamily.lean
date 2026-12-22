/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Ordinal.Exponential
public import Mathlib.SetTheory.Ordinal.Rank
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import PaperLib.SetTheory.Ordinal.Hessenberg

/-!
# Schreier Families, End-Extension Ranks, and Cantor-Space Compactness

This module develops the transfinite hierarchy of Schreier families $\mathcal{S}_\alpha$
($\alpha < \omega_1$) on `Finset ℕ`, their hereditary property, compactness in the Cantor space
`ℕ → Bool`, and the exact ordinal rank computation
$\mathrm{rk}(\mathcal{S}_\alpha, \prec^\star) = \omega^\alpha + 1$.
All constructions and results are established under standard Lean axioms.

## Main definitions

- `Finset.NatLeFinset`, `Finset.StrictBefore`, `Finset.IsEndExt`, `Finset.EndExtRel`,
  `Finset.endExtRank`: threshold $n \le A$, block-precedence $A < B$, one-step strict
  end-extension $A \prec^\star B$, restricted relation, and ordinal rank.
- `Ordinal.fundamentalSeq`: fundamental sequences for countable limit ordinals `< ω₁`.
- `Ordinal.schreierFamily`: transfinite Alspach–Argyros Schreier hierarchy $\mathcal{S}_\alpha$
  on `Finset ℕ`.
- `Finset.toCantor`: characteristic indicator embedding of `Finset ℕ` into `ℕ → Bool`.

## Main results

- `Ordinal.strictMono_fundamentalSeq`, `Ordinal.fundamentalSeq_lt`, `Ordinal.iSup_fundamentalSeq`:
  strict monotonicity, bound, and cofinality of `Ordinal.fundamentalSeq`.
- `Ordinal.schreierFamily_zero`, `Ordinal.schreierFamily_add_one`, `Ordinal.schreierFamily_succ`,
  `Ordinal.schreierFamily_limit`, `Ordinal.empty_mem_schreierFamily`,
  `Ordinal.singleton_mem_schreierFamily`, `Ordinal.schreierFamily_hereditary`,
  `Ordinal.mem_schreierFamily_one_iff`: recursion equations, closure/hereditary properties, and
  $\mathcal{S}_1$ characterization.
- `Ordinal.wellFounded_endExtRel_schreierFamily`, `Ordinal.rank_empty_schreierFamily`,
  `Ordinal.endExtRank_schreierFamily`, `Ordinal.endExtRank_schreierFamily_zero`,
  `Ordinal.endExtRank_schreierFamily_one`: well-foundedness and exact rank $\omega^\alpha + 1$.
- `Finset.isClosed_image_toCantor_of_hereditary`, `Finset.isCompact_image_toCantor_of_hereditary`,
  `Ordinal.isClosed_image_toCantor_schreierFamily`,
  `Ordinal.isCompact_image_toCantor_schreierFamily`: closedness and compactness in `ℕ → Bool`.
- `Ordinal.mem_schreierFamily_one_234`, `Ordinal.notMem_schreierFamily_one_123`: concrete
  $\mathcal{S}_1$ membership and non-membership witnesses.

## References

* J. Schreier, *Ein Gegenbeispiel zur Theorie der schwachen Konvergenz*, Studia Math. **2**
  (1930), 58–62, doi:10.4064/sm-2-1-58-62.
* D. E. Alspach and S. A. Argyros, *Complexity of weakly null sequences*, Dissertationes Math.
  **321** (1992), 1–44, arXiv:math/9202204, doi:10.48550/arXiv.math/9202204.
* S. A. Argyros and S. Todorčević, *Ramsey Methods in Analysis*, Advanced Courses in
  Mathematics — CRM Barcelona, Birkhäuser, Basel, 2005, ISBN 978-3-7643-7360-3,
  doi:10.1007/3-7643-7360-1.
* S. Todorčević, *Introduction to Ramsey Spaces*, Annals of Mathematics Studies **174**,
  Princeton University Press, 2010, ISBN 978-0-691-14541-9, doi:10.1515/9781400835409.
* Florent P. Baudier, Christian Rosendal, *Abstract embeddability ranks*, arXiv:2305.13505
  (2023) (source licensed under CC BY 4.0).

## Tags

Schreier family, countable ordinal, fundamental sequence, end-extension rank, Cantor space,
compactness
-/

public section

section FinsetOrderRelations

namespace Finset

/-- A natural number $n$ bounds $A \subseteq \mathbb{N}$ from below ($n \le A$) when
$\forall a \in A,\; n \le a$. -/
@[expose] def NatLeFinset (n : ℕ) (A : Finset ℕ) : Prop := ∀ a ∈ A, n ≤ a

/-- Unfolding identity for `Finset.NatLeFinset`. -/
theorem natLeFinset_def (n : ℕ) (A : Finset ℕ) : NatLeFinset n A = ∀ a ∈ A, n ≤ a := rfl

/-- Characterization of `Finset.NatLeFinset`. -/
@[grind =] theorem natLeFinset_iff (n : ℕ) (A : Finset ℕ) :
    NatLeFinset n A ↔ ∀ a ∈ A, n ≤ a := Iff.rfl

@[simp] theorem natLeFinset_empty (n : ℕ) : NatLeFinset n ∅ := by simp [NatLeFinset]

@[simp] theorem natLeFinset_zero (A : Finset ℕ) : NatLeFinset 0 A := by simp [NatLeFinset]

@[simp, grind =] theorem natLeFinset_singleton (n a : ℕ) :
    NatLeFinset n {a} ↔ n ≤ a := by simp [NatLeFinset]

@[simp, grind =] theorem natLeFinset_insert (n a : ℕ) (A : Finset ℕ) :
    NatLeFinset n (insert a A) ↔ n ≤ a ∧ NatLeFinset n A := by simp [NatLeFinset]

@[simp, grind =] theorem natLeFinset_union (n : ℕ) (A B : Finset ℕ) :
    NatLeFinset n (A ∪ B) ↔ NatLeFinset n A ∧ NatLeFinset n B := by
  simp [NatLeFinset, or_imp, forall_and]

/-- `NatLeFinset n` is downward closed under subset inclusion. -/
theorem NatLeFinset.subset {n : ℕ} {A B : Finset ℕ} (hB : NatLeFinset n B) (hAB : A ⊆ B) :
    NatLeFinset n A := fun a ha ↦ hB a (hAB ha)

/-- `NatLeFinset n A` is antitone in the lower bound `n`. -/
theorem NatLeFinset.mono {m n : ℕ} {A : Finset ℕ} (hmn : m ≤ n) (hA : NatLeFinset n A) :
    NatLeFinset m A := fun a ha ↦ hmn.trans (hA a ha)

/-- For nonempty `A`, `NatLeFinset n A` holds iff `n ≤ A.min' hA`. -/
theorem natLeFinset_iff_le_min' {n : ℕ} {A : Finset ℕ} (hA : A.Nonempty) :
    NatLeFinset n A ↔ n ≤ A.min' hA := (Finset.le_min'_iff A hA).symm

/-- $A \subseteq \mathbb{N}$ strictly precedes $B \subseteq \mathbb{N}$ ($A < B$) when
$a < b$ for all $a \in A$ and $b \in B$. -/
@[expose] def StrictBefore (A B : Finset ℕ) : Prop := ∀ a ∈ A, ∀ b ∈ B, a < b

/-- Unfolding identity for `Finset.StrictBefore`. -/
theorem strictBefore_def (A B : Finset ℕ) : StrictBefore A B = ∀ a ∈ A, ∀ b ∈ B, a < b := rfl

/-- Characterization of `Finset.StrictBefore`. -/
@[grind =] theorem strictBefore_iff (A B : Finset ℕ) :
    StrictBefore A B ↔ ∀ a ∈ A, ∀ b ∈ B, a < b := Iff.rfl

@[simp] theorem strictBefore_empty_left (B : Finset ℕ) : StrictBefore ∅ B := by simp [StrictBefore]

@[simp] theorem strictBefore_empty_right (A : Finset ℕ) : StrictBefore A ∅ := by simp [StrictBefore]

@[simp, grind =] theorem strictBefore_singleton_singleton (a b : ℕ) :
    StrictBefore {a} {b} ↔ a < b := by simp [StrictBefore]

@[simp, grind =] theorem strictBefore_union_left (A₁ A₂ B : Finset ℕ) :
    StrictBefore (A₁ ∪ A₂) B ↔ StrictBefore A₁ B ∧ StrictBefore A₂ B := by
  simp only [StrictBefore, Finset.mem_union]; aesop

@[simp, grind =] theorem strictBefore_union_right (A B₁ B₂ : Finset ℕ) :
    StrictBefore A (B₁ ∪ B₂) ↔ StrictBefore A B₁ ∧ StrictBefore A B₂ := by
  simp only [StrictBefore, Finset.mem_union]; aesop

/-- `StrictBefore` is downward closed in its left argument. -/
theorem StrictBefore.subset_left {A' A B : Finset ℕ} (h : StrictBefore A B) (hsub : A' ⊆ A) :
    StrictBefore A' B := fun a ha b hb ↦ h a (hsub ha) b hb

/-- `StrictBefore` is downward closed in its right argument. -/
theorem StrictBefore.subset_right {A B' B : Finset ℕ} (h : StrictBefore A B) (hsub : B' ⊆ B) :
    StrictBefore A B' := fun a ha b hb ↦ h a ha b (hsub hb)

/-- `StrictBefore` is downward closed in both arguments under subset inclusion. -/
theorem StrictBefore.mono {A' A B' B : Finset ℕ} (hA : A' ⊆ A) (hB : B' ⊆ B)
    (h : StrictBefore A B) : StrictBefore A' B' := (h.subset_left hA).subset_right hB

/-- Transitivity of `StrictBefore` across a nonempty intermediate set `B`. -/
theorem StrictBefore.trans {A B C : Finset ℕ} (hB : B.Nonempty) (hAB : StrictBefore A B)
    (hBC : StrictBefore B C) : StrictBefore A C :=
  let ⟨m, hm⟩ := hB; fun a ha c hc ↦ (hAB a ha m hm).trans (hBC m hm c hc)

/-- Two finite sets satisfying `StrictBefore A B` are disjoint. -/
theorem StrictBefore.disjoint {A B : Finset ℕ} (h : StrictBefore A B) : Disjoint A B :=
  Finset.disjoint_left.mpr fun a ha hb ↦ (h a ha a hb).false

/-- For nonempty `A` and `B`, `StrictBefore A B` holds iff `A.max' hA < B.min' hB`. -/
theorem strictBefore_iff_max'_lt_min' {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty) :
    StrictBefore A B ↔ A.max' hA < B.min' hB :=
  ⟨fun h ↦ (Finset.max'_lt_iff A hA).mpr fun a ha ↦ (Finset.lt_min'_iff B hB).mpr (h a ha),
   fun h a ha b hb ↦ (Finset.le_max' A a ha).trans_lt (h.trans_le (Finset.min'_le B b hb))⟩

/-- A strict upper bound `L` on `A` and `NatLeFinset L B` imply `StrictBefore A B`. -/
theorem strictBefore_of_natLeFinset {A B : Finset ℕ} {L : ℕ} (hA : ∀ a ∈ A, a < L)
    (hB : NatLeFinset L B) : StrictBefore A B := fun a ha b hb ↦ (hA a ha).trans_le (hB b hb)

/-- $A$ is a one-step strict end-extension of $B$ ($A \prec^\star B$) when $A = B \cup \{m\}$
for some $m > b$ for all $b \in B$. -/
@[expose] def IsEndExt (A B : Finset ℕ) : Prop :=
  ∃ m : ℕ, (∀ b ∈ B, b < m) ∧ A = insert m B

/-- Unfolding identity for `Finset.IsEndExt`. -/
theorem isEndExt_def (A B : Finset ℕ) :
    IsEndExt A B = ∃ m : ℕ, (∀ b ∈ B, b < m) ∧ A = insert m B := rfl

/-- Characterization of `Finset.IsEndExt`. -/
@[grind =] theorem isEndExt_iff (A B : Finset ℕ) :
    IsEndExt A B ↔ ∃ m : ℕ, (∀ b ∈ B, b < m) ∧ A = insert m B := Iff.rfl

/-- Every strict end-extension `A` of `B` is nonempty. -/
theorem nonempty_of_isEndExt {A B : Finset ℕ} (h : IsEndExt A B) : A.Nonempty := by
  obtain ⟨m, -, rfl⟩ := h; exact Finset.insert_nonempty m B

/-- If `IsEndExt A B`, then `B ⊆ A`. -/
theorem subset_of_isEndExt {A B : Finset ℕ} (h : IsEndExt A B) : B ⊆ A := by
  obtain ⟨m, -, rfl⟩ := h; exact Finset.subset_insert m B

/-- If `IsEndExt A B`, then `B ⊂ A`. -/
theorem ssubset_of_isEndExt {A B : Finset ℕ} (h : IsEndExt A B) : B ⊂ A := by
  obtain ⟨m, hm, rfl⟩ := h; exact Finset.ssubset_insert fun hmem ↦ (hm m hmem).false

/-- A one-step strict end-extension increases cardinality by `1`. -/
theorem card_eq_succ_of_isEndExt {A B : Finset ℕ} (h : IsEndExt A B) : A.card = B.card + 1 := by
  obtain ⟨m, hm, rfl⟩ := h; exact Finset.card_insert_of_notMem fun hmem ↦ (hm m hmem).false

@[simp, grind =] theorem isEndExt_empty_iff (A : Finset ℕ) :
    IsEndExt A ∅ ↔ ∃ m : ℕ, A = {m} := by simp [IsEndExt]

/-- Extending a nonempty set `B` at the top preserves its minimum element. -/
theorem min'_of_isEndExt {A B : Finset ℕ} (h : IsEndExt A B) (hB : B.Nonempty) :
    A.min' (hB.mono (subset_of_isEndExt h)) = B.min' hB := by
  obtain ⟨m, hm, rfl⟩ := h
  rw [Finset.min'_insert _ _ hB, min_eq_right (hm _ (Finset.min'_mem B hB)).le]

/-- `IsEndExt A B` holds iff `A` is nonempty and `B` is obtained by erasing `A.max'`. -/
theorem isEndExt_iff_erase_max' {A B : Finset ℕ} :
    IsEndExt A B ↔ ∃ hA : A.Nonempty, B = A.erase (A.max' hA) := by
  constructor
  · rintro ⟨m, hm, rfl⟩; refine ⟨Finset.insert_nonempty m B, ?_⟩
    have hm_max : (insert m B).max' (Finset.insert_nonempty m B) = m :=
      (Finset.max'_eq_iff _ _ m).mpr ⟨Finset.mem_insert_self m B, fun b hb ↦ by
        rcases Finset.mem_insert.mp hb with rfl | hbB; exacts [le_rfl, (hm b hbB).le]⟩
    rw [hm_max, Finset.erase_insert fun hmem ↦ (hm m hmem).false]
  · rintro ⟨hA, rfl⟩; exact ⟨A.max' hA, fun b hb ↦ Finset.lt_max'_of_mem_erase_max' A hA hb,
      (Finset.insert_erase (Finset.max'_mem A hA)).symm⟩

/-- The strict end-extension relation $\prec^\star$ restricted to a family `ℱ : Set (Finset ℕ)`. -/
@[expose] def EndExtRel (ℱ : Set (Finset ℕ)) : ℱ → ℱ → Prop := fun A B ↦ IsEndExt A.val B.val

/-- Unfolding identity for `Finset.EndExtRel`. -/
theorem endExtRel_def (ℱ : Set (Finset ℕ)) (A B : ℱ) : EndExtRel ℱ A B = IsEndExt A.val B.val := rfl

@[simp, grind =] theorem endExtRel_iff (ℱ : Set (Finset ℕ)) (A B : ℱ) :
    EndExtRel ℱ A B ↔ IsEndExt A.val B.val := Iff.rfl

/-- Ordinal end-extension rank $\mathrm{rk}(\mathcal{F}, \prec^\star) =
\bigsqcup_{A \in \mathcal{F}} (\mathrm{rank}_{(\mathcal{F}, \prec^\star)}(A) + 1)$. -/
@[expose] noncomputable def endExtRank (ℱ : Set (Finset ℕ)) (hwf : WellFounded (EndExtRel ℱ)) :
    Ordinal.{0} := ⨆ A : ℱ, Order.succ (WellFounded.rank (hwf := hwf) (EndExtRel ℱ) A)

/-- Unfolding identity for `Finset.endExtRank`. -/
theorem endExtRank_def (ℱ : Set (Finset ℕ)) (hwf : WellFounded (EndExtRel ℱ)) :
    endExtRank ℱ hwf = ⨆ A : ℱ, Order.succ (WellFounded.rank (hwf := hwf) (EndExtRel ℱ) A) :=
  rfl

private lemma lt_wfRank_iff {α : Type} {r : α → α → Prop} [hwf : WellFounded r] {a : α}
    {o : Ordinal.{0}} : o < WellFounded.rank r a ↔ ∃ b, r b a ∧ o ≤ WellFounded.rank r b := by
  rw [WellFounded.rank_eq, Ordinal.lt_iSup_iff]; simp

/-- Restriction of a well-founded end-extension relation to any subfamily remains well-founded. -/
theorem wellFounded_endExtRel_of_subset {ℱ₁ ℱ₂ : Set (Finset ℕ)} (hsub : ℱ₁ ⊆ ℱ₂)
    (hwf : WellFounded (EndExtRel ℱ₂)) : WellFounded (EndExtRel ℱ₁) :=
  InvImage.wf (fun A : ℱ₁ ↦ (⟨A.val, hsub A.property⟩ : ℱ₂)) hwf

/-- Pointwise element ranks under `EndExtRel` are monotone with respect to family inclusion. -/
theorem rank_le_rank_of_subset {ℱ₁ ℱ₂ : Set (Finset ℕ)} (hsub : ℱ₁ ⊆ ℱ₂)
    (hwf₂ : WellFounded (EndExtRel ℱ₂)) (hwf₁ : WellFounded (EndExtRel ℱ₁)) (A : ℱ₁) :
    WellFounded.rank (hwf := hwf₁) (EndExtRel ℱ₁) A ≤
      WellFounded.rank (hwf := hwf₂) (EndExtRel ℱ₂) ⟨A.val, hsub A.property⟩ := by
  induction A using hwf₁.induction with | h A ih =>
    rw [WellFounded.rank_eq, Ordinal.iSup_le_iff]; rintro ⟨B, hBA⟩; rw [Order.succ_le_iff]
    exact (ih B hBA).trans_lt (WellFounded.rank_lt_of_rel (hwf := hwf₂) hBA)

/-- A map strictly monotone along `EndExtRel ℱ` witnesses well-foundedness of `EndExtRel ℱ`. -/
theorem wellFounded_endExtRel_of_strictMono {ℱ : Set (Finset ℕ)} {Φ : ℱ → Ordinal.{0}}
    (hΦ : ∀ ⦃A B : ℱ⦄, EndExtRel ℱ A B → Φ A < Φ B) : WellFounded (EndExtRel ℱ) :=
  Subrelation.wf (fun h ↦ hΦ h) (InvImage.wf Φ wellFounded_lt)

/-- If $\Phi : \mathcal{F} \to \mathrm{Ordinal}$ is strictly monotone along `EndExtRel ℱ`, then
every element's `EndExtRel` rank is bounded above by $\Phi(A)$. -/
theorem rank_le_of_strictMono_endExtRel {ℱ : Set (Finset ℕ)} {Φ : ℱ → Ordinal.{0}}
    (hΦ : ∀ ⦃A B : ℱ⦄, EndExtRel ℱ A B → Φ A < Φ B) (hwf : WellFounded (EndExtRel ℱ))
    (A : ℱ) : WellFounded.rank (hwf := hwf) (EndExtRel ℱ) A ≤ Φ A := by
  induction A using hwf.induction with | h A ih =>
    rw [WellFounded.rank_eq, Ordinal.iSup_le_iff]; rintro ⟨B, hBA⟩; rw [Order.succ_le_iff]
    exact (ih B hBA).trans_lt (hΦ hBA)

/-- In a hereditary family `ℱ` containing `∅`, every element has rank at most the rank of `∅`. -/
theorem rank_le_rank_empty_of_hereditary {ℱ : Set (Finset ℕ)} (h0 : (∅ : Finset ℕ) ∈ ℱ)
    (hher : ∀ {A B : Finset ℕ}, B ∈ ℱ → A ⊆ B → A ∈ ℱ) (hwf : WellFounded (EndExtRel ℱ))
    (A : ℱ) : WellFounded.rank (hwf := hwf) (EndExtRel ℱ) A ≤
      WellFounded.rank (hwf := hwf) (EndExtRel ℱ) ⟨∅, h0⟩ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A.val.card = n := ⟨A.val.card, rfl⟩
  induction n generalizing A with
  | zero => have hA0 : A = ⟨∅, h0⟩ := Subtype.ext (Finset.card_eq_zero.mp hn); rw [hA0]
  | succ n ih =>
    have hAne : A.val.Nonempty := Finset.card_pos.mp (hn ▸ Nat.succ_pos n)
    have hBmem : A.val.erase (A.val.max' hAne) ∈ ℱ := hher A.property (Finset.erase_subset _ _)
    have hBcard : (A.val.erase (A.val.max' hAne)).card = n := by
      rw [Finset.card_erase_of_mem (Finset.max'_mem A.val hAne), hn]; rfl
    exact (WellFounded.rank_lt_of_rel (hwf := hwf)
      (isEndExt_iff_erase_max'.mpr ⟨hAne, rfl⟩ : EndExtRel ℱ A ⟨_, hBmem⟩)).le.trans
      (ih ⟨_, hBmem⟩ hBcard)

/-- For any hereditary $\prec^\star$-well-founded family `ℱ` containing `∅`,
$\mathrm{rk}(\mathcal{F}, \prec^\star) = \mathrm{rank}_{(\mathcal{F}, \prec^\star)}(\emptyset) + 1$.
-/
theorem endExtRank_eq_rank_empty_add_one {ℱ : Set (Finset ℕ)} (h0 : (∅ : Finset ℕ) ∈ ℱ)
    (hher : ∀ {A B : Finset ℕ}, B ∈ ℱ → A ⊆ B → A ∈ ℱ) (hwf : WellFounded (EndExtRel ℱ)) :
    endExtRank ℱ hwf = WellFounded.rank (hwf := hwf) (EndExtRel ℱ) ⟨∅, h0⟩ + 1 := by
  refine le_antisymm ?_ ?_
  · rw [endExtRank, Ordinal.iSup_le_iff]; intro A
    rw [← Order.succ_eq_add_one, Order.succ_le_succ_iff]
    exact rank_le_rank_empty_of_hereditary h0 hher hwf A
  · rw [endExtRank, ← Order.succ_eq_add_one]
    exact Ordinal.le_iSup (fun A : ℱ ↦ Order.succ (WellFounded.rank (hwf := hwf) (EndExtRel ℱ) A))
      ⟨∅, h0⟩

end Finset

end FinsetOrderRelations

section FundamentalSequence

namespace Ordinal

open scoped Ordinal

/-- Every countable limit ordinal $\alpha < \omega_1$ admits a strictly increasing fundamental
sequence $\mathbb{N} \to \alpha$ with supremum $\alpha$. -/
theorem exists_fundamentalSeq {α : Ordinal.{0}} (hα : α < ω₁) (hlim : Order.IsSuccLimit α) :
    ∃ f : ℕ → Ordinal.{0}, StrictMono f ∧ (∀ n, f n < α) ∧ ⨆ n, f n = α := by
  have hcnt := (Cardinal.countable_Iio_of_lt_omega_one hα).to_subtype
  have hne : Nonempty (Set.Iio α) := ⟨⟨0, hlim.bot_lt⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Set.Iio α)
  let f : ℕ → Ordinal.{0} := Nat.rec (e 0).val fun n fn ↦ max (Order.succ fn) (e (n + 1)).val
  have hf_lt : ∀ n, f n < α := fun n ↦ by
    induction n with
    | zero => exact (e 0).property
    | succ n ih => exact max_lt (hlim.succ_lt ih) (e _).property
  have hf_mono : StrictMono f :=
    strictMono_nat_of_lt_succ fun n ↦ (Order.lt_succ (f n)).trans_le (le_max_left _ _)
  have he_le : ∀ n, (e n).val ≤ f n := fun n ↦ by
    cases n with | zero => exact le_rfl | succ n => exact le_max_right _ _
  refine ⟨f, hf_mono, hf_lt, le_antisymm (Ordinal.iSup_le_iff.mpr fun n ↦ (hf_lt n).le)
    (le_of_forall_lt fun β hβ ↦ ?_)⟩
  obtain ⟨n, hn⟩ := he ⟨β, hβ⟩
  have hβ_eq : β = (e n).val := congrArg Subtype.val hn.symm
  have hβ_le : β ≤ f n := by rw [hβ_eq]; exact he_le n
  exact (hβ_le.trans_lt (hf_mono (Nat.lt_succ_self n))).trans_le (Ordinal.le_iSup f (n + 1))

/-- A chosen fundamental sequence `ℕ → Ordinal.{0}` for a countable limit ordinal
$\alpha < \omega_1$, defaulting to `0` off countable limit ordinals. -/
@[expose] noncomputable def fundamentalSeq (α : Ordinal.{0}) : ℕ → Ordinal.{0} := by
  classical
  exact if h : α < ω₁ ∧ Order.IsSuccLimit α then
    Classical.choose (exists_fundamentalSeq h.1 h.2) else fun _ ↦ 0

/-- Specification of `Ordinal.fundamentalSeq` on countable limit ordinals $\alpha < \omega_1$. -/
theorem fundamentalSeq_spec {α : Ordinal.{0}} (hα : α < ω₁) (hlim : Order.IsSuccLimit α) :
    StrictMono (fundamentalSeq α) ∧ (∀ n, fundamentalSeq α n < α) ∧
      ⨆ n, fundamentalSeq α n = α := by
  have h : α < ω₁ ∧ Order.IsSuccLimit α := ⟨hα, hlim⟩
  simpa [fundamentalSeq, h] using Classical.choose_spec (exists_fundamentalSeq h.1 h.2)

/-- For $\alpha < \omega_1$ limit, `Ordinal.fundamentalSeq α` is strictly increasing. -/
theorem strictMono_fundamentalSeq {α : Ordinal.{0}} (hα : α < ω₁)
    (hlim : Order.IsSuccLimit α) : StrictMono (fundamentalSeq α) := (fundamentalSeq_spec hα hlim).1

/-- For $\alpha < \omega_1$ limit, every term of `Ordinal.fundamentalSeq α` is `< α`. -/
theorem fundamentalSeq_lt {α : Ordinal.{0}} (hα : α < ω₁) (hlim : Order.IsSuccLimit α)
    (n : ℕ) : fundamentalSeq α n < α := (fundamentalSeq_spec hα hlim).2.1 n

/-- For $\alpha < \omega_1$ limit, `⨆ n, Ordinal.fundamentalSeq α n = α`. -/
theorem iSup_fundamentalSeq {α : Ordinal.{0}} (hα : α < ω₁) (hlim : Order.IsSuccLimit α) :
    ⨆ n, fundamentalSeq α n = α := (fundamentalSeq_spec hα hlim).2.2

end Ordinal

end FundamentalSequence

section SchreierFamilies

namespace Ordinal

open scoped Ordinal

/-- The transfinite hierarchy of Schreier families $\mathcal{S}_\alpha$ ($\alpha < \omega_1$) on
`Finset ℕ`, defined via `Ordinal.limitRecOn` (taking `{∅}` at uncountable limit ordinals). -/
@[expose] noncomputable def schreierFamily (α : Ordinal.{0}) : Set (Finset ℕ) :=
  Ordinal.limitRecOn α {A : Finset ℕ | A.card ≤ 1}
    (fun _ F ↦ {A : Finset ℕ | A = ∅ ∨ ∃ (k : ℕ) (f : Fin (k + 1) → Finset ℕ),
      (∀ j, f j ∈ F) ∧ (∀ j, Finset.NatLeFinset k (f j)) ∧
      (∀ i j, i < j → Finset.StrictBefore (f i) (f j)) ∧ A = Finset.univ.biUnion f})
    (fun β hlim F ↦ if hβ : β < ω₁ then {A : Finset ℕ | A = ∅ ∨ ∃ n : ℕ,
      A ∈ F (fundamentalSeq β n) (fundamentalSeq_lt hβ hlim n) ∧ Finset.NatLeFinset n A}
      else {∅})

/-- Base-case characterization of $\mathcal{S}_0$: sets of cardinality at most $1$. -/
@[simp, grind =] theorem schreierFamily_zero :
    schreierFamily 0 = {A : Finset ℕ | A.card ≤ 1} := by
  rw [schreierFamily, Ordinal.limitRecOn_zero]

/-- Successor characterization of $\mathcal{S}_{\alpha + 1}$ in terms of $\mathcal{S}_\alpha$. -/
@[simp, grind =] theorem schreierFamily_add_one (α : Ordinal.{0}) :
    schreierFamily (α + 1) =
      {A : Finset ℕ | A = ∅ ∨ ∃ (k : ℕ) (f : Fin (k + 1) → Finset ℕ),
        (∀ j, f j ∈ schreierFamily α) ∧ (∀ j, Finset.NatLeFinset k (f j)) ∧
        (∀ i j, i < j → Finset.StrictBefore (f i) (f j)) ∧ A = Finset.univ.biUnion f} := by
  rw [schreierFamily, Ordinal.limitRecOn_add_one]; rfl

/-- Successor characterization of $\mathcal{S}_{\mathrm{succ}(\alpha)}$ in terms of
$\mathcal{S}_\alpha$. -/
theorem schreierFamily_succ (α : Ordinal.{0}) :
    schreierFamily (Order.succ α) =
      {A : Finset ℕ | A = ∅ ∨ ∃ (k : ℕ) (f : Fin (k + 1) → Finset ℕ),
        (∀ j, f j ∈ schreierFamily α) ∧ (∀ j, Finset.NatLeFinset k (f j)) ∧
        (∀ i j, i < j → Finset.StrictBefore (f i) (f j)) ∧ A = Finset.univ.biUnion f} := by
  rw [Order.succ_eq_add_one, schreierFamily_add_one]

/-- Limit characterization of $\mathcal{S}_\alpha$ for $\alpha < \omega_1$. -/
theorem schreierFamily_limit {α : Ordinal.{0}} (hα : α < ω₁) (hlim : Order.IsSuccLimit α) :
    schreierFamily α = {A : Finset ℕ | A = ∅ ∨ ∃ n : ℕ,
      A ∈ schreierFamily (fundamentalSeq α n) ∧ Finset.NatLeFinset n A} := by
  rw [schreierFamily, Ordinal.limitRecOn_limit _ _ _ _ hlim]; simp only [hα, ↓reduceDIte]; rfl

/-- The empty set belongs to $\mathcal{S}_\alpha$ for every ordinal $\alpha$. -/
@[simp] theorem empty_mem_schreierFamily (α : Ordinal.{0}) :
    (∅ : Finset ℕ) ∈ schreierFamily α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp | add_one α _ => rw [schreierFamily_add_one]; exact Or.inl rfl
  | limit α hlim _ =>
    by_cases hα : α < ω₁
    · rw [schreierFamily_limit hα hlim]; exact Or.inl rfl
    · rw [schreierFamily, Ordinal.limitRecOn_limit _ _ _ _ hlim]; simp only [hα, ↓reduceDIte]; rfl

/-- Every singleton `{n}` belongs to $\mathcal{S}_\alpha$ for every $\alpha < \omega_1$. -/
theorem singleton_mem_schreierFamily {α : Ordinal.{0}} (hα : α < ω₁) (n : ℕ) :
    ({n} : Finset ℕ) ∈ schreierFamily α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one α ih =>
    rw [schreierFamily_add_one]
    exact Or.inr ⟨0, fun _ ↦ {n}, fun _ ↦ ih ((lt_add_one α).trans hα), fun _ ↦ by simp,
      fun i j hij ↦ absurd (by have : i = j := Fin.ext (by omega); exact this ▸ hij) (lt_irrefl _),
      by simp⟩
  | limit α hlim ih =>
    rw [schreierFamily_limit hα hlim]
    exact Or.inr ⟨n, ih _ (fundamentalSeq_lt hα hlim n) ((fundamentalSeq_lt hα hlim n).trans hα),
      by simp⟩

/-- Every $\mathcal{S}_\alpha$ is hereditary: $B \in \mathcal{S}_\alpha$ and $A \subseteq B$
imply $A \in \mathcal{S}_\alpha$. -/
theorem schreierFamily_hereditary (α : Ordinal.{0}) {A B : Finset ℕ}
    (hB : B ∈ schreierFamily α) (hAB : A ⊆ B) : A ∈ schreierFamily α := by
  induction α using Ordinal.limitRecOn generalizing A B with
  | zero => rw [schreierFamily_zero] at hB ⊢; exact (Finset.card_le_card hAB).trans hB
  | add_one α ih =>
    rw [schreierFamily_add_one] at hB ⊢; rcases hB with rfl | ⟨k, f, hf_mem, hf_le, hf_bef, rfl⟩
    · exact Or.inl (Finset.subset_empty.mp hAB)
    · refine Or.inr ⟨k, fun j ↦ A ∩ f j, fun j ↦ ih (hf_mem j) Finset.inter_subset_right,
        fun j ↦ (hf_le j).subset Finset.inter_subset_right,
        fun i j hij ↦ (hf_bef i j hij).mono Finset.inter_subset_right Finset.inter_subset_right,
        ?_⟩
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      exact ⟨fun hx ↦ let ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (hAB hx); ⟨j, hx, hj⟩,
        fun ⟨_, hx, _⟩ ↦ hx⟩
  | limit α hlim ih =>
    by_cases hα : α < ω₁
    · rw [schreierFamily_limit hα hlim] at hB ⊢; rcases hB with rfl | ⟨n, hn_mem, hn_le⟩
      · exact Or.inl (Finset.subset_empty.mp hAB)
      · exact Or.inr ⟨n, ih _ (fundamentalSeq_lt hα hlim n) hn_mem hAB, hn_le.subset hAB⟩
    · rw [schreierFamily, Ordinal.limitRecOn_limit _ _ _ _ hlim] at hB ⊢
      simp only [hα, ↓reduceDIte] at hB ⊢; rcases hB with rfl; exact Finset.subset_empty.mp hAB

/-- Characterization of $\mathcal{S}_1$: $A \in \mathcal{S}_1$ iff $A = \emptyset$ or
$|A| \le a + 1$ for every $a \in A$. -/
theorem mem_schreierFamily_one_iff (A : Finset ℕ) :
    A ∈ schreierFamily 1 ↔ A = ∅ ∨ ∀ a ∈ A, A.card ≤ a + 1 := by
  have h1 : (1 : Ordinal.{0}) = 0 + 1 := (zero_add 1).symm
  rw [h1, schreierFamily_add_one]; constructor
  · rintro (rfl | ⟨k, f, hf_mem, hf_le, -, rfl⟩); · exact Or.inl rfl
    refine Or.inr fun a ha ↦ ?_; obtain ⟨j₀, -, hj₀⟩ := Finset.mem_biUnion.mp ha
    have hcard : (Finset.univ.biUnion f).card ≤ k + 1 := calc
      (Finset.univ.biUnion f).card ≤ ∑ j : Fin (k + 1), (f j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin (k + 1), 1 := Finset.sum_le_sum fun j _ ↦ by
          simpa [schreierFamily_zero] using hf_mem j
      _ = k + 1 := by simp
    exact hcard.trans (Nat.add_le_add_right (hf_le j₀ a hj₀) 1)
  · rintro (rfl | hcard); · exact Or.inl rfl
    by_cases hA : A = ∅; · exact Or.inl hA
    have hpos : 0 < A.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hA)
    let k := A.card - 1; have hk : A.card = k + 1 := (Nat.sub_add_cancel hpos).symm
    let g := A.orderEmbOfFin hk
    refine Or.inr ⟨k, fun j ↦ {g j}, fun _ ↦ by simp, fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · rw [Finset.natLeFinset_singleton]
      have hle := hcard (g j) (A.orderEmbOfFin_mem hk j); omega
    · rw [Finset.strictBefore_singleton_singleton]; exact g.strictMono hij
    · ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ha; have ha' : a ∈ Set.range g := by rw [Finset.range_orderEmbOfFin A hk]; exact ha
        obtain ⟨j, rfl⟩ := ha'; exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩; exact A.orderEmbOfFin_mem hk j

end Ordinal

end SchreierFamilies

section SchreierRank

namespace Ordinal

open scoped Ordinal

private def schreierTail (α : Ordinal.{0}) (N : ℕ) : Set (Finset ℕ) :=
  {A ∈ schreierFamily α | Finset.NatLeFinset N A}

private lemma empty_mem_schreierTail (α : Ordinal.{0}) (N : ℕ) :
    (∅ : Finset ℕ) ∈ schreierTail α N := ⟨empty_mem_schreierFamily α, Finset.natLeFinset_empty N⟩

private def schreierBlock (α : Ordinal.{0}) (r : ℕ) : Set (Finset ℕ) :=
  {A : Finset ℕ | ∃ f : Fin r → Finset ℕ, (∀ j, f j ∈ schreierFamily α) ∧
    (∀ i j, i < j → Finset.StrictBefore (f i) (f j)) ∧ A = Finset.univ.biUnion f}

private lemma empty_mem_schreierBlock (α : Ordinal.{0}) (r : ℕ) :
    (∅ : Finset ℕ) ∈ schreierBlock α r :=
  ⟨fun _ ↦ ∅, fun _ ↦ empty_mem_schreierFamily α, fun _ _ _ ↦ Finset.strictBefore_empty_left _,
    by ext; simp⟩

private lemma schreierBlock_hereditary (α : Ordinal.{0}) (r : ℕ) {A B : Finset ℕ}
    (hB : B ∈ schreierBlock α r) (hAB : A ⊆ B) : A ∈ schreierBlock α r := by
  obtain ⟨f, hf_mem, hf_bef, rfl⟩ := hB
  refine ⟨fun j ↦ A ∩ f j, fun j ↦ schreierFamily_hereditary α (hf_mem j) Finset.inter_subset_right,
    fun i j hij ↦ (hf_bef i j hij).mono Finset.inter_subset_right Finset.inter_subset_right, ?_⟩
  ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
  exact ⟨fun hx ↦ let ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (hAB hx); ⟨j, hx, hj⟩,
    fun ⟨_, hx, _⟩ ↦ hx⟩

private def padBlocks {p : ℕ} (q : ℕ) (g : Fin p → Finset ℕ) (j : Fin q) : Finset ℕ :=
  if hj : j.val < p then g ⟨j.val, hj⟩ else ∅

private lemma padBlocks_props {α : Ordinal.{0}} {p : ℕ} (q : ℕ) (hpq : p ≤ q)
    {g : Fin p → Finset ℕ} (hg : ∀ j, g j ∈ schreierFamily α)
    (hbef : ∀ i j, i < j → Finset.StrictBefore (g i) (g j)) :
    (∀ j, padBlocks q g j ∈ schreierFamily α) ∧
    (∀ i j, i < j → Finset.StrictBefore (padBlocks q g i) (padBlocks q g j)) ∧
    Finset.univ.biUnion (padBlocks q g) = Finset.univ.biUnion g := by
  refine ⟨fun j ↦ by by_cases hj : j.val < p <;> simp [padBlocks, hj, hg], fun i j hij ↦ ?_, ?_⟩
  · by_cases hj : j.val < p
    · have hi : i.val < p := Nat.lt_trans hij hj
      simp only [padBlocks, hi, hj, ↓reduceDIte]; exact hbef ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · simp only [padBlocks, hj, ↓reduceDIte]; exact Finset.strictBefore_empty_right _
  · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]; constructor
    · rintro ⟨j, hj⟩; by_cases hjp : j.val < p
      · simp only [padBlocks, hjp, ↓reduceDIte] at hj; exact ⟨⟨j.val, hjp⟩, hj⟩
      · simp [padBlocks, hjp] at hj
    · rintro ⟨j, hj⟩; exact ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hpq⟩,
        by simpa only [padBlocks, j.isLt, ↓reduceDIte] using hj⟩

private lemma mem_schreierBlock_of_mem_add_one {α : Ordinal.{0}} {A : Finset ℕ}
    (hA : A ∈ schreierFamily (α + 1)) (hAne : A.Nonempty) :
    A ∈ schreierBlock α (A.min' hAne + 1) := by
  rw [schreierFamily_add_one] at hA; rcases hA with rfl | ⟨k, f, hf_mem, hf_le, hf_bef, rfl⟩
  · exact absurd hAne Finset.not_nonempty_empty
  · obtain ⟨j₀, -, hj₀⟩ := Finset.mem_biUnion.mp (Finset.min'_mem _ hAne)
    obtain ⟨hm, hb, heq⟩ := padBlocks_props (α := α) _
      (Nat.add_le_add_right (hf_le j₀ _ hj₀) 1) hf_mem hf_bef
    exact ⟨padBlocks _ f, hm, hb, heq.symm⟩

private lemma exists_maxCut (α : Ordinal.{0}) (A : Finset ℕ) :
    ∃ t ≤ A.sup id + 1, A.filter (· < t) ∈ schreierFamily α ∧
      ∀ t' ≤ A.sup id + 1, A.filter (· < t') ∈ schreierFamily α → t' ≤ t := by
  classical
  let S := (Finset.range (A.sup id + 2)).filter fun t ↦ A.filter (· < t) ∈ schreierFamily α
  have hmem := Finset.mem_filter.mp (Finset.max'_mem S ⟨0, by simp [S]⟩)
  exact ⟨S.max' _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1), hmem.2, fun t' _ ht'2 ↦
    Finset.le_max' S t' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht'2⟩)⟩

private noncomputable def maxCut (α : Ordinal.{0}) (A : Finset ℕ) : ℕ :=
  Classical.choose (exists_maxCut α A)

private lemma maxCut_spec (α : Ordinal.{0}) (A : Finset ℕ) :
    maxCut α A ≤ A.sup id + 1 ∧ A.filter (· < maxCut α A) ∈ schreierFamily α ∧
      ∀ t' ≤ A.sup id + 1, A.filter (· < t') ∈ schreierFamily α → t' ≤ maxCut α A :=
  Classical.choose_spec (exists_maxCut α A)

private lemma filter_lt_eq_self_of_ge {A : Finset ℕ} {t : ℕ} (ht : A.sup id + 1 ≤ t) :
    A.filter (· < t) = A := by
  ext a; simp only [Finset.mem_filter, and_iff_left_iff_imp]
  exact fun ha ↦ (Finset.le_sup (f := id) ha).trans_lt ht

private lemma schreierBlock_succ_split {α : Ordinal.{0}} {r : ℕ} {A : Finset ℕ}
    (hA : A ∈ schreierBlock α (r + 1)) : A.filter (maxCut α A ≤ ·) ∈ schreierBlock α r := by
  classical
  obtain ⟨f, hf_mem, hf_bef, rfl⟩ := hA
  let B := Finset.univ.biUnion fun j : Fin r ↦ f j.succ
  have hB_mem : B ∈ schreierBlock α r := ⟨fun j ↦ f j.succ, fun j ↦ hf_mem j.succ,
    fun i j hij ↦ hf_bef i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij), rfl⟩
  let t₁ := if hB : B.Nonempty then B.min' hB else (Finset.univ.biUnion f).sup id + 1
  have ht₁_le : t₁ ≤ (Finset.univ.biUnion f).sup id + 1 := by
    by_cases hB : B.Nonempty
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp (Finset.min'_mem B hB)
      rw [show t₁ = B.min' hB by simp only [t₁, hB, ↓reduceDIte]]
      exact (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr
        ⟨j.succ, Finset.mem_univ _, hj⟩)).trans (Nat.le_add_right _ 1)
    · simp [t₁, hB]
  have hf0_eq : (Finset.univ.biUnion f).filter (· < t₁) = f 0 := by
    ext x; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]; constructor
    · rintro ⟨⟨j, hj⟩, hxt⟩; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact hj
      · have hB : B.Nonempty := ⟨x, Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, hj⟩⟩
        simp only [t₁, hB, ↓reduceDIte] at hxt; exact absurd hxt (not_lt_of_ge (Finset.min'_le B x
          (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, hj⟩)))
    · intro hx; refine ⟨⟨0, hx⟩, ?_⟩; by_cases hB : B.Nonempty
      · simp only [t₁, hB, ↓reduceDIte]; obtain ⟨j', -, hj'⟩ := Finset.mem_biUnion.mp
          (Finset.min'_mem B hB)
        exact hf_bef 0 j'.succ (Fin.lt_def.mpr (Nat.zero_lt_succ j'.val)) x hx _ hj'
      · simp only [t₁, hB, ↓reduceDIte]; exact (Finset.le_sup (f := id)
          (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hx⟩)).trans_lt (Nat.lt_succ_self _)
  have ht₁_le_t := (maxCut_spec α _).2.2 t₁ ht₁_le (hf0_eq ▸ hf_mem 0)
  refine schreierBlock_hereditary α r hB_mem fun x hx ↦ ?_
  obtain ⟨hxU, htx⟩ := Finset.mem_filter.mp hx; obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hxU
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · rw [← hf0_eq] at hj; have hx_lt : x < t₁ := (Finset.mem_filter.mp hj).2; omega
  · exact Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, hj⟩

private lemma maxCut_suffix_empty_iff {α : Ordinal.{0}} (B : Finset ℕ) :
    B.filter (maxCut α B ≤ ·) = ∅ ↔ B ∈ schreierFamily α := by
  constructor
  · intro h_emp; refine schreierFamily_hereditary α (maxCut_spec α B).2.1 fun a ha ↦
      Finset.mem_filter.mpr ⟨ha, ?_⟩
    by_contra! hle; exact Finset.notMem_empty a (h_emp ▸ Finset.mem_filter.mpr ⟨ha, hle⟩)
  · intro hB; have ht_ge := (maxCut_spec α B).2.2 (B.sup id + 1) le_rfl
      (by rwa [filter_lt_eq_self_of_ge le_rfl])
    ext a; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
    exact fun ha ↦ (Finset.le_sup (f := id) ha).trans_lt ht_ge

private lemma maxCut_step_cases {α : Ordinal.{0}} {A' A : Finset ℕ} (hExt : Finset.IsEndExt A' A) :
    (A ∈ schreierFamily α ∧ A' ∉ schreierFamily α →
      ∃ x, A' = insert x A ∧ A'.filter (maxCut α A' ≤ ·) = {x}) ∧
    (A ∉ schreierFamily α → A' ∉ schreierFamily α ∧
      Finset.IsEndExt (A'.filter (maxCut α A' ≤ ·)) (A.filter (maxCut α A ≤ ·))) := by
  obtain ⟨x, hx, rfl⟩ := hExt
  have hsup' : (insert x A).sup id = x := by
    rw [Finset.sup_insert]; exact max_eq_left (Finset.sup_le fun a ha ↦ (hx a ha).le)
  have ht'_bound : maxCut α (insert x A) ≤ x + 1 :=
    le_trans (maxCut_spec α (insert x A)).1 (Nat.add_le_add_right hsup'.le 1)
  constructor
  · rintro ⟨hA_mem, hA'_not⟩
    have hflt_x : (insert x A).filter (· < x) = A := by
      ext y; rw [Finset.mem_filter, Finset.mem_insert]; exact ⟨fun ⟨h, hyx⟩ ↦
        h.elim (fun heq ↦ absurd (heq ▸ hyx) (lt_irrefl _)) id, fun hy ↦ ⟨Or.inr hy, hx y hy⟩⟩
    have hx_le : x ≤ maxCut α (insert x A) :=
      (maxCut_spec α _).2.2 x (by omega) (by rw [hflt_x]; exact hA_mem)
    have ht'_le : maxCut α (insert x A) ≤ x := by
      by_contra! hlt
      have hge : (insert x A).sup id + 1 ≤ maxCut α (insert x A) := by rw [hsup']; omega
      exact hA'_not ((filter_lt_eq_self_of_ge hge) ▸ (maxCut_spec α _).2.1)
    refine ⟨x, rfl, ?_⟩; rw [le_antisymm ht'_le hx_le]
    ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hxy⟩ ↦ h.elim id (fun hy ↦ absurd hxy (not_le_of_gt (hx y hy))),
      fun h ↦ ⟨Or.inl h, h ▸ le_rfl⟩⟩
  · intro hA_not
    have hA'_not : insert x A ∉ schreierFamily α :=
      fun h ↦ hA_not (schreierFamily_hereditary α h (Finset.subset_insert x A))
    obtain ⟨b, hb⟩ := Finset.ne_empty_iff_nonempty.mp
      (fun h ↦ hA_not ((maxCut_suffix_empty_iff A).mp h) : A.filter (maxCut α A ≤ ·) ≠ ∅)
    have htA_lt_x : maxCut α A < x :=
      (Finset.mem_filter.mp hb).2.trans_lt (hx b (Finset.mem_filter.mp hb).1)
    have hflt_eq : ∀ u ≤ x, (insert x A).filter (· < u) = A.filter (· < u) := by
      intro u hu; ext y; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h, hyu⟩ ↦ h.elim (fun heq ↦ absurd (heq ▸ hu) (not_le_of_gt hyu))
        (fun hy ↦ ⟨hy, hyu⟩), fun ⟨hy, hyu⟩ ↦ ⟨Or.inr hy, hyu⟩⟩
    have htA_le : maxCut α A ≤ maxCut α (insert x A) := (maxCut_spec α _).2.2 (maxCut α A)
      (by omega) (by rw [hflt_eq _ htA_lt_x.le]; exact (maxCut_spec α A).2.1)
    have htA'_le : maxCut α (insert x A) ≤ maxCut α A := by
      by_contra! hlt; by_cases h_le_sup : maxCut α (insert x A) ≤ A.sup id + 1
      · have hsup_lt : A.sup id < x := by
          have hAne : A.Nonempty := ⟨b, (Finset.mem_filter.mp hb).1⟩
          refine (Finset.sup_le fun a ha ↦ (hx a ha).le).lt_of_ne fun heq ↦ ?_
          have hmeq : A.sup id = A.max' hAne := le_antisymm
            (Finset.sup_le fun a ha ↦ Finset.le_max' A a ha)
            (Finset.le_sup (f := id) (Finset.max'_mem A hAne))
          exact (hx _ (hmeq ▸ Finset.max'_mem A hAne)).ne heq
        exact hlt.not_ge ((maxCut_spec α A).2.2 _ h_le_sup (by
          rw [← hflt_eq _ (by omega)]; exact (maxCut_spec α _).2.1))
      · exact hA_not (schreierFamily_hereditary α (maxCut_spec α _).2.1 fun a ha ↦
          Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem ha, Nat.lt_of_le_of_lt
            (Finset.le_sup (f := id) ha) (Nat.lt_trans (Nat.lt_succ_self _)
              (Nat.lt_of_not_le h_le_sup))⟩)
    refine ⟨hA'_not, x, fun y hy ↦ hx y (Finset.mem_filter.mp hy).1, ?_⟩
    rw [le_antisymm htA'_le htA_le]; ext y; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h, hty⟩ ↦ h.elim Or.inl fun hy ↦ Or.inr ⟨hy, hty⟩, fun h ↦
      h.elim (fun heq ↦ ⟨Or.inl heq, heq ▸ htA_lt_x.le⟩) fun ⟨hy, hty⟩ ↦ ⟨Or.inr hy, hty⟩⟩

private lemma schreierBlock_wf_and_ub {α : Ordinal.{0}}
    (hwf_α : WellFounded (Finset.EndExtRel (schreierFamily α)))
    (h_ub_α : WellFounded.rank (hwf := hwf_α) (Finset.EndExtRel (schreierFamily α))
      ⟨∅, empty_mem_schreierFamily α⟩ ≤ Ordinal.omega0 ^ α) (r : ℕ) :
    ∃ hwf : WellFounded (Finset.EndExtRel (schreierBlock α r)),
      WellFounded.rank (hwf := hwf) (Finset.EndExtRel (schreierBlock α r))
        ⟨∅, empty_mem_schreierBlock α r⟩ ≤ Ordinal.omega0 ^ α * (r : Ordinal.{0}) := by
  classical
  induction r with
  | zero =>
    have h_abs : ∀ A B : schreierBlock α 0, Finset.EndExtRel (schreierBlock α 0) A B → False := by
      rintro A B ⟨m, -, hAm⟩; obtain ⟨f', -, -, hf'⟩ := A.property; have hA_eq : A.val = ∅ := by
        simp [hf']
      exact Finset.notMem_empty m ((hAm.symm.trans hA_eq) ▸ Finset.mem_insert_self m B.val)
    have hwf0 := Finset.wellFounded_endExtRel_of_strictMono (ℱ := schreierBlock α 0)
      (Φ := fun _ ↦ 0) fun A B h ↦ (h_abs A B h).elim
    refine ⟨hwf0, ?_⟩; simpa using Finset.rank_le_of_strictMono_endExtRel (Φ := fun _ ↦ 0)
      (fun A B h ↦ (h_abs A B h).elim) hwf0 ⟨∅, empty_mem_schreierBlock α 0⟩
  | succ r ih =>
    obtain ⟨hwf_r, hub_r⟩ := ih
    let rkα := WellFounded.rank (hwf := hwf_α) (Finset.EndExtRel (schreierFamily α))
    let rkr := WellFounded.rank (hwf := hwf_r) (Finset.EndExtRel (schreierBlock α r))
    let Ψ : schreierBlock α (r + 1) → Ordinal.{0} := fun A ↦
      if h : A.val ∈ schreierFamily α then Ordinal.omega0 ^ α * (r : Ordinal.{0}) + rkα ⟨A.val, h⟩
      else rkr ⟨A.val.filter (maxCut α A.val ≤ ·), schreierBlock_succ_split A.property⟩
    have hΨ_mono : ∀ ⦃A' A : schreierBlock α (r + 1)⦄,
        Finset.EndExtRel (schreierBlock α (r + 1)) A' A → Ψ A' < Ψ A := by
      intro A' A hExt; have hstep := maxCut_step_cases (α := α) hExt
      by_cases hA_mem : A.val ∈ schreierFamily α
      · by_cases hA'_mem : A'.val ∈ schreierFamily α
        · simp only [Ψ, hA'_mem, hA_mem, ↓reduceDIte, add_lt_add_iff_left]
          exact WellFounded.rank_lt_of_rel (hwf := hwf_α) (a := ⟨A'.val, hA'_mem⟩)
            (b := ⟨A.val, hA_mem⟩) (by simpa using hExt)
        · obtain ⟨x, -, hsuf⟩ := hstep.1 ⟨hA_mem, hA'_mem⟩
          simp only [Ψ, hA'_mem, hA_mem, ↓reduceDIte]
          have h_is_ext : Finset.IsEndExt (A'.val.filter (maxCut α A'.val ≤ ·)) ∅ := by
            rw [hsuf]; exact (Finset.isEndExt_empty_iff _).mpr ⟨x, rfl⟩
          have h_ext_x : Finset.EndExtRel (schreierBlock α r)
              ⟨A'.val.filter (maxCut α A'.val ≤ ·), schreierBlock_succ_split A'.property⟩
              ⟨∅, empty_mem_schreierBlock α r⟩ := h_is_ext
          exact (WellFounded.rank_lt_of_rel (hwf := hwf_r) h_ext_x).trans_le
            (hub_r.trans le_self_add)
      · obtain ⟨hA'_mem, h_suf_ext⟩ := hstep.2 hA_mem; simp only [Ψ, hA'_mem, hA_mem, ↓reduceDIte]
        exact WellFounded.rank_lt_of_rel (hwf := hwf_r)
          (a := ⟨A'.val.filter (maxCut α A'.val ≤ ·), schreierBlock_succ_split A'.property⟩)
          (b := ⟨A.val.filter (maxCut α A.val ≤ ·), schreierBlock_succ_split A.property⟩)
          ((Finset.endExtRel_iff _ _ _).mpr h_suf_ext)
    have hwf_succ := Finset.wellFounded_endExtRel_of_strictMono hΨ_mono; refine ⟨hwf_succ, ?_⟩
    have hle := Finset.rank_le_of_strictMono_endExtRel hΨ_mono hwf_succ
      ⟨∅, empty_mem_schreierBlock α (r + 1)⟩
    simp only [Ψ, empty_mem_schreierFamily α, ↓reduceDIte] at hle
    calc WellFounded.rank (hwf := hwf_succ) (Finset.EndExtRel (schreierBlock α (r + 1)))
          ⟨∅, empty_mem_schreierBlock α (r + 1)⟩
        ≤ Ordinal.omega0 ^ α * (r : Ordinal.{0}) + rkα ⟨∅, empty_mem_schreierFamily α⟩ := hle
      _ ≤ Ordinal.omega0 ^ α * (r : Ordinal.{0}) + Ordinal.omega0 ^ α := by gcongr
      _ = Ordinal.omega0 ^ α * ((r + 1 : ℕ) : Ordinal.{0}) := by
          rw [Nat.cast_add, Nat.cast_one, mul_add_one]

private lemma rank_schreierBlock_congr {α : Ordinal.{0}}
    (hblk : ∀ r, ∃ hwf : WellFounded (Finset.EndExtRel (schreierBlock α r)),
      WellFounded.rank (hwf := hwf) (Finset.EndExtRel (schreierBlock α r))
        ⟨∅, empty_mem_schreierBlock α r⟩ ≤ Ordinal.omega0 ^ α * (r : Ordinal.{0}))
    {A : Finset ℕ} {m₁ m₂ : ℕ} (hm : m₁ = m₂) (h1 : A ∈ schreierBlock α m₁)
    (h2 : A ∈ schreierBlock α m₂) :
    WellFounded.rank (hwf := (hblk m₁).choose) (Finset.EndExtRel (schreierBlock α m₁)) ⟨A, h1⟩ =
      WellFounded.rank (hwf := (hblk m₂).choose) (Finset.EndExtRel (schreierBlock α m₂))
        ⟨A, h2⟩ := by subst hm; rfl

private lemma schreierAddOne_wf_and_ub {α : Ordinal.{0}}
    (hwf_α : WellFounded (Finset.EndExtRel (schreierFamily α)))
    (h_ub_α : WellFounded.rank (hwf := hwf_α) (Finset.EndExtRel (schreierFamily α))
      ⟨∅, empty_mem_schreierFamily α⟩ ≤ Ordinal.omega0 ^ α) :
    ∃ hwf : WellFounded (Finset.EndExtRel (schreierFamily (α + 1))),
      WellFounded.rank (hwf := hwf) (Finset.EndExtRel (schreierFamily (α + 1)))
        ⟨∅, empty_mem_schreierFamily (α + 1)⟩ ≤ Ordinal.omega0 ^ (α + 1) := by
  classical
  have hblk := fun r ↦ schreierBlock_wf_and_ub hwf_α h_ub_α r
  let Φ : schreierFamily (α + 1) → Ordinal.{0} := fun A ↦
    if hAne : A.val.Nonempty then WellFounded.rank (hwf := (hblk (A.val.min' hAne + 1)).choose)
      (Finset.EndExtRel (schreierBlock α (A.val.min' hAne + 1)))
      ⟨A.val, mem_schreierBlock_of_mem_add_one A.property hAne⟩
    else Ordinal.omega0 ^ (α + 1)
  have hΦ_mono : ∀ ⦃A' A : schreierFamily (α + 1)⦄,
      Finset.EndExtRel (schreierFamily (α + 1)) A' A → Φ A' < Φ A := by
    intro A' A hExt; have hA'ne : A'.val.Nonempty := Finset.nonempty_of_isEndExt hExt
    by_cases hAne : A.val.Nonempty
    · have hmin_eq := Finset.min'_of_isEndExt hExt hAne; let m := A.val.min' hAne + 1
      have hA'_blk : A'.val ∈ schreierBlock α m := by
        rw [show m = A'.val.min' hA'ne + 1 from congrArg (· + 1) hmin_eq.symm]
        exact mem_schreierBlock_of_mem_add_one A'.property hA'ne
      simp only [Φ, hA'ne, hAne, ↓reduceDIte]
      rw [rank_schreierBlock_congr hblk (congrArg (· + 1) hmin_eq) _ hA'_blk]
      exact WellFounded.rank_lt_of_rel (hwf := (hblk m).choose) (a := ⟨A'.val, hA'_blk⟩)
        (b := ⟨A.val, mem_schreierBlock_of_mem_add_one A.property hAne⟩) (by simpa using hExt)
    · simp only [Φ, hA'ne, hAne, ↓reduceDIte]; let m' := A'.val.min' hA'ne + 1
      have hle_empty := Finset.rank_le_rank_empty_of_hereditary
        (empty_mem_schreierBlock α m') (schreierBlock_hereditary α m')
        (hblk m').choose ⟨A'.val, mem_schreierBlock_of_mem_add_one A'.property hA'ne⟩
      have hlt_pow : Ordinal.omega0 ^ α * (m' : Ordinal.{0}) < Ordinal.omega0 ^ (α + 1) := by
        rw [Ordinal.opow_add_one]; exact (Ordinal.isNormal_mul_right
          (Ordinal.opow_pos α Ordinal.omega0_pos)).strictMono (Ordinal.natCast_lt_omega0 m')
      exact (hle_empty.trans (hblk m').choose_spec).trans_lt hlt_pow
  have hwf_succ := Finset.wellFounded_endExtRel_of_strictMono hΦ_mono; refine ⟨hwf_succ, ?_⟩
  simpa [Φ] using Finset.rank_le_of_strictMono_endExtRel hΦ_mono hwf_succ
    ⟨∅, empty_mem_schreierFamily (α + 1)⟩

private def snocBlock {p : ℕ} (g : Fin p → Finset ℕ) (C : Finset ℕ) : Fin (p + 1) → Finset ℕ :=
  Fin.snoc (α := fun _ ↦ Finset ℕ) g C

private lemma mem_schreierTail_of_blocks {α : Ordinal.{0}} {N M p : ℕ} (hNM : N ≤ M)
    (hp : p ≤ M + 1) (g : Fin p → Finset ℕ) (hg_mem : ∀ j, g j ∈ schreierFamily α)
    (hg_le : ∀ j, Finset.NatLeFinset M (g j))
    (hg_bef : ∀ i j, i < j → Finset.StrictBefore (g i) (g j)) :
    Finset.univ.biUnion g ∈ schreierTail (α + 1) N := by
  refine ⟨?_, fun a ha ↦ ?_⟩
  · rw [schreierFamily_add_one]
    obtain ⟨hm, hb, heq⟩ := padBlocks_props (α := α) (M + 1) hp hg_mem hg_bef
    refine Or.inr ⟨M, padBlocks (M + 1) g, hm, fun j ↦ ?_, hb, heq.symm⟩
    by_cases hj : j.val < p
    · simp only [padBlocks, hj, ↓reduceDIte]; exact hg_le ⟨j.val, hj⟩
    · simp [padBlocks, hj]
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp ha; exact hNM.trans (hg_le j a hj)

private lemma snocBlock_props {α : Ordinal.{0}} {M p : ℕ} (g : Fin p → Finset ℕ)
    (hg_mem : ∀ j, g j ∈ schreierFamily α) (hg_le : ∀ j, Finset.NatLeFinset M (g j))
    (hg_bef : ∀ i j, i < j → Finset.StrictBefore (g i) (g j))
    {L : ℕ} (hML : M ≤ L) (hBL : (Finset.univ.biUnion g).sup id + 1 ≤ L)
    {C : Finset ℕ} (hC : C ∈ schreierTail α L) :
    (∀ j, snocBlock g C j ∈ schreierFamily α) ∧ (∀ j, Finset.NatLeFinset M (snocBlock g C j)) ∧
    (∀ i j, i < j → Finset.StrictBefore (snocBlock g C i) (snocBlock g C j)) ∧
    Finset.univ.biUnion g ∪ C = Finset.univ.biUnion (snocBlock g C) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · by_cases hj : j = Fin.last p
    · subst hj; simpa [snocBlock] using hC.1
    · obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last hj; simpa [snocBlock] using hg_mem j'
  · by_cases hj : j = Fin.last p
    · subst hj; simpa [snocBlock] using hC.2.mono hML
    · obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last hj; simpa [snocBlock] using hg_le j'
  · by_cases hj : j = Fin.last p
    · subst hj; obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_of_lt hij)
      simp only [snocBlock, Fin.snoc_castSucc, Fin.snoc_last]
      exact Finset.strictBefore_of_natLeFinset (L := L) (fun a ha ↦
        (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr
          ⟨i', Finset.mem_univ _, ha⟩)).trans_lt hBL) hC.2
    · obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last hj
      obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last
        (Fin.ne_of_lt (hij.trans (Fin.castSucc_lt_last j')))
      simp only [snocBlock, Fin.snoc_castSucc]
      exact hg_bef i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)
  · ext x; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]; constructor
    · rintro (⟨j, hj⟩ | hxC)
      · exact ⟨j.castSucc, by simpa [snocBlock] using hj⟩
      · exact ⟨Fin.last p, by simpa [snocBlock] using hxC⟩
    · rintro ⟨j, hj⟩; by_cases hj' : j = Fin.last p
      · subst hj'; exact Or.inr (by simpa [snocBlock] using hj)
      · obtain ⟨j₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hj'
        exact Or.inl ⟨j₀, by simpa [snocBlock] using hj⟩

private lemma schreierAddOne_tail_lb {α : Ordinal.{0}}
    (hwf_α : WellFounded (Finset.EndExtRel (schreierFamily α)))
    (h_lb_α : ∀ L : ℕ, ∀ hwfL : WellFounded (Finset.EndExtRel (schreierTail α L)),
      Ordinal.omega0 ^ α ≤ WellFounded.rank (hwf := hwfL) (Finset.EndExtRel (schreierTail α L))
        ⟨∅, empty_mem_schreierTail α L⟩)
    (N : ℕ) (hwfN : WellFounded (Finset.EndExtRel (schreierTail (α + 1) N))) :
    Ordinal.omega0 ^ (α + 1) ≤ WellFounded.rank (hwf := hwfN)
      (Finset.EndExtRel (schreierTail (α + 1) N)) ⟨∅, empty_mem_schreierTail (α + 1) N⟩ := by
  let rkN := WellFounded.rank (hwf := hwfN) (Finset.EndExtRel (schreierTail (α + 1) N))
  have hmul_le : ∀ n : ℕ, Ordinal.omega0 ^ α * ((n + 1 : ℕ) : Ordinal.{0}) ≤
      rkN ⟨∅, empty_mem_schreierTail (α + 1) N⟩ := by
    intro n; let M := max N n; have hNM : N ≤ M := le_max_left N n
    have h_ind : ∀ r p : ℕ, p + r ≤ M + 1 → ∀ g : Fin p → Finset ℕ,
        (∀ j, g j ∈ schreierFamily α) → (∀ j, Finset.NatLeFinset M (g j)) →
        (∀ i j, i < j → Finset.StrictBefore (g i) (g j)) →
        ∀ hB : Finset.univ.biUnion g ∈ schreierTail (α + 1) N,
        Ordinal.omega0 ^ α * (r : Ordinal.{0}) ≤ rkN ⟨Finset.univ.biUnion g, hB⟩ := by
      intro r; induction r with
      | zero => intro _ _ _ _ _ _ _; simp
      | succ r ih =>
        intro p hpr g hg_mem hg_le hg_bef hB
        let B := Finset.univ.biUnion g; let L := max M (B.sup id + 1)
        have hML : M ≤ L := le_max_left _ _; have hBL : B.sup id + 1 ≤ L := le_max_right _ _
        have hwfL : WellFounded (Finset.EndExtRel (schreierTail α L)) :=
          Finset.wellFounded_endExtRel_of_subset (fun _ h ↦ h.1) hwf_α
        let rkL := WellFounded.rank (hwf := hwfL) (Finset.EndExtRel (schreierTail α L))
        have h_inner : ∀ C : schreierTail α L, ∀ hBC : B ∪ C.val ∈ schreierTail (α + 1) N,
            Ordinal.omega0 ^ α * (r : Ordinal.{0}) + rkL C ≤ rkN ⟨B ∪ C.val, hBC⟩ := by
          intro C hBC; induction C using hwfL.induction with | h C ihC =>
            refine le_of_forall_lt fun δ hδ ↦ ?_
            rcases lt_or_ge δ (Ordinal.omega0 ^ α * (r : Ordinal.{0})) with hδ_lt | hδ_ge
            · obtain ⟨hm, hl, hb, heq⟩ := snocBlock_props g hg_mem hg_le hg_bef hML hBL C.property
              have h_snoc := mem_schreierTail_of_blocks hNM (by omega) (snocBlock g C.val) hm hl hb
              have h_ih_r := ih (p + 1) (by omega) (snocBlock g C.val) hm hl hb h_snoc
              rw [show (⟨Finset.univ.biUnion (snocBlock g C.val), h_snoc⟩ :
                schreierTail (α + 1) N) = ⟨B ∪ C.val, hBC⟩ from Subtype.ext heq.symm] at h_ih_r
              exact hδ_lt.trans_le h_ih_r
            · have h_sub_lt : δ - Ordinal.omega0 ^ α * (r : Ordinal.{0}) < rkL C := by
                rw [← add_lt_add_iff_left (Ordinal.omega0 ^ α * (r : Ordinal.{0})),
                  Ordinal.add_sub_cancel_of_le hδ_ge]; exact hδ
              obtain ⟨C', hC'C, hle_C'⟩ := Finset.lt_wfRank_iff.mp h_sub_lt
              obtain ⟨hm', hl', hb', heq'⟩ :=
                snocBlock_props g hg_mem hg_le hg_bef hML hBL C'.property
              have hC'_union : B ∪ C'.val ∈ schreierTail (α + 1) N :=
                heq' ▸ mem_schreierTail_of_blocks hNM (by omega) (snocBlock g C'.val) hm' hl' hb'
              have h_ihC' := ihC C' hC'C hC'_union; obtain ⟨x, hx, hC'_eq⟩ := hC'C
              have hExt_BC : Finset.EndExtRel (schreierTail (α + 1) N)
                  ⟨B ∪ C'.val, hC'_union⟩ ⟨B ∪ C.val, hBC⟩ := by
                refine ⟨x, fun y hy ↦ ?_, by
                  change B ∪ C'.val = insert x (B ∪ C.val); simp [hC'_eq]⟩
                rcases Finset.mem_union.mp hy with hyB | hyC
                · exact (Finset.le_sup (f := id) hyB).trans_lt (lt_of_lt_of_le hBL
                    (C'.property.2 x (hC'_eq ▸ Finset.mem_insert_self x C.val)))
                · exact hx y hyC
              calc δ = Ordinal.omega0 ^ α * (r : Ordinal.{0}) +
                    (δ - Ordinal.omega0 ^ α * (r : Ordinal.{0})) :=
                    (Ordinal.add_sub_cancel_of_le hδ_ge).symm
                _ ≤ Ordinal.omega0 ^ α * (r : Ordinal.{0}) + rkL C' := by gcongr
                _ ≤ rkN ⟨B ∪ C'.val, hC'_union⟩ := h_ihC'
                _ < rkN ⟨B ∪ C.val, hBC⟩ := WellFounded.rank_lt_of_rel (hwf := hwfN) hExt_BC
        have h_at_empty := h_inner ⟨∅, empty_mem_schreierTail α L⟩
          ((Finset.union_empty B).symm ▸ hB)
        rw [show (⟨B ∪ ∅, (Finset.union_empty B).symm ▸ hB⟩ : schreierTail (α + 1) N) =
          ⟨B, hB⟩ from Subtype.ext (Finset.union_empty B)] at h_at_empty
        calc Ordinal.omega0 ^ α * ((r + 1 : ℕ) : Ordinal.{0})
            = Ordinal.omega0 ^ α * (r : Ordinal.{0}) + Ordinal.omega0 ^ α := by
              rw [Nat.cast_add, Nat.cast_one, mul_add_one]
          _ ≤ Ordinal.omega0 ^ α * (r : Ordinal.{0}) + rkL ⟨∅, empty_mem_schreierTail α L⟩ := by
              gcongr; exact h_lb_α L hwfL
          _ ≤ rkN ⟨B, hB⟩ := h_at_empty
    have h_empty_eq : Finset.univ.biUnion (Fin.elim0 : Fin 0 → Finset ℕ) = ∅ := by simp
    have h_app := h_ind (n + 1) 0 (by omega) Fin.elim0 (fun j ↦ j.elim0) (fun j ↦ j.elim0)
      (fun i ↦ i.elim0) (h_empty_eq ▸ empty_mem_schreierTail (α + 1) N)
    rw [show (⟨Finset.univ.biUnion (Fin.elim0 : Fin 0 → Finset ℕ),
      h_empty_eq ▸ empty_mem_schreierTail (α + 1) N⟩ : schreierTail (α + 1) N) =
      ⟨∅, empty_mem_schreierTail (α + 1) N⟩ from Subtype.ext h_empty_eq] at h_app
    exact h_app
  calc Ordinal.omega0 ^ (α + 1) = Ordinal.omega0 ^ α * Ordinal.omega0 := Ordinal.opow_add_one _ _
    _ = ⨆ n : ℕ, Ordinal.omega0 ^ α * (n : Ordinal.{0}) := by
        simp [Ordinal.apply_omega0_of_isNormal
          (Ordinal.isNormal_mul_right (Ordinal.opow_pos α Ordinal.omega0_pos))]
    _ ≤ rkN ⟨∅, empty_mem_schreierTail (α + 1) N⟩ :=
        Ordinal.iSup_le_iff.mpr fun n ↦ (by gcongr; exact Nat.le_succ n : _ ≤ _).trans (hmul_le n)

private lemma naddList_lt_omega0_opow_of_forall_lt {e : Ordinal.{0}} :
    ∀ {L : List Ordinal.{0}}, (∀ x ∈ L, x < Ordinal.omega0 ^ e) →
      Ordinal.naddList L < Ordinal.omega0 ^ e
  | [], _ => by rw [Ordinal.naddList_nil]; exact Ordinal.opow_pos e Ordinal.omega0_pos
  | x :: xs, hx => by
    rw [Ordinal.naddList_cons]; exact Ordinal.nadd_lt_omega0_opow (hx x (List.mem_cons_self ..))
      (naddList_lt_omega0_opow_of_forall_lt fun y hy ↦ hx y (List.mem_cons_of_mem _ hy))

private lemma naddList_map_le_naddList_map {f g : ℕ → Ordinal.{0}} :
    ∀ {L : List ℕ}, (∀ n ∈ L, f n ≤ g n) →
      Ordinal.naddList (L.map f) ≤ Ordinal.naddList (L.map g)
  | [], _ => by simp
  | n :: ns, hle => by
    simp only [List.map_cons, Ordinal.naddList_cons]
    exact Ordinal.nadd_le_nadd (hle n (List.mem_cons_self ..))
      (naddList_map_le_naddList_map fun k hk ↦ hle k (List.mem_cons_of_mem _ hk))

private lemma naddList_map_lt_naddList_map {f g : ℕ → Ordinal.{0}} :
    ∀ {L : List ℕ}, (∀ n ∈ L, f n ≤ g n) → (∃ n ∈ L, f n < g n) →
      Ordinal.naddList (L.map f) < Ordinal.naddList (L.map g)
  | [], _, ⟨_, hmem, _⟩ => by simp at hmem
  | n :: ns, hle, ⟨n₀, hn₀, hlt₀⟩ => by
    simp only [List.map_cons, Ordinal.naddList_cons]
    rcases List.mem_cons.mp hn₀ with rfl | hn₀_ns
    · exact Ordinal.nadd_lt_nadd_of_lt_of_le hlt₀
        (naddList_map_le_naddList_map fun k hk ↦ hle k (List.mem_cons_of_mem _ hk))
    · exact Ordinal.nadd_lt_nadd_of_le_of_lt (hle n (List.mem_cons_self ..))
        (naddList_map_lt_naddList_map
          (fun k hk ↦ hle k (List.mem_cons_of_mem _ hk)) ⟨n₀, hn₀_ns, hlt₀⟩)

private lemma schreierLimit_wf_and_ub {α : Ordinal.{0}} (hα : α < ω₁)
    (hlim : Order.IsSuccLimit α)
    (ih : ∀ n : ℕ, ∃ hwf : WellFounded (Finset.EndExtRel (schreierFamily (fundamentalSeq α n))),
      WellFounded.rank (hwf := hwf) (Finset.EndExtRel (schreierFamily (fundamentalSeq α n)))
        ⟨∅, empty_mem_schreierFamily (fundamentalSeq α n)⟩ ≤
          Ordinal.omega0 ^ (fundamentalSeq α n)) :
    ∃ hwf : WellFounded (Finset.EndExtRel (schreierFamily α)),
      WellFounded.rank (hwf := hwf) (Finset.EndExtRel (schreierFamily α))
        ⟨∅, empty_mem_schreierFamily α⟩ ≤ Ordinal.omega0 ^ α := by
  classical
  let term : ℕ → Finset ℕ → Ordinal.{0} := fun n A ↦
    if h : A ∈ schreierFamily (fundamentalSeq α n) then WellFounded.rank (hwf := (ih n).choose)
      (Finset.EndExtRel (schreierFamily (fundamentalSeq α n))) ⟨A, h⟩ + 1 else 0
  have hterm_lt : ∀ n m : ℕ, n ≤ m → ∀ A : Finset ℕ,
      term n A < Ordinal.omega0 ^ (fundamentalSeq α m + 1) := by
    intro n m hnm A; by_cases h : A ∈ schreierFamily (fundamentalSeq α n)
    · simp only [term, h, ↓reduceDIte]
      have hrk_le := (Finset.rank_le_rank_empty_of_hereditary
        (empty_mem_schreierFamily (fundamentalSeq α n))
        (schreierFamily_hereditary (fundamentalSeq α n)) (ih n).choose ⟨A, h⟩).trans
        (ih n).choose_spec
      have hpow_le := Ordinal.opow_le_opow_right Ordinal.omega0_pos
        ((strictMono_fundamentalSeq hα hlim).monotone hnm)
      have h1_le : (1 : Ordinal.{0}) ≤ Ordinal.omega0 ^ (fundamentalSeq α m) :=
        Order.one_le_iff_pos.mpr (Ordinal.opow_pos _ Ordinal.omega0_pos)
      calc WellFounded.rank (hwf := (ih n).choose)
              (Finset.EndExtRel (schreierFamily (fundamentalSeq α n))) ⟨A, h⟩ + 1
          ≤ Ordinal.omega0 ^ (fundamentalSeq α m) + Ordinal.omega0 ^ (fundamentalSeq α m) := by
            have := hrk_le.trans hpow_le; gcongr
        _ = Ordinal.omega0 ^ (fundamentalSeq α m) * 2 := by
            rw [← one_add_one_eq_two, mul_add, mul_one]
        _ < Ordinal.omega0 ^ (fundamentalSeq α m + 1) := by
            rw [Ordinal.opow_add_one]; exact (Ordinal.isNormal_mul_right
              (Ordinal.opow_pos _ Ordinal.omega0_pos)).strictMono (by simp)
    · simp only [term, h, ↓reduceDIte]; exact Ordinal.opow_pos _ Ordinal.omega0_pos
  let Φ : schreierFamily α → Ordinal.{0} := fun A ↦
    if hAne : A.val.Nonempty then
      Ordinal.naddList ((List.range (A.val.min' hAne + 1)).map fun n ↦ term n A.val)
    else Ordinal.omega0 ^ α
  have hΦ_lt_of_ne : ∀ A : schreierFamily α, A.val.Nonempty → Φ A < Ordinal.omega0 ^ α := by
    intro A hAne; simp only [Φ, hAne, ↓reduceDIte]; let m := A.val.min' hAne
    exact (naddList_lt_omega0_opow_of_forall_lt fun x hx ↦ by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
      exact hterm_lt n m (Nat.lt_succ_iff.mp (List.mem_range.mp hn)) A.val).trans
      ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
        (hlim.succ_lt (fundamentalSeq_lt hα hlim m)))
  have hΦ_mono : ∀ ⦃A' A : schreierFamily α⦄, Finset.EndExtRel (schreierFamily α) A' A →
      Φ A' < Φ A := by
    intro A' A hExt; have hA'ne : A'.val.Nonempty := Finset.nonempty_of_isEndExt hExt
    by_cases hAne : A.val.Nonempty
    · have hmin_eq := Finset.min'_of_isEndExt hExt hAne
      simp only [Φ, hA'ne, hAne, ↓reduceDIte, hmin_eq]
      have h_le_all : ∀ n : ℕ, term n A'.val ≤ term n A.val := by
        intro n; by_cases h' : A'.val ∈ schreierFamily (fundamentalSeq α n)
        · have hA_mem := schreierFamily_hereditary _ h' (Finset.subset_of_isEndExt hExt)
          simp only [term, h', hA_mem, ↓reduceDIte]
          have hlt := WellFounded.rank_lt_of_rel (hwf := (ih n).choose)
            (a := ⟨A'.val, h'⟩) (b := ⟨A.val, hA_mem⟩) (show Finset.EndExtRel
              (schreierFamily (fundamentalSeq α n)) ⟨A'.val, h'⟩ ⟨A.val, hA_mem⟩ from hExt)
          exact (Order.succ_le_of_lt hlt).trans (Order.lt_succ _).le
        · simp only [term, h', ↓reduceDIte]; exact zero_le
      have hA'_mem : A'.val ∈ {B : Finset ℕ | B = ∅ ∨ ∃ n : ℕ,
          B ∈ schreierFamily (fundamentalSeq α n) ∧ Finset.NatLeFinset n B} := by
        rw [← schreierFamily_limit hα hlim]; exact A'.property
      rcases hA'_mem with h_empty | ⟨n₀, hn₀_mem, hn₀_le⟩
      · exact absurd h_empty hA'ne.ne_empty
      · have hn₀_mem_range : n₀ ∈ List.range (A.val.min' hAne + 1) := by
          rw [List.mem_range, Nat.lt_succ_iff, ← hmin_eq]; exact hn₀_le _ (Finset.min'_mem _ hA'ne)
        have hA_n₀ := schreierFamily_hereditary _ hn₀_mem (Finset.subset_of_isEndExt hExt)
        have hlt_n₀ : term n₀ A'.val < term n₀ A.val := by
          simp only [term, hn₀_mem, hA_n₀, ↓reduceDIte]
          rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one, Order.succ_lt_succ_iff]
          exact WellFounded.rank_lt_of_rel (hwf := (ih n₀).choose) (a := ⟨A'.val, hn₀_mem⟩)
            (b := ⟨A.val, hA_n₀⟩) (show Finset.EndExtRel (schreierFamily (fundamentalSeq α n₀))
              ⟨A'.val, hn₀_mem⟩ ⟨A.val, hA_n₀⟩ from hExt)
        exact naddList_map_lt_naddList_map (fun n _ ↦ h_le_all n) ⟨n₀, hn₀_mem_range, hlt_n₀⟩
    · simp only [Φ, hAne, ↓reduceDIte]; exact hΦ_lt_of_ne A' hA'ne
  have hwf := Finset.wellFounded_endExtRel_of_strictMono hΦ_mono
  refine ⟨hwf, ?_⟩
  simpa [Φ] using Finset.rank_le_of_strictMono_endExtRel hΦ_mono hwf
    ⟨∅, empty_mem_schreierFamily α⟩

private lemma schreierLimit_tail_lb {α : Ordinal.{0}} (hα : α < ω₁)
    (hlim : Order.IsSuccLimit α)
    (ih_lb : ∀ n : ℕ, ∀ M : ℕ, ∀ hwfM :
      WellFounded (Finset.EndExtRel (schreierTail (fundamentalSeq α n) M)),
      Ordinal.omega0 ^ (fundamentalSeq α n) ≤
        WellFounded.rank (hwf := hwfM) (Finset.EndExtRel (schreierTail (fundamentalSeq α n) M))
          ⟨∅, empty_mem_schreierTail (fundamentalSeq α n) M⟩)
    (N : ℕ) (hwfN : WellFounded (Finset.EndExtRel (schreierTail α N))) :
    Ordinal.omega0 ^ α ≤ WellFounded.rank (hwf := hwfN) (Finset.EndExtRel (schreierTail α N))
      ⟨∅, empty_mem_schreierTail α N⟩ := by
  have hbdd : BddAbove (Set.range fun n ↦ fundamentalSeq α n) := Ordinal.bddAbove_of_small
  have h_sup : Ordinal.omega0 ^ α = ⨆ n : ℕ, Ordinal.omega0 ^ (fundamentalSeq α n) := by
    conv_lhs => rw [← iSup_fundamentalSeq hα hlim]
    exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).leftOrdContinuous.map_ciSup hbdd
  rw [h_sup, Ordinal.iSup_le_iff]; intro n; let M := max N n
  have hsub : schreierTail (fundamentalSeq α n) M ⊆ schreierTail α N := fun A hA ↦
    ⟨by rw [schreierFamily_limit hα hlim]; exact Or.inr ⟨n, hA.1, hA.2.mono (le_max_right N n)⟩,
     hA.2.mono (le_max_left N n)⟩
  have hwfM := Finset.wellFounded_endExtRel_of_subset hsub hwfN
  exact (ih_lb n M hwfM).trans (Finset.rank_le_rank_of_subset hsub hwfN hwfM
    ⟨∅, empty_mem_schreierTail (fundamentalSeq α n) M⟩)

private lemma schreierFamily_rank_induction (α : Ordinal.{0}) :
    α < ω₁ → ∃ hwf : WellFounded (Finset.EndExtRel (schreierFamily α)),
      (WellFounded.rank (hwf := hwf) (Finset.EndExtRel (schreierFamily α))
        ⟨∅, empty_mem_schreierFamily α⟩ ≤ Ordinal.omega0 ^ α) ∧
      (∀ N : ℕ, ∀ hwfN : WellFounded (Finset.EndExtRel (schreierTail α N)),
        Ordinal.omega0 ^ α ≤ WellFounded.rank (hwf := hwfN)
          (Finset.EndExtRel (schreierTail α N)) ⟨∅, empty_mem_schreierTail α N⟩) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro _; let Φ0 : schreierFamily 0 → Ordinal.{0} := fun A ↦ if A.val = ∅ then 1 else 0
    have hΦ0_mono : ∀ ⦃A' A : schreierFamily 0⦄, Finset.EndExtRel (schreierFamily 0) A' A →
        Φ0 A' < Φ0 A := by
      intro A' A hExt
      have hcard' : A'.val.card ≤ 1 := by simpa [schreierFamily_zero] using A'.property
      have hcard_eq := Finset.card_eq_succ_of_isEndExt hExt
      have hA_eq : A.val = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [Φ0, hA_eq, (Finset.nonempty_of_isEndExt hExt).ne_empty]
    have hwf0 := Finset.wellFounded_endExtRel_of_strictMono hΦ0_mono
    refine ⟨hwf0, ?_, fun N hwfN ↦ ?_⟩
    · simpa [Φ0] using Finset.rank_le_of_strictMono_endExtRel hΦ0_mono hwf0
        ⟨∅, empty_mem_schreierFamily 0⟩
    have hN_mem : ({N} : Finset ℕ) ∈ schreierTail 0 N := by simp [schreierTail]
    have hExt : Finset.EndExtRel (schreierTail 0 N) ⟨{N}, hN_mem⟩
        ⟨∅, empty_mem_schreierTail 0 N⟩ := (Finset.isEndExt_empty_iff {N}).mpr ⟨N, rfl⟩
    rw [Ordinal.opow_zero]
    exact Order.one_le_iff_pos.mpr
      (zero_le.trans_lt (WellFounded.rank_lt_of_rel (hwf := hwfN) hExt))
  | add_one α ih =>
    intro h_succ; obtain ⟨hwf_α, h_ub_α, h_lb_α⟩ := ih ((lt_add_one α).trans h_succ)
    obtain ⟨hwf_succ, h_ub_succ⟩ := schreierAddOne_wf_and_ub hwf_α h_ub_α
    exact ⟨hwf_succ, h_ub_succ, schreierAddOne_tail_lb hwf_α h_lb_α⟩
  | limit α hlim ih =>
    intro hα; have ih_sub : ∀ n : ℕ, _ := fun n ↦
      ih (fundamentalSeq α n) (fundamentalSeq_lt hα hlim n)
        ((fundamentalSeq_lt hα hlim n).trans hα)
    obtain ⟨hwf_lim, h_ub_lim⟩ := schreierLimit_wf_and_ub hα hlim fun n ↦
      ⟨(ih_sub n).choose, (ih_sub n).choose_spec.1⟩
    exact ⟨hwf_lim, h_ub_lim, schreierLimit_tail_lb hα hlim
      fun n M hwfM ↦ (ih_sub n).choose_spec.2 M hwfM⟩

/-- For $\alpha < \omega_1$, `Finset.EndExtRel (schreierFamily α)` is well-founded. -/
theorem wellFounded_endExtRel_schreierFamily {α : Ordinal.{0}} (hα : α < ω₁) :
    WellFounded (Finset.EndExtRel (schreierFamily α)) :=
  (schreierFamily_rank_induction α hα).choose

/-- For $\alpha < \omega_1$, the element rank of $\emptyset$ in
$(\mathcal{S}_\alpha, \prec^\star)$ equals $\omega^\alpha$. -/
theorem rank_empty_schreierFamily {α : Ordinal.{0}} (hα : α < ω₁)
    (hwf : WellFounded (Finset.EndExtRel (schreierFamily α))) :
    WellFounded.rank (hwf := hwf) (Finset.EndExtRel (schreierFamily α))
      ⟨∅, empty_mem_schreierFamily α⟩ = Ordinal.omega0 ^ α := by
  have hspec := (schreierFamily_rank_induction α hα).choose_spec
  have hsub : schreierTail α 0 ⊆ schreierFamily α := fun _ h ↦ h.1
  have hwf0 := Finset.wellFounded_endExtRel_of_subset hsub hwf
  exact le_antisymm hspec.1 ((hspec.2 0 hwf0).trans (Finset.rank_le_rank_of_subset hsub hwf hwf0
    ⟨∅, empty_mem_schreierTail α 0⟩))

/-- For $\alpha < \omega_1$, the ordinal rank of $(\mathcal{S}_\alpha, \prec^\star)$ equals
$\omega^\alpha + 1$. -/
theorem endExtRank_schreierFamily {α : Ordinal.{0}} (hα : α < ω₁)
    (hwf : WellFounded (Finset.EndExtRel (schreierFamily α))) :
    Finset.endExtRank (schreierFamily α) hwf = Ordinal.omega0 ^ α + 1 := by
  rw [Finset.endExtRank_eq_rank_empty_add_one (empty_mem_schreierFamily α)
    (schreierFamily_hereditary α) hwf, rank_empty_schreierFamily hα hwf]

/-- The ordinal rank of $(\mathcal{S}_0, \prec^\star)$ equals $2$. -/
theorem endExtRank_schreierFamily_zero
    (hwf : WellFounded (Finset.EndExtRel (schreierFamily 0))) :
    Finset.endExtRank (schreierFamily 0) hwf = 2 := by
  rw [endExtRank_schreierFamily (Ordinal.omega_pos 1) hwf, Ordinal.opow_zero, one_add_one_eq_two]

/-- The ordinal rank of $(\mathcal{S}_1, \prec^\star)$ equals $\omega + 1$. -/
theorem endExtRank_schreierFamily_one
    (hwf : WellFounded (Finset.EndExtRel (schreierFamily 1))) :
    Finset.endExtRank (schreierFamily 1) hwf = Ordinal.omega0 + 1 := by
  rw [endExtRank_schreierFamily (Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one) hwf,
    Ordinal.opow_one]

end Ordinal

end SchreierRank

section CantorCompactness

namespace Finset

/-- Characteristic indicator embedding of `Finset ℕ` into Cantor space `ℕ → Bool`. -/
@[expose] def toCantor (A : Finset ℕ) : ℕ → Bool := fun n ↦ decide (n ∈ A)

/-- Unfolding identity for `Finset.toCantor`. -/
theorem toCantor_def (A : Finset ℕ) : A.toCantor = fun n ↦ decide (n ∈ A) := rfl

@[simp, grind =] theorem toCantor_apply (A : Finset ℕ) (n : ℕ) :
    A.toCantor n = decide (n ∈ A) := rfl

/-- `Finset.toCantor` is injective. -/
theorem toCantor_injective : Function.Injective Finset.toCantor := by
  intro A B hAB; ext n; simpa [toCantor] using congr_fun hAB n

@[simp, grind =] theorem toCantor_empty : (∅ : Finset ℕ).toCantor = fun _ ↦ false := by
  ext n; simp

/-- Any hereditary family `ℱ` on which `Finset.EndExtRel` is well-founded has closed image in
Cantor space `ℕ → Bool`. -/
theorem isClosed_image_toCantor_of_hereditary {ℱ : Set (Finset ℕ)}
    (hher : ∀ {A B : Finset ℕ}, B ∈ ℱ → A ⊆ B → A ∈ ℱ)
    (hwf : WellFounded (EndExtRel ℱ)) : IsClosed (Finset.toCantor '' ℱ) := by
  rw [← closure_subset_iff_isClosed]; intro x hx
  -- Step 1: Every finite prefix `{n < M | x n = true}` lies in `ℱ` by heredity.
  have h_fin_prefix : ∀ M : ℕ, (Finset.range M).filter (fun n ↦ x n = true) ∈ ℱ := by
    intro M; let U : Set (ℕ → Bool) := {y | ∀ n < M, y n = x n}
    have hU_open : IsOpen U := by
      have hU_eq : U = ⋂ n : Fin M, (fun y : ℕ → Bool ↦ y n.val) ⁻¹' {x n.val} := by
        ext y; simp only [U, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
          Set.mem_singleton_iff]
        exact ⟨fun h n ↦ h n.val n.isLt, fun h n hn ↦ h ⟨n, hn⟩⟩
      rw [hU_eq]; exact isOpen_iInter_of_finite fun n ↦
        (continuous_apply n.val).isOpen_preimage _ (isOpen_discrete _)
    obtain ⟨y, hyU, B, hB, rfl⟩ := mem_closure_iff.mp hx U hU_open (fun _ _ ↦ rfl)
    refine hher hB fun n hn ↦ ?_; obtain ⟨hnM, hxn⟩ := Finset.mem_filter.mp hn
    simpa [toCantor_apply, hxn] using hyU n (Finset.mem_range.mp hnM)
  -- Step 2: Either the support of `x` is bounded (so `x` is the image of that prefix), or we
  -- extract an infinite `EndExtRel`-descending sequence contradicting well-foundedness.
  by_cases h_bdd : ∃ M : ℕ, ∀ n : ℕ, x n = true → n < M
  · obtain ⟨M, hM⟩ := h_bdd
    refine ⟨(Finset.range M).filter (fun n ↦ x n = true), h_fin_prefix M, ?_⟩
    ext n; simp only [toCantor_apply, Finset.mem_filter, Finset.mem_range]
    cases hx_val : x n
    · simp
    · simpa using hM n hx_val
  · push Not at h_bdd
    let t : ℕ → ℕ := Nat.rec (Nat.find (h_bdd 0)) fun _ tk ↦ Nat.find (h_bdd (tk + 1))
    have ht_spec : ∀ k : ℕ, x (t k) = true ∧ t k < t (k + 1) := fun k ↦ by
      refine ⟨?_, ?_⟩
      · cases k with
        | zero => exact (Nat.find_spec (h_bdd 0)).1
        | succ k => exact (Nat.find_spec (h_bdd (t k + 1))).1
      · have hge : t k + 1 ≤ t (k + 1) := (Nat.find_spec (h_bdd (t k + 1))).2; omega
    let C : ℕ → Finset ℕ := Nat.rec {t 0} fun k Ck ↦ insert (t (k + 1)) Ck
    have hC_bound : ∀ k : ℕ, ∀ b ∈ C k, b ≤ t k ∧ x b = true := fun k ↦ by
      induction k with
      | zero => intro b hb; rw [Finset.mem_singleton.mp hb]; exact ⟨le_rfl, (ht_spec 0).1⟩
      | succ k ih =>
        intro b hb; rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact ⟨le_rfl, (ht_spec (k + 1)).1⟩
        · obtain ⟨hbk, hxb⟩ := ih b hb'; exact ⟨hbk.trans (ht_spec k).2.le, hxb⟩
    have hC_mem : ∀ k : ℕ, C k ∈ ℱ := fun k ↦ hher (h_fin_prefix (t k + 1)) fun b hb ↦
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        have := (hC_bound k b hb).1; omega), (hC_bound k b hb).2⟩
    let seq : ℕ → ℱ := fun k ↦ ⟨C k, hC_mem k⟩
    have h_desc : ∀ k : ℕ, EndExtRel ℱ (seq (k + 1)) (seq k) := fun k ↦
      ⟨t (k + 1), fun b hb ↦ (hC_bound k b hb).1.trans_lt (ht_spec k).2, rfl⟩
    obtain ⟨m, ⟨k, hk⟩, hmin⟩ := hwf.has_min (Set.range seq) ⟨seq 0, 0, rfl⟩
    exact absurd (hk ▸ h_desc k) (hmin (seq (k + 1)) ⟨k + 1, rfl⟩)

/-- Any hereditary family `ℱ` on which `Finset.EndExtRel` is well-founded has compact image in
Cantor space `ℕ → Bool`. -/
theorem isCompact_image_toCantor_of_hereditary {ℱ : Set (Finset ℕ)}
    (hher : ∀ {A B : Finset ℕ}, B ∈ ℱ → A ⊆ B → A ∈ ℱ)
    (hwf : WellFounded (EndExtRel ℱ)) : IsCompact (Finset.toCantor '' ℱ) :=
  (isClosed_image_toCantor_of_hereditary hher hwf).isCompact

end Finset

namespace Ordinal

open scoped Ordinal

/-- For $\alpha < \omega_1$, $\mathcal{S}_\alpha$ embeds onto a closed subset of `ℕ → Bool`. -/
theorem isClosed_image_toCantor_schreierFamily {α : Ordinal.{0}} (hα : α < ω₁) :
    IsClosed (Finset.toCantor '' schreierFamily α) :=
  Finset.isClosed_image_toCantor_of_hereditary (schreierFamily_hereditary α)
    (wellFounded_endExtRel_schreierFamily hα)

/-- For $\alpha < \omega_1$, $\mathcal{S}_\alpha$ embeds onto a compact subset of `ℕ → Bool`. -/
theorem isCompact_image_toCantor_schreierFamily {α : Ordinal.{0}} (hα : α < ω₁) :
    IsCompact (Finset.toCantor '' schreierFamily α) :=
  (isClosed_image_toCantor_schreierFamily hα).isCompact

end Ordinal

end CantorCompactness

section ConcreteWitnesses

namespace Ordinal

/-- Concrete membership witness: $\{2, 3, 4\} \in \mathcal{S}_1$. -/
theorem mem_schreierFamily_one_234 : ({2, 3, 4} : Finset ℕ) ∈ schreierFamily 1 := by
  rw [mem_schreierFamily_one_iff]; right; intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha1
  · decide
  · rcases Finset.mem_insert.mp ha1 with rfl | ha2
    · decide
    · rw [Finset.mem_singleton.mp ha2]; decide

/-- Concrete non-membership witness: $\{1, 2, 3\} \notin \mathcal{S}_1$. -/
theorem notMem_schreierFamily_one_123 : ({1, 2, 3} : Finset ℕ) ∉ schreierFamily 1 := by
  rw [mem_schreierFamily_one_iff]; rintro (h | h)
  · revert h; decide
  · have hcard := h 1 (by decide : (1 : ℕ) ∈ ({1, 2, 3} : Finset ℕ)); revert hcard; decide

end Ordinal

end ConcreteWitnesses
