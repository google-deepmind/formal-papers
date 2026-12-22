/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.NilpotentOrbit.Partition
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Component Groups and Sommers–Wong Canonical Quotient Rank

This module develops the elementary 2-group component groups $\mathcal{A}(\mathcal{O})$ and
adjoint component groups $A(\mathcal{O})$ of classical nilpotent orbits, Sommers–Wong pair
stripping, and the closed-form interval formulas for Lusztig's canonical quotient rank in types
$B_n$ and $C_n$.

## Main declarations

- **Component and fundamental group invariants**:
  `Nat.Partition.distinctOddParts`, `Nat.Partition.distinctEvenParts`,
  `Nat.Partition.IsRatherOdd`, `Nat.Partition.IsVeryEven`, `Nat.Partition.CalAC`,
  `Nat.Partition.adjointKernelC`, `Nat.Partition.AdjointComponentGroupC`,
  `Nat.Partition.adjointComponentRankC`, `Nat.Partition.calABSubmodule`,
  `Nat.Partition.finrank_calAC`, `Nat.Partition.finrank_adjointComponentGroupC`, and
  `Nat.Partition.finrank_calABSubmodule`.
- **Sommers–Wong pair stripping and canonical quotient rank**:
  `Nat.Partition.lusztigResidualList`, `Nat.Partition.padOddLength`,
  `Nat.Partition.lusztigResidualB`, `Nat.Partition.lusztigResidualC`,
  `Nat.Partition.lusztigQuotientRankB`, `Nat.Partition.lusztigQuotientRankC`,
  `Nat.Partition.evenPartsOddMult`, `Nat.Partition.evenPartsEvenMult`,
  `Nat.Partition.oddPartsOddMult`, `Nat.Partition.oddPartsEvenMult`,
  `Nat.Partition.lusztigResidualList_perm_decomp`,
  `Nat.Partition.lusztigQuotientRankC_eq_interval_card`, and
  `Nat.Partition.lusztigQuotientRankB_eq_interval_card`.
-/

public section

namespace Nat.Partition

/-! ### Shared linear-algebra helpers -/

private lemma finrank_quot_of_ker_surj {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    {K : Submodule (ZMod 2) V} (f : V →ₗ[ZMod 2] W)
    (hker : LinearMap.ker f = K) (hsurj : Function.Surjective f) :
    Module.finrank (ZMod 2) (V ⧸ K) = Module.finrank (ZMod 2) W := by
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hq := Submodule.finrank_quotient_add_finrank K
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker] at hrn
  omega

private lemma card_eq_two_pow_finrank {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
  simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := V)

/-! ### Component group and fundamental group invariants -/

/-- The finite set of distinct odd parts of a partition `μ`. -/
@[expose] def distinctOddParts {n : ℕ} (μ : n.Partition) : Finset ℕ :=
  μ.parts.toFinset.filter Odd

theorem distinctOddParts_def {n : ℕ} (μ : n.Partition) :
    μ.distinctOddParts = μ.parts.toFinset.filter Odd := rfl

@[simp, grind =]
theorem mem_distinctOddParts {n : ℕ} (μ : n.Partition) {k : ℕ} :
    k ∈ μ.distinctOddParts ↔ k ∈ μ.parts ∧ Odd k := by
  simp [distinctOddParts]

/-- Every member of `μ.distinctOddParts` is positive. -/
theorem pos_of_mem_distinctOddParts {n : ℕ} (μ : n.Partition) {k : ℕ}
    (hk : k ∈ μ.distinctOddParts) : 0 < k :=
  μ.parts_pos ((mem_distinctOddParts μ).mp hk).1

/-- The finite set of distinct even parts of a partition `μ`. -/
@[expose] def distinctEvenParts {n : ℕ} (μ : n.Partition) : Finset ℕ :=
  μ.parts.toFinset.filter Even

theorem distinctEvenParts_def {n : ℕ} (μ : n.Partition) :
    μ.distinctEvenParts = μ.parts.toFinset.filter Even := rfl

@[simp, grind =]
theorem mem_distinctEvenParts {n : ℕ} (μ : n.Partition) {k : ℕ} :
    k ∈ μ.distinctEvenParts ↔ k ∈ μ.parts ∧ Even k := by
  simp [distinctEvenParts]

/-- Every member of `μ.distinctEvenParts` is positive. -/
theorem pos_of_mem_distinctEvenParts {n : ℕ} (μ : n.Partition) {k : ℕ}
    (hk : k ∈ μ.distinctEvenParts) : 0 < k :=
  μ.parts_pos ((mem_distinctEvenParts μ).mp hk).1

/-- A partition `μ` is **rather odd** if every odd part has multiplicity at most `1`. -/
@[expose] def IsRatherOdd {n : ℕ} (μ : n.Partition) : Prop :=
  ∀ k : ℕ, Odd k → μ.parts.count k ≤ 1

@[simp, grind =]
theorem isRatherOdd_def {n : ℕ} (μ : n.Partition) :
    μ.IsRatherOdd ↔ ∀ k : ℕ, Odd k → μ.parts.count k ≤ 1 := Iff.rfl

/-- A partition `μ` is **very even** (in the type-$C$ sense of Collingwood–McGovern) if every
even part occurs with even multiplicity. -/
@[expose] def IsVeryEven {n : ℕ} (μ : n.Partition) : Prop :=
  ∀ k : ℕ, Even k → Even (μ.parts.count k)

@[simp, grind =]
theorem isVeryEven_def {n : ℕ} (μ : n.Partition) :
    μ.IsVeryEven ↔ ∀ k : ℕ, Even k → Even (μ.parts.count k) := Iff.rfl

/-- `IsVeryEven` coincides with `IsEvenPartEvenMult`. -/
theorem isVeryEven_iff_isEvenPartEvenMult {n : ℕ} (μ : n.Partition) :
    μ.IsVeryEven ↔ μ.IsEvenPartEvenMult := Iff.rfl

/-- Every partition of an odd integer `2 * n + 1` has at least one odd part. -/
theorem distinctOddParts_nonempty {n : ℕ} (ν : (2 * n + 1).Partition) :
    ν.distinctOddParts.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum : Even ν.parts.sum := by
    have : ∀ s : Multiset ℕ, (∀ k ∈ s, Even k) → Even s.sum := fun s ↦ by
      induction s using Multiset.induction_on with
      | empty => exact fun _ ↦ Even.zero
      | cons a t ih =>
        intro ha; rw [Multiset.sum_cons]
        exact (ha a (by simp)).add (ih fun x hx ↦ ha x (by simp [hx]))
    exact this ν.parts fun k hk ↦ (Nat.even_or_odd k).resolve_right fun hodd ↦
      Finset.notMem_empty k (h ▸ (mem_distinctOddParts ν).mpr ⟨hk, hodd⟩)
  rw [ν.parts_sum] at hsum; obtain ⟨m, hm⟩ := hsum; omega

/-- Every partition of an odd integer `2 * n + 1` has at least one distinct odd part. -/
theorem one_le_card_distinctOddParts {n : ℕ} (ν : (2 * n + 1).Partition) :
    1 ≤ ν.distinctOddParts.card :=
  Finset.one_le_card.mpr ν.distinctOddParts_nonempty

/-- The elementary 2-group $\mathcal{A}(\mathcal{O}) = \pi_1(\mathcal{O}) \cong
\mathbb{F}_2^{a_{\mathrm{even}}}$ for a type-$C_n$ partition `μ`. -/
@[expose] def CalAC {n : ℕ} (μ : n.Partition) : Type :=
  μ.distinctEvenParts → ZMod 2

/-- Additive group structure on `μ.CalAC`. -/
instance instAddCommGroupCalAC {n : ℕ} (μ : n.Partition) : AddCommGroup μ.CalAC :=
  Pi.addCommGroup

/-- $\mathbb{F}_2$-module structure on `μ.CalAC`. -/
instance instModuleCalAC {n : ℕ} (μ : n.Partition) : Module (ZMod 2) μ.CalAC :=
  Pi.module _ _ _

/-- `Fintype` instance on `μ.CalAC`. -/
instance instFintypeCalAC {n : ℕ} (μ : n.Partition) : Fintype μ.CalAC :=
  Pi.instFintype

theorem calAC_def {n : ℕ} (μ : n.Partition) :
    μ.CalAC = (μ.distinctEvenParts → ZMod 2) := rfl

/-- The $\mathbb{F}_2$-rank of $\mathcal{A}(\mathcal{O})$ in type $C_n$ equals the number of
distinct even parts of `μ`. -/
theorem finrank_calAC {n : ℕ} (μ : n.Partition) :
    Module.finrank (ZMod 2) μ.CalAC = μ.distinctEvenParts.card := by
  change Module.finrank (ZMod 2) (μ.distinctEvenParts → ZMod 2) = μ.distinctEvenParts.card
  rw [Module.finrank_pi, Fintype.card_coe]

/-- The central kernel of $\pi_1(\mathcal{O}) \twoheadrightarrow A(\mathcal{O})$ in type $C_n$,
generated by the vector $\sum_{e \in S_{\mathrm{odd}}} x_e$ corresponding to $-I$. -/
@[expose] noncomputable def adjointKernelC {n : ℕ} (μ : n.Partition) : Submodule (ZMod 2) μ.CalAC :=
  Submodule.span (ZMod 2)
    {(fun i : μ.distinctEvenParts ↦
      by classical exact if Odd (μ.parts.count i.val) then (1 : ZMod 2) else 0 : μ.CalAC)}

theorem adjointKernelC_def {n : ℕ} (μ : n.Partition) :
    μ.adjointKernelC = Submodule.span (ZMod 2)
      {(fun i : μ.distinctEvenParts ↦
        by classical exact if Odd (μ.parts.count i.val) then (1 : ZMod 2) else 0 : μ.CalAC)} := rfl

/-- The adjoint component group $A(\mathcal{O}) = \mathcal{A}(\mathcal{O}) / \langle -I \rangle$
in type $C_n$. -/
@[expose] noncomputable def AdjointComponentGroupC {n : ℕ} (μ : n.Partition) : Type :=
  μ.CalAC ⧸ μ.adjointKernelC

/-- Additive group structure on `μ.AdjointComponentGroupC`. -/
noncomputable instance instAddCommGroupAdjointComponentGroupC {n : ℕ} (μ : n.Partition) :
    AddCommGroup μ.AdjointComponentGroupC :=
  Submodule.Quotient.addCommGroup μ.adjointKernelC

/-- $\mathbb{F}_2$-module structure on `μ.AdjointComponentGroupC`. -/
noncomputable instance instModuleAdjointComponentGroupC {n : ℕ} (μ : n.Partition) :
    Module (ZMod 2) μ.AdjointComponentGroupC :=
  Submodule.Quotient.module μ.adjointKernelC

theorem adjointComponentGroupC_def {n : ℕ} (μ : n.Partition) :
    μ.AdjointComponentGroupC = (μ.CalAC ⧸ μ.adjointKernelC) := rfl

/-- The $\mathbb{F}_2$-rank of the adjoint component group $A(\mathcal{O})$ in type $C_n$:
equals $a_{\mathrm{even}}$ if every even part has even multiplicity (`IsVeryEven`), and
$a_{\mathrm{even}} - 1$ otherwise (Collingwood–McGovern). -/
@[expose] noncomputable def adjointComponentRankC {n : ℕ} (μ : n.Partition) : ℕ :=
  by classical exact if μ.IsVeryEven then μ.distinctEvenParts.card else μ.distinctEvenParts.card - 1

theorem adjointComponentRankC_def {n : ℕ} (μ : n.Partition) :
    μ.adjointComponentRankC =
      (by classical exact if μ.IsVeryEven then μ.distinctEvenParts.card
        else μ.distinctEvenParts.card - 1) := rfl

/-- If `μ` is not very even, then `1 ≤ μ.distinctEvenParts.card`. -/
theorem one_le_card_distinctEvenParts_of_not_isVeryEven {n : ℕ} (μ : n.Partition)
    (h : ¬ μ.IsVeryEven) : 1 ≤ μ.distinctEvenParts.card := by
  rw [isVeryEven_def] at h; push Not at h
  obtain ⟨k, hke, hko⟩ := h
  have hcnt : μ.parts.count k ≠ 0 := hko.pos.ne'
  exact Finset.one_le_card.mpr
    ⟨k, (mem_distinctEvenParts μ).mpr ⟨Multiset.count_pos.mp (Nat.pos_of_ne_zero hcnt), hke⟩⟩

/-- The $\mathbb{F}_2$-rank of `μ.AdjointComponentGroupC` equals `μ.adjointComponentRankC`. -/
theorem finrank_adjointComponentGroupC {n : ℕ} (μ : n.Partition) :
    Module.finrank (ZMod 2) μ.AdjointComponentGroupC = μ.adjointComponentRankC := by
  classical
  set v : μ.CalAC := fun i ↦ if Odd (μ.parts.count i.val) then (1 : ZMod 2) else 0
  have hq := Submodule.finrank_quotient_add_finrank μ.adjointKernelC
  rw [finrank_calAC] at hq
  change Module.finrank (ZMod 2) (μ.CalAC ⧸ μ.adjointKernelC) = _
  rw [adjointComponentRankC_def]
  have hspan : μ.adjointKernelC = Submodule.span (ZMod 2) {v} := by
    rw [adjointKernelC_def]; congr 1
  by_cases hve : μ.IsVeryEven
  · have hv0 : v = 0 := funext fun i ↦ by
      have hev := hve i.val ((mem_distinctEvenParts μ).mp i.property).2
      change (if Odd (μ.parts.count i.val) then (1 : ZMod 2) else 0) = 0
      simp [Nat.not_odd_iff_even.mpr hev]
    have hker0 : Module.finrank (ZMod 2) μ.adjointKernelC = 0 := by
      rw [hspan, hv0, Submodule.span_zero_singleton, finrank_bot]
    rw [ite_eq_left hve]; omega
  · have hvne : v ≠ 0 := by
      intro h0; apply hve; intro k hk
      by_cases hmem : k ∈ μ.parts
      · have hi : v ⟨k, (mem_distinctEvenParts μ).mpr ⟨hmem, hk⟩⟩ = 0 := congrFun h0 _
        by_contra hnot
        have hodd : Odd (μ.parts.count k) := Nat.not_even_iff_odd.mp hnot
        change (if Odd (μ.parts.count k) then (1 : ZMod 2) else 0) = 0 at hi
        rw [ite_eq_left hodd] at hi; exact one_ne_zero hi
      · rw [Multiset.count_eq_zero.mpr hmem]; exact Even.zero
    have hker1 : Module.finrank (ZMod 2) μ.adjointKernelC = 1 := by
      rw [hspan]; exact finrank_span_singleton hvne
    rw [ite_eq_right hve]; omega

/-- The even-weight submodule $\mathcal{A}(\mathcal{O}) = A(\mathcal{O}) \subseteq
\mathbb{F}_2^{a_{\mathrm{odd}}}$ for a type-$B_n$ partition `ν`. -/
@[expose] def calABSubmodule {n : ℕ} (ν : n.Partition) :
    Submodule (ZMod 2) (ν.distinctOddParts → ZMod 2) where
  carrier := {x | ∑ i : ν.distinctOddParts, x i = 0}
  add_mem' {x y} hx hy := by
    change ∑ i, (x i + y i) = 0; rw [Finset.sum_add_distrib, hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    change ∑ i, c * x i = 0; rw [← Finset.mul_sum, hx, mul_zero]

theorem calABSubmodule_def {n : ℕ} (ν : n.Partition) :
    (ν.calABSubmodule : Set (ν.distinctOddParts → ZMod 2)) =
      {x | ∑ i : ν.distinctOddParts, x i = 0} := rfl

@[simp, grind =]
theorem mem_calABSubmodule {n : ℕ} (ν : n.Partition) (x : ν.distinctOddParts → ZMod 2) :
    x ∈ ν.calABSubmodule ↔ ∑ i : ν.distinctOddParts, x i = 0 := Iff.rfl

private def sumLinearMap (α : Type*) [Fintype α] : (α → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ i, x i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]

/-- The $\mathbb{F}_2$-rank of $\mathcal{A}(\mathcal{O}) = A(\mathcal{O})$ in type $B_n$
equals $a_{\mathrm{odd}} - 1$ (with `1 ≤ ν.distinctOddParts.card`). -/
theorem finrank_calABSubmodule {n : ℕ} (ν : (2 * n + 1).Partition) :
    Module.finrank (ZMod 2) ν.calABSubmodule = ν.distinctOddParts.card - 1 := by
  obtain ⟨a0, ha0⟩ := ν.distinctOddParts_nonempty
  have hsurj : Function.Surjective (sumLinearMap ν.distinctOddParts) := fun c ↦ by
    classical exact ⟨fun a ↦ if a = ⟨a0, ha0⟩ then c else 0, by simp [sumLinearMap]⟩
  have hker : ν.calABSubmodule = LinearMap.ker (sumLinearMap ν.distinctOddParts) := by ext x; rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker (sumLinearMap ν.distinctOddParts)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, Module.finrank_pi,
    Fintype.card_coe, ← hker] at hrn
  omega

/-! ### Sommers–Wong pair stripping and Lusztig's canonical quotient rank -/

/-- Sommers–Wong pair-stripping recursion on a sorted list `l` starting at index-parity `p`:
if `a = b` and `a % 2 = p % 2`, strip the equal pair `(a, b)` and keep parity `p`; otherwise keep
`a` and flip the target parity to `1 - p % 2` on `b :: rest`. -/
@[expose] def lusztigResidualList (p : ℕ) : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: b :: rest =>
      if a = b ∧ a % 2 = p % 2 then lusztigResidualList p rest
      else a :: lusztigResidualList (1 - p % 2) (b :: rest)

theorem lusztigResidualList_def (p : ℕ) :
    lusztigResidualList p = fun l ↦
      match l with
      | [] => []
      | [a] => [a]
      | a :: b :: rest =>
          if a = b ∧ a % 2 = p % 2 then lusztigResidualList p rest
          else a :: lusztigResidualList (1 - p % 2) (b :: rest) := by
  funext l; cases l with | nil => rfl | cons _ t => cases t <;> rfl

@[simp] theorem lusztigResidualList_nil (p : ℕ) : lusztigResidualList p [] = [] := rfl

@[simp] theorem lusztigResidualList_singleton (p a : ℕ) :
    lusztigResidualList p [a] = [a] := rfl

@[simp] theorem lusztigResidualList_cons_cons (p a b : ℕ) (rest : List ℕ) :
    lusztigResidualList p (a :: b :: rest) =
      if a = b ∧ a % 2 = p % 2 then lusztigResidualList p rest
      else a :: lusztigResidualList (1 - p % 2) (b :: rest) := rfl

/-- Pair stripping preserves list length modulo `2`. -/
theorem lusztigResidualList_length_mod_two (p : ℕ) (l : List ℕ) :
    (lusztigResidualList p l).length % 2 = l.length % 2 := by
  match l with
  | [] | [_] => simp [lusztigResidualList]
  | a :: b :: rest =>
    rw [lusztigResidualList]; split_ifs
    · have := lusztigResidualList_length_mod_two p rest; simp only [List.length_cons]; omega
    · have := lusztigResidualList_length_mod_two (1 - p % 2) (b :: rest)
      simp only [List.length_cons] at this ⊢; omega
termination_by l.length

/-- Pair stripping produces a sublist of `l`. -/
theorem lusztigResidualList_sublist (p : ℕ) (l : List ℕ) :
    (lusztigResidualList p l).Sublist l := by
  match l with
  | [] | [_] => simp [lusztigResidualList]
  | a :: b :: rest =>
    rw [lusztigResidualList]; split_ifs
    · exact ((lusztigResidualList_sublist p rest).cons b).cons a
    · exact (lusztigResidualList_sublist (1 - p % 2) (b :: rest)).cons_cons a
termination_by l.length

/-- Pair stripping preserves decreasing order (`SortedGE`). -/
theorem lusztigResidualList_sortedGE (p : ℕ) {l : List ℕ} (hsort : l.SortedGE) :
    (lusztigResidualList p l).SortedGE :=
  (hsort.pairwise.sublist (lusztigResidualList_sublist p l)).sortedGE

/-- Multiset decomposition of a list under Sommers–Wong pair stripping
(`def:nilp-lusztig-quotient`): `l` is a permutation of `lusztigResidualList p l` together with
doubled `p % 2`-parity stripped pairs `alphas` occurring at 0-indexed positions `(2j, 2j + 1)` and
doubled `(1 - p % 2)`-parity stripped pairs `betas` occurring at `(2j + 1, 2j + 2)`. -/
theorem lusztigResidualList_perm_decomp (p : ℕ) (l : List ℕ) :
    ∃ (alphas betas : List ℕ),
      (∀ a ∈ alphas, a % 2 = p % 2 ∧ ∃ j, l[2 * j]? = some a ∧ l[2 * j + 1]? = some a) ∧
      (∀ b ∈ betas, b % 2 = 1 - p % 2 ∧
        ∃ j, l[2 * j + 1]? = some b ∧ l[2 * j + 2]? = some b) ∧
      l.Perm (lusztigResidualList p l ++
        alphas.flatMap (fun a ↦ [a, a]) ++ betas.flatMap (fun b ↦ [b, b])) := by
  match l with
  | [] | [_] => exact ⟨[], [], by simp, by simp, by simp [lusztigResidualList]⟩
  | a :: b :: rest =>
    rw [lusztigResidualList]; split_ifs with h
    · obtain ⟨rfl, hap⟩ := h
      obtain ⟨alphas, betas, ha, hb, hperm⟩ := lusztigResidualList_perm_decomp p rest
      refine ⟨a :: alphas, betas, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hap, 0, rfl, rfl⟩
        · obtain ⟨h1, j, hj1, hj2⟩ := ha x hx
          exact ⟨h1, j + 1, by simpa [show 2 * (j + 1) = 2 * j + 2 by omega] using hj1,
            by simpa [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega] using hj2⟩
      · intro y hy
        obtain ⟨h1, j, hj1, hj2⟩ := hb y hy
        exact ⟨h1, j + 1, by simpa [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega] using hj1,
          by simpa [show 2 * (j + 1) + 2 = 2 * j + 2 + 2 by omega] using hj2⟩
      · simp only [List.flatMap_cons, List.append_assoc] at hperm ⊢
        refine ((hperm.cons a).cons a).trans ?_
        have h3 : (lusztigResidualList p rest ++ ([a, a] ++ alphas.flatMap (fun a ↦ [a, a]) ++
            betas.flatMap (fun b ↦ [b, b]))).Perm
            (a :: a :: (lusztigResidualList p rest ++ (alphas.flatMap (fun a ↦ [a, a]) ++
              betas.flatMap (fun b ↦ [b, b])))) := by
          simp only [List.cons_append, List.nil_append]
          exact List.perm_middle.trans (List.Perm.cons a List.perm_middle)
        exact h3.symm
    · obtain ⟨betas', alphas', hb', ha', hperm⟩ :=
        lusztigResidualList_perm_decomp (1 - p % 2) (b :: rest)
      have hp' : 1 - (1 - p % 2) % 2 = p % 2 := by omega
      have hp'' : (1 - p % 2) % 2 = 1 - p % 2 := by omega
      refine ⟨alphas', betas', ?_, ?_, ?_⟩
      · intro x hx; obtain ⟨h1, j, hj1, hj2⟩ := ha' x hx
        exact ⟨h1.trans hp', j + 1,
          by simpa [show 2 * (j + 1) = (2 * j + 1) + 1 by omega] using hj1,
          by simpa [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega] using hj2⟩
      · intro y hy; obtain ⟨h1, j, hj1, hj2⟩ := hb' y hy
        exact ⟨h1.trans hp'', j, by simpa using hj1, by simpa using hj2⟩
      · refine (hperm.cons a).trans ?_
        simp only [List.cons_append, List.append_assoc]
        exact List.Perm.cons a (List.Perm.append_left _ List.perm_append_comm)
termination_by l.length

/-- Pad a list with a single trailing `0` if its length is even, producing an odd-length list. -/
@[expose] def padOddLength (l : List ℕ) : List ℕ :=
  if l.length % 2 = 0 then l ++ [0] else l

theorem padOddLength_def (l : List ℕ) :
    padOddLength l = if l.length % 2 = 0 then l ++ [0] else l := rfl

/-- `padOddLength l` always has odd length. -/
@[simp]
theorem padOddLength_length_odd (l : List ℕ) : (padOddLength l).length % 2 = 1 := by
  rw [padOddLength_def]
  split_ifs with h
  · simp only [List.length_append, List.length_singleton]; omega
  · omega

/-- `padOddLength` preserves `SortedGE`. -/
theorem padOddLength_sortedGE {l : List ℕ} (hsort : l.SortedGE) :
    (padOddLength l).SortedGE := by
  rw [padOddLength_def]; split_ifs
  · rw [List.sortedGE_iff_pairwise, List.pairwise_append]
    exact ⟨hsort.pairwise, by simp, fun a _ b hb ↦ by simp at hb; omega⟩
  · exact hsort

private lemma list_length_eq_sum_count (l : List ℕ) :
    l.length = ∑ k ∈ l.toFinset, l.count k := by
  have h := (Multiset.toFinset_sum_count_eq (l : Multiset ℕ)).symm
  simp only [Multiset.coe_card, Multiset.coe_count] at h
  exact h

private lemma multiset_sum_eq_sum_count_mul (s : Multiset ℕ) :
    s.sum = ∑ k ∈ s.toFinset, s.count k * k := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases ha : a ∈ t
    · have hto : (a ::ₘ t).toFinset = t.toFinset := by ext x; simp [ha]
      rw [Multiset.sum_cons, hto, ih,
        ← Finset.add_sum_erase t.toFinset (fun k ↦ (a ::ₘ t).count k * k)
          (Multiset.mem_toFinset.mpr ha),
        ← Finset.add_sum_erase t.toFinset (fun k ↦ t.count k * k)
          (Multiset.mem_toFinset.mpr ha),
        Multiset.count_cons_self]
      have hrest : ∑ x ∈ t.toFinset.erase a, (a ::ₘ t).count x * x =
          ∑ x ∈ t.toFinset.erase a, t.count x * x :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hx).1]
      rw [hrest]; ring
    · rw [Multiset.sum_cons, Multiset.toFinset_cons, Finset.sum_insert (by simp [ha]), ih,
        Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha, zero_add, one_mul]
      have hrest : ∑ x ∈ t.toFinset, (a ::ₘ t).count x * x =
          ∑ x ∈ t.toFinset, t.count x * x :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hne : x ≠ a := fun h ↦ ha (h ▸ Multiset.mem_toFinset.mp hx)
          rw [Multiset.count_cons_of_ne hne]
      rw [hrest]

private lemma length_sort_parts_mod_two_of_isEvenPartEvenMult {N : ℕ} (μ : N.Partition)
    (hμ : μ.IsEvenPartEvenMult) : (μ.parts.sort (· ≥ ·)).length % 2 = N % 2 := by
  rw [Multiset.length_sort]
  have hsum : μ.parts.sum % 2 = N % 2 := by rw [μ.parts_sum]
  rw [← Multiset.toFinset_sum_count_eq μ.parts, Finset.sum_nat_mod]
  rw [multiset_sum_eq_sum_count_mul, Finset.sum_nat_mod] at hsum
  rw [← hsum]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases Nat.even_or_odd k with hk | hk
  · rw [Nat.mul_mod, Nat.even_iff.mp (hμ k hk), Nat.even_iff.mp hk]
  · rw [Nat.mul_mod, Nat.odd_iff.mp hk, mul_one, Nat.mod_mod]

/-- Every orthogonal partition `ν ∈ P_1(2 * n + 1)` has an odd number of parts. -/
theorem length_sort_parts_odd_of_isEvenPartEvenMult {n : ℕ} (ν : (2 * n + 1).Partition)
    (hν : ν.IsEvenPartEvenMult) : (ν.parts.sort (· ≥ ·)).length % 2 = 1 := by
  rw [length_sort_parts_mod_two_of_isEvenPartEvenMult ν hν]; omega

/-- Every type-$D$ orthogonal partition `μ ∈ P_1(2 * n)` has an even number of parts. -/
theorem length_sort_parts_even_of_isEvenPartEvenMult {n : ℕ} (μ : (2 * n).Partition)
    (hμ : μ.IsEvenPartEvenMult) : (μ.parts.sort (· ≥ ·)).length % 2 = 0 := by
  rw [length_sort_parts_mod_two_of_isEvenPartEvenMult μ hμ]; omega

/-- The type-$B_n$ Sommers–Wong residual list `lusztigResidualList 1 (ν.parts.sort (· ≥ ·))`. -/
@[expose] noncomputable def lusztigResidualB {n : ℕ} (ν : (2 * n + 1).Partition) : List ℕ :=
  lusztigResidualList 1 (ν.parts.sort (· ≥ ·))

theorem lusztigResidualB_def {n : ℕ} (ν : (2 * n + 1).Partition) :
    ν.lusztigResidualB = lusztigResidualList 1 (ν.parts.sort (· ≥ ·)) := rfl

/-- The type-$C_n$ Sommers–Wong residual list
`lusztigResidualList 1 (padOddLength (μ.parts.sort (· ≥ ·)))`. -/
@[expose] noncomputable def lusztigResidualC {n : ℕ} (μ : (2 * n).Partition) : List ℕ :=
  lusztigResidualList 1 (padOddLength (μ.parts.sort (· ≥ ·)))

theorem lusztigResidualC_def {n : ℕ} (μ : (2 * n).Partition) :
    μ.lusztigResidualC = lusztigResidualList 1 (padOddLength (μ.parts.sort (· ≥ ·))) := rfl

/-- Lusztig's canonical quotient rank $q_B(\nu)$ in type $B_n$. -/
@[expose] noncomputable def lusztigQuotientRankB {n : ℕ} (ν : (2 * n + 1).Partition) : ℕ :=
  ν.lusztigResidualB.length / 2

theorem lusztigQuotientRankB_def {n : ℕ} (ν : (2 * n + 1).Partition) :
    ν.lusztigQuotientRankB = ν.lusztigResidualB.length / 2 := rfl

/-- Lusztig's canonical quotient rank $q_C(\mu)$ in type $C_n$. -/
@[expose] noncomputable def lusztigQuotientRankC {n : ℕ} (μ : (2 * n).Partition) : ℕ :=
  μ.lusztigResidualC.length / 2

theorem lusztigQuotientRankC_def {n : ℕ} (μ : (2 * n).Partition) :
    μ.lusztigQuotientRankC = μ.lusztigResidualC.length / 2 := rfl

/-- For `ν ∈ P_1(2 * n + 1)`, the type-$B$ residual list has length `2 * q_B(ν) + 1`. -/
theorem lusztigResidualB_length {n : ℕ} (ν : (2 * n + 1).Partition) (hν : ν.IsEvenPartEvenMult) :
    ν.lusztigResidualB.length = 2 * ν.lusztigQuotientRankB + 1 := by
  have := lusztigResidualList_length_mod_two 1 (ν.parts.sort (· ≥ ·))
  have := length_sort_parts_odd_of_isEvenPartEvenMult ν hν
  rw [lusztigQuotientRankB_def, lusztigResidualB_def]; omega

/-- For any `μ : (2 * n).Partition`, the type-$C$ residual list has length `2 * q_C(μ) + 1`. -/
theorem lusztigResidualC_length {n : ℕ} (μ : (2 * n).Partition) :
    μ.lusztigResidualC.length = 2 * μ.lusztigQuotientRankC + 1 := by
  have := lusztigResidualList_length_mod_two 1 (padOddLength (μ.parts.sort (· ≥ ·)))
  have := padOddLength_length_odd (μ.parts.sort (· ≥ ·))
  rw [lusztigQuotientRankC_def, lusztigResidualC_def]; omega

/-- Distinct even parts of `μ` occurring with odd multiplicity (`S_odd` in type $C_n$). -/
@[expose] def evenPartsOddMult {n : ℕ} (μ : n.Partition) : Finset ℕ :=
  μ.distinctEvenParts.filter fun e ↦ Odd (μ.parts.count e)

theorem evenPartsOddMult_def {n : ℕ} (μ : n.Partition) :
    μ.evenPartsOddMult = μ.distinctEvenParts.filter fun e ↦ Odd (μ.parts.count e) := rfl

@[simp, grind =]
theorem mem_evenPartsOddMult {n : ℕ} (μ : n.Partition) {e : ℕ} :
    e ∈ μ.evenPartsOddMult ↔ e ∈ μ.parts ∧ Even e ∧ Odd (μ.parts.count e) := by
  simp [evenPartsOddMult, and_assoc]

/-- Distinct even parts of `μ` occurring with positive even multiplicity
(`S_even` in type $C_n$). -/
@[expose] def evenPartsEvenMult {n : ℕ} (μ : n.Partition) : Finset ℕ :=
  μ.distinctEvenParts.filter fun e ↦ Even (μ.parts.count e)

theorem evenPartsEvenMult_def {n : ℕ} (μ : n.Partition) :
    μ.evenPartsEvenMult = μ.distinctEvenParts.filter fun e ↦ Even (μ.parts.count e) := rfl

@[simp, grind =]
theorem mem_evenPartsEvenMult {n : ℕ} (μ : n.Partition) {e : ℕ} :
    e ∈ μ.evenPartsEvenMult ↔ e ∈ μ.parts ∧ Even e ∧ Even (μ.parts.count e) := by
  simp [evenPartsEvenMult, and_assoc]

/-- Distinct odd parts of `ν` occurring with odd multiplicity (`S_odd` in type $B_n$). -/
@[expose] def oddPartsOddMult {n : ℕ} (ν : n.Partition) : Finset ℕ :=
  ν.distinctOddParts.filter fun o ↦ Odd (ν.parts.count o)

theorem oddPartsOddMult_def {n : ℕ} (ν : n.Partition) :
    ν.oddPartsOddMult = ν.distinctOddParts.filter fun o ↦ Odd (ν.parts.count o) := rfl

@[simp, grind =]
theorem mem_oddPartsOddMult {n : ℕ} (ν : n.Partition) {o : ℕ} :
    o ∈ ν.oddPartsOddMult ↔ o ∈ ν.parts ∧ Odd o ∧ Odd (ν.parts.count o) := by
  simp [oddPartsOddMult, and_assoc]

/-- Distinct odd parts of `ν` occurring with positive even multiplicity
(`S_even` in type $B_n$). -/
@[expose] def oddPartsEvenMult {n : ℕ} (ν : n.Partition) : Finset ℕ :=
  ν.distinctOddParts.filter fun o ↦ Even (ν.parts.count o)

theorem oddPartsEvenMult_def {n : ℕ} (ν : n.Partition) :
    ν.oddPartsEvenMult = ν.distinctOddParts.filter fun o ↦ Even (ν.parts.count o) := rfl

@[simp, grind =]
theorem mem_oddPartsEvenMult {n : ℕ} (ν : n.Partition) {o : ℕ} :
    o ∈ ν.oddPartsEvenMult ↔ o ∈ ν.parts ∧ Odd o ∧ Even (ν.parts.count o) := by
  simp [oddPartsEvenMult, and_assoc]

/-! #### Block analysis of `lusztigResidualList` and closed-form interval formulas -/

private lemma lusztigResidualList_mod_two (p : ℕ) (l : List ℕ) :
    lusztigResidualList (p % 2) l = lusztigResidualList p l := by
  match l with
  | [] | [_] => rfl
  | a :: b :: rest =>
    rw [lusztigResidualList, lusztigResidualList]; simp only [Nat.mod_mod]
    split_ifs
    · exact lusztigResidualList_mod_two p rest
    · rfl
termination_by l.length

private lemma length_lusztigResidualList_replicate_append (p m a : ℕ) (rest : List ℕ)
    (hnot : ∀ x ∈ rest, x ≠ a) :
    (lusztigResidualList p (List.replicate m a ++ rest)).length =
      if m = 0 then (lusztigResidualList p rest).length
      else if m % 2 = 1 then 1 + (lusztigResidualList (1 - p % 2) rest).length
      else if a % 2 = p % 2 then (lusztigResidualList p rest).length
      else 2 + (lusztigResidualList p rest).length := by
  induction m using Nat.strong_induction_on generalizing p with
  | ind m ih =>
    rcases m with _ | _ | m'
    · simp
    · rw [List.replicate_one, List.singleton_append]
      cases rest with
      | nil => simp [lusztigResidualList]
      | cons b t =>
        rw [lusztigResidualList, ite_eq_right (fun h ↦ (hnot b (by simp)).symm h.1)]
        simp [Nat.add_comm]
    · simp only [List.replicate_succ, List.cons_append]; rw [lusztigResidualList]
      by_cases hap : a % 2 = p % 2
      · rw [ite_eq_left ⟨rfl, hap⟩, ih m' (by omega) p]
        by_cases hm0 : m' = 0
        · subst hm0; simp [hap]
        · rw [ite_eq_right hm0, ite_eq_right (Nat.succ_ne_zero _)]
          by_cases hm1 : m' % 2 = 1
          · rw [ite_eq_left hm1, ite_eq_left (by omega : (m' + 1 + 1) % 2 = 1)]
          · rw [ite_eq_right hm1, ite_eq_right (by omega : (m' + 1 + 1) % 2 ≠ 1),
              ite_eq_left hap]
      · rw [ite_eq_right (fun h ↦ hap h.2), List.length_cons]
        have hrec := ih (m' + 1) (by omega) (1 - p % 2)
        rw [List.replicate_succ, List.cons_append] at hrec; rw [hrec]
        have hp' : 1 - (1 - p % 2) % 2 = p % 2 := by omega
        have hap' : a % 2 = (1 - p % 2) % 2 := by omega
        rw [ite_eq_right (Nat.succ_ne_zero m'), ite_eq_right (Nat.succ_ne_zero _)]
        by_cases hm1 : m' % 2 = 1
        · rw [ite_eq_right (by omega : (m' + 1) % 2 ≠ 1), ite_eq_left hap',
            ite_eq_left (by omega : (m' + 1 + 1) % 2 = 1)]; omega
        · rw [ite_eq_left (by omega : (m' + 1) % 2 = 1), hp', lusztigResidualList_mod_two,
            ite_eq_right (by omega : (m' + 1 + 1) % 2 ≠ 1), ite_eq_right hap]; omega

private lemma sortedGE_eq_replicate_append {l : List ℕ} (hsort : l.SortedGE) (hne : l ≠ []) :
    ∃ a m rest, 0 < m ∧ l = List.replicate m a ++ rest ∧ (∀ x ∈ rest, x < a) ∧
      rest.SortedGE ∧ m = l.count a := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil =>
      exact ⟨a, 1, [], Nat.one_pos, by simp, by simp,
        by simp [List.sortedGE_iff_pairwise], by simp⟩
    | cons b t' =>
      have htsort : (b :: t').SortedGE := hsort.pairwise.tail.sortedGE
      have hab : b ≤ a := (List.pairwise_cons.mp hsort.pairwise).1 b (by simp)
      by_cases hba : b = a
      · subst hba
        obtain ⟨a', m, rest, hm, heq, hlt, hrsort, hcnt⟩ := ih htsort (List.cons_ne_nil _ _)
        cases m with | zero => omega | succ m' =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, htail⟩ := heq
          exact ⟨b, m' + 2, rest, by omega,
            by rw [List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append,
              ← htail],
            hlt, hrsort, by rw [List.count_cons_self, ← hcnt]⟩
      · refine ⟨a, 1, b :: t', Nat.one_pos, by simp, fun x hx ↦ ?_, htsort, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · have := (List.pairwise_cons.mp htsort.pairwise).1 x hx; omega
        · rw [List.count_cons_self, List.count_eq_zero.mpr fun hm ↦ by
            rcases List.mem_cons.mp hm with rfl | hm
            · exact hba rfl
            · have := (List.pairwise_cons.mp htsort.pairwise).1 a hm; omega]

private lemma length_lusztigResidualList_eq_card_formula (t : ℕ) (ht : t ≤ 1) :
    ∀ (l : List ℕ) (p : ℕ), l.SortedGE →
      (∀ x ∈ l, x % 2 = t → l.count x % 2 = 0) →
      (∀ x ∈ l, x % 2 = t →
        (l.filter fun y ↦ decide (x < y ∧ y % 2 = 1 - t)).length % 2 =
          if p % 2 = t then 0 else 1) →
      let Sodd := l.toFinset.filter fun e ↦ e % 2 = 1 - t ∧ l.count e % 2 = 1
      let Seven := l.toFinset.filter fun e ↦ e % 2 = 1 - t ∧ l.count e % 2 = 0
      (lusztigResidualList p l).length =
        Sodd.card + 2 * (Seven.filter fun e ↦
          (Sodd.filter (e < ·)).card % 2 = if p % 2 = t then 0 else 1).card := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind len ih =>
    intro p hsort hmult halign
    by_cases hnil : l = []
    · subst hnil; simp [lusztigResidualList]
    · obtain ⟨a, m, rest, hm, heq, hlt, hrsort, hcnta⟩ := sortedGE_eq_replicate_append hsort hnil
      have hlen_rest : rest.length < len := by
        have := congrArg List.length heq; simp at this; omega
      have hcnt_rest : ∀ x ∈ rest, rest.count x = l.count x := fun x hx ↦ by
        rw [heq, List.count_append, List.count_replicate,
          beq_eq_false_iff_ne.mpr (hlt x hx).ne']; simp
      have htoFinset : l.toFinset = insert a rest.toFinset := by
        ext x; rw [heq]; simp [hm.ne']
      have ha_notin : a ∉ rest.toFinset := fun h ↦ (hlt a (List.mem_toFinset.mp h)).ne rfl
      have hmult_rest : ∀ x ∈ rest, x % 2 = t → rest.count x % 2 = 0 := fun x hx hxt ↦ by
        rw [hcnt_rest x hx]; exact hmult x (heq ▸ List.mem_append_right _ hx) hxt
      have hfilt_eq : ∀ x ∈ rest,
          (l.filter fun y ↦ decide (x < y ∧ y % 2 = 1 - t)).length =
            (if a % 2 = 1 - t then m else 0) +
              (rest.filter fun y ↦ decide (x < y ∧ y % 2 = 1 - t)).length := fun x hx ↦ by
        rw [heq, List.filter_append, List.length_append]; congr 1
        by_cases ha1 : a % 2 = 1 - t
        · rw [ite_eq_left ha1, List.filter_eq_self.mpr fun y hy ↦ by
            obtain ⟨_, rfl⟩ := List.mem_replicate.mp hy
            simp [hlt x hx, ha1], List.length_replicate]
        · rw [ite_eq_right ha1, List.filter_eq_nil_iff.mpr fun y hy ↦ by
            obtain ⟨_, rfl⟩ := List.mem_replicate.mp hy; simp [ha1]]; rfl
      set SoddR := rest.toFinset.filter fun e ↦ e % 2 = 1 - t ∧ rest.count e % 2 = 1
      set SevenR := rest.toFinset.filter fun e ↦ e % 2 = 1 - t ∧ rest.count e % 2 = 0
      have hfin_same (r : ℕ) (hno : ¬ (a % 2 = 1 - t ∧ m % 2 = r)) :
          (l.toFinset.filter fun e ↦ e % 2 = 1 - t ∧ l.count e % 2 = r) =
            rest.toFinset.filter fun e ↦ e % 2 = 1 - t ∧ rest.count e % 2 = r := by
        ext x; rw [Finset.mem_filter, Finset.mem_filter, htoFinset, Finset.mem_insert]
        refine ⟨fun ⟨hx, h1, h2⟩ ↦ hx.elim
            (fun h ↦ by subst h; rw [← hcnta] at h2; exact (hno ⟨h1, h2⟩).elim)
            (fun h ↦ ⟨h, h1, by rwa [hcnt_rest x (List.mem_toFinset.mp h)]⟩),
          fun ⟨hx, h1, h2⟩ ↦ ⟨Or.inr hx, h1, by rwa [← hcnt_rest x (List.mem_toFinset.mp hx)]⟩⟩
      have hfin_ins (r : ℕ) (hyes : a % 2 = 1 - t ∧ m % 2 = r) :
          (l.toFinset.filter fun e ↦ e % 2 = 1 - t ∧ l.count e % 2 = r) =
            insert a (rest.toFinset.filter fun e ↦ e % 2 = 1 - t ∧ rest.count e % 2 = r) := by
        ext x; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter, htoFinset,
          Finset.mem_insert]
        exact ⟨fun ⟨hx, h1, h2⟩ ↦ hx.elim Or.inl
            (fun h ↦ Or.inr ⟨h, h1, by rwa [hcnt_rest x (List.mem_toFinset.mp h)]⟩),
          fun h ↦ h.elim
            (fun h1 ↦ by subst h1; exact ⟨Or.inl rfl, hyes.1, by rw [← hcnta]; exact hyes.2⟩)
            (fun ⟨hx, h1, h2⟩ ↦ ⟨Or.inr hx, h1, by rwa [← hcnt_rest x (List.mem_toFinset.mp hx)]⟩)⟩
      dsimp only
      rw [heq, length_lusztigResidualList_replicate_append p m a rest (fun x hx ↦ (hlt x hx).ne),
        ite_eq_right hm.ne', ← heq]
      by_cases hat : a % 2 = t
      · have hm_ev : m % 2 = 0 := hcnta ▸ hmult a (heq ▸ by simp [hm.ne']) hat
        have hp_eq : p % 2 = t := by
          have h1 := halign a (heq ▸ by simp [hm.ne']) hat
          have h0 : (l.filter fun y ↦ decide (a < y ∧ y % 2 = 1 - t)) = [] :=
            List.filter_eq_nil_iff.mpr fun y hy ↦ by
              rcases List.mem_append.mp (heq ▸ hy) with hy | hy
              · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hy; simp
              · have := hlt y hy; simp; omega
          rw [h0] at h1; by_contra hne; rw [ite_eq_right hne] at h1; simp at h1
        have halign_rest : ∀ x ∈ rest, x % 2 = t →
            (rest.filter fun y ↦ decide (x < y ∧ y % 2 = 1 - t)).length % 2 =
              if p % 2 = t then 0 else 1 := fun x hx hxt ↦ by
          have h1 := halign x (heq ▸ List.mem_append_right _ hx) hxt
          have h2 := hfilt_eq x hx; rw [ite_eq_right (by omega : a % 2 ≠ 1 - t), zero_add] at h2
          rwa [← h2]
        rw [ite_eq_right (by omega : m % 2 ≠ 1), ite_eq_left (hat.trans hp_eq.symm),
          ih rest.length hlen_rest rest rfl p hrsort hmult_rest halign_rest,
          hfin_same 1 (by omega), hfin_same 0 (by omega)]
      · have ha1 : a % 2 = 1 - t := by omega
        by_cases hm_ev : m % 2 = 0
        · have halign_rest : ∀ x ∈ rest, x % 2 = t →
              (rest.filter fun y ↦ decide (x < y ∧ y % 2 = 1 - t)).length % 2 =
                if p % 2 = t then 0 else 1 := fun x hx hxt ↦ by
            have h1 := halign x (heq ▸ List.mem_append_right _ hx) hxt
            have h2 := hfilt_eq x hx; rw [ite_eq_left ha1] at h2; rw [h2] at h1; omega
          have hih := ih rest.length hlen_rest rest rfl p hrsort hmult_rest halign_rest
          have habove : SoddR.filter (a < ·) = ∅ := Finset.filter_eq_empty_iff.mpr fun y hy ↦ by
            have := hlt y (List.mem_toFinset.mp (Finset.mem_filter.mp hy).1); omega
          dsimp only at hih
          rw [hfin_same 1 (by omega), hfin_ins 0 ⟨ha1, hm_ev⟩, Finset.filter_insert,
            ite_eq_right (by omega : m % 2 ≠ 1)]
          by_cases hpt : p % 2 = t
          · rw [ite_eq_right (by omega : a % 2 ≠ p % 2), hih, habove, Finset.card_empty,
              ite_eq_left hpt, ite_eq_left rfl,
              Finset.card_insert_of_notMem
                (fun h ↦ ha_notin (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1)]
            omega
          · rw [ite_eq_left (by omega : a % 2 = p % 2), hih, habove, Finset.card_empty,
              ite_eq_right hpt, ite_eq_right (by omega)]
        · have hm1 : m % 2 = 1 := by omega
          have halign_rest : ∀ x ∈ rest, x % 2 = t →
              (rest.filter fun y ↦ decide (x < y ∧ y % 2 = 1 - t)).length % 2 =
                if (1 - p % 2) % 2 = t then 0 else 1 := fun x hx hxt ↦ by
            have h1 := halign x (heq ▸ List.mem_append_right _ hx) hxt
            have h2 := hfilt_eq x hx; rw [ite_eq_left ha1] at h2; rw [h2] at h1
            split_ifs at h1 ⊢ <;> omega
          have hih := ih rest.length hlen_rest rest rfl (1 - p % 2) hrsort hmult_rest halign_rest
          have ha_not_Sodd : a ∉ SoddR := fun h ↦ ha_notin (Finset.mem_filter.mp h).1
          have hfilt_congr : (SevenR.filter fun e ↦
              ((insert a SoddR).filter (e < ·)).card % 2 = if p % 2 = t then 0 else 1) =
            (SevenR.filter fun e ↦
              (SoddR.filter (e < ·)).card % 2 = if (1 - p % 2) % 2 = t then 0 else 1) := by
            refine Finset.filter_congr fun e he ↦ ?_
            rw [Finset.filter_insert,
              ite_eq_left (hlt e (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)),
              Finset.card_insert_of_notMem (fun h ↦ ha_not_Sodd (Finset.mem_filter.mp h).1)]
            split_ifs <;> omega
          dsimp only at hih
          rw [ite_eq_left hm1, hfin_ins 1 ⟨ha1, hm1⟩, hfin_same 0 (by omega),
            Finset.card_insert_of_notMem ha_not_Sodd, hfilt_congr, hih]
          dsimp only [SoddR, SevenR]
          omega

private lemma align_of_pairedParity (t : ℕ) (ht : t ≤ 1) :
    ∀ (xs : List ℕ), xs.SortedGE →
      (∀ z ∈ xs, z % 2 = t → xs.count z % 2 = 0) →
      (∀ j : ℕ, xs.getD (2 * j) 0 % 2 = xs.getD (2 * j + 1) 0 % 2) →
      ∀ z ∈ xs, z % 2 = t →
        (xs.filter fun y ↦ decide (z < y ∧ y % 2 = 1 - t)).length % 2 = 0 := by
  intro xs
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind len ih =>
    intro hxs hxt hxp z hz hzt
    match xs with
    | [] => simp at hz
    | [a] =>
      simp only [List.mem_singleton] at hz; subst hz
      have := hxt z (by simp) hzt; simp at this
    | a :: b :: rest =>
      have h0 : a % 2 = b % 2 := by simpa using hxp 0
      have hrsort : rest.SortedGE := hxs.pairwise.tail.tail.sortedGE
      have hpair_rest : ∀ j : ℕ, rest.getD (2 * j) 0 % 2 = rest.getD (2 * j + 1) 0 % 2 := fun j ↦ by
        simpa [show 2 * (j + 1) = 2 * j + 2 by omega,
          show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega] using hxp (j + 1)
      have hb_rest : ∀ y ∈ rest, y ≤ b :=
        fun y hy ↦ (List.pairwise_cons.mp hxs.pairwise.tail).1 y hy
      by_cases hat : a % 2 = t
      · have hab_eq : a = b := by
          have hab : b ≤ a := (List.pairwise_cons.mp hxs.pairwise).1 b (by simp)
          by_contra hne
          have hnot : a ∉ b :: rest := fun hm ↦ (List.mem_cons.mp hm).elim (fun h ↦ hne h)
            (fun h ↦ by have := hb_rest a h; omega)
          have := hxt a (by simp) hat
          rw [List.count_cons_self, List.count_eq_zero.mpr hnot] at this; omega
        subst hab_eq
        have hxt_rest : ∀ w ∈ rest, w % 2 = t → rest.count w % 2 = 0 := fun w hw hwt ↦ by
          have := hxt w (by simp [hw]) hwt
          by_cases hwa : w = a <;> simp [hwa, Ne.symm] at this ⊢ <;> omega
        rcases List.mem_cons.mp hz with rfl | hz
        · rw [List.filter_eq_nil_iff.mpr fun y hy ↦ by
            rcases List.mem_cons.mp hy with rfl | hy
            · simp
            · rcases List.mem_cons.mp hy with rfl | hy
              · simp
              · have := hb_rest y hy; simp; omega]; rfl
        · rcases List.mem_cons.mp hz with rfl | hz
          · rw [List.filter_eq_nil_iff.mpr fun y hy ↦ by
              rcases List.mem_cons.mp hy with rfl | hy
              · simp
              · rcases List.mem_cons.mp hy with rfl | hy
                · simp
                · have := hb_rest y hy; simp; omega]; rfl
          · have hna : decide (z < a ∧ a % 2 = 1 - t) = false := by simp; omega
            simp only [List.filter_cons, hna, Bool.false_eq_true, ↓reduceIte]
            exact ih rest.length (by simp [← hn]) rest rfl hrsort hxt_rest hpair_rest z hz hzt
      · have ha1 : a % 2 = 1 - t := by omega
        have hb1 : b % 2 = 1 - t := by omega
        have hxt_rest : ∀ w ∈ rest, w % 2 = t → rest.count w % 2 = 0 := fun w hw hwt ↦ by
          have := hxt w (by simp [hw]) hwt
          simp only [List.count_cons_of_ne (by omega : a ≠ w),
            List.count_cons_of_ne (by omega : b ≠ w)] at this; exact this
        rcases List.mem_cons.mp hz with rfl | hz
        · omega
        · rcases List.mem_cons.mp hz with rfl | hz
          · omega
          · have hzb : z < b := by have := hb_rest z hz; omega
            have hza : z < a := by have := (List.pairwise_cons.mp hxs.pairwise).1 b (by simp); omega
            simp only [List.filter_cons, hza, hzb, ha1, hb1, and_self, decide_true, ↓reduceIte,
              List.length_cons]
            have := ih rest.length (by simp [← hn]) rest rfl hrsort hxt_rest hpair_rest z hz hzt
            omega

private lemma sum_even_of_pairedParity :
    ∀ (rest : List ℕ), rest.length % 2 = 0 →
      (∀ j : ℕ, rest.getD (2 * j) 0 % 2 = rest.getD (2 * j + 1) 0 % 2) →
      rest.sum % 2 = 0 := by
  intro rest
  induction hn : rest.length using Nat.strong_induction_on generalizing rest with
  | ind len ih =>
    intro hlen hpair
    match rest with
    | [] => rfl
    | [_] => simp only [List.length_singleton] at hn; omega
    | a :: b :: t =>
      have h0 : a % 2 = b % 2 := by simpa using hpair 0
      have hrec := ih t.length (by simp [← hn]) t rfl
        (by simp only [List.length_cons] at hn; omega) fun j ↦ by
        simpa [show 2 * (j + 1) = 2 * j + 2 by omega,
          show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega] using hpair (j + 1)
      simp only [List.sum_cons]; omega

/-- **Closed-form interval formula for Lusztig's canonical quotient rank in type $C_n$**
(`def:nilp-lusztig-quotient`): for a special type-$C$ partition `μ`, the canonical quotient rank
equals `S_odd.card / 2` plus the count of `e ∈ S_even` with an even number of elements of
`S_odd` strictly above `e`. -/
theorem lusztigQuotientRankC_eq_interval_card {n : ℕ} (μ : (2 * n).Partition)
    (hμ : μ.IsSpecialTypeC) :
    μ.lusztigQuotientRankC =
      μ.evenPartsOddMult.card / 2 +
        (μ.evenPartsEvenMult.filter
          fun e ↦ Even (μ.evenPartsOddMult.filter (e < ·)).card).card := by
  obtain ⟨_, hodd, hpair⟩ := (isSpecialTypeC_iff_pairedParity μ).mp hμ
  set l := μ.parts.sort (· ≥ ·)
  have hsort : l.SortedGE := (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
  have hmem_l : ∀ x, x ∈ l ↔ x ∈ μ.parts := fun _ ↦ Multiset.mem_sort (· ≥ ·)
  have hcnt : ∀ k, l.count k = μ.parts.count k := fun k ↦ by
    rw [← Multiset.coe_count, Multiset.sort_eq]
  have hmult : ∀ x ∈ l, x % 2 = 1 → l.count x % 2 = 0 := fun x _ hx1 ↦ by
    rw [hcnt]; exact Nat.even_iff.mp (hodd x (Nat.odd_iff.mpr hx1))
  have halign := align_of_pairedParity 1 le_rfl l hsort hmult hpair
  set lp := padOddLength l with hlp_def
  have hpmult : ∀ x ∈ lp, x % 2 = 1 → lp.count x % 2 = 0 := fun x hx hx1 ↦ by
    rw [hlp_def, padOddLength_def] at hx ⊢
    split_ifs at hx ⊢
    · rw [List.count_append, List.count_singleton, beq_eq_false_iff_ne.mpr (by omega : 0 ≠ x)]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact hmult x ((List.mem_append.mp hx).resolve_right (by simp; omega)) hx1
    · exact hmult x hx hx1
  have hpalign : ∀ x ∈ lp, x % 2 = 1 →
      (lp.filter fun y ↦ decide (x < y ∧ y % 2 = 0)).length % 2 = 0 := fun x hx hx1 ↦ by
    rw [hlp_def, padOddLength_def] at hx ⊢
    split_ifs at hx ⊢
    · rw [List.filter_append, List.length_append]
      simp only [List.filter_cons, Nat.not_lt_zero, false_and, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.filter_nil, List.length_nil, add_zero]
      exact halign x ((List.mem_append.mp hx).resolve_right (by simp; omega)) hx1
    · exact halign x hx hx1
  have hform := length_lusztigResidualList_eq_card_formula 1 le_rfl lp 1
    (padOddLength_sortedGE hsort) hpmult (by simpa using hpalign)
  have hSodd_l : (l.toFinset.filter fun e ↦ e % 2 = 0 ∧ l.count e % 2 = 1) =
      μ.evenPartsOddMult := by
    ext e; simp [hmem_l, hcnt, Nat.even_iff, Nat.odd_iff]
  have hSeven_l : (l.toFinset.filter fun e ↦ e % 2 = 0 ∧ l.count e % 2 = 0) =
      μ.evenPartsEvenMult := by
    ext e; simp [hmem_l, hcnt, Nat.even_iff]
  have h0_notin : 0 ∉ l := fun h ↦ (μ.parts_pos ((hmem_l 0).mp h)).ne' rfl
  have h0_not_Sodd : 0 ∉ μ.evenPartsOddMult := fun h ↦
    (μ.parts_pos ((mem_evenPartsOddMult μ).mp h).1).ne' rfl
  have hlen_mod_l : l.length % 2 = μ.evenPartsOddMult.card % 2 := by
    rw [list_length_eq_sum_count l, Finset.sum_nat_mod]
    have : (∑ e ∈ l.toFinset, l.count e % 2) = μ.evenPartsOddMult.card := by
      rw [← hSodd_l, Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      by_cases he0 : e % 2 = 0
      · by_cases hc1 : l.count e % 2 = 1
        · simp [he0, hc1]
        · have hc0 : l.count e % 2 = 0 := by omega
          simp [he0, hc0]
      · simp [he0, hmult e (List.mem_toFinset.mp he) (by omega)]
    rw [this]
  rw [lusztigQuotientRankC_def, lusztigResidualC_def]
  change (lusztigResidualList 1 lp).length / 2 = _
  dsimp only at hform; rw [hform]
  simp only [Nat.sub_self, Nat.one_mod, ↓reduceIte]
  by_cases hlev : l.length % 2 = 0
  · have hlp : lp = l ++ [0] := by rw [hlp_def, padOddLength_def, ite_eq_left hlev]
    have hSodd_lp : (lp.toFinset.filter fun e ↦ e % 2 = 0 ∧ lp.count e % 2 = 1) =
        insert 0 μ.evenPartsOddMult := by
      rw [← hSodd_l, hlp]; ext e; by_cases he0 : e = 0
      · subst he0; simp [List.count_eq_zero.mpr h0_notin]
      · simp [he0, Ne.symm he0]
    have hSeven_lp : (lp.toFinset.filter fun e ↦ e % 2 = 0 ∧ lp.count e % 2 = 0) =
        μ.evenPartsEvenMult := by
      rw [← hSeven_l, hlp]; ext e; by_cases he0 : e = 0
      · subst he0; simp [List.count_eq_zero.mpr h0_notin, h0_notin]
      · simp [he0, Ne.symm he0]
    have hcongr : (μ.evenPartsEvenMult.filter fun e ↦
        ((insert 0 μ.evenPartsOddMult).filter (e < ·)).card % 2 = 0) =
      (μ.evenPartsEvenMult.filter fun e ↦ Even (μ.evenPartsOddMult.filter (e < ·)).card) :=
      Finset.filter_congr fun e he ↦ by
        have := μ.parts_pos ((mem_evenPartsEvenMult μ).mp he).1
        rw [Finset.filter_insert, ite_eq_right (by omega : ¬ e < 0), Nat.even_iff]
    rw [hSodd_lp, hSeven_lp, Finset.card_insert_of_notMem h0_not_Sodd, hcongr]; omega
  · have hlp : lp = l := by rw [hlp_def, padOddLength_def, ite_eq_right hlev]
    rw [hlp, hSodd_l, hSeven_l,
      Finset.filter_congr (p := fun e ↦ (μ.evenPartsOddMult.filter (e < ·)).card % 2 = 0)
        (q := fun e ↦ Even (μ.evenPartsOddMult.filter (e < ·)).card)
        (fun _ _ ↦ Nat.even_iff.symm)]
    omega

/-- **Closed-form interval formula for Lusztig's canonical quotient rank in type $B_n$**
(`def:nilp-lusztig-quotient`): for a special type-$B$ partition `ν`, the canonical quotient rank
equals `S_odd.card / 2` plus the count of `o ∈ S_even` with an odd number of elements of
`S_odd` strictly above `o`. -/
theorem lusztigQuotientRankB_eq_interval_card {n : ℕ} (ν : (2 * n + 1).Partition)
    (hν : ν.IsSpecialTypeB) :
    ν.lusztigQuotientRankB =
      ν.oddPartsOddMult.card / 2 +
        (ν.oddPartsEvenMult.filter
          fun o ↦ Odd (ν.oddPartsOddMult.filter (o < ·)).card).card := by
  obtain ⟨_, heven, hpair⟩ := (isSpecialTypeB_iff_pairedParity ν).mp hν
  set l := ν.parts.sort (· ≥ ·)
  have hsort : l.SortedGE := (Multiset.pairwise_sort ν.parts (· ≥ ·)).sortedGE
  have hmem_l : ∀ x, x ∈ l ↔ x ∈ ν.parts := fun _ ↦ Multiset.mem_sort (· ≥ ·)
  have hcnt : ∀ k, l.count k = ν.parts.count k := fun k ↦ by
    rw [← Multiset.coe_count, Multiset.sort_eq]
  have hmult : ∀ x ∈ l, x % 2 = 0 → l.count x % 2 = 0 := fun x _ hx0 ↦ by
    rw [hcnt]; exact Nat.even_iff.mp (heven x (Nat.even_iff.mpr hx0))
  have hodd_len : l.length % 2 = 1 := length_sort_parts_odd_of_isEvenPartEvenMult ν heven
  have halign : ∀ x ∈ l, x % 2 = 0 →
      (l.filter fun y ↦ decide (x < y ∧ y % 2 = 1)).length % 2 = 1 := by
    cases hl : l with
    | nil => rw [hl] at hodd_len; simp at hodd_len
    | cons a rest =>
      have hpair_rest : ∀ j : ℕ, rest.getD (2 * j) 0 % 2 = rest.getD (2 * j + 1) 0 % 2 := fun j ↦ by
        have hj := hpair (j + 1) (by omega)
        rw [hl] at hj
        simpa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
          show 2 * (j + 1) = 2 * j + 1 + 1 by omega] using hj
      have hrest_sum : rest.sum % 2 = 0 :=
        sum_even_of_pairedParity rest (by rw [hl] at hodd_len; simp at hodd_len; omega) hpair_rest
      have ha_odd : a % 2 = 1 := by
        have hsum : (a :: rest).sum = 2 * n + 1 := by
          rw [← hl, show l.sum = ν.parts.sum from by rw [← Multiset.sum_coe, Multiset.sort_eq],
            ν.parts_sum]
        simp only [List.sum_cons] at hsum; omega
      rw [hl] at hsort hmult
      have hrest_align := align_of_pairedParity 0 (Nat.zero_le 1) rest
        hsort.pairwise.tail.sortedGE (fun y hy hy0 ↦ by
          have := hmult y (List.mem_cons_of_mem a hy) hy0
          rwa [List.count_cons_of_ne (by omega : a ≠ y)] at this) hpair_rest
      intro x hx hx0
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have hxa : x < a := by have := (List.pairwise_cons.mp hsort.pairwise).1 x hx; omega
        simp only [List.filter_cons, hxa, ha_odd, and_self, decide_true, ↓reduceIte,
          List.length_cons]
        have h1 := hrest_align x hx hx0
        rw [show (1 : ℕ) - 0 = 1 from rfl] at h1
        omega
  have hform := length_lusztigResidualList_eq_card_formula 0 (Nat.zero_le 1) l 1 hsort hmult
    (by simpa using halign)
  have hSodd : (l.toFinset.filter fun e ↦ e % 2 = 1 ∧ l.count e % 2 = 1) = ν.oddPartsOddMult := by
    ext o; simp [hmem_l, hcnt, Nat.odd_iff]
  have hSeven : (l.toFinset.filter fun e ↦ e % 2 = 1 ∧ l.count e % 2 = 0) =
      ν.oddPartsEvenMult := by
    ext o; simp [hmem_l, hcnt, Nat.odd_iff, Nat.even_iff]
  rw [lusztigQuotientRankB_def, lusztigResidualB_def]
  change (lusztigResidualList 1 l).length / 2 = _
  dsimp only at hform; rw [hform]
  simp only [Nat.sub_zero, Nat.one_mod, one_ne_zero, ↓reduceIte, hSodd, hSeven]
  rw [Finset.filter_congr (p := fun o ↦ (ν.oddPartsOddMult.filter (o < ·)).card % 2 = 1)
    (q := fun o ↦ Odd (ν.oddPartsOddMult.filter (o < ·)).card) (fun _ _ ↦ Nat.odd_iff.symm)]
  omega

end Nat.Partition
