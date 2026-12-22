/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.Finiteness

/-!
# Extremal Subspace Families in Finite Projective Geometries

This module develops foundational constructions, exact subspace-family enumerations, sharpness
witnesses, and the $n = 2$ base case for extremal intersecting subspace families in finite
projective geometries $\mathrm{PG}(m, q)$:

All public declarations live in `namespace PaperLib.Combinatorics.SetFamily`:

1. **Definitions and basic API**:
   - `hiltonMilnerSubspaceFamily`: the Hilton–Milner intersecting family $\mathcal{H}(M, P, n)$ of
     $n$-dimensional subspaces $A \le V$ satisfying either ($P \le A$ and
     $\dim_F(A \sqcap M) \ge 2$) or $A \le M$, with definitional unfolding and membership
     characterization.
   - `ihringerBBSBound`: the piecewise Ihringer–Blokhuis–Brouwer–Szőnyi non-star intersecting bound
     in $\mathrm{PG}(2n - 1, q)$ on its domain $n \ge 3$ (returning $0$ for $n < 3$), with branch
     evaluation lemmas.
2. **Extremal families, exact counts, base case, and concrete witnesses**:
   - `hiltonMilnerSubspaceFamily_pairwise_not_disjoint`: over any division ring $F$, for
     $\dim_F P = 1$, $\dim_F M = n + 1$, and $n \ge 2$, any two members of
     $\mathcal{H}(M, P, n)$ are non-disjoint.
   - `not_exists_point_le_hiltonMilnerSubspaceFamily`: over any division ring $F$, for
     $\dim_F M = n + 1$, no $1$-dimensional subspace is contained in every member of
     $\mathcal{H}(M, P, n)$.
   - `natCard_hiltonMilnerSubspaceFamily`: over any finite division ring $F$ of order
     $q = \mathrm{Nat.card}\, F$, for $\dim_F V = 2n + 1$, $P \le M$, $\dim_F P = 1$,
     $\dim_F M = n + 1$, and $n \ge 2$, the Hilton–Milner family has exact cardinality
     $\binom{2n}{n - 1}_q - q^{n(n - 1)} \binom{n}{1}_q + q^n$.
   - `pointStar_pairwise_not_disjoint_and_natCard`: the point star of $n$-subspaces containing a
     fixed $1$-subspace $P$ in a $(2n + 1)$-dimensional space is pairwise non-disjoint and has exact
     cardinality $\binom{2n}{n - 1}_q$.
   - `hyperplaneStar_pairwise_not_disjoint_and_natCard` and `not_exists_point_le_hyperplaneStar`:
     the hyperplane star of $n$-subspaces inside a fixed $(2n - 1)$-dimensional subspace $H$ is
     pairwise non-disjoint, has exact cardinality $\binom{2n - 1}{n - 1}_q$, and for $n \ge 2$ has
     no common $1$-dimensional subspace.
   - `exists_common_point_or_hyperplane_of_finrank_two`: the $n = 2$ base case over any division
     ring $F$, showing that every pairwise non-disjoint family of $2$-subspaces of a $4$-dimensional
     space lies either in a point star or in a hyperplane star.
   - `exists_mem_and_notMem_hiltonMilnerSubspaceFamily_fin_five_zmod_two`: concrete positive and
     negative membership witnesses and exact cardinality $7$ on `Fin 5 → ZMod 2`.

## Main definitions

- `hiltonMilnerSubspaceFamily`
- `ihringerBBSBound`

## Main results

- `hiltonMilnerSubspaceFamily_def`
- `mem_hiltonMilnerSubspaceFamily_iff`
- `ihringerBBSBound_def`
- `ihringerBBSBound_of_lt_three`
- `ihringerBBSBound_three`
- `ihringerBBSBound_of_four_le`
- `hiltonMilnerSubspaceFamily_pairwise_not_disjoint`
- `not_exists_point_le_hiltonMilnerSubspaceFamily`
- `natCard_hiltonMilnerSubspaceFamily`
- `pointStar_pairwise_not_disjoint_and_natCard`
- `hyperplaneStar_pairwise_not_disjoint_and_natCard`
- `not_exists_point_le_hyperplaneStar`
- `exists_common_point_or_hyperplane_of_finrank_two`
- `exists_mem_and_notMem_hiltonMilnerSubspaceFamily_fin_five_zmod_two`

## References

- W. N. Hsieh, *Intersection theorems for systems of finite vector spaces*,
  Discrete Math. **12** (1975), no. 1, 1–16, doi:10.1016/0012-365x(75)90091-6.
- P. Frankl and R. M. Wilson, *The Erdős–Ko–Rado theorem for vector spaces*,
  J. Combin. Theory Ser. A **43** (1986), no. 2, 228–236, doi:10.1016/0097-3165(86)90063-4.
- J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, 2nd ed.,
  Oxford University Press (1998), doi:10.1093/oso/9780198502951.001.0001.
- A. Blokhuis, A. E. Brouwer, A. Chowdhury, P. Frankl, T. Mussche, B. Patkós, and T. Szőnyi,
  *A Hilton–Milner theorem for vector spaces*, Electron. J. Combin. **17** (2010), no. 1,
  Research Paper 71, doi:10.37236/343.
- A. Blokhuis, A. E. Brouwer, and T. Szőnyi, *On the chromatic number of $q$-Kneser graphs*,
  Des. Codes Cryptogr. **65** (2012), no. 3, 187–197, doi:10.1007/s10623-011-9513-1.
- C. Godsil and K. Meagher, *Erdős–Ko–Rado Theorems: Algebraic Approaches*,
  Cambridge University Press (2015), doi:10.1017/cbo9781316414958.
- F. Ihringer, *The chromatic number of the $q$-Kneser graph for large $q$*,
  Electron. J. Combin. **26** (2019), no. 1, Paper No. 1.15, doi:10.37236/7907.
* Philipp Heering, *Cocliques in the Kneser graph on $(n-1,n)$-flags of PG$(2n,q)$*,
  arXiv:2603.09769 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics.SetFamily

section SubspaceExtremalDefs

/-- The Hilton–Milner subspace family associated to subspaces $M, P \le V$ and dimension $n$:
all $n$-dimensional subspaces $A \le V$ such that either $P \le A$ and $\dim_F(A \sqcap M) \ge 2$,
or $A \le M$. -/
def hiltonMilnerSubspaceFamily {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] (M P : Submodule F V) (n : ℕ) : Set (Submodule F V) :=
  {A : Submodule F V | Module.finrank F A = n ∧ ((P ≤ A ∧ 2 ≤ Module.finrank F ↥(A ⊓ M)) ∨ A ≤ M)}

/-- Definitional unfolding of `PaperLib.Combinatorics.SetFamily.hiltonMilnerSubspaceFamily`. -/
theorem hiltonMilnerSubspaceFamily_def {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] (M P : Submodule F V) (n : ℕ) :
    hiltonMilnerSubspaceFamily M P n =
      {A : Submodule F V |
        Module.finrank F A = n ∧ ((P ≤ A ∧ 2 ≤ Module.finrank F ↥(A ⊓ M)) ∨ A ≤ M)} := by
  rfl

/-- Membership characterization of `PaperLib.Combinatorics.SetFamily.hiltonMilnerSubspaceFamily`. -/
theorem mem_hiltonMilnerSubspaceFamily_iff {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] {M P A : Submodule F V} {n : ℕ} :
    A ∈ hiltonMilnerSubspaceFamily M P n ↔
      Module.finrank F A = n ∧ ((P ≤ A ∧ 2 ≤ Module.finrank F ↥(A ⊓ M)) ∨ A ≤ M) := by
  rfl

/-- The Ihringer–Blokhuis–Brouwer–Szőnyi upper bound for non-star pairwise intersecting families
of $n$-dimensional subspaces in a $2n$-dimensional vector space over $\mathbb{F}_q$ on its natural
domain $n \ge 3$: $q^5 + 2q^4 + 3q^3 + 2q^2 + q + 1$ for $n = 3$,
$3 \binom{n}{1}_q \binom{2n - 2}{n - 2}_q$ for $n \ge 4$, and $0$ for $n < 3$ (reflecting that no
non-star pairwise intersecting family exists when $n = 2$). -/
def ihringerBBSBound (n q : ℕ) : ℕ :=
  if n < 3 then 0
  else if n = 3 then q ^ 5 + 2 * q ^ 4 + 3 * q ^ 3 + 2 * q ^ 2 + q + 1
  else 3 * qBinom q n 1 * qBinom q (2 * n - 2) (n - 2)

/-- Definitional unfolding of `PaperLib.Combinatorics.SetFamily.ihringerBBSBound`. -/
theorem ihringerBBSBound_def (n q : ℕ) :
    ihringerBBSBound n q =
      if n < 3 then 0
      else if n = 3 then q ^ 5 + 2 * q ^ 4 + 3 * q ^ 3 + 2 * q ^ 2 + q + 1
      else 3 * qBinom q n 1 * qBinom q (2 * n - 2) (n - 2) := by
  rfl

@[simp, grind =]
theorem ihringerBBSBound_of_lt_three {n : ℕ} (hn : n < 3) (q : ℕ) :
    ihringerBBSBound n q = 0 := by
  simp [ihringerBBSBound_def, hn]

@[simp, grind =]
theorem ihringerBBSBound_three (q : ℕ) :
    ihringerBBSBound 3 q = q ^ 5 + 2 * q ^ 4 + 3 * q ^ 3 + 2 * q ^ 2 + q + 1 := by
  rfl

@[simp, grind =]
theorem ihringerBBSBound_of_four_le {n : ℕ} (hn : 4 ≤ n) (q : ℕ) :
    ihringerBBSBound n q = 3 * qBinom q n 1 * qBinom q (2 * n - 2) (n - 2) := by
  have h1 : ¬ n < 3 := by omega
  have h2 : n ≠ 3 := by omega
  simp [ihringerBBSBound_def, h1, h2]

end SubspaceExtremalDefs

section SubspaceFamilies

open Submodule

private lemma not_disjoint_of_finrank_inf_pos {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {A B : Submodule F V} (h : 0 < Module.finrank F ↥(A ⊓ B)) :
    ¬ Disjoint A B := by
  intro hdisj
  rw [disjoint_iff.mp hdisj, finrank_bot] at h
  exact lt_irrefl 0 h

private lemma not_disjoint_of_le_of_finrank_add_gt {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {M U₁ U₂ : Submodule F V} [FiniteDimensional F M]
    (h₁ : U₁ ≤ M) (h₂ : U₂ ≤ M)
    (hdim : Module.finrank F M < Module.finrank F U₁ + Module.finrank F U₂) :
    ¬ Disjoint U₁ U₂ := by
  have : FiniteDimensional F U₁ := Submodule.finiteDimensional_of_le h₁
  have : FiniteDimensional F U₂ := Submodule.finiteDimensional_of_le h₂
  have hsup_le : Module.finrank F ↥(U₁ ⊔ U₂) ≤ Module.finrank F M :=
    Submodule.finrank_mono (sup_le h₁ h₂)
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
  exact not_disjoint_of_finrank_inf_pos (by omega)

/-- Over any division ring $F$, if $\dim_F P = 1$, $\dim_F M = n + 1$, and $n \ge 2$, then any two
subspaces in the Hilton–Milner family `hiltonMilnerSubspaceFamily M P n` have nontrivial
intersection. -/
theorem hiltonMilnerSubspaceFamily_pairwise_not_disjoint
    {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {M P : Submodule F V} {n : ℕ}
    (hP : Module.finrank F P = 1) (hM : Module.finrank F M = n + 1) (hn : 2 ≤ n)
    {A₁ A₂ : Submodule F V}
    (hA₁ : A₁ ∈ hiltonMilnerSubspaceFamily M P n)
    (hA₂ : A₂ ∈ hiltonMilnerSubspaceFamily M P n) :
    ¬ Disjoint A₁ A₂ := by
  have : FiniteDimensional F M := Module.finite_of_finrank_pos (by omega)
  rcases hA₁ with ⟨hdim₁, ⟨hPA₁, hinf₁⟩ | hA₁M⟩ <;>
    rcases hA₂ with ⟨hdim₂, ⟨hPA₂, hinf₂⟩ | hA₂M⟩
  · intro hdisj
    have hPbot : P = ⊥ := le_bot_iff.mp (disjoint_iff.mp hdisj ▸ le_inf hPA₁ hPA₂)
    rw [hPbot, finrank_bot] at hP
    omega
  · intro hdisj
    have hnd : ¬ Disjoint (A₁ ⊓ M) A₂ :=
      not_disjoint_of_le_of_finrank_add_gt inf_le_right hA₂M (by omega)
    exact hnd (hdisj.mono_left inf_le_left)
  · intro hdisj
    have hnd : ¬ Disjoint A₁ (A₂ ⊓ M) :=
      not_disjoint_of_le_of_finrank_add_gt hA₁M inf_le_right (by omega)
    exact hnd (hdisj.mono_right inf_le_left)
  · exact not_disjoint_of_le_of_finrank_add_gt hA₁M hA₂M (by omega)

/-- Over any division ring $F$, if $\dim_F M = n + 1$, then no $1$-dimensional subspace $P'$ is
contained in every member of `hiltonMilnerSubspaceFamily M P n`. -/
theorem not_exists_point_le_hiltonMilnerSubspaceFamily
    {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {M P : Submodule F V} {n : ℕ} (hM : Module.finrank F M = n + 1) :
    ¬ ∃ P' : Submodule F V,
      Module.finrank F P' = 1 ∧ ∀ A ∈ hiltonMilnerSubspaceFamily M P n, P' ≤ A := by
  have : FiniteDimensional F M := Module.finite_of_finrank_pos (by omega)
  rintro ⟨P', hP', hall⟩
  by_cases hP'M : P' ≤ M
  · let Q : Submodule F M := P'.comap M.subtype
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl Q
    let A : Submodule F V := C.map M.subtype
    have hAM : A ≤ M := map_subtype_le M C
    have hdimQ : Module.finrank F Q = 1 := by
      rw [← hP']
      exact (comapSubtypeEquivOfLe hP'M).finrank_eq
    have hdimC : Module.finrank F C = n := by
      have hadd := Submodule.finrank_add_eq_of_isCompl hC
      omega
    have hdimA : Module.finrank F A = n := by
      rw [← hdimC]
      exact (equivMapOfInjective M.subtype M.injective_subtype C).symm.finrank_eq
    have hP'A : P' ≤ A := hall A ⟨hdimA, Or.inr hAM⟩
    have hQC : Q ≤ C := by
      intro x hx
      have hxA : (x : V) ∈ A := hP'A hx
      rcases mem_map.mp hxA with ⟨y, hyC, hyx⟩
      exact Subtype.ext hyx ▸ hyC
    have hQbot : Q = ⊥ := le_bot_iff.mp (hC.inf_eq_bot ▸ le_inf le_rfl hQC)
    rw [hQbot, finrank_bot] at hdimQ
    omega
  · obtain ⟨W, -, hdimW⟩ :=
      Submodule.exists_le_and_finrank_eq (⊤ : Submodule F M) (h := n) (by simp [hM])
    let A : Submodule F V := W.map M.subtype
    have hAM : A ≤ M := map_subtype_le M W
    have hdimA : Module.finrank F A = n := by
      rw [← hdimW]
      exact (equivMapOfInjective M.subtype M.injective_subtype W).symm.finrank_eq
    exact hP'M ((hall A ⟨hdimA, Or.inr hAM⟩).trans hAM)

/-- Over any finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$ and any
$(2n + 1)$-dimensional left vector space $V$, if $P \le M \le V$ satisfy $\dim_F P = 1$,
$\dim_F M = n + 1$, and $n \ge 2$, then the Hilton–Milner subspace family
`hiltonMilnerSubspaceFamily M P n` has exact cardinality
$\binom{2n}{n - 1}_q - q^{n(n - 1)} \binom{n}{1}_q + q^n$. -/
theorem natCard_hiltonMilnerSubspaceFamily
    {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {M P : Submodule F V} {n : ℕ}
    (hV : Module.finrank F V = 2 * n + 1) (hPM : P ≤ M)
    (hP : Module.finrank F P = 1) (hM : Module.finrank F M = n + 1) (hn : 2 ≤ n) :
    Nat.card (hiltonMilnerSubspaceFamily M P n) =
      qBinom (Nat.card F) (2 * n) (n - 1) -
        Nat.card F ^ (n * (n - 1)) * qBinom (Nat.card F) n 1 +
        Nat.card F ^ n := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  set q : ℕ := Fintype.card F
  let S : Finset (Submodule F V) :=
    Finset.univ.filter (fun A : Submodule F V ↦ A ∈ hiltonMilnerSubspaceFamily M P n)
  let S₁ : Finset (Submodule F V) :=
    Finset.univ.filter
      (fun A : Submodule F V ↦ Module.finrank F A = n ∧ P ≤ A ∧ 2 ≤ Module.finrank F ↥(A ⊓ M))
  let S₂ : Finset (Submodule F V) :=
    Finset.univ.filter (fun A : Submodule F V ↦ Module.finrank F A = n ∧ A ≤ M ∧ ¬ P ≤ A)
  have hS_union : S = S₁ ∪ S₂ := by
    ext A
    simp only [S, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_hiltonMilnerSubspaceFamily_iff]
    constructor
    · rintro ⟨hdim, ⟨hPA, hinf⟩ | hAM⟩
      · exact Or.inl ⟨hdim, hPA, hinf⟩
      · by_cases hPA : P ≤ A
        · refine Or.inl ⟨hdim, hPA, ?_⟩
          rw [inf_eq_left.mpr hAM, hdim]
          exact hn
        · exact Or.inr ⟨hdim, hAM, hPA⟩
    · rintro (⟨hdim, hPA, hinf⟩ | ⟨hdim, hAM, _⟩)
      · exact ⟨hdim, Or.inl ⟨hPA, hinf⟩⟩
      · exact ⟨hdim, Or.inr hAM⟩
  have hS_disj : Disjoint S₁ S₂ := by
    refine Finset.disjoint_left.mpr fun A hA₁ hA₂ ↦ ?_
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hA₁ hA₂
    exact hA₂.2.2 hA₁.2.1
  let T₁ : Finset (Submodule F V) :=
    Finset.univ.filter (fun A : Submodule F V ↦ Module.finrank F A = n ∧ P ≤ A)
  let B₁ : Finset (Submodule F V) :=
    Finset.univ.filter (fun A : Submodule F V ↦ Module.finrank F A = n ∧ A ⊓ M = P)
  have hT₁_union : T₁ = S₁ ∪ B₁ := by
    ext A
    simp only [T₁, S₁, B₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hdim, hPA⟩
      have hPinf : P ≤ A ⊓ M := le_inf hPA hPM
      have h1le : 1 ≤ Module.finrank F ↥(A ⊓ M) := hP ▸ Submodule.finrank_mono hPinf
      by_cases h2 : 2 ≤ Module.finrank F ↥(A ⊓ M)
      · exact Or.inl ⟨hdim, hPA, h2⟩
      · refine Or.inr ⟨hdim, (eq_of_le_of_finrank_eq hPinf ?_).symm⟩
        omega
    · rintro (⟨hdim, hPA, _⟩ | ⟨hdim, hinf⟩)
      · exact ⟨hdim, hPA⟩
      · exact ⟨hdim, hinf ▸ inf_le_left⟩
  have hS₁B₁_disj : Disjoint S₁ B₁ := by
    refine Finset.disjoint_left.mpr fun A hA₁ hB₁ ↦ ?_
    simp only [S₁, B₁, Finset.mem_filter, Finset.mem_univ, true_and] at hA₁ hB₁
    rw [hB₁.2, hP] at hA₁
    omega
  have hT₁_card : T₁.card = qBinom q (2 * n) (n - 1) := by
    have heq : T₁ = Finset.univ.filter
        (fun A : Submodule F V ↦
          P ≤ A ∧ A ≤ (⊤ : Submodule F V) ∧ Module.finrank F A = Module.finrank F P + (n - 1)) := by
      ext A
      simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and, le_top, hP]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by omega⟩, fun ⟨h2, h1⟩ ↦ ⟨by omega, h2⟩⟩
    rw [heq, card_le_and_le_and_finrank_eq (u := P) (a := ⊤) le_top (n - 1), finrank_top, hV, hP]
    simp only [Nat.add_sub_cancel]
    rfl
  have hB₁_card : B₁.card = q ^ (n * (n - 1)) * qBinom q n 1 := by
    have heq : B₁ = Finset.univ.filter
        (fun A : Submodule F V ↦
          Module.finrank F A = Module.finrank F P + (n - 1) ∧ A ⊓ M = P) := by
      ext A
      simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and, hP]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
    rw [heq, card_finrank_eq_add_and_inf_eq M P hPM (n - 1), hV, hM, hP]
    have hsub1 : 2 * n + 1 - (n + 1) = n := by omega
    have hsub2 : n + 1 - 1 = n := by omega
    rw [hsub1, hsub2, mul_comm, ← qBinom_symm q (by omega : 1 ≤ n)]
  have hS₁_card : S₁.card = qBinom q (2 * n) (n - 1) - q ^ (n * (n - 1)) * qBinom q n 1 := by
    have hadd : T₁.card = S₁.card + B₁.card := by
      rw [hT₁_union, Finset.card_union_of_disjoint hS₁B₁_disj]
    rw [hT₁_card, hB₁_card] at hadd
    omega
  let T₂ : Finset (Submodule F V) :=
    Finset.univ.filter (fun A : Submodule F V ↦ A ≤ M ∧ Module.finrank F A = n)
  let B₂ : Finset (Submodule F V) :=
    Finset.univ.filter
      (fun A : Submodule F V ↦ P ≤ A ∧ A ≤ M ∧ Module.finrank F A = Module.finrank F P + (n - 1))
  have hT₂_union : T₂ = S₂ ∪ B₂ := by
    ext A
    simp only [T₂, S₂, B₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hP]
    constructor
    · rintro ⟨hAM, hdim⟩
      by_cases hPA : P ≤ A
      · exact Or.inr ⟨hPA, hAM, by omega⟩
      · exact Or.inl ⟨hdim, hAM, hPA⟩
    · rintro (⟨hdim, hAM, _⟩ | ⟨_, hAM, hdim⟩)
      · exact ⟨hAM, hdim⟩
      · exact ⟨hAM, by omega⟩
  have hS₂B₂_disj : Disjoint S₂ B₂ := by
    refine Finset.disjoint_left.mpr fun A hA₂ hB₂ ↦ ?_
    simp only [S₂, B₂, Finset.mem_filter, Finset.mem_univ, true_and] at hA₂ hB₂
    exact hA₂.2.2 hB₂.1
  have hT₂_card : T₂.card = qBinom q (n + 1) 1 := by
    rw [card_le_and_finrank_eq M n, hM, ← qBinom_symm q (by omega : 1 ≤ n + 1)]
    simp only [Nat.add_sub_cancel]
    rfl
  have hB₂_card : B₂.card = qBinom q n 1 := by
    rw [card_le_and_le_and_finrank_eq hPM (n - 1), hM, hP, Nat.add_sub_cancel,
      ← qBinom_symm q (by omega : 1 ≤ n)]
  have hS₂_card : S₂.card = q ^ n := by
    have hadd : T₂.card = S₂.card + B₂.card := by
      rw [hT₂_union, Finset.card_union_of_disjoint hS₂B₂_disj]
    have hstep : qBinom q (n + 1) 1 = q ^ n + qBinom q n 1 := by
      simpa [Nat.sub_zero] using qBinom_succ_succ_dual q n 0
    rw [hT₂_card, hB₂_card, hstep] at hadd
    omega
  change S.card = _
  rw [hS_union, Finset.card_union_of_disjoint hS_disj, hS₁_card, hS₂_card]

/-- Over any finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$, in a
$(2n + 1)$-dimensional left vector space $V$ with $n \ge 1$ and $\dim_F P = 1$, the point-star
family of $n$-dimensional subspaces containing $P$ is pairwise non-disjoint and has exact
cardinality $\binom{2n}{n - 1}_q$. -/
theorem pointStar_pairwise_not_disjoint_and_natCard
    {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {P : Submodule F V} {n : ℕ}
    (hV : Module.finrank F V = 2 * n + 1) (hP : Module.finrank F P = 1) (hn : 1 ≤ n) :
    (∀ A₁ A₂ : Submodule F V,
      Module.finrank F A₁ = n → P ≤ A₁ → Module.finrank F A₂ = n → P ≤ A₂ →
        ¬ Disjoint A₁ A₂) ∧
      Nat.card {A : Submodule F V // Module.finrank F A = n ∧ P ≤ A} =
        qBinom (Nat.card F) (2 * n) (n - 1) := by
  refine ⟨fun A₁ A₂ _ hPA₁ _ hPA₂ hdisj ↦ ?_, ?_⟩
  · have hPbot : P = ⊥ := le_bot_iff.mp (disjoint_iff.mp hdisj ▸ le_inf hPA₁ hPA₂)
    rw [hPbot, finrank_bot] at hP
    omega
  · have heq :
        {A : Submodule F V // Module.finrank F A = n ∧ P ≤ A} ≃
          {A : Submodule F V //
            P ≤ A ∧ A ≤ (⊤ : Submodule F V) ∧ Module.finrank F A = Module.finrank F P + (n - 1)} :=
      Equiv.subtypeEquivRight fun A ↦ by
        simp only [le_top, true_and, hP]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by omega⟩, fun ⟨h2, h1⟩ ↦ ⟨by omega, h2⟩⟩
    rw [Nat.card_congr heq, natCard_le_and_le_and_finrank_eq (u := P) (a := ⊤) le_top (n - 1),
      finrank_top, hV, hP]
    simp only [Nat.add_sub_cancel]

/-- Over any finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$, for a
$(2n - 1)$-dimensional subspace $H \le W$ with $n \ge 1$, the hyperplane-star family of
$n$-dimensional subspaces contained in $H$ is pairwise non-disjoint and has exact cardinality
$\binom{2n - 1}{n - 1}_q$. -/
theorem hyperplaneStar_pairwise_not_disjoint_and_natCard
    {F W : Type*} [DivisionRing F] [Finite F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {H : Submodule F W} {n : ℕ}
    (hH : Module.finrank F H = 2 * n - 1) (hn : 1 ≤ n) :
    (∀ A₁ A₂ : Submodule F W,
      Module.finrank F A₁ = n → A₁ ≤ H → Module.finrank F A₂ = n → A₂ ≤ H →
        ¬ Disjoint A₁ A₂) ∧
      Nat.card {A : Submodule F W // Module.finrank F A = n ∧ A ≤ H} =
        qBinom (Nat.card F) (2 * n - 1) (n - 1) := by
  refine ⟨fun A₁ A₂ h₁ hA₁H h₂ hA₂H ↦
    not_disjoint_of_le_of_finrank_add_gt hA₁H hA₂H (by omega), ?_⟩
  have heq :
      {A : Submodule F W // Module.finrank F A = n ∧ A ≤ H} ≃
        {A : Submodule F W // A ≤ H ∧ Module.finrank F A = n} :=
    Equiv.subtypeEquivRight fun _ ↦ and_comm
  rw [Nat.card_congr heq, natCard_le_and_finrank_eq H n, hH,
    ← qBinom_symm (Nat.card F) (by omega : n ≤ 2 * n - 1)]
  congr 1
  omega

/-- Sharpness witness for the hyperplane-star branch in $\mathrm{PG}(2n - 1, q)$: over any division
ring $F$, for $n \ge 2$ and a $(2n - 1)$-dimensional subspace $H \le W$, no $1$-dimensional
subspace $P$ is contained in every $n$-dimensional subspace of $H$. -/
theorem not_exists_point_le_hyperplaneStar
    {F W : Type*} [DivisionRing F] [AddCommGroup W] [Module F W]
    {H : Submodule F W} {n : ℕ} (hH : Module.finrank F H = 2 * n - 1) (hn : 2 ≤ n) :
    ¬ ∃ P : Submodule F W,
      Module.finrank F P = 1 ∧ ∀ A : Submodule F W, Module.finrank F A = n → A ≤ H → P ≤ A := by
  have : FiniteDimensional F H := Module.finite_of_finrank_pos (by omega)
  rintro ⟨P, hP, hall⟩
  by_cases hPH : P ≤ H
  · let Q : Submodule F H := P.comap H.subtype
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl Q
    have hdimQ : Module.finrank F Q = 1 := by
      rw [← hP]
      exact (comapSubtypeEquivOfLe hPH).finrank_eq
    have hdimC : Module.finrank F C = 2 * n - 2 := by
      have hadd := Submodule.finrank_add_eq_of_isCompl hC
      omega
    obtain ⟨U, hUC, hdimU⟩ :=
      Submodule.exists_le_and_finrank_eq C (h := n) (by omega)
    let A : Submodule F W := U.map H.subtype
    have hAH : A ≤ H := map_subtype_le H U
    have hdimA : Module.finrank F A = n := by
      rw [← hdimU]
      exact (equivMapOfInjective H.subtype H.injective_subtype U).symm.finrank_eq
    have hPA : P ≤ A := hall A hdimA hAH
    have hQU : Q ≤ U := by
      intro x hx
      rcases mem_map.mp (hPA hx) with ⟨y, hyU, hyx⟩
      exact Subtype.ext hyx ▸ hyU
    have hQbot : Q = ⊥ := le_bot_iff.mp (hC.inf_eq_bot ▸ le_inf le_rfl (hQU.trans hUC))
    rw [hQbot, finrank_bot] at hdimQ
    omega
  · obtain ⟨U, -, hdimU⟩ :=
      Submodule.exists_le_and_finrank_eq (⊤ : Submodule F H) (h := n) (by simp [hH]; omega)
    let A : Submodule F W := U.map H.subtype
    have hAH : A ≤ H := map_subtype_le H U
    have hdimA : Module.finrank F A = n := by
      rw [← hdimU]
      exact (equivMapOfInjective H.subtype H.injective_subtype U).symm.finrank_eq
    exact hPH ((hall A hdimA hAH).trans hAH)

/-- Base case $n = 2$ of intersecting subspace classification in $\mathrm{PG}(3, F)$: over any
division ring $F$, every pairwise non-disjoint family of $2$-dimensional subspaces of a
$4$-dimensional left vector space $W$ either contains a common $1$-dimensional subspace or lies
inside a common $3$-dimensional subspace. -/
theorem exists_common_point_or_hyperplane_of_finrank_two
    {F W : Type*} [DivisionRing F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (hW : Module.finrank F W = 4) {𝒞 : Set (Submodule F W)}
    (hdim : ∀ A ∈ 𝒞, Module.finrank F A = 2)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂) :
    (∃ P : Submodule F W, Module.finrank F P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A) ∨
      (∃ H : Submodule F W, Module.finrank F H = 3 ∧ ∀ A ∈ 𝒞, A ≤ H) := by
  by_cases hsub : 𝒞.Subsingleton
  · left
    rcases hsub.eq_empty_or_singleton with rfl | ⟨A₀, rfl⟩
    · obtain ⟨P, -, hP⟩ :=
        Submodule.exists_le_and_finrank_eq (⊤ : Submodule F W) (h := 1) (by simp [hW])
      exact ⟨P, hP, fun _ h ↦ False.elim h⟩
    · obtain ⟨P, hPA₀, hP⟩ :=
        Submodule.exists_le_and_finrank_eq A₀ (h := 1) (by rw [hdim A₀ rfl]; omega)
      exact ⟨P, hP, fun A hA ↦ hA ▸ hPA₀⟩
  · rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨A₁, hA₁, A₂, hA₂, hne⟩ := hsub
    have hP_pos : 0 < Module.finrank F ↥(A₁ ⊓ A₂) := by
      by_contra h0
      have hPbot : A₁ ⊓ A₂ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      exact hinter A₁ hA₁ A₂ hA₂ (disjoint_iff.mpr hPbot)
    have hP_lt : Module.finrank F ↥(A₁ ⊓ A₂) < 2 := by
      by_contra hge
      have h1 : A₁ ⊓ A₂ = A₁ := eq_of_le_of_finrank_eq inf_le_left (by
        have := finrank_mono (inf_le_left : A₁ ⊓ A₂ ≤ A₁); have := hdim A₁ hA₁; omega)
      have h2 : A₁ ⊓ A₂ = A₂ := eq_of_le_of_finrank_eq inf_le_right (by
        have := finrank_mono (inf_le_right : A₁ ⊓ A₂ ≤ A₂); have := hdim A₂ hA₂; omega)
      exact hne (h1.symm.trans h2)
    have hP_dim : Module.finrank F ↥(A₁ ⊓ A₂) = 1 := by omega
    have hH_dim : Module.finrank F ↥(A₁ ⊔ A₂) = 3 := by
      have hgrass := finrank_sup_add_finrank_inf_eq A₁ A₂
      have := hdim A₁ hA₁
      have := hdim A₂ hA₂
      omega
    by_cases hallP : ∀ A ∈ 𝒞, A₁ ⊓ A₂ ≤ A
    · exact Or.inl ⟨A₁ ⊓ A₂, hP_dim, hallP⟩
    · right
      push Not at hallP
      obtain ⟨B, hB, hPB⟩ := hallP
      have hspan_le_of_mem : ∀ {U : Submodule F W} {v : W}, v ∈ U → F ∙ v ≤ U := fun hv ↦
        span_le.mpr (Set.singleton_subset_iff.mpr hv)
      have hleH_of_not_le : ∀ A ∈ 𝒞, ¬ A₁ ⊓ A₂ ≤ A → A ≤ A₁ ⊔ A₂ := fun A hA hPA ↦ by
        have h1ne : A ⊓ A₁ ≠ ⊥ := fun h ↦ hinter A hA A₁ hA₁ (disjoint_iff.mpr h)
        have h2ne : A ⊓ A₂ ≠ ⊥ := fun h ↦ hinter A hA A₂ hA₂ (disjoint_iff.mpr h)
        obtain ⟨v₁, hv₁, hv₁0⟩ := exists_mem_ne_zero_of_ne_bot h1ne
        obtain ⟨v₂, hv₂, hv₂0⟩ := exists_mem_ne_zero_of_ne_bot h2ne
        have hv₁_not : v₁ ∉ F ∙ v₂ := by
          intro hmem
          rw [mem_span_singleton] at hmem
          obtain ⟨c, hc⟩ := hmem
          have hv₁A₂ : v₁ ∈ A₂ := hc ▸ smul_mem A₂ c hv₂.2
          have hspanP : F ∙ v₁ = A₁ ⊓ A₂ := eq_of_le_of_finrank_eq
            (hspan_le_of_mem ⟨hv₁.2, hv₁A₂⟩)
            (by rw [finrank_span_singleton hv₁0, hP_dim])
          exact hPA (hspanP ▸ hspan_le_of_mem hv₁.1)
        have hspan_le : (F ∙ v₂) ⊔ (F ∙ v₁) ≤ A :=
          sup_le (hspan_le_of_mem hv₂.1) (hspan_le_of_mem hv₁.1)
        have hspan_eq : (F ∙ v₂) ⊔ (F ∙ v₁) = A := eq_of_le_of_finrank_eq hspan_le (by
          rw [finrank_sup_span_singleton hv₁_not, finrank_span_singleton hv₂0, hdim A hA])
        rw [← hspan_eq]
        exact sup_le (hspan_le_of_mem (mem_sup_right hv₂.2))
          (hspan_le_of_mem (mem_sup_left hv₁.2))
      have hBH : B ≤ A₁ ⊔ A₂ := hleH_of_not_le B hB hPB
      refine ⟨A₁ ⊔ A₂, hH_dim, fun A hA ↦ ?_⟩
      by_cases hPA : A₁ ⊓ A₂ ≤ A
      · have hABne : A ⊓ B ≠ ⊥ := fun h ↦ hinter A hA B hB (disjoint_iff.mpr h)
        obtain ⟨w, hw, hw0⟩ := exists_mem_ne_zero_of_ne_bot hABne
        have hwP : w ∉ A₁ ⊓ A₂ := fun hmem ↦ by
          have hspanP : F ∙ w = A₁ ⊓ A₂ := eq_of_le_of_finrank_eq
            (hspan_le_of_mem hmem)
            (by rw [finrank_span_singleton hw0, hP_dim])
          exact hPB (hspanP ▸ hspan_le_of_mem hw.2)
        have hspan_eq : (A₁ ⊓ A₂) ⊔ (F ∙ w) = A := eq_of_le_of_finrank_eq
          (sup_le hPA (hspan_le_of_mem hw.1))
          (by rw [finrank_sup_span_singleton hwP, hP_dim, hdim A hA])
        rw [← hspan_eq]
        exact sup_le (inf_le_left.trans le_sup_left)
          (hspan_le_of_mem (hBH hw.2))
      · exact hleH_of_not_le A hA hPA

section FinFiveZModTwoWitnesses

private abbrev V₂₅ := Fin 5 → ZMod 2

private def stdVec₂₅ (i : Fin 5) : V₂₅ := Pi.single i 1

private lemma stdVec₂₅_ne_zero (i : Fin 5) : stdVec₂₅ i ≠ 0 := by
  intro h
  simpa [stdVec₂₅] using congr_fun h i

private lemma notMem_span_stdVec₂₅ {i j : Fin 5} (hij : i ≠ j) :
    stdVec₂₅ i ∉ (ZMod 2 ∙ stdVec₂₅ j) := by
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  simpa [stdVec₂₅, Pi.single_eq_of_ne hij] using congr_fun hc i

private def coordLine₂₅ (i : Fin 5) : Submodule (ZMod 2) V₂₅ := ZMod 2 ∙ stdVec₂₅ i

private lemma finrank_coordLine₂₅ (i : Fin 5) : Module.finrank (ZMod 2) (coordLine₂₅ i) = 1 :=
  finrank_span_singleton (stdVec₂₅_ne_zero i)

private def coordPlane₂₅ (i j : Fin 5) : Submodule (ZMod 2) V₂₅ :=
  coordLine₂₅ i ⊔ coordLine₂₅ j

private lemma finrank_coordPlane₂₅ {i j : Fin 5} (hij : i ≠ j) :
    Module.finrank (ZMod 2) (coordPlane₂₅ i j) = 2 :=
  (Submodule.finrank_sup_span_singleton (notMem_span_stdVec₂₅ hij.symm)).trans
    (by rw [finrank_span_singleton (stdVec₂₅_ne_zero i)])

private lemma notMem_coordPlane₂₅ {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) :
    stdVec₂₅ i ∉ coordPlane₂₅ j k := by
  intro hmem
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hi := congr_fun huw i
  simp [stdVec₂₅, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik] at hi

private def coordThreeSpace₂₅ (i j k : Fin 5) : Submodule (ZMod 2) V₂₅ :=
  coordPlane₂₅ i j ⊔ coordLine₂₅ k

private lemma finrank_coordThreeSpace₂₅ {i j k : Fin 5}
    (hij : i ≠ j) (hik : k ≠ i) (hjk : k ≠ j) :
    Module.finrank (ZMod 2) (coordThreeSpace₂₅ i j k) = 3 :=
  (Submodule.finrank_sup_span_singleton (notMem_coordPlane₂₅ hik hjk)).trans
    (by rw [finrank_coordPlane₂₅ hij])

private lemma notMem_coordThreeSpace₂₅ {i j k l : Fin 5}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) :
    stdVec₂₅ i ∉ coordThreeSpace₂₅ j k l := by
  intro hmem
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩ := Submodule.mem_sup.mp hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hi := congr_fun (hu_eq ▸ huw) i
  simp [stdVec₂₅, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hil] at hi

/-- Concrete positive and negative membership witnesses and exact cardinality evaluation for
`PaperLib.Combinatorics.SetFamily.hiltonMilnerSubspaceFamily` on `Fin 5 → ZMod 2` at $n = 2$: for a
$1$-subspace $P$ inside a $3$-subspace $M$, $\mathcal{H}(M, P, 2)$ contains an explicit $2$-subspace
$A_1 \le M$, excludes an explicit $2$-subspace $A_2 \ge P$ meeting $M$ only in $P$, and has exact
cardinality $7$. -/
theorem exists_mem_and_notMem_hiltonMilnerSubspaceFamily_fin_five_zmod_two :
    ∃ (M P A₁ A₂ : Submodule (ZMod 2) (Fin 5 → ZMod 2)),
      P ≤ M ∧ Module.finrank (ZMod 2) P = 1 ∧ Module.finrank (ZMod 2) M = 3 ∧
      Module.finrank (ZMod 2) A₁ = 2 ∧ Module.finrank (ZMod 2) A₂ = 2 ∧
      A₁ ∈ hiltonMilnerSubspaceFamily M P 2 ∧
      A₂ ∉ hiltonMilnerSubspaceFamily M P 2 ∧
      Nat.card (hiltonMilnerSubspaceFamily M P 2) = 7 := by
  let P := coordLine₂₅ 0
  let M := coordThreeSpace₂₅ 0 1 2
  let A₁ := coordPlane₂₅ 1 2
  let A₂ := coordPlane₂₅ 0 3
  have hPM : P ≤ M := le_sup_left.trans le_sup_left
  have hP : Module.finrank (ZMod 2) P = 1 := finrank_coordLine₂₅ 0
  have hM : Module.finrank (ZMod 2) M = 3 :=
    finrank_coordThreeSpace₂₅ (by decide) (by decide) (by decide)
  have hA₁_le : A₁ ≤ M := sup_le (le_sup_right.trans le_sup_left) le_sup_right
  have hA₂_not : ¬ A₂ ≤ M := fun hle ↦
    notMem_coordThreeSpace₂₅ (by decide) (by decide) (by decide)
      (hle (mem_sup_right (mem_span_singleton_self (stdVec₂₅ 3))))
  have hA₂_notMem : A₂ ∉ hiltonMilnerSubspaceFamily M P 2 := by
    rintro ⟨hdim₂, ⟨-, hinf⟩ | hAM⟩
    · have hle : Module.finrank (ZMod 2) ↥(A₂ ⊓ M) ≤ Module.finrank (ZMod 2) A₂ :=
        Submodule.finrank_mono inf_le_left
      have heq : A₂ ⊓ M = A₂ := eq_of_le_of_finrank_eq inf_le_left (by omega)
      exact hA₂_not (heq ▸ inf_le_right)
    · exact hA₂_not hAM
  have hcard : Nat.card (hiltonMilnerSubspaceFamily M P 2) = 7 := by
    have h := natCard_hiltonMilnerSubspaceFamily (F := ZMod 2) (V := V₂₅) (M := M) (P := P)
      (n := 2) (Module.finrank_fin_fun (ZMod 2)) hPM hP hM (by decide)
    rw [Nat.card_zmod] at h
    have hq21 : qBinom 2 2 1 = 3 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, qBinom_succ_succ, qBinom_self, qBinom_zero_right]; rfl
    have hq31 : qBinom 2 3 1 = 7 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, qBinom_succ_succ, hq21, qBinom_zero_right]; rfl
    have hq41 : qBinom 2 4 1 = 15 := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, qBinom_succ_succ, hq31, qBinom_zero_right]; rfl
    simpa [hq41, hq21] using h
  refine ⟨M, P, A₁, A₂, hPM, hP, hM, finrank_coordPlane₂₅ (by decide),
    finrank_coordPlane₂₅ (by decide), ⟨finrank_coordPlane₂₅ (by decide), Or.inr hA₁_le⟩,
    hA₂_notMem, hcard⟩

end FinFiveZModTwoWitnesses

end SubspaceFamilies

end PaperLib.Combinatorics.SetFamily

end
