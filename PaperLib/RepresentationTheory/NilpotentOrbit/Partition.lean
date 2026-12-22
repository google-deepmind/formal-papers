/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorics of Nilpotent Orbits in Types $B_n$ and $C_n$

This module develops the partition combinatorics governing nilpotent orbits in the classical
Lie algebras $\mathfrak{so}_{2n+1}$ (type $B_n$), $\mathfrak{sp}_{2n}$ (type $C_n$), and
$\mathfrak{so}_{2n}$ (type $D_n$), built directly on `Nat.Partition`, `Nat.Partition.conjugate`,
and `Nat.Partition.Dominates`.

## Main declarations

- **Classical partition classes & parity criteria**:
  `Nat.Partition.IsEvenPartEvenMult` ($\mathcal{P}_1$), `Nat.Partition.IsOddPartEvenMult`
  ($\mathcal{P}_{-1}$), `Nat.Partition.IsSpecialTypeB` ($\mathcal{P}_1^{\mathrm{sp}}$),
  `Nat.Partition.IsSpecialTypeC` ($\mathcal{P}_{-1}^{\mathrm{sp}}$), and paired-parity
  characterizations `isSpecialTypeB_iff_pairedParity`, `isSpecialTypeC_iff_pairedParity`.
- **$B$-collapse and $C$-collapse**:
  `Nat.Partition.incFirstLt`, `Nat.Partition.collapseStepList`, `Nat.Partition.bCollapse`, and
  `Nat.Partition.cCollapse`, with dominance maximality (`dominates_bCollapse`,
  `bCollapse_dominates_of_isEvenPartEvenMult`, `dominates_cCollapse`,
  `cCollapse_dominates_of_isOddPartEvenMult`), idempotence (`bCollapse_bCollapse`,
  `cCollapse_cCollapse`), fixed-point characterizations (`bCollapse_eq_self_iff`,
  `cCollapse_eq_self_iff`), and uniqueness characterizations (`bCollapse_eq_iff`,
  `cCollapse_eq_iff`).

Springer duality (`SpringerDuality`), component groups and Lusztig's canonical quotient
(`SommersQuotient`), rigid-special partitions (`RigidSpecial`), Richardson partitions and
polarizations (`Richardson`, `RichardsonDuality`), Sommers–Hesselink subgroups
(`SommersHesselink`), degree seesaw and nilpotent orbit dimensions (`DegreeSeesaw`), Levi
induction (`LeviInduction`, `LeviSeesaw`), and Richardson footprints (`Footprint`) are developed
in the companion submodules of `PaperLib.RepresentationTheory.NilpotentOrbit`.
-/

public section

namespace Nat.Partition

/-! ### Helper lemmas on sorted parts and multiplicities -/

private lemma sorted_parts_mem_iff {n : ℕ} (μ : n.Partition) (x : ℕ) :
    x ∈ μ.parts.sort (· ≥ ·) ↔ x ∈ μ.parts :=
  Multiset.mem_sort (· ≥ ·)

private lemma sorted_parts_pos {n : ℕ} (μ : n.Partition) {x : ℕ}
    (hx : x ∈ μ.parts.sort (· ≥ ·)) : 0 < x :=
  μ.parts_pos ((sorted_parts_mem_iff μ x).mp hx)

private lemma count_sort_parts {n : ℕ} (μ : n.Partition) (k : ℕ) :
    (μ.parts.sort (· ≥ ·)).count k = μ.parts.count k := by
  rw [← Multiset.coe_count, Multiset.sort_eq]

private lemma sorted_parts_sortedGE {n : ℕ} (μ : n.Partition) :
    (μ.parts.sort (· ≥ ·)).SortedGE :=
  (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE

private lemma getD_sort_parts_antitone {n : ℕ} (μ : n.Partition) :
    Antitone (fun i : ℕ ↦ (μ.parts.sort (· ≥ ·)).getD i 0) := by
  intro i j hij
  dsimp only
  rw [← YoungDiagram.rowLen_ofPartition, ← YoungDiagram.rowLen_ofPartition]
  exact (YoungDiagram.ofPartition μ).rowLen_anti i j hij

private lemma sort_ofSums_of_sortedGE {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsort : l.SortedGE) (hsum : l.sum = n) :
    (Nat.Partition.ofSums n (l : Multiset ℕ) (by simpa using hsum)).parts.sort (· ≥ ·) = l := by
  have hfilt : (l : Multiset ℕ).filter (· ≠ 0) = (l : Multiset ℕ) :=
    Multiset.filter_eq_self.mpr fun x hx ↦ (hpos x hx).ne'
  have hparts : (Nat.Partition.ofSums n (l : Multiset ℕ) (by simpa using hsum)).parts = l := by
    simp [Nat.Partition.ofSums, hfilt]
  rw [hparts]
  exact ((Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) (· ≥ ·))).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) (Multiset.pairwise_sort (l : Multiset ℕ) (· ≥ ·))
    hsort.pairwise)

/-- Construct a partition of `n` from a list of nonnegative integers summing to `n`, filtering
out zeros. -/
@[expose] def ofList {n : ℕ} (l : List ℕ) (hsum : l.sum = n) : n.Partition :=
  Nat.Partition.ofSums n (l : Multiset ℕ) (by simpa using hsum)

theorem ofList_parts {n : ℕ} (l : List ℕ) (hsum : l.sum = n) :
    (ofList l hsum).parts = ((l.filter (· ≠ 0) : List ℕ) : Multiset ℕ) := by
  simp [ofList, Nat.Partition.ofSums]

theorem ofList_parts_of_pos {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsum : l.sum = n) : (ofList l hsum).parts = (l : Multiset ℕ) := by
  rw [ofList_parts]
  congr 1
  exact List.filter_eq_self.mpr fun x hx ↦ by simp [(hpos x hx).ne']

theorem sort_ofList_of_sortedGE_pos {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsort : l.SortedGE) (hsum : l.sum = n) :
    (ofList l hsum).parts.sort (· ≥ ·) = l :=
  sort_ofSums_of_sortedGE l hpos hsort hsum

/-! ### Classical partition classes and parity criteria -/

/-- A partition `μ` of `n` belongs to the orthogonal class $\mathcal{P}_1(n)$ if every even part
occurs with even multiplicity. -/
@[expose] def IsEvenPartEvenMult {n : ℕ} (μ : n.Partition) : Prop :=
  ∀ k : ℕ, Even k → Even (μ.parts.count k)

theorem isEvenPartEvenMult_def {n : ℕ} (μ : n.Partition) :
    μ.IsEvenPartEvenMult ↔ ∀ k : ℕ, Even k → Even (μ.parts.count k) :=
  Iff.rfl

/-- A partition `μ` of `n` belongs to the symplectic class $\mathcal{P}_{-1}(n)$ if every odd part
occurs with even multiplicity. -/
@[expose] def IsOddPartEvenMult {n : ℕ} (μ : n.Partition) : Prop :=
  ∀ k : ℕ, Odd k → Even (μ.parts.count k)

theorem isOddPartEvenMult_def {n : ℕ} (μ : n.Partition) :
    μ.IsOddPartEvenMult ↔ ∀ k : ℕ, Odd k → Even (μ.parts.count k) :=
  Iff.rfl

private lemma count_eq_zero_of_gt {n : ℕ} (μ : n.Partition) {k : ℕ} (hk : n < k) :
    μ.parts.count k = 0 := by
  rw [Multiset.count_eq_zero]
  intro hmem
  have hle : k ≤ μ.parts.sum := Multiset.le_sum_of_mem hmem
  rw [μ.parts_sum] at hle
  omega

/-- Bounded characterization of `IsEvenPartEvenMult` over `Fin (n + 1)`. -/
theorem isEvenPartEvenMult_iff_forall_fin {n : ℕ} (μ : n.Partition) :
    μ.IsEvenPartEvenMult ↔ ∀ k : Fin (n + 1), Even (k : ℕ) → Even (μ.parts.count (k : ℕ)) := by
  refine ⟨fun h k hk ↦ h k hk, fun h k hk ↦ ?_⟩
  rcases le_or_gt k n with hle | hgt
  · exact h ⟨k, Nat.lt_succ_of_le hle⟩ hk
  · rw [count_eq_zero_of_gt μ hgt]
    exact Even.zero

/-- Bounded characterization of `IsOddPartEvenMult` over `Fin (n + 1)`. -/
theorem isOddPartEvenMult_iff_forall_fin {n : ℕ} (μ : n.Partition) :
    μ.IsOddPartEvenMult ↔ ∀ k : Fin (n + 1), Odd (k : ℕ) → Even (μ.parts.count (k : ℕ)) := by
  refine ⟨fun h k hk ↦ h k hk, fun h k hk ↦ ?_⟩
  rcases le_or_gt k n with hle | hgt
  · exact h ⟨k, Nat.lt_succ_of_le hle⟩ hk
  · rw [count_eq_zero_of_gt μ hgt]
    exact Even.zero

instance instDecidableIsEvenPartEvenMult {n : ℕ} (μ : n.Partition) :
    Decidable μ.IsEvenPartEvenMult :=
  decidable_of_iff _ (isEvenPartEvenMult_iff_forall_fin μ).symm

instance instDecidableIsOddPartEvenMult {n : ℕ} (μ : n.Partition) :
    Decidable μ.IsOddPartEvenMult :=
  decidable_of_iff _ (isOddPartEvenMult_iff_forall_fin μ).symm

/-- A partition `μ` of `n` is **special of type $B$** if `n` is odd and both `μ` and its
conjugate `μ.conjugate` lie in $\mathcal{P}_1(n)$. -/
@[expose] def IsSpecialTypeB {n : ℕ} (μ : n.Partition) : Prop :=
  Odd n ∧ μ.IsEvenPartEvenMult ∧ μ.conjugate.IsEvenPartEvenMult

theorem isSpecialTypeB_def {n : ℕ} (μ : n.Partition) :
    μ.IsSpecialTypeB ↔ Odd n ∧ μ.IsEvenPartEvenMult ∧ μ.conjugate.IsEvenPartEvenMult :=
  Iff.rfl

/-- A partition `μ` of `n` is **special of type $C$** if `n` is even and both `μ` and its
conjugate `μ.conjugate` lie in $\mathcal{P}_{-1}(n)$. -/
@[expose] def IsSpecialTypeC {n : ℕ} (μ : n.Partition) : Prop :=
  Even n ∧ μ.IsOddPartEvenMult ∧ μ.conjugate.IsOddPartEvenMult

theorem isSpecialTypeC_def {n : ℕ} (μ : n.Partition) :
    μ.IsSpecialTypeC ↔ Even n ∧ μ.IsOddPartEvenMult ∧ μ.conjugate.IsOddPartEvenMult :=
  Iff.rfl

instance instDecidableIsSpecialTypeB {n : ℕ} (μ : n.Partition) :
    Decidable μ.IsSpecialTypeB :=
  decidable_of_iff _ (isSpecialTypeB_def μ).symm

instance instDecidableIsSpecialTypeC {n : ℕ} (μ : n.Partition) :
    Decidable μ.IsSpecialTypeC :=
  decidable_of_iff _ (isSpecialTypeC_def μ).symm

/-- Every partition in $\mathcal{P}_{-1}(n)$ partitions an even integer `n`. -/
theorem even_of_isOddPartEvenMult {n : ℕ} {μ : n.Partition} (h : μ.IsOddPartEvenMult) :
    Even n := by
  rw [← μ.parts_sum]
  have hsumeq : μ.parts.sum = ∑ k ∈ μ.parts.toFinset, μ.parts.count k * k := by
    induction μ.parts using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      by_cases ha : a ∈ t
      · have hto : (a ::ₘ t).toFinset = t.toFinset := by ext x; simp [ha]
        rw [Multiset.sum_cons, hto, ih,
          ← Finset.add_sum_erase t.toFinset (fun k ↦ (a ::ₘ t).count k * k)
            (Multiset.mem_toFinset.mpr ha),
          ← Finset.add_sum_erase t.toFinset (fun k ↦ t.count k * k)
            (Multiset.mem_toFinset.mpr ha)]
        rw [Multiset.count_cons_self]
        have hrest : ∑ x ∈ t.toFinset.erase a, (a ::ₘ t).count x * x =
            ∑ x ∈ t.toFinset.erase a, t.count x * x := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hx).1]
        rw [hrest]
        ring
      · have hto : (a ::ₘ t).toFinset = insert a t.toFinset := Multiset.toFinset_cons a t
        rw [Multiset.sum_cons, hto, Finset.sum_insert (by simpa using ha), ih]
        simp only [Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha, zero_add, one_mul]
        have hrest : ∑ x ∈ t.toFinset, (a ::ₘ t).count x * x =
            ∑ x ∈ t.toFinset, t.count x * x := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hne : x ≠ a := fun hxa ↦ ha (hxa ▸ Multiset.mem_toFinset.mp hx)
          rw [Multiset.count_cons_of_ne hne]
        rw [hrest]
  rw [hsumeq]
  refine Finset.sum_induction _ (fun x ↦ Even x) (fun _ _ ha hb ↦ ha.add hb) Even.zero fun k _ ↦ ?_
  rcases Nat.even_or_odd k with hk | hk
  · exact hk.mul_left _
  · exact (h k hk).mul_right k

/-- The multiplicity of `k + 1` in `μ.conjugate` is the difference between the `k`-th and
`(k + 1)`-th sorted parts of `μ` (`0`-indexed, padded by `0`). -/
theorem count_conjugate_succ {n : ℕ} (μ : n.Partition) (k : ℕ) :
    μ.conjugate.parts.count (k + 1) =
      (μ.parts.sort (· ≥ ·)).getD k 0 - (μ.parts.sort (· ≥ ·)).getD (k + 1) 0 := by
  have hc : ∀ m : ℕ, (μ.conjugate.parts.filter (· = m)).card = μ.conjugate.parts.count m := by
    intro m
    rw [Multiset.count_eq_card_filter_eq]
    congr 1
    ext x
    simp [eq_comm]
  have hcol : ∀ m : ℕ, (μ.conjugate.parts.filter (m < ·)).card =
      (μ.parts.sort (· ≥ ·)).getD m 0 := by
    intro m
    rw [← YoungDiagram.colLen_ofPartition μ.conjugate m, YoungDiagram.ofPartition_conjugate,
      YoungDiagram.colLen_transpose, YoungDiagram.rowLen_ofPartition]
  have hdiff : (μ.conjugate.parts.filter (k < ·)).card =
      (μ.conjugate.parts.filter (· = k + 1)).card +
      (μ.conjugate.parts.filter (k + 1 < ·)).card := by
    have heq : μ.conjugate.parts.filter (k < ·) =
        μ.conjugate.parts.filter (· = k + 1) + μ.conjugate.parts.filter (k + 1 < ·) := by
      ext x
      simp only [Multiset.count_filter, Multiset.count_add]
      by_cases h1 : k < x <;> by_cases h2 : x = k + 1 <;> by_cases h3 : k + 1 < x <;>
        simp [h1, h2, h3] <;> omega
    rw [heq, Multiset.card_add]
  rw [← hc (k + 1), ← hcol k, ← hcol (k + 1)]
  omega

/-- Conjugate type-$B$ condition in terms of 0-indexed sorted parts:
`d_{2j-1} ≡ d_{2j} (mod 2)` for all `1 ≤ j`. -/
theorem isEvenPartEvenMult_conjugate_iff {n : ℕ} (μ : n.Partition) :
    μ.conjugate.IsEvenPartEvenMult ↔
      ∀ j : ℕ, 1 ≤ j →
        (μ.parts.sort (· ≥ ·)).getD (2 * j - 1) 0 % 2 =
          (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 := by
  constructor
  · intro h j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have heven := h (2 * (m + 1)) ⟨m + 1, by ring⟩
    have hcnt := count_conjugate_succ μ (2 * m + 1)
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hsub, h2]
    have hanti : (μ.parts.sort (· ≥ ·)).getD ((2 * m + 1) + 1) 0 ≤
        (μ.parts.sort (· ≥ ·)).getD (2 * m + 1) 0 :=
      getD_sort_parts_antitone μ (by omega)
    have hmod : (μ.conjugate.parts.count ((2 * m + 1) + 1)) % 2 = 0 := Nat.even_iff.mp heven
    rw [hcnt] at hmod
    omega
  · intro h k hk
    rcases Nat.eq_zero_or_pos k with rfl | _
    · rw [Nat.Partition.count_parts_zero]; exact Even.zero
    · obtain ⟨j, rfl⟩ := hk
      have hj : 1 ≤ j := by omega
      have hcnt := count_conjugate_succ μ (j + j - 1)
      have hsucc : (j + j - 1) + 1 = j + j := by omega
      rw [hsucc] at hcnt
      have hanti : (μ.parts.sort (· ≥ ·)).getD (j + j) 0 ≤
          (μ.parts.sort (· ≥ ·)).getD (j + j - 1) 0 :=
        getD_sort_parts_antitone μ (by omega)
      have hpar := h j hj
      rw [show 2 * j - 1 = j + j - 1 by omega, show 2 * j = j + j by omega] at hpar
      rw [Nat.even_iff, hcnt]
      omega

/-- Conjugate type-$C$ condition in terms of 0-indexed sorted parts:
`d_{2j} ≡ d_{2j+1} (mod 2)` for all `j`. -/
theorem isOddPartEvenMult_conjugate_iff {n : ℕ} (μ : n.Partition) :
    μ.conjugate.IsOddPartEvenMult ↔
      ∀ j : ℕ,
        (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 =
          (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 := by
  constructor
  · intro h j
    have heven := h (2 * j + 1) ⟨j, by ring⟩
    have hcnt := count_conjugate_succ μ (2 * j)
    have hanti : (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 ≤
        (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 :=
      getD_sort_parts_antitone μ (by omega)
    have hmod : μ.conjugate.parts.count (2 * j + 1) % 2 = 0 := Nat.even_iff.mp heven
    rw [hcnt] at hmod
    omega
  · intro h k hk
    obtain ⟨j, rfl⟩ := hk
    have hcnt := count_conjugate_succ μ (2 * j)
    have hanti : (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 ≤
        (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 :=
      getD_sort_parts_antitone μ (by omega)
    have hpar := h j
    rw [Nat.even_iff, hcnt]
    omega

/-- Paired-parity criterion for type-$B$ special partitions: `μ` is special of type $B$ iff `n`
is odd, `μ` lies in $\mathcal{P}_1(n)$, and its 0-indexed sorted parts satisfy
`d_{2j-1} ≡ d_{2j} (mod 2)` for all `1 ≤ j`. -/
theorem isSpecialTypeB_iff_pairedParity {n : ℕ} (μ : n.Partition) :
    μ.IsSpecialTypeB ↔
      Odd n ∧ μ.IsEvenPartEvenMult ∧
        ∀ j : ℕ, 1 ≤ j →
          (μ.parts.sort (· ≥ ·)).getD (2 * j - 1) 0 % 2 =
            (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 := by
  rw [isSpecialTypeB_def, isEvenPartEvenMult_conjugate_iff]

/-- Paired-parity criterion for type-$C$ special partitions: `μ` is special of type $C$ iff `n`
is even, `μ` lies in $\mathcal{P}_{-1}(n)$, and its 0-indexed sorted parts satisfy
`d_{2j} ≡ d_{2j+1} (mod 2)` for all `j`. -/
theorem isSpecialTypeC_iff_pairedParity {n : ℕ} (μ : n.Partition) :
    μ.IsSpecialTypeC ↔
      Even n ∧ μ.IsOddPartEvenMult ∧
        ∀ j : ℕ,
          (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 =
            (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 := by
  rw [isSpecialTypeC_def, isOddPartEvenMult_conjugate_iff]

/-! ### Collapse operations ($B$-collapse and $C$-collapse) -/

/-- Increment the first element `a` in a decreasing list strictly smaller than `q - 1`
(i.e. `a + 1 < q`), or append `1` if none exists. -/
@[expose] def incFirstLt (q : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | a :: t => if a + 1 < q then (a + 1) :: t else a :: incFirstLt q t

/-- A single-step parity collapse on a decreasing list of positive integers:
given target parity `p ∈ {0, 1}` (`0` for $B$-collapse where even parts collapse,
`1` for $C$-collapse where odd parts collapse), find the largest part `q` of parity `p`
occurring with odd multiplicity, decrement the last occurrence of `q` to `q - 1`, and
increment the first subsequent part `r < q - 1` (or append `1` if none exists) to `r + 1`. -/
@[expose] def collapseStepList (p : ℕ) (l : List ℕ) : List ℕ :=
  let bad := l.filter fun x ↦ decide (x % 2 = p % 2 ∧ l.count x % 2 = 1)
  match bad.head? with
  | none => l
  | some q =>
      let idx := (l.zipIdx.filter fun xp ↦ decide (xp.1 = q)).getLast?.map Prod.snd |>.getD 0
      l.take idx ++ (q - 1) :: incFirstLt q (l.drop (idx + 1))

theorem collapseStepList_def (p : ℕ) (l : List ℕ) :
    collapseStepList p l =
      let bad := l.filter fun x ↦ decide (x % 2 = p % 2 ∧ l.count x % 2 = 1)
      match bad.head? with
      | none => l
      | some q =>
          let idx := (l.zipIdx.filter fun xp ↦ decide (xp.1 = q)).getLast?.map Prod.snd |>.getD 0
          l.take idx ++ (q - 1) :: incFirstLt q (l.drop (idx + 1)) := rfl

private lemma sum_incFirstLt (q : ℕ) (l : List ℕ) :
    (incFirstLt q l).sum = l.sum + 1 := by
  induction l with
  | nil => simp [incFirstLt]
  | cons a t ih =>
    simp only [incFirstLt]
    split_ifs <;> simp [ih] <;> omega

private lemma mem_incFirstLt_pos {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) (q : ℕ) :
    ∀ x ∈ incFirstLt q l, 0 < x := by
  induction l with
  | nil => simp [incFirstLt]
  | cons a t ih =>
    intro x hx
    simp only [incFirstLt] at hx
    split_ifs at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Nat.succ_pos _
      · exact hpos x (by simp [hx])
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hpos x (by simp)
      · exact ih (fun y hy ↦ hpos y (by simp [hy])) x hx

private lemma mem_incFirstLt_le {q : ℕ} (hq : 2 ≤ q) {l : List ℕ} (hle : ∀ x ∈ l, x ≤ q - 1) :
    ∀ x ∈ incFirstLt q l, x ≤ q - 1 := by
  induction l with
  | nil =>
    simp only [incFirstLt, List.mem_singleton]
    intro _ h; subst h; omega
  | cons a t ih =>
    intro x hx
    simp only [incFirstLt] at hx
    split_ifs at hx with ha
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact hle x (by simp [hx])
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hle x (by simp)
      · exact ih (fun y hy ↦ hle y (by simp [hy])) x hx

private lemma incFirstLt_sortedGE {q : ℕ} (hq : 2 ≤ q) {l : List ℕ} (hsort : l.SortedGE)
    (hle : ∀ x ∈ l, x ≤ q - 1) : (incFirstLt q l).SortedGE := by
  induction l with
  | nil => simp [incFirstLt, List.sortedGE_iff_pairwise]
  | cons a t ih =>
    have htsort : t.SortedGE := hsort.pairwise.tail.sortedGE
    simp only [incFirstLt]
    split_ifs with ha
    · simp only [List.sortedGE_iff_pairwise, List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, htsort.pairwise⟩
      have hay := (List.pairwise_cons.mp hsort.pairwise).1 y hy
      omega
    · have haeq : a = q - 1 := by have := hle a (by simp); omega
      simp only [List.sortedGE_iff_pairwise, List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, (ih htsort (fun z hz ↦ hle z (by simp [hz]))).pairwise⟩
      have hyle := mem_incFirstLt_le hq (fun z hz ↦ hle z (by simp [hz])) y hy
      omega

private lemma list_take_drop_sum (l : List ℕ) (idx : ℕ) (hidx : idx < l.length) :
    (l.take idx).sum + l[idx] + (l.drop (idx + 1)).sum = l.sum := by
  have hsplit := l.take_append_drop idx
  have hdrop : l.drop idx = l[idx] :: l.drop (idx + 1) := List.drop_eq_getElem_cons hidx
  have hsum := congrArg List.sum hsplit
  rw [hdrop, List.sum_append, List.sum_cons] at hsum
  omega

private lemma sortedGE_take {l : List ℕ} (hsort : l.SortedGE) (k : ℕ) : (l.take k).SortedGE :=
  (hsort.pairwise.take).sortedGE

private lemma sortedGE_drop {l : List ℕ} (hsort : l.SortedGE) (k : ℕ) : (l.drop k).SortedGE :=
  (hsort.pairwise.drop).sortedGE

private lemma sum_mod_two_eq_sum_odd_counts (l : List ℕ) :
    l.sum % 2 = (∑ x ∈ (l.filter (fun x ↦ decide (x % 2 = 1))).toFinset, l.count x) % 2 := by
  have h1 : l.sum % 2 = (l.filter (fun x ↦ decide (x % 2 = 1))).length % 2 := by
    induction l with
    | nil => simp
    | cons a t ih =>
      by_cases ha : a % 2 = 1
      · simp [ha]; omega
      · simp [ha]; omega
  rw [h1]
  have h2 : (l.filter (fun x ↦ decide (x % 2 = 1))).length =
      ∑ x ∈ (l.filter (fun x ↦ decide (x % 2 = 1))).toFinset, l.count x := by
    have hcard : ((l.filter (fun x ↦ decide (x % 2 = 1)) : List ℕ) : Multiset ℕ).card =
        ∑ x ∈ (l.filter (fun x ↦ decide (x % 2 = 1))).toFinset,
          ((l.filter (fun x ↦ decide (x % 2 = 1)) : List ℕ) : Multiset ℕ).count x := by
      rw [← Multiset.toFinset_sum_count_eq]
      congr 1
    rw [Multiset.coe_card] at hcard
    rw [hcard]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
    rw [Multiset.coe_count, List.count_filter]
    simp [hx.2]
  rw [h2]

private lemma head?_filter_ge {l : List ℕ} (hsort : l.SortedGE) (P : ℕ → Bool) {q : ℕ}
    (hhead : (l.filter P).head? = some q) :
    q ∈ l ∧ P q = true ∧ ∀ y ∈ l, P y = true → y ≤ q := by
  have hmem : q ∈ l.filter P := List.mem_of_head? hhead
  rw [List.mem_filter] at hmem
  refine ⟨hmem.1, hmem.2, fun y hy hPy ↦ ?_⟩
  have hfsort : (l.filter P).SortedGE := (hsort.pairwise.filter _).sortedGE
  cases h : l.filter P with
  | nil => simp [h] at hhead
  | cons a t =>
    rw [h] at hhead hfsort
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hymem : y ∈ a :: t := by rw [← h, List.mem_filter]; exact ⟨hy, hPy⟩
    simp only [List.mem_cons] at hymem
    rcases hymem with rfl | hyt
    · exact le_rfl
    · exact (List.pairwise_cons.mp hfsort.pairwise).1 y hyt

private lemma q_ge_two_of_bad_head {p : ℕ} {l : List ℕ} (hsort : l.SortedGE)
    (hpos : ∀ x ∈ l, 0 < x) (heven_if_odd : p % 2 = 1 → l.sum % 2 = 0)
    {q : ℕ}
    (hhead : (l.filter fun x ↦ decide (x % 2 = p % 2 ∧ l.count x % 2 = 1)).head? = some q) :
    2 ≤ q := by
  obtain ⟨hqmem, hqP, hmax⟩ := head?_filter_ge hsort _ hhead
  simp only [decide_eq_true_eq] at hqP
  have hqpos : 0 < q := hpos q hqmem
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · omega
  · have hsum0 : l.sum % 2 = 0 := heven_if_odd hp
    by_contra hlt
    have hq1 : q = 1 := by omega
    subst hq1
    have hsum_mod := sum_mod_two_eq_sum_odd_counts l
    rw [hsum0] at hsum_mod
    have h1_mem : 1 ∈ (l.filter (fun x ↦ decide (x % 2 = 1))).toFinset := by
      simp [hqmem]
    have hrest : ∀ x ∈ (l.filter (fun x ↦ decide (x % 2 = 1))).toFinset.erase 1,
        l.count x % 2 = 0 := by
      intro x hx
      rw [Finset.mem_erase, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
      by_contra hodd
      have hbad := hmax x hx.2.1 (by simp only [decide_eq_true_eq]; omega)
      have hxpos := hpos x hx.2.1
      omega
    have hsum_split := Finset.add_sum_erase (l.filter (fun x ↦ decide (x % 2 = 1))).toFinset
      (fun x ↦ l.count x) h1_mem
    have hrest_mod :
        (∑ x ∈ (l.filter (fun x ↦ decide (x % 2 = 1))).toFinset.erase 1, l.count x) % 2 = 0 := by
      rw [Finset.sum_nat_mod, Finset.sum_eq_zero hrest]
      simp
    omega

private lemma last_idx_of_mem {l : List ℕ} {q : ℕ} (hq : q ∈ l) :
    let idx := (l.zipIdx.filter fun xp ↦ decide (xp.1 = q)).getLast?.map Prod.snd |>.getD 0
    idx < l.length ∧ l[idx]? = some q ∧ (∀ j, j < l.length → l[j]? = some q → j ≤ idx) := by
  set F := l.zipIdx.filter fun xp ↦ decide (xp.1 = q)
  have hne : F ≠ [] := by
    intro hnil
    obtain ⟨j, hj, hlj⟩ := List.mem_iff_getElem.mp hq
    have hmem : (q, j) ∈ F := by
      rw [List.mem_filter]
      refine ⟨List.mem_iff_getElem.mpr ⟨j, by simpa using hj, ?_⟩, by simp⟩
      simp [List.getElem_zipIdx, hlj]
    rw [hnil] at hmem
    simp at hmem
  have hlast_mem := List.mem_filter.mp (List.getLast_mem hne)
  obtain ⟨_, hi, heq⟩ := List.mem_zipIdx hlast_mem.1
  have hqeq : (F.getLast hne).1 = q := decide_eq_true_eq.mp hlast_mem.2
  have hgetlast : F.getLast? = some (F.getLast hne) := List.getLast?_eq_some_getLast hne
  have hlast_snd : (F.getLast hne).2 < l.length := by omega
  have hlast_val : l[(F.getLast hne).2]? = some q := by
    rw [List.getElem?_eq_getElem hlast_snd, Option.some.injEq]
    have h1 : (F.getLast hne).1 = l[(F.getLast hne).2] := by simpa using heq
    exact h1.symm.trans hqeq
  have hidx_eq : ((F.getLast?.map Prod.snd).getD 0) = (F.getLast hne).2 := by
    rw [hgetlast, Option.map_some, Option.getD_some]
  refine ⟨hidx_eq.symm ▸ hlast_snd, hidx_eq.symm ▸ hlast_val, fun j hj hjeq ↦ ?_⟩
  rw [hidx_eq]
  have hjmem : (q, j) ∈ F := by
    rw [List.mem_filter]
    refine ⟨List.mem_iff_getElem.mpr ⟨j, by simpa using hj, ?_⟩, by simp⟩
    rw [List.getElem_zipIdx, Nat.zero_add]
    rw [List.getElem?_eq_getElem hj] at hjeq
    exact Prod.ext (Option.some.inj hjeq) rfl
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hjmem
  have hsnd : ∀ (a b : ℕ) (ha : a < F.length) (hb : b < F.length), a < b →
      F[a].2 < F[b].2 := by
    have hp : F.Pairwise (fun x y ↦ x.2 < y.2) := by
      refine List.Pairwise.filter _ ?_
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      rw [List.getElem_zipIdx, List.getElem_zipIdx]
      omega
    intro a b ha hb hab
    exact List.pairwise_iff_getElem.mp hp a b ha hb hab
  have hlen_pos : 0 < F.length := List.length_pos_iff.mpr hne
  have hgetlast_eq : F.getLast hne = F[F.length - 1] := List.getLast_eq_getElem hne
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with hlast_k | hlt_k
  · have hpair : F.getLast hne = F[k] := hgetlast_eq.trans (by congr 1; exact hlast_k.symm)
    rw [hkeq] at hpair
    have h2 := (Prod.ext_iff.mp hpair).2
    omega
  · have hlt := hsnd k (F.length - 1) hk (Nat.sub_lt hlen_pos Nat.one_pos) hlt_k
    rw [← hgetlast_eq, hkeq] at hlt
    exact hlt.le

private lemma sum_sq_incFirstLt_le {q : ℕ} (hq : 2 ≤ q) (t : List ℕ) :
    ((incFirstLt q t).map (· ^ 2)).sum ≤ (t.map (· ^ 2)).sum + (2 * q - 3) := by
  induction t with
  | nil =>
    simp only [incFirstLt, List.map_cons, List.map_nil, one_pow, List.sum_cons, List.sum_nil,
      add_zero, zero_add]
    omega
  | cons a rest ih =>
    simp only [incFirstLt]
    split_ifs with ha
    · simp only [List.map_cons, List.sum_cons]
      have hsq : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by ring
      omega
    · simp only [List.map_cons, List.sum_cons]
      omega

private lemma collapseStepList_spec {p : ℕ} {l : List ℕ} (hsort : l.SortedGE)
    (hpos : ∀ x ∈ l, 0 < x) (heven_if_odd : p % 2 = 1 → l.sum % 2 = 0)
    {q : ℕ}
    (hhead : (l.filter fun x ↦ decide (x % 2 = p % 2 ∧ l.count x % 2 = 1)).head? = some q) :
    let idx := (l.zipIdx.filter fun xp ↦ decide (xp.1 = q)).getLast?.map Prod.snd |>.getD 0
    idx < l.length ∧ l[idx]? = some q ∧ (∀ x ∈ l.drop (idx + 1), x ≤ q - 1) ∧ 2 ≤ q := by
  obtain ⟨hqmem, _, _⟩ := head?_filter_ge hsort _ hhead
  have hq2 : 2 ≤ q := q_ge_two_of_bad_head hsort hpos heven_if_odd hhead
  have hlast_spec := last_idx_of_mem hqmem
  set idx := (l.zipIdx.filter fun xp ↦ decide (xp.1 = q)).getLast?.map Prod.snd |>.getD 0
  obtain ⟨hidx, hlidx, hlast⟩ := hlast_spec
  have hdrop : ∀ x ∈ l.drop (idx + 1), x ≤ q - 1 := by
    intro x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hj' : idx + 1 + j < l.length := by simp only [List.length_drop] at hj; omega
    have hle : l[idx + 1 + j] ≤ l[idx] :=
      List.pairwise_iff_getElem.mp hsort.pairwise idx (idx + 1 + j) hidx hj' (by omega)
    have hne : l[idx + 1 + j] ≠ q := by
      intro heq
      have := hlast (idx + 1 + j) hj' (by simp [List.getElem?_eq_getElem hj', heq])
      omega
    have hlidx_val : l[idx] = q := by
      rw [List.getElem?_eq_getElem hidx] at hlidx
      exact Option.some.inj hlidx
    rw [List.getElem_drop]
    omega
  exact ⟨hidx, hlidx, hdrop, hq2⟩

private lemma collapseStepList_eq_of_head? {p : ℕ} {l : List ℕ} {q : ℕ}
    (hhead : (l.filter fun x ↦ decide (x % 2 = p % 2 ∧ l.count x % 2 = 1)).head? = some q) :
    collapseStepList p l =
      let idx := (l.zipIdx.filter fun xp ↦ decide (xp.1 = q)).getLast?.map Prod.snd |>.getD 0
      l.take idx ++ (q - 1) :: incFirstLt q (l.drop (idx + 1)) := by
  rw [collapseStepList_def]
  dsimp only
  rw [hhead]

private lemma collapseStepList_eq_self {p : ℕ} {l : List ℕ}
    (hhead : (l.filter fun x ↦ decide (x % 2 = p % 2 ∧ l.count x % 2 = 1)).head? = none) :
    collapseStepList p l = l := by
  rw [collapseStepList_def]
  dsimp only
  rw [hhead]

private lemma collapseStepList_ne_of_head? {p : ℕ} {l : List ℕ} (hsort : l.SortedGE)
    (hpos : ∀ x ∈ l, 0 < x) (heven_if_odd : p % 2 = 1 → l.sum % 2 = 0)
    {q : ℕ}
    (hhead : (l.filter fun x ↦ decide (x % 2 = p % 2 ∧ l.count x % 2 = 1)).head? = some q) :
    ((collapseStepList p l).map (· ^ 2)).sum + 2 ≤ (l.map (· ^ 2)).sum := by
  obtain ⟨hidx, hqget, _, hq2⟩ := collapseStepList_spec hsort hpos heven_if_odd hhead
  have hstep := collapseStepList_eq_of_head? hhead
  set idx := (l.zipIdx.filter fun xp ↦ decide (xp.1 = q)).getLast?.map Prod.snd |>.getD 0
  have hsplit := l.take_append_drop idx
  have hdrop : l.drop idx = l[idx] :: l.drop (idx + 1) := List.drop_eq_getElem_cons hidx
  have hsumsq : ((l.take idx).map (· ^ 2)).sum + l[idx] ^ 2 +
      ((l.drop (idx + 1)).map (· ^ 2)).sum = (l.map (· ^ 2)).sum := by
    have h := congrArg (fun xs : List ℕ ↦ (xs.map (· ^ 2)).sum) hsplit
    rw [hdrop, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at h
    omega
  have hlidx : l[idx] = q := Option.some.inj (by simpa [List.getElem?_eq_getElem hidx] using hqget)
  rw [hstep, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  have hinc := sum_sq_incFirstLt_le hq2 (l.drop (idx + 1))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq2
  have hm2 : (m + 2 - 1) ^ 2 = m ^ 2 + 2 * m + 1 := by
    have h1 : m + 2 - 1 = m + 1 := by omega
    rw [h1]; ring
  have hq2sq : (m + 2) ^ 2 = m ^ 2 + 4 * m + 4 := by ring
  have h2m : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
  rw [hlidx] at hsumsq
  omega

private lemma collapseStepList_props {p : ℕ} {l : List ℕ} (hsort : l.SortedGE)
    (hpos : ∀ x ∈ l, 0 < x) (heven_if_odd : p % 2 = 1 → l.sum % 2 = 0) :
    (collapseStepList p l).SortedGE ∧
      (∀ x ∈ collapseStepList p l, 0 < x) ∧
      (collapseStepList p l).sum = l.sum := by
  cases hhead : (l.filter fun x ↦ decide (x % 2 = p % 2 ∧ l.count x % 2 = 1)).head? with
  | none =>
    rw [collapseStepList_eq_self hhead]
    exact ⟨hsort, hpos, rfl⟩
  | some q =>
    rw [collapseStepList_eq_of_head? hhead]
    obtain ⟨hidx, hqget, hdrop_le, hq2⟩ := collapseStepList_spec hsort hpos heven_if_odd hhead
    set idx := (l.zipIdx.filter fun xp ↦ decide (xp.1 = q)).getLast?.map Prod.snd |>.getD 0
    have hlidx : l[idx] = q :=
      Option.some.inj (by simpa [List.getElem?_eq_getElem hidx] using hqget)
    have hpos_drop : ∀ x ∈ l.drop (idx + 1), 0 < x :=
      fun x hx ↦ hpos x (List.mem_of_mem_drop hx)
    have hsort_drop : (l.drop (idx + 1)).SortedGE := sortedGE_drop hsort (idx + 1)
    have hsort_take : (l.take idx).SortedGE := sortedGE_take hsort idx
    have hinc_sort : (incFirstLt q (l.drop (idx + 1))).SortedGE :=
      incFirstLt_sortedGE hq2 hsort_drop hdrop_le
    have hinc_le : ∀ x ∈ incFirstLt q (l.drop (idx + 1)), x ≤ q - 1 :=
      mem_incFirstLt_le hq2 hdrop_le
    have hinc_pos : ∀ x ∈ incFirstLt q (l.drop (idx + 1)), 0 < x :=
      mem_incFirstLt_pos hpos_drop q
    have hcons_sort : ((q - 1) :: incFirstLt q (l.drop (idx + 1))).SortedGE := by
      simp only [List.sortedGE_iff_pairwise, List.pairwise_cons]
      exact ⟨fun y hy ↦ hinc_le y hy, hinc_sort.pairwise⟩
    have hsort_res : (l.take idx ++ (q - 1) :: incFirstLt q (l.drop (idx + 1))).SortedGE := by
      rw [List.sortedGE_iff_pairwise, List.pairwise_append]
      refine ⟨hsort_take.pairwise, hcons_sort.pairwise, fun a ha b hb ↦ ?_⟩
      rw [List.mem_take_iff_getElem] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      have hile : i < idx := by omega
      have hge : q ≤ l[i] := by
        have := List.pairwise_iff_getElem.mp hsort.pairwise i idx (by omega) hidx hile
        omega
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · omega
      · have := hinc_le b hb; omega
    have hpos_res : ∀ x ∈ l.take idx ++ (q - 1) :: incFirstLt q (l.drop (idx + 1)), 0 < x := by
      intro x hx
      rw [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact hpos x (List.mem_of_mem_take hx)
      · omega
      · exact hinc_pos x hx
    have hsum_res : (l.take idx ++ (q - 1) :: incFirstLt q (l.drop (idx + 1))).sum = l.sum := by
      rw [List.sum_append, List.sum_cons, sum_incFirstLt]
      have := list_take_drop_sum l idx hidx
      omega
    exact ⟨hsort_res, hpos_res, hsum_res⟩

private lemma min_incFirstLt_sum {q k : ℕ} {t : List ℕ} (hle : ∀ x ∈ t, x ≤ q - 1) :
    ((incFirstLt q t).map (min k)).sum =
      (t.map (min k)).sum +
        if (if ∃ x ∈ t, x + 1 < q then
          (t.filter (fun x ↦ decide (x + 1 < q))).head?.getD 0 else 0) < k then 1 else 0 := by
  induction t with
  | nil =>
    simp only [incFirstLt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.not_mem_nil, false_and, exists_false, ite_false]
    by_cases hk : 0 < k
    · simp [hk]; omega
    · have hk0 : k = 0 := by omega
      simp [hk0]
  | cons a rest ih =>
    rw [incFirstLt]
    by_cases ha : a + 1 < q
    · rw [ite_eq_left ha]
      have hex : ∃ x ∈ a :: rest, x + 1 < q := ⟨a, by simp, ha⟩
      have hhead : ((a :: rest).filter (fun x ↦ decide (x + 1 < q))).head?.getD 0 = a := by
        simp [ha]
      rw [ite_eq_left hex, hhead, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      by_cases hka : a < k
      · rw [ite_eq_left hka]; omega
      · rw [ite_eq_right hka]; omega
    · rw [ite_eq_right ha]
      have hfilt : ((a :: rest).filter (fun x ↦ decide (x + 1 < q))) =
          rest.filter (fun x ↦ decide (x + 1 < q)) := by
        rw [List.filter_cons, ite_eq_right (by intro hc; simp at hc; omega)]
      have hex_iff : (∃ x ∈ a :: rest, x + 1 < q) ↔ (∃ x ∈ rest, x + 1 < q) := by
        constructor
        · rintro ⟨x, hx1, hx2⟩
          rcases List.mem_cons.mp hx1 with rfl | hx1
          · exact absurd hx2 ha
          · exact ⟨x, hx1, hx2⟩
        · rintro ⟨x, hx1, hx2⟩
          exact ⟨x, List.mem_cons_of_mem a hx1, hx2⟩
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        ih (fun x hx ↦ hle x (by simp [hx]))]
      by_cases hrest : ∃ x ∈ rest, x + 1 < q
      · rw [ite_eq_left (hex_iff.mpr hrest), ite_eq_left hrest, hfilt]
        omega
      · rw [ite_eq_right (fun hc ↦ hrest (hex_iff.mp hc)), ite_eq_right hrest]
        omega

private lemma min_collapseStepList_eq {p k : ℕ} {l : List ℕ} (hsort : l.SortedGE)
    (hpos : ∀ x ∈ l, 0 < x) (heven_if_odd : p % 2 = 1 → l.sum % 2 = 0)
    {q : ℕ}
    (hhead : (l.filter fun x ↦ decide (x % 2 = p % 2 ∧ l.count x % 2 = 1)).head? = some q) :
    let idx := (l.zipIdx.filter fun xp ↦ decide (xp.1 = q)).getLast?.map Prod.snd |>.getD 0
    let tail := l.drop (idx + 1)
    let r := if ∃ x ∈ tail, x + 1 < q then
      (tail.filter (fun x ↦ decide (x + 1 < q))).head?.getD 0 else 0
    ((collapseStepList p l).map (min k)).sum =
      (l.map (min k)).sum + (if r < k ∧ k < q then 1 else 0) := by
  obtain ⟨hidx, hqget, hdrop_le, hq2⟩ := collapseStepList_spec hsort hpos heven_if_odd hhead
  have hstep := collapseStepList_eq_of_head? hhead
  set idx := (l.zipIdx.filter fun xp ↦ decide (xp.1 = q)).getLast?.map Prod.snd |>.getD 0
  set tail := l.drop (idx + 1)
  have hsplit := l.take_append_drop idx
  have hdrop : l.drop idx = l[idx] :: tail := List.drop_eq_getElem_cons hidx
  have hlidx : l[idx] = q := Option.some.inj (by simpa [List.getElem?_eq_getElem hidx] using hqget)
  have hsuml : (l.map (min k)).sum =
      ((l.take idx).map (min k)).sum + min k q + (tail.map (min k)).sum := by
    have h := congrArg (fun xs : List ℕ ↦ (xs.map (min k)).sum) hsplit
    rw [hdrop, hlidx, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at h
    omega
  rw [hstep, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    min_incFirstLt_sum hdrop_le, hsuml]
  dsimp only
  by_cases hex : ∃ x ∈ tail, x + 1 < q
  · rw [ite_eq_left hex]
    set r0 := (tail.filter (fun x ↦ decide (x + 1 < q))).head?.getD 0
    have hr0_lt : r0 + 1 < q := by
      obtain ⟨x, hx1, hx2⟩ := hex
      have hne : tail.filter (fun x ↦ decide (x + 1 < q)) ≠ [] := by
        intro hnil
        have hmem : x ∈ tail.filter (fun x ↦ decide (x + 1 < q)) := by
          rw [List.mem_filter]; exact ⟨hx1, by simpa using hx2⟩
        rw [hnil] at hmem; simp at hmem
      have hhead' : (tail.filter (fun x ↦ decide (x + 1 < q))).head? =
          some ((tail.filter (fun x ↦ decide (x + 1 < q))).head hne) :=
        List.head?_eq_some_head hne
      have hmem := List.head_mem hne
      rw [List.mem_filter, decide_eq_true_eq] at hmem
      have hr0_eq : r0 = (tail.filter (fun x ↦ decide (x + 1 < q))).head hne := by
        dsimp only [r0]
        rw [hhead', Option.getD_some]
      rw [hr0_eq]
      exact hmem.2
    by_cases hrk : r0 < k <;> by_cases hkq : k < q <;> simp [hrk, hkq] <;> omega
  · rw [ite_eq_right hex]
    by_cases hk0 : 0 < k <;> by_cases hkq : k < q <;> simp [hk0, hkq] <;> omega

private lemma count_tail_filter_lt_r {q : ℕ} {t : List ℕ} (hsort : t.SortedGE)
    (hle : ∀ x ∈ t, x ≤ q - 1) :
    let r := if ∃ x ∈ t, x + 1 < q then (t.filter (fun x ↦ decide (x + 1 < q))).head?.getD 0 else 0
    ∀ k : ℕ, r ≤ k → k < q - 1 →
      (t.filter (fun x ↦ decide (k < x))).length =
        (t.filter (fun x ↦ decide (q - 2 < x))).length := by
  intro r k hkr hklt
  congr 1
  refine List.filter_congr fun x hx ↦ ?_
  have hxle : x ≤ q - 1 := hle x hx
  by_cases hxq : x + 1 < q
  · have hex : ∃ y ∈ t, y + 1 < q := ⟨x, hx, hxq⟩
    have hxler : x ≤ r := by
      have hne : t.filter (fun y ↦ decide (y + 1 < q)) ≠ [] := by
        intro hnil
        have hmem : x ∈ t.filter (fun y ↦ decide (y + 1 < q)) := by
          rw [List.mem_filter]; exact ⟨hx, by simpa using hxq⟩
        rw [hnil] at hmem; simp at hmem
      have hhead := (t.filter (fun y ↦ decide (y + 1 < q))).head?_eq_some_head hne
      have hspec := head?_filter_ge hsort (fun y ↦ decide (y + 1 < q)) hhead
      have hreq : r = (t.filter (fun y ↦ decide (y + 1 < q))).head hne := by
        dsimp only [r]
        rw [ite_eq_left hex, hhead, Option.getD_some]
      rw [hreq]
      exact hspec.2.2 x hx (by simpa using hxq)
    have hkx : ¬ (k < x) := by omega
    have hq2x : ¬ (q - 2 < x) := by omega
    simp [hkx, hq2x]
  · have hkx : k < x := by omega
    have hq2x : q - 2 < x := by omega
    simp [hkx, hq2x]

private lemma sum_map_min_succ_sub (l : List ℕ) (k : ℕ) :
    (l.map (min (k + 1))).sum =
      (l.map (min k)).sum + (l.filter (fun x ↦ decide (k < x))).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.filter_cons, ih]
    by_cases h : k < a
    · rw [ite_eq_left (by simp [h]), List.length_cons]
      omega
    · rw [ite_eq_right (by simp [h])]
      omega

private lemma filter_length_antitone (l : List ℕ) :
    Antitone (fun k : ℕ ↦ (l.filter (fun x ↦ decide (k < x))).length) := by
  intro a b hab
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.filter_cons]
    by_cases ha : a < x <;> by_cases hb : b < x
    · rw [ite_eq_left (by simpa using hb), ite_eq_left (by simpa using ha),
        List.length_cons, List.length_cons]
      exact Nat.succ_le_succ ih
    · rw [ite_eq_right (by simpa using hb), ite_eq_left (by simpa using ha), List.length_cons]
      exact ih.trans (Nat.le_succ _)
    · omega
    · rw [ite_eq_right (by simpa using hb), ite_eq_right (by simpa using ha)]
      exact ih

private lemma sum_map_min_add_sum_sub_list (l : List ℕ) (k : ℕ) :
    (l.map (min k)).sum + (l.map (· - k)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

private lemma sum_sub_mod_two_of_collapse {p : ℕ} {l : List ℕ} (hsort : l.SortedGE)
    (hpos : ∀ x ∈ l, 0 < x) (heven_if_odd : p % 2 = 1 → l.sum % 2 = 0)
    {q : ℕ}
    (hhead : (l.filter fun x ↦ decide (x % 2 = p % 2 ∧ l.count x % 2 = 1)).head? = some q)
    {ν : List ℕ} (hν : ∀ k : ℕ, k % 2 = p % 2 → Even (ν.count k)) :
    (l.map (· - (q - 1))).sum % 2 = 1 ∧ (ν.map (· - (q - 1))).sum % 2 = 0 := by
  obtain ⟨_, hqP, hmax⟩ := head?_filter_ge hsort _ hhead
  have hq2 := q_ge_two_of_bad_head hsort hpos heven_if_odd hhead
  simp only [decide_eq_true_eq] at hqP
  have hpar : ∀ (xs : List ℕ), (∀ x ∈ xs, q < x → x % 2 = p % 2 → xs.count x % 2 = 0) →
      (xs.count q % 2 = 1 → (xs.map (· - (q - 1))).sum % 2 = 1) ∧
      (xs.count q % 2 = 0 → (xs.map (· - (q - 1))).sum % 2 = 0) := by
    intro xs hxs
    have hpred : ∀ x : ℕ, (x - (q - 1)) % 2 = 1 ↔ q ≤ x ∧ x % 2 = p % 2 := by
      intro x; omega
    have hcnt : ∀ (ts : List ℕ), (ts.map (· - (q - 1))).sum % 2 =
        (ts.filter (fun x ↦ decide (q ≤ x ∧ x % 2 = p % 2))).length % 2 := by
      intro ts
      induction ts with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons, List.filter_cons]
        have hpa := hpred a
        by_cases ha : q ≤ a ∧ a % 2 = p % 2
        · rw [ite_eq_left (by simp [ha]), List.length_cons]
          have ha1 : (a - (q - 1)) % 2 = 1 := hpa.mpr ha
          omega
        · rw [ite_eq_right (by simp [ha])]
          have ha0 : (a - (q - 1)) % 2 = 0 := by
            by_contra h1; exact ha (hpa.mp (by omega))
          omega
    have hsub : (xs.map (· - (q - 1))).sum % 2 =
        (∑ y ∈ ((xs.filter fun x ↦ decide (q ≤ x ∧ x % 2 = p % 2))).toFinset, xs.count y) % 2 := by
      rw [hcnt]
      have hlen : (xs.filter (fun x ↦ decide (q ≤ x ∧ x % 2 = p % 2))).length =
          ∑ y ∈ (xs.filter (fun x ↦ decide (q ≤ x ∧ x % 2 = p % 2))).toFinset, xs.count y := by
        set filt := xs.filter (fun x ↦ decide (q ≤ x ∧ x % 2 = p % 2))
        have h1 : (filt : Multiset ℕ).card =
            ∑ y ∈ filt.toFinset, (filt : Multiset ℕ).count y := by
          rw [← Multiset.toFinset_sum_count_eq]
          congr 1
        rw [Multiset.coe_card] at h1
        rw [h1]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hy
        rw [Multiset.coe_count, List.count_filter]
        simp [hy.2]
      rw [hlen]
    rw [hsub]
    constructor <;> intro hqcnt
    · have hqmem : q ∈ (xs.filter (fun x ↦ decide (q ≤ x ∧ x % 2 = p % 2))).toFinset := by
        rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨List.count_pos_iff.mp (by omega), le_rfl, hqP.1⟩
      have hsplit := Finset.add_sum_erase
        (xs.filter (fun x ↦ decide (q ≤ x ∧ x % 2 = p % 2))).toFinset (fun y ↦ xs.count y) hqmem
      have hrest : (∑ y ∈ ((xs.filter (fun x ↦ decide (q ≤ x ∧ x % 2 = p % 2))).toFinset.erase q),
          xs.count y) % 2 = 0 := by
        rw [Finset.sum_nat_mod, Finset.sum_eq_zero]
        · simp
        · intro y hy
          rw [Finset.mem_erase, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hy
          exact hxs y hy.2.1 (by omega) hy.2.2.2
      omega
    · have hzero : ∀ y ∈ (xs.filter (fun x ↦ decide (q ≤ x ∧ x % 2 = p % 2))).toFinset,
          xs.count y % 2 = 0 := by
        intro y hy
        rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hy
        rcases eq_or_lt_of_le hy.2.1 with rfl | hlt
        · exact hqcnt
        · exact hxs y hy.1 hlt hy.2.2
      rw [Finset.sum_nat_mod, Finset.sum_eq_zero hzero]
      simp
  refine ⟨(hpar l (fun x hx hxq hxp ↦ ?_)).1 hqP.2, ?_⟩
  · by_contra hodd
    have := hmax x hx (by simp only [decide_eq_true_eq]; omega)
    omega
  · have hqev : ν.count q % 2 = 0 := Nat.even_iff.mp (hν q hqP.1)
    exact (hpar ν (fun x _ _ hxp ↦ Nat.even_iff.mp (hν x hxp))).2 hqev

private lemma collapseStepList_dominates {n p : ℕ} (μ ν : n.Partition)
    (hdom : μ.Dominates ν) (hpar : ∀ k : ℕ, k % 2 = p % 2 → Even (ν.parts.count k))
    (heven_if_odd : p % 2 = 1 → n % 2 = 0)
    (hstep : (collapseStepList p (μ.parts.sort (· ≥ ·))).sum = n) :
    let μ' := ofList (collapseStepList p (μ.parts.sort (· ≥ ·))) hstep
    μ.Dominates μ' ∧ μ'.Dominates ν := by
  set l := μ.parts.sort (· ≥ ·)
  have hsort : l.SortedGE := sorted_parts_sortedGE μ
  have hpos : ∀ x ∈ l, 0 < x := fun x hx ↦ sorted_parts_pos μ hx
  have hsum : l.sum = n := by rw [Nat.Partition.sum_sort_parts]
  have hev : p % 2 = 1 → l.sum % 2 = 0 := fun hp ↦ by rw [hsum]; exact heven_if_odd hp
  have hprops := collapseStepList_props hsort hpos hev
  set l' := collapseStepList p l
  set μ' := ofList l' hstep
  have hparts' : μ'.parts = (l' : Multiset ℕ) := ofList_parts_of_pos l' hprops.2.1 hstep
  have hmin_eq : ∀ k : ℕ, (μ'.parts.map (min k)).sum = (l'.map (min k)).sum := by
    intro k; rw [hparts']; simp
  have hmin_μ : ∀ k : ℕ, (μ.parts.map (min k)).sum = (l.map (min k)).sum := by
    intro k; rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq]
  change μ.Dominates μ' ∧ μ'.Dominates ν
  rw [dominates_iff_forall_sum_map_min_le, dominates_iff_forall_sum_map_min_le]
  cases hhead : (l.filter fun x ↦ decide (x % 2 = p % 2 ∧ l.count x % 2 = 1)).head? with
  | none =>
    have hl' : l' = l := collapseStepList_eq_self hhead
    refine ⟨fun k ↦ by rw [hmin_μ, hmin_eq, hl'], fun k ↦ ?_⟩
    rw [hmin_eq, hl', ← hmin_μ]
    exact dominates_iff_forall_sum_map_min_le.mp hdom k
  | some q =>
    have hdom_min := dominates_iff_forall_sum_map_min_le.mp hdom
    have hmin_step : ∀ k : ℕ, (l'.map (min k)).sum =
        (l.map (min k)).sum +
          let idx := (l.zipIdx.filter fun xp ↦ decide (xp.1 = q)).getLast?.map Prod.snd |>.getD 0
          let tail := l.drop (idx + 1)
          let r := if ∃ x ∈ tail, x + 1 < q then
            (tail.filter (fun x ↦ decide (x + 1 < q))).head?.getD 0 else 0
          if r < k ∧ k < q then 1 else 0 :=
      fun k ↦ min_collapseStepList_eq hsort hpos hev hhead
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [hmin_μ, hmin_eq, hmin_step k]; omega
    · rw [hmin_eq, hmin_step k]
      dsimp only
      set idx := (l.zipIdx.filter fun xp ↦ decide (xp.1 = q)).getLast?.map Prod.snd |>.getD 0
      set tail := l.drop (idx + 1)
      set r := if ∃ x ∈ tail, x + 1 < q then
        (tail.filter (fun x ↦ decide (x + 1 < q))).head?.getD 0 else 0
      by_cases hkr : r < k ∧ k < q
      · rw [ite_eq_left hkr]
        by_contra hle
        have hdom_k : (l.map (min k)).sum ≤ (ν.parts.map (min k)).sum := by
          rw [← hmin_μ]; exact hdom_min k
        have heq_k : (l.map (min k)).sum = (ν.parts.map (min k)).sum := by omega
        obtain ⟨hidx, hqget, hdrop_le, hq2⟩ := collapseStepList_spec hsort hpos hev hhead
        have hr_lt_k : r < k := hkr.1
        have hk_lt_q : k < q := hkr.2
        have hr_lt_q1 : r + 1 ≤ q - 1 := by
          by_cases hex' : ∃ x ∈ tail, x + 1 < q
          · have hne : tail.filter (fun y ↦ decide (y + 1 < q)) ≠ [] := by
              obtain ⟨x, hx1, hx2⟩ := hex'
              intro hnil
              have hmem : x ∈ tail.filter (fun y ↦ decide (y + 1 < q)) := by
                rw [List.mem_filter]; exact ⟨hx1, by simpa using hx2⟩
              rw [hnil] at hmem; simp at hmem
            have hhead' := (tail.filter (fun y ↦ decide (y + 1 < q))).head?_eq_some_head hne
            have hmem := List.head_mem hne
            rw [List.mem_filter, decide_eq_true_eq] at hmem
            have hreq : r = (tail.filter (fun y ↦ decide (y + 1 < q))).head hne := by
              dsimp only [r]
              rw [ite_eq_left hex', hhead', Option.getD_some]
            rw [hreq]
            omega
          · dsimp only [r]; rw [ite_eq_right hex']; omega
        have hlidx : l[idx] = q := by
          rw [List.getElem?_eq_getElem hidx] at hqget
          exact Option.some.inj hqget
        have hslope : ∀ j : ℕ, r ≤ j → j < q - 1 →
            (l.filter (fun x ↦ decide (j < x))).length =
              (l.filter (fun x ↦ decide (q - 2 < x))).length := by
          intro j hjr hjlt
          have hsplit := l.take_append_drop idx
          have hdrop : l.drop idx = l[idx] :: tail := List.drop_eq_getElem_cons hidx
          have hleft : ∀ x ∈ l.take idx, q ≤ x := by
            intro x hx
            rw [List.mem_take_iff_getElem] at hx
            obtain ⟨i, hi, rfl⟩ := hx
            have h1 := List.pairwise_iff_getElem.mp hsort.pairwise i idx (by omega) hidx (by omega)
            omega
          have htl : (tail.filter (fun x ↦ decide (j < x))).length =
              (tail.filter (fun x ↦ decide (q - 2 < x))).length :=
            count_tail_filter_lt_r (sortedGE_drop hsort (idx + 1)) hdrop_le j hjr hjlt
          have hl_eq : ∀ m : ℕ, m < q - 1 →
              (l.filter (fun x ↦ decide (m < x))).length =
                (l.take idx).length + 1 + (tail.filter (fun x ↦ decide (m < x))).length := by
            intro m hm
            have hcon := congrArg (fun xs : List ℕ ↦ (xs.filter (fun x ↦ decide (m < x))).length)
              hsplit
            rw [hdrop, List.filter_append, List.length_append, List.filter_cons, hlidx] at hcon
            have hmq : decide (m < q) = true := by simp; omega
            have htake_f : (l.take idx).filter (fun x ↦ decide (m < x)) = l.take idx :=
              List.filter_eq_self.mpr fun x hx ↦ by
                simp only [decide_eq_true_eq]; have := hleft x hx; omega
            rw [ite_eq_left hmq, htake_f, List.length_cons] at hcon
            omega
          rw [hl_eq j hjlt, hl_eq (q - 2) (by omega), htl]
        set C := (l.filter (fun x ↦ decide (q - 2 < x))).length
        have hf_diff : ∀ a b : ℕ, r ≤ a → a ≤ b → b ≤ q - 1 →
            (l.map (min b)).sum = (l.map (min a)).sum + (b - a) * C := by
          intro a b ha hab hb
          induction b with
          | zero =>
            have : a = 0 := by omega
            subst this; simp
          | succ b' ih =>
            rcases eq_or_lt_of_le hab with rfl | hlt
            · simp
            · rw [sum_map_min_succ_sub, ih (by omega) (by omega), hslope b' (by omega) (by omega)]
              have : b' + 1 - a = (b' - a) + 1 := by omega
              rw [this, add_mul, one_mul]; omega
        set νl := ν.parts.sort (· ≥ ·)
        have hνmin : ∀ m : ℕ, (νl.map (min m)).sum = (ν.parts.map (min m)).sum := by
          intro m; rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq]
        set s := (νl.filter (fun x ↦ decide ((k - 1) < x))).length
        have hg_lo : ∀ m : ℕ, m ≤ k →
            (νl.map (min k)).sum - (νl.map (min m)).sum ≥ (k - m) * s := by
          intro m hm
          have hrec : ∀ d : ℕ, m + d ≤ k →
              (νl.map (min (m + d))).sum ≥ (νl.map (min m)).sum + d * s := by
            intro d hd
            induction d with
            | zero => simp
            | succ d' ih =>
              rw [← add_assoc, sum_map_min_succ_sub]
              have h1 := ih (by omega)
              have h2 : s ≤ (νl.filter (fun x ↦ decide (m + d' < x))).length :=
                filter_length_antitone νl (by omega)
              have : (d' + 1) * s = d' * s + s := by ring
              omega
          have hthis := hrec (k - m) (by omega)
          rw [Nat.add_sub_cancel' hm] at hthis
          omega
        have hg_hi : ∀ m : ℕ, k ≤ m →
            (νl.map (min m)).sum ≤ (νl.map (min k)).sum + (m - k) * s := by
          intro m hm
          have hrec : ∀ d : ℕ, (νl.map (min (k + d))).sum ≤ (νl.map (min k)).sum + d * s := by
            intro d
            induction d with
            | zero => simp
            | succ d' ih =>
              rw [← add_assoc, sum_map_min_succ_sub]
              have h2 : (νl.filter (fun x ↦ decide (k + d' < x))).length ≤ s :=
                filter_length_antitone νl (by omega)
              have : (d' + 1) * s = d' * s + s := by ring
              omega
          have hthis := hrec (m - k)
          rw [Nat.add_sub_cancel' hm] at hthis
          exact hthis
        have hfr_le : (l.map (min r)).sum ≤ (νl.map (min r)).sum := by
          rw [hνmin, ← hmin_μ]; exact hdom_min r
        have heq_k' : (l.map (min k)).sum = (νl.map (min k)).sum := heq_k.trans (hνmin k).symm
        have hs_le_C : s ≤ C := by
          have h1 := hg_lo r hr_lt_k.le
          have h2 := hf_diff r k le_rfl hr_lt_k.le (by omega)
          have hkr_pos : 0 < k - r := by omega
          have h3 : (k - r) * s ≤ (k - r) * C := by omega
          exact Nat.le_of_mul_le_mul_left h3 hkr_pos
        have hq_eq : (l.map (min (q - 1))).sum = (νl.map (min (q - 1))).sum := by
          have h1 := hg_hi (q - 1) (by omega)
          have h2 := hf_diff k (q - 1) hr_lt_k.le (by omega) le_rfl
          have h3 : (q - 1 - k) * s ≤ (q - 1 - k) * C := Nat.mul_le_mul_left _ hs_le_C
          have hfq_le : (l.map (min (q - 1))).sum ≤ (νl.map (min (q - 1))).sum := by
            rw [hνmin, ← hmin_μ]; exact hdom_min (q - 1)
          omega
        have h1sum : (l.map (min (q - 1))).sum + (l.map (· - (q - 1))).sum = n := by
          rw [sum_map_min_add_sum_sub_list l (q - 1), hsum]
        have h2sum : (νl.map (min (q - 1))).sum + (νl.map (· - (q - 1))).sum = n := by
          rw [sum_map_min_add_sum_sub_list νl (q - 1), Nat.Partition.sum_sort_parts]
        have hsub_eq : (l.map (· - (q - 1))).sum = (νl.map (· - (q - 1))).sum := by omega
        have hmod := sum_sub_mod_two_of_collapse hsort hpos hev hhead
          (fun m hm ↦ by rw [count_sort_parts]; exact hpar m hm)
        have hmod1 : (νl.map (· - (q - 1))).sum % 2 = 1 := hsub_eq ▸ hmod.1
        have hmod2 : (νl.map (· - (q - 1))).sum % 2 = 0 := hmod.2
        omega
      · rw [ite_eq_right hkr, add_zero, ← hmin_μ]
        exact hdom_min k

private noncomputable def collapseList (p : ℕ) (l : List ℕ) : List ℕ :=
  match (l.filter fun x ↦ decide (x % 2 = p % 2 ∧ l.count x % 2 = 1)).head? with
  | none => l
  | some q =>
    if _h : 2 ≤ q ∧ ((collapseStepList p l).map (· ^ 2)).sum < (l.map (· ^ 2)).sum then
      collapseList p (collapseStepList p l)
    else l
termination_by (l.map (· ^ 2)).sum
decreasing_by exact _h.2

private lemma collapseList_eq_self {p : ℕ} {l : List ℕ}
    (hnone : (l.filter fun x ↦ decide (x % 2 = p % 2 ∧ l.count x % 2 = 1)).head? = none) :
    collapseList p l = l := by
  rw [collapseList, hnone]

private lemma collapseList_step {p : ℕ} {l : List ℕ} (hsort : l.SortedGE)
    (hpos : ∀ x ∈ l, 0 < x) (heven_if_odd : p % 2 = 1 → l.sum % 2 = 0)
    {q : ℕ}
    (hhead : (l.filter fun x ↦ decide (x % 2 = p % 2 ∧ l.count x % 2 = 1)).head? = some q) :
    collapseList p l = collapseList p (collapseStepList p l) := by
  have hq2 := q_ge_two_of_bad_head hsort hpos heven_if_odd hhead
  have hdec := collapseStepList_ne_of_head? hsort hpos heven_if_odd hhead
  conv_lhs => rw [collapseList]
  rw [hhead]
  exact dite_eq_left ⟨hq2, Nat.lt_of_add_right_lt hdec⟩

private lemma collapseList_fixed {p : ℕ} {l : List ℕ} (hsort : l.SortedGE)
    (hpos : ∀ x ∈ l, 0 < x) (heven_if_odd : p % 2 = 1 → l.sum % 2 = 0) :
    (∀ x : ℕ, x % 2 = p % 2 → Even ((collapseList p l).count x)) ∧
      (collapseList p l).SortedGE ∧
      (∀ x ∈ collapseList p l, 0 < x) ∧
      (collapseList p l).sum = l.sum := by
  have hind : ∀ (m : ℕ) (xs : List ℕ), (xs.map (· ^ 2)).sum = m → xs.SortedGE →
      (∀ x ∈ xs, 0 < x) → (p % 2 = 1 → xs.sum % 2 = 0) →
      (∀ x : ℕ, x % 2 = p % 2 → Even ((collapseList p xs).count x)) ∧
        (collapseList p xs).SortedGE ∧
        (∀ x ∈ collapseList p xs, 0 < x) ∧
        (collapseList p xs).sum = xs.sum := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro xs hm hxsort hxpos hxev
      cases hhead : (xs.filter fun x ↦ decide (x % 2 = p % 2 ∧ xs.count x % 2 = 1)).head? with
      | none =>
        rw [collapseList_eq_self hhead]
        refine ⟨fun x hxp ↦ ?_, hxsort, hxpos, rfl⟩
        by_contra hodd
        rw [Nat.even_iff] at hodd
        have hxodd : xs.count x % 2 = 1 := by omega
        have hxmem : x ∈ xs := List.count_pos_iff.mp (by omega)
        have hmem : x ∈ xs.filter (fun x ↦ decide (x % 2 = p % 2 ∧ xs.count x % 2 = 1)) := by
          rw [List.mem_filter]; exact ⟨hxmem, by simp [hxp, hxodd]⟩
        cases h : xs.filter (fun x ↦ decide (x % 2 = p % 2 ∧ xs.count x % 2 = 1)) with
        | nil => rw [h] at hmem; simp at hmem
        | cons a t => rw [h] at hhead; simp at hhead
      | some q =>
        have hdec := collapseStepList_ne_of_head? hxsort hxpos hxev hhead
        have hprops := collapseStepList_props hxsort hxpos hxev
        have hm1 : ((collapseStepList p xs).map (· ^ 2)).sum < m := by
          exact Nat.lt_of_lt_of_le (Nat.lt_of_add_right_lt hdec) hm.le
        have hres := ih ((collapseStepList p xs).map (· ^ 2)).sum hm1
          (collapseStepList p xs) rfl hprops.1 hprops.2.1
          (fun hp ↦ by rw [hprops.2.2]; exact hxev hp)
        rw [collapseList_step hxsort hxpos hxev hhead]
        exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.trans hprops.2.2⟩
  exact hind _ l rfl hsort hpos heven_if_odd

private lemma collapseList_of_fixed {p : ℕ} {l : List ℕ}
    (hpar : ∀ x : ℕ, x % 2 = p % 2 → Even (l.count x)) : collapseList p l = l := by
  have hnone : (l.filter fun x ↦ decide (x % 2 = p % 2 ∧ l.count x % 2 = 1)).head? = none := by
    by_contra hne
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hne
    have hmem := List.mem_of_head? hq
    rw [List.mem_filter, decide_eq_true_eq] at hmem
    have := Nat.even_iff.mp (hpar q hmem.2.1)
    omega
  exact collapseList_eq_self hnone

/-- The **$B$-collapse** $\mu_B$ of a partition $\mu$ of $n$: the unique largest partition in
$\mathcal{P}_1(n)$ dominated by $\mu$. -/
noncomputable def bCollapse {n : ℕ} (μ : n.Partition) : n.Partition :=
  ofList (collapseList 0 (μ.parts.sort (· ≥ ·)))
    ((collapseList_fixed (sorted_parts_sortedGE μ) (fun x hx ↦ sorted_parts_pos μ hx)
      (by simp)).2.2.2.trans μ.sum_sort_parts)

/-- The **$C$-collapse** $\mu_C$ of a partition $\mu$ of an even integer `n`: the unique largest
partition in $\mathcal{P}_{-1}(n)$ dominated by $\mu$. -/
noncomputable def cCollapse {n : ℕ} (μ : n.Partition) (hn : Even n) : n.Partition :=
  ofList (collapseList 1 (μ.parts.sort (· ≥ ·)))
    ((collapseList_fixed (sorted_parts_sortedGE μ) (fun x hx ↦ sorted_parts_pos μ hx)
      (fun _ ↦ by rw [μ.sum_sort_parts]; exact Nat.even_iff.mp hn)).2.2.2.trans μ.sum_sort_parts)

private lemma bCollapse_parts {n : ℕ} (μ : n.Partition) :
    μ.bCollapse.parts = (collapseList 0 (μ.parts.sort (· ≥ ·)) : Multiset ℕ) :=
  ofList_parts_of_pos _
    (collapseList_fixed (sorted_parts_sortedGE μ) (fun x hx ↦ sorted_parts_pos μ hx)
      (by simp)).2.2.1 _

private lemma cCollapse_parts {n : ℕ} (μ : n.Partition) (hn : Even n) :
    (μ.cCollapse hn).parts = (collapseList 1 (μ.parts.sort (· ≥ ·)) : Multiset ℕ) :=
  ofList_parts_of_pos _
    (collapseList_fixed (sorted_parts_sortedGE μ) (fun x hx ↦ sorted_parts_pos μ hx)
      (fun _ ↦ by rw [μ.sum_sort_parts]; exact Nat.even_iff.mp hn)).2.2.1 _

/-- The $B$-collapse $\mu_B$ lies in $\mathcal{P}_1(n)$. -/
theorem bCollapse_isEvenPartEvenMult {n : ℕ} (μ : n.Partition) :
    μ.bCollapse.IsEvenPartEvenMult := by
  intro k hk
  rw [bCollapse_parts, Multiset.coe_count]
  exact (collapseList_fixed (sorted_parts_sortedGE μ) (fun x hx ↦ sorted_parts_pos μ hx)
    (by simp)).1 k (Nat.even_iff.mp hk)

/-- The $C$-collapse $\mu_C$ lies in $\mathcal{P}_{-1}(n)$. -/
theorem cCollapse_isOddPartEvenMult {n : ℕ} (μ : n.Partition) (hn : Even n) :
    (μ.cCollapse hn).IsOddPartEvenMult := by
  intro k hk
  rw [cCollapse_parts, Multiset.coe_count]
  exact (collapseList_fixed (sorted_parts_sortedGE μ) (fun x hx ↦ sorted_parts_pos μ hx)
    (fun _ ↦ by rw [μ.sum_sort_parts]; exact Nat.even_iff.mp hn)).1 k (Nat.odd_iff.mp hk)

private lemma dominates_collapse_aux {n p : ℕ} (hp_ev : p % 2 = 1 → n % 2 = 0)
    (ξ : n.Partition) :
    ξ.Dominates (ofList (collapseList p (ξ.parts.sort (· ≥ ·)))
      ((collapseList_fixed (sorted_parts_sortedGE ξ) (fun x hx ↦ sorted_parts_pos ξ hx)
        (fun h ↦ by rw [ξ.sum_sort_parts]; exact hp_ev h)).2.2.2.trans ξ.sum_sort_parts)) := by
  have hind : ∀ (m : ℕ) (μ : n.Partition), ((μ.parts.sort (· ≥ ·)).map (· ^ 2)).sum = m →
      μ.Dominates (ofList (collapseList p (μ.parts.sort (· ≥ ·)))
        ((collapseList_fixed (sorted_parts_sortedGE μ) (fun x hx ↦ sorted_parts_pos μ hx)
          (fun h ↦ by rw [μ.sum_sort_parts]; exact hp_ev h)).2.2.2.trans μ.sum_sort_parts)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro μ hm
      set l := μ.parts.sort (· ≥ ·)
      have hev : p % 2 = 1 → l.sum % 2 = 0 := fun h ↦ by rw [μ.sum_sort_parts]; exact hp_ev h
      have hsort := sorted_parts_sortedGE μ
      have hpos : ∀ x ∈ l, 0 < x := fun x hx ↦ sorted_parts_pos μ hx
      cases hhead : (l.filter fun x ↦ decide (x % 2 = p % 2 ∧ l.count x % 2 = 1)).head? with
      | none =>
        have hcol : collapseList p l = l := collapseList_eq_self hhead
        rw [dominates_iff_forall_sum_map_min_le]
        intro k
        have hparts : (ofList (collapseList p l)
            ((collapseList_fixed hsort hpos hev).2.2.2.trans μ.sum_sort_parts)).parts =
            (l : Multiset ℕ) := by
          rw [ofList_parts_of_pos _ (collapseList_fixed hsort hpos hev).2.2.1, hcol]
        rw [hparts, Multiset.map_coe, Multiset.sum_coe,
          ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq]
      | some q =>
        have hdec := collapseStepList_ne_of_head? hsort hpos hev hhead
        have hprops := collapseStepList_props hsort hpos hev
        have hsum_step : (collapseStepList p l).sum = n := hprops.2.2.trans μ.sum_sort_parts
        set μ1 := ofList (collapseStepList p l) hsum_step
        have hsort1 : μ1.parts.sort (· ≥ ·) = collapseStepList p l :=
          sort_ofList_of_sortedGE_pos _ hprops.2.1 hprops.1 hsum_step
        have hm1 : ((μ1.parts.sort (· ≥ ·)).map (· ^ 2)).sum < m := by
          rw [hsort1]; exact Nat.lt_of_lt_of_le (Nat.lt_of_add_right_lt hdec) hm.le
        have hih := ih ((μ1.parts.sort (· ≥ ·)).map (· ^ 2)).sum hm1 μ1 rfl
        have hμ_dom_μ1 : μ.Dominates μ1 := by
          rw [dominates_iff_forall_sum_map_min_le]
          intro k
          have hp1 : μ1.parts = (collapseStepList p l : Multiset ℕ) :=
            ofList_parts_of_pos _ hprops.2.1 hsum_step
          have hminμ : (μ.parts.map (min k)).sum = (l.map (min k)).sum := by
            rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq]
          rw [hminμ, hp1, Multiset.map_coe, Multiset.sum_coe,
            min_collapseStepList_eq hsort hpos hev hhead]
          exact Nat.le_add_right _ _
        have hcol_eq : collapseList p l = collapseList p (μ1.parts.sort (· ≥ ·)) := by
          rw [hsort1]
          exact collapseList_step hsort hpos hev hhead
        have hres := hμ_dom_μ1.trans hih
        convert hres using 1
        apply Nat.Partition.ext
        rw [ofList_parts_of_pos _ (collapseList_fixed hsort hpos hev).2.2.1,
          ofList_parts_of_pos _ (collapseList_fixed (sorted_parts_sortedGE μ1)
            (fun x hx ↦ sorted_parts_pos μ1 hx)
            (fun h ↦ by rw [μ1.sum_sort_parts]; exact hp_ev h)).2.2.1, hcol_eq]
  exact hind _ ξ rfl

private lemma collapse_dominates_aux {n p : ℕ} (hp_ev : p % 2 = 1 → n % 2 = 0)
    {μ ν : n.Partition} (hdom : μ.Dominates ν)
    (hpar : ∀ k : ℕ, k % 2 = p % 2 → Even (ν.parts.count k)) :
    (ofList (collapseList p (μ.parts.sort (· ≥ ·)))
      ((collapseList_fixed (sorted_parts_sortedGE μ) (fun x hx ↦ sorted_parts_pos μ hx)
        (fun h ↦ by rw [μ.sum_sort_parts]; exact hp_ev h)).2.2.2.trans
          μ.sum_sort_parts)).Dominates ν := by
  have hind : ∀ (m : ℕ) (ξ : n.Partition), ((ξ.parts.sort (· ≥ ·)).map (· ^ 2)).sum = m →
      ξ.Dominates ν →
      (ofList (collapseList p (ξ.parts.sort (· ≥ ·)))
        ((collapseList_fixed (sorted_parts_sortedGE ξ) (fun x hx ↦ sorted_parts_pos ξ hx)
          (fun h ↦ by rw [ξ.sum_sort_parts]; exact hp_ev h)).2.2.2.trans
            ξ.sum_sort_parts)).Dominates ν := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro ξ hm hξν
      set l := ξ.parts.sort (· ≥ ·)
      have hev : p % 2 = 1 → l.sum % 2 = 0 := fun h ↦ by rw [ξ.sum_sort_parts]; exact hp_ev h
      have hsort := sorted_parts_sortedGE ξ
      have hpos : ∀ x ∈ l, 0 < x := fun x hx ↦ sorted_parts_pos ξ hx
      cases hhead : (l.filter fun x ↦ decide (x % 2 = p % 2 ∧ l.count x % 2 = 1)).head? with
      | none =>
        have hcol : collapseList p l = l := collapseList_eq_self hhead
        convert hξν using 1
        apply Nat.Partition.ext
        rw [ofList_parts_of_pos _ (collapseList_fixed hsort hpos hev).2.2.1, hcol]
        exact Multiset.sort_eq ξ.parts (· ≥ ·)
      | some q =>
        have hdec := collapseStepList_ne_of_head? hsort hpos hev hhead
        have hprops := collapseStepList_props hsort hpos hev
        have hsum_step : (collapseStepList p l).sum = n := hprops.2.2.trans ξ.sum_sort_parts
        have hstep := collapseStepList_dominates ξ ν hξν hpar hp_ev hsum_step
        set ξ1 := ofList (collapseStepList p l) hsum_step
        have hsort1 : ξ1.parts.sort (· ≥ ·) = collapseStepList p l :=
          sort_ofList_of_sortedGE_pos _ hprops.2.1 hprops.1 hsum_step
        have hm1 : ((ξ1.parts.sort (· ≥ ·)).map (· ^ 2)).sum < m := by
          rw [hsort1]; exact Nat.lt_of_lt_of_le (Nat.lt_of_add_right_lt hdec) hm.le
        have hih := ih ((ξ1.parts.sort (· ≥ ·)).map (· ^ 2)).sum hm1 ξ1 rfl hstep.2
        have hcol_eq : collapseList p l = collapseList p (ξ1.parts.sort (· ≥ ·)) := by
          rw [hsort1]
          exact collapseList_step hsort hpos hev hhead
        convert hih using 1
        apply Nat.Partition.ext
        rw [ofList_parts_of_pos _ (collapseList_fixed hsort hpos hev).2.2.1,
          ofList_parts_of_pos _ (collapseList_fixed (sorted_parts_sortedGE ξ1)
            (fun x hx ↦ sorted_parts_pos ξ1 hx)
            (fun h ↦ by rw [ξ1.sum_sort_parts]; exact hp_ev h)).2.2.1, hcol_eq]
  exact hind _ μ rfl hdom

/-- Every partition dominates its $B$-collapse. -/
theorem dominates_bCollapse {n : ℕ} (μ : n.Partition) : μ.Dominates μ.bCollapse :=
  dominates_collapse_aux (p := 0) (by simp) μ

/-- Dominance maximality of the $B$-collapse: if `μ` dominates `ν` and `ν ∈ P_1(n)`, then `μ_B`
dominates `ν`. -/
theorem bCollapse_dominates_of_isEvenPartEvenMult {n : ℕ} {μ ν : n.Partition}
    (hdom : μ.Dominates ν) (hν : ν.IsEvenPartEvenMult) : μ.bCollapse.Dominates ν :=
  collapse_dominates_aux (p := 0) (by simp) hdom fun k hk ↦ hν k (Nat.even_iff.mpr hk)

/-- Every partition of an even integer dominates its $C$-collapse. -/
theorem dominates_cCollapse {n : ℕ} (μ : n.Partition) (hn : Even n) :
    μ.Dominates (μ.cCollapse hn) :=
  dominates_collapse_aux (p := 1) (fun _ ↦ Nat.even_iff.mp hn) μ

/-- Dominance maximality of the $C$-collapse: if `μ` dominates `ν` and `ν ∈ P_{-1}(n)`, then `μ_C`
dominates `ν`. -/
theorem cCollapse_dominates_of_isOddPartEvenMult {n : ℕ} {μ ν : n.Partition} (hn : Even n)
    (hdom : μ.Dominates ν) (hν : ν.IsOddPartEvenMult) : (μ.cCollapse hn).Dominates ν :=
  collapse_dominates_aux (p := 1) (fun _ ↦ Nat.even_iff.mp hn) hdom
    fun k hk ↦ hν k (Nat.odd_iff.mpr hk)

/-- Fixed-point characterization of $B$-collapse: `μ_B = μ ↔ μ ∈ P_1(n)`. -/
@[simp]
theorem bCollapse_eq_self_iff {n : ℕ} (μ : n.Partition) :
    μ.bCollapse = μ ↔ μ.IsEvenPartEvenMult := by
  refine ⟨fun h ↦ h ▸ μ.bCollapse_isEvenPartEvenMult, fun h ↦ ?_⟩
  apply Nat.Partition.ext
  rw [bCollapse_parts, collapseList_of_fixed]
  · exact Multiset.sort_eq μ.parts (· ≥ ·)
  · intro x hx
    rw [count_sort_parts]
    exact h x (Nat.even_iff.mpr hx)

/-- Idempotence of $B$-collapse. -/
@[simp]
theorem bCollapse_bCollapse {n : ℕ} (μ : n.Partition) :
    μ.bCollapse.bCollapse = μ.bCollapse :=
  (bCollapse_eq_self_iff _).mpr μ.bCollapse_isEvenPartEvenMult

/-- Fixed-point characterization of $C$-collapse: `μ_C = μ ↔ μ ∈ P_{-1}(n)`. -/
@[simp]
theorem cCollapse_eq_self_iff {n : ℕ} (μ : n.Partition) (hn : Even n) :
    μ.cCollapse hn = μ ↔ μ.IsOddPartEvenMult := by
  refine ⟨fun h ↦ h ▸ μ.cCollapse_isOddPartEvenMult hn, fun h ↦ ?_⟩
  apply Nat.Partition.ext
  rw [cCollapse_parts, collapseList_of_fixed]
  · exact Multiset.sort_eq μ.parts (· ≥ ·)
  · intro x hx
    rw [count_sort_parts]
    exact h x (Nat.odd_iff.mpr hx)

/-- Idempotence of $C$-collapse. -/
@[simp]
theorem cCollapse_cCollapse {n : ℕ} (μ : n.Partition) (hn : Even n) :
    (μ.cCollapse hn).cCollapse hn = μ.cCollapse hn :=
  (cCollapse_eq_self_iff _ hn).mpr (μ.cCollapse_isOddPartEvenMult hn)

/-- Uniqueness characterization of $B$-collapse: `μ_B = ν` iff `ν ∈ P_1(n)`, `μ` dominates `ν`,
and `ν` dominates every `ξ ∈ P_1(n)` dominated by `μ`. -/
theorem bCollapse_eq_iff {n : ℕ} (μ ν : n.Partition) :
    μ.bCollapse = ν ↔
      ν.IsEvenPartEvenMult ∧ μ.Dominates ν ∧
        ∀ ξ : n.Partition, ξ.IsEvenPartEvenMult → μ.Dominates ξ → ν.Dominates ξ := by
  constructor
  · rintro rfl
    exact ⟨μ.bCollapse_isEvenPartEvenMult, μ.dominates_bCollapse,
      fun _ hξ hdom ↦ bCollapse_dominates_of_isEvenPartEvenMult hdom hξ⟩
  · rintro ⟨hν, hμν, hmax⟩
    exact (bCollapse_dominates_of_isEvenPartEvenMult hμν hν).antisymm
      (hmax μ.bCollapse μ.bCollapse_isEvenPartEvenMult μ.dominates_bCollapse)

/-- Uniqueness characterization of $C$-collapse. -/
theorem cCollapse_eq_iff {n : ℕ} (μ ν : n.Partition) (hn : Even n) :
    μ.cCollapse hn = ν ↔
      ν.IsOddPartEvenMult ∧ μ.Dominates ν ∧
        ∀ ξ : n.Partition, ξ.IsOddPartEvenMult → μ.Dominates ξ → ν.Dominates ξ := by
  constructor
  · rintro rfl
    exact ⟨μ.cCollapse_isOddPartEvenMult hn, μ.dominates_cCollapse hn,
      fun _ hξ hdom ↦ cCollapse_dominates_of_isOddPartEvenMult hn hdom hξ⟩
  · rintro ⟨hν, hμν, hmax⟩
    exact (cCollapse_dominates_of_isOddPartEvenMult hn hμν hν).antisymm
      (hmax (μ.cCollapse hn) (μ.cCollapse_isOddPartEvenMult hn) (μ.dominates_cCollapse hn))

end Nat.Partition
