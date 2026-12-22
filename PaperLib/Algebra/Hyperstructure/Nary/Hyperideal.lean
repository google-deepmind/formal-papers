/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Hyperstructure.Nary.Morphism
public import Mathlib.Order.GaloisConnection.Basic

import Mathlib.Data.Set.Lattice.Indexed

/-!
# Hyperideals, Complete Lattice, Quotients-by-Element, and Multiplicative Subsets

This module develops the theory of hyperideals, unital subhyperrings, and $n$-ary multiplicative
subsets in Krasner $(m,n)$-hyperrings on top of `PaperLib.Algebra.Hyperstructure.Nary.Morphism`
under standard Lean axioms:

1. **Hyperideals (`PaperLib.Hyperstructure.Nary.MNHyperideal`) and binary characterization**:
   nonempty $m$-ary additive subhypergroups absorbing $n$-ary multiplication in every slot,
   automatic `0 ∈ I` and `-x ∈ I` whenever `2 ≤ n`, prefix-folding of `hadd` into `binHadd`,
   and the zero/negation/`binHadd` constructor `MNHyperideal.ofZeroNegBinHadd`.
2. **Complete lattice, span, ideal product, colon, comap, and subhyperrings**:
   `CompleteLattice (MNHyperideal R m n)` with `⊥ = {0}`, `⊤ = Set.univ`, `⊓ = (· ∩ ·)`, and
   `⊔ = binHaddSet`, properness (`IsProper`), Galois-inserted `span`, principal hyperideals
   `span_singleton_eq`, `hyperidealProd`, colon hyperideal `I.colon s`, preimage `I.comap f`,
   and unital commutative subhyperrings `KrasnerMNSubhyperring`.
3. **$n$-ary multiplicative subsets and invertible elements**:
   `IsNaryMultiplicative`, closure under induced binary and iterated $n$-ary products,
   homomorphism images, `IsInvertible`, and `unitSet`.

## Main definitions

* `PaperLib.Hyperstructure.Nary.MNHyperideal`,
  `PaperLib.Hyperstructure.Nary.MNHyperideal.ofZeroNegBinHadd`: hyperideals of a Krasner
  $(m,n)$-hyperring and their binary characterization constructor.
* `PaperLib.Hyperstructure.Nary.MNHyperideal.IsProper`,
  `PaperLib.Hyperstructure.Nary.MNHyperideal.span`,
  `PaperLib.Hyperstructure.Nary.MNHyperideal.gi`,
  `PaperLib.Hyperstructure.Nary.MNHyperideal.hyperidealProd`,
  `PaperLib.Hyperstructure.Nary.MNHyperideal.colon`,
  `PaperLib.Hyperstructure.Nary.MNHyperideal.comap`: properness, span Galois insertion,
  hyperideal product, colon hyperideal, and homomorphism preimage.
* `PaperLib.Hyperstructure.Nary.KrasnerMNSubhyperring`,
  `PaperLib.Hyperstructure.Nary.KrasnerMNSubhyperring.subtype`: unital commutative subhyperrings
  and their inclusion homomorphisms.
* `PaperLib.Hyperstructure.Nary.IsNaryMultiplicative`,
  `PaperLib.Hyperstructure.Nary.IsInvertible`,
  `PaperLib.Hyperstructure.Nary.unitSet`: $n$-ary multiplicative subsets and invertible elements.

## Main results

* `PaperLib.Hyperstructure.Nary.MNHyperideal.zero_mem_of_two_le`,
  `PaperLib.Hyperstructure.Nary.MNHyperideal.neg_mem_of_two_le`,
  `PaperLib.Hyperstructure.Nary.MNHyperideal.hadd_subset_of_zero_binHadd`: automatic `0` and `-`
  closure for `2 ≤ n` and prefix-folding equivalence with `binHadd`.
* `PaperLib.Hyperstructure.Nary.MNHyperideal.instCompleteLattice`,
  `PaperLib.Hyperstructure.Nary.MNHyperideal.span_singleton_eq`: complete lattice structure on
  hyperideals and principal hyperideal formula $\langle x \rangle = \{r \star x \mid r \in R\}$.
* `PaperLib.Hyperstructure.Nary.KrasnerMNSubhyperring.instUnitalCommKrasnerMNHyperring`:
  inherited unital commutative Krasner $(m,n)$-hyperring structure on subhyperrings.
* `PaperLib.Hyperstructure.Nary.IsNaryMultiplicative.iterNmul_mem`,
  `PaperLib.Hyperstructure.Nary.MNHyperideal.IsProper.disjoint_unitSet`: iterated product closure
  and disjointness of proper hyperideals from units.

## References

* R. Ameri and M. Norouzi, *Prime and primary hyperideals in Krasner $(m,n)$-hyperrings*,
  European Journal of Combinatorics **34** (2013), no. 2, 379–390,
  doi:10.1016/j.ejc.2012.08.002.
* S. Mirvakili and B. Davvaz, *Relations on Krasner $(m,n)$-hyperrings*, European Journal of
  Combinatorics **31** (2010), no. 3, 790–802, doi:10.1016/j.ejc.2009.07.006.
* P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Advances in Mathematics
  **5**, Springer, 2003, doi:10.1007/978-1-4757-3714-1.
* B. Davvaz, *Polygroup Theory and Related Systems*, World Scientific, 2012,
  doi:10.1142/8593.
* M. Anbarloei, *Extensions of $n$-ary prime hyperideals via an $n$-ary multiplicative subset in
  a Krasner $(m,n)$-hyperring*, arXiv:2205.15318 (2022) (source licensed under CC BY 4.0).

## Tags

hyperstructure, Krasner hyperring, n-ary hyperring, hyperideal, subhyperring, multiplicative subset
-/

public section

open Hyperstructure.Nary

namespace PaperLib.Hyperstructure.Nary

/-! ### Section 1: Hyperideals and Induced Binary Characterization -/

/-- A hyperideal of a Krasner $(m,n)$-hyperring carrier `R`: a nonempty $m$-ary additive
subhypergroup absorbing $n$-ary products whenever at least one factor lies in the carrier. -/
structure MNHyperideal (R : Type*) (m n : ℕ) [CanonicalNaryHypergroup R m] [NaryMul R n] where
  /-- Underlying subset of `R`. -/
  carrier : Set R
  /-- Nonemptiness of the hyperideal carrier. -/
  nonempty' : carrier.Nonempty
  /-- Closure under $m$-ary hyperaddition. -/
  hadd_mem' : ∀ v : Fin m → R, (∀ i, v i ∈ carrier) → NaryHyperAdd.hadd v ⊆ carrier
  /-- Subhypergroup reproduction in every slot. -/
  hadd_quasi' : ∀ a : Fin m → R, (∀ i, a i ∈ carrier) → ∀ b ∈ carrier, ∀ i : Fin m,
    ∃ x ∈ carrier, b ∈ NaryHyperAdd.hadd (Function.update a i x)
  /-- Absorption of $n$-ary products in every slot. -/
  nmul_mem' : ∀ (x : Fin n → R) (i : Fin n), x i ∈ carrier → NaryMul.nmul x ∈ carrier

namespace MNHyperideal
section Basic
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [NaryMul R n]

instance instSetLike : SetLike (MNHyperideal R m n) R where
  coe I := I.carrier
  coe_injective I J h := by cases I; cases J; congr

instance instPartialOrder : PartialOrder (MNHyperideal R m n) :=
  .ofSetLike (MNHyperideal R m n)

/-- Membership in `I.carrier` agrees with `SetLike` membership. -/
@[simp, grind =] lemma mem_carrier {I : MNHyperideal R m n} {x : R} :
    x ∈ I.carrier ↔ x ∈ I := Iff.rfl

/-- Membership in an `MNHyperideal` built from `mk` reduces to carrier membership. -/
@[simp, grind =] lemma mem_mk {s : Set R} {hne hadd hquasi hnmul} {x : R} :
    x ∈ (⟨s, hne, hadd, hquasi, hnmul⟩ : MNHyperideal R m n) ↔ x ∈ s := Iff.rfl

/-- Extensionality for hyperideals. -/
@[ext] theorem ext {I J : MNHyperideal R m n} (h : ∀ x, x ∈ I ↔ x ∈ J) : I = J :=
  SetLike.ext h

/-- Every hyperideal is nonempty. -/
theorem nonempty (I : MNHyperideal R m n) : (I : Set R).Nonempty := I.nonempty'

/-- A hyperideal forms an $m$-ary subhypergroup under hyperaddition. -/
theorem isSubhypergroup (I : MNHyperideal R m n) :
    NaryHyperop.IsSubhypergroup (NaryHyperAdd.hadd (H := R) (m := m)) (I : Set R) :=
  ⟨I.nonempty', I.hadd_mem', I.hadd_quasi'⟩

/-- Hyperideals are closed under $m$-ary hyperaddition. -/
theorem hadd_mem (I : MNHyperideal R m n) {v : Fin m → R} (hv : ∀ i, v i ∈ I) :
    NaryHyperAdd.hadd v ⊆ (I : Set R) :=
  I.hadd_mem' v hv

/-- Reproduction inside a hyperideal. -/
theorem hadd_quasi (I : MNHyperideal R m n) {a : Fin m → R} (ha : ∀ i, a i ∈ I) {b : R}
    (hb : b ∈ I) (i : Fin m) :
    ∃ x ∈ I, b ∈ NaryHyperAdd.hadd (Function.update a i x) :=
  I.hadd_quasi' a ha b hb i

/-- Hyperideals absorb $n$-ary products in every slot. -/
theorem nmul_mem (I : MNHyperideal R m n) {x : Fin n → R} (i : Fin n) (hx : x i ∈ I) :
    NaryMul.nmul x ∈ I :=
  I.nmul_mem' x i hx

/-- The improper hyperideal `⊤` with carrier `Set.univ`. -/
instance instTop : Top (MNHyperideal R m n) where
  top :=
    { carrier := Set.univ
      nonempty' := ⟨0, trivial⟩
      hadd_mem' := fun _ _ _ _ ↦ trivial
      hadd_quasi' := fun a _ b _ i ↦ by
        obtain ⟨x, hx⟩ := NaryHypergroup.hadd_quasi a b i
        exact ⟨x, trivial, hx⟩
      nmul_mem' := fun _ _ _ ↦ trivial }

/-- Every element of `R` belongs to `⊤`. -/
@[simp] lemma mem_top (x : R) : x ∈ (⊤ : MNHyperideal R m n) := trivial

/-- Underlying set of `⊤` is `Set.univ`. -/
@[simp] lemma coe_top : ((⊤ : MNHyperideal R m n) : Set R) = Set.univ := rfl

instance instInhabited : Inhabited (MNHyperideal R m n) := ⟨⊤⟩

/-- Properness of a hyperideal: `I ≠ ⊤`. -/
@[expose]
def IsProper (I : MNHyperideal R m n) : Prop := (I : Set R) ≠ Set.univ

/-- Definitional unfolding of `MNHyperideal.IsProper`. -/
theorem isProper_def (I : MNHyperideal R m n) : I.IsProper ↔ (I : Set R) ≠ Set.univ := Iff.rfl

/-- Characterization of `MNHyperideal.IsProper`. -/
@[grind =] lemma isProper_iff {I : MNHyperideal R m n} :
    I.IsProper ↔ (I : Set R) ≠ Set.univ := Iff.rfl

/-- A hyperideal `I` is proper iff `I ≠ ⊤`. -/
theorem isProper_iff_ne_top {I : MNHyperideal R m n} : I.IsProper ↔ I ≠ ⊤ := by
  rw [isProper_iff, ← coe_top (R := R) (m := m) (n := n), SetLike.coe_ne_coe]

/-- A hyperideal `I` is proper iff some element of `R` does not belong to `I`. -/
theorem isProper_iff_exists_notMem {I : MNHyperideal R m n} :
    I.IsProper ↔ ∃ x : R, x ∉ I := Set.ne_univ_iff_exists_notMem (I : Set R)

/-- Any hyperideal contained in a proper hyperideal is proper. -/
theorem IsProper.of_le {I J : MNHyperideal R m n} (hIJ : I ≤ J) (hJ : J.IsProper) : I.IsProper :=
  fun hI ↦ hJ (Set.eq_univ_of_univ_subset (hI ▸ hIJ))

end Basic

section TwoLeN
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [NarySemigroup R n]
  [KrasnerMNHyperring R m n]

/-- When `2 ≤ n`, every hyperideal in a Krasner $(m,n)$-hyperring contains `0`. -/
theorem zero_mem_of_two_le (hn2 : 2 ≤ n) (I : MNHyperideal R m n) : (0 : R) ∈ I := by
  obtain ⟨a, ha⟩ := I.nonempty
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le (by decide) hn2⟩
  let i₁ : Fin n := ⟨1, hn2⟩
  let x : Fin n → R := constWith n 0 i₀ a
  have ha0 : x i₀ ∈ I := by simpa [x] using ha
  have hmem : NaryMul.nmul x ∈ I := I.nmul_mem i₀ ha0
  have hne : i₁ ≠ i₀ := fun h ↦ by simp [Fin.ext_iff, i₀, i₁] at h
  have hupd : Function.update x i₁ 0 = x := by
    ext j
    by_cases hj : j = i₁
    · subst hj; simp [x, hne]
    · simp [hj]
  rwa [← hupd, KrasnerMNHyperring.nmul_update_zero (m := m)] at hmem

/-- When `2 ≤ n`, every hyperideal in a Krasner $(m,n)$-hyperring is closed under `-`. -/
theorem neg_mem_of_two_le (hn2 : 2 ≤ n) (I : MNHyperideal R m n) {x : R} (hx : x ∈ I) :
    -x ∈ I := by
  have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (H := R) (m := m)
  have h0 : (0 : R) ∈ I := I.zero_mem_of_two_le hn2
  let i₀ : Fin m := ⟨0, lt_of_lt_of_le (by decide) hm⟩
  let i₁ : Fin m := ⟨1, hm⟩
  let a : Fin m → R := constWith m 0 i₀ x
  have ha : ∀ j, a j ∈ I := fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; simpa [a] using hx
    · simpa [a, hj] using h0
  obtain ⟨y, hy, hy0⟩ := I.hadd_quasi ha h0 i₁
  have hupd : Function.update a i₁ y = pairConst m x y 0 := by
    ext j
    simp only [pairConst_apply]
    by_cases hj1 : j = i₁
    · subst hj1; simp [i₁]
    · rw [Function.update_of_ne hj1]
      by_cases hj0 : j = i₀
      · subst hj0; simp [a, i₀]
      · have hne0 : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        have hne1 : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
        simp [a, hj0, hne0, hne1]
  rw [hupd, CanonicalNaryHypergroup.zero_mem_hadd_pairConst_iff] at hy0
  rwa [← hy0]

/-- When `2 ≤ n`, every hyperideal is closed under the induced binary hyperaddition `binHadd`. -/
theorem binHadd_subset_of_two_le (hn2 : 2 ≤ n) (I : MNHyperideal R m n) {x y : R}
    (hx : x ∈ I) (hy : y ∈ I) : NaryHyperAdd.binHadd m x y ⊆ (I : Set R) := by
  rw [NaryHyperAdd.binHadd_def]
  refine I.hadd_mem fun j ↦ ?_
  simp only [pairConst_apply]
  split_ifs
  · exact hx
  · exact hy
  · exact I.zero_mem_of_two_le hn2

end TwoLeN

section PrefixFold
variable {R : Type*} {m : ℕ} [CanonicalNaryHypergroup R m]

/-- Prefix-folding step for $m$-ary hyperaddition: extending a prefix of length `k` (`1 ≤ k < m`)
padded with `0` by `v ⟨k, hkm⟩` reduces to `binHadd` with `v ⟨k, hkm⟩`. -/
theorem hadd_prefix_step (v : Fin m → R) (k : ℕ) (hk : 1 ≤ k) (hkm : k < m) :
    NaryHyperAdd.hadd (fun j : Fin m ↦ if j.val < k + 1 then v j else 0) =
      ⋃ y ∈ NaryHyperAdd.hadd (fun j : Fin m ↦ if j.val < k then v j else 0),
        NaryHyperAdd.binHadd m y (v ⟨k, hkm⟩) := by
  have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (H := R) (m := m)
  -- Step 1: Build the `(2m - 1)`-tuple `w` encoding the length-`k` prefix followed by `v ⟨k, hkm⟩`.
  let w : Fin (m + (m - 1)) → R := fun t ↦
    if ht : t.val < k then v ⟨t.val, by omega⟩ else if t.val = m then v ⟨k, hkm⟩ else 0
  -- Step 2: Evaluate `slice` and `splice` at slot `0` to expose the binary sum `binHadd m y (v k)`.
  have hslice0 : NaryHyperop.slice m ⟨0, by omega⟩ w =
      fun j : Fin m ↦ if j.val < k then v j else 0 := by
    ext j; have hj := j.isLt
    simp only [NaryHyperop.slice_apply, zero_add, w]
    by_cases hjk : j.val < k
    · simp [hjk]
    · simp [hjk, show j.val ≠ m by omega]
  have hsplice0 : ∀ y : R,
      NaryHyperop.splice m ⟨0, by omega⟩ w y = pairConst m y (v ⟨k, hkm⟩) 0 := by
    intro y; ext t
    simp only [NaryHyperop.splice_def, pairConst_apply]
    have hcases : t.val = 0 ∨ t.val = 1 ∨ 2 ≤ t.val := by omega
    rcases hcases with ht0 | ht1 | ht2
    · simp [ht0]
    · have hnot : ¬(m < k) := by omega
      have heq : 1 + (m - 1) = m := by omega
      simp [ht1, w, heq, hnot]
    · have hnot : ¬(t.val + (m - 1) < k) := by omega
      have hne : t.val + (m - 1) ≠ m := by omega
      have ht0 : t.val ≠ 0 := by omega
      have ht1 : t.val ≠ 1 := by omega
      simp [ht0, ht1, w, hnot, hne]
  -- Step 3: Evaluate `slice` and `splice` at slot `k` to collapse the inner sum to `{v k}`.
  let ik : Fin m := ⟨k, hkm⟩
  have hik : ik.val = k := rfl
  have hslicek : NaryHyperop.slice m ik w =
      constWith m (0 : R) ⟨m - k, by omega⟩ (v ⟨k, hkm⟩) := by
    ext t
    simp only [NaryHyperop.slice_apply, constWith_apply, Fin.ext_iff, hik, w]
    by_cases htmk : t.val = m - k
    · have hnot : ¬(m < k) := by omega
      have heq : k + (m - k) = m := by omega
      simp [htmk, heq, hnot]
    · have hnot : ¬(k + t.val < k) := by omega
      have hne : k + t.val ≠ m := by omega
      simp [htmk, hnot, hne]
  have hsplicek : NaryHyperop.splice m ik w (v ⟨k, hkm⟩) =
      fun j : Fin m ↦ if j.val < k + 1 then v j else 0 := by
    ext j
    simp only [NaryHyperop.splice_def, hik]
    by_cases hjk : j.val < k
    · have hjk1 : j.val < k + 1 := by omega
      simp [hjk, hjk1, w]
    · by_cases hjeq : j.val = k
      · simp only [hjeq, Nat.lt_irrefl, Nat.lt_add_one, ↓reduceIte]
        exact congrArg v (Fin.ext hjeq.symm)
      · have hnot1 : ¬(j.val < k + 1) := by omega
        have hnot2 : ¬(j.val + (m - 1) < k) := by omega
        have hne : j.val + (m - 1) ≠ m := by omega
        simp [hjk, hjeq, hnot1, w, hnot2, hne]
  -- Step 4: Equate the two nestings by $m$-ary associativity.
  have hassoc := NarySemihypergroup.hadd_assoc (H := R) (m := m) ⟨0, by omega⟩ ik w
  ext z
  have hz := Set.ext_iff.mp hassoc z
  simp only [NaryHyperop.mem_nestAt_iff, hslice0, hsplice0, hslicek,
    CanonicalNaryHypergroup.hadd_constWith_zero, Set.mem_singleton_iff, exists_eq_left, hsplicek]
    at hz
  simpa [NaryHyperAdd.binHadd_def] using hz.symm

/-- A subset containing `0` and closed under `binHadd m` is closed under full $m$-ary `hadd`. -/
theorem hadd_subset_of_zero_binHadd {S : Set R} (h0 : (0 : R) ∈ S)
    (hbin : ∀ x ∈ S, ∀ y ∈ S, NaryHyperAdd.binHadd m x y ⊆ S)
    {v : Fin m → R} (hv : ∀ i, v i ∈ S) : NaryHyperAdd.hadd v ⊆ S := by
  have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (H := R) (m := m)
  have hpref : ∀ k : ℕ, k ≤ m →
      NaryHyperAdd.hadd (fun j : Fin m ↦ if j.val < k then v j else 0) ⊆ S := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte, CanonicalNaryHypergroup.hadd_zero_const,
        Set.singleton_subset_iff]
      exact h0
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
      · have hfun : (fun j : Fin m ↦ if j.val < 1 then v j else 0) =
            constWith m (0 : R) ⟨0, by omega⟩ (v ⟨0, by omega⟩) := by
          ext j
          by_cases hj0 : j.val = 0
          · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
            simp [hj]
          · have hnot : ¬(j.val < 1) := by omega
            have hjne : j ≠ ⟨0, by omega⟩ := fun h ↦ hj0 (congrArg Fin.val h)
            simp [hnot, hjne]
        rw [hfun, CanonicalNaryHypergroup.hadd_constWith_zero, Set.singleton_subset_iff]
        exact hv ⟨0, by omega⟩
      · rw [hadd_prefix_step v k hkpos hk]
        intro z hz
        rcases Set.mem_iUnion₂.mp hz with ⟨y, hy, hzy⟩
        exact hbin y (ih (Nat.le_of_lt hk) hy) (v ⟨k, hk⟩) (hv ⟨k, hk⟩) hzy
  simpa using hpref m le_rfl

/-- Any subset closed under negation and $m$-ary hyperaddition satisfies the quasihypergroup
reproduction property. -/
theorem hadd_quasi_of_closed {S : Set R}
    (hneg : ∀ ⦃x : R⦄, x ∈ S → -x ∈ S)
    (hhadd : ∀ v : Fin m → R, (∀ i, v i ∈ S) → NaryHyperAdd.hadd v ⊆ S)
    {a : Fin m → R} (ha : ∀ i, a i ∈ S) {b : R} (hb : b ∈ S) (i : Fin m) :
    ∃ x ∈ S, b ∈ NaryHyperAdd.hadd (Function.update a i x) := by
  let w : Fin m → R := Function.update (fun j ↦ -(a j)) i b
  have hw : ∀ j, w j ∈ S := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa [w] using hb
    · simpa [w, hj] using hneg (ha j)
  obtain ⟨x, hx⟩ := CanonicalNaryHypergroup.hadd_nonempty w
  refine ⟨x, hhadd w hw hx, ?_⟩
  have hrev := (CanonicalNaryHypergroup.hadd_rev_iff x w i).mp hx
  have hupd : Function.update (fun j ↦ -(w j)) i x = Function.update a i x := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [w, hj, CanonicalNaryHypergroup.neg_neg (m := m)]
  simpa [w, hupd] using hrev

/-- Constructor for `MNHyperideal` from `0 ∈ S`, `-x ∈ S`, `binHadd` closure, and `nmul`
absorption. -/
@[expose]
def ofZeroNegBinHadd {n : ℕ} [NaryMul R n] (S : Set R) (h0 : (0 : R) ∈ S)
    (hneg : ∀ ⦃x : R⦄, x ∈ S → -x ∈ S)
    (hbin : ∀ ⦃x y : R⦄, x ∈ S → y ∈ S → NaryHyperAdd.binHadd m x y ⊆ S)
    (hnmul : ∀ (x : Fin n → R) (i : Fin n), x i ∈ S → NaryMul.nmul x ∈ S) :
    MNHyperideal R m n where
  carrier := S
  nonempty' := ⟨0, h0⟩
  hadd_mem' _ hv := hadd_subset_of_zero_binHadd h0 (fun _ hx _ hy ↦ hbin hx hy) hv
  hadd_quasi' _ ha _ hb i :=
    hadd_quasi_of_closed hneg
      (fun _ hv ↦ hadd_subset_of_zero_binHadd h0 (fun _ hx _ hy ↦ hbin hx hy) hv) ha hb i
  nmul_mem' := hnmul

/-- Membership in `MNHyperideal.ofZeroNegBinHadd` reduces to membership in `S`. -/
@[simp, grind =] lemma mem_ofZeroNegBinHadd {n : ℕ} [NaryMul R n] {S : Set R}
    {h0 hneg hbin hnmul} {x : R} :
    x ∈ (ofZeroNegBinHadd S h0 hneg hbin hnmul : MNHyperideal R m n) ↔ x ∈ S := Iff.rfl

end PrefixFold

/-! ### Section 2: Complete Lattice, Span, Ideal Product, Colon, Comap, and Subhyperrings -/

section Lattice
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
  [instU : UnitalCommKrasnerMNHyperring R m n]
include instU

/-- Every hyperideal in a unital commutative Krasner $(m,n)$-hyperring contains `0`. -/
@[simp] theorem zero_mem (I : MNHyperideal R m n) : (0 : R) ∈ I :=
  I.zero_mem_of_two_le (UnitalCommKrasnerMNHyperring.two_le_n (R := R) (m := m) (n := n))

/-- Every hyperideal is closed under negation. -/
theorem neg_mem (I : MNHyperideal R m n) {x : R} (hx : x ∈ I) : -x ∈ I :=
  I.neg_mem_of_two_le (UnitalCommKrasnerMNHyperring.two_le_n (R := R) (m := m) (n := n)) hx

/-- Every hyperideal is closed under induced binary hyperaddition `binHadd`. -/
theorem binHadd_subset (I : MNHyperideal R m n) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    NaryHyperAdd.binHadd m x y ⊆ (I : Set R) :=
  I.binHadd_subset_of_two_le (UnitalCommKrasnerMNHyperring.two_le_n (R := R) (m := m) (n := n))
    hx hy

/-- Every hyperideal absorbs left binary multiplication `binMul`. -/
theorem binMul_mem_left (I : MNHyperideal R m n) (r : R) {x : R} (hx : x ∈ I) :
    NaryMul.binMul n r x ∈ I :=
  I.nmul_mem ⟨1, UnitalCommKrasnerMNHyperring.two_le_n (R := R) (m := m) (n := n)⟩
    (by simp [pairConst_apply, hx])

/-- Every hyperideal absorbs right binary multiplication `binMul`. -/
theorem binMul_mem_right (I : MNHyperideal R m n) {x : R} (hx : x ∈ I) (r : R) :
    NaryMul.binMul n x r ∈ I := by
  rw [UnitalCommKrasnerMNHyperring.binMul_comm (m := m)]
  exact I.binMul_mem_left r hx

/-- Every hyperideal is closed under positive binary powers `binPow n x k` (`1 ≤ k`). -/
theorem binPow_mem (I : MNHyperideal R m n) {x : R} (hx : x ∈ I) {k : ℕ} (hk : 1 ≤ k) :
    NaryMul.binPow n x k ∈ I := by
  cases k with
  | zero => omega
  | succ k => rw [NaryMul.binPow_succ]; exact I.binMul_mem_left _ hx

/-- The zero hyperideal `⊥ = {0}`. -/
instance instBot : Bot (MNHyperideal R m n) where
  bot := ofZeroNegBinHadd {0} rfl
    (fun _ hx ↦ by rw [Set.mem_singleton_iff] at hx ⊢; rw [hx, CanonicalNaryHypergroup.neg_zero])
    (fun _ _ hx hy ↦ by
      rw [Set.mem_singleton_iff] at hx hy
      rw [hx, hy, NaryHyperAdd.zero_binHadd])
    (fun x i hx ↦ by
      rw [Set.mem_singleton_iff] at hx
      have hupd : Function.update x i 0 = x := by
        ext j; by_cases hj : j = i
        · subst hj; simp [hx]
        · simp [hj]
      rw [← hupd, KrasnerMNHyperring.nmul_update_zero (m := m)]
      rfl)

/-- Membership in `⊥` holds iff `x = 0`. -/
@[simp, grind =] lemma mem_bot {x : R} : x ∈ (⊥ : MNHyperideal R m n) ↔ x = 0 := Iff.rfl

/-- Underlying set of `⊥` is `{0}`. -/
@[simp] lemma coe_bot : ((⊥ : MNHyperideal R m n) : Set R) = {0} := rfl

/-- Binary intersection `I ⊓ J` of hyperideals. -/
instance instMin : Min (MNHyperideal R m n) where
  min I J := ofZeroNegBinHadd ((I : Set R) ∩ J) ⟨I.zero_mem, J.zero_mem⟩
    (fun _ hx ↦ ⟨I.neg_mem hx.1, J.neg_mem hx.2⟩)
    (fun _ _ hx hy _ hz ↦ ⟨I.binHadd_subset hx.1 hy.1 hz, J.binHadd_subset hx.2 hy.2 hz⟩)
    (fun _ i hx ↦ ⟨I.nmul_mem i hx.1, J.nmul_mem i hx.2⟩)

/-- Membership in `I ⊓ J` holds iff `x ∈ I ∧ x ∈ J`. -/
@[simp, grind =] lemma mem_inf {I J : MNHyperideal R m n} {x : R} :
    x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

/-- Underlying set of `I ⊓ J` is `(I : Set R) ∩ J`. -/
@[simp] lemma coe_inf (I J : MNHyperideal R m n) :
    ((I ⊓ J : MNHyperideal R m n) : Set R) = (I : Set R) ∩ J := rfl

/-- Binary sum `I ⊔ J = binHaddSet m I J` of two hyperideals. -/
instance instMax : Max (MNHyperideal R m n) where
  max I J := ofZeroNegBinHadd (NaryHyperAdd.binHaddSet m (I : Set R) (J : Set R))
    ((NaryHyperAdd.mem_binHaddSet_iff (m := m)).2 ⟨0, I.zero_mem, 0, J.zero_mem, by simp⟩)
    (fun z hz ↦ by
      rcases (NaryHyperAdd.mem_binHaddSet_iff (m := m)).1 hz with ⟨a, ha, b, hb, hzab⟩
      refine (NaryHyperAdd.mem_binHaddSet_iff (m := m)).2 ⟨-a, I.neg_mem ha, -b, J.neg_mem hb, ?_⟩
      rw [← NaryHyperAdd.image_neg_binHadd]
      exact ⟨z, hzab, rfl⟩)
    (fun _ _ hu hv w hw ↦ by
      rcases (NaryHyperAdd.mem_binHaddSet_iff (m := m)).1 hu with ⟨a₁, ha₁, b₁, hb₁, hu⟩
      rcases (NaryHyperAdd.mem_binHaddSet_iff (m := m)).1 hv with ⟨a₂, ha₂, b₂, hb₂, hv⟩
      have hw1 : w ∈ NaryHyperAdd.binHaddSet m (NaryHyperAdd.binHaddSet m {a₁} {b₁})
          (NaryHyperAdd.binHaddSet m {a₂} {b₂}) := by
        simpa [NaryHyperAdd.binHaddSet_singleton_left] using
          ((NaryHyperAdd.mem_binHaddSet_iff (m := m)).2 ⟨_, hu, _, hv, hw⟩)
      rw [NaryHyperAdd.binHaddSet_assoc,
        ← NaryHyperAdd.binHaddSet_assoc {b₁} {a₂} {b₂},
        NaryHyperAdd.binHaddSet_comm (m := m) {b₁} {a₂},
        NaryHyperAdd.binHaddSet_assoc {a₂} {b₁} {b₂},
        ← NaryHyperAdd.binHaddSet_assoc {a₁} {a₂}] at hw1
      rcases (NaryHyperAdd.mem_binHaddSet_iff (m := m)).1 hw1 with ⟨a', ha', b', hb', hwa⟩
      rw [NaryHyperAdd.binHaddSet_singleton_left] at ha' hb'
      rcases Set.mem_iUnion₂.mp ha' with ⟨x₁, hx₁, hx'⟩
      rw [Set.mem_singleton_iff] at hx₁; subst hx₁
      rcases Set.mem_iUnion₂.mp hb' with ⟨y₁, hy₁, hy'⟩
      rw [Set.mem_singleton_iff] at hy₁; subst hy₁
      exact (NaryHyperAdd.mem_binHaddSet_iff (m := m)).2
        ⟨a', I.binHadd_subset ha₁ ha₂ hx', b', J.binHadd_subset hb₁ hb₂ hy', hwa⟩)
    (fun x i hxi ↦ by
      rcases (NaryHyperAdd.mem_binHaddSet_iff (m := m)).1 hxi with ⟨a, ha, b, hb, hxi⟩
      have hmem : NaryMul.nmul x ∈ NaryMulop.nmulAt NaryMul.nmul x i
          (NaryHyperAdd.binHadd m a b) :=
        NaryMulop.mem_nmulAt_iff.mpr ⟨x i, hxi, by simp⟩
      rw [NaryHyperAdd.binHadd_def, KrasnerMNHyperring.nmul_hadd (m := m)] at hmem
      have hpc : (fun j : Fin m ↦
          NaryMul.nmul (Function.update x i (pairConst m a b 0 j))) =
          pairConst m (NaryMul.nmul (Function.update x i a))
            (NaryMul.nmul (Function.update x i b)) 0 := by
        ext j; simp only [pairConst_apply]
        split_ifs
        · rfl
        · rfl
        · exact KrasnerMNHyperring.nmul_update_zero (m := m) x i
      rw [hpc, ← NaryHyperAdd.binHadd_def] at hmem
      exact (NaryHyperAdd.mem_binHaddSet_iff (m := m)).2
        ⟨NaryMul.nmul (Function.update x i a),
          I.nmul_mem i (by simp only [Function.update_self]; exact ha),
          NaryMul.nmul (Function.update x i b),
          J.nmul_mem i (by simp only [Function.update_self]; exact hb), hmem⟩)

/-- Membership in `I ⊔ J` holds iff `z ∈ binHadd m a b` for some `a ∈ I` and `b ∈ J`. -/
@[grind =] lemma mem_sup {I J : MNHyperideal R m n} {z : R} :
    z ∈ I ⊔ J ↔ ∃ a ∈ I, ∃ b ∈ J, z ∈ NaryHyperAdd.binHadd m a b := by
  change z ∈ NaryHyperAdd.binHaddSet m (I : Set R) (J : Set R) ↔ _
  simp

/-- Any element of `binHadd m a b` with `a ∈ I` and `b ∈ J` lies in `I ⊔ J`. -/
theorem mem_sup_of_mem_binHadd {I J : MNHyperideal R m n} {a b z : R} (ha : a ∈ I) (hb : b ∈ J)
    (hz : z ∈ NaryHyperAdd.binHadd m a b) : z ∈ I ⊔ J :=
  (NaryHyperAdd.mem_binHaddSet_iff (m := m)).2 ⟨a, ha, b, hb, hz⟩

/-- Arbitrary intersection `sInf S` of hyperideals. -/
instance instInfSet : InfSet (MNHyperideal R m n) where
  sInf S := ofZeroNegBinHadd (⋂ I ∈ S, (I : Set R))
    (Set.mem_iInter₂.2 fun I _ ↦ I.zero_mem)
    (fun _ hx ↦ Set.mem_iInter₂.2 fun I hI ↦ I.neg_mem (Set.mem_iInter₂.1 hx I hI))
    (fun _ _ hx hy _ hz ↦ Set.mem_iInter₂.2 fun I hI ↦
      I.binHadd_subset (Set.mem_iInter₂.1 hx I hI) (Set.mem_iInter₂.1 hy I hI) hz)
    (fun _ i hx ↦ Set.mem_iInter₂.2 fun I hI ↦ I.nmul_mem i (Set.mem_iInter₂.1 hx I hI))

/-- Membership in `sInf S` holds iff `x ∈ I` for every `I ∈ S`. -/
@[simp, grind =] lemma mem_sInf {S : Set (MNHyperideal R m n)} {x : R} :
    x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I := Set.mem_iInter₂

/-- Underlying set of `sInf S` is `⋂ I ∈ S, (I : Set R)`. -/
@[simp] lemma coe_sInf (S : Set (MNHyperideal R m n)) :
    ((sInf S : MNHyperideal R m n) : Set R) = ⋂ I ∈ S, (I : Set R) := rfl

/-- Membership in `⨅ i, S i` holds iff `x ∈ S i` for every `i`. -/
@[simp, grind =] lemma mem_iInf {ι : Sort*} {S : ι → MNHyperideal R m n} {x : R} :
    x ∈ ⨅ i, S i ↔ ∀ i, x ∈ S i := by simp only [iInf, mem_sInf, Set.forall_mem_range]

/-- Underlying set of `⨅ i, S i` is `⋂ i, (S i : Set R)`. -/
@[simp] lemma coe_iInf {ι : Sort*} (S : ι → MNHyperideal R m n) :
    ((⨅ i, S i : MNHyperideal R m n) : Set R) = ⋂ i, (S i : Set R) := by
  ext x
  simp only [SetLike.mem_coe, mem_iInf, Set.mem_iInter]

/-- Complete lattice structure on `MNHyperideal R m n`. -/
instance instCompleteLattice : CompleteLattice (MNHyperideal R m n) :=
  { completeLatticeOfInf (MNHyperideal R m n) fun _ ↦
      .of_image SetLike.coe_subset_coe isGLB_biInf with
    le := (· ≤ ·), lt := (· < ·), bot := ⊥
    bot_le := fun I _ hx ↦ (mem_bot.mp hx).symm ▸ I.zero_mem
    top := ⊤, le_top := fun _ _ _ ↦ trivial
    inf := (· ⊓ ·), le_inf := fun _ _ _ ha hb _ hx ↦ ⟨ha hx, hb hx⟩
    inf_le_left := fun _ _ _ hx ↦ hx.1, inf_le_right := fun _ _ _ hx ↦ hx.2
    sup := (· ⊔ ·)
    le_sup_left := fun _ J x hx ↦ mem_sup_of_mem_binHadd hx J.zero_mem (by simp)
    le_sup_right := fun I _ y hy ↦ mem_sup_of_mem_binHadd I.zero_mem hy (by simp)
    sup_le := fun _ _ K hIK hJK _ hz ↦ by
      rcases (NaryHyperAdd.mem_binHaddSet_iff (m := m)).1 hz with ⟨a, ha, b, hb, hab⟩
      exact K.binHadd_subset (hIK ha) (hJK hb) hab
    sInf := InfSet.sInf }

/-- If `1 ∈ I`, then `I = ⊤`. -/
theorem eq_top_of_one_mem {I : MNHyperideal R m n} (h1 : (1 : R) ∈ I) : I = ⊤ := by
  ext x; simp only [mem_top, iff_true]
  simpa [UnitalCommKrasnerMNHyperring.binMul_one (m := m)] using I.binMul_mem_left x h1

/-- A hyperideal `I` is proper iff `1 ∉ I`. -/
theorem isProper_iff_one_notMem {I : MNHyperideal R m n} : I.IsProper ↔ (1 : R) ∉ I :=
  isProper_iff_ne_top.trans
    ⟨fun hne h1 ↦ hne (eq_top_of_one_mem h1), fun hnot htop ↦ hnot (htop ▸ mem_top 1)⟩

/-- Witness extraction: `1 ∉ I` for any proper hyperideal `I`. -/
theorem IsProper.one_notMem {I : MNHyperideal R m n} (hI : I.IsProper) : (1 : R) ∉ I :=
  isProper_iff_one_notMem.mp hI

/-- Hyperideal `span S` generated by a subset `S ⊆ R`. -/
@[expose]
def span (S : Set R) : MNHyperideal R m n := sInf {I : MNHyperideal R m n | S ⊆ I}

/-- Definitional unfolding of `MNHyperideal.span`. -/
theorem span_def (S : Set R) : span (m := m) (n := n) S = sInf {I : MNHyperideal R m n | S ⊆ I} :=
  rfl

/-- Membership characterization of `MNHyperideal.span S`. -/
theorem mem_span_iff {S : Set R} {x : R} :
    x ∈ span (m := m) (n := n) S ↔ ∀ I : MNHyperideal R m n, S ⊆ I → x ∈ I := mem_sInf

/-- Every subset `S` is contained in `span S`. -/
@[simp] theorem subset_span {S : Set R} : S ⊆ (span (m := m) (n := n) S : Set R) :=
  fun _ hx ↦ mem_span_iff.2 fun _ hI ↦ hI hx

/-- Universal property of `span`: `span S ≤ I ↔ S ⊆ I`. -/
@[simp, grind =] theorem span_le {S : Set R} {I : MNHyperideal R m n} :
    span S ≤ I ↔ S ⊆ I := ⟨Set.Subset.trans subset_span, fun h ↦ sInf_le h⟩

/-- Monotonicity of `MNHyperideal.span`. -/
@[gcongr] theorem span_mono {S₁ S₂ : Set R} (h : S₁ ⊆ S₂) :
    span (m := m) (n := n) S₁ ≤ span (m := m) (n := n) S₂ :=
  span_le.2 (h.trans subset_span)

variable (R m n) in
/-- `GaloisInsertion` between `MNHyperideal.span` and `SetLike.coe`. -/
@[expose]
def gi : GaloisInsertion (span (R := R) (m := m) (n := n)) SetLike.coe where
  choice S _ := span S; gc _ _ := span_le; le_l_u _ := subset_span; choice_eq _ _ := rfl

/-- Span of a hyperideal equals itself. -/
@[simp] theorem span_eq (I : MNHyperideal R m n) : span (m := m) (n := n) (I : Set R) = I :=
  (gi R m n).l_u_eq I

/-- Span of `∅` is `⊥`. -/
@[simp] theorem span_empty : span (R := R) (m := m) (n := n) (∅ : Set R) = ⊥ :=
  (gi R m n).gc.l_bot

/-- Span of `{0}` is `⊥`. -/
@[simp] theorem span_singleton_zero : span (R := R) (m := m) (n := n) ({0} : Set R) = ⊥ :=
  le_antisymm (span_le.2 fun _ hx ↦ hx) bot_le

/-- `span` sends binary unions to suprema. -/
theorem span_union (S₁ S₂ : Set R) :
    span (m := m) (n := n) (S₁ ∪ S₂) = span (m := m) (n := n) S₁ ⊔ span (m := m) (n := n) S₂ :=
  (gi R m n).gc.l_sup

/-- Explicit description of principal hyperideals: `⟨x⟩ = {binMul n r x | r : R}`. -/
theorem span_singleton_eq (x : R) :
    (span (m := m) (n := n) {x} : Set R) = {z | ∃ r : R, NaryMul.binMul n r x = z} := by
  let P : MNHyperideal R m n := ofZeroNegBinHadd {z | ∃ r : R, NaryMul.binMul n r x = z}
    ⟨0, UnitalCommKrasnerMNHyperring.zero_binMul (m := m) x⟩
    (fun _ ⟨r, hr⟩ ↦ ⟨-r, by rw [← hr, UnitalCommKrasnerMNHyperring.neg_binMul (m := m)]⟩)
    (fun _ _ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ z hz ↦ by
      rw [← hr₁, ← hr₂, ← UnitalCommKrasnerMNHyperring.image_binMul_right_binHadd (m := m)] at hz
      rcases hz with ⟨r, _, hrz⟩
      exact ⟨r, hrz⟩)
    (fun y i ⟨r, hr⟩ ↦ by
      refine ⟨NaryMul.binMul n r (NaryMul.nmul (Function.update y i 1)), ?_⟩
      rw [UnitalCommKrasnerMNHyperring.nmul_eq_binMul_erase (m := m) y i, ← hr,
        UnitalCommKrasnerMNHyperring.binMul_assoc (m := m) r x,
        UnitalCommKrasnerMNHyperring.binMul_comm (m := m) x (NaryMul.nmul (Function.update y i 1)),
        ← UnitalCommKrasnerMNHyperring.binMul_assoc (m := m)])
  have hxP : x ∈ P := ⟨1, UnitalCommKrasnerMNHyperring.one_binMul (m := m) x⟩
  have hle : span (m := m) (n := n) {x} ≤ P := span_le.2 (Set.singleton_subset_iff.2 hxP)
  have hge : P ≤ span (m := m) (n := n) {x} := by
    rintro z ⟨r, rfl⟩
    exact (span (m := m) (n := n) {x}).binMul_mem_left r (subset_span rfl)
  exact congrArg SetLike.coe (le_antisymm hle hge)

/-- Membership in a principal hyperideal `span {x}`. -/
@[grind =] theorem mem_span_singleton {x z : R} :
    z ∈ span (m := m) (n := n) {x} ↔ ∃ r : R, NaryMul.binMul n r x = z := by
  change z ∈ (span (m := m) (n := n) {x} : Set R) ↔ _
  rw [span_singleton_eq]; rfl

/-- Product hyperideal `g(I_0, ..., I_{n-1}) = span (nmulSet I)` generated by $n$-ary products
of elements from `I 0, ..., I (n-1)`. -/
@[expose]
def hyperidealProd (I : Fin n → MNHyperideal R m n) : MNHyperideal R m n :=
  span (m := m) (n := n) (nmulSet fun i ↦ (I i : Set R))

/-- Definitional unfolding of `MNHyperideal.hyperidealProd`. -/
theorem hyperidealProd_def (I : Fin n → MNHyperideal R m n) :
    hyperidealProd I = span (m := m) (n := n) (nmulSet fun i ↦ (I i : Set R)) := rfl

/-- Setwise product `nmulSet I` is contained in `hyperidealProd I`. -/
theorem nmulSet_subset_hyperidealProd (I : Fin n → MNHyperideal R m n) :
    nmulSet (fun i ↦ (I i : Set R)) ⊆ (hyperidealProd I : Set R) :=
  subset_span

/-- Any product `nmul x` with `x i ∈ I i` lies in `hyperidealProd I`. -/
theorem nmul_mem_hyperidealProd {I : Fin n → MNHyperideal R m n} {x : Fin n → R}
    (hx : ∀ i, x i ∈ I i) : NaryMul.nmul x ∈ hyperidealProd I :=
  nmulSet_subset_hyperidealProd I ⟨x, hx, rfl⟩

/-- Universal property: `hyperidealProd I ≤ J ↔ nmulSet I ⊆ J`. -/
@[simp, grind =] theorem hyperidealProd_le_iff {I : Fin n → MNHyperideal R m n}
    {J : MNHyperideal R m n} :
    hyperidealProd I ≤ J ↔ nmulSet (fun i ↦ (I i : Set R)) ⊆ J :=
  span_le

/-- Monotonicity of `MNHyperideal.hyperidealProd`. -/
@[gcongr] theorem hyperidealProd_mono {I J : Fin n → MNHyperideal R m n} (h : ∀ i, I i ≤ J i) :
    hyperidealProd I ≤ hyperidealProd J :=
  hyperidealProd_le_iff.mpr fun _ ⟨_, hx, hxz⟩ ↦
    hxz ▸ nmul_mem_hyperidealProd fun i ↦ h i (hx i)

/-- Every factor hyperideal `I k` contains `hyperidealProd I`. -/
theorem hyperidealProd_le (I : Fin n → MNHyperideal R m n) (k : Fin n) :
    hyperidealProd I ≤ I k :=
  hyperidealProd_le_iff.mpr fun _ ⟨_, hx, hxz⟩ ↦ hxz ▸ (I k).nmul_mem k (hx k)

/-- Colon hyperideal `(I : s) = {r ∈ R | binMul n r s ∈ I}`. -/
@[expose]
def colon (I : MNHyperideal R m n) (s : R) : MNHyperideal R m n :=
  ofZeroNegBinHadd {r : R | NaryMul.binMul n r s ∈ I}
    (by simp [UnitalCommKrasnerMNHyperring.zero_binMul (m := m)])
    (fun _ hr ↦ by
      simpa [UnitalCommKrasnerMNHyperring.neg_binMul (m := m)] using I.neg_mem hr)
    (fun u v hu hv z hz ↦ by
      have hz' : NaryMul.binMul n z s ∈
          (NaryMul.binMul n · s) '' NaryHyperAdd.binHadd m u v := ⟨z, hz, rfl⟩
      rw [UnitalCommKrasnerMNHyperring.image_binMul_right_binHadd (m := m)] at hz'
      exact I.binHadd_subset hu hv hz')
    (fun y i hy ↦ by
      change NaryMul.binMul n (NaryMul.nmul y) s ∈ I
      rw [UnitalCommKrasnerMNHyperring.nmul_eq_binMul_erase (m := m) y i,
        UnitalCommKrasnerMNHyperring.binMul_assoc (m := m),
        UnitalCommKrasnerMNHyperring.binMul_comm (m := m) _ s,
        ← UnitalCommKrasnerMNHyperring.binMul_assoc (m := m)]
      exact I.binMul_mem_right hy _)

/-- Membership in `I.colon s` holds iff `binMul n r s ∈ I`. -/
@[simp, grind =] theorem mem_colon_iff {I : MNHyperideal R m n} {s r : R} :
    r ∈ I.colon s ↔ NaryMul.binMul n r s ∈ I := Iff.rfl

/-- Commuted membership in `I.colon s`: `r ∈ I.colon s ↔ binMul n s r ∈ I`. -/
theorem mem_colon_iff_left {I : MNHyperideal R m n} {s r : R} :
    r ∈ I.colon s ↔ NaryMul.binMul n s r ∈ I := by
  rw [mem_colon_iff, UnitalCommKrasnerMNHyperring.binMul_comm (m := m)]

/-- Every hyperideal `I` is contained in `I.colon s`. -/
theorem le_colon (I : MNHyperideal R m n) (s : R) : I ≤ I.colon s :=
  fun _ hr ↦ I.binMul_mem_right hr s

/-- `I.colon s` is proper iff `s ∉ I`. -/
theorem colon_isProper_iff {I : MNHyperideal R m n} {s : R} :
    (I.colon s).IsProper ↔ s ∉ I := by
  rw [isProper_iff_one_notMem, mem_colon_iff, UnitalCommKrasnerMNHyperring.one_binMul (m := m)]

/-- Monotonicity of `colon` in the first argument. -/
@[gcongr] theorem colon_mono {I J : MNHyperideal R m n} (h : I ≤ J) (s : R) :
    I.colon s ≤ J.colon s := fun _ hr ↦ h hr

/-- Iterated colon `(I.colon s).colon t = I.colon (binMul n s t)`. -/
theorem colon_colon (I : MNHyperideal R m n) (s t : R) :
    (I.colon s).colon t = I.colon (NaryMul.binMul n s t) := by
  ext r
  simp only [mem_colon_iff]
  rw [UnitalCommKrasnerMNHyperring.binMul_assoc (m := m),
    UnitalCommKrasnerMNHyperring.binMul_comm (m := m) t s]

/-- Colon with `1` is `I`: `I.colon 1 = I`. -/
@[simp] theorem colon_one (I : MNHyperideal R m n) : I.colon 1 = I := by
  ext r; simp [UnitalCommKrasnerMNHyperring.binMul_one (m := m)]

end Lattice

section Comap
variable {R₁ R₂ : Type*} {m n : ℕ}
  [CanonicalNaryHypergroup R₁ m] [NaryMul R₁ n]
  [CanonicalNaryHypergroup R₂ m] [CommNarySemigroup R₂ n] [One R₂]
  [instU2 : UnitalCommKrasnerMNHyperring R₂ m n]
include instU2

/-- Preimage of a hyperideal along a `KrasnerMNHom`. -/
@[expose]
def comap (f : KrasnerMNHom R₁ R₂ m n) (I : MNHyperideal R₂ m n) : MNHyperideal R₁ m n :=
  ofZeroNegBinHadd (f ⁻¹' (I : Set R₂))
    (by simp [f.map_zero])
    (fun _ hx ↦ by simp [f.map_neg, I.neg_mem hx])
    (fun x y hx hy z hz ↦ by
      have hfz : f z ∈ f '' NaryHyperAdd.binHadd m x y := ⟨z, hz, rfl⟩
      rw [f.image_binHadd] at hfz
      exact I.binHadd_subset hx hy hfz)
    (fun x i hx ↦ by
      change f (NaryMul.nmul x) ∈ I
      rw [f.map_nmul]
      exact I.nmul_mem i hx)

/-- Membership in `I.comap f` holds iff `f x ∈ I`. -/
@[simp, grind =] theorem mem_comap {f : KrasnerMNHom R₁ R₂ m n} {I : MNHyperideal R₂ m n} {x : R₁} :
    x ∈ I.comap f ↔ f x ∈ I := Iff.rfl

/-- Underlying set of `I.comap f` is `f ⁻¹' I`. -/
@[simp] theorem coe_comap (f : KrasnerMNHom R₁ R₂ m n) (I : MNHyperideal R₂ m n) :
    ((I.comap f : MNHyperideal R₁ m n) : Set R₁) = f ⁻¹' (I : Set R₂) := rfl

end Comap

end MNHyperideal

/-! ### Section 3: Unital Subhyperrings (`KrasnerMNSubhyperring`) -/

/-- A unital commutative subhyperring of a unital commutative Krasner $(m,n)$-hyperring `R`. -/
structure KrasnerMNSubhyperring (R : Type*) (m n : ℕ) [CanonicalNaryHypergroup R m]
    [NaryMul R n] [One R] where
  /-- Underlying subset of `R`. -/
  carrier : Set R
  /-- Contains `0`. -/
  zero_mem' : (0 : R) ∈ carrier
  /-- Contains `1`. -/
  one_mem' : (1 : R) ∈ carrier
  /-- Closed under `-`. -/
  neg_mem' : ∀ ⦃x : R⦄, x ∈ carrier → -x ∈ carrier
  /-- Closed under `hadd`. -/
  hadd_mem' : ∀ v : Fin m → R, (∀ i, v i ∈ carrier) → NaryHyperAdd.hadd v ⊆ carrier
  /-- Closed under `nmul`. -/
  nmul_mem' : ∀ x : Fin n → R, (∀ i, x i ∈ carrier) → NaryMul.nmul x ∈ carrier

namespace KrasnerMNSubhyperring
section Basic
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [NaryMul R n] [One R]

instance instSetLike : SetLike (KrasnerMNSubhyperring R m n) R where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr

/-- Extensionality for `KrasnerMNSubhyperring`. -/
@[ext] theorem ext {S T : KrasnerMNSubhyperring R m n} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T :=
  SetLike.ext h

/-- `0` lies in any `KrasnerMNSubhyperring`. -/
@[simp] theorem zero_mem (S : KrasnerMNSubhyperring R m n) : (0 : R) ∈ S := S.zero_mem'

/-- `1` lies in any `KrasnerMNSubhyperring`. -/
@[simp] theorem one_mem (S : KrasnerMNSubhyperring R m n) : (1 : R) ∈ S := S.one_mem'

/-- Closure under `-`. -/
theorem neg_mem (S : KrasnerMNSubhyperring R m n) {x : R} (hx : x ∈ S) : -x ∈ S := S.neg_mem' hx

/-- Closure under `hadd`. -/
theorem hadd_mem (S : KrasnerMNSubhyperring R m n) {v : Fin m → R} (hv : ∀ i, v i ∈ S) :
    NaryHyperAdd.hadd v ⊆ (S : Set R) := S.hadd_mem' v hv

/-- Closure under `nmul`. -/
theorem nmul_mem (S : KrasnerMNSubhyperring R m n) {x : Fin n → R} (hx : ∀ i, x i ∈ S) :
    NaryMul.nmul x ∈ S := S.nmul_mem' x hx

instance instZero (S : KrasnerMNSubhyperring R m n) : Zero ↥S := ⟨⟨0, S.zero_mem⟩⟩

instance instOne (S : KrasnerMNSubhyperring R m n) : One ↥S := ⟨⟨1, S.one_mem⟩⟩

instance instNeg (S : KrasnerMNSubhyperring R m n) : Neg ↥S :=
    ⟨fun x ↦ ⟨-x.val, S.neg_mem x.property⟩⟩

instance instNaryHyperAdd (S : KrasnerMNSubhyperring R m n) : NaryHyperAdd ↥S m where
  hadd v := {z : ↥S | z.val ∈ NaryHyperAdd.hadd fun i ↦ (v i).val}

instance instNaryMul (S : KrasnerMNSubhyperring R m n) : NaryMul ↥S n where
  nmul x := ⟨NaryMul.nmul (fun i ↦ (x i).val), S.nmul_mem fun i ↦ (x i).property⟩

/-- Coercion of `0 : ↥S` to `R`. -/
@[simp] lemma coe_zero (S : KrasnerMNSubhyperring R m n) : (0 : ↥S).val = 0 := rfl

/-- Coercion of `1 : ↥S` to `R`. -/
@[simp] lemma coe_one (S : KrasnerMNSubhyperring R m n) : (1 : ↥S).val = 1 := rfl

/-- Coercion of `-x` in `↥S` to `R`. -/
@[simp] lemma coe_neg (S : KrasnerMNSubhyperring R m n) (x : ↥S) : (-x : ↥S).val = -x.val := rfl

/-- Coercion of `NaryMul.nmul x` in `↥S` to `R`. -/
@[simp] lemma coe_nmul (S : KrasnerMNSubhyperring R m n) (x : Fin n → ↥S) :
    (NaryMul.nmul x : ↥S).val = NaryMul.nmul (fun i ↦ (x i).val) := rfl

private lemma coe_splice {k : ℕ} (S : KrasnerMNSubhyperring R m n) (i : Fin k)
    (v : Fin (k + (k - 1)) → ↥S) (y : ↥S) :
    (fun t ↦ (NaryHyperop.splice k i v y t).val) =
      NaryHyperop.splice k i (fun t ↦ (v t).val) y.val := by
  ext t; simp only [NaryHyperop.splice_def]; split_ifs <;> rfl

private lemma coe_update {k : ℕ} (S : KrasnerMNSubhyperring R m n) (a : Fin k → ↥S)
    (i : Fin k) (y : ↥S) :
    (fun j ↦ (Function.update a i y j).val) = Function.update (fun j ↦ (a j).val) i y.val := by
  ext j; by_cases hj : j = i <;> simp [hj]

private lemma coe_constWith {k : ℕ} (S : KrasnerMNSubhyperring R m n) (e : ↥S) (i : Fin k)
    (x : ↥S) :
    (fun j ↦ (constWith k e i x j).val) = constWith k e.val i x.val := by
  ext j; by_cases hj : j = i <;> simp [hj]

private lemma coe_pairConst {k : ℕ} (S : KrasnerMNSubhyperring R m n) (a b e : ↥S) :
    (fun j ↦ (pairConst k a b e j).val) = pairConst k a.val b.val e.val := by
  ext j; simp only [pairConst_apply]; split_ifs <;> rfl

private lemma mem_nestAt_subtype_iff (S : KrasnerMNSubhyperring R m n) (i : Fin m)
    (v : Fin (m + (m - 1)) → ↥S) (z : ↥S) :
    z ∈ NaryHyperop.nestAt NaryHyperAdd.hadd i v ↔
      z.val ∈ NaryHyperop.nestAt NaryHyperAdd.hadd i (fun t ↦ (v t).val) := by
  simp only [NaryHyperop.mem_nestAt_iff]
  constructor
  · rintro ⟨y, hy, hz⟩
    refine ⟨y.val, hy, ?_⟩
    change z.val ∈ NaryHyperAdd.hadd fun t ↦ (NaryHyperop.splice m i v y t).val at hz
    rwa [coe_splice] at hz
  · rintro ⟨u, hu, hzu⟩
    have huS : u ∈ S := S.hadd_mem (fun t ↦ (v _).property) hu
    refine ⟨⟨u, huS⟩, hu, ?_⟩
    change z.val ∈ NaryHyperAdd.hadd fun t ↦ (NaryHyperop.splice m i v ⟨u, huS⟩ t).val
    rw [coe_splice]
    exact hzu

instance instCanonicalNaryHypergroup (S : KrasnerMNSubhyperring R m n) :
    CanonicalNaryHypergroup ↥S m where
  hadd_total v := by
    obtain ⟨z, hz⟩ := CanonicalNaryHypergroup.hadd_nonempty (fun i ↦ (v i).val)
    exact ⟨⟨z, S.hadd_mem (fun i ↦ (v i).property) hz⟩, hz⟩
  hadd_assoc i j v := by
    ext z
    rw [mem_nestAt_subtype_iff, mem_nestAt_subtype_iff,
      NarySemihypergroup.hadd_assoc (H := R) i j (fun t ↦ (v t).val)]
  hadd_quasi a b i := by
    obtain ⟨x, hxS, hbx⟩ := MNHyperideal.hadd_quasi_of_closed (S := (S : Set R))
      (fun _ hx ↦ S.neg_mem hx) (fun _ hv ↦ S.hadd_mem hv)
      (a := fun j ↦ (a j).val) (fun j ↦ (a j).property) b.property i
    refine ⟨⟨x, hxS⟩, ?_⟩
    change b.val ∈ NaryHyperAdd.hadd fun j ↦ (Function.update a i ⟨x, hxS⟩ j).val
    rwa [coe_update]
  two_le_m := CanonicalNaryHypergroup.two_le_m (H := R) (m := m)
  hadd_comm σ v := by
    ext z
    change z.val ∈ NaryHyperAdd.hadd ((fun i ↦ (v i).val) ∘ σ) ↔
      z.val ∈ NaryHyperAdd.hadd (fun i ↦ (v i).val)
    rw [CanonicalNaryHypergroup.hadd_perm]
  zero_scalar i x := by
    ext z
    simp only [Set.mem_singleton_iff, Subtype.ext_iff]
    change z.val ∈ NaryHyperAdd.hadd (fun j ↦ (constWith m (0 : ↥S) i x j).val) ↔ z.val = x.val
    rw [coe_constWith, coe_zero, CanonicalNaryHypergroup.hadd_constWith_zero,
      Set.mem_singleton_iff]
  zero_mem_hadd_neg x := by
    change (0 : ↥S).val ∈ NaryHyperAdd.hadd (fun j ↦ (pairConst m x (-x) 0 j).val)
    rw [coe_pairConst, coe_zero, coe_neg]
    exact CanonicalNaryHypergroup.zero_mem_hadd_neg x.val
  neg_unique x y hy := by
    change (0 : ↥S).val ∈ NaryHyperAdd.hadd (fun j ↦ (pairConst m x y 0 j).val) at hy
    rw [coe_pairConst, coe_zero] at hy
    exact Subtype.ext (CanonicalNaryHypergroup.neg_unique x.val y.val hy)
  hadd_rev x v i hx := by
    change (v i).val ∈ NaryHyperAdd.hadd
      (fun j ↦ (Function.update (fun k ↦ -(v k)) i x j).val)
    rw [coe_update]
    exact CanonicalNaryHypergroup.hadd_rev x.val (fun k ↦ (v k).val) i hx

/-- Canonical inclusion homomorphism `↥S → R`. -/
@[expose]
def subtype (S : KrasnerMNSubhyperring R m n) : KrasnerMNHom ↥S R m n where
  toFun := Subtype.val
  map_zero' := rfl
  image_hadd' x := by
    ext z; simp only [Set.mem_image, Subtype.exists]
    constructor
    · rintro ⟨w, hwS, hw, rfl⟩; exact hw
    · intro hz
      have hzS : z ∈ S := S.hadd_mem (fun i ↦ (x i).property) hz
      exact ⟨z, hzS, hz, rfl⟩
  map_nmul' _ := rfl

/-- Evaluation of `KrasnerMNSubhyperring.subtype`. -/
@[simp, grind =] theorem subtype_apply (S : KrasnerMNSubhyperring R m n) (x : ↥S) :
    S.subtype x = x.val := rfl

/-- `KrasnerMNSubhyperring.subtype` preserves `1`. -/
theorem subtype_one (S : KrasnerMNSubhyperring R m n) : S.subtype 1 = 1 := rfl

/-- `KrasnerMNSubhyperring.subtype` is injective. -/
theorem subtype_injective (S : KrasnerMNSubhyperring R m n) : Function.Injective S.subtype :=
  Subtype.val_injective

end Basic

section Comm
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]

instance instCommNarySemigroup (S : KrasnerMNSubhyperring R m n) : CommNarySemigroup ↥S n where
  nmul_assoc i j v := by
    ext
    change (NaryMul.nmul (NaryHyperop.splice n i v (NaryMul.nmul (NaryHyperop.slice n i v)))).val =
      (NaryMul.nmul (NaryHyperop.splice n j v (NaryMul.nmul (NaryHyperop.slice n j v)))).val
    simp only [coe_nmul, coe_splice]
    exact NarySemigroup.nmul_assoc (R := R) i j (fun t ↦ (v t).val)
  nmul_comm σ x := by
    ext
    exact CommNarySemigroup.nmul_comm (R := R) σ (fun t ↦ (x t).val)

instance instUnitalCommKrasnerMNHyperring (S : KrasnerMNSubhyperring R m n)
    [UnitalCommKrasnerMNHyperring R m n] : UnitalCommKrasnerMNHyperring ↥S m n where
  one_le_n := KrasnerMNHyperring.one_le_n (R := R) (m := m) (n := n)
  two_le_n := UnitalCommKrasnerMNHyperring.two_le_n (R := R) (m := m) (n := n)
  nmul_hadd a i x := by
    ext z
    simp only [NaryMulop.mem_nmulAt_iff]
    have d := KrasnerMNHyperring.nmul_hadd (R := R) (m := m) (n := n)
      (fun j ↦ (a j).val) i (fun j ↦ (x j).val)
    have hfun : (fun j ↦ (NaryMul.nmul (Function.update a i (x j)) : ↥S).val) =
        fun j ↦ NaryMul.nmul (Function.update (fun t ↦ (a t).val) i (x j).val) := by
      ext j; rw [coe_nmul, coe_update]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change (NaryMul.nmul (Function.update a i y) : ↥S).val ∈
        NaryHyperAdd.hadd fun j ↦ (NaryMul.nmul (Function.update a i (x j)) : ↥S).val
      rw [coe_nmul, coe_update, hfun, ← d]
      exact ⟨y.val, hy, rfl⟩
    · intro hz
      change z.val ∈
        NaryHyperAdd.hadd fun j ↦ (NaryMul.nmul (Function.update a i (x j)) : ↥S).val at hz
      rw [hfun, ← d] at hz
      rcases hz with ⟨y, hy, hzy⟩
      have hyS : y ∈ S := S.hadd_mem (fun j ↦ (x j).property) hy
      exact ⟨⟨y, hyS⟩, hy, Subtype.ext (by rw [coe_nmul, coe_update]; exact hzy)⟩
  zero_nmul x i := by
    ext
    change (NaryMul.nmul (Function.update x i 0) : ↥S).val = (0 : ↥S).val
    rw [coe_nmul, coe_update, coe_zero]
    exact KrasnerMNHyperring.zero_nmul (R := R) (m := m) (n := n) (fun j ↦ (x j).val) i
  nmul_one i x := by
    ext
    change (NaryMul.nmul (constWith n (1 : ↥S) i x) : ↥S).val = x.val
    rw [coe_nmul, coe_constWith, coe_one]
    exact UnitalCommKrasnerMNHyperring.nmul_one (R := R) (m := m) (n := n) i x.val

end Comm

end KrasnerMNSubhyperring

/-! ### Section 4: $n$-ary Multiplicative Subsets and Invertible Elements -/

section MultAndUnits

/-- A subset `S ⊆ R` is $n$-ary multiplicative if it is nonempty and closed under `nmul`. -/
@[expose]
def IsNaryMultiplicative {R : Type*} (n : ℕ) [NaryMul R n] (S : Set R) : Prop :=
  S.Nonempty ∧ ∀ x : Fin n → R, (∀ i, x i ∈ S) → NaryMul.nmul x ∈ S

/-- Definitional unfolding of `IsNaryMultiplicative`. -/
theorem isNaryMultiplicative_def {R : Type*} (n : ℕ) [NaryMul R n] (S : Set R) :
    IsNaryMultiplicative n S =
      (S.Nonempty ∧ ∀ x : Fin n → R, (∀ i, x i ∈ S) → NaryMul.nmul x ∈ S) := rfl

/-- Characterization of `IsNaryMultiplicative`. -/
@[grind =] theorem isNaryMultiplicative_iff {R : Type*} {n : ℕ} [NaryMul R n] {S : Set R} :
    IsNaryMultiplicative n S ↔
      S.Nonempty ∧ ∀ x : Fin n → R, (∀ i, x i ∈ S) → NaryMul.nmul x ∈ S := Iff.rfl

/-- An $n$-ary multiplicative subset is closed under `nmul`. -/
theorem IsNaryMultiplicative.nmul_mem {R : Type*} {n : ℕ} [NaryMul R n] {S : Set R}
    (hS : IsNaryMultiplicative n S) {x : Fin n → R} (hx : ∀ i, x i ∈ S) :
    NaryMul.nmul x ∈ S :=
  hS.2 x hx

/-- If `1 ∈ S` and `S` is $n$-ary multiplicative, then `S` is closed under `binMul n`. -/
theorem IsNaryMultiplicative.binMul_mem {R : Type*} {n : ℕ} [NaryMul R n] [One R] {S : Set R}
    (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S) {a b : R} (ha : a ∈ S) (hb : b ∈ S) :
    NaryMul.binMul n a b ∈ S := by
  rw [NaryMul.binMul_def]
  refine hS.nmul_mem fun j ↦ ?_
  simp only [pairConst_apply]
  split_ifs
  · exact ha
  · exact hb
  · exact h1

/-- If `1 ∈ S` and `S` is $n$-ary multiplicative, then `S` is closed under `binPow n · k`. -/
theorem IsNaryMultiplicative.binPow_mem {R : Type*} {n : ℕ} [NaryMul R n] [One R] {S : Set R}
    (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S) {a : R} (ha : a ∈ S) (k : ℕ) :
    NaryMul.binPow n a k ∈ S := by
  induction k with
  | zero => exact h1
  | succ k ih => exact hS.binMul_mem h1 ih ha

/-- An $n$-ary multiplicative subset is closed under iterated composition `iterNmul` without
requiring `1 ∈ S`. -/
theorem IsNaryMultiplicative.iterNmul_mem {R : Type*} {n : ℕ} [NaryMul R n] {S : Set R}
    (hS : IsNaryMultiplicative n S) (l : ℕ) (v : Fin (l * (n - 1) + 1) → R)
    (hv : ∀ i, v i ∈ S) : NaryMulop.iterNmul NaryMul.nmul l v ∈ S := by
  induction l with
  | zero => exact hv 0
  | succ l ih =>
    refine hS.nmul_mem fun j ↦ ?_
    split_ifs
    · exact ih _ fun k ↦ hv _
    · exact hv _

/-- Forward image of an $n$-ary multiplicative subset under a `KrasnerMNHom` is $n$-ary
multiplicative. -/
theorem IsNaryMultiplicative.image {R₁ R₂ : Type*} {m n : ℕ}
    [NaryHyperAdd R₁ m] [Zero R₁] [NaryMul R₁ n]
    [NaryHyperAdd R₂ m] [Zero R₂] [NaryMul R₂ n]
    {S : Set R₁} (hS : IsNaryMultiplicative n S) (f : KrasnerMNHom R₁ R₂ m n) :
    IsNaryMultiplicative n (f '' S) := by
  refine ⟨hS.1.image f, fun y hy ↦ ?_⟩
  choose x hx using hy
  refine ⟨NaryMul.nmul x, hS.nmul_mem fun i ↦ (hx i).1, ?_⟩
  rw [f.map_nmul]
  congr 1; ext i; exact (hx i).2

/-- An element `x : R` is invertible if `∃ y : R, binMul n x y = 1`. -/
@[expose]
def IsInvertible {R : Type*} (n : ℕ) [NaryMul R n] [One R] (x : R) : Prop :=
  ∃ y : R, NaryMul.binMul n x y = 1

/-- Definitional unfolding of `IsInvertible`. -/
theorem isInvertible_def {R : Type*} (n : ℕ) [NaryMul R n] [One R] (x : R) :
    IsInvertible n x = ∃ y : R, NaryMul.binMul n x y = 1 := rfl

/-- Characterization of `IsInvertible`. -/
@[grind =] theorem isInvertible_iff {R : Type*} {n : ℕ} [NaryMul R n] [One R] {x : R} :
    IsInvertible n x ↔ ∃ y : R, NaryMul.binMul n x y = 1 := Iff.rfl

/-- Set of invertible elements `U(R)` of `R`. -/
@[expose]
def unitSet (R : Type*) (n : ℕ) [NaryMul R n] [One R] : Set R :=
  {x : R | IsInvertible n x}

/-- Membership in `unitSet R n`. -/
@[simp, grind =] lemma mem_unitSet_iff {R : Type*} {n : ℕ} [NaryMul R n] [One R] {x : R} :
    x ∈ unitSet R n ↔ IsInvertible n x := Iff.rfl

/-- Multiplying by an invertible element preserves membership in any hyperideal. -/
theorem IsInvertible.binMul_mem_iff {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m]
    [CommNarySemigroup R n] [One R] [UnitalCommKrasnerMNHyperring R m n]
    {I : MNHyperideal R m n} {s z : R} (hs : IsInvertible n s) :
    NaryMul.binMul n s z ∈ I ↔ z ∈ I := by
  refine ⟨fun h ↦ ?_, fun h ↦ I.binMul_mem_left s h⟩
  rcases hs with ⟨y, hsy⟩
  have hz : NaryMul.binMul n y (NaryMul.binMul n s z) = z := by
    rw [← UnitalCommKrasnerMNHyperring.binMul_assoc (m := m),
      UnitalCommKrasnerMNHyperring.binMul_comm (m := m) y s, hsy,
      UnitalCommKrasnerMNHyperring.one_binMul (m := m)]
  rw [← hz]
  exact I.binMul_mem_left y h

/-- If `I.IsProper`, then `I` is disjoint from `unitSet R n`. -/
theorem MNHyperideal.IsProper.disjoint_unitSet {R : Type*} {m n : ℕ}
    [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
    [UnitalCommKrasnerMNHyperring R m n] {I : MNHyperideal R m n} (hI : I.IsProper) :
    Disjoint (I : Set R) (unitSet R n) := by
  rw [Set.disjoint_left]
  intro s hsI ⟨y, hsy⟩
  apply hI.one_notMem
  rw [← hsy]
  exact I.binMul_mem_right hsI y

end MultAndUnits

end PaperLib.Hyperstructure.Nary

end
