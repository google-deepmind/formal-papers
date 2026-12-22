module

public import PaperLib.Algebra.Hyperstructure.Nary.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Fintype.Fin

/-!
# Canonical $m$-ary Hypergroup Calculus and Induced Binary Operations

This module develops the foundational algebraic calculus for canonical $m$-ary hypergroups and
Krasner $(m,n)$-hyperrings built on `PaperLib.Algebra.Hyperstructure.Nary.Defs` inside
`Hyperstructure.Nary`:

1. **Canonical $m$-ary hypergroup calculus**: involutive negation (`-0 = 0`, `-(-x) = x`), full
   reversibility (`hadd_rev_iff`), negation distributivity over $m$-ary hyperaddition
   (`image_neg_hadd`), uniqueness of `0` in the binary case `m = 2`, and the induced binary
   canonical hyperaddition `NaryHyperAdd.binHadd m x y := hadd (pairConst m x y 0)`.
2. **Multiplicative calculus and induced `CommMonoidWithZero`**: uniqueness of multiplicative zero
   for `n ≥ 2`, sign laws under `nmul`, iterated $(l(n-1)+1)$-ary composition `NaryMulop.iterNmul`,
   and the induced binary product `NaryMul.binMul n a b := nmul (pairConst n a b 1)` forming an
   explicit `CommMonoidWithZero` with `nmul x = ∏ i, x i` and `iterNmul nmul l v = ∏ i, v i`.

## Main declarations

- `Hyperstructure.Nary.CanonicalNaryHypergroup.neg_zero`,
  `Hyperstructure.Nary.CanonicalNaryHypergroup.neg_neg`,
  `Hyperstructure.Nary.CanonicalNaryHypergroup.image_neg_hadd`,
  `Hyperstructure.Nary.NaryHyperAdd.binHadd`, `Hyperstructure.Nary.NaryHyperAdd.binHadd_assoc`,
  `Hyperstructure.Nary.NaryHyperAdd.binHadd_comm`: canonical $m$-ary and induced binary hypergroup
  calculus.
- `Hyperstructure.Nary.KrasnerMNHyperring.zero_unique`,
  `Hyperstructure.Nary.KrasnerMNHyperring.nmul_neg`: zero uniqueness (`n ≥ 2`) and sign laws.
- `Hyperstructure.Nary.NaryMulop.iterNmul`, `Hyperstructure.Nary.NaryMul.binMul`,
  `Hyperstructure.Nary.NaryMul.binPow`,
  `Hyperstructure.Nary.UnitalCommKrasnerMNHyperring.binCommMonoidWithZero`,
  `Hyperstructure.Nary.UnitalCommKrasnerMNHyperring.nmul_eq_prod`,
  `Hyperstructure.Nary.UnitalCommKrasnerMNHyperring.iterNmul_const_eq_binPow`: iterated $n$-ary
  composition and the induced commutative monoid-with-zero bridge.

## References

* M. Anbarloei, *Extensions of $n$-ary prime hyperideals via an $n$-ary multiplicative subset in
  a Krasner $(m,n)$-hyperring*, arXiv:2205.15318 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Hyperstructure.Nary

/-! ### Section 1: Canonical $m$-ary Hypergroup Calculus and Induced Binary Hyperaddition -/

namespace CanonicalNaryHypergroup
variable {H : Type*} {m : ℕ} [CanonicalNaryHypergroup H m]

/-- Every $m$-ary hyperaddition output in a canonical $m$-ary hypergroup is nonempty. -/
theorem hadd_nonempty (x : Fin m → H) : (NaryHyperAdd.hadd x).Nonempty :=
  NarySemihypergroup.hadd_total x

/-- Evaluating `hadd` with `0` in all slots except `x` at index `i` yields `{x}`. -/
@[simp] theorem hadd_constWith_zero (i : Fin m) (x : H) :
    NaryHyperAdd.hadd (constWith m (0 : H) i x) = {x} :=
  zero_scalar i x

/-- Evaluating `hadd` on the constant `0` tuple yields `{0}`. -/
@[simp] theorem hadd_zero_const :
    NaryHyperAdd.hadd (fun _ : Fin m ↦ (0 : H)) = {(0 : H)} := by
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) (two_le_m (H := H) (m := m))
  have h : (fun _ : Fin m ↦ (0 : H)) = constWith m (0 : H) ⟨0, hm⟩ 0 := by
    ext j; by_cases hj : j = ⟨0, hm⟩ <;> simp [hj]
  rw [h, hadd_constWith_zero]

/-- In a binary canonical hypergroup (`m = 2`), `0` is the unique scalar neutral element. -/
theorem zero_unique_of_two {H : Type*} [CanonicalNaryHypergroup H 2] {e : H}
    (he : NaryHyperop.IsScalarNeutral (NaryHyperAdd.hadd (H := H) (m := 2)) e) : e = 0 := by
  have h1 : NaryHyperAdd.hadd (constWith 2 (0 : H) 0 e) = {e} := hadd_constWith_zero 0 e
  have h2 : NaryHyperAdd.hadd (constWith 2 e 1 (0 : H)) = {0} := he 1 0
  have htu : constWith 2 (0 : H) 0 e = constWith 2 e 1 0 := by
    ext j; match j with | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp
  rw [htu, h2] at h1
  exact (Set.singleton_eq_singleton_iff.mp h1).symm

/-- Hyperaddition is invariant under arbitrary permutations of `Fin m`. -/
theorem hadd_perm (σ : Equiv.Perm (Fin m)) (v : Fin m → H) :
    NaryHyperAdd.hadd (v ∘ σ) = NaryHyperAdd.hadd v :=
  hadd_comm σ v

/-- Swapping the first two entries of `pairConst m` preserves `hadd`. -/
theorem hadd_pairConst_comm (x y e : H) :
    NaryHyperAdd.hadd (pairConst m x y e) = NaryHyperAdd.hadd (pairConst m y x e) := by
  have hm : 2 ≤ m := two_le_m (H := H) (m := m)
  let i₀ : Fin m := ⟨0, lt_of_lt_of_le (by decide) hm⟩
  let i₁ : Fin m := ⟨1, hm⟩
  have hsw : pairConst m y x e ∘ Equiv.swap i₀ i₁ = pairConst m x y e := by
    ext k
    simp only [Function.comp_apply, Equiv.swap_apply_def, pairConst_apply]
    by_cases hk0 : k = i₀
    · subst hk0; simp [i₀, i₁]
    · by_cases hk1 : k = i₁
      · subst hk1; simp [i₀, i₁, show i₁ ≠ i₀ from fun h ↦ by simp [Fin.ext_iff, i₀, i₁] at h]
      · have hne0 : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        have hne1 : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext h)
        simp [hk0, hk1, hne0, hne1]
  rw [← hsw, hadd_perm]

/-- Additive inverse of `0` is `0`. -/
theorem neg_zero : -(0 : H) = 0 := by
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) (two_le_m (H := H) (m := m))
  have hmem : (0 : H) ∈ NaryHyperAdd.hadd (pairConst m (0 : H) 0 0) := by
    have hpc : pairConst m (0 : H) 0 0 = constWith m (0 : H) ⟨0, hm⟩ 0 := by
      ext k; by_cases hk : k = ⟨0, hm⟩ <;> simp [hk, pairConst_apply]
    rw [hpc, hadd_constWith_zero]
    exact Set.mem_singleton 0
  exact (neg_unique 0 0 hmem).symm

/-- Additive negation is an involution: `-(-x) = x`. -/
theorem neg_neg (x : H) : -(-x) = x := by
  have hmem : (0 : H) ∈ NaryHyperAdd.hadd (pairConst m (-x) x 0) := by
    rw [hadd_pairConst_comm]
    exact zero_mem_hadd_neg x
  exact (neg_unique (-x) x hmem).symm

/-- Unique inverse characterization: `0 ∈ hadd (pairConst m x y 0) ↔ y = -x`. -/
@[simp, grind =] theorem zero_mem_hadd_pairConst_iff (x y : H) :
    (0 : H) ∈ NaryHyperAdd.hadd (pairConst m x y 0) ↔ y = -x :=
  ⟨neg_unique x y, fun h ↦ h ▸ zero_mem_hadd_neg x⟩

/-- Symmetric unique inverse characterization: `0 ∈ hadd (pairConst m x y 0) ↔ x = -y`. -/
theorem zero_mem_hadd_pairConst_iff_left (x y : H) :
    (0 : H) ∈ NaryHyperAdd.hadd (pairConst m x y 0) ↔ x = -y := by
  rw [hadd_pairConst_comm, zero_mem_hadd_pairConst_iff]

/-- Reversibility equivalence for $m$-ary hyperaddition. -/
theorem hadd_rev_iff (x : H) (v : Fin m → H) (i : Fin m) :
    x ∈ NaryHyperAdd.hadd v ↔
      v i ∈ NaryHyperAdd.hadd (Function.update (fun j ↦ -(v j)) i x) := by
  refine ⟨hadd_rev x v i, fun hx ↦ ?_⟩
  have h := hadd_rev (v i) (Function.update (fun j ↦ -(v j)) i x) i hx
  have hupd : Function.update (fun j ↦ -(Function.update (fun k ↦ -(v k)) i x j)) i (v i) = v := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, neg_neg (m := m)]
  simpa [hupd] using h

/-- Negation distributes over $m$-ary hyperaddition: `- '' hadd v = hadd (fun i ↦ -(v i))`. -/
@[simp] theorem image_neg_hadd (v : Fin m → H) :
    Neg.neg '' NaryHyperAdd.hadd v = NaryHyperAdd.hadd (fun i ↦ -(v i)) := by
  have hm : 2 ≤ m := two_le_m (H := H) (m := m)
  let i₀ : Fin m := ⟨0, lt_of_lt_of_le (by decide) hm⟩
  let i₁ : Fin m := ⟨1, hm⟩
  have hne01 : i₀ ≠ i₁ := fun h ↦ by simp [Fin.ext_iff, i₀, i₁] at h
  have aux : ∀ (w : Fin m → H) {z : H}, z ∈ NaryHyperAdd.hadd w →
      -z ∈ NaryHyperAdd.hadd (fun j ↦ -(w j)) := by
    intro w z hz
    let w1 := Function.update (fun j ↦ -(w j)) i₀ z
    have h1 : w i₀ ∈ NaryHyperAdd.hadd w1 := hadd_rev z w i₀ hz
    let w2 := Function.update (fun j ↦ -(w1 j)) i₁ (w i₀)
    have h2 : -(w i₁) ∈ NaryHyperAdd.hadd w2 := by
      have hw11 : w1 i₁ = -(w i₁) := by simp [w1, hne01.symm]
      simpa [hw11] using hadd_rev (w i₀) w1 i₁ h1
    let w3 := Function.update (fun j ↦ -(w2 j)) i₀ (-(w i₁))
    have h3 : -z ∈ NaryHyperAdd.hadd w3 := by
      have hw20 : w2 i₀ = -z := by simp [w2, w1, hne01]
      simpa [hw20] using hadd_rev (-(w i₁)) w2 i₀ h2
    have hw3 : w3 = (fun j ↦ -(w j)) ∘ Equiv.swap i₀ i₁ := by
      ext j
      by_cases hj0 : j = i₀
      · subst hj0; simp [w3]
      · by_cases hj1 : j = i₁
        · subst hj1
          simp only [w3, w2, Function.update_of_ne hne01.symm, Function.update_self,
            Function.comp_apply, Equiv.swap_apply_right]
        · simp [w3, w2, w1, hj0, hj1, Equiv.swap_apply_of_ne_of_ne hj0 hj1, neg_neg (m := m)]
    rwa [hw3, hadd_perm] at h3
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact aux v hz
  · intro hy
    refine ⟨-y, ?_, neg_neg (m := m) y⟩
    simpa [neg_neg (m := m)] using aux (fun i ↦ -(v i)) hy

end CanonicalNaryHypergroup

namespace NaryHyperAdd
section BinHadd
variable {H : Type*} (m : ℕ) [NaryHyperAdd H m] [Zero H]

/-- Induced binary hyperaddition `x +₂ y = hadd (pairConst m x y 0)` from an $m$-ary
hyperaddition. -/
def binHadd (x y : H) : Set H := NaryHyperAdd.hadd (pairConst m x y 0)

/-- Definitional unfolding of `NaryHyperAdd.binHadd`. -/
lemma binHadd_def (x y : H) : binHadd m x y = NaryHyperAdd.hadd (pairConst m x y 0) := rfl

/-- Setwise lifting of the induced binary hyperaddition `binHadd`. -/
def binHaddSet (A B : Set H) : Set H := ⋃ a ∈ A, ⋃ b ∈ B, binHadd m a b

/-- Definitional unfolding of `NaryHyperAdd.binHaddSet`. -/
lemma binHaddSet_def (A B : Set H) :
    binHaddSet m A B = ⋃ a ∈ A, ⋃ b ∈ B, binHadd m a b := rfl

/-- Membership characterization for `NaryHyperAdd.binHaddSet`. -/
@[simp, grind =] lemma mem_binHaddSet_iff {A B : Set H} {z : H} :
    z ∈ binHaddSet m A B ↔ ∃ a ∈ A, ∃ b ∈ B, z ∈ binHadd m a b := by
  simp [binHaddSet_def]

end BinHadd

section BinHaddCanonical
variable {H : Type*} {m : ℕ} [CanonicalNaryHypergroup H m]

/-- Induced binary hyperaddition is always nonempty. -/
theorem binHadd_nonempty (x y : H) : (binHadd m x y).Nonempty :=
  CanonicalNaryHypergroup.hadd_nonempty _

/-- Induced binary hyperaddition is commutative. -/
theorem binHadd_comm (x y : H) : binHadd m x y = binHadd m y x :=
  CanonicalNaryHypergroup.hadd_pairConst_comm x y 0

/-- `0` is a left scalar identity for `binHadd`. -/
@[simp] theorem zero_binHadd (x : H) : binHadd m 0 x = {x} := by
  have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (H := H) (m := m)
  rw [binHadd_def, pairConst_left_const hm, CanonicalNaryHypergroup.hadd_constWith_zero]

/-- `0` is a right scalar identity for `binHadd`. -/
@[simp] theorem binHadd_zero (x : H) : binHadd m x 0 = {x} := by
  rw [binHadd_comm, zero_binHadd]

/-- Induced binary hyperaddition with a singleton on the left. -/
theorem binHaddSet_singleton_left (x : H) (B : Set H) :
    binHaddSet m {x} B = ⋃ b ∈ B, binHadd m x b := by
  ext z; simp

/-- Induced binary hyperaddition is associative: `(a +₂ b) +₂ c = a +₂ (b +₂ c)`. -/
theorem binHadd_assoc (a b c : H) :
    (⋃ u ∈ binHadd m a b, binHadd m u c) = ⋃ v ∈ binHadd m b c, binHadd m a v := by
  have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (H := H) (m := m)
  let v : Fin (m + (m - 1)) → H := fun k ↦
    if k.val = 0 then a else if k.val = 1 then b else if k.val = m then c else 0
  have hslice0 : NaryHyperop.slice m ⟨0, lt_of_lt_of_le (by decide) hm⟩ v =
      pairConst m a b 0 := by
    ext t
    simp only [NaryHyperop.slice_apply, pairConst_apply, v, zero_add]
    split_ifs <;> first | rfl | omega
  have hsplice0 : ∀ y : H,
      NaryHyperop.splice m ⟨0, lt_of_lt_of_le (by decide) hm⟩ v y = pairConst m y c 0 := by
    intro y; ext t
    simp only [NaryHyperop.splice_def, pairConst_apply, v]
    have hcases : t.val = 0 ∨ t.val = 1 ∨ 2 ≤ t.val := by omega
    rcases hcases with ht | ht | ht
    · simp [ht]
    · simp only [ht]; split_ifs <;> first | rfl | omega
    · split_ifs <;> first | rfl | omega
  let i₁ : Fin m := ⟨1, hm⟩
  let iLast : Fin m := ⟨m - 1, by omega⟩
  have hi₁ : i₁.val = 1 := rfl
  have hiL : iLast.val = m - 1 := rfl
  have hslice1 :
      NaryHyperop.slice m i₁ v ∘ Equiv.swap i₁ iLast = pairConst m b c 0 := by
    ext t
    simp only [Function.comp_apply, NaryHyperop.slice_apply, pairConst_apply]
    by_cases ht1 : t = i₁
    · subst ht1
      rw [Equiv.swap_apply_left]
      simp only [hi₁, hiL, v]
      have h0 : m ≠ 0 := by omega
      have h1 : m ≠ 1 := by omega
      have hm' : 1 + (m - 1) = m := by omega
      simp [hm', h0, h1]
    · by_cases htL : t = iLast
      · subst htL
        rw [Equiv.swap_apply_right]
        have hL1 : (m - 1 : ℕ) ≠ 1 := fun h ↦ ht1 (Fin.ext (by simp [i₁, iLast, h]))
        have hm2 : 2 < m := by omega
        simp only [hi₁, hiL, v]
        have h0 : (m - 1 : ℕ) ≠ 0 := by omega
        have hm' : 1 + 1 ≠ m := by omega
        simp [h0, hL1, hm']
      · rw [Equiv.swap_apply_of_ne_of_ne ht1 htL]
        have ht1' : t.val ≠ 1 := fun h ↦ ht1 (Fin.ext h)
        have htL' : t.val ≠ m - 1 := fun h ↦ htL (Fin.ext h)
        have htlt : t.val < m := t.isLt
        simp only [hi₁, v]
        by_cases ht0 : t.val = 0
        · simp [ht0]
        · have hnem : 1 + t.val ≠ m := by omega
          simp [ht0, ht1', hnem]
  have hsplice1 : ∀ y : H, NaryHyperop.splice m i₁ v y = pairConst m a y 0 := by
    intro y; ext t
    simp only [NaryHyperop.splice_def, pairConst_apply, v, i₁]
    split_ifs <;> first | rfl | omega
  have hper : NaryHyperAdd.hadd (NaryHyperop.slice m i₁ v) =
      NaryHyperAdd.hadd (pairConst m b c 0) := by
    rw [← hslice1, CanonicalNaryHypergroup.hadd_perm]
  have hassoc := NarySemihypergroup.hadd_assoc (H := H) (m := m)
    ⟨0, lt_of_lt_of_le (by decide) hm⟩ i₁ v
  ext z
  have hz := Set.ext_iff.mp hassoc z
  simp only [NaryHyperop.mem_nestAt_iff, hslice0, hsplice0, hsplice1, hper] at hz
  simpa [binHadd_def] using hz

/-- Reversibility for `binHadd`: `z ∈ binHadd m x y ↔ x ∈ binHadd m z (-y)`. -/
theorem mem_binHadd_rev_left {x y z : H} :
    z ∈ binHadd m x y ↔ x ∈ binHadd m z (-y) := by
  have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (H := H) (m := m)
  let i₀ : Fin m := ⟨0, lt_of_lt_of_le (by decide) hm⟩
  have hx0 : pairConst m x y 0 i₀ = x := by simp [pairConst_apply, i₀]
  have h : Function.update (fun j ↦ -(pairConst m x y 0 j)) i₀ z =
      pairConst m z (-y) 0 := by
    ext j
    simp only [pairConst_apply]
    by_cases hj0 : j = i₀
    · subst hj0; simp [i₀]
    · have hjne0 : j.val ≠ 0 := fun h0 ↦ hj0 (Fin.ext h0)
      rw [Function.update_of_ne hj0]
      by_cases hj1 : j.val = 1
      · simp [hj1]
      · simp [hjne0, hj1, CanonicalNaryHypergroup.neg_zero (m := m)]
  rw [binHadd_def, CanonicalNaryHypergroup.hadd_rev_iff z _ i₀, hx0, h, binHadd_def]

/-- Symmetric reversibility for `binHadd`: `z ∈ binHadd m x y ↔ y ∈ binHadd m (-x) z`. -/
theorem mem_binHadd_rev_right {x y z : H} :
    z ∈ binHadd m x y ↔ y ∈ binHadd m (-x) z := by
  rw [binHadd_comm, mem_binHadd_rev_left, binHadd_comm]

/-- Negation distributes over `binHadd`. -/
@[simp] theorem image_neg_binHadd (x y : H) :
    Neg.neg '' binHadd m x y = binHadd m (-x) (-y) := by
  rw [binHadd_def, CanonicalNaryHypergroup.image_neg_hadd, binHadd_def]
  congr 1; ext j
  simp only [pairConst_apply]
  split_ifs <;> simp [CanonicalNaryHypergroup.neg_zero (m := m)]

/-- Setwise commutativity of `binHaddSet`. -/
theorem binHaddSet_comm (A B : Set H) : binHaddSet m A B = binHaddSet m B A := by
  ext z; simp only [mem_binHaddSet_iff]
  exact ⟨fun ⟨a, ha, b, hb, hz⟩ ↦ ⟨b, hb, a, ha, binHadd_comm (m := m) a b ▸ hz⟩,
    fun ⟨b, hb, a, ha, hz⟩ ↦ ⟨a, ha, b, hb, binHadd_comm (m := m) b a ▸ hz⟩⟩

/-- Setwise associativity of `binHaddSet`. -/
theorem binHaddSet_assoc (A B C : Set H) :
    binHaddSet m (binHaddSet m A B) C = binHaddSet m A (binHaddSet m B C) := by
  ext z; simp only [mem_binHaddSet_iff]; constructor
  · rintro ⟨u, ⟨a, ha, b, hb, hu⟩, c, hc, hz⟩
    have h1 : z ∈ ⋃ u ∈ binHadd m a b, binHadd m u c := Set.mem_biUnion hu hz
    rw [binHadd_assoc] at h1
    rcases Set.mem_iUnion₂.mp h1 with ⟨v, hv, hzv⟩
    exact ⟨a, ha, v, ⟨b, hb, c, hc, hv⟩, hzv⟩
  · rintro ⟨a, ha, v, ⟨b, hb, c, hc, hv⟩, hz⟩
    have h1 : z ∈ ⋃ v ∈ binHadd m b c, binHadd m a v := Set.mem_biUnion hv hz
    rw [← binHadd_assoc] at h1
    rcases Set.mem_iUnion₂.mp h1 with ⟨u, hu, hzu⟩
    exact ⟨u, ⟨a, ha, b, hb, hu⟩, c, hc, hzu⟩

end BinHaddCanonical
end NaryHyperAdd

/-! ### Section 2: Multiplicative Calculus and Induced `CommMonoidWithZero` -/

namespace NaryMulop

/-- Iterated $(l(n-1)+1)$-ary composition $g_{(l)}$ of a single-valued $n$-ary operation. -/
def iterNmul {R : Type*} {n : ℕ} (nop : (Fin n → R) → R) :
    (l : ℕ) → (Fin (l * (n - 1) + 1) → R) → R
  | 0, v => v 0
  | l + 1, v =>
    let y := iterNmul nop l (fun j ↦ v ⟨j.val, by rw [Nat.succ_mul]; omega⟩)
    nop (fun j : Fin n ↦
      if hj : j.val = 0 then y else v ⟨l * (n - 1) + j.val, by rw [Nat.succ_mul]; omega⟩)

/-- Base case `l = 0`: `iterNmul nop 0 v = v 0`. -/
@[simp] lemma iterNmul_zero {R : Type*} {n : ℕ} (nop : (Fin n → R) → R)
    (v : Fin (0 * (n - 1) + 1) → R) : iterNmul nop 0 v = v 0 := rfl

/-- Case `l = 1`: `iterNmul nop 1 v` applies `nop` to `v` directly (for `1 ≤ n`). -/
lemma iterNmul_one {R : Type*} {n : ℕ} (nop : (Fin n → R) → R)
    (v : Fin (1 * (n - 1) + 1) → R) :
    iterNmul nop 1 v = nop (fun j : Fin n ↦ v ⟨j.val, by rw [Nat.one_mul]; omega⟩) := by
  dsimp only [iterNmul]
  congr 1; ext j
  by_cases hj : j.val = 0
  · simp [hj]
  · simp [hj]

end NaryMulop

namespace KrasnerMNHyperring
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [NarySemigroup R n]
  [KrasnerMNHyperring R m n]

/-- Inserting `0` into any slot of `nmul` yields `0`. -/
@[simp] theorem nmul_update_zero (x : Fin n → R) (i : Fin n) :
    NaryMul.nmul (Function.update x i 0) = 0 :=
  zero_nmul (R := R) (m := m) (n := n) x i

/-- Evaluating `nmul` on the constant `0` tuple yields `0`. -/
@[simp] theorem nmul_zero_const :
    NaryMul.nmul (fun _ : Fin n ↦ (0 : R)) = (0 : R) := by
  have hn : 0 < n := one_le_n (R := R) (m := m) (n := n)
  have h : (fun _ : Fin n ↦ (0 : R)) = Function.update (fun _ : Fin n ↦ (0 : R)) ⟨0, hn⟩ 0 := by
    ext k; by_cases hk : k = ⟨0, hn⟩ <;> simp [hk]
  rw [h, nmul_update_zero (m := m)]

/-- When `2 ≤ n`, `0` is the unique absorbing element for `nmul`. -/
theorem zero_unique (hn2 : 2 ≤ n) {z : R}
    (hz : NaryMulop.IsZero (NaryMul.nmul (R := R) (n := n)) z) : z = 0 := by
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le (by decide) hn2⟩
  let i₁ : Fin n := ⟨1, hn2⟩
  have h1 : NaryMul.nmul (Function.update (fun _ : Fin n ↦ (0 : R)) i₀ z) = z :=
    hz (fun _ ↦ 0) i₀
  have hupd : Function.update (fun _ : Fin n ↦ (0 : R)) i₀ z =
      Function.update (Function.update (fun _ : Fin n ↦ (0 : R)) i₀ z) i₁ 0 := by
    ext j
    by_cases hj1 : j = i₁
    · subst hj1; simp [show i₁ ≠ i₀ from fun h ↦ by simp [Fin.ext_iff, i₀, i₁] at h]
    · simp [hj1]
  rw [hupd, nmul_update_zero (m := m)] at h1
  exact h1.symm

/-- Negating a single slot in `nmul` negates the product:
`nmul (update x i (-y)) = -(nmul (update x i y))`. -/
theorem nmul_update_neg (x : Fin n → R) (i : Fin n) (y : R) :
    NaryMul.nmul (Function.update x i (-y)) = -(NaryMul.nmul (Function.update x i y)) := by
  have h0 : (0 : R) ∈ NaryMulop.nmulAt (NaryMul.nmul (R := R) (n := n)) x i
      (NaryHyperAdd.hadd (pairConst m y (-y) 0)) := by
    refine NaryMulop.mem_nmulAt_iff.mpr ⟨0, ?_, nmul_update_zero (m := m) x i⟩
    exact CanonicalNaryHypergroup.zero_mem_hadd_neg y
  rw [nmul_hadd (R := R) (m := m) (n := n) x i (pairConst m y (-y) 0)] at h0
  have hpc : (fun j : Fin m ↦ NaryMul.nmul (Function.update x i (pairConst m y (-y) 0 j))) =
      pairConst m (NaryMul.nmul (Function.update x i y))
        (NaryMul.nmul (Function.update x i (-y))) 0 := by
    ext j
    simp only [pairConst_apply]
    split_ifs
    · rfl
    · rfl
    · exact nmul_update_zero (m := m) x i
  rw [hpc, CanonicalNaryHypergroup.zero_mem_hadd_pairConst_iff] at h0
  exact h0

/-- Negating the entry at slot `i` negates `nmul x`. -/
theorem nmul_neg (x : Fin n → R) (i : Fin n) :
    NaryMul.nmul (Function.update x i (-(x i))) = -(NaryMul.nmul x) := by
  have h := nmul_update_neg (m := m) x i (x i)
  simpa only [Function.update_eq_self] using h

end KrasnerMNHyperring

namespace NaryMul
section BinMul
variable {R : Type*} (n : ℕ) [NaryMul R n] [One R]

/-- Induced binary multiplication `a ⋆ b = nmul (a, b, 1^(n-2))` from an $n$-ary operation. -/
def binMul (a b : R) : R := NaryMul.nmul (pairConst n a b 1)

/-- Definitional unfolding of `NaryMul.binMul`. -/
lemma binMul_def (a b : R) : binMul n a b = NaryMul.nmul (pairConst n a b 1) := rfl

/-- Natural-number power under the induced binary multiplication `binMul`. -/
def binPow (x : R) : ℕ → R
  | 0 => 1
  | k + 1 => binMul n (binPow x k) x

/-- Zero-th `binPow` is `1`. -/
@[simp] lemma binPow_zero (x : R) : binPow n x 0 = 1 := rfl

/-- Successor step of `binPow`. -/
@[simp] lemma binPow_succ (x : R) (k : ℕ) :
    binPow n x (k + 1) = binMul n (binPow n x k) x := rfl

end BinMul
end NaryMul

namespace UnitalCommKrasnerMNHyperring
section Algebra
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
  [instU : UnitalCommKrasnerMNHyperring R m n]
include instU

/-- Evaluating `nmul` with `1` in all slots except `x` at index `i` yields `x`. -/
theorem nmul_constWith_one (i : Fin n) (x : R) :
    NaryMul.nmul (constWith n (1 : R) i x) = x :=
  nmul_one (R := R) (m := m) (n := n) i x

/-- Evaluating `nmul` on the constant `1` tuple yields `1`. -/
theorem nmul_one_const :
    NaryMul.nmul (fun _ : Fin n ↦ (1 : R)) = (1 : R) := by
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (two_le_n (R := R) (m := m) (n := n))
  have h : (fun _ : Fin n ↦ (1 : R)) = constWith n (1 : R) ⟨0, hn⟩ 1 := by
    ext k; by_cases hk : k = ⟨0, hn⟩ <;> simp [hk]
  rw [h, nmul_constWith_one (m := m)]

omit [CanonicalNaryHypergroup R m] [One R] instU in
/-- `nmul` is invariant under arbitrary permutations of `Fin n`. -/
theorem nmul_perm (σ : Equiv.Perm (Fin n)) (x : Fin n → R) :
    NaryMul.nmul (x ∘ σ) = NaryMul.nmul x :=
  CommNarySemigroup.nmul_comm σ x

/-- Induced binary multiplication `binMul` is commutative. -/
theorem binMul_comm (a b : R) : NaryMul.binMul n a b = NaryMul.binMul n b a := by
  have hn : 2 ≤ n := two_le_n (R := R) (m := m) (n := n)
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le (by decide) hn⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have hsw : pairConst n b a 1 ∘ Equiv.swap i₀ i₁ = pairConst n a b 1 := by
    ext k
    simp only [Function.comp_apply, pairConst_apply]
    by_cases hk0 : k = i₀
    · subst hk0; simp [i₀, i₁]
    · by_cases hk1 : k = i₁
      · subst hk1; simp [i₀, i₁]
      · have hne0 : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        have hne1 : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext h)
        rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
        simp [hne0, hne1]
  rw [NaryMul.binMul_def, NaryMul.binMul_def, ← hsw, nmul_perm]

/-- `1` is a right multiplicative identity for `binMul`. -/
theorem binMul_one (a : R) : NaryMul.binMul n a 1 = a := by
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (two_le_n (R := R) (m := m) (n := n))
  rw [NaryMul.binMul_def, pairConst_right_const hn, nmul_constWith_one (m := m)]

/-- `1` is a left multiplicative identity for `binMul`. -/
theorem one_binMul (a : R) : NaryMul.binMul n 1 a = a := by
  rw [binMul_comm (m := m), binMul_one (m := m)]

/-- `0` absorbs on the right for `binMul`. -/
theorem binMul_zero (a : R) : NaryMul.binMul n a 0 = 0 := by
  have hn : 2 ≤ n := two_le_n (R := R) (m := m) (n := n)
  have h : pairConst n a (0 : R) 1 =
      Function.update (pairConst n a (0 : R) 1) ⟨1, hn⟩ 0 := by
    ext j; by_cases hj : j = ⟨1, hn⟩
    · subst hj; simp [pairConst_apply]
    · simp [hj]
  rw [NaryMul.binMul_def, h, KrasnerMNHyperring.nmul_update_zero (m := m)]

/-- `0` absorbs on the left for `binMul`. -/
theorem zero_binMul (a : R) : NaryMul.binMul n 0 a = 0 := by
  rw [binMul_comm (m := m), binMul_zero (m := m)]

/-- Induced binary multiplication `binMul` is associative. -/
theorem binMul_assoc (a b c : R) :
    NaryMul.binMul n (NaryMul.binMul n a b) c = NaryMul.binMul n a (NaryMul.binMul n b c) := by
  have hn : 2 ≤ n := two_le_n (R := R) (m := m) (n := n)
  let v : Fin (n + (n - 1)) → R := fun k ↦
    if k.val = 0 then a else if k.val = 1 then b else if k.val = n then c else 1
  have hslice0 : NaryHyperop.slice n ⟨0, lt_of_lt_of_le (by decide) hn⟩ v =
      pairConst n a b 1 := by
    ext t; have ht := t.isLt
    simp only [NaryHyperop.slice_apply, pairConst_apply, v, zero_add]
    split_ifs <;> first | rfl | omega
  have hsplice0 : ∀ y : R,
      NaryHyperop.splice n ⟨0, lt_of_lt_of_le (by decide) hn⟩ v y = pairConst n y c 1 := by
    intro y; ext t; have ht := t.isLt
    simp only [NaryHyperop.splice_def, pairConst_apply, v]
    have hcases : t.val = 0 ∨ t.val = 1 ∨ 2 ≤ t.val := by omega
    rcases hcases with ht0 | ht1 | ht2
    · simp [ht0]
    · simp only [ht1]; split_ifs <;> first | rfl | omega
    · split_ifs <;> first | rfl | omega
  let i₁ : Fin n := ⟨1, hn⟩
  let iLast : Fin n := ⟨n - 1, by omega⟩
  have hi₁ : i₁.val = 1 := rfl
  have hiL : iLast.val = n - 1 := rfl
  have hslice1 :
      NaryHyperop.slice n i₁ v ∘ Equiv.swap i₁ iLast = pairConst n b c 1 := by
    ext t
    simp only [Function.comp_apply, NaryHyperop.slice_apply, pairConst_apply]
    by_cases ht1 : t = i₁
    · subst ht1
      rw [Equiv.swap_apply_left]
      simp only [hi₁, hiL, v]
      have h0 : n ≠ 0 := by omega
      have h1 : n ≠ 1 := by omega
      have hn' : 1 + (n - 1) = n := by omega
      simp [hn', h0, h1]
    · by_cases htL : t = iLast
      · subst htL
        rw [Equiv.swap_apply_right]
        have hL1 : (n - 1 : ℕ) ≠ 1 := fun h ↦ ht1 (Fin.ext (by simp [i₁, iLast, h]))
        have hn2 : 2 < n := by omega
        simp only [hi₁, hiL, v]
        have h0 : (n - 1 : ℕ) ≠ 0 := by omega
        have hn' : 1 + 1 ≠ n := by omega
        simp [h0, hL1, hn']
      · rw [Equiv.swap_apply_of_ne_of_ne ht1 htL]
        have ht1' : t.val ≠ 1 := fun h ↦ ht1 (Fin.ext h)
        have htL' : t.val ≠ n - 1 := fun h ↦ htL (Fin.ext h)
        have htlt : t.val < n := t.isLt
        simp only [hi₁, v]
        by_cases ht0 : t.val = 0
        · simp [ht0]
        · have hnen : 1 + t.val ≠ n := by omega
          simp [ht0, ht1', hnen]
  have hsplice1 : ∀ y : R, NaryHyperop.splice n i₁ v y = pairConst n a y 1 := by
    intro y; ext t; have ht := t.isLt
    simp only [NaryHyperop.splice_def, pairConst_apply, v, hi₁]
    split_ifs <;> first | rfl | omega
  have hper : NaryMul.nmul (NaryHyperop.slice n i₁ v) =
      NaryMul.nmul (pairConst n b c 1) := by
    rw [← hslice1, nmul_perm]
  have hassoc := NarySemigroup.nmul_assoc (R := R) (n := n)
    ⟨0, lt_of_lt_of_le (by decide) hn⟩ i₁ v
  simpa [NaryMulop.nestAt_def, hslice0, hsplice0, hsplice1, hper, NaryMul.binMul_def] using hassoc

/-- `1`-th `binPow` equals `x`. -/
theorem binPow_one (x : R) : NaryMul.binPow n x 1 = x := by
  simp [NaryMul.binPow_succ, NaryMul.binPow_zero, one_binMul (m := m)]

end Algebra

/-- Explicit `CommMonoidWithZero R` structure induced by `binMul`, `1`, and `0`. -/
@[instance_reducible] def binCommMonoidWithZero (R : Type*) (m n : ℕ) [CanonicalNaryHypergroup R m]
    [CommNarySemigroup R n] [One R] [UnitalCommKrasnerMNHyperring R m n] :
    CommMonoidWithZero R where
  mul := NaryMul.binMul n
  mul_assoc := binMul_assoc (m := m)
  one := 1
  one_mul := one_binMul (m := m)
  mul_one := binMul_one (m := m)
  mul_comm := binMul_comm (m := m)
  zero := 0
  zero_mul := zero_binMul (m := m)
  mul_zero := binMul_zero (m := m)

section Algebra
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
  [instU : UnitalCommKrasnerMNHyperring R m n]
include instU

/-- Sign law on the left of `binMul`: `(-a) ⋆ b = -(a ⋆ b)`. -/
theorem neg_binMul (a b : R) : NaryMul.binMul n (-a) b = -(NaryMul.binMul n a b) := by
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (two_le_n (R := R) (m := m) (n := n))
  let i₀ : Fin n := ⟨0, hn⟩
  have ha : pairConst n a b 1 = Function.update (pairConst n a b 1) i₀ a := by
    ext j; by_cases hj : j = i₀
    · subst hj; simp [pairConst_apply, i₀]
    · simp [hj]
  have hna : pairConst n (-a) b 1 = Function.update (pairConst n a b 1) i₀ (-a) := by
    ext j; by_cases hj : j = i₀
    · subst hj; simp [pairConst_apply, i₀]
    · have hj0 : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
      rw [Function.update_of_ne hj]
      simp [pairConst_apply, hj0]
  rw [NaryMul.binMul_def, NaryMul.binMul_def, hna,
    KrasnerMNHyperring.nmul_update_neg (m := m), ← ha]

/-- Sign law on the right of `binMul`: `a ⋆ (-b) = -(a ⋆ b)`. -/
theorem binMul_neg (a b : R) : NaryMul.binMul n a (-b) = -(NaryMul.binMul n a b) := by
  rw [binMul_comm (m := m), neg_binMul (m := m), binMul_comm (m := m)]

/-- `binMul x ·` distributes over $m$-ary hyperaddition `hadd`. -/
theorem image_binMul_hadd (x : R) (v : Fin m → R) :
    (NaryMul.binMul n x ·) '' NaryHyperAdd.hadd v =
      NaryHyperAdd.hadd (fun j ↦ NaryMul.binMul n x (v j)) := by
  have hn : 2 ≤ n := two_le_n (R := R) (m := m) (n := n)
  let i₁ : Fin n := ⟨1, hn⟩
  let a : Fin n → R := pairConst n x 1 1
  have ha : ∀ y : R, Function.update a i₁ y = pairConst n x y 1 := by
    intro y; ext j
    by_cases hj : j = i₁
    · subst hj; simp [pairConst_apply, i₁]
    · rw [Function.update_of_ne hj]
      by_cases hj0 : j.val = 0
      · simp [a, pairConst_apply, hj0]
      · have hj1 : j.val ≠ 1 := fun h1 ↦ hj (Fin.ext h1)
        simp [a, pairConst_apply, hj0, hj1]
  have hdist := KrasnerMNHyperring.nmul_hadd (R := R) (m := m) (n := n) a i₁ v
  simpa [NaryMulop.nmulAt_def, ha, NaryMul.binMul_def] using hdist

/-- `binMul x ·` distributes over the induced binary hyperaddition `binHadd`. -/
theorem image_binMul_binHadd (x y z : R) :
    (NaryMul.binMul n x ·) '' NaryHyperAdd.binHadd m y z =
      NaryHyperAdd.binHadd m (NaryMul.binMul n x y) (NaryMul.binMul n x z) := by
  rw [NaryHyperAdd.binHadd_def, image_binMul_hadd, NaryHyperAdd.binHadd_def]
  congr 1; ext j
  simp only [pairConst_apply]
  split_ifs <;> simp [binMul_zero (m := m)]

/-- Right `binMul · z` distributes over `binHadd`. -/
theorem image_binMul_right_binHadd (x y z : R) :
    (NaryMul.binMul n · z) '' NaryHyperAdd.binHadd m x y =
      NaryHyperAdd.binHadd m (NaryMul.binMul n x z) (NaryMul.binMul n y z) := by
  have hfn : (NaryMul.binMul n · z) = (NaryMul.binMul n z ·) := by
    ext u; exact binMul_comm (m := m) u z
  rw [hfn, image_binMul_binHadd, binMul_comm (m := m) z x, binMul_comm (m := m) z y]

/-- Prefix product decomposition: `nmul x` equals the `Finset.univ` product in
`binCommMonoidWithZero R m n`. -/
theorem nmul_eq_prod (x : Fin n → R) :
    NaryMul.nmul x =
      @Finset.prod (Fin n) R (binCommMonoidWithZero R m n).toCommMonoid Finset.univ x := by
  let _ : CommMonoidWithZero R := binCommMonoidWithZero R m n
  have hn : 2 ≤ n := two_le_n (R := R) (m := m) (n := n)
  have step : ∀ (k : ℕ) (_ : 1 ≤ k) (hkn : k < n),
      NaryMul.nmul (fun j : Fin n ↦ if j.val < k + 1 then x j else 1) =
        NaryMul.binMul n (NaryMul.nmul (fun j : Fin n ↦ if j.val < k then x j else 1))
          (x ⟨k, hkn⟩) := by
    intro k hk1 hkn
    let v : Fin (n + (n - 1)) → R := fun t ↦
      if ht : t.val < k then x ⟨t.val, by omega⟩ else if t.val = n then x ⟨k, hkn⟩ else 1
    have hslice0 : NaryHyperop.slice n ⟨0, by omega⟩ v =
        fun j : Fin n ↦ if j.val < k then x j else 1 := by
      ext j; have hj := j.isLt
      simp only [NaryHyperop.slice_apply, zero_add, v]
      by_cases hjk : j.val < k
      · simp [hjk]
      · simp [hjk, show j.val ≠ n by omega]
    have hsplice0 : ∀ y : R,
        NaryHyperop.splice n ⟨0, by omega⟩ v y = pairConst n y (x ⟨k, hkn⟩) 1 := by
      intro y; ext t; have ht := t.isLt
      simp only [NaryHyperop.splice_def, pairConst_apply]
      have hcases : t.val = 0 ∨ t.val = 1 ∨ 2 ≤ t.val := by omega
      rcases hcases with ht0 | ht1 | ht2
      · simp [ht0]
      · have hnot : ¬(n < k) := by omega
        have heq : 1 + (n - 1) = n := by omega
        simp [ht1, v, heq, hnot]
      · have hnot : ¬(t.val + (n - 1) < k) := by omega
        have hne : t.val + (n - 1) ≠ n := by omega
        have ht0 : t.val ≠ 0 := by omega
        have ht1 : t.val ≠ 1 := by omega
        simp [ht0, ht1, v, hnot, hne]
    let ik : Fin n := ⟨k, hkn⟩
    have hik : ik.val = k := rfl
    have hslicek : NaryHyperop.slice n ik v =
        constWith n (1 : R) ⟨n - k, by omega⟩ (x ⟨k, hkn⟩) := by
      ext t; have ht := t.isLt
      simp only [NaryHyperop.slice_apply, constWith_apply, Fin.ext_iff, hik, v]
      by_cases htnk : t.val = n - k
      · have hnot : ¬(n < k) := by omega
        have heq : k + (n - k) = n := by omega
        simp [htnk, heq, hnot]
      · have hnot : ¬(k + t.val < k) := by omega
        have hne : k + t.val ≠ n := by omega
        simp [htnk, hnot, hne]
    have hsplicek : NaryHyperop.splice n ik v (x ⟨k, hkn⟩) =
        fun j : Fin n ↦ if j.val < k + 1 then x j else 1 := by
      ext j; have hj := j.isLt
      simp only [NaryHyperop.splice_def, hik]
      by_cases hjk : j.val < k
      · have hjk1 : j.val < k + 1 := by omega
        simp [hjk, hjk1, v]
      · by_cases hjeq : j.val = k
        · simp only [hjeq, Nat.lt_irrefl, Nat.lt_add_one, ↓reduceIte]
          exact congrArg x (Fin.ext hjeq.symm)
        · have hnot1 : ¬(j.val < k + 1) := by omega
          have hnot2 : ¬(j.val + (n - 1) < k) := by omega
          have hne : j.val + (n - 1) ≠ n := by omega
          simp [hjk, hjeq, hnot1, v, hnot2, hne]
    have hassoc := NarySemigroup.nmul_assoc (R := R) (n := n) ⟨0, by omega⟩ ik v
    simp only [NaryMulop.nestAt_def, hslice0, hsplice0, hslicek, nmul_constWith_one (m := m)]
      at hassoc
    rw [hsplicek] at hassoc
    exact hassoc.symm
  have hpref : ∀ k : ℕ, k ≤ n →
      NaryMul.nmul (fun j : Fin n ↦ if j.val < k then x j else 1) =
        ∏ j : Fin n, if j.val < k then x j else 1 := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.prod_const_one]
      exact nmul_one_const (m := m)
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | hkpos
      · subst h0
        have hfun : (fun j : Fin n ↦ if j.val < 1 then x j else 1) =
            constWith n (1 : R) ⟨0, by omega⟩ (x ⟨0, by omega⟩) := by
          ext j
          by_cases hj0 : j.val = 0
          · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
            simp [hj]
          · have hnot : ¬(j.val < 1) := by omega
            have hjne : j ≠ ⟨0, by omega⟩ := fun h ↦ hj0 (congrArg Fin.val h)
            simp [hnot, hjne]
        rw [hfun, nmul_constWith_one (m := m)]
        have hprod : (∏ j : Fin n, constWith n (1 : R) ⟨0, by omega⟩ (x ⟨0, by omega⟩) j) =
            x ⟨0, by omega⟩ := by
          rw [Finset.prod_eq_single ⟨0, by omega⟩]
          · simp
          · intro b _ hb; simp [hb]
          · intro hab; exact absurd (Finset.mem_univ _) hab
        exact hprod.symm
      · have ihk := ih (Nat.le_of_lt hk)
        rw [step k hkpos hk, ihk]
        change (∏ j : Fin n, if j.val < k then x j else 1) * x ⟨k, hk⟩ =
          ∏ j : Fin n, if j.val < k + 1 then x j else 1
        have hsplit : (∏ j : Fin n, if j.val < k + 1 then x j else 1) =
            x ⟨k, hk⟩ * ∏ j ∈ Finset.univ.erase ⟨k, hk⟩, (if j.val < k + 1 then x j else 1) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨k, hk⟩)]
          simp
        have hsplit2 : (∏ j : Fin n, if j.val < k then x j else 1) =
            1 * ∏ j ∈ Finset.univ.erase ⟨k, hk⟩, (if j.val < k then x j else 1) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨k, hk⟩)]
          simp
        rw [hsplit, hsplit2, one_mul, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjne : j.val ≠ k := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        split_ifs <;> first | rfl | omega
  have hall := hpref n le_rfl
  simpa using hall

/-- Splitting `nmul x` at slot `i`: `nmul x = x i ⋆ nmul (update x i 1)`. -/
theorem nmul_eq_binMul_erase (x : Fin n → R) (i : Fin n) :
    NaryMul.nmul x = NaryMul.binMul n (x i) (NaryMul.nmul (Function.update x i 1)) := by
  let _ : CommMonoidWithZero R := binCommMonoidWithZero R m n
  rw [nmul_eq_prod (m := m), nmul_eq_prod (m := m)]
  change (∏ j : Fin n, x j) = x i * ∏ j : Fin n, Function.update x i 1 j
  have h1 : (∏ j : Fin n, x j) = x i * ∏ j ∈ Finset.univ.erase i, x j :=
    (Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)).symm
  have h2 : (∏ j : Fin n, Function.update x i 1 j) =
      1 * ∏ j ∈ Finset.univ.erase i, Function.update x i 1 j := by
    rw [← Finset.mul_prod_erase Finset.univ (Function.update x i 1) (Finset.mem_univ i),
      Function.update_self]
  rw [h1, h2, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- `binPow n x (a + b) = binMul n (binPow n x a) (binPow n x b)`. -/
theorem binPow_add (x : R) (a b : ℕ) :
    NaryMul.binPow n x (a + b) =
      NaryMul.binMul n (NaryMul.binPow n x a) (NaryMul.binPow n x b) := by
  induction b with
  | zero => simp [binMul_one (m := m)]
  | succ b ih =>
    rw [Nat.add_succ, NaryMul.binPow_succ, ih, NaryMul.binPow_succ, binMul_assoc (m := m)]

/-- `binPow n x (a * b) = binPow n (binPow n x a) b`. -/
theorem binPow_mul (x : R) (a b : ℕ) :
    NaryMul.binPow n x (a * b) = NaryMul.binPow n (NaryMul.binPow n x a) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, binPow_add (m := m), ih, NaryMul.binPow_succ]

/-- `binPow n (binMul n x y) k = binMul n (binPow n x k) (binPow n y k)`. -/
theorem binPow_binMul (x y : R) (k : ℕ) :
    NaryMul.binPow n (NaryMul.binMul n x y) k =
      NaryMul.binMul n (NaryMul.binPow n x k) (NaryMul.binPow n y k) := by
  induction k with
  | zero => simp [binMul_one (m := m)]
  | succ k ih =>
    simp only [NaryMul.binPow_succ, ih]
    rw [binMul_assoc (m := m), binMul_assoc (m := m),
      ← binMul_assoc (m := m) (NaryMul.binPow n y k),
      binMul_comm (m := m) (NaryMul.binPow n y k) x, binMul_assoc (m := m)]

private lemma prod_const_eq_binPow {ι : Type*} [Fintype ι] (x : R) :
    @Finset.prod ι R (binCommMonoidWithZero R m n).toCommMonoid Finset.univ (fun _ ↦ x) =
      NaryMul.binPow n x (Fintype.card ι) := by
  classical
  let _ : CommMonoidWithZero R := binCommMonoidWithZero R m n
  have h : ∀ (s : Finset ι), (∏ _ ∈ s, x) = NaryMul.binPow n x s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, ih, NaryMul.binPow_succ,
        binMul_comm (m := m)]
      rfl
  exact h Finset.univ

/-- Constant $n$-ary product `nmul (fun _ ↦ x)` equals `binPow n x n`. -/
theorem nmul_const_eq_binPow (x : R) :
    NaryMul.nmul (fun _ : Fin n ↦ x) = NaryMul.binPow n x n := by
  rw [nmul_eq_prod (m := m), prod_const_eq_binPow (m := m), Fintype.card_fin]

/-- Repeating `x` in the first `t` slots and `1` elsewhere gives `binPow n x (min t n)`. -/
theorem nmul_repeatPrefix_eq_binPow (x : R) (t : ℕ) :
    NaryMul.nmul (fun j : Fin n ↦ if j.val < t then x else 1) = NaryMul.binPow n x (min t n) := by
  let _ : CommMonoidWithZero R := binCommMonoidWithZero R m n
  rw [nmul_eq_prod (m := m)]
  change (∏ j : Fin n, if j.val < t then x else 1) = NaryMul.binPow n x (min t n)
  have h : (∏ j : Fin n, if j.val < t then x else 1) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < t), x := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ j.val < t)
      (fun j ↦ if j.val < t then x else 1)]
    have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < t),
        if j.val < t then x else 1) =
        ∏ _ ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < t), x := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [(Finset.mem_filter.mp hj).2]
    have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬(j.val < t)),
        if j.val < t then x else 1) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      simp [(Finset.mem_filter.mp hj).2]
    rw [h1, h2, mul_one]
  have hpow : ∀ s : Finset (Fin n), (∏ _ ∈ s, x) = NaryMul.binPow n x s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, ih, NaryMul.binPow_succ,
        binMul_comm (m := m)]
      rfl
  rw [h, hpow]
  have hcard : (Finset.univ.filter (fun j : Fin n ↦ j.val < t)).card = min t n := by
    rw [show Finset.univ.filter (fun j : Fin n ↦ j.val < t) =
      Finset.image (fun k : Fin (min t n) ↦ ⟨k.val, lt_of_lt_of_le k.isLt (min_le_right _ _)⟩)
        Finset.univ by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.ext_iff]
      exact ⟨fun hj ↦ ⟨⟨j.val, lt_min hj j.isLt⟩, rfl⟩,
        fun ⟨k, hk⟩ ↦ hk ▸ lt_of_lt_of_le k.isLt (min_le_left _ _)⟩]
    rw [Finset.card_image_of_injective _ fun a b h ↦ by simpa [Fin.ext_iff] using h]
    simp
  rw [hcard]

/-- Iterated product `iterNmul nmul l v` equals the product of all entries of `v` in
`binCommMonoidWithZero R m n`. -/
theorem iterNmul_eq_prod (l : ℕ) (v : Fin (l * (n - 1) + 1) → R) :
    NaryMulop.iterNmul NaryMul.nmul l v =
      @Finset.prod (Fin (l * (n - 1) + 1)) R
        (binCommMonoidWithZero R m n).toCommMonoid Finset.univ v := by
  let _ : CommMonoidWithZero R := binCommMonoidWithZero R m n
  have hn : 2 ≤ n := two_le_n (R := R) (m := m) (n := n)
  induction l with
  | zero =>
    simp only [NaryMulop.iterNmul_zero]
    rw [Finset.prod_eq_single (0 : Fin (0 * (n - 1) + 1))]
    · intro b _ hb; exact absurd (Fin.ext (by have := b.isLt; omega)) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ l ih =>
    dsimp only [NaryMulop.iterNmul]
    rw [nmul_eq_prod (m := m)]
    have hsplit : (∏ j : Fin n,
        if hj : j.val = 0 then
          NaryMulop.iterNmul (n := n) NaryMul.nmul l
            (fun k : Fin (l * (n - 1) + 1) ↦ v ⟨k.val, by rw [Nat.succ_mul]; omega⟩)
        else v ⟨l * (n - 1) + j.val, by rw [Nat.succ_mul]; omega⟩) =
        NaryMulop.iterNmul (n := n) NaryMul.nmul l
          (fun k : Fin (l * (n - 1) + 1) ↦ v ⟨k.val, by rw [Nat.succ_mul]; omega⟩) *
          ∏ j ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩,
            v ⟨l * (n - 1) + j.val, by rw [Nat.succ_mul]; omega⟩ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩)]
      simp only [↓reduceDIte]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj0 : j.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      simp [hj0]
    rw [hsplit, ih]
    let sPre : Finset (Fin ((l + 1) * (n - 1) + 1)) :=
      Finset.univ.map ⟨fun k : Fin (l * (n - 1) + 1) ↦ ⟨k.val, by rw [Nat.succ_mul]; omega⟩,
        fun a b h ↦ by simpa [Fin.ext_iff] using h⟩
    let sTail : Finset (Fin ((l + 1) * (n - 1) + 1)) :=
      (Finset.univ.erase ⟨0, by omega⟩).map
        ⟨fun j : Fin n ↦ ⟨l * (n - 1) + j.val, by rw [Nat.succ_mul]; omega⟩,
          fun a b h ↦ by simpa [Fin.ext_iff] using h⟩
    have hdisj : Disjoint sPre sTail := by
      rw [Finset.disjoint_left]
      rintro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨k, _, hkx⟩
      rcases Finset.mem_map.mp hx2 with ⟨j, hj, hjx⟩
      have hk := k.isLt
      have hj0 : j.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hkval : k.val = x.val := congrArg Fin.val hkx
      have hjval : l * (n - 1) + j.val = x.val := congrArg Fin.val hjx
      omega
    have hunion : sPre ∪ sTail = Finset.univ := by
      ext x
      have hxlt : x.val < l * (n - 1) + (n - 1) + 1 := by simpa [Nat.add_one_mul] using x.isLt
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hx : x.val < l * (n - 1) + 1
      · exact .inl (Finset.mem_map.mpr ⟨⟨x.val, hx⟩, Finset.mem_univ _, rfl⟩)
      · refine .inr (Finset.mem_map.mpr ⟨⟨x.val - l * (n - 1), by omega⟩,
          Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, Fin.ext ?_⟩)
        · intro h0; simp only [Fin.ext_iff] at h0; omega
        · change l * (n - 1) + (x.val - l * (n - 1)) = x.val; omega
    have h1 : (∏ k : Fin (l * (n - 1) + 1), v ⟨k.val, by rw [Nat.succ_mul]; omega⟩) =
        ∏ x ∈ sPre, v x := by
      simp [sPre, Finset.prod_map]; rfl
    have h2 : (∏ j ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩,
        v ⟨l * (n - 1) + j.val, by rw [Nat.succ_mul]; omega⟩) =
        ∏ x ∈ sTail, v x := by
      rw [Finset.prod_map]; rfl
    rw [h1, h2, ← Finset.prod_union hdisj, hunion]

/-- `iterNmul nmul l` on the constant `x` tuple equals `binPow n x (l * (n - 1) + 1)`. -/
theorem iterNmul_const_eq_binPow (l : ℕ) (x : R) :
    NaryMulop.iterNmul (R := R) (n := n) NaryMul.nmul l (fun _ ↦ x) =
      NaryMul.binPow n x (l * (n - 1) + 1) := by
  rw [iterNmul_eq_prod (m := m), prod_const_eq_binPow (m := m), Fintype.card_fin]

end Algebra
end UnitalCommKrasnerMNHyperring

end Hyperstructure.Nary

end
