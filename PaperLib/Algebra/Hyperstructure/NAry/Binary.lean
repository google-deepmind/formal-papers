/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Hyperstructure.KrasnerHyperring
public import PaperLib.Algebra.Hyperstructure.NAry.Model

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Binary Specialization `(2, 2)` Bridge to Krasner Hyperrings

Under standard Lean axioms, this module (in namespace `PaperLib.Hyperstructure.Nary`) constructs
explicit bidirectional bridges between the `(m, n)`-ary hyperstructure hierarchy specialized to
`(m, n) = (2, 2)` and the classical binary canonical hypergroup and Krasner hyperring hierarchy:

1. **Additive `(2)` equivalence**: explicit `@[instance_reducible] def` conversions
   `binNaryHyperAdd` / `binCanonicalNaryHypergroup` (from `AddCanonicalHypergroup H` to
   `CanonicalNaryHypergroup H 2`) and `toHyperAdd` / `toAddCanonicalHypergroup` (from
   `CanonicalNaryHypergroup H 2` to `AddCanonicalHypergroup H`), together with exact roundtrip
   identities.
2. **Multiplicative and Krasner `(2, 2)` equivalence**: explicit conversions `binNaryMul`,
   `binNarySemigroup`, `binCommNarySemigroup`, `binKrasnerMNHyperring`, and
   `binUnitalCommKrasnerMNHyperring` in the forward direction, and `toMul`, `toSemigroup`,
   `toCommSemigroup`, `toNonUnitalKrasnerHyperring`, and `toCommKrasnerHyperring` in the backward
   direction, together with exact roundtrip theorems.
3. **Morphisms, isomorphisms, and `DiscreteHyper` compatibility**: explicit `Equiv`s
   `krasnerHomEquiv`, `krasnerEquivEquiv`, `krasnerMNHomEquiv`, and `krasnerMNEquivEquiv` in both
   directions, and exact agreement of the `(2, 2)` discrete operations and
   `RingHom.toKrasnerMNHom 2 2` with `DiscreteHyper` and `RingHom.toKrasnerHom`.

## Main definitions

* `PaperLib.Hyperstructure.Nary.binNaryHyperAdd`,
  `PaperLib.Hyperstructure.Nary.binCanonicalNaryHypergroup`,
  `PaperLib.Hyperstructure.Nary.toHyperAdd`,
  `PaperLib.Hyperstructure.Nary.toAddCanonicalHypergroup`:
  additive `(2)` bridge conversions between binary and `2`-ary hyperaddition.
* `PaperLib.Hyperstructure.Nary.binNaryMul`,
  `PaperLib.Hyperstructure.Nary.binNarySemigroup`,
  `PaperLib.Hyperstructure.Nary.binCommNarySemigroup`,
  `PaperLib.Hyperstructure.Nary.toMul`,
  `PaperLib.Hyperstructure.Nary.toSemigroup`,
  `PaperLib.Hyperstructure.Nary.toCommSemigroup`,
  `PaperLib.Hyperstructure.Nary.toNonUnitalKrasnerHyperring`,
  `PaperLib.Hyperstructure.Nary.toCommKrasnerHyperring`:
  multiplicative and Krasner hyperring `(2, 2)` bridge conversions.
* `PaperLib.Hyperstructure.Nary.krasnerHomEquiv`,
  `PaperLib.Hyperstructure.Nary.krasnerEquivEquiv`,
  `PaperLib.Hyperstructure.Nary.krasnerMNHomEquiv`,
  `PaperLib.Hyperstructure.Nary.krasnerMNEquivEquiv`:
  bundled morphism and isomorphism equivalences at `(2, 2)`.

## Main results

* `PaperLib.Hyperstructure.Nary.toAddCanonicalHypergroup_binCanonicalNaryHypergroup`,
  `PaperLib.Hyperstructure.Nary.binCanonicalNaryHypergroup_toAddCanonicalHypergroup`:
  exact additive `(2)` roundtrip identities.
* `PaperLib.Hyperstructure.Nary.binKrasnerMNHyperring`,
  `PaperLib.Hyperstructure.Nary.binUnitalCommKrasnerMNHyperring`,
  `PaperLib.Hyperstructure.Nary.toNonUnitalKrasnerHyperring_binKrasnerMNHyperring`,
  `PaperLib.Hyperstructure.Nary.toCommKrasnerHyperring_binUnitalCommKrasnerMNHyperring`,
  `PaperLib.Hyperstructure.Nary.binKrasnerMNHyperring_toNonUnitalKrasnerHyperring`,
  `PaperLib.Hyperstructure.Nary.binUnitalCommKrasnerMNHyperring_toCommKrasnerHyperring`:
  forward Krasner `(2, 2)` bridge theorems and bidirectional roundtrip identities.
* `PaperLib.Hyperstructure.Nary.discreteHyper_binHadd_eq_hadd`,
  `PaperLib.Hyperstructure.Nary.discreteHyper_binMul_eq_mul`,
  `PaperLib.Hyperstructure.Nary.discreteHyper_hadd_eq_binNaryHyperAdd`,
  `PaperLib.Hyperstructure.Nary.discreteHyper_nmul_eq_binNaryMul`,
  `PaperLib.Hyperstructure.Nary.discreteHyper_toCommKrasnerHyperring_eq`,
  `PaperLib.Hyperstructure.Nary.ringHom_toKrasnerMNHom_two_two`:
  `DiscreteHyper` `(2, 2)` coherence theorems.

## References

* S. Mirvakili and B. Davvaz, *Relations on Krasner (m,n)-hyperrings*, European Journal of
  Combinatorics **31** (2010), no. 3, 790–802.
* V. Leoreanu-Fotea and B. Davvaz, *n-hypergroups and binary relations*, European Journal of
  Combinatorics **29** (2008), no. 5, 1207–1218.
* M. Krasner, *A class of hyperrings and hyperfields*, International Journal of Mathematics and
  Mathematical Sciences **6** (1983), no. 2, 307–311, doi:10.1155/S0161171283000265.
* B. Davvaz and V. Leoreanu-Fotea, *Hyperring Theory and Applications*, International Academic
  Press, Palm Harbor, FL, 2007, ISBN 978-1-57485-064-2.

## Tags

hyperstructure, Krasner hyperring, n-ary hypergroup, Krasner (m,n)-hyperring, binary specialization
-/

public section

open Hyperstructure.Nary

namespace PaperLib.Hyperstructure.Nary

/-! ### Private `Fin 2` and `Fin 3` Vector Helpers -/

section Fin2Helpers

private lemma fin2_perm_cases (σ : Equiv.Perm (Fin 2)) :
    (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  match h0 : σ 0, h1 : σ 1 with
  | ⟨0, _⟩, ⟨0, _⟩ => exact absurd (h0.trans h1.symm) h01
  | ⟨0, _⟩, ⟨1, _⟩ => exact .inl ⟨rfl, rfl⟩
  | ⟨1, _⟩, ⟨0, _⟩ => exact .inr ⟨rfl, rfl⟩
  | ⟨1, _⟩, ⟨1, _⟩ => exact absurd (h0.trans h1.symm) h01

private lemma vec2_eq {α : Type*} (x : Fin 2 → α) : ![x 0, x 1] = x := by
  ext k
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ => rfl

private lemma pairConst_two_eq {α : Type*} (v : Fin 2 → α) (c : α) :
    pairConst 2 (v 0) (v 1) c = v := by
  ext k
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ => rfl

private lemma vec2_comp {α β : Type*} (f : α → β) (x y : α) :
    f ∘ ![x, y] = ![f x, f y] := by
  ext k
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ => rfl

private lemma update_vec2_zero {α : Type*} (a b c : α) :
    Function.update ![a, b] 0 c = ![c, b] := by
  ext k
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ => rfl

private lemma update_vec2_one {α : Type*} (a b c : α) :
    Function.update ![a, b] 1 c = ![a, c] := by
  ext k
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ => rfl

private lemma slice_two_zero {α : Type*} (a b c : α) :
    NaryHyperop.slice 2 0 ![a, b, c] = ![a, b] := by
  ext k
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ => rfl

private lemma splice_two_zero {α : Type*} (a b c y : α) :
    NaryHyperop.splice 2 0 ![a, b, c] y = ![y, c] := by
  ext k
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ => rfl

private lemma slice_two_one {α : Type*} (a b c : α) :
    NaryHyperop.slice 2 1 ![a, b, c] = ![b, c] := by
  ext k
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ => rfl

private lemma splice_two_one {α : Type*} (a b c y : α) :
    NaryHyperop.splice 2 1 ![a, b, c] y = ![a, y] := by
  ext k
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ => rfl

end Fin2Helpers

/-! ### Section 1: Additive `(2)` Bridge (`AddCanonicalHypergroup` ↔ `CanonicalNaryHypergroup`) -/

section AdditiveBridge

/-- View a binary `HyperAdd H` as a `2`-ary `NaryHyperAdd H 2`. -/
@[expose, instance_reducible]
def binNaryHyperAdd (H : Type*) [HyperAdd H] : NaryHyperAdd H 2 where
  hadd v := HyperAdd.hadd (v 0) (v 1)

/-- Evaluation of `binNaryHyperAdd`. -/
@[simp]
theorem binNaryHyperAdd_hadd {H : Type*} [HyperAdd H] (v : Fin 2 → H) :
    @NaryHyperAdd.hadd H 2 (binNaryHyperAdd H) v = HyperAdd.hadd (v 0) (v 1) := rfl

/-- The induced `binHadd 2` of `binNaryHyperAdd H` agrees identically with `HyperAdd.hadd`. -/
@[simp]
theorem binHadd_binNaryHyperAdd {H : Type*} [HyperAdd H] [Zero H] (x y : H) :
    @NaryHyperAdd.binHadd H 2 (binNaryHyperAdd H) _ x y = HyperAdd.hadd x y := rfl

/-- Every binary `AddCanonicalHypergroup H` induces a `CanonicalNaryHypergroup H 2`. -/
@[expose, instance_reducible]
def binCanonicalNaryHypergroup (H : Type*) [AddCanonicalHypergroup H] :
    CanonicalNaryHypergroup H 2 where
  toNaryHyperAdd := binNaryHyperAdd H
  hadd_total v := Polygroup.hadd_nonempty (v 0) (v 1)
  hadd_assoc i j v := by
    have hnest0 : NaryHyperop.nestAt (@NaryHyperAdd.hadd H 2 (binNaryHyperAdd H)) 0 v =
        haddRight (HyperAdd.hadd (v 0) (v 1)) (v 2) := by
      ext z
      simp only [NaryHyperop.mem_nestAt_iff, binNaryHyperAdd_hadd, mem_haddRight_iff]
      rfl
    have hnest1 : NaryHyperop.nestAt (@NaryHyperAdd.hadd H 2 (binNaryHyperAdd H)) 1 v =
        haddLeft (v 0) (HyperAdd.hadd (v 1) (v 2)) := by
      ext z
      simp only [NaryHyperop.mem_nestAt_iff, binNaryHyperAdd_hadd, mem_haddLeft_iff]
      rfl
    have heq : NaryHyperop.nestAt (@NaryHyperAdd.hadd H 2 (binNaryHyperAdd H)) 0 v =
        NaryHyperop.nestAt (@NaryHyperAdd.hadd H 2 (binNaryHyperAdd H)) 1 v := by
      rw [hnest0, hnest1]
      exact Polygroup.hadd_assoc (v 0) (v 1) (v 2)
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact heq
    | ⟨1, _⟩, ⟨0, _⟩ => exact heq.symm
  hadd_quasi a b i := by
    match i with
    | ⟨0, _⟩ =>
      obtain ⟨u, hu⟩ := Polygroup.hadd_nonempty b (-a 1)
      refine ⟨u, ?_⟩
      simpa using (Polygroup.mem_hadd_rev hu).1
    | ⟨1, _⟩ =>
      obtain ⟨u, hu⟩ := Polygroup.hadd_nonempty (-a 0) b
      refine ⟨u, ?_⟩
      simpa using (Polygroup.mem_hadd_rev hu).2
  two_le_m := le_rfl
  hadd_comm σ v := by
    simp only [binNaryHyperAdd_hadd, Function.comp_apply]
    rcases fin2_perm_cases σ with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, AddCanonicalHypergroup.hadd_comm]
  zero_scalar i x := by
    match i with
    | ⟨0, _⟩ => simp [binNaryHyperAdd_hadd]
    | ⟨1, _⟩ => simp [binNaryHyperAdd_hadd]
  zero_mem_hadd_neg x := by
    simp [binNaryHyperAdd_hadd]
  neg_unique x y hy := by
    rw [binNaryHyperAdd_hadd, Polygroup.zero_mem_hadd_iff] at hy
    exact hy
  hadd_rev x v i hx := by
    match i with
    | ⟨0, _⟩ => simpa [binNaryHyperAdd_hadd] using (Polygroup.mem_hadd_rev hx).1
    | ⟨1, _⟩ => simpa [binNaryHyperAdd_hadd] using (Polygroup.mem_hadd_rev hx).2

/-- View a `2`-ary pointed additive structure `[NaryHyperAdd H 2] [Zero H]` as a binary
`HyperAdd H` via `NaryHyperAdd.binHadd 2`. -/
@[expose, instance_reducible]
def toHyperAdd (H : Type*) [NaryHyperAdd H 2] [Zero H] : HyperAdd H where
  hadd := NaryHyperAdd.binHadd 2

/-- Evaluation of `toHyperAdd`. -/
@[simp]
theorem toHyperAdd_hadd {H : Type*} [NaryHyperAdd H 2] [Zero H] (x y : H) :
    @HyperAdd.hadd H (toHyperAdd H) x y = NaryHyperAdd.binHadd 2 x y := rfl

/-- Every `CanonicalNaryHypergroup H 2` induces a binary `AddCanonicalHypergroup H`. -/
@[expose, instance_reducible]
def toAddCanonicalHypergroup (H : Type*) [CanonicalNaryHypergroup H 2] :
    AddCanonicalHypergroup H where
  toHyperAdd := toHyperAdd H
  hadd_nonempty := NaryHyperAdd.binHadd_nonempty
  hadd_assoc := NaryHyperAdd.binHadd_assoc
  zero_hadd := NaryHyperAdd.zero_binHadd
  hadd_zero := NaryHyperAdd.binHadd_zero
  mem_hadd_rev hz :=
    ⟨NaryHyperAdd.mem_binHadd_rev_left.mp hz, NaryHyperAdd.mem_binHadd_rev_right.mp hz⟩
  hadd_comm := NaryHyperAdd.binHadd_comm

private lemma hyperAdd_ext {H : Type*} {a b : HyperAdd H}
    (h : ∀ x y, a.hadd x y = b.hadd x y) : a = b := by
  cases a; cases b; congr 1; funext x y; exact h x y

private lemma polygroup_ext {H : Type*} {a b : Polygroup H}
    (hHadd : a.toHyperAdd = b.toHyperAdd) (hZero : a.toZero = b.toZero)
    (hNeg : a.toNeg = b.toNeg) : a = b := by
  cases a; cases b; congr 1

private lemma addCanonicalHypergroup_ext {H : Type*} {a b : AddCanonicalHypergroup H}
    (hHadd : a.toHyperAdd = b.toHyperAdd) (hZero : a.toZero = b.toZero)
    (hNeg : a.toNeg = b.toNeg) : a = b := by
  cases a; cases b; congr 1
  exact polygroup_ext hHadd hZero hNeg

private lemma naryHyperAdd_ext {H : Type*} {m : ℕ} {a b : NaryHyperAdd H m}
    (h : ∀ v, a.hadd v = b.hadd v) : a = b := by
  cases a; cases b; congr 1; funext v; exact h v

private lemma narySemihypergroup_ext {H : Type*} {m : ℕ} {a b : NarySemihypergroup H m}
    (h : a.toNaryHyperAdd = b.toNaryHyperAdd) : a = b := by
  cases a; cases b; congr 1

private lemma naryHypergroup_ext {H : Type*} {m : ℕ} {a b : NaryHypergroup H m}
    (h : a.toNaryHyperAdd = b.toNaryHyperAdd) : a = b := by
  cases a; cases b; congr 1
  exact narySemihypergroup_ext h

private lemma canonicalNaryHypergroup_ext {H : Type*} {m : ℕ}
    {a b : CanonicalNaryHypergroup H m} (hHadd : a.toNaryHyperAdd = b.toNaryHyperAdd)
    (hZero : a.toZero = b.toZero) (hNeg : a.toNeg = b.toNeg) : a = b := by
  cases a; cases b; congr 1
  exact naryHypergroup_ext hHadd

/-- Roundtrip equality from `HyperAdd H` to `NaryHyperAdd H 2` and back. -/
theorem toHyperAdd_binNaryHyperAdd (H : Type*) [inst : HyperAdd H] [Zero H] :
    @toHyperAdd H (binNaryHyperAdd H) _ = inst :=
  hyperAdd_ext fun _ _ ↦ rfl

/-- Roundtrip equality from `NaryHyperAdd H 2` to `HyperAdd H` and back. -/
theorem binNaryHyperAdd_toHyperAdd (H : Type*) [inst : NaryHyperAdd H 2] [Zero H] :
    @binNaryHyperAdd H (toHyperAdd H) = inst :=
  naryHyperAdd_ext fun v ↦ congrArg NaryHyperAdd.hadd (pairConst_two_eq v 0)

/-- Roundtrip equality from `AddCanonicalHypergroup H` to `CanonicalNaryHypergroup H 2` and back. -/
theorem toAddCanonicalHypergroup_binCanonicalNaryHypergroup (H : Type*)
    [inst : AddCanonicalHypergroup H] :
    @toAddCanonicalHypergroup H (binCanonicalNaryHypergroup H) = inst :=
  addCanonicalHypergroup_ext rfl rfl rfl

/-- Roundtrip equality from `CanonicalNaryHypergroup H 2` to `AddCanonicalHypergroup H` and back. -/
theorem binCanonicalNaryHypergroup_toAddCanonicalHypergroup (H : Type*)
    [inst : CanonicalNaryHypergroup H 2] :
    @binCanonicalNaryHypergroup H (toAddCanonicalHypergroup H) = inst :=
  canonicalNaryHypergroup_ext (binNaryHyperAdd_toHyperAdd H) rfl rfl

end AdditiveBridge

/-! ### Section 2: Ring `(2, 2)` Bridge (`KrasnerHyperring` ↔ `KrasnerMNHyperring · 2 2`) -/

section RingBridge

/-- View a binary `Mul R` as a `2`-ary `NaryMul R 2`. -/
@[expose, instance_reducible]
def binNaryMul (R : Type*) [Mul R] : NaryMul R 2 where
  nmul x := x 0 * x 1

/-- Evaluation of `binNaryMul`. -/
@[simp]
theorem binNaryMul_nmul {R : Type*} [Mul R] (x : Fin 2 → R) :
    @NaryMul.nmul R 2 (binNaryMul R) x = x 0 * x 1 := rfl

/-- The induced `binMul 2` of `binNaryMul R` agrees identically with `HMul.hMul`. -/
@[simp]
theorem binMul_binNaryMul {R : Type*} [Mul R] [One R] (a b : R) :
    @NaryMul.binMul R 2 (binNaryMul R) _ a b = a * b := rfl

/-- Every `Semigroup R` induces a `2`-ary `NarySemigroup R 2`. -/
@[expose, instance_reducible]
def binNarySemigroup (R : Type*) [Semigroup R] : NarySemigroup R 2 where
  toNaryMul := binNaryMul R
  nmul_assoc i j v := by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => simp [NaryMulop.nestAt_def, NaryHyperop.slice_def,
        NaryHyperop.splice_def, mul_assoc]
    | ⟨1, _⟩, ⟨0, _⟩ => simp [NaryMulop.nestAt_def, NaryHyperop.slice_def,
        NaryHyperop.splice_def, mul_assoc]

/-- Every `CommSemigroup R` induces a `2`-ary `CommNarySemigroup R 2`. -/
@[expose, instance_reducible]
def binCommNarySemigroup (R : Type*) [CommSemigroup R] : CommNarySemigroup R 2 where
  toNarySemigroup := binNarySemigroup R
  nmul_comm σ x := by
    simp only [binNaryMul_nmul, Function.comp_apply]
    rcases fin2_perm_cases σ with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, mul_comm]

/-- Every `NonUnitalKrasnerHyperring R` induces a `KrasnerMNHyperring R 2 2`. -/
theorem binKrasnerMNHyperring (R : Type*) [NonUnitalKrasnerHyperring R] :
    @KrasnerMNHyperring R 2 2 (binCanonicalNaryHypergroup R) (binNarySemigroup R) :=
  let _ := binCanonicalNaryHypergroup R
  let _ := binNarySemigroup R
  { one_le_n := by decide
    nmul_hadd := fun a i x ↦ by
      match i with
      | ⟨0, _⟩ =>
        simpa [NaryMulop.nmulAt_def, binNaryMul_nmul, binNaryHyperAdd_hadd] using
          NonUnitalKrasnerHyperring.hadd_mul (x 0) (x 1) (a 1)
      | ⟨1, _⟩ =>
        simpa [NaryMulop.nmulAt_def, binNaryMul_nmul, binNaryHyperAdd_hadd] using
          NonUnitalKrasnerHyperring.mul_hadd (a 0) (x 0) (x 1)
    zero_nmul := fun x i ↦ by
      match i with
      | ⟨0, _⟩ => simp [binNaryMul_nmul]
      | ⟨1, _⟩ => simp [binNaryMul_nmul] }

/-- Every `CommKrasnerHyperring R` induces a `UnitalCommKrasnerMNHyperring R 2 2`. -/
theorem binUnitalCommKrasnerMNHyperring (R : Type*) [CommKrasnerHyperring R] :
    @UnitalCommKrasnerMNHyperring R 2 2 (binCanonicalNaryHypergroup R)
      (binCommNarySemigroup R) inferInstance :=
  let _ := binCanonicalNaryHypergroup R
  let _ := binCommNarySemigroup R
  { toCommKrasnerMNHyperring := @CommKrasnerMNHyperring.mk R 2 2
      (binCanonicalNaryHypergroup R) (binCommNarySemigroup R) (binKrasnerMNHyperring R)
    two_le_n := le_rfl
    nmul_one := fun i x ↦ by
      match i with
      | ⟨0, _⟩ => simp [binNaryMul_nmul]
      | ⟨1, _⟩ => simp [binNaryMul_nmul] }

/-- View a `2`-ary multiplication `NaryMul R 2` as a binary `Mul R` without requiring `One R`. -/
@[expose, instance_reducible]
def toMul (R : Type*) [NaryMul R 2] : Mul R where
  mul a b := NaryMul.nmul ![a, b]

/-- Evaluation of `toMul`. -/
@[simp]
theorem toMul_mul {R : Type*} [NaryMul R 2] (a b : R) :
    @HMul.hMul R R R (@instHMul R (toMul R)) a b = NaryMul.nmul ![a, b] := rfl

/-- When `One R` is present, `toMul` agrees with `NaryMul.binMul 2`. -/
theorem toMul_eq_binMul {R : Type*} [NaryMul R 2] [One R] (a b : R) :
    @HMul.hMul R R R (@instHMul R (toMul R)) a b = NaryMul.binMul 2 a b := by
  rw [toMul_mul, NaryMul.binMul_def, pairConst_two]

/-- Every `2`-ary `NarySemigroup R 2` induces a binary `Semigroup R`. -/
@[expose, instance_reducible]
def toSemigroup (R : Type*) [NarySemigroup R 2] : Semigroup R where
  toMul := toMul R
  mul_assoc a b c := by
    have hassoc := NarySemigroup.nmul_assoc (R := R) (n := 2) 0 1 ![a, b, c]
    simpa [NaryMulop.nestAt_def, slice_two_zero, splice_two_zero, slice_two_one, splice_two_one]
      using hassoc

/-- Every `2`-ary `CommNarySemigroup R 2` induces a binary `CommSemigroup R`. -/
@[expose, instance_reducible]
def toCommSemigroup (R : Type*) [CommNarySemigroup R 2] : CommSemigroup R where
  toSemigroup := toSemigroup R
  mul_comm a b := by
    change NaryMul.nmul ![a, b] = NaryMul.nmul ![b, a]
    have hsw : ![b, a] ∘ Equiv.swap (0 : Fin 2) 1 = ![a, b] := by
      ext k
      match k with
      | ⟨0, _⟩ | ⟨1, _⟩ => rfl
    rw [← hsw, CommNarySemigroup.nmul_comm]

/-- Every `KrasnerMNHyperring R 2 2` induces a binary `NonUnitalKrasnerHyperring R`. -/
@[expose, instance_reducible]
def toNonUnitalKrasnerHyperring (R : Type*)
    [CanonicalNaryHypergroup R 2] [NarySemigroup R 2] [KrasnerMNHyperring R 2 2] :
    NonUnitalKrasnerHyperring R :=
  let _ := toAddCanonicalHypergroup R
  let _ := toSemigroup R
  { toAddCanonicalHypergroup R, toSemigroup R with
    zero_mul := fun a ↦ by
      have h := KrasnerMNHyperring.nmul_update_zero (R := R) (m := 2) (n := 2) ![a, a] 0
      rwa [update_vec2_zero] at h
    mul_zero := fun a ↦ by
      have h := KrasnerMNHyperring.nmul_update_zero (R := R) (m := 2) (n := 2) ![a, a] 1
      rwa [update_vec2_one] at h
    mul_hadd := fun x y z ↦ by
      have hd := KrasnerMNHyperring.nmul_hadd (R := R) (m := 2) (n := 2) ![x, y] 1 ![y, z]
      have hl : (fun w ↦ NaryMul.nmul (Function.update ![x, y] 1 w)) =
          fun w ↦ NaryMul.nmul ![x, w] := by
        ext w; exact congrArg NaryMul.nmul (update_vec2_one x y w)
      have hr : (fun j : Fin 2 ↦ NaryMul.nmul (Function.update ![x, y] 1 (![y, z] j))) =
          pairConst 2 (NaryMul.nmul ![x, y]) (NaryMul.nmul ![x, z]) 0 := by
        ext j
        match j with
        | ⟨0, _⟩ => exact congrArg NaryMul.nmul (update_vec2_one x y y)
        | ⟨1, _⟩ => exact congrArg NaryMul.nmul (update_vec2_one x y z)
      simpa [NaryMulop.nmulAt_def, hl, hr, NaryHyperAdd.binHadd_def, pairConst_two] using hd
    hadd_mul := fun x y z ↦ by
      have hd := KrasnerMNHyperring.nmul_hadd (R := R) (m := 2) (n := 2) ![x, z] 0 ![x, y]
      have hl : (fun w ↦ NaryMul.nmul (Function.update ![x, z] 0 w)) =
          fun w ↦ NaryMul.nmul ![w, z] := by
        ext w; exact congrArg NaryMul.nmul (update_vec2_zero x z w)
      have hr : (fun j : Fin 2 ↦ NaryMul.nmul (Function.update ![x, z] 0 (![x, y] j))) =
          pairConst 2 (NaryMul.nmul ![x, z]) (NaryMul.nmul ![y, z]) 0 := by
        ext j
        match j with
        | ⟨0, _⟩ => exact congrArg NaryMul.nmul (update_vec2_zero x z x)
        | ⟨1, _⟩ => exact congrArg NaryMul.nmul (update_vec2_zero x z y)
      simpa [NaryMulop.nmulAt_def, hl, hr, NaryHyperAdd.binHadd_def, pairConst_two] using hd }

/-- Every `UnitalCommKrasnerMNHyperring R 2 2` induces a binary `CommKrasnerHyperring R`. -/
@[expose, instance_reducible]
def toCommKrasnerHyperring (R : Type*)
    [CanonicalNaryHypergroup R 2] [CommNarySemigroup R 2] [One R]
    [UnitalCommKrasnerMNHyperring R 2 2] : CommKrasnerHyperring R :=
  let nu := toNonUnitalKrasnerHyperring R
  let _ := nu
  { nu with
    one := 1
    one_mul := fun a ↦ by
      change NaryMul.nmul ![1, a] = a
      rw [← pairConst_two 1 a 1, ← NaryMul.binMul_def]
      exact UnitalCommKrasnerMNHyperring.one_binMul (m := 2) a
    mul_one := fun a ↦ by
      change NaryMul.nmul ![a, 1] = a
      rw [← pairConst_two a 1 1, ← NaryMul.binMul_def]
      exact UnitalCommKrasnerMNHyperring.binMul_one (m := 2) a
    mul_comm := (toCommSemigroup R).mul_comm }

private lemma mul_ext {R : Type*} {a b : Mul R}
    (h : ∀ x y, a.mul x y = b.mul x y) : a = b := by
  cases a; cases b; congr 1; funext x y; exact h x y

private lemma semigroup_ext {R : Type*} {a b : Semigroup R}
    (h : a.toMul = b.toMul) : a = b := by
  cases a; cases b; congr 1

private lemma commSemigroup_ext {R : Type*} {a b : CommSemigroup R}
    (h : a.toMul = b.toMul) : a = b := by
  cases a; cases b; congr 1
  exact semigroup_ext h

private lemma nonUnitalKrasnerHyperring_ext {R : Type*} {a b : NonUnitalKrasnerHyperring R}
    (hHadd : a.toHyperAdd = b.toHyperAdd) (hZero : a.toZero = b.toZero)
    (hNeg : a.toNeg = b.toNeg) (hMul : a.toMul = b.toMul) : a = b := by
  cases a; cases b; congr 1
  · exact addCanonicalHypergroup_ext hHadd hZero hNeg
  · exact semigroup_ext hMul

private lemma krasnerHyperring_ext {R : Type*} {a b : KrasnerHyperring R}
    (hHadd : a.toHyperAdd = b.toHyperAdd) (hZero : a.toZero = b.toZero)
    (hNeg : a.toNeg = b.toNeg) (hMul : a.toMul = b.toMul) (hOne : a.toOne = b.toOne) : a = b := by
  have hNpow : a.npow = b.npow := by
    funext k x
    induction k with
    | zero =>
      have h1 : a.one = b.one := congrArg (fun o : One R ↦ o.one) hOne
      exact (a.npow_zero x).trans (h1.trans (b.npow_zero x).symm)
    | succ k ih =>
      have hmul : a.mul (a.npow k x) x = b.mul (b.npow k x) x := by
        calc a.mul (a.npow k x) x
            = a.mul (b.npow k x) x := congrArg (a.mul · x) ih
          _ = b.mul (b.npow k x) x := congrArg (fun m : Mul R ↦ m.mul (b.npow k x) x) hMul
      exact (a.npow_succ k x).trans (hmul.trans (b.npow_succ k x).symm)
  match a, b with
  | { toNonUnitalKrasnerHyperring := nu1, toOne := o1, toNPow := np1, .. },
    { toNonUnitalKrasnerHyperring := nu2, toOne := o2, toNPow := np2, .. } =>
    have hnu : nu1 = nu2 := nonUnitalKrasnerHyperring_ext hHadd hZero hNeg hMul
    have ho : o1 = o2 := hOne
    have hnp : np1 = np2 := by cases np1; cases np2; exact congrArg NPow.mk hNpow
    subst hnu; subst ho; subst hnp; rfl

private lemma commKrasnerHyperring_ext {R : Type*} {a b : CommKrasnerHyperring R}
    (hHadd : a.toHyperAdd = b.toHyperAdd) (hZero : a.toZero = b.toZero)
    (hNeg : a.toNeg = b.toNeg) (hMul : a.toMul = b.toMul) (hOne : a.toOne = b.toOne) : a = b := by
  cases a; cases b; congr 1
  exact krasnerHyperring_ext hHadd hZero hNeg hMul hOne

private lemma naryMul_ext {R : Type*} {n : ℕ} {a b : NaryMul R n}
    (h : ∀ x, a.nmul x = b.nmul x) : a = b := by
  cases a; cases b; congr 1; funext x; exact h x

private lemma narySemigroup_ext {R : Type*} {n : ℕ} {a b : NarySemigroup R n}
    (h : a.toNaryMul = b.toNaryMul) : a = b := by
  cases a; cases b; congr 1

private lemma commNarySemigroup_ext {R : Type*} {n : ℕ} {a b : CommNarySemigroup R n}
    (h : a.toNaryMul = b.toNaryMul) : a = b := by
  cases a; cases b; congr 1
  exact narySemigroup_ext h

/-- Roundtrip equality from `Mul R` to `NaryMul R 2` and back. -/
theorem toMul_binNaryMul (R : Type*) [inst : Mul R] :
    @toMul R (binNaryMul R) = inst :=
  mul_ext fun _ _ ↦ rfl

/-- Roundtrip equality for `NaryMul R 2`: `binNaryMul R (toMul R) = inst`. -/
theorem binNaryMul_toMul (R : Type*) [inst : NaryMul R 2] :
    @binNaryMul R (toMul R) = inst :=
  naryMul_ext fun x ↦ congrArg NaryMul.nmul (vec2_eq x)

/-- Roundtrip equality from `Semigroup R` to `NarySemigroup R 2` and back. -/
theorem toSemigroup_binNarySemigroup (R : Type*) [inst : Semigroup R] :
    @toSemigroup R (binNarySemigroup R) = inst :=
  semigroup_ext rfl

/-- Roundtrip equality for `NarySemigroup R 2`: `binNarySemigroup R (toSemigroup R) = inst`. -/
theorem binNarySemigroup_toSemigroup (R : Type*) [inst : NarySemigroup R 2] :
    @binNarySemigroup R (toSemigroup R) = inst :=
  narySemigroup_ext (binNaryMul_toMul R)

/-- Roundtrip equality from `CommSemigroup R` to `CommNarySemigroup R 2` and back. -/
theorem toCommSemigroup_binCommNarySemigroup (R : Type*) [inst : CommSemigroup R] :
    @toCommSemigroup R (binCommNarySemigroup R) = inst :=
  commSemigroup_ext rfl

/-- Roundtrip equality for `CommNarySemigroup R 2`:
`binCommNarySemigroup R (toCommSemigroup R) = inst`. -/
theorem binCommNarySemigroup_toCommSemigroup (R : Type*) [inst : CommNarySemigroup R 2] :
    @binCommNarySemigroup R (toCommSemigroup R) = inst :=
  commNarySemigroup_ext (binNaryMul_toMul R)

/-- Roundtrip equality from `NonUnitalKrasnerHyperring R` to `KrasnerMNHyperring R 2 2` and
back. -/
theorem toNonUnitalKrasnerHyperring_binKrasnerMNHyperring (R : Type*)
    [inst : NonUnitalKrasnerHyperring R] :
    @toNonUnitalKrasnerHyperring R (binCanonicalNaryHypergroup R) (binNarySemigroup R)
      (binKrasnerMNHyperring R) = inst :=
  nonUnitalKrasnerHyperring_ext rfl rfl rfl rfl

/-- Roundtrip equality from `CommKrasnerHyperring R` to `UnitalCommKrasnerMNHyperring R 2 2`
and back. -/
theorem toCommKrasnerHyperring_binUnitalCommKrasnerMNHyperring (R : Type*)
    [inst : CommKrasnerHyperring R] :
    @toCommKrasnerHyperring R (binCanonicalNaryHypergroup R) (binCommNarySemigroup R)
      inferInstance (binUnitalCommKrasnerMNHyperring R) = inst :=
  commKrasnerHyperring_ext rfl rfl rfl rfl rfl

/-- Heterogeneous roundtrip equality for `KrasnerMNHyperring R 2 2` (since its type indexes
`CanonicalNaryHypergroup R 2` and `NarySemigroup R 2`). -/
theorem binKrasnerMNHyperring_toNonUnitalKrasnerHyperring (R : Type*)
    [CanonicalNaryHypergroup R 2] [NarySemigroup R 2]
    [instK : KrasnerMNHyperring R 2 2] :
    @binKrasnerMNHyperring R (toNonUnitalKrasnerHyperring R) ≍ instK :=
  proof_irrel_heq _ instK

/-- Heterogeneous roundtrip equality for `UnitalCommKrasnerMNHyperring R 2 2`. -/
theorem binUnitalCommKrasnerMNHyperring_toCommKrasnerHyperring (R : Type*)
    [CanonicalNaryHypergroup R 2] [CommNarySemigroup R 2] [One R]
    [instU : UnitalCommKrasnerMNHyperring R 2 2] :
    @binUnitalCommKrasnerMNHyperring R (toCommKrasnerHyperring R) ≍ instU :=
  proof_irrel_heq _ instU

end RingBridge

/-! ### Section 3: Morphism and Equivalence `(2, 2)` Bridges -/

section MorphismBridge

/-- Equivalence between binary `KrasnerHom R₁ R₂` and `(2, 2)` `KrasnerMNHom` under the
`binNaryHyperAdd` / `binNaryMul` specialization. -/
def krasnerHomEquiv (R₁ R₂ : Type*) [HyperAdd R₁] [Zero R₁] [Mul R₁]
    [HyperAdd R₂] [Zero R₂] [Mul R₂] :
    KrasnerHom R₁ R₂ ≃
      @KrasnerMNHom R₁ R₂ 2 2 (binNaryHyperAdd R₁) _ (binNaryMul R₁)
        (binNaryHyperAdd R₂) _ (binNaryMul R₂) :=
  let _ := binNaryHyperAdd R₁
  let _ := binNaryHyperAdd R₂
  let _ := binNaryMul R₁
  let _ := binNaryMul R₂
  { toFun := fun f ↦
      { toFun := f
        map_zero' := f.map_zero'
        image_hadd' := fun x ↦ f.image_hadd' (x 0) (x 1)
        map_nmul' := fun x ↦ f.map_mul' (x 0) (x 1) }
    invFun := fun g ↦
      { toFun := g
        map_zero' := g.map_zero'
        image_hadd' := fun x y ↦ g.image_hadd' ![x, y]
        map_mul' := fun x y ↦ g.map_nmul' ![x, y] }
    left_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl
    right_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl }

/-- Evaluation of `krasnerHomEquiv`. -/
@[simp]
theorem krasnerHomEquiv_apply {R₁ R₂ : Type*} [HyperAdd R₁] [Zero R₁] [Mul R₁]
    [HyperAdd R₂] [Zero R₂] [Mul R₂] (f : KrasnerHom R₁ R₂) (x : R₁) :
    krasnerHomEquiv R₁ R₂ f x = f x := by rfl

/-- Evaluation of `(krasnerHomEquiv R₁ R₂).symm`. -/
@[simp]
theorem krasnerHomEquiv_symm_apply {R₁ R₂ : Type*} [HyperAdd R₁] [Zero R₁] [Mul R₁]
    [HyperAdd R₂] [Zero R₂] [Mul R₂]
    (g : @KrasnerMNHom R₁ R₂ 2 2 (binNaryHyperAdd R₁) _ (binNaryMul R₁)
      (binNaryHyperAdd R₂) _ (binNaryMul R₂)) (x : R₁) :
    (krasnerHomEquiv R₁ R₂).symm g x = g x := by rfl

/-- Equivalence between binary `KrasnerEquiv R₁ R₂` and `(2, 2)` `KrasnerMNEquiv` under the
`binNaryHyperAdd` / `binNaryMul` specialization. -/
def krasnerEquivEquiv (R₁ R₂ : Type*) [HyperAdd R₁] [Zero R₁] [Mul R₁]
    [HyperAdd R₂] [Zero R₂] [Mul R₂] :
    KrasnerEquiv R₁ R₂ ≃
      @KrasnerMNEquiv R₁ R₂ 2 2 (binNaryHyperAdd R₁) _ (binNaryMul R₁)
        (binNaryHyperAdd R₂) _ (binNaryMul R₂) :=
  let _ := binNaryHyperAdd R₁
  let _ := binNaryHyperAdd R₂
  let _ := binNaryMul R₁
  let _ := binNaryMul R₂
  { toFun := fun e ↦
      { toEquiv := e.toEquiv
        map_zero' := e.map_zero'
        image_hadd' := fun x ↦ e.image_hadd' (x 0) (x 1)
        map_nmul' := fun x ↦ e.map_mul' (x 0) (x 1) }
    invFun := fun e ↦
      { toEquiv := e.toEquiv
        map_zero' := e.map_zero'
        image_hadd' := fun x y ↦ e.image_hadd' ![x, y]
        map_mul' := fun x y ↦ e.map_nmul' ![x, y] }
    left_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl
    right_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl }

/-- Evaluation of `krasnerEquivEquiv`. -/
@[simp]
theorem krasnerEquivEquiv_apply {R₁ R₂ : Type*} [HyperAdd R₁] [Zero R₁] [Mul R₁]
    [HyperAdd R₂] [Zero R₂] [Mul R₂] (e : KrasnerEquiv R₁ R₂) (x : R₁) :
    krasnerEquivEquiv R₁ R₂ e x = e x := by rfl

/-- Evaluation of `(krasnerEquivEquiv R₁ R₂).symm`. -/
@[simp]
theorem krasnerEquivEquiv_symm_apply {R₁ R₂ : Type*} [HyperAdd R₁] [Zero R₁] [Mul R₁]
    [HyperAdd R₂] [Zero R₂] [Mul R₂]
    (e : @KrasnerMNEquiv R₁ R₂ 2 2 (binNaryHyperAdd R₁) _ (binNaryMul R₁)
      (binNaryHyperAdd R₂) _ (binNaryMul R₂)) (x : R₁) :
    (krasnerEquivEquiv R₁ R₂).symm e x = e x := by rfl

private lemma image_hadd_of_toHyperAdd {R₁ R₂ : Type*} [NaryHyperAdd R₁ 2] [Zero R₁]
    [NaryHyperAdd R₂ 2] [Zero R₂] {g : R₁ → R₂}
    (hg : ∀ x y : R₁, g '' NaryHyperAdd.binHadd 2 x y = NaryHyperAdd.binHadd 2 (g x) (g y))
    (x : Fin 2 → R₁) : g '' NaryHyperAdd.hadd x = NaryHyperAdd.hadd (g ∘ x) := by
  have h := hg (x 0) (x 1)
  have hgx : pairConst 2 (g (x 0)) (g (x 1)) 0 = g ∘ x := pairConst_two_eq (g ∘ x) 0
  simpa only [NaryHyperAdd.binHadd_def, pairConst_two_eq x 0, hgx] using h

private lemma map_nmul_of_toMul {R₁ R₂ : Type*} [NaryMul R₁ 2] [NaryMul R₂ 2] {g : R₁ → R₂}
    (hg : ∀ x y : R₁, g (NaryMul.nmul ![x, y]) = NaryMul.nmul ![g x, g y]) (x : Fin 2 → R₁) :
    g (NaryMul.nmul x) = NaryMul.nmul (g ∘ x) := by
  have h := hg (x 0) (x 1)
  have hgx : ![g (x 0), g (x 1)] = g ∘ x := vec2_eq (g ∘ x)
  simpa only [vec2_eq x, hgx] using h

/-- Equivalence between `(2, 2)` `KrasnerMNHom R₁ R₂ 2 2` and binary `KrasnerHom R₁ R₂` under the
`toHyperAdd` / `toMul` induced binary structures. -/
def krasnerMNHomEquiv (R₁ R₂ : Type*) [NaryHyperAdd R₁ 2] [Zero R₁] [NaryMul R₁ 2]
    [NaryHyperAdd R₂ 2] [Zero R₂] [NaryMul R₂ 2] :
    KrasnerMNHom R₁ R₂ 2 2 ≃
      @KrasnerHom R₁ R₂ (toHyperAdd R₁) _ (toMul R₁) (toHyperAdd R₂) _ (toMul R₂) :=
  let _ := toHyperAdd R₁
  let _ := toHyperAdd R₂
  let _ := toMul R₁
  let _ := toMul R₂
  { toFun := fun f ↦
      { toFun := f
        map_zero' := f.map_zero'
        image_hadd' := fun x y ↦ f.image_binHadd x y
        map_mul' := fun x y ↦ by
          change f (NaryMul.nmul ![x, y]) = NaryMul.nmul ![f x, f y]
          rw [f.map_nmul, vec2_comp] }
    invFun := fun g ↦
      { toFun := g
        map_zero' := g.map_zero'
        image_hadd' := image_hadd_of_toHyperAdd g.image_hadd'
        map_nmul' := map_nmul_of_toMul g.map_mul' }
    left_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl
    right_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl }

/-- Evaluation of `krasnerMNHomEquiv`. -/
@[simp]
theorem krasnerMNHomEquiv_apply {R₁ R₂ : Type*} [NaryHyperAdd R₁ 2] [Zero R₁]
    [NaryMul R₁ 2] [NaryHyperAdd R₂ 2] [Zero R₂] [NaryMul R₂ 2]
    (f : KrasnerMNHom R₁ R₂ 2 2) (x : R₁) :
    krasnerMNHomEquiv R₁ R₂ f x = f x := by rfl

/-- Evaluation of `(krasnerMNHomEquiv R₁ R₂).symm`. -/
@[simp]
theorem krasnerMNHomEquiv_symm_apply {R₁ R₂ : Type*} [NaryHyperAdd R₁ 2] [Zero R₁]
    [NaryMul R₁ 2] [NaryHyperAdd R₂ 2] [Zero R₂] [NaryMul R₂ 2]
    (g : @KrasnerHom R₁ R₂ (toHyperAdd R₁) _ (toMul R₁) (toHyperAdd R₂) _ (toMul R₂))
    (x : R₁) :
    (krasnerMNHomEquiv R₁ R₂).symm g x = g x := by rfl

/-- Equivalence between `(2, 2)` `KrasnerMNEquiv R₁ R₂ 2 2` and binary `KrasnerEquiv R₁ R₂` under
the `toHyperAdd` / `toMul` induced binary structures. -/
def krasnerMNEquivEquiv (R₁ R₂ : Type*) [NaryHyperAdd R₁ 2] [Zero R₁] [NaryMul R₁ 2]
    [NaryHyperAdd R₂ 2] [Zero R₂] [NaryMul R₂ 2] :
    KrasnerMNEquiv R₁ R₂ 2 2 ≃
      @KrasnerEquiv R₁ R₂ (toHyperAdd R₁) _ (toMul R₁) (toHyperAdd R₂) _ (toMul R₂) :=
  let _ := toHyperAdd R₁
  let _ := toHyperAdd R₂
  let _ := toMul R₁
  let _ := toMul R₂
  { toFun := fun e ↦
      { toEquiv := e.toEquiv
        map_zero' := e.map_zero'
        image_hadd' := fun x y ↦ e.toKrasnerMNHom.image_binHadd x y
        map_mul' := fun x y ↦ by
          change e (NaryMul.nmul ![x, y]) = NaryMul.nmul ![e x, e y]
          rw [e.map_nmul, vec2_comp] }
    invFun := fun e ↦
      { toEquiv := e.toEquiv
        map_zero' := e.map_zero'
        image_hadd' := image_hadd_of_toHyperAdd e.image_hadd'
        map_nmul' := map_nmul_of_toMul e.map_mul' }
    left_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl
    right_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl }

/-- Evaluation of `krasnerMNEquivEquiv`. -/
@[simp]
theorem krasnerMNEquivEquiv_apply {R₁ R₂ : Type*} [NaryHyperAdd R₁ 2] [Zero R₁]
    [NaryMul R₁ 2] [NaryHyperAdd R₂ 2] [Zero R₂] [NaryMul R₂ 2]
    (e : KrasnerMNEquiv R₁ R₂ 2 2) (x : R₁) :
    krasnerMNEquivEquiv R₁ R₂ e x = e x := by rfl

/-- Evaluation of `(krasnerMNEquivEquiv R₁ R₂).symm`. -/
@[simp]
theorem krasnerMNEquivEquiv_symm_apply {R₁ R₂ : Type*} [NaryHyperAdd R₁ 2] [Zero R₁]
    [NaryMul R₁ 2] [NaryHyperAdd R₂ 2] [Zero R₂] [NaryMul R₂ 2]
    (e : @KrasnerEquiv R₁ R₂ (toHyperAdd R₁) _ (toMul R₁) (toHyperAdd R₂) _ (toMul R₂))
    (x : R₁) :
    (krasnerMNEquivEquiv R₁ R₂).symm e x = e x := by rfl

end MorphismBridge

/-! ### Section 4: `DiscreteHyper` and `RingHom.toKrasnerMNHom` `(2, 2)` Compatibility -/

section DiscreteCompatibility

/-- On `DiscreteHyper R`, the induced binary hyperaddition `binHadd 2` agrees with
`HyperAdd.hadd`. -/
theorem discreteHyper_binHadd_eq_hadd {R : Type*} [AddCommMonoid R] (x y : DiscreteHyper R) :
    NaryHyperAdd.binHadd 2 x y = HyperAdd.hadd x y := by
  ext z
  simp only [DiscreteHyper.mem_binHadd_iff, DiscreteHyper.hadd_def, Set.mem_singleton_iff,
    DiscreteHyper.ext_iff]

/-- On `DiscreteHyper R`, the induced binary multiplication `binMul 2` agrees with `x * y`. -/
theorem discreteHyper_binMul_eq_mul {R : Type*} [CommMonoid R] (x y : DiscreteHyper R) :
    NaryMul.binMul 2 x y = x * y := by
  ext
  simp

/-- On `DiscreteHyper R`, `NaryHyperAdd.hadd (m := 2)` agrees with `binNaryHyperAdd`. -/
theorem discreteHyper_hadd_eq_binNaryHyperAdd {R : Type*} [AddCommMonoid R]
    (v : Fin 2 → DiscreteHyper R) :
    NaryHyperAdd.hadd v = @NaryHyperAdd.hadd (DiscreteHyper R) 2
      (binNaryHyperAdd (DiscreteHyper R)) v := by
  ext z
  simp only [DiscreteHyper.mem_nhadd_iff, Fin.sum_univ_two, binNaryHyperAdd_hadd,
    DiscreteHyper.hadd_def, Set.mem_singleton_iff, DiscreteHyper.ext_iff]

/-- On `DiscreteHyper R`, `NaryMul.nmul (n := 2)` agrees with `binNaryMul`. -/
theorem discreteHyper_nmul_eq_binNaryMul {R : Type*} [CommMonoid R]
    (x : Fin 2 → DiscreteHyper R) :
    NaryMul.nmul x = @NaryMul.nmul (DiscreteHyper R) 2 (binNaryMul (DiscreteHyper R)) x := by
  ext
  simp [Fin.prod_univ_two]

/-- On `DiscreteHyper R` for a commutative ring `R`, the `(2, 2)`-induced `CommKrasnerHyperring`
structure agrees with `DiscreteHyper.instCommKrasnerHyperring`. -/
theorem discreteHyper_toCommKrasnerHyperring_eq (R : Type*) [CommRing R] :
    toCommKrasnerHyperring (DiscreteHyper R) = DiscreteHyper.instCommKrasnerHyperring := by
  refine commKrasnerHyperring_ext
    (hyperAdd_ext fun x y ↦ discreteHyper_binHadd_eq_hadd x y) rfl rfl
    (mul_ext fun x y ↦ ?_) rfl
  change NaryMul.nmul ![x, y] = x * y
  ext
  simp [Fin.prod_univ_two]

/-- At `(m, n) = (2, 2)`, `RingHom.toKrasnerMNHom` agrees pointwise with
`RingHom.toKrasnerHom`. -/
theorem ringHom_toKrasnerMNHom_two_two {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (x : DiscreteHyper R) :
    φ.toKrasnerMNHom 2 2 x = φ.toKrasnerHom x := rfl

-- Non-vacuity witness on `DiscreteHyper ℤ`: both binary `CommKrasnerHyperring` and `(2, 2)`
-- `UnitalCommKrasnerMNHyperring` structures exist, their induced binary structure agrees with
-- `DiscreteHyper.instCommKrasnerHyperring`, and their binary operations coincide on nonzero
-- elements.
example :
    ∃ R : Type, Nontrivial R ∧ ∃ (_ : CanonicalNaryHypergroup R 2)
      (_ : CommNarySemigroup R 2) (_ : One R) (_ : UnitalCommKrasnerMNHyperring R 2 2)
      (_ : CommKrasnerHyperring R),
      toCommKrasnerHyperring R = ‹CommKrasnerHyperring R› ∧
      ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧
        NaryHyperAdd.binHadd 2 a b = HyperAdd.hadd a b ∧
        NaryMul.binMul 2 a b = a * b := by
  refine ⟨DiscreteHyper ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, discreteHyper_toCommKrasnerHyperring_eq ℤ, ⟨2⟩, ⟨3⟩, ?_, ?_,
    discreteHyper_binHadd_eq_hadd ⟨2⟩ ⟨3⟩, discreteHyper_binMul_eq_mul ⟨2⟩ ⟨3⟩⟩
  · intro h; exact absurd (congrArg DiscreteHyper.val h) (by decide)
  · intro h; exact absurd (congrArg DiscreteHyper.val h) (by decide)

end DiscreteCompatibility

end PaperLib.Hyperstructure.Nary

end
