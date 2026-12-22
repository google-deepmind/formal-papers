/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.BinaryArith.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.BinaryArithmeticExt
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Truncated Signed Division, List Builders, and Range Reductions

This module extends `PaperLib.Computability.Complexity.BinaryArith.PolyTime` with polynomial-time
(`Computability.ComputableInPolyTime`) combinators for signed binary integers under
`Computability.encodeBinaryInt` and framed signed integer lists under
`Computability.encodeBinaryIntList`:

1. **Mixed signed-natural truncated Euclidean division**: polynomial-time computability of
   `(z, n) ↦ Int.tdiv z (n : ℤ)` from `encodeProdList encodeBinaryInt encodeBinaryNat` to
   `encodeBinaryInt`.
2. **Uniform range list builders and range reductions**: polynomial-time computability of
   `x ↦ (List.range (bound x)).map (fun i ↦ elem (x, i))` into `encodeBinaryIntList`, as well
   as finite sums `∑ i ∈ Finset.range (bound x), elem (x, i)` and finite products
   `∏ i ∈ Finset.range (bound x), elem (x, i)` into `encodeBinaryInt`.

## Main results

* `Computability.computableInPolyTime_tdiv_binaryInt_nat`: polynomial-time mixed signed-natural
  truncated Euclidean division `(z, n) ↦ Int.tdiv z (n : ℤ)`.
* `Computability.ComputableInPolyTime.build_binaryIntList`: uniform polynomial-time range list
  builder into `encodeBinaryIntList`.
* `Computability.ComputableInPolyTime.sum_range_binaryInt`: uniform polynomial-time finite sum
  over `Finset.range (bound x)`.
* `Computability.ComputableInPolyTime.prod_range_binaryInt`: uniform polynomial-time finite product
  over `Finset.range (bound x)`.

## References

* D. E. Knuth, *The Art of Computer Programming, Volume 2: Seminumerical Algorithms*,
  Addison-Wesley (1981).
* T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*,
  MIT Press (2009), ISBN 978-0-262-03384-8, Zbl 1187.68679.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press (2009), ISBN 978-0-521-42426-4, Zbl 1193.68112.
* Riley Brown, Istvan Miklos, *Fixed-Parameter Tractability of $t$-Uniform Hypergraphicality*,
  arXiv:2606.08523 (2026) (source licensed under CC BY 4.0).

## Tags

complexity theory, polynomial time, binary integer arithmetic, truncated division, range reduction
-/

public section

namespace Computability

/-! ### Private combinators and sign-magnitude packing -/

section Helpers

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma pcons {f : α → Bool} {g : α → List Bool}
    (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_cons

private lemma reencode_target {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private def packBinaryInt (sgn : Bool) (n : ℕ) : List Bool :=
  (sgn && !decide (n = 0)) :: encodeBinaryNat n

private lemma packBinaryInt_eq_encodeBinaryInt (sgn : Bool) (n : ℕ) :
    encodeBinaryInt (if sgn then -(n : ℤ) else (n : ℤ)) = packBinaryInt sgn n := by
  cases sgn
  · simp [packBinaryInt]
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [packBinaryInt]
    · rw [packBinaryInt, decide_eq_false hn]
      simp only [↓reduceIte, Bool.not_false, Bool.and_true]
      rw [encodeBinaryInt_def, Int.natAbs_neg, Int.natAbs_natCast,
        decide_eq_true (by omega : -(n : ℤ) < 0)]

end Helpers

/-! ### Truncated division and uniform range reductions -/

/-- Mixed signed-integer by binary-natural truncated Euclidean division
`(z, n) ↦ Int.tdiv z (n : ℤ)` (with `Int.tdiv z 0 = 0`) is computable in polynomial time from
`encodeProdList encodeBinaryInt encodeBinaryNat` to `encodeBinaryInt`. -/
theorem computableInPolyTime_tdiv_binaryInt_nat :
    ComputableInPolyTime (encodeProdList encodeBinaryInt encodeBinaryNat) encodeBinaryInt
      (fun p ↦ Int.tdiv p.1 (p.2 : ℤ)) := by
  let enc := encodeProdList encodeBinaryInt encodeBinaryNat
  have hs : ComputableInPolyTime enc encodeBool (fun p : ℤ × ℕ ↦ decide (p.1 < 0)) :=
    pfst.comp computableInPolyTime_int_isNeg
  have hm : ComputableInPolyTime enc encodeBinaryNat (fun p : ℤ × ℕ ↦ p.1.natAbs / p.2) :=
    ((pfst.comp computableInPolyTime_int_natAbs).prodMk psnd).comp
      computableInPolyTime_natDiv_binary
  have hmEnc : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : ℤ × ℕ ↦ encodeBinaryNat (p.1.natAbs / p.2)) :=
    hm.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hzero : ComputableInPolyTime enc encodeBool
      (fun p : ℤ × ℕ ↦ decide (p.1.natAbs / p.2 = 0)) :=
    (hm.prodMk (pconst 0)).comp computableInPolyTime_binaryNat_eq
  have hf : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : ℤ × ℕ ↦ packBinaryInt (decide (p.1 < 0)) (p.1.natAbs / p.2)) :=
    pcons (hs.and hzero.not) hmEnc
  refine reencode_target hf fun ⟨z, n⟩ ↦ ?_
  rw [← packBinaryInt_eq_encodeBinaryInt]
  congr 1
  cases z <;> simp [Int.tdiv]

/-- Building `(List.range (bound x)).map (fun i ↦ elem (x, i))` under `encodeBinaryIntList` from
a polynomial-time unary bound and polynomial-time signed-integer element map. -/
theorem ComputableInPolyTime.build_binaryIntList {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {elem : α × ℕ → ℤ}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (helem : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryInt elem) :
    ComputableInPolyTime ea encodeBinaryIntList
      (fun x ↦ (List.range (bound x)).map (fun i ↦ elem (x, i))) := by
  have helemBits : ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
      (fun q ↦ encodeBinaryInt (elem q)) :=
    helem.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  refine reencode_target (computableInPolyTime_framedBoolLists_build hbound helemBits) fun x ↦ ?_
  rw [encodeBinaryIntList_def, List.map_map]
  rfl

/-- Uniform finite sum `x ↦ ∑ i ∈ Finset.range (bound x), elem (x, i)` is computable in
polynomial time under `encodeBinaryInt`. -/
theorem ComputableInPolyTime.sum_range_binaryInt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {elem : α × ℕ → ℤ}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (helem : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryInt elem) :
    ComputableInPolyTime ea encodeBinaryInt
      (fun x ↦ ∑ i ∈ Finset.range (bound x), elem (x, i)) := by
  refine ((hbound.build_binaryIntList helem).comp computableInPolyTime_binaryIntList_sum).of_eq
    fun x ↦ ?_
  dsimp only [Function.comp_apply]
  induction bound x with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

/-- Uniform finite product `x ↦ ∏ i ∈ Finset.range (bound x), elem (x, i)` is computable in
polynomial time under `encodeBinaryInt`. -/
theorem ComputableInPolyTime.prod_range_binaryInt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {elem : α × ℕ → ℤ}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (helem : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryInt elem) :
    ComputableInPolyTime ea encodeBinaryInt
      (fun x ↦ ∏ i ∈ Finset.range (bound x), elem (x, i)) := by
  refine ((hbound.build_binaryIntList helem).comp computableInPolyTime_binaryIntList_prod).of_eq
    fun x ↦ ?_
  dsimp only [Function.comp_apply]
  induction bound x with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, Finset.prod_range_succ, ih]

end Computability
