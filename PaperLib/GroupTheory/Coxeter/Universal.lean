module

public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.Coxeter.Inversion

import TauCeti.GroupTheory.Coxeter.Length
import TauCeti.GroupTheory.Coxeter.StrongExchange

/-!
# Universal Coxeter Systems

Let `B` be an arbitrary index type and `M : CoxeterMatrix B` a Coxeter matrix. We say `M` is
*universal* (`CoxeterMatrix.IsUniversal`) if `M i j = 0` (representing `∞` in the standard
Coxeter convention) for all distinct `i, j : B`, so no off-diagonal braid relations are imposed
between distinct simple reflections. The canonical universal Coxeter matrix on `B` is
`CoxeterMatrix.universal B`.

For any Coxeter system `cs : CoxeterSystem M W` of universal type `hM : M.IsUniversal` (with no
finiteness or decidable-equality assumption on `B`), this module establishes:

1. **Free-product structure**: `cs.universalCoprodIEquiv hM` is the canonical group isomorphism
   `W ≃* Monoid.CoprodI (fun _ : B ↦ Multiplicative (ZMod 2))` identifying each simple reflection
   `cs.simple i` with the generator of order `2` in the `i`-th free factor.
2. **Stutter-free normal form and word reduction**: via the involutive permutation action of `W`
   on stutter-free words `{ω : List B // ω.IsChain (· ≠ ·)}`, two stutter-free words spell the same
   element of `W` if and only if they are equal (`CoxeterSystem.eq_of_isChain_ne_of_wordProd_eq`),
   a word is reduced if and only if it is stutter-free (`CoxeterSystem.isReduced_iff_isChain_ne`),
   and every `w : W` admits a unique reduced word `cs.universalWord hM w`
   (`CoxeterSystem.existsUnique_isReduced_wordProd_eq`). When `[DecidableEq B]` is available, the
   computable adjacent-cancellation function `List.coxeterReduce` preserves `cs.wordProd` in every
   Coxeter system (`CoxeterSystem.wordProd_coxeterReduce`) and computes `cs.universalWord hM` in
   every universal Coxeter system (`CoxeterSystem.universalWord_wordProd_eq_coxeterReduce`).
3. **Non-triviality of contiguous subwords**: no nonempty contiguous subword (`<:+:`) of a
   stutter-free (or reduced) word spells `1 : W`
   (`CoxeterSystem.wordProd_ne_one_of_isChain_ne_of_infix`).
4. **Reflections and involutions**: an element `w : W` is a reflection (`cs.IsReflection w`) if and
   only if `w * w = 1 ∧ w ≠ 1` (`CoxeterSystem.isReflection_iff_mul_self_eq_one_and_ne_one`), and a
   reduced word `ω` spells a reflection if and only if `Odd ω.length ∧ ω.reverse = ω`
   (`CoxeterSystem.isReflection_wordProd_iff_odd_and_reverse`).
5. **Non-vacuity and hypothesis-sharpness witnesses**: concrete verification on rank-three
   `CoxeterMatrix.universal (Fin 3)` together with sharpness on `CoxeterMatrix.I 0` (`I₂(2)`).

## Main declarations

* `CoxeterMatrix.IsUniversal`, `CoxeterMatrix.universal`: universal Coxeter matrices (`M i j = 0`
  for `i ≠ j`) and the canonical universal Coxeter matrix on any type `B`.
* `CoxeterSystem.universalCoprodIEquiv`: canonical group isomorphism
  `W ≃* Monoid.CoprodI (fun _ : B ↦ Multiplicative (ZMod 2))` for `M.IsUniversal`.
* `List.coxeterReduce`: computable adjacent equal-letter cancellation on `List B`.
* `CoxeterSystem.wordProd_coxeterReduce`: adjacent cancellation preserves `cs.wordProd` in an
  arbitrary Coxeter system.
* `CoxeterSystem.eq_of_isChain_ne_of_wordProd_eq`, `CoxeterSystem.isReduced_iff_isChain_ne`,
  `CoxeterSystem.eq_of_isReduced_of_wordProd_eq`,
  `CoxeterSystem.existsUnique_isReduced_wordProd_eq`: stutter-free reduced-word uniqueness and
  characterization in universal Coxeter systems.
* `CoxeterSystem.universalWord`: canonical reduced word of `w : W` in a universal Coxeter system.
* `CoxeterSystem.wordProd_ne_one_of_isChain_ne_of_infix`,
  `CoxeterSystem.wordProd_ne_one_of_isReduced_of_infix`: nonempty contiguous subwords of reduced
  words never spell `1`.
* `CoxeterSystem.isReflection_iff_mul_self_eq_one_and_ne_one`,
  `CoxeterSystem.isReflection_iff_orderOf_eq_two`,
  `CoxeterSystem.isReflection_wordProd_iff_odd_and_reverse`: involution and odd-palindrome
  characterizations of reflections in universal Coxeter systems.
* `CoxeterSystem.universal_fin_three_witness`,
  `CoxeterSystem.universal_hypothesis_sharpness_witness`: concrete non-vacuity and sharpness
  witnesses.

## References

* Junjie Liao, *Palindromic Length in Free Groups: Reflections, Noncrossing Matchings, and
  Catalan Forms*, arXiv:2609.17027 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### Universal Coxeter matrices -/

namespace CoxeterMatrix

/-- A Coxeter matrix `M` on `B` is *universal* if `M i j = 0` (encoding `m_{i,j} = ∞`) for every
pair of distinct indices `i ≠ j`. -/
def IsUniversal {B : Type*} (M : CoxeterMatrix B) : Prop :=
  ∀ i j : B, i ≠ j → M i j = 0

/-- Definitional unfolding of `CoxeterMatrix.IsUniversal`. -/
theorem isUniversal_def {B : Type*} (M : CoxeterMatrix B) :
    M.IsUniversal = ∀ i j : B, i ≠ j → M i j = 0 := by rfl

/-- Characterization of `CoxeterMatrix.IsUniversal` by vanishing of off-diagonal entries. -/
@[grind =]
theorem isUniversal_iff {B : Type*} {M : CoxeterMatrix B} :
    M.IsUniversal ↔ ∀ i j : B, i ≠ j → M i j = 0 := Iff.rfl

/-- Reindexing a universal Coxeter matrix along a bijection preserves universality. -/
theorem IsUniversal.reindex {B B' : Type*} {M : CoxeterMatrix B} (hM : M.IsUniversal)
    (e : B ≃ B') : (M.reindex e).IsUniversal :=
  fun i j hij ↦ hM (e.symm i) (e.symm j) (e.symm.injective.ne hij)

/-- Reindexing preserves and reflects `CoxeterMatrix.IsUniversal`. -/
theorem isUniversal_reindex_iff {B B' : Type*} (M : CoxeterMatrix B) (e : B ≃ B') :
    (M.reindex e).IsUniversal ↔ M.IsUniversal :=
  ⟨fun h i j hij ↦ by simpa [reindex_apply] using h (e i) (e j) (e.injective.ne hij),
    fun h ↦ h.reindex e⟩

/-- The canonical universal Coxeter matrix on an arbitrary type `B`, with `1` on the diagonal and
`0` off the diagonal. -/
noncomputable def universal (B : Type*) : CoxeterMatrix B where
  M := Matrix.of fun i j ↦ @ite _ (i = j) (Classical.propDecidable _) 1 0
  isSymm := Matrix.IsSymm.ext fun i j ↦ by
    simp only [Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
  diagonal i := by simp [Matrix.of_apply]
  off_diagonal i j hij := by simp [Matrix.of_apply, hij]

/-- Definitional unfolding of the underlying matrix of `CoxeterMatrix.universal`. -/
theorem universal_def (B : Type*) :
    (CoxeterMatrix.universal B).M =
      Matrix.of fun i j ↦ @ite _ (i = j) (Classical.propDecidable _) 1 0 := by rfl

/-- Diagonal entries of `CoxeterMatrix.universal B` equal `1` (also simplified directly via
`CoxeterMatrix.diagonal`). -/
theorem universal_apply_self {B : Type*} (i : B) :
    CoxeterMatrix.universal B i i = 1 :=
  (CoxeterMatrix.universal B).diagonal i

/-- Off-diagonal entries of `CoxeterMatrix.universal B` equal `0`. -/
theorem universal_apply_of_ne {B : Type*} {i j : B} (h : i ≠ j) :
    CoxeterMatrix.universal B i j = 0 := by
  change (@ite _ (i = j) (Classical.propDecidable _) 1 0) = 0
  exact ite_eq_right h

/-- Explicit entry formula for `CoxeterMatrix.universal B` when `B` has decidable equality. -/
@[simp, grind =]
theorem universal_apply {B : Type*} [DecidableEq B] (i j : B) :
    CoxeterMatrix.universal B i j = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [universal_apply_of_ne hij, ite_eq_right hij]

/-- The canonical universal Coxeter matrix `CoxeterMatrix.universal B` is universal. -/
@[simp]
theorem isUniversal_universal (B : Type*) : (CoxeterMatrix.universal B).IsUniversal :=
  fun _ _ hij ↦ universal_apply_of_ne hij

/-- Every universal Coxeter matrix on `B` coincides with `CoxeterMatrix.universal B`. -/
theorem IsUniversal.eq_universal {B : Type*} {M : CoxeterMatrix B} (hM : M.IsUniversal) :
    M = CoxeterMatrix.universal B := by
  ext i j
  by_cases hij : i = j
  · subst hij
    exact (M.diagonal i).trans (universal_apply_self i).symm
  · exact (hM i j hij).trans (universal_apply_of_ne hij).symm

/-- A Coxeter matrix on `B` is universal if and only if it equals `CoxeterMatrix.universal B`. -/
theorem isUniversal_iff_eq_universal {B : Type*} {M : CoxeterMatrix B} :
    M.IsUniversal ↔ M = CoxeterMatrix.universal B :=
  ⟨IsUniversal.eq_universal, fun h ↦ h ▸ isUniversal_universal B⟩

/-- The family sending each `i : B` to the generator of order `2` in the `i`-th free factor of
`Monoid.CoprodI (fun _ : B ↦ Multiplicative (ZMod 2))` satisfies the Coxeter relations of any
universal Coxeter matrix `M`. -/
theorem IsUniversal.isLiftable_coprodI {B : Type*} {M : CoxeterMatrix B}
    (hM : M.IsUniversal) :
    M.IsLiftable (fun i : B ↦
      Monoid.CoprodI.of (M := fun _ : B ↦ Multiplicative (ZMod 2)) (i := i)
        (Multiplicative.ofAdd (1 : ZMod 2))) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal, pow_one, ← map_mul, ← ofAdd_add]
    have h11 : (1 + 1 : ZMod 2) = 0 := rfl
    rw [h11, ofAdd_zero, map_one]
  · rw [hM i j hij, pow_zero]

end CoxeterMatrix

/-! ### Computable adjacent-pair word reduction -/

namespace List

section CoxeterReduce

variable {B : Type*} [DecidableEq B]

/-- Computable word reduction on `List B` that cancels adjacent equal letters `(a, a) ↦ []`
from right to left, producing a stutter-free list (`IsChain (· ≠ ·)`). -/
@[expose]
def coxeterReduce : List B → List B
  | [] => []
  | a :: l =>
    match coxeterReduce l with
    | [] => [a]
    | b :: tl => if a = b then tl else a :: b :: tl

private def coxeterStep (a : B) : List B → List B
  | [] => [a]
  | b :: tl => if a = b then tl else a :: b :: tl

private lemma coxeterReduce_cons_eq_step (a : B) (ω : List B) :
    (a :: ω).coxeterReduce = coxeterStep a ω.coxeterReduce := rfl

private lemma isChain_ne_coxeterStep (a : B) {ω : List B} (hω : ω.IsChain (· ≠ ·)) :
    (coxeterStep a ω).IsChain (· ≠ ·) := by
  cases ω with
  | nil => exact isChain_singleton a
  | cons b tl =>
    simp only [coxeterStep]
    split_ifs with hab
    · exact hω.tail
    · exact isChain_cons_cons.mpr ⟨hab, hω⟩

private lemma coxeterStep_coxeterStep (a : B) {ω : List B} (hω : ω.IsChain (· ≠ ·)) :
    coxeterStep a (coxeterStep a ω) = ω := by
  cases ω with
  | nil => simp [coxeterStep]
  | cons b tl =>
    simp only [coxeterStep]
    split_ifs with hab
    · subst hab
      cases tl with
      | nil => rfl
      | cons c ρ =>
        have hac : a ≠ c := (isChain_cons_cons.mp hω).1
        simp [hac]
    · simp

/-- Reducing the empty word yields the empty word. -/
@[simp, grind =]
theorem coxeterReduce_nil : ([] : List B).coxeterReduce = [] := by rfl

/-- Reducing a singleton word `[a]` yields `[a]`. -/
@[simp, grind =]
theorem coxeterReduce_singleton (a : B) : [a].coxeterReduce = [a] := by rfl

/-- One-step unfolding of `List.coxeterReduce` on `a :: ω`. -/
theorem coxeterReduce_cons (a : B) (ω : List B) :
    (a :: ω).coxeterReduce =
      match ω.coxeterReduce with
      | [] => [a]
      | b :: tl => if a = b then tl else a :: b :: tl := by rfl

/-- The reduced form `ω.coxeterReduce` of any list `ω` is stutter-free (`IsChain (· ≠ ·)`). -/
@[simp]
theorem isChain_ne_coxeterReduce (ω : List B) : ω.coxeterReduce.IsChain (· ≠ ·) := by
  induction ω with
  | nil => exact isChain_nil
  | cons a l ih => exact isChain_ne_coxeterStep a ih

/-- Leading equal adjacent letters `(a :: a :: ω)` cancel under `List.coxeterReduce`. -/
@[simp, grind =]
theorem coxeterReduce_cons_cons_self (a : B) (ω : List B) :
    (a :: a :: ω).coxeterReduce = ω.coxeterReduce :=
  coxeterStep_coxeterStep a (isChain_ne_coxeterReduce ω)

/-- Any stutter-free list is fixed by `List.coxeterReduce`. -/
theorem coxeterReduce_eq_self_of_isChain_ne {ω : List B} (hω : ω.IsChain (· ≠ ·)) :
    ω.coxeterReduce = ω := by
  induction ω with
  | nil => rfl
  | cons a l ih =>
    rw [coxeterReduce_cons_eq_step, ih hω.tail]
    cases l with
    | nil => rfl
    | cons b tl =>
      have hab : a ≠ b := (isChain_cons_cons.mp hω).1
      simp [coxeterStep, hab]

/-- `List.coxeterReduce` is idempotent. -/
@[simp, grind =]
theorem coxeterReduce_idem (ω : List B) : ω.coxeterReduce.coxeterReduce = ω.coxeterReduce :=
  coxeterReduce_eq_self_of_isChain_ne (isChain_ne_coxeterReduce ω)

/-- A word is fixed by `List.coxeterReduce` if and only if it is stutter-free. -/
theorem coxeterReduce_eq_self_iff {ω : List B} :
    ω.coxeterReduce = ω ↔ ω.IsChain (· ≠ ·) :=
  ⟨fun h ↦ h ▸ isChain_ne_coxeterReduce ω, coxeterReduce_eq_self_of_isChain_ne⟩

/-- Adjacent cancellation never increases word length. -/
theorem length_coxeterReduce_le (ω : List B) : ω.coxeterReduce.length ≤ ω.length := by
  induction ω with
  | nil => simp
  | cons a l ih =>
    rw [coxeterReduce_cons]
    cases hr : l.coxeterReduce with
    | nil => simp
    | cons b tl =>
      rw [hr, length_cons] at ih
      dsimp only
      split_ifs <;> simp <;> omega

/-- Adjacent cancellation preserves word length modulo `2`. -/
@[simp, grind =]
theorem length_coxeterReduce_mod_two (ω : List B) : ω.coxeterReduce.length % 2 = ω.length % 2 := by
  induction ω with
  | nil => rfl
  | cons a l ih =>
    rw [coxeterReduce_cons]
    cases hr : l.coxeterReduce with
    | nil =>
      rw [hr] at ih
      simp only [length_cons, length_nil] at ih ⊢
      omega
    | cons b tl =>
      rw [hr, length_cons] at ih
      dsimp only
      split_ifs <;> simp only [length_cons] <;> omega

/-- Pre-reducing the right factor of a concatenation does not change `List.coxeterReduce`. -/
theorem coxeterReduce_append_coxeterReduce_right (ω₁ ω₂ : List B) :
    (ω₁ ++ ω₂.coxeterReduce).coxeterReduce = (ω₁ ++ ω₂).coxeterReduce := by
  induction ω₁ with
  | nil => exact coxeterReduce_idem ω₂
  | cons a l ih =>
    simp only [cons_append, coxeterReduce_cons_eq_step]
    exact congrArg (coxeterStep a) ih

/-- Pre-reducing the left factor of a concatenation does not change `List.coxeterReduce`. -/
theorem coxeterReduce_append_coxeterReduce_left (ω₁ ω₂ : List B) :
    (ω₁.coxeterReduce ++ ω₂).coxeterReduce = (ω₁ ++ ω₂).coxeterReduce := by
  induction ω₁ with
  | nil => rfl
  | cons a l ih =>
    rw [coxeterReduce_cons]
    cases hr : l.coxeterReduce with
    | nil =>
      rw [hr, nil_append] at ih
      rw [singleton_append, coxeterReduce_cons_eq_step, ih]
      rfl
    | cons b tl =>
      rw [hr, cons_append, coxeterReduce_cons_eq_step] at ih
      dsimp only
      split_ifs with hab
      · subst hab
        rw [cons_append, coxeterReduce_cons_eq_step, ← ih,
          coxeterStep_coxeterStep a (isChain_ne_coxeterReduce (tl ++ ω₂))]
      · simp only [cons_append, coxeterReduce_cons_eq_step]
        exact congrArg (coxeterStep a) ih

/-- Reducing both factors before concatenating and reducing again agrees with reducing the
concatenation directly. -/
@[simp, grind =]
theorem coxeterReduce_append_coxeterReduce (ω₁ ω₂ : List B) :
    (ω₁.coxeterReduce ++ ω₂.coxeterReduce).coxeterReduce = (ω₁ ++ ω₂).coxeterReduce := by
  rw [coxeterReduce_append_coxeterReduce_left, coxeterReduce_append_coxeterReduce_right]

/-- `List.coxeterReduce` commutes with `List.reverse`. -/
@[simp, grind =]
theorem coxeterReduce_reverse (ω : List B) :
    ω.reverse.coxeterReduce = ω.coxeterReduce.reverse := by
  induction ω with
  | nil => rfl
  | cons a l ih =>
    rw [reverse_cons, ← coxeterReduce_append_coxeterReduce_left l.reverse [a], ih,
      coxeterReduce_cons_eq_step]
    have hchain : l.coxeterReduce.IsChain (· ≠ ·) := isChain_ne_coxeterReduce l
    cases hr : l.coxeterReduce with
    | nil => rfl
    | cons b tl =>
      rw [hr] at hchain
      simp only [coxeterStep, reverse_cons, append_assoc, singleton_append]
      split_ifs with hab
      · subst hab
        have htl : tl.reverse.IsChain (· ≠ ·) :=
          isChain_reverse.mpr (hchain.tail.imp fun _ _ hne ↦ hne.symm)
        have hpair : ([a, a] : List B).coxeterReduce = [] := coxeterReduce_cons_cons_self a []
        rw [← coxeterReduce_append_coxeterReduce_right tl.reverse [a, a], hpair, append_nil,
          coxeterReduce_eq_self_of_isChain_ne htl]
      · have hrev : (tl.reverse ++ [b, a]).IsChain (· ≠ ·) := by
          have hcons : (a :: b :: tl).IsChain (· ≠ ·) := isChain_cons_cons.mpr ⟨hab, hchain⟩
          have hrev' : (a :: b :: tl).reverse.IsChain (· ≠ ·) :=
            isChain_reverse.mpr (hcons.imp fun _ _ hne ↦ hne.symm)
          simpa [reverse_cons, append_assoc] using hrev'
        exact (coxeterReduce_eq_self_of_isChain_ne hrev).trans
          (by simp [reverse_cons, append_assoc])

end CoxeterReduce

end List

/-! ### Free-product decomposition, normal form, and reflections in universal Coxeter systems -/

namespace CoxeterSystem

section ArbitraryCoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- In any Coxeter system, cancelling adjacent equal letters via `List.coxeterReduce` preserves
the group element spelled by a word. -/
@[simp, grind =]
theorem wordProd_coxeterReduce [DecidableEq B] (ω : List B) :
    cs.wordProd ω.coxeterReduce = cs.wordProd ω := by
  induction ω with
  | nil => rfl
  | cons a l ih =>
    rw [List.coxeterReduce_cons, cs.wordProd_cons, ← ih]
    cases l.coxeterReduce with
    | nil => simp
    | cons b tl =>
      dsimp only
      split_ifs with hab
      · subst hab
        rw [cs.wordProd_cons, cs.simple_mul_simple_cancel_left]
      · simp [cs.wordProd_cons]

end ArbitraryCoxeterSystem

/-! #### Free-product isomorphism `W ≃* *_{i : B} C₂` -/

section FreeProduct

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma zmod_two_cases {P : ZMod 2 → Prop} (h0 : P 0) (h1 : P 1) (a : ZMod 2) : P a := by
  match a with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

/-- Monoid homomorphism `Multiplicative (ZMod 2) →* W` sending the generator to `cs.simple i`. -/
private def simpleZModTwoHom (i : B) : Multiplicative (ZMod 2) →* W where
  toFun x := cs.simple i ^ x.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    refine zmod_two_cases (P := fun a ↦
      ∀ b : ZMod 2, cs.simple i ^ (a + b).val = cs.simple i ^ a.val * cs.simple i ^ b.val)
      (fun b ↦ ?_) (fun b ↦ ?_) x.toAdd y.toAdd
    · simp
    · refine zmod_two_cases (P := fun b ↦
          cs.simple i ^ ((1 : ZMod 2) + b).val =
            cs.simple i ^ (1 : ZMod 2).val * cs.simple i ^ b.val) ?_ ?_ b
      · simp
      · have h11 : ((1 : ZMod 2) + 1) = 0 := rfl
        rw [h11, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, cs.simple_mul_simple_self]

/-- In a universal Coxeter system `cs : CoxeterSystem M W` (`hM : M.IsUniversal`), `W` is
canonically isomorphic to the indexed group free product
`Monoid.CoprodI (fun _ : B ↦ Multiplicative (ZMod 2))` of two-element cyclic groups, sending
each simple reflection `cs.simple i` to the generator of the `i`-th factor. -/
def universalCoprodIEquiv (hM : M.IsUniversal) :
    W ≃* Monoid.CoprodI (fun _ : B ↦ Multiplicative (ZMod 2)) :=
  MonoidHom.toMulEquiv
    (cs.lift ⟨fun i ↦ Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1),
      hM.isLiftable_coprodI⟩)
    (Monoid.CoprodI.lift (simpleZModTwoHom cs))
    (cs.ext_simple fun i ↦ by
      simp [simpleZModTwoHom, ZMod.val_one])
    (Monoid.CoprodI.ext_hom _ _ fun i ↦ MonoidHom.ext fun x ↦ by
      simp only [MonoidHom.comp_apply, Monoid.CoprodI.lift_of, MonoidHom.id_apply,
        simpleZModTwoHom, MonoidHom.coe_mk, OneHom.coe_mk]
      have hx : x = Multiplicative.ofAdd x.toAdd := rfl
      rw [hx]
      refine zmod_two_cases (P := fun a : ZMod 2 ↦
        cs.lift ⟨fun i ↦ Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1),
          hM.isLiftable_coprodI⟩ (cs.simple i ^ a.val) =
          Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd a)) ?_ ?_ x.toAdd
      · rw [ZMod.val_zero, pow_zero, map_one, ofAdd_zero, map_one]
      · rw [ZMod.val_one, pow_one, cs.lift_apply_simple])

/-- Underlying forward homomorphism of `CoxeterSystem.universalCoprodIEquiv`. -/
theorem universalCoprodIEquiv_def (hM : M.IsUniversal) :
    (cs.universalCoprodIEquiv hM).toMonoidHom =
      cs.lift ⟨fun i ↦ Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1),
        hM.isLiftable_coprodI⟩ := by rfl

/-- `cs.universalCoprodIEquiv hM` sends `cs.simple i` to the `i`-th generator of order `2`. -/
@[simp, grind =]
theorem universalCoprodIEquiv_simple (hM : M.IsUniversal) (i : B) :
    cs.universalCoprodIEquiv hM (cs.simple i) =
      Monoid.CoprodI.of (M := fun _ : B ↦ Multiplicative (ZMod 2)) (i := i)
        (Multiplicative.ofAdd (1 : ZMod 2)) :=
  cs.lift_apply_simple _ i

/-- `(cs.universalCoprodIEquiv hM).symm` evaluates on the `i`-th free factor by sending `1` to `1`
and the nontrivial element to `cs.simple i`. -/
@[simp, grind =]
theorem universalCoprodIEquiv_symm_of (hM : M.IsUniversal) (i : B)
    (x : Multiplicative (ZMod 2)) :
    (cs.universalCoprodIEquiv hM).symm
        (Monoid.CoprodI.of (M := fun _ : B ↦ Multiplicative (ZMod 2)) (i := i) x) =
      if x = 1 then 1 else cs.simple i := by
  change cs.simple i ^ x.toAdd.val = if x = 1 then 1 else cs.simple i
  have hx : x = Multiplicative.ofAdd x.toAdd := rfl
  rw [hx]
  refine zmod_two_cases (P := fun a : ZMod 2 ↦
    cs.simple i ^ a.val = if Multiplicative.ofAdd a = 1 then 1 else cs.simple i) ?_ ?_ x.toAdd
  · simp
  · simp [ZMod.val_one]

/-- `(cs.universalCoprodIEquiv hM).symm` sends the generator `Multiplicative.ofAdd 1` of the `i`-th
factor back to `cs.simple i`. -/
theorem universalCoprodIEquiv_symm_of_ofAdd_one (hM : M.IsUniversal) (i : B) :
    (cs.universalCoprodIEquiv hM).symm
        (Monoid.CoprodI.of (M := fun _ : B ↦ Multiplicative (ZMod 2)) (i := i)
          (Multiplicative.ofAdd (1 : ZMod 2))) =
      cs.simple i := by
  simp

end FreeProduct

/-! #### Involutive action on stutter-free words and reduced-word uniqueness -/

section NormalForm

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Involutive step on `{ω : List B // ω.IsChain (· ≠ ·)}` cancelling a leading `i` and prepending
`i` otherwise, constructed classically without any `[DecidableEq B]` assumption. -/
private noncomputable def universalChainStep (i : B)
    (x : {ω : List B // ω.IsChain (· ≠ ·)}) : {ω : List B // ω.IsChain (· ≠ ·)} := by
  classical
  exact match x with
  | ⟨[], _⟩ => ⟨[i], List.isChain_singleton i⟩
  | ⟨j :: τ, h⟩ =>
    if hij : i = j then ⟨τ, h.tail⟩
    else ⟨i :: j :: τ, List.isChain_cons_cons.mpr ⟨hij, h⟩⟩

private lemma universalChainStep_involutive (i : B) :
    Function.Involutive (universalChainStep i) := by
  rintro ⟨ω, hω⟩
  classical
  cases ω with
  | nil =>
    simp [universalChainStep]
  | cons j τ =>
    by_cases hij : i = j
    · subst hij
      have h1 : universalChainStep i ⟨i :: τ, hω⟩ = ⟨τ, hω.tail⟩ := by
        simp [universalChainStep]
      rw [h1]
      cases τ with
      | nil => simp [universalChainStep]
      | cons k ρ =>
        have hik : i ≠ k := (List.isChain_cons_cons.mp hω).1
        simp [universalChainStep, hik]
    · have h1 : universalChainStep i ⟨j :: τ, hω⟩ =
          ⟨i :: j :: τ, List.isChain_cons_cons.mpr ⟨hij, hω⟩⟩ := by
        simp [universalChainStep, hij]
      rw [h1]
      simp [universalChainStep]

private noncomputable def universalChainPerm (i : B) :
    Equiv.Perm {ω : List B // ω.IsChain (· ≠ ·)} :=
  (universalChainStep_involutive i).toPerm _

private lemma isLiftable_universalChainPerm (hM : M.IsUniversal) :
    M.IsLiftable (universalChainPerm (B := B)) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal, pow_one]
    ext x : 1
    exact universalChainStep_involutive i x
  · rw [hM i j hij, pow_zero]

/-- Group action homomorphism `W →* Equiv.Perm {ω : List B // ω.IsChain (· ≠ ·)}` sending each
`cs.simple i` to the involution `i :: τ ↦ τ`, `ω ↦ i :: ω` (`ω` not starting with `i`). -/
noncomputable def universalChainHom (hM : M.IsUniversal) :
    W →* Equiv.Perm {ω : List B // ω.IsChain (· ≠ ·)} :=
  cs.lift ⟨universalChainPerm, isLiftable_universalChainPerm hM⟩

/-- Acting by `cs.wordProd ω` via `cs.universalChainHom hM` on the empty stutter-free word yields
`⟨ω, hω⟩` whenever `hω : ω.IsChain (· ≠ ·)`. -/
theorem universalChainHom_wordProd_nil (hM : M.IsUniversal) {ω : List B}
    (hω : ω.IsChain (· ≠ ·)) :
    cs.universalChainHom hM (cs.wordProd ω) ⟨[], List.isChain_nil⟩ = ⟨ω, hω⟩ := by
  induction ω with
  | nil => simp
  | cons i τ ih =>
    rw [cs.wordProd_cons, map_mul, Equiv.Perm.mul_apply, ih hω.tail,
      universalChainHom, cs.lift_apply_simple]
    change universalChainStep i ⟨τ, hω.tail⟩ = ⟨i :: τ, hω⟩
    classical
    cases τ with
    | nil => simp [universalChainStep]
    | cons j ρ =>
      have hij : i ≠ j := (List.isChain_cons_cons.mp hω).1
      simp [universalChainStep, hij]

/-- In a universal Coxeter system, two stutter-free words spelling the same group element are
equal. -/
theorem eq_of_isChain_ne_of_wordProd_eq (hM : M.IsUniversal) {ω₁ ω₂ : List B}
    (h₁ : ω₁.IsChain (· ≠ ·)) (h₂ : ω₂.IsChain (· ≠ ·))
    (heq : cs.wordProd ω₁ = cs.wordProd ω₂) : ω₁ = ω₂ := by
  have h := congrArg (fun g ↦ (cs.universalChainHom hM g ⟨[], List.isChain_nil⟩).val) heq
  simpa [cs.universalChainHom_wordProd_nil hM h₁,
    cs.universalChainHom_wordProd_nil hM h₂] using h

/-- In a universal Coxeter system, a word is reduced if and only if it has no two equal adjacent
letters (`IsChain (· ≠ ·)`). -/
theorem isReduced_iff_isChain_ne (hM : M.IsUniversal) {ω : List B} :
    cs.IsReduced ω ↔ ω.IsChain (· ≠ ·) := by
  refine ⟨IsReduced.isChain_ne, fun hω ↦ ?_⟩
  obtain ⟨ρ, hρ, hprod⟩ := cs.exists_isReduced (cs.wordProd ω)
  obtain rfl : ω = ρ := cs.eq_of_isChain_ne_of_wordProd_eq hM hω hρ.isChain_ne hprod
  exact hρ

/-- In a universal Coxeter system, two reduced words spelling the same group element are equal. -/
theorem eq_of_isReduced_of_wordProd_eq (hM : M.IsUniversal) {ω₁ ω₂ : List B}
    (h₁ : cs.IsReduced ω₁) (h₂ : cs.IsReduced ω₂)
    (heq : cs.wordProd ω₁ = cs.wordProd ω₂) : ω₁ = ω₂ :=
  cs.eq_of_isChain_ne_of_wordProd_eq hM h₁.isChain_ne h₂.isChain_ne heq

/-- Every element `w : W` of a universal Coxeter system is spelled by a unique reduced word. -/
theorem existsUnique_isReduced_wordProd_eq (hM : M.IsUniversal) (w : W) :
    ∃! ω : List B, cs.IsReduced ω ∧ cs.wordProd ω = w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  exact ⟨ω, ⟨hω, rfl⟩, fun ω' ⟨hω', hprod⟩ ↦ cs.eq_of_isReduced_of_wordProd_eq hM hω' hω hprod⟩

/-- The unique reduced word spelling `w : W` in a universal Coxeter system. -/
noncomputable def universalWord (hM : M.IsUniversal) (w : W) : List B :=
  (cs.existsUnique_isReduced_wordProd_eq hM w).exists.choose

/-- Definitional unfolding of `CoxeterSystem.universalWord`. -/
theorem universalWord_def (hM : M.IsUniversal) (w : W) :
    cs.universalWord hM w = (cs.existsUnique_isReduced_wordProd_eq hM w).exists.choose := by rfl

/-- `cs.universalWord hM w` is a reduced word. -/
@[simp]
theorem isReduced_universalWord (hM : M.IsUniversal) (w : W) :
    cs.IsReduced (cs.universalWord hM w) :=
  (cs.existsUnique_isReduced_wordProd_eq hM w).exists.choose_spec.1

/-- `cs.universalWord hM w` is stutter-free (`IsChain (· ≠ ·)`). -/
@[simp]
theorem isChain_ne_universalWord (hM : M.IsUniversal) (w : W) :
    (cs.universalWord hM w).IsChain (· ≠ ·) :=
  (cs.isReduced_universalWord hM w).isChain_ne

/-- `cs.universalWord hM w` spells `w`. -/
@[simp, grind =]
theorem wordProd_universalWord (hM : M.IsUniversal) (w : W) :
    cs.wordProd (cs.universalWord hM w) = w :=
  (cs.existsUnique_isReduced_wordProd_eq hM w).exists.choose_spec.2

/-- Any reduced word spelling `w` equals `cs.universalWord hM w`. -/
theorem eq_universalWord_of_isReduced (hM : M.IsUniversal) {ω : List B} {w : W}
    (hω : cs.IsReduced ω) (hw : cs.wordProd ω = w) : ω = cs.universalWord hM w :=
  (cs.existsUnique_isReduced_wordProd_eq hM w).unique ⟨hω, hw⟩
    ⟨cs.isReduced_universalWord hM w, cs.wordProd_universalWord hM w⟩

/-- Applying `cs.universalWord hM` to the product of a reduced word recovers that word. -/
theorem universalWord_wordProd_of_isReduced (hM : M.IsUniversal) {ω : List B}
    (hω : cs.IsReduced ω) : cs.universalWord hM (cs.wordProd ω) = ω :=
  (cs.eq_universalWord_of_isReduced hM hω rfl).symm

/-- Applying `cs.universalWord hM` to the product of a stutter-free word recovers that word. -/
@[simp, grind =]
theorem universalWord_wordProd_of_isChain_ne (hM : M.IsUniversal) {ω : List B}
    (hω : ω.IsChain (· ≠ ·)) : cs.universalWord hM (cs.wordProd ω) = ω :=
  cs.universalWord_wordProd_of_isReduced hM ((cs.isReduced_iff_isChain_ne hM).mpr hω)

/-- The canonical reduced word of `1 : W` is `[]`. -/
@[simp, grind =]
theorem universalWord_one (hM : M.IsUniversal) : cs.universalWord hM 1 = [] := by
  simpa using cs.universalWord_wordProd_of_isChain_ne hM (ω := []) List.isChain_nil

/-- The canonical reduced word of `cs.simple i` is `[i]`. -/
@[simp, grind =]
theorem universalWord_simple (hM : M.IsUniversal) (i : B) :
    cs.universalWord hM (cs.simple i) = [i] := by
  simpa using cs.universalWord_wordProd_of_isChain_ne hM (List.isChain_singleton i)

/-- The canonical reduced word of `w⁻¹` is the reversal of `cs.universalWord hM w`. -/
@[simp, grind =]
theorem universalWord_inv (hM : M.IsUniversal) (w : W) :
    cs.universalWord hM w⁻¹ = (cs.universalWord hM w).reverse := by
  symm
  refine cs.eq_universalWord_of_isReduced hM (cs.isReduced_universalWord hM w).reverse ?_
  rw [cs.wordProd_reverse, cs.wordProd_universalWord]

/-- The list length of `cs.universalWord hM w` equals the Coxeter length `cs.length w`. -/
@[simp, grind =]
theorem length_universalWord (hM : M.IsUniversal) (w : W) :
    (cs.universalWord hM w).length = cs.length w := by
  have hred := (cs.isReduced_universalWord hM w).eq
  rwa [cs.wordProd_universalWord, eq_comm] at hred

/-- `cs.universalWord hM : W → List B` is injective. -/
theorem universalWord_injective (hM : M.IsUniversal) :
    Function.Injective (cs.universalWord hM) :=
  Function.LeftInverse.injective (cs.wordProd_universalWord hM)

/-- Equality of universal normal-form words characterizes equality in `W`. -/
@[simp, grind =]
theorem universalWord_inj (hM : M.IsUniversal) {w₁ w₂ : W} :
    cs.universalWord hM w₁ = cs.universalWord hM w₂ ↔ w₁ = w₂ :=
  (cs.universalWord_injective hM).eq_iff

/-- `cs.universalWord hM w` is empty if and only if `w = 1`. -/
@[simp, grind =]
theorem universalWord_eq_nil_iff (hM : M.IsUniversal) {w : W} :
    cs.universalWord hM w = [] ↔ w = 1 := by
  rw [← cs.universalWord_one hM, cs.universalWord_inj hM]

/-- When `B` has decidable equality, `cs.universalWord hM (cs.wordProd ω)` coincides with the
computable adjacent-cancellation normal form `ω.coxeterReduce`. -/
@[simp, grind =]
theorem universalWord_wordProd_eq_coxeterReduce [DecidableEq B] (hM : M.IsUniversal)
    (ω : List B) : cs.universalWord hM (cs.wordProd ω) = ω.coxeterReduce := by
  rw [← cs.wordProd_coxeterReduce ω,
    cs.universalWord_wordProd_of_isChain_ne hM (List.isChain_ne_coxeterReduce ω)]

/-- In a universal Coxeter system with decidable index equality, the Coxeter length of
`cs.wordProd ω` equals the length of `ω.coxeterReduce`. -/
theorem length_wordProd_eq_length_coxeterReduce [DecidableEq B] (hM : M.IsUniversal)
    (ω : List B) : cs.length (cs.wordProd ω) = ω.coxeterReduce.length := by
  rw [← cs.length_universalWord hM, cs.universalWord_wordProd_eq_coxeterReduce hM]

/-! #### Contiguous subwords of stutter-free and reduced words -/

private lemma isChain_left_of_append {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).IsChain R) : l₁.IsChain R := by
  induction l₁ with
  | nil => exact List.isChain_nil
  | cons a tl ih =>
    cases tl with
    | nil => exact List.isChain_singleton a
    | cons b ρ =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h
      exact List.isChain_cons_cons.mpr ⟨h.1, ih h.2⟩

private lemma isChain_right_of_append {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).IsChain R) : l₂.IsChain R := by
  induction l₁ with
  | nil => exact h
  | cons _ tl ih => exact ih h.tail

private lemma isChain_of_infix {α : Type*} {R : α → α → Prop} {u ω : List α}
    (hω : ω.IsChain R) (hu : u <:+: ω) : u.IsChain R := by
  obtain ⟨s, t, rfl⟩ := hu
  exact isChain_right_of_append (isChain_left_of_append hω)

/-- In a universal Coxeter system, no nonempty contiguous subword (`<:+:`) of a stutter-free word
spells `1 : W`. -/
theorem wordProd_ne_one_of_isChain_ne_of_infix (hM : M.IsUniversal) {ω u : List B}
    (hω : ω.IsChain (· ≠ ·)) (hu : u <:+: ω) (hne : u ≠ []) : cs.wordProd u ≠ 1 := by
  intro h1
  have hu_chain : u.IsChain (· ≠ ·) := isChain_of_infix hω hu
  exact hne (cs.eq_of_isChain_ne_of_wordProd_eq hM hu_chain List.isChain_nil
    (h1.trans cs.wordProd_nil.symm))

/-- In a universal Coxeter system, no nonempty contiguous subword (`<:+:`) of a reduced word
spells `1 : W`. -/
theorem wordProd_ne_one_of_isReduced_of_infix (hM : M.IsUniversal) {ω u : List B}
    (hω : cs.IsReduced ω) (hu : u <:+: ω) (hne : u ≠ []) : cs.wordProd u ≠ 1 :=
  cs.wordProd_ne_one_of_isChain_ne_of_infix hM hω.isChain_ne hu hne

end NormalForm

/-! #### Reflections and involutions in universal Coxeter systems -/

section Reflections

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma isChain_getElem_ne_succ {ω : List B} (hω : ω.IsChain (· ≠ ·)) (i : ℕ)
    (hi : i + 1 < ω.length) : ω[i] ≠ ω[i + 1] := by
  induction ω generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    cases tl with
    | nil => simp at hi
    | cons b ρ =>
      rw [List.isChain_cons_cons] at hω
      cases i with
      | zero => exact hω.1
      | succ j => exact ih hω.2 j (Nat.lt_of_succ_lt_succ hi)

private lemma odd_length_of_isChain_ne_of_reverse_eq {ω : List B} (hω : ω.IsChain (· ≠ ·))
    (hrev : ω.reverse = ω) (hne : ω ≠ []) : Odd ω.length := by
  by_contra hnot
  obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hnot
  have hlen_pos : 0 < ω.length := List.length_pos_iff.mpr hne
  have hr_pos : 0 < r := by omega
  have hlt1 : (r - 1) + 1 < ω.length := by omega
  have hne_adj : ω[r - 1] ≠ ω[(r - 1) + 1] := isChain_getElem_ne_succ hω (r - 1) hlt1
  have hr_sub : (r - 1) + 1 = r := by omega
  have heq_rev : ω[r - 1]'(by omega) = (ω.reverse)[r - 1]'(by simp; omega) := by
    congr 1
    exact hrev.symm
  rw [List.getElem_reverse] at heq_rev
  have hidx : ω.length - 1 - (r - 1) = (r - 1) + 1 := by omega
  exact hne_adj (heq_rev.trans (congrArg (fun k ↦ ω[k]?) hidx |> fun h ↦ by
    have h' : ω[ω.length - 1 - (r - 1)]'(by omega) = ω[(r - 1) + 1]'hlt1 := by
      congr 1
    exact h'))

private lemma odd_palindrome_eq_append {ω : List B} (hodd : Odd ω.length)
    (hrev : ω.reverse = ω) :
    ∃ (u : List B) (i : B), ω = u ++ [i] ++ u.reverse := by
  obtain ⟨r, hr⟩ := hodd
  have hr_lt : r < ω.length := by omega
  refine ⟨ω.take r, ω[r]'hr_lt, ?_⟩
  have hlen_u : (ω.take r).length = r := by
    rw [List.length_take]
    omega
  refine List.ext_getElem (by simp [hlen_u, hr]; omega) fun k hk₁ hk₂ ↦ ?_
  rcases lt_trichotomy k r with hlt | rfl | hgt
  · rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_take]
  · rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by rw [hlen_u])]
    simp [hlen_u]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, hlen_u, List.length_singleton, List.getElem_reverse,
      List.getElem_take]
    have heq_rev : ω[k]'hk₁ = (ω.reverse)[k]'(by simp [hk₁]) := by
      congr 1
      exact hrev.symm
    rw [heq_rev, List.getElem_reverse]
    congr 1
    omega

private lemma isReflection_wordProd_of_odd_of_reverse_eq {ω : List B} (hodd : Odd ω.length)
    (hrev : ω.reverse = ω) : cs.IsReflection (cs.wordProd ω) := by
  obtain ⟨u, i, hω⟩ := odd_palindrome_eq_append hodd hrev
  refine ⟨cs.wordProd u, i, ?_⟩
  rw [hω, cs.wordProd_append, cs.wordProd_append, cs.wordProd_singleton, cs.wordProd_reverse]

/-- In a universal Coxeter system, an element `w : W` is a reflection if and only if it is a
nontrivial involution (`w * w = 1 ∧ w ≠ 1`). -/
theorem isReflection_iff_mul_self_eq_one_and_ne_one (hM : M.IsUniversal) {w : W} :
    cs.IsReflection w ↔ w * w = 1 ∧ w ≠ 1 := by
  refine ⟨fun hw ↦ ⟨hw.mul_self, ?_⟩, fun ⟨hsq, hne⟩ ↦ ?_⟩
  · rintro rfl
    have hodd := hw.odd_length
    rw [cs.length_one] at hodd
    exact Nat.not_odd_zero hodd
  · set ω := cs.universalWord hM w
    have hω_ne : ω ≠ [] := (cs.universalWord_eq_nil_iff hM).not.mpr hne
    have hw_inv : w⁻¹ = w := inv_eq_of_mul_eq_one_left hsq
    have hrev : ω.reverse = ω := by
      rw [← cs.universalWord_inv hM w, hw_inv]
    have hodd : Odd ω.length :=
      odd_length_of_isChain_ne_of_reverse_eq (cs.isChain_ne_universalWord hM w) hrev hω_ne
    rw [← cs.wordProd_universalWord hM w]
    exact isReflection_wordProd_of_odd_of_reverse_eq cs hodd hrev

/-- Power-two formulation of `CoxeterSystem.isReflection_iff_mul_self_eq_one_and_ne_one`: in a
universal Coxeter system, `cs.IsReflection w ↔ w ^ 2 = 1 ∧ w ≠ 1`. -/
theorem isReflection_iff_sq_eq_one_and_ne_one (hM : M.IsUniversal) {w : W} :
    cs.IsReflection w ↔ w ^ 2 = 1 ∧ w ≠ 1 := by
  rw [sq, cs.isReflection_iff_mul_self_eq_one_and_ne_one hM]

/-- Order formulation of `CoxeterSystem.isReflection_iff_mul_self_eq_one_and_ne_one`: in a
universal Coxeter system, the reflections are precisely the elements of order `2`. -/
theorem isReflection_iff_orderOf_eq_two (hM : M.IsUniversal) {w : W} :
    cs.IsReflection w ↔ orderOf w = 2 := by
  rw [cs.isReflection_iff_sq_eq_one_and_ne_one hM]
  exact ⟨fun ⟨hsq, hne⟩ ↦ orderOf_eq_prime hsq hne,
    fun h ↦ ⟨h ▸ pow_orderOf_eq_one w, by
      rintro rfl
      simp at h⟩⟩

/-- In a universal Coxeter system, a reduced word `ω` spells a reflection if and only if `ω.length`
is odd and `ω` equals its own reversal. -/
theorem isReflection_wordProd_iff_odd_and_reverse (hM : M.IsUniversal) {ω : List B}
    (hω : cs.IsReduced ω) :
    cs.IsReflection (cs.wordProd ω) ↔ Odd ω.length ∧ ω.reverse = ω := by
  refine ⟨fun ht ↦ ⟨?_, ?_⟩,
    fun ⟨hodd, hrev⟩ ↦ isReflection_wordProd_of_odd_of_reverse_eq cs hodd hrev⟩
  · rw [← hω.eq]
    exact ht.odd_length
  · refine cs.eq_of_isReduced_of_wordProd_eq hM hω.reverse hω ?_
    rw [cs.wordProd_reverse, ht.inv]

end Reflections

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on the rank-three universal Coxeter system
`(CoxeterMatrix.universal (Fin 3)).toCoxeterSystem`: the group is nontrivial, `[0, 1, 0]` is
reduced of length `3` and spells a reflection, `[0, 1, 1, 2, 2, 1]` reduces to `[0, 1]`, and
`[0, 1]` is reduced yet spells neither an involution nor a reflection. -/
theorem universal_fin_three_witness :
    let M := CoxeterMatrix.universal (Fin 3)
    let cs := M.toCoxeterSystem
    Nontrivial M.Group ∧
      M.IsUniversal ∧
      cs.IsReduced [0, 1, 0] ∧
      cs.length (cs.wordProd [0, 1, 0]) = 3 ∧
      cs.IsReflection (cs.wordProd [0, 1, 0]) ∧
      ([0, 1, 1, 2, 2, 1] : List (Fin 3)).coxeterReduce = [0, 1] ∧
      cs.IsReduced [0, 1] ∧
      cs.wordProd [0, 1] * cs.wordProd [0, 1] ≠ 1 ∧
      ¬ cs.IsReflection (cs.wordProd [0, 1]) := by
  let M := CoxeterMatrix.universal (Fin 3)
  let cs := M.toCoxeterSystem
  have hM : M.IsUniversal := CoxeterMatrix.isUniversal_universal (Fin 3)
  have hnt : Nontrivial M.Group := ⟨⟨cs.simple 0, 1, cs.simple_ne_one 0⟩⟩
  have hchain010 : ([0, 1, 0] : List (Fin 3)).IsChain (· ≠ ·) := by decide
  have hred010 : cs.IsReduced [0, 1, 0] := (cs.isReduced_iff_isChain_ne hM).mpr hchain010
  have hlen010 : cs.length (cs.wordProd [0, 1, 0]) = 3 := hred010.eq
  have hrefl010 : cs.IsReflection (cs.wordProd [0, 1, 0]) :=
    (cs.isReflection_wordProd_iff_odd_and_reverse hM hred010).mpr ⟨⟨1, rfl⟩, rfl⟩
  have hreduce : ([0, 1, 1, 2, 2, 1] : List (Fin 3)).coxeterReduce = [0, 1] := by decide
  have hchain01 : ([0, 1] : List (Fin 3)).IsChain (· ≠ ·) := by decide
  have hred01 : cs.IsReduced [0, 1] := (cs.isReduced_iff_isChain_ne hM).mpr hchain01
  have hchain0101 : ([0, 1, 0, 1] : List (Fin 3)).IsChain (· ≠ ·) := by decide
  have hne_sq : cs.wordProd [0, 1] * cs.wordProd [0, 1] ≠ 1 := by
    rw [← cs.wordProd_append]
    exact cs.wordProd_ne_one_of_isChain_ne_of_infix hM hchain0101
      (List.infix_refl [0, 1, 0, 1]) (by decide)
  have hnot_refl01 : ¬ cs.IsReflection (cs.wordProd [0, 1]) := by
    rw [cs.isReflection_iff_mul_self_eq_one_and_ne_one hM]
    exact fun h ↦ hne_sq h.1
  exact ⟨hnt, hM, hred010, hlen010, hrefl010, hreduce, hred01, hne_sq, hnot_refl01⟩

/-- Hypothesis-sharpness witness on `(CoxeterMatrix.I 0).toCoxeterSystem` (`I₂(2) ≅ C₂ × C₂`,
where `M 0 1 = 2` violates `CoxeterMatrix.IsUniversal`): `[0, 1, 0]` is stutter-free yet not
reduced, and `s₀ s₁` is a nontrivial involution (`w * w = 1 ∧ w ≠ 1`) that is not a reflection,
showing that `M.IsUniversal` cannot be dropped in `isReduced_iff_isChain_ne` or
`isReflection_iff_mul_self_eq_one_and_ne_one`. -/
theorem universal_hypothesis_sharpness_witness :
    let M := CoxeterMatrix.I 0
    let cs := M.toCoxeterSystem
    ¬ M.IsUniversal ∧
      ([0, 1, 0] : List (Fin 2)).IsChain (· ≠ ·) ∧
      ¬ cs.IsReduced [0, 1, 0] ∧
      (cs.simple 0 * cs.simple 1) * (cs.simple 0 * cs.simple 1) = 1 ∧
      cs.simple 0 * cs.simple 1 ≠ 1 ∧
      ¬ cs.IsReflection (cs.simple 0 * cs.simple 1) := by
  let M := CoxeterMatrix.I 0
  let cs := M.toCoxeterSystem
  have hnot_univ : ¬ M.IsUniversal := fun h ↦ by
    have h01 : M 0 1 = 2 := rfl
    have h0 := h 0 1 (by decide)
    omega
  have hchain : ([0, 1, 0] : List (Fin 2)).IsChain (· ≠ ·) := by decide
  have hcomm : Commute (cs.simple 0) (cs.simple 1) := cs.commute_simple_of_eq_two rfl
  have hnot_red : ¬ cs.IsReduced [0, 1, 0] := by
    intro hred
    have hprod : cs.wordProd [0, 1, 0] = cs.simple 1 := by
      rw [cs.wordProd_cons, cs.wordProd_cons, cs.wordProd_singleton, ← mul_assoc, hcomm.eq,
        mul_assoc, cs.simple_mul_simple_self, mul_one]
    have heq := hred.eq
    rw [hprod, cs.length_simple] at heq
    simp at heq
  have hsq : (cs.simple 0 * cs.simple 1) * (cs.simple 0 * cs.simple 1) = 1 := by
    have hpow := cs.simple_mul_simple_pow 0 1
    rwa [show M 0 1 = 2 from rfl, sq] at hpow
  have hne1 : cs.simple 0 * cs.simple 1 ≠ 1 := by
    let f : Fin 2 → Multiplicative (ZMod 2) := fun i ↦
      if i = 0 then Multiplicative.ofAdd 1 else 1
    have hf : M.IsLiftable f := by
      intro i j
      fin_cases i <;> fin_cases j
      · change (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1) ^ 1 = 1
        rw [pow_one, ← ofAdd_add]
        rfl
      · change (Multiplicative.ofAdd (1 : ZMod 2) * 1) ^ 2 = 1
        rw [mul_one, sq, ← ofAdd_add]
        rfl
      · change (1 * Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1
        rw [one_mul, sq, ← ofAdd_add]
        rfl
      · simp [f]
    intro h1
    have hmap := congrArg (cs.lift ⟨f, hf⟩) h1
    rw [map_mul, map_one, cs.lift_apply_simple, cs.lift_apply_simple] at hmap
    change Multiplicative.ofAdd (1 : ZMod 2) * 1 = 1 at hmap
    rw [mul_one] at hmap
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) hmap
  have hnot_refl : ¬ cs.IsReflection (cs.simple 0 * cs.simple 1) := by
    intro ht
    have hodd := ht.odd_length
    have hmod := cs.length_mul_mod_two (cs.simple 0) (cs.simple 1)
    rw [cs.length_simple, cs.length_simple] at hmod
    rw [Nat.odd_iff, hmod] at hodd
    omega
  exact ⟨hnot_univ, hchain, hnot_red, hsq, hne1, hnot_refl⟩

end Witnesses

end CoxeterSystem
