module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Data.List.Shortlex
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.Multiset.DershowitzManna

/-!
# Associative Word Reduction Systems, Length-Lexicographic Order, and Termination

This module develops the foundational reduction infrastructure on `FreeMonoid X` and
`MonoidAlgebra R (FreeMonoid X)` underlying Bergman's Diamond Lemma over a commutative (semi)ring
`R`:

1. **Irreducible words and length-lexicographic well-order**: subword-irreducible words
   (`FreeMonoid.IsIrreducibleWord`) and the length-lexicographic (`DegLex`, or shortlex) linear
   well-order `FreeMonoid.DegLex X` on `FreeMonoid X`, with two-sided semigroup monotonicity
   (`FreeMonoid.DegLex.mul_lt_mul_both`, `FreeMonoid.DegLex.freeMonoid_mul_lt_mul_both`).
2. **Elementary `R`-linear reductions and irreducible normal forms**: elementary reductions
   (`MonoidAlgebra.elemReduce`), the `R`-submodule of irreducible normal forms and its canonical
   word basis (`MonoidAlgebra.irreducibleSubmodule`, `MonoidAlgebra.basisIrreducibleSubmodule`),
   strict and reflexive-transitive reduction relations (`MonoidAlgebra.StrictRedStep`,
   `MonoidAlgebra.ReducesTo`), and reduction uniqueness (`MonoidAlgebra.IsReductionUnique`).
3. **Compatible semigroup orders and termination**: compatible semigroup partial orders
   (`MonoidAlgebra.IsCompatibleSemigroupOrder`), Dershowitz–Manna termination of strict reduction
   chains (`MonoidAlgebra.wellFounded_flip_strictRedStep`), and existence of irreducible normal
   forms (`MonoidAlgebra.exists_mem_irreducibleSubmodule_reducesTo`).
4. **Two-sided rule submodules and `< W` truncations**: the two-sided ideal submodule
   `MonoidAlgebra.ruleSubmodule` and its `< W` truncations `MonoidAlgebra.ruleSubmoduleLT`, closed
   under two-sided word multiplication under compatibility.

## Main declarations

- `FreeMonoid.IsIrreducibleWord`, `FreeMonoid.DegLex`, `FreeMonoid.toDegLex`,
  `FreeMonoid.ofDegLex`, `FreeMonoid.DegLex.mul_lt_mul_both`: irreducible words and the
  length-lexicographic semigroup well-order.
- `MonoidAlgebra.elemReduce`, `MonoidAlgebra.irreducibleSubmodule`,
  `MonoidAlgebra.basisIrreducibleSubmodule`: elementary `R`-linear reductions and the irreducible
  word basis.
- `MonoidAlgebra.StrictRedStep`, `MonoidAlgebra.ReducesTo`,
  `MonoidAlgebra.reducesTo_iff_reflTransGen_strictRedStep`, `MonoidAlgebra.IsReductionUnique`:
  strict and reflexive-transitive reduction chains and reduction uniqueness.
- `MonoidAlgebra.IsCompatibleSemigroupOrder`, `MonoidAlgebra.wellFounded_flip_strictRedStep`,
  `MonoidAlgebra.exists_mem_irreducibleSubmodule_reducesTo`: compatible semigroup partial orders
  and termination of strict reductions.
- `MonoidAlgebra.ruleSubmodule`, `MonoidAlgebra.mul_mem_ruleSubmodule_left`,
  `MonoidAlgebra.mul_mem_ruleSubmodule_right`, `MonoidAlgebra.ruleSubmoduleLT`,
  `MonoidAlgebra.mul_mem_ruleSubmoduleLT_of_compatible`: two-sided rule submodules and `< W`
  truncations.
-/

public section

namespace FreeMonoid

section IrreducibleWords

variable {ι X : Type*}

/-- Given an indexed family of left-hand rule words $w : \iota \to \mathrm{FreeMonoid}\, X$,
a word $U \in \mathrm{FreeMonoid}\, X$ is irreducible if $U$ contains no subword $w_i$, i.e.,
$U \neq A w_i C$ for all $A, C \in \mathrm{FreeMonoid}\, X$ and $i \in \iota$. -/
def IsIrreducibleWord (w : ι → FreeMonoid X) (U : FreeMonoid X) : Prop :=
  ∀ (A C : FreeMonoid X) (i : ι), U ≠ A * w i * C

/-- Definitional unfolding of `FreeMonoid.IsIrreducibleWord`. -/
lemma isIrreducibleWord_def (w : ι → FreeMonoid X) (U : FreeMonoid X) :
    IsIrreducibleWord w U = ∀ (A C : FreeMonoid X) (i : ι), U ≠ A * w i * C := by
  rfl

/-- Characterization of `FreeMonoid.IsIrreducibleWord`: `U` is irreducible if and only if no
rule word `w i` occurs as a factor `A * w i * C = U`. -/
@[grind =]
lemma isIrreducibleWord_iff {w : ι → FreeMonoid X} {U : FreeMonoid X} :
    IsIrreducibleWord w U ↔ ∀ (A C : FreeMonoid X) (i : ι), U ≠ A * w i * C := by
  rfl

/-- Any word of the form `A * w i * C` fails `FreeMonoid.IsIrreducibleWord w`. -/
lemma not_isIrreducibleWord_mul_rule_mul (w : ι → FreeMonoid X) (A C : FreeMonoid X) (i : ι) :
    ¬ IsIrreducibleWord w (A * w i * C) :=
  fun h ↦ h A C i rfl

/-- Any subword of an irreducible word is irreducible. -/
lemma IsIrreducibleWord.of_mul_mid {w : ι → FreeMonoid X} {A B C : FreeMonoid X}
    (h : IsIrreducibleWord w (A * B * C)) : IsIrreducibleWord w B := by
  rintro D E i rfl
  exact h (A * D) (E * C) i (by simp [mul_assoc])

/-- If every rule word is non-empty, then the empty word `1` is irreducible. -/
lemma isIrreducibleWord_one_of_ne_one {w : ι → FreeMonoid X} (hw : ∀ i, w i ≠ 1) :
    IsIrreducibleWord w 1 := by
  intro A C i h
  have hlen := congr_arg (fun u : FreeMonoid X ↦ u.toList.length) h
  simp only [toList_one, List.length_nil, toList_mul, List.length_append] at hlen
  have h0 : (w i).toList.length = 0 := by omega
  exact hw i (FreeMonoid.ext (List.length_eq_zero_iff.mp h0))

end IrreducibleWords

section DegLex

/-- Type synonym for `FreeMonoid X` equipped with the length-lexicographic (`DegLex`, or shortlex)
order comparing word length `toList.length` first and `List.Lex (· < ·)` on `toList` second. -/
@[expose]
def DegLex (X : Type*) : Type _ := FreeMonoid X

/-- Multiplicative cancel-monoid structure on `FreeMonoid.DegLex X` inherited from
`FreeMonoid X`. -/
instance instCancelMonoidDegLex {X : Type*} : CancelMonoid (DegLex X) :=
  inferInstanceAs (CancelMonoid (FreeMonoid X))

/-- Default empty word `1` on `FreeMonoid.DegLex X`. -/
instance instInhabitedDegLex {X : Type*} : Inhabited (DegLex X) := ⟨1⟩

/-- Multiplicative isomorphism from `FreeMonoid X` to `FreeMonoid.DegLex X`. -/
@[expose]
def toDegLex {X : Type*} : FreeMonoid X ≃* DegLex X where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Multiplicative isomorphism from `FreeMonoid.DegLex X` to `FreeMonoid X`. -/
@[expose]
def ofDegLex {X : Type*} : DegLex X ≃* FreeMonoid X := toDegLex.symm

/-- Left inverse cancellation `ofDegLex (toDegLex u) = u`. -/
@[simp]
lemma ofDegLex_toDegLex {X : Type*} (u : FreeMonoid X) : ofDegLex (toDegLex u) = u := by rfl

/-- Right inverse cancellation `toDegLex (ofDegLex u) = u`. -/
@[simp]
lemma toDegLex_ofDegLex {X : Type*} (u : DegLex X) : toDegLex (ofDegLex u) = u := by rfl

/-- The inverse of `FreeMonoid.toDegLex` is `FreeMonoid.ofDegLex`. -/
@[simp]
lemma toDegLex_symm {X : Type*} : (@toDegLex X).symm = ofDegLex := by rfl

/-- The inverse of `FreeMonoid.ofDegLex` is `FreeMonoid.toDegLex`. -/
@[simp]
lemma ofDegLex_symm {X : Type*} : (@ofDegLex X).symm = toDegLex := by rfl

/-- Length-lexicographic `LinearOrder` on `FreeMonoid.DegLex X` for a linearly ordered alphabet
`X`, comparing `(ofDegLex u).toList.length` first and `List.Lex (· < ·)` on `(ofDegLex u).toList`
second. -/
noncomputable instance instLinearOrderDegLex {X : Type*} [LinearOrder X] :
    LinearOrder (DegLex X) :=
  let _ : DecidableEq (DegLex X) := Classical.decEq _
  LinearOrder.lift'
    (fun u : DegLex X ↦ (toLex ((ofDegLex u).toList.length, (ofDegLex u).toList) : ℕ ×ₗ List X))
    (fun _ _ h ↦ ofDegLex.injective <| FreeMonoid.ext <| (Prod.ext_iff.mp (ofLex.injective h)).2)

namespace DegLex

private lemma lex_append_right_of_length_eq {X : Type*} {r : X → X → Prop} :
    ∀ {s₁ s₂ : List X} (t : List X),
      s₁.length = s₂.length → List.Lex r s₁ s₂ → List.Lex r (s₁ ++ t) (s₂ ++ t)
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, _ :: _, _, _, .rel h => .rel h
  | _ :: _, _ :: _, t, hlen, .cons h =>
    .cons (lex_append_right_of_length_eq t (Nat.succ.inj hlen) h)

section LinearOrder

variable {X : Type*} [LinearOrder X]

/-- Strict comparison in `FreeMonoid.DegLex X` coincides with `List.Shortlex` on underlying lists.
-/
lemma lt_iff_shortlex {u v : DegLex X} :
    u < v ↔
      List.Shortlex (r := (· < · : X → X → Prop)) (ofDegLex u).toList (ofDegLex v).toList := by
  change (toLex ((ofDegLex u).toList.length, (ofDegLex u).toList) : ℕ ×ₗ List X) <
    toLex ((ofDegLex v).toList.length, (ofDegLex v).toList) ↔ _
  rw [Prod.Lex.toLex_lt_toLex, List.shortlex_def]
  rfl

/-- Strict comparison in `FreeMonoid.DegLex X` compares word length first and breaks ties
lexicographically. -/
@[grind =]
lemma lt_iff {u v : DegLex X} :
    u < v ↔
      (ofDegLex u).toList.length < (ofDegLex v).toList.length ∨
        (ofDegLex u).toList.length = (ofDegLex v).toList.length ∧
          List.Lex (· < ·) (ofDegLex u).toList (ofDegLex v).toList := by
  rw [lt_iff_shortlex, List.shortlex_def]

/-- Weak comparison in `FreeMonoid.DegLex X` compares word length first and breaks ties
lexicographically. -/
@[grind =]
lemma le_iff {u v : DegLex X} :
    u ≤ v ↔
      (ofDegLex u).toList.length < (ofDegLex v).toList.length ∨
        (ofDegLex u).toList.length = (ofDegLex v).toList.length ∧
          (ofDegLex u).toList ≤ (ofDegLex v).toList := by
  exact Prod.Lex.toLex_le_toLex

/-- The empty word `1` is the least element of `FreeMonoid.DegLex X`. -/
lemma one_le (u : DegLex X) : (1 : DegLex X) ≤ u := by
  rw [le_iff]
  rcases Nat.eq_zero_or_pos (ofDegLex u).toList.length with h | h
  · right
    have hu : (ofDegLex u).toList = [] := List.length_eq_zero_iff.mp h
    simp [hu]
  · left
    simpa using h

/-- `FreeMonoid.DegLex X` has bottom element `1`. -/
noncomputable instance instOrderBot : OrderBot (DegLex X) where
  bot := 1
  bot_le := one_le

/-- Left multiplication strictly preserves the `DegLex` order. -/
theorem mul_lt_mul_left {B B' : DegLex X} (h : B < B') (A : DegLex X) :
    A * B < A * B' := by
  rw [lt_iff_shortlex] at h ⊢
  simpa only [map_mul, toList_mul] using List.Shortlex.append_left h (ofDegLex A).toList

/-- Right multiplication strictly preserves the `DegLex` order. -/
theorem mul_lt_mul_right {B B' : DegLex X} (h : B < B') (C : DegLex X) :
    B * C < B' * C := by
  rw [lt_iff] at h ⊢
  simp only [map_mul, toList_mul, List.length_append]
  rcases h with hlen | ⟨hlen, hlex⟩
  · left; omega
  · right
    exact ⟨by omega, lex_append_right_of_length_eq (ofDegLex C).toList hlen hlex⟩

/-- Two-sided semigroup monotonicity of `FreeMonoid.DegLex X`: $B < B' \implies A B C < A B' C$. -/
theorem mul_lt_mul_both {B B' : DegLex X} (A C : DegLex X) (h : B < B') :
    A * B * C < A * B' * C :=
  mul_lt_mul_right (mul_lt_mul_left h A) C

/-- When the alphabet `X` is well-founded under `<`, the length-lexicographic order on
`FreeMonoid.DegLex X` is well-founded. -/
instance instWellFoundedLT [WellFoundedLT X] : WellFoundedLT (DegLex X) :=
  ⟨by
    have hwf : WellFounded (InvImage (List.Shortlex (r := (· < · : X → X → Prop)))
        (fun u : DegLex X ↦ (ofDegLex u).toList)) :=
      InvImage.wf _ (List.Shortlex.wf wellFounded_lt)
    have heq : ((· < ·) : DegLex X → DegLex X → Prop) =
        InvImage (List.Shortlex (r := (· < · : X → X → Prop)))
          (fun u : DegLex X ↦ (ofDegLex u).toList) := by
      ext u v
      exact lt_iff_shortlex
    exact (heq ▸ hwf).apply⟩

variable (X) in
/-- Scoped `LinearOrder` on `FreeMonoid X` induced by `FreeMonoid.DegLex X`. -/
@[instance_reducible]
noncomputable def linearOrderFreeMonoid :
    LinearOrder (FreeMonoid X) :=
  let _ : DecidableEq (FreeMonoid X) := Classical.decEq _
  LinearOrder.lift' (toDegLex : FreeMonoid X → DegLex X) toDegLex.injective

scoped[FreeMonoid.DegLex] attribute [instance] FreeMonoid.DegLex.linearOrderFreeMonoid

variable (X) in
/-- Scoped `WellFoundedLT` on `FreeMonoid X` induced by `FreeMonoid.DegLex X`. -/
theorem wellFoundedLT_freeMonoid [WellFoundedLT X] :
    @WellFoundedLT (FreeMonoid X) (linearOrderFreeMonoid X).toLT :=
  let _ := linearOrderFreeMonoid X
  ⟨(InvImage.wf (toDegLex : FreeMonoid X → DegLex X) wellFounded_lt).apply⟩

scoped[FreeMonoid.DegLex] attribute [instance] FreeMonoid.DegLex.wellFoundedLT_freeMonoid

section ScopedFreeMonoid

open scoped FreeMonoid.DegLex

/-- Under `open scoped FreeMonoid.DegLex`, strict comparison on `FreeMonoid X` compares word
length first and breaks ties lexicographically. -/
@[grind =]
lemma freeMonoid_lt_iff {u v : FreeMonoid X} :
    u < v ↔
      u.toList.length < v.toList.length ∨
        u.toList.length = v.toList.length ∧ List.Lex (· < ·) u.toList v.toList :=
  lt_iff (u := toDegLex u) (v := toDegLex v)

/-- Under `open scoped FreeMonoid.DegLex`, `<` on `FreeMonoid X` is two-sided semigroup
monotone. -/
theorem freeMonoid_mul_lt_mul_both (A C : FreeMonoid X) {B B' : FreeMonoid X} (h : B < B') :
    A * B * C < A * B' * C :=
  mul_lt_mul_both (toDegLex A) (toDegLex C) h

end ScopedFreeMonoid

end LinearOrder

end DegLex

end DegLex

end FreeMonoid

noncomputable section

namespace MonoidAlgebra

section ReductionSemiring

variable {R ι X : Type*} [CommSemiring R]

/-- Elementary `R`-linear reduction $r_{A i C}$ sending the target word $A w_i C$ to
$A \cdot \mathrm{rhs}_i \cdot C$ and fixing every word $U \neq A w_i C$. -/
def elemReduce (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X))
    (A : FreeMonoid X) (i : ι) (C : FreeMonoid X) :
    MonoidAlgebra R (FreeMonoid X) →ₗ[R] MonoidAlgebra R (FreeMonoid X) :=
  let _ := Classical.decEq (FreeMonoid X)
  (Finsupp.linearCombination R fun U : FreeMonoid X ↦
    if U = A * w i * C then
      single A 1 * rhs i * single C 1
    else
      single U 1).comp (coeffLinearEquiv R).toLinearMap

/-- Definitional unfolding of `MonoidAlgebra.elemReduce`. -/
lemma elemReduce_def (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X))
    (A : FreeMonoid X) (i : ι) (C : FreeMonoid X) :
    elemReduce w rhs A i C =
      (let _ := Classical.decEq (FreeMonoid X)
      (Finsupp.linearCombination R fun U : FreeMonoid X ↦
        if U = A * w i * C then
          single A 1 * rhs i * single C 1
        else
          single U 1).comp (coeffLinearEquiv R).toLinearMap) := by
  rfl

/-- Evaluating `elemReduce w rhs A i C` on the target monomial `single (A * w i * C) c`. -/
@[simp, grind =]
lemma elemReduce_single_eq (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X))
    (A : FreeMonoid X) (i : ι) (C : FreeMonoid X) (c : R) :
    elemReduce w rhs A i C (single (A * w i * C) c) =
      c • (single A 1 * rhs i * single C 1) := by
  simp [elemReduce]

/-- `elemReduce w rhs A i C` fixes `single U c` whenever `U ≠ A * w i * C`. -/
@[simp]
lemma elemReduce_single_ne (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X))
    (A : FreeMonoid X) (i : ι) (C : FreeMonoid X) {U : FreeMonoid X} (h : U ≠ A * w i * C)
    (c : R) :
    elemReduce w rhs A i C (single U c) = single U c := by
  simp [elemReduce, h]

/-- If $A w_i C$ does not appear in the support of $x$, then $r_{A i C}(x) = x$. -/
lemma elemReduce_eq_self_of_notMem_support {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} {A : FreeMonoid X} {i : ι} {C : FreeMonoid X}
    {x : MonoidAlgebra R (FreeMonoid X)} (hx : A * w i * C ∉ x.coeff.support) :
    elemReduce w rhs A i C x = x := by
  induction x using MonoidAlgebra.induction with
  | zero => simp
  | single_add U r z hUz hr ih =>
    have hUV : U ≠ A * w i * C := by
      rintro rfl
      apply hx
      rw [Finsupp.mem_support_iff, coeff_add, coeff_single]
      classical
      simpa [Finsupp.notMem_support_iff.mp hUz] using hr
    have hz : A * w i * C ∉ z.coeff.support := by
      intro hmem
      apply hx
      rw [Finsupp.mem_support_iff, coeff_add, coeff_single, FunLike.coe_add, Pi.add_apply]
      classical
      rw [Finsupp.single_eq_of_ne hUV.symm, zero_add]
      exact Finsupp.mem_support_iff.mp hmem
    rw [map_add, elemReduce_single_ne w rhs A i C hUV r, ih hz]

/-- Explicit decomposition of `elemReduce` on an arbitrary element $x$ via `erase` and the
coefficient at $A w_i C$. -/
lemma elemReduce_apply (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X))
    (A : FreeMonoid X) (i : ι) (C : FreeMonoid X) (x : MonoidAlgebra R (FreeMonoid X)) :
    elemReduce w rhs A i C x =
      x.erase (A * w i * C) + x.coeff (A * w i * C) • (single A 1 * rhs i * single C 1) := by
  conv_lhs => rw [← single_add_erase (A * w i * C) x]
  have herase : A * w i * C ∉ (x.erase (A * w i * C)).coeff.support := by simp
  rw [map_add, elemReduce_single_eq, elemReduce_eq_self_of_notMem_support herase, add_comm]

variable (R) in
/-- The `R`-submodule $\mathrm{Irr}(S)$ of elements supported exclusively on irreducible words. -/
def irreducibleSubmodule (w : ι → FreeMonoid X) : Submodule R (MonoidAlgebra R (FreeMonoid X)) :=
  supported R R {U : FreeMonoid X | FreeMonoid.IsIrreducibleWord w U}

variable (R) in
/-- Definitional unfolding of `MonoidAlgebra.irreducibleSubmodule`. -/
lemma irreducibleSubmodule_def (w : ι → FreeMonoid X) :
    irreducibleSubmodule R w =
      supported R R {U : FreeMonoid X | FreeMonoid.IsIrreducibleWord w U} := by
  rfl

/-- An element belongs to `irreducibleSubmodule R w` if and only if every word in its support is
irreducible under `w`. -/
@[grind =]
lemma mem_irreducibleSubmodule_iff {w : ι → FreeMonoid X}
    {a : MonoidAlgebra R (FreeMonoid X)} :
    a ∈ irreducibleSubmodule R w ↔
      ∀ U ∈ a.coeff.support, FreeMonoid.IsIrreducibleWord w U := by
  rfl

/-- Any scalar multiple `single U c` of an irreducible word `U` lies in
`irreducibleSubmodule R w`. -/
lemma single_mem_irreducibleSubmodule_of_isIrreducibleWord {w : ι → FreeMonoid X}
    {U : FreeMonoid X} (hU : FreeMonoid.IsIrreducibleWord w U) (c : R) :
    single U c ∈ irreducibleSubmodule R w := by
  rw [mem_irreducibleSubmodule_iff]
  intro V hV
  have hVU : V = U := Finset.mem_singleton.mp (Finsupp.support_single_subset hV)
  exact hVU ▸ hU

/-- Over a nontrivial commutative semiring `R`, `single U 1` belongs to `irreducibleSubmodule R w`
if and only if `U` is irreducible under `w`. -/
lemma single_one_mem_irreducibleSubmodule_iff [Nontrivial R] {w : ι → FreeMonoid X}
    {U : FreeMonoid X} :
    single U (1 : R) ∈ irreducibleSubmodule R w ↔ FreeMonoid.IsIrreducibleWord w U := by
  refine ⟨fun h ↦ ?_, fun h ↦ single_mem_irreducibleSubmodule_of_isIrreducibleWord h 1⟩
  rw [mem_irreducibleSubmodule_iff] at h
  apply h U
  classical
  simp

/-- Every elementary reduction fixes every element of `irreducibleSubmodule R w`. -/
lemma elemReduce_eq_self_of_mem_irreducibleSubmodule {w : ι → FreeMonoid X}
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) {a : MonoidAlgebra R (FreeMonoid X)}
    (ha : a ∈ irreducibleSubmodule R w) (A : FreeMonoid X) (i : ι) (C : FreeMonoid X) :
    elemReduce w rhs A i C a = a :=
  elemReduce_eq_self_of_notMem_support fun hmem ↦
    (mem_irreducibleSubmodule_iff.mp ha) (A * w i * C) hmem A C i rfl

variable (R) in
/-- Canonical `R`-basis of `irreducibleSubmodule R w` indexed by irreducible words. -/
def basisIrreducibleSubmodule (w : ι → FreeMonoid X) :
    Module.Basis {U : FreeMonoid X // FreeMonoid.IsIrreducibleWord w U} R
      (irreducibleSubmodule R w) where
  repr :=
    (LinearEquiv.ofEq _ _ (irreducibleSubmodule_def R w)).trans
      (supportedEquivFinsupp (R := R) (S := R)
        {U : FreeMonoid X | FreeMonoid.IsIrreducibleWord w U})

variable (R) in
/-- Definitional unfolding of the coordinate representation of
`MonoidAlgebra.basisIrreducibleSubmodule`. -/
lemma basisIrreducibleSubmodule_def (w : ι → FreeMonoid X) :
    (basisIrreducibleSubmodule R w).repr =
      (LinearEquiv.ofEq _ _ (irreducibleSubmodule_def R w)).trans
        (supportedEquivFinsupp (R := R) (S := R)
          {U : FreeMonoid X | FreeMonoid.IsIrreducibleWord w U}) := by
  rfl

/-- Evaluating `basisIrreducibleSubmodule R w` at an irreducible word `u` yields `single u.1 1`. -/
@[simp, grind =]
lemma coe_basisIrreducibleSubmodule_apply (w : ι → FreeMonoid X)
    (u : {U : FreeMonoid X // FreeMonoid.IsIrreducibleWord w U}) :
    ((basisIrreducibleSubmodule R w u : irreducibleSubmodule R w) :
      MonoidAlgebra R (FreeMonoid X)) = single u.val 1 := by
  suffices basisIrreducibleSubmodule R w u =
      ⟨single u.val 1, single_mem_irreducibleSubmodule_of_isIrreducibleWord u.property 1⟩ by
    exact congr_arg Subtype.val this
  rw [Module.Basis.apply_eq_iff, basisIrreducibleSubmodule_def]
  ext v
  classical
  change (single u.val (1 : R)).coeff v.val = _
  simp [Finsupp.single_apply, Subtype.ext_iff]

/-- A single non-trivial elementary reduction step $x \to y$: $A w_i C \in \mathrm{supp}(x)$ and
$y = r_{A i C}(x)$. -/
def StrictRedStep (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X))
    (x y : MonoidAlgebra R (FreeMonoid X)) : Prop :=
  ∃ (A : FreeMonoid X) (i : ι) (C : FreeMonoid X),
    A * w i * C ∈ x.coeff.support ∧ y = elemReduce w rhs A i C x

/-- Definitional unfolding of `MonoidAlgebra.StrictRedStep`. -/
lemma strictRedStep_def (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X))
    (x y : MonoidAlgebra R (FreeMonoid X)) :
    StrictRedStep w rhs x y =
      ∃ (A : FreeMonoid X) (i : ι) (C : FreeMonoid X),
        A * w i * C ∈ x.coeff.support ∧ y = elemReduce w rhs A i C x := by
  rfl

/-- Characterization of `MonoidAlgebra.StrictRedStep`: `x` strictly reduces in one step to `y` if
and only if `y = elemReduce w rhs A i C x` for some `A * w i * C` in the support of `x`. -/
@[grind =]
lemma strictRedStep_iff {w : ι → FreeMonoid X} {rhs : ι → MonoidAlgebra R (FreeMonoid X)}
    {x y : MonoidAlgebra R (FreeMonoid X)} :
    StrictRedStep w rhs x y ↔
      ∃ (A : FreeMonoid X) (i : ι) (C : FreeMonoid X),
        A * w i * C ∈ x.coeff.support ∧ y = elemReduce w rhs A i C x := by
  rfl

/-- An element has no outgoing strict reduction step if and only if it belongs to
`irreducibleSubmodule R w`. -/
lemma not_exists_strictRedStep_iff_mem_irreducibleSubmodule {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} {x : MonoidAlgebra R (FreeMonoid X)} :
    (¬ ∃ y, StrictRedStep w rhs x y) ↔ x ∈ irreducibleSubmodule R w := by
  simp only [strictRedStep_iff, mem_irreducibleSubmodule_iff, FreeMonoid.isIrreducibleWord_iff]
  constructor
  · intro h U hU A C i hEq
    exact h ⟨elemReduce w rhs A i C x, A, i, C, hEq ▸ hU, rfl⟩
  · rintro hx ⟨_, A, i, C, hmem, _⟩
    exact hx (A * w i * C) hmem A C i rfl

/-- Finite reduction relation generated by elementary reductions $r_{A i C}$. -/
def ReducesTo (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X))
    (a b : MonoidAlgebra R (FreeMonoid X)) : Prop :=
  Relation.ReflTransGen (fun x y ↦ ∃ (A : FreeMonoid X) (i : ι) (C : FreeMonoid X),
    y = elemReduce w rhs A i C x) a b

/-- Definitional unfolding of `MonoidAlgebra.ReducesTo`. -/
lemma reducesTo_def (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X))
    (a b : MonoidAlgebra R (FreeMonoid X)) :
    ReducesTo w rhs a b =
      Relation.ReflTransGen (fun x y ↦ ∃ (A : FreeMonoid X) (i : ι) (C : FreeMonoid X),
        y = elemReduce w rhs A i C x) a b := by
  rfl

/-- Equivalence between `ReducesTo` (allowing trivial reduction steps) and the reflexive-transitive
closure of `StrictRedStep`. -/
theorem reducesTo_iff_reflTransGen_strictRedStep {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} {a b : MonoidAlgebra R (FreeMonoid X)} :
    ReducesTo w rhs a b ↔ Relation.ReflTransGen (StrictRedStep w rhs) a b := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | @tail x y _ hstep ih =>
      rcases hstep with ⟨A, i, C, rfl⟩
      by_cases hmem : A * w i * C ∈ x.coeff.support
      · exact ih.tail ⟨A, i, C, hmem, rfl⟩
      · rwa [elemReduce_eq_self_of_notMem_support hmem]
  · intro h
    induction h with
    | refl => exact .refl
    | @tail x y _ hstep ih =>
      rcases hstep with ⟨A, i, C, _, rfl⟩
      exact ih.tail ⟨A, i, C, rfl⟩

/-- Reflexivity of `MonoidAlgebra.ReducesTo`. -/
@[refl]
lemma ReducesTo.refl {w : ι → FreeMonoid X} {rhs : ι → MonoidAlgebra R (FreeMonoid X)}
    (a : MonoidAlgebra R (FreeMonoid X)) : ReducesTo w rhs a a :=
  Relation.ReflTransGen.refl

/-- Transitivity of `MonoidAlgebra.ReducesTo`. -/
lemma ReducesTo.trans {w : ι → FreeMonoid X} {rhs : ι → MonoidAlgebra R (FreeMonoid X)}
    {a b c : MonoidAlgebra R (FreeMonoid X)} (hab : ReducesTo w rhs a b)
    (hbc : ReducesTo w rhs b c) : ReducesTo w rhs a c :=
  Relation.ReflTransGen.trans hab hbc

/-- Applying a single elementary reduction `elemReduce w rhs A i C` yields a `ReducesTo` step. -/
lemma ReducesTo.elemReduce (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X))
    (A : FreeMonoid X) (i : ι) (C : FreeMonoid X) (a : MonoidAlgebra R (FreeMonoid X)) :
    ReducesTo w rhs a (elemReduce w rhs A i C a) :=
  Relation.ReflTransGen.single ⟨A, i, C, rfl⟩

/-- Eliminator for `ReducesTo` along elementary reduction steps. -/
@[elab_as_elim]
lemma ReducesTo.tail_induction {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} {a b : MonoidAlgebra R (FreeMonoid X)}
    {motive : MonoidAlgebra R (FreeMonoid X) → Prop} (hab : ReducesTo w rhs a b) (refl : motive a)
    (step : ∀ (u : MonoidAlgebra R (FreeMonoid X)) (A : FreeMonoid X) (i : ι) (C : FreeMonoid X),
      ReducesTo w rhs a u → motive u → motive (MonoidAlgebra.elemReduce w rhs A i C u)) :
    motive b := by
  induction hab with
  | refl => exact refl
  | @tail u _ hau hstep ih =>
    rcases hstep with ⟨A, i, C, rfl⟩
    exact step u A i C hau ih

/-- Any reduction chain starting at an element of `irreducibleSubmodule R w` is stationary. -/
lemma eq_of_mem_irreducibleSubmodule_of_reducesTo {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} {a b : MonoidAlgebra R (FreeMonoid X)}
    (ha : a ∈ irreducibleSubmodule R w) (hab : ReducesTo w rhs a b) : b = a :=
  hab.tail_induction rfl fun _ A i C _ ih ↦ by
    rw [ih, elemReduce_eq_self_of_mem_irreducibleSubmodule rhs ha A i C]

/-- An element $a \in R\langle X \rangle$ is reduction-unique if there exists a unique
$b \in \mathrm{Irr}(S)$ to which $a$ reduces in finitely many elementary steps. -/
def IsReductionUnique (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X))
    (a : MonoidAlgebra R (FreeMonoid X)) : Prop :=
  ∃! b : MonoidAlgebra R (FreeMonoid X),
    b ∈ irreducibleSubmodule R w ∧ ReducesTo w rhs a b

/-- Definitional unfolding of `MonoidAlgebra.IsReductionUnique`. -/
lemma isReductionUnique_def (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X))
    (a : MonoidAlgebra R (FreeMonoid X)) :
    IsReductionUnique w rhs a =
      ∃! b : MonoidAlgebra R (FreeMonoid X),
        b ∈ irreducibleSubmodule R w ∧ ReducesTo w rhs a b := by
  rfl

/-- Characterization of `MonoidAlgebra.IsReductionUnique`: `a` is reduction-unique if and only if
there exists a unique irreducible normal form `b` to which `a` reduces. -/
@[grind =]
lemma isReductionUnique_iff {w : ι → FreeMonoid X} {rhs : ι → MonoidAlgebra R (FreeMonoid X)}
    {a : MonoidAlgebra R (FreeMonoid X)} :
    IsReductionUnique w rhs a ↔
      ∃! b : MonoidAlgebra R (FreeMonoid X),
        b ∈ irreducibleSubmodule R w ∧ ReducesTo w rhs a b := by
  rfl

/-- Every element of `irreducibleSubmodule R w` is reduction-unique with normal form itself. -/
lemma isReductionUnique_of_mem_irreducibleSubmodule {w : ι → FreeMonoid X}
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) {a : MonoidAlgebra R (FreeMonoid X)}
    (ha : a ∈ irreducibleSubmodule R w) : IsReductionUnique w rhs a :=
  ⟨a, ⟨ha, .refl a⟩, fun _ ⟨_, hab⟩ ↦ eq_of_mem_irreducibleSubmodule_of_reducesTo ha hab⟩

end ReductionSemiring

section CompatibleOrder

variable {R ι X : Type*} [CommSemiring R] [PartialOrder (FreeMonoid X)]

/-- A partial order on `FreeMonoid X` is compatible with the reduction system `(w, rhs)` if
multiplication on both sides strictly preserves `<` and every word in the support of `rhs i` is
strictly smaller than `w i`. -/
def IsCompatibleSemigroupOrder (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) : Prop :=
  (∀ (A B B' C : FreeMonoid X), B < B' → A * B * C < A * B' * C) ∧
    (∀ (i : ι), ∀ U ∈ (rhs i).coeff.support, U < w i)

/-- Definitional unfolding of `MonoidAlgebra.IsCompatibleSemigroupOrder`. -/
lemma isCompatibleSemigroupOrder_def (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) :
    IsCompatibleSemigroupOrder w rhs =
      ((∀ (A B B' C : FreeMonoid X), B < B' → A * B * C < A * B' * C) ∧
        (∀ (i : ι), ∀ U ∈ (rhs i).coeff.support, U < w i)) := by
  rfl

/-- Characterization of `MonoidAlgebra.IsCompatibleSemigroupOrder` via two-sided strict
monotonicity and rule-support descent. -/
@[grind =]
lemma isCompatibleSemigroupOrder_iff {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} :
    IsCompatibleSemigroupOrder w rhs ↔
      (∀ (A B B' C : FreeMonoid X), B < B' → A * B * C < A * B' * C) ∧
        (∀ (i : ι), ∀ U ∈ (rhs i).coeff.support, U < w i) := by
  rfl

/-- Two-sided strict multiplication monotonicity extracted from `IsCompatibleSemigroupOrder`. -/
lemma IsCompatibleSemigroupOrder.mul_lt_mul {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (h : IsCompatibleSemigroupOrder w rhs)
    (A : FreeMonoid X) {B B' : FreeMonoid X} (C : FreeMonoid X) (hBB' : B < B') :
    A * B * C < A * B' * C :=
  h.1 A B B' C hBB'

/-- Every word in the support of `rhs i` is strictly below `w i` under a compatible semigroup
order. -/
lemma IsCompatibleSemigroupOrder.lt_rule_of_mem_support {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (h : IsCompatibleSemigroupOrder w rhs)
    (i : ι) {U : FreeMonoid X} (hU : U ∈ (rhs i).coeff.support) : U < w i :=
  h.2 i U hU

/-- Every word in the support of $A \cdot \mathrm{rhs}_i \cdot C$ is strictly smaller than
$A w_i C$. -/
lemma IsCompatibleSemigroupOrder.lt_of_mem_support_mul_rhs_mul {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (h : IsCompatibleSemigroupOrder w rhs)
    (A : FreeMonoid X) (i : ι) (C : FreeMonoid X) {U : FreeMonoid X}
    (hU : U ∈ (single A 1 * rhs i * single C 1).coeff.support) :
    U < A * w i * C := by
  classical
  have h1 := support_coeff_mul_single_subset (single A 1 * rhs i) 1 C hU
  rcases Finset.mem_image.mp h1 with ⟨W₁, hW₁, rfl⟩
  have h2 := support_coeff_single_mul_subset (rhs i) 1 A hW₁
  rcases Finset.mem_image.mp h2 with ⟨U₀, hU₀, rfl⟩
  exact h.mul_lt_mul A C (h.lt_rule_of_mem_support i hU₀)

/-- Termination of strict reductions: under any compatible well-founded semigroup partial order on
`FreeMonoid X`, there are no infinite `StrictRedStep` chains (`flip (StrictRedStep w rhs)` is
well-founded). -/
theorem wellFounded_flip_strictRedStep [WellFoundedLT (FreeMonoid X)] {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (hcompat : IsCompatibleSemigroupOrder w rhs) :
    WellFounded (flip (StrictRedStep w rhs)) := by
  refine Subrelation.wf (r := InvImage Multiset.IsDershowitzMannaLT
      (fun x : MonoidAlgebra R (FreeMonoid X) ↦ x.coeff.support.val)) ?_
    (InvImage.wf _ Multiset.wellFounded_isDershowitzMannaLT)
  rintro y x ⟨A, i, C, hV, rfl⟩
  classical
  have hVy : A * w i * C ∉ (elemReduce w rhs A i C x).coeff.support := by
    rw [Finsupp.mem_support_iff, not_not, elemReduce_apply, coeff_add, FunLike.coe_add,
      Pi.add_apply, coeff_erase, Finsupp.erase_same, zero_add, coeff_smul_apply]
    have hcoeff0 : (single A (1 : R) * rhs i * single C 1).coeff (A * w i * C) = 0 := by
      by_contra hne
      exact lt_irrefl (A * w i * C) (hcompat.lt_of_mem_support_mul_rhs_mul A i C
        (Finsupp.mem_support_iff.mpr hne))
    rw [hcoeff0, smul_zero]
  set s := (elemReduce w rhs A i C x).coeff.support
  set t := x.coeff.support
  refine ⟨(s ∩ t).val, (s \ t).val, (t \ s).val, ?_, ?_, ?_, ?_⟩
  · intro hempty
    have hmem : A * w i * C ∈ (t \ s).val := Finset.mem_sdiff.mpr ⟨hV, hVy⟩
    rw [hempty] at hmem
    exact Multiset.notMem_zero _ hmem
  · ext u
    rw [Multiset.count_add, Multiset.count_eq_of_nodup s.nodup,
      Multiset.count_eq_of_nodup (s ∩ t).nodup, Multiset.count_eq_of_nodup (s \ t).nodup]
    simp only [Finset.mem_val, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hus : u ∈ s <;> by_cases hut : u ∈ t <;> simp [hus, hut]
  · ext u
    rw [Multiset.count_add, Multiset.count_eq_of_nodup t.nodup,
      Multiset.count_eq_of_nodup (s ∩ t).nodup, Multiset.count_eq_of_nodup (t \ s).nodup]
    simp only [Finset.mem_val, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hus : u ∈ s <;> by_cases hut : u ∈ t <;> simp [hus, hut]
  · intro u hu
    obtain ⟨huy, hux⟩ : u ∈ s ∧ u ∉ t := Finset.mem_sdiff.mp hu
    have hux0 : x.coeff u = 0 := Finsupp.notMem_support_iff.mp hux
    have herase0 : (x.erase (A * w i * C)).coeff u = 0 := by
      rw [coeff_erase]
      by_cases huV : u = A * w i * C
      · simp [huV]
      · simpa [Finsupp.erase_ne huV] using hux0
    have hyu : (elemReduce w rhs A i C x).coeff u ≠ 0 := Finsupp.mem_support_iff.mp huy
    rw [elemReduce_apply, coeff_add, FunLike.coe_add, Pi.add_apply, herase0, zero_add,
      coeff_smul_apply] at hyu
    have hrhs_ne : (single A (1 : R) * rhs i * single C 1).coeff u ≠ 0 :=
      fun h0 ↦ hyu (by rw [h0, smul_zero])
    exact ⟨A * w i * C, Finset.mem_sdiff.mpr ⟨hV, hVy⟩,
      hcompat.lt_of_mem_support_mul_rhs_mul A i C (Finsupp.mem_support_iff.mpr hrhs_ne)⟩

/-- Under any compatible well-founded semigroup partial order, every element $a$ reduces in
finitely many steps to at least one irreducible normal form $b \in \mathrm{Irr}(S)$. -/
theorem exists_mem_irreducibleSubmodule_reducesTo [WellFoundedLT (FreeMonoid X)]
    {w : ι → FreeMonoid X} {rhs : ι → MonoidAlgebra R (FreeMonoid X)}
    (hcompat : IsCompatibleSemigroupOrder w rhs) (a : MonoidAlgebra R (FreeMonoid X)) :
    ∃ b ∈ irreducibleSubmodule R w, ReducesTo w rhs a b := by
  refine WellFounded.induction (C := fun x ↦ ∃ b ∈ irreducibleSubmodule R w, ReducesTo w rhs x b)
    (wellFounded_flip_strictRedStep hcompat) a fun x ih ↦ ?_
  by_cases hx : x ∈ irreducibleSubmodule R w
  · exact ⟨x, hx, .refl x⟩
  · rw [← not_exists_strictRedStep_iff_mem_irreducibleSubmodule (rhs := rhs), not_not] at hx
    rcases hx with ⟨y, hxy⟩
    rcases ih y hxy with ⟨b, hb, hyb⟩
    rcases hxy with ⟨A, i, C, _, rfl⟩
    exact ⟨b, hb, (ReducesTo.elemReduce w rhs A i C x).trans hyb⟩

end CompatibleOrder

section RuleSubmodules

variable {R ι X : Type*} [CommRing R]

variable (R) in
/-- The `R`-submodule $I(S)$ spanned by all two-sided multiples $A (w_i - \mathrm{rhs}_i) C$, i.e.,
the underlying `R`-submodule of the two-sided ideal generated by $\{w_i - \mathrm{rhs}_i\}$. -/
def ruleSubmodule (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) : Submodule R (MonoidAlgebra R (FreeMonoid X)) :=
  Submodule.span R {p | ∃ (A C : FreeMonoid X) (i : ι),
    p = single A 1 * (single (w i) 1 - rhs i) * single C 1}

variable (R) in
/-- Definitional unfolding of `MonoidAlgebra.ruleSubmodule`. -/
lemma ruleSubmodule_def (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) :
    ruleSubmodule R w rhs =
      Submodule.span R {p | ∃ (A C : FreeMonoid X) (i : ι),
        p = single A 1 * (single (w i) 1 - rhs i) * single C 1} := by
  rfl

/-- Every two-sided rule generator `single A 1 * (single (w i) 1 - rhs i) * single C 1` belongs
to `ruleSubmodule R w rhs`. -/
lemma mul_rule_sub_rhs_mul_mem_ruleSubmodule {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (A C : FreeMonoid X) (i : ι) :
    single A 1 * (single (w i) 1 - rhs i) * single C 1 ∈ ruleSubmodule R w rhs :=
  Submodule.subset_span ⟨A, C, i, rfl⟩

/-- Every rule difference `single (w i) 1 - rhs i` belongs to `ruleSubmodule R w rhs`. -/
lemma rule_sub_rhs_mem_ruleSubmodule {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (i : ι) :
    single (w i) 1 - rhs i ∈ ruleSubmodule R w rhs := by
  simpa [← one_def] using
    mul_rule_sub_rhs_mul_mem_ruleSubmodule (R := R) (w := w) (rhs := rhs) 1 1 i

/-- Span induction principle for `ruleSubmodule R w rhs`. -/
@[elab_as_elim]
lemma ruleSubmodule_induction {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)}
    {motive : MonoidAlgebra R (FreeMonoid X) → Prop}
    (gen : ∀ (A C : FreeMonoid X) (i : ι),
      motive (single A 1 * (single (w i) 1 - rhs i) * single C 1))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (r : R) x, motive x → motive (r • x))
    {p : MonoidAlgebra R (FreeMonoid X)} (hp : p ∈ ruleSubmodule R w rhs) : motive p :=
  Submodule.span_induction (by rintro _ ⟨A, C, i, rfl⟩; exact gen A C i) zero
    (fun x y _ _ hx hy ↦ add x y hx hy) (fun r x _ hx ↦ smul r x hx) hp

/-- `ruleSubmodule R w rhs` is closed under left multiplication in `MonoidAlgebra R (FreeMonoid X)`
(making it a left ideal). -/
theorem mul_mem_ruleSubmodule_left {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (q : MonoidAlgebra R (FreeMonoid X))
    {p : MonoidAlgebra R (FreeMonoid X)} (hp : p ∈ ruleSubmodule R w rhs) :
    q * p ∈ ruleSubmodule R w rhs := by
  induction q using MonoidAlgebra.induction_linear with
  | zero => simp
  | add q₁ q₂ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
  | single B c =>
    refine ruleSubmodule_induction (motive := fun x ↦ single B c * x ∈ ruleSubmodule R w rhs)
      (fun A C i ↦ ?_) (by simp)
      (fun x y hx hy ↦ by rw [mul_add]; exact add_mem hx hy)
      (fun r x hx ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx) hp
    have hsc : single B c = c • single B (1 : R) := by simp
    have hmul : single B c * (single A 1 * (single (w i) 1 - rhs i) * single C 1) =
        c • (single (B * A) 1 * (single (w i) 1 - rhs i) * single C 1) := by
      rw [hsc, smul_mul_assoc, ← mul_assoc, ← mul_assoc, single_mul_single, one_mul]
    rw [hmul]
    exact Submodule.smul_mem _ c (mul_rule_sub_rhs_mul_mem_ruleSubmodule (B * A) C i)

/-- `ruleSubmodule R w rhs` is closed under right multiplication in
`MonoidAlgebra R (FreeMonoid X)` (making it a two-sided ideal). -/
theorem mul_mem_ruleSubmodule_right {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} {p : MonoidAlgebra R (FreeMonoid X)}
    (hp : p ∈ ruleSubmodule R w rhs) (q : MonoidAlgebra R (FreeMonoid X)) :
    p * q ∈ ruleSubmodule R w rhs := by
  induction q using MonoidAlgebra.induction_linear with
  | zero => simp
  | add q₁ q₂ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
  | single D c =>
    refine ruleSubmodule_induction (motive := fun x ↦ x * single D c ∈ ruleSubmodule R w rhs)
      (fun A C i ↦ ?_) (by simp)
      (fun x y hx hy ↦ by rw [add_mul]; exact add_mem hx hy)
      (fun r x hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx) hp
    have hsc : single D c = c • single D (1 : R) := by simp
    have hmul : single A 1 * (single (w i) 1 - rhs i) * single C 1 * single D c =
        c • (single A 1 * (single (w i) 1 - rhs i) * single (C * D) 1) := by
      rw [hsc, mul_smul_comm, mul_assoc (single A 1 * (single (w i) 1 - rhs i)),
        single_mul_single, one_mul]
    rw [hmul]
    exact Submodule.smul_mem _ c (mul_rule_sub_rhs_mul_mem_ruleSubmodule A (C * D) i)

/-- Difference between $x$ and its elementary reduction $r_{A i C}(x)$ as an explicit multiple of
$A (w_i - \mathrm{rhs}_i) C$. -/
lemma sub_elemReduce_eq (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X))
    (A : FreeMonoid X) (i : ι) (C : FreeMonoid X) (x : MonoidAlgebra R (FreeMonoid X)) :
    x - elemReduce w rhs A i C x =
      x.coeff (A * w i * C) • (single A 1 * (single (w i) 1 - rhs i) * single C 1) := by
  rw [elemReduce_apply]
  nth_rw 1 [← erase_add_single (A * w i * C) x]
  rw [add_sub_add_left_eq_sub]
  have hsingle : single (A * w i * C) (x.coeff (A * w i * C)) =
      x.coeff (A * w i * C) • (single A 1 * single (w i) 1 * single C 1) := by
    rw [single_mul_single, single_mul_single, one_mul, one_mul, smul_single', mul_one]
  rw [hsingle, ← smul_sub, ← sub_mul, ← mul_sub]

/-- Every elementary reduction step keeps elements congruent modulo `ruleSubmodule R w rhs`. -/
lemma sub_elemReduce_mem_ruleSubmodule (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) (A : FreeMonoid X) (i : ι) (C : FreeMonoid X)
    (x : MonoidAlgebra R (FreeMonoid X)) :
    x - elemReduce w rhs A i C x ∈ ruleSubmodule R w rhs := by
  rw [sub_elemReduce_eq]
  exact Submodule.smul_mem _ _ (mul_rule_sub_rhs_mul_mem_ruleSubmodule A C i)

/-- Finite reductions preserve congruence modulo `ruleSubmodule R w rhs`. -/
lemma sub_mem_ruleSubmodule_of_reducesTo {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} {a b : MonoidAlgebra R (FreeMonoid X)}
    (hab : ReducesTo w rhs a b) : a - b ∈ ruleSubmodule R w rhs :=
  hab.tail_induction (by simp) fun x A i C _ ih ↦ by
    rw [← sub_add_sub_cancel a x (elemReduce w rhs A i C x)]
    exact add_mem ih (sub_elemReduce_mem_ruleSubmodule w rhs A i C x)

section Preorder

variable [Preorder (FreeMonoid X)]

variable (R) in
/-- The truncated `R`-submodule $I_{< W}(S)$ spanned by all $A (w_i - \mathrm{rhs}_i) C$ with
$A w_i C < W$. -/
def ruleSubmoduleLT (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X))
    (W : FreeMonoid X) : Submodule R (MonoidAlgebra R (FreeMonoid X)) :=
  Submodule.span R {p | ∃ (A C : FreeMonoid X) (i : ι),
    A * w i * C < W ∧ p = single A 1 * (single (w i) 1 - rhs i) * single C 1}

variable (R) in
/-- Definitional unfolding of `MonoidAlgebra.ruleSubmoduleLT`. -/
lemma ruleSubmoduleLT_def (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X))
    (W : FreeMonoid X) :
    ruleSubmoduleLT R w rhs W =
      Submodule.span R {p | ∃ (A C : FreeMonoid X) (i : ι),
        A * w i * C < W ∧ p = single A 1 * (single (w i) 1 - rhs i) * single C 1} := by
  rfl

/-- Every two-sided rule generator with `A * w i * C < W` belongs to
`ruleSubmoduleLT R w rhs W`. -/
lemma mul_rule_sub_rhs_mul_mem_ruleSubmoduleLT {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} {A C W : FreeMonoid X} {i : ι}
    (hW : A * w i * C < W) :
    single A 1 * (single (w i) 1 - rhs i) * single C 1 ∈ ruleSubmoduleLT R w rhs W :=
  Submodule.subset_span ⟨A, C, i, hW, rfl⟩

/-- Span induction principle for `ruleSubmoduleLT R w rhs W`. -/
@[elab_as_elim]
lemma ruleSubmoduleLT_induction {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} {W : FreeMonoid X}
    {motive : MonoidAlgebra R (FreeMonoid X) → Prop}
    (gen : ∀ (A C : FreeMonoid X) (i : ι), A * w i * C < W →
      motive (single A 1 * (single (w i) 1 - rhs i) * single C 1))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (r : R) x, motive x → motive (r • x))
    {p : MonoidAlgebra R (FreeMonoid X)} (hp : p ∈ ruleSubmoduleLT R w rhs W) : motive p :=
  Submodule.span_induction (by rintro _ ⟨A, C, i, hlt, rfl⟩; exact gen A C i hlt) zero
    (fun x y _ _ hx hy ↦ add x y hx hy) (fun r x _ hx ↦ smul r x hx) hp

/-- Monotonicity of `ruleSubmoduleLT R w rhs W` in the word bound `W`. -/
lemma ruleSubmoduleLT_mono {w : ι → FreeMonoid X} {rhs : ι → MonoidAlgebra R (FreeMonoid X)}
    {W₁ W₂ : FreeMonoid X} (h : W₁ ≤ W₂) :
    ruleSubmoduleLT R w rhs W₁ ≤ ruleSubmoduleLT R w rhs W₂ :=
  Submodule.span_mono fun _ ⟨A, C, i, hlt, hp⟩ ↦ ⟨A, C, i, hlt.trans_le h, hp⟩

/-- Every truncated rule submodule `ruleSubmoduleLT R w rhs W` is contained in
`ruleSubmodule R w rhs`. -/
lemma ruleSubmoduleLT_le_ruleSubmodule (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) (W : FreeMonoid X) :
    ruleSubmoduleLT R w rhs W ≤ ruleSubmodule R w rhs :=
  Submodule.span_mono fun _ ⟨A, C, i, _, hp⟩ ↦ ⟨A, C, i, hp⟩

end Preorder

/-- Two-sided word multiplication maps `ruleSubmoduleLT R w rhs V` into
`ruleSubmoduleLT R w rhs (D * V * E)` under a compatible semigroup partial order. -/
lemma mul_mem_ruleSubmoduleLT_of_compatible [PartialOrder (FreeMonoid X)] {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (hcompat : IsCompatibleSemigroupOrder w rhs)
    (D E : FreeMonoid X) {V : FreeMonoid X} {p : MonoidAlgebra R (FreeMonoid X)}
    (hp : p ∈ ruleSubmoduleLT R w rhs V) :
    single D 1 * p * single E 1 ∈ ruleSubmoduleLT R w rhs (D * V * E) := by
  refine ruleSubmoduleLT_induction
    (motive := fun x ↦ single D 1 * x * single E 1 ∈ ruleSubmoduleLT R w rhs (D * V * E))
    (fun A C i hlt ↦ ?_) (by simp)
    (fun x y hx hy ↦ by rw [mul_add, add_mul]; exact add_mem hx hy)
    (fun r x hx ↦ by rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ r hx) hp
  have hmul : single D (1 : R) * (single A 1 * (single (w i) 1 - rhs i) * single C 1) * single E 1 =
      single (D * A) 1 * (single (w i) 1 - rhs i) * single (C * E) 1 := by
    rw [← mul_assoc (single D 1), ← mul_assoc (single D 1), single_mul_single, one_mul,
      mul_assoc (single (D * A) 1 * (single (w i) 1 - rhs i)), single_mul_single, one_mul]
  rw [hmul]
  refine mul_rule_sub_rhs_mul_mem_ruleSubmoduleLT ?_
  simpa only [mul_assoc] using hcompat.mul_lt_mul D E hlt

end RuleSubmodules

end MonoidAlgebra

end
