module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Additive Maps, Polyadditive Maps, and Hybrid-Tuple Telescoping

This module formalizes additive maps (`PaperLib.IsAdditiveMap`), $n$-ary polyadditive maps
(`PaperLib.IsPolyadditiveMap`), stagewise partial hybrid tuples (`PaperLib.partialHybridTuple`),
difference hybrid tuples (`PaperLib.hybridTuple`), promotion of additive maps between additive
groups to bundled additive monoid homomorphisms, coordinate zero, negation, subtraction, and
scalar-multiple identities for polyadditive maps, non-Abelian additive-subgroup difference closure
across hybrid tuples, the telescoping difference identity over Abelian target groups, and concrete
positive and negative witnesses on $\mathbb{Z}$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.IsAdditiveMap`: binary additivity predicate $f(a + b) = f(a) + f(b)$.
- `PaperLib.IsPolyadditiveMap`: coordinatewise additivity predicate for $n$-ary maps
  $(\mathrm{Fin}\;n \to A) \to B$.
- `PaperLib.partialHybridTuple`: stage-$k$ tuple interpolating from $c$ ($k = 0$) to $a$ ($k = n$).
- `PaperLib.hybridTuple`: tuple with entries $a_j$ ($j < i$), $c_i - a_i$ ($j = i$), and $c_j$
  ($j > i$).
- `PaperLib.IsAdditiveMap.toAddMonoidHom`: canonical `AddMonoidHom` associated to an additive map
  between additive groups.

## Main results

- `PaperLib.isAdditiveMap_const_of_add_self`, `PaperLib.isPolyadditiveMap_const_of_add_self`,
  `PaperLib.isAdditiveMap_zero`, `PaperLib.isPolyadditiveMap_zero`,
  `PaperLib.AddMonoidHom.isAdditiveMap`: constant idempotent, zero, and homomorphism instances.
- `PaperLib.IsAdditiveMap.map_zero`, `PaperLib.IsAdditiveMap.map_neg`,
  `PaperLib.IsAdditiveMap.map_sub`, `PaperLib.IsAdditiveMap.map_nsmul`,
  `PaperLib.IsAdditiveMap.map_zsmul`: group and scalar-multiple identities for additive maps.
- `PaperLib.IsPolyadditiveMap.add`, `PaperLib.IsPolyadditiveMap.neg`,
  `PaperLib.IsPolyadditiveMap.sub`, `PaperLib.IsPolyadditiveMap.map_update_zero`,
  `PaperLib.IsPolyadditiveMap.map_eq_zero_of_eq_zero`, `PaperLib.IsPolyadditiveMap.map_update_neg`,
  `PaperLib.IsPolyadditiveMap.map_update_sub`, `PaperLib.IsPolyadditiveMap.map_update_nsmul`,
  `PaperLib.IsPolyadditiveMap.map_update_zsmul`: algebraic closure and coordinatewise identities for
  polyadditive maps.
- `PaperLib.IsPolyadditiveMap.map_hybridTuple_eq_sub`,
  `PaperLib.IsPolyadditiveMap.map_sub_mem_of_hybridTuple_mem`: non-Abelian subgroup difference
  closure deducing $f(c) - f(a) \in H$ from $\forall i,\; f(\mathrm{hybridTuple}\;a\;c\;i) \in H$.
- `PaperLib.IsPolyadditiveMap.map_sub_eq_sum_hybridTuple`: Abelian telescoping difference identity
  $f(c) - f(a) = \sum_i f(\mathrm{hybridTuple}\;a\;c\;i)$.
- `PaperLib.isPolyadditiveMap_mul_pair`, `PaperLib.mul_pair_int_ne_zero`,
  `PaperLib.exists_isPolyadditiveMap_nontrivial`, `PaperLib.isPolyadditiveMap_two_mul_eval_zero`,
  `PaperLib.two_mul_eval_zero_int_ne_zero`, `PaperLib.exists_isPolyadditiveMap_one_nontrivial`:
  nonzero binary and unary polyadditive witnesses on $\mathbb{Z}$.

## References

- P. J. Higgins, *Groups with multiple operators*, Proceedings of the London Mathematical
  Society (3) **6** (1956), 366--416, `doi:10.1112/plms/s3-6.3.366`.
- Stanley Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in
  Mathematics, Springer-Verlag, New York, 1981, `doi:10.1007/978-1-4613-8130-3`.

## Tags

additive map, polyadditive map, hybrid tuple, telescoping identity, omega-group
-/

public section

namespace PaperLib

section AdditiveMapsAdd

variable {A B : Type*} [Add A] [Add B]

/-- A map $f \colon A \to B$ between types with addition is *additive* if
$f(a + b) = f(a) + f(b)$ for all $a, b \in A$. -/
@[expose] def IsAdditiveMap (f : A → B) : Prop := ∀ a b : A, f (a + b) = f a + f b

/-- Definitional equality for `IsAdditiveMap`. -/
lemma isAdditiveMap_def (f : A → B) :
    IsAdditiveMap f = ∀ a b : A, f (a + b) = f a + f b := rfl

/-- Logical characterization of `IsAdditiveMap`. -/
@[grind =] lemma isAdditiveMap_iff {f : A → B} :
    IsAdditiveMap f ↔ ∀ a b : A, f (a + b) = f a + f b := Iff.rfl

namespace IsAdditiveMap

/-- The identity map on any type with addition is an additive map. -/
lemma id : IsAdditiveMap (_root_.id : A → A) := fun _ _ ↦ rfl

/-- The composite $g \circ f$ of additive maps $f \colon A \to B$ and $g \colon B \to C$ is an
additive map. -/
lemma comp {C : Type*} [Add C] {g : B → C} {f : A → B}
    (hg : IsAdditiveMap g) (hf : IsAdditiveMap f) : IsAdditiveMap (g ∘ f) :=
  fun a b ↦ by simp only [Function.comp_apply, hf a b, hg (f a) (f b)]

end IsAdditiveMap

/-- An $n$-ary map $f \colon (\mathrm{Fin}\;n \to A) \to B$ is *polyadditive* if it is additive in
each coordinate separately. -/
@[expose] def IsPolyadditiveMap {n : ℕ} (f : (Fin n → A) → B) : Prop :=
  ∀ (i : Fin n) (a : Fin n → A) (x y : A),
    f (Function.update a i (x + y)) = f (Function.update a i x) + f (Function.update a i y)

/-- Definitional equality for `IsPolyadditiveMap`. -/
lemma isPolyadditiveMap_def {n : ℕ} (f : (Fin n → A) → B) :
    IsPolyadditiveMap f = ∀ (i : Fin n) (a : Fin n → A) (x y : A),
      f (Function.update a i (x + y)) = f (Function.update a i x) + f (Function.update a i y) :=
  rfl

/-- Logical characterization of `IsPolyadditiveMap`. -/
@[grind =] lemma isPolyadditiveMap_iff {n : ℕ} {f : (Fin n → A) → B} :
    IsPolyadditiveMap f ↔ ∀ (i : Fin n) (a : Fin n → A) (x y : A),
      f (Function.update a i (x + y)) = f (Function.update a i x) + f (Function.update a i y) :=
  Iff.rfl

namespace IsPolyadditiveMap

/-- Fixing all coordinates except $i$, a polyadditive map is additive in coordinate $i$. -/
lemma isAdditiveMap_update {n : ℕ} {f : (Fin n → A) → B}
    (hf : IsPolyadditiveMap f) (i : Fin n) (a : Fin n → A) :
    IsAdditiveMap (fun x ↦ f (Function.update a i x)) := fun x y ↦ hf i a x y

/-- Post-composing a polyadditive map with an additive map yields a polyadditive map. -/
lemma comp_isAdditiveMap {n : ℕ} {C : Type*} [Add C] {g : B → C} {f : (Fin n → A) → B}
    (hg : IsAdditiveMap g) (hf : IsPolyadditiveMap f) : IsPolyadditiveMap (g ∘ f) :=
  fun i a x y ↦ by
    simp only [Function.comp_apply, hf i a x y]
    exact hg _ _

end IsPolyadditiveMap

end AdditiveMapsAdd

section PolyadditiveClosure

/-- Pointwise sum of two polyadditive maps into an additive commutative semigroup is
polyadditive. -/
lemma IsPolyadditiveMap.add {n : ℕ} {A B : Type*} [Add A] [AddCommSemigroup B]
    {f g : (Fin n → A) → B} (hf : IsPolyadditiveMap f) (hg : IsPolyadditiveMap g) :
    IsPolyadditiveMap (f + g) :=
  fun i a x y ↦ by
    simp only [Pi.add_apply, hf i a x y, hg i a x y, add_add_add_comm]

/-- Pointwise negation of a polyadditive map into an Abelian group is polyadditive. -/
lemma IsPolyadditiveMap.neg {n : ℕ} {A B : Type*} [Add A] [AddCommGroup B]
    {f : (Fin n → A) → B} (hf : IsPolyadditiveMap f) :
    IsPolyadditiveMap (-f) :=
  fun i a x y ↦ by
    simp only [Pi.neg_apply, hf i a x y, neg_add]

/-- Pointwise difference of two polyadditive maps into an Abelian group is polyadditive. -/
lemma IsPolyadditiveMap.sub {n : ℕ} {A B : Type*} [Add A] [AddCommGroup B]
    {f g : (Fin n → A) → B} (hf : IsPolyadditiveMap f) (hg : IsPolyadditiveMap g) :
    IsPolyadditiveMap (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

end PolyadditiveClosure

section HybridTuples

variable {n : ℕ} {A : Type*}

/-- The $k$-th stage partial hybrid tuple between $a$ and $c$, with entry $a_j$ for $j < k$ and
$c_j$ for $j \ge k$. -/
@[expose] def partialHybridTuple (a c : Fin n → A) (k : ℕ) (j : Fin n) : A :=
  if (j : ℕ) < k then a j else c j

/-- Definitional equality for `partialHybridTuple`. -/
lemma partialHybridTuple_def (a c : Fin n → A) (k : ℕ) (j : Fin n) :
    partialHybridTuple a c k j = if (j : ℕ) < k then a j else c j := rfl

/-- Below the threshold $k$, `partialHybridTuple a c k` agrees with $a$. -/
lemma partialHybridTuple_apply_lt (a c : Fin n → A) {k : ℕ} {j : Fin n} (h : (j : ℕ) < k) :
    partialHybridTuple a c k j = a j := by
  simp only [partialHybridTuple_def, h, ↓reduceIte]

/-- At or above the threshold $k$, `partialHybridTuple a c k` agrees with $c$. -/
lemma partialHybridTuple_apply_ge (a c : Fin n → A) {k : ℕ} {j : Fin n} (h : k ≤ (j : ℕ)) :
    partialHybridTuple a c k j = c j := by
  simp only [partialHybridTuple_def, not_lt_of_ge h, ↓reduceIte]

/-- At stage $k = 0$, the partial hybrid tuple between $a$ and $c$ equals $c$. -/
@[simp, grind =] lemma partialHybridTuple_zero (a c : Fin n → A) :
    partialHybridTuple a c 0 = c := by
  ext j
  simp only [partialHybridTuple_def, Nat.not_lt_zero, ↓reduceIte]

/-- At stage $k = n$, the partial hybrid tuple between $a$ and $c$ equals $a$. -/
@[simp, grind =] lemma partialHybridTuple_self (a c : Fin n → A) :
    partialHybridTuple a c n = a := by
  ext j
  simp only [partialHybridTuple_def, j.isLt, ↓reduceIte]

/-- Updating coordinate $i$ of `partialHybridTuple a c (i + 1)` with $c_i$ yields
`partialHybridTuple a c i`. -/
lemma update_partialHybridTuple_right (a c : Fin n → A) (i : Fin n) :
    Function.update (partialHybridTuple a c ((i : ℕ) + 1)) i (c i) = partialHybridTuple a c i := by
  ext j
  rcases eq_or_ne j i with rfl | hne
  · rw [Function.update_self, partialHybridTuple_apply_ge a c le_rfl]
  · rw [Function.update_of_ne hne]
    simp only [partialHybridTuple_def]
    have hne_val : (j : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne hne
    have hiff : ((j : ℕ) < (i : ℕ) + 1) ↔ ((j : ℕ) < (i : ℕ)) := by omega
    simp only [hiff]

/-- Updating coordinate $i$ of `partialHybridTuple a c (i + 1)` with $a_i$ leaves it unchanged. -/
lemma update_partialHybridTuple_left (a c : Fin n → A) (i : Fin n) :
    Function.update (partialHybridTuple a c ((i : ℕ) + 1)) i (a i) =
      partialHybridTuple a c ((i : ℕ) + 1) := by
  ext j
  rcases eq_or_ne j i with rfl | hne
  · rw [Function.update_self, partialHybridTuple_apply_lt a c (Nat.lt_succ_self _)]
  · rw [Function.update_of_ne hne]

end HybridTuples

section SubHybridTuples

variable {n : ℕ} {A : Type*} [Sub A]

/-- Given $a, c \colon \mathrm{Fin}\;n \to A$ and $i \in \mathrm{Fin}\;n$, the *hybrid tuple*
`hybridTuple a c i` has $j$-th entry $a_j$ for $j < i$, $c_i - a_i$ for $j = i$, and $c_j$ for
$j > i$. -/
@[expose] def hybridTuple (a c : Fin n → A) (i : Fin n) (j : Fin n) : A :=
  if j < i then a j else if j = i then c i - a i else c j

/-- Definitional equality for `hybridTuple`. -/
lemma hybridTuple_def (a c : Fin n → A) (i j : Fin n) :
    hybridTuple a c i j = if j < i then a j else if j = i then c i - a i else c j := rfl

/-- Below coordinate $i$, `hybridTuple a c i` agrees with $a$. -/
@[simp, grind =] lemma hybridTuple_apply_lt (a c : Fin n → A) {i j : Fin n} (h : j < i) :
    hybridTuple a c i j = a j := by simp only [hybridTuple_def, h, ↓reduceIte]

/-- At coordinate $i$, `hybridTuple a c i` takes the difference $c_i - a_i$. -/
@[simp, grind =] lemma hybridTuple_apply_self (a c : Fin n → A) (i : Fin n) :
    hybridTuple a c i i = c i - a i := by
  simp only [hybridTuple_def, lt_self_iff_false, ↓reduceIte]

/-- Above coordinate $i$, `hybridTuple a c i` agrees with $c$. -/
@[simp, grind =] lemma hybridTuple_apply_gt (a c : Fin n → A) {i j : Fin n} (h : i < j) :
    hybridTuple a c i j = c j := by
  simp only [hybridTuple_def, not_lt_of_gt h, ↓reduceIte, ne_of_gt h]

/-- Updating coordinate $i$ of `hybridTuple a c i` with $c_i - a_i$ leaves it unchanged. -/
@[simp, grind =] lemma update_hybridTuple_self (a c : Fin n → A) (i : Fin n) :
    Function.update (hybridTuple a c i) i (c i - a i) = hybridTuple a c i := by
  rw [← hybridTuple_apply_self a c i, Function.update_eq_self]

/-- Updating coordinate $i$ of `partialHybridTuple a c (i + 1)` with $c_i - a_i$ yields
`hybridTuple a c i`. -/
lemma update_partialHybridTuple_sub (a c : Fin n → A) (i : Fin n) :
    Function.update (partialHybridTuple a c ((i : ℕ) + 1)) i (c i - a i) = hybridTuple a c i := by
  ext j
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · rw [Function.update_of_ne (ne_of_lt hlt), hybridTuple_apply_lt a c hlt]
    exact partialHybridTuple_apply_lt a c (Nat.lt_succ_of_lt hlt)
  · simp only [Function.update_self, hybridTuple_apply_self]
  · have hge : (i : ℕ) + 1 ≤ (j : ℕ) := hgt
    rw [Function.update_of_ne (ne_of_gt hgt), hybridTuple_apply_gt a c hgt]
    exact partialHybridTuple_apply_ge a c hge

end SubHybridTuples

section AdditiveMapsZero

/-- If $b_0 \in B$ satisfies $b_0 + b_0 = b_0$, the constant map $a \mapsto b_0$ from $A$ to $B$ is
an additive map. -/
lemma isAdditiveMap_const_of_add_self {A B : Type*} [Add A] [Add B] {b₀ : B}
    (hb₀ : b₀ + b₀ = b₀) : IsAdditiveMap (fun _ : A ↦ b₀) :=
  fun _ _ ↦ hb₀.symm

/-- If $b_0 \in B$ satisfies $b_0 + b_0 = b_0$, the constant map $a \mapsto b_0$ on $n$-tuples is
polyadditive. -/
lemma isPolyadditiveMap_const_of_add_self {n : ℕ} {A B : Type*} [Add A] [Add B] {b₀ : B}
    (hb₀ : b₀ + b₀ = b₀) : IsPolyadditiveMap (fun _ : Fin n → A ↦ b₀) :=
  fun _ _ _ _ ↦ hb₀.symm

/-- If $B$ is an `AddZeroClass`, the constant zero map $a \mapsto 0$ from $A$ to $B$ is an
additive map. -/
lemma isAdditiveMap_zero {A B : Type*} [Add A] [AddZeroClass B] :
    IsAdditiveMap (fun _ : A ↦ (0 : B)) :=
  isAdditiveMap_const_of_add_self (add_zero 0)

/-- If $B$ is an `AddZeroClass`, the constant zero map on $n$-tuples is polyadditive. -/
lemma isPolyadditiveMap_zero {n : ℕ} {A B : Type*} [Add A] [AddZeroClass B] :
    IsPolyadditiveMap (fun _ : Fin n → A ↦ (0 : B)) :=
  isPolyadditiveMap_const_of_add_self (add_zero 0)

/-- Every bundled additive monoid homomorphism $f \colon A \to+ B$ is an additive map. -/
lemma AddMonoidHom.isAdditiveMap {A B : Type*} [AddZeroClass A] [AddZeroClass B]
    (f : A →+ B) : IsAdditiveMap f :=
  f.map_add

end AdditiveMapsZero

section AdditiveMapsAddGroup

variable {A B : Type*} [AddGroup A] [AddGroup B]

namespace IsAdditiveMap

/-- An additive map between additive groups maps `0` to `0`. -/
lemma map_zero {f : A → B} (hf : IsAdditiveMap f) : f 0 = 0 := by
  have h : f 0 + f 0 = f 0 + 0 := by rw [← hf 0 0, add_zero, add_zero]
  exact add_left_cancel h

/-- An additive map between additive groups commutes with negation. -/
lemma map_neg {f : A → B} (hf : IsAdditiveMap f) (x : A) :
    f (-x) = -f x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hf (-x) x, neg_add_cancel, hf.map_zero]

/-- An additive map between additive groups commutes with subtraction. -/
lemma map_sub {f : A → B} (hf : IsAdditiveMap f) (x y : A) :
    f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, hf x (-y), hf.map_neg y, ← sub_eq_add_neg]

/-- An additive map between additive groups commutes with natural-number scalar multiples. -/
lemma map_nsmul {f : A → B} (hf : IsAdditiveMap f) (n : ℕ) (x : A) :
    f (n • x) = n • f x := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, hf.map_zero]
  | succ n ih => rw [succ_nsmul, succ_nsmul, hf, ih]

/-- An additive map between additive groups commutes with integer scalar multiples. -/
lemma map_zsmul {f : A → B} (hf : IsAdditiveMap f) (k : ℤ) (x : A) :
    f (k • x) = k • f x := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, natCast_zsmul, hf.map_nsmul]
  | negSucc n =>
    rw [negSucc_zsmul, negSucc_zsmul, hf.map_neg, hf.map_nsmul]

/-- Promote an additive map between additive groups to a bundled `AddMonoidHom`. -/
@[expose] def toAddMonoidHom {f : A → B} (hf : IsAdditiveMap f) : A →+ B where
  toFun := f
  map_zero' := hf.map_zero
  map_add' := hf

/-- Definitional equality for `IsAdditiveMap.toAddMonoidHom`. -/
lemma toAddMonoidHom_def {f : A → B} (hf : IsAdditiveMap f) :
    hf.toAddMonoidHom = { toFun := f, map_zero' := hf.map_zero, map_add' := hf } := rfl

/-- Applying `IsAdditiveMap.toAddMonoidHom` evaluates the underlying function. -/
@[simp, grind =] lemma toAddMonoidHom_apply {f : A → B}
    (hf : IsAdditiveMap f) (x : A) : hf.toAddMonoidHom x = f x := rfl

end IsAdditiveMap

namespace IsPolyadditiveMap

/-- Updating coordinate $i$ of a polyadditive map between additive groups with $0$ gives $0$. -/
lemma map_update_zero {n : ℕ} {f : (Fin n → A) → B}
    (hf : IsPolyadditiveMap f) (i : Fin n) (a : Fin n → A) :
    f (Function.update a i 0) = 0 := (hf.isAdditiveMap_update i a).map_zero

/-- If a tuple $a$ has $a_i = 0$ at coordinate $i$, any polyadditive map vanishes at $a$. -/
lemma map_eq_zero_of_eq_zero {n : ℕ} {f : (Fin n → A) → B}
    (hf : IsPolyadditiveMap f) {a : Fin n → A} (i : Fin n) (hi : a i = 0) : f a = 0 := by
  have hup : Function.update a i 0 = a := by rw [← hi, Function.update_eq_self]
  rw [← hup]
  exact hf.map_update_zero i a

/-- Updating coordinate $i$ of a polyadditive map with $-x$ negates the output. -/
lemma map_update_neg {n : ℕ} {f : (Fin n → A) → B}
    (hf : IsPolyadditiveMap f) (i : Fin n) (a : Fin n → A) (x : A) :
    f (Function.update a i (-x)) = -f (Function.update a i x) :=
  (hf.isAdditiveMap_update i a).map_neg x

/-- Updating coordinate $i$ of a polyadditive map with $x - y$ subtracts the outputs. -/
lemma map_update_sub {n : ℕ} {f : (Fin n → A) → B}
    (hf : IsPolyadditiveMap f) (i : Fin n) (a : Fin n → A) (x y : A) :
    f (Function.update a i (x - y)) = f (Function.update a i x) - f (Function.update a i y) :=
  (hf.isAdditiveMap_update i a).map_sub x y

/-- Updating coordinate $i$ of a polyadditive map with $m \bullet x$ scales the output by
$m \in \mathbb{N}$. -/
lemma map_update_nsmul {n : ℕ} {f : (Fin n → A) → B}
    (hf : IsPolyadditiveMap f) (i : Fin n) (a : Fin n → A) (m : ℕ) (x : A) :
    f (Function.update a i (m • x)) = m • f (Function.update a i x) :=
  (hf.isAdditiveMap_update i a).map_nsmul m x

/-- Updating coordinate $i$ of a polyadditive map with $k \bullet x$ scales the output by
$k \in \mathbb{Z}$. -/
lemma map_update_zsmul {n : ℕ} {f : (Fin n → A) → B}
    (hf : IsPolyadditiveMap f) (i : Fin n) (a : Fin n → A) (k : ℤ) (x : A) :
    f (Function.update a i (k • x)) = k • f (Function.update a i x) :=
  (hf.isAdditiveMap_update i a).map_zsmul k x

/-- Evaluating a polyadditive map at `hybridTuple a c i` yields the consecutive stage
difference. -/
lemma map_hybridTuple_eq_sub {n : ℕ} {f : (Fin n → A) → B}
    (hf : IsPolyadditiveMap f) (a c : Fin n → A) (i : Fin n) :
    f (hybridTuple a c i) =
      f (partialHybridTuple a c i) - f (partialHybridTuple a c ((i : ℕ) + 1)) := by
  rw [← update_partialHybridTuple_sub a c i, hf.map_update_sub,
    update_partialHybridTuple_right, update_partialHybridTuple_left]

private lemma map_partialHybridTuple_zero_sub_mem {n : ℕ} {S : Type*} [SetLike S B]
    [AddSubgroupClass S B] (H : S) {f : (Fin n → A) → B} (hf : IsPolyadditiveMap f)
    {a c : Fin n → A} (hmem : ∀ i : Fin n, f (hybridTuple a c i) ∈ H) :
    ∀ k : ℕ, k ≤ n → f (partialHybridTuple a c 0) - f (partialHybridTuple a c k) ∈ H
  | 0, _ => by
    rw [sub_self]
    exact zero_mem H
  | k + 1, hk => by
    let i : Fin n := ⟨k, hk⟩
    rw [← sub_add_sub_cancel (f (partialHybridTuple a c 0)) (f (partialHybridTuple a c k))
      (f (partialHybridTuple a c (k + 1)))]
    refine add_mem (map_partialHybridTuple_zero_sub_mem H hf hmem k (Nat.le_of_succ_le hk)) ?_
    change f (partialHybridTuple a c i) - f (partialHybridTuple a c ((i : ℕ) + 1)) ∈ H
    rw [← hf.map_hybridTuple_eq_sub a c i]
    exact hmem i

/-- **Non-Abelian subgroup difference closure for polyadditive maps**: for any polyadditive map
$f \colon (\mathrm{Fin}\;n \to A) \to B$ between (not necessarily commutative) additive groups and
any additive subgroup $H$ of $B$, if $f(\mathrm{hybridTuple}\;a\;c\;i) \in H$ for every coordinate
$i$, then $f(c) - f(a) \in H$. -/
theorem map_sub_mem_of_hybridTuple_mem {n : ℕ} {S : Type*} [SetLike S B] [AddSubgroupClass S B]
    (H : S) {f : (Fin n → A) → B} (hf : IsPolyadditiveMap f) {a c : Fin n → A}
    (hmem : ∀ i : Fin n, f (hybridTuple a c i) ∈ H) :
    f c - f a ∈ H := by
  have h := map_partialHybridTuple_zero_sub_mem H hf hmem n le_rfl
  rwa [partialHybridTuple_zero, partialHybridTuple_self] at h

end IsPolyadditiveMap

end AdditiveMapsAddGroup

section PolyadditiveTelescoping

variable {n : ℕ} {A B : Type*} [AddGroup A] [AddCommGroup B]

namespace IsPolyadditiveMap

/-- **Telescoping difference identity for polyadditive maps**: for any polyadditive map
$f \colon (\mathrm{Fin}\;n \to A) \to B$ into an Abelian group $B$ and tuples $a, c$,
$f(c) - f(a) = \sum_{i \in \mathrm{Fin}\;n} f(\mathrm{hybridTuple}\;a\;c\;i)$. -/
theorem map_sub_eq_sum_hybridTuple {f : (Fin n → A) → B}
    (hf : IsPolyadditiveMap f) (a c : Fin n → A) :
    f c - f a = ∑ i : Fin n, f (hybridTuple a c i) := by
  simp_rw [hf.map_hybridTuple_eq_sub]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ f (partialHybridTuple a c k) - f (partialHybridTuple a c (k + 1))) n,
    Finset.sum_range_sub' (fun k ↦ f (partialHybridTuple a c k)) n,
    partialHybridTuple_zero, partialHybridTuple_self]

end IsPolyadditiveMap

end PolyadditiveTelescoping

section PolyadditiveWitnesses

/-- Left multiplication by $2$, $x \mapsto 2x$, on any non-associative semiring is an additive
map. -/
lemma isAdditiveMap_two_mul {R : Type*} [NonAssocSemiring R] :
    IsAdditiveMap (fun x : R ↦ 2 * x) :=
  fun a b ↦ mul_add 2 a b

/-- Doubling $x \mapsto 2x$ on $\mathbb{Z}$ is not the identity map since $2 \cdot 1 \ne 1$. -/
lemma IsAdditiveMap.two_mul_int_ne_id : (fun x : ℤ ↦ 2 * x) ≠ _root_.id := by
  intro h
  have h1 : (2 : ℤ) * 1 = 1 := congr_fun h 1
  omega

/-- Concrete satisfiability witness for `IsAdditiveMap` on the nontrivial additive group
$\mathbb{Z}$ via the non-identity doubling map $x \mapsto 2x$. -/
lemma exists_isAdditiveMap_nontrivial :
    ∃ (A : Type) (_ : Nontrivial A) (_ : AddGroup A) (f : {f : A → A // f ≠ id}),
      IsAdditiveMap f.val :=
  ⟨ℤ, inferInstance, inferInstance, ⟨fun x ↦ 2 * x, IsAdditiveMap.two_mul_int_ne_id⟩,
    isAdditiveMap_two_mul⟩

/-- The unit shift $x \mapsto x + 1$ on $\mathbb{Z}$ is not an additive map. -/
lemma not_isAdditiveMap_add_one_int : ¬ IsAdditiveMap (fun x : ℤ ↦ x + 1) := by
  intro h
  have h0 : (0 : ℤ) + 0 + 1 = (0 + 1) + (0 + 1) := h 0 0
  omega

/-- Concrete non-tautology witness for `IsAdditiveMap` on the nontrivial additive group
$\mathbb{Z}$. -/
lemma exists_not_isAdditiveMap :
    ∃ (A : Type) (_ : Nontrivial A) (_ : AddGroup A) (f : A → A), ¬ IsAdditiveMap f :=
  ⟨ℤ, inferInstance, inferInstance, fun x ↦ x + 1, not_isAdditiveMap_add_one_int⟩

/-- Multiplication `(a 0) * (a 1)` on a non-unital non-associative ring is polyadditive. -/
lemma isPolyadditiveMap_mul_pair {A : Type*} [NonUnitalNonAssocRing A] :
    IsPolyadditiveMap (fun a : Fin 2 → A ↦ a 0 * a 1) := by
  intro i a x y
  fin_cases i
  · simp [add_mul]
  · simp [mul_add]

/-- Binary multiplication `(a 0) * (a 1)` on $\mathbb{Z}^2$ is not the zero map since
$1 \cdot 1 \ne 0$. -/
lemma mul_pair_int_ne_zero : (fun a : Fin 2 → ℤ ↦ a 0 * a 1) ≠ 0 := by
  intro h
  have h1 : (1 : ℤ) * 1 = 0 := congr_fun h (fun _ ↦ 1)
  omega

/-- Concrete satisfiability witness for `IsPolyadditiveMap` on the nontrivial Abelian group
$\mathbb{Z}$ via the nonzero binary multiplication map $(a_0, a_1) \mapsto a_0 a_1$. -/
lemma exists_isPolyadditiveMap_nontrivial :
    ∃ (A : Type) (_ : Nontrivial A) (_ : AddCommGroup A)
      (f : {f : (Fin 2 → A) → A // f ≠ 0}), IsPolyadditiveMap f.val :=
  ⟨ℤ, inferInstance, inferInstance, ⟨fun a ↦ a 0 * a 1, mul_pair_int_ne_zero⟩,
    isPolyadditiveMap_mul_pair⟩

/-- Left multiplication of coordinate $0$ by $2$, $a \mapsto 2 a_0$, on $1$-tuples over a
non-associative semiring is polyadditive. -/
lemma isPolyadditiveMap_two_mul_eval_zero {R : Type*} [NonAssocSemiring R] :
    IsPolyadditiveMap (fun a : Fin 1 → R ↦ 2 * a 0) := by
  intro i a x y
  fin_cases i
  simp [mul_add]

/-- Doubling coordinate $0$, $a \mapsto 2 a_0$, on $\mathbb{Z}^1$ is not the zero map since
$2 \cdot 1 \ne 0$. -/
lemma two_mul_eval_zero_int_ne_zero : (fun a : Fin 1 → ℤ ↦ 2 * a 0) ≠ 0 := by
  intro h
  have h1 : (2 : ℤ) * 1 = 0 := congr_fun h (fun _ ↦ 1)
  omega

/-- Concrete unary-arity satisfiability witness for `IsPolyadditiveMap` on the nontrivial Abelian
group $\mathbb{Z}$ via the nonzero map $a \mapsto 2 a_0$. -/
lemma exists_isPolyadditiveMap_one_nontrivial :
    ∃ (A : Type) (_ : Nontrivial A) (_ : AddCommGroup A)
      (f : {f : (Fin 1 → A) → A // f ≠ 0}), IsPolyadditiveMap f.val :=
  ⟨ℤ, inferInstance, inferInstance, ⟨fun a ↦ 2 * a 0, two_mul_eval_zero_int_ne_zero⟩,
    isPolyadditiveMap_two_mul_eval_zero⟩

/-- The constant map $a \mapsto 1$ on $\mathbb{Z}^1$ is not polyadditive. -/
lemma not_isPolyadditiveMap_const_one_int :
    ¬ IsPolyadditiveMap (fun _ : Fin 1 → ℤ ↦ (1 : ℤ)) := by
  intro h
  have h0 : (1 : ℤ) = 1 + 1 := h 0 (fun _ ↦ 0) 0 0
  omega

/-- Concrete non-tautology witness for `IsPolyadditiveMap` on $\mathbb{Z}^1$. -/
lemma exists_not_isPolyadditiveMap : ∃ (A : Type) (_ : Nontrivial A) (_ : AddCommGroup A)
    (f : (Fin 1 → A) → A), ¬ IsPolyadditiveMap f :=
  ⟨ℤ, inferInstance, inferInstance, fun _ ↦ 1, not_isPolyadditiveMap_const_one_int⟩

/-- The constant map $a \mapsto 1$ on $\mathbb{Z}^2$ is not polyadditive. -/
lemma not_isPolyadditiveMap_const_one_two_int :
    ¬ IsPolyadditiveMap (fun _ : Fin 2 → ℤ ↦ (1 : ℤ)) := by
  intro h
  have h0 : (1 : ℤ) = 1 + 1 := h 0 (fun _ ↦ 0) 0 0
  omega

/-- Concrete binary-arity non-tautology witness for `IsPolyadditiveMap` on $\mathbb{Z}^2$. -/
lemma exists_not_isPolyadditiveMap_two : ∃ (A : Type) (_ : Nontrivial A) (_ : AddCommGroup A)
    (f : (Fin 2 → A) → A), ¬ IsPolyadditiveMap f :=
  ⟨ℤ, inferInstance, inferInstance, fun _ ↦ 1, not_isPolyadditiveMap_const_one_two_int⟩

end PolyadditiveWitnesses

end PaperLib
