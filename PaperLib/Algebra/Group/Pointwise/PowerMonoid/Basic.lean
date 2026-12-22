module

public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Defs
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Data.Set.Card

import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Arithmetic, Pairs, Divisibility, Idempotents, and Automorphism Augmentation in Power Monoids

This module develops the arithmetic and functorial theory of `ReducedPowerMonoid`,
`ReducedAddPowerMonoid`, `ReducedFinPowerMonoid`, and `ReducedFinAddPowerMonoid`: subset
monotonicity, two-element subsets (`ReducedPowerMonoid.pair`, `ReducedAddPowerMonoid.pair`) and
punctured universal sets (`ReducedPowerMonoid.punctured`, `ReducedAddPowerMonoid.punctured`),
multiplicative `Dvd` and additive left-divisibility (`ReducedAddPowerMonoid.AddDvd`), additive
idempotence (`IsAddIdempotentElem`), pushforward homomorphisms (`ReducedPowerMonoid.map`,
`ReducedAddPowerMonoid.map`) and equivalences (`ReducedPowerMonoid.congr`,
`ReducedAddPowerMonoid.congr`), and the injective canonical automorphism augmentation embeddings
(`ReducedPowerMonoid.mulAutHom`, `ReducedAddPowerMonoid.addAutHom`,
`ReducedAddPowerMonoid.mulAutHom`).

## Main declarations

- `ReducedPowerMonoid.pair`, `ReducedAddPowerMonoid.pair`, `ReducedPowerMonoid.punctured`,
  `ReducedAddPowerMonoid.punctured`: elementary two-element subsets $\{1, a\}$ / $\{0, a\}$ and
  punctured universal subsets $M \setminus \{a\}$, with cardinality characterization
  `ReducedPowerMonoid.ncard_eq_two_iff` / `ReducedAddPowerMonoid.ncard_eq_two_iff`.
- `ReducedAddPowerMonoid.AddDvd`: additive left-divisibility $\exists Z,\, X + Z = Y$ in
  $\mathcal{P}_0(M)$, paired with multiplicative `Dvd` on `ReducedPowerMonoid`, subset
  monotonicity (`ReducedPowerMonoid.left_subset_mul`, `ReducedAddPowerMonoid.left_subset_add`,
  `ReducedPowerMonoid.subset_of_dvd`, `ReducedAddPowerMonoid.subset_of_addDvd`), and cardinality
  monotonicity (`ReducedPowerMonoid.ncard_le_ncard_of_dvd`,
  `ReducedAddPowerMonoid.ncard_le_ncard_of_addDvd`).
- `IsAddIdempotentElem`: additive idempotence $x + x = x$ on a type carrying `Add`, paired
  additively with Mathlib's `IsIdempotentElem`.
- `ReducedPowerMonoid.map`, `ReducedAddPowerMonoid.map`, `ReducedPowerMonoid.congr`,
  `ReducedAddPowerMonoid.congr` (and finitary counterparts): functorial pushforward along
  homomorphisms and equivalences.
- `ReducedPowerMonoid.mulAutHom`, `ReducedAddPowerMonoid.addAutHom`,
  `ReducedAddPowerMonoid.mulAutHom` (and finitary counterparts): canonical injective automorphism
  augmentation homomorphisms.

## References

* Salvatore Tringali, Weihao Yan, *On power monoids and their automorphisms*, arXiv:2312.04439
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section PairAndPunctured

namespace ReducedPowerMonoid

variable {M : Type*} [One M]

/-- The elementary two-element subset $\{1, a\} \in \mathcal{P}_1(M)$ (reducing to $\{1\}$ when
$a = 1$). -/
@[to_additive
/-- The elementary two-element subset $\{0, a\} \in \mathcal{P}_0(M)$ (reducing to $\{0\}$ when
$a = 0$). -/]
def pair (a : M) : ReducedPowerMonoid M :=
  ⟨{1, a}, Set.mem_insert 1 {a}⟩

/-- Definitional unfolding of `ReducedPowerMonoid.pair`. -/
@[to_additive /-- Definitional unfolding of `ReducedAddPowerMonoid.pair`. -/]
lemma pair_def (a : M) : pair a = ⟨({1, a} : Set M), Set.mem_insert 1 {a}⟩ := rfl

/-- The underlying set of `ReducedPowerMonoid.pair a` is `{1, a}`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `ReducedAddPowerMonoid.pair a` is `{0, a}`. -/]
lemma coe_pair (a : M) : (pair a : Set M) = {1, a} := rfl

/-- Membership in `ReducedPowerMonoid.pair a` holds if and only if the element is `1` or `a`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `ReducedAddPowerMonoid.pair a` holds if and only if the element is `0` or
`a`. -/]
lemma mem_pair_iff {a x : M} : x ∈ pair a ↔ x = 1 ∨ x = a :=
  Set.mem_insert_iff.trans (or_congr_right Set.mem_singleton_iff)

/-- The elementary pair $\{1, 1\}$ in $\mathcal{P}_1(M)$ equals the identity element $\{1\}$. -/
@[to_additive (attr := simp, grind =)
/-- The elementary pair $\{0, 0\}$ in $\mathcal{P}_0(M)$ equals the zero element $\{0\}$. -/]
lemma pair_one : pair (1 : M) = 1 :=
  SetLike.coe_injective (Set.pair_eq_singleton 1)

/-- In $\mathcal{P}_1(M)$, the elementary pair $\{1, a\}$ equals $\{1\}$ if and only if $a = 1$. -/
@[to_additive (attr := simp, grind =)
/-- In $\mathcal{P}_0(M)$, the elementary pair $\{0, a\}$ equals $\{0\}$ if and only if $a = 0$. -/]
lemma pair_eq_one_iff {a : M} : pair a = 1 ↔ a = 1 := by
  simpa only [← SetLike.coe_set_eq, coe_pair, coe_one, ReducedFinPowerMonoid.coe_pair,
    ReducedFinPowerMonoid.coe_one] using (ReducedFinPowerMonoid.pair_eq_one_iff (a := a))

/-- For $a, b \in M$, the elementary pairs $\{1, a\}$ and $\{1, b\}$ in $\mathcal{P}_1(M)$ coincide
if and only if $a = b$. -/
@[to_additive (attr := simp, grind =)
/-- For $a, b \in M$, the elementary pairs $\{0, a\}$ and $\{0, b\}$ in $\mathcal{P}_0(M)$ coincide
if and only if $a = b$. -/]
lemma pair_inj {a b : M} : pair a = pair b ↔ a = b := by
  simpa only [← SetLike.coe_set_eq, coe_pair, ReducedFinPowerMonoid.coe_pair] using
    (ReducedFinPowerMonoid.pair_inj (a := a) (b := b))

/-- The elementary pair map `ReducedPowerMonoid.pair` is injective. -/
@[to_additive /-- The elementary pair map `ReducedAddPowerMonoid.pair` is injective. -/]
lemma pair_injective : Function.Injective (pair : M → ReducedPowerMonoid M) :=
  fun _ _ ↦ pair_inj.mp

/-- An elementary pair `{1, a}` is contained in `X` if and only if `a ∈ X`. -/
@[to_additive /-- An elementary pair `{0, a}` is contained in `X` if and only if `a ∈ X`. -/]
lemma pair_le_iff {a : M} {X : ReducedPowerMonoid M} : pair a ≤ X ↔ a ∈ X :=
  ⟨fun h ↦ h (mem_pair_iff.mpr (Or.inr rfl)), fun ha _ hx ↦ by
    rcases mem_pair_iff.mp hx with rfl | rfl; exacts [X.one_mem, ha]⟩

/-- If $a \neq 1$, then $\{1, a\}$ has exact cardinality $2$. -/
@[to_additive /-- If $a \neq 0$, then $\{0, a\}$ has exact cardinality $2$. -/]
lemma ncard_pair {a : M} (ha : a ≠ 1) : (pair a : Set M).ncard = 2 := by
  rw [coe_pair, Set.ncard_pair ha.symm]

/-- An element $X \in \mathcal{P}_1(M)$ has cardinality $2$ if and only if $X = \{1, a\}$ for some
$a \neq 1$. -/
@[to_additive
/-- An element $X \in \mathcal{P}_0(M)$ has cardinality $2$ if and only if $X = \{0, a\}$ for some
$a \neq 0$. -/]
lemma ncard_eq_two_iff {X : ReducedPowerMonoid M} :
    (X : Set M).ncard = 2 ↔ ∃ a ≠ (1 : M), X = pair a := by
  constructor
  · intro hcard
    obtain ⟨x, y, hxy, hset⟩ := Set.ncard_eq_two.mp hcard
    have h1 : (1 : M) ∈ ({x, y} : Set M) := hset ▸ X.one_mem
    rcases Set.mem_insert_iff.mp h1 with rfl | h1y
    · exact ⟨y, hxy.symm, SetLike.coe_injective hset⟩
    · rw [Set.mem_singleton_iff] at h1y
      subst h1y
      refine ⟨x, hxy, SetLike.coe_injective ?_⟩
      rw [hset, coe_pair, Set.pair_comm]
  · rintro ⟨a, ha, rfl⟩
    exact ncard_pair ha

/-- For $a \neq 1$, the punctured universal set $M \setminus \{a\} \in \mathcal{P}_1(M)$. -/
@[to_additive
/-- For $a \neq 0$, the punctured universal set $M \setminus \{a\} \in \mathcal{P}_0(M)$. -/]
def punctured (a : M) (ha : a ≠ 1) : ReducedPowerMonoid M :=
  ⟨Set.univ \ {a}, Set.mem_univ _, fun h ↦ ha (Set.mem_singleton_iff.mp h).symm⟩

/-- Definitional unfolding of `ReducedPowerMonoid.punctured`. -/
@[to_additive /-- Definitional unfolding of `ReducedAddPowerMonoid.punctured`. -/]
lemma punctured_def (a : M) (ha : a ≠ 1) :
    punctured a ha = ⟨Set.univ \ {a}, Set.mem_univ _,
      fun h ↦ ha (Set.mem_singleton_iff.mp h).symm⟩ := rfl

/-- The underlying set of `ReducedPowerMonoid.punctured a ha` is `Set.univ \ {a}`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `ReducedAddPowerMonoid.punctured a ha` is `Set.univ \ {a}`. -/]
lemma coe_punctured (a : M) (ha : a ≠ 1) :
    (punctured a ha : Set M) = Set.univ \ {a} := rfl

/-- Membership in `ReducedPowerMonoid.punctured a ha` holds if and only if the element differs
from `a`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `ReducedAddPowerMonoid.punctured a ha` holds if and only if the element differs
from `a`. -/]
lemma mem_punctured_iff {a x : M} (ha : a ≠ 1) :
    x ∈ punctured a ha ↔ x ≠ a :=
  ⟨fun h hxa ↦ h.2 (Set.mem_singleton_iff.mpr hxa),
   fun hxa ↦ ⟨Set.mem_univ x, fun hx ↦ hxa (Set.mem_singleton_iff.mp hx)⟩⟩

/-- For $a, b \in M$ with $a \neq 1$ and $b \neq 1$, the punctured universal sets
$M \setminus \{a\}$ and $M \setminus \{b\}$ in $\mathcal{P}_1(M)$ coincide if and only if
$a = b$. -/
@[to_additive (attr := simp, grind =)
/-- For $a, b \in M$ with $a \neq 0$ and $b \neq 0$, the punctured universal sets
$M \setminus \{a\}$ and $M \setminus \{b\}$ in $\mathcal{P}_0(M)$ coincide if and only if
$a = b$. -/]
lemma punctured_inj {a b : M} (ha : a ≠ 1) (hb : b ≠ 1) :
    punctured a ha = punctured b hb ↔ a = b :=
  ⟨fun h ↦ by
    by_contra hab
    exact (mem_punctured_iff hb).mp (h ▸ (mem_punctured_iff ha).mpr (Ne.symm hab)) rfl,
   fun h ↦ by subst h; rfl⟩

/-- On a finite carrier $M$, the punctured universal set $M \setminus \{a\}$ ($a \neq 1$) has
cardinality $|M| - 1$. -/
@[to_additive
/-- On a finite carrier $M$, the punctured universal set $M \setminus \{a\}$ ($a \neq 0$) has
cardinality $|M| - 1$. -/]
lemma ncard_punctured [Finite M] {a : M} (ha : a ≠ 1) :
    (punctured a ha : Set M).ncard = Nat.card M - 1 := by
  rw [coe_punctured, Set.ncard_sdiff (Set.subset_univ {a}), Set.ncard_univ, Set.ncard_singleton]

/-- On a finite nontrivial carrier $M$, an element $X \in \mathcal{P}_1(M)$ has cardinality
$|M| - 1$ if and only if $X = M \setminus \{a\}$ for some $a \neq 1$. -/
@[to_additive ncard_eq_card_sub_one_iff
/-- On a finite nontrivial carrier $M$, an element $X \in \mathcal{P}_0(M)$ has cardinality
$|M| - 1$ if and only if $X = M \setminus \{a\}$ for some $a \neq 0$. -/]
lemma ncard_eq_card_sub_one_iff [Finite M] [Nontrivial M] {X : ReducedPowerMonoid M} :
    (X : Set M).ncard = Nat.card M - 1 ↔ ∃ (a : M) (ha : a ≠ 1), X = punctured a ha := by
  constructor
  · intro hcard
    have hlt : (X : Set M).ncard < (Set.univ : Set M).ncard := by
      rw [Set.ncard_univ, hcard]
      exact Nat.sub_lt Nat.card_pos Nat.one_pos
    have hne : (X : Set M) ≠ Set.univ := fun h ↦ hlt.ne (congrArg Set.ncard h)
    obtain ⟨a, haX⟩ : ∃ a : M, a ∉ (X : Set M) := by
      by_contra! hall
      exact hne (Set.eq_univ_of_forall hall)
    have ha1 : a ≠ 1 := fun h1 ↦ haX (h1 ▸ X.one_mem)
    refine ⟨a, ha1, ?_⟩
    have hins : insert a (X : Set M) = Set.univ := by
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      rw [Set.ncard_insert_of_notMem haX, Set.ncard_univ, hcard,
        Nat.sub_add_cancel (Nat.one_le_of_lt Finite.one_lt_card)]
    ext x
    rw [mem_punctured_iff ha1]
    refine ⟨fun hx hxa ↦ haX (hxa ▸ hx), fun hxa ↦ ?_⟩
    have hxuniv : x ∈ insert a (X : Set M) := hins.symm ▸ Set.mem_univ x
    exact (Set.mem_insert_iff.mp hxuniv).resolve_left hxa
  · rintro ⟨a, ha, rfl⟩
    exact ncard_punctured ha

end ReducedPowerMonoid

end PairAndPunctured

section FinPairCarrier

namespace ReducedFinPowerMonoid

variable {M : Type*} [One M]

/-- If $a \neq 1$, then the finitary pair $\{1, a\}$ has cardinality $2$. -/
@[to_additive /-- If $a \neq 0$, then the finitary pair $\{0, a\}$ has cardinality $2$. -/]
lemma ncard_pair {a : M} (ha : a ≠ 1) : (pair a : Set M).ncard = 2 := by
  rw [coe_pair, Set.ncard_pair ha.symm]

@[to_additive]
private def toSetReduced (X : ReducedFinPowerMonoid M) : ReducedPowerMonoid M :=
    ⟨X.val, X.property.2⟩

@[to_additive]
private lemma coe_toSetReduced (X : ReducedFinPowerMonoid M) : (toSetReduced X : Set M) = X := rfl

/-- An element $X \in \mathcal{P}_{\mathrm{fin}, 1}(M)$ has cardinality $2$ if and only if
$X = \{1, a\}$ for some $a \neq 1$. -/
@[to_additive
/-- An element $X \in \mathcal{P}_{\mathrm{fin}, 0}(M)$ has cardinality $2$ if and only if
$X = \{0, a\}$ for some $a \neq 0$. -/]
lemma ncard_eq_two_iff {X : ReducedFinPowerMonoid M} :
    (X : Set M).ncard = 2 ↔ ∃ a ≠ (1 : M), X = pair a := by
  simpa only [← SetLike.coe_set_eq, coe_toSetReduced, ReducedPowerMonoid.coe_pair,
    coe_pair] using (ReducedPowerMonoid.ncard_eq_two_iff (X := toSetReduced X))

end ReducedFinPowerMonoid

end FinPairCarrier

section FinPairAlgebra

namespace ReducedFinPowerMonoid

variable {M : Type*} [MulOneClass M]

/-- Forgetting finiteness maps `ReducedFinPowerMonoid.pair a` to `ReducedPowerMonoid.pair a`. -/
@[to_additive (attr := simp, grind =) toReducedAddPowerMonoid_pair
/-- Forgetting finiteness maps `ReducedFinAddPowerMonoid.pair a` to
`ReducedAddPowerMonoid.pair a`. -/]
lemma toReducedPowerMonoid_pair (a : M) :
    toReducedPowerMonoid (pair a) = ReducedPowerMonoid.pair a := rfl

/-- On a finite carrier, `equivReducedPowerMonoid.symm` sends `ReducedPowerMonoid.pair a` to
`ReducedFinPowerMonoid.pair a`. -/
@[to_additive (attr := simp, grind =) equivReducedAddPowerMonoid_symm_pair
/-- On a finite carrier, `equivReducedAddPowerMonoid.symm` sends `ReducedAddPowerMonoid.pair a`
to `ReducedFinAddPowerMonoid.pair a`. -/]
lemma equivReducedPowerMonoid_symm_pair [Finite M] (a : M) :
    equivReducedPowerMonoid.symm (ReducedPowerMonoid.pair a) = pair a := rfl

end ReducedFinPowerMonoid

end FinPairAlgebra

section SubsetMonotonicityAndDivisibility

namespace ReducedPowerMonoid

/-- Since $1 \in Y$, every element of $X$ lies in $X \cdot Y$. -/
@[to_additive /-- Since $0 \in Y$, every element of $X$ lies in $X + Y$. -/]
lemma left_subset_mul {M : Type*} [MulOneClass M] (X Y : ReducedPowerMonoid M) :
    (X : Set M) ⊆ (X * Y : ReducedPowerMonoid M) :=
  fun x hx ↦ mem_mul.mpr ⟨x, hx, 1, Y.one_mem, mul_one x⟩

/-- Since $1 \in Y$, we have $X \le X \cdot Y$ in `ReducedPowerMonoid M`. -/
@[to_additive /-- Since $0 \in Y$, we have $X \le X + Y$ in `ReducedAddPowerMonoid M`. -/]
lemma le_mul_right {M : Type*} [MulOneClass M] (X Y : ReducedPowerMonoid M) : X ≤ X * Y :=
  left_subset_mul X Y

/-- Since $1 \in X$, every element of $Y$ lies in $X \cdot Y$. -/
@[to_additive /-- Since $0 \in X$, every element of $Y$ lies in $X + Y$. -/]
lemma right_subset_mul {M : Type*} [MulOneClass M] (X Y : ReducedPowerMonoid M) :
    (Y : Set M) ⊆ (X * Y : ReducedPowerMonoid M) :=
  fun y hy ↦ mem_mul.mpr ⟨1, X.one_mem, y, hy, one_mul y⟩

/-- Since $1 \in X$, we have $Y \le X \cdot Y$ in `ReducedPowerMonoid M`. -/
@[to_additive /-- Since $0 \in X$, we have $Y \le X + Y$ in `ReducedAddPowerMonoid M`. -/]
lemma le_mul_left {M : Type*} [MulOneClass M] (X Y : ReducedPowerMonoid M) : Y ≤ X * Y :=
  right_subset_mul X Y

/-- If $X \cdot Z = Y$ in `ReducedPowerMonoid M`, then $X \subseteq Y$. -/
@[to_additive /-- If $X + Z = Y$ in `ReducedAddPowerMonoid M`, then $X \subseteq Y$. -/]
lemma subset_of_mul_eq_left {M : Type*} [MulOneClass M] {X Y Z : ReducedPowerMonoid M}
    (h : X * Z = Y) : (X : Set M) ⊆ Y :=
  h ▸ left_subset_mul X Z

/-- If $Z \cdot X = Y$ in `ReducedPowerMonoid M`, then $X \subseteq Y$. -/
@[to_additive /-- If $Z + X = Y$ in `ReducedAddPowerMonoid M`, then $X \subseteq Y$. -/]
lemma subset_of_mul_eq_right {M : Type*} [MulOneClass M] {X Y Z : ReducedPowerMonoid M}
    (h : Z * X = Y) : (X : Set M) ⊆ Y :=
  h ▸ right_subset_mul Z X

/-- Pointwise multiplication in `ReducedPowerMonoid M` is monotone with respect to subset
inclusion in both arguments. -/
@[to_additive
/-- Pointwise addition in `ReducedAddPowerMonoid M` is monotone with respect to subset
inclusion in both arguments. -/]
lemma mul_subset_mul {M : Type*} [MulOneClass M] {X₁ X₂ Y₁ Y₂ : ReducedPowerMonoid M}
    (hX : (X₁ : Set M) ⊆ X₂) (hY : (Y₁ : Set M) ⊆ Y₂) :
    ((X₁ * Y₁ : ReducedPowerMonoid M) : Set M) ⊆ (X₂ * Y₂ : ReducedPowerMonoid M) :=
  Set.mul_subset_mul hX hY

/-- $1$-st power in `ReducedPowerMonoid` equals the element itself. -/
@[to_additive one_nsmul'
/-- $1$-fold sum in `ReducedAddPowerMonoid` equals the element itself. -/]
lemma one_pow' {M : Type*} [Monoid M] (X : ReducedPowerMonoid M) : X ^ 1 = X :=
  pow_one X

/-- $2$-nd power in `ReducedPowerMonoid` equals $X \cdot X$. -/
@[to_additive two_nsmul' /-- $2$-fold sum in `ReducedAddPowerMonoid` equals $X + X$. -/]
lemma sq' {M : Type*} [Monoid M] (X : ReducedPowerMonoid M) : X ^ 2 = X * X :=
  sq X

/-- $(n + 1)$-st power in `ReducedPowerMonoid` unfolds as $X^n \cdot X$. -/
@[to_additive
/-- $(n + 1)$-fold sum in `ReducedAddPowerMonoid` unfolds as $n \cdot X + X$. -/]
lemma pow_succ_eq_mul {M : Type*} [Monoid M] (X : ReducedPowerMonoid M) (n : ℕ) :
    X ^ (n + 1) = X ^ n * X :=
  pow_succ X n

/-- Powers in `ReducedPowerMonoid M` form an increasing chain: $X^n \subseteq X^{n+1}$. -/
@[to_additive
/-- Multiples in `ReducedAddPowerMonoid M` form an increasing chain:
$n \cdot X \subseteq (n + 1) \cdot X$. -/]
lemma subset_pow_succ {M : Type*} [Monoid M] (X : ReducedPowerMonoid M) (n : ℕ) :
    ((X ^ n : ReducedPowerMonoid M) : Set M) ⊆ (X ^ (n + 1) : ReducedPowerMonoid M) := by
  rw [pow_succ_eq_mul]
  exact left_subset_mul (X ^ n) X

/-- For every non-zero $n \in \mathbb{N}$, $X \subseteq X^n$ in `ReducedPowerMonoid M`. -/
@[to_additive
/-- For every non-zero $n \in \mathbb{N}$, $X \subseteq n \cdot X$ in
`ReducedAddPowerMonoid M`. -/]
lemma subset_pow_of_ne_zero {M : Type*} [Monoid M] (X : ReducedPowerMonoid M) {n : ℕ}
    (hn : n ≠ 0) : (X : Set M) ⊆ (X ^ n : ReducedPowerMonoid M) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  induction k with
  | zero => rw [pow_one]
  | succ k ih => exact (ih (Nat.succ_ne_zero k)).trans (subset_pow_succ X (k + 1))

/-- Multiplicative divisibility $X \mid Y$ in `ReducedPowerMonoid` implies subset inclusion
$X \subseteq Y$. -/
lemma subset_of_dvd {M : Type*} [Monoid M] {X Y : ReducedPowerMonoid M} (h : X ∣ Y) :
    (X : Set M) ⊆ Y := by obtain ⟨Z, rfl⟩ := h; exact left_subset_mul X Z

/-- Multiplicative divisibility $X \mid Y$ in `ReducedPowerMonoid` implies
$|X| \le |Y|$ on finite carriers. -/
lemma ncard_le_ncard_of_dvd {M : Type*} [Monoid M] [Finite M] {X Y : ReducedPowerMonoid M}
    (h : X ∣ Y) : (X : Set M).ncard ≤ (Y : Set M).ncard :=
  Set.ncard_le_ncard (subset_of_dvd h)

end ReducedPowerMonoid

namespace ReducedAddPowerMonoid

/-- Additive left-divisibility in `ReducedAddPowerMonoid`: `ReducedAddPowerMonoid.AddDvd` holds on
$(X, Y)$ if and only if there exists $Z \in \mathcal{P}_0(M)$ such that $X + Z = Y$. -/
def AddDvd {M : Type*} [AddZeroClass M] (X Y : ReducedAddPowerMonoid M) : Prop :=
  ∃ Z : ReducedAddPowerMonoid M, X + Z = Y

/-- Characterization of `ReducedAddPowerMonoid.AddDvd` as existence of a right summand. -/
@[simp, grind =]
lemma addDvd_iff {M : Type*} [AddZeroClass M] {X Y : ReducedAddPowerMonoid M} :
    AddDvd X Y ↔ ∃ Z : ReducedAddPowerMonoid M, X + Z = Y := Iff.rfl

/-- Additive left-divisibility in `ReducedAddPowerMonoid` is reflexive. -/
lemma addDvd_refl {M : Type*} [AddZeroClass M] (X : ReducedAddPowerMonoid M) : AddDvd X X :=
  ⟨0, add_zero X⟩

/-- The zero element $\{0\}$ additively left-divides every element of `ReducedAddPowerMonoid M`. -/
lemma zero_addDvd {M : Type*} [AddZeroClass M] (X : ReducedAddPowerMonoid M) : AddDvd 0 X :=
  ⟨X, zero_add X⟩

/-- Every element `X` additively left-divides `X + Y` in `ReducedAddPowerMonoid M`. -/
lemma addDvd_add_right {M : Type*} [AddZeroClass M] (X Y : ReducedAddPowerMonoid M) :
    AddDvd X (X + Y) :=
  ⟨Y, rfl⟩

/-- Additive left-divisibility in `ReducedAddPowerMonoid` is transitive when $M$ is an additive
monoid. -/
lemma AddDvd.trans {M : Type*} [AddMonoid M] {X Y Z : ReducedAddPowerMonoid M}
    (hXY : AddDvd X Y) (hYZ : AddDvd Y Z) : AddDvd X Z := by
  obtain ⟨U, rfl⟩ := hXY; obtain ⟨V, rfl⟩ := hYZ; exact ⟨U + V, (add_assoc X U V).symm⟩

/-- Additive left-divisibility `ReducedAddPowerMonoid.AddDvd` between $X$ and $Y$ implies subset
inclusion $X \subseteq Y$. -/
lemma subset_of_addDvd {M : Type*} [AddZeroClass M] {X Y : ReducedAddPowerMonoid M}
    (h : AddDvd X Y) : (X : Set M) ⊆ Y := by obtain ⟨Z, rfl⟩ := h; exact left_subset_add X Z

/-- Additive left-divisibility `ReducedAddPowerMonoid.AddDvd` between $X$ and $Y$ implies
$|X| \le |Y|$ when $Y$ is finite (in particular, when $M$ is finite). -/
lemma ncard_le_ncard_of_addDvd_of_finite {M : Type*} [AddZeroClass M]
    {X Y : ReducedAddPowerMonoid M} (h : AddDvd X Y) (hY : (Y : Set M).Finite) :
    (X : Set M).ncard ≤ (Y : Set M).ncard :=
  Set.ncard_le_ncard (subset_of_addDvd h) hY

/-- On a finite additive carrier $M$, `ReducedAddPowerMonoid.AddDvd` between $X$ and $Y$ implies
$|X| \le |Y|$. -/
lemma ncard_le_ncard_of_addDvd {M : Type*} [AddZeroClass M] [Finite M]
    {X Y : ReducedAddPowerMonoid M} (h : AddDvd X Y) :
    (X : Set M).ncard ≤ (Y : Set M).ncard :=
  Set.ncard_le_ncard (subset_of_addDvd h)

/-- Additive homomorphisms between reduced additive power monoids preserve
`ReducedAddPowerMonoid.AddDvd`. -/
lemma AddDvd.map {M N F : Type*} [AddZeroClass M] [AddZeroClass N] [FunLike F _ _]
    [AddHomClass F (ReducedAddPowerMonoid M) (ReducedAddPowerMonoid N)]
    {X Y : ReducedAddPowerMonoid M} (h : AddDvd X Y) (f : F) : AddDvd (f X) (f Y) := by
  obtain ⟨Z, rfl⟩ := h; exact ⟨f Z, (map_add f X Z).symm⟩

/-- Any additive equivalence $\mathcal{P}_0(M) \simeq^+ \mathcal{P}_0(N)$ preserves and reflects
`ReducedAddPowerMonoid.AddDvd`. -/
lemma addDvd_map_iff {M N : Type*} [AddZeroClass M] [AddZeroClass N]
    (f : ReducedAddPowerMonoid M ≃+ ReducedAddPowerMonoid N) {X Y : ReducedAddPowerMonoid M} :
    AddDvd (f X) (f Y) ↔ AddDvd X Y :=
  ⟨fun h ↦ by simpa only [AddEquiv.symm_apply_apply] using h.map f.symm, fun h ↦ h.map f⟩

/-- On any nontrivial `AddZeroClass` $M$, there exist distinct elements $X \neq Y$ in
`ReducedAddPowerMonoid` on $M$ satisfying `ReducedAddPowerMonoid.AddDvd`. -/
lemma exists_nontrivial_addDvd {M : Type*} [AddZeroClass M] [Nontrivial M] :
    ∃ X Y : ReducedAddPowerMonoid M, X ≠ Y ∧ AddDvd X Y := by
  obtain ⟨a, ha⟩ := exists_ne (0 : M)
  refine ⟨0, pair a, fun h ↦ ha (pair_eq_zero_iff.mp h.symm), zero_addDvd (pair a)⟩

/-- On any nontrivial `AddZeroClass` $M$, `ReducedAddPowerMonoid.AddDvd` is non-tautological. -/
lemma exists_not_addDvd {M : Type*} [AddZeroClass M] [Nontrivial M] :
    ∃ X Y : ReducedAddPowerMonoid M, ¬ AddDvd X Y := by
  obtain ⟨a, ha⟩ := exists_ne (0 : M)
  refine ⟨pair a, 0, fun h ↦ ha ?_⟩
  have hmem : a ∈ (0 : ReducedAddPowerMonoid M) :=
    subset_of_addDvd h (mem_pair_iff.mpr (Or.inr rfl))
  exact mem_zero_iff.mp hmem

end ReducedAddPowerMonoid

end SubsetMonotonicityAndDivisibility

section AdditiveIdempotents

/-- An element $a$ of a type with addition is additively idempotent if $a + a = a$. -/
def IsAddIdempotentElem {M : Type*} [Add M] (a : M) : Prop :=
  a + a = a

attribute [to_additive existing IsAddIdempotentElem] IsIdempotentElem

/-- Characterization of `IsAddIdempotentElem` as the equation $a + a = a$. -/
@[simp, grind =]
lemma isAddIdempotentElem_iff {M : Type*} [Add M] {a : M} :
    IsAddIdempotentElem a ↔ a + a = a := Iff.rfl

attribute [to_additive existing isAddIdempotentElem_iff] isIdempotentElem_iff

namespace IsAddIdempotentElem

/-- An additively idempotent element satisfies $a + a = a$. -/
lemma eq {M : Type*} [Add M] {a : M} (ha : IsAddIdempotentElem a) : a + a = a := ha

/-- In any `AddZeroClass`, the zero element `0` is additively idempotent. -/
lemma zero {M : Type*} [AddZeroClass M] : IsAddIdempotentElem (0 : M) := add_zero 0

/-- Additive homomorphisms preserve additive idempotence. -/
lemma map {M N F : Type*} [Add M] [Add N] [FunLike F M N] [AddHomClass F M N] {e : M}
    (he : IsAddIdempotentElem e) (f : F) : IsAddIdempotentElem (f e) := by
  rw [IsAddIdempotentElem, ← map_add, he.eq]

/-- Every positive natural multiple $(n + 1) \cdot a$ of an additively idempotent element equals
$a$. -/
lemma nsmul_succ_eq {M : Type*} [AddMonoid M] {a : M} (n : ℕ) (ha : IsAddIdempotentElem a) :
    (n + 1) • a = a := by
  induction n with
  | zero => exact one_nsmul a
  | succ n ih => rw [succ_nsmul, ih, ha.eq]

/-- Every non-zero natural multiple $n \cdot a$ of an additively idempotent element equals $a$. -/
lemma nsmul_eq {M : Type*} [AddMonoid M] {a : M} (ha : IsAddIdempotentElem a) {n : ℕ}
    (hn : n ≠ 0) : n • a = a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact ha.nsmul_succ_eq k

end IsAddIdempotentElem

attribute [to_additive existing] IsIdempotentElem.eq IsIdempotentElem.one IsIdempotentElem.map
  IsIdempotentElem.pow_succ_eq IsIdempotentElem.pow_eq

/-- Multiplicative equivalences preserve and reflect idempotence. -/
@[to_additive isAddIdempotentElem_equiv_iff
/-- Additive equivalences preserve and reflect additive idempotence. -/]
lemma isIdempotentElem_equiv_iff {M N : Type*} [Mul M] [Mul N] (e : M ≃* N) {a : M} :
    IsIdempotentElem (e a) ↔ IsIdempotentElem a :=
  ⟨fun h ↦ by simpa only [MulEquiv.symm_apply_apply] using h.map e.symm, fun h ↦ h.map e⟩

/-- On `ReducedAddPowerMonoid` for any nontrivial `AddZeroClass` $M$, there exists a non-zero
additively idempotent element (`ReducedAddPowerMonoid.univ`). -/
lemma exists_nontrivial_isAddIdempotentElem {M : Type*} [AddZeroClass M] [Nontrivial M] :
    ∃ X : ReducedAddPowerMonoid M, X ≠ 0 ∧ IsAddIdempotentElem X := by
  obtain ⟨a, ha⟩ := exists_ne (0 : M)
  refine ⟨ReducedAddPowerMonoid.univ, fun h ↦ ha ?_, ?_⟩
  · have hmem : a ∈ (0 : ReducedAddPowerMonoid M) := h ▸ ReducedAddPowerMonoid.mem_univ a
    exact ReducedAddPowerMonoid.mem_zero_iff.mp hmem
  · rw [isAddIdempotentElem_iff]
    exact ReducedAddPowerMonoid.ext fun x ↦
      ⟨fun _ ↦ ReducedAddPowerMonoid.mem_univ x,
       fun hx ↦ ReducedAddPowerMonoid.left_subset_add _ _ hx⟩

/-- On `ReducedAddPowerMonoid` of $\mathbb{Z}$, `IsAddIdempotentElem` is non-tautological
($\{0, 1\}$ via `ReducedAddPowerMonoid.pair` is not additively idempotent). -/
lemma exists_not_isAddIdempotentElem :
    ∃ X : ReducedAddPowerMonoid ℤ, ¬ IsAddIdempotentElem X := by
  refine ⟨ReducedAddPowerMonoid.pair 1, fun h ↦ ?_⟩
  have hmem : (2 : ℤ) ∈ ReducedAddPowerMonoid.pair (1 : ℤ) + ReducedAddPowerMonoid.pair 1 :=
    ReducedAddPowerMonoid.mem_add.mpr
      ⟨1, ReducedAddPowerMonoid.mem_pair_iff.mpr (Or.inr rfl),
       1, ReducedAddPowerMonoid.mem_pair_iff.mpr (Or.inr rfl), one_add_one_eq_two⟩
  rw [h.eq, ReducedAddPowerMonoid.mem_pair_iff] at hmem
  omega

end AdditiveIdempotents

section FunctorialityAndAugmentation

namespace ReducedPowerMonoid

/-- Pushforward monoid homomorphism $\mathcal{P}_1(\varphi) : \mathcal{P}_1(M) \to \mathcal{P}_1(N)$
along a monoid homomorphism $\varphi : M \to^* N$. -/
@[to_additive
/-- Pushforward additive monoid homomorphism
$\mathcal{P}_0(\varphi) : \mathcal{P}_0(M) \to \mathcal{P}_0(N)$ along an additive monoid
homomorphism $\varphi : M \to^+ N$. -/]
def map {M N : Type*} [MulOneClass M] [MulOneClass N] (φ : M →* N) :
    ReducedPowerMonoid M →* ReducedPowerMonoid N where
  toFun X := ⟨φ '' (X : Set M), ⟨1, X.one_mem, map_one φ⟩⟩
  map_one' := Subtype.ext (Set.image_singleton.trans (congrArg singleton (map_one φ)))
  map_mul' _ _ := Subtype.ext (Set.image_mul φ)

/-- Definitional unfolding of `ReducedPowerMonoid.map`. -/
@[to_additive /-- Definitional unfolding of `ReducedAddPowerMonoid.map`. -/]
lemma map_def {M N : Type*} [MulOneClass M] [MulOneClass N] (φ : M →* N)
    (X : ReducedPowerMonoid M) : map φ X = ⟨φ '' (X : Set M), ⟨1, X.one_mem, map_one φ⟩⟩ := rfl

/-- The underlying set of `map φ X` is the image `φ '' X`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `map φ X` is the image `φ '' X`. -/]
lemma coe_map {M N : Type*} [MulOneClass M] [MulOneClass N] (φ : M →* N)
    (X : ReducedPowerMonoid M) : (map φ X : Set N) = φ '' (X : Set M) := rfl

/-- Membership in `map φ X` holds if and only if the element is the image of some member of `X`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `map φ X` holds if and only if the element is the image of some member of
`X`. -/]
lemma mem_map {M N : Type*} [MulOneClass M] [MulOneClass N] {φ : M →* N}
    {X : ReducedPowerMonoid M} {y : N} :
    y ∈ map φ X ↔ ∃ x ∈ X, φ x = y :=
  Set.mem_image φ X y

/-- Pushing forward along the identity homomorphism $\mathrm{id}_M$ yields the identity
homomorphism on $\mathcal{P}_1(M)$. -/
@[to_additive (attr := simp, grind =)
/-- Pushing forward along the identity additive homomorphism $\mathrm{id}_M$ yields the identity
additive homomorphism on $\mathcal{P}_0(M)$. -/]
lemma map_id {M : Type*} [MulOneClass M] :
    map (MonoidHom.id M) = MonoidHom.id (ReducedPowerMonoid M) :=
  MonoidHom.ext fun _ ↦ SetLike.coe_injective (Set.image_id _)

/-- Pushing forward `X : ReducedPowerMonoid M` along the identity homomorphism fixes `X`. -/
@[to_additive
/-- Pushing forward `X : ReducedAddPowerMonoid M` along the identity additive homomorphism fixes
`X`. -/]
lemma map_id_apply {M : Type*} [MulOneClass M] (X : ReducedPowerMonoid M) :
    map (MonoidHom.id M) X = X := by rw [map_id, MonoidHom.id_apply]

/-- Pushforward on `ReducedPowerMonoid` preserves composition of monoid homomorphisms:
$\mathcal{P}_1(\psi \circ \varphi) = \mathcal{P}_1(\psi) \circ \mathcal{P}_1(\varphi)$. -/
@[to_additive (attr := simp, grind =)
/-- Pushforward on `ReducedAddPowerMonoid` preserves composition of additive monoid homomorphisms:
$\mathcal{P}_0(\psi \circ \varphi) = \mathcal{P}_0(\psi) \circ \mathcal{P}_0(\varphi)$. -/]
lemma map_comp {M N P : Type*} [MulOneClass M] [MulOneClass N] [MulOneClass P]
    (ψ : N →* P) (φ : M →* N) :
    map (ψ.comp φ) = (map ψ).comp (map φ) :=
  MonoidHom.ext fun _ ↦ SetLike.coe_injective (Set.image_image ψ φ _).symm

/-- Applied form of `ReducedPowerMonoid.map_comp`:
`map (ψ.comp φ) X = map ψ (map φ X)`. -/
@[to_additive
/-- Applied form of `ReducedAddPowerMonoid.map_comp`:
`map (ψ.comp φ) X = map ψ (map φ X)`. -/]
lemma map_comp_apply {M N P : Type*} [MulOneClass M] [MulOneClass N] [MulOneClass P]
    (ψ : N →* P) (φ : M →* N) (X : ReducedPowerMonoid M) :
    map (ψ.comp φ) X = map ψ (map φ X) := by rw [map_comp, MonoidHom.comp_apply]

/-- Pushing forward the elementary pair $\{1, a\}$ along $\varphi : M \to^* N$ yields
$\{1, \varphi(a)\}$. -/
@[to_additive (attr := simp, grind =)
/-- Pushing forward the elementary pair $\{0, a\}$ along $\varphi : M \to^+ N$ yields
$\{0, \varphi(a)\}$. -/]
lemma map_pair {M N : Type*} [MulOneClass M] [MulOneClass N] (φ : M →* N) (a : M) :
    map φ (pair a) = pair (φ a) := by
  ext y; simp only [mem_map, mem_pair_iff]
  exact ⟨by rintro ⟨_, rfl | rfl, rfl⟩; exacts [Or.inl (map_one φ), Or.inr rfl],
    by rintro (rfl | rfl); exacts [⟨1, Or.inl rfl, map_one φ⟩, ⟨a, Or.inr rfl, rfl⟩]⟩

/-- Pushforward `ReducedPowerMonoid.map φ` is monotone with respect to subset inclusion. -/
@[to_additive
/-- Pushforward `ReducedAddPowerMonoid.map φ` is monotone with respect to subset inclusion. -/]
lemma map_mono {M N : Type*} [MulOneClass M] [MulOneClass N] (φ : M →* N) :
    Monotone (map φ) :=
  fun _ _ h ↦ Set.image_mono h

/-- Functorial isomorphism $F_e : \mathcal{P}_1(M) \simeq^* \mathcal{P}_1(N)$ induced by a
multiplicative isomorphism $e : M \simeq^* N$. -/
@[to_additive
/-- Functorial additive isomorphism $F_e : \mathcal{P}_0(M) \simeq^+ \mathcal{P}_0(N)$ induced by an
additive isomorphism $e : M \simeq^+ N$. -/]
def congr {M N : Type*} [MulOneClass M] [MulOneClass N] (e : M ≃* N) :
    ReducedPowerMonoid M ≃* ReducedPowerMonoid N where
  toFun := map e.toMonoidHom
  invFun := map e.symm.toMonoidHom
  left_inv X := Subtype.ext (e.toEquiv.symm_image_image X)
  right_inv Y := Subtype.ext (e.toEquiv.image_symm_image Y)
  map_mul' := map_mul (map e.toMonoidHom)

/-- Definitional unfolding of `ReducedPowerMonoid.congr`. -/
@[to_additive /-- Definitional unfolding of `ReducedAddPowerMonoid.congr`. -/]
lemma congr_def {M N : Type*} [MulOneClass M] [MulOneClass N] (e : M ≃* N)
    (X : ReducedPowerMonoid M) : congr e X = map e.toMonoidHom X := rfl

/-- The underlying set of `congr e X` is the image `e '' X`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `congr e X` is the image `e '' X`. -/]
lemma coe_congr {M N : Type*} [MulOneClass M] [MulOneClass N] (e : M ≃* N)
    (X : ReducedPowerMonoid M) : (congr e X : Set N) = e '' (X : Set M) := rfl

/-- Membership in `congr e X` holds if and only if the element is the image of some member of
`X`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `congr e X` holds if and only if the element is the image of some member of
`X`. -/]
lemma mem_congr {M N : Type*} [MulOneClass M] [MulOneClass N] {e : M ≃* N}
    {X : ReducedPowerMonoid M} {y : N} :
    y ∈ congr e X ↔ ∃ x ∈ X, e x = y :=
  Set.mem_image e X y

/-- Augmentation of the identity isomorphism on $M$ is the identity isomorphism on
$\mathcal{P}_1(M)$. -/
@[to_additive (attr := simp, grind =)
/-- Augmentation of the identity additive isomorphism on $M$ is the identity additive isomorphism
on $\mathcal{P}_0(M)$. -/]
lemma congr_refl {M : Type*} [MulOneClass M] :
    congr (MulEquiv.refl M) = MulEquiv.refl (ReducedPowerMonoid M) :=
  MulEquiv.ext fun _ ↦ map_id_apply _

/-- The inverse of the augmentation isomorphism $F_e$ on $\mathcal{P}_1$ is $F_{e^{-1}}$. -/
@[to_additive (attr := simp, grind =)
/-- The inverse of the augmentation additive isomorphism $F_e$ on $\mathcal{P}_0$ is
$F_{e^{-1}}$. -/]
lemma congr_symm {M N : Type*} [MulOneClass M] [MulOneClass N] (e : M ≃* N) :
    (congr e).symm = congr e.symm := rfl

/-- Augmentation on `ReducedPowerMonoid` preserves composition of multiplicative equivalences. -/
@[to_additive (attr := simp, grind =)
/-- Augmentation on `ReducedAddPowerMonoid` preserves composition of additive equivalences. -/]
lemma congr_trans {M N P : Type*} [MulOneClass M] [MulOneClass N] [MulOneClass P]
    (e₁ : M ≃* N) (e₂ : N ≃* P) :
    congr (e₁.trans e₂) = (congr e₁).trans (congr e₂) :=
  MulEquiv.ext fun X ↦ map_comp_apply e₂.toMonoidHom e₁.toMonoidHom X

/-- Evaluating the augmentation isomorphism $F_e$ on $\{1, a\}$ yields $\{1, e(a)\}$. -/
@[to_additive (attr := simp, grind =)
/-- Evaluating the augmentation additive isomorphism $F_e$ on $\{0, a\}$ yields $\{0, e(a)\}$. -/]
lemma congr_pair {M N : Type*} [MulOneClass M] [MulOneClass N] (e : M ≃* N) (a : M) :
    congr e (pair a) = pair (e a) :=
  map_pair e.toMonoidHom a

/-- Augmentation along $e : M \simeq^* N$ maps the universal set `univ` to `univ`. -/
@[to_additive (attr := simp, grind =)
/-- Augmentation along $e : M \simeq^+ N$ maps the universal set `univ` to `univ`. -/]
lemma congr_univ {M N : Type*} [MulOneClass M] [MulOneClass N] (e : M ≃* N) :
    congr e univ = univ := by
  ext y; simp only [mem_congr, mem_univ, true_and, iff_true]; exact ⟨e.symm y, e.apply_symm_apply y⟩

/-- Augmentation along $e : M \simeq^* N$ maps the punctured universal set $M \setminus \{a\}$ to
$N \setminus \{e(a)\}$. -/
@[to_additive (attr := simp, grind =)
/-- Augmentation along $e : M \simeq^+ N$ maps the punctured universal set $M \setminus \{a\}$ to
$N \setminus \{e(a)\}$. -/]
lemma congr_punctured {M N : Type*} [MulOneClass M] [MulOneClass N] (e : M ≃* N)
    (a : M) (ha : a ≠ 1) :
    congr e (punctured a ha) =
      punctured (e a) (fun h ↦ ha (e.injective (h.trans (map_one e).symm))) := by
  ext y; simp only [mem_congr, mem_punctured_iff]
  exact ⟨fun ⟨_, hx, hxy⟩ heq ↦ hx (e.injective (hxy.trans heq)),
    fun hy ↦ ⟨e.symm y, fun hx ↦ hy (by rw [← hx, e.apply_symm_apply]), e.apply_symm_apply y⟩⟩

/-- Two isomorphisms $e_1, e_2 : M \simeq^* N$ induce the same isomorphism on reduced power monoids
if and only if $e_1 = e_2$. -/
@[to_additive (attr := simp, grind =)
/-- Two additive isomorphisms $e_1, e_2 : M \simeq^+ N$ induce the same additive isomorphism on
reduced additive power monoids if and only if $e_1 = e_2$. -/]
lemma congr_inj {M N : Type*} [MulOneClass M] [MulOneClass N] {e₁ e₂ : M ≃* N} :
    congr e₁ = congr e₂ ↔ e₁ = e₂ :=
  ⟨fun h ↦ MulEquiv.ext fun a ↦ pair_inj.mp (by
    simpa only [congr_pair] using DFunLike.congr_fun h (pair a)),
   fun h ↦ h ▸ rfl⟩

/-- The augmentation map `ReducedPowerMonoid.congr` is injective. -/
@[to_additive /-- The augmentation map `ReducedAddPowerMonoid.congr` is injective. -/]
lemma congr_injective {M N : Type*} [MulOneClass M] [MulOneClass N] :
    Function.Injective (congr : (M ≃* N) → ReducedPowerMonoid M ≃* ReducedPowerMonoid N) :=
  fun _ _ ↦ congr_inj.mp

/-- Canonical augmentation group homomorphism $\mathrm{Aut}(M) \to^* \mathrm{Aut}(\mathcal{P}_1(M))$
mapping each automorphism $e$ to its augmentation via `ReducedPowerMonoid.congr`. -/
@[to_additive
/-- Canonical augmentation additive group homomorphism
$\mathrm{AddAut}(M) \to^+ \mathrm{AddAut}(\mathcal{P}_0(M))$ mapping each automorphism $e$ to its
augmentation via `ReducedAddPowerMonoid.congr`. -/]
def mulAutHom {M : Type*} [MulOneClass M] :
    MulAut M →* MulAut (ReducedPowerMonoid M) where
  toFun := congr
  map_one' := congr_refl
  map_mul' e₁ e₂ := congr_trans e₂ e₁

/-- Definitional unfolding of `ReducedPowerMonoid.mulAutHom`. -/
@[to_additive /-- Definitional unfolding of `ReducedAddPowerMonoid.addAutHom`. -/]
lemma mulAutHom_def {M : Type*} [MulOneClass M] (e : MulAut M) : mulAutHom e = congr e := rfl

/-- Applying `ReducedPowerMonoid.mulAutHom e` to `X` evaluates `congr e X`. -/
@[to_additive (attr := simp, grind =)
/-- Applying `ReducedAddPowerMonoid.addAutHom e` to `X` evaluates `congr e X`. -/]
lemma mulAutHom_apply {M : Type*} [MulOneClass M] (e : MulAut M) (X : ReducedPowerMonoid M) :
    mulAutHom e X = congr e X := rfl

/-- The canonical augmentation homomorphism `ReducedPowerMonoid.mulAutHom` is injective. -/
@[to_additive
/-- The canonical augmentation homomorphism `ReducedAddPowerMonoid.addAutHom` is injective. -/]
lemma mulAutHom_injective {M : Type*} [MulOneClass M] :
    Function.Injective (mulAutHom (M := M)) :=
  congr_injective

/-- Two automorphisms have the same image under `ReducedPowerMonoid.mulAutHom` if and only if they
are equal. -/
@[to_additive (attr := simp, grind =)
/-- Two additive automorphisms have the same image under `ReducedAddPowerMonoid.addAutHom` if and
only if they are equal. -/]
lemma mulAutHom_inj {M : Type*} [MulOneClass M] {e₁ e₂ : MulAut M} :
    mulAutHom e₁ = mulAutHom e₂ ↔ e₁ = e₂ :=
  mulAutHom_injective.eq_iff

end ReducedPowerMonoid

namespace ReducedAddPowerMonoid

/-- Multiplicatively written canonical augmentation group homomorphism from `Multiplicative` of
`AddAut` on $M$ to `Multiplicative` of `AddAut` on `ReducedAddPowerMonoid`. -/
def mulAutHom {M : Type*} [AddZeroClass M] :
    Multiplicative (AddAut M) →* Multiplicative (AddAut (ReducedAddPowerMonoid M)) :=
  AddMonoidHom.toMultiplicative addAutHom

/-- Definitional unfolding of `ReducedAddPowerMonoid.mulAutHom`. -/
lemma mulAutHom_def {M : Type*} [AddZeroClass M] (e : Multiplicative (AddAut M)) :
    mulAutHom e = Multiplicative.ofAdd (congr e.toAdd) := rfl

/-- Converting `ReducedAddPowerMonoid.mulAutHom e` back to `AddAut` yields `congr e.toAdd`. -/
@[simp, grind =]
lemma toAdd_mulAutHom_apply {M : Type*} [AddZeroClass M] (e : Multiplicative (AddAut M)) :
    (mulAutHom e).toAdd = congr e.toAdd := rfl

/-- `ReducedAddPowerMonoid.mulAutHom` is injective. -/
lemma mulAutHom_injective {M : Type*} [AddZeroClass M] :
    Function.Injective (mulAutHom (M := M)) :=
  fun _ _ h ↦ Multiplicative.toAdd.injective
    (addAutHom_injective (congrArg Multiplicative.toAdd h))

/-- Two elements have the same image under `ReducedAddPowerMonoid.mulAutHom` if and only if they
are equal. -/
@[simp, grind =]
lemma mulAutHom_inj {M : Type*} [AddZeroClass M] {e₁ e₂ : Multiplicative (AddAut M)} :
    mulAutHom e₁ = mulAutHom e₂ ↔ e₁ = e₂ :=
  mulAutHom_injective.eq_iff

end ReducedAddPowerMonoid

end FunctorialityAndAugmentation

section FinFunctorialityAndAugmentation

namespace ReducedFinPowerMonoid

/-- Pushforward monoid homomorphism
$\mathcal{P}_{\mathrm{fin}, 1}(\varphi) :
  \mathcal{P}_{\mathrm{fin}, 1}(M) \to \mathcal{P}_{\mathrm{fin}, 1}(N)$
along $\varphi : M \to^* N$. -/
@[to_additive
/-- Pushforward additive monoid homomorphism
$\mathcal{P}_{\mathrm{fin}, 0}(\varphi) :
  \mathcal{P}_{\mathrm{fin}, 0}(M) \to \mathcal{P}_{\mathrm{fin}, 0}(N)$
along $\varphi : M \to^+ N$. -/]
def map {M N : Type*} [MulOneClass M] [MulOneClass N] (φ : M →* N) :
    ReducedFinPowerMonoid M →* ReducedFinPowerMonoid N where
  toFun X := ⟨φ '' (X : Set M), X.coe_finite.image φ, ⟨1, X.one_mem, map_one φ⟩⟩
  map_one' := Subtype.ext (Set.image_singleton.trans (congrArg singleton (map_one φ)))
  map_mul' _ _ := Subtype.ext (Set.image_mul φ)

/-- Definitional unfolding of `ReducedFinPowerMonoid.map`. -/
@[to_additive /-- Definitional unfolding of `ReducedFinAddPowerMonoid.map`. -/]
lemma map_def {M N : Type*} [MulOneClass M] [MulOneClass N] (φ : M →* N)
    (X : ReducedFinPowerMonoid M) :
    map φ X = ⟨φ '' (X : Set M), X.coe_finite.image φ, ⟨1, X.one_mem, map_one φ⟩⟩ := rfl

/-- The underlying set of `ReducedFinPowerMonoid.map φ X` is the image `φ '' X`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `ReducedFinAddPowerMonoid.map φ X` is the image `φ '' X`. -/]
lemma coe_map {M N : Type*} [MulOneClass M] [MulOneClass N] (φ : M →* N)
    (X : ReducedFinPowerMonoid M) :
    (map φ X : Set N) = φ '' (X : Set M) := rfl

/-- Membership in `ReducedFinPowerMonoid.map φ X` holds if and only if the element is the image
of some member of `X`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `ReducedFinAddPowerMonoid.map φ X` holds if and only if the element is the
image of some member of `X`. -/]
lemma mem_map {M N : Type*} [MulOneClass M] [MulOneClass N] {φ : M →* N}
    {X : ReducedFinPowerMonoid M} {y : N} :
    y ∈ map φ X ↔ ∃ x ∈ X, φ x = y :=
  Set.mem_image φ X y

/-- Forgetting finiteness commutes with pushforward along $\varphi : M \to^* N$. -/
@[to_additive (attr := simp, grind =) toReducedAddPowerMonoid_map
/-- Forgetting finiteness commutes with pushforward along $\varphi : M \to^+ N$. -/]
lemma toReducedPowerMonoid_map {M N : Type*} [MulOneClass M] [MulOneClass N]
    (φ : M →* N) (X : ReducedFinPowerMonoid M) :
    toReducedPowerMonoid (map φ X) = ReducedPowerMonoid.map φ (toReducedPowerMonoid X) := rfl

/-- Pushing forward along $\mathrm{id}_M$ yields the identity homomorphism on
$\mathcal{P}_{\mathrm{fin}, 1}(M)$. -/
@[to_additive (attr := simp, grind =)
/-- Pushing forward along $\mathrm{id}_M$ yields the identity additive homomorphism on
$\mathcal{P}_{\mathrm{fin}, 0}(M)$. -/]
lemma map_id {M : Type*} [MulOneClass M] :
    map (MonoidHom.id M) = MonoidHom.id (ReducedFinPowerMonoid M) :=
  MonoidHom.ext fun _ ↦ SetLike.coe_injective (Set.image_id _)

/-- Pushing forward `X : ReducedFinPowerMonoid M` along the identity homomorphism fixes `X`. -/
@[to_additive
/-- Pushing forward `X : ReducedFinAddPowerMonoid M` along the identity additive homomorphism
fixes `X`. -/]
lemma map_id_apply {M : Type*} [MulOneClass M] (X : ReducedFinPowerMonoid M) :
    map (MonoidHom.id M) X = X := by rw [map_id, MonoidHom.id_apply]

/-- Pushforward on `ReducedFinPowerMonoid` preserves composition of monoid homomorphisms:
$\mathcal{P}_{\mathrm{fin}, 1}(\psi \circ \varphi) =
  \mathcal{P}_{\mathrm{fin}, 1}(\psi) \circ \mathcal{P}_{\mathrm{fin}, 1}(\varphi)$. -/
@[to_additive (attr := simp, grind =)
/-- Pushforward on `ReducedFinAddPowerMonoid` preserves composition of additive monoid
homomorphisms: $\mathcal{P}_{\mathrm{fin}, 0}(\psi \circ \varphi) =
  \mathcal{P}_{\mathrm{fin}, 0}(\psi) \circ \mathcal{P}_{\mathrm{fin}, 0}(\varphi)$. -/]
lemma map_comp {M N P : Type*} [MulOneClass M] [MulOneClass N] [MulOneClass P]
    (ψ : N →* P) (φ : M →* N) :
    map (ψ.comp φ) = (map ψ).comp (map φ) :=
  MonoidHom.ext fun _ ↦ SetLike.coe_injective (Set.image_image ψ φ _).symm

/-- Applied form of `ReducedFinPowerMonoid.map_comp`:
`map (ψ.comp φ) X = map ψ (map φ X)`. -/
@[to_additive
/-- Applied form of `ReducedFinAddPowerMonoid.map_comp`:
`map (ψ.comp φ) X = map ψ (map φ X)`. -/]
lemma map_comp_apply {M N P : Type*} [MulOneClass M] [MulOneClass N] [MulOneClass P]
    (ψ : N →* P) (φ : M →* N) (X : ReducedFinPowerMonoid M) :
    map (ψ.comp φ) X = map ψ (map φ X) := by rw [map_comp, MonoidHom.comp_apply]

/-- Pushing forward the elementary finitary pair $\{1, a\}$ along $\varphi : M \to^* N$ yields
$\{1, \varphi(a)\}$. -/
@[to_additive (attr := simp, grind =)
/-- Pushing forward the elementary finitary pair $\{0, a\}$ along $\varphi : M \to^+ N$ yields
$\{0, \varphi(a)\}$. -/]
lemma map_pair {M N : Type*} [MulOneClass M] [MulOneClass N] (φ : M →* N) (a : M) :
    map φ (pair a) = pair (φ a) := by
  apply toReducedPowerMonoid_injective
  rw [toReducedPowerMonoid_map, toReducedPowerMonoid_pair, toReducedPowerMonoid_pair,
    ReducedPowerMonoid.map_pair]

/-- Functorial isomorphism
$F^{\mathrm{fin}}_e : \mathcal{P}_{\mathrm{fin}, 1}(M) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(N)$
induced by $e : M \simeq^* N$. -/
@[to_additive
/-- Functorial additive isomorphism
$F^{\mathrm{fin}}_e : \mathcal{P}_{\mathrm{fin}, 0}(M) \simeq^+ \mathcal{P}_{\mathrm{fin}, 0}(N)$
induced by $e : M \simeq^+ N$. -/]
def congr {M N : Type*} [MulOneClass M] [MulOneClass N] (e : M ≃* N) :
    ReducedFinPowerMonoid M ≃* ReducedFinPowerMonoid N where
  toFun := map e.toMonoidHom
  invFun := map e.symm.toMonoidHom
  left_inv X := Subtype.ext (e.toEquiv.symm_image_image X)
  right_inv Y := Subtype.ext (e.toEquiv.image_symm_image Y)
  map_mul' := map_mul (map e.toMonoidHom)

/-- Definitional unfolding of `ReducedFinPowerMonoid.congr`. -/
@[to_additive /-- Definitional unfolding of `ReducedFinAddPowerMonoid.congr`. -/]
lemma congr_def {M N : Type*} [MulOneClass M] [MulOneClass N] (e : M ≃* N)
    (X : ReducedFinPowerMonoid M) : congr e X = map e.toMonoidHom X := rfl

/-- The underlying set of `ReducedFinPowerMonoid.congr e X` is the image `e '' X`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `ReducedFinAddPowerMonoid.congr e X` is the image `e '' X`. -/]
lemma coe_congr {M N : Type*} [MulOneClass M] [MulOneClass N] (e : M ≃* N)
    (X : ReducedFinPowerMonoid M) : (congr e X : Set N) = e '' (X : Set M) := rfl

/-- Membership in `ReducedFinPowerMonoid.congr e X` holds if and only if the element is the image
of some member of `X`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `ReducedFinAddPowerMonoid.congr e X` holds if and only if the element is the
image of some member of `X`. -/]
lemma mem_congr {M N : Type*} [MulOneClass M] [MulOneClass N] {e : M ≃* N}
    {X : ReducedFinPowerMonoid M} {y : N} :
    y ∈ congr e X ↔ ∃ x ∈ X, e x = y :=
  Set.mem_image e X y

/-- Augmentation of the identity isomorphism on $M$ is the identity isomorphism on
$\mathcal{P}_{\mathrm{fin}, 1}(M)$. -/
@[to_additive (attr := simp, grind =)
/-- Augmentation of the identity additive isomorphism on $M$ is the identity additive isomorphism
on $\mathcal{P}_{\mathrm{fin}, 0}(M)$. -/]
lemma congr_refl {M : Type*} [MulOneClass M] :
    congr (MulEquiv.refl M) = MulEquiv.refl (ReducedFinPowerMonoid M) :=
  MulEquiv.ext fun _ ↦ map_id_apply _

/-- The inverse of the finitary augmentation isomorphism $F^{\mathrm{fin}}_e$ is
$F^{\mathrm{fin}}_{e^{-1}}$. -/
@[to_additive (attr := simp, grind =)
/-- The inverse of the finitary additive augmentation isomorphism $F^{\mathrm{fin}}_e$ is
$F^{\mathrm{fin}}_{e^{-1}}$. -/]
lemma congr_symm {M N : Type*} [MulOneClass M] [MulOneClass N] (e : M ≃* N) :
    (congr e).symm = congr e.symm := rfl

/-- Finitary augmentation on `ReducedFinPowerMonoid` preserves composition of multiplicative
equivalences. -/
@[to_additive (attr := simp, grind =)
/-- Finitary augmentation on `ReducedFinAddPowerMonoid` preserves composition of additive
equivalences. -/]
lemma congr_trans {M N P : Type*} [MulOneClass M] [MulOneClass N] [MulOneClass P]
    (e₁ : M ≃* N) (e₂ : N ≃* P) :
    congr (e₁.trans e₂) = (congr e₁).trans (congr e₂) :=
  MulEquiv.ext fun X ↦ map_comp_apply e₂.toMonoidHom e₁.toMonoidHom X

/-- Evaluating the finitary augmentation isomorphism $F^{\mathrm{fin}}_e$ on $\{1, a\}$ yields
$\{1, e(a)\}$. -/
@[to_additive (attr := simp, grind =)
/-- Evaluating the finitary additive augmentation isomorphism $F^{\mathrm{fin}}_e$ on $\{0, a\}$
yields $\{0, e(a)\}$. -/]
lemma congr_pair {M N : Type*} [MulOneClass M] [MulOneClass N] (e : M ≃* N) (a : M) :
    congr e (pair a) = pair (e a) :=
  map_pair e.toMonoidHom a

/-- Two isomorphisms $e_1, e_2 : M \simeq^* N$ induce the same isomorphism on finitary reduced
power monoids if and only if $e_1 = e_2$. -/
@[to_additive (attr := simp, grind =)
/-- Two additive isomorphisms $e_1, e_2 : M \simeq^+ N$ induce the same additive isomorphism on
finitary reduced additive power monoids if and only if $e_1 = e_2$. -/]
lemma congr_inj {M N : Type*} [MulOneClass M] [MulOneClass N] {e₁ e₂ : M ≃* N} :
    congr e₁ = congr e₂ ↔ e₁ = e₂ :=
  ⟨fun h ↦ MulEquiv.ext fun a ↦ pair_inj.mp (by
    simpa only [congr_pair] using DFunLike.congr_fun h (pair a)),
   fun h ↦ h ▸ rfl⟩

/-- The finitary augmentation map `ReducedFinPowerMonoid.congr` is injective. -/
@[to_additive /-- The finitary augmentation map `ReducedFinAddPowerMonoid.congr` is injective. -/]
lemma congr_injective {M N : Type*} [MulOneClass M] [MulOneClass N] :
    Function.Injective (congr : (M ≃* N) → ReducedFinPowerMonoid M ≃* ReducedFinPowerMonoid N) :=
  fun _ _ ↦ congr_inj.mp

/-- Canonical augmentation group homomorphism
$\mathrm{Aut}(M) \to^* \mathrm{Aut}(\mathcal{P}_{\mathrm{fin}, 1}(M))$. -/
@[to_additive
/-- Canonical augmentation additive group homomorphism
$\mathrm{AddAut}(M) \to^+ \mathrm{AddAut}(\mathcal{P}_{\mathrm{fin}, 0}(M))$. -/]
def mulAutHom {M : Type*} [MulOneClass M] :
    MulAut M →* MulAut (ReducedFinPowerMonoid M) where
  toFun := congr
  map_one' := congr_refl
  map_mul' e₁ e₂ := congr_trans e₂ e₁

/-- Definitional unfolding of `ReducedFinPowerMonoid.mulAutHom`. -/
@[to_additive /-- Definitional unfolding of `ReducedFinAddPowerMonoid.addAutHom`. -/]
lemma mulAutHom_def {M : Type*} [MulOneClass M] (e : MulAut M) : mulAutHom e = congr e := rfl

/-- Applying `ReducedFinPowerMonoid.mulAutHom e` to `X` evaluates `congr e X`. -/
@[to_additive (attr := simp, grind =)
/-- Applying `ReducedFinAddPowerMonoid.addAutHom e` to `X` evaluates `congr e X`. -/]
lemma mulAutHom_apply {M : Type*} [MulOneClass M] (e : MulAut M) (X : ReducedFinPowerMonoid M) :
    mulAutHom e X = congr e X := rfl

/-- The finitary augmentation homomorphism `ReducedFinPowerMonoid.mulAutHom` is injective. -/
@[to_additive
/-- The finitary augmentation homomorphism `ReducedFinAddPowerMonoid.addAutHom` is injective. -/]
lemma mulAutHom_injective {M : Type*} [MulOneClass M] :
    Function.Injective (mulAutHom (M := M)) :=
  congr_injective

/-- Two automorphisms have the same image under `ReducedFinPowerMonoid.mulAutHom` if and only if
they are equal. -/
@[to_additive (attr := simp, grind =)
/-- Two additive automorphisms have the same image under `ReducedFinAddPowerMonoid.addAutHom` if
and only if they are equal. -/]
lemma mulAutHom_inj {M : Type*} [MulOneClass M] {e₁ e₂ : MulAut M} :
    mulAutHom e₁ = mulAutHom e₂ ↔ e₁ = e₂ :=
  mulAutHom_injective.eq_iff

end ReducedFinPowerMonoid

namespace ReducedFinAddPowerMonoid

/-- Multiplicatively written finitary canonical augmentation group homomorphism from
`Multiplicative` of `AddAut` on $M$ to `Multiplicative` of `AddAut` on
`ReducedFinAddPowerMonoid`. -/
def mulAutHom {M : Type*} [AddZeroClass M] :
    Multiplicative (AddAut M) →* Multiplicative (AddAut (ReducedFinAddPowerMonoid M)) :=
  AddMonoidHom.toMultiplicative addAutHom

/-- Definitional unfolding of `ReducedFinAddPowerMonoid.mulAutHom`. -/
lemma mulAutHom_def {M : Type*} [AddZeroClass M] (e : Multiplicative (AddAut M)) :
    mulAutHom e = Multiplicative.ofAdd (congr e.toAdd) := rfl

/-- Converting `ReducedFinAddPowerMonoid.mulAutHom e` back to `AddAut` yields `congr e.toAdd`. -/
@[simp, grind =]
lemma toAdd_mulAutHom_apply {M : Type*} [AddZeroClass M] (e : Multiplicative (AddAut M)) :
    (mulAutHom e).toAdd = congr e.toAdd := rfl

/-- `ReducedFinAddPowerMonoid.mulAutHom` is injective. -/
lemma mulAutHom_injective {M : Type*} [AddZeroClass M] :
    Function.Injective (mulAutHom (M := M)) :=
  fun _ _ h ↦ Multiplicative.toAdd.injective
    (addAutHom_injective (congrArg Multiplicative.toAdd h))

/-- Two elements have the same image under `ReducedFinAddPowerMonoid.mulAutHom` if and only if
they are equal. -/
@[simp, grind =]
lemma mulAutHom_inj {M : Type*} [AddZeroClass M] {e₁ e₂ : Multiplicative (AddAut M)} :
    mulAutHom e₁ = mulAutHom e₂ ↔ e₁ = e₂ :=
  mulAutHom_injective.eq_iff

end ReducedFinAddPowerMonoid

end FinFunctorialityAndAugmentation
