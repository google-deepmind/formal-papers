module

public import PaperLib.Algebra.Hyperstructure.Hyperideal
public import PaperLib.Algebra.Hyperstructure.Localization
public import PaperLib.Algebra.Hyperstructure.Product
public import Mathlib.Data.Finset.Defs

import Mathlib.Data.Finset.Image

/-!
# Hyperideal Operations, Multiplicative Structure, Primary Hyperideals, and Idempotents

This module develops the structural algebra of two-sided hyperideals in Krasner hyperrings on top
of `PaperLib.Algebra.Hyperstructure.Hyperideal`,
`PaperLib.Algebra.Hyperstructure.Localization`, and
`PaperLib.Algebra.Hyperstructure.Product`:

1. **Lattice union lemma**: `Hyperideal.le_or_le_of_le_union` and
   `Hyperideal.eq_or_eq_of_eq_union` over any `NonUnitalKrasnerHyperring`.
2. **Multiplicative monoid structure**: `Semigroup (Hyperideal R)`, `Monoid (Hyperideal R)`
   with `1 = ⊤` over unital `KrasnerHyperring`s, `CommMonoid (Hyperideal R)` over
   `CommKrasnerHyperring`s, and power monotonicity, stabilization, and square-inclusion APIs.
3. **Principal and finitely generated hyperideals**: `Hyperideal.FG`, `Hyperideal.FG.sup`,
   `Hyperideal.FG.map`, `Hyperideal.FG.mul`, and single-generator characterization
   `Hyperideal.mem_span_singleton_iff` in commutative Krasner hyperrings.
4. **Colon hyperideals and annihilators**: `Hyperideal.colon`, `Hyperideal.colonElem`, and
   `Hyperideal.ann`, together with Galois, monotonicity, and product-absorption identities.
5. **Radicals and primary hyperideals**: finite-hypersum binomial power closure,
   `Hyperideal.radical_comap`, `Hyperideal.IsPrimary`, elementwise primality
   `Hyperideal.isPrime_iff_mem`, and primality of the radical of a primary hyperideal.
6. **Product hyperideals and quotient correspondence**: `Hyperideal.prod`, factor decomposition
   `Hyperideal.eq_prod`, product powers `Hyperideal.prod_pow`, and the lattice correspondence
   `Hyperideal.quotientOrderIso`.
7. **Nakayama's idempotent lemma and Peirce decomposition**:
   `Hyperideal.exists_idempotent_eq_span_of_fg_of_mul_self`, orthogonal idempotent complements
   `CommKrasnerHyperring.exists_unique_orthogonal_idempotent`, induced hyperrings
   `CommKrasnerHyperring.idempotentSpanHyperring`, and `CommKrasnerHyperring.peirceEquiv` under
   single-valued hyperaddition.

## Main declarations
- `Hyperideal.le_or_le_of_le_union`, `Hyperideal.eq_or_eq_of_eq_union`: union avoidance for
  hyperideals.
- `Hyperideal.instSemigroup`, `Hyperideal.instMonoid`, `Hyperideal.instCommMonoid`,
  `Hyperideal.one_eq_top`, `Hyperideal.pow_eq_of_pow_two_eq_pow_three`: multiplicative monoid
  and power calculus on `Hyperideal R`.
- `Hyperideal.FG`, `Hyperideal.FG.mul`, `Hyperideal.mem_span_singleton_iff`,
  `Hyperideal.coe_span_singleton`: finite generation and principal hyperideals.
- `Hyperideal.colon`, `Hyperideal.colonElem`, `Hyperideal.ann`: colon hyperideals and
  annihilators.
- `Hyperideal.mem_radical_iff_of_ne_top`, `Hyperideal.radical_comap`, `Hyperideal.IsPrimary`,
  `Hyperideal.isPrime_iff_mem`, `Hyperideal.IsPrimary.isPrime_radical`: radical pullbacks and
  primary hyperideals.
- `Hyperideal.prod`, `Hyperideal.eq_prod`, `Hyperideal.prod_pow`, `Hyperideal.quotientOrderIso`:
  product hyperideals and the quotient correspondence theorem.
- `Hyperideal.exists_idempotent_eq_span_of_fg_of_mul_self`,
  `CommKrasnerHyperring.exists_unique_orthogonal_idempotent`,
  `CommKrasnerHyperring.idempotentSpanHyperring`, `CommKrasnerHyperring.peirceEquiv`:
  idempotent generation of finitely generated idempotent hyperideals and Peirce splitting.

## References

* Elif Kaya, Melis Bolat, Serkan Onar, Bayram Ali Ersoy, Kostaq Hila, *$\phi$-$\delta$-Primary
  Hyperideals in Krasner Hyperrings*, arXiv:2111.02501 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

/-! ### Section 1: Lattice Union Lemmas -/

namespace Hyperideal

section Union
variable {R : Type*} [NonUnitalKrasnerHyperring R]

/-- If a hyperideal `I` is contained in the set-theoretic union of two hyperideals `J₁` and `J₂`,
then `I ≤ J₁` or `I ≤ J₂`. -/
theorem le_or_le_of_le_union {I J₁ J₂ : Hyperideal R}
    (h : (I : Set R) ⊆ (J₁ : Set R) ∪ (J₂ : Set R)) : I ≤ J₁ ∨ I ≤ J₂ := by
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨h1, h2⟩ := hnot
  have hex1 : ∃ a ∈ I, a ∉ J₁ := by
    by_contra hall
    push Not at hall
    exact h1 hall
  have hex2 : ∃ b ∈ I, b ∉ J₂ := by
    by_contra hall
    push Not at hall
    exact h2 hall
  obtain ⟨a, haI, ha1⟩ := hex1
  obtain ⟨b, hbI, hb2⟩ := hex2
  have ha2 : a ∈ J₂ := (h haI).resolve_left ha1
  have hb1 : b ∈ J₁ := (h hbI).resolve_right hb2
  obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty a b
  rcases h (I.hadd_subset haI hbI hz) with hz1 | hz2
  · exact ha1 (J₁.hadd_subset hz1 (J₁.neg_mem hb1) (Polygroup.mem_hadd_rev hz).1)
  · exact hb2 (J₂.hadd_subset (J₂.neg_mem ha2) hz2 (Polygroup.mem_hadd_rev hz).2)

/-- If a hyperideal `I` equals the set-theoretic union of two hyperideals `J₁` and `J₂`, then
`I = J₁` or `I = J₂`. -/
theorem eq_or_eq_of_eq_union {I J₁ J₂ : Hyperideal R}
    (h : (I : Set R) = (J₁ : Set R) ∪ (J₂ : Set R)) : I = J₁ ∨ I = J₂ := by
  have h1 : J₁ ≤ I := fun x hx ↦ by rw [← SetLike.mem_coe, h]; exact .inl hx
  have h2 : J₂ ≤ I := fun x hx ↦ by rw [← SetLike.mem_coe, h]; exact .inr hx
  exact (le_or_le_of_le_union h.subset).imp (fun hle ↦ le_antisymm hle h1)
    (fun hle ↦ le_antisymm hle h2)

end Union

/-! ### Section 2: Multiplicative Semigroup and Monoid Structure -/

section MultiplicativeNonUnital
variable {R : Type*} [NonUnitalKrasnerHyperring R] {I J K : Hyperideal R}

/-- If `a ∈ I` and `b ∈ J`, then `a * b ∈ I * J`. -/
theorem mul_mem_mul {a b : R} (ha : a ∈ I) (hb : b ∈ J) : a * b ∈ I * J :=
  ⟨[(a, b)], List.cons_ne_nil _ _, fun p hp ↦ by
      rw [List.mem_singleton] at hp
      subst hp
      exact ⟨ha, hb⟩, by simp⟩

/-- Inclusion `I * J ≤ K` is equivalent to closure under pairwise products `a * b ∈ K`. -/
theorem mul_le : I * J ≤ K ↔ ∀ a ∈ I, ∀ b ∈ J, a * b ∈ K := by
  refine ⟨fun h a ha b hb ↦ h (mul_mem_mul ha hb), fun h x hx ↦ ?_⟩
  rcases hx with ⟨l, _, hl, hxl⟩
  refine K.haddList_subset (fun y hy ↦ ?_) hxl
  rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
  exact h p.1 (hl p hp).1 p.2 (hl p hp).2

/-- Any finite-list hypersum of pairwise products from `I × J` is contained in `I * J`. -/
theorem haddList_mul_subset_mul {l : List (R × R)} (hl : ∀ p ∈ l, p.1 ∈ I ∧ p.2 ∈ J) :
    haddList (l.map fun p ↦ p.1 * p.2) ⊆ (I * J : Set R) :=
  (I * J).haddList_subset fun y hy ↦ by
    rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
    exact mul_mem_mul (hl p hp).1 (hl p hp).2

/-- Monotonicity of hyperideal multiplication on the left. -/
theorem mul_mono_left (h : I ≤ J) : I * K ≤ J * K :=
  mul_mono h le_rfl

/-- Monotonicity of hyperideal multiplication on the right. -/
theorem mul_mono_right (h : J ≤ K) : I * J ≤ I * K :=
  mul_mono le_rfl h

/-- Associativity of hyperideal multiplication in any non-unital Krasner hyperring. -/
protected theorem mul_assoc (I J K : Hyperideal R) : I * J * K = I * (J * K) := by
  refine le_antisymm (mul_le.mpr fun x hx c hc ↦ ?_) (mul_le.mpr fun a ha y hy ↦ ?_)
  · rcases hx with ⟨l, _, hl, hxl⟩
    have hmul : x * c ∈ haddList ((l.map fun p ↦ p.1 * p.2).map (· * c)) :=
      NonUnitalKrasnerHyperring.image_mul_right_haddList _ c ▸ ⟨x, hxl, rfl⟩
    rw [List.map_map] at hmul
    have hmap : ((· * c) ∘ fun p : R × R ↦ p.1 * p.2) = fun p ↦ p.1 * (p.2 * c) := by
      ext p
      exact mul_assoc p.1 p.2 c
    rw [hmap] at hmul
    refine (I * (J * K)).haddList_subset (fun z hz ↦ ?_) hmul
    rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
    exact mul_mem_mul (hl p hp).1 (mul_mem_mul (hl p hp).2 hc)
  · rcases hy with ⟨l, _, hl, hyl⟩
    have hmul : a * y ∈ haddList ((l.map fun p ↦ p.1 * p.2).map (a * ·)) :=
      NonUnitalKrasnerHyperring.image_mul_left_haddList a _ ▸ ⟨y, hyl, rfl⟩
    rw [List.map_map] at hmul
    have hmap : ((a * ·) ∘ fun p : R × R ↦ p.1 * p.2) = fun p ↦ (a * p.1) * p.2 := by
      ext p
      exact (mul_assoc a p.1 p.2).symm
    rw [hmap] at hmul
    refine ((I * J) * K).haddList_subset (fun z hz ↦ ?_) hmul
    rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
    exact mul_mem_mul (mul_mem_mul ha (hl p hp).1) (hl p hp).2

/-- Semigroup structure on `Hyperideal R` over any non-unital Krasner hyperring. -/
instance instSemigroup : Semigroup (Hyperideal R) where
  mul_assoc := Hyperideal.mul_assoc

/-- Hyperideal multiplication distributes on the left over binary supremum `⊔`. -/
theorem mul_sup (I J K : Hyperideal R) : I * (J ⊔ K) = I * J ⊔ I * K := by
  refine le_antisymm (mul_le.mpr fun a ha y hy ↦ ?_)
    (sup_le (mul_mono_right le_sup_left) (mul_mono_right le_sup_right))
  rcases mem_sup_iff.mp hy with ⟨b, hb, c, hc, hybc⟩
  have hmem : a * y ∈ HyperAdd.hadd (a * b) (a * c) :=
    NonUnitalKrasnerHyperring.mul_hadd a b c ▸ ⟨y, hybc, rfl⟩
  exact mem_sup_iff.mpr ⟨a * b, mul_mem_mul ha hb, a * c, mul_mem_mul ha hc, hmem⟩

/-- Hyperideal multiplication distributes on the right over binary supremum `⊔`. -/
theorem sup_mul (I J K : Hyperideal R) : (I ⊔ J) * K = I * K ⊔ J * K := by
  refine le_antisymm (mul_le.mpr fun x hx c hc ↦ ?_)
    (sup_le (mul_mono_left le_sup_left) (mul_mono_left le_sup_right))
  rcases mem_sup_iff.mp hx with ⟨a, ha, b, hb, hxab⟩
  have hmem : x * c ∈ HyperAdd.hadd (a * c) (b * c) :=
    NonUnitalKrasnerHyperring.hadd_mul a b c ▸ ⟨x, hxab, rfl⟩
  exact mem_sup_iff.mpr ⟨a * c, mul_mem_mul ha hc, b * c, mul_mem_mul hb hc, hmem⟩

end MultiplicativeNonUnital

section MultiplicativeUnital
variable {R : Type*} [KrasnerHyperring R] {I J : Hyperideal R}

/-- Multiplicative identity `1 = ⊤` on `Hyperideal R` in a unital Krasner hyperring. -/
instance instOne : One (Hyperideal R) := ⟨⊤⟩

/-- Definitional identification `(1 : Hyperideal R) = ⊤`. -/
@[simp, grind =] theorem one_eq_top : (1 : Hyperideal R) = ⊤ := rfl

/-- Left unit law `⊤ * I = I` in a unital Krasner hyperring. -/
protected theorem top_mul (I : Hyperideal R) : ⊤ * I = I :=
  le_antisymm mul_le_right fun x hx ↦ one_mul x ▸ mul_mem_mul trivial hx

/-- Right unit law `I * ⊤ = I` in a unital Krasner hyperring. -/
protected theorem mul_top (I : Hyperideal R) : I * ⊤ = I :=
  le_antisymm mul_le_left fun x hx ↦ mul_one x ▸ mul_mem_mul hx trivial

/-- Multiplicative monoid structure on `Hyperideal R` in a unital Krasner hyperring. -/
instance instMonoid : Monoid (Hyperideal R) where
  one_mul := Hyperideal.top_mul
  mul_one := Hyperideal.mul_top

/-- Zeroth power of a hyperideal is `⊤`. -/
protected theorem pow_zero (I : Hyperideal R) : I ^ 0 = ⊤ :=
  _root_.pow_zero I ▸ one_eq_top

/-- First power of a hyperideal equals itself. -/
protected theorem pow_one (I : Hyperideal R) : I ^ 1 = I :=
  _root_.pow_one I

/-- Successor formula `I ^ (n + 1) = I ^ n * I`. -/
protected theorem pow_succ (I : Hyperideal R) (n : ℕ) : I ^ (n + 1) = I ^ n * I :=
  _root_.pow_succ I n

/-- Left-factor successor formula `I ^ (n + 1) = I * I ^ n`. -/
protected theorem pow_succ' (I : Hyperideal R) (n : ℕ) : I ^ (n + 1) = I * I ^ n :=
  _root_.pow_succ' I n

/-- Membership of powers: `x ∈ I → x ^ n ∈ I ^ n`. -/
theorem pow_mem_pow {x : R} (hx : x ∈ I) (n : ℕ) : x ^ n ∈ I ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [_root_.pow_succ, _root_.pow_succ]
    exact mul_mem_mul ih hx

/-- Descending power chain: `m ≤ n → I ^ n ≤ I ^ m`. -/
theorem pow_le_pow_of_le_left {m n : ℕ} (h : m ≤ n) (I : Hyperideal R) : I ^ n ≤ I ^ m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Hyperideal.pow_succ]
    exact mul_le_left.trans ih

/-- Monotonicity of hyperideal powers in the base hyperideal. -/
theorem pow_mono {I J : Hyperideal R} (h : I ≤ J) (n : ℕ) : I ^ n ≤ J ^ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Hyperideal.pow_succ, Hyperideal.pow_succ]
    exact mul_mono ih h

/-- Every positive power `I ^ n` (`n ≠ 0`) is contained in `I`. -/
theorem pow_le_self {n : ℕ} (hn : n ≠ 0) (I : Hyperideal R) : I ^ n ≤ I :=
  (pow_le_pow_of_le_left (Nat.pos_of_ne_zero hn) I).trans_eq (Hyperideal.pow_one I)

/-- Stabilization of powers: if `I ^ 2 = I ^ 3`, then `I ^ n = I ^ 2` for all `n ≥ 2`. -/
theorem pow_eq_of_pow_two_eq_pow_three (h : I ^ 2 = I ^ 3) {n : ℕ} (hn : 2 ≤ n) :
    I ^ n = I ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, Hyperideal.pow_succ, ih (Nat.le_add_right 2 k), ← Hyperideal.pow_succ, ← h]

/-- Membership characterization for the square `I ^ 2` of a hyperideal. -/
theorem mem_pow_two_iff {x : R} :
    x ∈ I ^ 2 ↔ ∃ l : List (R × R),
      (∀ p ∈ l, p.1 ∈ I ∧ p.2 ∈ I) ∧ x ∈ haddList (l.map fun p ↦ p.1 * p.2) := by
  rw [sq, mem_mul_iff_exists_list]

/-- Every finite-list hypersum of pairwise products from `I` lies in `I ^ 2`. -/
theorem haddList_mul_subset_pow {l : List (R × R)} (hl : ∀ p ∈ l, p.1 ∈ I ∧ p.2 ∈ I) :
    haddList (l.map fun p ↦ p.1 * p.2) ⊆ ((I ^ 2 : Hyperideal R) : Set R) := by
  rw [sq]
  exact haddList_mul_subset_mul hl

/-- Criterion for `I ^ 2 ≤ J`: it suffices that every pairwise product `a * b` (`a, b ∈ I`)
belongs to `J`. -/
theorem pow_two_le_of_mul_mem (h : ∀ a ∈ I, ∀ b ∈ I, a * b ∈ J) : I ^ 2 ≤ J := by
  rw [sq]
  exact mul_le.mpr h

/-- Equivalence `I ^ 2 ≤ J ↔ ∀ a ∈ I, ∀ b ∈ I, a * b ∈ J`. -/
theorem pow_two_le_iff : I ^ 2 ≤ J ↔ ∀ a ∈ I, ∀ b ∈ I, a * b ∈ J := by
  rw [sq]
  exact mul_le

end MultiplicativeUnital

section MultiplicativeComm
variable {R : Type*} [CommKrasnerHyperring R]

/-- Commutativity of hyperideal multiplication in a commutative Krasner hyperring. -/
protected theorem mul_comm (I J : Hyperideal R) : I * J = J * I :=
  le_antisymm (mul_le.mpr fun a ha b hb ↦ mul_comm a b ▸ mul_mem_mul hb ha)
    (mul_le.mpr fun b hb a ha ↦ mul_comm b a ▸ mul_mem_mul ha hb)

/-- Commutative monoid structure on `Hyperideal R` over a commutative Krasner hyperring. -/
instance instCommMonoid : CommMonoid (Hyperideal R) :=
  { instMonoid with mul_comm := Hyperideal.mul_comm }

end MultiplicativeComm

/-! ### Section 3: Principal and Finitely Generated Hyperideals -/

section FG
variable {R : Type*} [NonUnitalKrasnerHyperring R]

/-- A hyperideal `I` is finitely generated if it is spanned by a finite set of elements. -/
def FG (I : Hyperideal R) : Prop := ∃ s : Finset R, Hyperideal.span (s : Set R) = I

/-- Definitional unfolding of `Hyperideal.FG`. -/
lemma fg_def (I : Hyperideal R) :
    I.FG = ∃ s : Finset R, Hyperideal.span (s : Set R) = I := rfl

/-- Characterization of `Hyperideal.FG`. -/
theorem fg_iff {I : Hyperideal R} :
    I.FG ↔ ∃ s : Finset R, Hyperideal.span (s : Set R) = I := Iff.rfl

/-- Every hyperideal spanned by a `Finset` is finitely generated. -/
theorem fg_span_finset (s : Finset R) : (Hyperideal.span (s : Set R)).FG :=
  ⟨s, rfl⟩

/-- Every principal hyperideal `Hyperideal.span {a}` is finitely generated. -/
theorem fg_span_singleton (a : R) : (Hyperideal.span ({a} : Set R)).FG :=
  ⟨{a}, by simp⟩

/-- The bottom hyperideal `⊥` is finitely generated. -/
theorem fg_bot : (⊥ : Hyperideal R).FG :=
  ⟨∅, le_antisymm (span_le.mpr (by simp)) bot_le⟩

/-- The binary supremum of two finitely generated hyperideals is finitely generated. -/
theorem FG.sup {I J : Hyperideal R} (hI : I.FG) (hJ : J.FG) : (I ⊔ J).FG := by
  classical
  obtain ⟨s, rfl⟩ := hI
  obtain ⟨t, rfl⟩ := hJ
  refine ⟨s ∪ t, ?_⟩
  rw [Finset.coe_union, ← giSpan.gc.l_sup]

/-- The pushforward of a finitely generated hyperideal along a `KrasnerHom` is finitely
generated. -/
theorem FG.map {S : Type*} [NonUnitalKrasnerHyperring S] {I : Hyperideal R} (hI : I.FG)
    (φ : KrasnerHom R S) : (Hyperideal.map φ I).FG := by
  classical
  obtain ⟨s, rfl⟩ := hI
  refine ⟨s.image φ, ?_⟩
  rw [Finset.coe_image]
  refine le_antisymm (span_le.mpr ?_) ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact subset_span ⟨a, subset_span ha, rfl⟩
  · rw [Hyperideal.map_def]
    refine span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    have hle : Hyperideal.span (s : Set R) ≤
        Hyperideal.comap φ (Hyperideal.span (φ '' (s : Set R))) :=
      span_le.mpr fun x hx ↦ subset_span ⟨x, hx, rfl⟩
    exact hle ha

end FG

/-- The top hyperideal `⊤` is finitely generated in any unital Krasner hyperring. -/
theorem fg_top {U : Type*} [KrasnerHyperring U] : (⊤ : Hyperideal U).FG :=
  ⟨({1} : Finset U), eq_top_iff_one_mem.mpr (subset_span (by simp))⟩

section PrincipalAndFGComm
variable {R : Type*} [CommKrasnerHyperring R]

/-- Membership in a principal hyperideal `Hyperideal.span {a}` over a commutative Krasner
hyperring is given by scalar multiples `r * a`. -/
theorem mem_span_singleton_iff {a x : R} :
    x ∈ Hyperideal.span ({a} : Set R) ↔ ∃ r : R, r * a = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · let J : Hyperideal R :=
      { carrier := Set.range (· * a)
        zero_mem' := ⟨0, zero_mul a⟩
        hadd_subset' := by
          rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩ z hz
          have hmem : z ∈ (· * a) '' HyperAdd.hadd r₁ r₂ := by
            rw [NonUnitalKrasnerHyperring.hadd_mul]; exact hz
          rcases hmem with ⟨r, _, rfl⟩
          exact ⟨r, rfl⟩
        neg_mem' := by
          rintro _ ⟨r, rfl⟩
          exact ⟨-r, neg_mul r a⟩
        mul_left_mem' := by
          rintro s _ ⟨r, rfl⟩
          exact ⟨s * r, mul_assoc s r a⟩
        mul_right_mem' := by
          rintro _ s ⟨r, rfl⟩
          exact ⟨r * s, by rw [mul_assoc, mul_comm a s, ← mul_assoc]⟩ }
    have hle : Hyperideal.span ({a} : Set R) ≤ J :=
      span_le.mpr fun y hy ↦ by
        rw [Set.mem_singleton_iff] at hy
        rcases hy with rfl
        exact ⟨1, one_mul y⟩
    exact hle hx
  · rintro ⟨r, rfl⟩
    exact (Hyperideal.span ({a} : Set R)).mul_left_mem r (subset_span (Set.mem_singleton a))

/-- The underlying set of a principal hyperideal `Hyperideal.span {a}` in a commutative Krasner
hyperring is `Set.range (· * a)`. -/
theorem coe_span_singleton (a : R) :
    (Hyperideal.span ({a} : Set R) : Set R) = Set.range (· * a) := by
  ext x
  exact mem_span_singleton_iff

/-- Multiplication of spans in a commutative Krasner hyperring:
`span X * span Y = span (Set.image2 (· * ·) X Y)`. -/
theorem span_mul_span (X Y : Set R) :
    Hyperideal.span X * Hyperideal.span Y = Hyperideal.span (Set.image2 (· * ·) X Y) := by
  let P : Hyperideal R := Hyperideal.span (Set.image2 (· * ·) X Y)
  refine le_antisymm (mul_le.mpr fun u hu v hv ↦ ?_) (span_le.mpr ?_)
  · let K₁ : Hyperideal R :=
      { carrier := {t : R | t * v ∈ P}
        zero_mem' := by simp [zero_mul]
        hadd_subset' := by
          intro a b ha hb z hz
          have hmem : z * v ∈ (· * v) '' HyperAdd.hadd a b := ⟨z, hz, rfl⟩
          rw [NonUnitalKrasnerHyperring.hadd_mul] at hmem
          exact P.hadd_subset ha hb hmem
        neg_mem' := fun {a} ha ↦ by
          change (-a) * v ∈ P
          rw [neg_mul]
          exact P.neg_mem ha
        mul_left_mem' := fun r {a} ha ↦ by
          change (r * a) * v ∈ P
          rw [mul_assoc]
          exact P.mul_left_mem r ha
        mul_right_mem' := fun {a} r ha ↦ by
          change (a * r) * v ∈ P
          rw [mul_comm a r, mul_assoc]
          exact P.mul_left_mem r ha }
    have hX : Hyperideal.span X ≤ K₁ := span_le.mpr fun x hx ↦ by
      let K₂ : Hyperideal R :=
        { carrier := {w : R | x * w ∈ P}
          zero_mem' := by simp [mul_zero]
          hadd_subset' := by
            intro a b ha hb z hz
            have hmem : x * z ∈ (x * ·) '' HyperAdd.hadd a b := ⟨z, hz, rfl⟩
            rw [NonUnitalKrasnerHyperring.mul_hadd] at hmem
            exact P.hadd_subset ha hb hmem
          neg_mem' := fun {a} ha ↦ by
            change x * (-a) ∈ P
            rw [mul_neg]
            exact P.neg_mem ha
          mul_left_mem' := fun r {a} ha ↦ by
            change x * (r * a) ∈ P
            rw [← mul_assoc, mul_comm x r, mul_assoc]
            exact P.mul_left_mem r ha
          mul_right_mem' := fun {a} r ha ↦ by
            change x * (a * r) ∈ P
            rw [← mul_assoc]
            exact P.mul_right_mem r ha }
      have hY : Hyperideal.span Y ≤ K₂ :=
        span_le.mpr fun y hy ↦ subset_span (Set.mem_image2_of_mem hx hy)
      exact hY hv
    exact hX hu
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact mul_mem_mul (subset_span hx) (subset_span hy)

/-- Product of two principal hyperideals in a commutative Krasner hyperring. -/
theorem span_singleton_mul_span_singleton (a b : R) :
    Hyperideal.span ({a} : Set R) * Hyperideal.span ({b} : Set R) =
      Hyperideal.span ({a * b} : Set R) := by
  rw [span_mul_span, Set.image2_singleton_left, Set.image_singleton]

/-- Power of a principal hyperideal in a commutative Krasner hyperring. -/
theorem span_singleton_pow (a : R) (n : ℕ) :
    Hyperideal.span ({a} : Set R) ^ n = Hyperideal.span ({a ^ n} : Set R) := by
  induction n with
  | zero =>
    rw [Hyperideal.pow_zero, _root_.pow_zero]
    exact (eq_top_iff_one_mem.mpr (subset_span (Set.mem_singleton (1 : R)))).symm
  | succ n ih =>
    rw [Hyperideal.pow_succ, ih, span_singleton_mul_span_singleton, _root_.pow_succ]

/-- In a commutative Krasner hyperring, the product of two finitely generated hyperideals is
finitely generated. -/
theorem FG.mul {I J : Hyperideal R} (hI : I.FG) (hJ : J.FG) : (I * J).FG := by
  classical
  obtain ⟨s, rfl⟩ := hI
  obtain ⟨t, rfl⟩ := hJ
  refine ⟨Finset.image (fun p : R × R ↦ p.1 * p.2) (s ×ˢ t), ?_⟩
  rw [span_mul_span]
  congr 1
  ext z
  simp only [Finset.coe_image, Finset.coe_product, Set.mem_image, Set.mem_prod,
    Finset.mem_coe, Prod.exists, Set.mem_image2]
  exact ⟨fun ⟨a, b, hab, hz⟩ ↦ ⟨a, hab.1, b, hab.2, hz⟩,
    fun ⟨a, ha, b, hb, hz⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hz⟩⟩

/-- In a commutative Krasner hyperring, every natural power of a finitely generated hyperideal is
finitely generated. -/
theorem FG.pow {I : Hyperideal R} (hI : I.FG) (n : ℕ) : (I ^ n).FG := by
  induction n with
  | zero => rw [Hyperideal.pow_zero]; exact fg_top
  | succ n ih => rw [Hyperideal.pow_succ]; exact ih.mul hI

end PrincipalAndFGComm

/-! ### Section 4: Colon Hyperideals and Annihilators -/

section Colon
variable {R : Type*} [CommKrasnerHyperring R] {I I₁ I₂ J J₁ J₂ : Hyperideal R} {a b r : R}

/-- Colon hyperideal `I.colon J = {r : R | ∀ x ∈ J, r * x ∈ I}` in a commutative Krasner
hyperring. -/
def colon (I J : Hyperideal R) : Hyperideal R where
  carrier := {r : R | ∀ x ∈ J, r * x ∈ I}
  zero_mem' x _ := by simp [zero_mul]
  hadd_subset' {r₁ r₂} hr₁ hr₂ z hz x hx := by
    have hmem : z * x ∈ (· * x) '' HyperAdd.hadd r₁ r₂ := ⟨z, hz, rfl⟩
    rw [NonUnitalKrasnerHyperring.hadd_mul] at hmem
    exact I.hadd_subset (hr₁ x hx) (hr₂ x hx) hmem
  neg_mem' {r} hr x hx := by
    rw [neg_mul]
    exact I.neg_mem (hr x hx)
  mul_left_mem' s {r} hr x hx := by
    change (s * r) * x ∈ I
    rw [mul_assoc]
    exact I.mul_left_mem s (hr x hx)
  mul_right_mem' {r} s hr x hx := by
    change (r * s) * x ∈ I
    rw [mul_assoc]
    exact hr (s * x) (J.mul_left_mem s hx)

/-- Membership characterization for `Hyperideal.colon`. -/
@[simp, grind =] theorem mem_colon_iff : r ∈ I.colon J ↔ ∀ x ∈ J, r * x ∈ I := Iff.rfl

/-- Element-colon hyperideal `I.colonElem a = {r : R | r * a ∈ I}` in a commutative Krasner
hyperring. -/
def colonElem (I : Hyperideal R) (a : R) : Hyperideal R where
  carrier := {r : R | r * a ∈ I}
  zero_mem' := by simp [zero_mul]
  hadd_subset' {r₁ r₂} hr₁ hr₂ z hz := by
    have hmem : z * a ∈ (· * a) '' HyperAdd.hadd r₁ r₂ := ⟨z, hz, rfl⟩
    rw [NonUnitalKrasnerHyperring.hadd_mul] at hmem
    exact I.hadd_subset hr₁ hr₂ hmem
  neg_mem' {r} hr := by
    change (-r) * a ∈ I
    rw [neg_mul]
    exact I.neg_mem hr
  mul_left_mem' s {r} hr := by
    change (s * r) * a ∈ I
    rw [mul_assoc]
    exact I.mul_left_mem s hr
  mul_right_mem' {r} s hr := by
    change (r * s) * a ∈ I
    rw [mul_comm r s, mul_assoc]
    exact I.mul_left_mem s hr

/-- Membership characterization for `Hyperideal.colonElem`. -/
@[simp, grind =] theorem mem_colonElem_iff : r ∈ I.colonElem a ↔ r * a ∈ I := Iff.rfl

/-- Annihilator hyperideal `I.ann = (⊥ : Hyperideal R).colon I`. -/
def ann (I : Hyperideal R) : Hyperideal R := Hyperideal.colon ⊥ I

/-- Definitional unfolding of `Hyperideal.ann`. -/
lemma ann_def (I : Hyperideal R) : I.ann = Hyperideal.colon ⊥ I := rfl

/-- Membership characterization for `Hyperideal.ann`. -/
@[simp, grind =] theorem mem_ann_iff : r ∈ I.ann ↔ ∀ x ∈ I, r * x = 0 := Iff.rfl

/-- Every hyperideal is contained in `I.colon J`. -/
theorem le_colon : I ≤ I.colon J := fun _ hr x _ ↦ I.mul_right_mem x hr

/-- Every hyperideal is contained in `I.colonElem a`. -/
theorem le_colonElem : I ≤ I.colonElem a := fun _ hr ↦ I.mul_right_mem a hr

/-- `I.colonElem a = ⊤` if and only if `a ∈ I`. -/
theorem colonElem_eq_top_iff : I.colonElem a = ⊤ ↔ a ∈ I := by
  rw [eq_top_iff_one_mem, mem_colonElem_iff, one_mul]

/-- `I.colon J = ⊤` if and only if `J ≤ I`. -/
theorem colon_eq_top_iff : I.colon J = ⊤ ↔ J ≤ I := by
  rw [eq_top_iff_one_mem, mem_colon_iff]
  simp only [one_mul]
  rfl

/-- Product-absorption inequality `I.colon J * J ≤ I`. -/
theorem colon_mul_le : I.colon J * J ≤ I :=
  mul_le.mpr fun _ hr _ hx ↦ hr _ hx

/-- Residual adjunction `K ≤ I.colon J ↔ K * J ≤ I`. -/
theorem le_colon_iff_mul_le {K : Hyperideal R} : K ≤ I.colon J ↔ K * J ≤ I :=
  ⟨fun h ↦ (mul_mono_left h).trans colon_mul_le, fun h _ hr _ hx ↦ h (mul_mem_mul hr hx)⟩

/-- Monotonicity of `Hyperideal.colon` in the left argument. -/
theorem colon_mono_left (h : I₁ ≤ I₂) : I₁.colon J ≤ I₂.colon J :=
  fun _ hr x hx ↦ h (hr x hx)

/-- Antitonicity of `Hyperideal.colon` in the right argument. -/
theorem colon_anti_right (h : J₁ ≤ J₂) : I.colon J₂ ≤ I.colon J₁ :=
  fun _ hr x hx ↦ hr x (h hx)

/-- Monotonicity of `Hyperideal.colonElem` in the hyperideal argument. -/
theorem colonElem_mono (h : I₁ ≤ I₂) : I₁.colonElem a ≤ I₂.colonElem a :=
  fun _ hr ↦ h hr

/-- Iterated element-colon identity `(I.colonElem a).colonElem b = I.colonElem (a * b)`. -/
theorem colonElem_colonElem (I : Hyperideal R) (a b : R) :
    (I.colonElem a).colonElem b = I.colonElem (a * b) := by
  refine SetLike.ext fun r ↦ ?_
  simp only [mem_colonElem_iff, mul_assoc, mul_comm b a]

/-- Double-annihilator inclusion `I ≤ I.ann.ann`. -/
theorem le_ann_ann : I ≤ I.ann.ann :=
  fun x hx r hr ↦ by rw [mul_comm]; exact hr x hx

/-- Antitonicity of `Hyperideal.ann`. -/
theorem ann_anti (h : I ≤ J) : J.ann ≤ I.ann :=
  colon_anti_right h

/-- Monotonicity of the double annihilator `I.ann.ann`. -/
theorem ann_ann_mono (h : I ≤ J) : I.ann.ann ≤ J.ann.ann :=
  ann_anti (ann_anti h)

/-- Identification of element-colon with colon against the principal hyperideal `span {a}`. -/
theorem colonElem_eq_colon_span (I : Hyperideal R) (a : R) :
    I.colonElem a = I.colon (Hyperideal.span ({a} : Set R)) := by
  refine SetLike.ext fun r ↦ ?_
  simp only [mem_colonElem_iff, mem_colon_iff, mem_span_singleton_iff]
  refine ⟨fun h x ⟨s, hs⟩ ↦ ?_, fun h ↦ h a ⟨1, one_mul a⟩⟩
  rw [← hs, ← mul_assoc, mul_comm r s, mul_assoc]
  exact I.mul_left_mem s h

end Colon

/-! ### Section 5: Radicals and Primary Hyperideals -/

section RadicalAndPrimary
variable {R : Type*} [CommKrasnerHyperring R] {I J P : Hyperideal R} {a b x : R}

private lemma haddList_split_pair {H : Type*} [Polygroup H] {P : H → Prop} :
    ∀ l : List H, l ≠ [] →
      (∀ y ∈ l, ∃ p q : H, P p ∧ P q ∧ y ∈ HyperAdd.hadd p q) →
      ∀ {w : H}, w ∈ haddList l → ∃ l' : List H, l' ≠ [] ∧ (∀ u ∈ l', P u) ∧ w ∈ haddList l'
  | [], hne, _, _, _ => absurd rfl hne
  | [y], _, hl, w, hw => by
    obtain ⟨p, q, hp, hq, hypq⟩ := hl y (List.mem_singleton.mpr rfl)
    rw [haddList_singleton, Set.mem_singleton_iff] at hw
    refine ⟨[p, q], List.cons_ne_nil _ _, fun u hu ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      exact hu.elim (fun h ↦ h ▸ hp) (fun h ↦ h ▸ hq)
    · simpa [hw] using hypq
  | y :: z :: zs, _, hl, w, hw => by
    rw [haddList_cons_cons, mem_haddLeft_iff] at hw
    rcases hw with ⟨t, ht, hwt⟩
    obtain ⟨l₁, hne₁, hl₁, htl₁⟩ :=
      haddList_split_pair (z :: zs) (List.cons_ne_nil z zs)
        (fun u hu ↦ hl u (List.mem_cons_of_mem y hu)) ht
    obtain ⟨p, q, hp, hq, hypq⟩ := hl y List.mem_cons_self
    refine ⟨[p, q] ++ l₁, List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil p [q]) l₁,
      fun u hu ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hu with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        exact h.elim (fun heq ↦ heq ▸ hp) (fun heq ↦ heq ▸ hq)
      · exact hl₁ u h
    · rw [Polygroup.haddList_append]
      refine mem_haddSet_iff.mpr ⟨y, ?_, t, htl₁, hwt⟩
      simpa using hypq

/-- Binomial finite-hypersum expansion in a commutative Krasner hyperring: for any
`z ∈ HyperAdd.hadd a b` and `k : ℕ`, `z ^ k` belongs to `haddList l` for some nonempty list `l`
of monomials `a ^ i * b ^ (k - i)` with `i ≤ k`. -/
theorem exists_haddList_pow_mul_pow {a b z : R} (hz : z ∈ HyperAdd.hadd a b) (k : ℕ) :
    ∃ l : List R, l ≠ [] ∧
      (∀ u ∈ l, ∃ i ≤ k, u = a ^ i * b ^ (k - i)) ∧ z ^ k ∈ haddList l := by
  induction k with
  | zero =>
    exact ⟨[1], List.cons_ne_nil _ _, fun u hu ↦ by
      rw [List.mem_singleton] at hu
      exact ⟨0, le_rfl, by simp [hu]⟩, by simp⟩
  | succ k ih =>
    obtain ⟨l, hne, hl, hzk⟩ := ih
    have hmul : z ^ (k + 1) ∈ haddList (l.map (· * z)) := by
      rw [_root_.pow_succ, ← NonUnitalKrasnerHyperring.image_mul_right_haddList]
      exact ⟨z ^ k, hzk, rfl⟩
    refine haddList_split_pair (l.map (· * z)) (fun h ↦ hne (List.map_eq_nil_iff.mp h))
      (fun v hv ↦ ?_) hmul
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    obtain ⟨i, hi, rfl⟩ := hl u hu
    have huz : a ^ i * b ^ (k - i) * z ∈
        HyperAdd.hadd (a ^ i * b ^ (k - i) * a) (a ^ i * b ^ (k - i) * b) :=
      NonUnitalKrasnerHyperring.mul_hadd (a ^ i * b ^ (k - i)) a b ▸ ⟨z, hz, rfl⟩
    refine ⟨a ^ i * b ^ (k - i) * a, a ^ i * b ^ (k - i) * b,
      ⟨i + 1, Nat.succ_le_succ hi, ?_⟩, ⟨i, Nat.le_succ_of_le hi, ?_⟩, huz⟩
    · rw [mul_assoc, mul_comm (b ^ (k - i)) a, ← mul_assoc, ← _root_.pow_succ,
        Nat.succ_sub_succ]
    · rw [mul_assoc, ← _root_.pow_succ, Nat.sub_add_comm hi]

/-- Binomial power closure in a commutative Krasner hyperring: if `a ^ n ∈ I` and `b ^ m ∈ I`,
then `z ^ (n + m) ∈ I` for every `z ∈ HyperAdd.hadd a b`. -/
theorem hadd_pow_add_mem {a b z : R} {n m : ℕ} (ha : a ^ n ∈ I) (hb : b ^ m ∈ I)
    (hz : z ∈ HyperAdd.hadd a b) : z ^ (n + m) ∈ I := by
  obtain ⟨l, _, hl, hzm⟩ := exists_haddList_pow_mul_pow hz (n + m)
  refine I.haddList_subset (fun u hu ↦ ?_) hzm
  obtain ⟨i, hi, rfl⟩ := hl u hu
  by_cases hni : n ≤ i
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hni
    rw [pow_add, mul_assoc]
    exact I.mul_right_mem _ ha
  · have hmi : m ≤ n + m - i := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmi
    rw [hd, pow_add]
    exact I.mul_left_mem _ (I.mul_right_mem _ hb)

/-- For a proper hyperideal `I ≠ ⊤`, `x ∈ I.radical` is equivalent to
`∃ n : ℕ, 0 < n ∧ x ^ n ∈ I`. -/
theorem mem_radical_iff_of_ne_top (hI : I ≠ ⊤) :
    x ∈ I.radical ↔ ∃ n : ℕ, 0 < n ∧ x ^ n ∈ I := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact absurd (eq_top_iff_one_mem.mpr (by simpa using hn)) hI
  · exact ⟨n, hpos, hn⟩

private lemma krasnerHom_map_pow_succ {S : Type*} [CommKrasnerHyperring S]
    (φ : KrasnerHom R S) (x : R) (k : ℕ) : φ (x ^ (k + 1)) = (φ x) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [_root_.pow_succ, φ.map_mul, ih, ← _root_.pow_succ]

/-- The radical commutes with `Hyperideal.comap` along any `KrasnerHom`. -/
theorem radical_comap {S : Type*} [CommKrasnerHyperring S] (φ : KrasnerHom R S)
    (K : Hyperideal S) : (K.comap φ).radical = K.radical.comap φ := by
  refine SetLike.ext fun x ↦ ?_
  simp only [mem_radical_iff, mem_comap]
  constructor
  · rintro ⟨n, h⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1, ?_⟩
      have h1 : φ 1 ∈ K := by simpa using h
      have hx : φ (1 * x) = φ 1 * φ x := φ.map_mul 1 x
      rw [one_mul] at hx
      rw [_root_.pow_one, hx]
      exact K.mul_right_mem (φ x) h1
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact ⟨k + 1, krasnerHom_map_pow_succ φ x k ▸ h⟩
  · rintro ⟨n, h⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 : (1 : S) ∈ K := by simpa using h
      refine ⟨0, ?_⟩
      rw [_root_.pow_zero, ← mul_one (φ 1)]
      exact K.mul_left_mem (φ 1) h1
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact ⟨k + 1, (krasnerHom_map_pow_succ φ x k).symm ▸ h⟩

/-- A hyperideal `I` of a commutative Krasner hyperring is primary if `I ≠ ⊤` and `a * b ∈ I`
implies `a ∈ I` or `b ∈ I.radical`. -/
def IsPrimary (I : Hyperideal R) : Prop :=
  I ≠ ⊤ ∧ ∀ a b : R, a * b ∈ I → a ∈ I ∨ b ∈ I.radical

/-- Definitional unfolding of `Hyperideal.IsPrimary`. -/
lemma isPrimary_def (I : Hyperideal R) :
    I.IsPrimary = (I ≠ ⊤ ∧ ∀ a b : R, a * b ∈ I → a ∈ I ∨ b ∈ I.radical) := rfl

/-- Characterization of `Hyperideal.IsPrimary`. -/
@[grind =] theorem isPrimary_iff :
    I.IsPrimary ↔ I ≠ ⊤ ∧ ∀ a b : R, a * b ∈ I → a ∈ I ∨ b ∈ I.radical := Iff.rfl

/-- Elementwise characterization of prime hyperideals in a commutative Krasner hyperring. -/
theorem isPrime_iff_mem :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ a b : R, a * b ∈ P → a ∈ P ∨ b ∈ P := by
  refine ⟨fun ⟨hP, hmul⟩ ↦ ⟨hP, fun a b hab ↦ ?_⟩, fun ⟨hP, hab⟩ ↦ ⟨hP, fun {I J} hIJ ↦ ?_⟩⟩
  · have hle : Hyperideal.span ({a} : Set R) * Hyperideal.span ({b} : Set R) ≤ P := by
      rw [span_singleton_mul_span_singleton, span_le, Set.singleton_subset_iff]
      exact hab
    exact (hmul hle).imp (fun ha ↦ ha (subset_span (Set.mem_singleton a)))
      (fun hb ↦ hb (subset_span (Set.mem_singleton b)))
  · by_cases hIP : I ≤ P
    · exact .inl hIP
    · refine .inr fun b hb ↦ ?_
      have hex : ∃ a ∈ I, a ∉ P := by
        by_contra hall
        push Not at hall
        exact hIP hall
      obtain ⟨a, haI, haP⟩ := hex
      exact (hab a b (hIJ (mul_mem_mul haI hb))).resolve_left haP

/-- Every prime hyperideal in a commutative Krasner hyperring is primary. -/
theorem IsPrime.isPrimary (hP : P.IsPrime) : P.IsPrimary := by
  rw [isPrime_iff_mem] at hP
  exact ⟨hP.1, fun a b hab ↦ (hP.2 a b hab).imp id (fun hb ↦ le_radical hb)⟩

/-- The radical of any primary hyperideal is prime. -/
theorem IsPrimary.isPrime_radical (hI : I.IsPrimary) : I.radical.IsPrime := by
  rw [isPrime_iff_mem]
  refine ⟨mt radical_eq_top_iff.mp hI.1, fun a b hab ↦ ?_⟩
  by_cases ha : a ∈ I.radical
  · exact .inl ha
  · right
    rcases hab with ⟨n, hpow⟩
    rw [mul_pow] at hpow
    rcases hI.2 (a ^ n) (b ^ n) hpow with han | ⟨m, hbm⟩
    · exact absurd ⟨n, han⟩ ha
    · exact ⟨n * m, by rwa [pow_mul]⟩

end RadicalAndPrimary

/-! ### Section 6: Product Hyperideals and Quotient Correspondence -/

section ProdHyperideal
variable {R S : Type*}

section ProdNonUnital
variable [NonUnitalKrasnerHyperring R] [NonUnitalKrasnerHyperring S]

/-- Product hyperideal `Hyperideal.prod I J` in `KrasnerProd R S`, with carrier
`{p | p.fst ∈ I ∧ p.snd ∈ J}`. -/
def prod (I : Hyperideal R) (J : Hyperideal S) : Hyperideal (KrasnerProd R S) where
  carrier := {p : KrasnerProd R S | p.fst ∈ I ∧ p.snd ∈ J}
  zero_mem' := ⟨I.zero_mem, J.zero_mem⟩
  hadd_subset' {p q} hp hq r hr := by
    rw [KrasnerProd.mem_hadd_iff] at hr
    exact ⟨I.hadd_subset hp.1 hq.1 hr.1, J.hadd_subset hp.2 hq.2 hr.2⟩
  neg_mem' {p} hp := ⟨I.neg_mem hp.1, J.neg_mem hp.2⟩
  mul_left_mem' r {p} hp := ⟨I.mul_left_mem r.fst hp.1, J.mul_left_mem r.snd hp.2⟩
  mul_right_mem' {p} r hp := ⟨I.mul_right_mem r.fst hp.1, J.mul_right_mem r.snd hp.2⟩

/-- Membership characterization for `Hyperideal.prod`. -/
@[simp, grind =] theorem mem_prod_iff {I : Hyperideal R} {J : Hyperideal S}
    {p : KrasnerProd R S} : p ∈ Hyperideal.prod I J ↔ p.fst ∈ I ∧ p.snd ∈ J :=
  Iff.rfl

/-- Product of top hyperideals is `⊤`. -/
@[simp] theorem prod_top_top : Hyperideal.prod (⊤ : Hyperideal R) (⊤ : Hyperideal S) = ⊤ :=
  SetLike.ext fun _ ↦ by simp

/-- Product of bottom hyperideals is `⊥`. -/
@[simp] theorem prod_bot_bot : Hyperideal.prod (⊥ : Hyperideal R) (⊥ : Hyperideal S) = ⊥ :=
  SetLike.ext fun p ↦ by simp [KrasnerProd.ext_iff]

/-- Monotonicity of `Hyperideal.prod`. -/
theorem prod_mono {I₁ I₂ : Hyperideal R} {J₁ J₂ : Hyperideal S} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    Hyperideal.prod I₁ J₁ ≤ Hyperideal.prod I₂ J₂ :=
  fun _ hp ↦ ⟨hI hp.1, hJ hp.2⟩

/-- `Hyperideal.prod I J = ⊤` if and only if `I = ⊤` and `J = ⊤`. -/
@[simp] theorem prod_eq_top_iff {I : Hyperideal R} {J : Hyperideal S} :
    Hyperideal.prod I J = ⊤ ↔ I = ⊤ ∧ J = ⊤ := by
  refine ⟨fun h ↦ ⟨SetLike.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩,
      SetLike.ext fun y ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩⟩, ?_⟩
  · have hmem : (⟨x, 0⟩ : KrasnerProd R S) ∈ Hyperideal.prod I J := h ▸ trivial
    exact hmem.1
  · have hmem : (⟨0, y⟩ : KrasnerProd R S) ∈ Hyperideal.prod I J := h ▸ trivial
    exact hmem.2
  · rintro ⟨rfl, rfl⟩
    exact prod_top_top

/-- `Hyperideal.prod I J = ⊥` if and only if `I = ⊥` and `J = ⊥`. -/
@[simp] theorem prod_eq_bot_iff {I : Hyperideal R} {J : Hyperideal S} :
    Hyperideal.prod I J = ⊥ ↔ I = ⊥ ∧ J = ⊥ := by
  refine ⟨fun h ↦ ⟨SetLike.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩,
      SetLike.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩⟩, ?_⟩
  · have hmem : (⟨x, 0⟩ : KrasnerProd R S) ∈ (⊥ : Hyperideal (KrasnerProd R S)) :=
      h ▸ ⟨hx, J.zero_mem⟩
    exact congrArg KrasnerProd.fst hmem
  · rw [mem_bot] at hx
    exact hx ▸ I.zero_mem
  · have hmem : (⟨0, y⟩ : KrasnerProd R S) ∈ (⊥ : Hyperideal (KrasnerProd R S)) :=
      h ▸ ⟨I.zero_mem, hy⟩
    exact congrArg KrasnerProd.snd hmem
  · rw [mem_bot] at hy
    exact hy ▸ J.zero_mem
  · rintro ⟨rfl, rfl⟩
    exact prod_bot_bot

/-- Left coordinate slice `{x : R | ⟨x, 0⟩ ∈ K}` of a hyperideal `K` of `KrasnerProd R S`. -/
def prodFst (K : Hyperideal (KrasnerProd R S)) : Hyperideal R where
  carrier := {x : R | (⟨x, 0⟩ : KrasnerProd R S) ∈ K}
  zero_mem' := K.zero_mem
  hadd_subset' {a b} ha hb z hz := by
    have hmem : (⟨z, 0⟩ : KrasnerProd R S) ∈ HyperAdd.hadd ⟨a, 0⟩ ⟨b, 0⟩ :=
      ⟨hz, by simp⟩
    exact K.hadd_subset ha hb hmem
  neg_mem' {a} ha := by
    have h := K.neg_mem ha
    rwa [← KrasnerProd.mk_neg, Polygroup.neg_zero] at h
  mul_left_mem' r {a} ha := by
    have h := K.mul_left_mem ⟨r, 0⟩ ha
    rwa [← KrasnerProd.mk_mul, zero_mul] at h
  mul_right_mem' {a} r ha := by
    have h := K.mul_right_mem ⟨r, 0⟩ ha
    rwa [← KrasnerProd.mk_mul, zero_mul] at h

/-- Right coordinate slice `{y : S | ⟨0, y⟩ ∈ K}` of a hyperideal `K` of `KrasnerProd R S`. -/
def prodSnd (K : Hyperideal (KrasnerProd R S)) : Hyperideal S where
  carrier := {y : S | (⟨0, y⟩ : KrasnerProd R S) ∈ K}
  zero_mem' := K.zero_mem
  hadd_subset' {a b} ha hb z hz := by
    have hmem : (⟨0, z⟩ : KrasnerProd R S) ∈ HyperAdd.hadd ⟨0, a⟩ ⟨0, b⟩ :=
      ⟨by simp, hz⟩
    exact K.hadd_subset ha hb hmem
  neg_mem' {a} ha := by
    have h := K.neg_mem ha
    rwa [← KrasnerProd.mk_neg, Polygroup.neg_zero] at h
  mul_left_mem' s {a} ha := by
    have h := K.mul_left_mem ⟨0, s⟩ ha
    rwa [← KrasnerProd.mk_mul, zero_mul] at h
  mul_right_mem' {a} s ha := by
    have h := K.mul_right_mem ⟨0, s⟩ ha
    rwa [← KrasnerProd.mk_mul, zero_mul] at h

/-- Membership characterization for `Hyperideal.prodFst`. -/
@[simp, grind =] theorem mem_prodFst_iff {K : Hyperideal (KrasnerProd R S)} {x : R} :
    x ∈ prodFst K ↔ (⟨x, 0⟩ : KrasnerProd R S) ∈ K := Iff.rfl

/-- Membership characterization for `Hyperideal.prodSnd`. -/
@[simp, grind =] theorem mem_prodSnd_iff {K : Hyperideal (KrasnerProd R S)} {y : S} :
    y ∈ prodSnd K ↔ (⟨0, y⟩ : KrasnerProd R S) ∈ K := Iff.rfl

/-- Hyperideal multiplication commutes with `Hyperideal.prod`. -/
theorem prod_mul_prod (I₁ I₂ : Hyperideal R) (J₁ J₂ : Hyperideal S) :
    Hyperideal.prod I₁ J₁ * Hyperideal.prod I₂ J₂ = Hyperideal.prod (I₁ * I₂) (J₁ * J₂) := by
  refine le_antisymm (mul_le.mpr fun p hp q hq ↦
      ⟨mul_mem_mul hp.1 hq.1, mul_mem_mul hp.2 hq.2⟩) (fun p hp ↦ ?_)
  have hfst : I₁ * I₂ ≤ prodFst (Hyperideal.prod I₁ J₁ * Hyperideal.prod I₂ J₂) :=
    mul_le.mpr fun a ha b hb ↦ by
      rw [mem_prodFst_iff]
      have hmem := mul_mem_mul (show (⟨a, 0⟩ : KrasnerProd R S) ∈ Hyperideal.prod I₁ J₁ from
          ⟨ha, J₁.zero_mem⟩)
        (show (⟨b, 0⟩ : KrasnerProd R S) ∈ Hyperideal.prod I₂ J₂ from ⟨hb, J₂.zero_mem⟩)
      rwa [← KrasnerProd.mk_mul, zero_mul] at hmem
  have hsnd : J₁ * J₂ ≤ prodSnd (Hyperideal.prod I₁ J₁ * Hyperideal.prod I₂ J₂) :=
    mul_le.mpr fun a ha b hb ↦ by
      rw [mem_prodSnd_iff]
      have hmem := mul_mem_mul (show (⟨0, a⟩ : KrasnerProd R S) ∈ Hyperideal.prod I₁ J₁ from
          ⟨I₁.zero_mem, ha⟩)
        (show (⟨0, b⟩ : KrasnerProd R S) ∈ Hyperideal.prod I₂ J₂ from ⟨I₂.zero_mem, hb⟩)
      rwa [← KrasnerProd.mk_mul, zero_mul] at hmem
  have hp1 : (⟨p.fst, 0⟩ : KrasnerProd R S) ∈ Hyperideal.prod I₁ J₁ * Hyperideal.prod I₂ J₂ :=
    hfst hp.1
  have hp2 : (⟨0, p.snd⟩ : KrasnerProd R S) ∈ Hyperideal.prod I₁ J₁ * Hyperideal.prod I₂ J₂ :=
    hsnd hp.2
  have hsum : p ∈ HyperAdd.hadd (⟨p.fst, 0⟩ : KrasnerProd R S) ⟨0, p.snd⟩ := by
    rw [KrasnerProd.mem_hadd_iff]
    simp
  exact (Hyperideal.prod I₁ J₁ * Hyperideal.prod I₂ J₂).hadd_subset hp1 hp2 hsum

end ProdNonUnital

section ProdUnital
variable [KrasnerHyperring R] [KrasnerHyperring S]

/-- Every hyperideal `K` of a product of unital Krasner hyperrings splits as
`Hyperideal.prod (prodFst K) (prodSnd K)`. -/
theorem eq_prod (K : Hyperideal (KrasnerProd R S)) :
    K = Hyperideal.prod (prodFst K) (prodSnd K) := by
  refine SetLike.ext fun p ↦ ?_
  rw [mem_prod_iff, mem_prodFst_iff, mem_prodSnd_iff]
  refine ⟨fun hp ↦ ⟨?_, ?_⟩, fun ⟨hp1, hp2⟩ ↦ ?_⟩
  · have hmul := K.mul_left_mem ⟨1, 0⟩ hp
    rwa [← KrasnerProd.mk_mul, one_mul, zero_mul] at hmul
  · have hmul := K.mul_left_mem ⟨0, 1⟩ hp
    rwa [← KrasnerProd.mk_mul, zero_mul, one_mul] at hmul
  · have hsum : p ∈ HyperAdd.hadd (⟨p.fst, 0⟩ : KrasnerProd R S) ⟨0, p.snd⟩ := by
      rw [KrasnerProd.mem_hadd_iff]
      simp
    exact K.hadd_subset hp1 hp2 hsum

/-- Natural powers distribute over `Hyperideal.prod`. -/
theorem prod_pow (I : Hyperideal R) (J : Hyperideal S) (n : ℕ) :
    (Hyperideal.prod I J) ^ n = Hyperideal.prod (I ^ n) (J ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Hyperideal.pow_succ, ih, prod_mul_prod, Hyperideal.pow_succ, Hyperideal.pow_succ]

/-- First coordinate slice of a product hyperideal `Hyperideal.prod I J` recovers `I`. -/
@[simp] theorem prodFst_prod (I : Hyperideal R) (J : Hyperideal S) :
    prodFst (Hyperideal.prod I J) = I :=
  SetLike.ext fun x ↦ by simp [J.zero_mem]

/-- Second coordinate slice of a product hyperideal `Hyperideal.prod I J` recovers `J`. -/
@[simp] theorem prodSnd_prod (I : Hyperideal R) (J : Hyperideal S) :
    prodSnd (Hyperideal.prod I J) = J :=
  SetLike.ext fun y ↦ by simp [I.zero_mem]

/-- Injectivity of `Hyperideal.prod`. -/
@[simp] theorem prod_inj {I₁ I₂ : Hyperideal R} {J₁ J₂ : Hyperideal S} :
    Hyperideal.prod I₁ J₁ = Hyperideal.prod I₂ J₂ ↔ I₁ = I₂ ∧ J₁ = J₂ :=
  ⟨fun h ↦ ⟨by rw [← prodFst_prod I₁ J₁, h, prodFst_prod],
      by rw [← prodSnd_prod I₁ J₁, h, prodSnd_prod]⟩,
    fun ⟨hI, hJ⟩ ↦ hI ▸ hJ ▸ rfl⟩

/-- Order isomorphism between hyperideals of `KrasnerProd R S` and pairs of hyperideals
`(I, J) : Hyperideal R × Hyperideal S` over unital Krasner hyperrings. -/
def prodOrderIso : Hyperideal (KrasnerProd R S) ≃o Hyperideal R × Hyperideal S where
  toFun K := ⟨prodFst K, prodSnd K⟩
  invFun p := Hyperideal.prod p.1 p.2
  left_inv K := (eq_prod K).symm
  right_inv p := Prod.ext (prodFst_prod p.1 p.2) (prodSnd_prod p.1 p.2)
  map_rel_iff' {K₁ K₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun x hx ↦ h hx, fun y hy ↦ h hy⟩⟩
    rw [eq_prod K₁, eq_prod K₂]
    exact prod_mono h.1 h.2

end ProdUnital
end ProdHyperideal

section QuotientOrderIso
variable {R : Type*} [NonUnitalKrasnerHyperring R]

/-- Correspondence theorem (order isomorphism) between hyperideals of the quotient `R ⧸ M` and
hyperideals of `R` containing `M`. -/
def quotientOrderIso (M : Hyperideal R) : Hyperideal (R ⧸ M) ≃o {I : Hyperideal R // M ≤ I} where
  toFun K := ⟨K.comap (Hyperideal.mkQ M), fun x hx ↦ by
    rw [mem_comap, Hyperideal.mkQ_eq_zero_iff.mpr hx]
    exact K.zero_mem⟩
  invFun I := Hyperideal.map (Hyperideal.mkQ M) I.val
  left_inv K := by
    refine SetLike.ext fun y ↦ ?_
    rw [Hyperideal.mem_map_of_surjective (Hyperideal.mkQ_surjective M)]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Hyperideal.mkQ_surjective M y
    exact ⟨x, hy, rfl⟩
  right_inv I :=
    Subtype.ext (Hyperideal.comap_map_of_ker_le (Hyperideal.mkQ_surjective M)
      (by simpa [Hyperideal.ker_mkQ] using I.property))
  map_rel_iff' {K₁ K₂} := by
    refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ h hx⟩
    obtain ⟨x, rfl⟩ := Hyperideal.mkQ_surjective M y
    exact h hy

/-- Forward evaluation of `Hyperideal.quotientOrderIso`. -/
@[simp, grind =] theorem quotientOrderIso_apply (M : Hyperideal R) (K : Hyperideal (R ⧸ M)) :
    (quotientOrderIso M K : Hyperideal R) = K.comap (Hyperideal.mkQ M) := rfl

/-- Inverse evaluation of `Hyperideal.quotientOrderIso`. -/
@[simp, grind =] theorem quotientOrderIso_symm_apply (M : Hyperideal R)
    (I : {I : Hyperideal R // M ≤ I}) :
    (quotientOrderIso M).symm I = Hyperideal.map (Hyperideal.mkQ M) I.val := rfl

end QuotientOrderIso

/-! ### Section 7: Nakayama's Idempotent Lemma and Orthogonal Idempotent Decomposition -/

section SubtypeInstances
variable {R : Type*} [NonUnitalKrasnerHyperring R]

/-- Forgetful view of a two-sided `Hyperideal R` as a `KrasnerSubhyperring R`. -/
def toKrasnerSubhyperring (I : Hyperideal R) : KrasnerSubhyperring R :=
  ⟨I.toAddSubhypergroup, fun {_ _} _ hb ↦ I.mul_left_mem _ hb⟩

/-- Zero element on `↥I` for `I : Hyperideal R`. -/
instance instZeroSubtype (I : Hyperideal R) : Zero I :=
  (inferInstance : Zero I.toAddSubhypergroup)

/-- Negation on `↥I` for `I : Hyperideal R`. -/
instance instNegSubtype (I : Hyperideal R) : Neg I :=
  (inferInstance : Neg I.toAddSubhypergroup)

/-- Restricted binary hyperaddition on `↥I` for `I : Hyperideal R`. -/
instance instHyperAddSubtype (I : Hyperideal R) : HyperAdd I :=
  (inferInstance : HyperAdd I.toAddSubhypergroup)

/-- Multiplication on `↥I` for `I : Hyperideal R`. -/
instance instMulSubtype (I : Hyperideal R) : Mul I :=
  ⟨fun a b ↦ ⟨a.val * b.val, I.mul_left_mem a.val b.property⟩⟩

/-- Canonical hypergroup structure on `↥I` for `I : Hyperideal R`. -/
instance instAddCanonicalHypergroupSubtype (I : Hyperideal R) : AddCanonicalHypergroup I :=
  (inferInstance : AddCanonicalHypergroup I.toAddSubhypergroup)

/-- Induced `NonUnitalKrasnerHyperring` structure on `↥I` for `I : Hyperideal R`. -/
instance instNonUnitalKrasnerHyperringSubtype (I : Hyperideal R) :
    NonUnitalKrasnerHyperring I :=
  (inferInstance : NonUnitalKrasnerHyperring I.toKrasnerSubhyperring)

/-- Underlying scalar of `0 : I`. -/
@[simp] theorem coe_zero (I : Hyperideal R) : ((0 : I) : R) = 0 := rfl

/-- Underlying scalar of `-a` in `I`. -/
@[simp] theorem coe_neg (I : Hyperideal R) (a : I) : ((-a : I) : R) = -a.val := rfl

/-- Underlying scalar of `a * b` in `I`. -/
@[simp] theorem coe_mul (I : Hyperideal R) (a b : I) : ((a * b : I) : R) = a.val * b.val := rfl

end SubtypeInstances

section NakayamaIdempotent
variable {R : Type*} [CommKrasnerHyperring R]

private lemma mem_mul_span_singleton_iff_left {I : Hyperideal R} {a y : R} :
    y ∈ I * Hyperideal.span ({a} : Set R) ↔ ∃ d ∈ I, d * a = y := by
  refine ⟨fun hy ↦ ?_, fun ⟨d, hd, hdy⟩ ↦ hdy ▸ mul_mem_mul hd (subset_span (Set.mem_singleton a))⟩
  let K : Hyperideal R :=
    { carrier := {w : R | ∃ d ∈ I, d * a = w}
      zero_mem' := ⟨0, I.zero_mem, zero_mul a⟩
      hadd_subset' := by
        rintro _ _ ⟨d₁, hd₁, rfl⟩ ⟨d₂, hd₂, rfl⟩ z hz
        have hmem : z ∈ (· * a) '' HyperAdd.hadd d₁ d₂ := by
          rw [NonUnitalKrasnerHyperring.hadd_mul]; exact hz
        rcases hmem with ⟨d, hd, rfl⟩
        exact ⟨d, I.hadd_subset hd₁ hd₂ hd, rfl⟩
      neg_mem' := by
        rintro _ ⟨d, hd, rfl⟩
        exact ⟨-d, I.neg_mem hd, neg_mul d a⟩
      mul_left_mem' := by
        rintro s _ ⟨d, hd, rfl⟩
        exact ⟨s * d, I.mul_left_mem s hd, mul_assoc s d a⟩
      mul_right_mem' := by
        rintro _ s ⟨d, hd, rfl⟩
        exact ⟨d * s, I.mul_right_mem s hd, by ac_rfl⟩ }
  have hle : I * Hyperideal.span ({a} : Set R) ≤ K :=
    mul_le.mpr fun x hx z hz ↦ by
      rcases mem_span_singleton_iff.mp hz with ⟨t, rfl⟩
      exact ⟨x * t, I.mul_right_mem t hx, mul_assoc x t a⟩
  exact hle hy

/-- Nakayama's lemma (annihilator form) for finitely generated hyperideals in a commutative
Krasner hyperring: if `N.FG` and `N ≤ I * N`, then there exist `r : R` and `c ∈ I` with
`r ∈ HyperAdd.hadd 1 (-c)` such that `r * n = 0` for all `n ∈ N`. -/
theorem exists_hadd_one_neg_and_mul_eq_zero_of_fg_of_le_mul (I N : Hyperideal R)
    (hN : N.FG) (hle : N ≤ I * N) :
    ∃ r : R, (∃ c ∈ I, r ∈ HyperAdd.hadd 1 (-c)) ∧ ∀ n ∈ N, r * n = 0 := by
  classical
  obtain ⟨s, hs⟩ := hN
  have hbase : ∃ r : R, (∃ c ∈ I, r ∈ HyperAdd.hadd 1 (-c)) ∧
      ∀ n ∈ N, r * n ∈ I * Hyperideal.span (s : Set R) :=
    ⟨1, ⟨0, I.zero_mem, by simp⟩, fun n hn ↦ by simpa [hs] using hle hn⟩
  have hsub : (s : Set R) ⊆ (N : Set R) := hs ▸ subset_span
  clear hle hs
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨r, hrc, hrn⟩ := hbase
    refine ⟨r, hrc, fun n hn ↦ ?_⟩
    have hbot : Hyperideal.span (∅ : Set R) = ⊥ :=
      le_antisymm (span_le.mpr (by simp)) bot_le
    have hmem := hrn n hn
    rw [Finset.coe_empty, hbot] at hmem
    exact mul_le_right hmem
  | @insert a s has ih =>
    apply ih
    · obtain ⟨r, ⟨c, hcI, hrc⟩, hrn⟩ := hbase
      rw [Finset.coe_insert, Set.insert_subset_iff] at hsub
      have hspan : Hyperideal.span (↑(insert a s) : Set R) =
          Hyperideal.span ({a} : Set R) ⊔ Hyperideal.span (s : Set R) := by
        rw [Finset.coe_insert, ← Set.singleton_union]
        exact giSpan.gc.l_sup
      have hra : r * a ∈ I * Hyperideal.span ({a} : Set R) ⊔ I * Hyperideal.span (s : Set R) := by
        have h := hrn a hsub.1
        rwa [hspan, mul_sup] at h
      rcases mem_sup_iff.mp hra with ⟨y, hy, z, hz, hyz⟩
      rcases mem_mul_span_singleton_iff_left.mp hy with ⟨d, hdI, rfl⟩
      have hza : z ∈ (· * a) '' HyperAdd.hadd r (-d) := by
        rw [NonUnitalKrasnerHyperring.hadd_mul, neg_mul]
        exact AddCanonicalHypergroup.hadd_comm (-(d * a)) (r * a) ▸
          (Polygroup.mem_hadd_rev hyz).2
      rcases hza with ⟨w, hwd, hwz⟩
      change w * a = z at hwz
      have hwmem : w ∈ haddLeft 1 (HyperAdd.hadd (-c) (-d)) := by
        rw [← Polygroup.hadd_assoc]
        exact mem_haddRight_iff.mpr ⟨r, hrc, hwd⟩
      rcases mem_haddLeft_iff.mp hwmem with ⟨v, hv, hwv⟩
      have hvI : -v ∈ I := I.neg_mem (I.hadd_subset (I.neg_mem hcI) (I.neg_mem hdI) hv)
      have hwr : w * r ∈ haddLeft 1 (HyperAdd.hadd (-(-v)) (-(w * c))) := by
        rw [← Polygroup.hadd_assoc]
        refine mem_haddRight_iff.mpr ⟨w, by simpa using hwv, ?_⟩
        have hmul : w * r ∈ (w * ·) '' HyperAdd.hadd 1 (-c) := ⟨r, hrc, rfl⟩
        rw [NonUnitalKrasnerHyperring.mul_hadd, mul_one, mul_neg] at hmul
        exact hmul
      rcases mem_haddLeft_iff.mp hwr with ⟨u, hu, hwu⟩
      refine ⟨w * r, ⟨-u, I.neg_mem (I.hadd_subset (by simpa using hvI)
        (I.neg_mem (I.mul_left_mem w hcI)) hu), by simpa using hwu⟩, fun n hn ↦ ?_⟩
      have hrn' : r * n ∈ I * Hyperideal.span ({a} : Set R) ⊔ I * Hyperideal.span (s : Set R) := by
        have h := hrn n hn
        rwa [hspan, mul_sup] at h
      rcases mem_sup_iff.mp hrn' with ⟨yn, hyn, zn, hzn, hynz⟩
      rcases mem_mul_span_singleton_iff_left.mp hyn with ⟨dn, hdnI, rfl⟩
      have hmul : (w * r) * n ∈ HyperAdd.hadd (w * (dn * a)) (w * zn) := by
        rw [mul_assoc, ← NonUnitalKrasnerHyperring.mul_hadd]
        exact ⟨r * n, hynz, rfl⟩
      have h1 : w * (dn * a) ∈ I * Hyperideal.span (s : Set R) := by
        rw [← mul_assoc, mul_comm w dn, mul_assoc, hwz]
        exact (I * Hyperideal.span (s : Set R)).mul_left_mem dn hz
      exact (I * Hyperideal.span (s : Set R)).hadd_subset h1
        ((I * Hyperideal.span (s : Set R)).mul_left_mem w hzn) hmul
    · rw [Finset.coe_insert, Set.insert_subset_iff] at hsub
      exact hsub.2

/-- Self-multiplication form of Nakayama's lemma: if `N.FG` and `N ≤ I * N`, then there exists
`c ∈ I` such that `c * n = n` for all `n ∈ N`. -/
theorem exists_mem_and_mul_eq_self_of_fg_of_le_mul (I N : Hyperideal R)
    (hN : N.FG) (hle : N ≤ I * N) : ∃ c ∈ I, ∀ n ∈ N, c * n = n := by
  obtain ⟨r, ⟨c, hcI, hrc⟩, hrn⟩ := exists_hadd_one_neg_and_mul_eq_zero_of_fg_of_le_mul I N hN hle
  refine ⟨c, hcI, fun n hn ↦ ?_⟩
  have h0 : (0 : R) ∈ HyperAdd.hadd n (-(c * n)) := by
    have hmul : r * n ∈ (· * n) '' HyperAdd.hadd 1 (-c) := ⟨r, hrc, rfl⟩
    rw [NonUnitalKrasnerHyperring.hadd_mul, one_mul, neg_mul, hrn n hn] at hmul
    exact hmul
  rw [Polygroup.zero_mem_hadd_iff] at h0
  exact neg_injective h0

/-- Every finitely generated idempotent hyperideal (`I * I = I`) in a commutative Krasner
hyperring is principal and generated by an idempotent element `m` (`m * m = m`). -/
theorem exists_idempotent_eq_span_of_fg_of_mul_self {I : Hyperideal R}
    (hfg : I.FG) (hidem : I * I = I) :
    ∃ m : R, m * m = m ∧ I = Hyperideal.span ({m} : Set R) := by
  obtain ⟨m, hmI, hmul⟩ := exists_mem_and_mul_eq_self_of_fg_of_le_mul I I hfg hidem.ge
  refine ⟨m, hmul m hmI, le_antisymm (fun n hn ↦ ?_) ?_⟩
  · exact mem_span_singleton_iff.mpr ⟨n, (mul_comm m n).symm.trans (hmul n hn)⟩
  · exact span_le.mpr (Set.singleton_subset_iff.mpr hmI)

end NakayamaIdempotent

end Hyperideal

namespace CommKrasnerHyperring
variable {R : Type*} [CommKrasnerHyperring R]

/-- Orthogonal complement of an idempotent element `m` (`m * m = m`) in a commutative Krasner
hyperring: there is a unique element `e ∈ HyperAdd.hadd 1 (-m)` satisfying `m * e = 0`. -/
theorem exists_unique_orthogonal_idempotent {m : R} (hm : m * m = m) :
    ∃! e : R, e ∈ HyperAdd.hadd 1 (-m) ∧ m * e = 0 := by
  have h0 : (0 : R) ∈ (m * ·) '' HyperAdd.hadd 1 (-m) := by
    rw [NonUnitalKrasnerHyperring.mul_hadd, mul_one, mul_neg, hm]
    exact Polygroup.zero_mem_hadd_neg m
  rcases h0 with ⟨e, he, hme⟩
  change m * e = 0 at hme
  refine ⟨e, ⟨he, hme⟩, fun e' ⟨he', hme'⟩ ↦ ?_⟩
  have h1e : (1 : R) ∈ HyperAdd.hadd e m := by
    simpa only [neg_neg] using (Polygroup.mem_hadd_rev he).1
  have h1e' : (1 : R) ∈ HyperAdd.hadd e' m := by
    simpa only [neg_neg] using (Polygroup.mem_hadd_rev he').1
  have he_mul : e' ∈ HyperAdd.hadd (e' * e) 0 := by
    have hmul : e' * 1 ∈ (e' * ·) '' HyperAdd.hadd e m := ⟨1, h1e, rfl⟩
    rw [NonUnitalKrasnerHyperring.mul_hadd, mul_one, mul_comm e' m, hme'] at hmul
    exact hmul
  have he'_mul : e ∈ HyperAdd.hadd (e * e') 0 := by
    have hmul : e * 1 ∈ (e * ·) '' HyperAdd.hadd e' m := ⟨1, h1e', rfl⟩
    rw [NonUnitalKrasnerHyperring.mul_hadd, mul_one, mul_comm e m, hme] at hmul
    exact hmul
  rw [Polygroup.hadd_zero, Set.mem_singleton_iff] at he_mul he'_mul
  calc
    e' = e' * e := he_mul
    _ = e * e' := mul_comm e' e
    _ = e := he'_mul.symm

/-- Any orthogonal complement `e ∈ HyperAdd.hadd 1 (-m)` with `m * e = 0` satisfies `e * e = e`
and `1 ∈ HyperAdd.hadd e m`. -/
theorem idempotent_of_mem_hadd_one_neg {m e : R}
    (he : e ∈ HyperAdd.hadd 1 (-m)) (hme : m * e = 0) :
    e * e = e ∧ (1 : R) ∈ HyperAdd.hadd e m := by
  have h1 : (1 : R) ∈ HyperAdd.hadd e m := by
    simpa only [neg_neg] using (Polygroup.mem_hadd_rev he).1
  have hee : e ∈ HyperAdd.hadd (e * e) 0 := by
    have hmul : e * 1 ∈ (e * ·) '' HyperAdd.hadd e m := ⟨1, h1, rfl⟩
    rw [NonUnitalKrasnerHyperring.mul_hadd, mul_one, mul_comm e m, hme] at hmul
    exact hmul
  rw [Polygroup.hadd_zero, Set.mem_singleton_iff] at hee
  exact ⟨hee.symm, h1⟩

/-- Induced commutative unital Krasner hyperring structure on the principal hyperideal
`Hyperideal.span ({e} : Set R)` generated by an idempotent `e` (`e * e = e`), with multiplicative
identity `⟨e, _⟩`. -/
@[instance_reducible] def idempotentSpanHyperring {e : R} (he : e * e = e) :
    CommKrasnerHyperring (Hyperideal.span ({e} : Set R)) where
  __ := (inferInstance : NonUnitalKrasnerHyperring (Hyperideal.span ({e} : Set R)))
  one := ⟨e, Hyperideal.subset_span (Set.mem_singleton e)⟩
  one_mul x := Subtype.ext <| by
    rcases Hyperideal.mem_span_singleton_iff.mp x.property with ⟨r, hr⟩
    change e * x.val = x.val
    rw [← hr, mul_comm e (r * e), mul_assoc, he]
  mul_one x := Subtype.ext <| by
    rcases Hyperideal.mem_span_singleton_iff.mp x.property with ⟨r, hr⟩
    change x.val * e = x.val
    rw [← hr, mul_assoc, he]
  npow n x := Nat.rec ⟨e, Hyperideal.subset_span (Set.mem_singleton e)⟩
    (fun _ ih ↦ ih * x) n
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  mul_comm x y := Subtype.ext (mul_comm x.val y.val)

/-- Peirce decomposition isomorphism `R ≃ KrasnerProd (span {m}) (span {e})` for an idempotent
`m` with orthogonal complement `e ∈ HyperAdd.hadd 1 (-m)` (`m * e = 0`), whenever hyperaddition on
`R` is single-valued (`∀ x y, (HyperAdd.hadd x y).Subsingleton`). -/
noncomputable def peirceEquiv {m e : R} (hm : m * m = m) (he : e ∈ HyperAdd.hadd 1 (-m))
    (hme : m * e = 0) (hsub : ∀ x y : R, (HyperAdd.hadd x y).Subsingleton) :
    KrasnerEquiv R
      (KrasnerProd (Hyperideal.span ({m} : Set R)) (Hyperideal.span ({e} : Set R))) :=
  let he_idem : e * e = e := (idempotent_of_mem_hadd_one_neg he hme).1
  let h1em : (1 : R) ∈ HyperAdd.hadd e m := (idempotent_of_mem_hadd_one_neg he hme).2
  { toFun := fun x ↦
      ⟨⟨m * x, Hyperideal.mem_span_singleton_iff.mpr ⟨x, mul_comm x m⟩⟩,
       ⟨e * x, Hyperideal.mem_span_singleton_iff.mpr ⟨x, mul_comm x e⟩⟩⟩
    invFun := fun p ↦ Classical.choose (Polygroup.hadd_nonempty p.fst.val p.snd.val)
    left_inv := fun x ↦ by
      have hmem : Classical.choose (Polygroup.hadd_nonempty (m * x) (e * x)) ∈
          HyperAdd.hadd (m * x) (e * x) :=
        Classical.choose_spec (Polygroup.hadd_nonempty (m * x) (e * x))
      have hxmem : x ∈ HyperAdd.hadd (m * x) (e * x) := by
        have hmul : 1 * x ∈ (· * x) '' HyperAdd.hadd m e :=
          ⟨1, AddCanonicalHypergroup.hadd_comm e m ▸ h1em, rfl⟩
        rw [NonUnitalKrasnerHyperring.hadd_mul, one_mul] at hmul
        exact hmul
      exact hsub (m * x) (e * x) hmem hxmem
    right_inv := fun p ↦ by
      set w := Classical.choose (Polygroup.hadd_nonempty p.fst.val p.snd.val)
      have hw : w ∈ HyperAdd.hadd p.fst.val p.snd.val :=
        Classical.choose_spec (Polygroup.hadd_nonempty p.fst.val p.snd.val)
      have hmw : m * w = p.fst.val := by
        have h1 : m * w ∈ HyperAdd.hadd (m * p.fst.val) (m * p.snd.val) :=
          NonUnitalKrasnerHyperring.mul_hadd m p.fst.val p.snd.val ▸ ⟨w, hw, rfl⟩
        rcases Hyperideal.mem_span_singleton_iff.mp p.fst.property with ⟨r, hr⟩
        rcases Hyperideal.mem_span_singleton_iff.mp p.snd.property with ⟨s, hs⟩
        have hm1 : m * p.fst.val = p.fst.val := by
          rw [← hr, mul_comm m (r * m), mul_assoc, hm]
        have hm2 : m * p.snd.val = 0 := by
          rw [← hs, mul_comm s e, ← mul_assoc, hme, zero_mul]
        rw [hm1, hm2, Polygroup.hadd_zero, Set.mem_singleton_iff] at h1
        exact h1
      have hew : e * w = p.snd.val := by
        have h1 : e * w ∈ HyperAdd.hadd (e * p.fst.val) (e * p.snd.val) :=
          NonUnitalKrasnerHyperring.mul_hadd e p.fst.val p.snd.val ▸ ⟨w, hw, rfl⟩
        rcases Hyperideal.mem_span_singleton_iff.mp p.fst.property with ⟨r, hr⟩
        rcases Hyperideal.mem_span_singleton_iff.mp p.snd.property with ⟨s, hs⟩
        have he1 : e * p.fst.val = 0 := by
          rw [← hr, mul_comm e (r * m), mul_assoc, hme, mul_zero]
        have he2 : e * p.snd.val = p.snd.val := by
          rw [← hs, mul_comm e (s * e), mul_assoc, he_idem]
        rw [he1, he2, Polygroup.zero_hadd, Set.mem_singleton_iff] at h1
        exact h1
      exact KrasnerProd.ext (Subtype.ext hmw) (Subtype.ext hew)
    map_zero' := KrasnerProd.ext (Subtype.ext (mul_zero m)) (Subtype.ext (mul_zero e))
    image_hadd' := fun x y ↦ by
      ext p
      simp only [Set.mem_image]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [KrasnerProd.mem_hadd_iff]
        refine ⟨?_, ?_⟩
        · change m * z ∈ HyperAdd.hadd (m * x) (m * y)
          rw [← NonUnitalKrasnerHyperring.mul_hadd]
          exact ⟨z, hz, rfl⟩
        · change e * z ∈ HyperAdd.hadd (e * x) (e * y)
          rw [← NonUnitalKrasnerHyperring.mul_hadd]
          exact ⟨z, hz, rfl⟩
      · intro hp
        rw [KrasnerProd.mem_hadd_iff] at hp
        obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty x y
        refine ⟨z, hz, KrasnerProd.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
        · have hz1 : m * z ∈ HyperAdd.hadd (m * x) (m * y) :=
            NonUnitalKrasnerHyperring.mul_hadd m x y ▸ ⟨z, hz, rfl⟩
          exact hsub (m * x) (m * y) hz1 hp.1
        · have hz2 : e * z ∈ HyperAdd.hadd (e * x) (e * y) :=
            NonUnitalKrasnerHyperring.mul_hadd e x y ▸ ⟨z, hz, rfl⟩
          exact hsub (e * x) (e * y) hz2 hp.2
    map_mul' := fun x y ↦ KrasnerProd.ext
      (Subtype.ext (by change m * (x * y) = (m * x) * (m * y)
                       calc m * (x * y) = (m * m) * (x * y) := by rw [hm]
                         _ = (m * x) * (m * y) := by ac_rfl))
      (Subtype.ext (by change e * (x * y) = (e * x) * (e * y)
                       calc e * (x * y) = (e * e) * (x * y) := by rw [he_idem]
                         _ = (e * x) * (e * y) := by ac_rfl)) }

/-- Forward evaluation of `CommKrasnerHyperring.peirceEquiv`. -/
@[simp, grind =] theorem peirceEquiv_apply {m e : R} (hm : m * m = m)
    (he : e ∈ HyperAdd.hadd 1 (-m)) (hme : m * e = 0)
    (hsub : ∀ x y : R, (HyperAdd.hadd x y).Subsingleton) (x : R) :
    peirceEquiv hm he hme hsub x =
      ⟨⟨m * x, Hyperideal.mem_span_singleton_iff.mpr ⟨x, mul_comm x m⟩⟩,
       ⟨e * x, Hyperideal.mem_span_singleton_iff.mpr ⟨x, mul_comm x e⟩⟩⟩ := rfl

/-- The inverse of `CommKrasnerHyperring.peirceEquiv` sends `(p, q)` to the unique element of
`HyperAdd.hadd p.1 q.1`. -/
theorem peirceEquiv_symm_mem_hadd {m e : R} (hm : m * m = m)
    (he : e ∈ HyperAdd.hadd 1 (-m)) (hme : m * e = 0)
    (hsub : ∀ x y : R, (HyperAdd.hadd x y).Subsingleton)
    (p : KrasnerProd (Hyperideal.span ({m} : Set R)) (Hyperideal.span ({e} : Set R))) :
    (peirceEquiv hm he hme hsub).symm p ∈ HyperAdd.hadd p.fst.val p.snd.val :=
  Classical.choose_spec (Polygroup.hadd_nonempty p.fst.val p.snd.val)

/-- `CommKrasnerHyperring.peirceEquiv` maps `1` to the product identity `(⟨m, _⟩, ⟨e, _⟩)`. -/
theorem peirceEquiv_one {m e : R} (hm : m * m = m)
    (he : e ∈ HyperAdd.hadd 1 (-m)) (hme : m * e = 0)
    (hsub : ∀ x y : R, (HyperAdd.hadd x y).Subsingleton) :
    peirceEquiv hm he hme hsub 1 =
      ⟨⟨m, Hyperideal.subset_span (Set.mem_singleton m)⟩,
       ⟨e, Hyperideal.subset_span (Set.mem_singleton e)⟩⟩ :=
  KrasnerProd.ext (Subtype.ext (mul_one m)) (Subtype.ext (mul_one e))

end CommKrasnerHyperring

end
