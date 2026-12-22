/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Heyting.PseudocomplementedPoset

/-!
# Relatively and Sectionally Pseudocomplemented Posets

Order-theoretic theory of relatively pseudocomplemented posets (Rudeanu, 1985; Chajda and Länger,
2018) and sectionally / strongly sectionally pseudocomplemented posets (Chajda, Länger, and
Paseka, 2021) without assuming binary joins or meets. All definitions and results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Order.IsRelPseudocomplementedQuadruple`, `Order.IsRelPseudocomplementedPoset`: relatively
  pseudocomplemented quadruples `(imp, one)` and posets with top `⊤`.
- `Order.IsSectPseudocomplementedPoset`, `Order.IsSectPseudocomplementedWithTop`: sectionally
  pseudocomplemented posets (with and without a distinguished top element `one`).
- `Order.IsStronglySectPseudocomplementedQuadruple`,
  `Order.IsStronglySectPseudocomplementedPoset`: strongly sectionally pseudocomplemented
  quadruples `(sectImp, one)` and posets with top `⊤` satisfying `x ≤ sectImp (sectImp x y) y`.

## Main results

- `Order.isRelPseudocomplementedQuadruple_iff_three`, `Order.isRelPseudocomplementedPoset_iff_two`,
  `Order.isTop_imp_self_of_forall_isGreatest`,
  `Order.IsRelPseudocomplementedQuadruple.lowerBounds_pair_subset_iff_le_imp`,
  `Order.IsRelPseudocomplementedPoset.isPseudocomplementedPoset`,
  `Order.isRelPseudocomplementedPoset_himp`: characterization, residuation, fundamental
  identities, induced unary pseudocomplementation, and Heyting algebra bridge for relatively
  pseudocomplemented posets.
- `Order.IsRelPseudocomplementedQuadruple.isDistribPoset`,
  `Order.IsRelPseudocomplementedPoset.isDistribPoset`: the Chajda–Länger theorem proving that
  every relatively pseudocomplemented poset is a Larmerová–Rachůnek distributive poset.
- `Order.isSectPseudocomplementedPoset_iff_three`,
  `Order.lowerBounds_insert_upperBounds_eq_iff_isGLB`,
  `Order.IsSectPseudocomplementedPoset.isGLB_sectImp_of_le`,
  `Order.IsSectPseudocomplementedPoset.isGLB_iff_le_and_le_sectImp_of_le`,
  `Order.IsSectPseudocomplementedPoset.le_sectImp_sectImp_of_le`,
  `Order.IsSectPseudocomplementedPoset.isPseudocomplementedPoset`: characterization, sectional
  greatest-lower-bound residuation laws, and induced unary pseudocomplementation for sectionally
  pseudocomplemented posets.
- `Order.IsRelPseudocomplementedQuadruple.isStronglySectPseudocomplementedQuadruple`,
  `Order.IsRelPseudocomplementedPoset.isStronglySectPseudocomplementedPoset`,
  `Order.isStronglySectPseudocomplementedPoset_of_heytingAlgebra`: embedding of relatively
  pseudocomplemented posets and Heyting algebras into strongly sectionally pseudocomplemented
  posets.

## References

- I. Chajda and H. Länger, *Relatively pseudocomplemented posets*, Mathematica Bohemica (2018),
  `doi:10.21136/mb.2017.0037-16`.
- I. Chajda, H. Länger, and J. Paseka, *Sectionally pseudocomplemented posets*, Order (2021),
  `doi:10.1007/s11083-021-09555-6`, `arXiv:1905.09343`.
- G. Grätzer, *Lattice Theory: Foundation*, Birkhäuser/Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`, `MR2768581`.
* Ivan Chajda, Helmut Länger, *Algebras describing pseudocomplemented, relatively
  pseudocomplemented and sectionally pseudocomplemented posets*, arXiv:2103.12582 (2021) (source
  licensed under CC BY 4.0).

## Tags

relatively pseudocomplemented poset, sectionally pseudocomplemented poset, distributive poset,
Heyting algebra, residuation
-/

public section

open Set

namespace Order

private lemma mem_upperBounds_singleton {Q : Type*} [Preorder Q] {a u : Q} :
    u ∈ upperBounds ({a} : Set Q) ↔ a ≤ u := by simp

private lemma mem_lowerBounds_singleton {Q : Type*} [Preorder Q] {a l : Q} :
    l ∈ lowerBounds ({a} : Set Q) ↔ l ≤ a := by simp

private lemma mem_upperBounds_pair {Q : Type*} [Preorder Q] {a b u : Q} :
    u ∈ upperBounds ({a, b} : Set Q) ↔ a ≤ u ∧ b ≤ u := by
  simp [upperBounds_insert, upperBounds_singleton]

private lemma mem_lowerBounds_pair {Q : Type*} [Preorder Q] {a b l : Q} :
    l ∈ lowerBounds ({a, b} : Set Q) ↔ l ≤ a ∧ l ≤ b := by
  simp [lowerBounds_insert, lowerBounds_singleton]

private lemma lowerBounds_upperBounds_lowerBounds {Q : Type*} [Preorder Q] (s : Set Q) :
    lowerBounds (upperBounds (lowerBounds s)) = lowerBounds s :=
  Subset.antisymm (lowerBounds_mono_set (subset_upperBounds_lowerBounds s))
    (subset_lowerBounds_upperBounds (lowerBounds s))

private lemma lowerBounds_upperBounds_subset_insert {Q : Type*} [PartialOrder Q] (x y z : Q) :
    lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z})) ⊆
      lowerBounds (insert z (upperBounds {x, y})) := by
  apply lowerBounds_mono_set
  rintro t (htz | htxy) l (hlxz | hlyz)
  · exact htz.symm ▸ (mem_lowerBounds_pair.mp hlxz).2
  · exact htz.symm ▸ (mem_lowerBounds_pair.mp hlyz).2
  · exact (mem_lowerBounds_pair.mp hlxz).1.trans (mem_upperBounds_pair.mp htxy).1
  · exact (mem_lowerBounds_pair.mp hlyz).1.trans (mem_upperBounds_pair.mp htxy).2

/-! ### 1. Relatively Pseudocomplemented Posets -/

section RelPseudocomplementedQuadruple
variable {P : Type*} [PartialOrder P] {imp : P → P → P} {one : P}

/-- A binary operation `imp : P → P → P` and element `one : P` on a poset `P` form a relatively
pseudocomplemented quadruple if `one` is the greatest element of `P` and for all `x y : P`,
`imp x y` is the greatest element `z : P` satisfying `lowerBounds {x, z} ⊆ lowerBounds {y}`. -/
def IsRelPseudocomplementedQuadruple (imp : P → P → P) (one : P) : Prop :=
  (∀ x : P, x ≤ one) ∧
    ∀ x y : P, IsGreatest {z : P | lowerBounds {x, z} ⊆ lowerBounds {y}} (imp x y)

/-- Unfolding equivalence for `Order.IsRelPseudocomplementedQuadruple`. -/
@[grind =] theorem isRelPseudocomplementedQuadruple_iff :
    IsRelPseudocomplementedQuadruple imp one ↔
      (∀ x : P, x ≤ one) ∧
        ∀ x y : P, IsGreatest {z : P | lowerBounds {x, z} ⊆ lowerBounds {y}} (imp x y) := Iff.rfl

/-- Unfolding equation for `Order.IsRelPseudocomplementedQuadruple`. -/
theorem isRelPseudocomplementedQuadruple_def (imp : P → P → P) (one : P) :
    IsRelPseudocomplementedQuadruple imp one =
      ((∀ x : P, x ≤ one) ∧
        ∀ x y : P, IsGreatest {z : P | lowerBounds {x, z} ⊆ lowerBounds {y}} (imp x y)) :=
  propext isRelPseudocomplementedQuadruple_iff

/-- Three-condition characterization of a relatively pseudocomplemented quadruple `(imp, one)`:
`one` is greatest, `lowerBounds {x, imp x y} ⊆ lowerBounds {y}` for all `x y`, and
`lowerBounds {x, z} ⊆ lowerBounds {y}` implies `z ≤ imp x y`. -/
theorem isRelPseudocomplementedQuadruple_iff_three :
    IsRelPseudocomplementedQuadruple imp one ↔
      (∀ x : P, x ≤ one) ∧
        (∀ x y : P, lowerBounds {x, imp x y} ⊆ lowerBounds {y}) ∧
        (∀ x y z : P, lowerBounds {x, z} ⊆ lowerBounds {y} → z ≤ imp x y) := by
  rw [isRelPseudocomplementedQuadruple_iff]
  exact and_congr_right' ⟨fun h ↦ ⟨fun x y ↦ (h x y).1, fun x y z hz ↦ (h x y).2 hz⟩,
    fun ⟨h1, h2⟩ x y ↦ ⟨h1 x y, fun z hz ↦ h2 x y z hz⟩⟩

/-- Even without assuming a distinguished top element, if `imp x y` is the greatest element `z`
with `lowerBounds {x, z} ⊆ lowerBounds {y}` for all `x y : P`, then `imp x x` is a top element of
`P` for every `x : P`. -/
theorem isTop_imp_self_of_forall_isGreatest
    (h : ∀ x y : P, IsGreatest {z : P | lowerBounds {x, z} ⊆ lowerBounds {y}} (imp x y))
    (x : P) : IsTop (imp x x) :=
  fun _ ↦ (h x x).2 fun _ hw ↦ mem_lowerBounds_singleton.mpr (mem_lowerBounds_pair.mp hw).1

/-- Order-theoretic Modus Ponens in a relatively pseudocomplemented quadruple:
`lowerBounds {a, imp a b} ⊆ lowerBounds {b}` for all `a b : P`. -/
theorem IsRelPseudocomplementedQuadruple.lowerBounds_pair_imp_subset
    (h : IsRelPseudocomplementedQuadruple imp one) (a b : P) :
    lowerBounds {a, imp a b} ⊆ lowerBounds {b} :=
  (h.2 a b).1

/-- Residuation equivalence in a relatively pseudocomplemented quadruple:
`lowerBounds {a, c} ⊆ lowerBounds {b}` holds if and only if `c ≤ imp a b`. -/
theorem IsRelPseudocomplementedQuadruple.lowerBounds_pair_subset_iff_le_imp
    (h : IsRelPseudocomplementedQuadruple imp one) {a b c : P} :
    lowerBounds {a, c} ⊆ lowerBounds {b} ↔ c ≤ imp a b := by
  refine ⟨fun hc ↦ (h.2 a b).2 hc, fun hc w hw ↦ (h.2 a b).1 ?_⟩
  obtain ⟨hwa, hwc⟩ := mem_lowerBounds_pair.mp hw
  exact mem_lowerBounds_pair.mpr ⟨hwa, hwc.trans hc⟩

/-- In a relatively pseudocomplemented quadruple, `y ≤ imp x y` holds for all `x y : P`. -/
theorem IsRelPseudocomplementedQuadruple.right_le_imp
    (h : IsRelPseudocomplementedQuadruple imp one) (x y : P) : y ≤ imp x y := by
  rw [← h.lowerBounds_pair_subset_iff_le_imp]
  exact fun _ hw ↦ mem_lowerBounds_singleton.mpr (mem_lowerBounds_pair.mp hw).2

/-- Self-implication law in a relatively pseudocomplemented quadruple: `imp x x = one` for every
`x : P`. -/
theorem IsRelPseudocomplementedQuadruple.imp_self_eq_one
    (h : IsRelPseudocomplementedQuadruple imp one) (x : P) : imp x x = one :=
  le_antisymm (h.1 (imp x x)) (isTop_imp_self_of_forall_isGreatest h.2 x one)

/-- Left top-implication law in a relatively pseudocomplemented quadruple: `imp one x = x` for
every `x : P`. -/
theorem IsRelPseudocomplementedQuadruple.one_imp_eq
    (h : IsRelPseudocomplementedQuadruple imp one) (x : P) : imp one x = x := by
  refine le_antisymm ?_ (h.right_le_imp one x)
  have hmem : imp one x ∈ lowerBounds {one, imp one x} :=
    mem_lowerBounds_pair.mpr ⟨h.1 (imp one x), le_rfl⟩
  exact h.lowerBounds_pair_imp_subset one x hmem (mem_singleton x)

/-- Double-implication inflation in a relatively pseudocomplemented quadruple:
`x ≤ imp (imp x y) y` for all `x y : P`. -/
theorem IsRelPseudocomplementedQuadruple.le_imp_imp_self
    (h : IsRelPseudocomplementedQuadruple imp one) (x y : P) : x ≤ imp (imp x y) y := by
  rw [← h.lowerBounds_pair_subset_iff_le_imp, pair_comm]
  exact h.lowerBounds_pair_imp_subset x y

/-- Chajda–Länger theorem (quadruple form): every poset admitting a relatively pseudocomplemented
quadruple `(imp, one)` is a Larmerová–Rachůnek distributive poset. -/
theorem IsRelPseudocomplementedQuadruple.isDistribPoset
    (h : IsRelPseudocomplementedQuadruple imp one) : IsDistribPoset P := by
  rw [isDistribPoset_iff_lowerBounds]
  intro x y z
  refine Subset.antisymm (fun w hw u hu ↦ ?_) (lowerBounds_upperBounds_subset_insert x y z)
  have hxz : x ≤ imp z u := by
    rw [← h.lowerBounds_pair_subset_iff_le_imp, pair_comm]
    exact fun _ ht ↦ mem_lowerBounds_singleton.mpr (hu (Or.inl ht))
  have hyz : y ≤ imp z u := by
    rw [← h.lowerBounds_pair_subset_iff_le_imp, pair_comm]
    exact fun _ ht ↦ mem_lowerBounds_singleton.mpr (hu (Or.inr ht))
  have hw_lb : w ∈ lowerBounds {z, imp z u} :=
    mem_lowerBounds_pair.mpr ⟨hw (mem_insert z _),
      hw (mem_insert_of_mem z (mem_upperBounds_pair.mpr ⟨hxz, hyz⟩))⟩
  exact h.lowerBounds_pair_imp_subset z u hw_lb (mem_singleton u)

end RelPseudocomplementedQuadruple

/-- A poset `P` with top `⊤` is relatively pseudocomplemented by `imp : P → P → P` if
`(P, ≤, imp, ⊤)` is a relatively pseudocomplemented quadruple, i.e., for all `x y : P`, `imp x y`
is the greatest element `z : P` satisfying `lowerBounds {x, z} ⊆ lowerBounds {y}`. -/
def IsRelPseudocomplementedPoset (P : Type*) [PartialOrder P] [OrderTop P]
    (imp : P → P → P) : Prop :=
  IsRelPseudocomplementedQuadruple imp (⊤ : P)

/-- Specialization of `Order.IsRelPseudocomplementedQuadruple` at `one = ⊤`. -/
@[simp] theorem isRelPseudocomplementedQuadruple_top_iff {P : Type*} [PartialOrder P]
    [OrderTop P] {imp : P → P → P} :
    IsRelPseudocomplementedQuadruple imp (⊤ : P) ↔ IsRelPseudocomplementedPoset P imp := Iff.rfl

/-- Unfolding equation for `Order.IsRelPseudocomplementedPoset`. -/
theorem isRelPseudocomplementedPoset_def (P : Type*) [PartialOrder P] [OrderTop P]
    (imp : P → P → P) :
    IsRelPseudocomplementedPoset P imp = IsRelPseudocomplementedQuadruple imp (⊤ : P) :=
  propext isRelPseudocomplementedQuadruple_top_iff.symm

section RelPseudocomplementedPoset
variable {P : Type*} [PartialOrder P] [OrderTop P] {imp : P → P → P}

/-- Characterization of `Order.IsRelPseudocomplementedPoset` via greatest relative lower-cone
bounds. -/
@[grind =] theorem isRelPseudocomplementedPoset_iff :
    IsRelPseudocomplementedPoset P imp ↔
      ∀ x y : P, IsGreatest {z : P | lowerBounds {x, z} ⊆ lowerBounds {y}} (imp x y) :=
  and_iff_right (fun _ ↦ le_top)

/-- Two-condition characterization of a relatively pseudocomplemented poset with top `⊤`:
`lowerBounds {x, imp x y} ⊆ lowerBounds {y}` for all `x y`, and
`lowerBounds {x, z} ⊆ lowerBounds {y}` implies `z ≤ imp x y`. -/
theorem isRelPseudocomplementedPoset_iff_two :
    IsRelPseudocomplementedPoset P imp ↔
      (∀ x y : P, lowerBounds {x, imp x y} ⊆ lowerBounds {y}) ∧
        (∀ x y z : P, lowerBounds {x, z} ⊆ lowerBounds {y} → z ≤ imp x y) := by
  rw [isRelPseudocomplementedPoset_def, isRelPseudocomplementedQuadruple_iff_three]
  exact and_iff_right (fun _ ↦ le_top)

/-- Order-theoretic Modus Ponens in a relatively pseudocomplemented poset:
`lowerBounds {a, imp a b} ⊆ lowerBounds {b}` for all `a b : P`. -/
theorem IsRelPseudocomplementedPoset.lowerBounds_pair_imp_subset
    (h : IsRelPseudocomplementedPoset P imp) (a b : P) :
    lowerBounds {a, imp a b} ⊆ lowerBounds {b} :=
  (h.2 a b).1

/-- Residuation equivalence in a relatively pseudocomplemented poset:
`lowerBounds {a, c} ⊆ lowerBounds {b}` holds if and only if `c ≤ imp a b`. -/
theorem IsRelPseudocomplementedPoset.lowerBounds_pair_subset_iff_le_imp
    (h : IsRelPseudocomplementedPoset P imp) {a b c : P} :
    lowerBounds {a, c} ⊆ lowerBounds {b} ↔ c ≤ imp a b :=
  (isRelPseudocomplementedQuadruple_top_iff.mpr h).lowerBounds_pair_subset_iff_le_imp

/-- In a relatively pseudocomplemented poset, `y ≤ imp x y` holds for all `x y : P`. -/
theorem IsRelPseudocomplementedPoset.right_le_imp (h : IsRelPseudocomplementedPoset P imp)
    (x y : P) : y ≤ imp x y :=
  (isRelPseudocomplementedQuadruple_top_iff.mpr h).right_le_imp x y

/-- Self-implication law in a relatively pseudocomplemented poset: `imp x x = ⊤` for every
`x : P`. -/
theorem IsRelPseudocomplementedPoset.imp_self_eq_top (h : IsRelPseudocomplementedPoset P imp)
    (x : P) : imp x x = ⊤ :=
  (isRelPseudocomplementedQuadruple_top_iff.mpr h).imp_self_eq_one x

/-- Left top-implication law in a relatively pseudocomplemented poset: `imp ⊤ x = x` for every
`x : P`. -/
theorem IsRelPseudocomplementedPoset.top_imp_eq (h : IsRelPseudocomplementedPoset P imp) (x : P) :
    imp ⊤ x = x :=
  (isRelPseudocomplementedQuadruple_top_iff.mpr h).one_imp_eq x

/-- Double-implication inflation in a relatively pseudocomplemented poset:
`x ≤ imp (imp x y) y` for all `x y : P`. -/
theorem IsRelPseudocomplementedPoset.le_imp_imp_self (h : IsRelPseudocomplementedPoset P imp)
    (x y : P) : x ≤ imp (imp x y) y :=
  (isRelPseudocomplementedQuadruple_top_iff.mpr h).le_imp_imp_self x y

/-- Induced unary pseudocomplementation `fun x ↦ imp x ⊥` on a relatively pseudocomplemented poset
with bottom `⊥`. -/
theorem IsRelPseudocomplementedPoset.isPseudocomplementedPoset [OrderBot P]
    (h : IsRelPseudocomplementedPoset P imp) : IsPseudocomplementedPoset P (fun x ↦ imp x ⊥) := by
  rw [isPseudocomplementedPoset_iff]
  intro x
  have hset : {y : P | lowerBounds {x, y} = {⊥}} =
      {y : P | lowerBounds {x, y} ⊆ lowerBounds {⊥}} := by
    ext y
    simp only [mem_ofPred_eq, lowerBounds_singleton, Iic_bot]
    exact ⟨fun hy ↦ hy.subset,
      fun hy ↦ Subset.antisymm hy (singleton_subset_iff.mpr (bot_mem_lowerBounds _))⟩
  rw [hset]
  exact h.2 x ⊥

/-- Chajda–Länger theorem: every relatively pseudocomplemented poset is a Larmerová–Rachůnek
distributive poset. -/
theorem IsRelPseudocomplementedPoset.isDistribPoset (h : IsRelPseudocomplementedPoset P imp) :
    IsDistribPoset P :=
  (isRelPseudocomplementedQuadruple_top_iff.mpr h).isDistribPoset

end RelPseudocomplementedPoset

/-- Every Heyting algebra is a relatively pseudocomplemented poset under Heyting implication
`(· ⇨ ·)`. -/
theorem isRelPseudocomplementedPoset_himp {P : Type*} [HeytingAlgebra P] :
    IsRelPseudocomplementedPoset P (· ⇨ ·) := by
  rw [isRelPseudocomplementedPoset_iff_two]
  refine ⟨fun x y w hw ↦ ?_, fun x y z hz ↦ ?_⟩
  · obtain ⟨hwx, hwimp⟩ := mem_lowerBounds_pair.mp hw
    exact mem_lowerBounds_singleton.mpr ((le_inf hwx hwimp).trans inf_himp_le)
  · rw [le_himp_iff]
    exact hz (mem_lowerBounds_pair.mpr ⟨inf_le_right, inf_le_left⟩) (mem_singleton y)

/-! ### 2. Sectionally and Strongly Sectionally Pseudocomplemented Posets -/

/-- A poset `P` is sectionally pseudocomplemented by `sectImp : P → P → P` if for all `x y : P`,
`sectImp x y` is the greatest element `z : P` satisfying
`lowerBounds (insert z (upperBounds {x, y})) = lowerBounds {y}`. -/
def IsSectPseudocomplementedPoset (P : Type*) [PartialOrder P] (sectImp : P → P → P) : Prop :=
  ∀ x y : P,
    IsGreatest {z : P | lowerBounds (insert z (upperBounds {x, y})) = lowerBounds {y}}
      (sectImp x y)

/-- Unfolding equivalence for `Order.IsSectPseudocomplementedPoset`. -/
@[grind =] theorem isSectPseudocomplementedPoset_iff {P : Type*} [PartialOrder P]
    {sectImp : P → P → P} :
    IsSectPseudocomplementedPoset P sectImp ↔
      ∀ x y : P,
        IsGreatest {z : P | lowerBounds (insert z (upperBounds {x, y})) = lowerBounds {y}}
          (sectImp x y) := Iff.rfl

/-- Unfolding equation for `Order.IsSectPseudocomplementedPoset`. -/
theorem isSectPseudocomplementedPoset_def (P : Type*) [PartialOrder P] (sectImp : P → P → P) :
    IsSectPseudocomplementedPoset P sectImp =
      (∀ x y : P,
        IsGreatest {z : P | lowerBounds (insert z (upperBounds {x, y})) = lowerBounds {y}}
          (sectImp x y)) :=
  propext isSectPseudocomplementedPoset_iff

section SectPseudocomplemented
variable {P : Type*} [PartialOrder P] {sectImp : P → P → P} {one : P}

/-- A binary operation `sectImp : P → P → P` and element `one : P` on a poset `P` form a
sectionally pseudocomplemented poset with top `one` if `P` is sectionally pseudocomplemented by
`sectImp` and `one` is the greatest element of `P`. -/
def IsSectPseudocomplementedWithTop (sectImp : P → P → P) (one : P) : Prop :=
  IsSectPseudocomplementedPoset P sectImp ∧ ∀ x : P, x ≤ one

/-- Unfolding equivalence for `Order.IsSectPseudocomplementedWithTop`. -/
@[grind =] theorem isSectPseudocomplementedWithTop_iff :
    IsSectPseudocomplementedWithTop sectImp one ↔
      IsSectPseudocomplementedPoset P sectImp ∧ ∀ x : P, x ≤ one := Iff.rfl

/-- Unfolding equation for `Order.IsSectPseudocomplementedWithTop`. -/
theorem isSectPseudocomplementedWithTop_def (sectImp : P → P → P) (one : P) :
    IsSectPseudocomplementedWithTop sectImp one =
      (IsSectPseudocomplementedPoset P sectImp ∧ ∀ x : P, x ≤ one) :=
  propext isSectPseudocomplementedWithTop_iff

/-- A binary operation `sectImp : P → P → P` and element `one : P` on a poset `P` form a strongly
sectionally pseudocomplemented quadruple if `(sectImp, one)` is sectionally pseudocomplemented with
top `one` and `x ≤ sectImp (sectImp x y) y` holds for all `x y : P`. -/
def IsStronglySectPseudocomplementedQuadruple (sectImp : P → P → P) (one : P) : Prop :=
  IsSectPseudocomplementedWithTop sectImp one ∧ ∀ x y : P, x ≤ sectImp (sectImp x y) y

/-- Unfolding equivalence for `Order.IsStronglySectPseudocomplementedQuadruple`. -/
@[grind =] theorem isStronglySectPseudocomplementedQuadruple_iff :
    IsStronglySectPseudocomplementedQuadruple sectImp one ↔
      IsSectPseudocomplementedWithTop sectImp one ∧ ∀ x y : P, x ≤ sectImp (sectImp x y) y :=
  Iff.rfl

/-- Unfolding equation for `Order.IsStronglySectPseudocomplementedQuadruple`. -/
theorem isStronglySectPseudocomplementedQuadruple_def (sectImp : P → P → P) (one : P) :
    IsStronglySectPseudocomplementedQuadruple sectImp one =
      (IsSectPseudocomplementedWithTop sectImp one ∧ ∀ x y : P, x ≤ sectImp (sectImp x y) y) :=
  propext isStronglySectPseudocomplementedQuadruple_iff

private lemma lowerBounds_singleton_subset_insert_upperBounds_iff {x y z : P} :
    lowerBounds {y} ⊆ lowerBounds (insert z (upperBounds {x, y})) ↔ y ≤ z := by
  constructor
  · exact fun h ↦ h (mem_lowerBounds_singleton.mpr le_rfl) (mem_insert z _)
  · rintro hyz w hw u (huz | huxy)
    · exact (hw (mem_singleton y)).trans (huz.symm ▸ hyz)
    · exact (hw (mem_singleton y)).trans (mem_upperBounds_pair.mp huxy).2

/-- Three-condition characterization of a sectionally pseudocomplemented poset: `y ≤ sectImp x y`
for all `x y`, `lowerBounds (insert (sectImp x y) (upperBounds {x, y})) ⊆ lowerBounds {y}` for all
`x y`, and `lowerBounds (insert z (upperBounds {x, y})) = lowerBounds {y}` implies
`z ≤ sectImp x y`. -/
theorem isSectPseudocomplementedPoset_iff_three :
    IsSectPseudocomplementedPoset P sectImp ↔
      (∀ x y : P, y ≤ sectImp x y) ∧
        (∀ x y : P, lowerBounds (insert (sectImp x y) (upperBounds {x, y})) ⊆ lowerBounds {y}) ∧
        (∀ x y z : P,
          lowerBounds (insert z (upperBounds {x, y})) = lowerBounds {y} → z ≤ sectImp x y) := by
  rw [isSectPseudocomplementedPoset_iff]
  refine ⟨fun h ↦ ⟨fun x y ↦ lowerBounds_singleton_subset_insert_upperBounds_iff.mp
    ((h x y).1).superset, fun x y ↦ ((h x y).1).subset, fun x y z hz ↦ (h x y).2 hz⟩, ?_⟩
  rintro ⟨h1, h2, h3⟩ x y
  exact ⟨Subset.antisymm (h2 x y)
    (lowerBounds_singleton_subset_insert_upperBounds_iff.mpr (h1 x y)), fun z hz ↦ h3 x y z hz⟩

/-- In a sectionally pseudocomplemented poset, `y ≤ sectImp x y` holds for all `x y : P`. -/
theorem IsSectPseudocomplementedPoset.right_le_sectImp
    (h : IsSectPseudocomplementedPoset P sectImp) (x y : P) : y ≤ sectImp x y :=
  (isSectPseudocomplementedPoset_iff_three.mp h).1 x y

/-- In any sectionally pseudocomplemented poset, `sectImp x x` is the greatest element of the
principal upper section `upperBounds {x}`. -/
theorem IsSectPseudocomplementedPoset.isGreatest_upperBounds_self
    (h : IsSectPseudocomplementedPoset P sectImp) (x : P) :
    IsGreatest (upperBounds {x}) (sectImp x x) := by
  have hset : {z : P | lowerBounds (insert z (upperBounds {x, x})) = lowerBounds {x}} =
      upperBounds {x} := by
    ext z
    simp only [mem_ofPred_eq]
    refine ⟨fun hz ↦ mem_upperBounds_singleton.mpr
      (lowerBounds_singleton_subset_insert_upperBounds_iff.mp hz.superset), fun hz ↦ ?_⟩
    rw [pair_eq_singleton, insert_eq_of_mem hz, upperBounds_singleton, lowerBounds_Ici,
      lowerBounds_singleton]
  rw [← hset]
  exact h x x

/-- Self-implication law in a sectionally pseudocomplemented poset with top `one`:
`sectImp x x = one` for every `x : P`. -/
theorem IsSectPseudocomplementedWithTop.sectImp_self_eq_one
    (h : IsSectPseudocomplementedWithTop sectImp one) (x : P) : sectImp x x = one :=
  le_antisymm (h.2 (sectImp x x))
    ((h.1.isGreatest_upperBounds_self x).2 (mem_upperBounds_singleton.mpr (h.2 x)))

/-- Left top-implication law in a sectionally pseudocomplemented poset with top `one`:
`sectImp one x = x` for every `x : P`. -/
theorem IsSectPseudocomplementedWithTop.one_sectImp_eq
    (h : IsSectPseudocomplementedWithTop sectImp one) (x : P) : sectImp one x = x := by
  refine le_antisymm ?_ (h.1.right_le_sectImp one x)
  have hmem : sectImp one x ∈ lowerBounds (insert (sectImp one x) (upperBounds {one, x})) := by
    rintro u (hu | huox)
    · exact hu.ge
    · exact (h.2 (sectImp one x)).trans (mem_upperBounds_pair.mp huox).1
  rw [(h.1 one x).1] at hmem
  exact hmem (mem_singleton x)

private lemma lowerBounds_insert_upperBounds_eq_lowerBounds_pair_of_le {a b : P} (hba : b ≤ a)
    (c : P) : lowerBounds (insert c (upperBounds {a, b})) = lowerBounds {a, c} := by
  ext w
  simp only [lowerBounds_insert, lowerBounds_singleton, mem_inter_iff, mem_Iic]
  refine ⟨fun ⟨hwc, hwab⟩ ↦ ⟨hwab (mem_upperBounds_pair.mpr ⟨le_rfl, hba⟩), hwc⟩, ?_⟩
  exact fun ⟨hwa, hwc⟩ ↦ ⟨hwc, fun u hu ↦ hwa.trans (mem_upperBounds_pair.mp hu).1⟩

/-- When `b ≤ a`, the sectional pseudocomplement condition
`lowerBounds (insert c (upperBounds {a, b})) = lowerBounds {b}` holds if and only if `b` is the
greatest lower bound of `{a, c}`. -/
theorem lowerBounds_insert_upperBounds_eq_iff_isGLB {a b c : P} (hba : b ≤ a) :
    lowerBounds (insert c (upperBounds {a, b})) = lowerBounds {b} ↔ IsGLB {a, c} b := by
  rw [lowerBounds_insert_upperBounds_eq_lowerBounds_pair_of_le hba]
  refine ⟨fun h ↦ ⟨h.symm ▸ mem_lowerBounds_singleton.mpr le_rfl,
    fun _ hw ↦ mem_lowerBounds_singleton.mp (h ▸ hw)⟩, fun h ↦ ?_⟩
  ext w
  simp only [mem_lowerBounds_singleton]
  exact ⟨fun hw ↦ h.2 hw, fun hw ↦ lowerBounds_mono_mem hw h.1⟩

/-- When `b ≤ a` in a sectionally pseudocomplemented poset, `b` is the greatest lower bound of
`{a, sectImp a b}`. -/
theorem IsSectPseudocomplementedPoset.isGLB_sectImp_of_le
    (h : IsSectPseudocomplementedPoset P sectImp) {a b : P} (hba : b ≤ a) :
    IsGLB {a, sectImp a b} b :=
  (lowerBounds_insert_upperBounds_eq_iff_isGLB hba).mp (h a b).1

/-- Sectional residuation for greatest lower bounds: when `b ≤ a` in a sectionally
pseudocomplemented poset, `IsGLB {a, c} b` holds if and only if `b ≤ c` and `c ≤ sectImp a b`. -/
theorem IsSectPseudocomplementedPoset.isGLB_iff_le_and_le_sectImp_of_le
    (h : IsSectPseudocomplementedPoset P sectImp) {a b c : P} (hba : b ≤ a) :
    IsGLB {a, c} b ↔ b ≤ c ∧ c ≤ sectImp a b := by
  refine ⟨fun hglb ↦ ⟨(mem_lowerBounds_pair.mp hglb.1).2,
    (h a b).2 ((lowerBounds_insert_upperBounds_eq_iff_isGLB hba).mpr hglb)⟩, ?_⟩
  rintro ⟨hbc, hc⟩
  refine ⟨mem_lowerBounds_pair.mpr ⟨hba, hbc⟩, fun w hw ↦ (h.isGLB_sectImp_of_le hba).2 ?_⟩
  obtain ⟨hwa, hwc⟩ := mem_lowerBounds_pair.mp hw
  exact mem_lowerBounds_pair.mpr ⟨hwa, hwc.trans hc⟩

/-- Sectional double-implication inflation: whenever `y ≤ u` in a sectionally pseudocomplemented
poset, `u ≤ sectImp (sectImp u y) y`. -/
theorem IsSectPseudocomplementedPoset.le_sectImp_sectImp_of_le
    (h : IsSectPseudocomplementedPoset P sectImp) {u y : P} (hyu : y ≤ u) :
    u ≤ sectImp (sectImp u y) y := by
  have hglb : IsGLB {sectImp u y, u} y := pair_comm u (sectImp u y) ▸ h.isGLB_sectImp_of_le hyu
  exact ((h.isGLB_iff_le_and_le_sectImp_of_le (h.right_le_sectImp u y)).mp hglb).2

/-- Induced unary pseudocomplementation `fun x ↦ sectImp x ⊥` on a sectionally pseudocomplemented
poset with bottom `⊥`. -/
theorem IsSectPseudocomplementedPoset.isPseudocomplementedPoset [OrderBot P]
    (h : IsSectPseudocomplementedPoset P sectImp) :
    IsPseudocomplementedPoset P (fun x ↦ sectImp x ⊥) := by
  rw [isPseudocomplementedPoset_iff]
  intro x
  have hset : {y : P | lowerBounds {x, y} = {⊥}} =
      {y : P | lowerBounds (insert y (upperBounds {x, ⊥})) = lowerBounds {⊥}} := by
    ext y
    simp only [mem_ofPred_eq, lowerBounds_pair_eq_singleton_bot_iff_isGLB,
      lowerBounds_insert_upperBounds_eq_iff_isGLB (bot_le (a := x))]
  rw [hset]
  exact h x ⊥

/-- Every relatively pseudocomplemented quadruple `(sectImp, one)` on a poset `P` is a strongly
sectionally pseudocomplemented quadruple. -/
theorem IsRelPseudocomplementedQuadruple.isStronglySectPseudocomplementedQuadruple
    (h : IsRelPseudocomplementedQuadruple sectImp one) :
    IsStronglySectPseudocomplementedQuadruple sectImp one := by
  refine ⟨⟨?_, h.1⟩, h.le_imp_imp_self⟩
  rw [isSectPseudocomplementedPoset_iff_three]
  refine ⟨h.right_le_imp, fun x y ↦ ?_, fun x y z hz ↦ ?_⟩
  · rw [isDistribPoset_iff_lowerBounds.mp h.isDistribPoset x y (sectImp x y)]
    have hy : lowerBounds {y, sectImp x y} = lowerBounds {y} := by
      ext w
      simp only [mem_lowerBounds_pair, mem_lowerBounds_singleton, and_iff_left_iff_imp]
      exact fun hwy ↦ hwy.trans (h.right_le_imp x y)
    rw [hy, union_eq_self_of_subset_left (h.lowerBounds_pair_imp_subset x y),
      lowerBounds_upperBounds_lowerBounds]
  · rw [← h.lowerBounds_pair_subset_iff_le_imp, ← hz]
    rintro w hw u (huz | huxy)
    · exact huz.symm ▸ (mem_lowerBounds_pair.mp hw).2
    · exact (mem_lowerBounds_pair.mp hw).1.trans (mem_upperBounds_pair.mp huxy).1

end SectPseudocomplemented

/-- A poset `P` with top `⊤` is strongly sectionally pseudocomplemented by `sectImp : P → P → P`
if `(P, ≤, sectImp, ⊤)` is a strongly sectionally pseudocomplemented quadruple, i.e., `P` is
sectionally pseudocomplemented by `sectImp` and `x ≤ sectImp (sectImp x y) y` holds for all
`x y : P`. -/
def IsStronglySectPseudocomplementedPoset (P : Type*) [PartialOrder P] [OrderTop P]
    (sectImp : P → P → P) : Prop :=
  IsStronglySectPseudocomplementedQuadruple sectImp (⊤ : P)

/-- Specialization of `Order.IsStronglySectPseudocomplementedQuadruple` at `one = ⊤`. -/
@[simp] theorem isStronglySectPseudocomplementedQuadruple_top_iff {P : Type*} [PartialOrder P]
    [OrderTop P] {sectImp : P → P → P} :
    IsStronglySectPseudocomplementedQuadruple sectImp (⊤ : P) ↔
      IsStronglySectPseudocomplementedPoset P sectImp := Iff.rfl

/-- Unfolding equation for `Order.IsStronglySectPseudocomplementedPoset`. -/
theorem isStronglySectPseudocomplementedPoset_def (P : Type*) [PartialOrder P] [OrderTop P]
    (sectImp : P → P → P) :
    IsStronglySectPseudocomplementedPoset P sectImp =
      IsStronglySectPseudocomplementedQuadruple sectImp (⊤ : P) :=
  propext isStronglySectPseudocomplementedQuadruple_top_iff.symm

section SectPseudocomplementedTop
variable {P : Type*} [PartialOrder P] [OrderTop P] {sectImp : P → P → P}

/-- Specialization of `Order.IsSectPseudocomplementedWithTop` at `one = ⊤`. -/
@[simp] theorem isSectPseudocomplementedWithTop_top_iff :
    IsSectPseudocomplementedWithTop sectImp (⊤ : P) ↔ IsSectPseudocomplementedPoset P sectImp :=
  and_iff_left (fun _ ↦ le_top)

/-- Characterization of `Order.IsStronglySectPseudocomplementedPoset` via
`Order.IsSectPseudocomplementedPoset` and `x ≤ sectImp (sectImp x y) y`. -/
@[grind =] theorem isStronglySectPseudocomplementedPoset_iff :
    IsStronglySectPseudocomplementedPoset P sectImp ↔
      IsSectPseudocomplementedPoset P sectImp ∧ ∀ x y : P, x ≤ sectImp (sectImp x y) y :=
  and_congr_left' isSectPseudocomplementedWithTop_top_iff

/-- Self-implication law in a sectionally pseudocomplemented poset with top `⊤`:
`sectImp x x = ⊤` for every `x : P`. -/
theorem IsSectPseudocomplementedPoset.sectImp_self_eq_top
    (h : IsSectPseudocomplementedPoset P sectImp) (x : P) : sectImp x x = ⊤ :=
  (isSectPseudocomplementedWithTop_top_iff.mpr h).sectImp_self_eq_one x

/-- Left top-implication law in a sectionally pseudocomplemented poset with top `⊤`:
`sectImp ⊤ x = x` for every `x : P`. -/
theorem IsSectPseudocomplementedPoset.top_sectImp_eq (h : IsSectPseudocomplementedPoset P sectImp)
    (x : P) : sectImp ⊤ x = x :=
  (isSectPseudocomplementedWithTop_top_iff.mpr h).one_sectImp_eq x

/-- Every relatively pseudocomplemented poset is a strongly sectionally pseudocomplemented poset. -/
theorem IsRelPseudocomplementedPoset.isStronglySectPseudocomplementedPoset
    (h : IsRelPseudocomplementedPoset P sectImp) :
    IsStronglySectPseudocomplementedPoset P sectImp :=
  isStronglySectPseudocomplementedQuadruple_top_iff.mp
    (isRelPseudocomplementedQuadruple_top_iff.mpr h).isStronglySectPseudocomplementedQuadruple

end SectPseudocomplementedTop

/-- Every Heyting algebra is a strongly sectionally pseudocomplemented poset under Heyting
implication `(· ⇨ ·)`. -/
theorem isStronglySectPseudocomplementedPoset_of_heytingAlgebra {P : Type*} [HeytingAlgebra P] :
    IsStronglySectPseudocomplementedPoset P (· ⇨ ·) :=
  (isRelPseudocomplementedPoset_himp (P := P)).isStronglySectPseudocomplementedPoset

end Order
