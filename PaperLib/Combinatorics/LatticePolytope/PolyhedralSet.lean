module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.PiLex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.FinRange
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polyhedral Sets in Integer Lattices and Cooper's Quantifier Elimination

This module develops the constructive theory of polyhedral subsets of $\mathbb{Z}^k$ (also known
as Presburger-definable or semilinear subsets of $\mathbb{Z}^k$), following Benson (1983) and
Cooper's (1972) quantifier elimination procedure for linear integer arithmetic.

An *elementary constraint* in $\mathbb{Z}^k$ is an affine linear equation $u \cdot z = a$, a
linear congruence $u \cdot z \equiv a \pmod{b}$ with $b \in \mathbb{N}_+$, or a strict linear
inequality $u \cdot z > a$. A *basic description* is a finite conjunction (list) of elementary
constraints, and a *description* is a finite disjunction (list) of basic descriptions. A subset
$X \subseteq \mathbb{Z}^k$ is *polyhedral* if it is realized by some description.

All syntactic operations on descriptions—Boolean combinations, lexicographic comparisons,
Cartesian products, coordinate reindexing, integral affine preimages, Cooper's quantifier
elimination of a single integer coordinate, multi-coordinate projection, and integral affine
images—are completely computable and proved exact under standard Lean axioms.

## Main declarations

- `PolyhedralSet.ElementaryConstraint`, `PolyhedralSet.ElementaryConstraint.toSet`: elementary
  linear equations, congruences, and strict inequalities on $\mathbb{Z}^k$.
- `PolyhedralSet.BasicDesc`, `PolyhedralSet.basicToSet`, `PolyhedralSet.Desc`,
  `PolyhedralSet.Desc.toSet`, `PolyhedralSet.IsPolyhedral`: finite conjunctions, finite
  disjunctions, and the polyhedrality predicate on subsets of $\mathbb{Z}^k$.
- `PolyhedralSet.Desc.empty`, `PolyhedralSet.Desc.univ`, `PolyhedralSet.Desc.ofConstraint`,
  `PolyhedralSet.Desc.ge`, `PolyhedralSet.Desc.le`, `PolyhedralSet.Desc.lt`,
  `PolyhedralSet.Desc.natOrthant`, `PolyhedralSet.Desc.union`, `PolyhedralSet.Desc.inter`,
  `PolyhedralSet.ElementaryConstraint.compl`, `PolyhedralSet.Desc.compl`,
  `PolyhedralSet.Desc.sdiff`, `PolyhedralSet.Desc.listUnion`, `PolyhedralSet.Desc.listInter`,
  `PolyhedralSet.Desc.singleton`, `PolyhedralSet.Desc.ofList`, `PolyhedralSet.Desc.lexLe`:
  computable Boolean algebra, finite-set, orthant, and lexicographic constructors.
- `PolyhedralSet.Desc.prod`, `PolyhedralSet.Desc.reindex`, `PolyhedralSet.Desc.preimage`:
  computable Cartesian products, coordinate reindexing, and integral affine preimages.
- `PolyhedralSet.Desc.projectLast`, `PolyhedralSet.Desc.projectFirst`,
  `PolyhedralSet.Desc.image`: computable Cooper quantifier elimination for one coordinate,
  iterated projection, and integral affine images.
- `PolyhedralSet.IsPolyhedral.union`, `PolyhedralSet.IsPolyhedral.inter`,
  `PolyhedralSet.IsPolyhedral.compl`, `PolyhedralSet.IsPolyhedral.sdiff`,
  `PolyhedralSet.IsPolyhedral.prod`, `PolyhedralSet.IsPolyhedral.preimage_affine`,
  `PolyhedralSet.IsPolyhedral.image_affine`, `PolyhedralSet.IsPolyhedral.natOrthant`,
  `PolyhedralSet.IsPolyhedral.finite`: closure properties of polyhedral sets.

## Source correspondence

- Standard literature: D. C. Cooper, *Theorem proving in arithmetic without multiplication*,
  Machine Intelligence 7 (1972), 91–99; M. Benson, *Growth series of finite extensions of
  $\mathbb{Z}^n$ are rational*, Invent. Math. 73 (1983), 251–269.

## References

* Alex Evetts, Maarten Lathouwers, *Twisted conjugacy growth series of virtually abelian
  groups*, arXiv:2410.18753 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PolyhedralSet

/-! ### Core syntactic descriptions -/

/-- An elementary linear constraint on $\mathbb{Z}^k$: an equation $u \cdot z = a$, a congruence
$u \cdot z \equiv a \pmod{b}$ with positive modulus $b \in \mathbb{N}_+$, or a strict inequality
$u \cdot z > a$. -/
inductive ElementaryConstraint (k : ℕ) : Type
  /-- Linear equation $\sum_i u_i z_i = a$. -/
  | eq (u : Fin k → ℤ) (a : ℤ)
  /-- Linear congruence $\sum_i u_i z_i \equiv a \pmod{b}$. -/
  | modEq (u : Fin k → ℤ) (a : ℤ) (b : ℕ+)
  /-- Strict linear inequality $\sum_i u_i z_i > a$. -/
  | gt (u : Fin k → ℤ) (a : ℤ)

/-- The subset of $\mathbb{Z}^k$ cut out by an elementary constraint. -/
def ElementaryConstraint.toSet {k : ℕ} (c : ElementaryConstraint k) : Set (Fin k → ℤ) :=
  match c with
  | .eq u a => {z | ∑ i, u i * z i = a}
  | .modEq u a b => {z | (∑ i, u i * z i) ≡ a [ZMOD (b : ℤ)]}
  | .gt u a => {z | a < ∑ i, u i * z i}

theorem ElementaryConstraint.toSet_eq {k : ℕ} (u : Fin k → ℤ) (a : ℤ) :
    (ElementaryConstraint.eq u a).toSet = {z | ∑ i, u i * z i = a} := by
  rfl

theorem ElementaryConstraint.toSet_modEq {k : ℕ} (u : Fin k → ℤ) (a : ℤ) (b : ℕ+) :
    (ElementaryConstraint.modEq u a b).toSet = {z | (∑ i, u i * z i) ≡ a [ZMOD (b : ℤ)]} := by
  rfl

theorem ElementaryConstraint.toSet_gt {k : ℕ} (u : Fin k → ℤ) (a : ℤ) :
    (ElementaryConstraint.gt u a).toSet = {z | a < ∑ i, u i * z i} := by
  rfl

@[simp]
theorem ElementaryConstraint.mem_toSet_eq {k : ℕ} (u : Fin k → ℤ) (a : ℤ) (z : Fin k → ℤ) :
    z ∈ (ElementaryConstraint.eq u a).toSet ↔ ∑ i, u i * z i = a := by
  rfl

@[simp]
theorem ElementaryConstraint.mem_toSet_modEq {k : ℕ} (u : Fin k → ℤ) (a : ℤ) (b : ℕ+)
    (z : Fin k → ℤ) :
    z ∈ (ElementaryConstraint.modEq u a b).toSet ↔ (∑ i, u i * z i) ≡ a [ZMOD (b : ℤ)] := by
  rfl

@[simp]
theorem ElementaryConstraint.mem_toSet_gt {k : ℕ} (u : Fin k → ℤ) (a : ℤ) (z : Fin k → ℤ) :
    z ∈ (ElementaryConstraint.gt u a).toSet ↔ a < ∑ i, u i * z i := by
  rfl

/-- A basic description of a subset of $\mathbb{Z}^k$ is a finite list (conjunction) of elementary
constraints. -/
abbrev BasicDesc (k : ℕ) : Type := List (ElementaryConstraint k)

/-- The subset of $\mathbb{Z}^k$ cut out by a basic description (conjunction of constraints). -/
def basicToSet {k : ℕ} (bs : BasicDesc k) : Set (Fin k → ℤ) :=
  {z | ∀ c ∈ bs, z ∈ c.toSet}

theorem basicToSet_def {k : ℕ} (bs : BasicDesc k) :
    basicToSet bs = {z | ∀ c ∈ bs, z ∈ c.toSet} := by
  rfl

@[simp]
theorem mem_basicToSet {k : ℕ} {bs : BasicDesc k} {z : Fin k → ℤ} :
    z ∈ basicToSet bs ↔ ∀ c ∈ bs, z ∈ c.toSet := by
  rfl

@[simp]
theorem basicToSet_nil {k : ℕ} : basicToSet ([] : BasicDesc k) = Set.univ := by
  ext z; simp

@[simp]
theorem basicToSet_cons {k : ℕ} (c : ElementaryConstraint k) (bs : BasicDesc k) :
    basicToSet (c :: bs) = c.toSet ∩ basicToSet bs := by
  ext z; simp

@[simp]
theorem basicToSet_append {k : ℕ} (bs₁ bs₂ : BasicDesc k) :
    basicToSet (bs₁ ++ bs₂) = basicToSet bs₁ ∩ basicToSet bs₂ := by
  ext z; simp [or_imp, forall_and]

/-- A syntactic description of a polyhedral subset of $\mathbb{Z}^k$ in disjunctive normal form:
a finite list (disjunction) of basic descriptions. -/
abbrev Desc (k : ℕ) : Type := List (BasicDesc k)

/-- The subset of $\mathbb{Z}^k$ cut out by a description (disjunction of basic descriptions). -/
def Desc.toSet {k : ℕ} (ds : Desc k) : Set (Fin k → ℤ) :=
  {z | ∃ bs ∈ ds, ∀ c ∈ bs, z ∈ c.toSet}

theorem Desc.toSet_def {k : ℕ} (ds : Desc k) :
    ds.toSet = {z | ∃ bs ∈ ds, ∀ c ∈ bs, z ∈ c.toSet} := by
  rfl

@[simp]
theorem Desc.mem_toSet {k : ℕ} {ds : Desc k} {z : Fin k → ℤ} :
    z ∈ ds.toSet ↔ ∃ bs ∈ ds, ∀ c ∈ bs, z ∈ c.toSet := by
  rfl

@[simp]
theorem Desc.toSet_nil {k : ℕ} : Desc.toSet ([] : Desc k) = ∅ := by
  ext z; simp

@[simp]
theorem Desc.toSet_cons {k : ℕ} (bs : BasicDesc k) (ds : Desc k) :
    Desc.toSet (bs :: ds) = basicToSet bs ∪ ds.toSet := by
  ext z; simp

@[simp]
theorem Desc.toSet_append {k : ℕ} (ds₁ ds₂ : Desc k) :
    Desc.toSet (ds₁ ++ ds₂) = ds₁.toSet ∪ ds₂.toSet := by
  ext z; simp [or_and_right, exists_or]

/-- A subset $X \subseteq \mathbb{Z}^k$ is *polyhedral* if it is realized by some finite
disjunctive-normal-form description of elementary linear equations, congruences, and strict
inequalities. -/
def IsPolyhedral {k : ℕ} (X : Set (Fin k → ℤ)) : Prop :=
  ∃ d : Desc k, d.toSet = X

theorem isPolyhedral_def {k : ℕ} (X : Set (Fin k → ℤ)) :
    IsPolyhedral X = ∃ d : Desc k, d.toSet = X := by
  rfl

@[simp]
theorem isPolyhedral_iff {k : ℕ} {X : Set (Fin k → ℤ)} :
    IsPolyhedral X ↔ ∃ d : Desc k, d.toSet = X := by
  rfl

/-- Every description defines a polyhedral set. -/
theorem Desc.isPolyhedral_toSet {k : ℕ} (d : Desc k) : IsPolyhedral d.toSet :=
  ⟨d, rfl⟩

/-! ### Computable Boolean and helper operations -/

/-- Description of the empty subset of $\mathbb{Z}^k$. -/
def Desc.empty {k : ℕ} : Desc k := []

@[simp]
theorem Desc.toSet_empty {k : ℕ} : (Desc.empty : Desc k).toSet = ∅ := by
  simp [Desc.empty]

/-- Description of the full space $\mathbb{Z}^k$. -/
def Desc.univ {k : ℕ} : Desc k := [[]]

@[simp]
theorem Desc.toSet_univ {k : ℕ} : (Desc.univ : Desc k).toSet = Set.univ := by
  ext z; simp [Desc.univ]

/-- Description of a single elementary constraint. -/
def Desc.ofConstraint {k : ℕ} (c : ElementaryConstraint k) : Desc k := [[c]]

@[simp]
theorem Desc.toSet_ofConstraint {k : ℕ} (c : ElementaryConstraint k) :
    (Desc.ofConstraint c).toSet = c.toSet := by
  ext z; simp [Desc.ofConstraint]

/-- Description of the closed half-space $\{z \in \mathbb{Z}^k \mid u \cdot z \ge a\}$. -/
def Desc.ge {k : ℕ} (u : Fin k → ℤ) (a : ℤ) : Desc k :=
  [[.gt u (a - 1)]]

@[simp]
theorem Desc.toSet_ge {k : ℕ} (u : Fin k → ℤ) (a : ℤ) :
    (Desc.ge u a).toSet = {z | a ≤ ∑ i, u i * z i} := by
  ext z
  simp only [Desc.ge, Desc.mem_toSet, List.mem_singleton, exists_eq_left, forall_eq,
    ElementaryConstraint.mem_toSet_gt, Set.mem_ofPred_eq]
  omega

/-- Description of the closed half-space $\{z \in \mathbb{Z}^k \mid u \cdot z \le a\}$. -/
def Desc.le {k : ℕ} (u : Fin k → ℤ) (a : ℤ) : Desc k :=
  [[.gt (-u) (-(a + 1))]]

@[simp]
theorem Desc.toSet_le {k : ℕ} (u : Fin k → ℤ) (a : ℤ) :
    (Desc.le u a).toSet = {z | ∑ i, u i * z i ≤ a} := by
  ext z
  simp only [Desc.le, Desc.mem_toSet, List.mem_singleton, exists_eq_left, forall_eq,
    ElementaryConstraint.mem_toSet_gt, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
    Set.mem_ofPred_eq]
  omega

/-- Description of the open half-space $\{z \in \mathbb{Z}^k \mid u \cdot z < a\}$. -/
def Desc.lt {k : ℕ} (u : Fin k → ℤ) (a : ℤ) : Desc k :=
  [[.gt (-u) (-a)]]

@[simp]
theorem Desc.toSet_lt {k : ℕ} (u : Fin k → ℤ) (a : ℤ) :
    (Desc.lt u a).toSet = {z | ∑ i, u i * z i < a} := by
  ext z
  simp only [Desc.lt, Desc.mem_toSet, List.mem_singleton, exists_eq_left, forall_eq,
    ElementaryConstraint.mem_toSet_gt, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
    Set.mem_ofPred_eq]
  omega

/-- Description of the nonnegative integer orthant $\mathbb{N}^k \subseteq \mathbb{Z}^k$. -/
def Desc.natOrthant (k : ℕ) : Desc k :=
  [(List.finRange k).map (fun i ↦ .gt (fun j ↦ if j = i then 1 else 0) (-1))]

@[simp]
theorem Desc.toSet_natOrthant (k : ℕ) :
    (Desc.natOrthant k).toSet = {z : Fin k → ℤ | ∀ i, 0 ≤ z i} := by
  ext z
  simp only [Desc.natOrthant, Desc.mem_toSet, List.mem_singleton, exists_eq_left,
    List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
    ElementaryConstraint.mem_toSet_gt, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Set.mem_ofPred_eq]
  exact ⟨fun h i ↦ by have := h i; omega, fun h i ↦ by have := h i; omega⟩

/-- Computable union of two descriptions. -/
def Desc.union {k : ℕ} (d₁ d₂ : Desc k) : Desc k :=
  d₁ ++ d₂

@[simp]
theorem Desc.toSet_union {k : ℕ} (d₁ d₂ : Desc k) :
    (d₁.union d₂).toSet = d₁.toSet ∪ d₂.toSet := by
  simp [Desc.union]

/-- Computable intersection of two descriptions by distributing conjunction over disjunction. -/
def Desc.inter {k : ℕ} (d₁ d₂ : Desc k) : Desc k :=
  d₁.flatMap (fun b₁ ↦ d₂.map (fun b₂ ↦ b₁ ++ b₂))

@[simp]
theorem Desc.toSet_inter {k : ℕ} (d₁ d₂ : Desc k) :
    (d₁.inter d₂).toSet = d₁.toSet ∩ d₂.toSet := by
  ext z
  simp only [Desc.inter, Desc.mem_toSet, List.mem_flatMap, List.mem_map, Set.mem_inter_iff]
  constructor
  · rintro ⟨_, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, h⟩
    exact ⟨⟨b₁, hb₁, fun c hc ↦ h c (List.mem_append_left _ hc)⟩,
      ⟨b₂, hb₂, fun c hc ↦ h c (List.mem_append_right _ hc)⟩⟩
  · rintro ⟨⟨b₁, hb₁, h₁⟩, ⟨b₂, hb₂, h₂⟩⟩
    refine ⟨b₁ ++ b₂, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, fun c hc ↦ ?_⟩
    rcases List.mem_append.mp hc with hc₁ | hc₂
    · exact h₁ c hc₁
    · exact h₂ c hc₂

/-- Computable finite union of a list of descriptions. -/
def Desc.listUnion {k : ℕ} (ds : List (Desc k)) : Desc k :=
  ds.flatten

@[simp]
theorem Desc.toSet_listUnion {k : ℕ} (ds : List (Desc k)) :
    (Desc.listUnion ds).toSet = ⋃ d ∈ ds, d.toSet := by
  ext z
  simp only [Desc.listUnion, Desc.mem_toSet, List.mem_flatten, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨bs, ⟨d, hd, hbs⟩, h⟩ ↦ ⟨d, hd, bs, hbs, h⟩,
    fun ⟨d, hd, bs, hbs, h⟩ ↦ ⟨bs, ⟨d, hd, hbs⟩, h⟩⟩

/-- Computable finite intersection of a list of descriptions. -/
def Desc.listInter {k : ℕ} (ds : List (Desc k)) : Desc k :=
  ds.foldr Desc.inter Desc.univ

private lemma listInter_cons {k : ℕ} (d : Desc k) (ds : List (Desc k)) :
    Desc.listInter (d :: ds) = d.inter (Desc.listInter ds) := rfl

@[simp]
theorem Desc.toSet_listInter {k : ℕ} (ds : List (Desc k)) :
    (Desc.listInter ds).toSet = ⋂ d ∈ ds, d.toSet := by
  induction ds with
  | nil => simp [Desc.listInter]
  | cons d ds ih =>
    rw [listInter_cons, Desc.toSet_inter, ih]
    simp

/-- Computable complement of a single elementary constraint. -/
def ElementaryConstraint.compl {k : ℕ} : ElementaryConstraint k → Desc k
  | .eq u a => [[.gt u a], [.gt (-u) (-a)]]
  | .gt u a => [[.gt (-u) (-(a + 1))]]
  | .modEq u a b =>
    ((List.range b.val).filter (fun (r : ℕ) ↦ (r : ℤ) % (b : ℤ) ≠ a % (b : ℤ))).map
      (fun (r : ℕ) ↦ [.modEq u (r : ℤ) b])

@[simp]
theorem ElementaryConstraint.toSet_compl {k : ℕ} (c : ElementaryConstraint k) :
    c.compl.toSet = c.toSetᶜ := by
  cases c with
  | eq u a =>
    ext z
    simp only [ElementaryConstraint.compl, Desc.mem_toSet, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left, forall_eq, ElementaryConstraint.mem_toSet_gt,
      Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Set.mem_compl_iff,
      ElementaryConstraint.mem_toSet_eq]
    omega
  | gt u a =>
    ext z
    simp only [ElementaryConstraint.compl, Desc.mem_toSet, List.mem_singleton, exists_eq_left,
      forall_eq, ElementaryConstraint.mem_toSet_gt, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
      Set.mem_compl_iff]
    omega
  | modEq u a b =>
    ext z
    simp only [ElementaryConstraint.compl, Desc.mem_toSet, List.mem_map, List.mem_filter,
      decide_eq_true_eq, exists_exists_and_eq_and, List.mem_singleton, forall_eq,
      ElementaryConstraint.mem_toSet_modEq, Set.mem_compl_iff]
    have hb : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr b.property
    constructor
    · rintro ⟨r, ⟨_, hne⟩, hmod⟩ hcontra
      exact hne (Eq.trans hmod.symm hcontra)
    · intro hne
      set s : ℤ := ∑ i, u i * z i
      have h0 : 0 ≤ s % (b : ℤ) := Int.emod_nonneg s (ne_of_gt hb)
      have hlt : s % (b : ℤ) < (b : ℤ) := Int.emod_lt_of_pos s hb
      have hcast : ((s % (b : ℤ)).toNat : ℤ) = s % (b : ℤ) := Int.toNat_of_nonneg h0
      refine ⟨(s % (b : ℤ)).toNat, ⟨List.mem_range.mpr ((Int.toNat_lt h0).mpr hlt), ?_⟩, ?_⟩
      · rw [hcast, Int.emod_emod]
        exact hne
      · change s % (b : ℤ) = ((s % (b : ℤ)).toNat : ℤ) % (b : ℤ)
        rw [hcast, Int.emod_emod]

/-- Computable complement of a description via De Morgan's laws. -/
def Desc.compl {k : ℕ} (d : Desc k) : Desc k :=
  Desc.listInter (d.map (fun bs ↦ Desc.listUnion (bs.map ElementaryConstraint.compl)))

@[simp]
theorem Desc.toSet_compl {k : ℕ} (d : Desc k) : d.compl.toSet = d.toSetᶜ := by
  ext z
  rw [Desc.compl, Desc.toSet_listInter]
  simp only [Set.mem_iInter, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Desc.toSet_listUnion, Set.mem_iUnion, exists_prop, exists_exists_and_eq_and,
    ElementaryConstraint.toSet_compl, Set.mem_compl_iff]
  simp only [Desc.mem_toSet]
  push Not
  rfl

/-- Computable set difference of two descriptions. -/
def Desc.sdiff {k : ℕ} (d₁ d₂ : Desc k) : Desc k :=
  d₁.inter d₂.compl

@[simp]
theorem Desc.toSet_sdiff {k : ℕ} (d₁ d₂ : Desc k) :
    (d₁.sdiff d₂).toSet = d₁.toSet \ d₂.toSet := by
  simp [Desc.sdiff, Set.sdiff_eq]

/-- Description of a singleton point $\{v\} \subseteq \mathbb{Z}^k$. -/
def Desc.singleton {k : ℕ} (v : Fin k → ℤ) : Desc k :=
  [(List.finRange k).map (fun i ↦ .eq (fun j ↦ if j = i then 1 else 0) (v i))]

@[simp]
theorem Desc.toSet_singleton {k : ℕ} (v : Fin k → ℤ) :
    (Desc.singleton v).toSet = {v} := by
  ext z
  simp only [Desc.singleton, Desc.mem_toSet, List.mem_singleton, exists_eq_left, List.mem_map,
    List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
    ElementaryConstraint.mem_toSet_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Set.mem_singleton_iff]
  exact ⟨funext, fun h i ↦ congrFun h i⟩

/-- Computable description of a finite set given as a list of points in $\mathbb{Z}^k$. -/
def Desc.ofList {k : ℕ} (L : List (Fin k → ℤ)) : Desc k :=
  Desc.listUnion (L.map Desc.singleton)

@[simp]
theorem Desc.toSet_ofList {k : ℕ} (L : List (Fin k → ℤ)) :
    (Desc.ofList L).toSet = {z | z ∈ L} := by
  ext z
  simp only [Desc.ofList, Desc.toSet_listUnion, Set.mem_iUnion, List.mem_map, exists_prop,
    exists_exists_and_eq_and, Desc.toSet_singleton, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨v, hv, hzv⟩ ↦ hzv ▸ hv, fun hz ↦ ⟨z, hz, rfl⟩⟩

/-- Computable description of the lexicographic affine comparison
$\{z \in \mathbb{Z}^k \mid A z + a \le_{\mathrm{lex}} B z + b\}$. -/
def Desc.lexLe {m k : ℕ} (A B : Matrix (Fin m) (Fin k) ℤ) (a b : Fin m → ℤ) : Desc k :=
  let eqAt (i : Fin m) : ElementaryConstraint k :=
    .eq (fun r ↦ A i r - B i r) (b i - a i)
  let ltAt (j : Fin m) : ElementaryConstraint k :=
    .gt (fun r ↦ B j r - A j r) (a j - b j)
  ((List.finRange m).map eqAt) ::
    (List.finRange m).map (fun j ↦
      ((List.finRange m).filter (fun i ↦ i < j)).map eqAt ++ [ltAt j])

private lemma sum_sub_mul_eq_iff {k : ℕ} (u v z : Fin k → ℤ) (a b : ℤ) :
    (∑ r, (u r - v r) * z r = b - a) ↔ (∑ r, u r * z r) + a = (∑ r, v r * z r) + b := by
  have h : ∑ r, (u r - v r) * z r = (∑ r, u r * z r) - ∑ r, v r * z r := by
    simp [sub_mul, Finset.sum_sub_distrib]
  omega

private lemma sum_sub_mul_gt_iff {k : ℕ} (u v z : Fin k → ℤ) (a b : ℤ) :
    (a - b < ∑ r, (v r - u r) * z r) ↔ (∑ r, u r * z r) + a < (∑ r, v r * z r) + b := by
  have h : ∑ r, (v r - u r) * z r = (∑ r, v r * z r) - ∑ r, u r * z r := by
    simp [sub_mul, Finset.sum_sub_distrib]
  omega

private lemma toLex_le_iff {m : ℕ} (v w : Fin m → ℤ) :
    toLex v ≤ toLex w ↔ v = w ∨ ∃ j : Fin m, (∀ i < j, v i = w i) ∧ v j < w j := by
  rw [le_iff_eq_or_lt, Equiv.apply_eq_iff_eq]
  rfl

@[simp]
theorem Desc.toSet_lexLe {m k : ℕ} (A B : Matrix (Fin m) (Fin k) ℤ) (a b : Fin m → ℤ) :
    (Desc.lexLe A B a b).toSet =
      {z | toLex (A.mulVec z + a) ≤ toLex (B.mulVec z + b)} := by
  ext z
  simp only [Desc.lexLe, Desc.mem_toSet, List.mem_cons, List.mem_map, List.mem_finRange, true_and,
    exists_eq_or_imp, exists_exists_eq_and, Set.mem_ofPred_eq, toLex_le_iff]
  constructor
  · rintro (heq | ⟨j, hlt⟩)
    · left
      ext i
      have hi := heq _ ⟨i, rfl⟩
      simp only [ElementaryConstraint.mem_toSet_eq] at hi
      simpa [Matrix.mulVec, dotProduct] using (sum_sub_mul_eq_iff (A i) (B i) z (a i) (b i)).mp hi
    · right
      refine ⟨j, fun i hij ↦ ?_, ?_⟩
      · have hi := hlt _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_filter.mpr
          ⟨List.mem_finRange i, decide_eq_true hij⟩, rfl⟩))
        simp only [ElementaryConstraint.mem_toSet_eq] at hi
        simpa [Matrix.mulVec, dotProduct] using
          (sum_sub_mul_eq_iff (A i) (B i) z (a i) (b i)).mp hi
      · have hj := hlt _ (List.mem_append_right _ (List.mem_singleton_self _))
        simp only [ElementaryConstraint.mem_toSet_gt] at hj
        simpa [Matrix.mulVec, dotProduct] using
          (sum_sub_mul_gt_iff (A j) (B j) z (a j) (b j)).mp hj
  · rintro (heq | ⟨j, heq_lt, hlt⟩)
    · left
      rintro c ⟨i, rfl⟩
      have hi : (A.mulVec z + a) i = (B.mulVec z + b) i := congrFun heq i
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at hi
      exact (sum_sub_mul_eq_iff (A i) (B i) z (a i) (b i)).mpr hi
    · right
      refine ⟨j, fun c hc ↦ ?_⟩
      rcases List.mem_append.mp hc with hc₁ | hc₂
      · rcases List.mem_map.mp hc₁ with ⟨i, hi, rfl⟩
        have hval := heq_lt i (of_decide_eq_true (List.mem_filter.mp hi).2)
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at hval
        exact (sum_sub_mul_eq_iff (A i) (B i) z (a i) (b i)).mpr hval
      · rw [List.mem_singleton.mp hc₂]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at hlt
        exact (sum_sub_mul_gt_iff (A j) (B j) z (a j) (b j)).mpr hlt

/-! ### Cartesian product and coordinate reindexing -/

private def ElementaryConstraint.liftLeft {k : ℕ} (l : ℕ) :
    ElementaryConstraint k → ElementaryConstraint (k + l)
  | .eq u a => .eq (Fin.addCases u (fun _ ↦ 0)) a
  | .modEq u a b => .modEq (Fin.addCases u (fun _ ↦ 0)) a b
  | .gt u a => .gt (Fin.addCases u (fun _ ↦ 0)) a

private def ElementaryConstraint.liftRight (k : ℕ) {l : ℕ} :
    ElementaryConstraint l → ElementaryConstraint (k + l)
  | .eq u a => .eq (Fin.addCases (fun _ ↦ 0) u) a
  | .modEq u a b => .modEq (Fin.addCases (fun _ ↦ 0) u) a b
  | .gt u a => .gt (Fin.addCases (fun _ ↦ 0) u) a

private lemma sum_addCases_left {k l : ℕ} (u : Fin k → ℤ) (z : Fin (k + l) → ℤ) :
    ∑ i : Fin (k + l), Fin.addCases u (fun _ ↦ 0) i * z i =
      ∑ i : Fin k, u i * z (Fin.castAdd l i) := by
  rw [Fin.sum_univ_add]; simp

private lemma sum_addCases_right {k l : ℕ} (u : Fin l → ℤ) (z : Fin (k + l) → ℤ) :
    ∑ i : Fin (k + l), Fin.addCases (fun _ ↦ 0) u i * z i =
      ∑ j : Fin l, u j * z (Fin.natAdd k j) := by
  rw [Fin.sum_univ_add]; simp

private lemma mem_toSet_liftLeft {k l : ℕ} (c : ElementaryConstraint k) (z : Fin (k + l) → ℤ) :
    z ∈ (c.liftLeft l).toSet ↔ (fun i ↦ z (Fin.castAdd l i)) ∈ c.toSet := by
  cases c <;> simp [ElementaryConstraint.liftLeft, sum_addCases_left]

private lemma mem_toSet_liftRight {k l : ℕ} (c : ElementaryConstraint l) (z : Fin (k + l) → ℤ) :
    z ∈ (c.liftRight k).toSet ↔ (fun j ↦ z (Fin.natAdd k j)) ∈ c.toSet := by
  cases c <;> simp [ElementaryConstraint.liftRight, sum_addCases_right]

/-- Computable Cartesian product of descriptions in $\mathbb{Z}^k$ and $\mathbb{Z}^l$ inside
$\mathbb{Z}^{k+l}$. -/
def Desc.prod {k l : ℕ} (d₁ : Desc k) (d₂ : Desc l) : Desc (k + l) :=
  d₁.flatMap (fun b₁ ↦
    d₂.map (fun b₂ ↦
      b₁.map (ElementaryConstraint.liftLeft l) ++ b₂.map (ElementaryConstraint.liftRight k)))

@[simp]
theorem Desc.toSet_prod {k l : ℕ} (d₁ : Desc k) (d₂ : Desc l) :
    (d₁.prod d₂).toSet =
      {z | (fun i ↦ z (Fin.castAdd l i)) ∈ d₁.toSet ∧
           (fun j ↦ z (Fin.natAdd k j)) ∈ d₂.toSet} := by
  ext z
  simp only [Desc.prod, Desc.mem_toSet, List.mem_flatMap, List.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, h⟩
    exact ⟨⟨b₁, hb₁, fun c hc ↦ (mem_toSet_liftLeft c z).mp
        (h _ (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))⟩,
      ⟨b₂, hb₂, fun c hc ↦ (mem_toSet_liftRight c z).mp
        (h _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))⟩⟩
  · rintro ⟨⟨b₁, hb₁, h₁⟩, ⟨b₂, hb₂, h₂⟩⟩
    refine ⟨_, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, fun c hc ↦ ?_⟩
    rcases List.mem_append.mp hc with hc₁ | hc₂
    · rcases List.mem_map.mp hc₁ with ⟨c₀, hc₀, rfl⟩
      exact (mem_toSet_liftLeft c₀ z).mpr (h₁ c₀ hc₀)
    · rcases List.mem_map.mp hc₂ with ⟨c₀, hc₀, rfl⟩
      exact (mem_toSet_liftRight c₀ z).mpr (h₂ c₀ hc₀)

private def ElementaryConstraint.reindex {k l : ℕ} (e : Fin k ≃ Fin l) :
    ElementaryConstraint k → ElementaryConstraint l
  | .eq u a => .eq (u ∘ e.symm) a
  | .modEq u a b => .modEq (u ∘ e.symm) a b
  | .gt u a => .gt (u ∘ e.symm) a

private lemma sum_reindex {k l : ℕ} (e : Fin k ≃ Fin l) (u : Fin k → ℤ) (z : Fin l → ℤ) :
    ∑ j : Fin l, u (e.symm j) * z j = ∑ i : Fin k, u i * z (e i) := by
  rw [← Equiv.sum_comp e]; simp

private lemma mem_toSet_reindex {k l : ℕ} (e : Fin k ≃ Fin l) (c : ElementaryConstraint k)
    (z : Fin l → ℤ) :
    z ∈ (c.reindex e).toSet ↔ (z ∘ e) ∈ c.toSet := by
  cases c <;> simp [ElementaryConstraint.reindex, sum_reindex]

/-- Computable coordinate reindexing of a description along an equivalence `Fin k ≃ Fin l`. -/
def Desc.reindex {k l : ℕ} (e : Fin k ≃ Fin l) (d : Desc k) : Desc l :=
  d.map (List.map (ElementaryConstraint.reindex e))

@[simp]
theorem Desc.toSet_reindex {k l : ℕ} (e : Fin k ≃ Fin l) (d : Desc k) :
    (d.reindex e).toSet = {z | z ∘ e ∈ d.toSet} := by
  ext z
  simp only [Desc.reindex, Desc.mem_toSet, List.mem_map, exists_exists_and_eq_and,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, mem_toSet_reindex, Set.mem_ofPred_eq]

/-! ### Computable integral affine preimage -/

private def ElementaryConstraint.preimage {k l : ℕ} (A : Matrix (Fin l) (Fin k) ℤ) (b : Fin l → ℤ) :
    ElementaryConstraint l → ElementaryConstraint k
  | .eq u a => .eq (fun i ↦ ∑ j, u j * A j i) (a - ∑ j, u j * b j)
  | .modEq u a m => .modEq (fun i ↦ ∑ j, u j * A j i) (a - ∑ j, u j * b j) m
  | .gt u a => .gt (fun i ↦ ∑ j, u j * A j i) (a - ∑ j, u j * b j)

private lemma sum_affine_eval {k l : ℕ} (A : Matrix (Fin l) (Fin k) ℤ) (b : Fin l → ℤ)
    (u : Fin l → ℤ) (x : Fin k → ℤ) :
    ∑ j : Fin l, u j * (A.mulVec x + b) j =
      (∑ i : Fin k, (∑ j : Fin l, u j * A j i) * x i) + ∑ j : Fin l, u j * b j := by
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma mem_toSet_preimage {k l : ℕ} (A : Matrix (Fin l) (Fin k) ℤ) (b : Fin l → ℤ)
    (c : ElementaryConstraint l) (x : Fin k → ℤ) :
    x ∈ (c.preimage A b).toSet ↔ (A.mulVec x + b) ∈ c.toSet := by
  cases c with
  | eq u a =>
    simp only [ElementaryConstraint.preimage, ElementaryConstraint.mem_toSet_eq, sum_affine_eval]
    omega
  | gt u a =>
    simp only [ElementaryConstraint.preimage, ElementaryConstraint.mem_toSet_gt, sum_affine_eval]
    omega
  | modEq u a m =>
    simp only [ElementaryConstraint.preimage, ElementaryConstraint.mem_toSet_modEq, sum_affine_eval]
    exact ⟨fun h ↦ by simpa [sub_add_cancel] using h.add_right (∑ j, u j * b j),
      fun h ↦ by simpa [add_sub_cancel_right] using h.sub_right (∑ j, u j * b j)⟩

/-- Computable preimage of a description under the integral affine map $x \mapsto A x + b$. -/
def Desc.preimage {k l : ℕ} (A : Matrix (Fin l) (Fin k) ℤ) (b : Fin l → ℤ) (d : Desc l) : Desc k :=
  d.map (List.map (ElementaryConstraint.preimage A b))

@[simp]
theorem Desc.toSet_preimage {k l : ℕ} (A : Matrix (Fin l) (Fin k) ℤ) (b : Fin l → ℤ) (d : Desc l) :
    (d.preimage A b).toSet = (fun x ↦ A.mulVec x + b) ⁻¹' d.toSet := by
  ext x
  simp only [Desc.preimage, Desc.mem_toSet, List.mem_map, exists_exists_and_eq_and,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, mem_toSet_preimage, Set.mem_preimage]

/-! ### Computable Cooper's quantifier elimination -/

private structure LinExpr (k : ℕ) where
  coeff : Fin k → ℤ
  const : ℤ

private def LinExpr.eval {k : ℕ} (e : LinExpr k) (z : Fin k → ℤ) : ℤ :=
  (∑ i, e.coeff i * z i) + e.const

private def lcmPos (a b : ℕ+) : ℕ+ :=
  ⟨Nat.lcm a.val b.val, Nat.lcm_pos a.property b.property⟩

private def elimEqBasic {k : ℕ} (bs : BasicDesc (k + 1)) : BasicDesc (k + 1) :=
  bs.flatMap fun c ↦
    match c with
    | .eq u a => [.gt u (a - 1), .gt (-u) (-(a + 1))]
    | .modEq u a b => [.modEq u a b]
    | .gt u a => [.gt u a]

private lemma basicToSet_elimEqBasic {k : ℕ} (bs : BasicDesc (k + 1)) :
    basicToSet (elimEqBasic bs) = basicToSet bs := by
  ext z
  simp only [elimEqBasic, mem_basicToSet, List.mem_flatMap]
  constructor
  · intro h c hc
    cases c with
    | eq u a =>
      have h1 := h (.gt u (a - 1)) ⟨.eq u a, hc, by simp⟩
      have h2 := h (.gt (-u) (-(a + 1))) ⟨.eq u a, hc, by simp⟩
      simp only [ElementaryConstraint.mem_toSet_gt, Pi.neg_apply, neg_mul,
        Finset.sum_neg_distrib] at h1 h2
      simp only [ElementaryConstraint.mem_toSet_eq]
      omega
    | modEq u a b => exact h (.modEq u a b) ⟨.modEq u a b, hc, by simp⟩
    | gt u a => exact h (.gt u a) ⟨.gt u a, hc, by simp⟩
  · rintro h c' ⟨c, hc, hc'⟩
    have hcz := h c hc
    cases c with
    | eq u a =>
      simp only [ElementaryConstraint.mem_toSet_eq] at hcz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl
      · simp only [ElementaryConstraint.mem_toSet_gt]; omega
      · simp only [ElementaryConstraint.mem_toSet_gt, Pi.neg_apply, neg_mul,
          Finset.sum_neg_distrib]; omega
    | modEq u a b =>
      simp only [List.mem_singleton] at hc'
      simpa [hc'] using hcz
    | gt u a =>
      simp only [List.mem_singleton] at hc'
      simpa [hc'] using hcz

private def lastCoeff {k : ℕ} : ElementaryConstraint (k + 1) → ℤ
  | .eq u _ => u (Fin.last k)
  | .modEq u _ _ => u (Fin.last k)
  | .gt u _ => u (Fin.last k)

private def lastCoeffLcm {k : ℕ} (bs : BasicDesc (k + 1)) : ℕ+ :=
  bs.foldr
    (fun c acc ↦ if h : (lastCoeff c).natAbs = 0 then acc else lcmPos ⟨_, Nat.pos_of_ne_zero h⟩ acc)
    1

private lemma dvd_lastCoeffLcm {k : ℕ} {bs : BasicDesc (k + 1)} {c : ElementaryConstraint (k + 1)}
    (hc : c ∈ bs) (hne : lastCoeff c ≠ 0) :
    (lastCoeff c).natAbs ∣ (lastCoeffLcm bs).val := by
  induction bs with
  | nil => cases hc
  | cons c₀ bs ih =>
    simp only [lastCoeffLcm, List.foldr_cons]
    rcases List.mem_cons.mp hc with rfl | hc'
    · rw [dite_eq_right (Int.natAbs_ne_zero.mpr hne)]
      exact Nat.dvd_lcm_left _ _
    · split_ifs
      · exact ih hc'
      · exact dvd_trans (ih hc') (Nat.dvd_lcm_right _ _)

private lemma int_exists_max_of_ne_nil (L : List ℤ) (hL : L ≠ []) :
    ∃ a ∈ L, ∀ a' ∈ L, a' ≤ a := by
  induction L with
  | nil => exact (hL rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, List.mem_singleton_self x, fun a' ha' ↦ le_of_eq (List.mem_singleton.mp ha')⟩
    | cons y ys =>
      obtain ⟨m, hm, hmax⟩ := ih (List.cons_ne_nil y ys)
      by_cases hxm : x ≤ m
      · exact ⟨m, List.mem_cons_of_mem x hm, fun a' ha' ↦
          (List.mem_cons.mp ha').elim (fun h ↦ h ▸ hxm) (hmax a')⟩
      · exact ⟨x, List.mem_cons_self, fun a' ha' ↦
          (List.mem_cons.mp ha').elim (fun h ↦ h ▸ le_rfl)
            (fun h ↦ le_trans (hmax a' h) (le_of_not_ge hxm))⟩

private lemma int_exists_min_bound (L : List ℤ) : ∃ m : ℤ, ∀ b ∈ L, m ≤ b := by
  induction L with
  | nil => exact ⟨0, fun _ h ↦ by cases h⟩
  | cons x xs ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨min x m, fun b hb ↦
      (List.mem_cons.mp hb).elim (fun h ↦ h ▸ min_le_left _ _)
        (fun h ↦ le_trans (min_le_right _ _) (hm b h))⟩

private lemma cooper_elim_int_no_lower (uppers : List ℤ) (congs : List (ℤ × ℕ+)) (L : ℕ+)
    (hL : ∀ p ∈ congs, (p.2 : ℤ) ∣ (L : ℤ)) :
    (∃ y : ℤ, (∀ b ∈ uppers, y < b) ∧ (∀ p ∈ congs, y ≡ p.1 [ZMOD (p.2 : ℤ)])) ↔
      ∃ j ∈ List.range L.val, ∀ p ∈ congs, (j : ℤ) + 1 ≡ p.1 [ZMOD (p.2 : ℤ)] := by
  have hLpos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr L.property
  constructor
  · rintro ⟨y, _, hcongs⟩
    set r : ℤ := (y - 1) % (L : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg (y - 1) (ne_of_gt hLpos)
    have hrL : r < (L : ℤ) := Int.emod_lt_of_pos (y - 1) hLpos
    refine ⟨r.toNat, List.mem_range.mpr ((Int.toNat_lt hr0).mpr hrL), fun p hp ↦ ?_⟩
    have hmod : (r.toNat : ℤ) + 1 ≡ y [ZMOD (L : ℤ)] := by
      rw [Int.toNat_of_nonneg hr0, Int.modEq_iff_dvd]
      have hdiv := Int.emod_add_mul_ediv (y - 1) (L : ℤ)
      exact ⟨(y - 1) / (L : ℤ), by linarith⟩
    exact (hmod.of_dvd (hL p hp)).trans (hcongs p hp)
  · rintro ⟨j, _, hj⟩
    obtain ⟨m, hm⟩ := int_exists_min_bound uppers
    set K : ℤ := max 1 ((j : ℤ) + 2 - m)
    have hK1 : 1 ≤ K := le_max_left _ _
    have hK2 : (j : ℤ) + 2 - m ≤ K := le_max_right _ _
    refine ⟨(j : ℤ) + 1 - K * (L : ℤ), fun b hb ↦ ?_, fun p hp ↦ ?_⟩
    · have := hm b hb
      have : K ≤ K * (L : ℤ) := by nlinarith
      linarith
    · have hmod : (j : ℤ) + 1 - K * (L : ℤ) ≡ (j : ℤ) + 1 [ZMOD (L : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨K, by ring⟩
      exact (hmod.of_dvd (hL p hp)).trans (hj p hp)

private lemma cooper_elim_int_with_lower (lowers uppers : List ℤ) (congs : List (ℤ × ℕ+))
    (L : ℕ+) (hlow : lowers ≠ []) (hL : ∀ p ∈ congs, (p.2 : ℤ) ∣ (L : ℤ)) :
    (∃ y : ℤ, (∀ a ∈ lowers, a < y) ∧ (∀ b ∈ uppers, y < b) ∧
      (∀ p ∈ congs, y ≡ p.1 [ZMOD (p.2 : ℤ)])) ↔
      ∃ a ∈ lowers, ∃ j ∈ List.range L.val,
        (∀ a' ∈ lowers, a' < a + (j : ℤ) + 1) ∧
        (∀ b ∈ uppers, a + (j : ℤ) + 1 < b) ∧
        (∀ p ∈ congs, a + (j : ℤ) + 1 ≡ p.1 [ZMOD (p.2 : ℤ)]) := by
  have hLpos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr L.property
  constructor
  · rintro ⟨y, hlow_y, hup_y, hcong_y⟩
    obtain ⟨a, ha, hamax⟩ := int_exists_max_of_ne_nil lowers hlow
    have hay : a < y := hlow_y a ha
    set r : ℤ := (y - a - 1) % (L : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg (y - a - 1) (ne_of_gt hLpos)
    have hrL : r < (L : ℤ) := Int.emod_lt_of_pos (y - a - 1) hLpos
    have hcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    have hdiv_nonneg : 0 ≤ (y - a - 1) / (L : ℤ) :=
      Int.ediv_nonneg (by omega) (le_of_lt hLpos)
    have hdiv_eq := Int.emod_add_mul_ediv (y - a - 1) (L : ℤ)
    have hr_le : r ≤ y - a - 1 := by nlinarith
    refine ⟨a, ha, r.toNat, List.mem_range.mpr ((Int.toNat_lt hr0).mpr hrL),
      fun a' ha' ↦ by have := hamax a' ha'; omega,
      fun b hb ↦ by have := hup_y b hb; omega,
      fun p hp ↦ ?_⟩
    have hmod : a + (r.toNat : ℤ) + 1 ≡ y [ZMOD (L : ℤ)] := by
      rw [hcast, Int.modEq_iff_dvd]
      exact ⟨(y - a - 1) / (L : ℤ), by linarith⟩
    exact (hmod.of_dvd (hL p hp)).trans (hcong_y p hp)
  · rintro ⟨a, _, j, _, hlow', hup', hcong'⟩
    exact ⟨a + (j : ℤ) + 1, hlow', hup', hcong'⟩

private structure CooperSystem (k : ℕ) where
  indep : BasicDesc k
  lowers : List (LinExpr k)
  uppers : List (LinExpr k)
  congs : List (LinExpr k × ℕ+)

private def normalizeStep {k : ℕ} (M : ℕ+) (c : ElementaryConstraint (k + 1))
    (sys : CooperSystem k) : CooperSystem k :=
  match c with
  | .eq _ _ => sys
  | .gt u a =>
    let u' : Fin k → ℤ := fun i ↦ u i.castSucc
    let coeff := u (Fin.last k)
    if coeff = 0 then
      { sys with indep := .gt u' a :: sys.indep }
    else
      let q : ℤ := (M.val / coeff.natAbs : ℕ)
      if 0 < coeff then
        { sys with lowers := ⟨fun i ↦ -(q * u' i), q * a⟩ :: sys.lowers }
      else
        { sys with uppers := ⟨fun i ↦ q * u' i, -(q * a)⟩ :: sys.uppers }
  | .modEq u a b =>
    let u' : Fin k → ℤ := fun i ↦ u i.castSucc
    let coeff := u (Fin.last k)
    if coeff = 0 then
      { sys with indep := .modEq u' a b :: sys.indep }
    else
      let qNat : ℕ := M.val / coeff.natAbs
      let qPos : ℕ+ := if hq : 0 < qNat then ⟨qNat, hq⟩ else 1
      let q : ℤ := (qPos.val : ℤ)
      let D : ℕ+ := qPos * b
      if 0 < coeff then
        { sys with congs := (⟨fun i ↦ -(q * u' i), q * a⟩, D) :: sys.congs }
      else
        { sys with congs := (⟨fun i ↦ q * u' i, -(q * a)⟩, D) :: sys.congs }

private def normalizeBasic {k : ℕ} (bs : BasicDesc (k + 1)) (M : ℕ+) : CooperSystem k :=
  bs.foldr (normalizeStep M) ⟨[], [], [], [(⟨0, 0⟩, M)]⟩

private lemma normalizeBasic_cons {k : ℕ} (c : ElementaryConstraint (k + 1))
    (bs : BasicDesc (k + 1)) (M : ℕ+) :
    normalizeBasic (c :: bs) M = normalizeStep M c (normalizeBasic bs M) := rfl

private def CooperSystem.holds {k : ℕ} (sys : CooperSystem k) (z' : Fin k → ℤ) (y : ℤ) : Prop :=
  z' ∈ basicToSet sys.indep ∧
  (∀ A ∈ sys.lowers, A.eval z' < y) ∧
  (∀ B ∈ sys.uppers, y < B.eval z') ∧
  (∀ p ∈ sys.congs, y ≡ p.1.eval z' [ZMOD (p.2 : ℤ)])

private lemma sum_snoc_mul {k : ℕ} (u : Fin (k + 1) → ℤ) (z' : Fin k → ℤ) (x : ℤ) :
    ∑ i : Fin (k + 1), u i * (Fin.snoc (α := fun _ ↦ ℤ) z' x) i =
      (∑ i : Fin k, u i.castSucc * z' i) + u (Fin.last k) * x := by
  rw [Fin.sum_univ_castSucc]
  simp

private lemma q_mul_coeff_pos {M : ℕ+} {c : ℤ} (hc : 0 < c) (hdvd : c.natAbs ∣ M.val) :
    ((M.val / c.natAbs : ℕ) : ℤ) * c = (M : ℤ) ∧ 0 < M.val / c.natAbs := by
  have hmul : M.val / c.natAbs * c.natAbs = M.val := Nat.div_mul_cancel hdvd
  have hqpos : 0 < M.val / c.natAbs := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h, zero_mul] at hmul
    exact Nat.ne_of_gt M.property hmul.symm
  refine ⟨?_, hqpos⟩
  rw [← Int.natAbs_of_nonneg (le_of_lt hc)]
  exact_mod_cast hmul

private lemma q_mul_coeff_neg {M : ℕ+} {c : ℤ} (hc : c < 0) (hdvd : c.natAbs ∣ M.val) :
    ((M.val / c.natAbs : ℕ) : ℤ) * c = -(M : ℤ) ∧ 0 < M.val / c.natAbs := by
  have hmul : M.val / c.natAbs * c.natAbs = M.val := Nat.div_mul_cancel hdvd
  have hqpos : 0 < M.val / c.natAbs := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h, zero_mul] at hmul
    exact Nat.ne_of_gt M.property hmul.symm
  have hmulZ : ((M.val / c.natAbs : ℕ) : ℤ) * (c.natAbs : ℤ) = (M : ℤ) := by exact_mod_cast hmul
  rw [Int.ofNat_natAbs_of_nonpos (le_of_lt hc)] at hmulZ
  exact ⟨by linarith, hqpos⟩

private lemma scale_gt_pos {q S c x a M : ℤ} (hq : 0 < q) (hqM : q * c = M) :
    (-q * S + q * a < M * x) ↔ a < S + c * x := by
  rw [← hqM]
  constructor <;> intro h <;> nlinarith

private lemma scale_gt_neg {q S c x a M : ℤ} (hq : 0 < q) (hqM : q * c = -M) :
    (M * x < q * S + -(q * a)) ↔ a < S + c * x := by
  have hM : M = -(q * c) := by linarith
  rw [hM]
  constructor <;> intro h <;> nlinarith

private lemma scale_modEq_pos {q S c x a M b : ℤ} (hq : q ≠ 0) (hqM : q * c = M) :
    (M * x ≡ -q * S + q * a [ZMOD q * b]) ↔ S + c * x ≡ a [ZMOD b] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  symm
  rw [← Int.mul_dvd_mul_iff_left hq]
  have heq : q * (a - (S + c * x)) = (-q * S + q * a) - M * x := by
    rw [← hqM]; ring
  rw [heq]

private lemma scale_modEq_neg {q S c x a M b : ℤ} (hq : q ≠ 0) (hqM : q * c = -M) :
    (M * x ≡ q * S + -(q * a) [ZMOD q * b]) ↔ S + c * x ≡ a [ZMOD b] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  symm
  rw [← Int.mul_dvd_mul_iff_left hq]
  have heq : q * (a - (S + c * x)) = -((q * S + -(q * a)) - M * x) := by
    have hM : M = -(q * c) := by linarith
    rw [hM]; ring
  rw [heq, dvd_neg]

private lemma sum_neg_mul_left {k : ℕ} (q : ℤ) (u : Fin k → ℤ) (z : Fin k → ℤ) :
    ∑ i : Fin k, -(q * u i) * z i = -q * ∑ i : Fin k, u i * z i := by
  simp only [neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]

private lemma sum_mul_left {k : ℕ} (q : ℤ) (u : Fin k → ℤ) (z : Fin k → ℤ) :
    ∑ i : Fin k, (q * u i) * z i = q * ∑ i : Fin k, u i * z i := by
  simp only [mul_assoc, ← Finset.mul_sum]

private lemma normalizeStep_holds {k : ℕ} (M : ℕ+) (c : ElementaryConstraint (k + 1))
    (sys : CooperSystem k) (z' : Fin k → ℤ) (x : ℤ)
    (hnoeq : ∀ u a, c ≠ .eq u a)
    (hdvd : lastCoeff c ≠ 0 → (lastCoeff c).natAbs ∣ M.val) :
    (normalizeStep M c sys).holds z' ((M : ℤ) * x) ↔
      Fin.snoc z' x ∈ c.toSet ∧ sys.holds z' ((M : ℤ) * x) := by
  cases c with
  | eq u a => exact (hnoeq u a rfl).elim
  | gt u a =>
    simp only [normalizeStep, CooperSystem.holds]
    by_cases h0 : u (Fin.last k) = 0
    · simp only [h0, ↓reduceIte, basicToSet_cons, Set.mem_inter_iff,
        ElementaryConstraint.mem_toSet_gt, sum_snoc_mul, zero_mul, add_zero]
      tauto
    · simp only [h0, ↓reduceIte]
      have hd : (u (Fin.last k)).natAbs ∣ M.val := hdvd h0
      by_cases hpos : 0 < u (Fin.last k)
      · obtain ⟨hqM, hqpos⟩ := q_mul_coeff_pos hpos hd
        simp only [hpos, ↓reduceIte, List.mem_cons, forall_eq_or_imp,
          ElementaryConstraint.mem_toSet_gt, sum_snoc_mul, LinExpr.eval, sum_neg_mul_left]
        rw [scale_gt_pos (Int.natCast_pos.mpr hqpos) hqM]
        tauto
      · obtain ⟨hqM, hqpos⟩ := q_mul_coeff_neg (by omega) hd
        simp only [hpos, ↓reduceIte, List.mem_cons, forall_eq_or_imp,
          ElementaryConstraint.mem_toSet_gt, sum_snoc_mul, LinExpr.eval, sum_mul_left]
        rw [scale_gt_neg (Int.natCast_pos.mpr hqpos) hqM]
        tauto
  | modEq u a b =>
    simp only [normalizeStep, CooperSystem.holds]
    by_cases h0 : u (Fin.last k) = 0
    · simp only [h0, ↓reduceIte, basicToSet_cons, Set.mem_inter_iff,
        ElementaryConstraint.mem_toSet_modEq, sum_snoc_mul, zero_mul, add_zero]
      tauto
    · simp only [h0, ↓reduceIte]
      have hd : (u (Fin.last k)).natAbs ∣ M.val := hdvd h0
      by_cases hpos : 0 < u (Fin.last k)
      · obtain ⟨hqM, hqpos⟩ := q_mul_coeff_pos hpos hd
        have hqne : ((M.val / (u (Fin.last k)).natAbs : ℕ) : ℤ) ≠ 0 := by
          exact_mod_cast Nat.ne_of_gt hqpos
        simp only [hqpos, ↓reduceDIte, hpos, ↓reduceIte, List.mem_cons, forall_eq_or_imp,
          ElementaryConstraint.mem_toSet_modEq, sum_snoc_mul, LinExpr.eval, sum_neg_mul_left]
        have hmod := scale_modEq_pos (S := ∑ i : Fin k, u i.castSucc * z' i) (x := x) (a := a)
          (b := (b : ℤ)) hqne hqM
        exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨hmod.mp h4, h1, h2, h3, h5⟩,
          fun ⟨h0', h1, h2, h3, h5⟩ ↦ ⟨h1, h2, h3, hmod.mpr h0', h5⟩⟩
      · obtain ⟨hqM, hqpos⟩ := q_mul_coeff_neg (by omega) hd
        have hqne : ((M.val / (u (Fin.last k)).natAbs : ℕ) : ℤ) ≠ 0 := by
          exact_mod_cast Nat.ne_of_gt hqpos
        simp only [hqpos, ↓reduceDIte, hpos, ↓reduceIte, List.mem_cons, forall_eq_or_imp,
          ElementaryConstraint.mem_toSet_modEq, sum_snoc_mul, LinExpr.eval, sum_mul_left]
        have hmod := scale_modEq_neg (S := ∑ i : Fin k, u i.castSucc * z' i) (x := x) (a := a)
          (b := (b : ℤ)) hqne hqM
        exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨hmod.mp h4, h1, h2, h3, h5⟩,
          fun ⟨h0', h1, h2, h3, h5⟩ ↦ ⟨h1, h2, h3, hmod.mpr h0', h5⟩⟩

private lemma mem_congs_M {k : ℕ} (bs : BasicDesc (k + 1)) (M : ℕ+) :
    (⟨0, 0⟩, M) ∈ (normalizeBasic bs M).congs := by
  induction bs with
  | nil => simp [normalizeBasic]
  | cons c bs ih =>
    rw [normalizeBasic_cons]
    cases c with
    | eq _ _ => exact ih
    | gt _ _ => simp only [normalizeStep]; split_ifs <;> exact ih
    | modEq _ _ _ => simp only [normalizeStep]; split_ifs <;> simp [ih]

private lemma exists_snoc_iff_exists_cooper {k : ℕ} (bs : BasicDesc (k + 1)) (z' : Fin k → ℤ) :
    (∃ x : ℤ, Fin.snoc z' x ∈ basicToSet bs) ↔
      ∃ y : ℤ, (normalizeBasic (elimEqBasic bs) (lastCoeffLcm (elimEqBasic bs))).holds z' y := by
  set bs' := elimEqBasic bs
  set M := lastCoeffLcm bs'
  have hnoeq : ∀ c ∈ bs', ∀ u a, c ≠ .eq u a := by
    intro c hc u a
    simp only [bs', elimEqBasic, List.mem_flatMap] at hc
    rcases hc with ⟨c₀, _, hc₀⟩
    cases c₀ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc₀ <;>
      rcases hc₀ with rfl | rfl <;> simp
  have hdvd : ∀ c ∈ bs', lastCoeff c ≠ 0 → (lastCoeff c).natAbs ∣ M.val :=
    fun c hc hne ↦ dvd_lastCoeffLcm hc hne
  have hmain : ∀ (l : BasicDesc (k + 1)),
      (∀ c ∈ l, ∀ u a, c ≠ .eq u a) →
      (∀ c ∈ l, lastCoeff c ≠ 0 → (lastCoeff c).natAbs ∣ M.val) →
      ∀ x : ℤ, (normalizeBasic l M).holds z' ((M : ℤ) * x) ↔
        Fin.snoc z' x ∈ basicToSet l := by
    intro l hne hl x
    induction l with
    | nil =>
      simp only [normalizeBasic, List.foldr_nil, CooperSystem.holds, basicToSet_nil,
        Set.mem_univ, List.not_mem_nil, false_implies, implies_true, List.mem_singleton,
        forall_eq, LinExpr.eval, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        true_and, iff_true]
      exact Int.modEq_iff_dvd.mpr ⟨-x, by ring⟩
    | cons c cs ih =>
      rw [normalizeBasic_cons, basicToSet_cons, Set.mem_inter_iff,
        normalizeStep_holds M c _ z' x (hne c List.mem_cons_self) (hl c List.mem_cons_self),
        ih (fun c' hc' ↦ hne c' (List.mem_cons_of_mem _ hc'))
          (fun c' hc' ↦ hl c' (List.mem_cons_of_mem _ hc'))]
  constructor
  · rintro ⟨x, hx⟩
    rw [← basicToSet_elimEqBasic bs] at hx
    exact ⟨(M : ℤ) * x, (hmain bs' hnoeq hdvd x).mpr hx⟩
  · rintro ⟨y, hy⟩
    have hM : y ≡ (LinExpr.mk (0 : Fin k → ℤ) 0).eval z' [ZMOD (M : ℤ)] :=
      hy.2.2.2 _ (mem_congs_M bs' M)
    simp only [LinExpr.eval, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      Int.modEq_zero_iff_dvd] at hM
    rcases hM with ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    rw [← basicToSet_elimEqBasic bs]
    exact (hmain bs' hnoeq hdvd x).mp hy

private def congsLcm {k : ℕ} (congs : List (LinExpr k × ℕ+)) : ℕ+ :=
  congs.foldr (fun p acc ↦ lcmPos p.2 acc) 1

private lemma dvd_congsLcm {k : ℕ} {congs : List (LinExpr k × ℕ+)} {p : LinExpr k × ℕ+}
    (hp : p ∈ congs) :
    (p.2 : ℤ) ∣ (congsLcm congs : ℤ) := by
  suffices p.2.val ∣ (congsLcm congs).val by exact_mod_cast this
  induction congs with
  | nil => cases hp
  | cons q qs ih =>
    simp only [congsLcm, List.foldr_cons]
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih hp') (Nat.dvd_lcm_right _ _)

private def substCandidate {k : ℕ} (sys : CooperSystem k) (E : LinExpr k) : BasicDesc k :=
  sys.indep ++
  sys.lowers.map (fun A ↦ .gt (fun i ↦ E.coeff i - A.coeff i) (A.const - E.const)) ++
  sys.uppers.map (fun B ↦ .gt (fun i ↦ B.coeff i - E.coeff i) (E.const - B.const)) ++
  sys.congs.map (fun p ↦ .modEq (fun i ↦ E.coeff i - p.1.coeff i) (p.1.const - E.const) p.2)

private lemma mem_basicToSet_substCandidate {k : ℕ} (sys : CooperSystem k) (E : LinExpr k)
    (z' : Fin k → ℤ) :
    z' ∈ basicToSet (substCandidate sys E) ↔ sys.holds z' (E.eval z') := by
  simp only [substCandidate, basicToSet_append, Set.mem_inter_iff, CooperSystem.holds,
    mem_basicToSet, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    ElementaryConstraint.mem_toSet_gt, ElementaryConstraint.mem_toSet_modEq, LinExpr.eval]
  have hgt : ∀ (e₁ e₂ : LinExpr k),
      (e₁.const - e₂.const < ∑ i, (e₂.coeff i - e₁.coeff i) * z' i) ↔
        (∑ i, e₁.coeff i * z' i) + e₁.const < (∑ i, e₂.coeff i * z' i) + e₂.const := by
    intro e₁ e₂
    have hs : ∑ i, (e₂.coeff i - e₁.coeff i) * z' i =
        (∑ i, e₂.coeff i * z' i) - ∑ i, e₁.coeff i * z' i := by
      simp [sub_mul, Finset.sum_sub_distrib]
    omega
  have hmod : ∀ (e₁ e₂ : LinExpr k) (D : ℕ+),
      ((∑ i, (e₁.coeff i - e₂.coeff i) * z' i) ≡ e₂.const - e₁.const [ZMOD (D : ℤ)]) ↔
        ((∑ i, e₁.coeff i * z' i) + e₁.const ≡ (∑ i, e₂.coeff i * z' i) + e₂.const
          [ZMOD (D : ℤ)]) := by
    intro e₁ e₂ D
    have hs : ∑ i, (e₁.coeff i - e₂.coeff i) * z' i =
        (∑ i, e₁.coeff i * z' i) - ∑ i, e₂.coeff i * z' i := by
      simp [sub_mul, Finset.sum_sub_distrib]
    rw [hs, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
    have heq : (e₂.const - e₁.const) - ((∑ i, e₁.coeff i * z' i) - ∑ i, e₂.coeff i * z' i) =
        ((∑ i, e₂.coeff i * z' i) + e₂.const) - ((∑ i, e₁.coeff i * z' i) + e₁.const) := by ring
    rw [heq]
  simp only [hgt, hmod, and_assoc]

private def projectLastBasic {k : ℕ} (bs : BasicDesc (k + 1)) : Desc k :=
  let bs' := elimEqBasic bs
  let M := lastCoeffLcm bs'
  let sys := normalizeBasic bs' M
  let L := congsLcm sys.congs
  if sys.lowers.isEmpty then
    (List.range L.val).map fun (j : ℕ) ↦
      sys.indep ++
      sys.congs.map fun p ↦
        .modEq (fun i ↦ -p.1.coeff i) (p.1.const - ((j : ℤ) + 1)) p.2
  else
    sys.lowers.flatMap fun A ↦
      (List.range L.val).map fun (j : ℕ) ↦
        substCandidate sys ⟨A.coeff, A.const + (j : ℤ) + 1⟩

private lemma toSet_projectLastBasic {k : ℕ} (bs : BasicDesc (k + 1)) :
    (projectLastBasic bs).toSet = {z' : Fin k → ℤ | ∃ x : ℤ, Fin.snoc z' x ∈ basicToSet bs} := by
  ext z'
  simp only [Set.mem_ofPred_eq]
  rw [exists_snoc_iff_exists_cooper bs z']
  set sys := normalizeBasic (elimEqBasic bs) (lastCoeffLcm (elimEqBasic bs))
  set L := congsLcm sys.congs
  let congsZ : List (ℤ × ℕ+) := sys.congs.map fun p ↦ (p.1.eval z', p.2)
  have hL : ∀ p ∈ congsZ, (p.2 : ℤ) ∣ (L : ℤ) := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact dvd_congsLcm hq
  change z' ∈ (if sys.lowers.isEmpty then _ else _ : Desc k).toSet ↔ ∃ y : ℤ, sys.holds z' y
  by_cases hlow : sys.lowers = []
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h (by simp [hlow])).elim)]
    have hlhs : (∃ y : ℤ, sys.holds z' y) ↔ z' ∈ basicToSet sys.indep ∧
        ∃ y : ℤ, (∀ b ∈ sys.uppers.map (·.eval z'), y < b) ∧
          (∀ p ∈ congsZ, y ≡ p.1 [ZMOD (p.2 : ℤ)]) := by
      simp only [CooperSystem.holds, hlow, List.not_mem_nil, false_implies, implies_true, true_and,
        exists_and_left, congsZ, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
    rw [hlhs, cooper_elim_int_no_lower _ congsZ L hL]
    have hmod_iff : ∀ (j : ℕ) (p : LinExpr k × ℕ+),
        ((∑ i, -p.1.coeff i * z' i) ≡ p.1.const - ((j : ℤ) + 1) [ZMOD (p.2 : ℤ)]) ↔
        ((j : ℤ) + 1 ≡ p.1.eval z' [ZMOD (p.2 : ℤ)]) := by
      intro j p
      simp only [LinExpr.eval, Int.modEq_iff_dvd]
      have hsub : (p.1.const - ((j : ℤ) + 1)) - ∑ i, -p.1.coeff i * z' i =
          ((∑ i, p.1.coeff i * z' i) + p.1.const) - ((j : ℤ) + 1) := by
        simp [neg_mul, Finset.sum_neg_distrib]; ring
      rw [hsub]
    constructor
    · rintro ⟨bs₀, hbs₀, hz₀⟩
      rcases List.mem_map.mp hbs₀ with ⟨j, hj, rfl⟩
      rw [← mem_basicToSet, basicToSet_append, Set.mem_inter_iff] at hz₀
      refine ⟨hz₀.1, j, hj, fun q hq ↦ ?_⟩
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      have hpz := mem_basicToSet.mp hz₀.2 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      exact (hmod_iff j p).mp hpz
    · rintro ⟨hind, j, hj, hcg⟩
      refine ⟨_, List.mem_map.mpr ⟨j, hj, rfl⟩, ?_⟩
      rw [← mem_basicToSet, basicToSet_append, Set.mem_inter_iff]
      refine ⟨hind, mem_basicToSet.mpr fun c hc ↦ ?_⟩
      rcases List.mem_map.mp hc with ⟨p, hp, rfl⟩
      exact (hmod_iff j p).mpr (hcg _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  · have hne : ¬sys.lowers.isEmpty = true := by
      cases h : sys.lowers with
      | nil => exact (hlow h).elim
      | cons _ _ => simp
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
    have hlow_map : sys.lowers.map (·.eval z') ≠ [] := by
      cases h : sys.lowers with
      | nil => exact (hlow h).elim
      | cons _ _ => simp
    have hlhs : (∃ y : ℤ, sys.holds z' y) ↔ z' ∈ basicToSet sys.indep ∧
        ∃ y : ℤ, (∀ a ∈ sys.lowers.map (·.eval z'), a < y) ∧
          (∀ b ∈ sys.uppers.map (·.eval z'), y < b) ∧
          (∀ p ∈ congsZ, y ≡ p.1 [ZMOD (p.2 : ℤ)]) := by
      simp only [CooperSystem.holds, exists_and_left, congsZ, List.mem_map, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂]
    rw [hlhs, cooper_elim_int_with_lower _ _ congsZ L hlow_map hL]
    constructor
    · rintro ⟨bs₀, hbs₀, hz₀⟩
      rcases List.mem_flatMap.mp hbs₀ with ⟨A, hA, hj_mem⟩
      rcases List.mem_map.mp hj_mem with ⟨j, hj, rfl⟩
      rw [← mem_basicToSet, mem_basicToSet_substCandidate] at hz₀
      have heval : (LinExpr.mk A.coeff (A.const + (j : ℤ) + 1)).eval z' =
          A.eval z' + (j : ℤ) + 1 := by simp [LinExpr.eval, add_assoc]
      rw [heval] at hz₀
      refine ⟨hz₀.1, A.eval z', List.mem_map.mpr ⟨A, hA, rfl⟩, j, hj, ?_, ?_, ?_⟩
      · intro a' ha'
        rcases List.mem_map.mp ha' with ⟨A', hA'mem, rfl⟩
        exact hz₀.2.1 A' hA'mem
      · intro b hb
        rcases List.mem_map.mp hb with ⟨B, hBmem, rfl⟩
        exact hz₀.2.2.1 B hBmem
      · intro q hq
        rcases List.mem_map.mp hq with ⟨p, hpmem, rfl⟩
        exact hz₀.2.2.2 p hpmem
    · rintro ⟨hind, a, ha, j, hj, hlo, hup, hcg⟩
      rcases List.mem_map.mp ha with ⟨A, hA, rfl⟩
      refine ⟨substCandidate sys ⟨A.coeff, A.const + (j : ℤ) + 1⟩,
        List.mem_flatMap.mpr ⟨A, hA, List.mem_map.mpr ⟨j, hj, rfl⟩⟩, ?_⟩
      rw [← mem_basicToSet, mem_basicToSet_substCandidate]
      have heval : (LinExpr.mk A.coeff (A.const + (j : ℤ) + 1)).eval z' =
          A.eval z' + (j : ℤ) + 1 := by simp [LinExpr.eval, add_assoc]
      rw [heval]
      exact ⟨hind,
        fun A' hA' ↦ hlo (A'.eval z') (List.mem_map.mpr ⟨A', hA', rfl⟩),
        fun B hB ↦ hup (B.eval z') (List.mem_map.mpr ⟨B, hB, rfl⟩),
        fun p hp ↦ hcg (p.1.eval z', p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩

/-- Computable elimination of the last integer variable from a description via Cooper's
quantifier elimination algorithm. -/
def Desc.projectLast {k : ℕ} (d : Desc (k + 1)) : Desc k :=
  d.flatMap projectLastBasic

@[simp]
theorem Desc.toSet_projectLast {k : ℕ} (d : Desc (k + 1)) :
    d.projectLast.toSet = {z' : Fin k → ℤ | ∃ x : ℤ, Fin.snoc z' x ∈ d.toSet} := by
  ext z'
  simp only [Desc.projectLast, Desc.mem_toSet, List.mem_flatMap, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨bs, ⟨bs₀, hbs₀, hbs⟩, h⟩
    have hz' : z' ∈ (projectLastBasic bs₀).toSet := ⟨bs, hbs, h⟩
    rw [toSet_projectLastBasic] at hz'
    obtain ⟨x, hx⟩ := hz'
    exact ⟨x, bs₀, hbs₀, hx⟩
  · rintro ⟨x, bs₀, hbs₀, hx⟩
    have hz' : z' ∈ (projectLastBasic bs₀).toSet := by
      rw [toSet_projectLastBasic]; exact ⟨x, hx⟩
    obtain ⟨bs, hbs, h⟩ := hz'
    exact ⟨bs, ⟨bs₀, hbs₀, hbs⟩, h⟩

/-- Computable projection of a description in $\mathbb{Z}^{k+l}$ onto the first $k$ coordinates
by iterating Cooper's quantifier elimination $l$ times. -/
def Desc.projectFirst (k : ℕ) : (l : ℕ) → Desc (k + l) → Desc k
  | 0, d => d
  | l + 1, d => Desc.projectFirst k l d.projectLast

private lemma fin_snoc_append {k l : ℕ} (z' : Fin k → ℤ) (y : Fin l → ℤ) (x : ℤ) :
    Fin.snoc (α := fun _ ↦ ℤ) (Fin.append z' y) x =
      Fin.append z' (Fin.snoc (α := fun _ ↦ ℤ) y x) := by
  ext i
  by_cases hi : i.val < k
  · have h1 : i = Fin.castSucc (Fin.castAdd l ⟨i.val, hi⟩) := by ext; simp
    have h2 : i = Fin.castAdd (l + 1) ⟨i.val, hi⟩ := by ext; simp
    conv_lhs => rw [h1, Fin.snoc_castSucc, Fin.append_left]
    conv_rhs => rw [h2, Fin.append_left]
  · by_cases hi2 : i.val < k + l
    · have hj : i.val - k < l := by omega
      have h1 : i = Fin.castSucc (Fin.natAdd k ⟨i.val - k, hj⟩) := by ext; simp; omega
      have h2 : i = Fin.natAdd k (Fin.castSucc ⟨i.val - k, hj⟩) := by ext; simp; omega
      conv_lhs => rw [h1, Fin.snoc_castSucc, Fin.append_right]
      conv_rhs => rw [h2, Fin.append_right, Fin.snoc_castSucc]
    · have h1 : i = Fin.last (k + l) := by ext; simp; omega
      have h2 : i = Fin.natAdd k (Fin.last l) := by ext; simp; omega
      conv_lhs => rw [h1, Fin.snoc_last]
      conv_rhs => rw [h2, Fin.append_right, Fin.snoc_last]

private lemma fin_append_zero {k : ℕ} (z' : Fin k → ℤ) (y : Fin 0 → ℤ) :
    Fin.append z' y = z' := by
  ext i
  have hi : i = Fin.castAdd 0 i := by ext; simp
  conv_lhs => rw [hi]
  exact Fin.append_left z' y i

@[simp]
theorem Desc.toSet_projectFirst (k l : ℕ) (d : Desc (k + l)) :
    (d.projectFirst k l).toSet = {z' : Fin k → ℤ | ∃ y : Fin l → ℤ, Fin.append z' y ∈ d.toSet} := by
  induction l with
  | zero =>
    ext z'
    simp only [Desc.projectFirst, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨Fin.elim0, by rwa [fin_append_zero]⟩,
      fun ⟨y, hy⟩ ↦ by rwa [fin_append_zero] at hy⟩
  | succ l ih =>
    ext z'
    simp only [Desc.projectFirst, ih, Desc.toSet_projectLast, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y', x, h⟩
      exact ⟨Fin.snoc y' x, by rwa [← fin_snoc_append]⟩
    · rintro ⟨y, hy⟩
      refine ⟨Fin.init y, y (Fin.last l), ?_⟩
      rw [fin_snoc_append, Fin.snoc_init_self]
      exact hy

/-- Computable image of a description in $\mathbb{Z}^k$ under the integral affine map
$x \mapsto A x + b$ into $\mathbb{Z}^l$, obtained by forming the affine graph in $\mathbb{Z}^{l+k}$
and projecting onto the first $l$ coordinates. -/
def Desc.image {k l : ℕ} (A : Matrix (Fin l) (Fin k) ℤ) (b : Fin l → ℤ) (d : Desc k) : Desc l :=
  let graphEq : BasicDesc (l + k) :=
    (List.finRange l).map fun r ↦
      .eq (Fin.addCases (fun i ↦ if i = r then 1 else 0) (fun j ↦ -A r j)) (b r)
  (((Desc.univ : Desc l).prod d).inter [graphEq]).projectFirst l k

@[simp]
theorem Desc.toSet_image {k l : ℕ} (A : Matrix (Fin l) (Fin k) ℤ) (b : Fin l → ℤ) (d : Desc k) :
    (d.image A b).toSet = (fun x ↦ A.mulVec x + b) '' d.toSet := by
  ext y
  simp only [Desc.image, Desc.toSet_projectFirst, Desc.toSet_inter, Desc.toSet_prod,
    Desc.toSet_univ, Desc.toSet_cons, Desc.toSet_nil, Set.union_empty, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Set.mem_univ, true_and, mem_basicToSet, List.mem_map, List.mem_finRange,
    forall_exists_index, forall_apply_eq_imp_iff, ElementaryConstraint.mem_toSet_eq, Set.mem_image]
  constructor
  · rintro ⟨x, hx, hgraph⟩
    refine ⟨x, ?_, ?_⟩
    · convert hx using 1
      ext j
      exact (Fin.append_right y x j).symm
    · ext r
      have hr := hgraph r
      rw [Fin.sum_univ_add] at hr
      simp only [Fin.append_left, Fin.append_right, Fin.addCases_left, Fin.addCases_right,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_mul,
        Finset.sum_neg_distrib] at hr
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      omega
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, ?_, fun r ↦ ?_⟩
    · convert hx using 1
      ext j
      exact Fin.append_right (A.mulVec x + b) x j
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Fin.addCases_left, Fin.addCases_right,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_mul,
        Finset.sum_neg_distrib, Pi.add_apply, Matrix.mulVec, dotProduct]
      ring

/-! ### Closure theorems for polyhedral sets -/

/-- The empty subset of $\mathbb{Z}^k$ is polyhedral. -/
theorem IsPolyhedral.empty {k : ℕ} : IsPolyhedral (∅ : Set (Fin k → ℤ)) :=
  ⟨Desc.empty, Desc.toSet_empty⟩

/-- The full lattice $\mathbb{Z}^k$ is polyhedral. -/
theorem IsPolyhedral.univ {k : ℕ} : IsPolyhedral (Set.univ : Set (Fin k → ℤ)) :=
  ⟨Desc.univ, Desc.toSet_univ⟩

/-- The solution set of any elementary constraint is polyhedral. -/
theorem IsPolyhedral.ofConstraint {k : ℕ} (c : ElementaryConstraint k) : IsPolyhedral c.toSet :=
  ⟨Desc.ofConstraint c, Desc.toSet_ofConstraint c⟩

/-- The union of two polyhedral sets is polyhedral. -/
theorem IsPolyhedral.union {k : ℕ} {X Y : Set (Fin k → ℤ)}
    (hX : IsPolyhedral X) (hY : IsPolyhedral Y) : IsPolyhedral (X ∪ Y) := by
  rcases hX with ⟨d₁, rfl⟩; rcases hY with ⟨d₂, rfl⟩
  exact ⟨d₁.union d₂, Desc.toSet_union d₁ d₂⟩

/-- The intersection of two polyhedral sets is polyhedral. -/
theorem IsPolyhedral.inter {k : ℕ} {X Y : Set (Fin k → ℤ)}
    (hX : IsPolyhedral X) (hY : IsPolyhedral Y) : IsPolyhedral (X ∩ Y) := by
  rcases hX with ⟨d₁, rfl⟩; rcases hY with ⟨d₂, rfl⟩
  exact ⟨d₁.inter d₂, Desc.toSet_inter d₁ d₂⟩

/-- The complement of a polyhedral set is polyhedral. -/
theorem IsPolyhedral.compl {k : ℕ} {X : Set (Fin k → ℤ)} (hX : IsPolyhedral X) :
    IsPolyhedral Xᶜ := by
  rcases hX with ⟨d, rfl⟩
  exact ⟨d.compl, Desc.toSet_compl d⟩

/-- The set difference of two polyhedral sets is polyhedral. -/
theorem IsPolyhedral.sdiff {k : ℕ} {X Y : Set (Fin k → ℤ)}
    (hX : IsPolyhedral X) (hY : IsPolyhedral Y) : IsPolyhedral (X \ Y) := by
  rcases hX with ⟨d₁, rfl⟩; rcases hY with ⟨d₂, rfl⟩
  exact ⟨d₁.sdiff d₂, Desc.toSet_sdiff d₁ d₂⟩

/-- The Cartesian product of polyhedral sets in $\mathbb{Z}^k$ and $\mathbb{Z}^l$ is polyhedral
in $\mathbb{Z}^{k+l}$. -/
theorem IsPolyhedral.prod {k l : ℕ} {X : Set (Fin k → ℤ)} {Y : Set (Fin l → ℤ)}
    (hX : IsPolyhedral X) (hY : IsPolyhedral Y) :
    IsPolyhedral {z : Fin (k + l) → ℤ |
      (fun i ↦ z (Fin.castAdd l i)) ∈ X ∧ (fun j ↦ z (Fin.natAdd k j)) ∈ Y} := by
  rcases hX with ⟨d₁, rfl⟩; rcases hY with ⟨d₂, rfl⟩
  exact ⟨d₁.prod d₂, Desc.toSet_prod d₁ d₂⟩

/-- Coordinate reindexing preserves polyhedral sets. -/
theorem IsPolyhedral.reindex {k l : ℕ} (e : Fin k ≃ Fin l) {X : Set (Fin k → ℤ)}
    (hX : IsPolyhedral X) : IsPolyhedral {z : Fin l → ℤ | z ∘ e ∈ X} := by
  rcases hX with ⟨d, rfl⟩
  exact ⟨d.reindex e, Desc.toSet_reindex e d⟩

/-- The preimage of a polyhedral set under an integral affine map is polyhedral. -/
theorem IsPolyhedral.preimage_affine {k l : ℕ} (A : Matrix (Fin l) (Fin k) ℤ) (b : Fin l → ℤ)
    {X : Set (Fin l → ℤ)} (hX : IsPolyhedral X) :
    IsPolyhedral ((fun x ↦ A.mulVec x + b) ⁻¹' X) := by
  rcases hX with ⟨d, rfl⟩
  exact ⟨d.preimage A b, Desc.toSet_preimage A b d⟩

/-- The projection of a polyhedral set in $\mathbb{Z}^{k+1}$ omitting the last coordinate is
polyhedral. -/
theorem IsPolyhedral.projectLast {k : ℕ} {X : Set (Fin (k + 1) → ℤ)} (hX : IsPolyhedral X) :
    IsPolyhedral {z' : Fin k → ℤ | ∃ x : ℤ, Fin.snoc z' x ∈ X} := by
  rcases hX with ⟨d, rfl⟩
  exact ⟨d.projectLast, Desc.toSet_projectLast d⟩

/-- The projection of a polyhedral set in $\mathbb{Z}^{k+l}$ onto its first $k$ coordinates is
polyhedral. -/
theorem IsPolyhedral.projectFirst {k l : ℕ} {X : Set (Fin (k + l) → ℤ)} (hX : IsPolyhedral X) :
    IsPolyhedral {z' : Fin k → ℤ | ∃ y : Fin l → ℤ, Fin.append z' y ∈ X} := by
  rcases hX with ⟨d, rfl⟩
  exact ⟨d.projectFirst k l, Desc.toSet_projectFirst k l d⟩

/-- The image of a polyhedral set under an integral affine map is polyhedral. -/
theorem IsPolyhedral.image_affine {k l : ℕ} (A : Matrix (Fin l) (Fin k) ℤ) (b : Fin l → ℤ)
    {X : Set (Fin k → ℤ)} (hX : IsPolyhedral X) :
    IsPolyhedral ((fun x ↦ A.mulVec x + b) '' X) := by
  rcases hX with ⟨d, rfl⟩
  exact ⟨d.image A b, Desc.toSet_image A b d⟩

/-- The nonnegative orthant $\mathbb{N}^k \subseteq \mathbb{Z}^k$ is polyhedral. -/
theorem IsPolyhedral.natOrthant (k : ℕ) :
    IsPolyhedral {z : Fin k → ℤ | ∀ i, 0 ≤ z i} :=
  ⟨Desc.natOrthant k, Desc.toSet_natOrthant k⟩

/-- Every finite subset of $\mathbb{Z}^k$ is polyhedral. -/
theorem IsPolyhedral.finite {k : ℕ} {X : Set (Fin k → ℤ)} (hX : X.Finite) : IsPolyhedral X := by
  classical
  refine ⟨Desc.ofList hX.toFinset.toList, ?_⟩
  rw [Desc.toSet_ofList]
  ext z; simp

end PolyhedralSet
