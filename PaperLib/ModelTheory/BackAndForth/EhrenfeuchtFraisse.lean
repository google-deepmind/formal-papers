module

public import PaperLib.ModelTheory.BackAndForth.QuantifierRank
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.ModelTheory.BackAndForth.Game.Finite
public import TauCeti.ModelTheory.Scott.NatPredicate

import TauCeti.ModelTheory.BackAndForth.PureSet
import TauCeti.ModelTheory.ModelExistence.CountableModel

/-!
# Hintikka Formulas, the Ehrenfeucht–Fraïssé Theorem, and Finite-Vocabulary Sharpness

This module develops inductive depth-`k` Hintikka codes and finitary Hintikka characteristic
formulas (`FirstOrder.Language.HintikkaCode`, `FirstOrder.Language.hintikkaCode`,
`FirstOrder.Language.hintikkaFormula`), establishes the four-way Ehrenfeucht–Fraïssé equivalence
and universe-independent Hintikka disjunctive normal form over finite relational vocabularies,
characterizes first-order elementary equivalence via level-`ω` back-and-forth equivalence and
finite-round game families, and constructs the countable unary-predicate counterexample
demonstrating sharpness of the finite-vocabulary hypothesis (`FirstOrder.Language.FinSuppBits` and
`FirstOrder.Language.FinSuppBitsWithAllTrue`).

## Main declarations

- `FirstOrder.Language.HintikkaCode`, `FirstOrder.Language.hintikkaCode`,
  `FirstOrder.Language.HintikkaCode.toFormula`, `FirstOrder.Language.hintikkaFormula`: depth-`k`
  Hintikka codes, exact classification of finite-depth `TauCeti.BFEquiv`
  (`FirstOrder.Language.hintikkaCode_eq_iff_bfEquiv`), finiteness of pointed tuple quotients
  (`FirstOrder.Language.instFiniteQuotientBfTupleSetoid`), and finitary Hintikka formulas.
- `FirstOrder.Language.ehrenfeucht_fraisse_tfae`,
  `FirstOrder.Language.bfEquiv_natCast_iff_boundedRankEquiv`,
  `FirstOrder.Language.nonempty_efStrategy_iff_boundedRankEquiv`,
  `FirstOrder.Language.exists_hintikkaCode_set_realize_iff_of_univ`,
  `FirstOrder.Language.exists_hintikkaCode_set_realize_iff`,
  `FirstOrder.Language.BoundedFormula.instFiniteQuotientSemanticSetoid`,
  `FirstOrder.Language.elementarilyEquivalent_iff_bfEquiv_omega0`,
  `FirstOrder.Language.elementarilyEquivalent_iff_nonempty_efStrategy_family`: the four-way
  Ehrenfeucht–Fraïssé theorem, universe-independent Hintikka disjunctive normal form, finiteness of
  bounded-rank semantic equivalence classes, and level-`ω` elementary equivalence.
- `FirstOrder.Language.boundedRankEquiv_empty_elim0_iff`,
  `FirstOrder.Language.boundedRankEquiv_two_fin_two_fin_three`,
  `FirstOrder.Language.not_boundedRankEquiv_three_fin_two_fin_three`: pure-set cardinality
  truncation characterization and `[Nontrivial]` separation witnesses on `Fin 2` vs `Fin 3`.
- `FirstOrder.Language.FinSuppBits`, `FirstOrder.Language.FinSuppBitsWithAllTrue`,
  `FirstOrder.Language.elementarilyEquivalent_finSuppBits_finSuppBitsWithAllTrue`,
  `FirstOrder.Language.not_bfEquiv_one_finSuppBits_finSuppBitsWithAllTrue`,
  `FirstOrder.Language.not_bfEquiv_omega0_finSuppBits_finSuppBitsWithAllTrue`: countably infinite
  elementarily equivalent `TauCeti.natPredicateLanguage`-structures failing depth-`1` and depth-`ω`
  back-and-forth equivalence.

## References

* Ahmet Faruk Saz, Siheng Xiong, Faramarz Fekri, *DISCD: Distributed Lossy Semantic
  Communication for Logical Deduction of Hypothesis*, arXiv:2502.05744 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace FirstOrder.Language

/-! ### Depth-`k` Hintikka codes and finitary Hintikka formulas -/

section Hintikka

universe u v w w' o x
variable {L : Language.{u, v}}

/-- Depth-`k` arity-`n` Hintikka codes for a first-order language `L`: at depth `0`, sets of
atomic `n`-tuple test indices; at depth `k + 1`, a depth-`k` arity-`n` code paired with a set of
depth-`k` arity-`(n + 1)` one-element extension codes. -/
def HintikkaCode (L : Language.{u, v}) : ℕ → ℕ → Type v
  | 0, n => Set (TauCeti.AtomicIdx L n)
  | k + 1, n => L.HintikkaCode k n × Set (L.HintikkaCode k (n + 1))

/-- Over a language with finitely many relation symbols across all arities, every Hintikka code
space `L.HintikkaCode k n` is finite. -/
instance instFiniteHintikkaCode [Finite (Σ l, L.Relations l)] :
    ∀ {k n : ℕ}, Finite (L.HintikkaCode k n)
  | 0, n => inferInstanceAs (Finite (Set (TauCeti.AtomicIdx L n)))
  | k + 1, n =>
    have := instFiniteHintikkaCode (k := k) (n := n)
    have := instFiniteHintikkaCode (k := k) (n := n + 1)
    inferInstanceAs (Finite (L.HintikkaCode k n × Set (L.HintikkaCode k (n + 1))))

/-- The depth-`k` Hintikka code realized by an `n`-tuple `a` in a relational `L`-structure `M`. -/
def hintikkaCode (L : Language.{u, v}) [L.IsRelational] {M : Type w} [L.Structure M] :
    ∀ (k : ℕ) {n : ℕ}, (Fin n → M) → L.HintikkaCode k n
  | 0, _, a => {τ | τ.Holds a}
  | k + 1, _, a => (L.hintikkaCode k a, Set.range fun x : M ↦ L.hintikkaCode k (Fin.snoc a x))

/-- At depth `0`, `hintikkaCode` records the set of atomic tests satisfied by the tuple. -/
@[simp, grind =] theorem hintikkaCode_zero [L.IsRelational] {M : Type w} [L.Structure M] {n : ℕ}
    (a : Fin n → M) :
    L.hintikkaCode 0 a = {τ | τ.Holds a} := rfl

/-- At depth `k + 1`, `hintikkaCode` pairs the depth-`k` code with the range of extension codes. -/
@[simp, grind =]
theorem hintikkaCode_succ [L.IsRelational] {M : Type w} [L.Structure M] (k : ℕ) {n : ℕ}
    (a : Fin n → M) :
    L.hintikkaCode (k + 1) a =
      (L.hintikkaCode k a, Set.range fun x : M ↦ L.hintikkaCode k (Fin.snoc a x)) := rfl

/-- Over any relational language (with no cardinality or finiteness restriction on `L`, `M`, or
`N`), two `n`-tuples have the same depth-`k` Hintikka code if and only if they are back-and-forth
equivalent at depth `k`. -/
theorem hintikkaCode_eq_iff_bfEquiv [L.IsRelational] {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    L.hintikkaCode k a = L.hintikkaCode k b ↔
      TauCeti.BFEquiv (L := L) (k : Ordinal.{o}) n a b := by
  induction k generalizing n with
  | zero =>
    change ({τ | τ.Holds a} : Set (TauCeti.AtomicIdx L n)) = {τ | τ.Holds b} ↔ _
    rw [Set.ext_iff, Nat.cast_zero, TauCeti.BFEquiv.zero, TauCeti.sameAtomicType_def]
    rfl
  | succ k ih =>
    change
      ((L.hintikkaCode k a, Set.range fun x : M ↦ L.hintikkaCode k (Fin.snoc a x)) :
        L.HintikkaCode k n × Set (L.HintikkaCode k (n + 1))) =
      (L.hintikkaCode k b, Set.range fun y : N ↦ L.hintikkaCode k (Fin.snoc b y)) ↔ _
    rw [Prod.mk.injEq, Nat.cast_succ, TauCeti.BFEquiv.add_one, ih, Set.ext_iff]
    refine and_congr_right' ?_
    constructor
    · intro h
      refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
      · obtain ⟨y, hy⟩ := (h (L.hintikkaCode k (Fin.snoc a x))).mp ⟨x, rfl⟩
        exact ⟨y, ih.mp hy.symm⟩
      · obtain ⟨x, hx⟩ := (h (L.hintikkaCode k (Fin.snoc b y))).mpr ⟨y, rfl⟩
        exact ⟨x, ih.mp hx⟩
    · rintro ⟨hforth, hback⟩ c
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨y, hy⟩ := hforth x
        exact ⟨y, (ih.mpr hy).symm⟩
      · rintro ⟨y, rfl⟩
        obtain ⟨x, hx⟩ := hback y
        exact ⟨x, ih.mpr hx⟩

/-- Over a relational language with finitely many relation symbols across all arities, the quotient
of pointed `n`-tuples of any indexed family of `L`-structures modulo depth-`k` back-and-forth
equivalence is finite. -/
instance instFiniteQuotientBfTupleSetoid [L.IsRelational] [Finite (Σ l, L.Relations l)]
    {ι : Type x} (fam : ι → Type w) [∀ i, L.Structure (fam i)] (k n : ℕ) :
    Finite (Quotient (TauCeti.bfTupleSetoid L fam (k : Ordinal.{o}) n)) := by
  refine Finite.of_injective
    (Quotient.lift (fun p : Σ i, Fin n → fam i ↦ L.hintikkaCode k p.2)
      fun p q hpq ↦ hintikkaCode_eq_iff_bfEquiv.mpr (TauCeti.bfTupleSetoid_apply.mp hpq)) ?_
  rintro ⟨p⟩ ⟨q⟩ hpq
  exact Quotient.sound (TauCeti.bfTupleSetoid_apply.mpr (hintikkaCode_eq_iff_bfEquiv.mp hpq))

namespace HintikkaCode

/-- The finitary bounded `L`-formula associated to a depth-`k` arity-`n` Hintikka code over a
language with finitely many relation symbols across all arities. -/
noncomputable def toFormula [Finite (Σ l, L.Relations l)] :
    ∀ {k n : ℕ}, L.HintikkaCode k n → L.BoundedFormula Empty n
  | 0, n, A =>
    let A' : Set (TauCeti.AtomicIdx L n) := A
    (BoundedFormula.iInf fun τ : A' ↦ τ.val.toFormula) ⊓
      (BoundedFormula.iInf fun τ : (A'ᶜ : Set (TauCeti.AtomicIdx L n)) ↦ τ.val.toFormula.not)
  | _ + 1, _, c =>
    c.1.toFormula ⊓
      (BoundedFormula.iInf fun d : c.2 ↦ d.val.toFormula.ex) ⊓
      (BoundedFormula.iSup fun d : c.2 ↦ d.val.toFormula).all

/-- At depth `0`, `HintikkaCode.toFormula` conjoins all positive atomic tests in `A` and negated
atomic tests outside `A`. -/
@[simp, grind =] theorem toFormula_zero [Finite (Σ l, L.Relations l)] {n : ℕ}
    (A : Set (TauCeti.AtomicIdx L n)) :
    HintikkaCode.toFormula (L := L) (k := 0) A =
      (BoundedFormula.iInf fun τ : A ↦ τ.val.toFormula) ⊓
        (BoundedFormula.iInf fun τ : (Aᶜ : Set (TauCeti.AtomicIdx L n)) ↦
          τ.val.toFormula.not) := rfl

/-- At depth `k + 1`, `HintikkaCode.toFormula` conjoins the depth-`k` formula, existential
witnesses for every extension code in `c.2`, and universal closure over `c.2`. -/
@[simp, grind =] theorem toFormula_succ [Finite (Σ l, L.Relations l)] {k n : ℕ}
    (c : L.HintikkaCode k n × Set (L.HintikkaCode k (n + 1))) :
    HintikkaCode.toFormula (L := L) (k := k + 1) c =
      c.1.toFormula ⊓
        (BoundedFormula.iInf fun d : c.2 ↦ d.val.toFormula.ex) ⊓
        (BoundedFormula.iSup fun d : c.2 ↦ d.val.toFormula).all := rfl

/-- The formula associated to any depth-`k` Hintikka code has quantifier rank at most `k`. -/
theorem quantifierRank_toFormula_le [Finite (Σ l, L.Relations l)] :
    ∀ {k n : ℕ} (c : L.HintikkaCode k n), c.toFormula.quantifierRank ≤ k
  | 0, n, c => by
    let A : Set (TauCeti.AtomicIdx L n) := c
    change (HintikkaCode.toFormula (L := L) (k := 0) A).quantifierRank ≤ 0
    rw [toFormula_zero, BoundedFormula.quantifierRank_inf, max_le_iff]
    exact ⟨BoundedFormula.quantifierRank_iInf_le fun τ ↦ by simp,
      BoundedFormula.quantifierRank_iInf_le fun τ ↦ by simp⟩
  | k + 1, n, c => by
    let p : L.HintikkaCode k n × Set (L.HintikkaCode k (n + 1)) := c
    change (HintikkaCode.toFormula (L := L) (k := k + 1) p).quantifierRank ≤ k + 1
    rw [toFormula_succ, BoundedFormula.quantifierRank_inf, BoundedFormula.quantifierRank_inf,
      max_le_iff, max_le_iff]
    refine ⟨⟨(quantifierRank_toFormula_le p.1).trans (Nat.le_succ k), ?_⟩, ?_⟩
    · refine BoundedFormula.quantifierRank_iInf_le fun d ↦ ?_
      rw [BoundedFormula.quantifierRank_ex]
      exact Nat.succ_le_succ (quantifierRank_toFormula_le d.val)
    · rw [BoundedFormula.quantifierRank_all]
      exact Nat.succ_le_succ
        (BoundedFormula.quantifierRank_iSup_le fun d ↦ quantifierRank_toFormula_le d.val)

/-- Over a finite relational language, an `n`-tuple `b` in any `L`-structure `N` (possibly empty)
realizes the code formula `c.toFormula` if and only if its depth-`k` Hintikka code equals `c`. -/
theorem realize_toFormula_iff_hintikkaCode_eq [L.IsRelational] [Finite (Σ l, L.Relations l)]
    {N : Type w'} [L.Structure N] :
    ∀ {k n : ℕ} (c : L.HintikkaCode k n) (b : Fin n → N),
      c.toFormula.Realize Empty.elim b ↔ L.hintikkaCode k b = c
  | 0, n, c, b => by
    let A : Set (TauCeti.AtomicIdx L n) := c
    change (HintikkaCode.toFormula (L := L) (k := 0) A).Realize Empty.elim b ↔
      ({τ | τ.Holds b} : Set (TauCeti.AtomicIdx L n)) = A
    simp only [toFormula_zero, BoundedFormula.realize_inf, BoundedFormula.realize_iInf,
      BoundedFormula.realize_not, TauCeti.AtomicIdx.realize_toFormula, Subtype.forall,
      Set.mem_compl_iff, Set.ext_iff]
    constructor
    · rintro ⟨hpos, hneg⟩ τ
      exact ⟨fun hτ ↦ by_contra fun hnot ↦ hneg τ hnot hτ, hpos τ⟩
    · intro h
      exact ⟨fun τ hτ ↦ (h τ).mpr hτ, fun τ hτ hholds ↦ hτ ((h τ).mp hholds)⟩
  | k + 1, n, c, b => by
    let p : L.HintikkaCode k n × Set (L.HintikkaCode k (n + 1)) := c
    change (HintikkaCode.toFormula (L := L) (k := k + 1) p).Realize Empty.elim b ↔
      ((L.hintikkaCode k b, Set.range fun y : N ↦ L.hintikkaCode k (Fin.snoc b y)) :
        L.HintikkaCode k n × Set (L.HintikkaCode k (n + 1))) = p
    rcases p with ⟨c₀, S⟩
    simp only [toFormula_succ, BoundedFormula.realize_inf, BoundedFormula.realize_iInf,
      BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_iSup,
      Subtype.forall, Subtype.exists, realize_toFormula_iff_hintikkaCode_eq (k := k),
      Prod.mk.injEq]
    rw [and_assoc]
    refine and_congr_right' ?_
    constructor
    · rintro ⟨hsub, hsup⟩
      refine Set.Subset.antisymm (fun d hd ↦ ?_) (fun d hd ↦ ?_)
      · rcases hd with ⟨y, rfl⟩
        obtain ⟨d', hd'S, hd'eq⟩ := hsup y
        dsimp only
        rwa [hd'eq]
      · exact hsub d hd
    · rintro rfl
      exact ⟨fun d hd ↦ hd, fun y ↦ ⟨L.hintikkaCode k (Fin.snoc b y), ⟨y, rfl⟩, rfl⟩⟩

end HintikkaCode

/-- The depth-`k` finitary Hintikka formula of an `n`-tuple `a` in a relational `L`-structure `M`
over a language with finitely many relation symbols across all arities. -/
noncomputable def hintikkaFormula (L : Language.{u, v}) [L.IsRelational]
    [Finite (Σ l, L.Relations l)] {M : Type w} [L.Structure M] (k : ℕ) {n : ℕ}
    (a : Fin n → M) : L.BoundedFormula Empty n :=
  (L.hintikkaCode k a).toFormula

/-- Definitional unfolding of `FirstOrder.Language.hintikkaFormula`. -/
theorem hintikkaFormula_def [L.IsRelational] [Finite (Σ l, L.Relations l)]
    {M : Type w} [L.Structure M] (k : ℕ) {n : ℕ} (a : Fin n → M) :
    L.hintikkaFormula k a = (L.hintikkaCode k a).toFormula := rfl

/-- Every depth-`k` Hintikka formula has quantifier rank at most `k`. -/
theorem quantifierRank_hintikkaFormula_le [L.IsRelational] [Finite (Σ l, L.Relations l)]
    {M : Type w} [L.Structure M] (k : ℕ) {n : ℕ} (a : Fin n → M) :
    (L.hintikkaFormula k a).quantifierRank ≤ k :=
  (L.hintikkaCode k a).quantifierRank_toFormula_le

/-- Every tuple realizes its own depth-`k` Hintikka formula. -/
@[simp] theorem realize_hintikkaFormula_self [L.IsRelational] [Finite (Σ l, L.Relations l)]
    {M : Type w} [L.Structure M] (k : ℕ) {n : ℕ} (a : Fin n → M) :
    (L.hintikkaFormula k a).Realize Empty.elim a :=
  ((L.hintikkaCode k a).realize_toFormula_iff_hintikkaCode_eq a).mpr rfl

/-- Over a finite relational language, `b` realizes the depth-`k` Hintikka formula of `a` if and
only if `a` and `b` are back-and-forth equivalent at depth `k`. -/
theorem realize_hintikkaFormula_iff_bfEquiv [L.IsRelational] [Finite (Σ l, L.Relations l)]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {k n : ℕ}
    {a : Fin n → M} {b : Fin n → N} :
    (L.hintikkaFormula k a).Realize Empty.elim b ↔
      TauCeti.BFEquiv (L := L) (k : Ordinal.{o}) n a b := by
  rw [hintikkaFormula_def, HintikkaCode.realize_toFormula_iff_hintikkaCode_eq, eq_comm,
    hintikkaCode_eq_iff_bfEquiv]

/-! ### The Ehrenfeucht–Fraïssé theorem and Hintikka disjunctive normal form -/

/-- **Ehrenfeucht–Fraïssé Theorem (Four-Way Equivalence)**: over a relational language with
finitely many relation symbols across all arities, depth-`k` back-and-forth equivalence, existence
of a winning `k`-round Duplicator strategy, agreement on finitary formulas of quantifier rank at
most `k`, and realization of the depth-`k` Hintikka formula are all equivalent (across arbitrary
universes and including empty structures). -/
theorem ehrenfeucht_fraisse_tfae [L.IsRelational] [Finite (Σ l, L.Relations l)]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (k : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    List.TFAE [
      TauCeti.BFEquiv (L := L) (k : Ordinal.{o}) n a b,
      Nonempty (TauCeti.EFStrategy L k a b),
      L.BoundedRankEquiv k a b,
      (L.hintikkaFormula k a).Realize Empty.elim b] := by
  tfae_have 1 ↔ 2 := (TauCeti.EFStrategy.nonempty_iff_bfEquiv (L := L) (k := k)
    (a := a) (b := b)).symm
  tfae_have 1 → 3 := TauCeti.BFEquiv.boundedRankEquiv
  tfae_have 3 → 4 := fun h ↦
    (h (L.hintikkaFormula k a) (L.quantifierRank_hintikkaFormula_le k a)).mp
      (L.realize_hintikkaFormula_self k a)
  tfae_have 4 → 1 := realize_hintikkaFormula_iff_bfEquiv.mp
  tfae_finish

/-- Over a finite relational language, depth-`k` back-and-forth equivalence coincides with rank-`k`
first-order equivalence. -/
theorem bfEquiv_natCast_iff_boundedRankEquiv [L.IsRelational] [Finite (Σ l, L.Relations l)]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    TauCeti.BFEquiv (L := L) (k : Ordinal.{o}) n a b ↔ L.BoundedRankEquiv k a b :=
  (ehrenfeucht_fraisse_tfae k a b).out 1 3

/-- Over a finite relational language, Duplicator has a winning `k`-round Ehrenfeucht–Fraïssé
strategy from `(a, b)` if and only if `(a, b)` are rank-`k` equivalent. -/
theorem nonempty_efStrategy_iff_boundedRankEquiv [L.IsRelational] [Finite (Σ l, L.Relations l)]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    Nonempty (TauCeti.EFStrategy L k a b) ↔ L.BoundedRankEquiv k a b :=
  (ehrenfeucht_fraisse_tfae.{u, v, w, w', 0} k a b).out 2 3

private theorem realize_of_hintikkaFormula_realize [L.IsRelational]
    [Finite (Σ l, L.Relations l)] {P : Type w} {Q : Type w'} [L.Structure P] [L.Structure Q]
    {k n : ℕ} {φ : L.BoundedFormula Empty n} (hφ : φ.quantifierRank ≤ k)
    {p : Fin n → P} {q : Fin n → Q} (hq : φ.Realize Empty.elim q)
    (hp : (L.hintikkaCode k q).toFormula.Realize Empty.elim p) :
    φ.Realize Empty.elim p := by
  have hcode : L.hintikkaCode k p = L.hintikkaCode k q :=
    ((L.hintikkaCode k q).realize_toFormula_iff_hintikkaCode_eq p).mp hp
  have hbf : TauCeti.BFEquiv (L := L) (k : Ordinal.{0}) n p q :=
    hintikkaCode_eq_iff_bfEquiv.mp hcode
  exact (hbf.boundedRankEquiv φ hφ).mpr hq

/-- Fixed-universe Hintikka disjunctive normal form: over a finite relational language, every
bounded formula `φ` of quantifier rank at most `k` is equivalent across all `L`-structures in
universe `w` to a finite disjunction of depth-`k` Hintikka code formulas. -/
theorem exists_hintikkaCode_set_realize_iff_of_univ [L.IsRelational]
    [Finite (Σ l, L.Relations l)] {k n : ℕ} {φ : L.BoundedFormula Empty n}
    (hφ : φ.quantifierRank ≤ k) :
    ∃ C : Set (L.HintikkaCode k n), C.Finite ∧
      ∀ (P : Type w) [L.Structure P] (p : Fin n → P),
        φ.Realize Empty.elim p ↔
          (BoundedFormula.iSup (L := L) fun c : C ↦ c.val.toFormula).Realize Empty.elim p := by
  let C : Set (L.HintikkaCode k n) :=
    {c | ∃ (Q : Type w) (instQ : L.Structure Q) (q : Fin n → Q),
      @hintikkaCode L _ Q instQ k n q = c ∧
        @BoundedFormula.Realize L Q instQ Empty n φ Empty.elim q}
  refine ⟨C, Set.toFinite C, fun P instP p ↦ ?_⟩
  rw [BoundedFormula.realize_iSup]
  constructor
  · intro hp
    exact ⟨⟨L.hintikkaCode k p, P, instP, p, rfl, hp⟩,
      ((L.hintikkaCode k p).realize_toFormula_iff_hintikkaCode_eq p).mpr rfl⟩
  · rintro ⟨⟨c, Q, instQ, q, rfl, hq⟩, hp⟩
    dsimp only at hp
    exact @realize_of_hintikkaFormula_realize L _ _ P Q instP instQ k n φ hφ p q hq hp

private theorem hintikkaCode_eq_of_model_exs [L.IsRelational] [Finite (Σ l, L.Relations l)]
    {Q : Type*} [L.Structure Q] {k n : ℕ} {c : L.HintikkaCode k n}
    (hTQ : Theoryω.Model {(c.toFormula.exs).toOmega} Q) :
    ∃ q : Fin n → Q, L.hintikkaCode k q = c := by
  have hQψ : Q ⊨ c.toFormula.exs := by
    rw [← Sentence.realize_toInf (ι := ℕ), ← Theoryω.model_singleton_iff]
    exact hTQ
  rw [Sentence.Realize, BoundedFormula.realize_exs] at hQψ
  obtain ⟨q, hq⟩ := hQψ
  have hq' : c.toFormula.Realize Empty.elim q := by
    simpa only [Subsingleton.elim (default : Empty → Q) Empty.elim] using hq
  exact ⟨q, (c.realize_toFormula_iff_hintikkaCode_eq q).mp hq'⟩

private theorem hintikkaCode_inducedStructure_eq [L.IsRelational]
    {P : Type w} {Q : Type w'} [L.Structure P] (e : P ≃ Q) (k : ℕ) {n : ℕ} (p : Fin n → P) :
    @hintikkaCode L _ Q (Equiv.inducedStructure (L := L) e) k n (e ∘ p) =
      L.hintikkaCode k p := by
  let eL : @Language.Equiv L P Q _ (Equiv.inducedStructure (L := L) e) :=
    Equiv.inducedStructureEquiv (L := L) e
  have heq : (eL : P → Q) = e := Equiv.toFun_inducedStructureEquiv (L := L) e
  have hbf : @TauCeti.BFEquiv L _ P Q _ (Equiv.inducedStructure (L := L) e) (k : Ordinal.{0}) n p
      (e ∘ p) := by
    rw [← heq]
    exact @Equiv.bfEquiv L _ P Q _ (Equiv.inducedStructure (L := L) e) eL (k : Ordinal.{0}) n p
  exact ((@hintikkaCode_eq_iff_bfEquiv L _ P Q _ (Equiv.inducedStructure (L := L) e) k n p
    (e ∘ p)).mpr hbf).symm

/-- Every depth-`k` Hintikka code realized in an `L`-structure in an arbitrary universe `w` is
already realized in a countable `L`-structure in `Type 0`. -/
private theorem exists_type_zero_hintikkaCode_eq [L.IsRelational]
    [Finite (Σ l, L.Relations l)] {P : Type w} [L.Structure P] (k : ℕ) {n : ℕ}
    (p : Fin n → P) :
    ∃ (Q : Type) (instQ : L.Structure Q) (q : Fin n → Q),
      @hintikkaCode L _ Q instQ k n q = L.hintikkaCode k p := by
  by_cases hP : Nonempty P
  · have hPψ : P ⊨ (L.hintikkaCode k p).toFormula.exs := by
      rw [Sentence.Realize, BoundedFormula.realize_exs]
      exact ⟨p, by
        simpa only [Subsingleton.elim (default : Empty → P) Empty.elim] using
          ((L.hintikkaCode k p).realize_toFormula_iff_hintikkaCode_eq p).mpr rfl⟩
    have hTP : Theoryω.Model {((L.hintikkaCode k p).toFormula.exs).toOmega} P := by
      rw [Theoryω.model_singleton_iff, Sentence.realize_toInf]
      exact hPψ
    obtain ⟨Q, instQ, _, _, hTQ⟩ :=
      Theoryω.Model.exists_countable_model.{u, v, w, 0} (Set.countable_singleton _) hTP
    obtain ⟨q, hq⟩ := @hintikkaCode_eq_of_model_exs L _ _ Q instQ k n (L.hintikkaCode k p) hTQ
    exact ⟨Q, instQ, q, hq⟩
  · have hEmpty : IsEmpty P := not_nonempty_iff.mp hP
    let e : P ≃ Empty := Equiv.equivOfIsEmpty P Empty
    exact ⟨Empty, Equiv.inducedStructure (L := L) e, e ∘ p,
      hintikkaCode_inducedStructure_eq (L := L) e k p⟩

/-- The canonical universe-independent set of depth-`k` Hintikka codes realized together with `φ`
in `Type 0` structures. -/
def BoundedFormula.realizedHintikkaCodes [L.IsRelational] {n : ℕ}
    (φ : L.BoundedFormula Empty n) (k : ℕ) : Set (L.HintikkaCode k n) :=
  {c | ∃ (Q : Type) (instQ : L.Structure Q) (q : Fin n → Q),
    @hintikkaCode L _ Q instQ k n q = c ∧
      @BoundedFormula.Realize L Q instQ Empty n φ Empty.elim q}

/-- Definitional unfolding of `BoundedFormula.realizedHintikkaCodes`. -/
theorem BoundedFormula.realizedHintikkaCodes_def [L.IsRelational] {n : ℕ}
    (φ : L.BoundedFormula Empty n) (k : ℕ) :
    φ.realizedHintikkaCodes k =
      {c | ∃ (Q : Type) (instQ : L.Structure Q) (q : Fin n → Q),
        @hintikkaCode L _ Q instQ k n q = c ∧
          @BoundedFormula.Realize L Q instQ Empty n φ Empty.elim q} := rfl

/-- Membership characterization of `BoundedFormula.realizedHintikkaCodes`. -/
@[simp, grind =] theorem BoundedFormula.mem_realizedHintikkaCodes_iff [L.IsRelational] {n : ℕ}
    {φ : L.BoundedFormula Empty n} {k : ℕ} {c : L.HintikkaCode k n} :
    c ∈ φ.realizedHintikkaCodes k ↔
      ∃ (Q : Type) (instQ : L.Structure Q) (q : Fin n → Q),
        @hintikkaCode L _ Q instQ k n q = c ∧
          @BoundedFormula.Realize L Q instQ Empty n φ Empty.elim q := Iff.rfl

/-- Universe-independent Hintikka disjunctive normal form via `realizedHintikkaCodes`: over a
finite relational language, every bounded formula `φ` of quantifier rank at most `k` is equivalent
in every `L`-structure across every universe `w` to the disjunction of code formulas over the
`w`-independent finite set `φ.realizedHintikkaCodes k`. -/
theorem BoundedFormula.realize_iff_realize_iSup_realizedHintikkaCodes [L.IsRelational]
    [Finite (Σ l, L.Relations l)] {k n : ℕ} {φ : L.BoundedFormula Empty n}
    (hφ : φ.quantifierRank ≤ k) {P : Type w} [L.Structure P] (p : Fin n → P) :
    φ.Realize Empty.elim p ↔
      (BoundedFormula.iSup (L := L) fun c : φ.realizedHintikkaCodes k ↦ c.val.toFormula).Realize
        Empty.elim p := by
  rw [BoundedFormula.realize_iSup]
  constructor
  · intro hp
    obtain ⟨Q, instQ, q, hqp⟩ := exists_type_zero_hintikkaCode_eq (L := L) k p
    have hq : @BoundedFormula.Realize L Q instQ Empty n φ Empty.elim q :=
      @realize_of_hintikkaFormula_realize L _ _ Q P instQ _ k n φ hφ q p hp
        ((@HintikkaCode.realize_toFormula_iff_hintikkaCode_eq L _ _ Q instQ k n
          (L.hintikkaCode k p) q).mpr hqp)
    exact ⟨⟨L.hintikkaCode k p, Q, instQ, q, hqp, hq⟩,
      ((L.hintikkaCode k p).realize_toFormula_iff_hintikkaCode_eq p).mpr rfl⟩
  · rintro ⟨⟨c, Q, instQ, q, rfl, hq⟩, hp⟩
    dsimp only at hp
    exact @realize_of_hintikkaFormula_realize L _ _ P Q _ instQ k n φ hφ p q hq hp

/-- Universe-independent Hintikka disjunctive normal form: the single `w`-independent finite code
set `φ.realizedHintikkaCodes k` witnesses the normal form simultaneously across every universe
`w`. -/
theorem exists_hintikkaCode_set_realize_iff [L.IsRelational]
    [Finite (Σ l, L.Relations l)] {k n : ℕ} {φ : L.BoundedFormula Empty n}
    (hφ : φ.quantifierRank ≤ k) :
    ∃ C : Set (L.HintikkaCode k n), C.Finite ∧ C = φ.realizedHintikkaCodes k ∧
      ∀ (P : Type w) [L.Structure P] (p : Fin n → P),
        φ.Realize Empty.elim p ↔
          (BoundedFormula.iSup (L := L) fun c : C ↦ c.val.toFormula).Realize Empty.elim p :=
  ⟨φ.realizedHintikkaCodes k, Set.toFinite _, rfl,
    fun _ _ p ↦ φ.realize_iff_realize_iSup_realizedHintikkaCodes hφ p⟩

/-- Semantic equivalence setoid on bounded `L`-formulas in `n` bound variables of quantifier rank
at most `k`, testing agreement across all `L`-structures in `Type 0` (including empty structures;
equivalent to agreement across all universes over finite relational languages by
`semanticSetoid_iff_forall_univ`). -/
def BoundedFormula.semanticSetoid (L : Language.{u, v}) (k n : ℕ) :
    Setoid {φ : L.BoundedFormula Empty n // φ.quantifierRank ≤ k} where
  r φ ψ := ∀ (M : Type) [L.Structure M] (a : Fin n → M),
    φ.val.Realize Empty.elim a ↔ ψ.val.Realize Empty.elim a
  iseqv :=
    ⟨fun _ _ _ _ ↦ Iff.rfl,
      fun h M _ a ↦ (h M a).symm,
      fun h₁ h₂ M _ a ↦ (h₁ M a).trans (h₂ M a)⟩

/-- Unfolding characterization of the relation of `BoundedFormula.semanticSetoid`. -/
@[simp, grind =] theorem BoundedFormula.semanticSetoid_apply {k n : ℕ}
    {φ ψ : {φ : L.BoundedFormula Empty n // φ.quantifierRank ≤ k}} :
    BoundedFormula.semanticSetoid L k n φ ψ ↔
      ∀ (M : Type) [L.Structure M] (a : Fin n → M),
        φ.val.Realize Empty.elim a ↔ ψ.val.Realize Empty.elim a := Iff.rfl

private theorem realize_ulift_transfer {Q : Type} [L.Structure Q] {n : ℕ}
    (φ ψ : L.BoundedFormula Empty n) (q : Fin n → Q)
    (h : ∀ (M : Type w) [L.Structure M] (a : Fin n → M),
      φ.Realize Empty.elim a ↔ ψ.Realize Empty.elim a) :
    φ.Realize Empty.elim q ↔ ψ.Realize Empty.elim q := by
  let e : Q ≃ ULift.{w} Q := Equiv.ulift.symm
  let eL : @Language.Equiv L Q (ULift.{w} Q) _ e.inducedStructure := e.inducedStructureEquiv
  have hφ : @BoundedFormula.Realize L (ULift.{w} Q) e.inducedStructure Empty n φ Empty.elim
      (eL ∘ q) ↔ φ.Realize Empty.elim q := by
    simpa only [Subsingleton.elim (eL ∘ (Empty.elim : Empty → Q)) Empty.elim] using
      @StrongHomClass.realize_boundedFormula L Q (ULift.{w} Q) _ e.inducedStructure Empty n _
        _ _ eL φ Empty.elim q
  have hψ : @BoundedFormula.Realize L (ULift.{w} Q) e.inducedStructure Empty n ψ Empty.elim
      (eL ∘ q) ↔ ψ.Realize Empty.elim q := by
    simpa only [Subsingleton.elim (eL ∘ (Empty.elim : Empty → Q)) Empty.elim] using
      @StrongHomClass.realize_boundedFormula L Q (ULift.{w} Q) _ e.inducedStructure Empty n _
        _ _ eL ψ Empty.elim q
  exact hφ.symm.trans ((@h (ULift.{w} Q) e.inducedStructure (eL ∘ q)).trans hψ)

/-- Over a finite relational language, semantic equivalence of rank-`≤ k` formulas in `Type 0` is
equivalent to semantic equivalence across every universe `w`. -/
theorem BoundedFormula.semanticSetoid_iff_forall_univ [L.IsRelational]
    [Finite (Σ l, L.Relations l)] {k n : ℕ}
    {φ ψ : {φ : L.BoundedFormula Empty n // φ.quantifierRank ≤ k}} :
    BoundedFormula.semanticSetoid L k n φ ψ ↔
      ∀ (M : Type w) [L.Structure M] (a : Fin n → M),
        φ.val.Realize Empty.elim a ↔ ψ.val.Realize Empty.elim a := by
  constructor
  · intro h M _ a
    have hcodes : φ.val.realizedHintikkaCodes k = ψ.val.realizedHintikkaCodes k := by
      ext c
      simp only [mem_realizedHintikkaCodes_iff]
      exact exists_congr fun Q ↦ exists_congr fun instQ ↦ exists_congr fun q ↦
        and_congr_right fun _ ↦ @h Q instQ q
    rw [φ.val.realize_iff_realize_iSup_realizedHintikkaCodes φ.property a,
      ψ.val.realize_iff_realize_iSup_realizedHintikkaCodes ψ.property a, hcodes]
  · intro h Q instQ q
    exact @realize_ulift_transfer L Q instQ n φ.val ψ.val q h

namespace BoundedFormula

/-- Over a finite relational language, the quotient of bounded `L`-formulas in `n` variables of
quantifier rank at most `k` modulo unrestricted semantic equivalence is finite. -/
instance instFiniteQuotientSemanticSetoid [L.IsRelational]
    [Finite (Σ l, L.Relations l)] (k n : ℕ) :
    Finite (Quotient (BoundedFormula.semanticSetoid L k n)) := by
  refine Finite.of_injective
    (Quotient.lift
      (fun φ : {φ : L.BoundedFormula Empty n // φ.quantifierRank ≤ k} ↦
        φ.val.realizedHintikkaCodes k)
      fun φ ψ h ↦ by
        ext c
        simp only [BoundedFormula.mem_realizedHintikkaCodes_iff]
        exact exists_congr fun Q ↦ exists_congr fun instQ ↦ exists_congr fun q ↦
          and_congr_right fun _ ↦ @h Q instQ q) ?_
  rintro ⟨φ⟩ ⟨ψ⟩ h
  change φ.val.realizedHintikkaCodes k = ψ.val.realizedHintikkaCodes k at h
  refine Quotient.sound fun M _ a ↦ ?_
  rw [φ.val.realize_iff_realize_iSup_realizedHintikkaCodes φ.property a,
    ψ.val.realize_iff_realize_iSup_realizedHintikkaCodes ψ.property a, h]

/-- Over a finite relational language, the quotient of bounded `L`-formulas in `n` variables of
quantifier rank at most `k` modulo logical equivalence `Theory.iffSetoid T` over any theory `T` is
finite. -/
instance instFiniteQuotientComapIffSetoid [L.IsRelational]
    [Finite (Σ l, L.Relations l)] (T : L.Theory) (k n : ℕ) :
    Finite (Quotient ((Theory.iffSetoid T).comap
      (Subtype.val : {φ : L.BoundedFormula Empty n // φ.quantifierRank ≤ k} →
        L.BoundedFormula Empty n))) := by
  refine Finite.of_surjective
    (Quotient.map' (s₁ := BoundedFormula.semanticSetoid L k n)
      (s₂ := (Theory.iffSetoid T).comap Subtype.val) id fun φ ψ h M v xs ↦ ?_)
    fun q ↦ Quotient.inductionOn q fun φ ↦ ⟨⟦φ⟧, rfl⟩
  rw [BoundedFormula.realize_iff, Subsingleton.elim v Empty.elim]
  exact (BoundedFormula.semanticSetoid_iff_forall_univ.mp h) M xs

end BoundedFormula

/-- Over a finite relational language, first-order elementary equivalence `M ≅[L] N` is equivalent
to level-`ω` back-and-forth equivalence of the empty tuples. -/
theorem elementarilyEquivalent_iff_bfEquiv_omega0 [L.IsRelational]
    [Finite (Σ l, L.Relations l)] {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    (M ≅[L] N) ↔
      TauCeti.BFEquiv (L := L) (Ordinal.omega0 : Ordinal.{o}) 0
        (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) := by
  rw [← forall_boundedRankEquiv_elim0_iff_elementarilyEquivalent,
    TauCeti.BFEquiv.limit Ordinal.isSuccLimit_omega0]
  constructor
  · intro h α hα
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hα
    exact bfEquiv_natCast_iff_boundedRankEquiv.mpr (h k)
  · intro h k
    exact bfEquiv_natCast_iff_boundedRankEquiv.mp (h k (Ordinal.natCast_lt_omega0 k))

/-- Over a finite relational language, first-order elementary equivalence `M ≅[L] N` is equivalent
to the existence of a winning `k`-round Duplicator strategy for every finite length `k : ℕ`. -/
theorem elementarilyEquivalent_iff_nonempty_efStrategy_family [L.IsRelational]
    [Finite (Σ l, L.Relations l)] {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    (M ≅[L] N) ↔
      Nonempty (∀ k : ℕ,
        TauCeti.EFStrategy L k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)) := by
  rw [elementarilyEquivalent_iff_bfEquiv_omega0.{u, v, w, w', 0},
    TauCeti.EFStrategy.nonempty_family_iff_bfEquiv_omega0]

end Hintikka

/-! ### Pure-set non-vacuity and separation witnesses for `BoundedRankEquiv` -/

section PureSetWitnesses

universe w w'

/-- In `Language.empty`, the empty tuples of two pure sets are rank-`k` equivalent if and only if
the `ℕ∞`-cardinalities of the two carriers agree after truncation at `k`. -/
theorem boundedRankEquiv_empty_elim0_iff {M : Type w} {N : Type w'}
    [Language.empty.Structure M] [Language.empty.Structure N] (k : ℕ) :
    Language.empty.BoundedRankEquiv k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) ↔
      min (ENat.card M) k = min (ENat.card N) k := by
  rw [← bfEquiv_natCast_iff_boundedRankEquiv.{0, 0, w, w', 0},
    TauCeti.bfEquiv_empty_elim0_natCast_iff]

private theorem natCast_enat_min (a b : ℕ) :
    min (a : ℕ∞) (b : ℕ∞) = ((min a b : ℕ) : ℕ∞) :=
  (Monotone.map_min fun _ _ h ↦ Nat.cast_le.mpr h).symm

/-- Positive `[Nontrivial]` witness for `BoundedRankEquiv`: in `Language.empty`, the empty tuples
of the nontrivial finite sets `Fin 2` and `Fin 3` satisfy `BoundedRankEquiv 2`. -/
theorem boundedRankEquiv_two_fin_two_fin_three :
    @BoundedRankEquiv Language.empty (Fin 2) (Fin 3)
      Language.emptyStructure Language.emptyStructure 2 0 Fin.elim0 Fin.elim0 := by
  rw [@boundedRankEquiv_empty_elim0_iff (Fin 2) (Fin 3)
    Language.emptyStructure Language.emptyStructure 2]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rw [natCast_enat_min, natCast_enat_min]
  rfl

/-- Negative `[Nontrivial]` witness for `BoundedRankEquiv`: in `Language.empty`, the empty tuples
of the nontrivial finite sets `Fin 2` and `Fin 3` fail `BoundedRankEquiv 3`. -/
theorem not_boundedRankEquiv_three_fin_two_fin_three :
    ¬ @BoundedRankEquiv Language.empty (Fin 2) (Fin 3)
      Language.emptyStructure Language.emptyStructure 3 0 Fin.elim0 Fin.elim0 := by
  rw [@boundedRankEquiv_empty_elim0_iff (Fin 2) (Fin 3)
    Language.emptyStructure Language.emptyStructure 3]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rw [natCast_enat_min, natCast_enat_min, Nat.cast_inj]
  decide

/-- Unconditional `[Nontrivial]` witness pair exhibiting two nontrivial `Language.empty`-structures
whose empty tuples satisfy `BoundedRankEquiv 2` and fail `BoundedRankEquiv 3`. -/
theorem exists_nontrivial_boundedRankEquiv_two_and_not_three :
    ∃ (M N : Type) (_ : Nontrivial M) (_ : Nontrivial N)
      (instM : Language.empty.Structure M) (instN : Language.empty.Structure N),
      @BoundedRankEquiv Language.empty M N instM instN 2 0 Fin.elim0 Fin.elim0 ∧
        ¬ @BoundedRankEquiv Language.empty M N instM instN 3 0 Fin.elim0 Fin.elim0 :=
  ⟨Fin 2, Fin 3, inferInstance, inferInstance, Language.emptyStructure, Language.emptyStructure,
    boundedRankEquiv_two_fin_two_fin_three, not_boundedRankEquiv_three_fin_two_fin_three⟩

end PureSetWitnesses

/-! ### Sharpness of finite relational vocabulary -/

section InfiniteRelationalCounterexample

universe u' w₁ w₂ o

/-- Binary sequences `ℕ → Bool` in which only finitely many indices evaluate to `true`, used as the
base carrier in the infinite unary-predicate counterexample to the Ehrenfeucht–Fraïssé converse. -/
def FinSuppBits : Type := {s : ℕ → Bool // {i : ℕ | s i = true}.Finite}

namespace FinSuppBits

/-- Evaluate a finitely supported bit sequence at index `i : ℕ`. -/
def eval (s : FinSuppBits) (i : ℕ) : Bool := s.val i

/-- Only finitely many coordinates of `s : FinSuppBits` equal `true`. -/
theorem finite_true (s : FinSuppBits) : {i : ℕ | s.eval i = true}.Finite := s.property

/-- Extensionality for `FinSuppBits`: two sequences are equal if they agree at every index. -/
@[ext] theorem ext {s₁ s₂ : FinSuppBits} (h : ∀ i : ℕ, s₁.eval i = s₂.eval i) : s₁ = s₂ :=
  Subtype.ext (funext h)

/-- Construct a `FinSuppBits` element from a sequence and a finiteness proof. -/
def mkOfFinite (f : ℕ → Bool) (hf : {i : ℕ | f i = true}.Finite) : FinSuppBits := ⟨f, hf⟩

/-- Evaluating `mkOfFinite f hf` at index `i` returns `f i`. -/
@[simp, grind =] theorem eval_mkOfFinite (f : ℕ → Bool) (hf : {i : ℕ | f i = true}.Finite) (i : ℕ) :
    (mkOfFinite f hf).eval i = f i := rfl

/-- The finite set of indices where `s` evaluates to `true`. -/
noncomputable def support (s : FinSuppBits) : Finset ℕ :=
  s.finite_true.toFinset

/-- Membership in `s.support` is equivalent to `s.eval i = true`. -/
@[simp, grind =] theorem mem_support_iff (s : FinSuppBits) (i : ℕ) :
    i ∈ s.support ↔ s.eval i = true :=
  s.finite_true.mem_toFinset

/-- `FinSuppBits` is countable via its injective support map into `Finset ℕ`. -/
instance instCountable : Countable FinSuppBits := by
  refine Function.Injective.countable (f := support) fun s₁ s₂ h ↦ ext fun i ↦ ?_
  have hi := Finset.ext_iff.mp h i
  rw [mem_support_iff, mem_support_iff] at hi
  exact Bool.eq_iff_iff.mpr hi

/-- Indicator bit sequence supported at a single natural number `k : ℕ`. -/
def single (k : ℕ) : FinSuppBits :=
  mkOfFinite (fun i ↦ decide (i = k))
    ((Set.finite_singleton k).subset fun i hi ↦
      show i ∈ ({k} : Set ℕ) from Set.mem_singleton_iff.mpr (of_decide_eq_true hi))

/-- Evaluating `single k` at index `i` returns `decide (i = k)`. -/
@[simp, grind =] theorem eval_single (k i : ℕ) : (single k).eval i = decide (i = k) :=
  rfl

/-- `FinSuppBits` is infinite, witnessed by the single-bit sequences `single : ℕ → FinSuppBits`. -/
instance instInfinite : Infinite FinSuppBits := by
  refine Infinite.of_injective single fun k₁ k₂ h ↦ ?_
  have hk : (single k₁).eval k₁ = (single k₂).eval k₁ := congrArg (fun s ↦ s.eval k₁) h
  simpa using hk

/-- Canonical `TauCeti.natPredicateLanguage`-structure on `FinSuppBits`: `pred i` holds of `s` iff
`s.eval i = true`. -/
instance instStructureNatPredicateLanguage :
    TauCeti.natPredicateLanguage.Structure FinSuppBits where
  funMap f := isEmptyElim f
  RelMap | .pred i, xs => (xs 0).eval i = true

/-- In `FinSuppBits`, `pred i` holds of `xs` if and only if `(xs 0).eval i = true`. -/
@[simp, grind =] theorem relMap_pred (i : ℕ) (xs : Fin 1 → FinSuppBits) :
    Structure.RelMap (L := TauCeti.natPredicateLanguage) (TauCeti.NatPredicateRel.pred i) xs ↔
      (xs 0).eval i = true := Iff.rfl

end FinSuppBits

/-- The extension `FinSuppBits ⊕ Unit` adjoining a single point `allTrue` at which every unary
predicate `pred i` holds. -/
def FinSuppBitsWithAllTrue : Type := FinSuppBits ⊕ Unit

namespace FinSuppBitsWithAllTrue

/-- Embed a finitely supported bit sequence into `FinSuppBitsWithAllTrue`. -/
def ofFinSuppBits (s : FinSuppBits) : FinSuppBitsWithAllTrue := Sum.inl s

/-- The adjoined element of `FinSuppBitsWithAllTrue` satisfying `pred i` for every `i : ℕ`. -/
def allTrue : FinSuppBitsWithAllTrue := Sum.inr ()

/-- `FinSuppBitsWithAllTrue` is countable. -/
instance instCountable : Countable FinSuppBitsWithAllTrue :=
  inferInstanceAs (Countable (FinSuppBits ⊕ Unit))

/-- `FinSuppBitsWithAllTrue` is infinite. -/
instance instInfinite : Infinite FinSuppBitsWithAllTrue :=
  inferInstanceAs (Infinite (FinSuppBits ⊕ Unit))

/-- Canonical `TauCeti.natPredicateLanguage`-structure on `FinSuppBitsWithAllTrue`: `pred i`
evaluates `s.eval i = true` on `ofFinSuppBits s` and `True` on `allTrue`. -/
instance instStructureNatPredicateLanguage :
    TauCeti.natPredicateLanguage.Structure FinSuppBitsWithAllTrue where
  funMap f := isEmptyElim f
  RelMap
    | .pred i, xs =>
      match xs 0 with
      | Sum.inl s => s.eval i = true
      | Sum.inr () => True

/-- On `ofFinSuppBits s`, `pred i` holds if and only if `s.eval i = true`. -/
theorem relMap_pred_ofFinSuppBits (i : ℕ) (s : FinSuppBits) :
    Structure.RelMap (L := TauCeti.natPredicateLanguage) (TauCeti.NatPredicateRel.pred i)
      (fun _ : Fin 1 ↦ ofFinSuppBits s) ↔ s.eval i = true := Iff.rfl

/-- On `allTrue`, `pred i` holds for every `i : ℕ`. -/
theorem relMap_pred_allTrue (i : ℕ) :
    Structure.RelMap (L := TauCeti.natPredicateLanguage) (TauCeti.NatPredicateRel.pred i)
      (fun _ : Fin 1 ↦ allTrue) ↔ True := Iff.rfl

end FinSuppBitsWithAllTrue

/-- Syntactic upper bound on the unary predicate indices occurring in a bounded formula of
`TauCeti.natPredicateLanguage`. -/
private def natPredBound {α : Type u'} :
    ∀ {n : ℕ}, TauCeti.natPredicateLanguage.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel (.pred i) _ => i + 1
  | _, .imp φ ψ => max (natPredBound φ) (natPredBound ψ)
  | _, .all φ => natPredBound φ

/-- A bijection between `TauCeti.natPredicateLanguage`-structures preserving `pred i` for all
`i < N₀` preserves realization of every bounded formula with `natPredBound φ ≤ N₀`. -/
private theorem realize_iff_of_natPredBound_le {M : Type w₁} {N : Type w₂}
    [TauCeti.natPredicateLanguage.Structure M] [TauCeti.natPredicateLanguage.Structure N]
    {α : Type u'} (N₀ : ℕ) (e : M ≃ N)
    (he : ∀ i < N₀, ∀ xs : Fin 1 → M,
      Structure.RelMap (L := TauCeti.natPredicateLanguage) (TauCeti.NatPredicateRel.pred i) xs ↔
        Structure.RelMap (L := TauCeti.natPredicateLanguage)
          (TauCeti.NatPredicateRel.pred i) (e ∘ xs)) :
    ∀ {n : ℕ} (φ : TauCeti.natPredicateLanguage.BoundedFormula α n),
      natPredBound φ ≤ N₀ → ∀ (v : α → M) (xs : Fin n → M),
      φ.Realize v xs ↔ φ.Realize (e ∘ v) (e ∘ xs)
  | _, .falsum, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, _, v, xs => by
    obtain ⟨u₁, rfl⟩ := Term.exists_eq_var_of_isRelational t₁
    obtain ⟨u₂, rfl⟩ := Term.exists_eq_var_of_isRelational t₂
    rcases u₁ with a₁ | i₁ <;> rcases u₂ with a₂ | i₂ <;>
      simp [BoundedFormula.Realize, e.injective.eq_iff]
  | _, .rel (.pred i) ts, hφ, v, xs => by
    have hi : i < N₀ := Nat.lt_of_succ_le hφ
    have hcomp :
        (fun j : Fin 1 ↦ (ts j).realize (Sum.elim (e ∘ v) (e ∘ xs))) =
          e ∘ fun j : Fin 1 ↦ (ts j).realize (Sum.elim v xs) := by
      funext j
      obtain ⟨u, hu⟩ := Term.exists_eq_var_of_isRelational (ts j)
      simp only [Function.comp_apply, hu]
      rcases u with a | k <;> rfl
    simp only [BoundedFormula.Realize, hcomp]
    exact he i hi _
  | _, .imp φ ψ, hφ, v, xs => by
    rw [natPredBound, max_le_iff] at hφ
    simp only [BoundedFormula.realize_imp,
      realize_iff_of_natPredBound_le N₀ e he φ hφ.1 v xs,
      realize_iff_of_natPredBound_le N₀ e he ψ hφ.2 v xs]
  | _, .all φ, hφ, v, xs => by
    simp only [BoundedFormula.realize_all]
    refine e.forall_congr fun x ↦ ?_
    simpa only [Fin.comp_snoc] using
      realize_iff_of_natPredBound_le N₀ e he φ hφ v (Fin.snoc xs x)

/-- Injective chain in `FinSuppBits` whose elements all evaluate to `true` on every `i < N₀`,
used to absorb `FinSuppBitsWithAllTrue.allTrue` by Hilbert's Hotel on the all-`true` `[0, N₀)`
fiber. -/
private def prefixTrueChain (N₀ : ℕ) : ℕ → FinSuppBits
  | 0 =>
    FinSuppBits.mkOfFinite (fun i ↦ decide (i < N₀))
      ((Finset.range N₀).finite_toSet.subset fun i hi ↦
        show i ∈ (↑(Finset.range N₀) : Set ℕ) from
          Finset.mem_coe.mpr (Finset.mem_range.mpr (of_decide_eq_true hi)))
  | m + 1 =>
    FinSuppBits.mkOfFinite (fun i ↦ decide (i < N₀ ∨ i = N₀ + m))
      (((Finset.range N₀).finite_toSet.union (Set.finite_singleton (N₀ + m))).subset fun i hi ↦
        show i ∈ (↑(Finset.range N₀) : Set ℕ) ∪ {N₀ + m} by
          rcases of_decide_eq_true hi with hlt | heq
          · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt))
          · exact Or.inr (Set.mem_singleton_iff.mpr heq))

private theorem prefixTrueChain_eval_of_lt (N₀ m : ℕ) {i : ℕ} (hi : i < N₀) :
    (prefixTrueChain N₀ m).eval i = true := by
  cases m with
  | zero => simp [prefixTrueChain, hi]
  | succ m => simp [prefixTrueChain, hi]

private theorem prefixTrueChain_injective (N₀ : ℕ) :
    Function.Injective (prefixTrueChain N₀) := by
  intro m₁ m₂ h
  cases m₁ with
  | zero =>
    cases m₂ with
    | zero => rfl
    | succ m₂ =>
      have hk := congrArg (fun s ↦ s.eval (N₀ + m₂)) h
      simp [prefixTrueChain] at hk
  | succ m₁ =>
    cases m₂ with
    | zero =>
      have hk := congrArg (fun s ↦ s.eval (N₀ + m₁)) h
      simp [prefixTrueChain] at hk
    | succ m₂ =>
      have hk := congrArg (fun s ↦ s.eval (N₀ + m₁)) h
      simp only [prefixTrueChain, FinSuppBits.eval_mkOfFinite] at hk
      have htrue : decide (N₀ + m₁ < N₀ ∨ N₀ + m₁ = N₀ + m₂) = true := by
        simpa using hk.symm
      rcases of_decide_eq_true htrue with hlt | heq
      · omega
      · omega

/-- Hilbert's Hotel bijection `FinSuppBits ≃ FinSuppBitsWithAllTrue` preserving all predicates
`pred i` with `i < N₀`. -/
private noncomputable def prefixEquiv (N₀ : ℕ) : FinSuppBits ≃ FinSuppBitsWithAllTrue := by
  classical
  refine
    { toFun := fun s ↦
        if h : ∃ m, prefixTrueChain N₀ m = s then
          match Classical.choose h with
          | 0 => FinSuppBitsWithAllTrue.allTrue
          | m + 1 => FinSuppBitsWithAllTrue.ofFinSuppBits (prefixTrueChain N₀ m)
        else FinSuppBitsWithAllTrue.ofFinSuppBits s
      invFun := fun y ↦
        match y with
        | Sum.inr () => prefixTrueChain N₀ 0
        | Sum.inl s =>
          if h : ∃ m, prefixTrueChain N₀ m = s then
            prefixTrueChain N₀ (Classical.choose h + 1)
          else s
      left_inv := fun s ↦ ?_
      right_inv := fun y ↦ ?_ }
  · dsimp only
    by_cases h : ∃ m, prefixTrueChain N₀ m = s
    · have hm : prefixTrueChain N₀ (Classical.choose h) = s := Classical.choose_spec h
      simp only [h, ↓reduceDIte]
      rcases h₀ : Classical.choose h with _ | m
      · rw [h₀] at hm
        exact hm
      · rw [h₀] at hm
        dsimp only [FinSuppBitsWithAllTrue.ofFinSuppBits]
        have hex : ∃ k, prefixTrueChain N₀ k = prefixTrueChain N₀ m := ⟨m, rfl⟩
        have hchoose : Classical.choose hex = m :=
          prefixTrueChain_injective N₀ (Classical.choose_spec hex)
        simp only [hex, ↓reduceDIte, hchoose, hm]
    · simp only [h, ↓reduceDIte, FinSuppBitsWithAllTrue.ofFinSuppBits]
  · dsimp only
    rcases y with s | ⟨⟩
    · by_cases h : ∃ m, prefixTrueChain N₀ m = s
      · have hm : prefixTrueChain N₀ (Classical.choose h) = s := Classical.choose_spec h
        have hex : ∃ k, prefixTrueChain N₀ k = prefixTrueChain N₀ (Classical.choose h + 1) :=
          ⟨Classical.choose h + 1, rfl⟩
        have hchoose : Classical.choose hex = Classical.choose h + 1 :=
          prefixTrueChain_injective N₀ (Classical.choose_spec hex)
        simp only [h, ↓reduceDIte, hex, hchoose, hm]
        rfl
      · simp only [h, ↓reduceDIte]
        rfl
    · have hex : ∃ k, prefixTrueChain N₀ k = prefixTrueChain N₀ 0 := ⟨0, rfl⟩
      have hchoose : Classical.choose hex = 0 :=
        prefixTrueChain_injective N₀ (Classical.choose_spec hex)
      simp only [hex, ↓reduceDIte, hchoose]
      rfl

private theorem prefixEquiv_preserves_pred (N₀ : ℕ) {i : ℕ} (hi : i < N₀)
    (xs : Fin 1 → FinSuppBits) :
    Structure.RelMap (L := TauCeti.natPredicateLanguage) (TauCeti.NatPredicateRel.pred i) xs ↔
      Structure.RelMap (L := TauCeti.natPredicateLanguage)
        (TauCeti.NatPredicateRel.pred i) (prefixEquiv N₀ ∘ xs) := by
  classical
  have hxs : prefixEquiv N₀ ∘ xs = fun _ : Fin 1 ↦ prefixEquiv N₀ (xs 0) :=
    funext fun j ↦ by rw [Fin.eq_zero j]; rfl
  rw [FinSuppBits.relMap_pred, hxs]
  dsimp [prefixEquiv]
  by_cases h : ∃ m, prefixTrueChain N₀ m = xs 0
  · have hm : prefixTrueChain N₀ (Classical.choose h) = xs 0 := Classical.choose_spec h
    have hval : (xs 0).eval i = true := hm ▸ prefixTrueChain_eval_of_lt N₀ _ hi
    rcases h₀ : Classical.choose h with _ | m
    · simp [h, h₀, hval, FinSuppBitsWithAllTrue.relMap_pred_allTrue]
    · simp [h, h₀, hval, FinSuppBitsWithAllTrue.relMap_pred_ofFinSuppBits,
        prefixTrueChain_eval_of_lt N₀ m hi]
  · simp [h, FinSuppBitsWithAllTrue.relMap_pred_ofFinSuppBits]

/-- **Sharpness of Finite Relational Vocabulary (Elementary Equivalence)**: `FinSuppBits` and
`FinSuppBitsWithAllTrue` are elementarily equivalent over `TauCeti.natPredicateLanguage`. -/
theorem elementarilyEquivalent_finSuppBits_finSuppBitsWithAllTrue :
    FinSuppBits ≅[TauCeti.natPredicateLanguage] FinSuppBitsWithAllTrue := by
  refine elementarilyEquivalent_iff.mpr fun φ ↦ ?_
  let N₀ := natPredBound φ
  have h := realize_iff_of_natPredBound_le N₀ (prefixEquiv N₀)
    (fun i hi xs ↦ prefixEquiv_preserves_pred N₀ hi xs) φ le_rfl Empty.elim Fin.elim0
  simpa only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → FinSuppBits) Empty.elim,
    Subsingleton.elim (default : Empty → FinSuppBitsWithAllTrue) Empty.elim,
    Subsingleton.elim (prefixEquiv N₀ ∘ (Empty.elim : Empty → FinSuppBits)) Empty.elim,
    Subsingleton.elim (default : Fin 0 → FinSuppBits) Fin.elim0,
    Subsingleton.elim (default : Fin 0 → FinSuppBitsWithAllTrue) Fin.elim0,
    Subsingleton.elim (prefixEquiv N₀ ∘ (Fin.elim0 : Fin 0 → FinSuppBits)) Fin.elim0] using h

/-- **Sharpness of Finite Relational Vocabulary (Failure at Depth `1`)**: the empty tuples of
`FinSuppBits` and `FinSuppBitsWithAllTrue` are not depth-`1` back-and-forth equivalent over
`TauCeti.natPredicateLanguage`. -/
theorem not_bfEquiv_one_finSuppBits_finSuppBitsWithAllTrue :
    ¬ TauCeti.BFEquiv (L := TauCeti.natPredicateLanguage) (1 : Ordinal.{o}) 0
      (Fin.elim0 : Fin 0 → FinSuppBits)
      (Fin.elim0 : Fin 0 → FinSuppBitsWithAllTrue) := by
  intro h
  obtain ⟨s, hs⟩ := ((TauCeti.BFEquiv.one _ _).mp h).2.2 FinSuppBitsWithAllTrue.allTrue
  have hall : ∀ i : ℕ, s.eval i = true := fun i ↦ by
    have hrel := hs.rel_iff (TauCeti.NatPredicateRel.pred i) (fun _ ↦ Fin.last 0)
    have hsnocL :
        (Fin.snoc (Fin.elim0 : Fin 0 → FinSuppBits) s ∘ fun _ : Fin 1 ↦ Fin.last 0) =
          fun _ : Fin 1 ↦ s := funext fun _ ↦ by simp only [Function.comp_apply, Fin.snoc_last]
    have hsnocR :
        (Fin.snoc (Fin.elim0 : Fin 0 → FinSuppBitsWithAllTrue) FinSuppBitsWithAllTrue.allTrue ∘
          fun _ : Fin 1 ↦ Fin.last 0) = fun _ : Fin 1 ↦ FinSuppBitsWithAllTrue.allTrue :=
      funext fun _ ↦ by simp only [Function.comp_apply, Fin.snoc_last]
    rw [hsnocL, hsnocR, FinSuppBits.relMap_pred, FinSuppBitsWithAllTrue.relMap_pred_allTrue] at hrel
    exact hrel.mpr trivial
  have huniv : {i : ℕ | s.eval i = true} = Set.univ := Set.eq_univ_of_forall hall
  exact Set.infinite_univ (huniv ▸ s.finite_true)

/-- **Sharpness of Finite Relational Vocabulary (Failure at Depth `ω`)**: the empty tuples of
`FinSuppBits` and `FinSuppBitsWithAllTrue` are not depth-`ω` back-and-forth equivalent over
`TauCeti.natPredicateLanguage`. -/
theorem not_bfEquiv_omega0_finSuppBits_finSuppBitsWithAllTrue :
    ¬ TauCeti.BFEquiv (L := TauCeti.natPredicateLanguage) (Ordinal.omega0 : Ordinal.{o}) 0
      (Fin.elim0 : Fin 0 → FinSuppBits)
      (Fin.elim0 : Fin 0 → FinSuppBitsWithAllTrue) :=
  fun h ↦ not_bfEquiv_one_finSuppBits_finSuppBitsWithAllTrue
    (h.mono (by simpa using (Ordinal.natCast_lt_omega0 1).le))

end InfiniteRelationalCounterexample

end FirstOrder.Language
