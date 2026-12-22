module

public import PaperLib.Logic.Constructive.Omniscience.Searchable

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Constructive Omniscience Principles and Cantor-Space Equivalences

This module defines the classical Bishop--Bridges constructive omniscience and logical principles
(`PaperLib.ConstructiveLogic.LPO`, `PaperLib.ConstructiveLogic.LLPO`,
`PaperLib.ConstructiveLogic.MarkovPrinciple`, `PaperLib.ConstructiveLogic.WeakExcludedMiddle`,
`PaperLib.ConstructiveLogic.DeMorganProp`, `PaperLib.ConstructiveLogic.ConstantDomainAxiom`),
proves their constructive hierarchy relative to `PaperLib.ExcludedMiddleProp`, and develops the
tight apartness `PaperLib.ConstructiveLogic.cantorApart` and strict lexicographic order
`PaperLib.ConstructiveLogic.cantorLt` on Cantor space `ℕ → Bool` together with full constructive
equivalences to `LPO`, `MarkovPrinciple`, and `LLPO`.

Every definition and theorem in this module is proved constructively without `Classical.choice`
(relying only on `propext` and `Quot.sound` at most) and tagged `@[constructive_zf]`.

## Main definitions

* `PaperLib.ConstructiveLogic.LPO`, `PaperLib.ConstructiveLogic.LLPO`,
  `PaperLib.ConstructiveLogic.MarkovPrinciple`, `PaperLib.ConstructiveLogic.WeakExcludedMiddle`,
  `PaperLib.ConstructiveLogic.DeMorganProp`, `PaperLib.ConstructiveLogic.ConstantDomainAxiom`:
  standard constructive principles and their `_def`/`_iff` unfolding lemmas.
* `PaperLib.ConstructiveLogic.firstTrueBelow`: bounded constructive minimum search on `ℕ → Bool`.
* `PaperLib.ConstructiveLogic.cantorApart`, `PaperLib.ConstructiveLogic.cantorLt`: tight
  apartness and strict lexicographic order on Cantor space `ℕ → Bool`.

## Main results

* `PaperLib.ConstructiveLogic.excludedMiddle_of_dne`,
  `PaperLib.ConstructiveLogic.weakExcludedMiddle_of_excludedMiddle`,
  `PaperLib.ConstructiveLogic.weakExcludedMiddle_iff_deMorganProp`,
  `PaperLib.ConstructiveLogic.lpo_of_excludedMiddle`, `PaperLib.ConstructiveLogic.llpo_of_lpo`,
  `PaperLib.ConstructiveLogic.markovPrinciple_of_lpo`,
  `PaperLib.ConstructiveLogic.constantDomainAxiom_of_excludedMiddle`: constructive hierarchy.
* `PaperLib.ConstructiveLogic.exists_least_true_of_true`,
  `PaperLib.ConstructiveLogic.llpo_iff_forall_not_and_exists`: bounded least-witness extraction
  and disjoint-existentials characterization of `LLPO`.
* `PaperLib.ConstructiveLogic.cantorApart_tight`, `PaperLib.ConstructiveLogic.cantorLt_cotrans`,
  `PaperLib.ConstructiveLogic.lpo_iff_forall_cantor_eq_or_apart`,
  `PaperLib.ConstructiveLogic.mp_iff_forall_cantor_apart_of_ne`,
  `PaperLib.ConstructiveLogic.llpo_iff_forall_cantor_not_lt_or`: choice-free (`@[constructive_zf]`)
  tight apartness, cotransitive strict order, and full equivalences on `ℕ → Bool`.

## References

* E. Bishop and D. Bridges, *Constructive Analysis*, Springer, 1985.
  DOI: 10.1007/978-3-642-61667-9.
* A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics: An Introduction*, Vol. I,
  North-Holland, 1988. DOI: 10.1016/s0049-237x(09)x7019-9.
* D. Bridges and F. Richman, *Varieties of Constructive Mathematics*, Cambridge Univ. Press, 1987.
  DOI: 10.1017/cbo9780511565663.
* V. A. Jankov, *The calculus of the weak "law of excluded middle"*, Math. USSR-Izv. 2 (1968),
  997–1004. DOI: 10.1070/im1968v002n05abeh000690.
* S. Görnemann, *A logic stronger than intuitionism*, J. Symbolic Logic 36 (1971), 249–261.
  DOI: 10.2307/2270260.
* Melanija Mitrovic, Mahouton Norbert Hounkonnou, Marian Alexandru Baroni, *Theory of
  constructive semigroups with apartness -- foundations, development and practice*,
  arXiv:2008.11008 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ConstructiveLogic

/-! ### Constructive omniscience and logical principles -/

/-- The limited principle of omniscience (`LPO`): every binary sequence `a : ℕ → Bool` is either
identically `false` or attains `true` at some index. -/
@[constructive_zf]
def LPO : Prop :=
  ∀ a : ℕ → Bool, (∀ n : ℕ, a n = false) ∨ ∃ n : ℕ, a n = true

/-- Definitional unfolding of `LPO`. -/
@[constructive_zf]
theorem lpo_def :
    LPO = ∀ a : ℕ → Bool, (∀ n : ℕ, a n = false) ∨ ∃ n : ℕ, a n = true := by
  rw [LPO]

/-- Logical equivalence unfolding `LPO`. -/
@[constructive_zf]
theorem lpo_iff :
    LPO ↔ ∀ a : ℕ → Bool, (∀ n : ℕ, a n = false) ∨ ∃ n : ℕ, a n = true :=
  Iff.rfl

/-- The lesser limited principle of omniscience (`LLPO`): every binary sequence `a : ℕ → Bool` with
at most one `true` entry is identically `false` either on all even indices or on all odd indices. -/
@[constructive_zf]
def LLPO : Prop :=
  ∀ a : ℕ → Bool, (∀ m n : ℕ, a m = true → a n = true → m = n) →
    (∀ n : ℕ, a (2 * n) = false) ∨ (∀ n : ℕ, a (2 * n + 1) = false)

/-- Definitional unfolding of `LLPO`. -/
@[constructive_zf]
theorem llpo_def :
    LLPO =
      ∀ a : ℕ → Bool, (∀ m n : ℕ, a m = true → a n = true → m = n) →
        (∀ n : ℕ, a (2 * n) = false) ∨ (∀ n : ℕ, a (2 * n + 1) = false) := by
  rw [LLPO]

/-- Logical equivalence unfolding `LLPO`. -/
@[constructive_zf]
theorem llpo_iff :
    LLPO ↔
      ∀ a : ℕ → Bool, (∀ m n : ℕ, a m = true → a n = true → m = n) →
        (∀ n : ℕ, a (2 * n) = false) ∨ (∀ n : ℕ, a (2 * n + 1) = false) :=
  Iff.rfl

/-- Markov's principle (`MP`): for any binary sequence `a : ℕ → Bool`, if it is impossible that
`a n = false` for all `n`, then there exists `n` with `a n = true`. -/
@[constructive_zf]
def MarkovPrinciple : Prop :=
  ∀ a : ℕ → Bool, ¬ (∀ n : ℕ, a n = false) → ∃ n : ℕ, a n = true

/-- Definitional unfolding of `MarkovPrinciple`. -/
@[constructive_zf]
theorem markovPrinciple_def :
    MarkovPrinciple = ∀ a : ℕ → Bool, ¬ (∀ n : ℕ, a n = false) → ∃ n : ℕ, a n = true := by
  rw [MarkovPrinciple]

/-- Logical equivalence unfolding `MarkovPrinciple`. -/
@[constructive_zf]
theorem markovPrinciple_iff :
    MarkovPrinciple ↔ ∀ a : ℕ → Bool, ¬ (∀ n : ℕ, a n = false) → ∃ n : ℕ, a n = true :=
  Iff.rfl

/-- The weak law of excluded middle (`WEM`): every proposition `P` satisfies `¬ P ∨ ¬ ¬ P`. -/
@[constructive_zf]
def WeakExcludedMiddle : Prop :=
  ∀ P : Prop, ¬ P ∨ ¬ ¬ P

/-- Definitional unfolding of `WeakExcludedMiddle`. -/
@[constructive_zf]
theorem weakExcludedMiddle_def :
    WeakExcludedMiddle = ∀ P : Prop, ¬ P ∨ ¬ ¬ P := by
  rw [WeakExcludedMiddle]

/-- Logical equivalence unfolding `WeakExcludedMiddle`. -/
@[constructive_zf]
theorem weakExcludedMiddle_iff :
    WeakExcludedMiddle ↔ ∀ P : Prop, ¬ P ∨ ¬ ¬ P :=
  Iff.rfl

/-- Propositional De Morgan's law (`DML`): `¬ (P ∧ Q) → ¬ P ∨ ¬ Q` for all propositions `P, Q`. -/
@[constructive_zf]
def DeMorganProp : Prop :=
  ∀ P Q : Prop, ¬ (P ∧ Q) → ¬ P ∨ ¬ Q

/-- Definitional unfolding of `DeMorganProp`. -/
@[constructive_zf]
theorem deMorganProp_def :
    DeMorganProp = ∀ P Q : Prop, ¬ (P ∧ Q) → ¬ P ∨ ¬ Q := by
  rw [DeMorganProp]

/-- Logical equivalence unfolding `DeMorganProp`. -/
@[constructive_zf]
theorem deMorganProp_iff :
    DeMorganProp ↔ ∀ P Q : Prop, ¬ (P ∧ Q) → ¬ P ∨ ¬ Q :=
  Iff.rfl

/-- The constant domain axiom (`CDA`) at universe `v`: `∀ x : α, P ∨ R x` implies
`P ∨ ∀ x : α, R x` for every type `α : Type v`, proposition `P`, and predicate `R : α → Prop`. -/
@[constructive_zf]
def ConstantDomainAxiom.{v} : Prop :=
  ∀ (α : Type v) (P : Prop) (R : α → Prop), (∀ x : α, P ∨ R x) → P ∨ ∀ x : α, R x

/-- Definitional unfolding of `ConstantDomainAxiom`. -/
@[constructive_zf]
theorem constantDomainAxiom_def.{v} :
    ConstantDomainAxiom.{v} =
      ∀ (α : Type v) (P : Prop) (R : α → Prop), (∀ x : α, P ∨ R x) → P ∨ ∀ x : α, R x := by
  rw [ConstantDomainAxiom]

/-- Logical equivalence unfolding `ConstantDomainAxiom`. -/
@[constructive_zf]
theorem constantDomainAxiom_iff.{v} :
    ConstantDomainAxiom.{v} ↔
      ∀ (α : Type v) (P : Prop) (R : α → Prop), (∀ x : α, P ∨ R x) → P ∨ ∀ x : α, R x :=
  Iff.rfl

/-! ### Constructive hierarchy of logical principles -/

/-- Double negation elimination constructively implies the propositional law of excluded middle. -/
@[constructive_zf]
theorem excludedMiddle_of_dne (h : ∀ P : Prop, ¬ ¬ P → P) : ExcludedMiddleProp := fun P ↦
  h (P ∨ ¬ P) fun hnot ↦ hnot (Or.inr fun hp ↦ hnot (Or.inl hp))

/-- Excluded middle implies weak excluded middle. -/
@[constructive_zf]
theorem weakExcludedMiddle_of_excludedMiddle (hem : ExcludedMiddleProp) : WeakExcludedMiddle :=
  fun P ↦ (hem P).elim (fun hp ↦ Or.inr fun hnp ↦ hnp hp) Or.inl

/-- Weak excluded middle is constructively equivalent to propositional De Morgan's law. -/
@[constructive_zf]
theorem weakExcludedMiddle_iff_deMorganProp : WeakExcludedMiddle ↔ DeMorganProp := by
  constructor
  · intro hwem P Q hnot
    rcases hwem P with hnp | hnnp
    · exact Or.inl hnp
    · exact Or.inr fun hq ↦ hnnp fun hp ↦ hnot ⟨hp, hq⟩
  · intro hdm P
    exact hdm P (¬ P) fun ⟨hp, hnp⟩ ↦ hnp hp

/-- Excluded middle implies the limited principle of omniscience. -/
@[constructive_zf]
theorem lpo_of_excludedMiddle (hem : ExcludedMiddleProp) : LPO := by
  intro a
  rcases hem (∃ n : ℕ, a n = true) with hex | hnex
  · exact Or.inr hex
  · refine Or.inl fun n ↦ ?_
    cases h : a n with
    | false => rfl
    | true => exact False.elim (hnex ⟨n, h⟩)

/-- `LPO` implies `LLPO`. -/
@[constructive_zf]
theorem llpo_of_lpo (hlpo : LPO) : LLPO := by
  intro a huniq
  rcases hlpo (fun n ↦ a (2 * n)) with heven | ⟨m, hm⟩
  · exact Or.inl heven
  · refine Or.inr fun n ↦ ?_
    cases h : a (2 * n + 1) with
    | false => rfl
    | true =>
      have heq : 2 * m = 2 * n + 1 := huniq (2 * m) (2 * n + 1) hm h
      omega

/-- `LPO` implies Markov's principle. -/
@[constructive_zf]
theorem markovPrinciple_of_lpo (hlpo : LPO) : MarkovPrinciple := by
  intro a hnot
  rcases hlpo a with hall | hex
  · exact False.elim (hnot hall)
  · exact hex

/-- Excluded middle implies the constant domain axiom at every universe. -/
@[constructive_zf]
theorem constantDomainAxiom_of_excludedMiddle.{v} (hem : ExcludedMiddleProp) :
    ConstantDomainAxiom.{v} := by
  intro α P R h
  rcases hem P with hp | hnp
  · exact Or.inl hp
  · refine Or.inr fun x ↦ ?_
    rcases h x with hp | hrx
    · exact False.elim (hnp hp)
    · exact hrx

/-! ### Choice-free tight apartness, lexicographic strict order, and equivalences on `ℕ → Bool` -/

/-- Canonical tight apartness on Cantor space `ℕ → Bool`: two sequences are apart if they differ at
some index `n : ℕ`. -/
@[constructive_zf]
def cantorApart (a b : ℕ → Bool) : Prop :=
  ∃ n : ℕ, a n ≠ b n

/-- Definitional unfolding of `cantorApart`. -/
@[constructive_zf]
theorem cantorApart_def (a b : ℕ → Bool) : cantorApart a b = ∃ n : ℕ, a n ≠ b n := by
  rw [cantorApart]

/-- Logical equivalence unfolding `cantorApart`. -/
@[constructive_zf]
theorem cantorApart_iff {a b : ℕ → Bool} : cantorApart a b ↔ ∃ n : ℕ, a n ≠ b n :=
  Iff.rfl

/-- Irreflexivity of `cantorApart`. -/
@[simp, constructive_zf]
theorem cantorApart_irrefl (a : ℕ → Bool) : ¬ cantorApart a a := by
  rintro ⟨_, h⟩
  exact h rfl

/-- Symmetry of `cantorApart`. -/
@[constructive_zf]
theorem cantorApart_symm {a b : ℕ → Bool} (h : cantorApart a b) : cantorApart b a := by
  rcases h with ⟨n, hn⟩
  exact ⟨n, hn.symm⟩

/-- Cotransitivity of `cantorApart`. -/
@[constructive_zf]
theorem cantorApart_cotrans {a c : ℕ → Bool} (h : cantorApart a c) (b : ℕ → Bool) :
    cantorApart a b ∨ cantorApart b c := by
  rcases h with ⟨n, hn⟩
  by_cases hab : a n = b n
  · exact Or.inr ⟨n, hab ▸ hn⟩
  · exact Or.inl ⟨n, hab⟩

/-- Tightness of `cantorApart`: `¬ cantorApart a b → a = b`. -/
@[constructive_zf]
theorem cantorApart_tight {a b : ℕ → Bool} (h : ¬ cantorApart a b) : a = b := by
  funext n
  by_contra hne
  exact h ⟨n, hne⟩

/-- Strict lexicographic order on Cantor space `ℕ → Bool`. -/
@[constructive_zf]
def cantorLt (a b : ℕ → Bool) : Prop :=
  ∃ k : ℕ, (∀ i < k, a i = b i) ∧ a k = false ∧ b k = true

/-- Definitional unfolding of `cantorLt`. -/
@[constructive_zf]
theorem cantorLt_def (a b : ℕ → Bool) :
    cantorLt a b = ∃ k : ℕ, (∀ i < k, a i = b i) ∧ a k = false ∧ b k = true := by
  rw [cantorLt]

/-- Logical equivalence unfolding `cantorLt`. -/
@[constructive_zf]
theorem cantorLt_iff {a b : ℕ → Bool} :
    cantorLt a b ↔ ∃ k : ℕ, (∀ i < k, a i = b i) ∧ a k = false ∧ b k = true :=
  Iff.rfl

/-- Irreflexivity of `cantorLt`. -/
@[simp, constructive_zf]
theorem cantorLt_irrefl (a : ℕ → Bool) : ¬ cantorLt a a := by
  rintro ⟨k, _, h0, h1⟩
  rw [h0] at h1
  cases h1

/-- Transitivity of `cantorLt`. -/
@[constructive_zf]
theorem cantorLt_trans {a b c : ℕ → Bool} (hab : cantorLt a b) (hbc : cantorLt b c) :
    cantorLt a c := by
  rcases hab with ⟨k₁, h₁, ha₁, hb₁⟩
  rcases hbc with ⟨k₂, h₂, hb₂, hc₂⟩
  rcases Nat.lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · refine ⟨k₁, fun i hi ↦ (h₁ i hi).trans (h₂ i (Nat.lt_trans hi hlt)), ha₁, ?_⟩
    rw [← h₂ k₁ hlt, hb₁]
  · rw [hb₁] at hb₂
    cases hb₂
  · refine ⟨k₂, fun i hi ↦ (h₁ i (Nat.lt_trans hi hgt)).trans (h₂ i hi), ?_, hc₂⟩
    rw [h₁ k₂ hgt, hb₂]

/-- Asymmetry of `cantorLt`. -/
@[constructive_zf]
theorem cantorLt_asymm {a b : ℕ → Bool} (hab : cantorLt a b) : ¬ cantorLt b a :=
  fun hba ↦ cantorLt_irrefl a (cantorLt_trans hab hba)

/-- `cantorLt a b` implies `cantorApart a b`. -/
@[constructive_zf]
theorem cantorApart_of_cantorLt {a b : ℕ → Bool} (hab : cantorLt a b) : cantorApart a b := by
  rcases hab with ⟨k, _, ha, hb⟩
  exact ⟨k, by rw [ha, hb]; decide⟩

/-- Every `cantorApart a b` splits constructively into `cantorLt a b ∨ cantorLt b a`. -/
@[constructive_zf]
theorem cantorLt_or_gt_of_cantorApart {a b : ℕ → Bool} (h : cantorApart a b) :
    cantorLt a b ∨ cantorLt b a := by
  rcases h with ⟨k, hk⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hdec : (∃ i < k, a i ≠ b i) ∨ ∀ i < k, a i = b i := by
      clear ih hk
      induction k with
      | zero => exact Or.inr fun i hi ↦ False.elim (Nat.not_lt_zero i hi)
      | succ m ihm =>
        rcases ihm with ⟨i, him, hi⟩ | hall
        · exact Or.inl ⟨i, Nat.lt_succ_of_lt him, hi⟩
        · by_cases hm : a m = b m
          · refine Or.inr fun i hi ↦ ?_
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact hall i hlt
            · exact hm
          · exact Or.inl ⟨m, Nat.lt_succ_self m, hm⟩
    rcases hdec with ⟨i, hik, hi⟩ | hEq
    · exact ih i hik hi
    · cases ha : a k <;> cases hb : b k
      · exact False.elim (hk (by rw [ha, hb]))
      · exact Or.inl ⟨k, hEq, ha, hb⟩
      · exact Or.inr ⟨k, fun i hi ↦ (hEq i hi).symm, hb, ha⟩
      · exact False.elim (hk (by rw [ha, hb]))

/-- Cotransitivity of `cantorLt`: if `cantorLt a b`, then `cantorLt a c ∨ cantorLt c b` for all
`c : ℕ → Bool`. -/
@[constructive_zf]
theorem cantorLt_cotrans {a b : ℕ → Bool} (hab : cantorLt a b) (c : ℕ → Bool) :
    cantorLt a c ∨ cantorLt c b := by
  rcases hab with ⟨k, hEq, ha, hb⟩
  have hdec : (∃ i < k, a i ≠ c i) ∨ ∀ i < k, a i = c i := by
    clear hEq ha hb
    induction k with
    | zero => exact Or.inr fun i hi ↦ False.elim (Nat.not_lt_zero i hi)
    | succ m ih =>
      rcases ih with ⟨i, him, hi⟩ | hall
      · exact Or.inl ⟨i, Nat.lt_succ_of_lt him, hi⟩
      · by_cases hm : a m = c m
        · refine Or.inr fun i hi ↦ ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hall i hlt
          · exact hm
        · exact Or.inl ⟨m, Nat.lt_succ_self m, hm⟩
  rcases hdec with ⟨i, hik, hne⟩ | hall
  · rcases cantorLt_or_gt_of_cantorApart ⟨i, hne⟩ with hac | hca
    · exact Or.inl hac
    · rcases hca with ⟨j, hj, hc, ha'⟩
      have hjk : j < k := by
        by_contra hkj
        have hij : i < j := Nat.lt_of_lt_of_le hik (Nat.le_of_not_lt hkj)
        exact hne (hj i hij).symm
      exact Or.inr ⟨j, fun m hm ↦ (hj m hm).trans (hEq m (Nat.lt_trans hm hjk)),
        hc, (hEq j hjk).symm.trans ha'⟩
  · cases hc : c k with
    | true => exact Or.inl ⟨k, hall, ha, hc⟩
    | false => exact Or.inr ⟨k, fun i hi ↦ (hall i hi).symm.trans (hEq i hi), hc, hb⟩

/-- Choice-free reversal to `LPO` on Cantor space: deciding equality vs apartness against
`fun _ ↦ false` implies `LPO`. -/
@[constructive_zf]
theorem lpo_of_forall_cantor_eq_or_apart
    (h : ∀ a : ℕ → Bool, a = (fun _ ↦ false) ∨ cantorApart a (fun _ ↦ false)) : LPO := by
  intro a
  rcases h a with heq | ⟨n, hn⟩
  · exact Or.inl fun n ↦ congrFun heq n
  · refine Or.inr ⟨n, ?_⟩
    cases han : a n with
    | false => exact False.elim (hn han)
    | true => rfl

/-- Full choice-free equivalence between `LPO` and equality-or-apartness against `fun _ ↦ false`
on Cantor space `ℕ → Bool`. -/
@[constructive_zf]
theorem lpo_iff_forall_cantor_eq_or_apart :
    LPO ↔ ∀ a : ℕ → Bool, a = (fun _ ↦ false) ∨ cantorApart a (fun _ ↦ false) := by
  constructor
  · intro hlpo a
    rcases hlpo a with hall | ⟨n, hn⟩
    · exact Or.inl (funext hall)
    · exact Or.inr ⟨n, by dsimp only; rw [hn]; decide⟩
  · exact lpo_of_forall_cantor_eq_or_apart

/-- Choice-free reversal to `MarkovPrinciple` on Cantor space. -/
@[constructive_zf]
theorem mp_of_forall_cantor_apart_of_ne
    (h : ∀ a : ℕ → Bool, a ≠ (fun _ ↦ false) → cantorApart a (fun _ ↦ false)) :
    MarkovPrinciple := by
  intro a hnot
  have hne : a ≠ (fun _ ↦ false) := fun heq ↦ hnot fun n ↦ congrFun heq n
  rcases h a hne with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  cases han : a n with
  | false => exact False.elim (hn han)
  | true => rfl

/-- Full choice-free equivalence between `MarkovPrinciple` and stability of apartness against
`fun _ ↦ false` on Cantor space `ℕ → Bool`. -/
@[constructive_zf]
theorem mp_iff_forall_cantor_apart_of_ne :
    MarkovPrinciple ↔ ∀ a : ℕ → Bool, a ≠ (fun _ ↦ false) → cantorApart a (fun _ ↦ false) := by
  constructor
  · intro hmp a hne
    have hnot : ¬ ∀ n : ℕ, a n = false := fun hall ↦ hne (funext hall)
    rcases hmp a hnot with ⟨n, hn⟩
    exact ⟨n, by dsimp only; rw [hn]; decide⟩
  · exact mp_of_forall_cantor_apart_of_ne

/-- Choice-free reversal to `LLPO` on Cantor space: linearity of `¬ cantorLt` implies `LLPO`. -/
@[constructive_zf]
theorem llpo_of_forall_cantor_not_lt_or
    (h : ∀ a b : ℕ → Bool, ¬ cantorLt a b ∨ ¬ cantorLt b a) : LLPO := by
  intro a huniq
  rcases h (fun n ↦ a (2 * n)) (fun n ↦ a (2 * n + 1)) with hno1 | hno2
  · refine Or.inr fun n ↦ ?_
    cases hodd : a (2 * n + 1) with
    | false => rfl
    | true =>
      exfalso
      apply hno1
      refine ⟨n, fun i hi ↦ ?_, ?_, hodd⟩
      · have he : a (2 * i) = false := by
          cases h1 : a (2 * i) with
          | false => rfl
          | true =>
            have := huniq (2 * i) (2 * n + 1) h1 hodd
            omega
        have ho : a (2 * i + 1) = false := by
          cases h2 : a (2 * i + 1) with
          | false => rfl
          | true =>
            have := huniq (2 * i + 1) (2 * n + 1) h2 hodd
            omega
        dsimp only
        rw [he, ho]
      · cases h1 : a (2 * n) with
        | false => exact h1
        | true =>
          have := huniq (2 * n) (2 * n + 1) h1 hodd
          omega
  · refine Or.inl fun n ↦ ?_
    cases heven : a (2 * n) with
    | false => rfl
    | true =>
      exfalso
      apply hno2
      refine ⟨n, fun i hi ↦ ?_, ?_, heven⟩
      · have ho : a (2 * i + 1) = false := by
          cases h1 : a (2 * i + 1) with
          | false => rfl
          | true =>
            have := huniq (2 * i + 1) (2 * n) h1 heven
            omega
        have he : a (2 * i) = false := by
          cases h2 : a (2 * i) with
          | false => rfl
          | true =>
            have := huniq (2 * i) (2 * n) h2 heven
            omega
        dsimp only
        rw [ho, he]
      · cases h1 : a (2 * n + 1) with
        | false => exact h1
        | true =>
          have := huniq (2 * n + 1) (2 * n) h1 heven
          omega

/-! ### Bounded minimum search and disjoint-existential form of `LLPO` -/

/-- Bounded constructive search returning the least index `m < k` with `a m = true`, or `none` if
`a j = false` for all `j < k`. -/
@[constructive_zf]
def firstTrueBelow (a : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | k + 1 =>
    match firstTrueBelow a k with
    | some m => some m
    | none => if a k = true then some k else none

/-- Characterization of `firstTrueBelow a k = none`. -/
@[constructive_zf]
theorem firstTrueBelow_eq_none_iff (a : ℕ → Bool) :
    ∀ k : ℕ, firstTrueBelow a k = none ↔ ∀ j < k, a j = false
  | 0 => ⟨fun _ j hj ↦ False.elim (Nat.not_lt_zero j hj), fun _ ↦ rfl⟩
  | k + 1 => by
    simp only [firstTrueBelow]
    cases hrec : firstTrueBelow a k with
    | some _ =>
      refine ⟨fun h ↦ (by cases h), fun hall ↦ ?_⟩
      have hnone := (firstTrueBelow_eq_none_iff a k).mpr fun j hj ↦ hall j (Nat.lt_succ_of_lt hj)
      rw [hrec] at hnone; cases hnone
    | none =>
      have hprev := (firstTrueBelow_eq_none_iff a k).mp hrec
      cases hak : a k with
      | false =>
        refine ⟨fun _ j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hprev j) (· ▸ hak),
          fun _ ↦ by simp⟩
      | true =>
        refine ⟨fun h ↦ (by simp at h), fun hall ↦ ?_⟩
        have := hall k (Nat.lt_succ_self k); rw [hak] at this; cases this

/-- Characterization of `firstTrueBelow a k = some m`. -/
@[constructive_zf]
theorem firstTrueBelow_eq_some_iff (a : ℕ → Bool) :
    ∀ {k m : ℕ}, firstTrueBelow a k = some m ↔ m < k ∧ a m = true ∧ ∀ j < m, a j = false
  | 0, m => ⟨fun h ↦ (by cases h), fun ⟨hm, _⟩ ↦ False.elim (Nat.not_lt_zero m hm)⟩
  | k + 1, m => by
    simp only [firstTrueBelow]
    cases hrec : firstTrueBelow a k with
    | some r =>
      have hr := (firstTrueBelow_eq_some_iff a).mp hrec
      simp only [Option.some.injEq]
      refine ⟨fun h ↦ h ▸ ⟨Nat.lt_succ_of_lt hr.1, hr.2.1, hr.2.2⟩, fun ⟨_, hm, hmin⟩ ↦ ?_⟩
      rcases Nat.lt_trichotomy r m with hlt | heq | hgt
      · have := hmin r hlt; rw [hr.2.1] at this; cases this
      · exact heq
      · have := hr.2.2 m hgt; rw [hm] at this; cases this
    | none =>
      have hnone := (firstTrueBelow_eq_none_iff a k).mp hrec
      cases hak : a k with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨hm, ham, _⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · have := hnone m hlt; rw [ham] at this; cases this
        · rw [hak] at ham; cases ham
      | true =>
        simp only [↓reduceIte, Option.some.injEq]
        refine ⟨fun h ↦ h ▸ ⟨Nat.lt_succ_self k, hak, hnone⟩, fun ⟨hm, ham, _⟩ ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · have := hnone m hlt; rw [ham] at this; cases this
        · rfl

/-- Any witness `a n = true` constructively yields a least index `m ≤ n` with `a m = true`. -/
@[constructive_zf]
theorem exists_least_true_of_true {a : ℕ → Bool} {n : ℕ} (han : a n = true) :
    ∃ m : ℕ, m ≤ n ∧ a m = true ∧ ∀ j < m, a j = false := by
  cases hft : firstTrueBelow a (n + 1) with
  | none =>
    have := (firstTrueBelow_eq_none_iff a (n + 1)).mp hft n (Nat.lt_succ_self n)
    rw [han] at this; cases this
  | some m =>
    have hm := (firstTrueBelow_eq_some_iff a).mp hft
    exact ⟨m, Nat.lt_succ_iff.mp hm.1, hm.2.1, hm.2.2⟩

/-- Disjoint-existentials characterization of `LLPO`: `LLPO` is constructively equivalent to the
statement that whenever `a, b : ℕ → Bool` cannot both attain `true`, at least one is identically
`false`. -/
@[constructive_zf]
theorem llpo_iff_forall_not_and_exists :
    LLPO ↔
      ∀ a b : ℕ → Bool,
        ¬ ((∃ m : ℕ, a m = true) ∧ (∃ n : ℕ, b n = true)) →
          (∀ m : ℕ, a m = false) ∨ (∀ n : ℕ, b n = false) := by
  constructor
  · intro hllpo a b hdisj
    let raw : ℕ → Bool := fun k ↦ if k % 2 = 0 then a (k / 2) else b (k / 2)
    let c : ℕ → Bool := fun k ↦ raw k && (firstTrueBelow raw k).isNone
    have huniq : ∀ m n : ℕ, c m = true → c n = true → m = n := by
      intro m n hm hn
      simp only [c, Bool.and_eq_true, Option.isNone_iff_eq_none] at hm hn
      rcases Nat.lt_trichotomy m n with hlt | heq | hgt
      · have hfalse := (firstTrueBelow_eq_none_iff raw n).mp hn.2 m hlt
        rw [hm.1] at hfalse; cases hfalse
      · exact heq
      · have hfalse := (firstTrueBelow_eq_none_iff raw m).mp hm.2 n hgt
        rw [hn.1] at hfalse; cases hfalse
    have hfirst : ∀ r : ℕ, raw r = true → ∃ k : ℕ, raw k = true ∧ c k = true := by
      intro r hr
      rcases exists_least_true_of_true hr with ⟨k, _, hrawk, hmink⟩
      have hnone := (firstTrueBelow_eq_none_iff raw k).mpr hmink
      exact ⟨k, hrawk, by simp only [c, hrawk, hnone, Option.isNone_none, Bool.and_self]⟩
    rcases hllpo c huniq with heven | hodd
    · refine Or.inl fun m ↦ ?_
      cases ham : a m with
      | false => rfl
      | true =>
        have hraw : raw (2 * m) = true := by
          simp only [raw, show (2 * m) % 2 = 0 by omega, ↓reduceIte,
            show (2 * m) / 2 = m by omega]; exact ham
        rcases hfirst (2 * m) hraw with ⟨k, hrawk, hck⟩
        by_cases hkmod : k % 2 = 0
        · rw [show k = 2 * (k / 2) by omega, heven (k / 2)] at hck; cases hck
        · exact False.elim (hdisj
            ⟨⟨m, ham⟩, ⟨k / 2, by simpa only [raw, hkmod, ↓reduceIte] using hrawk⟩⟩)
    · refine Or.inr fun n ↦ ?_
      cases hbn : b n with
      | false => rfl
      | true =>
        have hraw : raw (2 * n + 1) = true := by
          simp only [raw, show (2 * n + 1) % 2 ≠ 0 by omega, ↓reduceIte,
            show (2 * n + 1) / 2 = n by omega]; exact hbn
        rcases hfirst (2 * n + 1) hraw with ⟨k, hrawk, hck⟩
        by_cases hkmod : k % 2 = 0
        · exact False.elim (hdisj
            ⟨⟨k / 2, by simpa only [raw, hkmod, ↓reduceIte] using hrawk⟩, ⟨n, hbn⟩⟩)
        · rw [show k = 2 * (k / 2) + 1 by omega, hodd (k / 2)] at hck; cases hck
  · intro h a huniq
    refine h (fun n ↦ a (2 * n)) (fun n ↦ a (2 * n + 1)) ?_
    rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    have := huniq (2 * m) (2 * n + 1) hm hn
    omega

/-- Full choice-free equivalence between `LLPO` and linearity of `¬ cantorLt` on Cantor space
`ℕ → Bool`. -/
@[constructive_zf]
theorem llpo_iff_forall_cantor_not_lt_or :
    LLPO ↔ ∀ a b : ℕ → Bool, ¬ cantorLt a b ∨ ¬ cantorLt b a := by
  constructor
  · intro hllpo a b
    let diff : ℕ → Bool := fun i ↦ decide (a i ≠ b i)
    let ltHit : ℕ → Bool := fun k ↦
      decide (a k = false ∧ b k = true) && (firstTrueBelow diff k).isNone
    let gtHit : ℕ → Bool := fun k ↦
      decide (b k = false ∧ a k = true) && (firstTrueBelow diff k).isNone
    have hdiff : ∀ i : ℕ, diff i = false ↔ a i = b i := fun i ↦ by
      dsimp only [diff]; cases a i <;> cases b i <;> decide
    have hlt_iff : ∀ k : ℕ, ltHit k = true ↔ (∀ i < k, a i = b i) ∧ a k = false ∧ b k = true := by
      intro k
      simp only [ltHit, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
        firstTrueBelow_eq_none_iff, hdiff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
    have hgt_iff : ∀ k : ℕ, gtHit k = true ↔ (∀ i < k, b i = a i) ∧ b k = false ∧ a k = true := by
      intro k
      simp only [gtHit, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
        firstTrueBelow_eq_none_iff, hdiff]
      exact ⟨fun ⟨⟨hb, ha⟩, hEq⟩ ↦ ⟨fun i hi ↦ (hEq i hi).symm, hb, ha⟩,
        fun ⟨hEq, hb, ha⟩ ↦ ⟨⟨hb, ha⟩, fun i hi ↦ (hEq i hi).symm⟩⟩
    have hdisj : ¬ ((∃ k : ℕ, ltHit k = true) ∧ (∃ k : ℕ, gtHit k = true)) := by
      rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
      exact cantorLt_asymm ⟨k₁, (hlt_iff k₁).mp hk₁⟩ ⟨k₂, (hgt_iff k₂).mp hk₂⟩
    rcases llpo_iff_forall_not_and_exists.mp hllpo ltHit gtHit hdisj with hno1 | hno2
    · refine Or.inl fun ⟨k, hk⟩ ↦ ?_
      have htrue := (hlt_iff k).mpr hk
      rw [hno1 k] at htrue; cases htrue
    · refine Or.inr fun ⟨k, hk⟩ ↦ ?_
      have htrue := (hgt_iff k).mpr hk
      rw [hno2 k] at htrue; cases htrue
  · exact llpo_of_forall_cantor_not_lt_or

/-! ### Benchmark witness -/

/-- The all-`false` and all-`true` binary sequences are constructively apart in Cantor space. -/
@[constructive_zf]
theorem cantorApart_const_false_true :
    cantorApart (fun _ ↦ false) (fun _ ↦ true) :=
  ⟨0, by decide⟩

end PaperLib.ConstructiveLogic

end
