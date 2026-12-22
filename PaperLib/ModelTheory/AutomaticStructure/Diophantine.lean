module

public import PaperLib.ModelTheory.Decidability.EffectiveSyntax

/-!
# Diophantine Definability and the Diophantine Problem over First-Order Structures

Positive-existential atomic (*Diophantine*) and pure-equational Diophantine definability of
relations on first-order `L`-structures, closure under conjunction, term preimage, and existential
projection, and effective Gödel coding and Turing decidability of the Diophantine problem over
`L`-structures in computable languages.

## Main declarations

- `Atom`, `Atom.toBoundedFormula`, `Atom.Realize`, `Atom.relabelVars`: syntactic atomic formulas,
  bijection with `BoundedFormula.IsAtomic`, semantic realization, and variable substitution.
- `IsDiophantineDefinable`, `IsEqDiophantineDefinable`: Diophantine and pure-equational
  Diophantine definability, equivalence under `[L.IsAlgebraic]`, and closure API
  (`isEqDiophantineDefinable_univ`, `isDiophantineDefinable_univ`,
  `isEqDiophantineDefinable_equal`, `isDiophantineDefinable_equal`, `isDiophantineDefinable_rel`,
  `IsDiophantineDefinable.inter`, `IsEqDiophantineDefinable.inter`,
  `IsDiophantineDefinable.preimage_terms`, `IsEqDiophantineDefinable.preimage_terms`,
  `IsDiophantineDefinable.proj_append`, `IsEqDiophantineDefinable.proj_append`,
  `IsDiophantineDefinable.proj_last`, `IsEqDiophantineDefinable.proj_last`).
- `diophantineSentence`, `realize_diophantineSentence`, `encodeAtom`, `isAtomCode`,
  `computablePred_isAtomCode`: existential sentence compilation and computable Gödel coding.
- `diophantineSystemCodes`, `IsDecidableDiophantine`, `eqDiophantineSystemCodes`,
  `IsDecidableEqDiophantine`, `IsDecidableDiophantine.isDecidableEqDiophantine`,
  `isDecidableDiophantine_of_isDecidable_completeTheory`,
  `isDecidableEqDiophantine_of_isDecidable_completeTheory`,
  `isUndecidable_completeTheory_of_not_isDecidableDiophantine`,
  `isUndecidable_completeTheory_of_not_isDecidableEqDiophantine`.
- Witnesses: `isDecidableDiophantine_punit`, `not_isDiophantineDefinable_empty_of_language_empty`,
  `exists_isDiophantineDefinable_and_not_isEqDiophantineDefinable_nat`.

## References

* Alexander Rybalov, *On the Diophantine problem related to power circuits*, arXiv:2601.00835
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder

/-! ### 1. Syntactic Atomic Formulas and Realization -/

/-- A syntactic atomic formula of a first-order language `L` in `n` bound variables (and no free
variables) is either a formal equality `t₁ = t₂` between `L`-terms or an `m`-ary relation symbol
`R` applied to an `m`-tuple of `L`-terms. -/
inductive Atom (L : Language) (n : ℕ)
  /-- Formal equality atomic formula `t₁ = t₂` between two `L`-terms in `n` bound variables. -/
  | equal (t₁ t₂ : L.Term (Empty ⊕ Fin n)) : Atom L n
  /-- Relation atomic formula `R(ts₀, …, ts_{m - 1})` in `n` bound variables. -/
  | rel {m : ℕ} (R : L.Relations m) (ts : Fin m → L.Term (Empty ⊕ Fin n)) : Atom L n

namespace Atom

section Syntax

variable {L : Language} {n : ℕ}

/-- Embeds a syntactic atomic formula `a : L.Atom n` as a bounded formula in
`L.BoundedFormula Empty n`. -/
def toBoundedFormula : L.Atom n → L.BoundedFormula Empty n
  | .equal t₁ t₂ => t₁.bdEqual t₂
  | .rel R ts => R.boundedFormula ts

theorem toBoundedFormula_def (a : L.Atom n) :
    a.toBoundedFormula =
      match a with | .equal t₁ t₂ => t₁.bdEqual t₂ | .rel R ts => R.boundedFormula ts := rfl

@[simp, grind =]
theorem toBoundedFormula_equal (t₁ t₂ : L.Term (Empty ⊕ Fin n)) :
    (Atom.equal t₁ t₂).toBoundedFormula = t₁.bdEqual t₂ := rfl

@[simp, grind =]
theorem toBoundedFormula_rel {m : ℕ} (R : L.Relations m) (ts : Fin m → L.Term (Empty ⊕ Fin n)) :
    (Atom.rel R ts).toBoundedFormula = R.boundedFormula ts := rfl

/-- Every syntactic `Atom` embeds as an atomic `BoundedFormula`. -/
theorem isAtomic_toBoundedFormula (a : L.Atom n) : a.toBoundedFormula.IsAtomic := by
  cases a with
  | equal t₁ t₂ => exact BoundedFormula.IsAtomic.equal t₁ t₂
  | rel R ts => exact BoundedFormula.IsAtomic.rel R ts

/-- Every atomic `L.BoundedFormula Empty n` lies in the range of `Atom.toBoundedFormula`. -/
theorem exists_atom_of_isAtomic {φ : L.BoundedFormula Empty n} (hφ : φ.IsAtomic) :
    ∃ a : L.Atom n, a.toBoundedFormula = φ := by
  cases hφ with
  | equal t₁ t₂ => exact ⟨.equal t₁ t₂, rfl⟩
  | rel R ts => exact ⟨.rel R ts, rfl⟩

/-- `Atom.toBoundedFormula` is injective on `L.Atom n`. -/
theorem toBoundedFormula_injective :
    Function.Injective (Atom.toBoundedFormula (L := L) (n := n)) := by
  intro a₁ a₂ h
  cases a₁ with
  | equal t₁ t₂ =>
    cases a₂ with
    | equal s₁ s₂ =>
      change BoundedFormula.equal t₁ t₂ = BoundedFormula.equal s₁ s₂ at h
      injection h with _ h₁ h₂; rw [h₁, h₂]
    | rel _ _ => cases h
  | rel R₁ ts₁ =>
    cases a₂ with
    | equal _ _ => cases h
    | rel R₂ ts₂ =>
      change BoundedFormula.rel R₁ ts₁ = BoundedFormula.rel R₂ ts₂ at h
      injection h with _ hm hR hts; subst hm; rw [eq_of_heq hR, eq_of_heq hts]

@[simp]
theorem toBoundedFormula_inj {a₁ a₂ : L.Atom n} :
    a₁.toBoundedFormula = a₂.toBoundedFormula ↔ a₁ = a₂ := toBoundedFormula_injective.eq_iff

/-- Simultaneously substitutes terms `f : Fin m → L.Term (Empty ⊕ Fin n)` for the `m` bound
variables of an atomic formula `a : L.Atom m`. -/
def relabelVars {m n : ℕ} (f : Fin m → L.Term (Empty ⊕ Fin n)) : L.Atom m → L.Atom n
  | .equal t₁ t₂ => .equal (t₁.subst (Sum.elim Empty.elim f)) (t₂.subst (Sum.elim Empty.elim f))
  | .rel R ts => .rel R fun i ↦ (ts i).subst (Sum.elim Empty.elim f)

theorem relabelVars_def {m n : ℕ} (f : Fin m → L.Term (Empty ⊕ Fin n)) (a : L.Atom m) :
    a.relabelVars f =
      match a with
      | .equal t₁ t₂ =>
        .equal (t₁.subst (Sum.elim Empty.elim f)) (t₂.subst (Sum.elim Empty.elim f))
      | .rel R ts => .rel R fun i ↦ (ts i).subst (Sum.elim Empty.elim f) := rfl

@[simp, grind =]
theorem relabelVars_equal {m n : ℕ} (f : Fin m → L.Term (Empty ⊕ Fin n))
    (t₁ t₂ : L.Term (Empty ⊕ Fin m)) :
    (Atom.equal t₁ t₂).relabelVars f =
      Atom.equal (t₁.subst (Sum.elim Empty.elim f)) (t₂.subst (Sum.elim Empty.elim f)) := rfl

@[simp, grind =]
theorem relabelVars_rel {m n p : ℕ} (f : Fin m → L.Term (Empty ⊕ Fin n))
    (R : L.Relations p) (ts : Fin p → L.Term (Empty ⊕ Fin m)) :
    (Atom.rel R ts).relabelVars f = Atom.rel R fun i ↦ (ts i).subst (Sum.elim Empty.elim f) := rfl

end Syntax

section Semantics

variable {L : Language} {n : ℕ}

/-- Semantic realization of a syntactic atomic formula `a : L.Atom n` in an `L`-structure `M`
under a bound-variable assignment `xs : Fin n → M`. -/
def Realize (M : Type*) [L.Structure M] (a : L.Atom n) (xs : Fin n → M) : Prop :=
  a.toBoundedFormula.Realize Empty.elim xs

theorem realize_def (M : Type*) [L.Structure M] (a : L.Atom n) (xs : Fin n → M) :
    a.Realize M xs = a.toBoundedFormula.Realize Empty.elim xs := rfl

@[simp, grind =]
theorem realize_equal (M : Type*) [L.Structure M] (t₁ t₂ : L.Term (Empty ⊕ Fin n))
    (xs : Fin n → M) :
    (Atom.equal t₁ t₂).Realize M xs ↔
      t₁.realize (Sum.elim Empty.elim xs) = t₂.realize (Sum.elim Empty.elim xs) := Iff.rfl

@[simp, grind =]
theorem realize_rel (M : Type*) [L.Structure M] {m : ℕ} (R : L.Relations m)
    (ts : Fin m → L.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (Atom.rel R ts).Realize M xs ↔
      Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim Empty.elim xs) := Iff.rfl

/-- Realizing `a.toBoundedFormula` at any `Empty → M` valuation agrees with `a.Realize M`. -/
theorem realize_toBoundedFormula {M : Type*} [L.Structure M] (a : L.Atom n)
    (v : Empty → M) (xs : Fin n → M) :
    a.toBoundedFormula.Realize v xs ↔ a.Realize M xs := by
  rw [Subsingleton.elim v Empty.elim]; rfl

private lemma realize_term_subst_empty {M : Type*} [L.Structure M] {m : ℕ}
    (f : Fin m → L.Term (Empty ⊕ Fin n)) (t : L.Term (Empty ⊕ Fin m)) (xs : Fin n → M) :
    (t.subst (Sum.elim Empty.elim f)).realize (Sum.elim Empty.elim xs) =
      t.realize (Sum.elim Empty.elim fun i ↦ (f i).realize (Sum.elim Empty.elim xs)) := by
  rw [Term.realize_subst]; congr 1; ext (e | _) <;> [exact e.elim; rfl]

@[simp, grind =]
theorem realize_relabelVars {m n : ℕ} (M : Type*) [L.Structure M]
    (f : Fin m → L.Term (Empty ⊕ Fin n)) (a : L.Atom m) (xs : Fin n → M) :
    (a.relabelVars f).Realize M xs ↔
      a.Realize M fun i ↦ (f i).realize (Sum.elim Empty.elim xs) := by
  cases a with
  | equal _ _ => simp only [relabelVars_equal, realize_equal, realize_term_subst_empty]
  | rel _ _ => simp only [relabelVars_rel, realize_rel, realize_term_subst_empty]

end Semantics

end Atom

/-! ### 2. Diophantine and Pure-Equational Definability over `L`-Structures -/

/-- A `k`-ary relation `R : Set (Fin k → M)` on an `L`-structure `M` is *Diophantine definable*
(positive-existential atomic definable) if there exist an auxiliary variable count `n : ℕ` and a
finite conjunction `S : List (L.Atom (k + n))` of atomic `L`-formulas whose existential projection
onto the first `k` coordinates equals `R`. -/
def IsDiophantineDefinable (L : Language) (M : Type*) [L.Structure M] {k : ℕ}
    (R : Set (Fin k → M)) : Prop :=
  ∃ (n : ℕ) (S : List (L.Atom (k + n))),
    ∀ a : Fin k → M, a ∈ R ↔ ∃ x : Fin n → M, ∀ α ∈ S, α.Realize M (Fin.append a x)

theorem isDiophantineDefinable_def (L : Language) (M : Type*) [L.Structure M] {k : ℕ}
    (R : Set (Fin k → M)) :
    L.IsDiophantineDefinable M R =
      (∃ (n : ℕ) (S : List (L.Atom (k + n))),
        ∀ a : Fin k → M, a ∈ R ↔ ∃ x : Fin n → M, ∀ α ∈ S, α.Realize M (Fin.append a x)) := rfl

/-- A `k`-ary relation `R : Set (Fin k → M)` on an `L`-structure `M` is *pure-equationally
Diophantine definable* if it is the existential projection of a finite system of formal `L`-term
equations `t₁ = t₂` without relation symbols. -/
def IsEqDiophantineDefinable (L : Language) (M : Type*) [L.Structure M] {k : ℕ}
    (R : Set (Fin k → M)) : Prop :=
  ∃ (n : ℕ) (S : List (L.Term (Empty ⊕ Fin (k + n)) × L.Term (Empty ⊕ Fin (k + n)))),
    ∀ a : Fin k → M, a ∈ R ↔ ∃ x : Fin n → M, ∀ eq ∈ S,
      eq.1.realize (Sum.elim Empty.elim (Fin.append a x)) =
        eq.2.realize (Sum.elim Empty.elim (Fin.append a x))

theorem isEqDiophantineDefinable_def (L : Language) (M : Type*) [L.Structure M] {k : ℕ}
    (R : Set (Fin k → M)) :
    L.IsEqDiophantineDefinable M R =
      (∃ (n : ℕ) (S : List (L.Term (Empty ⊕ Fin (k + n)) × L.Term (Empty ⊕ Fin (k + n)))),
        ∀ a : Fin k → M, a ∈ R ↔ ∃ x : Fin n → M, ∀ eq ∈ S,
          eq.1.realize (Sum.elim Empty.elim (Fin.append a x)) =
            eq.2.realize (Sum.elim Empty.elim (Fin.append a x))) := rfl

/-- The full `k`-ary relation `Set.univ` is pure-equationally Diophantine definable. -/
theorem isEqDiophantineDefinable_univ (L : Language) (M : Type*) [L.Structure M] (k : ℕ) :
    L.IsEqDiophantineDefinable M (Set.univ : Set (Fin k → M)) :=
  ⟨0, [], fun _ ↦ ⟨fun _ ↦ ⟨Fin.elim0, by simp⟩, fun _ ↦ Set.mem_univ _⟩⟩

/-- The locus of a formal `L`-term equation `t₁ = t₂` in `k` variables is pure-equationally
Diophantine definable. -/
theorem isEqDiophantineDefinable_equal {L : Language} (M : Type*) [L.Structure M] {k : ℕ}
    (t₁ t₂ : L.Term (Empty ⊕ Fin k)) :
    L.IsEqDiophantineDefinable M
      {a : Fin k → M |
        t₁.realize (Sum.elim Empty.elim a) = t₂.realize (Sum.elim Empty.elim a)} := by
  refine ⟨0, [(t₁, t₂)], fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, List.mem_singleton, forall_eq]
  refine ⟨fun h ↦ ⟨Fin.elim0, by simpa only [Fin.append_elim0, Fin.cast_refl, Function.comp_id]⟩,
    fun ⟨x, hx⟩ ↦ ?_⟩
  rwa [Subsingleton.elim x Fin.elim0, Fin.append_elim0, Fin.cast_refl, Function.comp_id] at hx

/-- The locus of an atomic relation `r(ts₀, …, ts_{m - 1})` in `k` variables is Diophantine
definable. -/
theorem isDiophantineDefinable_rel {L : Language} (M : Type*) [L.Structure M] {k m : ℕ}
    (r : L.Relations m) (ts : Fin m → L.Term (Empty ⊕ Fin k)) :
    L.IsDiophantineDefinable M
      {a : Fin k → M | Structure.RelMap r fun i ↦ (ts i).realize (Sum.elim Empty.elim a)} := by
  refine ⟨0, [Atom.rel r ts], fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, List.mem_singleton, forall_eq, Atom.realize_rel]
  refine ⟨fun h ↦ ⟨Fin.elim0, by simpa only [Fin.append_elim0, Fin.cast_refl, Function.comp_id]⟩,
    fun ⟨x, hx⟩ ↦ ?_⟩
  rwa [Subsingleton.elim x Fin.elim0, Fin.append_elim0, Fin.cast_refl, Function.comp_id] at hx

section DefinabilityClosure

variable {L : Language} {M : Type*} [L.Structure M]

@[grind =]
theorem isDiophantineDefinable_iff {k : ℕ} {R : Set (Fin k → M)} :
    L.IsDiophantineDefinable M R ↔
      ∃ (n : ℕ) (S : List (L.Atom (k + n))),
        ∀ a : Fin k → M, a ∈ R ↔ ∃ x : Fin n → M, ∀ α ∈ S, α.Realize M (Fin.append a x) :=
  Iff.rfl

/-- Extensional congruence for `IsDiophantineDefinable`. -/
theorem IsDiophantineDefinable.congr {k : ℕ} {R₁ R₂ : Set (Fin k → M)}
    (h : L.IsDiophantineDefinable M R₁) (hEq : ∀ a : Fin k → M, a ∈ R₁ ↔ a ∈ R₂) :
    L.IsDiophantineDefinable M R₂ :=
  let ⟨n, S, hS⟩ := h; ⟨n, S, fun a ↦ (hEq a).symm.trans (hS a)⟩

/-- Pointwise equivalence of relations preserves `IsDiophantineDefinable`. -/
theorem isDiophantineDefinable_congr {k : ℕ} {R₁ R₂ : Set (Fin k → M)}
    (hEq : ∀ a : Fin k → M, a ∈ R₁ ↔ a ∈ R₂) :
    L.IsDiophantineDefinable M R₁ ↔ L.IsDiophantineDefinable M R₂ :=
  ⟨fun h ↦ h.congr hEq, fun h ↦ h.congr fun a ↦ (hEq a).symm⟩

@[grind =]
theorem isEqDiophantineDefinable_iff {k : ℕ} {R : Set (Fin k → M)} :
    L.IsEqDiophantineDefinable M R ↔
      ∃ (n : ℕ) (S : List (L.Term (Empty ⊕ Fin (k + n)) × L.Term (Empty ⊕ Fin (k + n)))),
        ∀ a : Fin k → M, a ∈ R ↔ ∃ x : Fin n → M, ∀ eq ∈ S,
          eq.1.realize (Sum.elim Empty.elim (Fin.append a x)) =
            eq.2.realize (Sum.elim Empty.elim (Fin.append a x)) := Iff.rfl

/-- Extensional congruence for `IsEqDiophantineDefinable`. -/
theorem IsEqDiophantineDefinable.congr {k : ℕ} {R₁ R₂ : Set (Fin k → M)}
    (h : L.IsEqDiophantineDefinable M R₁) (hEq : ∀ a : Fin k → M, a ∈ R₁ ↔ a ∈ R₂) :
    L.IsEqDiophantineDefinable M R₂ :=
  let ⟨n, S, hS⟩ := h; ⟨n, S, fun a ↦ (hEq a).symm.trans (hS a)⟩

/-- Pointwise equivalence of relations preserves `IsEqDiophantineDefinable`. -/
theorem isEqDiophantineDefinable_congr {k : ℕ} {R₁ R₂ : Set (Fin k → M)}
    (hEq : ∀ a : Fin k → M, a ∈ R₁ ↔ a ∈ R₂) :
    L.IsEqDiophantineDefinable M R₁ ↔ L.IsEqDiophantineDefinable M R₂ :=
  ⟨fun h ↦ h.congr hEq, fun h ↦ h.congr fun a ↦ (hEq a).symm⟩

/-- Every pure-equationally Diophantine definable relation is Diophantine definable. -/
theorem IsEqDiophantineDefinable.isDiophantineDefinable {k : ℕ} {R : Set (Fin k → M)}
    (h : L.IsEqDiophantineDefinable M R) : L.IsDiophantineDefinable M R := by
  obtain ⟨n, S, hS⟩ := h
  refine ⟨n, S.map fun eq ↦ Atom.equal eq.1 eq.2, fun a ↦ (hS a).trans (exists_congr fun x ↦ ?_)⟩
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Atom.realize_equal]

/-- Over an algebraic language `[L.IsAlgebraic]`, every Diophantine definable relation is
pure-equationally Diophantine definable. -/
theorem IsDiophantineDefinable.isEqDiophantineDefinable [L.IsAlgebraic] {k : ℕ}
    {R : Set (Fin k → M)} (h : L.IsDiophantineDefinable M R) :
    L.IsEqDiophantineDefinable M R := by
  obtain ⟨n, S, hS⟩ := h
  let toEq : L.Atom (k + n) → L.Term (Empty ⊕ Fin (k + n)) × L.Term (Empty ⊕ Fin (k + n))
    | .equal t₁ t₂ => (t₁, t₂) | .rel r _ => IsEmpty.elim inferInstance r
  refine ⟨n, S.map toEq, fun a ↦ (hS a).trans (exists_congr fun x ↦ ?_)⟩
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun α _ ↦ by cases α with
    | equal _ _ => rfl | rel r _ => exact IsEmpty.elim inferInstance r

/-- Over an algebraic language `[L.IsAlgebraic]`, pure-equational and general Diophantine
definability coincide. -/
theorem isEqDiophantineDefinable_iff_isDiophantineDefinable [L.IsAlgebraic] {k : ℕ}
    {R : Set (Fin k → M)} : L.IsEqDiophantineDefinable M R ↔ L.IsDiophantineDefinable M R :=
  ⟨IsEqDiophantineDefinable.isDiophantineDefinable,
    IsDiophantineDefinable.isEqDiophantineDefinable⟩

private def embedLeftIdx (k n₁ n₂ : ℕ) : Fin (k + n₁) → Fin (k + (n₁ + n₂)) :=
  Fin.addCases (Fin.castAdd (n₁ + n₂)) fun j ↦ Fin.natAdd k (Fin.castAdd n₂ j)

private def embedRightIdx (k n₁ n₂ : ℕ) : Fin (k + n₂) → Fin (k + (n₁ + n₂)) :=
  Fin.addCases (Fin.castAdd (n₁ + n₂)) fun j ↦ Fin.natAdd k (Fin.natAdd n₁ j)

private lemma append_comp_embedLeftIdx {α : Type*} {k n₁ n₂ : ℕ} (a : Fin k → α)
    (x₁ : Fin n₁ → α) (x₂ : Fin n₂ → α) :
    Fin.append a (Fin.append x₁ x₂) ∘ embedLeftIdx k n₁ n₂ = Fin.append a x₁ := by
  ext i; exact Fin.addCases (fun _ ↦ by simp [embedLeftIdx]) (fun _ ↦ by simp [embedLeftIdx]) i

private lemma append_comp_embedRightIdx {α : Type*} {k n₁ n₂ : ℕ} (a : Fin k → α)
    (x₁ : Fin n₁ → α) (x₂ : Fin n₂ → α) :
    Fin.append a (Fin.append x₁ x₂) ∘ embedRightIdx k n₁ n₂ = Fin.append a x₂ := by
  ext i; exact Fin.addCases (fun _ ↦ by simp [embedRightIdx]) (fun _ ↦ by simp [embedRightIdx]) i

private lemma realize_term_relabel_vars {m n : ℕ} (g : Fin m → Fin n)
    (t : L.Term (Empty ⊕ Fin m)) (xs : Fin n → M) :
    (t.relabel (Sum.map id g)).realize (Sum.elim Empty.elim xs) =
      t.realize (Sum.elim Empty.elim (xs ∘ g)) := by
  rw [Term.realize_relabel]; congr 1; ext (e | _) <;> [exact e.elim; rfl]

/-- Diophantine definability is closed under binary intersection `R₁ ∩ R₂`. -/
theorem IsDiophantineDefinable.inter {k : ℕ} {R₁ R₂ : Set (Fin k → M)}
    (h₁ : L.IsDiophantineDefinable M R₁) (h₂ : L.IsDiophantineDefinable M R₂) :
    L.IsDiophantineDefinable M (R₁ ∩ R₂) := by
  obtain ⟨n₁, S₁, hS₁⟩ := h₁; obtain ⟨n₂, S₂, hS₂⟩ := h₂
  let f₁ : Fin (k + n₁) → L.Term (Empty ⊕ Fin (k + (n₁ + n₂))) := fun i ↦ &(embedLeftIdx k n₁ n₂ i)
  let f₂ : Fin (k + n₂) → L.Term (Empty ⊕ Fin (k + (n₁ + n₂))) := fun i ↦ &(embedRightIdx k n₁ n₂ i)
  refine ⟨n₁ + n₂, S₁.map (Atom.relabelVars f₁) ++ S₂.map (Atom.relabelVars f₂), fun a ↦ ?_⟩
  rw [Set.mem_inter_iff, hS₁ a, hS₂ a]; constructor
  · rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩; refine ⟨Fin.append x₁ x₂, ?_⟩
    simp only [List.mem_append, List.mem_map]; rintro _ (⟨α, hα, rfl⟩ | ⟨β, hβ, rfl⟩)
    · rw [Atom.realize_relabelVars]
      simpa only [f₁, Function.comp_apply, Term.realize_var, Sum.elim_inr, ← Function.comp_def,
        append_comp_embedLeftIdx] using hx₁ α hα
    · rw [Atom.realize_relabelVars]
      simpa only [f₂, Function.comp_apply, Term.realize_var, Sum.elim_inr, ← Function.comp_def,
        append_comp_embedRightIdx] using hx₂ β hβ
  · rintro ⟨x, hx⟩; rw [← Fin.append_castAdd_natAdd (f := x)] at hx
    refine ⟨⟨fun j ↦ x (Fin.castAdd n₂ j), fun α hα ↦ ?_⟩,
      ⟨fun j ↦ x (Fin.natAdd n₁ j), fun β hβ ↦ ?_⟩⟩
    · have h := hx (α.relabelVars f₁) (List.mem_append_left _ (List.mem_map_of_mem hα))
      rw [Atom.realize_relabelVars] at h
      simpa only [f₁, Function.comp_apply, Term.realize_var, Sum.elim_inr, ← Function.comp_def,
        append_comp_embedLeftIdx] using h
    · have h := hx (β.relabelVars f₂) (List.mem_append_right _ (List.mem_map_of_mem hβ))
      rw [Atom.realize_relabelVars] at h
      simpa only [f₂, Function.comp_apply, Term.realize_var, Sum.elim_inr, ← Function.comp_def,
        append_comp_embedRightIdx] using h

/-- Pure-equational Diophantine definability is closed under binary intersection `R₁ ∩ R₂`. -/
theorem IsEqDiophantineDefinable.inter {k : ℕ} {R₁ R₂ : Set (Fin k → M)}
    (h₁ : L.IsEqDiophantineDefinable M R₁) (h₂ : L.IsEqDiophantineDefinable M R₂) :
    L.IsEqDiophantineDefinable M (R₁ ∩ R₂) := by
  obtain ⟨n₁, S₁, hS₁⟩ := h₁; obtain ⟨n₂, S₂, hS₂⟩ := h₂
  let g₁ := embedLeftIdx k n₁ n₂; let g₂ := embedRightIdx k n₁ n₂
  refine ⟨n₁ + n₂,
    (S₁.map fun p ↦ (p.1.relabel (Sum.map id g₁), p.2.relabel (Sum.map id g₁))) ++
      (S₂.map fun p ↦ (p.1.relabel (Sum.map id g₂), p.2.relabel (Sum.map id g₂))), fun a ↦ ?_⟩
  rw [Set.mem_inter_iff, hS₁ a, hS₂ a]; constructor
  · rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩; refine ⟨Fin.append x₁ x₂, ?_⟩
    simp only [List.mem_append, List.mem_map]; rintro _ (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩)
    · simpa only [g₁, realize_term_relabel_vars, append_comp_embedLeftIdx] using hx₁ p hp
    · simpa only [g₂, realize_term_relabel_vars, append_comp_embedRightIdx] using hx₂ q hq
  · rintro ⟨x, hx⟩; rw [← Fin.append_castAdd_natAdd (f := x)] at hx
    refine ⟨⟨fun j ↦ x (Fin.castAdd n₂ j), fun p hp ↦ ?_⟩,
      ⟨fun j ↦ x (Fin.natAdd n₁ j), fun q hq ↦ ?_⟩⟩
    · have h := hx (p.1.relabel (Sum.map id g₁), p.2.relabel (Sum.map id g₁))
        (List.mem_append_left _ (List.mem_map_of_mem hp))
      simpa only [g₁, realize_term_relabel_vars, append_comp_embedLeftIdx] using h
    · have h := hx (q.1.relabel (Sum.map id g₂), q.2.relabel (Sum.map id g₂))
        (List.mem_append_right _ (List.mem_map_of_mem hq))
      simpa only [g₂, realize_term_relabel_vars, append_comp_embedRightIdx] using h

private def preimageSubstTerms {m k : ℕ} (n : ℕ)
    (ts : Fin m → L.Term (Empty ⊕ Fin k)) : Fin (m + n) → L.Term (Empty ⊕ Fin (k + n)) :=
  Fin.addCases (fun i ↦ (ts i).relabel (Sum.map id (Fin.castAdd n))) fun j ↦ &(Fin.natAdd k j)

private lemma realize_preimageSubstTerms {m k n : ℕ} (ts : Fin m → L.Term (Empty ⊕ Fin k))
    (a : Fin k → M) (x : Fin n → M) :
    (fun u ↦ (preimageSubstTerms n ts u).realize (Sum.elim Empty.elim (Fin.append a x))) =
      Fin.append (fun i ↦ (ts i).realize (Sum.elim Empty.elim a)) x := by
  ext u; refine Fin.addCases (fun i ↦ ?_) (fun _ ↦ by simp [preimageSubstTerms]) u
  simp only [preimageSubstTerms, Fin.addCases_left, realize_term_relabel_vars, Fin.append_left]
  congr 1; ext (e | _) <;> [exact e.elim; simp]

/-- Diophantine definability is closed under preimage by a tuple of `L`-terms
`ts : Fin m → L.Term (Empty ⊕ Fin k)`. -/
theorem IsDiophantineDefinable.preimage_terms {m k : ℕ} {R : Set (Fin m → M)}
    (hR : L.IsDiophantineDefinable M R) (ts : Fin m → L.Term (Empty ⊕ Fin k)) :
    L.IsDiophantineDefinable M
      {a : Fin k → M | (fun i ↦ (ts i).realize (Sum.elim Empty.elim a)) ∈ R} := by
  obtain ⟨n, S, hS⟩ := hR
  refine ⟨n, S.map (Atom.relabelVars (preimageSubstTerms n ts)), fun a ↦ ?_⟩
  rw [Set.mem_ofPred_eq, hS]; refine exists_congr fun x ↦ ?_
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Atom.realize_relabelVars, realize_preimageSubstTerms]

/-- Pure-equational Diophantine definability is closed under preimage by a tuple of `L`-terms
`ts : Fin m → L.Term (Empty ⊕ Fin k)`. -/
theorem IsEqDiophantineDefinable.preimage_terms {m k : ℕ} {R : Set (Fin m → M)}
    (hR : L.IsEqDiophantineDefinable M R) (ts : Fin m → L.Term (Empty ⊕ Fin k)) :
    L.IsEqDiophantineDefinable M
      {a : Fin k → M | (fun i ↦ (ts i).realize (Sum.elim Empty.elim a)) ∈ R} := by
  obtain ⟨n, S, hS⟩ := hR; let sub := Sum.elim Empty.elim (preimageSubstTerms n ts)
  refine ⟨n, S.map fun eq ↦ (eq.1.subst sub, eq.2.subst sub), fun a ↦ ?_⟩
  rw [Set.mem_ofPred_eq, hS]; refine exists_congr fun x ↦ ?_
  simp only [sub, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Atom.realize_term_subst_empty, realize_preimageSubstTerms]

/-- Diophantine definability is closed under existential projection along `Fin.append` of the last
`m` coordinates. -/
theorem IsDiophantineDefinable.proj_append {k m : ℕ} {R : Set (Fin (k + m) → M)}
    (hR : L.IsDiophantineDefinable M R) :
    L.IsDiophantineDefinable M {a : Fin k → M | ∃ y : Fin m → M, Fin.append a y ∈ R} := by
  obtain ⟨n, S, hS⟩ := hR
  let f : Fin (k + m + n) → L.Term (Empty ⊕ Fin (k + (m + n))) :=
    fun i ↦ &(Fin.cast (Nat.add_assoc k m n) i)
  refine ⟨m + n, S.map (Atom.relabelVars f), fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, hS, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Atom.realize_relabelVars]
  refine ⟨fun ⟨y, x, hx⟩ ↦ ⟨Fin.append y x, fun α hα ↦ ?_⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  · simpa only [f, Function.comp_apply, Term.realize_var, Sum.elim_inr, ← Function.comp_def,
      ← Fin.append_assoc] using hx α hα
  · rw [← Fin.append_castAdd_natAdd (f := w)] at hw
    refine ⟨fun i ↦ w (Fin.castAdd n i), fun j ↦ w (Fin.natAdd m j), fun α hα ↦ ?_⟩
    simpa only [f, Function.comp_apply, Term.realize_var, Sum.elim_inr, ← Function.comp_def,
      ← Fin.append_assoc] using hw α hα

/-- Pure-equational Diophantine definability is closed under existential projection along
`Fin.append` of the last `m` coordinates. -/
theorem IsEqDiophantineDefinable.proj_append {k m : ℕ} {R : Set (Fin (k + m) → M)}
    (hR : L.IsEqDiophantineDefinable M R) :
    L.IsEqDiophantineDefinable M {a : Fin k → M | ∃ y : Fin m → M, Fin.append a y ∈ R} := by
  obtain ⟨n, S, hS⟩ := hR
  let g : Fin (k + m + n) → Fin (k + (m + n)) := Fin.cast (Nat.add_assoc k m n)
  refine ⟨m + n,
    S.map fun p ↦ (p.1.relabel (Sum.map id g), p.2.relabel (Sum.map id g)), fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, hS, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, realize_term_relabel_vars]
  refine ⟨fun ⟨y, x, hx⟩ ↦ ⟨Fin.append y x, fun eq heq ↦ ?_⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  · simpa only [g, ← Fin.append_assoc] using hx eq heq
  · rw [← Fin.append_castAdd_natAdd (f := w)] at hw
    refine ⟨fun i ↦ w (Fin.castAdd n i), fun j ↦ w (Fin.natAdd m j), fun eq heq ↦ ?_⟩
    simpa only [g, ← Fin.append_assoc] using hw eq heq

/-- Diophantine definability is closed under existential projection of the last coordinate along
`Fin.snoc`. -/
theorem IsDiophantineDefinable.proj_last {k : ℕ} {R : Set (Fin (k + 1) → M)}
    (hR : L.IsDiophantineDefinable M R) :
    L.IsDiophantineDefinable M {a : Fin k → M | ∃ z : M, Fin.snoc a z ∈ R} :=
  hR.proj_append.congr fun a ↦
    ⟨fun ⟨y, hy⟩ ↦ ⟨y 0, Fin.append_right_eq_snoc a y ▸ hy⟩,
      fun ⟨z, hz⟩ ↦ ⟨Fin.cons z Fin.elim0, Fin.snoc_eq_append a z ▸ hz⟩⟩

/-- Pure-equational Diophantine definability is closed under existential projection of the last
coordinate along `Fin.snoc`. -/
theorem IsEqDiophantineDefinable.proj_last {k : ℕ} {R : Set (Fin (k + 1) → M)}
    (hR : L.IsEqDiophantineDefinable M R) :
    L.IsEqDiophantineDefinable M {a : Fin k → M | ∃ z : M, Fin.snoc a z ∈ R} :=
  hR.proj_append.congr fun a ↦
    ⟨fun ⟨y, hy⟩ ↦ ⟨y 0, Fin.append_right_eq_snoc a y ▸ hy⟩,
      fun ⟨z, hz⟩ ↦ ⟨Fin.cons z Fin.elim0, Fin.snoc_eq_append a z ▸ hz⟩⟩

end DefinabilityClosure

/-- The full `k`-ary relation `Set.univ` is Diophantine definable. -/
theorem isDiophantineDefinable_univ (L : Language) (M : Type*) [L.Structure M] (k : ℕ) :
    L.IsDiophantineDefinable M (Set.univ : Set (Fin k → M)) :=
  (isEqDiophantineDefinable_univ L M k).isDiophantineDefinable

/-- The locus of a formal `L`-term equation `t₁ = t₂` in `k` variables is Diophantine definable. -/
theorem isDiophantineDefinable_equal {L : Language} (M : Type*) [L.Structure M] {k : ℕ}
    (t₁ t₂ : L.Term (Empty ⊕ Fin k)) :
    L.IsDiophantineDefinable M
      {a : Fin k → M | t₁.realize (Sum.elim Empty.elim a) = t₂.realize (Sum.elim Empty.elim a)} :=
  (isEqDiophantineDefinable_equal M t₁ t₂).isDiophantineDefinable

/-! ### 3. Effective Gödel Coding and Decidability of the Diophantine Problem -/

section SentenceCompilation

/-- Compiles a finite system `S : List (L.Atom n)` of syntactic atomic `L`-formulas in `n` bound
variables into the existential `L`-sentence `∃ x₀ … ∃ x_{n - 1}, ⋀_{a ∈ S} a(x)`. -/
def diophantineSentence {L : Language} {n : ℕ} (S : List (L.Atom n)) : L.Sentence :=
  ((S.map Atom.toBoundedFormula).foldr (· ⊓ ·) ⊤).exs

theorem diophantineSentence_def {L : Language} {n : ℕ} (S : List (L.Atom n)) :
    diophantineSentence S = ((S.map Atom.toBoundedFormula).foldr (· ⊓ ·) ⊤).exs := rfl

/-- An `L`-structure `M` satisfies `diophantineSentence S` iff `S` admits a satisfying assignment
`x : Fin n → M`. -/
theorem realize_diophantineSentence {L : Language} (M : Type*) [L.Structure M] {n : ℕ}
    (S : List (L.Atom n)) :
    M ⊨ diophantineSentence S ↔ ∃ x : Fin n → M, ∀ a ∈ S, a.Realize M x := by
  change ((S.map Atom.toBoundedFormula).foldr (· ⊓ ·) ⊤).exs.Realize (default : Empty → M) ↔ _
  rw [BoundedFormula.realize_exs]; refine exists_congr fun x ↦ ?_
  simp only [BoundedFormula.realize_foldr_inf, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Atom.realize_toBoundedFormula]

end SentenceCompilation

section EffectiveCoding

variable {L : Language.{0, 0}} [ComputableLanguage L]

/-- Gödel encoding of syntactic atomic formulas `L.Atom n` over a computable language `L`, induced
by `encodeBoundedFormula` along `Atom.toBoundedFormula`. -/
def encodeAtom {n : ℕ} (a : L.Atom n) : ℕ := encodeBoundedFormula a.toBoundedFormula

theorem encodeAtom_def {n : ℕ} (a : L.Atom n) :
    encodeAtom a = encodeBoundedFormula a.toBoundedFormula := rfl

@[simp, grind =]
theorem encodeAtom_equal {n : ℕ} (t₁ t₂ : L.Term (Empty ⊕ Fin n)) :
    encodeAtom (Atom.equal t₁ t₂) = equalCode (encodeTerm t₁) (encodeTerm t₂) := rfl

@[simp, grind =]
theorem encodeAtom_rel {n m : ℕ} (R : L.Relations m) (ts : Fin m → L.Term (Empty ⊕ Fin n)) :
    encodeAtom (Atom.rel R ts) = relCode m (ComputableLanguage.encodeRel R)
      (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts i))) := rfl

/-- `encodeAtom` is injective on `L.Atom n` at every variable bound `n`. -/
theorem encodeAtom_injective {n : ℕ} : Function.Injective (encodeAtom (L := L) (n := n)) :=
  encodeBoundedFormula_injective.comp Atom.toBoundedFormula_injective

@[simp]
theorem encodeAtom_inj {n : ℕ} {a₁ a₂ : L.Atom n} : encodeAtom a₁ = encodeAtom a₂ ↔ a₁ = a₂ :=
  encodeAtom_injective.eq_iff

end EffectiveCoding

/-- Syntactic validity predicate asserting that `c` is the Gödel code of a valid atomic formula in
`L.Atom n`. -/
def isAtomCode (L : Language.{0, 0}) [ComputableLanguage L] (n c : ℕ) : Prop :=
  ∃ a : L.Atom n, encodeAtom a = c

theorem isAtomCode_def (L : Language.{0, 0}) [ComputableLanguage L] (n c : ℕ) :
    isAtomCode L n c = (∃ a : L.Atom n, encodeAtom a = c) := rfl

@[simp, grind =]
theorem isAtomCode_iff {L : Language.{0, 0}} [ComputableLanguage L] (n c : ℕ) :
    isAtomCode L n c ↔ ∃ a : L.Atom n, encodeAtom a = c := Iff.rfl

private lemma isAtomCode_iff_boundedFormulaCode_tag (L : Language.{0, 0}) [ComputableLanguage L]
    (n c : ℕ) :
    isAtomCode L n c ↔ isBoundedFormulaCode L n c ∧ (c.unpair.1 = 1 ∨ c.unpair.1 = 2) := by
  rw [isAtomCode_iff, isBoundedFormulaCode_iff]; constructor
  · rintro ⟨a, rfl⟩; refine ⟨⟨a.toBoundedFormula, rfl⟩, ?_⟩
    cases a with
    | equal _ _ => rw [encodeAtom_equal, equalCode_def, Nat.unpair_pair]; exact Or.inl rfl
    | rel _ _ => rw [encodeAtom_rel, relCode_def, Nat.unpair_pair]; exact Or.inr rfl
  · rintro ⟨⟨φ, rfl⟩, htag⟩
    cases φ with
    | falsum => rw [encodeBoundedFormula_falsum, falsumCode_def, Nat.unpair_pair] at htag; omega
    | equal t₁ t₂ => exact ⟨.equal t₁ t₂, rfl⟩
    | rel R ts => exact ⟨.rel R ts, rfl⟩
    | imp _ _ => rw [encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair] at htag; omega
    | all _ => rw [encodeBoundedFormula_all, allCode_def, Nat.unpair_pair] at htag; omega

private lemma computablePred_and' {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∧ q a := by
  classical
  exact Computable.computablePred <|
    (Primrec.and.to_comp.comp hp.decide hq.decide).of_eq fun _ ↦ by simp

private lemma computablePred_comp' {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) := by
  classical exact Computable.computablePred (hp.decide.comp hf)

/-- Atomic-formula syntactic validity `(n, c) ↦ isAtomCode L n c` is computable over every
computable language `L`. -/
theorem computablePred_isAtomCode (L : Language.{0, 0}) [ComputableLanguage L] :
    ComputablePred fun p : ℕ × ℕ ↦ isAtomCode L p.1 p.2 := by
  have htagPrim : Primrec fun p : ℕ × ℕ ↦
      decide (p.2.unpair.1 = 1) || decide (p.2.unpair.1 = 2) := by
    have hu : Primrec fun p : ℕ × ℕ ↦ p.2.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
    exact Primrec.or.comp (Primrec.eq.decide.comp hu (Primrec.const 1))
      (Primrec.eq.decide.comp hu (Primrec.const 2))
  have htag : ComputablePred fun p : ℕ × ℕ ↦ p.2.unpair.1 = 1 ∨ p.2.unpair.1 = 2 :=
    (Computable.computablePred (p := fun p : ℕ × ℕ ↦
        (decide (p.2.unpair.1 = 1) || decide (p.2.unpair.1 = 2)) = true)
      (htagPrim.to_comp.of_eq fun _ ↦ by simp)).of_eq fun _ ↦ by simp
  exact (computablePred_and' (computablePred_isBoundedFormulaCode L) htag).of_eq fun ⟨n, c⟩ ↦
    (isAtomCode_iff_boundedFormulaCode_tag L n c).symm

/-- Predicate of Gödel codes of solvable finite systems of atomic `L`-formulas over an
`L`-structure `M`. -/
def diophantineSystemCodes (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : ℕ → Prop :=
  fun c ↦ ∃ (n : ℕ) (S : List (L.Atom n)),
    (∃ x : Fin n → M, ∀ a ∈ S, a.Realize M x) ∧ Encodable.encode (n, S.map encodeAtom) = c

theorem diophantineSystemCodes_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] :
    L.diophantineSystemCodes M = fun c ↦ ∃ (n : ℕ) (S : List (L.Atom n)),
      (∃ x : Fin n → M, ∀ a ∈ S, a.Realize M x) ∧ Encodable.encode (n, S.map encodeAtom) = c := rfl

/-- The *Diophantine problem* (positive-existential atomic satisfiability problem) over an
`L`-structure `M` is *decidable* if `L.diophantineSystemCodes M` is a computable predicate. -/
def IsDecidableDiophantine (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : Prop := ComputablePred (L.diophantineSystemCodes M)

theorem isDecidableDiophantine_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] :
    L.IsDecidableDiophantine M = ComputablePred (L.diophantineSystemCodes M) := rfl

/-- Predicate of Gödel codes of solvable finite systems of formal `L`-term equations over an
`L`-structure `M`. -/
def eqDiophantineSystemCodes (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : ℕ → Prop :=
  fun c ↦ ∃ (n : ℕ) (S : List (L.Term (Empty ⊕ Fin n) × L.Term (Empty ⊕ Fin n))),
    (∃ x : Fin n → M, ∀ eq ∈ S,
      eq.1.realize (Sum.elim Empty.elim x) = eq.2.realize (Sum.elim Empty.elim x)) ∧
      Encodable.encode (n, S.map fun p ↦ (encodeTerm p.1, encodeTerm p.2)) = c

theorem eqDiophantineSystemCodes_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] :
    L.eqDiophantineSystemCodes M = fun c ↦
      ∃ (n : ℕ) (S : List (L.Term (Empty ⊕ Fin n) × L.Term (Empty ⊕ Fin n))),
        (∃ x : Fin n → M, ∀ eq ∈ S,
          eq.1.realize (Sum.elim Empty.elim x) = eq.2.realize (Sum.elim Empty.elim x)) ∧
          Encodable.encode (n, S.map fun p ↦ (encodeTerm p.1, encodeTerm p.2)) = c := rfl

/-- The *pure-equational Diophantine problem* over an `L`-structure `M` is *decidable* if
`L.eqDiophantineSystemCodes M` is a computable predicate. -/
def IsDecidableEqDiophantine (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : Prop := ComputablePred (L.eqDiophantineSystemCodes M)

theorem isDecidableEqDiophantine_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] :
    L.IsDecidableEqDiophantine M = ComputablePred (L.eqDiophantineSystemCodes M) := rfl

section SystemCodeAPIs
variable {L : Language.{0, 0}} [ComputableLanguage L] (M : Type*) [L.Structure M]

@[simp, grind =]
theorem diophantineSystemCodes_iff (c : ℕ) :
    L.diophantineSystemCodes M c ↔ ∃ (n : ℕ) (S : List (L.Atom n)),
      (∃ x : Fin n → M, ∀ a ∈ S, a.Realize M x) ∧ Encodable.encode (n, S.map encodeAtom) = c :=
  Iff.rfl

/-- An encoded atomic system `(n, S.map encodeAtom)` belongs to `L.diophantineSystemCodes M` iff
`S` is satisfiable in `M`. -/
theorem diophantineSystemCodes_encode_iff {n : ℕ} (S : List (L.Atom n)) :
    L.diophantineSystemCodes M (Encodable.encode (n, S.map encodeAtom)) ↔
      ∃ x : Fin n → M, ∀ a ∈ S, a.Realize M x := by
  rw [diophantineSystemCodes_iff]; refine ⟨?_, fun hx ↦ ⟨n, S, hx, rfl⟩⟩
  rintro ⟨n', S', hx', heq⟩
  obtain ⟨rfl, hmap⟩ := Prod.mk.inj (Encodable.encode_injective heq)
  obtain rfl : S' = S := List.map_injective_iff.mpr encodeAtom_injective hmap
  exact hx'

@[simp, grind =]
theorem isDecidableDiophantine_iff :
    L.IsDecidableDiophantine M ↔ ComputablePred (L.diophantineSystemCodes M) := Iff.rfl

@[simp, grind =]
theorem eqDiophantineSystemCodes_iff (c : ℕ) :
    L.eqDiophantineSystemCodes M c ↔
      ∃ (n : ℕ) (S : List (L.Term (Empty ⊕ Fin n) × L.Term (Empty ⊕ Fin n))),
        (∃ x : Fin n → M, ∀ eq ∈ S,
          eq.1.realize (Sum.elim Empty.elim x) = eq.2.realize (Sum.elim Empty.elim x)) ∧
          Encodable.encode (n, S.map fun p ↦ (encodeTerm p.1, encodeTerm p.2)) = c := Iff.rfl

/-- An encoded equational system `(n, S.map fun p ↦ (encodeTerm p.1, encodeTerm p.2))` belongs to
`L.eqDiophantineSystemCodes M` iff `S` has a solution in `M`. -/
theorem eqDiophantineSystemCodes_encode_iff {n : ℕ}
    (S : List (L.Term (Empty ⊕ Fin n) × L.Term (Empty ⊕ Fin n))) :
    L.eqDiophantineSystemCodes M
        (Encodable.encode (n, S.map fun p ↦ (encodeTerm p.1, encodeTerm p.2))) ↔
      ∃ x : Fin n → M, ∀ eq ∈ S,
        eq.1.realize (Sum.elim Empty.elim x) = eq.2.realize (Sum.elim Empty.elim x) := by
  rw [eqDiophantineSystemCodes_iff]; refine ⟨?_, fun hx ↦ ⟨n, S, hx, rfl⟩⟩
  rintro ⟨n', S', hx', heq⟩
  obtain ⟨rfl, hmap⟩ := Prod.mk.inj (Encodable.encode_injective heq)
  have hinj : Function.Injective
      (fun p : L.Term (Empty ⊕ Fin n') × L.Term (Empty ⊕ Fin n') ↦
        (encodeTerm p.1, encodeTerm p.2)) :=
    fun _ _ h ↦ Prod.ext (encodeTerm_injective (Prod.mk.inj h).1)
      (encodeTerm_injective (Prod.mk.inj h).2)
  obtain rfl : S' = S := List.map_injective_iff.mpr hinj hmap
  exact hx'

@[simp, grind =]
theorem isDecidableEqDiophantine_iff :
    L.IsDecidableEqDiophantine M ↔ ComputablePred (L.eqDiophantineSystemCodes M) := Iff.rfl

end SystemCodeAPIs

private lemma computablePred_forall_list {α β : Type*} [Primcodable α] [Primcodable β]
    {P : α × β → Prop} (hP : ComputablePred P) :
    ComputablePred fun q : α × List β ↦ ∀ b ∈ q.2, P (q.1, b) := by
  classical
  let step (a : α) (bs : List β) (i : ℕ) (acc : Bool) : Bool :=
    ((bs[i]?).map fun b ↦ decide (P (a, b))).getD true && acc
  have hstep : Computable₂ fun (q : α × List β) (p : ℕ × Bool) ↦ step q.1 q.2 p.1 p.2 := by
    have hget : Computable fun x : (α × List β) × (ℕ × Bool) ↦ x.1.2[x.2.1]? :=
      Computable.list_getElem?.comp (Computable.snd.comp Computable.fst)
        (Computable.fst.comp Computable.snd)
    have hmap := Computable.option_map hget
      (hP.decide.comp ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        Computable.snd)).to₂
    exact (Primrec.and.to_comp.comp (Computable.option_getD hmap (Computable.const true))
      (Computable.snd.comp Computable.snd)).to₂
  have hrec : Computable fun q : α × List β ↦
      Nat.rec (motive := fun _ ↦ Bool) true (step q.1 q.2) q.2.length :=
    Computable.nat_rec (Computable.list_length.comp Computable.snd) (Computable.const true) hstep
  have hiff : ∀ (a : α) (bs : List β) (k : ℕ),
      Nat.rec (motive := fun _ ↦ Bool) true (step a bs) k = true ↔
        ∀ i < k, ∀ b, bs[i]? = some b → P (a, b) := fun a bs k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [step, Bool.and_eq_true, ih]
      refine ⟨fun ⟨h1, h2⟩ i hi b hb ↦ ?_, fun h ↦ ⟨?_, fun i hi b hb ↦ h i (by omega) b hb⟩⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
        · exact h2 i hik b hb
        · rw [hb] at h1; simpa using h1
      · cases hb : bs[k]? <;> [rfl; simpa using h k (Nat.lt_succ_self k) _ hb]
  refine (Computable.computablePred (p := fun q : α × List β ↦
      Nat.rec (motive := fun _ ↦ Bool) true (step q.1 q.2) q.2.length = true)
    (hrec.of_eq fun _ ↦ by simp)).of_eq fun q ↦ ?_
  rw [hiff q.1 q.2 q.2.length]
  exact ⟨fun h b hb ↦ let ⟨i, hi, hbi⟩ := List.getElem_of_mem hb
      hbi ▸ h i hi _ (List.getElem?_eq_getElem hi),
    fun h _ _ b hb ↦ h b (List.mem_of_getElem? hb)⟩

private lemma computablePred_decoded_code {α : Type*} [Primcodable α] {Q : α → Prop}
    (hQ : ComputablePred Q) :
    ComputablePred fun c : ℕ ↦ ∃ a : α, Encodable.encode a = c ∧ Q a := by
  classical
  let chk (c : ℕ) (a : α) : Bool := decide (Encodable.encode a = c) && decide (Q a)
  have hinner : Computable fun p : ℕ × α ↦ chk p.1 p.2 :=
    Primrec.and.to_comp.comp
      (Primrec.eq.decide.to_comp.comp (Primrec.encode.to_comp.comp Computable.snd) Computable.fst)
      (hQ.decide.comp Computable.snd)
  have hdec : Computable fun c : ℕ ↦ ((Encodable.decode (α := α) c).map (chk c)).getD false :=
    Computable.option_getD
      (Computable.option_map Primrec.decode.to_comp
        (hinner.comp (Computable.fst.pair Computable.snd)).to₂) (Computable.const false)
  refine (Computable.computablePred (p := fun c : ℕ ↦
      ((Encodable.decode (α := α) c).map (chk c)).getD false = true)
    (hdec.of_eq fun _ ↦ by simp)).of_eq fun c ↦ ?_
  cases h : Encodable.decode (α := α) c with
  | none =>
    simp only [Option.map_none, Option.getD_none, Bool.false_eq_true, false_iff]
    rintro ⟨a, rfl, _⟩; simp [Encodable.encodek] at h
  | some a =>
    simp only [chk, Option.map_some, Option.getD_some, Bool.and_eq_true, decide_eq_true_iff]
    exact ⟨fun ⟨he, hq⟩ ↦ ⟨a, he, hq⟩, fun ⟨a', he', hq'⟩ ↦ by
      subst he'; rw [Encodable.encodek] at h; injection h with hEq; subst hEq; exact ⟨rfl, hq'⟩⟩

section EffectiveReductions

variable {L : Language.{0, 0}} [ComputableLanguage L]

private lemma exists_termPair_list {n : ℕ}
    {ps : List (ℕ × ℕ)} (hps : ∀ p ∈ ps, isTermCode L n p.1 ∧ isTermCode L n p.2) :
    ∃ S : List (L.Term (Empty ⊕ Fin n) × L.Term (Empty ⊕ Fin n)),
      S.map (fun q ↦ (encodeTerm q.1, encodeTerm q.2)) = ps := by
  induction ps with
  | nil => exact ⟨[], rfl⟩
  | cons p ps ih =>
    obtain ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ := hps p (List.mem_cons_self ..)
    obtain ⟨S', hS'⟩ := ih fun q hq ↦ hps q (List.mem_cons_of_mem p hq)
    exact ⟨(t₁, t₂) :: S', by simp [ht₁, ht₂, hS']⟩

private lemma exists_atom_list {n : ℕ} {cs : List ℕ} (hcs : ∀ c ∈ cs, isAtomCode L n c) :
    ∃ S : List (L.Atom n), S.map encodeAtom = cs := by
  induction cs with
  | nil => exact ⟨[], rfl⟩
  | cons c cs ih =>
    obtain ⟨a, rfl⟩ := hcs c (List.mem_cons_self ..)
    obtain ⟨S', hS'⟩ := ih fun d hd ↦ hcs d (List.mem_cons_of_mem _ hd)
    exact ⟨a :: S', by simp [hS']⟩

/-- Decidability of the general Diophantine problem implies decidability of the pure-equational
Diophantine problem over the same `L`-structure `M`. -/
theorem IsDecidableDiophantine.isDecidableEqDiophantine {M : Type*} [L.Structure M]
    (h : L.IsDecidableDiophantine M) : L.IsDecidableEqDiophantine M := by
  rw [isDecidableEqDiophantine_iff]; rw [isDecidableDiophantine_iff] at h
  have hPairValid : ComputablePred fun x : ℕ × (ℕ × ℕ) ↦
      isTermCode L x.1 x.2.1 ∧ isTermCode L x.1 x.2.2 :=
    computablePred_and'
      (computablePred_comp' (computablePred_isTermCode L)
        (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (computablePred_comp' (computablePred_isTermCode L)
        (Computable.fst.pair (Computable.snd.comp Computable.snd)))
  have hToAtomSys : Primrec fun q : ℕ × List (ℕ × ℕ) ↦
      Encodable.encode (q.1, q.2.map fun p ↦ equalCode p.1 p.2) :=
    Primrec.encode.comp (Primrec.fst.pair (Primrec.list_map Primrec.snd
      (primrec₂_equalCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂))
  have hQ := computablePred_and' (computablePred_forall_list hPairValid)
    (computablePred_comp' h hToAtomSys.to_comp)
  refine (computablePred_decoded_code hQ).of_eq fun c ↦ ?_
  have hmap : ∀ {n : ℕ} (S : List (L.Term (Empty ⊕ Fin n) × L.Term (Empty ⊕ Fin n))),
      (S.map fun p ↦ (encodeTerm p.1, encodeTerm p.2)).map (fun p ↦ equalCode p.1 p.2) =
        (S.map fun p ↦ Atom.equal p.1 p.2).map encodeAtom := fun _ ↦ by
    simp [List.map_map, Function.comp_def]
  rw [eqDiophantineSystemCodes_iff]; constructor
  · rintro ⟨⟨n, ps⟩, rfl, hps, hsys⟩
    dsimp only at hps hsys; obtain ⟨S, rfl⟩ := exists_termPair_list hps
    rw [hmap, diophantineSystemCodes_encode_iff] at hsys; refine ⟨n, S, ?_, rfl⟩
    simpa only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      Atom.realize_equal] using hsys
  · rintro ⟨n, S, hx, rfl⟩
    refine ⟨(n, S.map fun p ↦ (encodeTerm p.1, encodeTerm p.2)), rfl, ?_, ?_⟩
    · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        isTermCode_iff]
      exact fun p _ ↦ ⟨⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩
    · rw [hmap, diophantineSystemCodes_encode_iff]
      simpa only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        Atom.realize_equal] using hx

private lemma encodeBoundedFormula_exs_eq : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n),
    encodeBoundedFormula φ.exs = exCode^[n] (encodeBoundedFormula φ)
  | 0, _ => rfl
  | _ + 1, φ => by
    rw [BoundedFormula.exs, encodeBoundedFormula_exs_eq φ.ex, encodeBoundedFormula_ex,
      Function.iterate_succ_apply]

private lemma encodeSentence_diophantineSentence {n : ℕ} (S : List (L.Atom n)) :
    encodeSentence (diophantineSentence S) =
      exCode^[n] ((S.map encodeAtom).foldr andCode topCode) := by
  rw [encodeSentence_def, encodeFormula_def, diophantineSentence_def, encodeBoundedFormula_exs_eq]
  congr 1; induction S with
  | nil => exact encodeBoundedFormula_top
  | cons _ _ ih =>
    simp only [List.map_cons, List.foldr_cons, encodeBoundedFormula_inf, ih, encodeAtom_def]

/-- If the complete first-order theory `L.completeTheory M` of a nonempty `L`-structure `M` is
decidable, then the Diophantine problem over `M` is decidable. -/
theorem isDecidableDiophantine_of_isDecidable_completeTheory {M : Type*} [Nonempty M]
    [L.Structure M] (hT : (L.completeTheory M).IsDecidable) : L.IsDecidableDiophantine M := by
  rw [isDecidableDiophantine_iff]; rw [Theory.isDecidable_iff] at hT
  have hfold : Primrec fun q : ℕ × List ℕ ↦ q.2.foldr andCode topCode :=
    Primrec.list_foldr Primrec.snd (Primrec.const topCode)
      (primrec₂_andCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hsent : Primrec fun q : ℕ × List ℕ ↦ exCode^[q.1] (q.2.foldr andCode topCode) :=
    Primrec.nat_iterate Primrec.fst hfold (primrec_exCode.comp Primrec.snd).to₂
  have hQ := computablePred_and' (computablePred_forall_list (computablePred_isAtomCode L))
    (computablePred_comp' hT hsent.to_comp)
  refine (computablePred_decoded_code hQ).of_eq fun c ↦ ?_
  rw [diophantineSystemCodes_iff]
  have hclosed := Theory.completeTheory_isDeductivelyClosed (L := L) M
  constructor
  · rintro ⟨⟨n, cs⟩, rfl, hcs, hcon⟩
    dsimp only at hcs hcon; obtain ⟨S, rfl⟩ := exists_atom_list hcs
    rw [← encodeSentence_diophantineSentence, Theory.consequenceCodes_encodeSentence_iff,
      hclosed.models_iff_mem, Language.mem_completeTheory, realize_diophantineSentence] at hcon
    exact ⟨n, S, hcon, rfl⟩
  · rintro ⟨n, S, hx, rfl⟩
    refine ⟨(n, S.map encodeAtom), rfl, ?_, ?_⟩
    · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        isAtomCode_iff]
      exact fun a _ ↦ ⟨a, rfl⟩
    · rw [← encodeSentence_diophantineSentence, Theory.consequenceCodes_encodeSentence_iff,
        hclosed.models_iff_mem, Language.mem_completeTheory, realize_diophantineSentence]
      exact hx

/-- If the complete first-order theory `L.completeTheory M` of a nonempty `L`-structure `M` is
decidable, then the pure-equational Diophantine problem over `M` is decidable. -/
theorem isDecidableEqDiophantine_of_isDecidable_completeTheory {M : Type*} [Nonempty M]
    [L.Structure M] (hT : (L.completeTheory M).IsDecidable) : L.IsDecidableEqDiophantine M :=
  (isDecidableDiophantine_of_isDecidable_completeTheory hT).isDecidableEqDiophantine

/-- Contrapositive criterion: if the Diophantine problem over a nonempty `L`-structure `M` is not
decidable, then the complete first-order theory `L.completeTheory M` is undecidable. -/
theorem isUndecidable_completeTheory_of_not_isDecidableDiophantine {M : Type*} [Nonempty M]
    [L.Structure M] (h : ¬ L.IsDecidableDiophantine M) : (L.completeTheory M).IsUndecidable :=
  (Theory.isUndecidable_iff _).mpr fun hT ↦
    h (isDecidableDiophantine_of_isDecidable_completeTheory hT)

/-- Contrapositive criterion: if the pure-equational Diophantine problem over a nonempty
`L`-structure `M` is not decidable, then the complete first-order theory `L.completeTheory M` is
undecidable. -/
theorem isUndecidable_completeTheory_of_not_isDecidableEqDiophantine {M : Type*} [Nonempty M]
    [L.Structure M] (h : ¬ L.IsDecidableEqDiophantine M) : (L.completeTheory M).IsUndecidable :=
  (Theory.isUndecidable_iff _).mpr fun hT ↦
    h (isDecidableEqDiophantine_of_isDecidable_completeTheory hT)

end EffectiveReductions

/-! ### 4. Benchmark and Separation Witnesses -/

section Witnesses

/-- Positive decidability witness: the Diophantine problem over `PUnit` in `Language.empty` is
decidable. -/
theorem isDecidableDiophantine_punit :
    @IsDecidableDiophantine Language.empty instComputableLanguageEmpty PUnit.{1}
      Language.emptyStructure := by
  let _ : Language.empty.Structure PUnit.{1} := Language.emptyStructure
  exact isDecidableDiophantine_of_isDecidable_completeTheory Theory.isDecidable_completeTheory_punit

/-- Negative definability benchmark: over `Language.empty` on any nonempty carrier `M`, the empty
nullary relation `∅ : Set (Fin 0 → M)` is not Diophantine definable because every variable-only
equality system is satisfied by a constant tuple. -/
theorem not_isDiophantineDefinable_empty_of_language_empty (M : Type*) [Nonempty M] :
    ¬ @IsDiophantineDefinable Language.empty M Language.emptyStructure 0
        (∅ : Set (Fin 0 → M)) := by
  let _ : Language.empty.Structure M := Language.emptyStructure
  rintro ⟨n, S, hS⟩; obtain ⟨m₀⟩ := ‹Nonempty M›
  have hconst : ∀ {k : ℕ} (t : Language.empty.Term (Empty ⊕ Fin k)),
      t.realize (Sum.elim Empty.elim fun _ : Fin k ↦ m₀) = m₀ := fun t ↦ by
    cases t with
    | var v => rcases v with e | _ <;> [exact e.elim; rfl]
    | func f _ => exact f.elim
  have happ : Fin.append Fin.elim0 (fun _ : Fin n ↦ m₀) = fun _ : Fin (0 + n) ↦ m₀ := by
    ext i; exact Fin.addCases (fun j ↦ j.elim0) (fun _ ↦ by simp) i
  refine Set.notMem_empty Fin.elim0 ((hS Fin.elim0).mpr ⟨fun _ ↦ m₀, fun α _ ↦ ?_⟩)
  cases α with
  | equal t₁ t₂ => rw [Atom.realize_equal, happ, hconst, hconst]
  | rel r _ => exact r.elim

/-- Separation witness on the infinite carrier `ℕ` over `Language.order`: the binary order relation
`{a : Fin 2 → ℕ | a 0 ≤ a 1}` is Diophantine definable (`IsDiophantineDefinable`) via the relation
symbol `≤`, yet is not pure-equationally Diophantine definable (`IsEqDiophantineDefinable`) because
every `Language.order`-term is a bare variable invariant under permutations of `ℕ`. -/
theorem exists_isDiophantineDefinable_and_not_isEqDiophantineDefinable_nat :
    ∃ R : Set (Fin 2 → ℕ),
      @IsDiophantineDefinable Language.order ℕ (Language.orderStructure ℕ) 2 R ∧
        ¬ @IsEqDiophantineDefinable Language.order ℕ (Language.orderStructure ℕ) 2 R := by
  let _ : Language.order.Structure ℕ := Language.orderStructure ℕ
  refine ⟨{a : Fin 2 → ℕ | a 0 ≤ a 1}, ?_, ?_⟩
  · refine (isDiophantineDefinable_rel (L := Language.order) ℕ orderRel.le
      ![&0, &1]).congr fun a ↦ ?_
    change (@Structure.RelMap Language.order ℕ (Language.orderStructure ℕ) 2 orderRel.le
      fun i : Fin 2 ↦ (![(&0 : Language.order.Term (Empty ⊕ Fin 2)), &1] i).realize
        (Sum.elim Empty.elim a)) ↔ a 0 ≤ a 1
    have harg : (fun i : Fin 2 ↦
        (![(&0 : Language.order.Term (Empty ⊕ Fin 2)), &1] i).realize (Sum.elim Empty.elim a)) =
          a := by ext i; fin_cases i <;> rfl
    rw [harg]; rfl
  · rintro ⟨n, S, hS⟩
    let swap01 : ℕ → ℕ := fun k ↦ if k = 0 then 1 else if k = 1 then 0 else k
    have hterm : ∀ (t : Language.order.Term (Empty ⊕ Fin (2 + n))) (env : Fin (2 + n) → ℕ),
        t.realize (Sum.elim Empty.elim (swap01 ∘ env)) =
          swap01 (t.realize (Sum.elim Empty.elim env)) := fun t env ↦ by
      cases t with
      | var v => rcases v with e | _ <;> [exact e.elim; rfl]
      | func f _ => exact f.elim
    obtain ⟨x, hx⟩ := (hS ![0, 1]).mp (by simp)
    have happ : Fin.append (swap01 ∘ ![0, 1]) (swap01 ∘ x) = swap01 ∘ Fin.append ![0, 1] x := by
      ext i; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
    have h10 : (swap01 ∘ ![0, 1] : Fin 2 → ℕ) ∈ {a : Fin 2 → ℕ | a 0 ≤ a 1} :=
      (hS (swap01 ∘ ![0, 1])).mpr ⟨swap01 ∘ x, fun eq heq ↦ by
        rw [happ, hterm, hterm, hx eq heq]⟩
    simp [swap01] at h10

end Witnesses

end FirstOrder.Language
