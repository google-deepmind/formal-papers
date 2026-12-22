module

public import PaperLib.Computability.Halting.ShoenfieldSplitting
public import TauCeti.Computability.Hierarchy.Basic

import PaperLib.Computability.Halting.Completeness
import PaperLib.Computability.Primrec.NormalForm
import PaperLib.Computability.TuringDegree.Basic
import PaperLib.Computability.TuringDegree.DeltaTwo
import TauCeti.Computability.Enumeration.Code
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.RE

/-!
# Arithmetical Pointclass Completeness and $\Sigma^0_3$ Completeness of `Rec` and `Rsep`

This module introduces lightface and relativized many-one hardness and completeness
(`IsSigmaHard`, `IsSigmaComplete`, `IsPiHard`, `IsPiComplete`) for the arithmetical hierarchy
on arbitrary primitive-codable carriers, establishes universe-polymorphic reduction lifting,
complementation duality, and strict level separation against `Set.jump^[n + 1] Z`, and proves
$\Sigma^0_3$ completeness for two canonical index sets of partial recursive codes:

- `Nat.Partrec.Code.recSet` ($\mathrm{Rec}$), the index set of codes whose c.e. domain is
  computable (Rogers–Mostowski theorem);
- `Nat.Partrec.Code.rsepSet` ($\mathrm{Rsep}$), the index set of Cantor-encoded pairs of codes
  whose c.e. domains are computably separable (Soare Exercise 4.3.14), reduced from `recSet` via
  the uniform Shoenfield splitting compilers `shoenfieldBCode` and `shoenfieldCCode`.

## Main declarations

- `ArithmeticalHierarchy.IsSigmaHard`, `ArithmeticalHierarchy.IsSigmaComplete`,
  `ArithmeticalHierarchy.IsPiHard`, `ArithmeticalHierarchy.IsPiComplete`: many-one hardness and
  completeness for `TauCeti.ArithmeticalHierarchy.IsSigma` and `IsPi`.
- `ArithmeticalHierarchy.IsSigmaHard.manyOneReducible`,
  `ArithmeticalHierarchy.IsPiHard.manyOneReducible`: universe-polymorphic lifting to arbitrary
  `[Primcodable α]` predicates.
- `ArithmeticalHierarchy.isPiHard_not_iff`, `ArithmeticalHierarchy.isSigmaHard_not_iff`,
  `ArithmeticalHierarchy.isPiComplete_not_iff`, `ArithmeticalHierarchy.isSigmaComplete_not_iff`:
  duality under predicate complementation.
- `ArithmeticalHierarchy.IsSigmaHard.not_isPi`, `ArithmeticalHierarchy.IsPiHard.not_isSigma`:
  strict level separation at successor levels `n + 1`.
- `Nat.Partrec.Code.recSet`, `Nat.Partrec.Code.isSigma_three_recSet`,
  `Nat.Partrec.Code.isSigmaHard_three_recSet`, `Nat.Partrec.Code.isSigmaComplete_three_recSet`,
  `Nat.Partrec.Code.not_isPi_three_recSet`: $\Sigma^0_3$ completeness of `recSet`.
- `Nat.Partrec.Code.rsepSet`, `Nat.Partrec.Code.isSigma_three_rsepSet`,
  `Nat.Partrec.Code.mem_recSet_iff_shoenfield_mem_rsepSet`,
  `Nat.Partrec.Code.manyOneReducible_recSet_rsepSet`,
  `Nat.Partrec.Code.isSigmaHard_three_rsepSet`,
  `Nat.Partrec.Code.isSigmaComplete_three_rsepSet`,
  `Nat.Partrec.Code.not_isPi_three_rsepSet`: $\Sigma^0_3$ completeness of `rsepSet` via Shoenfield
  splitting.
-/

public section

open Encodable Denumerable TauCeti.ArithmeticalHierarchy PaperLib.ArithmeticalHierarchy
open scoped Computability

/-! ### Arithmetical pointclass hardness, completeness, and duality -/

namespace ArithmeticalHierarchy

/-- A predicate `q` on a primitive-codable type `β` is **Σ⁰ₙ(Z)-hard** (under many-one
reducibility) if every `Σ⁰ₙ(Z)` predicate on `ℕ` is many-one reducible to `q`. -/
def IsSigmaHard (Z : Set ℕ) (n : ℕ) {β : Type*} [Primcodable β] (q : β → Prop) : Prop :=
  ∀ p : ℕ → Prop, TauCeti.ArithmeticalHierarchy.IsSigma Z n p → p ≤₀ q

/-- Definitional unfolding of `ArithmeticalHierarchy.IsSigmaHard`. -/
theorem isSigmaHard_def (Z : Set ℕ) (n : ℕ) {β : Type*} [Primcodable β] (q : β → Prop) :
    IsSigmaHard Z n q =
      (∀ p : ℕ → Prop, TauCeti.ArithmeticalHierarchy.IsSigma Z n p → p ≤₀ q) :=
  (rfl)

/-- Characterization of `ArithmeticalHierarchy.IsSigmaHard`. -/
theorem isSigmaHard_iff {Z : Set ℕ} {n : ℕ} {β : Type*} [Primcodable β] {q : β → Prop} :
    IsSigmaHard Z n q ↔ ∀ p : ℕ → Prop, TauCeti.ArithmeticalHierarchy.IsSigma Z n p → p ≤₀ q :=
  Iff.rfl

/-- A predicate `q` on a primitive-codable type `β` is **Σ⁰ₙ(Z)-complete** if it lies in `Σ⁰ₙ(Z)`
and is `Σ⁰ₙ(Z)`-hard. -/
def IsSigmaComplete (Z : Set ℕ) (n : ℕ) {β : Type*} [Primcodable β] (q : β → Prop) : Prop :=
  TauCeti.ArithmeticalHierarchy.IsSigma Z n q ∧ IsSigmaHard Z n q

/-- Definitional unfolding of `ArithmeticalHierarchy.IsSigmaComplete`. -/
theorem isSigmaComplete_def (Z : Set ℕ) (n : ℕ) {β : Type*} [Primcodable β] (q : β → Prop) :
    IsSigmaComplete Z n q = (TauCeti.ArithmeticalHierarchy.IsSigma Z n q ∧ IsSigmaHard Z n q) :=
  (rfl)

/-- Characterization of `ArithmeticalHierarchy.IsSigmaComplete`. -/
theorem isSigmaComplete_iff {Z : Set ℕ} {n : ℕ} {β : Type*} [Primcodable β] {q : β → Prop} :
    IsSigmaComplete Z n q ↔
      TauCeti.ArithmeticalHierarchy.IsSigma Z n q ∧ IsSigmaHard Z n q :=
  Iff.rfl

/-- Every `Σ⁰ₙ(Z)`-complete predicate belongs to `Σ⁰ₙ(Z)`. -/
theorem IsSigmaComplete.isSigma {Z : Set ℕ} {n : ℕ} {β : Type*} [Primcodable β] {q : β → Prop}
    (hq : IsSigmaComplete Z n q) : TauCeti.ArithmeticalHierarchy.IsSigma Z n q :=
  hq.1

/-- Every `Σ⁰ₙ(Z)`-complete predicate is `Σ⁰ₙ(Z)`-hard. -/
theorem IsSigmaComplete.isSigmaHard {Z : Set ℕ} {n : ℕ} {β : Type*} [Primcodable β] {q : β → Prop}
    (hq : IsSigmaComplete Z n q) : IsSigmaHard Z n q :=
  hq.2

/-- A predicate `q` on a primitive-codable type `β` is **Π⁰ₙ(Z)-hard** (under many-one
reducibility) if every `Π⁰ₙ(Z)` predicate on `ℕ` is many-one reducible to `q`. -/
def IsPiHard (Z : Set ℕ) (n : ℕ) {β : Type*} [Primcodable β] (q : β → Prop) : Prop :=
  ∀ p : ℕ → Prop, TauCeti.ArithmeticalHierarchy.IsPi Z n p → p ≤₀ q

/-- Definitional unfolding of `ArithmeticalHierarchy.IsPiHard`. -/
theorem isPiHard_def (Z : Set ℕ) (n : ℕ) {β : Type*} [Primcodable β] (q : β → Prop) :
    IsPiHard Z n q = (∀ p : ℕ → Prop, TauCeti.ArithmeticalHierarchy.IsPi Z n p → p ≤₀ q) :=
  (rfl)

/-- Characterization of `ArithmeticalHierarchy.IsPiHard`. -/
theorem isPiHard_iff {Z : Set ℕ} {n : ℕ} {β : Type*} [Primcodable β] {q : β → Prop} :
    IsPiHard Z n q ↔ ∀ p : ℕ → Prop, TauCeti.ArithmeticalHierarchy.IsPi Z n p → p ≤₀ q :=
  Iff.rfl

/-- A predicate `q` on a primitive-codable type `β` is **Π⁰ₙ(Z)-complete** if it lies in `Π⁰ₙ(Z)`
and is `Π⁰ₙ(Z)`-hard. -/
def IsPiComplete (Z : Set ℕ) (n : ℕ) {β : Type*} [Primcodable β] (q : β → Prop) : Prop :=
  TauCeti.ArithmeticalHierarchy.IsPi Z n q ∧ IsPiHard Z n q

/-- Definitional unfolding of `ArithmeticalHierarchy.IsPiComplete`. -/
theorem isPiComplete_def (Z : Set ℕ) (n : ℕ) {β : Type*} [Primcodable β] (q : β → Prop) :
    IsPiComplete Z n q = (TauCeti.ArithmeticalHierarchy.IsPi Z n q ∧ IsPiHard Z n q) :=
  (rfl)

/-- Characterization of `ArithmeticalHierarchy.IsPiComplete`. -/
theorem isPiComplete_iff {Z : Set ℕ} {n : ℕ} {β : Type*} [Primcodable β] {q : β → Prop} :
    IsPiComplete Z n q ↔ TauCeti.ArithmeticalHierarchy.IsPi Z n q ∧ IsPiHard Z n q :=
  Iff.rfl

/-- Every `Π⁰ₙ(Z)`-complete predicate belongs to `Π⁰ₙ(Z)`. -/
theorem IsPiComplete.isPi {Z : Set ℕ} {n : ℕ} {β : Type*} [Primcodable β] {q : β → Prop}
    (hq : IsPiComplete Z n q) : TauCeti.ArithmeticalHierarchy.IsPi Z n q :=
  hq.1

/-- Every `Π⁰ₙ(Z)`-complete predicate is `Π⁰ₙ(Z)`-hard. -/
theorem IsPiComplete.isPiHard {Z : Set ℕ} {n : ℕ} {β : Type*} [Primcodable β] {q : β → Prop}
    (hq : IsPiComplete Z n q) : IsPiHard Z n q :=
  hq.2

section Pushforward

universe u

private theorem decode_pair_exists_iff {α : Type u} [Primcodable α] (q : α × ℕ → Prop)
    (k y : ℕ) :
    (∃ a : α, decode (α := α) k = some a ∧ q (a, y)) ↔
      ∃ p : α × ℕ, decode (α := α × ℕ) (Nat.pair k y) = some p ∧ q p := by
  rw [Encodable.decode_prod_val, Nat.unpair_pair, Encodable.decode_nat]
  cases h : decode (α := α) k with
  | none => simp
  | some a => simp

private theorem computableIn_decode_elim_bool {Z : Set ℕ} {α : Type u} [Primcodable α]
    {b : α → Bool} (hb : ComputableIn {Z.oracle} b) :
    ComputableIn {Z.oracle} (fun k : ℕ ↦
      match decode (α := α) k with
      | none => false
      | some a => b a) := by
  let g : ℕ → Bool := fun k ↦
    match decode (α := α) k with
    | none => false
    | some a => b a
  have hc : ComputableIn {Z.oracle} (fun k : ℕ ↦ (decode (α := α) k).isSome) :=
    (_root_.Primrec.option_isSome.comp _root_.Primrec.decode).computableIn
  have hcond := Nat.RecursiveIn.cond hc hb (Nat.Primrec.const (encode false)).recursiveIn
  change Nat.RecursiveIn {Z.oracle} fun k : ℕ ↦ Part.bind (decode (α := ℕ) k)
    fun a ↦ Part.some (encode (g a))
  refine hcond.of_eq fun k ↦ ?_
  cases hk : decode (α := α) k with
  | none => simp [g, hk]
  | some a => simp [g, hk]

private theorem isSigma_and_isPi_decode (Z : Set ℕ) (n : ℕ) :
    ∀ {α : Type u} [Primcodable α] (p : α → Prop),
      (IsSigma Z n p → IsSigma Z n (fun k : ℕ ↦ ∃ a : α, decode k = some a ∧ p a)) ∧
      (IsPi Z n p → IsPi Z n (fun k : ℕ ↦ ∃ a : α, decode k = some a ∧ p a)) := by
  induction n with
  | zero =>
    intro α _ p
    have hsig :
        IsSigma Z 0 p → IsSigma Z 0 (fun k : ℕ ↦ ∃ a : α, decode k = some a ∧ p a) := by
      intro hp
      obtain ⟨b, hb, heq⟩ := isSigma_zero_iff.1 hp
      refine isSigma_zero_iff.2 ⟨fun k ↦
        match decode (α := α) k with
        | none => false
        | some a => b a, computableIn_decode_elim_bool hb, fun k ↦ ?_⟩
      cases hk : decode (α := α) k with
      | none => simp [hk]
      | some a => simpa [hk] using heq a
    refine ⟨hsig, fun hp ↦ ?_⟩
    exact isPi_zero_iff.2 (hsig (isPi_zero_iff.1 hp))
  | succ n ih =>
    intro α _ p
    constructor
    · intro hp
      obtain ⟨q, hq, heq⟩ := isSigma_succ_iff.1 hp
      have hq' := (ih q).2 hq
      have hpair : ComputableIn {Z.oracle} (fun z : ℕ × ℕ ↦ Nat.pair z.1 z.2) :=
        _root_.Primrec₂.natPair.computableIn
      have hpre := (hq'.preimage hpair).of_eq fun z ↦ (decode_pair_exists_iff q z.1 z.2).symm
      refine isSigma_succ_iff.2
        ⟨fun z : ℕ × ℕ ↦ ∃ a : α, decode (α := α) z.1 = some a ∧ q (a, z.2), hpre, fun k ↦ ?_⟩
      constructor
      · rintro ⟨a, hdec, hpa⟩
        obtain ⟨y, hy⟩ := (heq a).1 hpa
        exact ⟨y, a, hdec, hy⟩
      · rintro ⟨y, a, hdec, hy⟩
        exact ⟨a, hdec, (heq a).2 ⟨y, hy⟩⟩
    · intro hp
      obtain ⟨q, hq, heq⟩ := isPi_succ_iff.1 hp
      have hq' := (ih q).1 hq
      have hpair : ComputableIn {Z.oracle} (fun z : ℕ × ℕ ↦ Nat.pair z.1 z.2) :=
        _root_.Primrec₂.natPair.computableIn
      have hpre := (hq'.preimage hpair).of_eq fun z ↦ (decode_pair_exists_iff q z.1 z.2).symm
      refine isPi_succ_iff.2
        ⟨fun z : ℕ × ℕ ↦ ∃ a : α, decode (α := α) z.1 = some a ∧ q (a, z.2), hpre, fun k ↦ ?_⟩
      constructor
      · rintro ⟨a, hdec, hpa⟩ y
        exact ⟨a, hdec, (heq a).1 hpa y⟩
      · intro hall
        obtain ⟨a₀, hdec₀, -⟩ := hall 0
        refine ⟨a₀, hdec₀, (heq a₀).2 fun y ↦ ?_⟩
        obtain ⟨a, hdec, hqy⟩ := hall y
        have ha : a = a₀ := Option.some.inj (hdec.symm.trans hdec₀)
        exact ha ▸ hqy

end Pushforward

section PointclassProperties

variable {Z : Set ℕ} {n : ℕ} {α β : Type*} [Primcodable α] [Primcodable β]

/-- Universe-polymorphic lifting of `Σ⁰ₙ(Z)`-hardness: every `Σ⁰ₙ(Z)` predicate `p : α → Prop`
on any primitive-codable carrier `α` (possibly empty) reduces many-one to `q`. -/
theorem IsSigmaHard.manyOneReducible {q : β → Prop} (hq : IsSigmaHard Z n q)
    {p : α → Prop} (hp : TauCeti.ArithmeticalHierarchy.IsSigma Z n p) : p ≤₀ q := by
  have hred : p ≤₀ fun k : ℕ ↦ ∃ a : α, decode (α := α) k = some a ∧ p a :=
    ⟨encode, Computable.encode, fun a ↦ by simp [encodek]⟩
  exact hred.trans (hq _ ((isSigma_and_isPi_decode Z n p).1 hp))

/-- Universe-polymorphic lifting of `Π⁰ₙ(Z)`-hardness: every `Π⁰ₙ(Z)` predicate `p : α → Prop`
on any primitive-codable carrier `α` (possibly empty) reduces many-one to `q`. -/
theorem IsPiHard.manyOneReducible {q : β → Prop} (hq : IsPiHard Z n q)
    {p : α → Prop} (hp : TauCeti.ArithmeticalHierarchy.IsPi Z n p) : p ≤₀ q := by
  have hred : p ≤₀ fun k : ℕ ↦ ∃ a : α, decode (α := α) k = some a ∧ p a :=
    ⟨encode, Computable.encode, fun a ↦ by simp [encodek]⟩
  exact hred.trans (hq _ ((isSigma_and_isPi_decode Z n p).2 hp))

/-- `Σ⁰ₙ(Z)`-hardness depends only on the extension of the predicate. -/
theorem IsSigmaHard.of_eq {p q : β → Prop} (hp : IsSigmaHard Z n p)
    (hpq : ∀ x, p x ↔ q x) : IsSigmaHard Z n q :=
  fun r hr ↦ (hp r hr).trans ⟨id, Computable.id, hpq⟩

/-- `Σ⁰ₙ(Z)`-completeness depends only on the extension of the predicate. -/
theorem IsSigmaComplete.of_eq {p q : β → Prop} (hp : IsSigmaComplete Z n p)
    (hpq : ∀ x, p x ↔ q x) : IsSigmaComplete Z n q :=
  ⟨hp.1.of_eq hpq, hp.2.of_eq hpq⟩

/-- `Π⁰ₙ(Z)`-hardness depends only on the extension of the predicate. -/
theorem IsPiHard.of_eq {p q : β → Prop} (hp : IsPiHard Z n p)
    (hpq : ∀ x, p x ↔ q x) : IsPiHard Z n q :=
  fun r hr ↦ (hp r hr).trans ⟨id, Computable.id, hpq⟩

/-- `Π⁰ₙ(Z)`-completeness depends only on the extension of the predicate. -/
theorem IsPiComplete.of_eq {p q : β → Prop} (hp : IsPiComplete Z n p)
    (hpq : ∀ x, p x ↔ q x) : IsPiComplete Z n q :=
  ⟨hp.1.of_eq hpq, hp.2.of_eq hpq⟩

/-- `Σ⁰ₙ(Z)`-hardness is preserved forward under many-one reductions. -/
theorem IsSigmaHard.of_manyOneReducible {p : α → Prop} {q : β → Prop}
    (hp : IsSigmaHard Z n p) (h : p ≤₀ q) : IsSigmaHard Z n q :=
  fun r hr ↦ (hp r hr).trans h

/-- `Π⁰ₙ(Z)`-hardness is preserved forward under many-one reductions. -/
theorem IsPiHard.of_manyOneReducible {p : α → Prop} {q : β → Prop}
    (hp : IsPiHard Z n p) (h : p ≤₀ q) : IsPiHard Z n q :=
  fun r hr ↦ (hp r hr).trans h

/-- Complementation sends `Σ⁰ₙ(Z)`-hardness to `Π⁰ₙ(Z)`-hardness. -/
theorem isPiHard_not_iff {q : β → Prop} :
    IsPiHard Z n (fun b ↦ ¬ q b) ↔ IsSigmaHard Z n q := by
  classical
  constructor
  · intro h p hp
    exact manyOneReducible_compl_iff.1 (h _ (isPi_not_iff.2 hp))
  · intro h p hp
    obtain ⟨f, hf, hiff⟩ := h _ (isSigma_not_iff.2 hp)
    exact ⟨f, hf, fun x ↦ by simpa using (hiff x).not⟩

/-- Complementation sends `Π⁰ₙ(Z)`-hardness to `Σ⁰ₙ(Z)`-hardness. -/
theorem isSigmaHard_not_iff {q : β → Prop} :
    IsSigmaHard Z n (fun b ↦ ¬ q b) ↔ IsPiHard Z n q := by
  classical
  constructor
  · intro h p hp
    exact manyOneReducible_compl_iff.1 (h _ (isSigma_not_iff.2 hp))
  · intro h p hp
    obtain ⟨f, hf, hiff⟩ := h _ (isPi_not_iff.2 hp)
    exact ⟨f, hf, fun x ↦ by simpa using (hiff x).not⟩

/-- Complementation exchanges `Σ⁰ₙ(Z)`-completeness and `Π⁰ₙ(Z)`-completeness. -/
theorem isPiComplete_not_iff {q : β → Prop} :
    IsPiComplete Z n (fun b ↦ ¬ q b) ↔ IsSigmaComplete Z n q :=
  and_congr isPi_not_iff isPiHard_not_iff

/-- Complementation exchanges `Π⁰ₙ(Z)`-completeness and `Σ⁰ₙ(Z)`-completeness. -/
theorem isSigmaComplete_not_iff {q : β → Prop} :
    IsSigmaComplete Z n (fun b ↦ ¬ q b) ↔ IsPiComplete Z n q :=
  and_congr isSigma_not_iff isSigmaHard_not_iff

/-- At any successor level `n + 1`, no `Σ⁰ₙ₊₁(Z)`-hard predicate belongs to `Π⁰ₙ₊₁(Z)`. -/
theorem IsSigmaHard.not_isPi {n : ℕ} {q : β → Prop} (hq : IsSigmaHard Z (n + 1) q) :
    ¬ TauCeti.ArithmeticalHierarchy.IsPi Z (n + 1) q := by
  intro hpi
  obtain ⟨f, hf, hiff⟩ :=
    hq (· ∈ Set.jump^[n + 1] Z) (isSigma_succ_mem_iterate_jump Z n)
  exact not_isPi_succ_mem_iterate_jump Z n
    ((hpi.preimage hf.computableIn).of_eq fun x ↦ (hiff x).symm)

/-- At any successor level `n + 1`, no `Π⁰ₙ₊₁(Z)`-hard predicate belongs to `Σ⁰ₙ₊₁(Z)`. -/
theorem IsPiHard.not_isSigma {n : ℕ} {q : β → Prop} (hq : IsPiHard Z (n + 1) q) :
    ¬ TauCeti.ArithmeticalHierarchy.IsSigma Z (n + 1) q := by
  intro hsig
  exact (isSigmaHard_not_iff.2 hq).not_isPi (isPi_not_iff.2 hsig)

/-- For every oracle `Z` and level `n`, the `(n + 1)`-th Turing jump `Set.jump^[n + 1] Z` is
`Σ⁰ₙ₊₁(Z)`-complete. -/
theorem isSigmaComplete_succ_mem_iterate_jump (Z : Set ℕ) (n : ℕ) :
    IsSigmaComplete Z (n + 1) (· ∈ Set.jump^[n + 1] Z) :=
  ⟨isSigma_succ_mem_iterate_jump Z n,
    fun _ hp ↦ isSigma_succ_iff_manyOneReducible_iterate_jump.1 hp⟩

/-- For every oracle `Z` and level `n`, the complement `(Set.jump^[n + 1] Z)ᶜ` is
`Π⁰ₙ₊₁(Z)`-complete. -/
theorem isPiComplete_succ_not_mem_iterate_jump (Z : Set ℕ) (n : ℕ) :
    IsPiComplete Z (n + 1) (· ∉ Set.jump^[n + 1] Z) :=
  isPiComplete_not_iff.2 (isSigmaComplete_succ_mem_iterate_jump Z n)

/-- The empty subset of `ℕ` is not `Σ⁰ₙ₊₁(Z)`-hard. -/
theorem not_isSigmaHard_empty (Z : Set ℕ) (n : ℕ) :
    ¬ IsSigmaHard Z (n + 1) (· ∈ (∅ : Set ℕ)) := by
  intro hhard
  have hpi : TauCeti.ArithmeticalHierarchy.IsPi Z (n + 1) (· ∈ (∅ : Set ℕ)) := by
    have h0 : TauCeti.ArithmeticalHierarchy.IsSigma Z 0 (fun x : ℕ ↦ ¬ x ∈ (∅ : Set ℕ)) :=
      isSigma_zero_iff.2 ⟨fun _ ↦ true, (Computable.const true).computableIn, fun _ ↦ by simp⟩
    exact isSigma_not_iff.1 (h0.of_le (Nat.zero_le (n + 1)))
  exact hhard.not_isPi hpi

end PointclassProperties

end ArithmeticalHierarchy

/-! ### Helper primitives for bounded stage formulas and `recSet` / `rsepSet` -/

namespace Nat.Partrec.Code

private theorem computablePred_mem_domStage {α : Type*} [Primcodable α]
    {e x s : α → ℕ} (he : Computable e) (hx : Computable x) (hs : Computable s) :
    ComputablePred fun a ↦ x a ∈ (Denumerable.ofNat Code (e a)).domStage (s a) :=
  ComputablePred.computable_of_manyOneReducible
    ⟨fun a ↦ ((e a, s a), x a), (he.pair hs).pair hx, fun _ ↦ Iff.rfl⟩
    primrecRel_mem_domStage_ofNat.computablePred

private theorem computablePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a ↦ p a ∨ q a := by
  classical
  exact (hp.not.and hq.not).not.of_eq fun a ↦ by simp only [not_and, not_not, or_iff_not_imp_left]

private theorem isPi_two_exists_or_domStage {α : Type*} [Primcodable α]
    {e₁ e₂ x : α → ℕ} (he₁ : Computable e₁) (he₂ : Computable e₂) (hx : Computable x) :
    IsPi ∅ 2 fun a : α ↦
      ∃ s : ℕ, x a ∈ (Denumerable.ofNat Code (e₁ a)).domStage s ∨
        x a ∈ (Denumerable.ofNat Code (e₂ a)).domStage s := by
  have h1 := computablePred_mem_domStage (he₁.comp Computable.fst) (hx.comp Computable.fst)
    Computable.snd
  have h2 := computablePred_mem_domStage (he₂.comp Computable.fst) (hx.comp Computable.fst)
    Computable.snd
  have hM : IsPi ∅ 0 fun w : α × ℕ ↦
      x w.1 ∈ (Denumerable.ofNat Code (e₁ w.1)).domStage w.2 ∨
        x w.1 ∈ (Denumerable.ofNat Code (e₂ w.1)).domStage w.2 :=
    isPi_zero_iff.2
      (TauCeti.ArithmeticalHierarchy.isSigma_zero_empty_iff_computablePred.2
        (computablePred_or h1 h2))
  exact (isSigma_succ_iff.2
    ⟨fun w : α × ℕ ↦ x w.1 ∈ (Denumerable.ofNat Code (e₁ w.1)).domStage w.2 ∨
      x w.1 ∈ (Denumerable.ofNat Code (e₂ w.1)).domStage w.2, hM, fun _ ↦ Iff.rfl⟩).pi_succ

private theorem isPi_two_forall_not_and_domStage {α : Type*} [Primcodable α]
    {e₁ e₂ x : α → ℕ} (he₁ : Computable e₁) (he₂ : Computable e₂) (hx : Computable x) :
    IsPi ∅ 2 fun a : α ↦
      ∀ s t : ℕ, ¬ (x a ∈ (Denumerable.ofNat Code (e₁ a)).domStage s ∧
        x a ∈ (Denumerable.ofNat Code (e₂ a)).domStage t) := by
  have hs : Computable fun w : α × ℕ ↦ w.2.unpair.1 :=
    _root_.Primrec.fst.to_comp.comp (_root_.Primrec.unpair.to_comp.comp Computable.snd)
  have ht : Computable fun w : α × ℕ ↦ w.2.unpair.2 :=
    _root_.Primrec.snd.to_comp.comp (_root_.Primrec.unpair.to_comp.comp Computable.snd)
  have h1 := computablePred_mem_domStage (he₁.comp Computable.fst) (hx.comp Computable.fst) hs
  have h2 := computablePred_mem_domStage (he₂.comp Computable.fst) (hx.comp Computable.fst) ht
  have hM : IsSigma ∅ 0 fun w : α × ℕ ↦
      ¬ (x w.1 ∈ (Denumerable.ofNat Code (e₁ w.1)).domStage w.2.unpair.1 ∧
        x w.1 ∈ (Denumerable.ofNat Code (e₂ w.1)).domStage w.2.unpair.2) :=
    TauCeti.ArithmeticalHierarchy.isSigma_zero_empty_iff_computablePred.2 (h1.and h2).not
  have hpi1 : IsPi ∅ 1 fun a : α ↦
      ∀ k : ℕ, ¬ (x a ∈ (Denumerable.ofNat Code (e₁ a)).domStage k.unpair.1 ∧
        x a ∈ (Denumerable.ofNat Code (e₂ a)).domStage k.unpair.2) :=
    isPi_succ_iff.2 ⟨_, hM, fun _ ↦ Iff.rfl⟩
  refine hpi1.succ.of_eq fun a ↦ ⟨fun h s t ↦ ?_, fun h k ↦ h k.unpair.1 k.unpair.2⟩
  simpa using h (Nat.pair s t)

private theorem isPi_two_forall_imp_exists_domStage {α : Type*} [Primcodable α]
    {e₁ e₂ x : α → ℕ} (he₁ : Computable e₁) (he₂ : Computable e₂) (hx : Computable x) :
    IsPi ∅ 2 fun a : α ↦
      ∀ s : ℕ, x a ∈ (Denumerable.ofNat Code (e₁ a)).domStage s →
        ∃ t : ℕ, x a ∈ (Denumerable.ofNat Code (e₂ a)).domStage t := by
  classical
  have hP := computablePred_mem_domStage (he₁.comp Computable.fst) (hx.comp Computable.fst)
    Computable.snd
  have hQ : ComputablePred fun z : (α × ℕ) × ℕ ↦
      x z.1.1 ∈ (Denumerable.ofNat Code (e₂ z.1.1)).domStage z.2 :=
    computablePred_mem_domStage
      (he₂.comp (Computable.fst.comp Computable.fst))
      (hx.comp (Computable.fst.comp Computable.fst))
      Computable.snd
  have h1 : IsSigma ∅ 1 fun w : α × ℕ ↦
      ¬ (x w.1 ∈ (Denumerable.ofNat Code (e₁ w.1)).domStage w.2) :=
    (TauCeti.ArithmeticalHierarchy.isSigma_zero_empty_iff_computablePred.2 hP.not).one_of_zero
  have h2 : IsSigma ∅ 1 fun w : α × ℕ ↦
      ∃ t : ℕ, x w.1 ∈ (Denumerable.ofNat Code (e₂ w.1)).domStage t :=
    isSigma_succ_iff.2
      ⟨fun z : (α × ℕ) × ℕ ↦ x z.1.1 ∈ (Denumerable.ofNat Code (e₂ z.1.1)).domStage z.2,
        isPi_zero_iff.2
          (TauCeti.ArithmeticalHierarchy.isSigma_zero_empty_iff_computablePred.2 hQ),
        fun _ ↦ Iff.rfl⟩
  have himp : IsSigma ∅ 1 fun w : α × ℕ ↦
      x w.1 ∈ (Denumerable.ofNat Code (e₁ w.1)).domStage w.2 →
        ∃ t : ℕ, x w.1 ∈ (Denumerable.ofNat Code (e₂ w.1)).domStage t :=
    (h1.or h2).of_eq fun _ ↦ imp_iff_not_or.symm
  exact isPi_succ_iff.2 ⟨_, himp, fun _ ↦ Iff.rfl⟩

/-! ### `recSet` (`Rec`) and the Rogers–Mostowski $\Sigma^0_3$-completeness theorem -/

/-- The index set `Rec` of Gödel numbers `a : ℕ` whose coded c.e. domain
`{x | ((Denumerable.ofNat Code a).eval x).Dom}` is computable. -/
def recSet : Set ℕ :=
  {a | ComputablePred fun x ↦ ((Denumerable.ofNat Code a).eval x).Dom}

/-- Definitional unfolding of `Nat.Partrec.Code.recSet`. -/
theorem recSet_def :
    recSet = {a | ComputablePred fun x ↦ ((Denumerable.ofNat Code a).eval x).Dom} :=
  (rfl)

/-- Membership characterization of `Nat.Partrec.Code.recSet`. -/
@[simp, grind =]
theorem mem_recSet {a : ℕ} :
    a ∈ recSet ↔ ComputablePred fun x ↦ ((Denumerable.ofNat Code a).eval x).Dom :=
  Iff.rfl

/-- Membership of `encode c` in `recSet` means that the halting domain of `c` is computable. -/
theorem mem_recSet_encode {c : Code} :
    encode c ∈ recSet ↔ ComputablePred fun x ↦ (c.eval x).Dom := by
  simp [recSet]

/-- Membership in `recSet` is equivalent to computability of the coded domain set
`(Denumerable.ofNat Code a).domSet`. -/
theorem mem_recSet_iff_computablePred_domSet {a : ℕ} :
    a ∈ recSet ↔ ComputablePred (· ∈ (Denumerable.ofNat Code a).domSet (α := ℕ)) := by
  simp [recSet]

/-- Membership in `recSet` is equivalent to computability of `shoenfieldA a`. -/
theorem mem_recSet_iff_computablePred_shoenfieldA {a : ℕ} :
    a ∈ recSet ↔ ComputablePred (· ∈ shoenfieldA a) := by
  rw [mem_recSet_iff_computablePred_domSet, shoenfieldA_eq_domSet]

private theorem mem_recSet_iff_exists_stage_complement (a : ℕ) :
    a ∈ recSet ↔ ∃ b : ℕ, ∀ x : ℕ,
      (∃ s : ℕ, x ∈ (Denumerable.ofNat Code a).domStage s ∨
        x ∈ (Denumerable.ofNat Code b).domStage s) ∧
      ∀ s t : ℕ, ¬ (x ∈ (Denumerable.ofNat Code a).domStage s ∧
        x ∈ (Denumerable.ofNat Code b).domStage t) := by
  constructor
  · intro ha
    have hcomp : ComputablePred (· ∈ (Denumerable.ofNat Code a).domSet (α := ℕ)) :=
      mem_recSet_iff_computablePred_domSet.1 ha
    have hnot : REPred (· ∈ ((Denumerable.ofNat Code a).domSet (α := ℕ))ᶜ) :=
      hcomp.not.to_re.of_eq fun _ ↦ (Set.mem_compl_iff _ _).symm
    obtain ⟨c, hc⟩ := rePred_iff_exists_domSet.1 hnot
    refine ⟨encode c, fun x ↦ ?_⟩
    have hc_eq : (Denumerable.ofNat Code (encode c)).domSet (α := ℕ) =
        ((Denumerable.ofNat Code a).domSet (α := ℕ))ᶜ := by
      simpa using hc
    constructor
    · by_cases hx : x ∈ (Denumerable.ofNat Code a).domSet (α := ℕ)
      · obtain ⟨s, hs⟩ := exists_mem_domStage_iff.2 (by simpa [mem_domSet] using hx)
        exact ⟨s, Or.inl hs⟩
      · have hx' : x ∈ c.domSet (α := ℕ) := hc ▸ hx
        obtain ⟨s, hs⟩ := exists_mem_domStage_iff.2 (by simpa [mem_domSet] using hx')
        exact ⟨s, Or.inr (by simpa using hs)⟩
    · rintro s t ⟨hs, ht⟩
      have hxa : x ∈ (Denumerable.ofNat Code a).domSet (α := ℕ) :=
        mem_domSet.2 (by simpa using exists_mem_domStage_iff.1 ⟨s, hs⟩)
      have hxc : x ∈ (Denumerable.ofNat Code (encode c)).domSet (α := ℕ) :=
        mem_domSet.2 (by simpa using exists_mem_domStage_iff.1 ⟨t, ht⟩)
      rw [hc_eq] at hxc
      exact hxc hxa
  · rintro ⟨b, hb⟩
    have hcomp_iff : ∀ x : ℕ,
        x ∉ (Denumerable.ofNat Code a).domSet (α := ℕ) ↔
          x ∈ (Denumerable.ofNat Code b).domSet (α := ℕ) := by
      intro x
      obtain ⟨⟨s, hs | hs⟩, hdisj⟩ := hb x
      · have hxa : x ∈ (Denumerable.ofNat Code a).domSet (α := ℕ) :=
          mem_domSet.2 (by simpa using exists_mem_domStage_iff.1 ⟨s, hs⟩)
        refine ⟨fun hna ↦ False.elim (hna hxa), fun hxb ↦ ?_⟩
        obtain ⟨t, ht⟩ := exists_mem_domStage_iff.2 (by simpa [mem_domSet] using hxb)
        exact False.elim (hdisj s t ⟨hs, ht⟩)
      · have hxb : x ∈ (Denumerable.ofNat Code b).domSet (α := ℕ) :=
          mem_domSet.2 (by simpa using exists_mem_domStage_iff.1 ⟨s, hs⟩)
        refine ⟨fun _ ↦ hxb, fun _ hxa ↦ ?_⟩
        obtain ⟨t, ht⟩ := exists_mem_domStage_iff.2 (by simpa [mem_domSet] using hxa)
        exact hdisj t s ⟨ht, hs⟩
    have hre1 : REPred (· ∈ (Denumerable.ofNat Code a).domSet (α := ℕ)) :=
      (Denumerable.ofNat Code a).rePred_mem_domSet
    have hre2 : REPred (fun x ↦ x ∉ (Denumerable.ofNat Code a).domSet (α := ℕ)) :=
      (Denumerable.ofNat Code b).rePred_mem_domSet.of_eq fun x ↦ (hcomp_iff x).symm
    exact mem_recSet_iff_computablePred_domSet.2
      (ComputablePred.computable_iff_re_compl_re'.2 ⟨hre1, hre2⟩)

/-- Upper bound for `Rec`: `recSet` belongs to `Σ⁰₃`. -/
theorem isSigma_three_recSet :
    TauCeti.ArithmeticalHierarchy.IsSigma ∅ 3 (· ∈ recSet) := by
  have he1 : Computable (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) :=
    Computable.fst.comp Computable.fst
  have he2 : Computable (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2) :=
    Computable.snd.comp Computable.fst
  have hx : Computable (fun q : (ℕ × ℕ) × ℕ ↦ q.2) := Computable.snd
  have hbody : IsPi ∅ 2 fun q : (ℕ × ℕ) × ℕ ↦
      (∃ s : ℕ, q.2 ∈ (Denumerable.ofNat Code q.1.1).domStage s ∨
        q.2 ∈ (Denumerable.ofNat Code q.1.2).domStage s) ∧
      ∀ s t : ℕ, ¬ (q.2 ∈ (Denumerable.ofNat Code q.1.1).domStage s ∧
        q.2 ∈ (Denumerable.ofNat Code q.1.2).domStage t) :=
    (isPi_two_exists_or_domStage he1 he2 hx).and
      (isPi_two_forall_not_and_domStage he1 he2 hx)
  exact isSigma_succ_iff.2
    ⟨_, hbody.forall_nat, fun a ↦ mem_recSet_iff_exists_stage_complement a⟩

private theorem bounded_exists_forall_exists_iff {r : ((ℕ × ℕ) × ℕ) × ℕ → Bool}
    (n M N : ℕ) :
    (∃ e ≤ M, ∀ y ≤ N, ∃ z : ℕ, r (((n, e), y), z) = true) ↔
      ∃ Z : ℕ, ∃ e < M + 1, ¬ ∃ y < N + 1, ¬ ∃ z < Z + 1, r (((n, e), y), z) = true := by
  classical
  constructor
  · rintro ⟨e, heM, he⟩
    let zFun : ℕ → ℕ := fun y ↦
      if hy : y ≤ N then Classical.choose (he y hy) else 0
    refine ⟨(Finset.range (N + 1)).sup zFun, e, Nat.lt_succ_of_le heM, ?_⟩
    rintro ⟨y, hyN, hno⟩
    have hy : y ≤ N := Nat.le_of_lt_succ hyN
    have hz : r (((n, e), y), zFun y) = true := by
      simpa [zFun, hy] using Classical.choose_spec (he y hy)
    have hle : zFun y ≤ (Finset.range (N + 1)).sup zFun :=
      Finset.le_sup (Finset.mem_range.2 hyN)
    exact hno ⟨zFun y, Nat.lt_succ_of_le hle, hz⟩
  · rintro ⟨Z, e, heM, hno⟩
    refine ⟨e, Nat.le_of_lt_succ heM, fun y hyN ↦ ?_⟩
    by_contra! hnot
    exact hno ⟨y, Nat.lt_succ_of_le hyN, fun ⟨z, _, hz⟩ ↦ hnot z hz⟩

private theorem rePred_recSetWitness {r : ((ℕ × ℕ) × ℕ) × ℕ → Bool} (hr : Computable r) :
    REPred fun q : ℕ × ℕ ↦
      q.2.unpair.1 ∈ Nat.Partrec.diagonalHaltingSet ∨
        ∃ e ≤ q.2.unpair.1, ∀ y ≤ q.2.unpair.2, ∃ z : ℕ, r (((q.1, e), y), z) = true := by
  have hrP : ComputablePred fun a : ((ℕ × ℕ) × ℕ) × ℕ ↦ r a = true :=
    Computable.computablePred (by simpa using hr)
  have hexZ : ComputablePred fun a : ((ℕ × ℕ) × ℕ) × ℕ ↦
      ∃ z < a.2, r (a.1, z) = true :=
    ComputablePred.exists_lt (p := fun a z ↦ r (a, z) = true) hrP
  have hnotZ : ComputablePred fun a : ((ℕ × ℕ) × ℕ) × ℕ ↦
      ¬ ∃ z < a.1.1.2 + 1, r (((a.1.1.1, a.1.2), a.2), z) = true :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun a ↦ (((a.1.1.1, a.1.2), a.2), a.1.1.2 + 1),
        (((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
          (Computable.snd.comp Computable.fst)).pair Computable.snd).pair
          (_root_.Primrec.succ.to_comp.comp
            (Computable.snd.comp (Computable.fst.comp Computable.fst))),
        fun _ ↦ Iff.rfl⟩
      hexZ.not
  have hexY : ComputablePred fun a : ((ℕ × ℕ) × ℕ) × ℕ ↦
      ∃ y < a.2, ¬ ∃ z < a.1.1.2 + 1, r (((a.1.1.1, a.1.2), y), z) = true :=
    ComputablePred.exists_lt
      (p := fun (b : (ℕ × ℕ) × ℕ) (y : ℕ) ↦ ¬ ∃ z < b.1.2 + 1, r (((b.1.1, b.2), y), z) = true)
      hnotZ
  have hnotY : ComputablePred fun a : ((ℕ × ℕ) × ℕ) × ℕ ↦
      ¬ ∃ y < a.1.1.2 + 1, ¬ ∃ z < a.1.2 + 1, r (((a.1.1.1, a.2), y), z) = true :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun a ↦ (((a.1.1.1, a.1.2), a.2), a.1.1.2 + 1),
        (((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
          (Computable.snd.comp Computable.fst)).pair Computable.snd).pair
          (_root_.Primrec.succ.to_comp.comp
            (Computable.snd.comp (Computable.fst.comp Computable.fst))),
        fun _ ↦ Iff.rfl⟩
      hexY.not
  have hexE : ComputablePred fun a : ((ℕ × ℕ) × ℕ) × ℕ ↦
      ∃ e < a.2, ¬ ∃ y < a.1.1.2 + 1, ¬ ∃ z < a.1.2 + 1, r (((a.1.1.1, e), y), z) = true :=
    ComputablePred.exists_lt
      (p := fun (b : (ℕ × ℕ) × ℕ) (e : ℕ) ↦
        ¬ ∃ y < b.1.2 + 1, ¬ ∃ z < b.2 + 1, r (((b.1.1, e), y), z) = true)
      hnotY
  have hbody : ComputablePred fun p : (ℕ × ℕ) × ℕ ↦
      ∃ e < p.1.2.unpair.1 + 1,
        ¬ ∃ y < p.1.2.unpair.2 + 1, ¬ ∃ z < p.2 + 1, r (((p.1.1, e), y), z) = true :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun p ↦ (((p.1.1, p.1.2.unpair.2), p.2), p.1.2.unpair.1 + 1),
        (((Computable.fst.comp Computable.fst).pair
          (_root_.Primrec.snd.to_comp.comp
            (_root_.Primrec.unpair.to_comp.comp (Computable.snd.comp Computable.fst)))).pair
          Computable.snd).pair
          (_root_.Primrec.succ.to_comp.comp
            (_root_.Primrec.fst.to_comp.comp
              (_root_.Primrec.unpair.to_comp.comp (Computable.snd.comp Computable.fst)))),
        fun _ ↦ Iff.rfl⟩
      hexE
  have hre_rhs : REPred fun q : ℕ × ℕ ↦
      ∃ e ≤ q.2.unpair.1, ∀ y ≤ q.2.unpair.2, ∃ z : ℕ, r (((q.1, e), y), z) = true :=
    (ComputablePred.rePred_exists
      (p := fun q Z ↦ ∃ e < q.2.unpair.1 + 1,
        ¬ ∃ y < q.2.unpair.2 + 1, ¬ ∃ z < Z + 1, r (((q.1, e), y), z) = true)
      hbody).of_eq fun q ↦ (bounded_exists_forall_exists_iff q.1 q.2.unpair.1 q.2.unpair.2).symm
  have hre_K : REPred fun q : ℕ × ℕ ↦ q.2.unpair.1 ∈ Nat.Partrec.diagonalHaltingSet :=
    Nat.Partrec.isOneOneComplete_diagonalHaltingSet.rePred.comp
      (_root_.Primrec.fst.to_comp.comp (_root_.Primrec.unpair.to_comp.comp Computable.snd))
  exact hre_K.or hre_rhs

/-- Lower bound for `Rec` (Rogers–Mostowski theorem): `recSet` is `Σ⁰₃`-hard. -/
theorem isSigmaHard_three_recSet :
    ArithmeticalHierarchy.IsSigmaHard ∅ 3 (· ∈ recSet) := by
  classical
  intro p hp
  obtain ⟨q₂, hq₂, hpq₂⟩ := isSigma_succ_iff.1 hp
  obtain ⟨q₁, hq₁, hq₂₁⟩ := isPi_succ_iff.1 hq₂
  obtain ⟨r, hr_in, hq₁r⟩ := isSigma_one_iff.1 hq₁
  have hr : Computable r := by
    refine Nat.RecursiveIn.partrec_of_oracle (fun g hg ↦ ?_) hr_in
    rw [Set.mem_singleton_iff.1 hg, Set.oracle_empty]
    exact Nat.Partrec.of_primrec (Nat.Primrec.const 0)
  have hpn : ∀ n : ℕ, p n ↔ ∃ e : ℕ, ∀ y : ℕ, ∃ z : ℕ, r (((n, e), y), z) = true :=
    fun n ↦ (hpq₂ n).trans <| exists_congr fun e ↦ (hq₂₁ (n, e)).trans <|
      forall_congr' fun y ↦ hq₁r ((n, e), y)
  let K := Nat.Partrec.diagonalHaltingSet
  let W : ℕ → Set ℕ := fun n ↦
    {u | u.unpair.1 ∈ K ∨ ∃ e ≤ u.unpair.1, ∀ y ≤ u.unpair.2, ∃ z : ℕ, r (((n, e), y), z) = true}
  have hreW : REPred (· ∈ {q : ℕ × ℕ | q.2 ∈ W q.1}) := rePred_recSetWitness hr
  obtain ⟨wBody, hwBody⟩ := rePred_iff_exists_domSet.1 hreW
  let f : ℕ → ℕ := fun n ↦ encode (curry wBody n)
  have hf : Computable f :=
    (Computable.encode.comp (primrec₂_curry.to_comp.comp (Computable.const wBody) Computable.id))
  refine ⟨f, hf, fun n ↦ ?_⟩
  have hdom_Wn : (Denumerable.ofNat Code (f n)).domSet (α := ℕ) = W n := by
    ext u
    have hmem : (n, u) ∈ wBody.domSet (α := ℕ × ℕ) ↔ u ∈ W n := by
      rw [hwBody]
      rfl
    simpa [f, mem_domSet, eval_curry] using hmem
  dsimp only
  rw [mem_recSet_iff_computablePred_domSet, hdom_Wn]
  constructor
  · intro hpn_n
    have hex : ∃ e : ℕ, ∀ y : ℕ, ∃ z : ℕ, r (((n, e), y), z) = true := (hpn n).1 hpn_n
    let e₀ := Nat.find hex
    have he₀ : ∀ y : ℕ, ∃ z : ℕ, r (((n, e₀), y), z) = true := Nat.find_spec hex
    let yFun : ℕ → ℕ := fun e ↦
      if h : e < e₀ then Classical.choose (not_forall.1 (Nat.find_min hex h)) else 0
    let Y : ℕ := 1 + (Finset.range e₀).sup yFun
    have hyFun_spec : ∀ e < e₀, yFun e < Y ∧ ¬ ∃ z : ℕ, r (((n, e), yFun e), z) = true := by
      intro e he
      have hlt : yFun e < Y :=
        Nat.lt_one_add_iff.2 (Finset.le_sup (Finset.mem_range.2 he))
      have hno : ¬ ∃ z : ℕ, r (((n, e), yFun e), z) = true := by
        simpa [yFun, he] using Classical.choose_spec (not_forall.1 (Nat.find_min hex he))
      exact ⟨hlt, hno⟩
    let F : Finset ℕ := (Finset.range e₀).filter (· ∈ K)
    let S : Set ℕ := {u | e₀ ≤ u.unpair.1 ∨ u.unpair.1 ∈ (F : Set ℕ)}
    have hF_comp : ComputablePred fun u : ℕ ↦ u.unpair.1 ∈ (F : Set ℕ) :=
      ComputablePred.computable_of_manyOneReducible
        ⟨fun u ↦ u.unpair.1, _root_.Primrec.fst.to_comp.comp _root_.Primrec.unpair.to_comp,
          fun _ ↦ Iff.rfl⟩
        (Set.computablePred_of_finite F.finite_toSet)
    have hge_comp : ComputablePred fun u : ℕ ↦ e₀ ≤ u.unpair.1 :=
      (_root_.PrimrecRel.comp _root_.Primrec.nat_le (_root_.Primrec.const e₀)
        (_root_.Primrec.fst.comp _root_.Primrec.unpair)).computablePred
    have hS_comp : ComputablePred (· ∈ S) := computablePred_or hge_comp hF_comp
    have hsymm_sub : symmDiff (W n) S ⊆
        ((Finset.range e₀ ×ˢ Finset.range Y).image (fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2) : Set ℕ) := by
      intro u hu
      have hnK : u.unpair.1 ∉ K := by
        intro hK
        have huW : u ∈ W n := Or.inl hK
        have huS : u ∈ S := by
          rcases le_or_gt e₀ u.unpair.1 with hge | hlt
          · exact Or.inl hge
          · exact Or.inr (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hK⟩))
        rcases hu with ⟨_, hnS⟩ | ⟨_, hnW⟩
        · exact hnS huS
        · exact hnW huW
      have hlt_e₀ : u.unpair.1 < e₀ := by
        by_contra! hge
        have huS : u ∈ S := Or.inl hge
        have huW : u ∈ W n := Or.inr ⟨e₀, hge, fun y _ ↦ he₀ y⟩
        rcases hu with ⟨_, hnS⟩ | ⟨_, hnW⟩
        · exact hnS huS
        · exact hnW huW
      have hlt_Y : u.unpair.2 < Y := by
        by_contra! hgeY
        have hnS : u ∉ S := by
          rintro (hge | huF)
          · exact Nat.not_le_of_gt hlt_e₀ hge
          · exact hnK (Finset.mem_filter.1 (Finset.mem_coe.1 huF)).2
        have hnW : u ∉ W n := by
          rintro (hK | ⟨e, heu, hey⟩)
          · exact hnK hK
          · have he_lt : e < e₀ := lt_of_le_of_lt heu hlt_e₀
            obtain ⟨hy_lt, hno⟩ := hyFun_spec e he_lt
            exact hno (hey (yFun e) (le_trans hy_lt.le hgeY))
        rcases hu with ⟨huW, _⟩ | ⟨huS, _⟩
        · exact hnW huW
        · exact hnS huS
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨u.unpair, ?_, Nat.pair_unpair u⟩)
      exact Finset.mem_product.2 ⟨Finset.mem_range.2 hlt_e₀, Finset.mem_range.2 hlt_Y⟩
    have hfin : (symmDiff (W n) S).Finite :=
      (Finset.finite_toSet _).subset hsymm_sub
    exact (Set.turingReducible_empty_iff (W n)).1
      ((Set.turingReducible_of_symmDiff_finite hfin).trans
        ((Set.turingReducible_empty_iff S).2 hS_comp))
  · intro hW_comp
    by_contra hn_p
    have hall : ∀ e : ℕ, ∃ y : ℕ, ∀ z : ℕ, r (((n, e), y), z) ≠ true := by
      intro e
      by_contra! hno
      exact hn_p ((hpn n).2 ⟨e, hno⟩)
    have hK_compl : ∀ m : ℕ, m ∉ K ↔ ∃ k : ℕ, Nat.pair m k ∉ W n := by
      intro m
      constructor
      · intro hmK
        let yF : ℕ → ℕ := fun e ↦ Classical.choose (hall e)
        refine ⟨(Finset.range (m + 1)).sup yF, ?_⟩
        rintro (hK | ⟨e, hem, hey⟩)
        · simp only [Nat.unpair_pair] at hK
          exact hmK hK
        · simp only [Nat.unpair_pair] at hem hey
          have he_mem : e ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hem)
          have hy_le : yF e ≤ (Finset.range (m + 1)).sup yF := Finset.le_sup he_mem
          obtain ⟨z, hz⟩ := hey (yF e) hy_le
          exact Classical.choose_spec (hall e) z hz
      · rintro ⟨k, hkW⟩ hmK
        apply hkW
        left
        simpa using hmK
    have hnotW_comp : ComputablePred fun q : ℕ × ℕ ↦ Nat.pair q.1 q.2 ∉ W n :=
      ComputablePred.computable_of_manyOneReducible
        ⟨fun q ↦ Nat.pair q.1 q.2, _root_.Primrec₂.natPair.to_comp, fun _ ↦ Iff.rfl⟩
        hW_comp.not
    have hre_notK : REPred fun m : ℕ ↦ m ∉ K :=
      (ComputablePred.rePred_exists hnotW_comp).of_eq fun m ↦ (hK_compl m).symm
    exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_rePred_not hre_notK

/-- **Rogers–Mostowski theorem**: `recSet` is `Σ⁰₃`-complete. -/
theorem isSigmaComplete_three_recSet :
    ArithmeticalHierarchy.IsSigmaComplete ∅ 3 (· ∈ recSet) :=
  ⟨isSigma_three_recSet, isSigmaHard_three_recSet⟩

/-- `recSet` does not belong to `Π⁰₃`. -/
theorem not_isPi_three_recSet :
    ¬ TauCeti.ArithmeticalHierarchy.IsPi ∅ 3 (· ∈ recSet) :=
  isSigmaHard_three_recSet.not_isPi

/-! ### `rsepSet` (`Rsep`) and $\Sigma^0_3$ completeness via Shoenfield splitting -/

/-- The index set `Rsep` of Cantor-encoded pairs `p = ⟨a, b⟩` whose coded c.e. domains
`W_a` and `W_b` are computably separable: there exists a computable set `D : Set ℕ` such that
`W_a ⊆ D` and `Disjoint W_b D`. -/
def rsepSet : Set ℕ :=
  {p | ∃ D : Set ℕ, ComputablePred (· ∈ D) ∧
    (Denumerable.ofNat Code p.unpair.1).domSet ⊆ D ∧
    Disjoint (Denumerable.ofNat Code p.unpair.2).domSet D}

/-- Definitional unfolding of `Nat.Partrec.Code.rsepSet`. -/
theorem rsepSet_def :
    rsepSet =
      {p | ∃ D : Set ℕ, ComputablePred (· ∈ D) ∧
        (Denumerable.ofNat Code p.unpair.1).domSet ⊆ D ∧
        Disjoint (Denumerable.ofNat Code p.unpair.2).domSet D} :=
  (rfl)

/-- Membership characterization of `Nat.Partrec.Code.rsepSet`. -/
@[simp, grind =]
theorem mem_rsepSet {p : ℕ} :
    p ∈ rsepSet ↔
      ∃ D : Set ℕ, ComputablePred (· ∈ D) ∧
        (Denumerable.ofNat Code p.unpair.1).domSet ⊆ D ∧
        Disjoint (Denumerable.ofNat Code p.unpair.2).domSet D :=
  Iff.rfl

/-- Cantor-pair membership characterization of `Nat.Partrec.Code.rsepSet`. -/
theorem pair_mem_rsepSet {a b : ℕ} :
    Nat.pair a b ∈ rsepSet ↔
      ∃ D : Set ℕ, ComputablePred (· ∈ D) ∧
        (Denumerable.ofNat Code a).domSet ⊆ D ∧
        Disjoint (Denumerable.ofNat Code b).domSet D := by
  simp [rsepSet]

/-- Code-encoded Cantor-pair membership characterization of `Nat.Partrec.Code.rsepSet`. -/
theorem pair_encode_mem_rsepSet {c d : Code} :
    Nat.pair (encode c) (encode d) ∈ rsepSet ↔
      ∃ D : Set ℕ, ComputablePred (· ∈ D) ∧ c.domSet ⊆ D ∧ Disjoint d.domSet D := by
  simp

/-- Any pair in `rsepSet` has disjoint c.e. domains. -/
theorem disjoint_of_pair_mem_rsepSet {a b : ℕ} (h : Nat.pair a b ∈ rsepSet) :
    Disjoint ((Denumerable.ofNat Code a).domSet (α := ℕ))
      ((Denumerable.ofNat Code b).domSet (α := ℕ)) := by
  obtain ⟨_, _, h1, h2⟩ := pair_mem_rsepSet.1 h
  exact h2.symm.mono_left h1

private theorem mem_rsepSet_iff_exists_stage_separator (p : ℕ) :
    p ∈ rsepSet ↔ ∃ q : ℕ, ∀ x : ℕ,
      (∃ s : ℕ, x ∈ (Denumerable.ofNat Code q.unpair.1).domStage s ∨
        x ∈ (Denumerable.ofNat Code q.unpair.2).domStage s) ∧
      (∀ s t : ℕ, ¬ (x ∈ (Denumerable.ofNat Code q.unpair.1).domStage s ∧
        x ∈ (Denumerable.ofNat Code q.unpair.2).domStage t)) ∧
      (∀ s : ℕ, x ∈ (Denumerable.ofNat Code p.unpair.1).domStage s →
        ∃ t : ℕ, x ∈ (Denumerable.ofNat Code q.unpair.1).domStage t) ∧
      (∀ s : ℕ, x ∈ (Denumerable.ofNat Code p.unpair.2).domStage s →
        ∃ t : ℕ, x ∈ (Denumerable.ofNat Code q.unpair.2).domStage t) := by
  constructor
  · rintro ⟨D, hD, h1D, h2D⟩
    obtain ⟨c₁, hc₁⟩ := rePred_iff_exists_domSet.1 (show REPred (· ∈ D) from hD.to_re)
    obtain ⟨c₂, hc₂⟩ := rePred_iff_exists_domSet.1
      (show REPred (· ∈ Dᶜ) from hD.not.to_re.of_eq fun _ ↦ (Set.mem_compl_iff _ _).symm)
    refine ⟨Nat.pair (encode c₁) (encode c₂), fun x ↦ ?_⟩
    have hc₁' : (Denumerable.ofNat Code
        (Nat.pair (encode c₁) (encode c₂)).unpair.1).domSet (α := ℕ) = D := by
      simpa using hc₁
    have hc₂' : (Denumerable.ofNat Code
        (Nat.pair (encode c₁) (encode c₂)).unpair.2).domSet (α := ℕ) = Dᶜ := by
      simpa using hc₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hx : x ∈ D
      · have hx1 : x ∈ (Denumerable.ofNat Code
            (Nat.pair (encode c₁) (encode c₂)).unpair.1).domSet (α := ℕ) := hc₁' ▸ hx
        obtain ⟨s, hs⟩ := exists_mem_domStage_iff.2 (by simpa [mem_domSet] using hx1)
        exact ⟨s, Or.inl (by simpa using hs)⟩
      · have hx2 : x ∈ (Denumerable.ofNat Code
            (Nat.pair (encode c₁) (encode c₂)).unpair.2).domSet (α := ℕ) := hc₂' ▸ hx
        obtain ⟨s, hs⟩ := exists_mem_domStage_iff.2 (by simpa [mem_domSet] using hx2)
        exact ⟨s, Or.inr (by simpa using hs)⟩
    · rintro s t ⟨hs, ht⟩
      have hx1 : x ∈ D := by
        rw [← hc₁', mem_domSet, encode_nat]
        exact exists_mem_domStage_iff.1 ⟨s, hs⟩
      have hx2 : x ∈ Dᶜ := by
        rw [← hc₂', mem_domSet, encode_nat]
        exact exists_mem_domStage_iff.1 ⟨t, ht⟩
      exact hx2 hx1
    · intro s hs
      have hx : x ∈ D := h1D (mem_domSet.2 (by simpa using exists_mem_domStage_iff.1 ⟨s, hs⟩))
      rw [← hc₁', mem_domSet, encode_nat] at hx
      exact exists_mem_domStage_iff.2 hx
    · intro s hs
      have hx2 : x ∈ (Denumerable.ofNat Code p.unpair.2).domSet (α := ℕ) :=
        mem_domSet.2 (by simpa using exists_mem_domStage_iff.1 ⟨s, hs⟩)
      have hx : x ∈ Dᶜ := Set.disjoint_left.1 h2D hx2
      rw [← hc₂', mem_domSet, encode_nat] at hx
      exact exists_mem_domStage_iff.2 hx
  · rintro ⟨q, hq⟩
    let D : Set ℕ := (Denumerable.ofNat Code q.unpair.1).domSet
    let D' : Set ℕ := (Denumerable.ofNat Code q.unpair.2).domSet
    have hcompl : ∀ x : ℕ, x ∉ D ↔ x ∈ D' := by
      intro x
      obtain ⟨⟨s, hs | hs⟩, hdisj, -, -⟩ := hq x
      · have hxD : x ∈ D := mem_domSet.2 (by simpa using exists_mem_domStage_iff.1 ⟨s, hs⟩)
        refine ⟨fun hnD ↦ False.elim (hnD hxD), fun hxD' ↦ ?_⟩
        obtain ⟨t, ht⟩ := exists_mem_domStage_iff.2 (by simpa [D', mem_domSet] using hxD')
        exact False.elim (hdisj s t ⟨hs, ht⟩)
      · have hxD' : x ∈ D' := mem_domSet.2 (by simpa using exists_mem_domStage_iff.1 ⟨s, hs⟩)
        refine ⟨fun _ ↦ hxD', fun _ hxD ↦ ?_⟩
        obtain ⟨t, ht⟩ := exists_mem_domStage_iff.2 (by simpa [D, mem_domSet] using hxD)
        exact hdisj t s ⟨ht, hs⟩
    have hD_comp : ComputablePred (· ∈ D) :=
      ComputablePred.computable_iff_re_compl_re'.2
        ⟨(Denumerable.ofNat Code q.unpair.1).rePred_mem_domSet,
          (Denumerable.ofNat Code q.unpair.2).rePred_mem_domSet.of_eq fun x ↦
            (hcompl x).symm⟩
    refine ⟨D, hD_comp, ?_, ?_⟩
    · intro x hx
      obtain ⟨s, hs⟩ := exists_mem_domStage_iff.2 (by simpa [mem_domSet] using hx)
      obtain ⟨t, ht⟩ := (hq x).2.2.1 s hs
      exact mem_domSet.2 (by simpa using exists_mem_domStage_iff.1 ⟨t, ht⟩)
    · refine Set.disjoint_left.2 fun x hx hxD ↦ ?_
      obtain ⟨s, hs⟩ := exists_mem_domStage_iff.2 (by simpa [mem_domSet] using hx)
      obtain ⟨t, ht⟩ := (hq x).2.2.2 s hs
      have hxD' : x ∈ D' := mem_domSet.2 (by simpa using exists_mem_domStage_iff.1 ⟨t, ht⟩)
      exact (hcompl x).2 hxD' hxD

/-- Upper bound for `Rsep`: `rsepSet` belongs to `Σ⁰₃`. -/
theorem isSigma_three_rsepSet :
    TauCeti.ArithmeticalHierarchy.IsSigma ∅ 3 (· ∈ rsepSet) := by
  have hp1 : Computable (fun w : (ℕ × ℕ) × ℕ ↦ w.1.1.unpair.1) :=
    _root_.Primrec.fst.to_comp.comp
      (_root_.Primrec.unpair.to_comp.comp (Computable.fst.comp Computable.fst))
  have hp2 : Computable (fun w : (ℕ × ℕ) × ℕ ↦ w.1.1.unpair.2) :=
    _root_.Primrec.snd.to_comp.comp
      (_root_.Primrec.unpair.to_comp.comp (Computable.fst.comp Computable.fst))
  have hq1 : Computable (fun w : (ℕ × ℕ) × ℕ ↦ w.1.2.unpair.1) :=
    _root_.Primrec.fst.to_comp.comp
      (_root_.Primrec.unpair.to_comp.comp (Computable.snd.comp Computable.fst))
  have hq2 : Computable (fun w : (ℕ × ℕ) × ℕ ↦ w.1.2.unpair.2) :=
    _root_.Primrec.snd.to_comp.comp
      (_root_.Primrec.unpair.to_comp.comp (Computable.snd.comp Computable.fst))
  have hx : Computable (fun w : (ℕ × ℕ) × ℕ ↦ w.2) := Computable.snd
  have h1 := isPi_two_exists_or_domStage hq1 hq2 hx
  have h2 := isPi_two_forall_not_and_domStage hq1 hq2 hx
  have h3 := isPi_two_forall_imp_exists_domStage hp1 hq1 hx
  have h4 := isPi_two_forall_imp_exists_domStage hp2 hq2 hx
  have hbody := (h1.and h2).and (h3.and h4)
  exact isSigma_succ_iff.2
    ⟨_, hbody.forall_nat.of_eq fun _ ↦ forall_congr' fun _ ↦ and_assoc,
      fun p ↦ mem_rsepSet_iff_exists_stage_separator p⟩

/-- Shoenfield splitting reduction lemma: an index `a` lies in `recSet` if and only if the pair
of Shoenfield splitting codes `(shoenfieldBCode a, shoenfieldCCode a)` lies in `rsepSet`. -/
theorem mem_recSet_iff_shoenfield_mem_rsepSet (a : ℕ) :
    a ∈ recSet ↔ Nat.pair (encode (shoenfieldBCode a)) (encode (shoenfieldCCode a)) ∈ rsepSet := by
  rw [mem_recSet_iff_computablePred_shoenfieldA, pair_encode_mem_rsepSet,
    domSet_shoenfieldBCode, domSet_shoenfieldCCode]
  constructor
  · intro hA
    have hAB : (shoenfieldB a).oracle ≤ᵀ (∅ : Set ℕ).oracle :=
      (turingReducible_shoenfieldB a).trans ((Set.turingReducible_empty_iff (shoenfieldA a)).2 hA)
    exact ⟨shoenfieldB a, (Set.turingReducible_empty_iff (shoenfieldB a)).1 hAB,
      Set.Subset.rfl, (disjoint_shoenfieldB_shoenfieldC a).symm⟩
  · rintro ⟨D, hD, hBD, hCD⟩
    have hAD : (shoenfieldA a).oracle ≤ᵀ D.oracle :=
      turingReducible_shoenfieldA_of_separates hD.to_re hBD hCD
    have hD0 : D.oracle ≤ᵀ (∅ : Set ℕ).oracle :=
      (Set.turingReducible_empty_iff D).2 hD
    exact (Set.turingReducible_empty_iff (shoenfieldA a)).1 (hAD.trans hD0)

/-- The computable Shoenfield splitting compiler witnesses `recSet ≤₀ rsepSet`. -/
theorem manyOneReducible_recSet_rsepSet : (· ∈ recSet) ≤₀ (· ∈ rsepSet) :=
  ⟨fun a ↦ Nat.pair (encode (shoenfieldBCode a)) (encode (shoenfieldCCode a)),
    _root_.Primrec₂.natPair.to_comp.comp
      (Computable.encode.comp computable_shoenfieldBCode)
      (Computable.encode.comp computable_shoenfieldCCode),
    mem_recSet_iff_shoenfield_mem_rsepSet⟩

/-- Lower bound for `Rsep`: `rsepSet` is `Σ⁰₃`-hard. -/
theorem isSigmaHard_three_rsepSet :
    ArithmeticalHierarchy.IsSigmaHard ∅ 3 (· ∈ rsepSet) :=
  isSigmaHard_three_recSet.of_manyOneReducible manyOneReducible_recSet_rsepSet

/-- `rsepSet` is `Σ⁰₃`-complete. -/
theorem isSigmaComplete_three_rsepSet :
    ArithmeticalHierarchy.IsSigmaComplete ∅ 3 (· ∈ rsepSet) :=
  ⟨isSigma_three_rsepSet, isSigmaHard_three_rsepSet⟩

/-- `rsepSet` does not belong to `Π⁰₃`. -/
theorem not_isPi_three_rsepSet :
    ¬ TauCeti.ArithmeticalHierarchy.IsPi ∅ 3 (· ∈ rsepSet) :=
  isSigmaHard_three_rsepSet.not_isPi

/-! ### Basic examples and non-membership -/

/-- The constant zero program has total, hence computable, domain `Set.univ`, so its code lies in
`recSet`. -/
theorem encode_zero_mem_recSet : encode Code.zero ∈ recSet := by
  rw [mem_recSet_encode]
  have hcomp : ComputablePred fun _ : ℕ ↦ True :=
    Computable.computablePred (by simpa using Computable.const true)
  exact hcomp.of_eq fun x ↦ by simp [eval, pure, PFun.pure]

/-- There exists an index (coding the diagonal halting set) not belonging to `recSet`. -/
theorem exists_not_mem_recSet : ∃ a : ℕ, a ∉ recSet := by
  obtain ⟨c, hc⟩ := rePred_iff_exists_domSet.1
    Nat.Partrec.isOneOneComplete_diagonalHaltingSet.rePred
  refine ⟨encode c, fun ha ↦ ?_⟩
  have hcomp : ComputablePred (· ∈ Nat.Partrec.diagonalHaltingSet) := by
    rw [← hc]
    simpa [mem_domSet] using mem_recSet_iff_computablePred_domSet.1 ha
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred hcomp

/-- The total code `Code.zero` and the everywhere-divergent code `rfind' (comp succ zero)` have
disjoint domains separated by `Set.univ`, so their encoded pair lies in `rsepSet`. -/
theorem pair_encode_zero_divergent_mem_rsepSet :
    Nat.pair (encode Code.zero) (encode (rfind' (comp succ zero))) ∈ rsepSet := by
  rw [pair_encode_mem_rsepSet]
  have huniv : ComputablePred (· ∈ (Set.univ : Set ℕ)) :=
    Computable.computablePred (by simpa using Computable.const true)
  have hdiv : (rfind' (comp succ zero)).domSet (α := ℕ) = ∅ := by
    have hA := shoenfieldA_encode_divergent
    rw [shoenfieldA_eq_domSet, Denumerable.ofNat_encode] at hA
    exact hA
  refine ⟨Set.univ, huniv, Set.subset_univ _, ?_⟩
  rw [hdiv]
  exact Set.empty_disjoint Set.univ

/-- Pairing `encode Code.zero` with itself fails to lie in `rsepSet`, since `Code.zero` has
nonempty domain `Set.univ`. -/
theorem pair_encode_zero_zero_notMem_rsepSet :
    Nat.pair (encode Code.zero) (encode Code.zero) ∉ rsepSet := by
  intro hmem
  have hdisj := disjoint_of_pair_mem_rsepSet hmem
  have h0 : (0 : ℕ) ∈ (Denumerable.ofNat Code (encode Code.zero)).domSet (α := ℕ) := by
    simp [eval, pure, PFun.pure]
  exact Set.disjoint_left.1 hdisj h0 h0

/-- There exists an index `a` (for the diagonal halting set) whose Shoenfield splitting pair
`(shoenfieldBCode a, shoenfieldCCode a)` does not belong to `rsepSet`. -/
theorem exists_shoenfield_not_mem_rsepSet :
    ∃ a : ℕ, Nat.pair (encode (shoenfieldBCode a)) (encode (shoenfieldCCode a)) ∉ rsepSet := by
  obtain ⟨a, ha⟩ := exists_not_mem_recSet
  exact ⟨a, mt (mem_recSet_iff_shoenfield_mem_rsepSet a).2 ha⟩

end Nat.Partrec.Code

end
