/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Computability.TuringDegree.MindChange
public import PaperLib.Computability.Halting.Completeness
public import TauCeti.Computability.Hierarchy.Basic

import PaperLib.Computability.TuringDegree.DeltaTwo
import TauCeti.Computability.Enumeration.Code
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.RE

/-!
# Many-One Completeness in the Arithmetical and Ershov Difference Hierarchies

This module develops universe-polymorphic many-one completeness across the relativized
arithmetical hierarchy ($\Sigma^0_n(Z)$ and $\Pi^0_n(Z)$) and Ershov's finite difference
hierarchy ($n$-computably enumerable predicates), together with canonical complete index sets and
jump differences under standard Lean axioms:

1. **Hierarchy completeness predicates**: `IsSigmaManyOneComplete`, `IsPiManyOneComplete`,
   `IsNCEPred`, and `IsNCEManyOneComplete` on `Primcodable` domains, with universe lifting,
   transfer across `≤₀` and `ManyOneEquiv`, complementation duality, and bridges to
   `REPred.IsManyOneComplete` and differences of c.e. predicates (`isNCEPred_two_iff_sdiff_rePred`).
2. **Completeness of iterated jumps**: `isSigmaManyOneComplete_iterate_jump` and
   `isPiManyOneComplete_compl_iterate_jump` for `Set.jump^[n + 1] Z` and its complement, level-`1`
   specializations to `(∅ : Set ℕ).jump` and `diagonalHaltingSet`, and hierarchy separation.
3. **Domain-cardinality index sets**: `infiniteDomIndexSet` ($\mathbf{Inf}$) and
   `finiteDomIndexSet` ($\mathbf{Fin}$), proving $\Pi^0_2$- and $\Sigma^0_2$-completeness.
4. **Difference-complete sets at level `2`**: `dceCompleteSet`, proving `2`-c.e. membership,
   many-one completeness, and strict separation from $\Sigma^0_1 \cup \Pi^0_1$.

## Main declarations

- `PaperLib.Computability.IsSigmaManyOneComplete`, `PaperLib.Computability.IsPiManyOneComplete`,
  `PaperLib.Computability.IsNCEPred`, `PaperLib.Computability.IsNCEManyOneComplete`.
- `PaperLib.Computability.isNCEPred_mem_iff_isNCE`,
  `PaperLib.Computability.isNCEPred_one_iff_rePred`,
  `PaperLib.Computability.isNCEPred_two_iff_sdiff_rePred`,
  `PaperLib.Computability.isPiManyOneComplete_not_iff`,
  `PaperLib.Computability.isSigmaManyOneComplete_empty_one_iff`,
  `PaperLib.Computability.isNCEManyOneComplete_one_iff`.
- `PaperLib.Computability.isSigmaManyOneComplete_iterate_jump`,
  `PaperLib.Computability.isPiManyOneComplete_compl_iterate_jump`,
  `PaperLib.Computability.isPiManyOneComplete_compl_jump_empty`,
  `PaperLib.Computability.isPiManyOneComplete_compl_diagonalHaltingSet`.
- `PaperLib.Computability.infiniteDomIndexSet`, `PaperLib.Computability.finiteDomIndexSet`,
  `PaperLib.Computability.isPiManyOneComplete_infiniteDomIndexSet`,
  `PaperLib.Computability.isSigmaManyOneComplete_finiteDomIndexSet`.
- `PaperLib.Computability.dceCompleteSet`, `PaperLib.Computability.isNCE_two_dceCompleteSet`,
  `PaperLib.Computability.isNCEManyOneComplete_two_dceCompleteSet`,
  `PaperLib.Computability.not_isSigma_one_dceCompleteSet`,
  `PaperLib.Computability.not_isPi_one_dceCompleteSet`.
-/

public section

open Encodable Denumerable Nat.Partrec
open TauCeti.ArithmeticalHierarchy TauCeti.Approximation
open PaperLib.Approximation PaperLib.ArithmeticalHierarchy

section InternalHelpers

namespace PaperLib.Computability

private theorem computableIn_empty_iff {α β : Type*} [Primcodable α] [Primcodable β] {g : α → β} :
    ComputableIn {(∅ : Set ℕ).oracle} g ↔ Computable g :=
  ⟨fun hg ↦ by rw [Set.oracle_empty] at hg; exact hg.partrec_of_const, Computable.computableIn⟩

private theorem computableIn_decode_bool_getD {O : Set (ℕ →. ℕ)} {α : Type*} [Primcodable α]
    {b : α → Bool} (hb : ComputableIn O b) :
    ComputableIn O (fun m : ℕ ↦ ((decode (α := α) m).map b).getD false) := by
  have hc : ComputableIn O (fun m : ℕ ↦ (decode (α := α) m).isSome) :=
    (Primrec.option_isSome.comp Primrec.decode).computableIn
  have hcond := Nat.RecursiveIn.cond hc hb (Nat.Primrec.const 0).recursiveIn
  have hnat : ComputableIn O
      (fun m : ℕ ↦ ((decode (α := α) m).map fun x ↦ encode (b x)).getD 0) :=
    RecursiveIn.iff_nat.2 (hcond.of_eq fun m ↦ by cases e : decode (α := α) m <;> simp [e])
  refine ((Primrec.beq.comp Primrec.id (Primrec.const (encode true))).computableIn.comp
    hnat).of_eq fun m ↦ ?_
  cases e : decode (α := α) m with
  | none => simp [e]
  | some x => cases hbx : b x <;> simp [e, hbx]

private theorem isSigma_decode_exists :
    ∀ {n : ℕ} {Z : Set ℕ} {α : Type*} [Primcodable α] {p : α → Prop},
      IsSigma Z n p → IsSigma Z n (fun m : ℕ ↦ ∃ a : α, decode (α := α) m = some a ∧ p a)
  | 0, Z, α, _, p, hp => by
    obtain ⟨b, hb, heq⟩ := isSigma_zero_iff.1 hp
    refine isSigma_zero_iff.2 ⟨fun m ↦ ((decode (α := α) m).map b).getD false,
      computableIn_decode_bool_getD hb, fun m ↦ ?_⟩
    cases e : decode (α := α) m with
    | none => simp [e]
    | some a => simpa [e] using heq a
  | n + 1, Z, α, _, p, hp => by
    obtain ⟨r, hr, heq⟩ := isSigma_succ_iff.1 hp
    have hnot_r : IsSigma Z n (fun m : ℕ ↦
        ∃ q : α × ℕ, decode (α := α × ℕ) m = some q ∧ ¬ r q) :=
      isSigma_decode_exists (isSigma_not_iff.2 hr)
    have hpi_all : IsPi Z n (fun m : ℕ ↦ ∀ q : α × ℕ, decode (α := α × ℕ) m = some q → r q) :=
      isSigma_not_iff.1 (hnot_r.of_eq fun m ↦ by push Not; rfl)
    have hpair_comp : ComputableIn {Z.oracle} (fun x : ℕ × ℕ ↦ Nat.pair x.1 x.2) :=
      Primrec.encode.computableIn
    have hpi_imp : IsPi Z n
        (fun x : ℕ × ℕ ↦ ∀ a : α, decode (α := α) x.1 = some a → r (a, x.2)) :=
      (hpi_all.preimage hpair_comp).of_eq fun ⟨m, y⟩ ↦ by
        cases e : decode (α := α) m <;> simp [decode_prod_val, e]
    have hisSome_comp : ComputableIn {Z.oracle} (fun x : ℕ × ℕ ↦ (decode (α := α) x.1).isSome) :=
      (Primrec.option_isSome.comp (Primrec.decode.comp Primrec.fst)).computableIn
    have hpi_some : IsPi Z n (fun x : ℕ × ℕ ↦ (decode (α := α) x.1).isSome = true) :=
      (isPi_zero_iff.2 (isSigma_zero_iff.2 ⟨_, hisSome_comp, fun _ ↦ Iff.rfl⟩)).of_le
        (Nat.zero_le n)
    refine isSigma_succ_iff.2 ⟨_, hpi_some.and hpi_imp, fun m ↦ ?_⟩
    cases e : decode (α := α) m with
    | none => simp [e]
    | some a =>
      simp only [e, Option.isSome_some, true_and, Option.some.injEq, forall_eq']
      simpa using heq a

private theorem isPi_decode_forall {n : ℕ} {Z : Set ℕ} {α : Type*} [Primcodable α]
    {p : α → Prop} (hp : IsPi Z n p) :
    IsPi Z n (fun m : ℕ ↦ ∀ a : α, decode (α := α) m = some a → p a) :=
  isSigma_not_iff.1 ((isSigma_decode_exists (isSigma_not_iff.2 hp)).of_eq fun _ ↦ by push Not; rfl)

private theorem rePred_decode_exists {α : Type*} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    REPred (fun m : ℕ ↦ ∃ a : α, decode (α := α) m = some a ∧ p a) :=
  isSigma_one_empty_iff_rePred.1 (isSigma_decode_exists (isSigma_one_empty_iff_rePred.2 hp))

private theorem converges_cond_indicator_iff_pred {α : Type*} {f : ℕ → α → Bool} {p : α → Prop} :
    Converges (fun s x ↦ cond (f s x) (1 : ℕ) 0) ({x | p x}.indicator 1) ↔
      ∀ x, ∃ s₀, ∀ s, s₀ ≤ s → (f s x = true ↔ p x) := by
  have hpt : ∀ (b : Bool) (x : α),
      cond b (1 : ℕ) 0 = ({x | p x}.indicator 1 x) ↔ (b = true ↔ p x) :=
    fun b x ↦ by by_cases hx : p x <;> cases b <;> simp [hx]
  simp only [converges_iff_forall_exists, hpt]

private theorem mindChangesUpTo_congr_at {α₁ α₂ β : Type*} {f₁ : ℕ → α₁ → β} {f₂ : ℕ → α₂ → β}
    {x₁ : α₁} {x₂ : α₂} (h : ∀ s, f₁ s x₁ = f₂ s x₂) (S : ℕ) :
    mindChangesUpTo f₁ S x₁ = mindChangesUpTo f₂ S x₂ := by
  have hm : mindChangeStages f₁ x₁ = mindChangeStages f₂ x₂ := by
    ext s; simp [mem_mindChangeStages_iff, h]
  rw [mindChangesUpTo_def, mindChangesUpTo_def, hm]

private def anyUpTo {α : Type*} (g : α → ℕ → Bool) : α → ℕ → Bool
  | _, 0 => false
  | a, k + 1 => anyUpTo g a k || g a k

private theorem anyUpTo_eq_true_iff {α : Type*} (g : α → ℕ → Bool) (a : α) :
    ∀ k : ℕ, anyUpTo g a k = true ↔ ∃ i < k, g a i = true
  | 0 => by simp [anyUpTo]
  | k + 1 => by
    simp only [anyUpTo, Bool.or_eq_true, anyUpTo_eq_true_iff g a k, Nat.lt_succ_iff_lt_or_eq]
    exact ⟨fun h ↦ h.elim (fun ⟨i, hi, hgi⟩ ↦ ⟨i, Or.inl hi, hgi⟩) (fun hgk ↦ ⟨k, Or.inr rfl, hgk⟩),
      fun ⟨i, hi, hgi⟩ ↦ hi.elim (fun hlt ↦ Or.inl ⟨i, hlt, hgi⟩) (fun heq ↦ Or.inr (heq ▸ hgi))⟩

private theorem computable₂_anyUpTo {α : Type*} [Primcodable α] {g : α → ℕ → Bool}
    (hg : Computable₂ g) : Computable₂ (anyUpTo g) := by
  have hstep : Computable₂ (fun (p : α × ℕ) (q : ℕ × Bool) ↦ q.2 || g p.1 q.1) :=
    Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
      (hg.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
  refine (Computable.nat_rec Computable.snd (Computable.const false) hstep).of_eq fun ⟨a, k⟩ ↦ ?_
  dsimp only; induction k with | zero => rfl | succ k ih => exact congrArg (· || g a k) ih

private def allUpTo {α : Type*} (g : α → ℕ → Bool) : α → ℕ → Bool
  | _, 0 => true
  | a, k + 1 => allUpTo g a k && g a k

private theorem allUpTo_eq_true_iff {α : Type*} (g : α → ℕ → Bool) (a : α) :
    ∀ k : ℕ, allUpTo g a k = true ↔ ∀ i < k, g a i = true
  | 0 => by simp [allUpTo]
  | k + 1 => by
    simp only [allUpTo, Bool.and_eq_true, allUpTo_eq_true_iff g a k, Nat.lt_succ_iff_lt_or_eq]
    exact ⟨fun ⟨h₁, h₂⟩ i hi ↦ hi.elim (h₁ i) (fun heq ↦ heq ▸ h₂),
      fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), h k (Or.inr rfl)⟩⟩

private theorem computable₂_allUpTo {α : Type*} [Primcodable α] {g : α → ℕ → Bool}
    (hg : Computable₂ g) : Computable₂ (allUpTo g) := by
  have hstep : Computable₂ (fun (p : α × ℕ) (q : ℕ × Bool) ↦ q.2 && g p.1 q.1) :=
    Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
      (hg.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
  refine (Computable.nat_rec Computable.snd (Computable.const true) hstep).of_eq fun ⟨a, k⟩ ↦ ?_
  dsimp only; induction k with | zero => rfl | succ k ih => exact congrArg (· && g a k) ih

private theorem infinite_nat_set_iff_forall_exists_ge {S : Set ℕ} :
    S.Infinite ↔ ∀ m : ℕ, ∃ x ∈ S, m ≤ x := by
  refine ⟨fun hinf m ↦ ?_, fun h hfin ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    exact hinf ((Set.finite_Iio m).subset fun x hx ↦ hnot x hx)
  · obtain ⟨x, hx, hMx⟩ := h (hfin.toFinset.sup id + 1)
    have hxle : x ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.2 hx); omega
end PaperLib.Computability

end InternalHelpers

/-! ### Many-one completeness in the arithmetical hierarchy -/

section ArithmeticalCompleteness

namespace PaperLib.Computability

/-- A predicate `q` on a `Primcodable` type `β` is **$\Sigma^0_n(Z)$-many-one complete** if
`IsSigma Z n q` holds and every $\Sigma^0_n(Z)$ predicate on `ℕ` is many-one reducible to `q`. -/
def IsSigmaManyOneComplete (Z : Set ℕ) (n : ℕ) {β : Type*} [Primcodable β] (q : β → Prop) : Prop :=
  IsSigma Z n q ∧ ∀ p : ℕ → Prop, IsSigma Z n p → p ≤₀ q

theorem isSigmaManyOneComplete_def (Z : Set ℕ) (n : ℕ) {β : Type*} [Primcodable β] (q : β → Prop) :
    IsSigmaManyOneComplete Z n q = (IsSigma Z n q ∧ ∀ p : ℕ → Prop, IsSigma Z n p → p ≤₀ q) := by
  rfl

@[grind =]
theorem isSigmaManyOneComplete_iff {Z : Set ℕ} {n : ℕ} {β : Type*} [Primcodable β] {q : β → Prop} :
    IsSigmaManyOneComplete Z n q ↔ IsSigma Z n q ∧ ∀ p : ℕ → Prop, IsSigma Z n p → p ≤₀ q := Iff.rfl

/-- A predicate `q` on a `Primcodable` type `β` is **$\Pi^0_n(Z)$-many-one complete** if
`IsPi Z n q` holds and every $\Pi^0_n(Z)$ predicate on `ℕ` is many-one reducible to `q`. -/
def IsPiManyOneComplete (Z : Set ℕ) (n : ℕ) {β : Type*} [Primcodable β] (q : β → Prop) : Prop :=
  IsPi Z n q ∧ ∀ p : ℕ → Prop, IsPi Z n p → p ≤₀ q

theorem isPiManyOneComplete_def (Z : Set ℕ) (n : ℕ) {β : Type*} [Primcodable β] (q : β → Prop) :
    IsPiManyOneComplete Z n q = (IsPi Z n q ∧ ∀ p : ℕ → Prop, IsPi Z n p → p ≤₀ q) := by rfl

@[grind =]
theorem isPiManyOneComplete_iff {Z : Set ℕ} {n : ℕ} {β : Type*} [Primcodable β] {q : β → Prop} :
    IsPiManyOneComplete Z n q ↔ IsPi Z n q ∧ ∀ p : ℕ → Prop, IsPi Z n p → p ≤₀ q := Iff.rfl

variable {Z : Set ℕ} {n : ℕ} {α β : Type*} [Primcodable α] [Primcodable β]

/-- Many-one reducibility pulls back $\Sigma^0_n(Z)$ membership. -/
theorem isSigma_of_manyOneReducible {p : α → Prop} {q : β → Prop} (hred : p ≤₀ q)
    (hq : IsSigma Z n q) : IsSigma Z n p :=
  let ⟨_, hf, hiff⟩ := hred; (hq.preimage hf.computableIn).of_eq fun x ↦ (hiff x).symm

/-- Many-one reducibility pulls back $\Pi^0_n(Z)$ membership. -/
theorem isPi_of_manyOneReducible {p : α → Prop} {q : β → Prop} (hred : p ≤₀ q)
    (hq : IsPi Z n q) : IsPi Z n p :=
  let ⟨_, hf, hiff⟩ := hred; (hq.preimage hf.computableIn).of_eq fun x ↦ (hiff x).symm

/-- Many-one reducibility pulls back $\Delta^0_n(Z)$ membership. -/
theorem isDelta_of_manyOneReducible {p : α → Prop} {q : β → Prop} (hred : p ≤₀ q)
    (hq : IsDelta Z n q) : IsDelta Z n p :=
  let ⟨_, hf, hiff⟩ := hred; (hq.preimage hf.computableIn).of_eq fun x ↦ (hiff x).symm

/-- Every $\Sigma^0_n(Z)$-many-one complete predicate belongs to $\Sigma^0_n(Z)$. -/
theorem IsSigmaManyOneComplete.isSigma {q : β → Prop} (hq : IsSigmaManyOneComplete Z n q) :
    IsSigma Z n q := hq.1

/-- Every $\Pi^0_n(Z)$-many-one complete predicate belongs to $\Pi^0_n(Z)$. -/
theorem IsPiManyOneComplete.isPi {q : β → Prop} (hq : IsPiManyOneComplete Z n q) :
    IsPi Z n q := hq.1

/-- Universe-polymorphic lifting for `IsSigmaManyOneComplete`: every $\Sigma^0_n(Z)$ predicate on
any `Primcodable` carrier `α` reduces many-one to `q`. -/
theorem IsSigmaManyOneComplete.manyOneReducible {q : β → Prop}
    (hq : IsSigmaManyOneComplete Z n q) {p : α → Prop} (hp : IsSigma Z n p) : p ≤₀ q :=
  ManyOneReducible.trans ⟨encode, Computable.encode, fun a ↦ by simp [encodek]⟩
    (hq.2 _ (isSigma_decode_exists hp))

/-- Universe-polymorphic lifting for `IsPiManyOneComplete`: every $\Pi^0_n(Z)$ predicate on any
`Primcodable` carrier `α` reduces many-one to `q`. -/
theorem IsPiManyOneComplete.manyOneReducible {q : β → Prop}
    (hq : IsPiManyOneComplete Z n q) {p : α → Prop} (hp : IsPi Z n p) : p ≤₀ q :=
  ManyOneReducible.trans ⟨encode, Computable.encode, fun a ↦ by simp [encodek]⟩
    (hq.2 _ (isPi_decode_forall hp))

/-- Transfer of $\Sigma^0_n(Z)$-many-one completeness upward along a many-one reduction inside
$\Sigma^0_n(Z)$. -/
theorem IsSigmaManyOneComplete.of_manyOneReducible {q₀ : α → Prop} {q : β → Prop}
    (hq₀ : IsSigmaManyOneComplete Z n q₀) (hq : IsSigma Z n q) (hred : q₀ ≤₀ q) :
    IsSigmaManyOneComplete Z n q := ⟨hq, fun p hp ↦ (hq₀.2 p hp).trans hred⟩

/-- Transfer of $\Pi^0_n(Z)$-many-one completeness upward along a many-one reduction inside
$\Pi^0_n(Z)$. -/
theorem IsPiManyOneComplete.of_manyOneReducible {q₀ : α → Prop} {q : β → Prop}
    (hq₀ : IsPiManyOneComplete Z n q₀) (hq : IsPi Z n q) (hred : q₀ ≤₀ q) :
    IsPiManyOneComplete Z n q := ⟨hq, fun p hp ↦ (hq₀.2 p hp).trans hred⟩

/-- Any two $\Sigma^0_n(Z)$-many-one complete predicates are many-one equivalent. -/
theorem IsSigmaManyOneComplete.manyOneEquiv {p : α → Prop} {q : β → Prop}
    (hp : IsSigmaManyOneComplete Z n p) (hq : IsSigmaManyOneComplete Z n q) : ManyOneEquiv p q :=
  ⟨hq.manyOneReducible hp.1, hp.manyOneReducible hq.1⟩

/-- Any two $\Pi^0_n(Z)$-many-one complete predicates are many-one equivalent. -/
theorem IsPiManyOneComplete.manyOneEquiv {p : α → Prop} {q : β → Prop}
    (hp : IsPiManyOneComplete Z n p) (hq : IsPiManyOneComplete Z n q) : ManyOneEquiv p q :=
  ⟨hq.manyOneReducible hp.1, hp.manyOneReducible hq.1⟩

/-- Many-one equivalence preserves and reflects $\Sigma^0_n(Z)$-many-one completeness. -/
theorem isSigmaManyOneComplete_congr_manyOneEquiv {p : α → Prop} {q : β → Prop}
    (h : ManyOneEquiv p q) : IsSigmaManyOneComplete Z n p ↔ IsSigmaManyOneComplete Z n q :=
  ⟨fun hp ↦ hp.of_manyOneReducible (isSigma_of_manyOneReducible h.2 hp.1) h.1,
    fun hq ↦ hq.of_manyOneReducible (isSigma_of_manyOneReducible h.1 hq.1) h.2⟩

/-- Many-one equivalence preserves and reflects $\Pi^0_n(Z)$-many-one completeness. -/
theorem isPiManyOneComplete_congr_manyOneEquiv {p : α → Prop} {q : β → Prop}
    (h : ManyOneEquiv p q) : IsPiManyOneComplete Z n p ↔ IsPiManyOneComplete Z n q :=
  ⟨fun hp ↦ hp.of_manyOneReducible (isPi_of_manyOneReducible h.2 hp.1) h.1,
    fun hq ↦ hq.of_manyOneReducible (isPi_of_manyOneReducible h.1 hq.1) h.2⟩

/-- Complementation duality: `fun x ↦ ¬ q x` is $\Pi^0_n(Z)$-many-one complete if and only if
`q` is $\Sigma^0_n(Z)$-many-one complete. -/
theorem isPiManyOneComplete_not_iff {q : β → Prop} :
    IsPiManyOneComplete Z n (fun x ↦ ¬ q x) ↔ IsSigmaManyOneComplete Z n q := by
  rw [isPiManyOneComplete_iff, isSigmaManyOneComplete_iff, isPi_not_iff]
  refine and_congr_right fun _ ↦ ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · exact manyOneReducible_compl_iff.1 (h _ (isPi_not_iff.2 hp))
  · have hred := (h _ (isSigma_not_iff.2 hp)).compl
    exact ⟨hred.choose, hred.choose_spec.1, fun m ↦ by simpa [not_not] using hred.choose_spec.2 m⟩

/-- Symmetric complementation duality: `fun x ↦ ¬ q x` is $\Sigma^0_n(Z)$-many-one complete if
and only if `q` is $\Pi^0_n(Z)$-many-one complete. -/
theorem isSigmaManyOneComplete_not_iff {q : β → Prop} :
    IsSigmaManyOneComplete Z n (fun x ↦ ¬ q x) ↔ IsPiManyOneComplete Z n q := by
  rw [← isPiManyOneComplete_not_iff]; simp only [not_not]

/-- Set-complement form of $\Pi^0_n(Z) / \Sigma^0_n(Z)$ completeness duality. -/
theorem isPiManyOneComplete_compl_iff {B : Set β} :
    IsPiManyOneComplete Z n (· ∈ Bᶜ) ↔ IsSigmaManyOneComplete Z n (· ∈ B) :=
  isPiManyOneComplete_not_iff

/-- Set-complement form of $\Sigma^0_n(Z) / \Pi^0_n(Z)$ completeness duality. -/
theorem isSigmaManyOneComplete_compl_iff {B : Set β} :
    IsSigmaManyOneComplete Z n (· ∈ Bᶜ) ↔ IsPiManyOneComplete Z n (· ∈ B) :=
  isSigmaManyOneComplete_not_iff

/-- At the empty oracle and level `1`, $\Sigma^0_1(\emptyset)$-many-one completeness coincides
with `REPred.IsManyOneComplete`. -/
theorem isSigmaManyOneComplete_empty_one_iff {q : β → Prop} :
    IsSigmaManyOneComplete ∅ 1 q ↔ REPred.IsManyOneComplete q := by
  rw [isSigmaManyOneComplete_iff, REPred.isManyOneComplete_iff, isSigma_one_empty_iff_rePred]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ imp_congr_left isSigma_one_empty_iff_rePred

end PaperLib.Computability

end ArithmeticalCompleteness

/-! ### Universe-polymorphic $n$-c.e. predicates and Ershov completeness -/

namespace PaperLib.Computability

/-- A predicate `p` on a `Primcodable` type `α` is **`n`-computably enumerable** (`IsNCEPred n p`)
if its `{0, 1}`-indicator is the pointwise limit of a uniformly computable Boolean approximation
`f : ℕ → α → Bool` initialized to `false` at stage `0` with uniform mind-change bound `n`. -/
def IsNCEPred (n : ℕ) {α : Type*} [Primcodable α] (p : α → Prop) : Prop :=
  ∃ f : ℕ → α → Bool, Computable₂ f ∧ (∀ x, f 0 x = false) ∧
    Converges (fun s x ↦ cond (f s x) (1 : ℕ) 0) ({x | p x}.indicator 1) ∧
    HasMindChangeBound f (fun _ ↦ n)

theorem isNCEPred_def (n : ℕ) {α : Type*} [Primcodable α] (p : α → Prop) :
    IsNCEPred n p = (∃ f : ℕ → α → Bool, Computable₂ f ∧ (∀ x, f 0 x = false) ∧
      Converges (fun s x ↦ cond (f s x) (1 : ℕ) 0) ({x | p x}.indicator 1) ∧
      HasMindChangeBound f (fun _ ↦ n)) := by rfl

@[grind =]
theorem isNCEPred_iff {n : ℕ} {α : Type*} [Primcodable α] {p : α → Prop} :
    IsNCEPred n p ↔ ∃ f : ℕ → α → Bool, Computable₂ f ∧ (∀ x, f 0 x = false) ∧
      Converges (fun s x ↦ cond (f s x) (1 : ℕ) 0) ({x | p x}.indicator 1) ∧
      HasMindChangeBound f (fun _ ↦ n) := Iff.rfl

/-- On `Set ℕ`, `IsNCEPred n (· ∈ A)` coincides with `PaperLib.Approximation.IsNCE n A`. -/
@[grind =]
theorem isNCEPred_mem_iff_isNCE {n : ℕ} {A : Set ℕ} : IsNCEPred n (· ∈ A) ↔ IsNCE n A :=
  isNCE_iff.symm

end PaperLib.Computability

section IsNCEPredAPI

namespace PaperLib.Computability

variable {m n : ℕ} {α β : Type*} [Primcodable α] [Primcodable β]

/-- Pointwise equivalence preserves `IsNCEPred`. -/
theorem IsNCEPred.of_eq {p q : α → Prop} (hp : IsNCEPred n p) (heq : ∀ x, p x ↔ q x) :
    IsNCEPred n q := by
  have hset : {x | p x} = {x | q x} := Set.ext heq; simpa [IsNCEPred, hset] using hp

/-- Monotonicity of `IsNCEPred` in the mind-change bound `n`. -/
theorem IsNCEPred.mono (hmn : m ≤ n) {p : α → Prop} (hp : IsNCEPred m p) : IsNCEPred n p :=
  let ⟨f, hf, h0, hconv, hbnd⟩ := hp; ⟨f, hf, h0, hconv, hbnd.mono fun _ ↦ hmn⟩

/-- Computable preimages preserve `IsNCEPred`. -/
theorem IsNCEPred.preimage {q : β → Prop} (hq : IsNCEPred n q) {g : α → β} (hg : Computable g) :
    IsNCEPred n (fun x ↦ q (g x)) := by
  obtain ⟨f, hf, h0, hconv, hbnd⟩ := hq
  refine ⟨fun s x ↦ f s (g x), hf.comp Computable.fst (hg.comp Computable.snd),
    fun x ↦ h0 (g x), converges_cond_indicator_iff_pred.2 fun x ↦ ?_,
    hasMindChangeBound_iff.2 fun x S ↦ ?_⟩
  · exact converges_cond_indicator_iff_pred.1 hconv (g x)
  · rw [mindChangesUpTo_congr_at (f₁ := fun s x ↦ f s (g x)) (f₂ := f) (x₁ := x) (x₂ := g x)
      (fun _ ↦ rfl)]
    exact hasMindChangeBound_iff.1 hbnd (g x) S

/-- Many-one reducibility pulls back `IsNCEPred`. -/
theorem IsNCEPred.of_manyOneReducible {p : α → Prop} {q : β → Prop} (hred : p ≤₀ q)
    (hq : IsNCEPred n q) : IsNCEPred n p :=
  let ⟨_, hg, hiff⟩ := hred; (hq.preimage hg).of_eq fun x ↦ (hiff x).symm

/-- Many-one equivalence preserves and reflects `IsNCEPred`. -/
theorem isNCEPred_congr_manyOneEquiv {p : α → Prop} {q : β → Prop} (h : ManyOneEquiv p q) :
    IsNCEPred n p ↔ IsNCEPred n q :=
  ⟨IsNCEPred.of_manyOneReducible h.2, IsNCEPred.of_manyOneReducible h.1⟩

private theorem isNCEPred_decode_exists {p : α → Prop} (hp : IsNCEPred n p) :
    IsNCEPred n (fun k : ℕ ↦ ∃ a : α, decode (α := α) k = some a ∧ p a) := by
  obtain ⟨f, hf, h0, hconv, hbnd⟩ := hp
  let fNat : ℕ → ℕ → Bool := fun s k ↦ Option.casesOn (decode (α := α) k) false (f s)
  have hfNat : Computable₂ fNat :=
    Computable.option_casesOn (Computable.decode.comp Computable.snd)
      (Computable.const false) (hf.comp (Computable.fst.comp Computable.fst) Computable.snd)
  refine ⟨fNat, hfNat, fun k ↦ by cases e : decode (α := α) k <;> simp [fNat, e, h0],
    converges_cond_indicator_iff_pred.2 fun k ↦ ?_, hasMindChangeBound_iff.2 fun k S ↦ ?_⟩
  · cases e : decode (α := α) k with
    | none => exact ⟨0, fun _ _ ↦ by simp [fNat, e]⟩
    | some a =>
      obtain ⟨s₀, hs₀⟩ := converges_cond_indicator_iff_pred.1 hconv a
      exact ⟨s₀, fun s hs ↦ by simpa [fNat, e] using hs₀ s hs⟩
  · cases e : decode (α := α) k with
    | none =>
      rw [mindChangesUpTo_congr_at (f₂ := fun _ (_ : ℕ) ↦ false) (x₂ := k)
        (fun s ↦ by simp [fNat, e]), mindChangesUpTo_const]
      exact Nat.zero_le n
    | some a =>
      rw [mindChangesUpTo_congr_at (f₂ := f) (x₂ := a) (fun s ↦ by simp [fNat, e])]
      exact hasMindChangeBound_iff.1 hbnd a S

/-- At level `0`, `IsNCEPred 0 p` holds if and only if `p` is identically false. -/
theorem isNCEPred_zero_iff {p : α → Prop} : IsNCEPred 0 p ↔ ∀ x, ¬ p x := by
  refine ⟨fun hp x hx ↦ ?_, fun h ↦ ⟨fun _ _ ↦ false, Computable.const false, fun _ ↦ rfl,
    converges_cond_indicator_iff_pred.2 fun x ↦ ⟨0, fun _ _ ↦ by simp [h x]⟩,
    hasMindChangeBound_const _ _⟩⟩
  let A : Set ℕ := {k | ∃ a : α, decode (α := α) k = some a ∧ p a}
  have hemp : A = ∅ :=
    isNCE_zero_iff.1 ((isNCEPred_mem_iff_isNCE (A := A)).1 (isNCEPred_decode_exists hp))
  have hmem : encode x ∈ A := ⟨x, encodek x, hx⟩
  rw [hemp] at hmem; exact hmem

/-- At level `1`, `IsNCEPred 1 p` coincides with `REPred p` on every `Primcodable` type. -/
theorem isNCEPred_one_iff_rePred {p : α → Prop} : IsNCEPred 1 p ↔ REPred p := by
  let A : Set ℕ := {k | ∃ a : α, decode (α := α) k = some a ∧ p a}
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · exact REPred.of_manyOneReducible
      ⟨encode, Computable.encode, fun x ↦ by simp [A, encodek]⟩
      (isNCE_one_iff.1 ((isNCEPred_mem_iff_isNCE (A := A)).1 (isNCEPred_decode_exists hp)))
  · exact IsNCEPred.of_manyOneReducible
      ⟨encode, Computable.encode, fun x ↦ by simp [A, encodek]⟩
      ((isNCEPred_mem_iff_isNCE (A := A)).2 (isNCE_one_iff.2 (rePred_decode_exists hp)))

/-- At level `2`, `IsNCEPred 2 p` characterizes differences `u x ∧ ¬ v x` of computably
enumerable predicates on any `Primcodable` type. -/
theorem isNCEPred_two_iff_sdiff_rePred {p : α → Prop} :
    IsNCEPred 2 p ↔ ∃ u v : α → Prop, REPred u ∧ REPred v ∧ ∀ x, p x ↔ u x ∧ ¬ v x := by
  refine ⟨fun hp ↦ ?_, fun ⟨u, v, hu, hv, hpuv⟩ ↦ ?_⟩
  · let A : Set ℕ := {k | ∃ a : α, decode (α := α) k = some a ∧ p a}
    obtain ⟨U, V, hU, hV, heq⟩ :=
      isNCE_two_iff.1 ((isNCEPred_mem_iff_isNCE (A := A)).1 (isNCEPred_decode_exists hp))
    refine ⟨fun x ↦ encode x ∈ U, fun x ↦ encode x ∈ V,
      hU.comp Computable.encode, hV.comp Computable.encode, fun x ↦ ?_⟩
    simpa [A, encodek] using Set.ext_iff.1 heq (encode x)
  · let U : Set ℕ := {k | ∃ a : α, decode (α := α) k = some a ∧ u a}
    let V : Set ℕ := {k | ∃ a : α, decode (α := α) k = some a ∧ v a}
    have hUV : IsNCE 2 (U \ V) :=
      isNCE_two_iff.2 ⟨U, V, rePred_decode_exists hu, rePred_decode_exists hv, rfl⟩
    exact IsNCEPred.of_manyOneReducible
      ⟨encode, Computable.encode, fun x ↦ by simp [U, V, encodek, hpuv x]⟩
      ((isNCEPred_mem_iff_isNCE (A := U \ V)).2 hUV)

/-- Every $n$-c.e. predicate on a `Primcodable` type belongs to $\Delta^0_2(\emptyset)$. -/
theorem IsNCEPred.isDelta_two {p : α → Prop} (hp : IsNCEPred n p) : IsDelta ∅ 2 p := by
  obtain ⟨f, hf, _, hconv, _⟩ := hp
  have hcond : ComputableIn₂ {(∅ : Set ℕ).oracle} (fun s x ↦ cond (f s x) (1 : ℕ) 0) :=
    ((Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).to_comp.comp hf).computableIn
  exact isDelta_two_iff_exists_converges_indicator.2 ⟨_, hcond, hconv⟩

end PaperLib.Computability

end IsNCEPredAPI

namespace PaperLib.Computability

/-- A predicate `q` on a `Primcodable` type `β` is **`n`-c.e. many-one complete**
(`IsNCEManyOneComplete n q`) if `IsNCEPred n q` holds and every `n`-c.e. predicate on `ℕ` is
many-one reducible to `q`. -/
def IsNCEManyOneComplete (n : ℕ) {β : Type*} [Primcodable β] (q : β → Prop) : Prop :=
  IsNCEPred n q ∧ ∀ p : ℕ → Prop, IsNCEPred n p → p ≤₀ q

theorem isNCEManyOneComplete_def (n : ℕ) {β : Type*} [Primcodable β] (q : β → Prop) :
    IsNCEManyOneComplete n q = (IsNCEPred n q ∧ ∀ p : ℕ → Prop, IsNCEPred n p → p ≤₀ q) := by rfl

@[grind =]
theorem isNCEManyOneComplete_iff {n : ℕ} {β : Type*} [Primcodable β] {q : β → Prop} :
    IsNCEManyOneComplete n q ↔ IsNCEPred n q ∧ ∀ p : ℕ → Prop, IsNCEPred n p → p ≤₀ q := Iff.rfl

end PaperLib.Computability

section IsNCEManyOneCompleteAPI

namespace PaperLib.Computability

variable {n : ℕ} {α β : Type*} [Primcodable α] [Primcodable β]

/-- Every `n`-c.e. many-one complete predicate is `n`-c.e. -/
theorem IsNCEManyOneComplete.isNCEPred {q : β → Prop} (hq : IsNCEManyOneComplete n q) :
    IsNCEPred n q := hq.1

/-- Universe-polymorphic lifting for `IsNCEManyOneComplete`: every `n`-c.e. predicate on any
`Primcodable` type `α` reduces many-one to `q`. -/
theorem IsNCEManyOneComplete.manyOneReducible {q : β → Prop} (hq : IsNCEManyOneComplete n q)
    {p : α → Prop} (hp : IsNCEPred n p) : p ≤₀ q :=
  ManyOneReducible.trans ⟨encode, Computable.encode, fun x ↦ by simp [encodek]⟩
    (hq.2 _ (isNCEPred_decode_exists hp))

/-- Transfer of `n`-c.e. many-one completeness upward along a many-one reduction inside
`IsNCEPred n`. -/
theorem IsNCEManyOneComplete.of_manyOneReducible {q₀ : α → Prop} {q : β → Prop}
    (hq₀ : IsNCEManyOneComplete n q₀) (hq : IsNCEPred n q) (hred : q₀ ≤₀ q) :
    IsNCEManyOneComplete n q := ⟨hq, fun p hp ↦ (hq₀.2 p hp).trans hred⟩

/-- Any two `n`-c.e. many-one complete predicates are many-one equivalent. -/
theorem IsNCEManyOneComplete.manyOneEquiv {p : α → Prop} {q : β → Prop}
    (hp : IsNCEManyOneComplete n p) (hq : IsNCEManyOneComplete n q) : ManyOneEquiv p q :=
  ⟨hq.manyOneReducible hp.1, hp.manyOneReducible hq.1⟩

/-- Many-one equivalence preserves and reflects `n`-c.e. many-one completeness. -/
theorem isNCEManyOneComplete_congr_manyOneEquiv {p : α → Prop} {q : β → Prop}
    (h : ManyOneEquiv p q) : IsNCEManyOneComplete n p ↔ IsNCEManyOneComplete n q :=
  ⟨fun hp ↦ hp.of_manyOneReducible (IsNCEPred.of_manyOneReducible h.2 hp.1) h.1,
    fun hq ↦ hq.of_manyOneReducible (IsNCEPred.of_manyOneReducible h.1 hq.1) h.2⟩

/-- At level `1`, `1`-c.e. many-one completeness coincides with `REPred.IsManyOneComplete`. -/
theorem isNCEManyOneComplete_one_iff {q : β → Prop} :
    IsNCEManyOneComplete 1 q ↔ REPred.IsManyOneComplete q := by
  rw [isNCEManyOneComplete_iff, REPred.isManyOneComplete_iff, isNCEPred_one_iff_rePred]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ imp_congr_left isNCEPred_one_iff_rePred

end PaperLib.Computability

end IsNCEManyOneCompleteAPI

/-! ### Completeness of iterated Turing jumps and strictness -/

section IteratedJumps

namespace PaperLib.Computability

/-- The $(n + 1)$-st Turing jump `Set.jump^[n + 1] Z` is $\Sigma^0_{n+1}(Z)$-many-one complete. -/
theorem isSigmaManyOneComplete_iterate_jump (Z : Set ℕ) (n : ℕ) :
    IsSigmaManyOneComplete Z (n + 1) (· ∈ Set.jump^[n + 1] Z) :=
  ⟨isSigma_succ_mem_iterate_jump Z n,
    fun _ hp ↦ isSigma_succ_iff_manyOneReducible_iterate_jump.1 hp⟩

/-- The complement `(Set.jump^[n + 1] Z)ᶜ` of the $(n + 1)$-st Turing jump is
$\Pi^0_{n+1}(Z)$-many-one complete. -/
theorem isPiManyOneComplete_compl_iterate_jump (Z : Set ℕ) (n : ℕ) :
    IsPiManyOneComplete Z (n + 1) (· ∈ (Set.jump^[n + 1] Z)ᶜ) :=
  isPiManyOneComplete_compl_iff.2 (isSigmaManyOneComplete_iterate_jump Z n)

/-- For every oracle `Z`, `Z.jump` is $\Sigma^0_1(Z)$-many-one complete. -/
theorem isSigmaManyOneComplete_jump (Z : Set ℕ) : IsSigmaManyOneComplete Z 1 (· ∈ Z.jump) :=
  isSigmaManyOneComplete_iterate_jump Z 0

/-- For every oracle `Z`, `Z.jumpᶜ` is $\Pi^0_1(Z)$-many-one complete. -/
theorem isPiManyOneComplete_compl_jump (Z : Set ℕ) : IsPiManyOneComplete Z 1 (· ∈ Z.jumpᶜ) :=
  isPiManyOneComplete_compl_iterate_jump Z 0

/-- `(∅ : Set ℕ).jumpᶜ` is $\Pi^0_1(\emptyset)$-many-one complete. -/
theorem isPiManyOneComplete_compl_jump_empty : IsPiManyOneComplete ∅ 1 (· ∈ (∅ : Set ℕ).jumpᶜ) :=
  isPiManyOneComplete_compl_jump ∅

/-- `Nat.Partrec.diagonalHaltingSet` is $\Sigma^0_1(\emptyset)$-many-one complete. -/
theorem isSigmaManyOneComplete_diagonalHaltingSet :
    IsSigmaManyOneComplete ∅ 1 (· ∈ diagonalHaltingSet) :=
  isSigmaManyOneComplete_empty_one_iff.2 isOneOneComplete_diagonalHaltingSet.isManyOneComplete

/-- `Nat.Partrec.diagonalHaltingSetᶜ` is $\Pi^0_1(\emptyset)$-many-one complete. -/
theorem isPiManyOneComplete_compl_diagonalHaltingSet :
    IsPiManyOneComplete ∅ 1 (· ∈ diagonalHaltingSetᶜ) :=
  isPiManyOneComplete_compl_iff.2 isSigmaManyOneComplete_diagonalHaltingSet

/-- No $\Sigma^0_{n+1}(Z)$-many-one complete predicate belongs to $\Pi^0_{n+1}(Z)$. -/
theorem IsSigmaManyOneComplete.not_isPi_succ {Z : Set ℕ} {n : ℕ} {β : Type*} [Primcodable β]
    {q : β → Prop} (hq : IsSigmaManyOneComplete Z (n + 1) q) : ¬ IsPi Z (n + 1) q := fun hpi ↦
  not_isPi_succ_mem_iterate_jump Z n
    (isPi_of_manyOneReducible (hq.2 _ (isSigma_succ_mem_iterate_jump Z n)) hpi)

/-- No $\Sigma^0_{n+1}(Z)$-many-one complete predicate belongs to $\Delta^0_{n+1}(Z)$. -/
theorem IsSigmaManyOneComplete.not_isDelta_succ {Z : Set ℕ} {n : ℕ} {β : Type*} [Primcodable β]
    {q : β → Prop} (hq : IsSigmaManyOneComplete Z (n + 1) q) : ¬ IsDelta Z (n + 1) q :=
  fun hdel ↦ hq.not_isPi_succ (isDelta_iff.1 hdel).2

/-- No $\Pi^0_{n+1}(Z)$-many-one complete predicate belongs to $\Sigma^0_{n+1}(Z)$. -/
theorem IsPiManyOneComplete.not_isSigma_succ {Z : Set ℕ} {n : ℕ} {β : Type*} [Primcodable β]
    {q : β → Prop} (hq : IsPiManyOneComplete Z (n + 1) q) : ¬ IsSigma Z (n + 1) q := fun hsig ↦
  (isSigmaManyOneComplete_not_iff.2 hq).not_isPi_succ (isPi_not_iff.2 hsig)

/-- No $\Pi^0_{n+1}(Z)$-many-one complete predicate belongs to $\Delta^0_{n+1}(Z)$. -/
theorem IsPiManyOneComplete.not_isDelta_succ {Z : Set ℕ} {n : ℕ} {β : Type*} [Primcodable β]
    {q : β → Prop} (hq : IsPiManyOneComplete Z (n + 1) q) : ¬ IsDelta Z (n + 1) q :=
  fun hdel ↦ hq.not_isSigma_succ (isDelta_iff.1 hdel).1

end PaperLib.Computability

end IteratedJumps

/-! ### Index sets of infinite and finite c.e. domains ($\mathbf{Inf}$ and $\mathbf{Fin}$) -/

section DomainCardinalityIndexSets

namespace PaperLib.Computability

/-- The index set $\mathbf{Inf} = \{e \in \mathbb{N} \mid |W_e| = \infty\}$ of Gödel indices whose
partial recursive function has infinite domain on `ℕ`. -/
def infiniteDomIndexSet : Set ℕ := {e : ℕ | ((ofNat Code e).domSet (α := ℕ)).Infinite}

theorem infiniteDomIndexSet_def :
    infiniteDomIndexSet = {e : ℕ | ((ofNat Code e).domSet (α := ℕ)).Infinite} := by rfl

@[simp, grind =]
theorem mem_infiniteDomIndexSet_iff {e : ℕ} :
    e ∈ infiniteDomIndexSet ↔ ((ofNat Code e).domSet (α := ℕ)).Infinite := Iff.rfl

/-- The index set $\mathbf{Fin} = \mathbb{N} \setminus \mathbf{Inf}$ of Gödel indices whose
partial recursive function has finite domain on `ℕ`. -/
def finiteDomIndexSet : Set ℕ := infiniteDomIndexSetᶜ

theorem finiteDomIndexSet_def : finiteDomIndexSet = infiniteDomIndexSetᶜ := by rfl

@[simp, grind =]
theorem mem_finiteDomIndexSet_iff {e : ℕ} :
    e ∈ finiteDomIndexSet ↔ ((ofNat Code e).domSet (α := ℕ)).Finite := Set.not_infinite

/-- Membership in `infiniteDomIndexSet` is a $\Pi^0_2(\emptyset)$ predicate. -/
theorem isPi_two_infiniteDomIndexSet : IsPi ∅ 2 (· ∈ infiniteDomIndexSet) := by
  let b : (ℕ × ℕ) × ℕ → Bool := fun t ↦ decide (t.1.2 ≤ t.2.unpair.1) &&
    decide (t.2.unpair.1 ∈ (ofNat Code t.1.1).domStage t.2.unpair.2)
  have hle : _root_.Primrec fun t : (ℕ × ℕ) × ℕ ↦ decide (t.1.2 ≤ t.2.unpair.1) :=
    _root_.Primrec.nat_le.decide.comp (_root_.Primrec.snd.comp _root_.Primrec.fst)
      (_root_.Primrec.fst.comp (_root_.Primrec.unpair.comp _root_.Primrec.snd))
  have hdom : _root_.Primrec fun t : (ℕ × ℕ) × ℕ ↦
      decide (t.2.unpair.1 ∈ (ofNat Code t.1.1).domStage t.2.unpair.2) :=
    Code.primrecRel_mem_domStage_ofNat.decide.comp
      ((_root_.Primrec.fst.comp _root_.Primrec.fst).pair
        (_root_.Primrec.snd.comp (_root_.Primrec.unpair.comp _root_.Primrec.snd)))
      (_root_.Primrec.fst.comp (_root_.Primrec.unpair.comp _root_.Primrec.snd))
  have hb : ComputableIn {(∅ : Set ℕ).oracle} b :=
    (_root_.Primrec.and.comp hle hdom).to_comp.computableIn
  refine isPi_succ_iff.2 ⟨_, isSigma_one_iff.2 ⟨b, hb, fun _ ↦ Iff.rfl⟩, fun e ↦ ?_⟩
  rw [mem_infiniteDomIndexSet_iff, infinite_nat_set_iff_forall_exists_ge]
  refine forall_congr' fun m ↦ ⟨fun ⟨x, hx, hmx⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · obtain ⟨s, hs⟩ := Code.exists_mem_domStage_iff.2 (by simpa [Code.domSet_nat] using hx)
    exact ⟨Nat.pair x s, by
      simp only [b, Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hmx, hs⟩⟩
  · simp only [b, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact ⟨q.unpair.1, Code.domSet_nat (ofNat Code e) ▸
      Code.exists_mem_domStage_iff.1 ⟨q.unpair.2, hq.2⟩, hq.1⟩

/-- Every $\Pi^0_2(\emptyset)$ predicate on `ℕ` reduces one-one to `infiniteDomIndexSet`. -/
theorem oneOneReducible_infiniteDomIndexSet_of_isPi_two {p : ℕ → Prop} (hp : IsPi ∅ 2 p) :
    p ≤₁ (· ∈ infiniteDomIndexSet) := by
  classical
  obtain ⟨r, hr, hpr⟩ := isPi_succ_iff.1 hp
  obtain ⟨b, hb_in, hrb⟩ := isSigma_one_iff.1 hr
  have hb : Computable b := computableIn_empty_iff.1 hb_in
  let stepAny : ℕ × ℕ → ℕ → Bool := fun xm B ↦ anyUpTo (fun q y ↦ b (q, y)) xm (B + 1)
  have hstepAny : Computable₂ stepAny :=
    (computable₂_anyUpTo hb.to₂).comp Computable.fst
      (_root_.Primrec.succ.to_comp.comp Computable.snd)
  let checkAll : (ℕ × ℕ) × ℕ → Bool := fun t ↦
    allUpTo (fun xB m' ↦ stepAny (xB.1, m') xB.2) (t.1.1, t.2) (t.1.2 + 1)
  have hinner : Computable₂ (fun (xB : ℕ × ℕ) (m' : ℕ) ↦ stepAny (xB.1, m') xB.2) :=
    hstepAny.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
      (Computable.snd.comp Computable.fst)
  have hcheckAll : Computable checkAll :=
    (computable₂_allUpTo hinner).comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
      (_root_.Primrec.succ.to_comp.comp (Computable.snd.comp Computable.fst))
  obtain ⟨c₀, hc₀⟩ := (Code.rePred_iff_exists_domSet
    (W := {q : ℕ × ℕ | ∃ B : ℕ, checkAll (q, B) = true})).1
    (ComputablePred.rePred_exists (p := fun q B ↦ checkAll (q, B) = true)
      (Computable.computablePred hcheckAll))
  have hcheck_iff : ∀ x m : ℕ,
      (∃ B : ℕ, checkAll ((x, m), B) = true) ↔ ∀ m' ≤ m, ∃ y : ℕ, b ((x, m'), y) = true := by
    intro x m
    simp only [checkAll, allUpTo_eq_true_iff, stepAny, anyUpTo_eq_true_iff, Nat.lt_succ_iff]
    refine ⟨fun ⟨B, hB⟩ m' hm' ↦ let ⟨y, _, hy⟩ := hB m' hm'; ⟨y, hy⟩, fun h ↦ ?_⟩
    let B : ℕ := (Finset.range (m + 1)).sup fun m' ↦
      if hm' : m' ≤ m then Nat.find (h m' hm') else 0
    refine ⟨B, fun m' hm' ↦ ⟨Nat.find (h m' hm'), ?_, Nat.find_spec (h m' hm')⟩⟩
    simpa [hm'] using Finset.le_sup (f := fun k ↦ if hk : k ≤ m then Nat.find (h k hk) else 0)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hm'))
  have hdom_curry : ∀ x m : ℕ,
      m ∈ (c₀.curry x).domSet (α := ℕ) ↔ ∀ m' ≤ m, ∃ y : ℕ, b ((x, m'), y) = true := fun x m ↦ by
    have hmem := Set.ext_iff.1 hc₀ (x, m)
    rw [Code.mem_domSet, encode_prod_val, encode_nat, encode_nat, ← Code.eval_curry] at hmem
    simpa [Code.domSet_nat, hcheck_iff x m] using hmem
  let g : ℕ → ℕ := fun x ↦ encode (c₀.curry x)
  have hg : Computable g :=
    (_root_.Primrec.encode.comp
      (Code.primrec₂_curry.comp (_root_.Primrec.const c₀) _root_.Primrec.id)).to_comp
  refine ⟨g, hg, encode_injective.comp (Code.curry_injective c₀), fun x ↦ ?_⟩
  change p x ↔ g x ∈ infiniteDomIndexSet
  rw [mem_infiniteDomIndexSet_iff]
  simp only [g, ofNat_encode, infinite_nat_set_iff_forall_exists_ge, hdom_curry, hpr x, hrb]
  exact ⟨fun hx m ↦ ⟨m, fun m' _ ↦ hx m', le_rfl⟩,
    fun hinf m ↦ let ⟨_, hM, hmM⟩ := hinf m; hM m hmM⟩

/-- **Soare's Completeness Theorem ($\mathbf{Inf}$).** The infinite-domain index set
`infiniteDomIndexSet` is $\Pi^0_2(\emptyset)$-many-one complete. -/
theorem isPiManyOneComplete_infiniteDomIndexSet :
    IsPiManyOneComplete ∅ 2 (· ∈ infiniteDomIndexSet) :=
  ⟨isPi_two_infiniteDomIndexSet,
    fun _ hp ↦ (oneOneReducible_infiniteDomIndexSet_of_isPi_two hp).to_many_one⟩

/-- **Soare's Completeness Theorem ($\mathbf{Fin}$).** The finite-domain index set
`finiteDomIndexSet` is $\Sigma^0_2(\emptyset)$-many-one complete. -/
theorem isSigmaManyOneComplete_finiteDomIndexSet :
    IsSigmaManyOneComplete ∅ 2 (· ∈ finiteDomIndexSet) :=
  isSigmaManyOneComplete_compl_iff.2 isPiManyOneComplete_infiniteDomIndexSet

/-- `infiniteDomIndexSet` does not belong to $\Sigma^0_2(\emptyset)$. -/
theorem not_isSigma_two_infiniteDomIndexSet : ¬ IsSigma ∅ 2 (· ∈ infiniteDomIndexSet) :=
  isPiManyOneComplete_infiniteDomIndexSet.not_isSigma_succ

/-- `infiniteDomIndexSet` does not belong to $\Delta^0_2(\emptyset)$. -/
theorem not_isDelta_two_infiniteDomIndexSet : ¬ IsDelta ∅ 2 (· ∈ infiniteDomIndexSet) :=
  isPiManyOneComplete_infiniteDomIndexSet.not_isDelta_succ

/-- `finiteDomIndexSet` does not belong to $\Pi^0_2(\emptyset)$. -/
theorem not_isPi_two_finiteDomIndexSet : ¬ IsPi ∅ 2 (· ∈ finiteDomIndexSet) :=
  isSigmaManyOneComplete_finiteDomIndexSet.not_isPi_succ

/-- `finiteDomIndexSet` does not belong to $\Delta^0_2(\emptyset)$. -/
theorem not_isDelta_two_finiteDomIndexSet : ¬ IsDelta ∅ 2 (· ∈ finiteDomIndexSet) :=
  isSigmaManyOneComplete_finiteDomIndexSet.not_isDelta_succ

end PaperLib.Computability

end DomainCardinalityIndexSets

/-! ### Difference-complete (`2`-c.e. complete) sets and strictness -/

section DceCompleteness

namespace PaperLib.Computability

/-- Canonical `2`-c.e. (d.c.e.) many-one complete set
`{n : ℕ | n.unpair.1 ∈ (∅ : Set ℕ).jump ∧ n.unpair.2 ∉ (∅ : Set ℕ).jump}`. -/
def dceCompleteSet : Set ℕ :=
  {n : ℕ | n.unpair.1 ∈ (∅ : Set ℕ).jump ∧ n.unpair.2 ∉ (∅ : Set ℕ).jump}

theorem dceCompleteSet_def :
    dceCompleteSet = {n : ℕ | n.unpair.1 ∈ (∅ : Set ℕ).jump ∧ n.unpair.2 ∉ (∅ : Set ℕ).jump} := by
  rfl

@[simp, grind =]
theorem mem_dceCompleteSet_iff {n : ℕ} :
    n ∈ dceCompleteSet ↔ n.unpair.1 ∈ (∅ : Set ℕ).jump ∧ n.unpair.2 ∉ (∅ : Set ℕ).jump := Iff.rfl

@[grind =]
theorem pair_mem_dceCompleteSet_iff {a b : ℕ} :
    Nat.pair a b ∈ dceCompleteSet ↔ a ∈ (∅ : Set ℕ).jump ∧ b ∉ (∅ : Set ℕ).jump := by
  simp [mem_dceCompleteSet_iff]

/-- `dceCompleteSet` belongs to level `2` of Ershov's difference hierarchy. -/
theorem isNCE_two_dceCompleteSet : IsNCE 2 dceCompleteSet := by
  have hJ : REPred (· ∈ (∅ : Set ℕ).jump) := Set.isOneOneComplete_jump_empty.rePred
  exact isNCE_two_iff.2 ⟨{n | n.unpair.1 ∈ (∅ : Set ℕ).jump}, {n | n.unpair.2 ∈ (∅ : Set ℕ).jump},
    hJ.comp (Primrec.fst.comp Primrec.unpair).to_comp,
    hJ.comp (Primrec.snd.comp Primrec.unpair).to_comp, rfl⟩

/-- `dceCompleteSet` belongs to $\Delta^0_2(\emptyset)$. -/
theorem isDelta_two_dceCompleteSet : IsDelta ∅ 2 (· ∈ dceCompleteSet) :=
  (isNCEPred_mem_iff_isNCE.2 isNCE_two_dceCompleteSet).isDelta_two

/-- **Ershov Completeness at Level `2`.** `dceCompleteSet` is `2`-c.e. many-one complete. -/
theorem isNCEManyOneComplete_two_dceCompleteSet : IsNCEManyOneComplete 2 (· ∈ dceCompleteSet) := by
  refine ⟨isNCEPred_mem_iff_isNCE.2 isNCE_two_dceCompleteSet, fun p hp ↦ ?_⟩
  obtain ⟨u, v, hu, hv, hpuv⟩ := isNCEPred_two_iff_sdiff_rePred.1 hp
  obtain ⟨f₁, hf₁, hiff₁⟩ := Set.isOneOneComplete_jump_empty.isManyOneComplete.manyOneReducible hu
  obtain ⟨f₂, hf₂, hiff₂⟩ := Set.isOneOneComplete_jump_empty.isManyOneComplete.manyOneReducible hv
  exact ⟨fun x ↦ Nat.pair (f₁ x) (f₂ x), Computable.encode.comp (hf₁.pair hf₂), fun x ↦
    (hpuv x).trans ((and_congr (hiff₁ x) (not_congr (hiff₂ x))).trans
      pair_mem_dceCompleteSet_iff.symm)⟩

/-- No `2`-c.e. many-one complete predicate belongs to $\Sigma^0_1(\emptyset)$. -/
theorem IsNCEManyOneComplete.not_isSigma_empty_one {β : Type*} [Primcodable β] {q : β → Prop}
    (hq : IsNCEManyOneComplete 2 q) : ¬ IsSigma ∅ 1 q := fun hsig ↦
  not_isPi_succ_mem_iterate_jump ∅ 0 (isSigma_not_iff.1 (isSigma_of_manyOneReducible
    (hq.2 _ (isNCEPred_mem_iff_isNCE.2 isNCE_two_compl_jump_empty)) hsig))

/-- No `2`-c.e. many-one complete predicate belongs to $\Pi^0_1(\emptyset)$. -/
theorem IsNCEManyOneComplete.not_isPi_empty_one {β : Type*} [Primcodable β] {q : β → Prop}
    (hq : IsNCEManyOneComplete 2 q) : ¬ IsPi ∅ 1 q := fun hpi ↦ by
  have hJ_nce : IsNCE 2 (∅ : Set ℕ).jump :=
    (isNCE_one_iff.2 Set.isOneOneComplete_jump_empty.rePred).mono (by decide)
  exact not_isPi_succ_mem_iterate_jump ∅ 0
    (isPi_of_manyOneReducible (hq.2 _ (isNCEPred_mem_iff_isNCE.2 hJ_nce)) hpi)

/-- No `2`-c.e. many-one complete predicate is computable. -/
theorem IsNCEManyOneComplete.not_computablePred {β : Type*} [Primcodable β] {q : β → Prop}
    (hq : IsNCEManyOneComplete 2 q) : ¬ ComputablePred q := fun hcomp ↦
  hq.not_isSigma_empty_one
    (isDelta_iff.1 (TauCeti.ArithmeticalHierarchy.isDelta_one_empty_iff_computablePred.2 hcomp)).1

/-- Strictness of `dceCompleteSet` over $\Sigma^0_1(\emptyset)$. -/
theorem not_isSigma_one_dceCompleteSet : ¬ IsSigma ∅ 1 (· ∈ dceCompleteSet) :=
  isNCEManyOneComplete_two_dceCompleteSet.not_isSigma_empty_one

/-- Strictness of `dceCompleteSet` over $\Pi^0_1(\emptyset)$. -/
theorem not_isPi_one_dceCompleteSet : ¬ IsPi ∅ 1 (· ∈ dceCompleteSet) :=
  isNCEManyOneComplete_two_dceCompleteSet.not_isPi_empty_one

/-- Strictness of `dceCompleteSet` over level `1` of Ershov's difference hierarchy. -/
theorem not_isNCE_one_dceCompleteSet : ¬ IsNCE 1 dceCompleteSet := fun h ↦
  not_isSigma_one_dceCompleteSet (isSigma_one_empty_iff_rePred.2 (isNCE_one_iff.1 h))

end PaperLib.Computability

end DceCompleteness

end
