module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Logic.Relation
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.CompleteLattice.Finset

/-!
# Derivation Height and Complexity of Abstract Reduction Relations

This module develops the general theory of derivation height and size-indexed worst-case
complexity functions for abstract binary reduction relations `r : α → α → Prop` under
standard Lean axioms, using `RelatesInSteps`, `Normal`, `SN`, and `Terminating`
defined in `PaperLib.TermRewriting`.

Evaluating derivation heights and complexity functions in `ℕ∞` (`ENat`) avoids totalized
`ℕ`-supremum collapse: unbounded derivation lengths evaluate to `⊤` rather than `0`, every
finite derivation height `m : ℕ` is witnessed by an explicit `m`-step reduction sequence,
and König's lemma characterizes finite derivation height on finitely branching relations by
strong normalization `SN`.

## Main definitions

* `PaperLib.TermRewriting.derivationHeight`: the supremum in `ℕ∞` of lengths `n : ℕ` of
  reduction sequences `RelatesInSteps r a b n` starting at `a`.
* `PaperLib.TermRewriting.complexity`: the worst-case derivation height `⨆` in `ℕ∞` over all
  initial states `s ∈ T` of size `size s ≤ n`.

## Main results

* `PaperLib.TermRewriting.exists_relatesInSteps_of_derivationHeight_eq_coe`: every finite
  derivation height `(m : ℕ∞)` is attained by an explicit `m`-step reduction sequence.
* `PaperLib.TermRewriting.derivationHeight_eq_zero_iff`: `derivationHeight r a = 0` if and
  only if `a` is a `Normal` form.
* `PaperLib.TermRewriting.derivationHeight_eq_iSup_succ`: dynamic-programming Bellman
  equation `derivationHeight r a = ⨆ b ∈ successors r a, (derivationHeight r b + 1)`.
* `PaperLib.TermRewriting.derivationHeight_lt_top_iff_sn`: König's lemma for finitely
  branching reduction relations (`derivationHeight r a < ⊤ ↔ SN r a`).
* `PaperLib.TermRewriting.terminating_of_wellFounded_measure`,
  `PaperLib.TermRewriting.derivationHeight_le_of_step_measure`, and
  `PaperLib.TermRewriting.complexity_le_of_step_measure`: termination from well-founded measures
  and quantitative upper bounds from strictly decreasing `ℕ`-valued step measures.

## References

* F. Baader and T. Nipkow, *Term Rewriting and All That*, Cambridge University Press, 1998,
  ISBN 0-521-45520-0.
* Terese, *Term Rewriting Systems*, Cambridge Tracts in Theoretical Computer Science 55,
  Cambridge University Press, 2003, ISBN 0-521-82617-9.
* D. Hofbauer and C. Lautemann, "Termination proofs and the length of derivations", in
  *Rewriting Techniques and Applications (RTA 1989)*, LNCS 355, pp. 167–177, 1989,
  doi:10.1007/3-540-51081-8_107.
* M. Avanzini and G. Moser, "Complexity Analysis by Rewriting", in *Functional and Logic
  Programming (FLOPS 2008)*, LNCS 4989, pp. 130–146, 2008, doi:10.1007/978-3-540-78969-7_11.

## Tags

term rewriting, abstract reduction system, derivation height, runtime complexity, König's lemma
-/

public section

namespace PaperLib

namespace TermRewriting

universe u v

section DerivationHeight

variable {α : Type u}

/-- `RelatesInSteps r a b n` holds if `b` is reachable from `a` in exactly `n` steps of `r`. -/
inductive RelatesInSteps (r : α → α → Prop) : α → α → ℕ → Prop
  | refl (a : α) : RelatesInSteps r a a 0
  | tail {a : α} (b c : α) (n : ℕ) : RelatesInSteps r a b n → r b c → RelatesInSteps r a c (n + 1)

namespace RelatesInSteps

/-- A single `r`-step gives a 1-step derivation. -/
theorem single {r : α → α → Prop} {a b : α} (h : r a b) : RelatesInSteps r a b 1 :=
  .tail a b 0 (.refl a) h

/-- Prepending a single `r`-step to an `n`-step derivation yields an `(n + 1)`-step derivation. -/
theorem head {r : α → α → Prop} (a b c : α) (n : ℕ)
    (hab : r a b) (hbc : RelatesInSteps r b c n) : RelatesInSteps r a c (n + 1) := by
  induction hbc with
  | refl => exact .single hab
  | tail d e m _ hde ih => exact .tail d e (m + 1) ih hde

/-- Every `(n + 1)`-step derivation splits into a first step followed by an `n`-step derivation. -/
theorem succ' {r : α → α → Prop} {a c : α} {n : ℕ} (h : RelatesInSteps r a c (n + 1)) :
    ∃ b, r a b ∧ RelatesInSteps r b c n := by
  generalize hm : n + 1 = m at h
  induction h generalizing n with
  | refl => cases hm
  | tail d e k h1 h2 ih =>
    cases hm
    cases k with
    | zero =>
      cases h1
      exact ⟨e, h2, .refl e⟩
    | succ k' =>
      obtain ⟨b, hab, hbd⟩ := ih rfl
      exact ⟨b, hab, .tail d e k' hbd h2⟩

/-- Functorial transport of `RelatesInSteps` along a relation-preserving map. -/
theorem map {β : Type v} {r₁ : α → α → Prop} {r₂ : β → β → Prop} {a b : α} {n : ℕ}
    (h : RelatesInSteps r₁ a b n) (f : α → β) (hf : ∀ x y, r₁ x y → r₂ (f x) (f y)) :
    RelatesInSteps r₂ (f a) (f b) n := by
  induction h with
  | refl => exact .refl (f a)
  | tail d e k _ hde ih => exact .tail (f d) (f e) k ih (hf d e hde)

/-- Any `n`-step derivation yields `Relation.ReflTransGen`. -/
theorem reflTransGen {r : α → α → Prop} {a b : α} {n : ℕ} (h : RelatesInSteps r a b n) :
    Relation.ReflTransGen r a b := by
  induction h with
  | refl => exact .refl
  | tail _ _ _ _ h2 ih => exact .tail ih h2

end RelatesInSteps

/-- An element `a` is a normal form of `r` if it has no `r`-successor. -/
@[expose]
def Normal (r : α → α → Prop) (a : α) : Prop :=
  ¬ ∃ b, r a b

/-- The set of one-step `r`-successors of `a`. -/
@[expose]
def successors (r : α → α → Prop) (a : α) : Set α :=
  { b | r a b }

/-- Strong normalization at `a`: accessibility under the reverse relation `fun y x ↦ r x y`. -/
abbrev SN (r : α → α → Prop) (a : α) : Prop :=
  Acc (fun y x ↦ r x y) a

/-- Introduction principle for `SN`. -/
theorem SN.intro {r : α → α → Prop} {a : α} (h : ∀ b, r a b → SN r b) : SN r a :=
  Acc.intro a h

/-- Every normal form is strongly normalizing. -/
theorem SN.of_normal {r : α → α → Prop} {a : α} (hn : Normal r a) : SN r a :=
  Acc.intro a fun b hab ↦ False.elim (hn ⟨b, hab⟩)

/-- Termination of a reduction relation `r`: well-foundedness of its reverse `fun y x ↦ r x y`. -/
abbrev Terminating (r : α → α → Prop) : Prop :=
  WellFounded (fun y x ↦ r x y)

/-- The derivation height of an element `a : α` with respect to a reduction relation
`r : α → α → Prop`, valued in `ℕ∞`: the supremum of all step counts `n : ℕ` for which
there exists `b : α` with `RelatesInSteps r a b n`. -/
noncomputable def derivationHeight (r : α → α → Prop) (a : α) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : ∃ b, RelatesInSteps r a b n), (n : ℕ∞)

/-- Any `n`-step reduction sequence from `a` to `b` witnesses `(n : ℕ∞) ≤ derivationHeight r a`. -/
theorem le_derivationHeight_of_relatesInSteps {r : α → α → Prop} {a b : α} {n : ℕ}
    (h : RelatesInSteps r a b n) :
    (n : ℕ∞) ≤ derivationHeight r a :=
  le_iSup₂_of_le n ⟨b, h⟩ le_rfl

/-- Upper-bound characterization of `derivationHeight`: `derivationHeight r a ≤ k` holds if and
only if every `n`-step reduction sequence starting at `a` satisfies `(n : ℕ∞) ≤ k`. -/
theorem derivationHeight_le_iff {r : α → α → Prop} {a : α} {k : ℕ∞} :
    derivationHeight r a ≤ k ↔
      ∀ (n : ℕ) (b : α), RelatesInSteps r a b n → (n : ℕ∞) ≤ k := by
  simp only [derivationHeight, iSup_le_iff, forall_exists_index]

/-- Every finite value `(m : ℕ∞)` of `derivationHeight r a` is attained by an explicit `m`-step
reduction sequence starting at `a`. -/
theorem exists_relatesInSteps_of_derivationHeight_eq_coe {r : α → α → Prop} {a : α} {m : ℕ}
    (h : derivationHeight r a = (m : ℕ∞)) :
    ∃ b, RelatesInSteps r a b m := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨a, .refl a⟩
  · by_contra hnot
    have hle : derivationHeight r a ≤ ((m - 1 : ℕ) : ℕ∞) := by
      rw [derivationHeight_le_iff]
      intro n b hnb
      have hnm : n ≤ m := Nat.cast_le.mp (h ▸ le_derivationHeight_of_relatesInSteps hnb)
      have hne : n ≠ m := fun hEq ↦ hnot ⟨b, hEq ▸ hnb⟩
      exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt (lt_of_le_of_ne hnm hne))
    rw [h] at hle
    have hlt : m - 1 < m := Nat.sub_lt (Nat.pos_of_ne_zero hm) Nat.one_pos
    exact (not_lt_of_ge (Nat.cast_le.mp hle)) hlt

/-- If `a` is in `r`-normal form, then `derivationHeight r a = 0`. -/
theorem derivationHeight_eq_zero_of_normal {r : α → α → Prop} {a : α}
    (hn : Normal r a) :
    derivationHeight r a = 0 := by
  apply le_antisymm _ bot_le
  rw [derivationHeight_le_iff]
  intro n b hnb
  cases n with
  | zero => simp
  | succ _ =>
    obtain ⟨c, hac, _⟩ := hnb.succ'
    exact False.elim (hn ⟨c, hac⟩)

/-- `derivationHeight r a = 0` if and only if `a` is a normal form of `r`. -/
theorem derivationHeight_eq_zero_iff {r : α → α → Prop} {a : α} :
    derivationHeight r a = 0 ↔ Normal r a := by
  refine ⟨fun h ⟨b, hab⟩ ↦ ?_, derivationHeight_eq_zero_of_normal⟩
  have h1 : (1 : ℕ∞) ≤ derivationHeight r a :=
    le_derivationHeight_of_relatesInSteps (.single hab)
  rw [h] at h1
  exact absurd h1 (by decide)

/-- A single reduction step `r a b` increases the derivation height by at least `1`:
`derivationHeight r b + 1 ≤ derivationHeight r a`. -/
theorem add_one_le_derivationHeight_of_rel {r : α → α → Prop} {a b : α} (hab : r a b) :
    derivationHeight r b + 1 ≤ derivationHeight r a := by
  cases hdh : derivationHeight r b with
  | top =>
    rw [top_add, top_le_iff]
    cases ha : derivationHeight r a with
    | top => rfl
    | coe m =>
      have hle : derivationHeight r b ≤ (m : ℕ∞) := by
        rw [derivationHeight_le_iff]
        intro n c hbc
        have hstep : RelatesInSteps r a c (n + 1) := .head a b c n hab hbc
        have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) :=
          ha ▸ le_derivationHeight_of_relatesInSteps hstep
        exact Nat.cast_le.mpr (Nat.le_of_succ_le (Nat.cast_le.mp h1))
      rw [hdh] at hle
      exact absurd hle (by simp)
  | coe m =>
    obtain ⟨c, hbc⟩ := exists_relatesInSteps_of_derivationHeight_eq_coe hdh
    exact le_derivationHeight_of_relatesInSteps (.head a b c m hab hbc)

/-- Dynamic-programming recurrence for derivation height: `derivationHeight r a` equals the
supremum of `derivationHeight r b + 1` over all one-step successors `b` of `a`. -/
theorem derivationHeight_eq_iSup_succ (r : α → α → Prop) (a : α) :
    derivationHeight r a =
      ⨆ (b : α) (_ : b ∈ successors r a), (derivationHeight r b + 1) := by
  apply le_antisymm
  · rw [derivationHeight_le_iff]
    intro n c hac
    cases n with
    | zero => exact bot_le
    | succ m =>
      obtain ⟨b, hab, hbc⟩ := hac.succ'
      refine le_iSup₂_of_le b hab ?_
      have hm : (m : ℕ∞) ≤ derivationHeight r b := le_derivationHeight_of_relatesInSteps hbc
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add_left hm 1
  · exact iSup₂_le fun b hab ↦ add_one_le_derivationHeight_of_rel hab

/-- Monotonicity of `derivationHeight` with respect to subrelations. -/
theorem derivationHeight_mono_rel {r₁ r₂ : α → α → Prop} (h : ∀ x y, r₁ x y → r₂ x y) (a : α) :
    derivationHeight r₁ a ≤ derivationHeight r₂ a := by
  rw [derivationHeight_le_iff]
  intro n b hnb
  exact le_derivationHeight_of_relatesInSteps (hnb.map id h)

/-- Equivariant transport of `derivationHeight` along a simulation map `f : α → β`. -/
theorem derivationHeight_le_map {β : Type v} {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    (f : α → β) (hf : ∀ x y, r₁ x y → r₂ (f x) (f y)) (a : α) :
    derivationHeight r₁ a ≤ derivationHeight r₂ (f a) := by
  rw [derivationHeight_le_iff]
  intro n b hnb
  exact le_derivationHeight_of_relatesInSteps (hnb.map f hf)

/-- König's lemma (forward direction): if `r` is finitely branching and `a` is strongly
normalizing (`SN r a`), then `derivationHeight r a < ⊤`. -/
theorem derivationHeight_lt_top_of_sn {r : α → α → Prop}
    (hfb : ∀ x, (successors r x).Finite) {a : α} (hsn : SN r a) :
    derivationHeight r a < ⊤ := by
  classical
  induction hsn with
  | intro x _ ih =>
    rw [derivationHeight_eq_iSup_succ]
    have hfin := hfb x
    let S : Finset α := hfin.toFinset
    have hle : (⨆ (b : α) (_ : b ∈ successors r x), (derivationHeight r b + 1)) ≤
        S.sup (fun b ↦ if r x b then derivationHeight r b + 1 else 0) := by
      refine iSup₂_le fun b hxb ↦ ?_
      have hbS : b ∈ S := hfin.mem_toFinset.mpr hxb
      have hr : r x b := hxb
      refine le_trans ?_ (Finset.le_sup (f := fun b ↦
        if r x b then derivationHeight r b + 1 else 0) hbS)
      simp only [hr, ↓reduceIte]
      exact le_rfl
    refine lt_of_le_of_lt hle ?_
    rw [Finset.sup_lt_iff (ENat.natCast_lt_top 0)]
    intro b _
    split_ifs with hxb
    · have hlt : derivationHeight r b < ⊤ := ih b hxb
      cases hdh : derivationHeight r b with
      | top =>
        rw [hdh] at hlt
        exact absurd hlt (lt_irrefl ⊤)
      | coe m =>
        exact ENat.natCast_lt_top (m + 1)
    · exact ENat.natCast_lt_top 0

/-- Finite derivation height implies strong normalization (`SN r a`), without any
branching hypothesis. -/
theorem sn_of_derivationHeight_lt_top {r : α → α → Prop} {a : α}
    (h : derivationHeight r a < ⊤) :
    SN r a := by
  cases hm : derivationHeight r a with
  | top =>
    rw [hm] at h
    exact absurd h (lt_irrefl ⊤)
  | coe m =>
    have hle : derivationHeight r a ≤ (m : ℕ∞) := hm.le
    clear hm h
    induction m generalizing a with
    | zero =>
      have h0 : derivationHeight r a = 0 := le_antisymm hle bot_le
      exact SN.of_normal (derivationHeight_eq_zero_iff.mp h0)
    | succ k ih =>
      refine SN.intro fun b hab ↦ ?_
      have hstep := (add_one_le_derivationHeight_of_rel hab).trans hle
      cases hdh : derivationHeight r b with
      | top =>
        rw [hdh, top_add] at hstep
        exact absurd hstep (by simp)
      | coe n =>
        rw [hdh, ← Nat.cast_one, ← Nat.cast_add] at hstep
        have hnk : n ≤ k := Nat.le_of_succ_le_succ (Nat.cast_le.mp hstep)
        refine ih ?_
        rw [hdh]
        exact Nat.cast_le.mpr hnk

/-- König's lemma for finitely branching reduction relations: `derivationHeight r a < ⊤` holds
if and only if `a` is strongly normalizing (`SN r a`). -/
theorem derivationHeight_lt_top_iff_sn {r : α → α → Prop}
    (hfb : ∀ x, (successors r x).Finite) {a : α} :
    derivationHeight r a < ⊤ ↔ SN r a :=
  ⟨sn_of_derivationHeight_lt_top, derivationHeight_lt_top_of_sn hfb⟩

/-- Quantitative step-measure bound: if `Φ : α → ℕ` strictly decreases along every `r`-step
reachable from `a`, then `derivationHeight r a ≤ Φ a`. -/
theorem derivationHeight_le_of_step_measure {r : α → α → Prop} (Φ : α → ℕ) {a : α}
    (hstep : ∀ x y, Relation.ReflTransGen r a x → r x y → Φ y < Φ x) :
    derivationHeight r a ≤ (Φ a : ℕ∞) := by
  rw [derivationHeight_le_iff]
  intro n b hnb
  suffices hsum : Φ b + n ≤ Φ a by
    exact Nat.cast_le.mpr (Nat.le_of_add_left_le hsum)
  induction hnb with
  | refl => simp
  | tail t' t'' _ h₁ h₂ ih =>
    have hlt : Φ t'' < Φ t' := hstep t' t'' h₁.reflTransGen h₂
    omega

/-- Embedding a reduction relation `r` into a terminating order `gt : β → β → Prop` via
`Φ : α → β` establishes `Terminating r`. -/
theorem terminating_of_wellFounded_measure {β : Type v} {r : α → α → Prop} {gt : β → β → Prop}
    (hgt : Terminating gt) (Φ : α → β) (hstep : ∀ x y, r x y → gt (Φ x) (Φ y)) :
    Terminating r :=
  Subrelation.wf (fun {y x} hxy ↦ hstep x y hxy) (InvImage.wf Φ hgt)

end DerivationHeight

section Complexity

variable {α : Type u}

/-- The worst-case derivation complexity `comp(n, r, T)` in `ℕ∞`: the supremum of
`derivationHeight r s` over all initial elements `s ∈ T` with `size s ≤ n`. -/
noncomputable def complexity (size : α → ℕ) (r : α → α → Prop) (T : Set α) (n : ℕ) : ℕ∞ :=
  ⨆ (s : α) (_ : s ∈ T ∧ size s ≤ n), derivationHeight r s

/-- Every element `s ∈ T` with `size s ≤ n` satisfies
`derivationHeight r s ≤ complexity size r T n`. -/
theorem derivationHeight_le_complexity {size : α → ℕ} {r : α → α → Prop} {T : Set α}
    {s : α} {n : ℕ} (hs : s ∈ T) (hsz : size s ≤ n) :
    derivationHeight r s ≤ complexity size r T n :=
  le_iSup₂_of_le s ⟨hs, hsz⟩ le_rfl

/-- Upper-bound characterization of `complexity`: `complexity size r T n ≤ k` holds if and only
if every `s ∈ T` with `size s ≤ n` satisfies `derivationHeight r s ≤ k`. -/
theorem complexity_le_iff {size : α → ℕ} {r : α → α → Prop} {T : Set α} {n : ℕ} {k : ℕ∞} :
    complexity size r T n ≤ k ↔ ∀ s ∈ T, size s ≤ n → derivationHeight r s ≤ k := by
  simp only [complexity, iSup_le_iff, and_imp]

/-- Every `m`-step derivation starting from `s ∈ T` with `size s ≤ n` satisfies
`(m : ℕ∞) ≤ complexity size r T n`. -/
theorem le_complexity_of_relatesInSteps {size : α → ℕ} {r : α → α → Prop} {T : Set α}
    {s t : α} {n m : ℕ} (hs : s ∈ T) (hsz : size s ≤ n) (h : RelatesInSteps r s t m) :
    (m : ℕ∞) ≤ complexity size r T n :=
  (le_derivationHeight_of_relatesInSteps h).trans (derivationHeight_le_complexity hs hsz)

/-- Monotonicity of `complexity` in the input-size bound `n`. -/
@[gcongr]
theorem complexity_mono_size {size : α → ℕ} {r : α → α → Prop} {T : Set α} {m n : ℕ}
    (hmn : m ≤ n) :
    complexity size r T m ≤ complexity size r T n := by
  rw [complexity_le_iff]
  intro s hs hsz
  exact derivationHeight_le_complexity hs (hsz.trans hmn)

/-- Monotonicity of `complexity` with respect to subrelations. -/
theorem complexity_mono_rel {size : α → ℕ} {r₁ r₂ : α → α → Prop}
    (hr : ∀ x y, r₁ x y → r₂ x y) (T : Set α) (n : ℕ) :
    complexity size r₁ T n ≤ complexity size r₂ T n := by
  rw [complexity_le_iff]
  intro s hs hsz
  exact (derivationHeight_mono_rel hr s).trans (derivationHeight_le_complexity hs hsz)

/-- Monotonicity of `complexity` in the set `T` of admissible initial states. -/
theorem complexity_mono_set {size : α → ℕ} (r : α → α → Prop) {T₁ T₂ : Set α}
    (hT : T₁ ⊆ T₂) (n : ℕ) :
    complexity size r T₁ n ≤ complexity size r T₂ n := by
  rw [complexity_le_iff]
  intro s hs hsz
  exact derivationHeight_le_complexity (hT hs) hsz

/-- If every element in `T` has `size s > n`, then `complexity size r T n = 0`. -/
theorem complexity_eq_zero_of_forall_lt_size {size : α → ℕ} {r : α → α → Prop} {T : Set α}
    {n : ℕ} (h : ∀ s ∈ T, n < size s) :
    complexity size r T n = 0 := by
  apply le_antisymm _ bot_le
  rw [complexity_le_iff]
  intro s hs hsz
  exact absurd (h s hs) (not_lt_of_ge hsz)

/-- Quantitative `ℕ` upper bound on `complexity`: if `Φ : α → ℕ` strictly decreases along
reachable `r`-steps from every `s ∈ T` and `Φ s ≤ B` whenever `s ∈ T` and `size s ≤ n`,
then `complexity size r T n ≤ B` (and in particular `complexity size r T n ≠ ⊤`). -/
theorem complexity_le_of_step_measure {size : α → ℕ} {r : α → α → Prop} {T : Set α}
    (Φ : α → ℕ) (hstep : ∀ s ∈ T, ∀ x y, Relation.ReflTransGen r s x → r x y → Φ y < Φ x)
    {n B : ℕ} (hbound : ∀ s ∈ T, size s ≤ n → Φ s ≤ B) :
    complexity size r T n ≤ (B : ℕ∞) := by
  rw [complexity_le_iff]
  intro s hs hsz
  exact (derivationHeight_le_of_step_measure Φ (hstep s hs)).trans
    (Nat.cast_le.mpr (hbound s hs hsz))

/-- Under König's hypotheses (finitely branching `r`, every `s ∈ T` strongly normalizing, and
finitely many `s ∈ T` of size `≤ n`), `complexity size r T n < ⊤`. -/
theorem complexity_lt_top_of_finite {size : α → ℕ} {r : α → α → Prop} {T : Set α}
    (hfb : ∀ x, (successors r x).Finite) (hsn : ∀ s ∈ T, SN r s)
    {n : ℕ} (hfin : { s ∈ T | size s ≤ n }.Finite) :
    complexity size r T n < ⊤ := by
  classical
  let S : Finset α := hfin.toFinset
  have hle : complexity size r T n ≤
      S.sup (fun s ↦ if s ∈ T ∧ size s ≤ n then derivationHeight r s else 0) := by
    rw [complexity_le_iff]
    intro s hs hsz
    have hsS : s ∈ S := hfin.mem_toFinset.mpr ⟨hs, hsz⟩
    have hcond : s ∈ T ∧ size s ≤ n := ⟨hs, hsz⟩
    refine le_trans ?_ (Finset.le_sup (f := fun s ↦
      if s ∈ T ∧ size s ≤ n then derivationHeight r s else 0) hsS)
    split_ifs
    exact le_rfl
  refine lt_of_le_of_lt hle ?_
  rw [Finset.sup_lt_iff (ENat.natCast_lt_top 0)]
  intro s _
  split_ifs with hs
  · exact derivationHeight_lt_top_of_sn hfb (hsn s hs.1)
  · exact ENat.natCast_lt_top 0

end Complexity

section Examples

/-- Private sanity check: on `ℕ` with countdown step `x ↦ x - 1` (`x = y + 1`), the derivation
height of `k` is `(k : ℕ∞)`. -/
private theorem derivationHeight_pred_nat (k : ℕ) :
    derivationHeight (fun x y : ℕ ↦ x = y + 1) k = (k : ℕ∞) := by
  apply le_antisymm
  · exact derivationHeight_le_of_step_measure (fun n ↦ n) fun _ _ _ hxy ↦ by omega
  · suffices hsteps : RelatesInSteps (fun x y : ℕ ↦ x = y + 1) k 0 k from
      le_derivationHeight_of_relatesInSteps hsteps
    induction k with
    | zero => exact .refl 0
    | succ m ih => exact .head (m + 1) m 0 m rfl ih

/-- Private sharpness check for König's lemma: an infinitely branching `1`-step relation on
`Option ℕ` (`none → some k` and countdown on `some k`) is strongly normalizing at `none`
yet has `derivationHeight = ⊤`. -/
private theorem exists_sn_derivationHeight_eq_top_of_infinitelyBranching :
    ∃ (r : Option ℕ → Option ℕ → Prop),
      SN r none ∧ derivationHeight r none = ⊤ := by
  let r : Option ℕ → Option ℕ → Prop := fun x y ↦
    match x, y with
    | none, some _ => True
    | some (m + 1), some j => m = j
    | _, _ => False
  have hsn_some : ∀ k : ℕ, SN r (some k) := by
    intro k
    induction k with
    | zero =>
      refine SN.intro fun z hz ↦ ?_
      cases z <;> cases hz
    | succ m ih =>
      refine SN.intro fun z hz ↦ ?_
      cases z with
      | none => cases hz
      | some j =>
        cases hz
        exact ih
  refine ⟨r, ?_, ?_⟩
  · refine SN.intro fun y hy ↦ ?_
    cases y with
    | none => cases hy
    | some k => exact hsn_some k
  · rw [eq_top_iff]
    refine le_of_forall_lt fun c hc ↦ ?_
    cases c with
    | top => exact absurd hc (lt_irrefl ⊤)
    | coe m =>
      have hchain : ∀ k : ℕ, RelatesInSteps r (some k) (some 0) k := by
        intro k
        induction k with
        | zero => exact .refl (some 0)
        | succ j ih => exact .head (some (j + 1)) (some j) (some 0) j rfl ih
      have hstep : RelatesInSteps r none (some 0) (m + 1) :=
        .head none (some m) (some 0) m trivial (hchain m)
      exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self m))
        (le_derivationHeight_of_relatesInSteps hstep)

end Examples

end TermRewriting

end PaperLib
