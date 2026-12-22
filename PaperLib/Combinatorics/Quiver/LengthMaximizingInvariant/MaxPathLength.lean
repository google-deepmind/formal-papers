module

public import Mathlib.Data.ENat.Lattice
public import TauCeti.RepresentationTheory.Quiver.Reflection.Basic

import TauCeti.Combinatorics.Quiver.Prefunctor
import TauCeti.RepresentationTheory.Quiver.FirstArrow

/-!
# Extremal Path-Length Functionals and Bellman Recursion

This module defines and studies extremal directed path-length functionals on arbitrary quivers:

- Unique initial-arrow factorization of positive-length directed paths
  (`PaperLib.Quiver.Path.toPath_comp_eq_iff`,
  `PaperLib.Quiver.Path.existsUnique_firstArrow_of_length_pos`, alongside Mathlib's
  `Quiver.Path.length_ne_zero_iff_eq_comp` and `Quiver.Path.exists_eq_comp_of_le_length`) and sink
  characterizations (`PaperLib.Quiver.not_isSink_iff`, `PaperLib.Quiver.isSink_length_eq_zero`).
- The maximum outgoing path length `PaperLib.Quiver.maxPathLengthFrom` valued in `ℕ∞`, its supremum
  nonemptiness guard (`PaperLib.Quiver.nonempty_setOf_path_length`,
  `PaperLib.Quiver.maxPathLengthFrom_eq_sSup`), finite-length threshold
  (`PaperLib.Quiver.coe_le_maxPathLengthFrom_iff`), zero/sink and infinity characterizations
  (`PaperLib.Quiver.maxPathLengthFrom_eq_zero_iff`,
  `PaperLib.Quiver.one_le_maxPathLengthFrom_iff`, `PaperLib.Quiver.maxPathLengthFrom_eq_top_iff`),
  one-step Bellman inequality and recursion (`PaperLib.Quiver.succ_maxPathLengthFrom_le`,
  `PaperLib.Quiver.maxPathLengthFrom_eq_sSup_succ`,
  `PaperLib.Quiver.maxPathLengthFrom_eq_iSup_succ`), terminal sink attainment when finite
  (`PaperLib.Quiver.exists_path_length_eq_and_isSink_of_ne_top`,
  `PaperLib.Quiver.exists_path_length_eq_and_isSink_of_eq_coe`), and monotonicity along prefunctors
  (`PaperLib.Quiver.maxPathLengthFrom_le_map`).
- The fixed-endpoint maximum path length `PaperLib.Quiver.maxPathLength` valued in `WithBot ℕ∞`,
  its reachability and infinity thresholds (`PaperLib.Quiver.maxPathLength_eq_bot_iff`,
  `PaperLib.Quiver.zero_le_maxPathLength_iff`, `PaperLib.Quiver.coe_le_maxPathLength_iff`,
  `PaperLib.Quiver.maxPathLength_eq_top_iff`), superadditive critical-path triangle inequality
  (`PaperLib.Quiver.maxPathLength_add_le`), endpoint supremum recovery
  (`PaperLib.Quiver.iSup_maxPathLength_eq`), prefunctor monotonicity
  (`PaperLib.Quiver.maxPathLength_le_map`), and concrete nontrivial separation witnesses across `⊥`,
  competing parallel finite paths on the three-vertex shortcut quiver, and `⊤` on the two-cycle
  quiver (`PaperLib.Quiver.exists_nontrivial_shortcut_maxPathLength`,
  `PaperLib.Quiver.exists_nontrivial_maxPathLength_eq_top`).

## Main declarations

- `PaperLib.Quiver.Path.toPath_comp_eq_iff`,
  `PaperLib.Quiver.Path.existsUnique_firstArrow_of_length_pos`: injectivity and unique
  initial-arrow factorization of positive-length directed paths.
- `PaperLib.Quiver.maxPathLengthFrom`: maximum outgoing path length in `ℕ∞`.
- `PaperLib.Quiver.maxPathLengthFrom_eq_zero_iff`, `PaperLib.Quiver.succ_maxPathLengthFrom_le`,
  `PaperLib.Quiver.maxPathLengthFrom_eq_sSup_succ`,
  `PaperLib.Quiver.maxPathLengthFrom_eq_iSup_succ`: sink zero characterization and Bellman
  recursion for `PaperLib.Quiver.maxPathLengthFrom`.
- `PaperLib.Quiver.exists_path_length_eq_and_isSink_of_ne_top`,
  `PaperLib.Quiver.exists_path_length_eq_and_isSink_of_eq_coe`: attainment of finite maximum
  outgoing path length at a terminal sink.
- `PaperLib.Quiver.maxPathLength`: fixed-endpoint maximum path length in `WithBot ℕ∞`.
- `PaperLib.Quiver.maxPathLength_eq_bot_iff`, `PaperLib.Quiver.maxPathLength_eq_top_iff`,
  `PaperLib.Quiver.maxPathLength_add_le`, `PaperLib.Quiver.iSup_maxPathLength_eq`: unreachability
  bottom and infinity characterizations, superadditivity, and endpoint supremum identity.
- `PaperLib.Quiver.maxPathLengthFrom_le_map`, `PaperLib.Quiver.maxPathLength_le_map`: monotonicity
  along prefunctors.
- `PaperLib.Quiver.exists_nontrivial_shortcut_maxPathLength`,
  `PaperLib.Quiver.exists_nontrivial_maxPathLength_eq_top`,
  `PaperLib.Quiver.exists_nontrivial_maxPathLength_eq_bot`,
  `PaperLib.Quiver.exists_nontrivial_maxPathLength_pos_ne_top`,
  `PaperLib.Quiver.exists_nontrivial_maxPathLengthFrom_eq_top`: concrete nontrivial separation
  witnesses.

## References

* Hao Wu, *A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm*,
  arXiv:2104.00539 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Quiver

open _root_.Quiver

universe u v

section GeneralQuiver

variable {V : Type u} [Quiver.{v} V]

/-! ### Unique initial-arrow factorization and sinks -/

/-- Two directed paths constructed by prepending an initial arrow coincide if and only if their
intermediate vertices, initial arrows, and tail paths coincide. -/
@[simp, grind =]
theorem Path.toPath_comp_eq_iff {a b₁ b₂ c : V} {e₁ : a ⟶ b₁} {e₂ : a ⟶ b₂}
    {q₁ : Path b₁ c} {q₂ : Path b₂ c} :
    e₁.toPath.comp q₁ = e₂.toPath.comp q₂ ↔
      (⟨b₁, e₁, q₁⟩ : Σ b : V, (a ⟶ b) × Path b c) = ⟨b₂, e₂, q₂⟩ := by
  constructor
  · intro h
    have h' := congrArg (TauCeti.pathFirstArrowEquiv a c) h
    rw [TauCeti.pathFirstArrowEquiv_toPath_comp, TauCeti.pathFirstArrowEquiv_toPath_comp] at h'
    exact Sum.inr_injective h'
  · rintro ⟨⟩
    rfl

/-- Every directed path of positive length factors uniquely at its initial arrow as
`p = e.toPath.comp q` for an intermediate vertex `b`, an initial arrow `e : a ⟶ b`, and a tail path
`q : Path b c` satisfying `p.length = q.length + 1`. -/
theorem Path.existsUnique_firstArrow_of_length_pos {a c : V} {p : Path a c} (hp : 0 < p.length) :
    ∃! x : Σ b : V, (a ⟶ b) × Path b c,
      p = x.2.1.toPath.comp x.2.2 ∧ p.length = x.2.2.length + 1 := by
  obtain ⟨b, e, q, hpq, hlen⟩ := p.length_ne_zero_iff_eq_comp.mp hp.ne'
  refine ⟨⟨b, e, q⟩, ⟨hpq, hlen⟩, ?_⟩
  rintro ⟨b', e', q'⟩ ⟨hpq', -⟩
  exact Path.toPath_comp_eq_iff.mp (hpq'.symm.trans hpq)

/-- A vertex is not a sink if and only if at least one arrow leaves it. -/
theorem not_isSink_iff {a : V} :
    ¬ TauCeti.Quiver.IsSink a ↔ ∃ b : V, Nonempty (a ⟶ b) := by
  rw [TauCeti.Quiver.isSink_iff]
  push Not
  rfl

/-- Every path starting at a sink has length zero. -/
theorem isSink_length_eq_zero {a b : V} (h : TauCeti.Quiver.IsSink a) (p : Path a b) :
    p.length = 0 := by
  cases p with
  | nil => rfl
  | cons q e =>
    have hac := h.eq_of_path q
    exact (h.isEmpty_hom b).elim (hac ▸ e)

/-! ### Maximum outgoing path length -/

/-- The maximum outgoing path length from a vertex `a` in a quiver `V`, valued in `ℕ∞`, defined as
the supremum of lengths of all directed paths starting at `a`. -/
noncomputable def maxPathLengthFrom (a : V) : ℕ∞ :=
  ⨆ (b : V) (p : Path a b), (p.length : ℕ∞)

/-- Definitional expansion of `PaperLib.Quiver.maxPathLengthFrom`. -/
theorem maxPathLengthFrom_def (a : V) :
    maxPathLengthFrom a = ⨆ (b : V) (p : Path a b), (p.length : ℕ∞) := by
  rfl

/-- The set of lengths in `ℕ∞` of paths starting at `a` is nonempty, witnessed by `0` from
`Path.nil`. -/
theorem nonempty_setOf_path_length (a : V) :
    {n : ℕ∞ | ∃ (b : V) (p : Path a b), (p.length : ℕ∞) = n}.Nonempty :=
  ⟨0, a, Path.nil, rfl⟩

/-- `PaperLib.Quiver.maxPathLengthFrom a` equals the supremum `sSup` of the nonempty set of
outgoing path lengths from `a`. -/
theorem maxPathLengthFrom_eq_sSup (a : V) :
    maxPathLengthFrom a = sSup {n : ℕ∞ | ∃ (b : V) (p : Path a b), (p.length : ℕ∞) = n} := by
  apply le_antisymm
  · refine iSup₂_le fun b p ↦ le_sSup ⟨b, p, rfl⟩
  · refine sSup_le ?_
    rintro n ⟨b, p, rfl⟩
    exact le_iSup₂ (f := fun (b : V) (p : Path a b) ↦ (p.length : ℕ∞)) b p

/-- The length of any path starting at `a` is bounded above by
`PaperLib.Quiver.maxPathLengthFrom a`. -/
theorem length_le_maxPathLengthFrom {a b : V} (p : Path a b) :
    (p.length : ℕ∞) ≤ maxPathLengthFrom a :=
  le_iSup₂ (f := fun (b : V) (p : Path a b) ↦ (p.length : ℕ∞)) b p

/-- Universal upper-bound characterization of `PaperLib.Quiver.maxPathLengthFrom a`. -/
theorem maxPathLengthFrom_le_iff {a : V} {m : ℕ∞} :
    maxPathLengthFrom a ≤ m ↔ ∀ (b : V) (p : Path a b), (p.length : ℕ∞) ≤ m :=
  iSup₂_le_iff

/-- A finite length `n : ℕ` is at most `PaperLib.Quiver.maxPathLengthFrom a` if and only if `a` is
the source of a directed path of exact length `n`. -/
theorem coe_le_maxPathLengthFrom_iff {a : V} {n : ℕ} :
    (n : ℕ∞) ≤ maxPathLengthFrom a ↔ ∃ (b : V) (p : Path a b), p.length = n := by
  constructor
  · intro hn
    by_contra hno
    push Not at hno
    cases n with
    | zero => exact hno a Path.nil rfl
    | succ k =>
      have hle : maxPathLengthFrom a ≤ (k : ℕ∞) := by
        rw [maxPathLengthFrom_le_iff]
        intro c p
        rw [Nat.cast_le]
        by_contra hpk
        have hk1 : k + 1 ≤ p.length := Nat.succ_le_of_lt (Nat.lt_of_not_ge hpk)
        obtain ⟨b, q, -, -, hq⟩ := p.exists_eq_comp_of_le_length hk1
        exact hno b q hq
      have hbad : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := hn.trans hle
      exact Nat.not_succ_le_self k (Nat.cast_le.mp hbad)
  · rintro ⟨b, p, rfl⟩
    exact length_le_maxPathLengthFrom p

/-- The maximum outgoing path length from `a` is zero if and only if `a` is a sink. -/
@[simp, grind =]
theorem maxPathLengthFrom_eq_zero_iff {a : V} :
    maxPathLengthFrom a = 0 ↔ TauCeti.Quiver.IsSink a := by
  rw [← nonpos_iff_eq_zero, maxPathLengthFrom_le_iff, TauCeti.Quiver.isSink_iff]
  constructor
  · intro h b
    refine ⟨fun e ↦ ?_⟩
    have he := h b e.toPath
    rw [Path.length_toPath, Nat.cast_one] at he
    exact zero_lt_one.not_ge he
  · intro h b p
    have hs : TauCeti.Quiver.IsSink a := (TauCeti.Quiver.isSink_iff a).mpr h
    rw [isSink_length_eq_zero hs p, Nat.cast_zero]

/-- At a sink, the maximum outgoing path length is zero. -/
theorem maxPathLengthFrom_eq_zero_of_isSink {a : V} (h : TauCeti.Quiver.IsSink a) :
    maxPathLengthFrom a = 0 :=
  maxPathLengthFrom_eq_zero_iff.mpr h

/-- The maximum outgoing path length from `a` is at least `1` if and only if `a` has an outgoing
arrow. -/
theorem one_le_maxPathLengthFrom_iff {a : V} :
    1 ≤ maxPathLengthFrom a ↔ ∃ b : V, Nonempty (a ⟶ b) := by
  rw [Order.one_le_iff_ne_zero, ne_eq, maxPathLengthFrom_eq_zero_iff, not_isSink_iff]

/-- The maximum outgoing path length from `a` is `⊤` if and only if paths of every finite length
start at `a`. -/
theorem maxPathLengthFrom_eq_top_iff {a : V} :
    maxPathLengthFrom a = ⊤ ↔ ∀ n : ℕ, ∃ (b : V) (p : Path a b), p.length = n := by
  constructor
  · intro h n
    refine coe_le_maxPathLengthFrom_iff.mp ?_
    rw [h]
    exact le_top
  · intro h
    rw [eq_top_iff]
    refine le_of_forall_lt fun m hm ↦ ?_
    cases m with
    | top => exact (lt_irrefl ⊤ hm).elim
    | coe n =>
      obtain ⟨b, p, hp⟩ := h (n + 1)
      have hle := length_le_maxPathLengthFrom p
      rw [hp, Nat.cast_add, Nat.cast_one] at hle
      exact ENat.natCast_lt_succ.trans_le hle

/-! ### Bellman recursion, sink attainment, and prefunctor monotonicity -/

/-- One-step Bellman inequality: along any arrow `e : a ⟶ b`, the maximum outgoing path length
drops by at least `1` in the sense `maxPathLengthFrom b + 1 ≤ maxPathLengthFrom a`. -/
theorem succ_maxPathLengthFrom_le {a b : V} (e : a ⟶ b) :
    maxPathLengthFrom b + 1 ≤ maxPathLengthFrom a := by
  have : Nonempty (Σ c : V, Path b c) := ⟨⟨b, Path.nil⟩⟩
  calc
    maxPathLengthFrom b + 1 = (⨆ x : Σ c : V, Path b c, (x.2.length : ℕ∞)) + 1 := by
      rw [maxPathLengthFrom, iSup_sigma']
    _ = ⨆ x : Σ c : V, Path b c, ((x.2.length : ℕ∞) + 1) :=
      ENat.iSup_add fun x : Σ c : V, Path b c ↦ (x.2.length : ℕ∞)
    _ ≤ maxPathLengthFrom a := by
      refine iSup_le fun x ↦ ?_
      have hlen : ((e.toPath.comp x.2).length : ℕ∞) = (x.2.length : ℕ∞) + 1 := by
        rw [Path.length_comp, Path.length_toPath, add_comm, Nat.cast_add, Nat.cast_one]
      rw [← hlen]
      exact length_le_maxPathLengthFrom (e.toPath.comp x.2)

/-- Bellman optimality equation in `sSup` form: `maxPathLengthFrom a` is the supremum of
`maxPathLengthFrom b + 1` over all out-neighbors `b` of `a` (with `sSup ∅ = 0` at sinks). -/
theorem maxPathLengthFrom_eq_sSup_succ (a : V) :
    maxPathLengthFrom a =
      sSup ((fun b : V ↦ maxPathLengthFrom b + 1) '' {b : V | Nonempty (a ⟶ b)}) := by
  apply le_antisymm
  · rw [maxPathLengthFrom_le_iff]
    intro c p
    by_cases hp : p.length = 0
    · rw [hp, Nat.cast_zero]
      exact bot_le
    · obtain ⟨b, e, q, -, hlen⟩ := p.length_ne_zero_iff_eq_comp.mp hp
      rw [hlen, Nat.cast_add, Nat.cast_one]
      have hq : (q.length : ℕ∞) + 1 ≤ maxPathLengthFrom b + 1 :=
        add_le_add_left (length_le_maxPathLengthFrom q) 1
      exact hq.trans (le_sSup ⟨b, ⟨e⟩, rfl⟩)
  · refine sSup_le ?_
    rintro m ⟨b, ⟨e⟩, rfl⟩
    exact succ_maxPathLengthFrom_le e

/-- Bellman optimality equation in indexed `iSup` form over the subtype of out-neighbors of `a`. -/
theorem maxPathLengthFrom_eq_iSup_succ (a : V) :
    maxPathLengthFrom a =
      ⨆ b : {b : V // Nonempty (a ⟶ b)}, (maxPathLengthFrom b.val + 1) := by
  rw [maxPathLengthFrom_eq_sSup_succ, sSup_image, iSup_subtype']
  rfl

/-- If `maxPathLengthFrom a` is finite (`≠ ⊤`), then there exists a directed path starting at `a`
that attains `maxPathLengthFrom a` and terminates at a sink. -/
theorem exists_path_length_eq_and_isSink_of_ne_top {a : V} (h : maxPathLengthFrom a ≠ ⊤) :
    ∃ (b : V) (p : Path a b), (p.length : ℕ∞) = maxPathLengthFrom a ∧ TauCeti.Quiver.IsSink b := by
  lift maxPathLengthFrom a to ℕ using h with n hn
  obtain ⟨b, p, hp⟩ := coe_le_maxPathLengthFrom_iff.mp (le_of_eq hn)
  refine ⟨b, p, by rw [hp], ?_⟩
  rw [TauCeti.Quiver.isSink_iff]
  intro c
  refine ⟨fun e ↦ ?_⟩
  have hle := length_le_maxPathLengthFrom (p.cons e)
  rw [← hn, Path.length_cons, hp, Nat.cast_le] at hle
  exact Nat.not_succ_le_self n hle

/-- Explicit finite-length form of terminal sink attainment: if `maxPathLengthFrom a = n` for
`n : ℕ`, some path from `a` of length `n` terminates at a sink. -/
theorem exists_path_length_eq_and_isSink_of_eq_coe {a : V} {n : ℕ}
    (h : maxPathLengthFrom a = n) :
    ∃ (b : V) (p : Path a b), p.length = n ∧ TauCeti.Quiver.IsSink b := by
  have hne : maxPathLengthFrom a ≠ ⊤ := by
    rw [h]
    exact ENat.natCast_ne_top n
  obtain ⟨b, p, hp, hsink⟩ := exists_path_length_eq_and_isSink_of_ne_top hne
  rw [h, Nat.cast_inj] at hp
  exact ⟨b, p, hp, hsink⟩

/-- Pushing paths along a prefunctor `F : U ⥤q V` can only increase `maxPathLengthFrom`. -/
theorem maxPathLengthFrom_le_map {U : Type*} [Quiver U] (F : U ⥤q V) (a : U) :
    maxPathLengthFrom a ≤ maxPathLengthFrom (F.obj a) := by
  rw [maxPathLengthFrom_le_iff]
  intro b p
  rw [← F.length_mapPath p]
  exact length_le_maxPathLengthFrom (F.mapPath p)

/-! ### Fixed-endpoint maximum path length -/

/-- The maximum length of a directed path from `a` to `b` in `V`, valued in `WithBot ℕ∞` (taking
the value `⊥` when `b` is not reachable from `a`, and `⊤` when paths from `a` to `b` have
unbounded length). -/
noncomputable def maxPathLength (a b : V) : WithBot ℕ∞ :=
  ⨆ (p : Path a b), (p.length : WithBot ℕ∞)

/-- Definitional expansion of `PaperLib.Quiver.maxPathLength`. -/
theorem maxPathLength_def (a b : V) :
    maxPathLength a b = ⨆ (p : Path a b), (p.length : WithBot ℕ∞) := by
  rfl

/-- Every directed path `p : Path a b` has length at most `PaperLib.Quiver.maxPathLength a b`. -/
theorem le_maxPathLength {a b : V} (p : Path a b) :
    (p.length : WithBot ℕ∞) ≤ maxPathLength a b :=
  le_iSup (fun q : Path a b ↦ (q.length : WithBot ℕ∞)) p

/-- `PaperLib.Quiver.maxPathLength a b` equals `⊥` if and only if `b` is not reachable from `a`. -/
@[simp, grind =]
theorem maxPathLength_eq_bot_iff {a b : V} :
    maxPathLength a b = ⊥ ↔ ¬ Reachable a b := by
  rw [maxPathLength, iSup_eq_bot]
  constructor
  · intro h ⟨p⟩
    exact WithBot.natCast_ne_bot p.length (h p)
  · intro h p
    exact (h ⟨p⟩).elim

/-- `0 ≤ PaperLib.Quiver.maxPathLength a b` if and only if `b` is reachable from `a`. -/
theorem zero_le_maxPathLength_iff {a b : V} :
    0 ≤ maxPathLength a b ↔ Reachable a b := by
  constructor
  · intro h
    by_contra hnr
    rw [maxPathLength_eq_bot_iff.mpr hnr] at h
    exact WithBot.coe_ne_bot (le_bot_iff.mp h)
  · rintro ⟨p⟩
    have h0 : (0 : WithBot ℕ∞) ≤ (p.length : WithBot ℕ∞) := by
      rw [← Nat.cast_zero, Nat.cast_le]
      exact Nat.zero_le p.length
    exact h0.trans (le_maxPathLength p)

/-- For `n : ℕ`, `(n : WithBot ℕ∞) ≤ maxPathLength a b` holds if and only if there exists a path
from `a` to `b` of length at least `n`. -/
theorem coe_le_maxPathLength_iff {a b : V} {n : ℕ} :
    (n : WithBot ℕ∞) ≤ maxPathLength a b ↔ ∃ p : Path a b, n ≤ p.length := by
  constructor
  · intro hn
    have hr : Reachable a b := by
      refine zero_le_maxPathLength_iff.mp ?_
      have h0 : (0 : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
        rw [← Nat.cast_zero, Nat.cast_le]
        exact Nat.zero_le n
      exact h0.trans hn
    by_contra hno
    push Not at hno
    cases n with
    | zero =>
      obtain ⟨p⟩ := hr
      exact Nat.not_lt_zero p.length (hno p)
    | succ k =>
      have hle : maxPathLength a b ≤ (k : WithBot ℕ∞) := by
        refine iSup_le fun p ↦ ?_
        exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (hno p))
      have hbad : k + 1 ≤ k := Nat.cast_le.mp (hn.trans hle)
      exact Nat.not_succ_le_self k hbad
  · rintro ⟨p, hp⟩
    exact (Nat.cast_le.mpr hp).trans (le_maxPathLength p)

/-- `PaperLib.Quiver.maxPathLength a b` equals `⊤` if and only if paths of arbitrarily large
finite length run from `a` to `b`. -/
theorem maxPathLength_eq_top_iff {a b : V} :
    maxPathLength a b = ⊤ ↔ ∀ n : ℕ, ∃ p : Path a b, n ≤ p.length := by
  constructor
  · intro h n
    refine coe_le_maxPathLength_iff.mp ?_
    rw [h]
    exact le_top
  · intro h
    rw [eq_top_iff]
    refine le_of_forall_lt fun m hm ↦ ?_
    cases m with
    | bot =>
      obtain ⟨p, -⟩ := h 0
      exact (WithBot.bot_lt_coe 0).trans_le (zero_le_maxPathLength_iff.mpr ⟨p⟩)
    | coe x =>
      cases x with
      | top => exact (lt_irrefl ⊤ hm).elim
      | coe n =>
        obtain ⟨p, hp⟩ := h (n + 1)
        have hle : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ maxPathLength a b :=
          coe_le_maxPathLength_iff.mpr ⟨p, hp⟩
        have hlt : ((n : ℕ∞) : WithBot ℕ∞) < ((n + 1 : ℕ) : WithBot ℕ∞) := by
          rw [← WithBot.coe_natCast]
          exact WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self n))
        exact hlt.trans_le hle

/-- At identical endpoints, `PaperLib.Quiver.maxPathLength a a` is always nonnegative. -/
theorem zero_le_maxPathLength_self (a : V) :
    0 ≤ maxPathLength a a :=
  zero_le_maxPathLength_iff.mpr (Reachable.refl a)

/-- Superadditive critical-path triangle inequality in `WithBot ℕ∞` (where `⊥ + x = ⊥` and
`x + ⊥ = ⊥` absorb unreachable segments). -/
theorem maxPathLength_add_le (a b c : V) :
    maxPathLength a b + maxPathLength b c ≤ maxPathLength a c := by
  by_cases hab : Reachable a b
  · by_cases hbc : Reachable b c
    · obtain ⟨p₀⟩ := hab
      obtain ⟨q₀⟩ := hbc
      have : Nonempty (Path a b) := ⟨p₀⟩
      have : Nonempty (Path b c) := ⟨q₀⟩
      have : Nonempty (Path a c) := ⟨p₀.comp q₀⟩
      have h_ab : maxPathLength a b = ((⨆ p : Path a b, (p.length : ℕ∞) : ℕ∞) : WithBot ℕ∞) := by
        rw [WithBot.coe_iSup (OrderTop.bddAbove _)]
        rfl
      have h_bc : maxPathLength b c = ((⨆ q : Path b c, (q.length : ℕ∞) : ℕ∞) : WithBot ℕ∞) := by
        rw [WithBot.coe_iSup (OrderTop.bddAbove _)]
        rfl
      have h_ac : ((⨆ r : Path a c, (r.length : ℕ∞) : ℕ∞) : WithBot ℕ∞) = maxPathLength a c := by
        rw [WithBot.coe_iSup (OrderTop.bddAbove _)]
        rfl
      rw [h_ab, h_bc, ← h_ac, ← WithBot.coe_add, WithBot.coe_le_coe]
      refine ENat.iSup_add_iSup_le fun p q ↦ ?_
      have hcomp : (p.length : ℕ∞) + (q.length : ℕ∞) = ((p.comp q).length : ℕ∞) := by
        rw [Path.length_comp, Nat.cast_add]
      rw [hcomp]
      exact le_iSup (fun r : Path a c ↦ (r.length : ℕ∞)) (p.comp q)
    · rw [maxPathLength_eq_bot_iff.mpr hbc, WithBot.add_bot]
      exact bot_le
  · rw [maxPathLength_eq_bot_iff.mpr hab, WithBot.bot_add]
    exact bot_le

/-- Taking the supremum of `PaperLib.Quiver.maxPathLength a b` over all target vertices `b` recovers
`(maxPathLengthFrom a : WithBot ℕ∞)`. -/
theorem iSup_maxPathLength_eq (a : V) :
    (⨆ b : V, maxPathLength a b) = (maxPathLengthFrom a : WithBot ℕ∞) := by
  apply le_antisymm
  · refine iSup_le fun b ↦ iSup_le fun p ↦ ?_
    rw [← WithBot.coe_natCast]
    exact WithBot.coe_le_coe.mpr (length_le_maxPathLengthFrom p)
  · have : Nonempty (Σ b : V, Path a b) := ⟨⟨a, Path.nil⟩⟩
    have hrhs : (maxPathLengthFrom a : WithBot ℕ∞) =
        ((⨆ x : Σ b : V, Path a b, (x.2.length : ℕ∞) : ℕ∞) : WithBot ℕ∞) := by
      rw [maxPathLengthFrom, iSup_sigma']
    rw [hrhs, WithBot.coe_iSup (OrderTop.bddAbove _)]
    refine iSup_le fun x ↦ ?_
    rw [WithBot.coe_natCast]
    exact le_iSup_of_le x.1 (le_maxPathLength x.2)

/-- Pushing paths along a prefunctor `F : U ⥤q V` can only increase
`PaperLib.Quiver.maxPathLength`. -/
theorem maxPathLength_le_map {U : Type*} [Quiver U] (F : U ⥤q V) (a b : U) :
    maxPathLength a b ≤ maxPathLength (F.obj a) (F.obj b) := by
  refine iSup_le fun p ↦ ?_
  rw [← F.length_mapPath p]
  exact le_maxPathLength (F.mapPath p)

end GeneralQuiver

/-! ### Nontrivial separation witnesses -/

section SeparationWitnesses

private structure SingleEdgeFin2 where
  val : Fin 2
  deriving DecidableEq

private instance instNontrivialSingleEdgeFin2 : Nontrivial SingleEdgeFin2 :=
  ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

private instance instQuiverSingleEdgeFin2 : Quiver.{0} SingleEdgeFin2 where
  Hom i j := PLift (i.val = 0 ∧ j.val = 1)

private lemma isSink_one_singleEdgeFin2 : TauCeti.Quiver.IsSink (⟨1⟩ : SingleEdgeFin2) := by
  rw [TauCeti.Quiver.isSink_iff]
  intro j
  exact ⟨fun e ↦ absurd e.down.1 (by decide)⟩

/-- Nontrivial unreachability witness: on a nontrivial vertex type,
`PaperLib.Quiver.maxPathLength` takes the value `⊥` between distinct unreachable vertices while
the quiver has an active arrow. -/
theorem exists_nontrivial_maxPathLength_eq_bot :
    ∃ (V : Type) (inst : Quiver.{0} V) (a b : V),
      Nontrivial V ∧ @maxPathLength V inst a b = ⊥ ∧ @maxPathLength V inst b a ≠ ⊥ := by
  refine ⟨SingleEdgeFin2, inferInstance, ⟨1⟩, ⟨0⟩, inferInstance, ?_, ?_⟩
  · rw [maxPathLength_eq_bot_iff]
    rintro ⟨p⟩
    exact absurd (isSink_one_singleEdgeFin2.eq_of_path p) (by decide)
  · rw [ne_eq, maxPathLength_eq_bot_iff, not_not]
    exact ⟨Hom.toPath (V := SingleEdgeFin2) (a := ⟨0⟩) (b := ⟨1⟩) ⟨⟨rfl, rfl⟩⟩⟩

/-- Nontrivial finite positive witness: on a nontrivial vertex type,
`PaperLib.Quiver.maxPathLength` takes a strictly positive finite value (`0 < maxPathLength a b`
and `maxPathLength a b ≠ ⊤`). -/
theorem exists_nontrivial_maxPathLength_pos_ne_top :
    ∃ (V : Type) (inst : Quiver.{0} V) (a b : V),
      Nontrivial V ∧ 0 < @maxPathLength V inst a b ∧ @maxPathLength V inst a b ≠ ⊤ := by
  refine ⟨SingleEdgeFin2, inferInstance, ⟨0⟩, ⟨1⟩, inferInstance, ?_⟩
  have hpath_le : ∀ p : Path (⟨0⟩ : SingleEdgeFin2) ⟨1⟩, p.length ≤ 1 := by
    intro p
    cases p with
    | cons q e =>
      obtain ⟨hc, -⟩ := e.down
      cases q with
      | nil => exact le_rfl
      | cons r f =>
        obtain ⟨-, hd⟩ := f.down
        exact absurd (hd.symm.trans hc) (by decide)
  have hmax : maxPathLength (⟨0⟩ : SingleEdgeFin2) ⟨1⟩ = 1 := by
    apply le_antisymm
    · refine iSup_le fun p ↦ ?_
      change (p.length : WithBot ℕ∞) ≤ ((1 : ℕ) : WithBot ℕ∞)
      exact Nat.cast_le.mpr (hpath_le p)
    · simpa using le_maxPathLength
        (Hom.toPath (V := SingleEdgeFin2) (a := ⟨0⟩) (b := ⟨1⟩) ⟨⟨rfl, rfl⟩⟩)
  rw [hmax]
  refine ⟨?_, ?_⟩
  · rw [← Nat.cast_zero, ← Nat.cast_one, Nat.cast_lt]
    exact Nat.zero_lt_one
  · intro htop
    exact ENat.one_ne_top (WithBot.coe_inj.mp htop)

end SeparationWitnesses

section LoopWitness

private structure LoopFin2 where
  val : Fin 2
  deriving DecidableEq

private instance instNontrivialLoopFin2 : Nontrivial LoopFin2 :=
  ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

private instance instQuiverLoopFin2 : Quiver.{0} LoopFin2 where
  Hom i j := PLift (i.val = 0 ∧ j.val = 0)

/-- Nontrivial infinite-length witness: on a nontrivial vertex type,
`PaperLib.Quiver.maxPathLengthFrom` attains `⊤`. -/
theorem exists_nontrivial_maxPathLengthFrom_eq_top :
    ∃ (V : Type) (inst : Quiver.{0} V) (a : V),
      Nontrivial V ∧ @maxPathLengthFrom V inst a = ⊤ := by
  refine ⟨LoopFin2, inferInstance, ⟨0⟩, inferInstance, ?_⟩
  rw [maxPathLengthFrom_eq_top_iff]
  intro n
  have hloop : ∀ k : ℕ, ∃ p : Path (⟨0⟩ : LoopFin2) ⟨0⟩, p.length = k := by
    intro k
    induction k with
    | zero => exact ⟨Path.nil, rfl⟩
    | succ k ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨p.cons ⟨⟨rfl, rfl⟩⟩, by rw [Path.length_cons, hp]⟩
  obtain ⟨p, hp⟩ := hloop n
  exact ⟨⟨0⟩, p, hp⟩

end LoopWitness

section ShortcutAndCycleWitnesses

private structure ShortcutFin3 where
  val : Fin 3
  deriving DecidableEq

private instance instNontrivialShortcutFin3 : Nontrivial ShortcutFin3 :=
  ⟨⟨⟨0⟩, ⟨2⟩, by decide⟩⟩

private instance instFiniteShortcutFin3 : Finite ShortcutFin3 :=
  Finite.of_injective ShortcutFin3.val fun i j h ↦ by cases i; cases j; cases h; rfl

private instance instQuiverShortcutFin3 : Quiver.{0} ShortcutFin3 where
  Hom i j := PLift (j.val < i.val)

private lemma add_length_le_shortcutFin3 {i j : ShortcutFin3} (p : Path i j) :
    j.val.val + p.length ≤ i.val.val := by
  induction p with
  | nil => exact Nat.le_of_eq (Nat.add_zero i.val.val)
  | @cons b c q e ih =>
    have he : c.val.val + 1 ≤ b.val.val := e.down
    rw [Path.length_cons]
    omega

/-- Concrete evaluation on the finite nontrivial three-vertex shortcut quiver
(`2 → 1 → 0` with shortcut `2 → 0`): between distinct vertices `a` and `c`, competing parallel
paths have lengths `1` and `2`, while `maxPathLength c a = ⊥`, `maxPathLength a c = 2`, and
`maxPathLengthFrom a = 2`. -/
theorem exists_nontrivial_shortcut_maxPathLength :
    ∃ (V : Type) (inst : Quiver.{0} V) (a c : V) (p₁ p₂ : @Path V inst a c),
      Nontrivial V ∧ Finite V ∧ a ≠ c ∧
        p₁.length = 1 ∧ p₂.length = 2 ∧
        @maxPathLength V inst c a = ⊥ ∧
        @maxPathLength V inst a c = 2 ∧
        @maxPathLengthFrom V inst a = 2 := by
  let e21 : (⟨2⟩ : ShortcutFin3) ⟶ ⟨1⟩ := ⟨by decide⟩
  let e10 : (⟨1⟩ : ShortcutFin3) ⟶ ⟨0⟩ := ⟨by decide⟩
  let e20 : (⟨2⟩ : ShortcutFin3) ⟶ ⟨0⟩ := ⟨by decide⟩
  refine ⟨ShortcutFin3, inferInstance, ⟨2⟩, ⟨0⟩, e20.toPath, e21.toPath.cons e10,
    inferInstance, inferInstance, by decide, rfl, rfl, ?_, ?_, ?_⟩
  · rw [maxPathLength_eq_bot_iff]
    rintro ⟨p⟩
    have hle := add_length_le_shortcutFin3 p
    change 2 + p.length ≤ 0 at hle
    omega
  · apply le_antisymm
    · refine iSup_le fun p ↦ ?_
      have h := add_length_le_shortcutFin3 p
      change 0 + p.length ≤ 2 at h
      have hle : p.length ≤ 2 := by omega
      exact Nat.cast_le.mpr hle
    · exact le_maxPathLength (e21.toPath.cons e10)
  · apply le_antisymm
    · rw [maxPathLengthFrom_le_iff]
      intro b p
      have h := add_length_le_shortcutFin3 p
      change b.val.val + p.length ≤ 2 at h
      have hle : p.length ≤ 2 := by omega
      exact Nat.cast_le.mpr hle
    · exact length_le_maxPathLengthFrom (e21.toPath.cons e10)

private structure TwoCycleFin2 where
  val : Fin 2
  deriving DecidableEq

private instance instNontrivialTwoCycleFin2 : Nontrivial TwoCycleFin2 :=
  ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

private instance instFiniteTwoCycleFin2 : Finite TwoCycleFin2 :=
  Finite.of_injective TwoCycleFin2.val fun i j h ↦ by cases i; cases j; cases h; rfl

private instance instQuiverTwoCycleFin2 : Quiver.{0} TwoCycleFin2 where
  Hom i j := PLift (i.val ≠ j.val)

/-- Concrete evaluation on the finite nontrivial two-cycle quiver (`0 ⇄ 1`): between distinct
vertices `a ≠ b`, both `PaperLib.Quiver.maxPathLength a b` and
`PaperLib.Quiver.maxPathLengthFrom a` equal `⊤`. -/
theorem exists_nontrivial_maxPathLength_eq_top :
    ∃ (V : Type) (inst : Quiver.{0} V) (a b : V),
      Nontrivial V ∧ Finite V ∧ a ≠ b ∧
        @maxPathLength V inst a b = ⊤ ∧ @maxPathLengthFrom V inst a = ⊤ := by
  let e01 : (⟨0⟩ : TwoCycleFin2) ⟶ ⟨1⟩ := ⟨by decide⟩
  let e10 : (⟨1⟩ : TwoCycleFin2) ⟶ ⟨0⟩ := ⟨by decide⟩
  have halt : ∀ k : ℕ, ∃ p : Path (⟨0⟩ : TwoCycleFin2) ⟨1⟩, p.length = 2 * k + 1 := by
    intro k
    induction k with
    | zero => exact ⟨e01.toPath, rfl⟩
    | succ k ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨(p.cons e10).cons e01, ?_⟩
      rw [Path.length_cons, Path.length_cons, hp]
      omega
  have hmax : maxPathLength (⟨0⟩ : TwoCycleFin2) ⟨1⟩ = ⊤ := by
    rw [maxPathLength_eq_top_iff]
    intro n
    obtain ⟨p, hp⟩ := halt n
    exact ⟨p, by omega⟩
  have hfrom : maxPathLengthFrom (⟨0⟩ : TwoCycleFin2) = ⊤ := by
    have htop : (⊤ : WithBot ℕ∞) ≤ (maxPathLengthFrom (⟨0⟩ : TwoCycleFin2) : WithBot ℕ∞) := by
      rw [← iSup_maxPathLength_eq, ← hmax]
      exact le_iSup (fun b : TwoCycleFin2 ↦ maxPathLength ⟨0⟩ b) ⟨1⟩
    exact WithBot.coe_inj.mp (top_unique htop)
  exact ⟨TwoCycleFin2, inferInstance, ⟨0⟩, ⟨1⟩, inferInstance, inferInstance, by decide, hmax,
    hfrom⟩

end ShortcutAndCycleWitnesses

end PaperLib.Quiver
