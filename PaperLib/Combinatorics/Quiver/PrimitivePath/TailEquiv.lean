/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.Combinatorics.Quiver.PrimitivePath.Basic

import Mathlib.Data.Nat.Sqrt

/-!
# Cyclic Rotations, Tail Equivalence, and Rationality of Rays

This module develops cyclic rotation equivalence of closed paths (`Quiver.Path.IsCyclicRotation`),
tail equivalence of infinite rays (`Quiver.InfinitePath.TailEquiv`,
`Quiver.InfinitePath.tailSetoid`), rational versus irrational infinite rays
(`Quiver.InfinitePath.IsRational`, `Quiver.InfinitePath.IsIrrational`), the rational normal form and
cyclic-rotation characterization of tail equivalence on periodic rays, and explicit 2-vertex
witnesses on `Quiver.CompleteTwoQuiver`. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Quiver.Path.IsCyclicRotation`: cyclic rotation equivalence on closed paths in a quiver.
* `Quiver.InfinitePath.TailEquiv` and `Quiver.InfinitePath.tailSetoid`: tail equivalence of
  infinite directed rays and its associated `Setoid`.
* `Quiver.InfinitePath.IsRational` and `Quiver.InfinitePath.IsIrrational`: eventually periodic
  (rational) and non-periodic (irrational) infinite rays.
* `Quiver.CompleteTwoQuiver.loopFalse`, `Quiver.CompleteTwoQuiver.loopTrue`,
  `Quiver.CompleteTwoQuiver.twoCycleFalse`, `Quiver.CompleteTwoQuiver.twoCycleTrue`,
  `Quiver.CompleteTwoQuiver.irrationalVertexSeq`, `Quiver.CompleteTwoQuiver.irrationalRay`:
  explicit primitive closed paths and an aperiodic ray on `Quiver.CompleteTwoQuiver`.

## Main results

* `Quiver.Path.IsCyclicRotation.refl`, `Quiver.Path.IsCyclicRotation.symm`,
  `Quiver.Path.IsCyclicRotation.trans`, `Quiver.Path.IsCyclicRotation.length_eq`,
  `Quiver.Path.IsCyclicRotation.isCycle_iff`,
  `Quiver.Path.IsCyclicRotation.isPrimitiveClosed_iff`: equivalence-relation and invariance
  properties of cyclic rotation.
* `Quiver.Path.drop_periodicInfinitePath_comp` and
  `Quiver.Path.exists_isCyclicRotation_periodicInfinitePath_eq_drop`: shifts of periodic rays
  coincide with periodic rays of cyclic rotations.
* `Quiver.InfinitePath.tailEquiv_iff_exists_pos`, `Quiver.InfinitePath.tailEquiv_drop`,
  `Quiver.InfinitePath.tailEquiv_cons`, `Quiver.InfinitePath.tailEquiv_prependPath`: invariance of
  tail equivalence under shifts and finite path prepending.
* `Quiver.InfinitePath.isRational_iff_exists_isPrimitiveClosed` and
  `Quiver.InfinitePath.isRational_iff_exists_prependPath_isPrimitiveClosed`: rational ray normal
  form via a finite prefix prepended onto a primitive periodic ray.
* `Quiver.Path.tailEquiv_periodicInfinitePath_iff_isCyclicRotation` and
  `Quiver.Path.tailEquiv_prependPath_periodicInfinitePath_iff`: cyclic-rotation characterization of
  tail equivalence for periodic and eventually periodic rays.
* `Quiver.CompleteTwoQuiver.isIrrational_irrationalRay`: explicit irrational ray witness.

## References

* G. Abrams, P. Ara, and M. Siles Molina, *Leavitt Path Algebras*, Lecture Notes in Mathematics
  2191, Springer, 2017, doi:10.1007/978-1-4471-7344-1.
* M. Lothaire, *Combinatorics on Words*, Cambridge Mathematical Library, Cambridge University
  Press, 1997, ISBN 0-521-59924-5.
* Shigeru Kuroda, Tran Giang Nam, *Anick type automorphisms and new irreducible representations
  of Leavitt path algebras*, arXiv:2103.00698 (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace Quiver

/-! ### 1. Cyclic rotations of closed paths -/

namespace Path

section CyclicRotation

variable {V : Type u} [Quiver.{v} V]

/-- Two closed paths `c : Path u u` and `d : Path v v` are *cyclic rotations* if there exist
paths `p : Path u v` and `q : Path v u` with `c = p.comp q` and `d = q.comp p`. -/
@[expose]
def IsCyclicRotation {u v : V} (c : Path u u) (d : Path v v) : Prop :=
  ∃ (p : Path u v) (q : Path v u), c = p.comp q ∧ d = q.comp p

/-- Definitional equation for `Quiver.Path.IsCyclicRotation`. -/
lemma isCyclicRotation_def {u v : V} (c : Path u u) (d : Path v v) :
    c.IsCyclicRotation d = ∃ (p : Path u v) (q : Path v u), c = p.comp q ∧ d = q.comp p :=
  rfl

/-- Characterization of `Quiver.Path.IsCyclicRotation`. -/
@[grind =]
theorem isCyclicRotation_iff {u v : V} {c : Path u u} {d : Path v v} :
    c.IsCyclicRotation d ↔ ∃ (p : Path u v) (q : Path v u), c = p.comp q ∧ d = q.comp p :=
  Iff.rfl

/-- Cyclic rotation is reflexive. -/
@[simp]
theorem IsCyclicRotation.refl {u : V} (c : Path u u) : c.IsCyclicRotation c :=
  ⟨c, Path.nil, (comp_nil c).symm, (nil_comp c).symm⟩

/-- Cyclic rotation is symmetric. -/
theorem IsCyclicRotation.symm {u v : V} {c : Path u u} {d : Path v v}
    (h : c.IsCyclicRotation d) : d.IsCyclicRotation c := by
  obtain ⟨p, q, rfl, rfl⟩ := h
  exact ⟨q, p, rfl, rfl⟩

/-- Cyclic rotation is transitive (proved via Levi's equidivisibility). -/
theorem IsCyclicRotation.trans {u v w : V} {c₁ : Path u u} {c₂ : Path v v} {c₃ : Path w w}
    (h₁₂ : c₁.IsCyclicRotation c₂) (h₂₃ : c₂.IsCyclicRotation c₃) :
    c₁.IsCyclicRotation c₃ := by
  obtain ⟨p₁, q₁, rfl, hq₁p₁⟩ := h₁₂
  obtain ⟨p₂, q₂, hp₂q₂, rfl⟩ := h₂₃
  have heq : q₁.comp p₁ = p₂.comp q₂ := hq₁p₁.symm.trans hp₂q₂
  rcases le_total q₁.length p₂.length with hle | hle
  · obtain ⟨r, ⟨hp₂_eq, hp₁_eq⟩, -⟩ := Path.levi heq hle
    subst hp₂_eq hp₁_eq
    refine ⟨r, q₂.comp q₁, ?_, ?_⟩ <;> rw [comp_assoc]
  · obtain ⟨r, ⟨hq₁_eq, hq₂_eq⟩, -⟩ := Path.levi heq.symm hle
    subst hq₁_eq hq₂_eq
    refine ⟨p₁.comp p₂, r, ?_, ?_⟩ <;> rw [comp_assoc]

/-- Cyclic rotations have equal path lengths. -/
theorem IsCyclicRotation.length_eq {u v : V} {c : Path u u} {d : Path v v}
    (h : c.IsCyclicRotation d) : c.length = d.length := by
  obtain ⟨p, q, rfl, rfl⟩ := h
  simp [Nat.add_comm]

/-- A cyclic rotation preserves `IsCycle`. -/
theorem IsCyclicRotation.isCycle_iff {u v : V} {c : Path u u} {d : Path v v}
    (h : c.IsCyclicRotation d) : c.IsCycle ↔ d.IsCycle := by
  obtain ⟨p, q, rfl, rfl⟩ := h
  exact isCycle_comp_comm p q

private lemma periodicInfinitePath_congr_eq {u : V} {p₁ p₂ : Path u u} (h : p₁ = p₂)
    (h₁ : 0 < p₁.length) (h₂ : 0 < p₂.length) :
    p₁.periodicInfinitePath h₁ = p₂.periodicInfinitePath h₂ := by
  subst h; rfl

/-- Shifting `((p.comp q).periodicInfinitePath hpq)` by `p.length` yields
`(q.comp p).periodicInfinitePath`. -/
theorem drop_periodicInfinitePath_comp {u v : V} (p : Path u v) (q : Path v u)
    (hpq : 0 < (p.comp q).length) :
    ((p.comp q).periodicInfinitePath hpq).drop p.length =
      (q.comp p).periodicInfinitePath (by simpa [Nat.add_comm] using hpq) := by
  let c := p.comp q
  let d := q.comp p
  have hd_pos : 0 < d.length := by simpa [c, d, Nat.add_comm] using hpq
  let γ := c.periodicInfinitePath hpq
  let δ := γ.drop p.length
  -- Step 1: Show that `δ = γ.drop p.length` has period `d.length`.
  have hper_δ : δ.drop d.length = δ := by
    change (γ.drop p.length).drop d.length = γ.drop p.length
    have hdlen : d.length = c.length := by simp [c, d, Nat.add_comm]
    rw [← InfinitePath.drop_add, Nat.add_comm, hdlen, InfinitePath.drop_add,
      drop_length_periodicInfinitePath]
  -- Step 2: Identify the length-`d.length` prefix arrow list and initial vertex of `δ`.
  have hpre_c : (γ.prefixPath c.length).toTotalList = p.toTotalList ++ q.toTotalList := by
    rw [toTotalList_prefixPath_periodicInfinitePath c hpq, toTotalList_comp]
  have hpre_p : (γ.prefixPath p.length).toTotalList = p.toTotalList := by
    have hadd := InfinitePath.toTotalList_prefixPath_add γ p.length q.length
    have hclen : c.length = p.length + q.length := length_comp p q
    rw [← hclen, hpre_c] at hadd
    exact (List.append_inj hadd (by simp [length_toTotalList])).1.symm
  have hpre_δ : (δ.prefixPath d.length).toTotalList = d.toTotalList := by
    have hsum1 : p.length + d.length = c.length + p.length := by
      simp only [c, d, length_comp]; omega
    have h1 := InfinitePath.toTotalList_prefixPath_add γ p.length d.length
    have h2 := InfinitePath.toTotalList_prefixPath_add γ c.length p.length
    rw [hsum1] at h1
    have hcomb := h1.symm.trans h2
    rw [drop_length_periodicInfinitePath c hpq, hpre_p, hpre_c, List.append_assoc] at hcomb
    exact (List.append_cancel_left hcomb).trans (by simp [d, toTotalList_comp])
  have hhead : δ.vertex 0 = v := by
    change (γ.drop p.length).vertex 0 = v
    rw [InfinitePath.drop_vertex, Nat.zero_add, periodicInfinitePath_vertex]
    cases q with
    | nil =>
      have hpc : p.length = c.length := by simp [c]
      rw [hpc, Nat.mod_self, vertexAt_zero]
    | cons q' e =>
      have hp_lt : p.length < c.length := by simp only [c, length_comp, length_cons]; omega
      rw [Nat.mod_eq_of_lt hp_lt]
      exact vertexAt_comp_left p (q'.cons e)
  -- Step 3: Reconstruct `δ` as `d.periodicInfinitePath` via periodic ray recovery.
  have hrec := InfinitePath.eq_periodicInfinitePath_of_drop_eq hper_δ hd_pos
  let r : Path v v :=
    ((δ.prefixPath d.length).cast rfl (InfinitePath.vertex_eq_zero_of_drop_eq hper_δ)).cast
      hhead hhead
  have hr_eq : r = d := by
    apply toTotalList_injective
    simpa [r] using hpre_δ
  have hr_pos : 0 < r.length := by simpa [r, d, c, length_cast] using hd_pos
  have hr₀_pos : 0 < ((δ.prefixPath d.length).cast rfl
      (InfinitePath.vertex_eq_zero_of_drop_eq hper_δ)).length := by
    simpa [length_cast] using hd_pos
  calc
    δ = ((δ.prefixPath d.length).cast rfl
          (InfinitePath.vertex_eq_zero_of_drop_eq hper_δ)).periodicInfinitePath hr₀_pos := hrec
    _ = r.periodicInfinitePath hr_pos := (periodicInfinitePath_cast hhead _ hr₀_pos hr_pos).symm
    _ = d.periodicInfinitePath (by simpa [d] using hd_pos) :=
      periodicInfinitePath_congr_eq hr_eq hr_pos _

private lemma isPrimitiveClosed_comp_of_isPrimitiveClosed {u v : V} {p : Path u v} {q : Path v u}
    (hc : (p.comp q).IsPrimitiveClosed) : (q.comp p).IsPrimitiveClosed := by
  have hd_pos : 0 < (q.comp p).length := by simpa [Nat.add_comm] using hc.length_pos
  refine ⟨hd_pos, fun r n hdr ↦ ?_⟩
  -- Step 1: Transfer the period `r.length` from `δ = (q.comp p)^∞` back to `γ = (p.comp q)^∞`.
  have hlen := congrArg Path.length hdr
  rw [length_loopPow] at hlen
  have hr_pos : 0 < r.length := Nat.pos_of_ne_zero fun hrl ↦ by
    rw [hrl, Nat.mul_zero] at hlen; omega
  let γ := (p.comp q).periodicInfinitePath hc.length_pos
  let δ := (q.comp p).periodicInfinitePath hd_pos
  have hdrop : γ.drop p.length = δ := drop_periodicInfinitePath_comp p q hc.length_pos
  have hdr_per : δ.drop r.length = δ := by
    have hdr_len : 0 < (r.loopPow n).length := hdr ▸ hd_pos
    have hper := periodicInfinitePath_loopPow r hdr_len hr_pos
    have hd_eq : δ = r.periodicInfinitePath hr_pos :=
      (periodicInfinitePath_congr_eq hdr hd_pos hdr_len).trans hper
    rw [hd_eq]
    exact drop_length_periodicInfinitePath r hr_pos
  have hper_γ : γ.drop r.length = γ := by
    rw [← hdrop] at hdr_per
    exact InfinitePath.drop_eq_of_drop_drop_eq hc.length_pos
      (drop_length_periodicInfinitePath _ hc.length_pos) hdr_per
  -- Step 2: Factor `p.comp q = w.loopPow n` from the `r.length`-prefix of `γ`.
  have hc_len : (p.comp q).length = n * r.length := by
    simpa [length_comp, Nat.add_comm] using hlen
  have hv0 : γ.vertex 0 = u := periodicInfinitePath_vertex_zero (p.comp q) hc.length_pos
  let w : Path u u :=
    ((γ.prefixPath r.length).cast rfl (InfinitePath.vertex_eq_zero_of_drop_eq hper_γ)).cast hv0 hv0
  have hmul := InfinitePath.prefixPath_mul_eq_loopPow hper_γ n
  have hpow : p.comp q = w.loopPow n := by
    have h1 := congrArg toTotalList hmul
    rw [toTotalList_loopPow, toTotalList_cast, toTotalList_cast] at h1
    have hw_l : w.toTotalList = (γ.prefixPath r.length).toTotalList := by simp [w]
    apply toTotalList_injective
    rw [toTotalList_loopPow, hw_l, h1, ← hc_len]
    exact (toTotalList_prefixPath_periodicInfinitePath (p.comp q) hc.length_pos).symm
  exact hc.eq_one_of_eq_loopPow hpow

/-- Cyclic rotation preserves `IsPrimitiveClosed`. -/
theorem IsCyclicRotation.isPrimitiveClosed_iff {u v : V} {c : Path u u} {d : Path v v}
    (h : c.IsCyclicRotation d) : c.IsPrimitiveClosed ↔ d.IsPrimitiveClosed := by
  obtain ⟨p, q, rfl, rfl⟩ := h
  exact ⟨isPrimitiveClosed_comp_of_isPrimitiveClosed, isPrimitiveClosed_comp_of_isPrimitiveClosed⟩

/-- Every drop of a periodic ray `c.periodicInfinitePath hc` equals the periodic ray of some
cyclic rotation `c'` of `c`. -/
theorem exists_isCyclicRotation_periodicInfinitePath_eq_drop {u : V} (c : Path u u)
    (hc : 0 < c.length) (m : ℕ) :
    ∃ (w : V) (c' : Path w w) (hc' : 0 < c'.length),
      c.IsCyclicRotation c' ∧ (c.periodicInfinitePath hc).drop m = c'.periodicInfinitePath hc' := by
  let r := m % c.length
  let qn := m / c.length
  have hr_le : r ≤ c.length := Nat.le_of_lt (Nat.mod_lt m hc)
  obtain ⟨w, p, q, hcpq, hp_len⟩ := c.exists_eq_comp_of_le_length hr_le
  have hc'_pos : 0 < (q.comp p).length := by simpa [hcpq, length_comp, Nat.add_comm] using hc
  refine ⟨w, q.comp p, hc'_pos, ⟨p, q, hcpq, rfl⟩, ?_⟩
  have hm_eq : m = qn * c.length + r :=
    (Nat.div_add_mod m c.length).symm.trans (by rw [Nat.mul_comm])
  rw [hm_eq, InfinitePath.drop_add,
    InfinitePath.drop_mul_of_drop_eq (drop_length_periodicInfinitePath c hc) qn, ← hp_len]
  subst hcpq
  exact drop_periodicInfinitePath_comp p q hc

end CyclicRotation

end Path

/-! ### 2. Tail equivalence, rational and irrational rays -/

namespace InfinitePath

section TailEquivalence

variable {V : Type u} [Quiver.{v} V]

/-- Two infinite rays `γ₁, γ₂ : InfinitePath V` are *tail-equivalent* (`γ₁ ~ γ₂`) if there
exist `m, n : ℕ` with `γ₁.drop m = γ₂.drop n`. -/
@[expose]
def TailEquiv (γ₁ γ₂ : InfinitePath V) : Prop :=
  ∃ m n : ℕ, γ₁.drop m = γ₂.drop n

/-- Definitional equation for `Quiver.InfinitePath.TailEquiv`. -/
lemma tailEquiv_def (γ₁ γ₂ : InfinitePath V) :
    γ₁.TailEquiv γ₂ = ∃ m n : ℕ, γ₁.drop m = γ₂.drop n :=
  rfl

/-- Characterization of `Quiver.InfinitePath.TailEquiv`. -/
@[grind =]
theorem tailEquiv_iff {γ₁ γ₂ : InfinitePath V} :
    γ₁.TailEquiv γ₂ ↔ ∃ m n : ℕ, γ₁.drop m = γ₂.drop n :=
  Iff.rfl

/-- Tail equivalence holds iff there exist positive shifts `m, n ≥ 1` with
`γ₁.drop m = γ₂.drop n`. -/
theorem tailEquiv_iff_exists_pos {γ₁ γ₂ : InfinitePath V} :
    γ₁.TailEquiv γ₂ ↔ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ γ₁.drop m = γ₂.drop n := by
  refine ⟨fun ⟨m, n, hmn⟩ ↦ ⟨m + 1, n + 1, Nat.succ_pos m, Nat.succ_pos n, ?_⟩,
    fun ⟨m, n, _, _, hmn⟩ ↦ ⟨m, n, hmn⟩⟩
  rw [drop_add, drop_add]
  exact congrArg (fun δ : InfinitePath V ↦ δ.drop 1) hmn

/-- Tail equivalence is reflexive. -/
@[simp]
theorem TailEquiv.refl (γ : InfinitePath V) : γ.TailEquiv γ :=
  ⟨0, 0, rfl⟩

/-- Tail equivalence is symmetric. -/
theorem TailEquiv.symm {γ₁ γ₂ : InfinitePath V} (h : γ₁.TailEquiv γ₂) : γ₂.TailEquiv γ₁ :=
  let ⟨m, n, hmn⟩ := h
  ⟨n, m, hmn.symm⟩

/-- Tail equivalence is transitive. -/
theorem TailEquiv.trans {γ₁ γ₂ γ₃ : InfinitePath V} (h₁₂ : γ₁.TailEquiv γ₂)
    (h₂₃ : γ₂.TailEquiv γ₃) : γ₁.TailEquiv γ₃ := by
  obtain ⟨m₁, n₁, h1⟩ := h₁₂
  obtain ⟨m₂, n₂, h2⟩ := h₂₃
  refine ⟨m₁ + m₂, n₂ + n₁, ?_⟩
  rw [drop_add, h1, ← drop_add, Nat.add_comm n₁ m₂, drop_add, h2, ← drop_add]

/-- The equivalence `Setoid` of tail equivalence on `InfinitePath V`. -/
@[expose]
def tailSetoid (V : Type u) [Quiver.{v} V] : Setoid (InfinitePath V) where
  r := TailEquiv
  iseqv := ⟨TailEquiv.refl, TailEquiv.symm, TailEquiv.trans⟩

/-- Every infinite ray is tail-equivalent to every shift `γ.drop n`. -/
@[simp]
theorem tailEquiv_drop (γ : InfinitePath V) (n : ℕ) : γ.TailEquiv (γ.drop n) :=
  ⟨n, 0, rfl⟩

/-- Prepending an arrow preserves tail equivalence. -/
@[simp]
theorem tailEquiv_cons (γ : InfinitePath V) {u : V} (e : u ⟶ γ.vertex 0) :
    (γ.cons e).TailEquiv γ :=
  ⟨1, 0, drop_one_cons γ e⟩

/-- Prepending any finite path preserves tail equivalence. -/
@[simp]
theorem tailEquiv_prependPath (γ : InfinitePath V) {u : V} (p : Path u (γ.vertex 0)) :
    (γ.prependPath p).TailEquiv γ :=
  ⟨p.length, 0, drop_length_prependPath γ p⟩

/-- An infinite ray `γ : InfinitePath V` is *rational* if it is tail-equivalent to a periodic
infinite ray `c.periodicInfinitePath hc` for some positive-length closed path `c : Path v v`. -/
@[expose]
def IsRational (γ : InfinitePath V) : Prop :=
  ∃ (v : V) (c : Path v v) (hc : 0 < c.length), γ.TailEquiv (c.periodicInfinitePath hc)

/-- Definitional equation for `Quiver.InfinitePath.IsRational`. -/
lemma isRational_def (γ : InfinitePath V) :
    γ.IsRational =
      ∃ (v : V) (c : Path v v) (hc : 0 < c.length), γ.TailEquiv (c.periodicInfinitePath hc) :=
  rfl

/-- Characterization of `Quiver.InfinitePath.IsRational`. -/
@[grind =]
theorem isRational_iff {γ : InfinitePath V} :
    γ.IsRational ↔
      ∃ (v : V) (c : Path v v) (hc : 0 < c.length), γ.TailEquiv (c.periodicInfinitePath hc) :=
  Iff.rfl

/-- An infinite ray `γ : InfinitePath V` is *irrational* if it is not rational. -/
@[expose]
def IsIrrational (γ : InfinitePath V) : Prop := ¬ γ.IsRational

/-- Definitional equation for `Quiver.InfinitePath.IsIrrational`. -/
lemma isIrrational_def (γ : InfinitePath V) : γ.IsIrrational = ¬ γ.IsRational := rfl

/-- Characterization of `Quiver.InfinitePath.IsIrrational`. -/
@[grind =]
theorem isIrrational_iff {γ : InfinitePath V} : γ.IsIrrational ↔ ¬ γ.IsRational := Iff.rfl

/-- Negating `IsIrrational` recovers `IsRational`. -/
@[simp]
theorem not_isIrrational_iff {γ : InfinitePath V} : ¬ γ.IsIrrational ↔ γ.IsRational :=
  not_not

/-- Tail-equivalent infinite rays are simultaneously rational. -/
theorem TailEquiv.isRational_iff {γ₁ γ₂ : InfinitePath V} (h : γ₁.TailEquiv γ₂) :
    γ₁.IsRational ↔ γ₂.IsRational :=
  ⟨fun ⟨v, c, hc, hr⟩ ↦ ⟨v, c, hc, h.symm.trans hr⟩,
   fun ⟨v, c, hc, hr⟩ ↦ ⟨v, c, hc, h.trans hr⟩⟩

/-- Tail-equivalent infinite rays are simultaneously irrational. -/
theorem TailEquiv.isIrrational_iff {γ₁ γ₂ : InfinitePath V} (h : γ₁.TailEquiv γ₂) :
    γ₁.IsIrrational ↔ γ₂.IsIrrational :=
  not_congr h.isRational_iff

/-- Every periodic ray `c.periodicInfinitePath hc` is rational. -/
@[simp]
theorem isRational_periodicInfinitePath {v : V} (c : Path v v) (hc : 0 < c.length) :
    (c.periodicInfinitePath hc).IsRational :=
  ⟨v, c, hc, TailEquiv.refl _⟩

/-- Every finite prefix prepended onto a periodic ray is rational. -/
theorem isRational_prependPath_periodicInfinitePath {u v : V} (c : Path v v) (hc : 0 < c.length)
    (p : Path u ((c.periodicInfinitePath hc).vertex 0)) :
    ((c.periodicInfinitePath hc).prependPath p).IsRational :=
  (tailEquiv_prependPath _ p).isRational_iff.mpr (isRational_periodicInfinitePath c hc)

/-- An infinite ray is rational iff it is tail-equivalent to `c.periodicInfinitePath hc.length_pos`
for some primitive closed path `c`. -/
theorem isRational_iff_exists_isPrimitiveClosed {γ : InfinitePath V} :
    γ.IsRational ↔
      ∃ (v : V) (c : Path v v) (hc : c.IsPrimitiveClosed),
        γ.TailEquiv (c.periodicInfinitePath hc.length_pos) := by
  refine ⟨fun ⟨v, c, hc, htail⟩ ↦ ?_, fun ⟨v, c, hc, htail⟩ ↦ ⟨v, c, hc.length_pos, htail⟩⟩
  obtain ⟨r, k, -, hr_prim, hc_eq⟩ := Path.exists_isPrimitiveClosed_eq_loopPow hc
  refine ⟨v, r, hr_prim, ?_⟩
  have hper : c.periodicInfinitePath hc = r.periodicInfinitePath hr_prim.length_pos := by
    have hlen : 0 < (r.loopPow k).length := hc_eq ▸ hc
    have := Path.periodicInfinitePath_loopPow r hlen hr_prim.length_pos
    subst hc_eq
    exact this
  rwa [← hper]

private lemma prependPath_cast_target_eq {γ₁ γ₂ : InfinitePath V} (hγ : γ₁ = γ₂) {u w : V}
    (p : Path u w) (h₁ : w = γ₁.vertex 0) (h₂ : w = γ₂.vertex 0) :
    γ₁.prependPath (p.cast rfl h₁) = γ₂.prependPath (p.cast rfl h₂) := by
  cases hγ; rfl

/-- **Rational ray normal form**: an infinite ray `γ` is rational iff `γ` equals a finite prefix
path `p : Path γ.head v` prepended onto the periodic ray of a primitive closed path
`c : Path v v`. -/
theorem isRational_iff_exists_prependPath_isPrimitiveClosed {γ : InfinitePath V} :
    γ.IsRational ↔
      ∃ (v : V) (c : Path v v) (hc : c.IsPrimitiveClosed) (p : Path γ.head v),
        γ = (c.periodicInfinitePath hc.length_pos).prependPath
          (p.cast rfl (Path.periodicInfinitePath_vertex_zero c hc.length_pos).symm) := by
  constructor
  · intro hrat
    obtain ⟨u, c, hc, m, n, hmn⟩ := isRational_iff_exists_isPrimitiveClosed.mp hrat
    obtain ⟨w, c', hc'_pos, hrot, hdrop⟩ :=
      Path.exists_isCyclicRotation_periodicInfinitePath_eq_drop c hc.length_pos n
    have hc'_prim : c'.IsPrimitiveClosed := hrot.isPrimitiveClosed_iff.mp hc
    have hdrop_eq : γ.drop m = c'.periodicInfinitePath hc'_pos := hmn.trans hdrop
    have hv : γ.vertex m = w :=
      (γ.drop_vertex_zero m).symm.trans <|
        (congrArg (fun δ : InfinitePath V ↦ δ.vertex 0) hdrop_eq).trans
          (Path.periodicInfinitePath_vertex_zero c' hc'_pos)
    let p : Path γ.head w := (γ.prefixPath m).cast rfl hv
    refine ⟨w, c', hc'_prim, p, ?_⟩
    have hrec := prependPath_prefixPath_drop γ m
    have hpre : ((γ.prefixPath m).cast rfl (γ.drop_vertex_zero m).symm) =
        ((γ.prefixPath m).cast rfl hv).cast rfl (hv.symm.trans (γ.drop_vertex_zero m).symm) := by
      simp
    have htar := prependPath_cast_target_eq hdrop_eq p
      (hv.symm.trans (γ.drop_vertex_zero m).symm)
      (Path.periodicInfinitePath_vertex_zero c' hc'_prim.length_pos).symm
    exact hrec.symm.trans (by dsimp only [p] at htar ⊢; rwa [hpre])
  · rintro ⟨v, c, hc, p, hγ⟩
    rw [hγ]
    exact isRational_prependPath_periodicInfinitePath c hc.length_pos _

end TailEquivalence

end InfinitePath

namespace Path

section PeriodicTailEquiv

variable {V : Type u} [Quiver.{v} V]

/-- **Cyclic-rotation criterion for periodic rays**: for primitive closed paths `c : Path u u`
and `d : Path v v`, their periodic rays `c^∞` and `d^∞` are tail-equivalent iff
`c.IsCyclicRotation d`. -/
theorem tailEquiv_periodicInfinitePath_iff_isCyclicRotation {u v : V} {c : Path u u} {d : Path v v}
    (hc : c.IsPrimitiveClosed) (hd : d.IsPrimitiveClosed) :
    (c.periodicInfinitePath hc.length_pos).TailEquiv (d.periodicInfinitePath hd.length_pos) ↔
      c.IsCyclicRotation d := by
  constructor
  · rintro ⟨m, n, hmn⟩
    obtain ⟨w₁, c', hc'_pos, hrot₁, hc'_eq⟩ :=
      exists_isCyclicRotation_periodicInfinitePath_eq_drop c hc.length_pos m
    obtain ⟨w₂, d', hd'_pos, hrot₂, hd'_eq⟩ :=
      exists_isCyclicRotation_periodicInfinitePath_eq_drop d hd.length_pos n
    have hc'_prim : c'.IsPrimitiveClosed := hrot₁.isPrimitiveClosed_iff.mp hc
    have hd'_prim : d'.IsPrimitiveClosed := hrot₂.isPrimitiveClosed_iff.mp hd
    have hper_eq : c'.periodicInfinitePath hc'_pos = d'.periodicInfinitePath hd'_pos :=
      hc'_eq.symm.trans (hmn.trans hd'_eq)
    have hw : w₁ = w₂ :=
      (periodicInfinitePath_vertex_zero c' hc'_pos).symm.trans <|
        (congrArg (fun δ : InfinitePath V ↦ δ.vertex 0) hper_eq).trans
          (periodicInfinitePath_vertex_zero d' hd'_pos)
    subst hw
    have hcd' : c' = d' := eq_of_isPrimitiveClosed_periodicInfinitePath_eq hc'_prim hd'_prim hper_eq
    exact hrot₁.trans (hcd' ▸ hrot₂.symm)
  · rintro ⟨p, q, rfl, rfl⟩
    refine ⟨p.length, 0, ?_⟩
    exact drop_periodicInfinitePath_comp p q hc.length_pos

/-- **Cyclic-rotation criterion with arbitrary finite prefixes**: for primitive closed paths
`c, d` and finite prefixes `α, β`, `(c^∞).prependPath α ~ (d^∞).prependPath β` iff
`c.IsCyclicRotation d`. -/
theorem tailEquiv_prependPath_periodicInfinitePath_iff {u₁ u₂ v₁ v₂ : V} {c : Path v₁ v₁}
    {d : Path v₂ v₂} (hc : c.IsPrimitiveClosed) (hd : d.IsPrimitiveClosed)
    (α : Path u₁ ((c.periodicInfinitePath hc.length_pos).vertex 0))
    (β : Path u₂ ((d.periodicInfinitePath hd.length_pos).vertex 0)) :
    ((c.periodicInfinitePath hc.length_pos).prependPath α).TailEquiv
        ((d.periodicInfinitePath hd.length_pos).prependPath β) ↔ c.IsCyclicRotation d := by
  have h1 := InfinitePath.tailEquiv_prependPath (c.periodicInfinitePath hc.length_pos) α
  have h2 := InfinitePath.tailEquiv_prependPath (d.periodicInfinitePath hd.length_pos) β
  have hiff := tailEquiv_periodicInfinitePath_iff_isCyclicRotation hc hd
  exact ⟨fun h ↦ hiff.mp (h1.symm.trans (h.trans h2)),
    fun h ↦ h1.trans ((hiff.mpr h).trans h2.symm)⟩

end PeriodicTailEquiv

end Path

/-! ### 3. Nontrivial 2-vertex witnesses on `Quiver.CompleteTwoQuiver` -/

namespace CompleteTwoQuiver

/-- Single self-loop at `false` in `Quiver.CompleteTwoQuiver`. -/
@[expose]
def loopFalse : @Path CompleteTwoQuiver _ false false :=
  @Hom.toPath CompleteTwoQuiver _ false false ()

/-- Single self-loop at `true` in `Quiver.CompleteTwoQuiver`. -/
@[expose]
def loopTrue : @Path CompleteTwoQuiver _ true true :=
  @Hom.toPath CompleteTwoQuiver _ true true ()

/-- Primitive 2-cycle starting at `false` (`false → true → false`). -/
@[expose]
def twoCycleFalse : @Path CompleteTwoQuiver _ false false :=
  (@Hom.toPath CompleteTwoQuiver _ false true ()).comp
    (@Hom.toPath CompleteTwoQuiver _ true false ())

/-- Primitive 2-cycle starting at `true` (`true → false → true`). -/
@[expose]
def twoCycleTrue : @Path CompleteTwoQuiver _ true true :=
  (@Hom.toPath CompleteTwoQuiver _ true false ()).comp
    (@Hom.toPath CompleteTwoQuiver _ false true ())

/-- `loopFalse` has length `1`. -/
@[simp]
theorem length_loopFalse : loopFalse.length = 1 := rfl

/-- `loopTrue` has length `1`. -/
@[simp]
theorem length_loopTrue : loopTrue.length = 1 := rfl

/-- `twoCycleFalse` has length `2`. -/
@[simp]
theorem length_twoCycleFalse : twoCycleFalse.length = 2 := rfl

/-- `twoCycleTrue` has length `2`. -/
@[simp]
theorem length_twoCycleTrue : twoCycleTrue.length = 2 := rfl

/-- `loopFalse` is primitive closed. -/
theorem isPrimitiveClosed_loopFalse : loopFalse.IsPrimitiveClosed :=
  @Path.isPrimitiveClosed_toPath CompleteTwoQuiver _ false ()

/-- `twoCycleFalse` is primitive closed (in fact a 2-cycle). -/
theorem isPrimitiveClosed_twoCycleFalse : twoCycleFalse.IsPrimitiveClosed := by
  refine Path.IsCycle.isPrimitiveClosed
    (Path.isCycle_iff.mpr ⟨by simp, ?_⟩)
  change List.Nodup ([(false : CompleteTwoQuiver), (true : CompleteTwoQuiver)])
  exact List.nodup_cons.mpr ⟨List.mem_singleton.not.mpr Bool.false_ne_true, List.nodup_singleton _⟩

/-- `twoCycleFalse` and `twoCycleTrue` are cyclic rotations at distinct vertices. -/
theorem isCyclicRotation_twoCycleFalse_twoCycleTrue :
    twoCycleFalse.IsCyclicRotation twoCycleTrue :=
  ⟨@Hom.toPath CompleteTwoQuiver _ false true (),
   @Hom.toPath CompleteTwoQuiver _ true false (), rfl, rfl⟩

/-- `loopFalse` and `twoCycleFalse` have lengths `1 ≠ 2`, so they are not cyclic rotations. -/
theorem not_isCyclicRotation_loopFalse_twoCycleFalse :
    ¬ loopFalse.IsCyclicRotation twoCycleFalse := by
  intro h
  have hlen := h.length_eq
  simp at hlen

/-- Periodic rays of `loopFalse` and `twoCycleFalse` are not tail-equivalent. -/
theorem not_tailEquiv_loopFalse_twoCycleFalse :
    ¬ (loopFalse.periodicInfinitePath isPrimitiveClosed_loopFalse.1).TailEquiv
        (twoCycleFalse.periodicInfinitePath isPrimitiveClosed_twoCycleFalse.1) := by
  rw [Path.tailEquiv_periodicInfinitePath_iff_isCyclicRotation isPrimitiveClosed_loopFalse
    isPrimitiveClosed_twoCycleFalse]
  exact not_isCyclicRotation_loopFalse_twoCycleFalse

/-- Explicit aperiodic vertex sequence on `CompleteTwoQuiver` taking `true` iff `n` is a square. -/
@[expose]
def irrationalVertexSeq (n : ℕ) : CompleteTwoQuiver :=
  decide (Nat.sqrt n * Nat.sqrt n = n)

/-- Explicit irrational ray on `CompleteTwoQuiver`. -/
@[expose]
def irrationalRay : InfinitePath CompleteTwoQuiver where
  vertex := irrationalVertexSeq
  arrow _ := ()

/-- `irrationalRay` is irrational (not tail-equivalent to any periodic ray). -/
theorem isIrrational_irrationalRay : irrationalRay.IsIrrational := by
  rintro ⟨v, c, hc, m, l, hml⟩
  -- Step 1: Extract eventual `p`-periodicity of `irrationalVertexSeq` from tail equivalence.
  let p := c.length
  have hp_pos : 0 < p := hc
  have hper_c : ∀ t : ℕ, (c.periodicInfinitePath hc).vertex (t + p + l) =
      (c.periodicInfinitePath hc).vertex (t + l) := fun t ↦ by
    have hdrop : ((c.periodicInfinitePath hc).drop l).drop p =
        (c.periodicInfinitePath hc).drop l := by
      rw [← InfinitePath.drop_add, Nat.add_comm, InfinitePath.drop_add,
        Path.drop_length_periodicInfinitePath c hc]
    have hv := congrArg (fun δ : InfinitePath CompleteTwoQuiver ↦ δ.vertex t) hdrop
    simpa [InfinitePath.drop_vertex, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hv
  have hper : ∀ t : ℕ, irrationalVertexSeq (t + m + p) = irrationalVertexSeq (t + m) := fun t ↦ by
    have h1 := congrArg (fun δ : InfinitePath CompleteTwoQuiver ↦ δ.vertex (t + p)) hml
    have h2 := congrArg (fun δ : InfinitePath CompleteTwoQuiver ↦ δ.vertex t) hml
    simp only [irrationalRay, InfinitePath.drop_vertex] at h1 h2
    rw [Nat.add_right_comm t m p, h1, hper_c t, ← h2]
  -- Step 2: Evaluate at the square `k^2` and the shifted non-square `k^2 + p` for `k = m + p + 1`.
  let k := m + p + 1
  have hk_sq_ge : m ≤ k * k := by
    have : k ≤ k * k := Nat.le_mul_self k
    omega
  have hsq : irrationalVertexSeq (k * k) = true := by
    simp only [irrationalVertexSeq, Nat.sqrt_eq k, decide_true]
    rfl
  have hshift := hper (k * k - m)
  rw [Nat.sub_add_cancel hk_sq_ge] at hshift
  have hlt1 : k * k < k * k + p := Nat.lt_add_of_pos_right hp_pos
  have hkk : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have hlt2 : k * k + p < k.succ ^ 2 := by
    rw [Nat.pow_two, Nat.succ_eq_add_one, hkk]
    omega
  have hsqrt : Nat.sqrt (k * k + p) = k :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr hlt2)) (Nat.le_sqrt.mpr (Nat.le_of_lt hlt1))
  have hnot_sq : irrationalVertexSeq (k * k + p) = false := by
    simp only [irrationalVertexSeq, hsqrt, Nat.left_eq_add, hp_pos.ne', decide_false]
    rfl
  -- Step 3: Derive a contradiction from `true = false`.
  rw [hsq, hnot_sq] at hshift
  exact Bool.noConfusion hshift

end CompleteTwoQuiver

end Quiver
