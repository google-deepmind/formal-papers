module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.RelClasses

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Single-Reversed Oriented Paths and Homomorphism Rigidity

This module constructs oriented paths `PaperLib.Digraph.orientedPath` and the canonical
single-reversed oriented path family `PaperLib.Digraph.singleReversedPath L r` on `Fin (L + 1)` —
obtained by directing every edge `i → i + 1` forward except the single reversed arc `r + 1 → r` —
together with its discrete integer level potential `PaperLib.Digraph.singleReversedLevel`,
endpoint-pinned, zero-pinned, and free homomorphism rigidity theorems, and the exact homomorphism
incomparability characterization under standard Lean axioms.

## Main definitions

* `PaperLib.Digraph.Hom`: digraph homomorphisms `D.Adj →r E.Adj`.
* `PaperLib.Digraph.orientedPath`: oriented path on `Fin (L + 1)` directed by `dirs : Fin L → Bool`.
* `PaperLib.Digraph.singleReversedDirs`: orientation tuple reversing only edge `r`.
* `PaperLib.Digraph.singleReversedPath`: single-reversed oriented path on `Fin (L + 1)`.
* `PaperLib.Digraph.singleReversedLevel`: piecewise-linear integer potential increasing by `1`
  along every arc of `singleReversedPath L r`.

## Main results

* `PaperLib.Digraph.orientedPath_irrefl`, `PaperLib.Digraph.orientedPath_asymm`:
  oriented paths are loopless and asymmetric.
* `PaperLib.Digraph.singleReversedLevel_sub_eq_one_of_adj`,
  `PaperLib.Digraph.potential_sub_eq_singleReversedLevel_sub`,
  `PaperLib.Digraph.singleReversedLevel_sub_eq_of_hom`: unit potential increments and preservation
  of potential differences along digraph homomorphisms.
* `PaperLib.Digraph.singleReversedPath_eq_of_endpoints`: endpoint-pinned rigidity for `r₁, r₂ < L`.
* `PaperLib.Digraph.singleReversedPath_eq_of_zero`: zero-pinned rigidity for `r₁ < L` and
  `r₂ + 3 ≤ L`.
* `PaperLib.Digraph.singleReversedPath_eq_of_hom`,
  `PaperLib.Digraph.nonempty_hom_singleReversedPath_iff`: free homomorphism rigidity and pairwise
  incomparability for `2 ≤ r₂` and `r₁ + 3, r₂ + 3 ≤ L`.

## References

* P. Hell and J. Nešetřil, *Graphs and Homomorphisms*, Oxford Lecture Series in Mathematics and
  Its Applications, vol. 28, Oxford University Press, 2004, ISBN 978-0-19-852817-3.
* J. Bulín, D. Delić, M. Jackson, and T. Niven, *A finer reduction of constraint problems to
  digraphs*, Logical Methods in Computer Science 11(4:18), 2015, doi:10.2168/LMCS-11(4:18)2015.
* Alexey Barsukov, Mamadou Moustapha Kanté, *Generalisations of Matrix Partitions : Complexity
  and Obstructions*, arXiv:2107.13809 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Digraph

section OrientedPath

/-- A homomorphism from digraph `D` to digraph `E` is an adjacency-preserving map `D.Adj →r E.Adj`.
-/
abbrev Hom {V W : Type*} (D : _root_.Digraph V) (E : _root_.Digraph W) : Type _ :=
  D.Adj →r E.Adj

/-- The canonical oriented path of length `L` on `Fin (L + 1)` with edge directions given by
`dirs : Fin L → Bool` (`true` directs `i → i + 1`, `false` directs `i + 1 → i`). -/
@[expose] def orientedPath (L : ℕ) (dirs : Fin L → Bool) : _root_.Digraph (Fin (L + 1)) where
  Adj i j :=
    (∃ hi : i.val < L, j.val = i.val + 1 ∧ dirs ⟨i.val, hi⟩ = true) ∨
      (∃ hj : j.val < L, i.val = j.val + 1 ∧ dirs ⟨j.val, hj⟩ = false)

/-- Adjacency characterization for `orientedPath L dirs`. -/
theorem orientedPath_adj (L : ℕ) (dirs : Fin L → Bool) (i j : Fin (L + 1)) :
    (orientedPath L dirs).Adj i j ↔
      (∃ hi : i.val < L, j.val = i.val + 1 ∧ dirs ⟨i.val, hi⟩ = true) ∨
        (∃ hj : j.val < L, i.val = j.val + 1 ∧ dirs ⟨j.val, hj⟩ = false) :=
  .rfl

/-- Every oriented path is loopless (irreflexive). -/
theorem orientedPath_irrefl (L : ℕ) (dirs : Fin L → Bool) (i : Fin (L + 1)) :
    ¬ (orientedPath L dirs).Adj i i := by
  rintro (⟨_, h, _⟩ | ⟨_, h, _⟩) <;> omega

/-- Every oriented path is asymmetric (no antiparallel pair of arcs). -/
theorem orientedPath_asymm (L : ℕ) (dirs : Fin L → Bool) {i j : Fin (L + 1)}
    (hij : (orientedPath L dirs).Adj i j) : ¬ (orientedPath L dirs).Adj j i := by
  rintro hji
  rcases hij with ⟨hi, h1, hd1⟩ | ⟨hj, h1, hd1⟩ <;>
    rcases hji with ⟨hj', h2, hd2⟩ | ⟨hi', h2, hd2⟩
  · omega
  · have heq : (⟨i.val, hi⟩ : Fin L) = ⟨i.val, hi'⟩ := rfl
    rw [heq, hd2] at hd1
    cases hd1
  · have heq : (⟨j.val, hj⟩ : Fin L) = ⟨j.val, hj'⟩ := rfl
    rw [heq, hd2] at hd1
    cases hd1
  · omega

end OrientedPath

section SingleReversedPath

/-- The orientation tuple of length `L` reversing only edge `r` (`false` at `r`, `true`
elsewhere). -/
@[expose] def singleReversedDirs (L r : ℕ) : Fin L → Bool := fun i ↦ decide (i.val ≠ r)

/-- At index `r < L`, `singleReversedDirs L r` takes the reversed direction `false`. -/
@[simp] theorem singleReversedDirs_at {L r : ℕ} (hr : r < L) :
    singleReversedDirs L r ⟨r, hr⟩ = false := by
  simp [singleReversedDirs]

/-- At any edge index `i` with `i.val ≠ r`, `singleReversedDirs L r` takes the forward direction
`true`. -/
theorem singleReversedDirs_ne {L r : ℕ} {i : Fin L} (hi : i.val ≠ r) :
    singleReversedDirs L r i = true := by
  simp [singleReversedDirs, hi]

/-- The single-reversed oriented path on `Fin (L + 1)` with all edges `i → i + 1` forward except
for the reversed arc `r + 1 → r` (when `r < L`). -/
@[expose] def singleReversedPath (L r : ℕ) : _root_.Digraph (Fin (L + 1)) :=
  orientedPath L (singleReversedDirs L r)

/-- Explicit adjacency characterization for `singleReversedPath L r`. -/
theorem singleReversedPath_adj (L r : ℕ) (i j : Fin (L + 1)) :
    (singleReversedPath L r).Adj i j ↔
      (j.val = i.val + 1 ∧ i.val ≠ r) ∨ (i.val = r + 1 ∧ j.val = r) := by
  rw [singleReversedPath, orientedPath_adj]
  constructor
  · rintro (⟨_, hj, hd⟩ | ⟨_, hi, hd⟩)
    · exact .inl ⟨hj, by simpa [singleReversedDirs] using hd⟩
    · have hjr : j.val = r := by simpa [singleReversedDirs] using hd
      exact .inr ⟨by omega, hjr⟩
  · rintro (⟨hj, hir⟩ | ⟨hi, hj⟩)
    · have hil : i.val < L := by have := j.isLt; omega
      exact .inl ⟨hil, hj, by simp [singleReversedDirs, hir]⟩
    · have hjl : j.val < L := by have := i.isLt; omega
      exact .inr ⟨hjl, by omega, by simp [singleReversedDirs, hj]⟩

instance instDecidableRelSingleReversedPathAdj (L r : ℕ) :
    DecidableRel (singleReversedPath L r).Adj := fun i j ↦
  decidable_of_iff ((j.val = i.val + 1 ∧ i.val ≠ r) ∨ (i.val = r + 1 ∧ j.val = r))
    (singleReversedPath_adj L r i j).symm

/-- A forward step `(i, j)` with `j.val = i.val + 1` and `i.val ≠ r` is an arc of
`singleReversedPath L r`. -/
theorem singleReversedPath_adj_fwd {L r : ℕ} {i j : Fin (L + 1)}
    (hij : j.val = i.val + 1) (hi : i.val ≠ r) : (singleReversedPath L r).Adj i j :=
  (singleReversedPath_adj L r i j).mpr (.inl ⟨hij, hi⟩)

/-- The reversed step `(i, j)` with `i.val = r + 1` and `j.val = r` is an arc of
`singleReversedPath L r`. -/
theorem singleReversedPath_adj_rev {L r : ℕ} {i j : Fin (L + 1)}
    (hi : i.val = r + 1) (hj : j.val = r) : (singleReversedPath L r).Adj i j :=
  (singleReversedPath_adj L r i j).mpr (.inr ⟨hi, hj⟩)

/-- Every single-reversed oriented path is loopless. -/
theorem singleReversedPath_irrefl (L r : ℕ) (i : Fin (L + 1)) :
    ¬ (singleReversedPath L r).Adj i i :=
  orientedPath_irrefl L (singleReversedDirs L r) i

/-- Every single-reversed oriented path is asymmetric. -/
theorem singleReversedPath_asymm (L r : ℕ) {i j : Fin (L + 1)}
    (hij : (singleReversedPath L r).Adj i j) : ¬ (singleReversedPath L r).Adj j i :=
  orientedPath_asymm L (singleReversedDirs L r) hij

/-- Adjacent vertices in `singleReversedPath L r` differ by `1` in index. -/
theorem singleReversedPath_adj_step {L r : ℕ} {i j : Fin (L + 1)}
    (h : (singleReversedPath L r).Adj i j) : j.val = i.val + 1 ∨ i.val = j.val + 1 := by
  rcases (singleReversedPath_adj L r i j).mp h with ⟨hj, _⟩ | ⟨hi, hj⟩ <;> omega

end SingleReversedPath

section SingleReversedLevel

/-- Discrete integer level potential on `singleReversedPath L r`, assigning `x.val` for `x.val ≤ r`
and `x.val - 2` for `r < x.val` so every arc increases level by `1`. -/
@[expose] def singleReversedLevel (L r : ℕ) (x : Fin (L + 1)) : ℤ :=
  if x.val ≤ r then (x.val : ℤ) else (x.val : ℤ) - 2

/-- Evaluation of `singleReversedLevel L r x` for `x.val ≤ r`. -/
@[simp] theorem singleReversedLevel_of_le {L r : ℕ} {x : Fin (L + 1)} (hx : x.val ≤ r) :
    singleReversedLevel L r x = (x.val : ℤ) := by
  simp [singleReversedLevel, hx]

/-- Evaluation of `singleReversedLevel L r x` for `r < x.val`. -/
@[simp] theorem singleReversedLevel_of_gt {L r : ℕ} {x : Fin (L + 1)} (hx : r < x.val) :
    singleReversedLevel L r x = (x.val : ℤ) - 2 := by
  simp [singleReversedLevel, show ¬ x.val ≤ r by omega]

/-- The left endpoint `0` has level `0`. -/
@[simp] theorem singleReversedLevel_zero (L r : ℕ) :
    singleReversedLevel L r 0 = 0 := by
  simp [singleReversedLevel]

/-- For `r < L`, the right endpoint `Fin.last L` has level `(L : ℤ) - 2`. -/
theorem singleReversedLevel_last_of_lt {L r : ℕ} (hr : r < L) :
    singleReversedLevel L r (Fin.last L) = (L : ℤ) - 2 := by
  rw [singleReversedLevel_of_gt (by simpa using hr)]
  simp

/-- Every arc `(x, y)` of `singleReversedPath L r` increases `singleReversedLevel L r` by `1`. -/
theorem singleReversedLevel_sub_eq_one_of_adj {L r : ℕ} {x y : Fin (L + 1)}
    (h : (singleReversedPath L r).Adj x y) :
    singleReversedLevel L r y - singleReversedLevel L r x = 1 := by
  rcases (singleReversedPath_adj L r x y).mp h with ⟨hxy, _⟩ | ⟨hx, hy⟩
  · by_cases hxr : x.val ≤ r
    · have hyr : y.val ≤ r := by omega
      rw [singleReversedLevel_of_le hxr, singleReversedLevel_of_le hyr]
      omega
    · have hrx : r < x.val := by omega
      have hry : r < y.val := by omega
      rw [singleReversedLevel_of_gt hrx, singleReversedLevel_of_gt hry]
      omega
  · have hrx : r < x.val := by omega
    have hyr : y.val ≤ r := by omega
    rw [singleReversedLevel_of_gt hrx, singleReversedLevel_of_le hyr]
    omega

/-- Any digraph homomorphism from `singleReversedPath L r` into a digraph `D` equipped with an
increment-`1` integer potential `φ` preserves all potential differences. -/
theorem potential_sub_eq_singleReversedLevel_sub {V : Type*} {D : _root_.Digraph V} {L r : ℕ}
    (f : Hom (singleReversedPath L r) D) (φ : V → ℤ)
    (hφ : ∀ {u v : V}, D.Adj u v → φ v - φ u = 1) (x y : Fin (L + 1)) :
    φ (f y) - φ (f x) = singleReversedLevel L r y - singleReversedLevel L r x := by
  have hconst : ∀ (k : ℕ) (hk : k < L + 1),
      φ (f ⟨k, hk⟩) - singleReversedLevel L r ⟨k, hk⟩ =
        φ (f 0) - singleReversedLevel L r 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < L + 1 := by omega
      have hih := ih hk'
      by_cases hkr : k = r
      · have hadj : (singleReversedPath L r).Adj ⟨k + 1, hk⟩ ⟨k, hk'⟩ :=
          singleReversedPath_adj_rev (by dsimp; omega) hkr
        have h1 := hφ (f.map_rel hadj)
        have h2 := singleReversedLevel_sub_eq_one_of_adj hadj
        omega
      · have hadj : (singleReversedPath L r).Adj ⟨k, hk'⟩ ⟨k + 1, hk⟩ :=
          singleReversedPath_adj_fwd rfl hkr
        have h1 := hφ (f.map_rel hadj)
        have h2 := singleReversedLevel_sub_eq_one_of_adj hadj
        omega
  have hx := hconst x.val x.isLt
  have hy := hconst y.val y.isLt
  simp only [Fin.eta] at hx hy
  omega

/-- Any digraph homomorphism between single-reversed paths preserves all `singleReversedLevel`
differences. -/
theorem singleReversedLevel_sub_eq_of_hom {L r L' r' : ℕ}
    (f : Hom (singleReversedPath L r) (singleReversedPath L' r')) (x y : Fin (L + 1)) :
    singleReversedLevel L' r' (f y) - singleReversedLevel L' r' (f x) =
      singleReversedLevel L r y - singleReversedLevel L r x :=
  potential_sub_eq_singleReversedLevel_sub f (singleReversedLevel L' r')
    (fun huv ↦ singleReversedLevel_sub_eq_one_of_adj huv) x y

/-- For `2 ≤ r`, `singleReversedLevel L r` is everywhere nonnegative. -/
theorem zero_le_singleReversedLevel {L r : ℕ} (hr : 2 ≤ r) (x : Fin (L + 1)) :
    0 ≤ singleReversedLevel L r x := by
  by_cases hx : x.val ≤ r
  · rw [singleReversedLevel_of_le hx]; omega
  · rw [singleReversedLevel_of_gt (by omega)]; omega

/-- For `2 ≤ r`, `singleReversedLevel L r x = 0` holds if and only if `x = 0`. -/
theorem singleReversedLevel_eq_zero_iff {L r : ℕ} (hr : 2 ≤ r) (x : Fin (L + 1)) :
    singleReversedLevel L r x = 0 ↔ x = 0 := by
  rw [Fin.ext_iff, Fin.val_zero]
  by_cases hx : x.val ≤ r
  · rw [singleReversedLevel_of_le hx]; omega
  · rw [singleReversedLevel_of_gt (by omega)]; omega

/-- For `r + 3 ≤ L`, `singleReversedLevel L r` is bounded above by `(L : ℤ) - 2`. -/
theorem singleReversedLevel_le_last {L r : ℕ} (hr : r + 3 ≤ L) (x : Fin (L + 1)) :
    singleReversedLevel L r x ≤ (L : ℤ) - 2 := by
  have hxL : x.val ≤ L := Nat.lt_succ_iff.mp x.isLt
  by_cases hx : x.val ≤ r
  · rw [singleReversedLevel_of_le hx]; omega
  · rw [singleReversedLevel_of_gt (by omega)]; omega

/-- For `r + 3 ≤ L`, `singleReversedLevel L r x = (L : ℤ) - 2` holds if and only if
`x = Fin.last L`. -/
theorem singleReversedLevel_eq_last_iff {L r : ℕ} (hr : r + 3 ≤ L) (x : Fin (L + 1)) :
    singleReversedLevel L r x = (L : ℤ) - 2 ↔ x = Fin.last L := by
  have hxL : x.val ≤ L := Nat.lt_succ_iff.mp x.isLt
  rw [Fin.ext_iff, Fin.val_last]
  by_cases hx : x.val ≤ r
  · rw [singleReversedLevel_of_le hx]; omega
  · rw [singleReversedLevel_of_gt (by omega)]; omega

end SingleReversedLevel

section Rigidity

private lemma adj_fwd_step_of_le {L r : ℕ} {u v : Fin (L + 1)} (hu : u.val ≤ r)
    (h : (singleReversedPath L r).Adj u v) : u.val < r ∧ v.val = u.val + 1 := by
  rcases (singleReversedPath_adj L r u v).mp h with ⟨hv, hne⟩ | ⟨hu', _⟩ <;> omega

private lemma adj_bwd_step_of_le {L r : ℕ} {u v : Fin (L + 1)} (hv : r + 1 ≤ v.val)
    (h : (singleReversedPath L r).Adj u v) : r + 2 ≤ v.val ∧ u.val + 1 = v.val := by
  rcases (singleReversedPath_adj L r u v).mp h with ⟨hv', hne⟩ | ⟨_, hv'⟩ <;> omega

/-- **Endpoint-pinned rigidity**: for `r₁ < L` and `r₂ < L`, any digraph homomorphism
`f : singleReversedPath L r₁ → singleReversedPath L r₂` fixing `0` and `Fin.last L` forces
`r₁ = r₂` and `f x = x` for all `x`. -/
theorem singleReversedPath_eq_of_endpoints {L r₁ r₂ : ℕ} (hr₁ : r₁ < L) (hr₂ : r₂ < L)
    (f : Hom (singleReversedPath L r₁) (singleReversedPath L r₂))
    (h0 : f 0 = 0) (hlast : f (Fin.last L) = Fin.last L) : r₁ = r₂ ∧ ∀ x, f x = x := by
  -- Step 1: Forward induction pins vertices `0, ..., r₁` and gives `r₁ ≤ r₂`.
  have hfwd : ∀ (i : ℕ) (hi : i ≤ r₁),
      i ≤ r₂ ∧ f ⟨i, by omega⟩ = ⟨i, by omega⟩ := by
    intro i hi
    induction i with
    | zero => exact ⟨Nat.zero_le r₂, h0⟩
    | succ i ih =>
      have hi1 : i + 1 < L + 1 := by omega
      have hi0 : i < L + 1 := by omega
      obtain ⟨ih_le, ih_eq⟩ := ih (by omega)
      have hadj : (singleReversedPath L r₁).Adj ⟨i, hi0⟩ ⟨i + 1, hi1⟩ :=
        singleReversedPath_adj_fwd rfl (by dsimp; omega)
      have hadj2 : (singleReversedPath L r₂).Adj ⟨i, hi0⟩ (f ⟨i + 1, hi1⟩) := by
        simpa [ih_eq] using f.map_rel hadj
      obtain ⟨hir₂, hval⟩ := adj_fwd_step_of_le ih_le hadj2
      exact ⟨by dsimp at hir₂; omega, Fin.ext (by simpa using hval)⟩
  -- Step 2: Backward induction pins vertices `L, ..., r₁ + 1` and gives `r₂ ≤ r₁`.
  have hbwd : ∀ (t : ℕ) (ht : r₁ + 1 + t ≤ L),
      r₂ + 1 + t ≤ L ∧ f ⟨L - t, by omega⟩ = ⟨L - t, by omega⟩ := by
    intro t ht
    induction t with
    | zero => exact ⟨by omega, by simpa [Fin.last] using hlast⟩
    | succ t ih =>
      have ht1 : L - (t + 1) < L + 1 := by omega
      have ht0 : L - t < L + 1 := by omega
      obtain ⟨ih_le, ih_eq⟩ := ih (by omega)
      have hadj : (singleReversedPath L r₁).Adj ⟨L - (t + 1), ht1⟩ ⟨L - t, ht0⟩ :=
        singleReversedPath_adj_fwd (by dsimp; omega) (by dsimp; omega)
      have hadj2 : (singleReversedPath L r₂).Adj (f ⟨L - (t + 1), ht1⟩) ⟨L - t, ht0⟩ := by
        simpa [ih_eq] using f.map_rel hadj
      have hrv : r₂ + 1 ≤ (⟨L - t, ht0⟩ : Fin (L + 1)).val := by dsimp; omega
      obtain ⟨hstep, hval⟩ := adj_bwd_step_of_le hrv hadj2
      exact ⟨by dsimp at hstep; omega, Fin.ext (by dsimp at hval ⊢; omega)⟩
  obtain ⟨h12, _⟩ := hfwd r₁ le_rfl
  obtain ⟨h21, _⟩ := hbwd (L - (r₁ + 1)) (by omega)
  refine ⟨by omega, fun x ↦ ?_⟩
  by_cases hx : x.val ≤ r₁
  · simpa using (hfwd x.val hx).2
  · have htx : r₁ + 1 + (L - x.val) ≤ L := by have := x.isLt; omega
    have hval := (hbwd (L - x.val) htx).2
    have hsub : L - (L - x.val) = x.val := by have := x.isLt; omega
    exact Fin.ext (by simpa [hsub] using congrArg Fin.val hval)

/-- **Zero-pinned rigidity**: for `r₁ < L` and `r₂ + 3 ≤ L`, any homomorphism
`f : singleReversedPath L r₁ → singleReversedPath L r₂` fixing `0` forces `r₁ = r₂` and
`f x = x` for all `x`. -/
theorem singleReversedPath_eq_of_zero {L r₁ r₂ : ℕ} (hr₁ : r₁ < L) (hr₂ : r₂ + 3 ≤ L)
    (f : Hom (singleReversedPath L r₁) (singleReversedPath L r₂)) (h0 : f 0 = 0) :
    r₁ = r₂ ∧ ∀ x, f x = x := by
  have hdiff := singleReversedLevel_sub_eq_of_hom f 0 (Fin.last L)
  rw [h0, singleReversedLevel_zero, singleReversedLevel_zero,
    singleReversedLevel_last_of_lt hr₁] at hdiff
  have hlast : f (Fin.last L) = Fin.last L :=
    (singleReversedLevel_eq_last_iff hr₂ (f (Fin.last L))).mp (by omega)
  exact singleReversedPath_eq_of_endpoints hr₁ (by omega) f h0 hlast

/-- **Free homomorphism rigidity**: whenever `2 ≤ r₂`, `r₁ + 3 ≤ L`, and `r₂ + 3 ≤ L`, any
homomorphism `f : singleReversedPath L r₁ → singleReversedPath L r₂` forces `r₁ = r₂` and
`f x = x` for all `x`. -/
theorem singleReversedPath_eq_of_hom {L r₁ r₂ : ℕ} (hr₂_lo : 2 ≤ r₂)
    (hr₁_hi : r₁ + 3 ≤ L) (hr₂_hi : r₂ + 3 ≤ L)
    (f : Hom (singleReversedPath L r₁) (singleReversedPath L r₂)) : r₁ = r₂ ∧ ∀ x, f x = x := by
  have hdiff := singleReversedLevel_sub_eq_of_hom f 0 (Fin.last L)
  rw [singleReversedLevel_zero, singleReversedLevel_last_of_lt (by omega)] at hdiff
  have h0_lo := zero_le_singleReversedLevel hr₂_lo (f 0)
  have hlast_hi := singleReversedLevel_le_last hr₂_hi (f (Fin.last L))
  have h0 : f 0 = 0 := (singleReversedLevel_eq_zero_iff hr₂_lo (f 0)).mp (by omega)
  exact singleReversedPath_eq_of_zero (by omega) hr₂_hi f h0

/-- **Path incomparability**: for `2 ≤ r₂` and `r₁ + 3, r₂ + 3 ≤ L`, a digraph homomorphism
`singleReversedPath L r₁ → singleReversedPath L r₂` exists if and only if `r₁ = r₂`. -/
theorem nonempty_hom_singleReversedPath_iff {L r₁ r₂ : ℕ} (hr₂_lo : 2 ≤ r₂)
    (hr₁_hi : r₁ + 3 ≤ L) (hr₂_hi : r₂ + 3 ≤ L) :
    Nonempty (Hom (singleReversedPath L r₁) (singleReversedPath L r₂)) ↔ r₁ = r₂ :=
  ⟨fun ⟨f⟩ ↦ (singleReversedPath_eq_of_hom hr₂_lo hr₁_hi hr₂_hi f).1,
   fun h ↦ h ▸ ⟨RelHom.id _⟩⟩

-- Sharpness and non-vacuity sanity checks (kept private per PaperLib API hygiene).
private theorem exists_hom_five_two_one :
    Nonempty (Hom (singleReversedPath 5 2) (singleReversedPath 5 1)) := by
  refine ⟨⟨![2, 3, 4, 3, 4, 5], fun {i j} hij ↦ ?_⟩⟩
  fin_cases i <;> fin_cases j <;> simp_all [singleReversedPath_adj]

private theorem exists_zero_hom_five_two_three :
    ∃ f : Hom (singleReversedPath 5 2) (singleReversedPath 5 3), f 0 = 0 := by
  refine ⟨⟨![0, 1, 2, 1, 2, 3], fun {i j} hij ↦ ?_⟩, rfl⟩
  fin_cases i <;> fin_cases j <;> simp_all [singleReversedPath_adj]

private theorem not_nonempty_hom_six_two_three :
    ¬ Nonempty (Hom (singleReversedPath 6 2) (singleReversedPath 6 3)) := by
  rw [nonempty_hom_singleReversedPath_iff (by omega) (by omega) (by omega)]
  omega

end Rigidity

end PaperLib.Digraph
