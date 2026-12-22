/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Enumerative.CylindricPartition.LatticePath
public import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.BoxedConvolution
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.LatticePath.BalancedPath
import Mathlib.Tactic.FieldSimp

/-!
# Path Symmetries, Raney's Cycle Lemma, and Boundary-Distance Sums

Geometric involutions and cyclic shifts on East–North lattice paths, Raney's cycle lemma for
upward-skip-free integer sequences, generalized ballot and Fuss–Catalan lattice path enumeration,
and the Nakamigawa–Tokushige boundary-distance sum formulas.

## Main declarations

- `PaperLib.CylindricPartition.LatticePath.reverseSteps`,
  `PaperLib.CylindricPartition.LatticePath.reverseStepsEquiv`,
  `PaperLib.CylindricPartition.LatticePath.rotatePrefix`,
  `PaperLib.CylindricPartition.LatticePath.rotatePrefixEquiv`,
  `PaperLib.CylindricPartition.LatticePath.cyclicShift`,
  `PaperLib.CylindricPartition.LatticePath.cyclicShiftEquiv`,
  `PaperLib.CylindricPartition.LatticePath.reflectDiag`,
  `PaperLib.CylindricPartition.LatticePath.reflectDiagEquiv`,
  `PaperLib.CylindricPartition.LatticePath.reflectDiagPrefix`,
  `PaperLib.CylindricPartition.LatticePath.reflectDiagPrefixEquiv`.
- `Combinatorics.HasPosPrefixSums`, `Combinatorics.periodicPrefixSum`,
  `Combinatorics.raneyLastPassage`, `Combinatorics.raneyCycleEquiv`,
  `Combinatorics.card_posPrefixSums_rotate_eq`, `Combinatorics.card_posPrefixSums_rotate_eq_sum`.
- `Combinatorics.IsSublinePath`, `Combinatorics.IsSuperlinePath`,
  `Combinatorics.SublineLatticePath`, `Combinatorics.SuperlineLatticePath`,
  `Combinatorics.mul_add_one_card_sublineLatticePath_eq`,
  `Combinatorics.mul_card_sublineLatticePath_eq`, `Combinatorics.card_sublineLatticePath_eq`,
  `Combinatorics.sublineEquivSuperline`, `Combinatorics.card_sublineLatticePath_eq_fussCatalan`,
  `Combinatorics.card_superlineLatticePath_eq_fussCatalan`.
- `Combinatorics.IsStrictlyAboveLine`, `Combinatorics.minVertDist`, `Combinatorics.minHorizDist`,
  `Combinatorics.minVertDist_pos_iff_isStrictlyAboveLine`,
  `Combinatorics.sum_max_zero_minVertDist_eq`, `Combinatorics.sum_minVertDist_strictlyAbove_eq`,
  `Combinatorics.sum_minHorizDist_strictlyAbove_eq`.

## References

* Benjamin Lou, Lucas Augustus Brown, *Minimal Bridges and a Rotation-Based Bijection*,
  arXiv:2608.11005 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace PaperLib.CylindricPartition.LatticePath
section Symmetries
variable {A E : ℤ × ℤ}

private theorem count_map_not (b : Bool) (l : List Bool) :
    (l.map (!·)).count b = l.count (!b) := by
  induction l with | nil => rfl | cons x _ ih => cases b <;> cases x <;> simp [ih]

private theorem map_not_map_not (l : List Bool) : (l.map (!·)).map (!·) = l := by
  rw [List.map_map, show (!·) ∘ (!·) = _root_.id from funext Bool.not_not, List.map_id]

private theorem count_rotate_eq (b : Bool) (l : List Bool) (r : ℕ) :
    (l.rotate r).count b = l.count b := by
  rw [List.rotate_eq_drop_append_take_mod, List.count_append, Nat.add_comm, ← List.count_append,
    List.take_append_drop]

private theorem count_take_add_count_drop (b : Bool) (l : List Bool) (k : ℕ) :
    (l.take k).count b + (l.drop k).count b = l.count b := by
  rw [← List.count_append, List.take_append_drop]

/-! ### Full Half-Turn Step Reversal and Prefix Rotation -/

/-- Full half-turn step reversal on `LatticePath A E`, reversing the order of its step list. -/
def reverseSteps (P : LatticePath A E) : LatticePath A E :=
  ⟨P.steps.reverse, (show endPoint A P.steps.reverse = endPoint A P.steps by
    simp [endPoint_def]).trans P.endPoint_eq⟩

/-- Definitional characterization of `LatticePath.reverseSteps`. -/
theorem reverseSteps_def (P : LatticePath A E) :
    P.reverseSteps = ⟨P.steps.reverse, P.reverseSteps.endPoint_eq⟩ := rfl

@[simp, grind =] theorem reverseSteps_steps (P : LatticePath A E) :
    P.reverseSteps.steps = P.steps.reverse := rfl

@[simp, grind =] theorem reverseSteps_reverseSteps (P : LatticePath A E) :
    P.reverseSteps.reverseSteps = P := LatticePath.ext (List.reverse_reverse P.steps)

/-- `LatticePath.reverseSteps` is an involution on `LatticePath A E`. -/
theorem reverseSteps_involutive (A E : ℤ × ℤ) :
    Function.Involutive (reverseSteps (A := A) (E := E)) := reverseSteps_reverseSteps

/-- Self-inverse bijection on `LatticePath A E` induced by `reverseSteps`. -/
def reverseStepsEquiv (A E : ℤ × ℤ) : LatticePath A E ≃ LatticePath A E :=
  ⟨reverseSteps, reverseSteps, reverseSteps_reverseSteps, reverseSteps_reverseSteps⟩

/-- Definitional characterization of `LatticePath.reverseStepsEquiv`. -/
theorem reverseStepsEquiv_def (A E : ℤ × ℤ) :
    reverseStepsEquiv A E = ⟨reverseSteps, reverseSteps, reverseSteps_reverseSteps,
      reverseSteps_reverseSteps⟩ := rfl

@[simp, grind =] theorem reverseStepsEquiv_apply (A E : ℤ × ℤ) (P : LatticePath A E) :
    reverseStepsEquiv A E P = P.reverseSteps := rfl

@[simp] theorem reverseStepsEquiv_symm (A E : ℤ × ℤ) :
    (reverseStepsEquiv A E).symm = reverseStepsEquiv A E := rfl

/-- Vertex formula `P.reverseSteps.vertex t = A + E - P.vertex (P.steps.length - t)` (`t ≤ |P|`). -/
theorem vertex_reverseSteps (P : LatticePath A E) {t : ℕ} (ht : t ≤ P.steps.length) :
    P.reverseSteps.vertex t = A + E - P.vertex (P.steps.length - t) := by
  set k := P.steps.length - t
  have hlen : (P.steps.drop k).reverse.length = t := by simp [k]; omega
  have htake : P.steps.reverse.take t = (P.steps.drop k).reverse := by
    conv_lhs => rw [← List.take_append_drop k P.steps, List.reverse_append]
    rw [List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le]
  have hcf := count_take_add_count_drop false P.steps k
  have hct := count_take_add_count_drop true P.steps k
  have h1 := P.count_false; have h2 := P.count_true
  rw [vertex_def, reverseSteps_steps, htake, vertex_def]
  ext <;> simp only [endPoint_def, List.count_reverse, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub] <;> omega

/-- Origin-based vertex formula `P.reverseSteps.vertex t = E - P.vertex (P.steps.length - t)`. -/
theorem vertex_reverseSteps_origin (P : LatticePath (0, 0) E) {t : ℕ} (ht : t ≤ P.steps.length) :
    P.reverseSteps.vertex t = E - P.vertex (P.steps.length - t) := by
  rw [P.vertex_reverseSteps ht]; ext <;> simp

/-- Prefix half-turn rotation up to step `m`, reversing `P.steps.take m` and fixing `drop m`. -/
def rotatePrefix (P : LatticePath A E) (m : ℕ) : LatticePath A E :=
  (P.head m).reverseSteps.append (P.tail m)

/-- Definitional characterization of `LatticePath.rotatePrefix`. -/
theorem rotatePrefix_def (P : LatticePath A E) (m : ℕ) :
    P.rotatePrefix m = (P.head m).reverseSteps.append (P.tail m) := rfl

@[simp, grind =] theorem rotatePrefix_steps (P : LatticePath A E) (m : ℕ) :
    (P.rotatePrefix m).steps = (P.steps.take m).reverse ++ P.steps.drop m := rfl

@[simp, grind =] theorem rotatePrefix_zero (P : LatticePath A E) : P.rotatePrefix 0 = P := by
  apply LatticePath.ext; simp

/-- When `P.steps.length ≤ m`, `P.rotatePrefix m` coincides with `P.reverseSteps`. -/
theorem rotatePrefix_of_length_le (P : LatticePath A E) {m : ℕ} (hm : P.steps.length ≤ m) :
    P.rotatePrefix m = P.reverseSteps := by
  apply LatticePath.ext; rw [rotatePrefix_steps, List.take_of_length_le hm,
    List.drop_eq_nil_of_le hm, List.append_nil, reverseSteps_steps]

@[simp, grind =] theorem rotatePrefix_rotatePrefix (P : LatticePath A E) (m : ℕ) :
    (P.rotatePrefix m).rotatePrefix m = P := by
  apply LatticePath.ext; by_cases hm : m ≤ P.steps.length
  · have hlen : ((P.steps.take m).reverse).length = m := by simp [Nat.min_eq_left hm]
    rw [rotatePrefix_steps, rotatePrefix_steps, List.take_append_of_le_length hlen.ge,
      List.take_of_length_le hlen.le, List.drop_append_of_le_length hlen.ge,
      List.drop_eq_nil_of_le hlen.le, List.nil_append, List.reverse_reverse, List.take_append_drop]
  · have hle : P.steps.length ≤ m := by omega
    have hlen' : (P.rotatePrefix m).steps.length ≤ m := by
      rw [P.rotatePrefix_of_length_le hle, reverseSteps_steps, List.length_reverse]; exact hle
    rw [(P.rotatePrefix m).rotatePrefix_of_length_le hlen', P.rotatePrefix_of_length_le hle,
      reverseSteps_reverseSteps]

/-- `fun P ↦ P.rotatePrefix m` is an involution on `LatticePath A E` for every `m : ℕ`. -/
theorem rotatePrefix_involutive (A E : ℤ × ℤ) (m : ℕ) :
    Function.Involutive (fun P : LatticePath A E ↦ P.rotatePrefix m) :=
  fun P ↦ P.rotatePrefix_rotatePrefix m

/-- Self-inverse bijection on `LatticePath A E` induced by `rotatePrefix m`. -/
def rotatePrefixEquiv (A E : ℤ × ℤ) (m : ℕ) : LatticePath A E ≃ LatticePath A E :=
  ⟨fun P ↦ P.rotatePrefix m, fun P ↦ P.rotatePrefix m,
    rotatePrefix_involutive A E m, rotatePrefix_involutive A E m⟩

@[simp, grind =] theorem rotatePrefixEquiv_apply (A E : ℤ × ℤ) (m : ℕ) (P : LatticePath A E) :
    rotatePrefixEquiv A E m P = P.rotatePrefix m := rfl

@[simp] theorem rotatePrefixEquiv_symm (A E : ℤ × ℤ) (m : ℕ) :
    (rotatePrefixEquiv A E m).symm = rotatePrefixEquiv A E m := rfl

/-- Prefix vertex formula `(P.rotatePrefix m).vertex t = A + P.vertex m - P.vertex (m - t)`
for `t ≤ m ≤ P.steps.length`. -/
theorem vertex_rotatePrefix_of_le (P : LatticePath A E) {m t : ℕ}
    (hm : m ≤ P.steps.length) (ht : t ≤ m) :
    (P.rotatePrefix m).vertex t = A + P.vertex m - P.vertex (m - t) := by
  have hhead_len : (P.head m).reverseSteps.steps.length = m := by
    rw [reverseSteps_steps, List.length_reverse, P.head_length hm]
  rw [rotatePrefix_def, vertex_append_left _ _ (ht.trans_eq hhead_len.symm),
    (P.head m).vertex_reverseSteps (by rw [P.head_length hm]; exact ht),
    P.head_length hm, P.vertex_head (Nat.sub_le m t)]

/-- Origin-based prefix vertex formula for `P.rotatePrefix m` (`t ≤ m ≤ P.steps.length`). -/
theorem vertex_rotatePrefix_origin_of_le (P : LatticePath (0, 0) E) {m t : ℕ}
    (hm : m ≤ P.steps.length) (ht : t ≤ m) :
    (P.rotatePrefix m).vertex t = P.vertex m - P.vertex (m - t) := by
  rw [P.vertex_rotatePrefix_of_le hm ht]; ext <;> simp

/-- Suffix invariance `(P.rotatePrefix m).vertex t = P.vertex t` for `m ≤ t`. -/
theorem vertex_rotatePrefix_of_ge (P : LatticePath A E) {m t : ℕ} (hmt : m ≤ t) :
    (P.rotatePrefix m).vertex t = P.vertex t := by
  by_cases hm : m ≤ P.steps.length
  · have hhead_len : (P.head m).reverseSteps.steps.length = m := by
      rw [reverseSteps_steps, List.length_reverse, P.head_length hm]
    rw [rotatePrefix_def, show t = (P.head m).reverseSteps.steps.length + (t - m) by omega,
      vertex_append_right, vertex_tail, hhead_len, Nat.add_sub_cancel' hmt]
  · have hle : P.steps.length ≤ t := by omega
    have hle' : (P.rotatePrefix m).steps.length ≤ t := by
      rw [P.rotatePrefix_of_length_le (by omega), reverseSteps_steps, List.length_reverse]
      exact hle
    rw [vertex_def, List.take_of_length_le hle', (P.rotatePrefix m).endPoint_eq,
      vertex_def, List.take_of_length_le hle, P.endPoint_eq]

/-! ### Cyclic Shift of Steps -/

/-- Cyclic shift of `P : LatticePath A E` by `r` steps, rotating `P.steps` left by `r`. -/
def cyclicShift (P : LatticePath A E) (r : ℕ) : LatticePath A E :=
  ⟨P.steps.rotate r, (show endPoint A (P.steps.rotate r) = endPoint A P.steps by
    simp [endPoint_def, count_rotate_eq]).trans P.endPoint_eq⟩

/-- Definitional characterization of `LatticePath.cyclicShift`. -/
theorem cyclicShift_def (P : LatticePath A E) (r : ℕ) :
    P.cyclicShift r = ⟨P.steps.rotate r, (P.cyclicShift r).endPoint_eq⟩ := rfl

@[simp, grind =] theorem cyclicShift_steps (P : LatticePath A E) (r : ℕ) :
    (P.cyclicShift r).steps = P.steps.rotate r := rfl

/-- For `r ≤ P.steps.length`, `(P.cyclicShift r).steps = P.steps.drop r ++ P.steps.take r`. -/
theorem cyclicShift_steps_of_le (P : LatticePath A E) {r : ℕ} (hr : r ≤ P.steps.length) :
    (P.cyclicShift r).steps = P.steps.drop r ++ P.steps.take r := List.rotate_eq_drop_append_take hr

@[simp, grind =] theorem cyclicShift_zero (P : LatticePath A E) : P.cyclicShift 0 = P :=
  LatticePath.ext (List.rotate_zero P.steps)

@[simp, grind =] theorem cyclicShift_add (P : LatticePath A E) (r₁ r₂ : ℕ) :
    (P.cyclicShift r₁).cyclicShift r₂ = P.cyclicShift (r₁ + r₂) :=
  LatticePath.ext (List.rotate_rotate P.steps r₁ r₂)

@[simp, grind =] theorem cyclicShift_length (P : LatticePath A E) :
    P.cyclicShift P.steps.length = P := LatticePath.ext (List.rotate_length P.steps)

@[simp, grind =] theorem cyclicShift_mod (P : LatticePath A E) (r : ℕ) :
    P.cyclicShift (r % P.steps.length) = P.cyclicShift r :=
  LatticePath.ext (List.rotate_mod P.steps r)

/-- Bijection on `LatticePath A E` given by cyclically shifting steps by `r`. -/
def cyclicShiftEquiv (A E : ℤ × ℤ) (r : ℕ) : LatticePath A E ≃ LatticePath A E where
  toFun P := P.cyclicShift r
  invFun P := P.cyclicShift (P.steps.length - r % P.steps.length)
  left_inv P := by
    dsimp only; rw [cyclicShift_steps, List.length_rotate]
    rcases Nat.eq_zero_or_pos P.steps.length with h0 | hpos
    · apply LatticePath.ext; simp [List.eq_nil_of_length_eq_zero h0]
    · have := Nat.mod_lt r hpos
      rw [← P.cyclicShift_mod r, cyclicShift_add, show r % P.steps.length +
        (P.steps.length - r % P.steps.length) = P.steps.length by omega, cyclicShift_length]
  right_inv P := by
    dsimp only; rcases Nat.eq_zero_or_pos P.steps.length with h0 | hpos
    · apply LatticePath.ext; simp [List.eq_nil_of_length_eq_zero h0]
    · have := Nat.mod_lt r hpos
      rw [← cyclicShift_mod _ r, cyclicShift_steps, List.length_rotate, cyclicShift_add,
        show P.steps.length - r % P.steps.length + r % P.steps.length = P.steps.length by omega,
        cyclicShift_length]

@[simp, grind =] theorem cyclicShiftEquiv_apply (A E : ℤ × ℤ) (r : ℕ) (P : LatticePath A E) :
    cyclicShiftEquiv A E r P = P.cyclicShift r := rfl

/-- First-branch vertex formula `(P.cyclicShift r).vertex t = A + P.vertex (r + t) - P.vertex r`
when `r + t ≤ P.steps.length`. -/
theorem vertex_cyclicShift_of_add_le (P : LatticePath A E) {r t : ℕ}
    (hrt : r + t ≤ P.steps.length) :
    (P.cyclicShift r).vertex t = A + P.vertex (r + t) - P.vertex r := by
  have hadd : P.steps.take (r + t) = P.steps.take r ++ (P.steps.drop r).take t := List.take_add
  rw [vertex_def, P.cyclicShift_steps_of_le (by omega),
    List.take_append_of_le_length (by simp; omega)]
  have hcf := congrArg (List.count false) hadd; have hct := congrArg (List.count true) hadd
  rw [List.count_append] at hcf hct; rw [vertex_def, vertex_def]
  ext <;> simp only [endPoint_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> omega

/-- Origin-based first-branch vertex formula for `P.cyclicShift r` (`r + t ≤ P.steps.length`). -/
theorem vertex_cyclicShift_origin_of_add_le (P : LatticePath (0, 0) E) {r t : ℕ}
    (hrt : r + t ≤ P.steps.length) :
    (P.cyclicShift r).vertex t = P.vertex (r + t) - P.vertex r := by
  rw [P.vertex_cyclicShift_of_add_le hrt]; ext <;> simp

/-- Second-branch vertex formula `(P.cyclicShift r).vertex t =
E - P.vertex r + P.vertex (r + t - P.steps.length)` when `r, t ≤ |P| ≤ r + t`. -/
theorem vertex_cyclicShift_of_sub_le (P : LatticePath A E) {r t : ℕ}
    (hr : r ≤ P.steps.length) (ht : t ≤ P.steps.length) (hle : P.steps.length ≤ r + t) :
    (P.cyclicShift r).vertex t = E - P.vertex r + P.vertex (r + t - P.steps.length) := by
  set u := r + t - P.steps.length
  have htake : ((P.steps.drop r ++ P.steps.take r).take t) =
      P.steps.drop r ++ P.steps.take u := by
    rw [List.take_append, List.take_of_length_le (by simp; omega), List.length_drop,
      show t - (P.steps.length - r) = u by omega, List.take_take, Nat.min_eq_left (by omega)]
  have hcf := count_take_add_count_drop false P.steps r
  have hct := count_take_add_count_drop true P.steps r
  have h1 := P.count_false; have h2 := P.count_true
  rw [vertex_def, P.cyclicShift_steps_of_le hr, htake, vertex_def, vertex_def]
  ext <;> simp only [endPoint_def, List.count_append, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub] <;> omega

/-! ### Full and Prefix Diagonal Reflections -/

/-- Full diagonal reflection `(x, y) ↦ (y, x)` on East–North lattice paths. -/
def reflectDiag (P : LatticePath A E) : LatticePath (A.2, A.1) (E.2, E.1) :=
  ⟨P.steps.map (!·), by
    have h1 := P.count_false; have h2 := P.count_true
    ext <;> simp only [endPoint_def, count_map_not, Bool.not_false, Bool.not_true] <;> omega⟩

/-- Definitional characterization of `LatticePath.reflectDiag`. -/
theorem reflectDiag_def (P : LatticePath A E) :
    P.reflectDiag = ⟨P.steps.map (!·), P.reflectDiag.endPoint_eq⟩ := rfl

@[simp, grind =] theorem reflectDiag_steps (P : LatticePath A E) :
    P.reflectDiag.steps = P.steps.map (!·) := rfl

@[simp, grind =] theorem reflectDiag_reflectDiag (P : LatticePath A E) :
    P.reflectDiag.reflectDiag = P := LatticePath.ext (map_not_map_not P.steps)

/-- Bundled equivalence `LatticePath A E ≃ LatticePath (A.2, A.1) (E.2, E.1)` via `reflectDiag`. -/
def reflectDiagEquiv (A E : ℤ × ℤ) : LatticePath A E ≃ LatticePath (A.2, A.1) (E.2, E.1) :=
  ⟨reflectDiag, reflectDiag, reflectDiag_reflectDiag, reflectDiag_reflectDiag⟩

@[simp, grind =] theorem reflectDiagEquiv_apply (A E : ℤ × ℤ) (P : LatticePath A E) :
    reflectDiagEquiv A E P = P.reflectDiag := rfl

@[simp, grind =] theorem reflectDiagEquiv_symm_apply (A E : ℤ × ℤ)
    (P : LatticePath (A.2, A.1) (E.2, E.1)) :
    (reflectDiagEquiv A E).symm P = P.reflectDiag := rfl

@[simp, grind =] theorem vertex_reflectDiag (P : LatticePath A E) (t : ℕ) :
    P.reflectDiag.vertex t = ((P.vertex t).2, (P.vertex t).1) := by
  rw [vertex_def, reflectDiag_steps, ← List.map_take, vertex_def]
  ext <;> simp only [endPoint_def] <;> rw [count_map_not] <;> rfl

private theorem map_not_prefix_invol (s : List Bool) (m : ℕ) :
    (((s.take m).map (!·) ++ s.drop m).take m).map (!·) ++
      ((s.take m).map (!·) ++ s.drop m).drop m = s := by
  induction s generalizing m with
  | nil => simp
  | cons b u ih => cases m <;> simp [-List.map_take, ih]

private theorem take_map_not_prefix_of_le (s : List Bool) {m t : ℕ} (ht : t ≤ m) :
    (((s.take m).map (!·) ++ s.drop m).take t) = (s.take t).map (!·) := by
  induction s generalizing m t with
  | nil => simp
  | cons b u ih =>
    cases t <;> cases m <;>
      [rfl; rfl; omega; simp [-List.map_take, ih (Nat.le_of_succ_le_succ ht)]]

private theorem take_map_not_prefix_of_ge (s : List Bool) {m t : ℕ} (hmt : m ≤ t) :
    (((s.take m).map (!·) ++ s.drop m).take t) =
      (s.take m).map (!·) ++ (s.drop m).take (t - m) := by
  induction s generalizing m t with
  | nil => simp
  | cons b u ih =>
    cases m <;> cases t <;>
      [rfl; simp; omega; simp [-List.map_take, ih (Nat.le_of_succ_le_succ hmt)]]

/-- Prefix diagonal reflection (André reflection) up to step `m` when `(P.vertex m).1 =
(P.vertex m).2`. -/
def reflectDiagPrefix (P : LatticePath (0, 0) E) (m : ℕ)
    (hm : (P.vertex m).1 = (P.vertex m).2) : LatticePath (0, 0) E :=
  ⟨(P.steps.take m).map (!·) ++ P.steps.drop m, by
    have hcf := count_take_add_count_drop false P.steps m
    have hct := count_take_add_count_drop true P.steps m
    have hdiag : (P.steps.take m).count false = (P.steps.take m).count true := by
      rw [vertex_def, endPoint_def] at hm; dsimp only at hm; omega
    have h1 := P.count_false; have h2 := P.count_true
    ext <;> simp only [endPoint_def, List.count_append, count_map_not,
      Bool.not_false, Bool.not_true] <;> omega⟩

/-- Definitional characterization of `LatticePath.reflectDiagPrefix`. -/
theorem reflectDiagPrefix_def (P : LatticePath (0, 0) E) (m : ℕ)
    (hm : (P.vertex m).1 = (P.vertex m).2) :
    P.reflectDiagPrefix m hm =
      ⟨(P.steps.take m).map (!·) ++ P.steps.drop m, (P.reflectDiagPrefix m hm).endPoint_eq⟩ := rfl

@[simp, grind =] theorem reflectDiagPrefix_steps (P : LatticePath (0, 0) E) (m : ℕ)
    (hm : (P.vertex m).1 = (P.vertex m).2) :
    (P.reflectDiagPrefix m hm).steps = (P.steps.take m).map (!·) ++ P.steps.drop m := rfl

/-- Prefix vertex formula `(P.reflectDiagPrefix m hm).vertex t = ((P.vertex t).2, (P.vertex t).1)`
for `t ≤ m`. -/
theorem vertex_reflectDiagPrefix_of_le (P : LatticePath (0, 0) E) {m t : ℕ}
    (hm : (P.vertex m).1 = (P.vertex m).2) (ht : t ≤ m) :
    (P.reflectDiagPrefix m hm).vertex t = ((P.vertex t).2, (P.vertex t).1) := by
  rw [vertex_def, reflectDiagPrefix_steps, take_map_not_prefix_of_le P.steps ht, vertex_def]
  ext <;> simp only [endPoint_def] <;> rw [count_map_not] <;> rfl

/-- Suffix vertex formula `(P.reflectDiagPrefix m hm).vertex t = P.vertex t` for `m ≤ t`. -/
theorem vertex_reflectDiagPrefix_of_ge (P : LatticePath (0, 0) E) {m t : ℕ}
    (hm : (P.vertex m).1 = (P.vertex m).2) (hmt : m ≤ t) :
    (P.reflectDiagPrefix m hm).vertex t = P.vertex t := by
  have htake2 : P.steps.take t = P.steps.take m ++ (P.steps.drop m).take (t - m) := by
    simpa [Nat.add_sub_cancel' hmt] using (List.take_add (l := P.steps) (i := m) (j := t - m))
  have hdiag : (P.steps.take m).count false = (P.steps.take m).count true := by
    rw [vertex_def, endPoint_def] at hm; dsimp only at hm; omega
  rw [vertex_def, reflectDiagPrefix_steps, take_map_not_prefix_of_ge P.steps hmt,
    vertex_def, htake2]
  ext <;> simp only [endPoint_def, List.count_append, count_map_not,
    Bool.not_false, Bool.not_true] <;> omega

/-- `P.reflectDiagPrefix m hm` preserves the diagonal hit condition at step `m`. -/
theorem reflectDiagPrefix_diag (P : LatticePath (0, 0) E) (m : ℕ)
    (hm : (P.vertex m).1 = (P.vertex m).2) :
    ((P.reflectDiagPrefix m hm).vertex m).1 = ((P.reflectDiagPrefix m hm).vertex m).2 := by
  rw [P.vertex_reflectDiagPrefix_of_ge hm le_rfl]; exact hm

@[simp, grind =] theorem reflectDiagPrefix_reflectDiagPrefix (P : LatticePath (0, 0) E) (m : ℕ)
    (hm : (P.vertex m).1 = (P.vertex m).2) :
    (P.reflectDiagPrefix m hm).reflectDiagPrefix m (P.reflectDiagPrefix_diag m hm) = P :=
  LatticePath.ext (map_not_prefix_invol P.steps m)

/-- Self-inverse bijection on `{P : LatticePath (0, 0) E // (P.vertex m).1 = (P.vertex m).2}`. -/
def reflectDiagPrefixEquiv (E : ℤ × ℤ) (m : ℕ) :
    {P : LatticePath (0, 0) E // (P.vertex m).1 = (P.vertex m).2} ≃
      {P : LatticePath (0, 0) E // (P.vertex m).1 = (P.vertex m).2} :=
  ⟨fun P ↦ ⟨P.val.reflectDiagPrefix m P.property, P.val.reflectDiagPrefix_diag m P.property⟩,
   fun P ↦ ⟨P.val.reflectDiagPrefix m P.property, P.val.reflectDiagPrefix_diag m P.property⟩,
   fun P ↦ Subtype.ext (P.val.reflectDiagPrefix_reflectDiagPrefix m P.property),
   fun P ↦ Subtype.ext (P.val.reflectDiagPrefix_reflectDiagPrefix m P.property)⟩

@[simp, grind =] theorem coe_reflectDiagPrefixEquiv_apply (E : ℤ × ℤ) (m : ℕ)
    (P : {P : LatticePath (0, 0) E // (P.vertex m).1 = (P.vertex m).2}) :
    (reflectDiagPrefixEquiv E m P).val = P.val.reflectDiagPrefix m P.property := rfl

@[simp] theorem reflectDiagPrefixEquiv_symm (E : ℤ × ℤ) (m : ℕ) :
    (reflectDiagPrefixEquiv E m).symm = reflectDiagPrefixEquiv E m := rfl

end Symmetries
end PaperLib.CylindricPartition.LatticePath

namespace Combinatorics

/-! ### Raney's Cycle Lemma for Upward-Skip-Free Integer Sequences -/

section RaneyCycleLemma

/-- A list `w : List ℤ` has strictly positive nonempty prefix sums if `(w.take p).sum > 0` for all
`1 ≤ p ≤ w.length`. -/
def HasPosPrefixSums (w : List ℤ) : Prop :=
  ∀ p : ℕ, 1 ≤ p → p ≤ w.length → 0 < (w.take p).sum

/-- Definitional characterization of `Combinatorics.HasPosPrefixSums`. -/
theorem hasPosPrefixSums_def (w : List ℤ) :
    HasPosPrefixSums w ↔ ∀ p : ℕ, 1 ≤ p → p ≤ w.length → 0 < (w.take p).sum := Iff.rfl

/-- Computable `Decidable` instance for `HasPosPrefixSums w` via `Finset.Icc 1 w.length`. -/
instance instDecidableHasPosPrefixSums (w : List ℤ) : Decidable (HasPosPrefixSums w) :=
  decidable_of_iff (∀ p ∈ Finset.Icc 1 w.length, 0 < (w.take p).sum)
    ⟨fun h p hp1 hp2 ↦ h p (Finset.mem_Icc.mpr ⟨hp1, hp2⟩),
     fun h p hp ↦ h p (Finset.mem_Icc.mp hp).1 (Finset.mem_Icc.mp hp).2⟩

@[simp] theorem hasPosPrefixSums_nil : HasPosPrefixSums [] := by intro _ _ hp2; simp at hp2; omega

/-- Periodic cumulative prefix sum sequence `S : ℕ → ℤ` of a nonempty integer list `s`. -/
def periodicPrefixSum (s : List ℤ) (hM : 0 < s.length) : ℕ → ℤ
  | 0 => 0
  | n + 1 => periodicPrefixSum s hM n + s[n % s.length]'(Nat.mod_lt n hM)

@[simp, grind =] theorem periodicPrefixSum_zero (s : List ℤ) (hM : 0 < s.length) :
    periodicPrefixSum s hM 0 = 0 := rfl

/-- Step recurrence for `Combinatorics.periodicPrefixSum`. -/
theorem periodicPrefixSum_succ (s : List ℤ) (hM : 0 < s.length) (n : ℕ) :
    periodicPrefixSum s hM (n + 1) =
      periodicPrefixSum s hM n + s[n % s.length]'(Nat.mod_lt n hM) := rfl

private theorem periodicPrefixSum_step_le_one {s : List ℤ} (hM : 0 < s.length)
    (hstep : ∀ x ∈ s, x ≤ 1) (n : ℕ) :
    periodicPrefixSum s hM (n + 1) - periodicPrefixSum s hM n ≤ 1 := by
  rw [periodicPrefixSum_succ]; have := hstep _ (List.getElem_mem (Nat.mod_lt n hM)); omega

private theorem periodicPrefixSum_eq_take_sum {s : List ℤ} (hM : 0 < s.length) :
    ∀ {k : ℕ}, k ≤ s.length → periodicPrefixSum s hM k = (s.take k).sum
  | 0, _ => rfl
  | k + 1, hk => by
    have hlt : k < s.length := hk
    rw [periodicPrefixSum_succ, periodicPrefixSum_eq_take_sum hM hlt.le,
      List.take_succ_eq_append_getElem hlt, List.sum_append, List.sum_singleton]
    simp [Nat.mod_eq_of_lt hlt]

private theorem periodicPrefixSum_add_length {s : List ℤ} (hM : 0 < s.length) (n : ℕ) :
    periodicPrefixSum s hM (n + s.length) = periodicPrefixSum s hM n + s.sum := by
  induction n with
  | zero => rw [Nat.zero_add, periodicPrefixSum_zero, zero_add,
      periodicPrefixSum_eq_take_sum hM le_rfl, List.take_length]
  | succ n ih =>
    rw [Nat.succ_add, periodicPrefixSum_succ, periodicPrefixSum_succ, ih]
    simp only [Nat.add_mod_right]; omega

private theorem periodicPrefixSum_add_length_mul {s : List ℤ} (hM : 0 < s.length) (u q : ℕ) :
    periodicPrefixSum s hM (u + s.length * q) = periodicPrefixSum s hM u + (q : ℤ) * s.sum := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, periodicPrefixSum_add_length, ih]; push_cast; ring

private theorem periodicPrefixSum_mod_add {s : List ℤ} (hM : 0 < s.length) (t p : ℕ) :
    periodicPrefixSum s hM (t + p) =
      periodicPrefixSum s hM (t % s.length + p) + ((t / s.length : ℕ) : ℤ) * s.sum := by
  have hdiv := Nat.mod_add_div t s.length
  rw [show t + p = (t % s.length + p) + s.length * (t / s.length) by omega,
    periodicPrefixSum_add_length_mul]

private theorem neg_sum_natAbs_le_take_sum (s : List ℤ) (k : ℕ) :
    -((s.map Int.natAbs).sum : ℤ) ≤ (s.take k).sum := by
  induction s generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => exact neg_nonpos.mpr (Nat.cast_nonneg _)
    | succ k =>
      simp only [List.take_succ_cons, List.sum_cons, List.map_cons, Nat.cast_add]
      have := ih k; omega

private theorem periodicPrefixSum_gt_of_ge_bound {s : List ℤ} (hM : 0 < s.length)
    {r : ℕ} (hr : 0 < r) (hsum : s.sum = (r : ℤ)) (ℓ n : ℕ)
    (hn : (ℓ + (s.map Int.natAbs).sum + 1) * s.length ≤ n) :
    (ℓ : ℤ) < periodicPrefixSum s hM n := by
  set K := (s.map Int.natAbs).sum; set q := n / s.length
  have hdiv : ℓ + K + 1 ≤ q := (Nat.le_div_iff_mul_le hM).mpr hn
  have hlo := neg_sum_natAbs_le_take_sum s (n % s.length)
  rw [← Nat.add_zero n, periodicPrefixSum_mod_add hM n 0, Nat.add_zero, hsum,
    periodicPrefixSum_eq_take_sum hM (Nat.mod_lt n hM).le]
  have hqZ : (ℓ : ℤ) + (K : ℤ) + 1 ≤ (q : ℤ) := by exact_mod_cast hdiv
  have hqr : (q : ℤ) ≤ (q : ℤ) * (r : ℤ) := le_mul_of_one_le_right (Nat.cast_nonneg q) (by omega)
  dsimp only [q] at hqZ hqr; omega

/-- Last passage time `τ(ℓ) = max {n ∈ ℕ | periodicPrefixSum s hM n ≤ ℓ}` for level `ℓ : ℕ`. -/
def raneyLastPassage {s : List ℤ} (hM : 0 < s.length) (ℓ : ℕ) : ℕ :=
  let N := (ℓ + (s.map Int.natAbs).sum + 1) * s.length
  ((Finset.range N).filter (fun n ↦ periodicPrefixSum s hM n ≤ (ℓ : ℤ))).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mul_pos (Nat.succ_pos _) hM), by simp⟩⟩

/-- Definitional characterization of `Combinatorics.raneyLastPassage`. -/
theorem raneyLastPassage_def {s : List ℤ} (hM : 0 < s.length) (ℓ : ℕ) :
    raneyLastPassage hM ℓ =
      ((Finset.range ((ℓ + (s.map Int.natAbs).sum + 1) * s.length)).filter
        (fun n ↦ periodicPrefixSum s hM n ≤ (ℓ : ℤ))).max'
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mul_pos (Nat.succ_pos _) hM),
          by simp⟩⟩ := rfl

private theorem raneyLastPassage_le_val {s : List ℤ} (hM : 0 < s.length) (ℓ : ℕ) :
    periodicPrefixSum s hM (raneyLastPassage hM ℓ) ≤ (ℓ : ℤ) := by
  let S := (Finset.range ((ℓ + (s.map Int.natAbs).sum + 1) * s.length)).filter
    (fun n ↦ periodicPrefixSum s hM n ≤ (ℓ : ℤ))
  exact (Finset.mem_filter.mp (Finset.max'_mem S _)).2

private theorem lt_periodicPrefixSum_of_raneyLastPassage_lt {s : List ℤ} (hM : 0 < s.length)
    {r : ℕ} (hr : 0 < r) (hsum : s.sum = (r : ℤ)) (ℓ : ℕ) {n : ℕ}
    (hn : raneyLastPassage hM ℓ < n) : (ℓ : ℤ) < periodicPrefixSum s hM n := by
  by_contra! hle; by_cases hN : n < (ℓ + (s.map Int.natAbs).sum + 1) * s.length
  · exact absurd (Finset.le_max' _ n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN, hle⟩))
      (not_le.mpr hn)
  · exact absurd (periodicPrefixSum_gt_of_ge_bound hM hr hsum ℓ n (not_lt.mp hN)) (not_lt.mpr hle)

private theorem periodicPrefixSum_raneyLastPassage {s : List ℤ} (hM : 0 < s.length)
    (hstep : ∀ x ∈ s, x ≤ 1) {r : ℕ} (hr : 0 < r) (hsum : s.sum = (r : ℤ)) (ℓ : ℕ) :
    periodicPrefixSum s hM (raneyLastPassage hM ℓ) = (ℓ : ℤ) := by
  have := raneyLastPassage_le_val hM ℓ
  have := lt_periodicPrefixSum_of_raneyLastPassage_lt hM hr hsum ℓ
    (Nat.lt_add_one (raneyLastPassage hM ℓ))
  have := periodicPrefixSum_step_le_one hM hstep (raneyLastPassage hM ℓ); omega

private theorem eq_raneyLastPassage_of_spec {s : List ℤ} (hM : 0 < s.length)
    (hstep : ∀ x ∈ s, x ≤ 1) {r : ℕ} (hr : 0 < r) (hsum : s.sum = (r : ℤ)) {ℓ t : ℕ}
    (ht_eq : periodicPrefixSum s hM t = (ℓ : ℤ))
    (ht_gt : ∀ n : ℕ, t < n → (ℓ : ℤ) < periodicPrefixSum s hM n) :
    t = raneyLastPassage hM ℓ := by
  rcases lt_trichotomy t (raneyLastPassage hM ℓ) with hlt | rfl | hgt
  · have := ht_gt _ hlt; rw [periodicPrefixSum_raneyLastPassage hM hstep hr hsum ℓ] at this; omega
  · rfl
  · have := lt_periodicPrefixSum_of_raneyLastPassage_lt hM hr hsum ℓ hgt; rw [ht_eq] at this; omega

private theorem raneyLastPassage_add_mul {s : List ℤ} (hM : 0 < s.length)
    (hstep : ∀ x ∈ s, x ≤ 1) {r : ℕ} (hr : 0 < r) (hsum : s.sum = (r : ℤ)) (ℓ c : ℕ) :
    raneyLastPassage hM (ℓ + r * c) = raneyLastPassage hM ℓ + s.length * c := by
  symm; refine eq_raneyLastPassage_of_spec hM hstep hr hsum ?_ fun n hn ↦ ?_
  · rw [periodicPrefixSum_add_length_mul, periodicPrefixSum_raneyLastPassage hM hstep hr hsum ℓ,
      hsum]; push_cast; ring
  · rw [show n = (n - s.length * c) + s.length * c by omega, periodicPrefixSum_add_length_mul, hsum]
    have := lt_periodicPrefixSum_of_raneyLastPassage_lt hM hr hsum ℓ
      (show raneyLastPassage hM ℓ < n - s.length * c by omega)
    push_cast; linarith

private theorem rotate_take_sum_eq_periodicPrefixSum_sub {s : List ℤ} (hM : 0 < s.length)
    (j : ℕ) : ∀ {p : ℕ}, p ≤ s.length →
    ((s.rotate j).take p).sum = periodicPrefixSum s hM (j + p) - periodicPrefixSum s hM j
  | 0, _ => by simp
  | p + 1, hp => by
    have hlt_rot : p < (s.rotate j).length := by rw [List.length_rotate]; exact hp
    rw [List.take_succ_eq_append_getElem hlt_rot, List.sum_append, List.sum_singleton,
      rotate_take_sum_eq_periodicPrefixSum_sub hM j (Nat.le_of_succ_le hp), List.getElem_rotate,
      ← Nat.add_assoc, periodicPrefixSum_succ, Nat.add_comm p j]; omega

private theorem hasPosPrefixSums_rotate_iff {s : List ℤ} (hM : 0 < s.length)
    {r : ℕ} (hr : 0 < r) (hsum : s.sum = (r : ℤ)) (j : ℕ) :
    HasPosPrefixSums (s.rotate j) ↔
      ∀ p : ℕ, 1 ≤ p → periodicPrefixSum s hM j < periodicPrefixSum s hM (j + p) := by
  rw [hasPosPrefixSums_def, List.length_rotate]
  refine ⟨fun h p hp ↦ ?_, fun h p hp1 hp2 ↦ ?_⟩
  · rw [Nat.add_comm j p, periodicPrefixSum_mod_add hM p j, Nat.add_comm (p % s.length) j, hsum]
    by_cases hmod : p % s.length = 0
    · have hdiv_pos : 1 ≤ p / s.length := by
        have hq := Nat.mod_add_div p s.length
        rcases Nat.eq_zero_or_pos (p / s.length) with h0 | hpos
        · rw [hmod, h0, Nat.mul_zero, Nat.add_zero] at hq; omega
        · exact hpos
      have hqZ : (1 : ℤ) ≤ ((p / s.length : ℕ) : ℤ) := by exact_mod_cast hdiv_pos
      have hrZ : (1 : ℤ) ≤ (r : ℤ) := by omega
      rw [hmod, Nat.add_zero]; nlinarith
    · have h2 : p % s.length ≤ s.length := (Nat.mod_lt p hM).le
      have hbase := h (p % s.length) (Nat.pos_of_ne_zero hmod) h2
      rw [rotate_take_sum_eq_periodicPrefixSum_sub hM j h2] at hbase
      have : (0 : ℤ) ≤ ((p / s.length : ℕ) : ℤ) * (r : ℤ) := by positivity
      linarith
  · rw [rotate_take_sum_eq_periodicPrefixSum_sub hM j hp2]; have := h p hp1; omega

/-- **Raney's Cycle Lemma (bijection form)**: for any upward-skip-free `s : List ℤ` with
`s.sum = r > 0`, `ℓ ↦ raneyLastPassage hM ℓ % s.length` is a bijection from `Fin r` onto
`{j : Fin s.length // HasPosPrefixSums (s.rotate j.val)}`. -/
def raneyCycleEquiv {s : List ℤ} {r : ℕ}
    (hstep : ∀ x ∈ s, x ≤ 1) (hr : 0 < r) (hsum : s.sum = (r : ℤ)) :
    Fin r ≃ {j : Fin s.length // HasPosPrefixSums (s.rotate j.val)} :=
  have hM : 0 < s.length := List.length_pos_of_ne_nil fun hs ↦ by subst hs; simp at hsum; omega
  have hrZ : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
  { toFun := fun ℓ ↦
      let t := raneyLastPassage hM ℓ.val
      ⟨⟨t % s.length, Nat.mod_lt t hM⟩, by
        refine (hasPosPrefixSums_rotate_iff hM hr hsum (t % s.length)).mpr fun p hp ↦ ?_
        have hval := periodicPrefixSum_raneyLastPassage hM hstep hr hsum ℓ.val
        have hgt := lt_periodicPrefixSum_of_raneyLastPassage_lt hM hr hsum ℓ.val
          (show t < t + p by omega)
        have h1 := periodicPrefixSum_mod_add hM t 0; have h2 := periodicPrefixSum_mod_add hM t p
        rw [Nat.add_zero, Nat.add_zero] at h1; change periodicPrefixSum s hM t = _ at hval
        linarith⟩
    invFun := fun j ↦
      ⟨((periodicPrefixSum s hM j.val.val) % (r : ℤ)).toNat, by
        have := Int.emod_nonneg (periodicPrefixSum s hM j.val.val) hrZ.ne'
        have := Int.emod_lt_of_pos (periodicPrefixSum s hM j.val.val) hrZ; omega⟩
    left_inv := fun ℓ ↦ by
      apply Fin.ext; dsimp only; set t := raneyLastPassage hM ℓ.val
      have hval := periodicPrefixSum_raneyLastPassage hM hstep hr hsum ℓ.val
      change periodicPrefixSum s hM t = (ℓ.val : ℤ) at hval
      have h0 := periodicPrefixSum_mod_add hM t 0
      rw [Nat.add_zero, Nat.add_zero, hsum] at h0; rw [h0] at hval
      have h1 := congrArg (· % (r : ℤ)) hval
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Nat.cast_nonneg _)
        (by exact_mod_cast ℓ.isLt)] at h1; rw [h1]; omega
    right_inv := fun ⟨j, hj⟩ ↦ by
      apply Subtype.ext; apply Fin.ext; dsimp only
      have hj_pos := (hasPosPrefixSums_rotate_iff hM hr hsum j.val).mp hj
      set K := (s.map Int.natAbs).sum; set t := j.val + s.length * K
      have hSt_nonneg : 0 ≤ periodicPrefixSum s hM t := by
        rw [periodicPrefixSum_add_length_mul, hsum, periodicPrefixSum_eq_take_sum hM j.isLt.le]
        have := neg_sum_natAbs_le_take_sum s j.val
        have : (K : ℤ) ≤ (K : ℤ) * (r : ℤ) := le_mul_of_one_le_right (Nat.cast_nonneg K) (by omega)
        omega
      set L : ℕ := (periodicPrefixSum s hM t).toNat
      have hL_eq : periodicPrefixSum s hM t = (L : ℤ) := by omega
      have ht_tau : t = raneyLastPassage hM L :=
        eq_raneyLastPassage_of_spec hM hstep hr hsum hL_eq fun n hn ↦ by
          rw [show n = (j.val + (n - t)) + s.length * K by omega,
            periodicPrefixSum_add_length_mul, hsum]
          have := hj_pos (n - t) (by omega)
          rw [periodicPrefixSum_add_length_mul, hsum] at hL_eq; linarith
      set ℓ : ℕ := (periodicPrefixSum s hM j.val % (r : ℤ)).toNat
      have hL_mod : L % r = ℓ := by
        have := Int.emod_nonneg (periodicPrefixSum s hM j.val) hrZ.ne'
        have h1 : ((L : ℤ) % (r : ℤ)) = periodicPrefixSum s hM j.val % (r : ℤ) := by
          rw [← hL_eq, periodicPrefixSum_add_length_mul, hsum, Int.add_mul_emod_self_right]
        have := Int.natCast_emod L r; omega
      have htau_shift : raneyLastPassage hM L =
          raneyLastPassage hM ℓ + s.length * (L / r) := by
        conv_lhs => rw [show L = ℓ + r * (L / r) by rw [← hL_mod]; exact (Nat.mod_add_div L r).symm]
        exact raneyLastPassage_add_mul hM hstep hr hsum ℓ (L / r)
      have hmod_eq := congrArg (· % s.length) (htau_shift.symm.trans ht_tau.symm)
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt] at hmod_eq
      exact hmod_eq }

/-- Forward index formula for `Combinatorics.raneyCycleEquiv`. -/
theorem raneyCycleEquiv_apply_val {s : List ℤ} {r : ℕ}
    (hstep : ∀ x ∈ s, x ≤ 1) (hr : 0 < r) (hsum : s.sum = (r : ℤ))
    (hM : 0 < s.length) (ℓ : Fin r) :
    (raneyCycleEquiv hstep hr hsum ℓ).val.val = raneyLastPassage hM ℓ.val % s.length := by
  simp [raneyCycleEquiv]

/-- **Raney's Cycle Lemma**: if `s : List ℤ` satisfies `x ≤ 1` for every `x ∈ s` and `s.sum = r`
with `0 < r`, then `#{j : Fin s.length | HasPosPrefixSums (s.rotate j.val)} = r`. -/
theorem card_posPrefixSums_rotate_eq {s : List ℤ} {r : ℕ}
    (hstep : ∀ x ∈ s, x ≤ 1) (hr : 0 < r) (hsum : s.sum = (r : ℤ)) :
    #{j : Fin s.length | HasPosPrefixSums (s.rotate j.val)} = r := by
  rw [← Fintype.card_coe]; simpa using (Fintype.card_congr (raneyCycleEquiv hstep hr hsum)).symm

/-- Integer-sum form of **Raney's Cycle Lemma** for upward-skip-free `s : List ℤ` (`0 < s.sum`). -/
theorem card_posPrefixSums_rotate_eq_sum {s : List ℤ}
    (hstep : ∀ x ∈ s, x ≤ 1) (hsum : 0 < s.sum) :
    (#{j : Fin s.length | HasPosPrefixSums (s.rotate j.val)} : ℤ) = s.sum := by
  set r : ℕ := s.sum.toNat
  rw [card_posPrefixSums_rotate_eq hstep (by omega : 0 < r) (by omega : s.sum = (r : ℤ))]; omega

end RaneyCycleLemma

/-! ### Generalized Ballot and Fuss–Catalan Lattice Path Enumeration -/

section BallotFussCatalan

private theorem vertex_eq_end_of_gt {A E : ℤ × ℤ} (P : PaperLib.CylindricPartition.LatticePath A E)
    {t : ℕ} (ht : ¬ t ≤ P.steps.length) : P.vertex t = P.vertex P.steps.length := by
  rw [P.vertex_def, List.take_of_length_le (by omega), P.endPoint_eq, P.vertex_length]

/-- Predicate that `P` stays weakly below `x = k * y` (`k * y_t ≤ x_t` at every vertex). -/
def IsSublinePath (k : ℕ) {A E : ℤ × ℤ} (P : PaperLib.CylindricPartition.LatticePath A E) : Prop :=
  ∀ t : ℕ, (k : ℤ) * (P.vertex t).2 ≤ (P.vertex t).1

/-- Definitional characterization of `Combinatorics.IsSublinePath`. -/
theorem isSublinePath_def (k : ℕ) {A E : ℤ × ℤ} (P : PaperLib.CylindricPartition.LatticePath A E) :
    IsSublinePath k P ↔ ∀ t : ℕ, (k : ℤ) * (P.vertex t).2 ≤ (P.vertex t).1 := Iff.rfl

/-- Bounded-time characterization of `IsSublinePath k P` over `0 ≤ t ≤ P.steps.length`. -/
theorem isSublinePath_iff_le_length (k : ℕ) {A E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath A E) :
    IsSublinePath k P ↔ ∀ t ≤ P.steps.length, (k : ℤ) * (P.vertex t).2 ≤ (P.vertex t).1 :=
  ⟨fun h t _ ↦ h t, fun h t ↦ if ht : t ≤ P.steps.length then h t ht else
    vertex_eq_end_of_gt P ht ▸ h P.steps.length le_rfl⟩

/-- Computable `Decidable` instance on `IsSublinePath k P`. -/
instance instDecidableIsSublinePath (k : ℕ) {A E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath A E) : Decidable (IsSublinePath k P) :=
  decidable_of_iff (∀ t : Fin (P.steps.length + 1),
      (k : ℤ) * (P.vertex t.val).2 ≤ (P.vertex t.val).1)
    ⟨fun h ↦ (isSublinePath_iff_le_length k P).mpr fun t ht ↦ h ⟨t, Nat.lt_succ_of_le ht⟩,
     fun h t ↦ h t.val⟩

/-- Predicate that `P` stays weakly above `x = k * y` (`x_t ≤ k * y_t` at every vertex). -/
def IsSuperlinePath (k : ℕ) {A E : ℤ × ℤ} (P : PaperLib.CylindricPartition.LatticePath A E)
    : Prop :=
  ∀ t : ℕ, (P.vertex t).1 ≤ (k : ℤ) * (P.vertex t).2

/-- Definitional characterization of `Combinatorics.IsSuperlinePath`. -/
theorem isSuperlinePath_def (k : ℕ) {A E : ℤ × ℤ} (P : PaperLib.CylindricPartition.LatticePath A E)
    :
    IsSuperlinePath k P ↔ ∀ t : ℕ, (P.vertex t).1 ≤ (k : ℤ) * (P.vertex t).2 := Iff.rfl

/-- Bounded-time characterization of `IsSuperlinePath k P` over `0 ≤ t ≤ P.steps.length`. -/
theorem isSuperlinePath_iff_le_length (k : ℕ) {A E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath A E) :
    IsSuperlinePath k P ↔ ∀ t ≤ P.steps.length, (P.vertex t).1 ≤ (k : ℤ) * (P.vertex t).2 :=
  ⟨fun h t _ ↦ h t, fun h t ↦ if ht : t ≤ P.steps.length then h t ht else
    vertex_eq_end_of_gt P ht ▸ h P.steps.length le_rfl⟩

/-- Computable `Decidable` instance on `IsSuperlinePath k P`. -/
instance instDecidableIsSuperlinePath (k : ℕ) {A E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath A E) : Decidable (IsSuperlinePath k P) :=
  decidable_of_iff (∀ t : Fin (P.steps.length + 1),
      (P.vertex t.val).1 ≤ (k : ℤ) * (P.vertex t.val).2)
    ⟨fun h ↦ (isSuperlinePath_iff_le_length k P).mpr fun t ht ↦ h ⟨t, Nat.lt_succ_of_le ht⟩,
     fun h t ↦ h t.val⟩

/-- East–North paths from `(0, 0)` to `(m, n)` satisfying `k * y_t ≤ x_t` for all `t`. -/
abbrev SublineLatticePath (k m n : ℕ) : Type :=
  {P : PaperLib.CylindricPartition.LatticePath (0, 0) (m, n) // IsSublinePath k P}

/-- East–North paths from `(0, 0)` to `(m, n)` satisfying `x_t ≤ k * y_t` for all `t`. -/
abbrev SuperlineLatticePath (k m n : ℕ) : Type :=
  {P : PaperLib.CylindricPartition.LatticePath (0, 0) (m, n) // IsSuperlinePath k P}

/-- When `m < k * n`, `SublineLatticePath k m n` is empty. -/
theorem isEmpty_sublineLatticePath_of_lt {k m n : ℕ} (h : m < k * n) :
    IsEmpty (SublineLatticePath k m n) :=
  ⟨fun ⟨P, hP⟩ ↦ by
    have hend := hP P.steps.length; rw [P.vertex_length] at hend
    exact absurd hend (by dsimp only; exact_mod_cast not_le.mpr h)⟩

private def ballotWeight (k : ℕ) : Bool → ℤ | false => 1 | true => -(k : ℤ)

private theorem sum_map_ballotWeight (k : ℕ) (l : List Bool) :
    (l.map (ballotWeight k)).sum = (l.count false : ℤ) - (k : ℤ) * (l.count true : ℤ) := by
  induction l with
  | nil => simp
  | cons b t ih =>
    cases b <;> simp only [List.map_cons, List.sum_cons, ballotWeight, ih, List.count_cons_self,
      List.count_cons_of_ne (by decide : false ≠ true),
      List.count_cons_of_ne (by decide : true ≠ false)] <;> push_cast <;> ring

private theorem steps_eq_false_cons_tail {k m n : ℕ}
    (R : PaperLib.CylindricPartition.LatticePath (0, 0) ((m + 1 : ℕ), (n : ℕ)))
    (hR : HasPosPrefixSums (R.steps.map (ballotWeight k))) : R.steps = false :: R.steps.tail := by
  have hlen : R.steps.length = m + n + 1 := by have := R.length_eq; omega
  rcases hs : R.steps with _ | ⟨b, t⟩
  · rw [hs] at hlen; simp at hlen
  · have hp1 := hR 1 (by omega) (by simp [hs]); rw [hs] at hp1
    cases b <;> [rfl; (simp [ballotWeight] at hp1; omega)]

private def posPrefixPathEquivSubline (k m n : ℕ) :
    {R : PaperLib.CylindricPartition.LatticePath (0, 0) ((m + 1 : ℕ), (n : ℕ)) //
        HasPosPrefixSums (R.steps.map (ballotWeight k))} ≃ SublineLatticePath k m n where
  toFun R :=
    have ht := steps_eq_false_cons_tail R.val R.property
    ⟨⟨R.val.steps.tail, by
        have hcf := R.val.count_false; have hct := R.val.count_true; rw [ht] at hcf hct
        simp only [List.count_cons_self,
          List.count_cons_of_ne (by decide : false ≠ true)] at hcf hct
        ext <;> simp only [PaperLib.CylindricPartition.endPoint_def] <;> omega⟩,
      (isSublinePath_iff_le_length k _).mpr fun u hu ↦ by
        have hpos := R.property (u + 1) (by omega)
          (by rw [List.length_map, ht, List.length_cons]; dsimp only at hu; omega)
        rw [ht, List.map_cons, List.take_succ_cons, List.sum_cons, ← List.map_take,
          sum_map_ballotWeight] at hpos
        simp only [PaperLib.CylindricPartition.LatticePath.vertex_def,
          PaperLib.CylindricPartition.endPoint_def,
          zero_add]
        simp only [ballotWeight] at hpos; linarith⟩
  invFun P :=
    ⟨⟨false :: P.val.steps, by
        have hcf := P.val.count_false; have hct := P.val.count_true
        simp only [PaperLib.CylindricPartition.endPoint_def, List.count_cons_self,
          List.count_cons_of_ne (by decide : false ≠ true)]
        ext <;> dsimp only <;> omega⟩,
      fun p hp1 _ ↦ by
        rcases p with _ | u
        · omega
        · have hp_u := P.property u
          rw [List.map_cons, List.take_succ_cons, List.sum_cons, ← List.map_take,
            sum_map_ballotWeight]
          rw [PaperLib.CylindricPartition.LatticePath.vertex_def,
            PaperLib.CylindricPartition.endPoint_def] at hp_u
          simp only [ballotWeight]; dsimp only at hp_u; linarith⟩
  left_inv R := Subtype.ext (PaperLib.CylindricPartition.LatticePath.ext
    (steps_eq_false_cons_tail R.val R.property).symm)
  right_inv _ := Subtype.ext (PaperLib.CylindricPartition.LatticePath.ext rfl)

/-- **Generalized Ballot Theorem (unreduced form)**: for `k * n ≤ m`,
`(m + n + 1) * Fintype.card (SublineLatticePath k m n) = (m + 1 - k * n) * (m + n + 1).choose n`. -/
theorem mul_add_one_card_sublineLatticePath_eq {k m n : ℕ} (hkm : k * n ≤ m) :
    (m + n + 1) * Fintype.card (SublineLatticePath k m n) =
      (m + 1 - k * n) * (m + n + 1).choose n := by
  set M := m + n + 1; set r := m + 1 - k * n; have hr : 0 < r := by omega
  have hfiber (Q : PaperLib.CylindricPartition.LatticePath (0, 0) ((m + 1 : ℕ), (n : ℕ))) :
      #{j : Fin M | HasPosPrefixSums ((Q.cyclicShift j.val).steps.map (ballotWeight k))} = r := by
    have hlenQ : (Q.steps.map (ballotWeight k)).length = M := by
      rw [List.length_map]; have := Q.length_eq; omega
    have hstep : ∀ x ∈ Q.steps.map (ballotWeight k), x ≤ 1 := fun x hx ↦ by
      rw [List.mem_map] at hx; rcases hx with ⟨b, _, rfl⟩; cases b <;> simp [ballotWeight]
    have hsum : (Q.steps.map (ballotWeight k)).sum = (r : ℤ) := by
      rw [sum_map_ballotWeight]
      have hcf := Q.count_false; have hct := Q.count_true; dsimp only at hcf hct
      rw [hcf, hct, Nat.cast_sub (by omega : k * n ≤ m + 1)]; push_cast; ring
    rw [← card_posPrefixSums_rotate_eq hstep hr hsum, ← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun j ↦ ⟨Fin.cast hlenQ.symm j.val, by
          have hj := (Finset.mem_filter.mp j.property).2
          rw [PaperLib.CylindricPartition.LatticePath.cyclicShift_steps, List.map_rotate] at hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
        invFun := fun j ↦ ⟨Fin.cast hlenQ j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [PaperLib.CylindricPartition.LatticePath.cyclicShift_steps, List.map_rotate]
          exact (Finset.mem_filter.mp j.property).2⟩⟩
        left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  have hdouble :
      ∑ Q : PaperLib.CylindricPartition.LatticePath (0, 0) ((m + 1 : ℕ), (n : ℕ)), ∑ j : Fin M,
        (if HasPosPrefixSums ((Q.cyclicShift j.val).steps.map (ballotWeight k)) then 1 else 0) =
      r * (m + n + 1).choose n := by
    rw [Finset.sum_const_nat fun Q _ ↦ (Finset.card_filter _ _).symm.trans (hfiber Q),
      Finset.card_univ, card_latticePath_eq_choose (m + 1) n, Nat.choose_symm_add,
      show m + 1 + n = m + n + 1 by omega, Nat.mul_comm]
  rw [Finset.sum_comm] at hdouble
  have hcol (j : Fin M) :
      ∑ Q : PaperLib.CylindricPartition.LatticePath (0, 0) ((m + 1 : ℕ), (n : ℕ)),
        (if HasPosPrefixSums ((Q.cyclicShift j.val).steps.map (ballotWeight k)) then 1 else 0) =
        Fintype.card (SublineLatticePath k m n) :=
    (Equiv.sum_comp (PaperLib.CylindricPartition.LatticePath.cyclicShiftEquiv
      (0, 0) ((m + 1 : ℕ), (n : ℕ)) j.val)
      (fun R ↦ if HasPosPrefixSums (R.steps.map (ballotWeight k)) then 1 else 0)).trans
      (by rw [← Finset.card_filter, ← Fintype.card_subtype,
            Fintype.card_congr (posPrefixPathEquivSubline k m n)])
  rw [Finset.sum_const_nat fun j _ ↦ hcol j, Finset.card_univ, Fintype.card_fin] at hdouble
  exact hdouble

/-- **Generalized Ballot Theorem**: for `k * n ≤ m`,
`(m + 1) * Fintype.card (SublineLatticePath k m n) = (m + 1 - k * n) * (m + n).choose n`. -/
theorem mul_card_sublineLatticePath_eq {k m n : ℕ} (hkm : k * n ≤ m) :
    (m + 1) * Fintype.card (SublineLatticePath k m n) =
      (m + 1 - k * n) * (m + n).choose n := by
  have hunred := mul_add_one_card_sublineLatticePath_eq hkm
  have habsorb : (m + 1) * (m + n + 1).choose n = (m + n + 1) * (m + n).choose n := by
    have h1 : (m + n + 1).choose n = (m + n + 1).choose (m + 1) := by
      rw [← show (m + 1) + n = m + n + 1 by omega]; exact (Nat.choose_symm_add).symm
    have h2 := Nat.add_one_mul_choose_eq (m + n) m; rw [h1, Nat.choose_symm_add] at *; linarith
  refine Nat.mul_left_cancel (Nat.succ_pos (m + n)) ?_
  calc (m + n + 1) * ((m + 1) * Fintype.card (SublineLatticePath k m n))
      = (m + 1) * ((m + n + 1) * Fintype.card (SublineLatticePath k m n)) := by ring
    _ = (m + 1 - k * n) * ((m + 1) * (m + n + 1).choose n) := by rw [hunred]; ring
    _ = (m + n + 1) * ((m + 1 - k * n) * (m + n).choose n) := by rw [habsorb]; ring

/-- Explicit quotient formula for `Fintype.card (SublineLatticePath k m n)` when `k * n ≤ m`. -/
theorem card_sublineLatticePath_eq {k m n : ℕ} (hkm : k * n ≤ m) :
    Fintype.card (SublineLatticePath k m n) = (m + 1 - k * n) * (m + n).choose n / (m + 1) := by
  rw [← mul_card_sublineLatticePath_eq hkm, Nat.mul_div_right _ (Nat.succ_pos m)]

/-- On `(0, 0) → (k * n, n)`, `reverseSteps` exchanges `IsSublinePath k` and `IsSuperlinePath k`. -/
@[simp, grind =] theorem isSuperlinePath_reverseSteps_iff (k n : ℕ)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) ((k * n : ℕ), (n : ℕ))) :
    IsSuperlinePath k P.reverseSteps ↔ IsSublinePath k P := by
  have hlen : P.steps.length = k * n + n := by have := P.length_eq; omega
  rw [isSuperlinePath_iff_le_length, isSublinePath_iff_le_length,
    PaperLib.CylindricPartition.LatticePath.reverseSteps_steps, List.length_reverse, hlen]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · have hrev := h (k * n + n - t) (by omega)
    rw [P.vertex_reverseSteps_origin (by rw [hlen]; omega), hlen,
      show k * n + n - (k * n + n - t) = t by omega] at hrev
    simp only [Prod.fst_sub, Prod.snd_sub] at hrev; push_cast at hrev; linarith
  · have := h (k * n + n - t) (by omega)
    rw [P.vertex_reverseSteps_origin (by rw [hlen]; exact ht), hlen]
    simp only [Prod.fst_sub, Prod.snd_sub]; push_cast; linarith

/-- Bijection `SublineLatticePath k (k * n) n ≃ SuperlineLatticePath k (k * n) n` via
`reverseSteps`. -/
def sublineEquivSuperline (k n : ℕ) :
    SublineLatticePath k (k * n) n ≃ SuperlineLatticePath k (k * n) n :=
  ⟨fun P ↦ ⟨P.val.reverseSteps, (isSuperlinePath_reverseSteps_iff k n P.val).mpr P.property⟩,
   fun P ↦ ⟨P.val.reverseSteps,
     (isSuperlinePath_reverseSteps_iff k n P.val.reverseSteps).mp (by simpa using P.property)⟩,
   fun P ↦ Subtype.ext P.val.reverseSteps_reverseSteps,
   fun P ↦ Subtype.ext P.val.reverseSteps_reverseSteps⟩

@[simp, grind =] theorem coe_sublineEquivSuperline_apply (k n : ℕ)
    (P : SublineLatticePath k (k * n) n) :
    (sublineEquivSuperline k n P).val = P.val.reverseSteps := rfl

@[simp, grind =] theorem coe_sublineEquivSuperline_symm_apply (k n : ℕ)
    (P : SuperlineLatticePath k (k * n) n) :
    ((sublineEquivSuperline k n).symm P).val = P.val.reverseSteps := rfl

/-- **Fuss–Catalan Sub-line Enumeration**: `|SublineLatticePath k (k * n) n| =
PaperLib.Nat.fussCatalan k n`. -/
theorem card_sublineLatticePath_eq_fussCatalan (k n : ℕ) :
    Fintype.card (SublineLatticePath k (k * n) n) = PaperLib.Nat.fussCatalan k n := by
  have hmul := mul_card_sublineLatticePath_eq (le_rfl : k * n ≤ k * n)
  rw [show k * n + 1 - k * n = 1 by omega, one_mul,
    show k * n + n = (k + 1) * n by ring, ← PaperLib.Nat.mul_fussCatalan_eq_choose k n] at hmul
  exact Nat.mul_left_cancel (Nat.succ_pos (k * n)) hmul

/-- **Fuss–Catalan Super-line (`k`-Dyck) Enumeration**:
`|SuperlineLatticePath k (k * n) n| = PaperLib.Nat.fussCatalan k n`. -/
theorem card_superlineLatticePath_eq_fussCatalan (k n : ℕ) :
    Fintype.card (SuperlineLatticePath k (k * n) n) = PaperLib.Nat.fussCatalan k n := by
  rw [← Fintype.card_congr (sublineEquivSuperline k n), card_sublineLatticePath_eq_fussCatalan]

end BallotFussCatalan

/-! ### Nakamigawa–Tokushige Boundary-Distance Sum Formula -/

section NakamigawaTokushige

/-- `P` stays strictly above `y = α * x` after its initial vertex (`1 ≤ t ≤ P.steps.length`). -/
def IsStrictlyAboveLine (α : ℝ) {A E : ℤ × ℤ} (P : PaperLib.CylindricPartition.LatticePath A E)
    : Prop :=
  ∀ t : ℕ, 1 ≤ t → t ≤ P.steps.length → α * ((P.vertex t).1 : ℝ) < ((P.vertex t).2 : ℝ)

/-- Definitional characterization of `Combinatorics.IsStrictlyAboveLine`. -/
theorem isStrictlyAboveLine_def (α : ℝ) {A E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath A E) :
    IsStrictlyAboveLine α P ↔ ∀ t : ℕ, 1 ≤ t → t ≤ P.steps.length →
      α * ((P.vertex t).1 : ℝ) < ((P.vertex t).2 : ℝ) := Iff.rfl

/-- `Decidable` instance on `IsStrictlyAboveLine α P` from the linear order on `ℝ`. -/
noncomputable instance instDecidableIsStrictlyAboveLine (α : ℝ) {A E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath A E) : Decidable (IsStrictlyAboveLine α P) :=
  decidable_of_iff (∀ t : Fin (P.steps.length + 1),
      1 ≤ t.val → α * ((P.vertex t.val).1 : ℝ) < ((P.vertex t.val).2 : ℝ))
    ⟨fun h t ht1 ht2 ↦ h ⟨t, Nat.lt_succ_of_le ht2⟩ ht1,
     fun h t ht1 ↦ h t.val ht1 (Nat.le_of_lt_succ t.isLt)⟩

/-- For `0 < P.steps.length`, `IsStrictlyAboveLine α P` is equivalent to `α * x_t < y_t` for all
`t ≥ 1`. -/
theorem isStrictlyAboveLine_iff_forall_ge_one (α : ℝ) {A E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath A E) (hP : 0 < P.steps.length) :
    IsStrictlyAboveLine α P ↔
      ∀ t : ℕ, 1 ≤ t → α * ((P.vertex t).1 : ℝ) < ((P.vertex t).2 : ℝ) :=
  ⟨fun h t ht ↦ if hle : t ≤ P.steps.length then h t ht hle else
    vertex_eq_end_of_gt P hle ▸ h P.steps.length hP le_rfl, fun h t ht1 _ ↦ h t ht1⟩

/-- Minimum vertical signed distance `min_{1 ≤ t ≤ |P|} (y_t - α * x_t)` on `(0, 0) → (i, j)`. -/
noncomputable def minVertDist {i j : ℕ} (α : ℝ)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (i, j)) (hij : 0 < i + j) : ℝ :=
  (Finset.Icc 1 P.steps.length).inf'
    (Finset.nonempty_Icc.mpr (by have := P.length_eq; omega))
    (fun t ↦ ((P.vertex t).2 : ℝ) - α * ((P.vertex t).1 : ℝ))

/-- Definitional characterization of `Combinatorics.minVertDist`. -/
theorem minVertDist_def {i j : ℕ} (α : ℝ)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (i, j)) (hij : 0 < i + j) :
    minVertDist α P hij = (Finset.Icc 1 P.steps.length).inf'
      (Finset.nonempty_Icc.mpr (by have := P.length_eq; omega))
      (fun t ↦ ((P.vertex t).2 : ℝ) - α * ((P.vertex t).1 : ℝ)) := rfl

/-- Minimum horizontal signed distance `min_{1 ≤ t ≤ |P|} (y_t / α - x_t)` on `(0, 0) → (i, j)`. -/
noncomputable def minHorizDist {i j : ℕ} (α : ℝ)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (i, j)) (hij : 0 < i + j) : ℝ :=
  (Finset.Icc 1 P.steps.length).inf'
    (Finset.nonempty_Icc.mpr (by have := P.length_eq; omega))
    (fun t ↦ ((P.vertex t).2 : ℝ) / α - ((P.vertex t).1 : ℝ))

/-- Definitional characterization of `Combinatorics.minHorizDist`. -/
theorem minHorizDist_def {i j : ℕ} (α : ℝ)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (i, j)) (hij : 0 < i + j) :
    minHorizDist α P hij = (Finset.Icc 1 P.steps.length).inf'
      (Finset.nonempty_Icc.mpr (by have := P.length_eq; omega))
      (fun t ↦ ((P.vertex t).2 : ℝ) / α - ((P.vertex t).1 : ℝ)) := rfl

/-- `0 < minVertDist α P hij` iff `P` stays strictly above `y = α * x` after `(0, 0)`. -/
@[simp, grind =] theorem minVertDist_pos_iff_isStrictlyAboveLine {i j : ℕ} (α : ℝ)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (i, j)) (hij : 0 < i + j) :
    0 < minVertDist α P hij ↔ IsStrictlyAboveLine α P := by
  rw [minVertDist_def, Finset.lt_inf'_iff, isStrictlyAboveLine_def]
  exact ⟨fun h t ht1 ht2 ↦ sub_pos.mp (h t (Finset.mem_Icc.mpr ⟨ht1, ht2⟩)),
    fun h t ht ↦ sub_pos.mpr (h t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2)⟩

/-- For `0 < α`, `minHorizDist α P hij = minVertDist α P hij / α`. -/
theorem minHorizDist_eq_minVertDist_div {i j : ℕ} {α : ℝ} (hα : 0 < α)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (i, j)) (hij : 0 < i + j) :
    minHorizDist α P hij = minVertDist α P hij / α := by
  have hstep (t : ℕ) : ((P.vertex t).2 : ℝ) / α - ((P.vertex t).1 : ℝ) =
      (((P.vertex t).2 : ℝ) - α * ((P.vertex t).1 : ℝ)) / α := by
    have hne : α ≠ 0 := hα.ne'; field_simp
  refine le_antisymm ?_ ?_
  · rw [le_div_iff₀ hα, minVertDist_def, Finset.le_inf'_iff]; intro t ht
    have hle := Finset.inf'_le (f := fun u ↦ ((P.vertex u).2 : ℝ) / α - ((P.vertex u).1 : ℝ)) ht
    rwa [hstep t, le_div_iff₀ hα] at hle
  · rw [minHorizDist_def, Finset.le_inf'_iff]; intro t ht; rw [hstep t]
    exact div_le_div_of_nonneg_right (Finset.inf'_le _ ht) hα.le

/-- Summing `minVertDist` over strictly-above paths equals summing `max 0 (minVertDist α P hij)`
over all paths from `(0, 0)` to `(i, j)`. -/
theorem sum_minVertDist_strictlyAbove_eq_sum_max (α : ℝ) {i j : ℕ} (hij : 0 < i + j) :
    ∑ P ∈ Finset.univ.filter (IsStrictlyAboveLine α), minVertDist α P hij =
      ∑ P : PaperLib.CylindricPartition.LatticePath (0, 0) (i, j), max 0 (minVertDist α P hij) := by
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun P _ ↦ ?_
  by_cases hP : IsStrictlyAboveLine α P
  · rw [ite_eq_left hP, max_eq_right ((minVertDist_pos_iff_isStrictlyAboveLine α P hij).mpr hP).le]
  · rw [ite_eq_right hP, max_eq_left (not_lt.mp fun hpos ↦
      hP ((minVertDist_pos_iff_isStrictlyAboveLine α P hij).mp hpos))]

private noncomputable def periodicLineHeight {i j : ℕ} (α : ℝ)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (i, j)) (m : ℕ) : ℝ :=
  ((m / (i + j) : ℕ) : ℝ) * ((j : ℝ) - α * (i : ℝ)) +
    (((P.vertex (m % (i + j))).2 : ℝ) - α * ((P.vertex (m % (i + j))).1 : ℝ))

private theorem periodicLineHeight_of_le {i j : ℕ} (hij : 0 < i + j) (α : ℝ)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (i, j)) {m : ℕ} (hm : m ≤ i + j) :
    periodicLineHeight α P m = ((P.vertex m).2 : ℝ) - α * ((P.vertex m).1 : ℝ) := by
  have hlen : P.steps.length = i + j := by have := P.length_eq; omega
  rcases lt_or_eq_of_le hm with hlt | rfl
  · simp [periodicLineHeight, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
  · have hvend : P.vertex (i + j) = ((i : ℤ), (j : ℤ)) := by rw [← hlen, P.vertex_length]
    simp [periodicLineHeight, Nat.div_self hij, hvend]

private theorem periodicLineHeight_add_period {i j : ℕ} (hij : 0 < i + j) (α : ℝ)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (i, j)) (m : ℕ) :
    periodicLineHeight α P (m + (i + j)) =
      periodicLineHeight α P m + ((j : ℝ) - α * (i : ℝ)) := by
  simp only [periodicLineHeight, Nat.add_div_right m hij, Nat.add_mod_right, Nat.cast_add,
    Nat.cast_one]; ring

private theorem cyclicShift_lineHeight_eq {i j : ℕ} (hij : 0 < i + j) (α : ℝ)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (i, j)) {r t : ℕ}
    (hr : r < i + j) (ht2 : t ≤ i + j) :
    (((P.cyclicShift r).vertex t).2 : ℝ) - α * (((P.cyclicShift r).vertex t).1 : ℝ) =
      periodicLineHeight α P (r + t) - periodicLineHeight α P r := by
  have hlen : P.steps.length = i + j := by have := P.length_eq; omega
  rw [periodicLineHeight_of_le hij α P hr.le]; by_cases hrt : r + t ≤ i + j
  · rw [P.vertex_cyclicShift_origin_of_add_le (by rw [hlen]; exact hrt),
      periodicLineHeight_of_le hij α P hrt]
    simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub]; ring
  · rw [P.vertex_cyclicShift_of_sub_le (by omega) (by omega) (by omega), hlen]
    conv_rhs => rw [show r + t = (r + t - (i + j)) + (i + j) by omega,
      periodicLineHeight_add_period hij α P, periodicLineHeight_of_le hij α P (by omega)]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Int.cast_add, Int.cast_sub,
      Int.cast_natCast]; ring

private theorem sum_max_zero_minVertDist_cyclicShift {i j : ℕ} (hij : 0 < i + j) (α : ℝ)
    (hd : 0 ≤ (j : ℝ) - α * (i : ℝ))
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (i, j)) :
    ∑ r : Fin (i + j), max 0 (minVertDist α (P.cyclicShift r.val) hij) =
      (j : ℝ) - α * (i : ℝ) := by
  set M := i + j; set d : ℝ := (j : ℝ) - α * (i : ℝ); let S := periodicLineHeight α P
  let I (r : ℕ) : ℝ :=
    (Finset.Icc r (r + M)).inf' (Finset.nonempty_Icc.mpr (Nat.le_add_right r M)) S
  let J (r : ℕ) : ℝ := (Finset.Icc (r + 1) (r + M)).inf' (Finset.nonempty_Icc.mpr (by omega)) S
  have hI_succ (r : ℕ) : I (r + 1) = J r := by
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]; intro m hm
      exact Finset.inf'_le _ (by rw [Finset.mem_Icc] at hm ⊢; omega)
    · rw [Finset.le_inf'_iff]; intro m hm; rw [Finset.mem_Icc] at hm
      rcases lt_or_eq_of_le hm.2 with hlt | rfl
      · exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hm.1, by omega⟩)
      · have : J r ≤ S (r + 1) := Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        have hper := periodicLineHeight_add_period hij α P (r + 1)
        change S (r + 1 + M) = S (r + 1) + d at hper; linarith
  have hI_min (r : ℕ) : I r = min (S r) (I (r + 1)) := by
    rw [hI_succ]; refine le_antisymm ?_ ?_
    · refine le_min (Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right r M⟩)) ?_
      rw [Finset.le_inf'_iff]; intro m hm
      exact Finset.inf'_le _ (by rw [Finset.mem_Icc] at hm ⊢; omega)
    · rw [Finset.le_inf'_iff]; intro m hm; rw [Finset.mem_Icc] at hm
      rcases eq_or_lt_of_le hm.1 with rfl | hlt
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hlt, hm.2⟩))
  have hdist (r : Fin M) : minVertDist α (P.cyclicShift r.val) hij = I (r.val + 1) - S r.val := by
    rw [hI_succ]; have hlen : (P.cyclicShift r.val).steps.length = M := by
      rw [PaperLib.CylindricPartition.LatticePath.cyclicShift_steps, List.length_rotate]
      have := P.length_eq; omega
    refine le_antisymm ?_ ?_
    · rw [le_sub_iff_add_le, Finset.le_inf'_iff]; intro m hm; rw [Finset.mem_Icc] at hm
      have ht_mem : m - r.val ∈ Finset.Icc 1 (P.cyclicShift r.val).steps.length := by
        rw [hlen, Finset.mem_Icc]; omega
      have hle := Finset.inf'_le (f := fun t ↦
        (((P.cyclicShift r.val).vertex t).2 : ℝ) - α * (((P.cyclicShift r.val).vertex t).1 : ℝ))
        ht_mem
      change minVertDist α (P.cyclicShift r.val) hij ≤ _ at hle
      rw [cyclicShift_lineHeight_eq hij α P r.isLt (by omega),
        show r.val + (m - r.val) = m by omega] at hle
      change minVertDist α (P.cyclicShift r.val) hij ≤ S m - S r.val at hle; linarith
    · rw [minVertDist_def, Finset.le_inf'_iff]; intro t ht; rw [hlen, Finset.mem_Icc] at ht
      rw [cyclicShift_lineHeight_eq hij α P r.isLt ht.2]
      change J r.val - S r.val ≤ S (r.val + t) - S r.val
      have : J r.val ≤ S (r.val + t) := Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      linarith
  have hstep_tel (r : Fin M) :
      max 0 (minVertDist α (P.cyclicShift r.val) hij) = I (r.val + 1) - I r.val := by
    rw [hdist r, hI_min r.val]; rcases le_total (S r.val) (I (r.val + 1)) with hle | hle
    · rw [min_eq_left hle, max_eq_right (sub_nonneg.mpr hle)]
    · rw [min_eq_right hle, max_eq_left (sub_nonpos.mpr hle), sub_self]
  have hIM : I M - I 0 = d := by
    suffices hEq : I M = I 0 + d by linarith
    refine le_antisymm ?_ ?_
    · rw [← sub_le_iff_le_add, Finset.le_inf'_iff]; intro k hk; rw [Finset.mem_Icc] at hk
      have : I M ≤ S (k + M) := Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hper := periodicLineHeight_add_period hij α P k
      change S (k + M) = S k + d at hper; linarith
    · rw [Finset.le_inf'_iff]; intro m hm; rw [Finset.mem_Icc] at hm
      have : I 0 ≤ S (m - M) := Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hper := periodicLineHeight_add_period hij α P (m - M)
      rw [show m - M + (i + j) = m by omega] at hper; change S m = S (m - M) + d at hper; linarith
  calc ∑ r : Fin M, max 0 (minVertDist α (P.cyclicShift r.val) hij)
      = ∑ r : Fin M, (I (r.val + 1) - I r.val) := Finset.sum_congr rfl fun r _ ↦ hstep_tel r
    _ = ∑ r ∈ Finset.range M, (I (r + 1) - I r) :=
        Fin.sum_univ_eq_sum_range (fun r ↦ I (r + 1) - I r) M
    _ = I M - I 0 := Finset.sum_range_sub I M
    _ = d := hIM

/-- **Nakamigawa–Tokushige Positive-Part Sum Formula**: for `0 < i + j` and `0 ≤ j - α * i`,
`∑ P, max 0 (minVertDist α P hij) = (j - α * i) / (i + j) * (i + j).choose j`. -/
theorem sum_max_zero_minVertDist_eq (α : ℝ) {i j : ℕ} (hij : 0 < i + j)
    (hd : 0 ≤ (j : ℝ) - α * (i : ℝ)) :
    ∑ P : PaperLib.CylindricPartition.LatticePath (0, 0) (i, j), max 0 (minVertDist α P hij) =
      ((j : ℝ) - α * (i : ℝ)) / ((i + j : ℕ) : ℝ) * ((i + j).choose j : ℝ) := by
  let Path := PaperLib.CylindricPartition.LatticePath (0, 0) (i, j)
  have hdouble :
      ∑ P : Path, ∑ r : Fin (i + j), max 0 (minVertDist α (P.cyclicShift r.val) hij) =
        ((i + j).choose j : ℝ) * ((j : ℝ) - α * (i : ℝ)) := by
    rw [Finset.sum_congr rfl fun P _ ↦ sum_max_zero_minVertDist_cyclicShift hij α hd P,
      Finset.sum_const, Finset.card_univ, card_latticePath_eq_choose i j, Nat.choose_symm_add,
      nsmul_eq_mul]
  rw [Finset.sum_comm] at hdouble
  have hcol (r : Fin (i + j)) :
      ∑ P : Path, max 0 (minVertDist α (P.cyclicShift r.val) hij) =
        ∑ P : Path, max 0 (minVertDist α P hij) := by
    simpa [PaperLib.CylindricPartition.LatticePath.cyclicShiftEquiv_apply] using
      Equiv.sum_comp (PaperLib.CylindricPartition.LatticePath.cyclicShiftEquiv (0, 0) (i, j) r.val)
        (fun Q : Path ↦ max 0 (minVertDist α Q hij))
  rw [Finset.sum_congr rfl fun r _ ↦ hcol r, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hdouble
  have hM_ne : ((i + j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hij.ne'
  calc ∑ P : Path, max 0 (minVertDist α P hij)
      = (((i + j : ℕ) : ℝ) * ∑ P : Path, max 0 (minVertDist α P hij)) / ((i + j : ℕ) : ℝ) := by
          rw [mul_div_cancel_left₀ _ hM_ne]
    _ = (((i + j).choose j : ℝ) * ((j : ℝ) - α * (i : ℝ))) / ((i + j : ℕ) : ℝ) := by rw [hdouble]
    _ = ((j : ℝ) - α * (i : ℝ)) / ((i + j : ℕ) : ℝ) * ((i + j).choose j : ℝ) := by ring

/-- **Nakamigawa–Tokushige Vertical Boundary-Distance Sum Formula**: for `0 < i + j` and
`0 ≤ j - α * i`, summing `minVertDist α P hij` over strictly-above paths gives
`(j - α * i) / (i + j) * (i + j).choose j`. -/
theorem sum_minVertDist_strictlyAbove_eq (α : ℝ) {i j : ℕ} (hij : 0 < i + j)
    (hd : 0 ≤ (j : ℝ) - α * (i : ℝ)) :
    ∑ P ∈ Finset.univ.filter (IsStrictlyAboveLine α), minVertDist α P hij =
      ((j : ℝ) - α * (i : ℝ)) / ((i + j : ℕ) : ℝ) * ((i + j).choose j : ℝ) := by
  rw [sum_minVertDist_strictlyAbove_eq_sum_max, sum_max_zero_minVertDist_eq α hij hd]

/-- **Nakamigawa–Tokushige Horizontal Boundary-Distance Sum Formula**: for `0 < α`, `0 < i + j`,
and `0 ≤ j / α - i`, summing `minHorizDist α P hij` over strictly-above paths gives
`(j / α - i) / (i + j) * (i + j).choose j`. -/
theorem sum_minHorizDist_strictlyAbove_eq {α : ℝ} (hα : 0 < α) {i j : ℕ} (hij : 0 < i + j)
    (hd : 0 ≤ (j : ℝ) / α - (i : ℝ)) :
    ∑ P ∈ Finset.univ.filter (IsStrictlyAboveLine α), minHorizDist α P hij =
      ((j : ℝ) / α - (i : ℝ)) / ((i + j : ℕ) : ℝ) * ((i + j).choose j : ℝ) := by
  have hne : α ≠ 0 := hα.ne'
  have hd_vert : 0 ≤ (j : ℝ) - α * (i : ℝ) := by
    have hmul := mul_nonneg hα.le hd
    have heq : α * ((j : ℝ) / α - (i : ℝ)) = (j : ℝ) - α * (i : ℝ) := by field_simp
    rwa [heq] at hmul
  calc ∑ P ∈ Finset.univ.filter (IsStrictlyAboveLine α), minHorizDist α P hij
      = ∑ P ∈ Finset.univ.filter (IsStrictlyAboveLine α), (minVertDist α P hij / α) :=
        Finset.sum_congr rfl fun P _ ↦ minHorizDist_eq_minVertDist_div hα P hij
    _ = (∑ P ∈ Finset.univ.filter (IsStrictlyAboveLine α), minVertDist α P hij) / α := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
    _ = (((j : ℝ) - α * (i : ℝ)) / ((i + j : ℕ) : ℝ) * ((i + j).choose j : ℝ)) / α := by
        rw [sum_minVertDist_strictlyAbove_eq α hij hd_vert]
    _ = ((j : ℝ) / α - (i : ℝ)) / ((i + j : ℕ) : ℝ) * ((i + j).choose j : ℝ) := by field_simp

end NakamigawaTokushige

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Sharpness of upward-skip-freeness in Raney's Cycle Lemma (`s = [3, -1]`, sum `2`, `1 ≠ 2`). -/
theorem exists_upwardSkipFree_sharpness_witness :
    let s : List ℤ := [3, -1]
    s.length = 2 ∧ s.sum = 2 ∧
      #{j : Fin s.length | HasPosPrefixSums (s.rotate j.val)} = 1 := by decide

/-- Sharpness of `0 ≤ j - α * i` in Nakamigawa–Tokushige (`α = 1`, `(i, j) = (2, 1)`). -/
theorem sum_minVertDist_strictlyAbove_sharpness_two_one :
    (Finset.univ.filter (IsStrictlyAboveLine (1 : ℝ)) :
        Finset (PaperLib.CylindricPartition.LatticePath (0, 0) (((2 : ℕ) : ℤ), ((1 : ℕ) : ℤ)))) =
          ∅ ∧
      ∑ P ∈ (Finset.univ.filter (IsStrictlyAboveLine (1 : ℝ)) :
          Finset (PaperLib.CylindricPartition.LatticePath (0, 0) (((2 : ℕ) : ℤ), ((1 : ℕ) : ℤ)))),
        minVertDist (1 : ℝ) P (by decide) = 0 ∧
      (((1 : ℝ) - 1 * (2 : ℝ)) / ((2 + 1 : ℕ) : ℝ) * ((2 + 1).choose 1 : ℝ)) = -1 := by
  have hemp : (Finset.univ.filter (IsStrictlyAboveLine (1 : ℝ)) :
      Finset (PaperLib.CylindricPartition.LatticePath (0, 0) (((2 : ℕ) : ℤ), ((1 : ℕ) : ℤ)))) =
        ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro P _ hP
    have hlen : P.steps.length = 3 := by have := P.length_eq; omega
    have h3 := hP 3 (by omega) (by omega)
    have hv3 : P.vertex 3 = (((2 : ℕ) : ℤ), ((1 : ℕ) : ℤ)) := by rw [← hlen, P.vertex_length]
    rw [hv3] at h3; dsimp only at h3; push_cast at h3; linarith
  refine ⟨hemp, by simp [hemp], ?_⟩; have hc : (2 + 1).choose 1 = 3 := by decide
  rw [hc]; push_cast; ring

/-- Concrete Fuss–Catalan sub-line witness `|SublineLatticePath 2 4 2| = 3`. -/
theorem card_sublineLatticePath_two_four_two :
    Fintype.card (SublineLatticePath 2 4 2) = 3 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, card_sublineLatticePath_eq_fussCatalan,
    PaperLib.Nat.fussCatalan_def]
  decide

/-- Concrete Fuss–Catalan super-line (`2`-Dyck) witness `|SuperlineLatticePath 2 4 2| = 3`. -/
theorem card_superlineLatticePath_two_four_two :
    Fintype.card (SuperlineLatticePath 2 4 2) = 3 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, card_superlineLatticePath_eq_fussCatalan,
    PaperLib.Nat.fussCatalan_def]
  decide

/-- Concrete generalized ballot witness `|SublineLatticePath 2 5 2| = 7` (`k * n = 4 < 5 = m`). -/
theorem card_sublineLatticePath_two_five_two :
    Fintype.card (SublineLatticePath 2 5 2) = 7 := by
  rw [card_sublineLatticePath_eq (by decide : 2 * 2 ≤ 5)]; decide

/-- Non-vacuity witness for `IsStrictlyAboveLine` at `α = 2 / 3`, `(i, j) = (2, 2)`. -/
theorem nonempty_strictlyAboveLine_two_thirds_two_two :
    (Finset.univ.filter (IsStrictlyAboveLine (2 / 3 : ℝ)) :
      Finset (PaperLib.CylindricPartition.LatticePath (0, 0) (((2 : ℕ) : ℤ),
        ((2 : ℕ) : ℤ)))).Nonempty := by
  let P₀ : PaperLib.CylindricPartition.LatticePath (0, 0) (((2 : ℕ) : ℤ), ((2 : ℕ) : ℤ)) :=
    ⟨[true, true, false, false], by decide⟩
  refine ⟨P₀, Finset.mem_filter.mpr ⟨Finset.mem_univ P₀, fun t ht1 ht2 ↦ ?_⟩⟩
  rw [show P₀.steps.length = 4 from rfl] at ht2
  rcases (show t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl <;>
    [rw [show P₀.vertex 1 = (0, 1) by decide]; rw [show P₀.vertex 2 = (0, 2) by decide];
     rw [show P₀.vertex 3 = (1, 2) by decide]; rw [show P₀.vertex 4 = (2, 2) by decide]] <;>
    (dsimp only; push_cast; linarith)

/-- Concrete evaluation of the vertical boundary-distance sum at `α = 2 / 3, (i, j) = (2, 2)`. -/
theorem sum_minVertDist_two_thirds_two_two :
    ∑ P ∈ (Finset.univ.filter (IsStrictlyAboveLine (2 / 3 : ℝ)) :
        Finset (PaperLib.CylindricPartition.LatticePath (0, 0) (((2 : ℕ) : ℤ), ((2 : ℕ) : ℤ)))),
      minVertDist (2 / 3 : ℝ) P (by decide) = 1 := by
  rw [sum_minVertDist_strictlyAbove_eq (2 / 3 : ℝ) (by decide : 0 < 2 + 2) (by push_cast; linarith)]
  have hc : (2 + 2).choose 2 = 6 := by decide
  rw [hc]; push_cast; ring

/-- Concrete evaluation of the horizontal boundary-distance sum at `α = 2 / 3, (i, j) = (2, 2)`. -/
theorem sum_minHorizDist_two_thirds_two_two :
    ∑ P ∈ (Finset.univ.filter (IsStrictlyAboveLine (2 / 3 : ℝ)) :
        Finset (PaperLib.CylindricPartition.LatticePath (0, 0) (((2 : ℕ) : ℤ), ((2 : ℕ) : ℤ)))),
      minHorizDist (2 / 3 : ℝ) P (by decide) = 3 / 2 := by
  rw [sum_minHorizDist_strictlyAbove_eq (by linarith : (0 : ℝ) < 2 / 3)
    (by decide : 0 < 2 + 2) (by push_cast; linarith)]
  have hc : (2 + 2).choose 2 = 6 := by decide
  rw [hc]; push_cast; ring

/-- Non-vacuity and separation witness for `rotatePrefix` and `reflectDiagPrefix` on
`(0, 0) → (2, 2)` at `m = 2`: on `P = (E, N, E, N)`, both operations flip `(1, 0)` to `(0, 1)` at
`t = 1` while fixing `(2, 1)` at `t = 3`. -/
theorem exists_rotatePrefix_reflectDiagPrefix_witness :
    ∃ (P : PaperLib.CylindricPartition.LatticePath (0, 0) (2, 2)) (hm : (P.vertex 2).1 =
      (P.vertex 2).2),
      P.rotatePrefix 2 ≠ P ∧ P.reflectDiagPrefix 2 hm ≠ P ∧
      (P.rotatePrefix 2).vertex 1 = (0, 1) ∧ (P.reflectDiagPrefix 2 hm).vertex 1 = (0, 1) ∧
      (P.rotatePrefix 2).vertex 3 = P.vertex 3 ∧
      (P.reflectDiagPrefix 2 hm).vertex 3 = P.vertex 3 := by
  refine ⟨⟨[false, true, false, true], by decide⟩, by decide, ?_, ?_, by decide, by decide,
    by decide, by decide⟩ <;>
    (intro h
     have hs := congrArg PaperLib.CylindricPartition.LatticePath.steps h
     revert hs; decide)

end Witnesses
end Combinatorics
