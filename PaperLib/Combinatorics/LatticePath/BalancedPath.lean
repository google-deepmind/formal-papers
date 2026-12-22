/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Enumerative.CylindricPartition.LatticePath
public import PaperLib.Combinatorics.Enumerative.PlanarMatching.DyckWord
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.Choose.Central

/-!
# Balanced Lattice Paths, Flaws, and Mirror Symmetry

Lattice step paths in `ℤ^d`, signed height and directed step counts on `List DyckStep`, Dyck and
negative Dyck list characterizations, staircase/mountain/balanced-word equivalences, flaw counts,
mirror symmetry on every flaw slice, and binomial enumeration.

## Main declarations

- `Combinatorics.LatticeStepPath`, `stepVec`, `ext_start_stepVec`, `staircaseStepSet`,
  `mountainStepSet`, `StaircaseGridPath`, `MountainGridPath`, `staircaseGridEquivLatticePath`.
- `Combinatorics.count_U_add_count_D`, `dyckHeight`, `mirrorList`, `posUpCount`, `posDownCount`,
  `negUpCount`, `negDownCount`, `IsDyckList`, `IsNegDyckList`.
- `Combinatorics.staircaseToDyckStep`, `dyckToStaircaseStep`, `BalancedStepList`,
  `latticePathEquivBalancedStepList`, `mountainGridEquivBalancedStepList`, `staircaseEquivMountain`,
  `staircaseFlaws`, `staircaseRightAbove`, `staircaseUpBelow`, `staircaseRightBelow`,
  `IsStaircaseDyck`, `staircaseDyckEquivDyckWord`, `mirrorPath`, `FlawSlice`, `mirrorSliceEquiv`,
  `card_latticePath_eq_choose`, `card_latticePath_diag`, `card_latticePath_diag_eq_centralBinom`.

## References

* Muhammad Adam Dombrowski, *Mirror Variations on Catalan Multijections*, arXiv:2608.00431
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset
open DyckStep (U D)

namespace Combinatorics

/-! ### General Lattice Step Paths in `ℤ^d` -/
/-- A lattice path of length `k` in `ℤ^d` with consecutive displacements lying in `S`. -/
@[ext] structure LatticeStepPath {d : ℕ} (S : Set (Fin d → ℤ)) (k : ℕ) where
  /-- Sequence of `k + 1` lattice vertices visited along the path. -/
  vertex : Fin (k + 1) → (Fin d → ℤ)
  /-- Every consecutive step displacement belongs to `S`. -/
  step_mem : ∀ i : Fin k, vertex i.succ - vertex i.castSucc ∈ S

namespace LatticeStepPath
/-- Step displacement vector `vertex i.succ - vertex i.castSucc` at step `i : Fin k`. -/
def stepVec {d : ℕ} {S : Set (Fin d → ℤ)} {k : ℕ} (γ : LatticeStepPath S k) (i : Fin k) :
    Fin d → ℤ := γ.vertex i.succ - γ.vertex i.castSucc

/-- Definitional characterization of `LatticeStepPath.stepVec`. -/
theorem stepVec_def {d : ℕ} {S : Set (Fin d → ℤ)} {k : ℕ} (γ : LatticeStepPath S k)
    (i : Fin k) : γ.stepVec i = γ.vertex i.succ - γ.vertex i.castSucc := rfl

/-- Every step vector of `γ : LatticeStepPath S k` belongs to the step set `S`. -/
theorem stepVec_mem {d : ℕ} {S : Set (Fin d → ℤ)} {k : ℕ} (γ : LatticeStepPath S k)
    (i : Fin k) : γ.stepVec i ∈ S := γ.step_mem i

/-- Stepping from `γ.vertex i.castSucc` by `γ.stepVec i` reaches `γ.vertex i.succ`. -/
theorem vertex_succ_eq_add_stepVec {d : ℕ} {S : Set (Fin d → ℤ)} {k : ℕ}
    (γ : LatticeStepPath S k) (i : Fin k) :
    γ.vertex i.succ = γ.vertex i.castSucc + γ.stepVec i := by rw [stepVec_def, add_sub_cancel]

/-- A `LatticeStepPath` is uniquely determined by its initial vertex and all step vectors. -/
theorem ext_start_stepVec {d : ℕ} {S : Set (Fin d → ℤ)} {k : ℕ}
    {γ₁ γ₂ : LatticeStepPath S k} (h0 : γ₁.vertex 0 = γ₂.vertex 0)
    (hstep : ∀ i : Fin k, γ₁.stepVec i = γ₂.stepVec i) : γ₁ = γ₂ := by
  ext ⟨j, hj⟩ a; induction j with | zero => exact congrFun h0 a | succ j ih =>
    let i : Fin k := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    have h1 := congrFun (γ₁.vertex_succ_eq_add_stepVec i) a
    have h2 := congrFun (γ₂.vertex_succ_eq_add_stepVec i) a
    simp only [Pi.add_apply] at h1 h2; change γ₁.vertex i.succ a = γ₂.vertex i.succ a
    rw [h1, h2, congrFun (hstep i) a]; exact congrArg (· + _) (ih _)
end LatticeStepPath

/-- Elementary staircase step set `{(1, 0), (0, 1)}` in `ℤ^2`. -/
def staircaseStepSet : Set (Fin 2 → ℤ) := {![1, 0], ![0, 1]}

/-- Definitional characterization of `staircaseStepSet`. -/
theorem staircaseStepSet_def : staircaseStepSet = {![1, 0], ![0, 1]} := rfl

/-- Membership characterization for `staircaseStepSet`. -/
@[simp, grind =] theorem mem_staircaseStepSet_iff {v : Fin 2 → ℤ} :
    v ∈ staircaseStepSet ↔ v = ![1, 0] ∨ v = ![0, 1] := Iff.rfl

/-- Elementary mountain step set `{(1, 1), (1, -1)}` in `ℤ^2`. -/
def mountainStepSet : Set (Fin 2 → ℤ) := {![1, 1], ![1, -1]}

/-- Definitional characterization of `mountainStepSet`. -/
theorem mountainStepSet_def : mountainStepSet = {![1, 1], ![1, -1]} := rfl

/-- Membership characterization for `mountainStepSet`. -/
@[simp, grind =] theorem mem_mountainStepSet_iff {v : Fin 2 → ℤ} :
    v ∈ mountainStepSet ↔ v = ![1, 1] ∨ v = ![1, -1] := Iff.rfl

/-- Staircase grid paths of length `m + n` in `ℤ^2` from `![0, 0]` to `![m, n]`. -/
abbrev StaircaseGridPath (m n : ℕ) : Type :=
  {γ : LatticeStepPath staircaseStepSet (m + n) //
    γ.vertex 0 = ![0, 0] ∧ γ.vertex (Fin.last (m + n)) = ![(m : ℤ), (n : ℤ)]}

/-- Balanced mountain grid paths of length `2 * n` in `ℤ^2` from `![0, 0]` to `![2 * n, 0]`. -/
abbrev MountainGridPath (n : ℕ) : Type :=
  {γ : LatticeStepPath mountainStepSet (2 * n) //
    γ.vertex 0 = ![0, 0] ∧ γ.vertex (Fin.last (2 * n)) = ![(2 * n : ℤ), 0]}

private theorem staircaseGrid_vertex_eq_count {m n : ℕ} (γ : StaircaseGridPath m n) :
    let steps := List.ofFn fun i : Fin (m + n) ↦ decide (γ.val.stepVec i 0 = 0)
    ∀ j (hj : j ≤ m + n),
      γ.val.vertex ⟨j, Nat.lt_succ_of_le hj⟩ 0 = ((steps.take j).count false : ℤ) ∧
      γ.val.vertex ⟨j, Nat.lt_succ_of_le hj⟩ 1 = ((steps.take j).count true : ℤ) := by
  intro steps j; induction j with | zero => exact fun _ ↦ by simp [γ.property.1] | succ j ih =>
    intro hj; obtain ⟨h0, h1⟩ := ih (Nat.le_of_succ_le hj); let i : Fin (m + n) := ⟨j, hj⟩
    have hjlt : j < steps.length := by simp only [steps, List.length_ofFn]; omega
    have hv0 := congrFun (γ.val.vertex_succ_eq_add_stepVec i) 0
    have hv1 := congrFun (γ.val.vertex_succ_eq_add_stepVec i) 1
    rw [List.take_succ_eq_append_getElem hjlt, List.count_append, List.count_append]
    rcases (mem_staircaseStepSet_iff.mp (γ.val.stepVec_mem i)) with hs | hs <;>
      (have hb : steps[j]'hjlt = decide (γ.val.stepVec i 0 = 0) := by simp [steps, i]
       rw [hs] at hb; rw [hb]; simp_all [i])

private theorem staircaseGrid_endPoint_eq {m n : ℕ} (γ : StaircaseGridPath m n) :
    PaperLib.CylindricPartition.endPoint (0, 0)
      (List.ofFn fun i : Fin (m + n) ↦ decide (γ.val.stepVec i 0 = 0)) = ((m : ℤ), (n : ℤ)) := by
  have hlast := staircaseGrid_vertex_eq_count γ (m + n) le_rfl
  rw [List.take_of_length_le List.length_ofFn.le,
    show (⟨m + n, _⟩ : Fin (m + n + 1)) = Fin.last (m + n) from rfl, γ.property.2] at hlast
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hlast
  rw [PaperLib.CylindricPartition.endPoint_def, zero_add,
    zero_add]; exact Prod.ext hlast.1.symm hlast.2.symm

private theorem latticePath_stepDelta_vec {m n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (m, n)) (i : Fin (m + n)) :
    have hi : i.val < P.steps.length := by have := P.length_eq; omega
    ![(P.vertex i.succ.val).1, (P.vertex i.succ.val).2] -
      ![(P.vertex i.castSucc.val).1, (P.vertex i.castSucc.val).2] =
      if P.steps[i.val]'hi then ![0, 1] else ![1, 0] := by
  have hi : i.val < P.steps.length := by have := P.length_eq; omega
  have hv := P.vertex_succ hi; cases hb : P.steps[i.val]'hi <;>
    (first | rw [hb, PaperLib.CylindricPartition.stepDelta_false] at hv |
      rw [hb, PaperLib.CylindricPartition.stepDelta_true] at hv) <;>
    (dsimp only; rw [hb]; ext a; fin_cases a <;> simp [Fin.val_succ, Fin.val_castSucc, hv])

/-- Canonical equivalence between `StaircaseGridPath m n` and
`PaperLib.CylindricPartition.LatticePath (0, 0) (m, n)`. -/
def staircaseGridEquivLatticePath (m n : ℕ) :
    StaircaseGridPath m n ≃ PaperLib.CylindricPartition.LatticePath (0, 0) (m, n) where
  toFun γ := ⟨List.ofFn fun i : Fin (m + n) ↦ decide (γ.val.stepVec i 0 = 0),
    by exact staircaseGrid_endPoint_eq γ⟩
  invFun P := ⟨⟨fun t ↦ ![(P.vertex t.val).1, (P.vertex t.val).2], fun i ↦ by
      rw [latticePath_stepDelta_vec P i, mem_staircaseStepSet_iff]; split_ifs <;> simp⟩,
    by simp [P.vertex_zero], by have h : P.steps.length = m + n := by have := P.length_eq; omega
                                simp [Fin.val_last, ← h, P.vertex_length]⟩
  left_inv γ := Subtype.ext (LatticeStepPath.ext_start_stepVec γ.property.1.symm fun i ↦ by
    change ![(PaperLib.CylindricPartition.LatticePath.vertex _ i.succ.val).1, _] -
      ![(PaperLib.CylindricPartition.LatticePath.vertex _ i.castSucc.val).1, _] = _
    rw [latticePath_stepDelta_vec _ i]; simp only [List.getElem_ofFn, Fin.eta]
    rcases (mem_staircaseStepSet_iff.mp (γ.val.stepVec_mem i)) with hs | hs <;> simp [hs])
  right_inv P := PaperLib.CylindricPartition.LatticePath.ext (List.ext_getElem
    (by have := P.length_eq; simp; omega) fun j _ hj₂ ↦ by
      dsimp only; rw [List.getElem_ofFn, LatticeStepPath.stepVec_def]; dsimp only
      rw [latticePath_stepDelta_vec P ⟨j, by have := P.length_eq; omega⟩]
      cases P.steps[j]'hj₂ <;> simp)

/-- Forward step-list formula for `staircaseGridEquivLatticePath`. -/
@[simp, grind =] theorem staircaseGridEquivLatticePath_apply_steps (m n : ℕ)
    (γ : StaircaseGridPath m n) : (staircaseGridEquivLatticePath m n γ).steps =
      List.ofFn fun i : Fin (m + n) ↦ decide (γ.val.stepVec i 0 = 0) := rfl

/-- Inverse vertex formula for `staircaseGridEquivLatticePath`. -/
@[simp, grind =] theorem staircaseGridEquivLatticePath_symm_apply_vertex (m n : ℕ)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (m, n)) (t : Fin (m + n + 1)) :
    ((staircaseGridEquivLatticePath m n).symm P).val.vertex t =
      ![(P.vertex t.val).1, (P.vertex t.val).2] := rfl

/-- `Fintype` instance on `StaircaseGridPath m n`. -/
noncomputable instance instFintypeStaircaseGridPath (m n : ℕ) : Fintype (StaircaseGridPath m n) :=
  Fintype.ofEquiv _ (staircaseGridEquivLatticePath m n).symm

/-! ### Height, Directed Step Counts, and Mirror on `List DyckStep` -/
/-- Total number of `U` and `D` steps in `l` equals `l.length`. -/
theorem count_U_add_count_D (l : List DyckStep) : l.count U + l.count D = l.length := by
  induction l with | nil => rfl | cons s _ ih => cases s <;> simp <;> omega

/-- Flipping steps sends `.U` counts to `.D` counts. -/
@[simp, grind =] theorem count_U_map_flip (l : List DyckStep) :
    (l.map PaperLib.DyckStep.flip).count U = l.count D := by
  induction l with | nil => rfl | cons s _ ih => cases s <;> simp [ih]

/-- Flipping steps sends `.D` counts to `.U` counts. -/
@[simp, grind =] theorem count_D_map_flip (l : List DyckStep) :
    (l.map PaperLib.DyckStep.flip).count D = l.count U := by
  induction l with | nil => rfl | cons s _ ih => cases s <;> simp [ih]

private theorem map_flip_flip (l : List DyckStep) :
    (l.map PaperLib.DyckStep.flip).map PaperLib.DyckStep.flip = l := by simp [Function.comp_def]

/-- Net height change `l.count .U - l.count .D` of a `List DyckStep`. -/
def dyckHeight (l : List DyckStep) : ℤ := (l.count U : ℤ) - (l.count D : ℤ)

/-- Definitional characterization of `dyckHeight`. -/
theorem dyckHeight_def (l : List DyckStep) : dyckHeight l = (l.count U : ℤ) - (l.count D : ℤ) := rfl

/-- `dyckHeight` of the empty list is `0`. -/
@[simp, grind =] theorem dyckHeight_nil : dyckHeight [] = 0 := rfl

/-- Prepending `.U` increases `dyckHeight` by `1`. -/
@[simp, grind =] theorem dyckHeight_cons_U (l : List DyckStep) :
    dyckHeight (U :: l) = dyckHeight l + 1 := by
  simp only [dyckHeight_def, List.count_cons_self, List.count_cons_of_ne (by decide : U ≠ D)]; omega

/-- Prepending `.D` decreases `dyckHeight` by `1`. -/
@[simp, grind =] theorem dyckHeight_cons_D (l : List DyckStep) :
    dyckHeight (D :: l) = dyckHeight l - 1 := by
  simp only [dyckHeight_def, List.count_cons_self, List.count_cons_of_ne (by decide : D ≠ U)]; omega

/-- `dyckHeight` is additive under list concatenation. -/
@[simp, grind =] theorem dyckHeight_append (l₁ l₂ : List DyckStep) :
    dyckHeight (l₁ ++ l₂) = dyckHeight l₁ + dyckHeight l₂ := by
  simp only [dyckHeight_def, List.count_append]; omega

/-- Reversing a step list preserves `dyckHeight`. -/
@[simp, grind =] theorem dyckHeight_reverse (l : List DyckStep) :
    dyckHeight l.reverse = dyckHeight l := by simp only [dyckHeight_def, List.count_reverse]

/-- Flipping every step negates `dyckHeight`. -/
@[simp, grind =] theorem dyckHeight_map_flip (l : List DyckStep) :
    dyckHeight (l.map PaperLib.DyckStep.flip) = -dyckHeight l := by
  simp only [dyckHeight_def, count_U_map_flip, count_D_map_flip]; omega

/-- Mirror reversal of a `List DyckStep`: reverse step order and flip `U ↔ D`. -/
def mirrorList (l : List DyckStep) : List DyckStep := l.reverse.map PaperLib.DyckStep.flip

/-- Definitional characterization of `mirrorList`. -/
theorem mirrorList_def (l : List DyckStep) :
    mirrorList l = l.reverse.map PaperLib.DyckStep.flip := rfl

/-- `mirrorList` of the empty list is empty. -/
@[simp, grind =] theorem mirrorList_nil : mirrorList [] = [] := rfl

/-- `mirrorList` sends `s :: l` to `mirrorList l ++ [PaperLib.DyckStep.flip s]`. -/
@[simp, grind =] theorem mirrorList_cons (s : DyckStep) (l : List DyckStep) :
    mirrorList (s :: l) = mirrorList l ++ [PaperLib.DyckStep.flip s] := by simp [mirrorList_def]

/-- `mirrorList` reverses list concatenation. -/
@[simp, grind =] theorem mirrorList_append (l₁ l₂ : List DyckStep) :
    mirrorList (l₁ ++ l₂) = mirrorList l₂ ++ mirrorList l₁ := by simp [mirrorList_def]

/-- `mirrorList` is an involution. -/
@[simp, grind =] theorem mirrorList_mirrorList (l : List DyckStep) :
    mirrorList (mirrorList l) = l := by
  simp only [mirrorList_def, List.map_reverse, List.reverse_reverse, map_flip_flip]

/-- `mirrorList` preserves list length. -/
@[simp, grind =] theorem mirrorList_length (l : List DyckStep) :
    (mirrorList l).length = l.length := by simp [mirrorList_def]

/-- `mirrorList` swaps `.D` counts into `.U` counts. -/
@[simp, grind =] theorem count_U_mirrorList (l : List DyckStep) :
    (mirrorList l).count U = l.count D := by simp [mirrorList_def]

/-- `mirrorList` swaps `.U` counts into `.D` counts. -/
@[simp, grind =] theorem count_D_mirrorList (l : List DyckStep) :
    (mirrorList l).count D = l.count U := by simp [mirrorList_def]

/-- `mirrorList` negates `dyckHeight`. -/
@[simp, grind =] theorem dyckHeight_mirrorList (l : List DyckStep) :
    dyckHeight (mirrorList l) = -dyckHeight l := by simp [mirrorList_def]

private theorem reverse_eq_map_flip_mirrorList (l : List DyckStep) :
    l.reverse = (mirrorList l).map PaperLib.DyckStep.flip := by rw [mirrorList_def, map_flip_flip]

private theorem sc_app (f : ℤ → List DyckStep → ℕ) (wU wD : ℤ → ℕ)
    (h0 : ∀ h, f h [] = 0) (hU : ∀ h t, f h (U :: t) = wU h + f (h + 1) t)
    (hD : ∀ h t, f h (D :: t) = wD h + f (h - 1) t) {h₀ : ℤ} {l₁ l₂ : List DyckStep} :
    f h₀ (l₁ ++ l₂) = f h₀ l₁ + f (h₀ + dyckHeight l₁) l₂ := by
  induction l₁ generalizing h₀ with | nil => simp [h0] | cons s t ih =>
    cases s <;> simp only [List.cons_append, hU, hD, dyckHeight_cons_U, dyckHeight_cons_D, ih,
      add_assoc] <;> [rw [add_comm 1]; rw [sub_add_comm, add_comm _ h₀]]

/-- Number of `U`-steps in `l` starting at height `h ≥ 0` from initial height `h₀`. -/
def posUpCount (h₀ : ℤ) : List DyckStep → ℕ
  | [] => 0 | U :: l => (if 0 ≤ h₀ then 1 else 0) + posUpCount (h₀ + 1) l
  | D :: l => posUpCount (h₀ - 1) l

/-- Definitional unfolding of `posUpCount`. -/
theorem posUpCount_def (h₀ : ℤ) (l : List DyckStep) : posUpCount h₀ l = match l with
    | [] => 0 | U :: t => (if 0 ≤ h₀ then 1 else 0) + posUpCount (h₀ + 1) t
    | D :: t => posUpCount (h₀ - 1) t := by cases l with | nil => rfl | cons s _ => cases s <;> rfl

/-- `posUpCount` on the empty list is `0`. -/
@[simp, grind =] theorem posUpCount_nil (h₀ : ℤ) : posUpCount h₀ [] = 0 := rfl

/-- Recurrence for `posUpCount` on `.U :: l`. -/
@[simp, grind =] theorem posUpCount_cons_U (h₀ : ℤ) (l : List DyckStep) :
    posUpCount h₀ (U :: l) = (if 0 ≤ h₀ then 1 else 0) + posUpCount (h₀ + 1) l := rfl

/-- Recurrence for `posUpCount` on `.D :: l`. -/
@[simp, grind =] theorem posUpCount_cons_D (h₀ : ℤ) (l : List DyckStep) :
    posUpCount h₀ (D :: l) = posUpCount (h₀ - 1) l := rfl

/-- Concatenation formula for `posUpCount`. -/
@[simp, grind =] theorem posUpCount_append (h₀ : ℤ) (l₁ l₂ : List DyckStep) :
    posUpCount h₀ (l₁ ++ l₂) = posUpCount h₀ l₁ + posUpCount (h₀ + dyckHeight l₁) l₂ :=
  sc_app posUpCount _ _ (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ (zero_add _).symm)

/-- Number of `D`-steps in `l` starting at height `h > 0` from initial height `h₀`. -/
def posDownCount (h₀ : ℤ) : List DyckStep → ℕ
  | [] => 0 | U :: l => posDownCount (h₀ + 1) l
  | D :: l => (if 0 < h₀ then 1 else 0) + posDownCount (h₀ - 1) l

/-- Definitional unfolding of `posDownCount`. -/
theorem posDownCount_def (h₀ : ℤ) (l : List DyckStep) : posDownCount h₀ l = match l with
    | [] => 0 | U :: t => posDownCount (h₀ + 1) t | D :: t => (if 0 < h₀ then 1 else 0) +
    posDownCount (h₀ - 1) t := by cases l with | nil => rfl | cons s _ => cases s <;> rfl

/-- `posDownCount` on the empty list is `0`. -/
@[simp, grind =] theorem posDownCount_nil (h₀ : ℤ) : posDownCount h₀ [] = 0 := rfl

/-- Recurrence for `posDownCount` on `.U :: l`. -/
@[simp, grind =] theorem posDownCount_cons_U (h₀ : ℤ) (l : List DyckStep) :
    posDownCount h₀ (U :: l) = posDownCount (h₀ + 1) l := rfl

/-- Recurrence for `posDownCount` on `.D :: l`. -/
@[simp, grind =] theorem posDownCount_cons_D (h₀ : ℤ) (l : List DyckStep) :
    posDownCount h₀ (D :: l) = (if 0 < h₀ then 1 else 0) + posDownCount (h₀ - 1) l := rfl

/-- Concatenation formula for `posDownCount`. -/
@[simp, grind =] theorem posDownCount_append (h₀ : ℤ) (l₁ l₂ : List DyckStep) :
    posDownCount h₀ (l₁ ++ l₂) = posDownCount h₀ l₁ + posDownCount (h₀ + dyckHeight l₁) l₂ :=
  sc_app posDownCount _ _ (fun _ ↦ rfl) (fun _ _ ↦ (zero_add _).symm) (fun _ _ ↦ rfl)

/-- Number of `U`-steps in `l` starting at height `h < 0` from initial height `h₀`. -/
def negUpCount (h₀ : ℤ) : List DyckStep → ℕ
  | [] => 0 | U :: l => (if h₀ < 0 then 1 else 0) + negUpCount (h₀ + 1) l
  | D :: l => negUpCount (h₀ - 1) l

/-- Definitional unfolding of `negUpCount`. -/
theorem negUpCount_def (h₀ : ℤ) (l : List DyckStep) : negUpCount h₀ l = match l with
    | [] => 0 | U :: t => (if h₀ < 0 then 1 else 0) + negUpCount (h₀ + 1) t
    | D :: t => negUpCount (h₀ - 1) t := by cases l with | nil => rfl | cons s _ => cases s <;> rfl

/-- `negUpCount` on the empty list is `0`. -/
@[simp, grind =] theorem negUpCount_nil (h₀ : ℤ) : negUpCount h₀ [] = 0 := rfl

/-- Recurrence for `negUpCount` on `.U :: l`. -/
@[simp, grind =] theorem negUpCount_cons_U (h₀ : ℤ) (l : List DyckStep) :
    negUpCount h₀ (U :: l) = (if h₀ < 0 then 1 else 0) + negUpCount (h₀ + 1) l := rfl

/-- Recurrence for `negUpCount` on `.D :: l`. -/
@[simp, grind =] theorem negUpCount_cons_D (h₀ : ℤ) (l : List DyckStep) :
    negUpCount h₀ (D :: l) = negUpCount (h₀ - 1) l := rfl

/-- Concatenation formula for `negUpCount`. -/
@[simp, grind =] theorem negUpCount_append (h₀ : ℤ) (l₁ l₂ : List DyckStep) :
    negUpCount h₀ (l₁ ++ l₂) = negUpCount h₀ l₁ + negUpCount (h₀ + dyckHeight l₁) l₂ :=
  sc_app negUpCount _ _ (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ (zero_add _).symm)

/-- Number of `D`-steps in `l` starting at height `h ≤ 0` from initial height `h₀`. -/
def negDownCount (h₀ : ℤ) : List DyckStep → ℕ
  | [] => 0 | U :: l => negDownCount (h₀ + 1) l
  | D :: l => (if h₀ ≤ 0 then 1 else 0) + negDownCount (h₀ - 1) l

/-- Definitional unfolding of `negDownCount`. -/
theorem negDownCount_def (h₀ : ℤ) (l : List DyckStep) : negDownCount h₀ l = match l with
    | [] => 0 | U :: t => negDownCount (h₀ + 1) t | D :: t => (if h₀ ≤ 0 then 1 else 0) +
    negDownCount (h₀ - 1) t := by cases l with | nil => rfl | cons s _ => cases s <;> rfl

/-- `negDownCount` on the empty list is `0`. -/
@[simp, grind =] theorem negDownCount_nil (h₀ : ℤ) : negDownCount h₀ [] = 0 := rfl

/-- Recurrence for `negDownCount` on `.U :: l`. -/
@[simp, grind =] theorem negDownCount_cons_U (h₀ : ℤ) (l : List DyckStep) :
    negDownCount h₀ (U :: l) = negDownCount (h₀ + 1) l := rfl

/-- Recurrence for `negDownCount` on `.D :: l`. -/
@[simp, grind =] theorem negDownCount_cons_D (h₀ : ℤ) (l : List DyckStep) :
    negDownCount h₀ (D :: l) = (if h₀ ≤ 0 then 1 else 0) + negDownCount (h₀ - 1) l := rfl

/-- Concatenation formula for `negDownCount`. -/
@[simp, grind =] theorem negDownCount_append (h₀ : ℤ) (l₁ l₂ : List DyckStep) :
    negDownCount h₀ (l₁ ++ l₂) = negDownCount h₀ l₁ + negDownCount (h₀ + dyckHeight l₁) l₂ :=
  sc_app negDownCount _ _ (fun _ ↦ rfl) (fun _ _ ↦ (zero_add _).symm) (fun _ _ ↦ rfl)

/-- Finset index characterization of `posUpCount`. -/
theorem posUpCount_eq_card_filter (h₀ : ℤ) (l : List DyckStep) :
    posUpCount h₀ l = #{i : Fin l.length | l[i] = U ∧ 0 ≤ h₀ + dyckHeight (l.take i.val)} := by
  induction l generalizing h₀ with | nil => simp | cons s t ih =>
    rw [Finset.card_filter]; change _ = ∑ i : Fin (t.length + 1),
      if (s :: t)[i] = U ∧ 0 ≤ h₀ + dyckHeight ((s :: t).take i.val) then 1 else 0
    rw [Fin.sum_univ_succ, show (∑ i : Fin t.length, _) = posUpCount (h₀ + dyckHeight [s]) t by
      rw [ih, Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ if_congr ?_ rfl rfl
      simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ, List.take_succ_cons]
      rw [show dyckHeight (s :: t.take i.val) = dyckHeight [s] + dyckHeight (t.take i.val)
        by cases s <;> simp <;> omega, add_assoc]]
    cases s <;> simp [dyckHeight_nil, show dyckHeight [U] = 1 from rfl,
      show dyckHeight [D] = -1 from rfl, sub_eq_add_neg]

/-- Every `U`-step in `l` starts either at height `≥ 0` or at height `< 0`. -/
theorem posUpCount_add_negUpCount (h₀ : ℤ) (l : List DyckStep) :
    posUpCount h₀ l + negUpCount h₀ l = l.count U := by
  induction l generalizing h₀ with | nil => rfl | cons s _ ih => cases s with
    | U => have := ih (h₀ + 1); simp only [posUpCount_cons_U, negUpCount_cons_U,
        List.count_cons_self]; split_ifs <;> omega
    | D => simp only [posUpCount_cons_D, negUpCount_cons_D,
        List.count_cons_of_ne (by decide : D ≠ U)]; exact ih (h₀ - 1)

/-- Every `D`-step in `l` starts either at height `> 0` or at height `≤ 0`. -/
theorem posDownCount_add_negDownCount (h₀ : ℤ) (l : List DyckStep) :
    posDownCount h₀ l + negDownCount h₀ l = l.count D := by
  induction l generalizing h₀ with | nil => rfl | cons s _ ih => cases s with
    | U => simp only [posDownCount_cons_U, negDownCount_cons_U,
        List.count_cons_of_ne (by decide : U ≠ D)]; exact ih (h₀ + 1)
    | D => have := ih (h₀ - 1); simp only [posDownCount_cons_D, negDownCount_cons_D,
        List.count_cons_self]; split_ifs <;> omega

/-- Positive-side height conservation for `posUpCount` and `posDownCount`. -/
theorem posUpCount_sub_posDownCount (h₀ : ℤ) (l : List DyckStep) :
    (posUpCount h₀ l : ℤ) - (posDownCount h₀ l : ℤ) = max (h₀ + dyckHeight l) 0 - max h₀ 0 := by
  induction l generalizing h₀ with | nil => simp | cons s _ ih =>
    cases s <;> [have := ih (h₀ + 1); have := ih (h₀ - 1)] <;> simp <;> split_ifs <;> omega

/-- Negative-side height conservation for `negUpCount` and `negDownCount`. -/
theorem negUpCount_sub_negDownCount (h₀ : ℤ) (l : List DyckStep) :
    (negUpCount h₀ l : ℤ) - (negDownCount h₀ l : ℤ) = min (h₀ + dyckHeight l) 0 - min h₀ 0 := by
  induction l generalizing h₀ with | nil => simp | cons s _ ih =>
    cases s <;> [have := ih (h₀ + 1); have := ih (h₀ - 1)] <;> simp <;> split_ifs <;> omega

/-- For any balanced list (`dyckHeight l = 0`), `posUpCount h₀ l = posDownCount h₀ l`. -/
theorem posUpCount_eq_posDownCount_of_dyckHeight_eq_zero {h₀ : ℤ} {l : List DyckStep}
    (hl : dyckHeight l = 0) : posUpCount h₀ l = posDownCount h₀ l := by
  have h := posUpCount_sub_posDownCount h₀ l; rw [hl, add_zero, sub_self] at h; omega

/-- For any balanced list (`dyckHeight l = 0`), `negUpCount h₀ l = negDownCount h₀ l`. -/
theorem negUpCount_eq_negDownCount_of_dyckHeight_eq_zero {h₀ : ℤ} {l : List DyckStep}
    (hl : dyckHeight l = 0) : negUpCount h₀ l = negDownCount h₀ l := by
  have h := negUpCount_sub_negDownCount h₀ l; rw [hl, add_zero, sub_self] at h; omega

/-- Flipping steps exchanges `posUpCount h₀` with `negDownCount (-h₀)`. -/
@[simp, grind =] theorem posUpCount_map_flip (h₀ : ℤ) (l : List DyckStep) :
    posUpCount h₀ (l.map PaperLib.DyckStep.flip) = negDownCount (-h₀) l := by
  induction l generalizing h₀ with | nil => rfl | cons s _ ih => cases s with
    | U =>
      simp only [List.map_cons, PaperLib.DyckStep.flip_U, posUpCount_cons_D, negDownCount_cons_U,
        ih (h₀ - 1)]
      rw [show -(h₀ - 1) = -h₀ + 1 by omega]
    | D =>
      simp only [List.map_cons, PaperLib.DyckStep.flip_D, posUpCount_cons_U, negDownCount_cons_D,
        ih (h₀ + 1), show -(h₀ + 1) = -h₀ - 1 by omega]
      congr 1; split_ifs <;> omega

/-- Flipping steps exchanges `negDownCount h₀` with `posUpCount (-h₀)`. -/
@[simp, grind =] theorem negDownCount_map_flip (h₀ : ℤ) (l : List DyckStep) :
    negDownCount h₀ (l.map PaperLib.DyckStep.flip) = posUpCount (-h₀) l := by
  have h := posUpCount_map_flip (-h₀) (l.map PaperLib.DyckStep.flip)
  rw [map_flip_flip, neg_neg] at h
  exact h.symm

/-- Flipping steps exchanges `posDownCount h₀` with `negUpCount (-h₀)`. -/
@[simp, grind =] theorem posDownCount_map_flip (h₀ : ℤ) (l : List DyckStep) :
    posDownCount h₀ (l.map PaperLib.DyckStep.flip) = negUpCount (-h₀) l := by
  induction l generalizing h₀ with | nil => rfl | cons s _ ih => cases s with
    | U =>
      simp only [List.map_cons, PaperLib.DyckStep.flip_U, posDownCount_cons_D, negUpCount_cons_U,
        ih (h₀ - 1), show -(h₀ - 1) = -h₀ + 1 by omega]
      congr 1; split_ifs <;> omega
    | D =>
      simp only [List.map_cons, PaperLib.DyckStep.flip_D, posDownCount_cons_U, negUpCount_cons_D,
        ih (h₀ + 1)]
      rw [show -(h₀ + 1) = -h₀ - 1 by omega]

/-- Flipping steps exchanges `negUpCount h₀` with `posDownCount (-h₀)`. -/
@[simp, grind =] theorem negUpCount_map_flip (h₀ : ℤ) (l : List DyckStep) :
    negUpCount h₀ (l.map PaperLib.DyckStep.flip) = posDownCount (-h₀) l := by
  have h := posDownCount_map_flip (-h₀) (l.map PaperLib.DyckStep.flip)
  rw [map_flip_flip, neg_neg] at h
  exact h.symm

/-- Mirror reversal sends `posUpCount h₀` to `posDownCount (h₀ - dyckHeight l)`. -/
@[simp, grind =] theorem posUpCount_mirrorList (h₀ : ℤ) (l : List DyckStep) :
    posUpCount h₀ (mirrorList l) = posDownCount (h₀ - dyckHeight l) l := by
  induction l generalizing h₀ with | nil => simp | cons s t ih => cases s with
    | U =>
      simp only [mirrorList_cons, PaperLib.DyckStep.flip_U, posUpCount_append,
        dyckHeight_mirrorList, posUpCount_cons_D, posUpCount_nil, add_zero, dyckHeight_cons_U,
        posDownCount_cons_U, ih]
      rw [show h₀ - dyckHeight t = h₀ - (dyckHeight t + 1) + 1 by omega]
    | D =>
      simp only [mirrorList_cons, PaperLib.DyckStep.flip_D, posUpCount_append,
        dyckHeight_mirrorList, posUpCount_cons_U, posUpCount_nil, add_zero, dyckHeight_cons_D,
        posDownCount_cons_D, ih]
      rw [add_comm (posDownCount _ t),
        show h₀ - dyckHeight t = h₀ - (dyckHeight t - 1) - 1 by omega]
      congr 1; split_ifs <;> omega

/-- Mirror reversal sends `posDownCount h₀` to `posUpCount (h₀ - dyckHeight l)`. -/
@[simp, grind =] theorem posDownCount_mirrorList (h₀ : ℤ) (l : List DyckStep) :
    posDownCount h₀ (mirrorList l) = posUpCount (h₀ - dyckHeight l) l := by
  have h := posUpCount_mirrorList (h₀ - dyckHeight l) (mirrorList l)
  rw [mirrorList_mirrorList, dyckHeight_mirrorList, sub_neg_eq_add, sub_add_cancel] at h
  exact h.symm

/-- Mirror reversal sends `negUpCount h₀` to `negDownCount (h₀ - dyckHeight l)`. -/
@[simp, grind =] theorem negUpCount_mirrorList (h₀ : ℤ) (l : List DyckStep) :
    negUpCount h₀ (mirrorList l) = negDownCount (h₀ - dyckHeight l) l := by
  have h1 := posUpCount_add_negUpCount h₀ (mirrorList l)
  have h2 := posDownCount_add_negDownCount (h₀ - dyckHeight l) l
  rw [count_U_mirrorList, posUpCount_mirrorList] at h1; omega

/-- Mirror reversal sends `negDownCount h₀` to `negUpCount (h₀ - dyckHeight l)`. -/
@[simp, grind =] theorem negDownCount_mirrorList (h₀ : ℤ) (l : List DyckStep) :
    negDownCount h₀ (mirrorList l) = negUpCount (h₀ - dyckHeight l) l := by
  have h := negUpCount_mirrorList (h₀ - dyckHeight l) (mirrorList l)
  rw [mirrorList_mirrorList, dyckHeight_mirrorList, sub_neg_eq_add, sub_add_cancel] at h
  exact h.symm

/-- Reversing step order sends `posUpCount h₀` to `negUpCount (-(h₀ + dyckHeight l))`. -/
theorem posUpCount_reverse (h₀ : ℤ) (l : List DyckStep) :
    posUpCount h₀ l.reverse = negUpCount (-(h₀ + dyckHeight l)) l := by
  rw [reverse_eq_map_flip_mirrorList, posUpCount_map_flip, negDownCount_mirrorList]; congr 1; omega

/-- When `dyckHeight l = 0`, `mirrorList` preserves `posUpCount h₀`. -/
theorem posUpCount_mirrorList_of_dyckHeight_eq_zero {h₀ : ℤ} {l : List DyckStep}
    (hl : dyckHeight l = 0) : posUpCount h₀ (mirrorList l) = posUpCount h₀ l := by
  rw [posUpCount_mirrorList, hl, sub_zero, posUpCount_eq_posDownCount_of_dyckHeight_eq_zero hl]

/-- When `dyckHeight l = 0`, `mirrorList` preserves `posDownCount h₀`. -/
theorem posDownCount_mirrorList_of_dyckHeight_eq_zero {h₀ : ℤ} {l : List DyckStep}
    (hl : dyckHeight l = 0) : posDownCount h₀ (mirrorList l) = posDownCount h₀ l := by
  rw [posDownCount_mirrorList, hl, sub_zero, posUpCount_eq_posDownCount_of_dyckHeight_eq_zero hl]

/-- When `dyckHeight l = 0`, `mirrorList` preserves `negUpCount h₀`. -/
theorem negUpCount_mirrorList_of_dyckHeight_eq_zero {h₀ : ℤ} {l : List DyckStep}
    (hl : dyckHeight l = 0) : negUpCount h₀ (mirrorList l) = negUpCount h₀ l := by
  rw [negUpCount_mirrorList, hl, sub_zero, negUpCount_eq_negDownCount_of_dyckHeight_eq_zero hl]

/-- When `dyckHeight l = 0`, `mirrorList` preserves `negDownCount h₀`. -/
theorem negDownCount_mirrorList_of_dyckHeight_eq_zero {h₀ : ℤ} {l : List DyckStep}
    (hl : dyckHeight l = 0) : negDownCount h₀ (mirrorList l) = negDownCount h₀ l := by
  rw [negDownCount_mirrorList, hl, sub_zero, negUpCount_eq_negDownCount_of_dyckHeight_eq_zero hl]

/-- Predicate characterizing balanced `List DyckStep`s whose prefix heights are always `≥ 0`. -/
def IsDyckList (l : List DyckStep) : Prop := dyckHeight l = 0 ∧ ∀ i : ℕ, 0 ≤ dyckHeight (l.take i)

/-- Definitional characterization of `IsDyckList`. -/
theorem isDyckList_def (l : List DyckStep) :
    IsDyckList l ↔ dyckHeight l = 0 ∧ ∀ i : ℕ, 0 ≤ dyckHeight (l.take i) := Iff.rfl

/-- Predicate characterizing balanced `List DyckStep`s whose prefix heights are always `≤ 0`. -/
def IsNegDyckList (l : List DyckStep) : Prop :=
  dyckHeight l = 0 ∧ ∀ i : ℕ, dyckHeight (l.take i) ≤ 0

/-- Definitional characterization of `IsNegDyckList`. -/
theorem isNegDyckList_def (l : List DyckStep) :
    IsNegDyckList l ↔ dyckHeight l = 0 ∧ ∀ i : ℕ, dyckHeight (l.take i) ≤ 0 := Iff.rfl

private theorem forall_nonneg_take_cons {h₀ : ℤ} (hh : 0 ≤ h₀) (s : DyckStep) (t : List DyckStep) :
    (∀ i : ℕ, 0 ≤ h₀ + dyckHeight ((s :: t).take i)) ↔
      0 ≤ h₀ + dyckHeight [s] ∧ ∀ i : ℕ, 0 ≤ (h₀ + dyckHeight [s]) + dyckHeight (t.take i) := by
  have hs (u : List DyckStep) : dyckHeight (s :: u) = dyckHeight [s] + dyckHeight u := by
    rw [← List.singleton_append, dyckHeight_append]
  refine ⟨fun h ↦ ⟨by simpa using h 1, fun i ↦ by
      have := h (i + 1); rw [List.take_succ_cons, hs] at this; omega⟩, fun ⟨_, h⟩ i ↦ by
      cases i with | zero => simp [hh] | succ i => rw [List.take_succ_cons, hs]; have := h i; omega⟩

/-- Starting at height `h₀ ≥ 0`, `negDownCount h₀ l = 0` iff every prefix height stays `≥ 0`. -/
theorem negDownCount_eq_zero_iff_of_nonneg {h₀ : ℤ} (hh : 0 ≤ h₀) (l : List DyckStep) :
    negDownCount h₀ l = 0 ↔ ∀ i : ℕ, 0 ≤ h₀ + dyckHeight (l.take i) := by
  induction l generalizing h₀ with | nil => simp [hh] | cons s t ih =>
    rw [forall_nonneg_take_cons hh s t]; cases s
    · rw [negDownCount_cons_U, show dyckHeight [U] = 1 from rfl, ih (by omega)]
      exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩
    · rw [negDownCount_cons_D, show dyckHeight [D] = -1 from rfl]
      by_cases hh0 : h₀ = 0
      · subst hh0; simp
      · rw [ite_eq_right_iff.mpr (fun hle ↦ False.elim (hh0 (by omega))), zero_add, ih (by omega)]
        exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩

/-- Starting at height `h₀ ≤ 0`, `posUpCount h₀ l = 0` iff every prefix height stays `≤ 0`. -/
theorem posUpCount_eq_zero_iff_of_nonpos {h₀ : ℤ} (hh : h₀ ≤ 0) (l : List DyckStep) :
    posUpCount h₀ l = 0 ↔ ∀ i : ℕ, h₀ + dyckHeight (l.take i) ≤ 0 := by
  rw [← neg_neg h₀, ← negDownCount_map_flip, negDownCount_eq_zero_iff_of_nonneg (by omega)]
  exact forall_congr' fun i ↦ by rw [← List.map_take, dyckHeight_map_flip]; omega

/-- A step list is a Dyck list iff `dyckHeight l = 0` and `negDownCount 0 l = 0`. -/
theorem isDyckList_iff_negDownCount_eq_zero (l : List DyckStep) :
    IsDyckList l ↔ dyckHeight l = 0 ∧ negDownCount 0 l = 0 := by
  rw [isDyckList_def, negDownCount_eq_zero_iff_of_nonneg le_rfl]; simp

/-- A step list is a negative Dyck list iff `dyckHeight l = 0` and `posUpCount 0 l = 0`. -/
theorem isNegDyckList_iff_posUpCount_eq_zero (l : List DyckStep) :
    IsNegDyckList l ↔ dyckHeight l = 0 ∧ posUpCount 0 l = 0 := by
  rw [isNegDyckList_def, posUpCount_eq_zero_iff_of_nonpos le_rfl]; simp

/-- `IsDyckList` is invariant under `mirrorList`. -/
@[simp, grind =] theorem isDyckList_mirrorList (l : List DyckStep) :
    IsDyckList (mirrorList l) ↔ IsDyckList l := by
  simp only [isDyckList_iff_negDownCount_eq_zero, dyckHeight_mirrorList, neg_eq_zero]
  exact and_congr_right fun hl ↦ by rw [negDownCount_mirrorList_of_dyckHeight_eq_zero hl]

/-- `IsNegDyckList` is invariant under `mirrorList`. -/
@[simp, grind =] theorem isNegDyckList_mirrorList (l : List DyckStep) :
    IsNegDyckList (mirrorList l) ↔ IsNegDyckList l := by
  simp only [isNegDyckList_iff_posUpCount_eq_zero, dyckHeight_mirrorList, neg_eq_zero]
  exact and_congr_right fun hl ↦ by rw [posUpCount_mirrorList_of_dyckHeight_eq_zero hl]

/-- Flipping steps exchanges `IsDyckList` with `IsNegDyckList`. -/
@[simp, grind =] theorem isDyckList_map_flip (l : List DyckStep) :
    IsDyckList (l.map PaperLib.DyckStep.flip) ↔ IsNegDyckList l := by
  simp [isDyckList_iff_negDownCount_eq_zero, isNegDyckList_iff_posUpCount_eq_zero]

/-- Flipping steps exchanges `IsNegDyckList` with `IsDyckList`. -/
@[simp, grind =] theorem isNegDyckList_map_flip (l : List DyckStep) :
    IsNegDyckList (l.map PaperLib.DyckStep.flip) ↔ IsDyckList l := by
  simp [isDyckList_iff_negDownCount_eq_zero, isNegDyckList_iff_posUpCount_eq_zero]

/-- Reversing step order exchanges `IsDyckList` with `IsNegDyckList`. -/
@[simp, grind =] theorem isDyckList_reverse (l : List DyckStep) :
    IsDyckList l.reverse ↔ IsNegDyckList l := by
  rw [reverse_eq_map_flip_mirrorList, isDyckList_map_flip, isNegDyckList_mirrorList]

/-- Reversing step order exchanges `IsNegDyckList` with `IsDyckList`. -/
@[simp, grind =] theorem isNegDyckList_reverse (l : List DyckStep) :
    IsNegDyckList l.reverse ↔ IsDyckList l := by simpa using (isDyckList_reverse l.reverse).symm

/-- For a Dyck list `A` and `h₀ ≥ 0`, `negDownCount h₀ A = 0`. -/
theorem negDownCount_eq_zero_of_isDyckList {h₀ : ℤ} {A : List DyckStep} (hA : IsDyckList A)
    (hh : 0 ≤ h₀) : negDownCount h₀ A = 0 :=
  (negDownCount_eq_zero_iff_of_nonneg hh A).mpr fun i ↦ by
    have := ((isDyckList_def A).mp hA).2 i; omega

/-- For a Dyck list `A` and `h₀ ≥ 0`, `posUpCount h₀ A = A.count .U`. -/
theorem posUpCount_eq_count_U_of_isDyckList {h₀ : ℤ} {A : List DyckStep} (hA : IsDyckList A)
    (hh : 0 ≤ h₀) : posUpCount h₀ A = A.count U := by
  have hnegD := negDownCount_eq_zero_of_isDyckList hA hh
  rw [← negUpCount_eq_negDownCount_of_dyckHeight_eq_zero ((isDyckList_def A).mp hA).1] at hnegD
  have := posUpCount_add_negUpCount h₀ A; omega

/-- For a negative Dyck list `B` and `h₀ ≤ 0`, `posUpCount h₀ B = 0`. -/
theorem posUpCount_eq_zero_of_isNegDyckList {h₀ : ℤ} {B : List DyckStep} (hB : IsNegDyckList B)
    (hh : h₀ ≤ 0) : posUpCount h₀ B = 0 :=
  (posUpCount_eq_zero_iff_of_nonpos hh B).mpr fun i ↦ by
    have := ((isNegDyckList_def B).mp hB).2 i; omega

/-- For a negative Dyck list `B` and `h₀ ≤ 0`, `negDownCount h₀ B = B.count .D`. -/
theorem negDownCount_eq_count_D_of_isNegDyckList {h₀ : ℤ} {B : List DyckStep}
    (hB : IsNegDyckList B) (hh : h₀ ≤ 0) : negDownCount h₀ B = B.count D := by
  have hposU := posUpCount_eq_zero_of_isNegDyckList hB hh
  rw [posUpCount_eq_posDownCount_of_dyckHeight_eq_zero ((isNegDyckList_def B).mp hB).1] at hposU
  have := posDownCount_add_negDownCount h₀ B; omega

/-- The underlying list of any Mathlib `DyckWord` satisfies `IsDyckList`. -/
theorem isDyckList_toList (p : DyckWord) : IsDyckList p.toList :=
  (isDyckList_def p.toList).mpr ⟨by rw [dyckHeight_def, p.count_U_eq_count_D, sub_self],
    fun i ↦ by rw [dyckHeight_def]; have := p.count_D_le_count_U i; omega⟩

/-! ### Staircase Lattice Paths, Flaws, Mirror, and Binomial Enumeration -/
/-- Translate boolean step (`false` = East, `true` = North) into `DyckStep` (`D`, `U`). -/
def staircaseToDyckStep : Bool → DyckStep | false => D | true => U

/-- Definitional characterization of `staircaseToDyckStep`. -/
theorem staircaseToDyckStep_def (b : Bool) :
    staircaseToDyckStep b = if b then U else D := by cases b <;> rfl

/-- `staircaseToDyckStep false` equals `.D`. -/
@[simp, grind =] theorem staircaseToDyckStep_false : staircaseToDyckStep false = D := rfl

/-- `staircaseToDyckStep true` equals `.U`. -/
@[simp, grind =] theorem staircaseToDyckStep_true : staircaseToDyckStep true = U := rfl

/-- Translate `DyckStep` into staircase boolean step (`D ↦ false`, `U ↦ true`). -/
def dyckToStaircaseStep : DyckStep → Bool | D => false | U => true

/-- Definitional characterization of `dyckToStaircaseStep`. -/
theorem dyckToStaircaseStep_def (s : DyckStep) :
    dyckToStaircaseStep s = decide (s = U) := by cases s <;> rfl

/-- `dyckToStaircaseStep .D` equals `false`. -/
@[simp, grind =] theorem dyckToStaircaseStep_D : dyckToStaircaseStep D = false := rfl

/-- `dyckToStaircaseStep .U` equals `true`. -/
@[simp, grind =] theorem dyckToStaircaseStep_U : dyckToStaircaseStep U = true := rfl

/-- `dyckToStaircaseStep` is left inverse to `staircaseToDyckStep`. -/
@[simp, grind =] theorem dyckToStaircaseStep_staircaseToDyckStep (b : Bool) :
    dyckToStaircaseStep (staircaseToDyckStep b) = b := by cases b <;> rfl

/-- `staircaseToDyckStep` is left inverse to `dyckToStaircaseStep`. -/
@[simp, grind =] theorem staircaseToDyckStep_dyckToStaircaseStep (s : DyckStep) :
    staircaseToDyckStep (dyckToStaircaseStep s) = s := by cases s <;> rfl

/-- `staircaseToDyckStep` intertwines boolean negation with `PaperLib.DyckStep.flip`. -/
@[simp, grind =] theorem staircaseToDyckStep_not (b : Bool) :
    staircaseToDyckStep (!b) = PaperLib.DyckStep.flip (staircaseToDyckStep b) := by cases b <;> simp

/-- `dyckToStaircaseStep` intertwines `PaperLib.DyckStep.flip` with boolean negation. -/
@[simp, grind =] theorem dyckToStaircaseStep_flip (s : DyckStep) :
    dyckToStaircaseStep (PaperLib.DyckStep.flip s) = !(dyckToStaircaseStep s) := by
  cases s <;> simp

/-- Injectivity of `staircaseToDyckStep`. -/
theorem staircaseToDyckStep_injective : Function.Injective staircaseToDyckStep :=
  Function.LeftInverse.injective dyckToStaircaseStep_staircaseToDyckStep

/-- Injectivity of `dyckToStaircaseStep`. -/
theorem dyckToStaircaseStep_injective : Function.Injective dyckToStaircaseStep :=
  Function.LeftInverse.injective staircaseToDyckStep_dyckToStaircaseStep

/-- `.U` count under `staircaseToDyckStep` equals `true` count. -/
@[simp, grind =] theorem count_U_map_staircaseToDyckStep (l : List Bool) :
    (l.map staircaseToDyckStep).count U = l.count true := by
  induction l with | nil => rfl | cons b _ ih => cases b <;> simp [ih]

/-- `.D` count under `staircaseToDyckStep` equals `false` count. -/
@[simp, grind =] theorem count_D_map_staircaseToDyckStep (l : List Bool) :
    (l.map staircaseToDyckStep).count D = l.count false := by
  induction l with | nil => rfl | cons b _ ih => cases b <;> simp [ih]

/-- `true` count under `dyckToStaircaseStep` equals `.U` count. -/
@[simp, grind =] theorem count_true_map_dyckToStaircaseStep (l : List DyckStep) :
    (l.map dyckToStaircaseStep).count true = l.count U := by
  induction l with | nil => rfl | cons s _ ih => cases s <;> simp [ih]

/-- `false` count under `dyckToStaircaseStep` equals `.D` count. -/
@[simp, grind =] theorem count_false_map_dyckToStaircaseStep (l : List DyckStep) :
    (l.map dyckToStaircaseStep).count false = l.count D := by
  induction l with | nil => rfl | cons s _ ih => cases s <;> simp [ih]

/-- Prefix height of `P.steps.map staircaseToDyckStep` equals `y - x` at vertex `k`. -/
theorem dyckHeight_take_map_staircaseToDyckStep {n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) (k : ℕ) :
    dyckHeight ((P.steps.map staircaseToDyckStep).take k) = (P.vertex k).2 - (P.vertex k).1 := by
  rw [← List.map_take, dyckHeight_def, count_U_map_staircaseToDyckStep,
    count_D_map_staircaseToDyckStep, P.vertex_def, PaperLib.CylindricPartition.endPoint_def]; simp

/-- Lists of `2 * n` `DyckStep`s with `n` `U`-steps and `n` `D`-steps. -/
abbrev BalancedStepList (n : ℕ) : Type := {l : List DyckStep // l.count U = n ∧ l.count D = n}

/-- Equivalence between `PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)` and
`BalancedStepList n`. -/
def latticePathEquivBalancedStepList (n : ℕ) :
    PaperLib.CylindricPartition.LatticePath (0, 0) (n, n) ≃ BalancedStepList n where
  toFun P := ⟨P.steps.map staircaseToDyckStep,
    by rw [count_U_map_staircaseToDyckStep]; have := P.count_true; omega,
    by rw [count_D_map_staircaseToDyckStep]; have := P.count_false; omega⟩
  invFun l := ⟨l.val.map dyckToStaircaseStep, by
    rw [PaperLib.CylindricPartition.endPoint_def, count_false_map_dyckToStaircaseStep,
      count_true_map_dyckToStaircaseStep, l.property.1, l.property.2]; simp⟩
  left_inv P := by apply PaperLib.CylindricPartition.LatticePath.ext; simp [List.map_map,
    Function.comp_def]
  right_inv l := by apply Subtype.ext; simp [List.map_map, Function.comp_def]

/-- Forward formula for `latticePathEquivBalancedStepList`. -/
@[simp, grind =] theorem latticePathEquivBalancedStepList_apply_val (n : ℕ)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) :
    (latticePathEquivBalancedStepList n P).val = P.steps.map staircaseToDyckStep := rfl

/-- Inverse step-list formula for `latticePathEquivBalancedStepList`. -/
@[simp, grind =] theorem latticePathEquivBalancedStepList_symm_apply_steps (n : ℕ)
    (l : BalancedStepList n) :
    ((latticePathEquivBalancedStepList n).symm l).steps = l.val.map dyckToStaircaseStep := rfl

/-- `Fintype` instance on `BalancedStepList n`. -/
noncomputable instance instFintypeBalancedStepList (n : ℕ) : Fintype (BalancedStepList n) :=
  Fintype.ofEquiv _ (latticePathEquivBalancedStepList n)

private theorem balancedStepList_length {n : ℕ} (l : BalancedStepList n) : l.val.length =
    2 * n := by
  have := count_U_add_count_D l.val; rw [l.property.1, l.property.2] at this; omega

private theorem dyckHeight_take_succ_sub (l : List DyckStep) {j : ℕ} (hj : j < l.length) :
    dyckHeight (l.take (j + 1)) - dyckHeight (l.take j) = if l[j] = U then 1 else -1 := by
  rw [List.take_succ_eq_append_getElem hj, dyckHeight_append]; cases l[j] <;> simp [dyckHeight_def]

private theorem mountainGrid_vertex_eq_dyckHeight {n : ℕ} (γ : MountainGridPath n) :
    let l := List.ofFn fun i : Fin (2 * n) ↦ if γ.val.stepVec i 1 = 1 then U else D
    ∀ j (hj : j ≤ 2 * n), γ.val.vertex ⟨j, Nat.lt_succ_of_le hj⟩ 0 = (j : ℤ) ∧
      γ.val.vertex ⟨j, Nat.lt_succ_of_le hj⟩ 1 = dyckHeight (l.take j) := by
  intro l j; induction j with | zero => exact fun _ ↦ by simp [γ.property.1] | succ j ih =>
    intro hj; obtain ⟨h0, h1⟩ := ih (Nat.le_of_succ_le hj); let i : Fin (2 * n) := ⟨j, hj⟩
    have hjlt : j < l.length := by simp only [l, List.length_ofFn]; omega
    have hv0 := congrFun (γ.val.vertex_succ_eq_add_stepVec i) 0
    have hv1 := congrFun (γ.val.vertex_succ_eq_add_stepVec i) 1
    simp only [Pi.add_apply] at hv0 hv1
    rw [show i.castSucc = ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ from rfl,
      show i.succ = ⟨j + 1, Nat.lt_succ_of_le hj⟩ from rfl] at hv0 hv1
    have hs1 : γ.val.stepVec i 0 = 1 ∧
        (if l[j]'hjlt = U then (1 : ℤ) else -1) = γ.val.stepVec i 1 := by
      rcases (mem_mountainStepSet_iff.mp (γ.val.stepVec_mem i)) with hs | hs <;> simp [l, hs, i]
    rw [hv0, hv1, hs1.1, ← hs1.2, ← dyckHeight_take_succ_sub l hjlt]
    exact ⟨by omega, by omega⟩

private theorem mountainGrid_list_balanced {n : ℕ} (γ : MountainGridPath n) :
    let l := List.ofFn fun i : Fin (2 * n) ↦ if γ.val.stepVec i 1 = 1 then U else D
    l.count U = n ∧ l.count D = n := by
  intro l; have hlast := mountainGrid_vertex_eq_dyckHeight γ (2 * n) le_rfl
  rw [List.take_of_length_le List.length_ofFn.le,
    show (⟨2 * n, _⟩ : Fin (2 * n + 1)) = Fin.last (2 * n) from rfl, γ.property.2] at hlast
  have hdy : dyckHeight l = 0 := by simpa using hlast.2.symm
  have hsum := count_U_add_count_D l; rw [List.length_ofFn] at hsum; rw [dyckHeight_def] at hdy
  exact ⟨by omega, by omega⟩

private theorem mountain_stepVec_eq (l : List DyckStep) {i : ℕ} (hi : i < l.length) :
    ![((i + 1 : ℕ) : ℤ), dyckHeight (l.take (i + 1))] - ![(i : ℤ), dyckHeight (l.take i)] =
      if l[i]'hi = U then ![1, 1] else ![1, -1] := by
  have hd := dyckHeight_take_succ_sub l hi
  cases hs : l[i]'hi <;>
    (rw [hs] at hd; simp only [reduceCtorEq, ↓reduceIte] at hd ⊢; ext a; revert a
     rw [Fin.forall_fin_two]; simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_fin_one, Nat.cast_add, Nat.cast_one]; exact ⟨by omega, by omega⟩)

/-- Canonical equivalence between `MountainGridPath n` and `BalancedStepList n`. -/
def mountainGridEquivBalancedStepList (n : ℕ) : MountainGridPath n ≃ BalancedStepList n where
  toFun γ := ⟨List.ofFn fun i : Fin (2 * n) ↦
    if γ.val.stepVec i 1 = 1 then U else D, by exact mountainGrid_list_balanced γ⟩
  invFun l := ⟨⟨fun t ↦ ![(t.val : ℤ), dyckHeight (l.val.take t.val)], fun i ↦ by
      have hlen := balancedStepList_length l
      change ![((i.succ.val : ℕ) : ℤ), _] - ![(i.castSucc.val : ℤ), _] ∈ mountainStepSet
      simp only [Fin.val_succ, Fin.val_castSucc]
      rw [mountain_stepVec_eq l.val (by omega), mem_mountainStepSet_iff]; split_ifs <;> simp⟩,
    by simp, by simp only [Fin.val_last, List.take_of_length_le (balancedStepList_length l).le,
      dyckHeight_def, l.property.1, l.property.2, sub_self]; rfl⟩
  left_inv γ := Subtype.ext (LatticeStepPath.ext_start_stepVec γ.property.1.symm fun i ↦ by
    dsimp only [LatticeStepPath.stepVec]; simp only [Fin.val_succ, Fin.val_castSucc]
    rw [mountain_stepVec_eq _ (by simp)]
    simp only [List.getElem_ofFn, Fin.eta, ← LatticeStepPath.stepVec_def]
    rcases (mem_mountainStepSet_iff.mp (γ.val.stepVec_mem i)) with hs | hs <;> simp [hs])
  right_inv l := Subtype.ext (List.ext_getElem (by simp [balancedStepList_length l])
    fun j _ hj₂ ↦ by
      dsimp only; rw [List.getElem_ofFn, LatticeStepPath.stepVec_def]; dsimp only
      simp only [Fin.val_succ, Fin.val_castSucc]; simp_rw [mountain_stepVec_eq l.val hj₂]
      cases l.val[j]'hj₂ <;> simp)

/-- Forward step-list formula for `mountainGridEquivBalancedStepList`. -/
@[simp, grind =] theorem mountainGridEquivBalancedStepList_apply_val (n : ℕ)
    (γ : MountainGridPath n) : (mountainGridEquivBalancedStepList n γ).val =
      List.ofFn fun i : Fin (2 * n) ↦ if γ.val.stepVec i 1 = 1 then U else D := rfl

/-- Inverse vertex formula for `mountainGridEquivBalancedStepList`. -/
@[simp, grind =] theorem mountainGridEquivBalancedStepList_symm_apply_vertex (n : ℕ)
    (l : BalancedStepList n) (t : Fin (2 * n + 1)) :
    ((mountainGridEquivBalancedStepList n).symm l).val.vertex t =
      ![(t.val : ℤ), dyckHeight (l.val.take t.val)] := rfl

/-- `Fintype` instance on `MountainGridPath n`. -/
noncomputable instance instFintypeMountainGridPath (n : ℕ) : Fintype (MountainGridPath n) :=
  Fintype.ofEquiv _ (mountainGridEquivBalancedStepList n).symm

/-- Equivalence between `PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)` and
`MountainGridPath n`. -/
def staircaseEquivMountain (n : ℕ) :
    PaperLib.CylindricPartition.LatticePath (0, 0) (n, n) ≃ MountainGridPath n :=
  (latticePathEquivBalancedStepList n).trans (mountainGridEquivBalancedStepList n).symm

/-- Definitional characterization of `staircaseEquivMountain`. -/
theorem staircaseEquivMountain_def (n : ℕ) :
    staircaseEquivMountain n =
      (latticePathEquivBalancedStepList n).trans (mountainGridEquivBalancedStepList n).symm := rfl

/-- Vertex formula for `staircaseEquivMountain`. -/
@[simp, grind =] theorem staircaseEquivMountain_apply_vertex (n : ℕ)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) (t : Fin (2 * n + 1)) :
    (staircaseEquivMountain n P).val.vertex t =
      ![(t.val : ℤ), (P.vertex t.val).2 - (P.vertex t.val).1] := by
  simp [staircaseEquivMountain_def, dyckHeight_take_map_staircaseToDyckStep]

/-- Number of flaws along `P`: North steps `(0, 1)` starting with `y ≥ x`. -/
def staircaseFlaws {n : ℕ} (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) : ℕ :=
  posUpCount 0 (P.steps.map staircaseToDyckStep)

/-- Definitional characterization of `staircaseFlaws`. -/
theorem staircaseFlaws_def {n : ℕ} (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) :
    staircaseFlaws P = posUpCount 0 (P.steps.map staircaseToDyckStep) := rfl

/-- Number of East steps `(1, 0)` along `P` starting strictly above the diagonal (`y > x`). -/
def staircaseRightAbove {n : ℕ} (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) : ℕ :=
  posDownCount 0 (P.steps.map staircaseToDyckStep)

/-- Definitional characterization of `staircaseRightAbove`. -/
theorem staircaseRightAbove_def {n : ℕ} (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n,
    n)) :
    staircaseRightAbove P = posDownCount 0 (P.steps.map staircaseToDyckStep) := rfl

/-- Number of North steps `(0, 1)` along `P` starting strictly below the diagonal (`y < x`). -/
def staircaseUpBelow {n : ℕ} (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) : ℕ :=
  negUpCount 0 (P.steps.map staircaseToDyckStep)

/-- Definitional characterization of `staircaseUpBelow`. -/
theorem staircaseUpBelow_def {n : ℕ} (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) :
    staircaseUpBelow P = negUpCount 0 (P.steps.map staircaseToDyckStep) := rfl

/-- Number of East steps `(1, 0)` along `P` starting weakly below the diagonal (`y ≤ x`). -/
def staircaseRightBelow {n : ℕ} (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) : ℕ :=
  negDownCount 0 (P.steps.map staircaseToDyckStep)

/-- Definitional characterization of `staircaseRightBelow`. -/
theorem staircaseRightBelow_def {n : ℕ} (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n,
    n)) :
    staircaseRightBelow P = negDownCount 0 (P.steps.map staircaseToDyckStep) := rfl

private theorem dyckHeight_map_staircaseToDyckStep {n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) :
    dyckHeight (P.steps.map staircaseToDyckStep) = 0 := by
  rw [dyckHeight_def, count_U_map_staircaseToDyckStep, count_D_map_staircaseToDyckStep]
  have := P.count_false; have := P.count_true; omega

/-- On a balanced path from `(0, 0)` to `(n, n)`, `staircaseFlaws P = staircaseRightAbove P`. -/
theorem staircaseFlaws_eq_staircaseRightAbove {n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) :
    staircaseFlaws P = staircaseRightAbove P :=
  posUpCount_eq_posDownCount_of_dyckHeight_eq_zero (dyckHeight_map_staircaseToDyckStep P)

/-- On a balanced path from `(0, 0)` to `(n, n)`, `staircaseUpBelow P = staircaseRightBelow P`. -/
theorem staircaseUpBelow_eq_staircaseRightBelow {n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) :
    staircaseUpBelow P = staircaseRightBelow P :=
  negUpCount_eq_negDownCount_of_dyckHeight_eq_zero (dyckHeight_map_staircaseToDyckStep P)

/-- Total North-step partition: `staircaseFlaws P + staircaseUpBelow P = n`. -/
theorem staircaseFlaws_add_staircaseUpBelow {n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) :
    staircaseFlaws P + staircaseUpBelow P = n := by
  rw [staircaseFlaws_def, staircaseUpBelow_def, posUpCount_add_negUpCount,
    count_U_map_staircaseToDyckStep]; have := P.count_true; omega

/-- A balanced path from `(0, 0)` to `(n, n)` has at most `n` flaws. -/
theorem staircaseFlaws_le {n : ℕ} (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) :
    staircaseFlaws P ≤ n := by have := staircaseFlaws_add_staircaseUpBelow P; omega

private theorem step_eq_true_iff_vertex_succ {m n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (m, n)) {k : ℕ} (hk : k < P.steps.length) :
    P.steps[k]'hk = true ↔ P.vertex (k + 1) = ((P.vertex k).1, (P.vertex k).2 + 1) := by
  have hv := P.vertex_succ hk; cases hb : P.steps[k]'hk
  · rw [hb, PaperLib.CylindricPartition.stepDelta_false] at hv; rw [hv]
    exact ⟨Bool.noConfusion, fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega⟩
  · rw [hb, PaperLib.CylindricPartition.stepDelta_true] at hv; exact ⟨fun _ ↦ hv, fun _ ↦ rfl⟩

/-- Finset characterization of `staircaseFlaws P`: North steps `(0, 1)` starting with `y ≥ x`. -/
theorem staircaseFlaws_eq_card_filter {n : ℕ} (P : PaperLib.CylindricPartition.LatticePath (0,
    0) (n, n)) :
    staircaseFlaws P = #{i : Fin (2 * n) |
      P.vertex (i.val + 1) = ((P.vertex i.val).1, (P.vertex i.val).2 + 1) ∧
        (P.vertex i.val).1 ≤ (P.vertex i.val).2} := by
  have hlen : (P.steps.map staircaseToDyckStep).length = 2 * n := by
    rw [List.length_map]; have := P.length_eq; omega
  rw [staircaseFlaws_def, posUpCount_eq_card_filter]
  refine Finset.card_bij (fun i _ ↦ Fin.cast hlen i) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ (Fin.cast_inj hlen).mp h) fun j hj ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast, zero_add] at hi ⊢
    have := dyckHeight_take_map_staircaseToDyckStep P i.val
    exact ⟨(step_eq_true_iff_vertex_succ P (by simpa using i.isLt)).mp
      (staircaseToDyckStep_injective (by simpa using hi.1)), by omega⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjL : j.val < P.steps.length := by have := P.length_eq; omega
    have hs : P.steps[j.val]'hjL = true := (step_eq_true_iff_vertex_succ P hjL).mpr hj.1
    have hdy : 0 ≤ 0 + dyckHeight ((P.steps.map staircaseToDyckStep).take j.val) := by
      rw [dyckHeight_take_map_staircaseToDyckStep]; omega
    exact ⟨Fin.cast hlen.symm j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [hs], by simpa using hdy⟩, by simp⟩

/-- Subdiagonal Dyck condition on a staircase path: every vertex `(x, y)` satisfies `y ≤ x`. -/
def IsStaircaseDyck {n : ℕ} (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) : Prop :=
  ∀ k : ℕ, (P.vertex k).2 ≤ (P.vertex k).1

/-- Definitional characterization of `IsStaircaseDyck`. -/
theorem isStaircaseDyck_def {n : ℕ} (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) :
    IsStaircaseDyck P ↔ ∀ k : ℕ, (P.vertex k).2 ≤ (P.vertex k).1 := Iff.rfl

/-- `IsStaircaseDyck P` holds iff `P.steps.map staircaseToDyckStep` is a negative Dyck list. -/
theorem isStaircaseDyck_iff_isNegDyckList {n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) :
    IsStaircaseDyck P ↔ IsNegDyckList (P.steps.map staircaseToDyckStep) := by
  rw [isStaircaseDyck_def, isNegDyckList_def, dyckHeight_map_staircaseToDyckStep P]
  simp only [true_and]; exact forall_congr' fun k ↦ by
    rw [dyckHeight_take_map_staircaseToDyckStep]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- A staircase path from `(0, 0)` to `(n, n)` is subdiagonal Dyck iff its flaw count is `0`. -/
theorem isStaircaseDyck_iff_flaws_eq_zero {n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) :
    IsStaircaseDyck P ↔ staircaseFlaws P = 0 := by
  rw [isStaircaseDyck_iff_isNegDyckList, isNegDyckList_iff_posUpCount_eq_zero, staircaseFlaws_def]
  simp [dyckHeight_map_staircaseToDyckStep P]

private theorem dyckWord_to_staircase_endPoint {n : ℕ} (p : {p : DyckWord // p.semilength = n}) :
    PaperLib.CylindricPartition.endPoint (0, 0)
      ((p.val.toList.map PaperLib.DyckStep.flip).map dyckToStaircaseStep) = ((n : ℤ), (n : ℤ)) := by
  rw [PaperLib.CylindricPartition.endPoint_def, count_false_map_dyckToStaircaseStep,
    count_true_map_dyckToStaircaseStep, count_D_map_flip, count_U_map_flip,
    ← p.val.count_U_eq_count_D, show p.val.toList.count U = n from p.property]; simp

/-- Canonical equivalence between subdiagonal Dyck paths from `(0, 0)` to `(n, n)` and Mathlib
`DyckWord`s of semilength `n`. -/
def staircaseDyckEquivDyckWord (n : ℕ) :
    {P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n) // IsStaircaseDyck P} ≃
      {p : DyckWord // p.semilength = n} where
  toFun P :=
    let hdy := (isDyckList_map_flip _).mpr ((isStaircaseDyck_iff_isNegDyckList P.val).mp P.property)
    ⟨⟨(P.val.steps.map staircaseToDyckStep).map PaperLib.DyckStep.flip,
      by have h0 := ((isDyckList_def _).mp hdy).1; rw [dyckHeight_def] at h0; omega,
      fun i ↦ by have hi := ((isDyckList_def _).mp hdy).2 i; rw [dyckHeight_def] at hi; omega⟩,
      by change ((P.val.steps.map staircaseToDyckStep).map PaperLib.DyckStep.flip).count U = n
         simp only [count_U_map_flip, count_D_map_staircaseToDyckStep]
         have := P.val.count_false; omega⟩
  invFun p := ⟨⟨(p.val.toList.map PaperLib.DyckStep.flip).map dyckToStaircaseStep,
    by exact dyckWord_to_staircase_endPoint p⟩, by
      rw [isStaircaseDyck_iff_isNegDyckList, List.map_map]
      simpa [Function.comp_def, isNegDyckList_map_flip] using isDyckList_toList p.val⟩
  left_inv P := Subtype.ext (PaperLib.CylindricPartition.LatticePath.ext (by
    dsimp only; simp [List.map_map, Function.comp_def]))
  right_inv p := Subtype.ext (DyckWord.ext (by dsimp only; simp [List.map_map, Function.comp_def]))

/-- Forward step-list formula for `staircaseDyckEquivDyckWord`. -/
@[simp, grind =] theorem staircaseDyckEquivDyckWord_apply_toList (n : ℕ)
    (P : {P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n) // IsStaircaseDyck P}) :
    ((staircaseDyckEquivDyckWord n P).val : DyckWord).toList =
      (P.val.steps.map staircaseToDyckStep).map PaperLib.DyckStep.flip := rfl

/-- Inverse step-list formula for `staircaseDyckEquivDyckWord`. -/
@[simp, grind =] theorem staircaseDyckEquivDyckWord_symm_apply_steps (n : ℕ)
    (p : {p : DyckWord // p.semilength = n}) :
    ((staircaseDyckEquivDyckWord n).symm p).val.steps =
      (p.val.toList.map PaperLib.DyckStep.flip).map dyckToStaircaseStep := rfl

private theorem mirrorPath_endPoint {n : ℕ} (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n,
    n)) :
    PaperLib.CylindricPartition.endPoint (0, 0) (P.steps.reverse.map (!·)) =
      ((n : ℤ), (n : ℤ)) := by
  have hm (b : Bool) (l : List Bool) : (l.map (!·)).count b = l.count (!b) := by
    induction l with | nil => rfl | cons x _ ih => cases b <;> cases x <;> simp [ih]
  have := P.count_false; have := P.count_true
  simp only [PaperLib.CylindricPartition.endPoint_def, hm, Bool.not_false, Bool.not_true,
    List.count_reverse]
  ext <;> dsimp only <;> omega

/-- Mirror involution on balanced lattice paths: reverses steps and exchanges `false ↔ true`. -/
def mirrorPath {n : ℕ} (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) :
    PaperLib.CylindricPartition.LatticePath (0, 0) (n, n) where
  steps := P.steps.reverse.map (!·)
  endPoint_eq := by exact mirrorPath_endPoint P

/-- Step-list formula for `mirrorPath`. -/
@[simp, grind =] theorem mirrorPath_steps {n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) :
    (mirrorPath P).steps = P.steps.reverse.map (!·) := rfl

/-- Applying `mirrorPath` twice recovers `P`. -/
@[simp, grind =] theorem mirrorPath_mirrorPath {n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) : mirrorPath (mirrorPath P) =
      P := by
  apply PaperLib.CylindricPartition.LatticePath.ext
  simp only [mirrorPath_steps, List.map_reverse, List.reverse_reverse, List.map_map]
  rw [show (!·) ∘ (!·) = _root_.id from funext Bool.not_not, List.map_id]

/-- `mirrorPath` is an involution. -/
theorem mirrorPath_involutive (n : ℕ) : Function.Involutive (@mirrorPath n) := mirrorPath_mirrorPath

/-- `mirrorPath` is injective. -/
theorem mirrorPath_injective (n : ℕ) : Function.Injective (@mirrorPath n) :=
  (mirrorPath_involutive n).injective

private theorem map_staircaseToDyckStep_mirrorPath {n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) :
    (mirrorPath P).steps.map staircaseToDyckStep =
      mirrorList (P.steps.map staircaseToDyckStep) := by
  simp only [mirrorPath_steps, mirrorList_def, List.map_reverse, List.map_map]
  congr 1; exact List.map_congr_left fun b _ ↦ staircaseToDyckStep_not b

/-- Mirror reversal preserves `staircaseFlaws`. -/
@[simp, grind =] theorem staircaseFlaws_mirrorPath {n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) :
    staircaseFlaws (mirrorPath P) = staircaseFlaws P := by
  rw [staircaseFlaws_def, map_staircaseToDyckStep_mirrorPath]
  exact posUpCount_mirrorList_of_dyckHeight_eq_zero (dyckHeight_map_staircaseToDyckStep P)

/-- Mirror reversal preserves `staircaseRightAbove`. -/
@[simp, grind =] theorem staircaseRightAbove_mirrorPath {n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) :
    staircaseRightAbove (mirrorPath P) = staircaseRightAbove P := by
  rw [staircaseRightAbove_def, map_staircaseToDyckStep_mirrorPath]
  exact posDownCount_mirrorList_of_dyckHeight_eq_zero (dyckHeight_map_staircaseToDyckStep P)

/-- Mirror reversal preserves `staircaseUpBelow`. -/
@[simp, grind =] theorem staircaseUpBelow_mirrorPath {n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) :
    staircaseUpBelow (mirrorPath P) = staircaseUpBelow P := by
  rw [staircaseUpBelow_def, map_staircaseToDyckStep_mirrorPath]
  exact negUpCount_mirrorList_of_dyckHeight_eq_zero (dyckHeight_map_staircaseToDyckStep P)

/-- Mirror reversal preserves `staircaseRightBelow`. -/
@[simp, grind =] theorem staircaseRightBelow_mirrorPath {n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) :
    staircaseRightBelow (mirrorPath P) = staircaseRightBelow P := by
  rw [staircaseRightBelow_def, map_staircaseToDyckStep_mirrorPath]
  exact negDownCount_mirrorList_of_dyckHeight_eq_zero (dyckHeight_map_staircaseToDyckStep P)

/-- Slice of balanced staircase paths from `(0, 0)` to `(n, n)` having exactly `k` flaws. -/
abbrev FlawSlice (n k : ℕ) : Type :=
  {P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n) // staircaseFlaws P = k}

/-- Mirror involution restricted to each flaw slice `FlawSlice n k`. -/
def mirrorSliceEquiv (n k : ℕ) : FlawSlice n k ≃ FlawSlice n k where
  toFun P := ⟨mirrorPath P.val, by rw [staircaseFlaws_mirrorPath, P.property]⟩
  invFun P := ⟨mirrorPath P.val, by rw [staircaseFlaws_mirrorPath, P.property]⟩
  left_inv P := Subtype.ext (mirrorPath_mirrorPath P.val)
  right_inv P := Subtype.ext (mirrorPath_mirrorPath P.val)

/-- Underlying path of `mirrorSliceEquiv n k P` equals `mirrorPath P.1`. -/
@[simp, grind =] theorem coe_mirrorSliceEquiv_apply (n k : ℕ) (P : FlawSlice n k) :
    (mirrorSliceEquiv n k P).val = mirrorPath P.val := rfl

/-- `mirrorSliceEquiv n k` is self-inverse. -/
@[simp] theorem mirrorSliceEquiv_symm (n k : ℕ) :
    (mirrorSliceEquiv n k).symm = mirrorSliceEquiv n k := rfl

private theorem count_false_list_eq {k : ℕ} {l : List Bool} (hl : l.length = k) :
    l.count false = #{i : Fin k | l[i.val]'(hl ▸ i.isLt) = false} := by
  subst hl; induction l with | nil => simp | cons b t ih =>
    rw [Finset.card_filter]
    change _ = ∑ i : Fin (t.length + 1), if (b :: t)[i.val] = false then 1 else 0
    rw [Fin.sum_univ_succ, show (∑ i : Fin t.length, _) = #{i : Fin t.length | t[i.val] = false}
      from by rw [Finset.card_filter]; rfl, ← ih]; cases b <;> simp [Nat.add_comm]

/-- Number of East–North lattice paths from `(0, 0)` to `(m, n)` equals `(m + n).choose m`. -/
theorem card_latticePath_eq_choose (m n : ℕ) :
    Fintype.card (PaperLib.CylindricPartition.LatticePath (0, 0) (m, n)) = (m + n).choose m := by
  let f (s : Finset (Fin (m + n))) := List.ofFn fun i : Fin (m + n) ↦ decide (i ∉ s)
  let e : PaperLib.CylindricPartition.LatticePath (0, 0) (m, n) ≃
      ((Finset.univ : Finset (Fin (m + n))).powersetCard m) :=
    { toFun := fun P ↦ ⟨Finset.univ.filter fun i : Fin (m + n) ↦
          P.steps[i.val]'(by have := P.length_eq; omega) = false,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (count_false_list_eq
          (by have := P.length_eq; omega)).symm.trans (by have := P.count_false; omega)⟩⟩
      invFun := fun s ↦ ⟨f s.val, by
        have hcf : (f s.val).count false = m := (count_false_list_eq List.length_ofFn).trans
          (by simpa [f] using (Finset.mem_powersetCard.mp s.property).2)
        have hc := PaperLib.CylindricPartition.count_false_add_count_true (f s.val)
        rw [List.length_ofFn, hcf] at hc
        rw [PaperLib.CylindricPartition.endPoint_def, hcf, show (f s.val).count true =
          n by omega]; simp⟩
      left_inv := fun P ↦ PaperLib.CylindricPartition.LatticePath.ext (List.ext_getElem
        (by have := P.length_eq; simp [f]; omega) fun j _ hj₂ ↦ by
          simp only [f, List.getElem_ofFn, Finset.mem_filter, Finset.mem_univ, true_and]
          cases P.steps[j]'hj₂ <;> simp)
      right_inv := fun s ↦ by apply Subtype.ext; ext i; simp [f] }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]; simp

/-- Number of balanced East–North paths from `(0, 0)` to `(n, n)` equals `(2 * n).choose n`. -/
theorem card_latticePath_diag (n : ℕ) :
    Fintype.card (PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) = (2 * n).choose n := by
  rw [card_latticePath_eq_choose, two_mul]

/-- Number of balanced East–North paths from `(0, 0)` to `(n, n)` equals `Nat.centralBinom n`. -/
theorem card_latticePath_diag_eq_centralBinom (n : ℕ) :
    Fintype.card (PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) = Nat.centralBinom n := by
  rw [card_latticePath_diag, Nat.centralBinom_eq_two_mul_choose]

/-- Number of `BalancedStepList n` elements equals `(2 * n).choose n`. -/
theorem card_balancedStepList (n : ℕ) :
    Fintype.card (BalancedStepList n) = (2 * n).choose n := by
  rw [← Fintype.card_congr (latticePathEquivBalancedStepList n), card_latticePath_diag]

/-- Number of `MountainGridPath n` elements equals `(2 * n).choose n`. -/
theorem card_mountainGridPath (n : ℕ) :
    Fintype.card (MountainGridPath n) = (2 * n).choose n := by
  rw [← Fintype.card_congr (staircaseEquivMountain n), card_latticePath_diag]

/-! ### Non-Vacuity and Separation Witnesses -/
/-- Witness of a balanced staircase path on `n = 3` fixed by `mirrorPath` with `2` flaws. -/
theorem exists_mirrorPath_eq_self :
    ∃ P : PaperLib.CylindricPartition.LatticePath (0, 0) (3, 3), mirrorPath P = P ∧
      staircaseFlaws P = 2 :=
  ⟨⟨[true, false, false, true, true, false], by decide⟩,
    by apply PaperLib.CylindricPartition.LatticePath.ext; decide,
      by rw [staircaseFlaws_def]; decide⟩

/-- Witness of a balanced staircase path on `n = 3` with `mirrorPath P ≠ P` and `1` flaw. -/
theorem exists_mirrorPath_ne_self :
    ∃ P : PaperLib.CylindricPartition.LatticePath (0, 0) (3, 3), mirrorPath P ≠ P ∧
      staircaseFlaws P = 1 :=
  ⟨⟨[true, false, false, false, true, true], by decide⟩,
    fun h ↦ by
      have hs := congrArg PaperLib.CylindricPartition.LatticePath.steps h
      revert hs; decide,
    by rw [staircaseFlaws_def]; decide⟩

/-- Witness of a subdiagonal Dyck path on `n = 3` (`E, E, E, N, N, N`). -/
theorem exists_isStaircaseDyck_three :
    ∃ P : PaperLib.CylindricPartition.LatticePath (0, 0) (3, 3), IsStaircaseDyck P :=
  ⟨⟨[false, false, false, true, true, true], by decide⟩,
    by rw [isStaircaseDyck_iff_flaws_eq_zero, staircaseFlaws_def]; decide⟩

/-- Witness of a balanced staircase path on `n = 3` failing `IsStaircaseDyck`. -/
theorem exists_not_isStaircaseDyck_three :
    ∃ P : PaperLib.CylindricPartition.LatticePath (0, 0) (3, 3), ¬ IsStaircaseDyck P :=
  exists_mirrorPath_ne_self.elim fun P ⟨_, hfl⟩ ↦
    ⟨P, fun h ↦ by rw [isStaircaseDyck_iff_flaws_eq_zero] at h; omega⟩

end Combinatorics
