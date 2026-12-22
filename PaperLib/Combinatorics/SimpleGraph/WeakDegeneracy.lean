module

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy

import Mathlib.Algebra.BigOperators.Fin

/-!
# Weak Degeneracy of Simple Graphs

This module develops weak degeneracy of simple graphs (`SimpleGraph V`), introduced by Bernshteyn
and Lee as a coloring-motivated relaxation of graph degeneracy. From single-vertex `Delete`
(`deleteFuncZ`, `IsLegalDelete`, `deleteNext`) and `DeleteSave` (`deleteSaveFuncZ`,
`IsLegalDeleteSave`, `deleteSaveNext`) operations, we define inductive `f`-degeneracy
(`IsFDegenerate`) and weak `f`-degeneracy (`IsWeaklyFDegenerate`), prove monotonicity, subgraph,
and isomorphism closure, establish equivalence of constant-threshold `IsFDegenerate` with
`IsDegenerate`, and develop `weakDegeneracy`. We formalize the explicit removal-sequence trace
(`weakStepVal`, `IsWeakRemovalSchedule`) and its equivalence with `IsWeaklyFDegenerate`,
double-counting and degree-accounting identities (`saveIndicator`, `savedCount`), independent-set
prefix deletion, disjoint fiberwise elimination on product types, `(⊤ : SimpleGraph V)` weak
degeneracy `Nat.card V - 1`, and the `3`-regular strict-gap witness $K_{3,3}$
(`weakDegeneracy = 2 < 3 = degeneracy`).

## Main declarations

- `SimpleGraph.deleteFuncZ`, `SimpleGraph.IsLegalDelete`, `SimpleGraph.deleteNext`,
  `SimpleGraph.deleteSaveFuncZ`, `SimpleGraph.IsLegalDeleteSave`, `SimpleGraph.deleteSaveNext`
- `SimpleGraph.IsFDegenerate`, `SimpleGraph.IsWeaklyFDegenerate`,
  `SimpleGraph.IsWeaklyDegenerate`, `SimpleGraph.weakDegeneracy`,
  `SimpleGraph.isFDegenerate_iff_exists_equiv_fin`,
  `SimpleGraph.isFDegenerate_const_iff_isDegenerate`, `SimpleGraph.weakDegeneracy_le_degeneracy`
- `SimpleGraph.weakStepVal`, `SimpleGraph.IsWeakRemovalSchedule`,
  `SimpleGraph.isWeaklyFDegenerate_iff_exists_weakRemovalSchedule`, `SimpleGraph.saveIndicator`,
  `SimpleGraph.savedCount`, `SimpleGraph.sum_saveIndicator_eq_sum_savedCount`,
  `SimpleGraph.card_earlierNeighborFinset_eq_sub_add_savedCount`
- `SimpleGraph.isWeaklyFDegenerate_of_isIndepSet`,
  `SimpleGraph.isWeaklyFDegenerate_of_disjoint_copies`,
  `SimpleGraph.weakDegeneracy_top_of_finite`,
  `SimpleGraph.weakDegeneracy_completeBipartiteGraph_fin_three`

## References

* Yuxuan Yang, *Weak degeneracy of regular graphs*, arXiv:2309.12670 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

universe u v

/-! ### Delete and DeleteSave Operations -/

section DeleteOps
variable {V : Type u}

/-- Signed residual function on `({u}ᶜ : Set V)` produced by `Delete(G, f, u)`. -/
def deleteFuncZ (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) (u : V)
    (v : ({u}ᶜ : Set V)) : ℤ := if G.Adj u v.val then (f v.val : ℤ) - 1 else (f v.val : ℤ)

/-- Definitional expansion of `SimpleGraph.deleteFuncZ`. -/
theorem deleteFuncZ_def (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) (u : V)
    (v : ({u}ᶜ : Set V)) :
    G.deleteFuncZ f u v = if G.Adj u v.val then (f v.val : ℤ) - 1 else (f v.val : ℤ) := rfl

@[simp, grind =] theorem deleteFuncZ_apply (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ)
    (u : V) (v : ({u}ᶜ : Set V)) :
    G.deleteFuncZ f u v = if G.Adj u v.val then (f v.val : ℤ) - 1 else (f v.val : ℤ) := rfl

/-- `Delete(G, f, u)` is legal if every neighbor `v` of `u` in `G` satisfies `1 ≤ f v`. -/
def IsLegalDelete (G : SimpleGraph V) (f : V → ℕ) (u : V) : Prop := ∀ ⦃v : V⦄, G.Adj u v → 1 ≤ f v

/-- Definitional expansion of `SimpleGraph.IsLegalDelete`. -/
theorem isLegalDelete_def (G : SimpleGraph V) (f : V → ℕ) (u : V) :
    G.IsLegalDelete f u = ∀ ⦃v : V⦄, G.Adj u v → 1 ≤ f v := rfl

/-- Characterization of `SimpleGraph.IsLegalDelete`. -/
theorem isLegalDelete_iff {G : SimpleGraph V} {f : V → ℕ} {u : V} :
    G.IsLegalDelete f u ↔ ∀ ⦃v : V⦄, G.Adj u v → 1 ≤ f v := Iff.rfl

/-- `Delete(G, f, u)` is legal iff `G.deleteFuncZ f u` is nonnegative on `({u}ᶜ : Set V)`. -/
theorem isLegalDelete_iff_deleteFuncZ_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → ℕ} {u : V} : G.IsLegalDelete f u ↔ ∀ v : ({u}ᶜ : Set V), 0 ≤ G.deleteFuncZ f u v := by
  refine ⟨fun h v ↦ ?_, fun h v hadj ↦ ?_⟩
  · simp only [deleteFuncZ_apply]; split_ifs with hadj
    · have := h hadj; omega
    · exact Nat.cast_nonneg _
  · have hnonneg := h ⟨v, hadj.ne'⟩
    simp only [deleteFuncZ_apply, hadj, ↓reduceIte] at hnonneg; omega

/-- Residual `ℕ`-valued threshold function on `({u}ᶜ : Set V)` after `Delete(G, f, u)`. -/
noncomputable def deleteNext (G : SimpleGraph V) (f : V → ℕ) (u : V) (v : ({u}ᶜ : Set V)) : ℕ := by
  classical exact if G.Adj u v.val then f v.val - 1 else f v.val

/-- Definitional expansion of `SimpleGraph.deleteNext`. -/
theorem deleteNext_def (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) (u : V)
    (v : ({u}ᶜ : Set V)) : G.deleteNext f u v = if G.Adj u v.val then f v.val - 1 else f v.val := by
  unfold deleteNext; split_ifs <;> rfl

@[simp, grind =] theorem deleteNext_of_adj {G : SimpleGraph V} {f : V → ℕ} {u : V}
    {v : ({u}ᶜ : Set V)} (h : G.Adj u v.val) : G.deleteNext f u v = f v.val - 1 := by
  classical simp [deleteNext_def, h]

@[simp, grind =] theorem deleteNext_of_not_adj {G : SimpleGraph V} {f : V → ℕ} {u : V}
    {v : ({u}ᶜ : Set V)} (h : ¬ G.Adj u v.val) : G.deleteNext f u v = f v.val := by
  classical simp [deleteNext_def, h]

/-- Under a legal `Delete(G, f, u)`, `(G.deleteNext f u v : ℤ) = G.deleteFuncZ f u v`. -/
theorem natCast_deleteNext_eq_deleteFuncZ {G : SimpleGraph V} [DecidableRel G.Adj] {f : V → ℕ}
    {u : V} (hleg : G.IsLegalDelete f u) (v : ({u}ᶜ : Set V)) :
    (G.deleteNext f u v : ℤ) = G.deleteFuncZ f u v := by
  by_cases hadj : G.Adj u v.val <;> [simp [hadj, hleg hadj]; simp [hadj]]

/-- Signed residual function on `({u}ᶜ : Set V)` produced by `DeleteSave(G, f, u, w)`. -/
def deleteSaveFuncZ (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] (f : V → ℕ)
    (u w : V) (v : ({u}ᶜ : Set V)) : ℤ :=
  if G.Adj u v.val ∧ v.val ≠ w then (f v.val : ℤ) - 1 else (f v.val : ℤ)

/-- Definitional expansion of `SimpleGraph.deleteSaveFuncZ`. -/
theorem deleteSaveFuncZ_def (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] (f : V → ℕ)
    (u w : V) (v : ({u}ᶜ : Set V)) : G.deleteSaveFuncZ f u w v =
      if G.Adj u v.val ∧ v.val ≠ w then (f v.val : ℤ) - 1 else (f v.val : ℤ) := rfl

@[simp, grind =] theorem deleteSaveFuncZ_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (f : V → ℕ) (u w : V) (v : ({u}ᶜ : Set V)) : G.deleteSaveFuncZ f u w v =
      if G.Adj u v.val ∧ v.val ≠ w then (f v.val : ℤ) - 1 else (f v.val : ℤ) := rfl

/-- `DeleteSave(G, f, u, w)` is legal if `G.Adj u w`, `f w < f u`, and `1 ≤ f v` for neighbors
`v ≠ w` of `u`. -/
def IsLegalDeleteSave (G : SimpleGraph V) (f : V → ℕ) (u w : V) : Prop :=
  G.Adj u w ∧ f w < f u ∧ ∀ ⦃v : V⦄, G.Adj u v → v ≠ w → 1 ≤ f v

/-- Definitional expansion of `SimpleGraph.IsLegalDeleteSave`. -/
theorem isLegalDeleteSave_def (G : SimpleGraph V) (f : V → ℕ) (u w : V) :
    G.IsLegalDeleteSave f u w =
      (G.Adj u w ∧ f w < f u ∧ ∀ ⦃v : V⦄, G.Adj u v → v ≠ w → 1 ≤ f v) := rfl

/-- Characterization of `SimpleGraph.IsLegalDeleteSave`. -/
theorem isLegalDeleteSave_iff {G : SimpleGraph V} {f : V → ℕ} {u w : V} :
    G.IsLegalDeleteSave f u w ↔
      G.Adj u w ∧ f w < f u ∧ ∀ ⦃v : V⦄, G.Adj u v → v ≠ w → 1 ≤ f v := Iff.rfl

/-- `DeleteSave(G, f, u, w)` is legal iff `G.Adj u w`, `f w < f u`, and `G.deleteSaveFuncZ f u w`
is nonnegative on `({u}ᶜ : Set V)`. -/
theorem isLegalDeleteSave_iff_deleteSaveFuncZ_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq V] {f : V → ℕ} {u w : V} : G.IsLegalDeleteSave f u w ↔
      G.Adj u w ∧ f w < f u ∧ ∀ v : ({u}ᶜ : Set V), 0 ≤ G.deleteSaveFuncZ f u w v := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h v ↦ ?_, fun h v hadj hvw ↦ ?_⟩
  · simp only [deleteSaveFuncZ_apply]; split_ifs with hc
    · have := h hc.1 hc.2; omega
    · exact Nat.cast_nonneg _
  · have hnonneg := h ⟨v, hadj.ne'⟩
    simp only [deleteSaveFuncZ_apply, hadj, ne_eq, hvw, not_false_eq_true, and_self,
      ↓reduceIte] at hnonneg; omega

/-- Residual `ℕ`-valued threshold function on `({u}ᶜ : Set V)` after `DeleteSave(G, f, u, w)`. -/
noncomputable def deleteSaveNext (G : SimpleGraph V) (f : V → ℕ) (u w : V)
    (v : ({u}ᶜ : Set V)) : ℕ := by
  classical exact if G.Adj u v.val ∧ v.val ≠ w then f v.val - 1 else f v.val

/-- Definitional expansion of `SimpleGraph.deleteSaveNext`. -/
theorem deleteSaveNext_def (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] (f : V → ℕ)
    (u w : V) (v : ({u}ᶜ : Set V)) :
    G.deleteSaveNext f u w v = if G.Adj u v.val ∧ v.val ≠ w then f v.val - 1 else f v.val := by
  unfold deleteSaveNext; split_ifs <;> rfl

@[simp, grind =] theorem deleteSaveNext_saved {G : SimpleGraph V} {f : V → ℕ} {u w : V}
    {v : ({u}ᶜ : Set V)} (hv : v.val = w) : G.deleteSaveNext f u w v = f v.val := by
  classical simp [deleteSaveNext_def, hv]

@[simp, grind =] theorem deleteSaveNext_of_adj_ne {G : SimpleGraph V} {f : V → ℕ} {u w : V}
    {v : ({u}ᶜ : Set V)} (hadj : G.Adj u v.val) (hne : v.val ≠ w) :
    G.deleteSaveNext f u w v = f v.val - 1 := by classical simp [deleteSaveNext_def, hadj, hne]

@[simp, grind =] theorem deleteSaveNext_of_not_adj {G : SimpleGraph V} {f : V → ℕ} {u : V} (w : V)
    {v : ({u}ᶜ : Set V)} (h : ¬ G.Adj u v.val) : G.deleteSaveNext f u w v = f v.val := by
  classical simp [deleteSaveNext_def, h]

/-- Under a legal `DeleteSave(G, f, u, w)`, `(G.deleteSaveNext f u w v : ℤ)` equals
`G.deleteSaveFuncZ f u w v`. -/
theorem natCast_deleteSaveNext_eq_deleteSaveFuncZ {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq V] {f : V → ℕ} {u w : V} (hleg : G.IsLegalDeleteSave f u w)
    (v : ({u}ᶜ : Set V)) : (G.deleteSaveNext f u w v : ℤ) = G.deleteSaveFuncZ f u w v := by
  by_cases hc : G.Adj u v.val ∧ v.val ≠ w
  · simp [hc.1, hc.2, hleg.2.2 hc.1 hc.2]
  · classical simp [deleteSaveNext_def, hc]

end DeleteOps

/-! ### Inductive `f`-Degeneracy, Weak `f`-Degeneracy, and `weakDegeneracy` -/

section WeakDegeneracy

/-- Inductive `f`-degeneracy: `G` can be emptied by legal `Delete` steps. -/
inductive IsFDegenerate : ∀ {V : Type u}, SimpleGraph V → (V → ℕ) → Prop
  | empty {V : Type u} [IsEmpty V] (G : SimpleGraph V) (f : V → ℕ) : IsFDegenerate G f
  | delete {V : Type u} {G : SimpleGraph V} {f : V → ℕ} (u : V) (hleg : G.IsLegalDelete f u)
      (hrest : IsFDegenerate (G.induce ({u}ᶜ : Set V)) (G.deleteNext f u)) : IsFDegenerate G f

/-- Inductive weak `f`-degeneracy: `G` can be emptied by legal `Delete` and `DeleteSave` steps. -/
inductive IsWeaklyFDegenerate : ∀ {V : Type u}, SimpleGraph V → (V → ℕ) → Prop
  | empty {V : Type u} [IsEmpty V] (G : SimpleGraph V) (f : V → ℕ) : IsWeaklyFDegenerate G f
  | delete {V : Type u} {G : SimpleGraph V} {f : V → ℕ} (u : V) (hleg : G.IsLegalDelete f u)
      (hrest : IsWeaklyFDegenerate (G.induce ({u}ᶜ : Set V)) (G.deleteNext f u)) :
      IsWeaklyFDegenerate G f
  | deleteSave {V : Type u} {G : SimpleGraph V} {f : V → ℕ} (u w : V)
      (hleg : G.IsLegalDeleteSave f u w)
      (hrest : IsWeaklyFDegenerate (G.induce ({u}ᶜ : Set V)) (G.deleteSaveNext f u w)) :
      IsWeaklyFDegenerate G f

variable {V : Type u} {W : Type v}

/-- `G` is *weakly `d`-degenerate* if it is weakly `f`-degenerate for `fun _ ↦ d`. -/
def IsWeaklyDegenerate (G : SimpleGraph V) (d : ℕ) : Prop := G.IsWeaklyFDegenerate (fun _ ↦ d)

/-- Definitional expansion of `SimpleGraph.IsWeaklyDegenerate`. -/
theorem isWeaklyDegenerate_def (G : SimpleGraph V) (d : ℕ) :
    G.IsWeaklyDegenerate d = G.IsWeaklyFDegenerate (fun _ ↦ d) := rfl

@[simp, grind =] theorem isWeaklyDegenerate_iff {G : SimpleGraph V} {d : ℕ} :
    G.IsWeaklyDegenerate d ↔ G.IsWeaklyFDegenerate (fun _ ↦ d) := Iff.rfl

/-- The *weak degeneracy* of `G`, defined as `sInf {d : ℕ | G.IsWeaklyDegenerate d}`. -/
noncomputable def weakDegeneracy (G : SimpleGraph V) : ℕ := sInf {d : ℕ | G.IsWeaklyDegenerate d}

/-- Definitional expansion of `SimpleGraph.weakDegeneracy`. -/
theorem weakDegeneracy_def (G : SimpleGraph V) :
    G.weakDegeneracy = sInf {d : ℕ | G.IsWeaklyDegenerate d} := rfl

/-- Every `f`-degenerate graph is weakly `f`-degenerate. -/
theorem IsFDegenerate.isWeaklyFDegenerate {G : SimpleGraph V} {f : V → ℕ}
    (h : G.IsFDegenerate f) : G.IsWeaklyFDegenerate f := by
  induction h with
  | empty G f => exact .empty G f
  | delete u hleg _ ih => exact .delete u hleg ih

private lemma deleteNext_mono {G : SimpleGraph V} {f₁ f₂ : V → ℕ} (hle : ∀ v, f₁ v ≤ f₂ v)
    (u : V) (v : ({u}ᶜ : Set V)) : G.deleteNext f₁ u v ≤ G.deleteNext f₂ u v := by
  by_cases hadj : G.Adj u v.val
  · rw [deleteNext_of_adj hadj, deleteNext_of_adj hadj]; exact Nat.sub_le_sub_right (hle v.val) 1
  · rw [deleteNext_of_not_adj hadj, deleteNext_of_not_adj hadj]; exact hle v.val

private lemma deleteNext_mono_graph {G H : SimpleGraph V} (hHG : H ≤ G) (f : V → ℕ) (u : V)
    (v : ({u}ᶜ : Set V)) : G.deleteNext f u v ≤ H.deleteNext f u v := by
  by_cases hadjH : H.Adj u v.val
  · rw [deleteNext_of_adj (hHG hadjH), deleteNext_of_adj hadjH]
  · rw [deleteNext_of_not_adj hadjH]
    by_cases hadjG : G.Adj u v.val
    · rw [deleteNext_of_adj hadjG]; exact Nat.sub_le _ _
    · rw [deleteNext_of_not_adj hadjG]

/-- Pointwise monotonicity of `SimpleGraph.IsFDegenerate` in `f`. -/
theorem IsFDegenerate.mono {G : SimpleGraph V} {f₁ f₂ : V → ℕ}
    (h : G.IsFDegenerate f₁) (hle : ∀ v, f₁ v ≤ f₂ v) : G.IsFDegenerate f₂ := by
  induction h with
  | empty G _ => exact .empty G _
  | delete u hleg _ ih =>
    exact .delete u (fun v hadj ↦ (hleg hadj).trans (hle v)) (ih (deleteNext_mono hle u))

/-- Pointwise monotonicity of `SimpleGraph.IsWeaklyFDegenerate` in `f`. -/
theorem IsWeaklyFDegenerate.mono {G : SimpleGraph V} {f₁ f₂ : V → ℕ}
    (h : G.IsWeaklyFDegenerate f₁) (hle : ∀ v, f₁ v ≤ f₂ v) : G.IsWeaklyFDegenerate f₂ := by
  induction h with
  | empty G _ => exact .empty G _
  | delete u hleg _ ih =>
    exact .delete u (fun v hadj ↦ (hleg hadj).trans (hle v)) (ih (deleteNext_mono hle u))
  | @deleteSave V' G' f₁' u w hleg _ ih =>
    by_cases hlt : f₂ w < f₂ u
    · refine .deleteSave u w ⟨hleg.1, hlt, fun v hadj hne ↦ (hleg.2.2 hadj hne).trans (hle v)⟩
        (ih fun v ↦ ?_)
      by_cases hvw : v.val = w
      · rw [deleteSaveNext_saved hvw, deleteSaveNext_saved hvw]; exact hle v.val
      · by_cases hadj : G'.Adj u v.val
        · rw [deleteSaveNext_of_adj_ne hadj hvw, deleteSaveNext_of_adj_ne hadj hvw]
          exact Nat.sub_le_sub_right (hle v.val) 1
        · rw [deleteSaveNext_of_not_adj w hadj, deleteSaveNext_of_not_adj w hadj]; exact hle v.val
    · have hfw : f₁' w + 1 ≤ f₂ w := by have := hleg.2.1; have := hle u; omega
      refine .delete u (fun v hadj ↦ ?_) (ih fun v ↦ ?_)
      · by_cases hvw : v = w
        · subst hvw; omega
        · exact (hleg.2.2 hadj hvw).trans (hle v)
      · by_cases hvw : v.val = w
        · rw [deleteSaveNext_saved hvw]
          by_cases hadj : G'.Adj u v.val <;>
            [rw [deleteNext_of_adj hadj, hvw]; rw [deleteNext_of_not_adj hadj, hvw]] <;> omega
        · by_cases hadj : G'.Adj u v.val
          · rw [deleteSaveNext_of_adj_ne hadj hvw, deleteNext_of_adj hadj]
            exact Nat.sub_le_sub_right (hle v.val) 1
          · rw [deleteSaveNext_of_not_adj w hadj, deleteNext_of_not_adj hadj]; exact hle v.val

/-- Spanning-subgraph monotonicity of `SimpleGraph.IsFDegenerate`. -/
theorem IsFDegenerate.mono_graph {G H : SimpleGraph V} {f : V → ℕ}
    (h : G.IsFDegenerate f) (hHG : H ≤ G) : H.IsFDegenerate f := by
  induction h with
  | empty _ f => exact .empty _ f
  | delete u hleg _ ih =>
    exact .delete u (fun v hadj ↦ hleg (hHG hadj))
      ((ih fun _ _ hadj ↦ hHG hadj).mono (deleteNext_mono_graph hHG _ u))

/-- Spanning-subgraph monotonicity of `SimpleGraph.IsWeaklyFDegenerate`. -/
theorem IsWeaklyFDegenerate.mono_graph {G H : SimpleGraph V} {f : V → ℕ}
    (h : G.IsWeaklyFDegenerate f) (hHG : H ≤ G) : H.IsWeaklyFDegenerate f := by
  induction h with
  | empty _ f => exact .empty _ f
  | delete u hleg _ ih =>
    exact .delete u (fun v hadj ↦ hleg (hHG hadj))
      ((ih fun _ _ hadj ↦ hHG hadj).mono (deleteNext_mono_graph hHG _ u))
  | @deleteSave V' G' f' u w hleg _ ih =>
    have hind : H.induce ({u}ᶜ : Set V') ≤ G'.induce ({u}ᶜ : Set V') := fun _ _ hadj ↦ hHG hadj
    by_cases hadj_uw : H.Adj u w
    · refine .deleteSave u w ⟨hadj_uw, hleg.2.1, fun v hadj hne ↦ hleg.2.2 (hHG hadj) hne⟩
        ((ih hind).mono fun v ↦ ?_)
      by_cases hvw : v.val = w
      · rw [deleteSaveNext_saved hvw, deleteSaveNext_saved hvw]
      · by_cases hadjH : H.Adj u v.val
        · rw [deleteSaveNext_of_adj_ne (hHG hadjH) hvw, deleteSaveNext_of_adj_ne hadjH hvw]
        · rw [deleteSaveNext_of_not_adj w hadjH]
          by_cases hadjG : G'.Adj u v.val <;>
            [rw [deleteSaveNext_of_adj_ne hadjG hvw]; rw [deleteSaveNext_of_not_adj w hadjG]]
          exact Nat.sub_le _ _
    · refine .delete u (fun v hadj ↦ hleg.2.2 (hHG hadj) fun heq ↦ hadj_uw (heq ▸ hadj))
        ((ih hind).mono fun v ↦ ?_)
      by_cases hvw : v.val = w
      · rw [deleteSaveNext_saved hvw, deleteNext_of_not_adj (fun hadj ↦ hadj_uw (hvw ▸ hadj))]
      · by_cases hadjH : H.Adj u v.val
        · rw [deleteSaveNext_of_adj_ne (hHG hadjH) hvw, deleteNext_of_adj hadjH]
        · rw [deleteNext_of_not_adj hadjH]
          by_cases hadjG : G'.Adj u v.val <;>
            [rw [deleteSaveNext_of_adj_ne hadjG hvw]; rw [deleteSaveNext_of_not_adj w hadjG]]
          exact Nat.sub_le _ _

private def induceComplIso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) : G.induce ({u}ᶜ : Set V) ≃g H.induce ({e u}ᶜ : Set W) :=
  ⟨⟨fun v ↦ ⟨e v.val, fun h ↦ v.property (e.injective h)⟩,
    fun w ↦ ⟨e.symm w.val, fun h ↦ w.property (by simpa using congrArg e h)⟩,
    fun v ↦ Subtype.ext (e.symm_apply_apply v.val),
    fun w ↦ Subtype.ext (e.apply_symm_apply w.val)⟩, e.map_adj_iff⟩

private lemma deleteNext_comp_induceComplIso {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (f : W → ℕ) (u : V) :
    G.deleteNext (f ∘ e) u = H.deleteNext f (e u) ∘ induceComplIso e u := by
  ext x; dsimp only [Function.comp_apply]
  by_cases hadj : G.Adj u x.val
  · rw [deleteNext_of_adj hadj, deleteNext_of_adj (e.map_adj_iff.mpr hadj)]; rfl
  · rw [deleteNext_of_not_adj hadj, deleteNext_of_not_adj (mt e.map_adj_iff.mp hadj)]; rfl

private theorem Iso.isFDegenerate_imp_aux {V : Type u} {G : SimpleGraph V} {g : V → ℕ}
    (h : G.IsFDegenerate g) : ∀ {W : Type v} {H : SimpleGraph W} (e : G ≃g H) (f : W → ℕ),
      g = f ∘ e → H.IsFDegenerate f := by
  induction h with
  | empty _ _ => intro _ H e f _; have : IsEmpty _ := e.symm.toEquiv.isEmpty; exact .empty H f
  | @delete V' G' _ u hleg _ ih =>
    intro _ H e f hgf; subst hgf
    refine .delete (e u) (fun w hadj ↦ ?_)
      (ih (induceComplIso e u) (H.deleteNext f (e u)) (deleteNext_comp_induceComplIso e f u))
    have hadj' : G'.Adj u (e.symm w) := by rw [← e.map_adj_iff, e.apply_symm_apply]; exact hadj
    simpa [Function.comp_apply, e.apply_symm_apply] using hleg hadj'

/-- Graph isomorphisms preserve `SimpleGraph.IsFDegenerate`. -/
theorem Iso.isFDegenerate_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {f : W → ℕ} :
    G.IsFDegenerate (f ∘ e) ↔ H.IsFDegenerate f :=
  ⟨fun h ↦ Iso.isFDegenerate_imp_aux h e f rfl,
    fun h ↦ Iso.isFDegenerate_imp_aux h e.symm (f ∘ e) (by ext w; simp)⟩

private theorem Iso.isWeaklyFDegenerate_imp_aux {V : Type u} {G : SimpleGraph V} {g : V → ℕ}
    (h : G.IsWeaklyFDegenerate g) : ∀ {W : Type v} {H : SimpleGraph W} (e : G ≃g H) (f : W → ℕ),
      g = f ∘ e → H.IsWeaklyFDegenerate f := by
  induction h with
  | empty _ _ => intro _ H e f _; have : IsEmpty _ := e.symm.toEquiv.isEmpty; exact .empty H f
  | @delete V' G' _ u hleg _ ih =>
    intro _ H e f hgf; subst hgf
    refine .delete (e u) (fun w hadj ↦ ?_)
      (ih (induceComplIso e u) (H.deleteNext f (e u)) (deleteNext_comp_induceComplIso e f u))
    have hadj' : G'.Adj u (e.symm w) := by rw [← e.map_adj_iff, e.apply_symm_apply]; exact hadj
    simpa [Function.comp_apply, e.apply_symm_apply] using hleg hadj'
  | @deleteSave V' G' _ u w hleg _ ih =>
    intro _ H e f hgf; subst hgf
    refine .deleteSave (e u) (e w) ⟨e.map_adj_iff.mpr hleg.1, hleg.2.1, fun z hadj hne ↦ by
        have hadj' : G'.Adj u (e.symm z) := by rw [← e.map_adj_iff, e.apply_symm_apply]; exact hadj
        simpa [Function.comp_apply, e.apply_symm_apply] using
          hleg.2.2 hadj' (fun heq ↦ hne (by rw [← heq, e.apply_symm_apply]))⟩
      (ih (induceComplIso e u) (H.deleteSaveNext f (e u) (e w)) ?_)
    ext x; dsimp only [Function.comp_apply]
    by_cases hx : x.val = w
    · rw [deleteSaveNext_saved hx, deleteSaveNext_saved (congrArg e hx)]; rfl
    · have hx' : (induceComplIso e u x).val ≠ e w := fun h' ↦ hx (e.injective h')
      by_cases hadj : G'.Adj u x.val
      · rw [deleteSaveNext_of_adj_ne hadj hx,
          deleteSaveNext_of_adj_ne (e.map_adj_iff.mpr hadj) hx']; rfl
      · rw [deleteSaveNext_of_not_adj w hadj,
          deleteSaveNext_of_not_adj (e w) (mt e.map_adj_iff.mp hadj)]; rfl

/-- Graph isomorphisms preserve `SimpleGraph.IsWeaklyFDegenerate`. -/
theorem Iso.isWeaklyFDegenerate_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {f : W → ℕ} : G.IsWeaklyFDegenerate (f ∘ e) ↔ H.IsWeaklyFDegenerate f :=
  ⟨fun h ↦ Iso.isWeaklyFDegenerate_imp_aux h e f rfl,
    fun h ↦ Iso.isWeaklyFDegenerate_imp_aux h e.symm (f ∘ e) (by ext w; simp)⟩

private def finSuccComplEquiv {V : Type u} {m : ℕ} (ord : Fin (m + 1) ≃ V) :
    Fin m ≃ ({ord 0}ᶜ : Set V) :=
  ⟨fun j ↦ ⟨ord j.succ, fun h ↦ Fin.succ_ne_zero j (ord.injective h)⟩,
    fun v ↦ (ord.symm v.val).pred fun h ↦ v.property (by simpa using congrArg ord h),
    fun _ ↦ by simp, fun _ ↦ Subtype.ext (by simp)⟩

private noncomputable def consComplEquiv {V : Type u} {m : ℕ} (u : V)
    (ord' : Fin m ≃ ({u}ᶜ : Set V)) : Fin (m + 1) ≃ V := by
  classical
  let g : Fin (m + 1) → V := Fin.cases u fun j ↦ (ord' j).val
  refine Equiv.ofBijective g ⟨?_, fun v ↦
    if hvu : v = u then ⟨0, hvu.symm⟩ else ⟨(ord'.symm ⟨v, hvu⟩).succ, by simp [g]⟩⟩
  refine Fin.cases (Fin.cases (fun _ ↦ rfl) fun j₂ heq ↦
      ((ord' j₂).property heq.symm).elim) fun j₁ ↦
    Fin.cases (fun heq ↦ ((ord' j₁).property heq).elim) fun j₂ heq ↦
      congrArg Fin.succ (ord'.injective (Subtype.ext heq))

private lemma consComplEquiv_zero {V : Type u} {m : ℕ} (u : V)
    (ord' : Fin m ≃ ({u}ᶜ : Set V)) : consComplEquiv u ord' 0 = u := by unfold consComplEquiv; rfl

private lemma consComplEquiv_succ {V : Type u} {m : ℕ} (u : V)
    (ord' : Fin m ≃ ({u}ᶜ : Set V)) (j : Fin m) :
    consComplEquiv u ord' j.succ = (ord' j).val := by unfold consComplEquiv; rfl

private lemma ncard_fin_succ_lt {m : ℕ} (P : Fin (m + 1) → Prop) [Decidable (P 0)] (k : Fin m) :
    ({r : Fin (m + 1) | r < k.succ ∧ P r} : Set (Fin (m + 1))).ncard =
      (if P 0 then 1 else 0) + ({r : Fin m | r < k ∧ P r.succ} : Set (Fin m)).ncard := by
  let S' : Set (Fin m) := {r | r < k ∧ P r.succ}
  split_ifs with h0
  · have heq : ({r : Fin (m + 1) | r < k.succ ∧ P r} : Set _) = insert 0 (Fin.succ '' S') :=
      Set.ext <| Fin.cases (by simp [h0]) fun _ ↦ by simp [S', Fin.succ_lt_succ_iff]
    rw [heq, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Fin.succ_injective m), Nat.add_comm]
  · have heq : ({r : Fin (m + 1) | r < k.succ ∧ P r} : Set _) = Fin.succ '' S' :=
      Set.ext <| Fin.cases (by simp [h0]) fun _ ↦ by simp [S', Fin.succ_lt_succ_iff]
    rw [zero_add, heq, Set.ncard_image_of_injective _ (Fin.succ_injective m)]

/-- `G.IsFDegenerate f` holds iff `V` admits a finite ordering in which every vertex `ord k` has
at most `f (ord k)` earlier neighbors. -/
theorem isFDegenerate_iff_exists_equiv_fin {G : SimpleGraph V} {f : V → ℕ} :
    G.IsFDegenerate f ↔ ∃ (n : ℕ) (ord : Fin n ≃ V),
      ∀ k : Fin n, ({r : Fin n | r < k ∧ G.Adj (ord r) (ord k)} : Set (Fin n)).ncard ≤
        f (ord k) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | empty _ _ => exact ⟨0, Equiv.equivOfIsEmpty (Fin 0) _, fun k ↦ k.elim0⟩
    | @delete V' G' f' u hleg _ ih =>
      obtain ⟨m, ord', hord'⟩ := ih
      let ord := consComplEquiv u ord'
      have hord0 : ord 0 = u := consComplEquiv_zero u ord'
      have hords : ∀ j : Fin m, ord j.succ = (ord' j).val := consComplEquiv_succ u ord'
      refine ⟨m + 1, ord, Fin.cases ?_ fun k ↦ ?_⟩
      · rw [show ({r : Fin (m + 1) | r < 0 ∧ G'.Adj (ord r) (ord 0)} : Set _) = ∅ by ext; simp]
        simp
      · classical
        rw [ncard_fin_succ_lt (fun r ↦ G'.Adj (ord r) (ord k.succ)) k]
        simp only [hord0, hords]
        have hS' : ({r : Fin m | r < k ∧ G'.Adj (ord' r).val (ord' k).val} : Set _).ncard ≤
            G'.deleteNext f' u (ord' k) := hord' k
        by_cases hadj0 : G'.Adj u (ord' k).val
        · have := hleg hadj0; rw [deleteNext_of_adj hadj0] at hS'
          simp only [hadj0, ↓reduceIte]; omega
        · rw [deleteNext_of_not_adj hadj0] at hS'; simpa [hadj0] using hS'
  · rintro ⟨n, ord, hord⟩; induction n generalizing V with
    | zero => have : IsEmpty V := ord.symm.isEmpty; exact .empty G f
    | succ m ih =>
      have hleg : G.IsLegalDelete f (ord 0) := fun v hadj ↦ by
        let k : Fin (m + 1) := ord.symm v
        have hk0 : 0 < k := Fin.pos_iff_ne_zero.mpr fun h0 ↦
          hadj.ne (by simpa [k] using (congrArg ord h0).symm)
        have hpos : 1 ≤ ({r : Fin (m + 1) | r < k ∧ G.Adj (ord r) (ord k)} : Set _).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨0, hk0, by simpa [k] using hadj⟩
        simpa [k] using hpos.trans (hord k)
      refine .delete (ord 0) hleg (ih (finSuccComplEquiv ord) fun k ↦ ?_)
      classical
      have hk := hord k.succ
      rw [ncard_fin_succ_lt (fun r ↦ G.Adj (ord r) (ord k.succ)) k] at hk
      change ({r : Fin m | r < k ∧ G.Adj (ord r.succ) (ord k.succ)} : Set _).ncard ≤
        G.deleteNext f (ord 0) (finSuccComplEquiv ord k)
      have hval : (finSuccComplEquiv ord k).val = ord k.succ := rfl
      by_cases hadj0 : G.Adj (ord 0) (ord k.succ)
      · rw [deleteNext_of_adj (hval ▸ hadj0), hval]; simp only [hadj0, ↓reduceIte] at hk; omega
      · rw [deleteNext_of_not_adj (hval ▸ hadj0), hval]; simpa [hadj0] using hk

/-- Inductive `f`-degeneracy at constant `fun _ ↦ d` is equivalent to `G.IsDegenerate d`. -/
theorem isFDegenerate_const_iff_isDegenerate {G : SimpleGraph V} {d : ℕ} :
    G.IsFDegenerate (fun _ ↦ d) ↔ G.IsDegenerate d := by
  rw [isFDegenerate_iff_exists_equiv_fin, isDegenerate_iff_exists_equiv_fin]; rfl

/-- Every `d`-degenerate graph is weakly `d`-degenerate. -/
theorem IsDegenerate.isWeaklyDegenerate {G : SimpleGraph V} {d : ℕ} (h : G.IsDegenerate d) :
    G.IsWeaklyDegenerate d := (isFDegenerate_const_iff_isDegenerate.mpr h).isWeaklyFDegenerate

/-- Monotonicity of `SimpleGraph.IsWeaklyDegenerate` in `d`. -/
theorem IsWeaklyDegenerate.mono {G : SimpleGraph V} {d₁ d₂ : ℕ}
    (h : G.IsWeaklyDegenerate d₁) (hle : d₁ ≤ d₂) : G.IsWeaklyDegenerate d₂ :=
  IsWeaklyFDegenerate.mono h fun _ ↦ hle

/-- Every finite graph `G` on `V` is weakly `(Nat.card V - 1)`-degenerate. -/
theorem isWeaklyDegenerate_card_sub_one_of_finite [Finite V] (G : SimpleGraph V) :
    G.IsWeaklyDegenerate (Nat.card V - 1) :=
  G.isSubgraphDegenerate_card_sub_one_of_finite.isDegenerate.isWeaklyDegenerate

/-- If `G` is weakly `d`-degenerate, then `G.weakDegeneracy ≤ d`. -/
theorem IsWeaklyDegenerate.weakDegeneracy_le {G : SimpleGraph V} {d : ℕ}
    (h : G.IsWeaklyDegenerate d) : G.weakDegeneracy ≤ d := Nat.sInf_le h

/-- Every finite graph `G` attains its weak degeneracy. -/
theorem isWeaklyDegenerate_weakDegeneracy_of_finite [Finite V] (G : SimpleGraph V) :
    G.IsWeaklyDegenerate G.weakDegeneracy :=
  Nat.sInf_mem (s := {d : ℕ | G.IsWeaklyDegenerate d})
    ⟨Nat.card V - 1, G.isWeaklyDegenerate_card_sub_one_of_finite⟩

/-- On a finite vertex type, `G.weakDegeneracy ≤ d` iff `G` is weakly `d`-degenerate. -/
theorem weakDegeneracy_le_iff_of_finite [Finite V] {G : SimpleGraph V} {d : ℕ} :
    G.weakDegeneracy ≤ d ↔ G.IsWeaklyDegenerate d :=
  ⟨fun h ↦ G.isWeaklyDegenerate_weakDegeneracy_of_finite.mono h,
    IsWeaklyDegenerate.weakDegeneracy_le⟩

/-- On a finite vertex type, `G.weakDegeneracy ≤ G.degeneracy`. -/
theorem weakDegeneracy_le_degeneracy [Finite V] (G : SimpleGraph V) :
    G.weakDegeneracy ≤ G.degeneracy :=
  G.isDegenerate_degeneracy_of_finite.isWeaklyDegenerate.weakDegeneracy_le

/-- For every finite graph `G`, `G.weakDegeneracy ≤ G.maxDegree`. -/
theorem weakDegeneracy_le_maxDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.weakDegeneracy ≤ G.maxDegree := G.weakDegeneracy_le_degeneracy.trans G.degeneracy_le_maxDegree

/-- On a finite vertex type, weak degeneracy is monotone under spanning subgraphs. -/
theorem weakDegeneracy_mono [Finite V] {G H : SimpleGraph V} (h : H ≤ G) :
    H.weakDegeneracy ≤ G.weakDegeneracy :=
  IsWeaklyDegenerate.weakDegeneracy_le
    (IsWeaklyFDegenerate.mono_graph G.isWeaklyDegenerate_weakDegeneracy_of_finite h)

/-- Graph isomorphisms preserve `SimpleGraph.weakDegeneracy`. -/
theorem Iso.weakDegeneracy_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.weakDegeneracy = H.weakDegeneracy := by
  simp only [weakDegeneracy, isWeaklyDegenerate_def]; congr 1; ext d
  exact e.isWeaklyFDegenerate_iff (f := fun _ ↦ d)

/-- Every finite edgeless graph `⊥` has weak degeneracy `0`. -/
@[simp] theorem weakDegeneracy_bot [Finite V] : (⊥ : SimpleGraph V).weakDegeneracy = 0 :=
  Nat.eq_zero_of_le_zero (isDegenerate_bot 0).isWeaklyDegenerate.weakDegeneracy_le

/-- On a finite vertex type, `G` is weakly `0`-degenerate if and only if `G = ⊥`. -/
theorem isWeaklyDegenerate_zero_iff_eq_bot [Finite V] {G : SimpleGraph V} :
    G.IsWeaklyDegenerate 0 ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ (isDegenerate_bot 0).isWeaklyDegenerate⟩
  have haux : ∀ {U : Type u} {H : SimpleGraph U} {f : U → ℕ},
      H.IsWeaklyFDegenerate f → (∀ v, f v = 0) → H.IsFDegenerate f := by
    intro _ _ _ hw hf0; induction hw with
    | empty H f => exact .empty H f
    | @delete _ H' _ u hleg _ ih =>
      refine .delete u hleg (ih fun v ↦ ?_)
      by_cases hadj : H'.Adj u v.val <;>
        [rw [deleteNext_of_adj hadj, hf0 v.val]; rw [deleteNext_of_not_adj hadj, hf0 v.val]]
    | deleteSave u w hleg _ _ => have hlt := hleg.2.1; rw [hf0 w, hf0 u] at hlt; omega
  exact isDegenerate_zero_iff_eq_bot.mp
    (isFDegenerate_const_iff_isDegenerate.mp (haux h fun _ ↦ rfl))

/-- On a finite vertex type, `G.weakDegeneracy = 0` if and only if `G = ⊥`. -/
theorem weakDegeneracy_eq_zero_iff_of_finite [Finite V] {G : SimpleGraph V} :
    G.weakDegeneracy = 0 ↔ G = ⊥ := by
  rw [← Nat.le_zero, weakDegeneracy_le_iff_of_finite, isWeaklyDegenerate_zero_iff_eq_bot]

end WeakDegeneracy

/-! ### Explicit Removal-Sequence Trace and Double Counting -/

section RemovalTrace

variable {V : Type u}

/-- Residual value of vertex `ord j` right before step `i` under `(ord, saveTarget)`. -/
def weakStepVal {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ)
    (ord : Fin n ≃ V) (saveTarget : Fin n → Option (Fin n)) (i j : Fin n) : ℕ :=
  f (ord j) -
    #(Finset.univ.filter fun r : Fin n ↦ r < i ∧ G.Adj (ord r) (ord j) ∧ saveTarget r ≠ some j)

/-- Definitional expansion of `SimpleGraph.weakStepVal`. -/
theorem weakStepVal_def {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ)
    (ord : Fin n ≃ V) (saveTarget : Fin n → Option (Fin n)) (i j : Fin n) :
    G.weakStepVal f ord saveTarget i j = f (ord j) - #(Finset.univ.filter fun r : Fin n ↦
      r < i ∧ G.Adj (ord r) (ord j) ∧ saveTarget r ≠ some j) := rfl

@[simp, grind =]
theorem weakStepVal_zero {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ)
    (ord : Fin n ≃ V) (saveTarget : Fin n → Option (Fin n)) (h : 0 < n) (j : Fin n) :
    G.weakStepVal f ord saveTarget ⟨0, h⟩ j = f (ord j) := by
  rw [weakStepVal, show (Finset.univ.filter fun r : Fin n ↦
    r < ⟨0, h⟩ ∧ G.Adj (ord r) (ord j) ∧ saveTarget r ≠ some j) = ∅ by ext; simp [Fin.lt_def]]
  simp

private lemma weakStepVal_zero_succ {m : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ)
    (ord : Fin (m + 1) ≃ V) (saveTarget : Fin (m + 1) → Option (Fin (m + 1))) (j : Fin (m + 1)) :
    G.weakStepVal f ord saveTarget 0 j = f (ord j) :=
  G.weakStepVal_zero f ord saveTarget (Nat.zero_lt_succ m) j

/-- Legality predicate for an explicit `n`-step weak removal schedule `(ord, saveTarget)`. -/
def IsWeakRemovalSchedule {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ)
    (ord : Fin n ≃ V) (saveTarget : Fin n → Option (Fin n)) : Prop :=
  ∀ i : Fin n, match saveTarget i with
    | none => ∀ ⦃j : Fin n⦄, i < j → G.Adj (ord i) (ord j) → 1 ≤ G.weakStepVal f ord saveTarget i j
    | some w => i < w ∧ G.Adj (ord i) (ord w) ∧
        G.weakStepVal f ord saveTarget i w < G.weakStepVal f ord saveTarget i i ∧
        ∀ ⦃j : Fin n⦄, i < j → j ≠ w → G.Adj (ord i) (ord j) →
          1 ≤ G.weakStepVal f ord saveTarget i j

/-- Definitional expansion of `SimpleGraph.IsWeakRemovalSchedule`. -/
theorem isWeakRemovalSchedule_def {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ)
    (ord : Fin n ≃ V) (saveTarget : Fin n → Option (Fin n)) :
    G.IsWeakRemovalSchedule f ord saveTarget = ∀ i : Fin n, match saveTarget i with
      | none => ∀ ⦃j : Fin n⦄, i < j → G.Adj (ord i) (ord j) →
          1 ≤ G.weakStepVal f ord saveTarget i j
      | some w => i < w ∧ G.Adj (ord i) (ord w) ∧
          G.weakStepVal f ord saveTarget i w < G.weakStepVal f ord saveTarget i i ∧
          ∀ ⦃j : Fin n⦄, i < j → j ≠ w → G.Adj (ord i) (ord j) →
            1 ≤ G.weakStepVal f ord saveTarget i j := rfl

private def shiftSaveTarget {m : ℕ} (saveTarget : Fin (m + 1) → Option (Fin (m + 1)))
    (r : Fin m) : Option (Fin m) :=
  match saveTarget r.succ with
  | none => none
  | some x => if hx : x = 0 then none else some (x.pred hx)

private lemma shiftSaveTarget_eq_some_iff {m : ℕ}
    {saveTarget : Fin (m + 1) → Option (Fin (m + 1))} {r j : Fin m} :
    shiftSaveTarget saveTarget r = some j ↔ saveTarget r.succ = some j.succ := by
  unfold shiftSaveTarget; cases saveTarget r.succ with
  | none => simp
  | some x =>
    by_cases hx : x = 0
    · subst hx; simp only [↓reduceDIte, reduceCtorEq, Option.some.injEq, false_iff]
      exact (Fin.succ_ne_zero j).symm
    · simp only [hx, ↓reduceDIte, Option.some.injEq]
      exact ⟨fun heq ↦ by rw [← heq, Fin.succ_pred], fun heq ↦ by subst heq; simp⟩

private lemma weakStepVal_succ_eq {m : ℕ} {T : Set V} (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℕ) (ord : Fin (m + 1) ≃ V) (saveTarget : Fin (m + 1) → Option (Fin (m + 1)))
    (f' : T → ℕ) (ord' : Fin m ≃ T) (save' : Fin m → Option (Fin m))
    (hords : ∀ j : Fin m, (ord' j).val = ord j.succ)
    (hsave : ∀ r j : Fin m, save' r = some j ↔ saveTarget r.succ = some j.succ)
    (hf' : ∀ j : Fin m, f' (ord' j) = f (ord j.succ) -
      if G.Adj (ord 0) (ord j.succ) ∧ saveTarget 0 ≠ some j.succ then 1 else 0)
    (i j : Fin m) :
    (G.induce T).weakStepVal f' ord' save' i j = G.weakStepVal f ord saveTarget i.succ j.succ := by
  let S := Finset.univ.filter fun r : Fin (m + 1) ↦
    r < i.succ ∧ G.Adj (ord r) (ord j.succ) ∧ saveTarget r ≠ some j.succ
  let S' := Finset.univ.filter fun r : Fin m ↦
    r < i ∧ (G.induce T).Adj (ord' r) (ord' j) ∧ save' r ≠ some j
  have hcard : #S =
      (if G.Adj (ord 0) (ord j.succ) ∧ saveTarget 0 ≠ some j.succ then 1 else 0) + #S' := by
    split_ifs with h0
    · have hS : S = insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective m⟩) := Finset.ext <|
        Fin.cases (by simp [S, h0, Fin.succ_pos])
          fun _ ↦ by simp [S, S', hords, hsave, Fin.succ_lt_succ_iff, Fin.succ_ne_zero]
      rw [hS, Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]),
        Finset.card_map, Nat.add_comm]
    · have hS : S = S'.map ⟨Fin.succ, Fin.succ_injective m⟩ := Finset.ext <|
        Fin.cases (by
          simp only [S, Finset.mem_filter, Finset.mem_univ, Fin.succ_pos, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk, Fin.succ_ne_zero, and_false, exists_false, iff_false]
          exact h0) fun _ ↦ by simp [S, S', hords, hsave, Fin.succ_lt_succ_iff]
      rw [zero_add, hS, Finset.card_map]
  change f' (ord' j) - #S' = f (ord j.succ) - #S
  rw [hf' j, hcard, Nat.sub_sub]

private lemma cons_isWeakRemovalSchedule {m : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → ℕ} {u : V} {f' : ({u}ᶜ : Set V) → ℕ} {ord' : Fin m ≃ ({u}ᶜ : Set V)}
    {save' : Fin m → Option (Fin m)} (s₀ : Option (Fin (m + 1)))
    (hsched' : (G.induce ({u}ᶜ : Set V)).IsWeakRemovalSchedule f' ord' save')
    (h0 : match s₀ with
      | none => ∀ ⦃j : Fin (m + 1)⦄, 0 < j → G.Adj u (consComplEquiv u ord' j) →
          1 ≤ f (consComplEquiv u ord' j)
      | some w => 0 < w ∧ G.Adj u (consComplEquiv u ord' w) ∧ f (consComplEquiv u ord' w) < f u ∧
          ∀ ⦃j : Fin (m + 1)⦄, 0 < j → j ≠ w → G.Adj u (consComplEquiv u ord' j) →
            1 ≤ f (consComplEquiv u ord' j))
    (hf' : ∀ j : Fin m, f' (ord' j) = f (ord' j).val -
      if G.Adj u (ord' j).val ∧ s₀ ≠ some j.succ then 1 else 0) :
    G.IsWeakRemovalSchedule f (consComplEquiv u ord')
      (Fin.cases s₀ fun r ↦ (save' r).map Fin.succ) := by
  let ord := consComplEquiv u ord'
  have hord0 : ord 0 = u := consComplEquiv_zero u ord'
  have hords : ∀ j : Fin m, (ord' j).val = ord j.succ := fun j ↦ (consComplEquiv_succ u ord' j).symm
  let saveTarget : Fin (m + 1) → Option (Fin (m + 1)) :=
    Fin.cases s₀ fun r ↦ (save' r).map Fin.succ
  refine Fin.cases ?_ fun i ↦ ?_
  · cases s₀ with
    | none =>
      change ∀ ⦃j : Fin (m + 1)⦄, 0 < j → G.Adj _ _ → 1 ≤ G.weakStepVal f _ _ 0 j
      intro j hj hadj
      rw [weakStepVal_zero_succ]; rw [consComplEquiv_zero] at hadj; exact h0 hj hadj
    | some w =>
      refine ⟨h0.1, by rw [consComplEquiv_zero]; exact h0.2.1, ?_, fun j hj hjw hadj ↦ ?_⟩
      · rw [weakStepVal_zero_succ, weakStepVal_zero_succ, consComplEquiv_zero]; exact h0.2.2.1
      · rw [weakStepVal_zero_succ]; rw [consComplEquiv_zero] at hadj; exact h0.2.2.2 hj hjw hadj
  · have hwstep : ∀ j : Fin m, (G.induce ({u}ᶜ : Set V)).weakStepVal f' ord' save' i j =
        G.weakStepVal f ord saveTarget i.succ j.succ := fun j ↦
      weakStepVal_succ_eq G f ord saveTarget f' ord' save' hords (fun r _ ↦ by simp [saveTarget])
        (fun j ↦ by simpa [hord0, ← hords j, saveTarget] using hf' j) i j
    have hi := hsched' i
    cases hs : save' i with
    | none =>
      simp only [Fin.cases_succ, hs, Option.map_none]; rw [hs] at hi
      intro j hij hadj
      obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero
        (Fin.pos_iff_ne_zero.mp ((Fin.succ_pos i).trans hij))
      rw [← hwstep j']; exact hi (Fin.succ_lt_succ_iff.mp hij) (by simpa [hords] using hadj)
    | some w' =>
      simp only [Fin.cases_succ, hs, Option.map_some]; rw [hs] at hi
      refine ⟨Fin.succ_lt_succ_iff.mpr hi.1, by simpa [hords] using hi.2.1, ?_,
        fun j hij hjne hadj ↦ ?_⟩
      · rw [← hwstep w', ← hwstep i]; exact hi.2.2.1
      · obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero
          (Fin.pos_iff_ne_zero.mp ((Fin.succ_pos i).trans hij))
        rw [← hwstep j']
        exact hi.2.2.2 (Fin.succ_lt_succ_iff.mp hij) (fun heq ↦ hjne (congrArg Fin.succ heq))
          (by simpa [hords] using hadj)

private theorem exists_weakRemovalSchedule_of_isWeaklyFDegenerate
    {W : Type u} {H : SimpleGraph W} {g : W → ℕ} (h : H.IsWeaklyFDegenerate g) :
    ∀ [DecidableRel H.Adj], ∃ (n : ℕ) (ord : Fin n ≃ W) (saveTarget : Fin n → Option (Fin n)),
      H.IsWeakRemovalSchedule g ord saveTarget := by
  induction h with
  | empty _ _ =>
    intro _; exact ⟨0, Equiv.equivOfIsEmpty (Fin 0) _, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | @delete V' G' f' u hleg _ ih =>
    intro _; obtain ⟨m, ord', save', hsched'⟩ := ih
    refine ⟨m + 1, consComplEquiv u ord', Fin.cases none fun r ↦ (save' r).map Fin.succ,
      cons_isWeakRemovalSchedule none hsched' (fun _ _ hadj ↦ hleg hadj) fun j ↦ ?_⟩
    by_cases hadj : G'.Adj u (ord' j).val <;>
      [rw [deleteNext_of_adj hadj]; rw [deleteNext_of_not_adj hadj]] <;> simp [hadj]
  | @deleteSave V' G' f' u w hleg _ ih =>
    intro _; obtain ⟨m, ord', save', hsched'⟩ := ih
    let w₀ : Fin m := ord'.symm ⟨w, hleg.1.ne'⟩
    have hw₀ : consComplEquiv u ord' w₀.succ = w := by
      rw [consComplEquiv_succ]; exact congrArg Subtype.val (ord'.apply_symm_apply ⟨w, hleg.1.ne'⟩)
    refine ⟨m + 1, consComplEquiv u ord', Fin.cases (some w₀.succ) fun r ↦ (save' r).map Fin.succ,
      cons_isWeakRemovalSchedule (some w₀.succ) hsched' ?_ fun j ↦ ?_⟩
    · exact ⟨Fin.succ_pos w₀, hw₀.symm ▸ hleg.1, hw₀.symm ▸ hleg.2.1, fun _ _ hjne hadj ↦
        hleg.2.2 hadj fun heq ↦ hjne ((consComplEquiv u ord').injective (heq.trans hw₀.symm))⟩
    · by_cases hjw : (ord' j).val = w
      · have hjw₀ : j.succ = w₀.succ := (consComplEquiv u ord').injective
          (by rw [consComplEquiv_succ, hjw, hw₀])
        rw [deleteSaveNext_saved hjw]; simp [hjw₀]
      · have hjw₀ : some w₀.succ ≠ some j.succ := by
          simp only [ne_eq, Option.some.injEq]
          exact fun heq ↦ hjw (by rw [← consComplEquiv_succ u ord' j, ← heq, hw₀])
        by_cases hadj : G'.Adj u (ord' j).val <;>
          [rw [deleteSaveNext_of_adj_ne hadj hjw]; rw [deleteSaveNext_of_not_adj w hadj]] <;>
          simp [hadj, hjw₀]

/-- `G.IsWeaklyFDegenerate f` holds iff `(G, f)` admits a legal weak removal schedule on `Fin n`. -/
theorem isWeaklyFDegenerate_iff_exists_equiv_fin_weakRemovalSchedule
    {G : SimpleGraph V} [DecidableRel G.Adj] {f : V → ℕ} :
    G.IsWeaklyFDegenerate f ↔ ∃ (n : ℕ) (ord : Fin n ≃ V) (saveTarget : Fin n → Option (Fin n)),
      G.IsWeakRemovalSchedule f ord saveTarget := by
  refine ⟨fun h ↦ exists_weakRemovalSchedule_of_isWeaklyFDegenerate h, ?_⟩
  rintro ⟨n, ord, saveTarget, hsched⟩
  induction n generalizing V with
  | zero => have : IsEmpty V := ord.symm.isEmpty; exact .empty G f
  | succ m ih =>
    let ord' := finSuccComplEquiv ord
    have hords : ∀ j : Fin m, (ord' j).val = ord j.succ := fun _ ↦ rfl
    let save' := shiftSaveTarget saveTarget
    have hsave : ∀ r j : Fin m, save' r = some j ↔ saveTarget r.succ = some j.succ :=
      fun _ _ ↦ shiftSaveTarget_eq_some_iff
    have hrest_sched : ∀ (f' : ({ord 0}ᶜ : Set V) → ℕ),
        (∀ j : Fin m, f' (ord' j) = f (ord j.succ) -
          if G.Adj (ord 0) (ord j.succ) ∧ saveTarget 0 ≠ some j.succ then 1 else 0) →
        (G.induce ({ord 0}ᶜ : Set V)).IsWeakRemovalSchedule f' ord' save' := fun f' hf' i ↦ by
      have hi := hsched i.succ
      cases hsi : saveTarget i.succ with
      | none =>
        rw [show save' i = none by simp [save', shiftSaveTarget, hsi]]; rw [hsi] at hi
        intro j hij hadj
        rw [weakStepVal_succ_eq G f ord saveTarget f' ord' save' hords hsave hf' i j]
        exact hi (Fin.succ_lt_succ_iff.mpr hij) hadj
      | some w =>
        rw [hsi] at hi
        obtain ⟨w', rfl⟩ := Fin.eq_succ_of_ne_zero
          (Fin.pos_iff_ne_zero.mp ((Fin.succ_pos i).trans hi.1))
        rw [show save' i = some w' by simp [save', shiftSaveTarget, hsi, Fin.succ_ne_zero]]
        refine ⟨Fin.succ_lt_succ_iff.mp hi.1, hi.2.1, ?_, fun j hij hjne hadj ↦ ?_⟩
        · rw [weakStepVal_succ_eq G f ord saveTarget f' ord' save' hords hsave hf' i w',
            weakStepVal_succ_eq G f ord saveTarget f' ord' save' hords hsave hf' i i]
          exact hi.2.2.1
        · rw [weakStepVal_succ_eq G f ord saveTarget f' ord' save' hords hsave hf' i j]
          exact hi.2.2.2 (Fin.succ_lt_succ_iff.mpr hij)
            (fun heq ↦ hjne (Fin.succ_injective m heq)) hadj
    have hpos_idx : ∀ {v : V}, G.Adj (ord 0) v → 0 < ord.symm v := fun {v} hadj ↦
      Fin.pos_iff_ne_zero.mpr fun heq ↦ hadj.ne (by simpa using (congrArg ord heq).symm)
    have h0 := hsched 0
    cases hs0 : saveTarget 0 with
    | none =>
      rw [hs0] at h0
      refine .delete (ord 0) (fun v hadj ↦ ?_) (ih ord' save' (hrest_sched _ fun j ↦ ?_))
      · have hstep := h0 (hpos_idx hadj) (by simpa using hadj)
        rw [weakStepVal_zero_succ] at hstep; simpa using hstep
      · rw [hs0]; by_cases hadj : G.Adj (ord 0) (ord j.succ)
        · rw [deleteNext_of_adj (by simpa [hords] using hadj), hords]; simp [hadj]
        · rw [deleteNext_of_not_adj (by simpa [hords] using hadj), hords]; simp [hadj]
    | some w =>
      rw [hs0] at h0
      have hleg : G.IsLegalDeleteSave f (ord 0) (ord w) := ⟨h0.2.1,
        by have hlt := h0.2.2.1; rwa [weakStepVal_zero_succ, weakStepVal_zero_succ] at hlt,
        fun v hadj hvw ↦ by
          have hstep := h0.2.2.2 (hpos_idx hadj)
            (fun heq ↦ hvw (by simpa using congrArg ord heq)) (by simpa using hadj)
          rw [weakStepVal_zero_succ] at hstep; simpa using hstep⟩
      refine .deleteSave (ord 0) (ord w) hleg (ih ord' save' (hrest_sched _ fun j ↦ ?_))
      rw [hs0]; by_cases hjw : ord j.succ = ord w
      · rw [deleteSaveNext_saved (by simpa [hords] using hjw), hords, hjw]
        simp [ord.injective hjw]
      · have hjw' : some w ≠ some j.succ := by
          simp only [ne_eq, Option.some.injEq]; exact fun heq ↦ hjw (congrArg ord heq.symm)
        by_cases hadj : G.Adj (ord 0) (ord j.succ)
        · rw [deleteSaveNext_of_adj_ne (by simpa [hords] using hadj)
            (by simpa [hords] using hjw), hords]; simp [hadj, hjw']
        · rw [deleteSaveNext_of_not_adj (ord w) (by simpa [hords] using hadj), hords]; simp [hadj]

/-- On a finite vertex type `V`, `G.IsWeaklyFDegenerate f` holds iff there exist
`ord : Fin (Fintype.card V) ≃ V` and `saveTarget` forming a legal weak removal schedule. -/
theorem isWeaklyFDegenerate_iff_exists_weakRemovalSchedule [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {f : V → ℕ} :
    G.IsWeaklyFDegenerate f ↔ ∃ (ord : Fin (Fintype.card V) ≃ V)
      (saveTarget : Fin (Fintype.card V) → Option (Fin (Fintype.card V))),
      G.IsWeakRemovalSchedule f ord saveTarget := by
  rw [isWeaklyFDegenerate_iff_exists_equiv_fin_weakRemovalSchedule]
  refine ⟨fun ⟨n, ord, saveTarget, hsched⟩ ↦ ?_, fun ⟨ord, saveTarget, hsched⟩ ↦
    ⟨Fintype.card V, ord, saveTarget, hsched⟩⟩
  obtain rfl : n = Fintype.card V := by simpa [Fintype.card_fin] using Fintype.card_congr ord
  exact ⟨ord, saveTarget, hsched⟩

/-- Step indicator (`0` or `1`) recording whether step `i` uses `DeleteSave`. -/
def saveIndicator {n : ℕ} (saveTarget : Fin n → Option (Fin n)) (i : Fin n) : ℕ :=
  if (saveTarget i).isSome then 1 else 0

/-- Definitional expansion of `SimpleGraph.saveIndicator`. -/
theorem saveIndicator_def {n : ℕ} (saveTarget : Fin n → Option (Fin n)) (i : Fin n) :
    saveIndicator saveTarget i = if (saveTarget i).isSome then 1 else 0 := rfl

/-- Number of steps `i : Fin n` at which vertex `ord j` is saved (`saveTarget i = some j`). -/
def savedCount {n : ℕ} (saveTarget : Fin n → Option (Fin n)) (j : Fin n) : ℕ :=
  #(Finset.univ.filter fun i : Fin n ↦ saveTarget i = some j)

/-- Definitional expansion of `SimpleGraph.savedCount`. -/
theorem savedCount_def {n : ℕ} (saveTarget : Fin n → Option (Fin n)) (j : Fin n) :
    savedCount saveTarget j = #(Finset.univ.filter fun i : Fin n ↦ saveTarget i = some j) := rfl

/-- Double-counting identity: `∑ i, saveIndicator saveTarget i = ∑ j, savedCount saveTarget j`. -/
theorem sum_saveIndicator_eq_sum_savedCount {n : ℕ} (saveTarget : Fin n → Option (Fin n)) :
    ∑ i : Fin n, saveIndicator saveTarget i = ∑ j : Fin n, savedCount saveTarget j := by
  rw [show ∑ i : Fin n, saveIndicator saveTarget i =
      #(Finset.univ.filter fun i : Fin n ↦ (saveTarget i).isSome) by
        simp [saveIndicator, Finset.sum_boole],
    show ∑ j : Fin n, savedCount saveTarget j =
      ∑ j ∈ Finset.univ, #(Finset.univ.filter fun i : Fin n ↦ saveTarget i = some j) from rfl,
    ← Finset.card_biUnion]
  · congr 1; ext i; simp [Option.isSome_iff_exists]
  · intro _ _ _ _ hne; exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      hne (Option.some.inj ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2))

/-- Under a legal schedule for constant `fun _ ↦ d`, step `0` cannot use `DeleteSave`. -/
theorem saveIndicator_zero_eq_zero_of_const {n d : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {ord : Fin n ≃ V} {saveTarget : Fin n → Option (Fin n)}
    (hsched : G.IsWeakRemovalSchedule (fun _ ↦ d) ord saveTarget) (h : 0 < n) :
    saveIndicator saveTarget ⟨0, h⟩ = 0 := by
  have h0 := hsched ⟨0, h⟩; unfold saveIndicator
  cases hs : saveTarget ⟨0, h⟩ with
  | none => simp
  | some w =>
    rw [hs] at h0; have hlt := h0.2.2.1
    rw [G.weakStepVal_zero _ _ _ h w, G.weakStepVal_zero _ _ _ h ⟨0, h⟩] at hlt; omega

/-- Under a legal schedule, the final step `⟨n - 1, _⟩` cannot use `DeleteSave`. -/
theorem saveIndicator_last_eq_zero {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {f : V → ℕ}
    {ord : Fin n ≃ V} {saveTarget : Fin n → Option (Fin n)}
    (hsched : G.IsWeakRemovalSchedule f ord saveTarget) (h : 0 < n) :
    saveIndicator saveTarget ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ = 0 := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩
  have hi := hsched ilast; unfold saveIndicator
  cases hs : saveTarget ilast with
  | none => simp
  | some w => rw [hs] at hi; have : n - 1 < w.val := hi.1; have := w.isLt; omega

/-- Under a legal schedule, `weakStepVal ... i i ≤ f (ord i)` and `#(earlierNeighborFinset ord i)`
equals `(f (ord i) - weakStepVal ... i i) + savedCount saveTarget i`. -/
theorem card_earlierNeighborFinset_eq_sub_add_savedCount {n : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : V → ℕ} {ord : Fin n ≃ V} {saveTarget : Fin n → Option (Fin n)}
    (hsched : G.IsWeakRemovalSchedule f ord saveTarget) (i : Fin n) :
    G.weakStepVal f ord saveTarget i i ≤ f (ord i) ∧
      #(G.earlierNeighborFinset ord i) =
        (f (ord i) - G.weakStepVal f ord saveTarget i i) + savedCount saveTarget i := by
  refine ⟨Nat.sub_le _ _, ?_⟩
  let A := Finset.univ.filter fun r : Fin n ↦ r < i ∧ G.Adj (ord r) (ord i) ∧ saveTarget r ≠ some i
  let B := Finset.univ.filter fun r : Fin n ↦ saveTarget r = some i
  have hAle : #A ≤ f (ord i) := by
    by_cases hAne : A.Nonempty
    · let m : Fin n := A.max' hAne
      have hmA : m ∈ A := Finset.max'_mem A hAne
      obtain ⟨hmlt, hmadj, hmne⟩ := (Finset.mem_filter.mp hmA).2
      have h1 : 1 ≤ G.weakStepVal f ord saveTarget m i := by
        have hm := hsched m; cases hs : saveTarget m with
        | none => rw [hs] at hm; exact hm hmlt hmadj
        | some w =>
          rw [hs] at hm
          exact hm.2.2.2 hmlt (fun hiw ↦ hmne (hs.trans (congrArg some hiw.symm))) hmadj
      have hsub : A.erase m ⊆ Finset.univ.filter fun r : Fin n ↦
          r < m ∧ G.Adj (ord r) (ord i) ∧ saveTarget r ≠ some i := fun r hr ↦ by
        obtain ⟨hrm, hrA⟩ := Finset.mem_erase.mp hr
        obtain ⟨_, hradj, hrne⟩ := (Finset.mem_filter.mp hrA).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ r,
          lt_of_le_of_ne (Finset.le_max' A r hrA) hrm, hradj, hrne⟩
      have := Finset.card_erase_of_mem hmA ▸ Finset.card_le_card hsub
      have := Finset.Nonempty.card_pos hAne
      rw [weakStepVal_def] at h1; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]; simp
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ hrA hrB ↦
    (Finset.mem_filter.mp hrA).2.2.2 (Finset.mem_filter.mp hrB).2
  have hunion : G.earlierNeighborFinset ord i = A ∪ B := Finset.ext fun r ↦ by
    simp only [mem_earlierNeighborFinset, Finset.mem_union, A, B, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨hrlt, hradj⟩ ↦ if hs : saveTarget r = some i then Or.inr hs
      else Or.inl ⟨hrlt, hradj, hs⟩, ?_⟩
    rintro (⟨hrlt, hradj, _⟩ | hs)
    · exact ⟨hrlt, hradj⟩
    · have hr := hsched r; rw [hs] at hr; exact ⟨hr.1, hr.2.1⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  change #A + #B = (f (ord i) - (f (ord i) - #A)) + #B; omega

end RemovalTrace

/-! ### Independent-Set Prefix Deletion and Disjoint Fiberwise Copies -/

section IndepAndDisjoint

variable {V : Type u} {ι : Type v}

private lemma isWeaklyFDegenerate_of_isIndepSet_aux :
    ∀ (k : ℕ) {W : Type u} [Finite W] (G : SimpleGraph W) (f : W → ℕ) (S : Set W),
      S.ncard = k → G.IsIndepSet S →
      (∀ v : (Sᶜ : Set W), ({u ∈ S | G.Adj u v.val} : Set W).ncard ≤ f v.val) →
      (G.induce Sᶜ).IsWeaklyFDegenerate
        (fun v ↦ f v.val - ({u ∈ S | G.Adj u v.val} : Set W).ncard) → G.IsWeaklyFDegenerate f
  | 0, W, _, G, f, S, hk, _, _, hrest => by
    obtain rfl : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp hk
    let e : G.induce ((∅ : Set W)ᶜ) ≃g G :=
      ⟨⟨Subtype.val, fun w ↦ ⟨w, fun h ↦ h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    refine e.isWeaklyFDegenerate_iff.mp ?_
    convert hrest using 1; ext v; change f v.val = _; simp
  | m + 1, W, _, G, f, S, hk, hS, hbound, hrest => by
    obtain ⟨u, huS⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
    refine .delete u (fun w hadj ↦ ?_) ?_
    · have hpos : 1 ≤ ({x ∈ S | G.Adj x w} : Set W).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, huS, hadj⟩
      exact hpos.trans (hbound ⟨w, fun hwS ↦ hS huS hwS hadj.ne hadj⟩)
    let G' := G.induce ({u}ᶜ : Set W)
    let S' : Set ({u}ᶜ : Set W) := {x | x.val ∈ S}
    have hS'_img : Subtype.val '' S' = S \ {u} := by
      ext x; exact ⟨by rintro ⟨y, hyS, rfl⟩; exact ⟨hyS, y.property⟩,
        by rintro ⟨hxS, hxu⟩; exact ⟨⟨x, hxu⟩, hxS, rfl⟩⟩
    have hk' : S'.ncard = m := by
      rw [← Set.ncard_image_of_injective S' Subtype.val_injective, hS'_img,
        Set.ncard_sdiff_singleton_of_mem huS]; omega
    let e : G'.induce S'ᶜ ≃g G.induce Sᶜ :=
      ⟨⟨fun x ↦ ⟨x.val.val, x.property⟩, fun y ↦ ⟨⟨y.val, fun hyu ↦ y.property
          (hyu ▸ huS)⟩, y.property⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    have hstep : ∀ x : (S'ᶜ : Set ({u}ᶜ : Set W)),
        ({z ∈ S' | G'.Adj z x.val} : Set _).ncard ≤ G.deleteNext f u x.val ∧
          G.deleteNext f u x.val - ({z ∈ S' | G'.Adj z x.val} : Set _).ncard =
            f x.val.val - ({z ∈ S | G.Adj z x.val.val} : Set W).ncard := fun x ↦ by
      have hnbr : Subtype.val '' ({z ∈ S' | G'.Adj z x.val} : Set ({u}ᶜ : Set W)) =
          ({z ∈ S | G.Adj z x.val.val} : Set W) \ {u} := by
        ext z; exact ⟨by rintro ⟨y, ⟨hyS, hadj⟩, rfl⟩; exact ⟨⟨hyS, hadj⟩, y.property⟩,
          by rintro ⟨⟨hzS, hadj⟩, hzu⟩; exact ⟨⟨z, hzu⟩, ⟨hzS, hadj⟩, rfl⟩⟩
      have hcard : ({z ∈ S' | G'.Adj z x.val} : Set _).ncard =
          (({z ∈ S | G.Adj z x.val.val} : Set W) \ {u}).ncard := by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, hnbr]
      have hbx : ({z ∈ S | G.Adj z x.val.val} : Set W).ncard ≤ f x.val.val :=
          hbound ⟨x.val.val, x.property⟩
      by_cases hadj : G.Adj u x.val.val
      · have hu_mem : u ∈ ({z ∈ S | G.Adj z x.val.val} : Set W) := ⟨huS, hadj⟩
        have hpos : 1 ≤ ({z ∈ S | G.Adj z x.val.val} : Set W).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hu_mem⟩
        rw [hcard, Set.ncard_sdiff_singleton_of_mem hu_mem, deleteNext_of_adj hadj]; omega
      · rw [hcard, Set.sdiff_singleton_eq_self (fun h : u ∈ {z ∈ S | G.Adj z x.val.val} ↦ hadj h.2),
          deleteNext_of_not_adj hadj]
        exact ⟨hbx, rfl⟩
    refine isWeaklyFDegenerate_of_isIndepSet_aux m G' (G.deleteNext f u) S' hk'
      (fun x hx y hy hne ↦ hS hx hy (fun heq ↦ hne (Subtype.ext heq))) (fun x ↦ (hstep x).1) ?_
    have hc := (e.isWeaklyFDegenerate_iff
      (f := fun v ↦ f v.val - ({u ∈ S | G.Adj u v.val} : Set W).ncard)).mpr hrest
    convert hc using 1; ext x; exact (hstep x).2

/-- Independent-set prefix deletion: if `S ⊆ V` is independent in `G`, `f` dominates `S`-degrees on
`Sᶜ`, and `G.induce Sᶜ` is weakly degenerate for `v ↦ f v - {u ∈ S | G.Adj u v}.ncard`, then `G` is
weakly `f`-degenerate. -/
theorem isWeaklyFDegenerate_of_isIndepSet [Finite V] {G : SimpleGraph V} {f : V → ℕ}
    {S : Set V} (hS : G.IsIndepSet S)
    (hbound : ∀ v : (Sᶜ : Set V), ({u ∈ S | G.Adj u v.val} : Set V).ncard ≤ f v.val)
    (hrest : (G.induce Sᶜ).IsWeaklyFDegenerate
      (fun v ↦ f v.val - ({u ∈ S | G.Adj u v.val} : Set V).ncard)) : G.IsWeaklyFDegenerate f :=
  isWeaklyFDegenerate_of_isIndepSet_aux S.ncard G f S rfl hS hbound hrest

/-- Disjoint fiberwise weak `f`-degeneracy on `V × ι`: if `H : SimpleGraph (V × ι)` has no edges
between distinct `ι`-fibers (`H.Adj (u, i) (v, j) → i = j`) and every fiber
`H.comap (fun v ↦ (v, i))` is weakly `(fun v ↦ f (v, i))`-degenerate, then `H` is weakly
`f`-degenerate. -/
theorem isWeaklyFDegenerate_of_disjoint_copies [Finite V] [Finite ι] {H : SimpleGraph (V × ι)}
    {f : V × ι → ℕ} (hdisj : ∀ u v : V, ∀ i j : ι, H.Adj (u, i) (v, j) → i = j)
    (hfibers : ∀ i : ι, (H.comap (fun v : V ↦ (v, i))).IsWeaklyFDegenerate (fun v ↦ f (v, i))) :
    H.IsWeaklyFDegenerate f := by
  have : Fintype V := Fintype.ofFinite V
  have : Fintype ι := Fintype.ofFinite ι
  classical
  let k := Fintype.card ι
  let m := Fintype.card V
  let eι : Fin k ≃ ι := (Fintype.equivFin ι).symm
  have hex : ∀ a : Fin k, ∃ (ord : Fin m ≃ V) (save : Fin m → Option (Fin m)),
      (H.comap (fun v : V ↦ (v, eι a))).IsWeakRemovalSchedule (fun v ↦ f (v, eι a)) ord save :=
    fun a ↦ isWeaklyFDegenerate_iff_exists_weakRemovalSchedule.mp (hfibers (eι a))
  choose ordF saveF hschedF using hex
  let pairEquiv : Fin k × Fin m ≃ V × ι :=
    { toFun := fun p ↦ (ordF p.1 p.2, eι p.1)
      invFun := fun q ↦ (eι.symm q.2, (ordF (eι.symm q.2)).symm q.1)
      left_inv := fun ⟨a, b⟩ ↦ by simp
      right_inv := fun ⟨v, i⟩ ↦ by simp }
  let ord : Fin (k * m) ≃ V × ι := finProdFinEquiv.symm.trans pairEquiv
  let saveTarget : Fin (k * m) → Option (Fin (k * m)) := fun p ↦
    let ab := finProdFinEquiv.symm p
    (saveF ab.1 ab.2).map fun w ↦ finProdFinEquiv (ab.1, w)
  have hord_apply : ∀ (a : Fin k) (b : Fin m),
      ord (finProdFinEquiv (a, b)) = (ordF a b, eι a) := fun a b ↦ by simp [ord, pairEquiv]
  have hsave_apply : ∀ (a : Fin k) (b : Fin m), saveTarget (finProdFinEquiv (a, b)) =
      (saveF a b).map fun w ↦ finProdFinEquiv (a, w) := fun a b ↦ by
    dsimp only [saveTarget]; rw [finProdFinEquiv.symm_apply_apply]
  have hlt_same : ∀ (a : Fin k) (b₁ b₂ : Fin m),
      finProdFinEquiv (a, b₁) < finProdFinEquiv (a, b₂) ↔ b₁ < b₂ := fun a b₁ b₂ ↦ by
    change b₁.val + m * a.val < b₂.val + m * a.val ↔ b₁.val < b₂.val; omega
  have hwstep : ∀ (a : Fin k) (b₁ b₂ : Fin m),
      H.weakStepVal f ord saveTarget (finProdFinEquiv (a, b₁)) (finProdFinEquiv (a, b₂)) =
        (H.comap (fun v : V ↦ (v, eι a))).weakStepVal (fun v ↦ f (v, eι a))
          (ordF a) (saveF a) b₁ b₂ := by
    intro a b₁ b₂
    have hcard : #(Finset.univ.filter fun r : Fin (k * m) ↦
        r < finProdFinEquiv (a, b₁) ∧ H.Adj (ord r) (ord (finProdFinEquiv (a, b₂))) ∧
          saveTarget r ≠ some (finProdFinEquiv (a, b₂))) =
        #(Finset.univ.filter fun r' : Fin m ↦
          r' < b₁ ∧ H.Adj (ordF a r', eι a) (ordF a b₂, eι a) ∧ saveF a r' ≠ some b₂) := by
      symm; refine Finset.card_bij (fun r' _ ↦ finProdFinEquiv (a, r')) (fun r' hr' ↦ ?_)
        (fun _ _ _ _ h ↦ (Prod.mk.inj (finProdFinEquiv.injective h)).2) (fun r hr ↦ ?_)
      · obtain ⟨hlt, hadj, hne⟩ := (Finset.mem_filter.mp hr').2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlt_same a r' b₁).mpr hlt,
          by simpa [hord_apply] using hadj, ?_⟩
        rw [hsave_apply]
        exact fun heq ↦ hne (by simpa [finProdFinEquiv.injective.eq_iff] using heq)
      · obtain ⟨hlt, hadj, hne⟩ := (Finset.mem_filter.mp hr).2
        obtain ⟨⟨a', r'⟩, rfl⟩ := finProdFinEquiv.surjective r
        rw [hord_apply, hord_apply] at hadj
        obtain rfl : a' = a := eι.injective (hdisj _ _ _ _ hadj)
        refine ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlt_same a' r' b₁).mp hlt, hadj,
          fun hs ↦ hne (by simp [hsave_apply, hs])⟩, rfl⟩
    rw [weakStepVal, hcard, hord_apply]; rfl
  refine isWeaklyFDegenerate_iff_exists_equiv_fin_weakRemovalSchedule.mpr
    ⟨k * m, ord, saveTarget, fun p ↦ ?_⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective p
  have hab := hschedF a b
  cases hs : saveF a b with
  | none =>
    have hsp : saveTarget (finProdFinEquiv (a, b)) = none := by simp [hsave_apply, hs]
    rw [hsp]; rw [hs] at hab
    intro q hpq hadj
    obtain ⟨⟨a', j⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [hord_apply, hord_apply] at hadj
    obtain rfl : a = a' := eι.injective (hdisj _ _ _ _ hadj)
    rw [hwstep]; exact hab ((hlt_same a b j).mp hpq) hadj
  | some w =>
    have hsp : saveTarget (finProdFinEquiv (a, b)) = some (finProdFinEquiv (a, w)) := by
      simp [hsave_apply, hs]
    rw [hsp]; rw [hs] at hab
    refine ⟨(hlt_same a b w).mpr hab.1, by simpa [hord_apply] using hab.2.1, ?_,
      fun q hpq hqne hadj ↦ ?_⟩
    · rw [hwstep, hwstep]; exact hab.2.2.1
    · obtain ⟨⟨a', j⟩, rfl⟩ := finProdFinEquiv.surjective q
      rw [hord_apply, hord_apply] at hadj
      obtain rfl : a = a' := eι.injective (hdisj _ _ _ _ hadj)
      rw [hwstep]
      exact hab.2.2.2 ((hlt_same a b j).mp hpq)
        (fun heq ↦ hqne (congrArg (fun x ↦ finProdFinEquiv (a, x)) heq)) hadj

end IndepAndDisjoint

/-! ### Concrete Witnesses: Complete Graphs and $K_{3,3}$ -/

section Witnesses

variable {V : Type u}

private theorem not_isWeaklyFDegenerate_top_aux :
    ∀ (n : ℕ) {W : Type u} [Finite W] {G : SimpleGraph W} {f : W → ℕ},
      G.IsWeaklyFDegenerate f → G = ⊤ → Nat.card W = n →
      ∀ k : ℕ, (∀ w, f w = k) → k + 1 < n → False
  | _, _, _, _, _, @IsWeaklyFDegenerate.empty _ _ _ _, _, hn, _, _, _ => by simp at hn; omega
  | n, W, _, _, f, @IsWeaklyFDegenerate.delete _ _ _ u hleg hrest, rfl, hn, k, hfk, hlt => by
    have : Fintype W := Fintype.ofFinite W
    have hcardW : Fintype.card W = n := by rwa [← Nat.card_eq_fintype_card]
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v, hvu⟩ := exists_ne u
    have hk1 : 1 ≤ k := hfk v ▸ hleg (show (⊤ : SimpleGraph W).Adj u v from hvu.symm)
    have hind : (⊤ : SimpleGraph W).induce ({u}ᶜ : Set W) = ⊤ := by ext a b; simp [Subtype.ext_iff]
    have hcard_compl : Nat.card ({u}ᶜ : Set W) = n - 1 := by
      rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, hn]
    exact not_isWeaklyFDegenerate_top_aux (n - 1) hrest hind hcard_compl (k - 1)
      (fun x ↦ by rw [deleteNext_of_adj (Ne.symm x.property), hfk x.val]) (by omega)
  | _, _, _, _, _, .deleteSave u w hleg _, _, _, k, hfk, _ => by
    have hlt := hleg.2.1; rw [hfk w, hfk u] at hlt; exact lt_irrefl k hlt

/-- On a finite vertex type `V`, the complete graph `⊤` has weak degeneracy `Nat.card V - 1`. -/
theorem weakDegeneracy_top_of_finite [Finite V] :
    (⊤ : SimpleGraph V).weakDegeneracy = Nat.card V - 1 := by
  refine le_antisymm
    (isWeaklyDegenerate_card_sub_one_of_finite (⊤ : SimpleGraph V)).weakDegeneracy_le ?_
  by_contra hlt
  exact not_isWeaklyFDegenerate_top_aux (Nat.card V)
    (isWeaklyDegenerate_weakDegeneracy_of_finite (⊤ : SimpleGraph V)) rfl rfl
    (⊤ : SimpleGraph V).weakDegeneracy (fun _ ↦ rfl) (by omega)

private lemma card_edgeFinset_lt_of_isWeaklyDegenerate [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {d : ℕ} (hd : 1 ≤ d)
    (h : G.IsWeaklyDegenerate d) : #G.edgeFinset < Fintype.card V * d := by
  classical
  obtain ⟨ord, saveTarget, hsched⟩ := isWeaklyFDegenerate_iff_exists_weakRemovalSchedule.mp h
  have hn : 0 < Fintype.card V := Fintype.card_pos
  let i₀ : Fin (Fintype.card V) := ⟨0, hn⟩
  have hstep : ∀ i : Fin (Fintype.card V), #(G.earlierNeighborFinset ord i) +
      saveIndicator saveTarget i ≤ d + savedCount saveTarget i := fun i ↦ by
    obtain ⟨_, hcard⟩ := card_earlierNeighborFinset_eq_sub_add_savedCount hsched i
    have hsi : saveIndicator saveTarget i ≤ G.weakStepVal (fun _ ↦ d) ord saveTarget i i := by
      unfold saveIndicator; have hi := hsched i
      cases hs : saveTarget i with
      | none => simp
      | some w => rw [hs] at hi; simp only [Option.isSome_some, ↓reduceIte]; have := hi.2.2.1; omega
    omega
  have hstep0 : #(G.earlierNeighborFinset ord i₀) + saveIndicator saveTarget i₀ + 1 ≤
      d + savedCount saveTarget i₀ := by
    obtain ⟨_, hcard⟩ := card_earlierNeighborFinset_eq_sub_add_savedCount hsched i₀
    rw [G.weakStepVal_zero _ _ _ hn i₀] at hcard
    rw [saveIndicator_zero_eq_zero_of_const hsched hn]; omega
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ.erase i₀) ↦ hstep i
  have hlhs : (∑ i : Fin (Fintype.card V), #(G.earlierNeighborFinset ord i)) +
      (∑ i : Fin (Fintype.card V), saveIndicator saveTarget i) =
      (#(G.earlierNeighborFinset ord i₀) + saveIndicator saveTarget i₀) +
        ∑ i ∈ Finset.univ.erase i₀,
          (#(G.earlierNeighborFinset ord i) + saveIndicator saveTarget i) := by
    rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hmul : d + (Fintype.card V - 1) * d = Fintype.card V * d := by
    cases hc : Fintype.card V <;> [omega; simp [Nat.succ_mul, Nat.add_comm]]
  have hrhs : Fintype.card V * d + ∑ i : Fin (Fintype.card V), savedCount saveTarget i =
      (d + savedCount saveTarget i₀) +
        ∑ i ∈ Finset.univ.erase i₀, (d + savedCount saveTarget i) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have := Finset.add_sum_erase Finset.univ (savedCount saveTarget) (Finset.mem_univ i₀); omega
  have htotal : #G.edgeFinset + ∑ i : Fin (Fintype.card V), saveIndicator saveTarget i + 1 ≤
      Fintype.card V * d + ∑ i : Fin (Fintype.card V), savedCount saveTarget i := by
    rw [G.card_edgeFinset_eq_sum_card_earlierNeighborFinset ord]; omega
  rw [sum_saveIndicator_eq_sum_savedCount] at htotal; omega

private def k33Ord : Fin 6 ≃ Fin 3 ⊕ Fin 3 where
  toFun | 0 => .inl 0 | 1 => .inl 1 | 2 => .inr 1 | 3 => .inr 2 | 4 => .inr 0 | 5 => .inl 2
  invFun | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 5 | .inr 0 => 4 | .inr 1 => 2 | .inr 2 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv v := by rcases v with i | i <;> fin_cases i <;> rfl

private def k33SaveTarget (i : Fin 6) : Option (Fin 6) :=
  if i.val = 1 then some 4 else if i.val = 4 then some 5 else none

/-- Adjacency in `completeBipartiteGraph α β` is decidable. -/
instance instDecidableAdjCompleteBipartite (α β : Type*) :
    DecidableRel (completeBipartiteGraph α β).Adj := fun v w ↦
  inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

/-- Concrete `3`-regular strict-gap witness `completeBipartiteGraph (Fin 3) (Fin 3)` ($K_{3,3}$):
`K_{3,3}` is `3`-regular, has classical degeneracy `3`, and has weak degeneracy `2`
(`weakDegeneracy < degeneracy`). -/
theorem weakDegeneracy_completeBipartiteGraph_fin_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsRegularOfDegree 3 ∧
    (completeBipartiteGraph (Fin 3) (Fin 3)).degeneracy = 3 ∧
    (completeBipartiteGraph (Fin 3) (Fin 3)).weakDegeneracy = 2 ∧
    (completeBipartiteGraph (Fin 3) (Fin 3)).weakDegeneracy <
      (completeBipartiteGraph (Fin 3) (Fin 3)).degeneracy := by
  let G := completeBipartiteGraph (Fin 3) (Fin 3)
  have hreg : G.IsRegularOfDegree 3 := by intro v; rcases v with i | i <;> fin_cases i <;> decide
  have hdeg : G.degeneracy = 3 := le_antisymm
    ((degeneracy_le_maxDegree G).trans hreg.maxDegree_eq.le)
    (hreg.minDegree_eq.symm.le.trans (minDegree_le_degeneracy G))
  have hsched : G.IsWeakRemovalSchedule (fun _ : Fin 3 ⊕ Fin 3 ↦ 2) k33Ord k33SaveTarget := by
    intro i; fin_cases i <;> simp only [k33SaveTarget, Nat.reduceEqDiff, ↓reduceIte] <;> decide
  have hwd_le : G.weakDegeneracy ≤ 2 := IsWeaklyDegenerate.weakDegeneracy_le <|
    isWeaklyFDegenerate_iff_exists_equiv_fin_weakRemovalSchedule.mpr ⟨6, k33Ord, k33SaveTarget,
      hsched⟩
  have hnot1 : ¬ G.IsWeaklyDegenerate 1 := fun h1 ↦ by
    have := card_edgeFinset_lt_of_isWeaklyDegenerate (le_refl 1) h1
    have : #G.edgeFinset = 9 := by decide
    have : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by decide
    omega
  have hwd : G.weakDegeneracy = 2 := le_antisymm hwd_le <| by
    by_contra hlt; exact hnot1 (weakDegeneracy_le_iff_of_finite.mp (by omega))
  exact ⟨hreg, hdeg, hwd, by rw [hwd, hdeg]; omega⟩

end Witnesses

end SimpleGraph
