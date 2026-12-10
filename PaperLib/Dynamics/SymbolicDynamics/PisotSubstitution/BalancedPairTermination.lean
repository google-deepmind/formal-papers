/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.BalancedPair
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.BalancedPairBound
import Mathlib.Data.Set.Finite.List

/-!
# Termination from bounded balanced-pair decompositions

Uniform recurrence gives finitely many return pairs for a prefix. If the irreducible factors
above each return pair have bounded length, their union over all iterates is finite and closed
under the balanced-pair lift. Eventual coincidence for each balanced pair then gives termination.
-/

public section

open _root_.SymbolicDynamics.Substitution
open Function InfiniteWord

namespace PaperLib.SymbolicDynamics.Substitution

variable {α β : Type*}

private theorem balanced_iterate [DecidableEq α] {φ : α → List α} (hne : IsNonErasing φ)
    {p : List α × List α} (hp : IsBalancedPair p) (k : ℕ) :
    IsBalancedPair ((mapPair φ)^[k] p) := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    rw [iterate_succ_apply']
    exact ih.mapPair hne

private def renamePair (e : α ≃ β) (p : List α × List α) : List β × List β :=
  (p.1.map e, p.2.map e)

private theorem balanced_rename [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    {p : List α × List α} : IsBalancedPair (renamePair e p) ↔ IsBalancedPair p := by
  have hc (w : List α) (a : α) := List.count_map_of_injective w e e.injective a
  constructor
  · rintro ⟨h₁, h₂, hcount⟩
    refine ⟨fun h ↦ h₁ (by simp [renamePair, h]), fun h ↦ h₂ (by simp [renamePair, h]), ?_⟩
    intro a
    simpa only [renamePair, hc] using hcount (e a)
  · rintro ⟨h₁, h₂, hcount⟩
    refine ⟨by simpa [renamePair] using h₁, by simpa [renamePair] using h₂, ?_⟩
    intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    simpa only [renamePair, hc] using hcount a

private theorem irreducible_rename [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    {p : List α × List α} (hp : IsIrreducibleBalancedPair p) :
    IsIrreducibleBalancedPair (renamePair e p) := by
  rw [isIrreducibleBalancedPair_iff_no_proper_prefix] at hp ⊢
  refine ⟨(balanced_rename e).2 hp.1, fun k hk hk' htake ↦ ?_⟩
  apply hp.2 k hk (by simpa [renamePair] using hk')
  apply (balanced_rename e).1
  simpa only [renamePair, List.map_take] using htake

private theorem decompose_rename [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {p : List α × List α} (hp : IsBalancedPair p) :
    (decomposeBalancedPair p).map (renamePair e) = decomposeBalancedPair (renamePair e p) := by
  obtain ⟨hirr, hfst, hsnd⟩ := decomposeBalancedPair_spec hp
  apply decomposeBalancedPair_unique
  · intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact irreducible_rename e (hirr r hr)
  · simpa [renamePair, List.flatMap_map, List.map_flatMap, comp_def] using
      congrArg (List.map e) hfst
  · simpa [renamePair, List.flatMap_map, List.map_flatMap, comp_def] using
      congrArg (List.map e) hsnd

private def renameSubstitution (e : α ≃ β) (φ : α → List α) (b : β) : List β :=
  (φ (e.symm b)).map e

private theorem pisot_rename [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {φ : α → List α} (hφ : IsIrreduciblePisot φ) :
    IsIrreduciblePisot (renameSubstitution e φ) := by
  have hmat : incidenceMatrix (renameSubstitution e φ) =
      Matrix.reindex e e (incidenceMatrix φ) := by
    ext b c
    simp only [incidenceMatrix_apply, renameSubstitution, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    simpa only [e.apply_symm_apply] using
      List.count_map_of_injective (φ (e.symm b)) e e.injective (e.symm c)
  obtain ⟨hne, hirr, t, ht, hmult, hother⟩ := hφ
  refine ⟨fun b ↦ by simpa [renameSubstitution] using hne (e.symm b), ?_, t, ht, ?_, ?_⟩
  · simpa only [hmat, ← Matrix.reindex_map, Matrix.charpoly_reindex] using hirr
  · simpa only [hmat, ← Matrix.reindex_map, Matrix.charpoly_reindex] using hmult
  · simpa only [hmat, ← Matrix.reindex_map, Matrix.charpoly_reindex] using hother

private theorem rename_semiconj (e : α ≃ β) (φ : α → List α) :
    Semiconj (renamePair e) (mapPair φ) (mapPair (renameSubstitution e φ)) := by
  have hword (w : List α) :
      (applyWord φ w).map e = applyWord (renameSubstitution e φ) (w.map e) := by
    induction w with
    | nil => rfl
    | cons a w ih => simp [renameSubstitution, ih]
  exact fun p ↦ Prod.ext (hword p.1) (hword p.2)

private def HasBoundedCoincidentLifts [Fintype α] [DecidableEq α] (φ : α → List α)
    (p : List α × List α) : Prop :=
  (∃ B : ℕ, ∀ k : ℕ, ∀ q ∈ decomposeBalancedPair ((mapPair φ)^[k] p), q.1.length ≤ B) ∧
    ∃ k : ℕ, ∃ q ∈ decomposeBalancedPair ((mapPair φ)^[k] p), IsCoincidence q

private theorem boundedCoincidentLifts_of_rename [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) {φ : α → List α} (hne : IsNonErasing φ)
    {p : List α × List α} (hp : IsBalancedPair p)
    (h : HasBoundedCoincidentLifts (renameSubstitution e φ) (renamePair e p)) :
    HasBoundedCoincidentLifts φ p := by
  have hlevels (k : ℕ) := (decompose_rename e (balanced_iterate hne hp k)).trans
    (congrArg decomposeBalancedPair ((rename_semiconj e φ).iterate_right k p))
  obtain ⟨⟨B, hB⟩, k, q, hq, hc⟩ := h
  constructor
  · refine ⟨B, fun j r hr ↦ ?_⟩
    have hm := List.mem_map_of_mem (f := renamePair e) hr
    rw [hlevels j] at hm
    simpa [renamePair] using hB j _ hm
  · rw [← hlevels k] at hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    refine ⟨k, r, hr, isCoincidence_iff_isBalancedPair_length_one.mpr ⟨?_, ?_⟩⟩
    · exact ((decomposeBalancedPair_spec (balanced_iterate hne hp k)).1 r hr).1
    · simpa [renamePair] using (isCoincidence_iff_isBalancedPair_length_one.mp hc).2

private theorem finite_returnPairs [Finite α] {u : ℕ → α} (hu : IsUniformlyRecurrentOneSided u)
    {x : List α} (hx : IsNonemptyPrefix x u) : (returnBalancedPairs u x).Finite := by
  obtain ⟨R, hR⟩ := hu x ⟨0, hx.2⟩
  have hw := List.finite_length_le α (R + 1)
  refine (hw.prod hw).subset ?_
  rintro p ⟨i, j, hnext, rfl⟩
  obtain ⟨k, hik, hkR, hk⟩ := hR (i + 1)
  have hjk : j ≤ k := by
    by_contra! h
    exact hnext.2.2.2 k hik h hk
  have hgap : j - i ≤ R + 1 := by omega
  exact ⟨by simpa only [Set.mem_ofPred_eq, length_infSlice] using hgap,
    by simpa only [Set.mem_ofPred_eq, length_infSlice] using hgap⟩

private theorem terminates_of_boundedCoincidentLifts [Fintype α] [DecidableEq α]
    {φ : α → List α} (hne : IsNonErasing φ) {u : ℕ → α} (hu : IsUniformlyRecurrentOneSided u)
    {x : List α} (hx : IsNonemptyPrefix x u)
    (hlifts : ∀ p, IsBalancedPair p → HasBoundedCoincidentLifts φ p) :
    TerminatesWithCoincidence φ u x := by
  classical
  let factors (p : List α × List α) : Set (List α × List α) :=
    {q | ∃ k : ℕ, q ∈ decomposeBalancedPair ((mapPair φ)^[k] p)}
  let Γ := ⋃ p ∈ returnBalancedPairs u x, factors p
  have hΓ : Γ.Finite := by
    apply (finite_returnPairs hu hx).biUnion
    intro p hp
    have hbal := isBalancedPair_of_mem_returnBalancedPairs hp
    obtain ⟨B, hB⟩ := (hlifts p hbal).1
    have hw := List.finite_length_le α B
    refine (hw.prod hw).subset ?_
    rintro q ⟨k, hq⟩
    have hirr := (decomposeBalancedPair_spec (balanced_iterate hne hbal k)).1 q hq
    have hlen := hB k q hq
    exact ⟨hlen, hirr.1.length_eq.ge.trans hlen⟩
  have hmem (q) : q ∈ hΓ.toFinset ↔ ∃ p ∈ returnBalancedPairs u x, q ∈ factors p := by
    simp only [Set.Finite.mem_toFinset, Γ, Set.mem_iUnion, exists_prop]
  have hirr (q) (hq : q ∈ hΓ.toFinset) : IsIrreducibleBalancedPair q := by
    obtain ⟨p, hp, k, hk⟩ := (hmem q).mp hq
    have hbal := isBalancedPair_of_mem_returnBalancedPairs hp
    exact (decomposeBalancedPair_spec (balanced_iterate hne hbal k)).1 q hk
  refine ⟨hx, hΓ.toFinset, ⟨⟨hirr, ?_⟩, ?_⟩, ?_⟩
  · intro q hq r hr
    obtain ⟨p, hp, k, hk⟩ := (hmem q).mp hq
    have hbal := isBalancedPair_of_mem_returnBalancedPairs hp
    refine (hmem r).mpr ⟨p, hp, k + 1, ?_⟩
    rw [← applyWord_balancedLift_iterate_decomposeBalancedPair hne (k + 1) hbal,
      iterate_succ_apply', applyWord_balancedLift_iterate_decomposeBalancedPair hne k hbal]
    exact List.mem_flatMap.mpr ⟨q, hk, hr⟩
  · intro q hq
    have hqirr := hirr q hq
    obtain ⟨k, r, hr, hc⟩ := (hlifts q hqirr.1).2
    refine ⟨k, r, ?_, hc⟩
    rw [← decomposeBalancedPair_of_isIrreducibleBalancedPair hqirr,
      applyWord_balancedLift_iterate_decomposeBalancedPair hne k hqirr.1]
    exact hr
  · intro p hp q hq
    exact (hmem q).mpr ⟨p, hp, 0, hq⟩

private theorem terminates_subsingleton [Fintype α] [DecidableEq α] [Subsingleton α]
    {φ : α → List α} (hne : IsNonErasing φ) {u : ℕ → α} {x : List α}
    (hx : IsNonemptyPrefix x u) : TerminatesWithCoincidence φ u x := by
  have hconst (i : ℕ) : u i = u 0 := Subsingleton.elim _ _
  refine ⟨hx, trivialCoincidenceFinset φ,
    satisfiesCoincidenceCondition_trivialCoincidenceFinset φ, ?_⟩
  rintro p ⟨i, j, ⟨hij, _, _, hmid⟩, rfl⟩ q hq
  have hj : j = i + 1 := by
    by_contra h
    apply hmid (i + 1) (by omega) (by omega)
    exact List.ext_getElem (by simp) (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hc : IsCoincidence ([u 0], [u 0]) := ⟨u 0, rfl⟩
  simp only [hj, Nat.add_sub_cancel_left, infSlice_one,
    hconst i, hconst (i + x.length), decomposeBalancedPair_of_isIrreducibleBalancedPair
      hc.isIrreducibleBalancedPair, List.mem_singleton] at hq
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (hne (u 0))
  exact mem_trivialCoincidenceFinset_iff.mpr ⟨u 0, u 0, Subsingleton.elim b (u 0) ▸ hb, hq⟩

/-- For any fixed point of an irreducible Pisot substitution, the balanced-pair
algorithm terminates with coincidence on every nonempty prefix. -/
theorem terminatesWithCoincidence_of_isIrreduciblePisot
    [Fintype α] [DecidableEq α] {φ : α → List α} (hφ : IsIrreduciblePisot φ)
    {u : ℕ → α} (hu : IsFixedPoint φ u) {x : List α} (hx : IsNonemptyPrefix x u) :
    TerminatesWithCoincidence φ u x := by
  cases subsingleton_or_nontrivial α with
  | inl h => exact terminates_subsingleton hφ.1 hx
  | inr h =>
    have hrec := hφ.isPrimitive.isUniformlyRecurrentOneSided_of_isFixedPoint hu
    apply terminates_of_boundedCoincidentLifts hφ.1 hrec hx
    let e := Fintype.equivFin α
    intro p hp
    exact boundedCoincidentLifts_of_rename e hφ.1 hp
      (bounded_lifts_of_isIrreduciblePisot _ Fintype.one_lt_card _
        (pisot_rename e hφ) _ ((balanced_rename e).2 hp))

end PaperLib.SymbolicDynamics.Substitution
