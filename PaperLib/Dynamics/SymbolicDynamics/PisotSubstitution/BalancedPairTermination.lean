/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.BalancedPair
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.BalancedPairBound
import Mathlib.Data.Set.Finite.List

/-!
# Termination of the balanced-pair algorithm for irreducible Pisot substitutions

On a finite alphabet, each nonempty prefix of a one-sided fixed point of an irreducible
Pisot substitution yields a terminating balanced-pair algorithm with coincidence.

Uniform recurrence bounds return gaps, so the set of initial return pairs is finite.
For each return pair, the irreducible factors of its iterates have bounded length.
Their union is finite and closed under the balanced-pair lift. Each factor eventually
produces a coincidence.

## Main results

* `terminatesWithCoincidence_of_isIrreduciblePisot` proves termination with coincidence
  for every such prefix.

## References

The following sources describe the classical criterion relating coincidence to pure
discrete spectrum.

* M. Hollander and B. Solomyak, *Two-symbol Pisot substitutions have pure discrete spectrum*,
  Ergodic Theory Dynam. Systems **23** (2003), no. 2, 533–540. DOI 10.1017/S0143385702001384.
* S. Akiyama, M. Barge, V. Berthé, J.-Y. Lee and A. Siegel, *On the Pisot Substitution
  Conjecture*, in *Mathematics of Aperiodic Order*, Progr. Math. **309** (2015), 33–72,
  Theorem 5.3. DOI 10.1007/978-3-0348-0903-0_2.
-/

public section

open _root_.SymbolicDynamics.Substitution
open Function InfiniteWord

namespace PaperLib.SymbolicDynamics.Substitution

variable {α : Type*}

private theorem finite_returnPairs [Finite α] {u : ℕ → α} (hu : IsUniformlyRecurrentOneSided u)
    {x : List α} (hx : IsNonemptyPrefix x u) : (returnBalancedPairs u x).Finite := by
  obtain ⟨_, hprefix⟩ := hx
  obtain ⟨R, hR⟩ := hu x ⟨0, hprefix⟩
  have hw := List.finite_length_le α (R + 1)
  refine (hw.prod hw).subset ?_
  rintro p ⟨i, j, ⟨_, _, _, hmid⟩, rfl⟩
  obtain ⟨k, hik, hkR, hk⟩ := hR (i + 1)
  have hjk : j ≤ k := by
    by_contra! h
    exact hmid k hik h hk
  have hgap : j - i ≤ R + 1 := by omega
  exact ⟨by simpa only [Set.mem_ofPred_eq, length_infSlice] using hgap,
    by simpa only [Set.mem_ofPred_eq, length_infSlice] using hgap⟩

private theorem terminates_of_length_bound_and_coincidence [Fintype α] [DecidableEq α]
    {φ : α → List α} (hne : IsNonErasing φ) {u : ℕ → α} (hu : IsUniformlyRecurrentOneSided u)
    {x : List α} (hx : IsNonemptyPrefix x u)
    (hlifts : ∀ p, IsBalancedPair p →
      (∃ B : ℕ, ∀ k : ℕ, ∀ q ∈ decomposeBalancedPair ((mapPair φ)^[k] p), q.fst.length ≤ B) ∧
        ∃ k : ℕ, ∃ q ∈ decomposeBalancedPair ((mapPair φ)^[k] p), IsCoincidence q) :
    TerminatesWithCoincidence φ u x := by
  classical
  let factors (p : List α × List α) : Set (List α × List α) :=
    {q | ∃ k : ℕ, q ∈ decomposeBalancedPair ((mapPair φ)^[k] p)}
  let Γ := ⋃ p ∈ returnBalancedPairs u x, factors p
  have hΓ : Γ.Finite := by
    apply (finite_returnPairs hu hx).biUnion
    intro p hp
    have hbal := isBalancedPair_of_mem_returnBalancedPairs hp
    obtain ⟨⟨B, hB⟩, _⟩ := hlifts p hbal
    have hw := List.finite_length_le α B
    refine (hw.prod hw).subset ?_
    rintro q ⟨k, hq⟩
    obtain ⟨hirr, _, _⟩ := decomposeBalancedPair_spec (isBalancedPair_mapPair_iterate hne hbal k)
    have hlen := hB k q hq
    exact ⟨hlen, (hirr q hq).isBalancedPair.length_eq.ge.trans hlen⟩
  have hmem (q) : q ∈ hΓ.toFinset ↔ ∃ p ∈ returnBalancedPairs u x, q ∈ factors p := by
    simp only [Set.Finite.mem_toFinset, Γ, Set.mem_iUnion, exists_prop]
  have hirr (q) (hq : q ∈ hΓ.toFinset) : IsIrreducibleBalancedPair q := by
    obtain ⟨p, hp, k, hk⟩ := (hmem q).mp hq
    have hbal := isBalancedPair_of_mem_returnBalancedPairs hp
    obtain ⟨hdec, _, _⟩ := decomposeBalancedPair_spec (isBalancedPair_mapPair_iterate hne hbal k)
    exact hdec q hk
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
    obtain ⟨_, k, r, hr, hc⟩ := hlifts q hqirr.isBalancedPair
    refine ⟨k, r, ?_, hc⟩
    rw [← decomposeBalancedPair_of_isIrreducibleBalancedPair hqirr,
      applyWord_balancedLift_iterate_decomposeBalancedPair hne k hqirr.isBalancedPair]
    exact hr
  · intro p hp q hq
    exact (hmem q).mpr ⟨p, hp, 0, hq⟩

/-- For any fixed point of an irreducible Pisot substitution, the balanced-pair
algorithm terminates with coincidence on every nonempty prefix. -/
theorem terminatesWithCoincidence_of_isIrreduciblePisot
    [Fintype α] [DecidableEq α] {φ : α → List α} (hφ : IsIrreduciblePisot φ)
    {u : ℕ → α} (hu : IsFixedPoint φ u) {x : List α} (hx : IsNonemptyPrefix x u) :
    TerminatesWithCoincidence φ u x := by
  have hprim := hφ.isPrimitive
  cases subsingleton_or_nontrivial α with
  | inl h => exact terminatesWithCoincidence_of_subsingleton hprim.isNonErasing hx
  | inr _ =>
    exact terminates_of_length_bound_and_coincidence hprim.isNonErasing
      (hprim.isUniformlyRecurrentOneSided_of_isFixedPoint hu) hx
      (fun _ hp ↦ exists_length_bound_and_coincidence_of_isIrreduciblePisot hφ hp)

end PaperLib.SymbolicDynamics.Substitution
