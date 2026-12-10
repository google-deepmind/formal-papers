module

public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import PaperLib.Meta.Megatheorem
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Polynomial-Time Permutation Group Algorithms (Sims / Furst–Hopcroft–Luks)

This module provides canonical bit-string encodings for finite permutation groups specified by
generating sets `Σ n : ℕ, List (Equiv.Perm (Fin n))`, together with `megatheorem`s for the
classical polynomial-time permutation-group primitives of Sims (1970) and Furst–Hopcroft–Luks
(FOCS 1980):

- `PaperLib.Computability.encodeFinPerm`, `PaperLib.Computability.encodePermGenList`,
  `PaperLib.Computability.encodePermMembershipInput`,
  `PaperLib.Computability.encodePermStabInput`: canonical injective encodings.
- `PaperLib.Computability.fhl_permMembership_polyTime`: polynomial-time membership testing in a
  permutation group given by generators (Furst–Hopcroft–Luks 1980, Theorem 1).
- `PaperLib.Computability.fhl_pointStabilizer_polyTime`: polynomial-time computation of a
  generating set for a point stabilizer `G_x` (Furst–Hopcroft–Luks 1980, Theorem 1).

## References

- M. Furst, J. Hopcroft, and E. Luks, *Polynomial-time algorithms for permutation groups*,
  Proceedings of the 21st Annual Symposium on Foundations of Computer Science (FOCS 1980),
  IEEE, 1980, pp. 36–41, DOI `10.1109/SFCS.1980.34`.
- Á. Seress, *Permutation Group Algorithms*, Cambridge Tracts in Mathematics **152**,
  Cambridge University Press, 2003, Chapter 4, DOI `10.1017/CBO9780511546549`.
-/

public section

namespace PaperLib

namespace Computability

/-- Unary-delimited encoding of a natural number `k`: `k` copies of `true` followed by `false`. -/
def encodeUnaryNat (k : ℕ) : List Bool :=
  List.replicate k true ++ [false]

/-- Canonical bit-string encoding of a permutation `σ : Equiv.Perm (Fin n)` as the concatenation
of `encodeUnaryNat (σ i).val` for `i = 0, …, n - 1`. -/
def encodeFinPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : List Bool :=
  (List.finRange n).flatMap fun i ↦ encodeUnaryNat (σ i).val

/-- Canonical bit-string encoding of a permutation group given by degree `n` and a list `S` of
generators in `Equiv.Perm (Fin n)`. -/
def encodePermGenList (G : Σ n : ℕ, List (Equiv.Perm (Fin n))) : List Bool :=
  encodeUnaryNat G.1 ++ encodeUnaryNat G.2.length ++ G.2.flatMap encodeFinPerm

/-- Canonical bit-string encoding of a membership query `(n, S, g)`. -/
def encodePermMembershipInput
    (I : Σ n : ℕ, List (Equiv.Perm (Fin n)) × Equiv.Perm (Fin n)) : List Bool :=
  encodePermGenList ⟨I.1, I.2.1⟩ ++ encodeFinPerm I.2.2

/-- Canonical bit-string encoding of a point-stabilizer query `(n, S, x)`. -/
def encodePermStabInput
    (I : Σ n : ℕ, List (Equiv.Perm (Fin n)) × Fin n) : List Bool :=
  encodePermGenList ⟨I.1, I.2.1⟩ ++ encodeUnaryNat I.2.2.val

private lemma encodeUnaryNat_injective_prefix {a b : ℕ} {A B : List Bool}
    (h : encodeUnaryNat a ++ A = encodeUnaryNat b ++ B) : a = b ∧ A = B := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa [encodeUnaryNat] using h
    | succ b => simp [encodeUnaryNat, List.replicate_succ] at h
  | succ a ih =>
    cases b with
    | zero => simp [encodeUnaryNat, List.replicate_succ] at h
    | succ b =>
      simp only [encodeUnaryNat, List.replicate_succ, List.cons_append, List.cons.injEq,
        true_and] at h
      obtain ⟨hab, hAB⟩ := ih h
      exact ⟨congrArg Nat.succ hab, hAB⟩

/-- `encodeUnaryNat` is injective. -/
theorem encodeUnaryNat_injective : Function.Injective encodeUnaryNat := fun _ _ h ↦
  (encodeUnaryNat_injective_prefix (A := []) (B := []) (by simpa using h)).1

/-- **Furst–Hopcroft–Luks Permutation Group Membership Theorem**: there exists a polynomial-time
computable decision function `d` deciding membership `g ∈ Subgroup.closure S` for permutation
groups `⟨S⟩ ≤ Sym(Fin n)` given by generating lists.

References: M. Furst, J. Hopcroft, and E. Luks, *FOCS 1980*, pp. 36–41,
DOI `10.1109/SFCS.1980.34`; Á. Seress, *Permutation Group Algorithms*, Cambridge Univ. Press,
2003, Chapter 4, DOI `10.1017/CBO9780511546549`. -/
megatheorem fhl_permMembership_polyTime :
    ∃ d : (Σ n : ℕ, List (Equiv.Perm (Fin n)) × Equiv.Perm (Fin n)) → Bool,
      (∀ I, d I = true ↔
        I.2.2 ∈ Subgroup.closure (I.2.1.toFinset : Set (Equiv.Perm (Fin I.1)))) ∧
      _root_.Computability.ComputableInPolyTime encodePermMembershipInput
        _root_.Computability.encodeBool d

/-- **Furst–Hopcroft–Luks Point-Stabilizer Theorem**: there exists a polynomial-time computable
function computing a generating list for the point stabilizer `⟨S⟩_x` of any `x : Fin n` in a
permutation group `⟨S⟩ ≤ Sym(Fin n)` given by a generating list `S`.

References: M. Furst, J. Hopcroft, and E. Luks, *FOCS 1980*, pp. 36–41,
DOI `10.1109/SFCS.1980.34`; Á. Seress, *Permutation Group Algorithms*, Cambridge Univ. Press,
2003, Chapter 4, DOI `10.1017/CBO9780511546549`. -/
megatheorem fhl_pointStabilizer_polyTime :
    ∃ f : (Σ n : ℕ, List (Equiv.Perm (Fin n)) × Fin n) →
        (Σ n : ℕ, List (Equiv.Perm (Fin n))),
      (∀ I, ∃ hdeg : (f I).1 = I.1,
        Subgroup.closure ((hdeg ▸ (f I).2).toFinset : Set (Equiv.Perm (Fin I.1))) =
          Subgroup.closure (I.2.1.toFinset : Set (Equiv.Perm (Fin I.1))) ⊓
            MulAction.stabilizer (Equiv.Perm (Fin I.1)) I.2.2) ∧
      _root_.Computability.ComputableInPolyTime encodePermStabInput encodePermGenList f

/-- Unconditional non-vacuity witness under standard Lean axioms: membership in the subgroup
generated by `[Equiv.swap 0 1]` on `Fin 3` has both yes- and no-instances. -/
theorem fhl_permMembership_baseCase :
    Equiv.swap (0 : Fin 3) 1 ∈
        Subgroup.closure (([Equiv.swap (0 : Fin 3) 1]).toFinset : Set (Equiv.Perm (Fin 3))) ∧
      Equiv.swap (0 : Fin 3) 2 ∉
        Subgroup.closure (([Equiv.swap (0 : Fin 3) 1]).toFinset : Set (Equiv.Perm (Fin 3))) := by
  refine ⟨Subgroup.subset_closure (by simp), fun hmem ↦ ?_⟩
  have hfix : ∀ σ ∈ Subgroup.closure
      (([Equiv.swap (0 : Fin 3) 1]).toFinset : Set (Equiv.Perm (Fin 3))), σ 2 = 2 := by
    intro σ hσ
    refine Subgroup.closure_induction (fun g hg ↦ ?_) (by rfl) (fun a b _ _ ha hb ↦ by
      simp [ha, hb]) (fun a _ ha ↦ by
      have := congrArg (a⁻¹ : Equiv.Perm (Fin 3)) ha
      simpa using this.symm) hσ
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.coe_singleton,
      Set.mem_singleton_iff] at hg
    subst hg
    decide
  have h2 := hfix _ hmem
  revert h2
  decide

end Computability

end PaperLib
