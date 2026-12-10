module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.Meta.Megatheorem
public import Mathlib.GroupTheory.Solvable

/-!
# Schreier's Conjecture on Outer Automorphism Groups of Finite Simple Groups

This module states Schreier's conjecture—proved as a consequence of the Classification of Finite
Simple Groups—that the outer automorphism group `Out(S)` of every finite simple group `S` is
solvable, together with the immediate `@[megatheorem_corollary]` that `G / Soc(G)` is solvable
for every finite almost simple group `G`, and an unconditional base-case witness under standard
Lean axioms.

## Main declarations

All public declarations live in `namespace PaperLib.GroupTheory`:

- `schreier_conjecture`: `IsSolvable (MulAut.OutAut S)` for every finite simple group `S`.
- `isSolvable_quotient_socle_of_isAlmostSimple`: `@[megatheorem_corollary]` proving
  `IsSolvable (G ⧸ Subgroup.socle G)` for every finite almost simple group `G`.
- `schreier_baseCase_zmod_two`: unconditional witness under standard Lean axioms that
  `MulAut.OutAut (Multiplicative (ZMod 2))` is solvable.

## References

- D. Gorenstein, R. Lyons, and R. Solomon, *The Classification of the Finite Simple Groups*,
  Mathematical Surveys and Monographs **40**, American Mathematical Society, 1994,
  DOI `10.1090/surv/040.1`.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics **163**,
  Springer, 1996, §4.7 (p. 133), DOI `10.1007/978-1-4612-0731-3`.
-/

public section

namespace PaperLib

namespace GroupTheory

universe u

/-- **Schreier's Conjecture (CFSG)**: for every finite simple group `S`, the outer automorphism
group `MulAut.OutAut S` is solvable.

Reference: D. Gorenstein, R. Lyons, and R. Solomon, *The Classification of the Finite Simple
Groups*, AMS Math. Surveys Monogr. **40** (1994), DOI `10.1090/surv/040.1`; J. D. Dixon and
B. Mortimer, *Permutation Groups*, Springer GTM **163** (1996), §4.7,
DOI `10.1007/978-1-4612-0731-3`. -/
megatheorem schreier_conjecture (S : Type u) [Group S] [Finite S] [IsSimpleGroup S] :
    _root_.Group.IsSolvable (MulAut.OutAut S)

/-- For every finite almost simple group `G`, the quotient `G ⧸ Subgroup.socle G` is solvable. -/
@[megatheorem_corollary]
theorem isSolvable_quotient_socle_of_isAlmostSimple {G : Type u} [Group G] [Finite G]
    (hG : _root_.Group.IsAlmostSimple G) : _root_.Group.IsSolvable (G ⧸ Subgroup.socle G) := by
  have hsoc : (Subgroup.socle G).IsAlmostSimpleSocle :=
    (_root_.Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle).mp hG
  have : IsSimpleGroup (Subgroup.socle G) := hsoc.isNonabelianSimple.toIsSimpleGroup
  have : _root_.Group.IsSolvable (MulAut.OutAut (Subgroup.socle G)) :=
    schreier_conjecture (Subgroup.socle G)
  have : _root_.Group.IsSolvable (⊥ : Subgroup (G ⧸ Subgroup.socle G)) := inferInstance
  exact _root_.Group.isSolvable_of_ker_le_range
    (f := (⊥ : Subgroup (G ⧸ Subgroup.socle G)).subtype) (g := hsoc.quotientToOutAut) (by
      rw [(MonoidHom.ker_eq_bot_iff _).mpr hsoc.quotientToOutAut_injective]
      exact bot_le)

/-- Unconditional base-case witness under standard Lean axioms: the outer automorphism group of
the finite simple group `Multiplicative (ZMod 2)` is solvable (indeed trivial). -/
theorem schreier_baseCase_zmod_two :
    IsSimpleGroup (Multiplicative (ZMod 2)) ∧
      _root_.Group.IsSolvable (MulAut.OutAut (Multiplicative (ZMod 2))) := by
  refine ⟨?_, ?_⟩
  · have : Fact (Nat.card (Multiplicative (ZMod 2))).Prime := by
      refine ⟨?_⟩
      simpa using Nat.prime_two
    exact isSimpleGroup_of_prime_card rfl
  · have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have hsub : Subsingleton (MulAut (Multiplicative (ZMod 2))) := by
      refine ⟨fun e₁ e₂ ↦ ?_⟩
      ext x
      rcases hz2 (Multiplicative.toAdd x) with h | h
      · have hx : x = 1 := Multiplicative.toAdd.injective (by simpa using h)
        subst hx
        simp
      · have hx : x = Multiplicative.ofAdd (1 : ZMod 2) :=
          Multiplicative.toAdd.injective (by simpa using h)
        subst hx
        have h1 : ∀ e : MulAut (Multiplicative (ZMod 2)),
            e (Multiplicative.ofAdd (1 : ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2) := by
          intro e
          rcases hz2 (Multiplicative.toAdd (e (Multiplicative.ofAdd (1 : ZMod 2)))) with h0 | h1'
          · have he1 : e (Multiplicative.ofAdd (1 : ZMod 2)) = 1 :=
              Multiplicative.toAdd.injective (by simp [h0])
            have hinj := e.injective (he1.trans (map_one e).symm)
            exact absurd (congrArg Multiplicative.toAdd hinj) (by decide)
          · exact Multiplicative.toAdd.injective (by simpa using h1')
        rw [h1 e₁, h1 e₂]
    have : Subsingleton (MulAut.OutAut (Multiplicative (ZMod 2))) := by
      refine ⟨fun q₁ q₂ ↦ ?_⟩
      induction q₁ using QuotientGroup.induction_on with
      | H a₁ =>
        induction q₂ using QuotientGroup.induction_on with
        | H a₂ =>
          rw [Subsingleton.elim a₁ a₂]
    exact inferInstance

end GroupTheory

end PaperLib
