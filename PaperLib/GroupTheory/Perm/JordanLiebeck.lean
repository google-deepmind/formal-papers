module

public import PaperLib.Meta.Megatheorem
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# The Jordan–Liebeck Classification of Small-Index Subgroups of Symmetric and Alternating Groups

This module states the Jordan–Liebeck theorem (Dixon–Mortimer Theorem 5.2A–B; Liebeck 1984) on
subgroups of small index in `Perm Ω` and `alternatingGroup Ω` for `|Ω| ≥ 9`: any subgroup
`H ≤ Perm Ω` with `|Alt(Ω) : H ∩ Alt(Ω)| < C(|Ω|, t)` (for `1 ≤ t` and `2 * t < |Ω|`) is
sandwiched between the pointwise stabilizer `Alt(Ω)_(T)` and the setwise stabilizer `Sym(Ω)_T` of
a subset `T ⊆ Ω` of size `|T| < t`.

## Main declarations

All public declarations live in `namespace PaperLib.Equiv.Perm`:

- `jordanLiebeck_smallIndex`: `megatheorem` stating the Jordan–Liebeck small-index classification
  for `H : Subgroup (Equiv.Perm Ω)` with `(H.subgroupOf (alternatingGroup Ω)).index < C(|Ω|, t)`.
- `jordanLiebeck_smallIndex_sym`: `@[megatheorem_corollary]` specializing to `H.index < C(|Ω|, t)`.
- `jordanLiebeck_baseCase_top`: unconditional base-case witness under standard Lean axioms on
  `Fin 9` with `H = ⊤` and `t = 1`.

## References

- M. W. Liebeck, *On minimal degrees and base sizes of primitive permutation groups*,
  Archiv der Mathematik **43** (1984), no. 1, 11–15, DOI `10.1007/BF01193604`.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics **163**,
  Springer, 1996, Theorems 5.2A–5.2B (pp. 147–151), DOI `10.1007/978-1-4612-0731-3`.
-/

public section

open scoped Pointwise

namespace PaperLib

namespace Equiv

namespace Perm

universe u

/-- **Jordan–Liebeck Small-Index Subgroup Theorem**: let `Ω` be a finite set with `|Ω| ≥ 9`, and
let `1 ≤ t` with `2 * t < |Ω|`. If `H ≤ Sym(Ω)` satisfies
`|Alt(Ω) : H ∩ Alt(Ω)| < C(|Ω|, t)`, then there exists a subset `T : Finset Ω` with `#T < t`
such that `Alt(Ω)_(T) ≤ H ≤ Sym(Ω)_T`.

References: M. W. Liebeck, *Arch. Math.* **43** (1984), 11–15, DOI `10.1007/BF01193604`;
J. D. Dixon and B. Mortimer, *Permutation Groups*, Springer GTM **163** (1996), Theorems 5.2A–5.2B,
DOI `10.1007/978-1-4612-0731-3`. -/
megatheorem jordanLiebeck_smallIndex {Ω : Type u} [Fintype Ω] [DecidableEq Ω]
    {t : ℕ} (hn : 9 ≤ Fintype.card Ω) (ht : 1 ≤ t) (h2t : 2 * t < Fintype.card Ω)
    (H : Subgroup (_root_.Equiv.Perm Ω))
    (hidx : (H.subgroupOf (alternatingGroup Ω)).index < (Fintype.card Ω).choose t) :
    ∃ T : Finset Ω, T.card < t ∧
      alternatingGroup Ω ⊓ fixingSubgroup (_root_.Equiv.Perm Ω) (T : Set Ω) ≤ H ∧
      H ≤ MulAction.stabilizer (_root_.Equiv.Perm Ω) T

/-- Specialization of `jordanLiebeck_smallIndex` to `H.index < C(|Ω|, t)` in `Sym(Ω)`. -/
@[megatheorem_corollary]
theorem jordanLiebeck_smallIndex_sym {Ω : Type u} [Fintype Ω] [DecidableEq Ω]
    {t : ℕ} (hn : 9 ≤ Fintype.card Ω) (ht : 1 ≤ t) (h2t : 2 * t < Fintype.card Ω)
    (H : Subgroup (_root_.Equiv.Perm Ω)) (hidx : H.index < (Fintype.card Ω).choose t) :
    ∃ T : Finset Ω, T.card < t ∧
      alternatingGroup Ω ⊓ fixingSubgroup (_root_.Equiv.Perm Ω) (T : Set Ω) ≤ H ∧
      H ≤ MulAction.stabilizer (_root_.Equiv.Perm Ω) T := by
  classical
  have hle : (H.subgroupOf (alternatingGroup Ω)).index ≤ H.index := by
    let f : alternatingGroup Ω ⧸ H.subgroupOf (alternatingGroup Ω) → _root_.Equiv.Perm Ω ⧸ H :=
      Quotient.lift (fun a : alternatingGroup Ω ↦ ((a : _root_.Equiv.Perm Ω) :
          _root_.Equiv.Perm Ω ⧸ H)) fun a₁ a₂ h ↦ by
        have hrel : a₁⁻¹ * a₂ ∈ H.subgroupOf (alternatingGroup Ω) :=
          QuotientGroup.leftRel_apply.mp h
        exact QuotientGroup.eq.mpr hrel
    have hf : Function.Injective f := by
      intro q₁ q₂ heq
      induction q₁ using QuotientGroup.induction_on with
      | H a₁ =>
        induction q₂ using QuotientGroup.induction_on with
        | H a₂ =>
          change ((a₁ : _root_.Equiv.Perm Ω) : _root_.Equiv.Perm Ω ⧸ H) =
            ((a₂ : _root_.Equiv.Perm Ω) : _root_.Equiv.Perm Ω ⧸ H) at heq
          rw [QuotientGroup.eq] at heq ⊢
          exact heq
    rw [Subgroup.index_eq_card, Subgroup.index_eq_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective f hf
  exact jordanLiebeck_smallIndex hn ht h2t H (lt_of_le_of_lt hle hidx)

/-- Unconditional base-case witness under standard Lean axioms: for `Ω = Fin 9`, `t = 1`, and
`H = ⊤`, `T = ∅` witnesses the hypotheses and conclusion of `jordanLiebeck_smallIndex`. -/
theorem jordanLiebeck_baseCase_top :
    9 ≤ Fintype.card (Fin 9) ∧ 1 ≤ 1 ∧ 2 * 1 < Fintype.card (Fin 9) ∧
      ((⊤ : Subgroup (_root_.Equiv.Perm (Fin 9))).subgroupOf (alternatingGroup (Fin 9))).index <
        (Fintype.card (Fin 9)).choose 1 ∧
      ∃ T : Finset (Fin 9), T.card < 1 ∧
        alternatingGroup (Fin 9) ⊓
          fixingSubgroup (_root_.Equiv.Perm (Fin 9)) (T : Set (Fin 9)) ≤ ⊤ ∧
        (⊤ : Subgroup (_root_.Equiv.Perm (Fin 9))) ≤
          MulAction.stabilizer (_root_.Equiv.Perm (Fin 9)) T := by
  refine ⟨by simp, le_rfl, by simp, ?_, ∅, by simp, le_top, fun σ _ ↦ by simp⟩
  have hsub : (⊤ : Subgroup (_root_.Equiv.Perm (Fin 9))).subgroupOf (alternatingGroup (Fin 9)) =
      ⊤ := by
    ext x
    simp
  rw [hsub, Subgroup.index_top]
  decide

end Perm

end Equiv

end PaperLib
