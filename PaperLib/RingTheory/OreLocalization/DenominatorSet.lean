module

public import PaperLib.RingTheory.OreLocalization.SemiprimeGoldie

import Mathlib.RingTheory.OreLocalization.OreSet
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Noncommutative Denominator Sets, Torsion Ideals, and Saturation

This module develops noncommutative left, right, and two-sided denominator sets
(`OreLocalization.IsLeftDenominatorSet`, `OreLocalization.IsRightDenominatorSet`,
`OreLocalization.IsDenominatorSet`, `OreLocalization.IsLeftDenominatorSetWith`), left and right
torsion sets (`OreLocalization.leftTorsionSet`, `OreLocalization.rightTorsionSet`) and their
associated two-sided ideals (`OreLocalization.leftAssocIdeal`, `OreLocalization.rightAssocIdeal`),
the exact kernel of `OreLocalization.numeratorRingHom`, the denominator-set enlargement and
saturation theorem with canonical isomorphism (`OreLocalization.ringEquivOfLeOfIsUnit`), the
Artinian and semisimple regular-element characterization
(`IsArtinianRing.isUnit_iff_mem_nonZeroDivisorsRight`, `IsSemisimpleRing.isUnit_tfae`), and the
classical quotient identification theorem showing that whenever a torsion-free left Ore localization
$R[S^{-1}]$ is left Artinian (or semisimple), $R^0$ is a left denominator set with
$\mathrm{GoldieQuotient}(R) \simeq+* R[S^{-1}]$ (and $R$ is semiprime left Goldie when $R[S^{-1}]$
is semisimple).

## Main declarations

- `OreLocalization.IsMultiplicativeSet`, `OreLocalization.nontrivial_of_isMultiplicativeSet`,
  `OreLocalization.leftTorsionSet`, `OreLocalization.rightTorsionSet`,
  `OreLocalization.leftAssocIdeal`, `OreLocalization.rightAssocIdeal`: multiplicative submonoids
  excluding $0$, left/right $S$-torsion subsets, and their associated two-sided ideals.
- `OreLocalization.IsLeftDenominatorSet`, `OreLocalization.IsLeftDenominatorSetWith`,
  `OreLocalization.IsRightDenominatorSet`, `OreLocalization.IsDenominatorSet`,
  `OreLocalization.nonempty_oreSet_iff_satisfiesLeftOre_and_rightTorsionSet_subset`,
  `OreLocalization.isLeftDenominatorSet_iff_nonempty_oreSet`,
  `OreLocalization.IsLeftDenominatorSet.oreSet`,
  `OreLocalization.isRightDenominatorSet_iff_isLeftDenominatorSet_mulOpposite`,
  `OreLocalization.IsDenominatorSet.leftTorsionSet_eq_rightTorsionSet`: left, right, and two-sided
  denominator sets, exact equivalence with Mathlib's `OreLocalization.OreSet`, and opposite duality.
- `OreLocalization.oreDiv_eq_zero_iff_mem_leftTorsionSet`,
  `OreLocalization.numeratorRingHom_eq_zero_iff`,
  `OreLocalization.ker_numeratorRingHom_eq_leftAssocIdeal`,
  `OreLocalization.numeratorRingHom_injective_iff`,
  `OreLocalization.isLeftOreLocalization_numeratorRingHom_of_leftTorsionSet_eq_zero`: exact kernel
  and injectivity characterization for `OreLocalization.numeratorRingHom`.
- `OreLocalization.leftTorsionSet_eq_of_le_of_isUnit`,
  `OreLocalization.rightTorsionSet_subset_of_le_of_isUnit`,
  `OreLocalization.satisfiesLeftOre_of_le_of_isUnit`,
  `OreLocalization.nonempty_oreSet_of_le_of_isUnit`,
  `OreLocalization.isLeftDenominatorSet_of_le_of_isUnit`,
  `OreLocalization.isLeftDenominatorSetWith_of_le_of_isUnit`,
  `OreLocalization.ringEquivOfLeOfIsUnit`: denominator-set enlargement/saturation theorem and
  canonical isomorphism $R[T^{-1}] \simeq+* R[S^{-1}]$.
- `IsArtinianRing.isUnit_iff_mem_nonZeroDivisorsRight`, `IsSemisimpleRing.isUnit_tfae`,
  `OreLocalization.le_nonZeroDivisors_of_leftTorsionSet_eq_zero`,
  `OreLocalization.isUnit_numeratorRingHom_of_mem_nonZeroDivisorsRight_of_isArtinianRing`,
  `OreLocalization.isUnit_numeratorRingHom_of_mem_nonZeroDivisors_of_isArtinianRing`,
  `OreLocalization.satisfiesLeftOre_nonZeroDivisors_of_isArtinianRing`,
  `OreLocalization.nonempty_oreSet_nonZeroDivisors_of_isArtinianRing`,
  `OreLocalization.isLeftDenominatorSetWith_nonZeroDivisors_of_isArtinianRing`,
  `OreLocalization.goldieQuotientRingEquivOfIsArtinianRing`,
  `OreLocalization.isLeftDenominatorSetWith_nonZeroDivisors_of_isSemisimpleRing`,
  `OreLocalization.goldieQuotientRingEquivOfIsSemisimpleRing`,
  `OreLocalization.isSemiprimeRing_and_isLeftGoldieRing_of_isSemisimpleRing`: regular-element unit
  characterization in Artinian/semisimple rings and classical quotient identification.
- `OreLocalization.isLeftDenominatorSetWith_nonZeroDivisors_int`,
  `OreLocalization.isDenominatorSet_nonZeroDivisors_int`,
  `OreLocalization.isLeftDenominatorSetWith_powers_prod_int`,
  `OreLocalization.not_isLeftDenominatorSet_top_int`,
  `OreLocalization.not_isLeftDenominatorSet_powers_matrix`: concrete `[Nontrivial]` positive,
  nonzero-torsion, and negative witnesses.

## References

* V. V. Bavula, *Affirmative answer to the Question of Leroy and Matczuk on injectivity of
  endomorphisms of semiprime left Noetherian rings with large images*, arXiv:2411.08004 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped nonZeroDivisors

namespace OreLocalization

section MultiplicativeAndTorsion

variable {R : Type*} [MonoidWithZero R]

/-- A submonoid $S \subseteq R$ is a multiplicative set (excluding zero) if $0 \notin S$. -/
def IsMultiplicativeSet (S : Submonoid R) : Prop := (0 : R) ∉ S

/-- Definitional unfolding of `OreLocalization.IsMultiplicativeSet`. -/
lemma isMultiplicativeSet_def (S : Submonoid R) : IsMultiplicativeSet S = ((0 : R) ∉ S) := rfl

/-- Characterization of `OreLocalization.IsMultiplicativeSet` as $0 \notin S$. -/
@[simp, grind =]
lemma isMultiplicativeSet_iff {S : Submonoid R} : IsMultiplicativeSet S ↔ (0 : R) ∉ S := Iff.rfl

/-- Any monoid with zero admitting a multiplicative set $S$ ($0 \notin S$) is nontrivial, since
$1 \in S$ and $0 \notin S$ force $0 \ne 1$. -/
theorem nontrivial_of_isMultiplicativeSet {S : Submonoid R} (hS : IsMultiplicativeSet S) :
    Nontrivial R :=
  ⟨⟨0, 1, fun h ↦ hS (h ▸ S.one_mem)⟩⟩

/-- The opposite submonoid $S^{\mathrm{op}} \subseteq R^{\mathrm{op}}$ is a multiplicative set if
and only if $S \subseteq R$ is a multiplicative set. -/
lemma isMultiplicativeSet_op_iff {S : Submonoid R} :
    IsMultiplicativeSet S.op ↔ IsMultiplicativeSet S := Iff.rfl

/-- The left $S$-torsion subset $\{r \in R \mid \exists s \in S,\; s r = 0\}$ of $R$. -/
def leftTorsionSet (S : Submonoid R) : Set R := {r : R | ∃ s : S, (s : R) * r = 0}

/-- Definitional unfolding of `OreLocalization.leftTorsionSet`. -/
lemma leftTorsionSet_def (S : Submonoid R) :
    leftTorsionSet S = {r : R | ∃ s : S, (s : R) * r = 0} := rfl

/-- Membership characterization for `OreLocalization.leftTorsionSet`. -/
@[simp, grind =]
lemma mem_leftTorsionSet_iff {S : Submonoid R} {r : R} :
    r ∈ leftTorsionSet S ↔ ∃ s : S, (s : R) * r = 0 := Iff.rfl

/-- The right $S$-torsion subset $\{r \in R \mid \exists s \in S,\; r s = 0\}$ of $R$. -/
def rightTorsionSet (S : Submonoid R) : Set R := {r : R | ∃ s : S, r * (s : R) = 0}

/-- Definitional unfolding of `OreLocalization.rightTorsionSet`. -/
lemma rightTorsionSet_def (S : Submonoid R) :
    rightTorsionSet S = {r : R | ∃ s : S, r * (s : R) = 0} := rfl

/-- Membership characterization for `OreLocalization.rightTorsionSet`. -/
@[simp, grind =]
lemma mem_rightTorsionSet_iff {S : Submonoid R} {r : R} :
    r ∈ rightTorsionSet S ↔ ∃ s : S, r * (s : R) = 0 := Iff.rfl

/-- Opposite duality between left torsion for $S^{\mathrm{op}}$ and right torsion for $S$. -/
lemma mem_leftTorsionSet_op_iff {S : Submonoid R} {r : Rᵐᵒᵖ} :
    r ∈ leftTorsionSet S.op ↔ r.unop ∈ rightTorsionSet S := by
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨⟨s.val.unop, s.property⟩, ?_⟩, fun ⟨s, hs⟩ ↦ ⟨⟨MulOpposite.op s.val,
      s.property⟩, ?_⟩⟩
  · simpa using congr_arg MulOpposite.unop hs
  · exact MulOpposite.unop_injective (by simpa using hs)

/-- Opposite duality between right torsion for $S^{\mathrm{op}}$ and left torsion for $S$. -/
lemma mem_rightTorsionSet_op_iff {S : Submonoid R} {r : Rᵐᵒᵖ} :
    r ∈ rightTorsionSet S.op ↔ r.unop ∈ leftTorsionSet S := by
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨⟨s.val.unop, s.property⟩, ?_⟩, fun ⟨s, hs⟩ ↦ ⟨⟨MulOpposite.op s.val,
      s.property⟩, ?_⟩⟩
  · simpa using congr_arg MulOpposite.unop hs
  · exact MulOpposite.unop_injective (by simpa using hs)

end MultiplicativeAndTorsion

section AssociatedIdealsAndDenominatorSets

variable {R : Type*} [Ring R]

/-- A submonoid $S \subseteq R$ satisfies the right Ore condition in $R$ if and only if
$S^{\mathrm{op}}$ satisfies the left Ore condition in $R^{\mathrm{op}}$. -/
theorem satisfiesRightOre_iff_satisfiesLeftOre_op {S : Submonoid R} :
    SatisfiesRightOre S ↔ SatisfiesLeftOre S.op := by
  rw [satisfiesRightOre_iff, satisfiesLeftOre_iff]
  refine ⟨fun h a s ↦ ?_, fun h a s ↦ ?_⟩
  · obtain ⟨a', s', heq⟩ := h a.unop ⟨s.val.unop, s.property⟩
    exact ⟨MulOpposite.op a', ⟨MulOpposite.op s'.val, s'.property⟩,
      MulOpposite.unop_injective (by simpa using heq)⟩
  · obtain ⟨a', s', heq⟩ := h (MulOpposite.op a) ⟨MulOpposite.op s.val, s.property⟩
    exact ⟨a'.unop, ⟨s'.val.unop, s'.property⟩, by simpa using congr_arg MulOpposite.unop heq⟩

/-- The associated left torsion two-sided ideal
$\mathrm{ass}_l(S) = \{r \in R \mid \exists s \in S,\; s r = 0\}$ of a submonoid $S \subseteq R$
satisfying the left Ore condition. -/
def leftAssocIdeal {S : Submonoid R} (hS : SatisfiesLeftOre S) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' (leftTorsionSet S) ⟨1, by simp⟩
    (fun {x y} ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ ↦ by
      rcases (satisfiesLeftOre_iff.mp hS) (s₁ : R) s₂ with ⟨r', s', heq⟩
      refine ⟨s' * s₁, ?_⟩
      rw [Submonoid.coe_mul, mul_add, mul_assoc, hs₁, mul_zero, zero_add, heq, mul_assoc, hs₂,
        mul_zero])
    (fun ⟨s, hs⟩ ↦ ⟨s, by rw [mul_neg, hs, neg_zero]⟩)
    (fun {x _} ⟨s, hs⟩ ↦ by
      rcases (satisfiesLeftOre_iff.mp hS) x s with ⟨r', s', heq⟩
      exact ⟨s', by rw [← mul_assoc, heq, mul_assoc, hs, mul_zero]⟩)
    (fun ⟨s, hs⟩ ↦ ⟨s, by rw [← mul_assoc, hs, zero_mul]⟩)

/-- Carrier characterization of `OreLocalization.leftAssocIdeal`. -/
lemma coe_leftAssocIdeal {S : Submonoid R} (hS : SatisfiesLeftOre S) :
    (leftAssocIdeal hS : Set R) = leftTorsionSet S := TwoSidedIdeal.coe_mk' ..

/-- Membership characterization for `OreLocalization.leftAssocIdeal`. -/
@[simp, grind =]
lemma mem_leftAssocIdeal_iff {S : Submonoid R} (hS : SatisfiesLeftOre S) {r : R} :
    r ∈ leftAssocIdeal hS ↔ r ∈ leftTorsionSet S := TwoSidedIdeal.mem_mk' ..

/-- The associated right torsion two-sided ideal
$\mathrm{ass}_r(S) = \{r \in R \mid \exists s \in S,\; r s = 0\}$ of a submonoid $S \subseteq R$
satisfying the right Ore condition. -/
def rightAssocIdeal {S : Submonoid R} (hS : SatisfiesRightOre S) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' (rightTorsionSet S) ⟨1, by simp⟩
    (fun {x y} ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ ↦ by
      rcases (satisfiesRightOre_iff.mp hS) (s₁ : R) s₂ with ⟨r', s', heq⟩
      refine ⟨s₁ * s', ?_⟩
      rw [Submonoid.coe_mul, add_mul, ← mul_assoc, hs₁, zero_mul, zero_add, heq, ← mul_assoc, hs₂,
        zero_mul])
    (fun ⟨s, hs⟩ ↦ ⟨s, by rw [neg_mul, hs, neg_zero]⟩)
    (fun ⟨s, hs⟩ ↦ ⟨s, by rw [mul_assoc, hs, mul_zero]⟩)
    (fun {_ y} ⟨s, hs⟩ ↦ by
      rcases (satisfiesRightOre_iff.mp hS) y s with ⟨r', s', heq⟩
      exact ⟨s', by rw [mul_assoc, heq, ← mul_assoc, hs, zero_mul]⟩)

/-- Carrier characterization of `OreLocalization.rightAssocIdeal`. -/
lemma coe_rightAssocIdeal {S : Submonoid R} (hS : SatisfiesRightOre S) :
    (rightAssocIdeal hS : Set R) = rightTorsionSet S := TwoSidedIdeal.coe_mk' ..

/-- Membership characterization for `OreLocalization.rightAssocIdeal`. -/
@[simp, grind =]
lemma mem_rightAssocIdeal_iff {S : Submonoid R} (hS : SatisfiesRightOre S) {r : R} :
    r ∈ rightAssocIdeal hS ↔ r ∈ rightTorsionSet S := TwoSidedIdeal.mem_mk' ..

/-- A submonoid $S \subseteq R$ is a left denominator set ($\mathrm{Den}_l(R)$) if $0 \notin S$,
$S$ satisfies the left Ore condition, and every right $S$-torsion element is left $S$-torsion
(left reversibility). -/
def IsLeftDenominatorSet (S : Submonoid R) : Prop :=
  IsMultiplicativeSet S ∧ SatisfiesLeftOre S ∧ rightTorsionSet S ⊆ leftTorsionSet S

/-- Definitional unfolding of `OreLocalization.IsLeftDenominatorSet`. -/
lemma isLeftDenominatorSet_def (S : Submonoid R) :
    IsLeftDenominatorSet S =
      (IsMultiplicativeSet S ∧ SatisfiesLeftOre S ∧ rightTorsionSet S ⊆ leftTorsionSet S) := rfl

/-- Characterization of `OreLocalization.IsLeftDenominatorSet`. -/
@[grind =]
lemma isLeftDenominatorSet_iff {S : Submonoid R} :
    IsLeftDenominatorSet S ↔
      IsMultiplicativeSet S ∧ SatisfiesLeftOre S ∧ rightTorsionSet S ⊆ leftTorsionSet S := Iff.rfl

namespace IsLeftDenominatorSet

variable {S : Submonoid R}

/-- A left denominator set is a multiplicative set ($0 \notin S$). -/
lemma isMultiplicativeSet (hS : IsLeftDenominatorSet S) : IsMultiplicativeSet S := hS.1

/-- Zero does not belong to any left denominator set. -/
lemma zero_notMem (hS : IsLeftDenominatorSet S) : (0 : R) ∉ S := hS.1

/-- A ring admitting a left denominator set is nontrivial. -/
lemma nontrivial (hS : IsLeftDenominatorSet S) : Nontrivial R :=
  nontrivial_of_isMultiplicativeSet hS.1

/-- A left denominator set satisfies the left Ore condition. -/
lemma satisfiesLeftOre (hS : IsLeftDenominatorSet S) : SatisfiesLeftOre S := hS.2.1

/-- In a left denominator set, right $S$-torsion is contained in left $S$-torsion. -/
lemma rightTorsionSet_subset (hS : IsLeftDenominatorSet S) :
    rightTorsionSet S ⊆ leftTorsionSet S := hS.2.2

end IsLeftDenominatorSet

/-- A submonoid $S \subseteq R$ admits an `OreLocalization.OreSet` structure if and only if $S$
satisfies the left Ore condition and left reversibility
(`rightTorsionSet S ⊆ leftTorsionSet S`). -/
theorem nonempty_oreSet_iff_satisfiesLeftOre_and_rightTorsionSet_subset {S : Submonoid R} :
    Nonempty (OreSet S) ↔ SatisfiesLeftOre S ∧ rightTorsionSet S ⊆ leftTorsionSet S := by
  rw [nonempty_oreSet_iff, satisfiesLeftOre_iff]
  refine ⟨fun ⟨hcancel, hore⟩ ↦ ⟨hore, fun r ⟨s, hrs⟩ ↦ ?_⟩, fun ⟨hore, hsub⟩ ↦ ⟨?_, hore⟩⟩
  · obtain ⟨s', hs'⟩ := hcancel r 0 s (by simpa using hrs)
    exact ⟨s', by simpa using hs'⟩
  · intro r₁ r₂ s h
    have hmem : r₁ - r₂ ∈ rightTorsionSet S := ⟨s, by rw [sub_mul, h, sub_self]⟩
    obtain ⟨s', hs'⟩ := hsub hmem
    exact ⟨s', sub_eq_zero.mp (by rwa [← mul_sub])⟩

/-- A submonoid $S \subseteq R$ is a left denominator set if and only if $0 \notin S$ and $S$
admits an `OreLocalization.OreSet` structure. -/
theorem isLeftDenominatorSet_iff_nonempty_oreSet {S : Submonoid R} :
    IsLeftDenominatorSet S ↔ (0 : R) ∉ S ∧ Nonempty (OreSet S) := by
  rw [isLeftDenominatorSet_iff, isMultiplicativeSet_iff,
    nonempty_oreSet_iff_satisfiesLeftOre_and_rightTorsionSet_subset]

/-- Canonical `OreLocalization.OreSet` structure induced by a left denominator set. -/
@[instance_reducible]
noncomputable def IsLeftDenominatorSet.oreSet {S : Submonoid R} (hS : IsLeftDenominatorSet S) :
    OreSet S :=
  Classical.choice (isLeftDenominatorSet_iff_nonempty_oreSet.mp hS).2

/-- A submonoid $S \subseteq R$ is a left denominator set with associated two-sided ideal $I$
($S \in \mathrm{Den}_l(R, I)$) if $S$ is a left denominator set and $I$ coincides with the left
$S$-torsion set of $R$. -/
def IsLeftDenominatorSetWith (S : Submonoid R) (I : TwoSidedIdeal R) : Prop :=
  IsLeftDenominatorSet S ∧ ∀ r : R, r ∈ I ↔ r ∈ leftTorsionSet S

/-- Definitional unfolding of `OreLocalization.IsLeftDenominatorSetWith`. -/
lemma isLeftDenominatorSetWith_def (S : Submonoid R) (I : TwoSidedIdeal R) :
    IsLeftDenominatorSetWith S I =
      (IsLeftDenominatorSet S ∧ ∀ r : R, r ∈ I ↔ r ∈ leftTorsionSet S) := rfl

/-- Characterization of `OreLocalization.IsLeftDenominatorSetWith`. -/
@[grind =]
lemma isLeftDenominatorSetWith_iff {S : Submonoid R} {I : TwoSidedIdeal R} :
    IsLeftDenominatorSetWith S I ↔
      IsLeftDenominatorSet S ∧ ∀ r : R, r ∈ I ↔ r ∈ leftTorsionSet S := Iff.rfl

namespace IsLeftDenominatorSetWith

variable {S : Submonoid R} {I : TwoSidedIdeal R}

/-- Projection from `IsLeftDenominatorSetWith S I` to `IsLeftDenominatorSet S`. -/
lemma isLeftDenominatorSet (hS : IsLeftDenominatorSetWith S I) : IsLeftDenominatorSet S := hS.1

/-- Membership in the associated ideal $I$ of $S \in \mathrm{Den}_l(R, I)$ is characterized by
left annihilation by an element of $S$. -/
lemma mem_iff_exists_mul_eq_zero (hS : IsLeftDenominatorSetWith S I) {r : R} :
    r ∈ I ↔ ∃ s : S, (s : R) * r = 0 := hS.2 r

/-- For $S \in \mathrm{Den}_l(R, I)$, the ideal $I$ equals `leftAssocIdeal`. -/
lemma eq_leftAssocIdeal (hS : IsLeftDenominatorSetWith S I) :
    I = leftAssocIdeal hS.isLeftDenominatorSet.satisfiesLeftOre :=
  TwoSidedIdeal.ext fun r ↦ by rw [hS.2 r, mem_leftAssocIdeal_iff]

end IsLeftDenominatorSetWith

/-- A submonoid $S \subseteq R$ is a right denominator set ($\mathrm{Den}_r(R)$) if $0 \notin S$,
$S$ satisfies the right Ore condition, and every left $S$-torsion element is right $S$-torsion
(right reversibility). -/
def IsRightDenominatorSet (S : Submonoid R) : Prop :=
  IsMultiplicativeSet S ∧ SatisfiesRightOre S ∧ leftTorsionSet S ⊆ rightTorsionSet S

/-- Definitional unfolding of `OreLocalization.IsRightDenominatorSet`. -/
lemma isRightDenominatorSet_def (S : Submonoid R) :
    IsRightDenominatorSet S =
      (IsMultiplicativeSet S ∧ SatisfiesRightOre S ∧ leftTorsionSet S ⊆ rightTorsionSet S) := rfl

/-- Characterization of `OreLocalization.IsRightDenominatorSet`. -/
@[grind =]
lemma isRightDenominatorSet_iff {S : Submonoid R} :
    IsRightDenominatorSet S ↔
      IsMultiplicativeSet S ∧ SatisfiesRightOre S ∧ leftTorsionSet S ⊆ rightTorsionSet S := Iff.rfl

/-- Opposite-ring duality: a submonoid $S \subseteq R$ is a right denominator set in $R$ if and
only if $S^{\mathrm{op}}$ is a left denominator set in $R^{\mathrm{op}}$. -/
theorem isRightDenominatorSet_iff_isLeftDenominatorSet_mulOpposite {S : Submonoid R} :
    IsRightDenominatorSet S ↔ IsLeftDenominatorSet S.op := by
  rw [isRightDenominatorSet_iff, isLeftDenominatorSet_iff, isMultiplicativeSet_op_iff,
    satisfiesRightOre_iff_satisfiesLeftOre_op]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h x hx ↦ mem_leftTorsionSet_op_iff.mpr (h (mem_rightTorsionSet_op_iff.mp hx)),
    fun h r hr ↦ mem_leftTorsionSet_op_iff.mp (h (mem_rightTorsionSet_op_iff.mpr hr))⟩

/-- A submonoid $S \subseteq R$ is a (two-sided) denominator set ($\mathrm{Den}(R)$) if it is both
a left denominator set and a right denominator set. -/
def IsDenominatorSet (S : Submonoid R) : Prop :=
  IsLeftDenominatorSet S ∧ IsRightDenominatorSet S

/-- Definitional unfolding of `OreLocalization.IsDenominatorSet`. -/
lemma isDenominatorSet_def (S : Submonoid R) :
    IsDenominatorSet S = (IsLeftDenominatorSet S ∧ IsRightDenominatorSet S) := rfl

/-- Characterization of `OreLocalization.IsDenominatorSet`. -/
@[grind =]
lemma isDenominatorSet_iff {S : Submonoid R} :
    IsDenominatorSet S ↔ IsLeftDenominatorSet S ∧ IsRightDenominatorSet S := Iff.rfl

namespace IsDenominatorSet

variable {S : Submonoid R}

/-- Projection from `IsDenominatorSet S` to `IsLeftDenominatorSet S`. -/
lemma isLeftDenominatorSet (hS : IsDenominatorSet S) : IsLeftDenominatorSet S := hS.1

/-- Projection from `IsDenominatorSet S` to `IsRightDenominatorSet S`. -/
lemma isRightDenominatorSet (hS : IsDenominatorSet S) : IsRightDenominatorSet S := hS.2

/-- For a two-sided denominator set $S$, the left and right $S$-torsion subsets coincide. -/
theorem leftTorsionSet_eq_rightTorsionSet (hS : IsDenominatorSet S) :
    leftTorsionSet S = rightTorsionSet S :=
  Set.Subset.antisymm hS.2.2.2 hS.1.2.2

/-- For a two-sided denominator set $S$, the associated left and right two-sided ideals coincide. -/
theorem leftAssocIdeal_eq_rightAssocIdeal (hS : IsDenominatorSet S) :
    leftAssocIdeal hS.1.2.1 = rightAssocIdeal hS.2.2.1 :=
  TwoSidedIdeal.ext fun _ ↦ by
    rw [mem_leftAssocIdeal_iff, mem_rightAssocIdeal_iff, hS.leftTorsionSet_eq_rightTorsionSet]

end IsDenominatorSet

end AssociatedIdealsAndDenominatorSets

section NumeratorRingHomKernel

variable {R : Type*} [Ring R] {S : Submonoid R} [OreSet S]

/-- A left Ore fraction $r /_{\mathrm{o}} s \in R[S^{-1}]$ vanishes if and only if
$r \in \mathrm{leftTorsionSet}(S)$. -/
theorem oreDiv_eq_zero_iff_mem_leftTorsionSet {r : R} {s : S} :
    (r /ₒ s : R[S⁻¹]) = 0 ↔ r ∈ leftTorsionSet S := by
  refine ⟨fun h ↦ ?_, fun ⟨s', hs'⟩ ↦ ?_⟩
  · have h1 : (r /ₒ (1 : S) : R[S⁻¹]) = 0 /ₒ (1 : S) := by
      have hmul : ((s : R) /ₒ (1 : S)) * (r /ₒ s) = r /ₒ (1 : S) := OreLocalization.mul_cancel
      rw [h, mul_zero] at hmul
      exact hmul.symm.trans OreLocalization.zero_def
    rcases oreDiv_eq_iff.mp h1 with ⟨u, v, huv, huv1⟩
    simp only [OneMemClass.coe_one, mul_one, Submonoid.smul_def, smul_eq_mul, mul_zero] at huv huv1
    exact ⟨u, by rw [huv1]; exact huv.symm⟩
  · rw [OreLocalization.expand' r s s', Submonoid.smul_def, smul_eq_mul, hs', zero_oreDiv']

/-- The canonical image `OreLocalization.numeratorRingHom r` vanishes in $R[S^{-1}]$ if and only if
$r$ lies in `leftTorsionSet S` (there exists $s \in S$ with $s r = 0$). -/
theorem numeratorRingHom_eq_zero_iff {r : R} :
    (numeratorRingHom (S := S) r : R[S⁻¹]) = 0 ↔ r ∈ leftTorsionSet S :=
  oreDiv_eq_zero_iff_mem_leftTorsionSet

/-- The two-sided ideal kernel of `OreLocalization.numeratorRingHom` equals `leftAssocIdeal`. -/
theorem ker_numeratorRingHom_eq_leftAssocIdeal (hS : SatisfiesLeftOre S) :
    TwoSidedIdeal.ker (numeratorRingHom (S := S)) = leftAssocIdeal hS :=
  TwoSidedIdeal.ext fun _ ↦ by
    rw [TwoSidedIdeal.mem_ker, mem_leftAssocIdeal_iff, numeratorRingHom_eq_zero_iff]

/-- The canonical ring homomorphism `OreLocalization.numeratorRingHom` is injective if and only if
`leftTorsionSet S = {0}`. -/
theorem numeratorRingHom_injective_iff :
    Function.Injective (numeratorRingHom (S := S)) ↔ leftTorsionSet S = {0} := by
  rw [injective_iff_map_eq_zero]
  refine ⟨fun h ↦ Set.ext fun r ↦ ?_, fun h r hr ↦ ?_⟩
  · rw [Set.mem_singleton_iff, ← numeratorRingHom_eq_zero_iff (S := S)]
    exact ⟨h r, fun hr ↦ by rw [hr, map_zero]⟩
  · rw [numeratorRingHom_eq_zero_iff, h, Set.mem_singleton_iff] at hr
    exact hr

/-- If `leftTorsionSet S = {0}`, then `OreLocalization.numeratorRingHom` is a left Ore localization
of $R$ at $S$. -/
theorem isLeftOreLocalization_numeratorRingHom_of_leftTorsionSet_eq_zero
    (h0 : leftTorsionSet S = {0}) :
    IsLeftOreLocalization S (numeratorRingHom (S := S)) :=
  isLeftOreLocalization_numeratorRingHom fun s hs r hsr ↦ by
    have hmem : r ∈ leftTorsionSet S := ⟨⟨s, hs⟩, hsr⟩
    rwa [h0, Set.mem_singleton_iff] at hmem

end NumeratorRingHomKernel

section EnlargementAndSaturation

variable {R : Type*} [Ring R] {S T : Submonoid R} [OreSet S]

/-- If every $t \in T$ becomes a unit in $R[S^{-1}]$, then
$\mathrm{rightTorsionSet}(T) \subseteq \mathrm{leftTorsionSet}(S)$. -/
theorem rightTorsionSet_subset_of_le_of_isUnit
    (hunit : ∀ t : T, IsUnit (numeratorRingHom (S := S) (t : R))) :
    rightTorsionSet T ⊆ leftTorsionSet S := by
  intro r ⟨t, hrt⟩
  have hmul : numeratorRingHom (S := S) r * numeratorRingHom (S := S) (t : R) = 0 := by
    rw [← map_mul, hrt, map_zero]
  exact numeratorRingHom_eq_zero_iff.mp ((hunit t).mul_left_eq_zero.mp hmul)

section WithLeAndIsUnit

variable (hST : S ≤ T) (hunit : ∀ t : T, IsUnit (numeratorRingHom (S := S) (t : R)))
include hST hunit

/-- Denominator-set enlargement preserves left torsion: if $S \le T$ and every $t \in T$ becomes a
unit in $R[S^{-1}]$, then $\mathrm{leftTorsionSet}(T) = \mathrm{leftTorsionSet}(S)$. -/
theorem leftTorsionSet_eq_of_le_of_isUnit : leftTorsionSet T = leftTorsionSet S := by
  refine Set.Subset.antisymm (fun r ⟨t, htr⟩ ↦ ?_) (fun r ⟨s, hsr⟩ ↦ ⟨⟨s.val, hST s.property⟩, hsr⟩)
  have hmul : numeratorRingHom (S := S) (t : R) * numeratorRingHom (S := S) r = 0 := by
    rw [← map_mul, htr, map_zero]
  exact numeratorRingHom_eq_zero_iff.mp ((hunit t).mul_right_eq_zero.mp hmul)

/-- Denominator-set enlargement preserves the left Ore condition: if $S \le T$ and every $t \in T$
maps to a unit in $R[S^{-1}]$, then $T$ satisfies `SatisfiesLeftOre`. -/
theorem satisfiesLeftOre_of_le_of_isUnit : SatisfiesLeftOre T := by
  rw [satisfiesLeftOre_iff]
  intro a t
  have hclear : ∀ q : R[S⁻¹], ∃ (r : R) (s : S),
      numeratorRingHom (S := S) (s : R) * q = numeratorRingHom (S := S) r :=
    OreLocalization.ind fun r s ↦ ⟨r, s, OreLocalization.mul_cancel⟩
  obtain ⟨r, s, hsr⟩ := hclear (numeratorRingHom (S := S) a * ↑(hunit t).unit⁻¹)
  have heq : numeratorRingHom (S := S) ((s : R) * a - r * (t : R)) = 0 := by
    rw [map_sub, map_mul, map_mul, sub_eq_zero]
    have hmul := congr_arg (· * ((hunit t).unit : R[S⁻¹])) hsr
    rw [mul_assoc, mul_assoc, Units.inv_mul, mul_one, (hunit t).unit_spec] at hmul
    exact hmul
  obtain ⟨s', hs'⟩ := numeratorRingHom_eq_zero_iff.mp heq
  rw [mul_sub, sub_eq_zero, ← mul_assoc, ← mul_assoc] at hs'
  exact ⟨(s' : R) * r, ⟨(s' * s : S), hST (s' * s).property⟩, hs'⟩

/-- If $S \le T$ and every element of $T$ maps to a unit in $R[S^{-1}]$, then $T$ admits an
`OreLocalization.OreSet` structure. -/
theorem nonempty_oreSet_of_le_of_isUnit : Nonempty (OreSet T) :=
  nonempty_oreSet_iff_satisfiesLeftOre_and_rightTorsionSet_subset.mpr
    ⟨satisfiesLeftOre_of_le_of_isUnit hST hunit,
      (rightTorsionSet_subset_of_le_of_isUnit hunit).trans
        (leftTorsionSet_eq_of_le_of_isUnit hST hunit).symm.subset⟩

/-- Enlargement of left denominator sets: if $S$ is a left denominator set, $S \le T$, and every
$t \in T$ becomes a unit in $R[S^{-1}]$, then $T$ is also a left denominator set. -/
theorem isLeftDenominatorSet_of_le_of_isUnit (hS : IsLeftDenominatorSet S) :
    IsLeftDenominatorSet T := by
  have : Nontrivial R[S⁻¹] := nontrivial_iff.mpr hS.zero_notMem
  have h0T : (0 : R) ∉ T := fun h0 ↦ by
    have hu : IsUnit (numeratorRingHom (S := S) (0 : R)) := hunit ⟨0, h0⟩
    rw [map_zero] at hu; exact not_isUnit_zero hu
  exact isLeftDenominatorSet_iff_nonempty_oreSet.mpr
    ⟨h0T, nonempty_oreSet_of_le_of_isUnit hST hunit⟩

/-- Enlargement of left denominator sets with prescribed associated ideal: if
$S \in \mathrm{Den}_l(R, I)$, $S \le T$, and every $t \in T$ becomes a unit in $R[S^{-1}]$, then
$T \in \mathrm{Den}_l(R, I)$. -/
theorem isLeftDenominatorSetWith_of_le_of_isUnit {I : TwoSidedIdeal R}
    (hS : IsLeftDenominatorSetWith S I) : IsLeftDenominatorSetWith T I :=
  ⟨isLeftDenominatorSet_of_le_of_isUnit hST hunit hS.1,
    fun r ↦ by rw [leftTorsionSet_eq_of_le_of_isUnit hST hunit, hS.2 r]⟩

end WithLeAndIsUnit

end EnlargementAndSaturation

section RingEquivOfLeOfIsUnit

variable {R : Type*} [Ring R] {S T : Submonoid R} [OreSet S] [OreSet T] (hST : S ≤ T)
  (hunit : ∀ t : T, IsUnit (numeratorRingHom (S := S) (t : R)))

/-- Canonical ring isomorphism $R[T^{-1}] \simeq+* R[S^{-1}]$ whenever $S \le T$ are Ore sets and
every $t \in T$ maps to a unit in $R[S^{-1}]$. -/
noncomputable def ringEquivOfLeOfIsUnit : R[T⁻¹] ≃+* R[S⁻¹] :=
  let fT : T →* (R[S⁻¹])ˣ :=
    { toFun := fun t ↦ (hunit t).unit
      map_one' := Units.ext (by rw [Units.val_one, (hunit 1).unit_spec, OneMemClass.coe_one,
        map_one])
      map_mul' := fun t₁ t₂ ↦ Units.ext (by rw [Units.val_mul, (hunit (t₁ * t₂)).unit_spec,
        (hunit t₁).unit_spec, (hunit t₂).unit_spec, Submonoid.coe_mul, map_mul]) }
  let hfT : ∀ t : T, numeratorRingHom (S := S) (t : R) = fT t :=
    fun t ↦ (hunit t).unit_spec.symm
  let φ : R[T⁻¹] →+* R[S⁻¹] := universalHom (numeratorRingHom (S := S)) fT hfT
  let fS : S →* (R[T⁻¹])ˣ :=
    { toFun := fun s ↦ numeratorUnit (S := T) ⟨s.val, hST s.property⟩
      map_one' := Units.ext (by change ((1 : R) /ₒ (1 : T)) = 1; rw [OreLocalization.one_def])
      map_mul' := fun s₁ s₂ ↦ Units.ext (by
        change (((s₁ : R) * (s₂ : R)) /ₒ (1 : T)) = ((s₁ : R) /ₒ 1) * ((s₂ : R) /ₒ 1)
        rw [mul_div_one]) }
  let hfS : ∀ s : S, numeratorRingHom (S := T) (s : R) = fS s := fun _ ↦ rfl
  let ψ : R[S⁻¹] →+* R[T⁻¹] := universalHom (numeratorRingHom (S := T)) fS hfS
  { toFun := φ
    invFun := ψ
    left_inv := OreLocalization.ind fun r t ↦ by
      have hψ_num : ∀ a : R, ψ (numeratorRingHom (S := S) a) = numeratorRingHom (S := T) a :=
        fun a ↦ universalHom_commutes (numeratorRingHom (S := T)) fS hfS
      let u : (R[S⁻¹])ˣ := (hunit t).unit
      have hu : (u : R[S⁻¹]) = numeratorRingHom (S := S) (t : R) := (hunit t).unit_spec
      have hφ : φ (r /ₒ t) = ↑u⁻¹ * numeratorRingHom (S := S) r := rfl
      refine (numeratorUnit (S := T) t).isUnit.mul_left_cancel ?_
      change numeratorRingHom (S := T) (t : R) * ψ (φ (r /ₒ t)) =
        numeratorRingHom (S := T) (t : R) * (r /ₒ t)
      calc
        numeratorRingHom (S := T) (t : R) * ψ (φ (r /ₒ t))
            = (ψ (u : R[S⁻¹]) * ψ ↑u⁻¹) * numeratorRingHom (S := T) r := by
              rw [hφ, map_mul, hψ_num, ← mul_assoc, hu, hψ_num]
        _ = numeratorRingHom (S := T) r := by rw [← map_mul, Units.mul_inv, map_one, one_mul]
        _ = numeratorRingHom (S := T) (t : R) * (r /ₒ t) :=
              (OreLocalization.mul_cancel (r := r) (s := t) (t := 1)).symm
    right_inv := OreLocalization.ind fun r s ↦ by
      have hψ : ψ (r /ₒ s) = r /ₒ ⟨s.val, hST s.property⟩ := by
        change ((1 : R) /ₒ ⟨s.val, hST s.property⟩) * (r /ₒ 1) = r /ₒ ⟨s.val, hST s.property⟩
        rw [mul_div_one, one_mul]
      let u : (R[S⁻¹])ˣ := (hunit ⟨s.val, hST s.property⟩).unit
      have hu : (u : R[S⁻¹]) = numeratorRingHom (S := S) (s : R) :=
        (hunit ⟨s.val, hST s.property⟩).unit_spec
      rw [hψ]
      refine u.isUnit.mul_left_cancel ?_
      change (u : R[S⁻¹]) * (↑u⁻¹ * numeratorRingHom (S := S) r) = (u : R[S⁻¹]) * (r /ₒ s)
      rw [← mul_assoc, Units.mul_inv, one_mul, hu]
      exact (OreLocalization.mul_cancel (r := r) (s := s) (t := 1)).symm
    map_mul' := φ.map_mul
    map_add' := φ.map_add }

/-- Definitional characterization of the forward ring homomorphism of
`OreLocalization.ringEquivOfLeOfIsUnit` via `OreLocalization.universalHom`. -/
lemma ringEquivOfLeOfIsUnit_def :
    (ringEquivOfLeOfIsUnit hST hunit : R[T⁻¹] →+* R[S⁻¹]) =
      universalHom (numeratorRingHom (S := S))
        { toFun := fun t ↦ (hunit t).unit
          map_one' := Units.ext (by rw [Units.val_one, (hunit 1).unit_spec,
            OneMemClass.coe_one, map_one])
          map_mul' := fun t₁ t₂ ↦ Units.ext (by rw [Units.val_mul,
            (hunit (t₁ * t₂)).unit_spec, (hunit t₁).unit_spec, (hunit t₂).unit_spec,
            Submonoid.coe_mul, map_mul]) }
        (fun t ↦ (hunit t).unit_spec.symm) := rfl

/-- Evaluating `ringEquivOfLeOfIsUnit` on $r /_{\mathrm{o}} t \in R[T^{-1}]$. -/
@[simp, grind =]
theorem ringEquivOfLeOfIsUnit_oreDiv (r : R) (t : T) :
    ringEquivOfLeOfIsUnit hST hunit (r /ₒ t) =
      ↑(hunit t).unit⁻¹ * numeratorRingHom (S := S) r := rfl

/-- `ringEquivOfLeOfIsUnit` intertwines the canonical numerator ring homomorphisms from $R$. -/
@[grind =]
theorem ringEquivOfLeOfIsUnit_numeratorRingHom (r : R) :
    ringEquivOfLeOfIsUnit hST hunit (numeratorRingHom (S := T) r) =
      numeratorRingHom (S := S) r := by
  rw [numeratorRingHom_apply, ringEquivOfLeOfIsUnit_oreDiv]
  have h1 : (hunit 1).unit = 1 :=
    Units.ext (by rw [Units.val_one, (hunit 1).unit_spec, OneMemClass.coe_one, map_one])
  rw [h1, inv_one, Units.val_one, one_mul]

/-- Evaluating the inverse of `ringEquivOfLeOfIsUnit` on $r /_{\mathrm{o}} s \in R[S^{-1}]$. -/
@[simp, grind =]
theorem ringEquivOfLeOfIsUnit_symm_oreDiv (r : R) (s : S) :
    (ringEquivOfLeOfIsUnit hST hunit).symm (r /ₒ s) = r /ₒ ⟨s.val, hST s.property⟩ := by
  change ((1 : R) /ₒ ⟨s.val, hST s.property⟩) * (r /ₒ 1) = r /ₒ ⟨s.val, hST s.property⟩
  rw [mul_div_one, one_mul]

/-- The inverse of `ringEquivOfLeOfIsUnit` intertwines the canonical numerator ring homomorphisms
from $R$. -/
@[grind =]
theorem ringEquivOfLeOfIsUnit_symm_numeratorRingHom (r : R) :
    (ringEquivOfLeOfIsUnit hST hunit).symm (numeratorRingHom (S := S) r) =
      numeratorRingHom (S := T) r := by
  rw [numeratorRingHom_apply, ringEquivOfLeOfIsUnit_symm_oreDiv]
  rfl

end RingEquivOfLeOfIsUnit

end OreLocalization

section ArtinianAndSemisimpleUnits

/-- In a left Artinian ring $Q$, an element $q \in Q$ is a unit if and only if $q$ is a right
non-zero-divisor ($q \in \mathrm{nonZeroDivisorsRight}(Q)$). -/
theorem IsArtinianRing.isUnit_iff_mem_nonZeroDivisorsRight {Q : Type*} [Ring Q]
    [IsArtinianRing Q] {q : Q} : IsUnit q ↔ q ∈ nonZeroDivisorsRight Q := by
  rw [IsArtinianRing.isUnit_iff_isRightRegular, isRightRegular_iff_mem_nonZeroDivisorsRight]

/-- In a semisimple ring $Q$ (which is both left and right Artinian), being a unit, being a
two-sided non-zero-divisor, being a right non-zero-divisor, and being a left non-zero-divisor are
all equivalent. -/
theorem IsSemisimpleRing.isUnit_tfae {Q : Type*} [Ring Q] [IsSemisimpleRing Q] (q : Q) :
    List.TFAE [IsUnit q, q ∈ Q⁰, q ∈ nonZeroDivisorsRight Q, q ∈ nonZeroDivisorsLeft Q] := by
  have : IsArtinianRing Q := inferInstance
  have : IsArtinianRing Qᵐᵒᵖ := inferInstance
  tfae_have 1 ↔ 2 := IsArtinianRing.isUnit_iff_mem_nonZeroDivisors
  tfae_have 1 ↔ 3 := IsArtinianRing.isUnit_iff_mem_nonZeroDivisorsRight
  tfae_have 1 ↔ 4 := by
    rw [IsArtinianRing.isUnit_iff_isLeftRegular, isLeftRegular_iff_mem_nonZeroDivisorsLeft]
  tfae_finish

end ArtinianAndSemisimpleUnits

namespace OreLocalization

section ArtinianAndSemisimpleQuotient

variable {R : Type*} [Ring R] {S : Submonoid R} [OreSet S]

/-- Every Ore set $S \subseteq R$ with trivial left torsion ($\mathrm{leftTorsionSet}(S) = \{0\}$)
consists of two-sided non-zero-divisors ($S \le R^0$). -/
theorem le_nonZeroDivisors_of_leftTorsionSet_eq_zero (h0 : leftTorsionSet S = {0}) : S ≤ R⁰ := by
  have hsub : rightTorsionSet S ⊆ leftTorsionSet S :=
    (nonempty_oreSet_iff_satisfiesLeftOre_and_rightTorsionSet_subset.mp ⟨inferInstance⟩).2
  intro s hs
  refine mem_nonZeroDivisors_iff.mpr ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hmem : y ∈ leftTorsionSet S := ⟨⟨s, hs⟩, hy⟩
    rwa [h0, Set.mem_singleton_iff] at hmem
  · have hmem : y ∈ leftTorsionSet S := hsub ⟨⟨s, hs⟩, hy⟩
    rwa [h0, Set.mem_singleton_iff] at hmem

/-- If $R[S^{-1}]$ is left Artinian and $\mathrm{leftTorsionSet}(S) = \{0\}$, then every right
non-zero-divisor $c \in \mathrm{nonZeroDivisorsRight}(R)$ maps to a unit in $R[S^{-1}]$. -/
theorem isUnit_numeratorRingHom_of_mem_nonZeroDivisorsRight_of_isArtinianRing
    [IsArtinianRing R[S⁻¹]] (h0 : leftTorsionSet S = {0}) {c : R}
    (hc : c ∈ nonZeroDivisorsRight R) : IsUnit (numeratorRingHom (S := S) c) := by
  rw [IsArtinianRing.isUnit_iff_mem_nonZeroDivisorsRight, mem_nonZeroDivisorsRight_iff]
  refine OreLocalization.ind fun r s hrc ↦ ?_
  rw [numeratorRingHom_apply, mul_div_one] at hrc
  have hmem : r * c ∈ leftTorsionSet S := oreDiv_eq_zero_iff_mem_leftTorsionSet.mp hrc
  rw [h0, Set.mem_singleton_iff] at hmem
  rw [(mem_nonZeroDivisorsRight_iff R).mp hc r hmem, zero_oreDiv']

/-- If $R[S^{-1}]$ is left Artinian and $\mathrm{leftTorsionSet}(S) = \{0\}$, then every regular
element $c \in R^0$ maps to a unit in $R[S^{-1}]$. -/
theorem isUnit_numeratorRingHom_of_mem_nonZeroDivisors_of_isArtinianRing
    [IsArtinianRing R[S⁻¹]] (h0 : leftTorsionSet S = {0}) (c : R⁰) :
    IsUnit (numeratorRingHom (S := S) (c : R)) :=
  isUnit_numeratorRingHom_of_mem_nonZeroDivisorsRight_of_isArtinianRing h0
    ((mem_nonZeroDivisorsRight_iff R).mpr (mem_nonZeroDivisors_iff.mp c.property).2)

/-- If $R[S^{-1}]$ is left Artinian and $\mathrm{leftTorsionSet}(S) = \{0\}$, then the regular
submonoid $R^0$ satisfies the left Ore condition. -/
theorem satisfiesLeftOre_nonZeroDivisors_of_isArtinianRing
    [IsArtinianRing R[S⁻¹]] (h0 : leftTorsionSet S = {0}) : SatisfiesLeftOre R⁰ :=
  satisfiesLeftOre_of_le_of_isUnit
    (le_nonZeroDivisors_of_leftTorsionSet_eq_zero h0)
    (isUnit_numeratorRingHom_of_mem_nonZeroDivisors_of_isArtinianRing h0)

/-- If $R[S^{-1}]$ is left Artinian and $\mathrm{leftTorsionSet}(S) = \{0\}$, then the regular
submonoid $R^0$ admits an `OreLocalization.OreSet` structure. -/
theorem nonempty_oreSet_nonZeroDivisors_of_isArtinianRing
    [IsArtinianRing R[S⁻¹]] (h0 : leftTorsionSet S = {0}) : Nonempty (OreSet R⁰) :=
  nonempty_oreSet_of_le_of_isUnit
    (le_nonZeroDivisors_of_leftTorsionSet_eq_zero h0)
    (isUnit_numeratorRingHom_of_mem_nonZeroDivisors_of_isArtinianRing h0)

/-- If $S \in \mathrm{Den}_l(R, \bot)$ and $R[S^{-1}]$ is left Artinian, then
$R^0 \in \mathrm{Den}_l(R, \bot)$. -/
theorem isLeftDenominatorSetWith_nonZeroDivisors_of_isArtinianRing
    [IsArtinianRing R[S⁻¹]] (hS : IsLeftDenominatorSetWith S ⊥) :
    IsLeftDenominatorSetWith R⁰ ⊥ := by
  have h0 : leftTorsionSet S = {0} := Set.ext fun r ↦ by
    rw [← hS.2 r, TwoSidedIdeal.mem_bot, Set.mem_singleton_iff]
  exact isLeftDenominatorSetWith_of_le_of_isUnit
    (le_nonZeroDivisors_of_leftTorsionSet_eq_zero h0)
    (isUnit_numeratorRingHom_of_mem_nonZeroDivisors_of_isArtinianRing h0) hS

section ArtinianGoldieQuotient

variable [OreSet R⁰] [IsArtinianRing R[S⁻¹]] (h0 : leftTorsionSet S = {0})

/-- Canonical ring isomorphism $\mathrm{GoldieQuotient}(R) \simeq+* R[S^{-1}]$ whenever $R[S^{-1}]$
is left Artinian and $\mathrm{leftTorsionSet}(S) = \{0\}$. -/
noncomputable def goldieQuotientRingEquivOfIsArtinianRing : GoldieQuotient R ≃+* R[S⁻¹] :=
  ringEquivOfLeOfIsUnit (le_nonZeroDivisors_of_leftTorsionSet_eq_zero h0)
    (isUnit_numeratorRingHom_of_mem_nonZeroDivisors_of_isArtinianRing h0)

/-- Definitional unfolding of `OreLocalization.goldieQuotientRingEquivOfIsArtinianRing`. -/
lemma goldieQuotientRingEquivOfIsArtinianRing_def :
    goldieQuotientRingEquivOfIsArtinianRing h0 =
      ringEquivOfLeOfIsUnit (le_nonZeroDivisors_of_leftTorsionSet_eq_zero h0)
        (isUnit_numeratorRingHom_of_mem_nonZeroDivisors_of_isArtinianRing h0) := rfl

/-- Evaluating `goldieQuotientRingEquivOfIsArtinianRing` on $r /_{\mathrm{o}} c$. -/
@[simp, grind =]
theorem goldieQuotientRingEquivOfIsArtinianRing_oreDiv (r : R) (c : R⁰) :
    goldieQuotientRingEquivOfIsArtinianRing h0 (r /ₒ c) =
      ↑(isUnit_numeratorRingHom_of_mem_nonZeroDivisors_of_isArtinianRing h0 c).unit⁻¹ *
        numeratorRingHom (S := S) r :=
  ringEquivOfLeOfIsUnit_oreDiv _ _ r c

/-- `goldieQuotientRingEquivOfIsArtinianRing` intertwines the canonical numerator homomorphisms. -/
@[grind =]
theorem goldieQuotientRingEquivOfIsArtinianRing_numeratorRingHom (r : R) :
    goldieQuotientRingEquivOfIsArtinianRing h0 (numeratorRingHom r) =
      numeratorRingHom (S := S) r :=
  ringEquivOfLeOfIsUnit_numeratorRingHom _ _ r

/-- Evaluating the inverse of `goldieQuotientRingEquivOfIsArtinianRing` on $r /_{\mathrm{o}} s$. -/
@[simp, grind =]
theorem goldieQuotientRingEquivOfIsArtinianRing_symm_oreDiv (r : R) (s : S) :
    (goldieQuotientRingEquivOfIsArtinianRing h0).symm (r /ₒ s) =
      r /ₒ ⟨s.val, le_nonZeroDivisors_of_leftTorsionSet_eq_zero h0 s.property⟩ :=
  ringEquivOfLeOfIsUnit_symm_oreDiv _ _ r s

/-- The inverse of `goldieQuotientRingEquivOfIsArtinianRing` intertwines numerator homomorphisms. -/
@[grind =]
theorem goldieQuotientRingEquivOfIsArtinianRing_symm_numeratorRingHom (r : R) :
    (goldieQuotientRingEquivOfIsArtinianRing h0).symm (numeratorRingHom (S := S) r) =
      numeratorRingHom r :=
  ringEquivOfLeOfIsUnit_symm_numeratorRingHom _ _ r

end ArtinianGoldieQuotient

/-- Semisimple specialization: if $R[S^{-1}]$ is semisimple and
$\mathrm{leftTorsionSet}(S) = \{0\}$, then every regular element $c \in R^0$ maps to a unit in
$R[S^{-1}]$. -/
theorem isUnit_numeratorRingHom_of_mem_nonZeroDivisors_of_isSemisimpleRing
    [IsSemisimpleRing R[S⁻¹]] (h0 : leftTorsionSet S = {0}) (c : R⁰) :
    IsUnit (numeratorRingHom (S := S) (c : R)) :=
  isUnit_numeratorRingHom_of_mem_nonZeroDivisors_of_isArtinianRing h0 c

/-- Semisimple specialization: if $R[S^{-1}]$ is semisimple and
$\mathrm{leftTorsionSet}(S) = \{0\}$, then $R^0$ admits an `OreLocalization.OreSet` structure. -/
theorem nonempty_oreSet_nonZeroDivisors_of_isSemisimpleRing
    [IsSemisimpleRing R[S⁻¹]] (h0 : leftTorsionSet S = {0}) : Nonempty (OreSet R⁰) :=
  nonempty_oreSet_nonZeroDivisors_of_isArtinianRing h0

/-- Semisimple specialization: if $S \in \mathrm{Den}_l(R, \bot)$ and $R[S^{-1}]$ is semisimple,
then $R^0 \in \mathrm{Den}_l(R, \bot)$. -/
theorem isLeftDenominatorSetWith_nonZeroDivisors_of_isSemisimpleRing
    [IsSemisimpleRing R[S⁻¹]] (hS : IsLeftDenominatorSetWith S ⊥) :
    IsLeftDenominatorSetWith R⁰ ⊥ :=
  isLeftDenominatorSetWith_nonZeroDivisors_of_isArtinianRing hS

section SemisimpleGoldieQuotient

variable [OreSet R⁰] [IsSemisimpleRing R[S⁻¹]] (h0 : leftTorsionSet S = {0})

/-- Semisimple specialization: canonical ring isomorphism
$\mathrm{GoldieQuotient}(R) \simeq+* R[S^{-1}]$ whenever $R[S^{-1}]$ is semisimple and
$\mathrm{leftTorsionSet}(S) = \{0\}$. -/
noncomputable def goldieQuotientRingEquivOfIsSemisimpleRing : GoldieQuotient R ≃+* R[S⁻¹] :=
  ringEquivOfLeOfIsUnit (le_nonZeroDivisors_of_leftTorsionSet_eq_zero h0)
    (isUnit_numeratorRingHom_of_mem_nonZeroDivisors_of_isSemisimpleRing h0)

/-- Definitional unfolding of `OreLocalization.goldieQuotientRingEquivOfIsSemisimpleRing`. -/
lemma goldieQuotientRingEquivOfIsSemisimpleRing_def :
    goldieQuotientRingEquivOfIsSemisimpleRing h0 =
      ringEquivOfLeOfIsUnit (le_nonZeroDivisors_of_leftTorsionSet_eq_zero h0)
        (isUnit_numeratorRingHom_of_mem_nonZeroDivisors_of_isSemisimpleRing h0) := rfl

/-- Evaluating `goldieQuotientRingEquivOfIsSemisimpleRing` on $r /_{\mathrm{o}} c$. -/
@[simp, grind =]
theorem goldieQuotientRingEquivOfIsSemisimpleRing_oreDiv (r : R) (c : R⁰) :
    goldieQuotientRingEquivOfIsSemisimpleRing h0 (r /ₒ c) =
      ↑(isUnit_numeratorRingHom_of_mem_nonZeroDivisors_of_isSemisimpleRing h0 c).unit⁻¹ *
        numeratorRingHom (S := S) r :=
  ringEquivOfLeOfIsUnit_oreDiv _ _ r c

/-- `goldieQuotientRingEquivOfIsSemisimpleRing` intertwines canonical numerator homomorphisms. -/
@[grind =]
theorem goldieQuotientRingEquivOfIsSemisimpleRing_numeratorRingHom (r : R) :
    goldieQuotientRingEquivOfIsSemisimpleRing h0 (numeratorRingHom r) =
      numeratorRingHom (S := S) r :=
  ringEquivOfLeOfIsUnit_numeratorRingHom _ _ r

/-- Evaluating `(goldieQuotientRingEquivOfIsSemisimpleRing h0).symm` on $r /_{\mathrm{o}} s$. -/
@[simp, grind =]
theorem goldieQuotientRingEquivOfIsSemisimpleRing_symm_oreDiv (r : R) (s : S) :
    (goldieQuotientRingEquivOfIsSemisimpleRing h0).symm (r /ₒ s) =
      r /ₒ ⟨s.val, le_nonZeroDivisors_of_leftTorsionSet_eq_zero h0 s.property⟩ :=
  ringEquivOfLeOfIsUnit_symm_oreDiv _ _ r s

/-- The inverse of `goldieQuotientRingEquivOfIsSemisimpleRing` intertwines numerator homs. -/
@[grind =]
theorem goldieQuotientRingEquivOfIsSemisimpleRing_symm_numeratorRingHom (r : R) :
    (goldieQuotientRingEquivOfIsSemisimpleRing h0).symm (numeratorRingHom (S := S) r) =
      numeratorRingHom r :=
  ringEquivOfLeOfIsUnit_symm_numeratorRingHom _ _ r

end SemisimpleGoldieQuotient

/-- If a torsion-free left Ore localization $R[S^{-1}]$ is semisimple, then $R$ is a semiprime
left Goldie ring. -/
theorem isSemiprimeRing_and_isLeftGoldieRing_of_isSemisimpleRing
    [IsSemisimpleRing R[S⁻¹]] (h0 : leftTorsionSet S = {0}) :
    IsSemiprimeRing R ∧ IsLeftGoldieRing R := by
  obtain ⟨hOre⟩ := nonempty_oreSet_nonZeroDivisors_of_isSemisimpleRing h0
  let _ : OreSet R⁰ := hOre
  have : IsSemisimpleRing (GoldieQuotient R) :=
    (goldieQuotientRingEquivOfIsSemisimpleRing h0).symm.isSemisimpleRing
  exact isSemiprimeRing_and_isLeftGoldieRing_of_isLeftOreLocalization
    GoldieQuotient.isLeftOreLocalization_numeratorRingHom

end ArtinianAndSemisimpleQuotient

section Witnesses

/-- Positive witness: the regular submonoid $\mathbb{Z}^0 \subseteq \mathbb{Z}$ belongs to
$\mathrm{Den}_l(\mathbb{Z}, \bot)$. -/
theorem isLeftDenominatorSetWith_nonZeroDivisors_int :
    IsLeftDenominatorSetWith (nonZeroDivisors ℤ) ⊥ := by
  refine ⟨⟨fun h0 ↦ one_ne_zero ((mem_nonZeroDivisors_iff.mp h0).1 1 (zero_mul 1)),
    satisfiesLeftOre_int, fun r ⟨s, hrs⟩ ↦ ⟨s, by rwa [mul_comm]⟩⟩, fun r ↦ ?_⟩
  rw [TwoSidedIdeal.mem_bot, mem_leftTorsionSet_iff]
  refine ⟨fun hr ↦ ⟨1, by simp [hr]⟩, fun ⟨s, hs⟩ ↦ (mem_nonZeroDivisors_iff.mp s.property).1 r hs⟩

/-- Positive witness: $\mathbb{Z}^0 \subseteq \mathbb{Z}$ is a two-sided denominator set. -/
theorem isDenominatorSet_nonZeroDivisors_int : IsDenominatorSet (nonZeroDivisors ℤ) :=
  ⟨isLeftDenominatorSetWith_nonZeroDivisors_int.isLeftDenominatorSet,
    isLeftDenominatorSetWith_nonZeroDivisors_int.isLeftDenominatorSet.isMultiplicativeSet,
    satisfiesRightOre_int, fun _ ⟨s, hsr⟩ ↦ ⟨s, by rwa [mul_comm]⟩⟩

/-- Positive non-vacuity witness for `OreLocalization.IsDenominatorSet` on $\mathbb{Z}$. -/
theorem exists_isDenominatorSet :
    ∃ (S : Submonoid ℤ) (_ : Nontrivial S), IsDenominatorSet S :=
  ⟨nonZeroDivisors ℤ, nontrivial_nonZeroDivisors_int, isDenominatorSet_nonZeroDivisors_int⟩

/-- Nontrivial nonzero-torsion witness: in $\mathbb{Z} \times \mathbb{Z}$, the submonoid generated
by $(1, 0)$ is a left denominator set whose associated two-sided ideal is the nonzero ideal
spanned by $(0, 1)$. -/
theorem isLeftDenominatorSetWith_powers_prod_int :
    IsLeftDenominatorSetWith (Submonoid.powers ((1, 0) : ℤ × ℤ))
      (TwoSidedIdeal.span {((0, 1) : ℤ × ℤ)}) := by
  let e : ℤ × ℤ := (1, 0)
  have hfst : ∀ n : ℕ, (e ^ n).1 = 1 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ _ _ => simp [pow_succ, e]
  have h0_notMem : (0 : ℤ × ℤ) ∉ Submonoid.powers e := fun ⟨n, hn⟩ ↦ by
    dsimp only at hn; have h1 := congr_arg Prod.fst hn; rw [hfst n] at h1; exact one_ne_zero h1
  refine ⟨⟨h0_notMem, fun a s ↦ ⟨a, s, mul_comm _ _⟩, fun _ ⟨s, hrs⟩ ↦ ⟨s, by rwa [mul_comm]⟩⟩,
    fun r ↦ ?_⟩
  rw [mem_leftTorsionSet_iff]
  refine ⟨fun hr ↦ ?_, fun ⟨⟨s, n, hn⟩, hsr⟩ ↦ ?_⟩
  · have hr1 : r.1 = 0 := by
      induction hr using TwoSidedIdeal.span_induction with
      | mem _ hx => rw [Set.mem_singleton_iff.mp hx]
      | zero => rfl
      | add _ _ _ _ ihx ihy => simp [ihx, ihy]
      | neg _ _ ih => simp [ih]
      | left_absorb _ _ _ ih => simp [ih]
      | right_absorb _ _ _ ih => simp [ih]
    exact ⟨⟨e, 1, pow_one e⟩, Prod.ext (by simp [e, hr1]) (by simp [e])⟩
  · have hr1 : r.1 = 0 := by
      dsimp only at hn; have h1 := congr_arg Prod.fst hsr; change (s * r).1 = 0 at h1
      rw [← hn] at h1; change (e ^ n).1 * r.1 = 0 at h1; rwa [hfst n, one_mul] at h1
    rw [show r = (0, r.2) * (0, 1) from Prod.ext (by simp [hr1]) (by simp)]
    exact TwoSidedIdeal.mul_mem_left _ (0, r.2) (0, 1)
      (TwoSidedIdeal.subset_span (Set.mem_singleton _))

/-- Non-vacuity witness for a nontrivial left denominator set with a nontrivial nonzero associated
two-sided ideal on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem exists_isLeftDenominatorSetWith_ne_bot :
    ∃ (S : Submonoid (ℤ × ℤ)) (_ : Nontrivial S) (I : TwoSidedIdeal (ℤ × ℤ)),
      I ≠ ⊥ ∧ IsLeftDenominatorSetWith S I := by
  let e : ℤ × ℤ := (1, 0)
  have hnt : Nontrivial ↥(Submonoid.powers e) :=
    ⟨⟨⟨1, 0, pow_zero e⟩, ⟨e, 1, pow_one e⟩, fun h ↦
      one_ne_zero (congr_arg (fun x : Submonoid.powers e ↦ x.val.2) h)⟩⟩
  have hne : TwoSidedIdeal.span {((0, 1) : ℤ × ℤ)} ≠ ⊥ := fun hbot ↦ by
    have hmem : ((0, 1) : ℤ × ℤ) ∈ (⊥ : TwoSidedIdeal (ℤ × ℤ)) :=
      hbot ▸ TwoSidedIdeal.subset_span (Set.mem_singleton _)
    rw [TwoSidedIdeal.mem_bot] at hmem; exact one_ne_zero (congr_arg Prod.snd hmem)
  exact ⟨Submonoid.powers e, hnt, TwoSidedIdeal.span {((0, 1) : ℤ × ℤ)}, hne,
    isLeftDenominatorSetWith_powers_prod_int⟩

/-- Negative witness: the full submonoid $\top \subseteq \mathbb{Z}$ fails `IsLeftDenominatorSet`
because $0 \in \top$. -/
theorem not_isLeftDenominatorSet_top_int : ¬ IsLeftDenominatorSet (⊤ : Submonoid ℤ) :=
  fun h ↦ h.zero_notMem (Submonoid.mem_top 0)

/-- Negative witness: in $M_2(\mathbb{Z})$, the nontrivial multiplicative submonoid generated by
$E_{00}$ excludes $0$ yet fails the left Ore condition, hence is not a left denominator set. -/
theorem not_isLeftDenominatorSet_powers_matrix :
    let e : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    Nontrivial ↥(Submonoid.powers e) ∧
      IsMultiplicativeSet (Submonoid.powers e) ∧
      ¬ IsLeftDenominatorSet (Submonoid.powers e) := by
  let e : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let a : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have he00 : ∀ k : ℕ, (e ^ k) 0 0 = 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]; simp [e, ih]
  have hnt : Nontrivial ↥(Submonoid.powers e) :=
    ⟨⟨⟨1, 0, pow_zero e⟩, ⟨e, 1, pow_one e⟩, fun h ↦ by
      have h11 := congr_fun (congr_fun (congr_arg Subtype.val h) 1) 1; simp [e] at h11⟩⟩
  have hmul : IsMultiplicativeSet (Submonoid.powers e) := fun ⟨k, hk⟩ ↦ by
    dsimp only at hk; have h00 := congr_fun (congr_fun hk 0) 0; rw [he00 k] at h00
    exact one_ne_zero h00
  refine ⟨hnt, hmul, fun hden ↦ ?_⟩
  rcases (satisfiesLeftOre_iff.mp hden.satisfiesLeftOre) a ⟨e, 1, pow_one e⟩ with
    ⟨a', ⟨_, n, rfl⟩, heq⟩
  have hea : ∀ k : ℕ, (e ^ k * a) 0 1 = 1 := fun k ↦ by
    induction k with
    | zero => simp [a]
    | succ k ih => rw [pow_succ', mul_assoc, Matrix.mul_apply, Fin.sum_univ_two]; simp [e, ih]
  have ha'e : (a' * e) 0 1 = 0 := by rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [e]
  have h01 := congr_fun (congr_fun heq 0) 1; rw [hea n, ha'e] at h01; exact one_ne_zero h01

/-- Negative non-tautology witness for `OreLocalization.IsLeftDenominatorSet` on a nontrivial ring
and nontrivial multiplicative set. -/
theorem exists_not_isLeftDenominatorSet :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (S : Submonoid R) (_ : Nontrivial S),
      IsMultiplicativeSet S ∧ ¬ IsLeftDenominatorSet S := by
  obtain ⟨hnt, hmul, hnot⟩ := not_isLeftDenominatorSet_powers_matrix
  exact ⟨Matrix (Fin 2) (Fin 2) ℤ, inferInstance, inferInstance, _, hnt, hmul, hnot⟩

end Witnesses

end OreLocalization
