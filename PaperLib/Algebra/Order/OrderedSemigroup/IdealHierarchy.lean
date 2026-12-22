module

public import PaperLib.Algebra.Order.OrderedSemigroup.SubsetCalculus
public import PaperLib.GroupTheory.Semigroup.LeftIdealCategory
public import Mathlib.Algebra.Order.Monoid.Unbundled.OrderDual
public import Mathlib.Order.Fin.Basic

/-!
# Generalized Ideal Hierarchy, Simplicity, and Regularity in Ordered Semigroups

Extends `PaperLib.Algebra.Order.OrderedSemigroup.Basic` (`IsLeftSemigroupIdeal`,
`IsRightSemigroupIdeal`, `IsSemigroupIdeal`, `principalLeftIdeal`, `principalRightIdeal`,
`IsOrderedRegular`, `IsRegularOrderedSemigroup`),
`PaperLib.Algebra.Order.OrderedSemigroup.SubsetCalculus` (`downClosure`, `IsSubsemigroupSet`), and
`PaperLib.GroupTheory.Semigroup.LeftIdealCategory` (`Semigroup.IsRegular`,
`Semigroup.IsRegularSemigroup`) with:
1. **Ideal characterization bridges, `IsBiIdeal`, `IsQuasiIdeal`, and generated ideals**:
   characterizations of `IsLeftSemigroupIdeal`, `IsRightSemigroupIdeal`, and `IsSemigroupIdeal`;
   the ideal hierarchy `IsLeft/Right/SemigroupIdeal → IsQuasiIdeal → IsBiIdeal → IsSubsemigroupSet`;
   explicit formulas for `leftIdealGen` / `rightIdealGen` (bridged to `principalLeftIdeal` /
   `principalRightIdeal`); and `Q = R ∩ L` for quasi-ideals.
2. **Simplicity and regularity bridges**: `IsLeftSimple`, `IsRightSimple`, principal simplicity
   characterizations, Kehayopulu's criterion `downClosure (R * L) = R ∩ L`, bridges to
   `IsRegularOrderedSemigroup` and `Semigroup.IsRegularSemigroup`, and `MinSemigroup` /
   `Multiplicative ℕ+` benchmarks.

## Main definitions

- `PaperLib.OrderedSemigroup.IsBiIdeal`, `PaperLib.OrderedSemigroup.IsQuasiIdeal`,
  `PaperLib.OrderedSemigroup.leftIdealGen`, `PaperLib.OrderedSemigroup.rightIdealGen`,
  `PaperLib.OrderedSemigroup.IsLeftSimple`, `PaperLib.OrderedSemigroup.IsRightSimple`,
  `PaperLib.OrderedSemigroup.MinSemigroup`.

## Main results

- `PaperLib.OrderedSemigroup.isLeftSemigroupIdeal_isQuasiIdeal`,
  `PaperLib.OrderedSemigroup.isRightSemigroupIdeal_isQuasiIdeal`,
  `PaperLib.OrderedSemigroup.IsQuasiIdeal.isBiIdeal`,
  `isQuasiIdeal_iff_exists_isRightSemigroupIdeal_inter_isLeftSemigroupIdeal`,
  `PaperLib.OrderedSemigroup.isLeftSimple_iff`, `PaperLib.OrderedSemigroup.isRightSimple_iff`,
  `PaperLib.OrderedSemigroup.isRegularOrderedSemigroup_iff_downClosure_mul_eq_inter`.

## References

- L. Fuchs, *Partially Ordered Algebraic Systems*, Pergamon Press, Oxford, 1963.
- T. S. Blyth, *Lattices and Ordered Algebraic Structures*, Springer, London, 2005,
  DOI `10.1007/b139095`.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  DOI `10.1093/oso/9780198511946.001.0001`.
- N. Kehayopulu, *On weakly prime ideals of ordered semigroups*, Math. Japon. 35 (1990), 1051–1056.
- N. Kehayopulu, *On prime, weakly prime ideals in ordered semigroups*, Semigroup Forum 44 (1992),
  341–346, DOI `10.1007/bf02574353`.
- N. Kehayopulu, J. S. Ponizovskiî, and M. Tsingelis, *Bi-ideals in ordered semigroups and ordered
  groups*, J. Math. Sci. 112 (2002), 4353–4354, DOI `10.1023/a:1020347003781`.
- N. Kehayopulu and M. Tsingelis, *On left regular ordered semigroups*, Southeast Asian Bull. Math.
  25 (2002), 609–615, DOI `10.1007/s100120200005`.
* Susmita Mallick, *On m-quasi-ideals in m-regular ordered semigroups*, arXiv:2203.10389 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise PaperLib.OrderedSemigroup

namespace PaperLib.OrderedSemigroup

/-! ### 1. Ideal Bridges, Quasi-Ideals, Bi-Ideals, and Generated One-Sided Ideals -/

section IdealsBasic

variable {A : Type*} [Semigroup A] [Preorder A]

/-- Characterization of `IsLeftSemigroupIdeal L` via `Set.univ * L ⊆ L`. -/
theorem isLeftSemigroupIdeal_iff_mul_subset {L : Set A} :
    IsLeftSemigroupIdeal L ↔ L.Nonempty ∧ IsLowerSet L ∧ Set.univ * L ⊆ L :=
  ⟨fun h ↦ ⟨h.1, h.2.2, Set.mul_subset_iff.mpr fun s _ a ha ↦ h.2.1 s a ha⟩,
   fun h ↦ ⟨h.1, fun s _ ha ↦ h.2.2 (Set.mul_mem_mul (Set.mem_univ s) ha), h.2.1⟩⟩

theorem isLeftSemigroupIdeal_nonempty {L : Set A} (hL : IsLeftSemigroupIdeal L) : L.Nonempty :=
  hL.1

theorem isLeftSemigroupIdeal_isLowerSet {L : Set A} (hL : IsLeftSemigroupIdeal L) : IsLowerSet L :=
  hL.2.2

theorem isLeftSemigroupIdeal_mul_subset {L : Set A} (hL : IsLeftSemigroupIdeal L) :
    Set.univ * L ⊆ L :=
  Set.mul_subset_iff.mpr fun s _ a ha ↦ hL.2.1 s a ha

/-- Every left semigroup ideal equals its downward closure. -/
theorem isLeftSemigroupIdeal_downClosure_eq {L : Set A} (hL : IsLeftSemigroupIdeal L) :
    downClosure L = L :=
  IsLowerSet.downClosure_eq hL.2.2

/-- Every left semigroup ideal is a subsemigroup subset. -/
theorem isLeftSemigroupIdeal_isSubsemigroupSet {L : Set A} (hL : IsLeftSemigroupIdeal L) :
    IsSubsemigroupSet L :=
  ⟨hL.1, (Set.mul_subset_mul_right (Set.subset_univ L)).trans (isLeftSemigroupIdeal_mul_subset hL)⟩

/-- Characterization of `IsRightSemigroupIdeal R` via `R * Set.univ ⊆ R`. -/
theorem isRightSemigroupIdeal_iff_mul_subset {R : Set A} :
    IsRightSemigroupIdeal R ↔ R.Nonempty ∧ IsLowerSet R ∧ R * Set.univ ⊆ R :=
  ⟨fun h ↦ ⟨h.1, h.2.2, Set.mul_subset_iff.mpr fun a ha s _ ↦ h.2.1 a ha s⟩,
   fun h ↦ ⟨h.1, fun _ ha s ↦ h.2.2 (Set.mul_mem_mul ha (Set.mem_univ s)), h.2.1⟩⟩

theorem isRightSemigroupIdeal_nonempty {R : Set A} (hR : IsRightSemigroupIdeal R) : R.Nonempty :=
  hR.1

theorem isRightSemigroupIdeal_isLowerSet {R : Set A} (hR : IsRightSemigroupIdeal R) :
    IsLowerSet R :=
  hR.2.2

theorem isRightSemigroupIdeal_mul_subset {R : Set A} (hR : IsRightSemigroupIdeal R) :
    R * Set.univ ⊆ R :=
  Set.mul_subset_iff.mpr fun a ha s _ ↦ hR.2.1 a ha s

/-- Every right semigroup ideal equals its downward closure. -/
theorem isRightSemigroupIdeal_downClosure_eq {R : Set A} (hR : IsRightSemigroupIdeal R) :
    downClosure R = R :=
  IsLowerSet.downClosure_eq hR.2.2

/-- Every right semigroup ideal is a subsemigroup subset. -/
theorem isRightSemigroupIdeal_isSubsemigroupSet {R : Set A} (hR : IsRightSemigroupIdeal R) :
    IsSubsemigroupSet R :=
  ⟨hR.1, (Set.mul_subset_mul_left (Set.subset_univ R)).trans (isRightSemigroupIdeal_mul_subset hR)⟩

/-- Characterization of `IsSemigroupIdeal I` via `Set.univ * I ⊆ I` and `I * Set.univ ⊆ I`.
-/
theorem isSemigroupIdeal_iff_mul_subset {I : Set A} :
    IsSemigroupIdeal I ↔ I.Nonempty ∧ IsLowerSet I ∧ Set.univ * I ⊆ I ∧ I * Set.univ ⊆ I := by
  rw [isSemigroupIdeal_iff_isLeft_and_isRight, isLeftSemigroupIdeal_iff_mul_subset,
    isRightSemigroupIdeal_iff_mul_subset]
  tauto

theorem isSemigroupIdeal_isLeftSemigroupIdeal {I : Set A} (hI : IsSemigroupIdeal I) :
    IsLeftSemigroupIdeal I :=
  (isSemigroupIdeal_iff_isLeft_and_isRight.mp hI).1

theorem isSemigroupIdeal_isRightSemigroupIdeal {I : Set A} (hI : IsSemigroupIdeal I) :
    IsRightSemigroupIdeal I :=
  (isSemigroupIdeal_iff_isLeft_and_isRight.mp hI).2

theorem isSemigroupIdeal_nonempty {I : Set A} (hI : IsSemigroupIdeal I) : I.Nonempty := hI.1

theorem isSemigroupIdeal_isLowerSet {I : Set A} (hI : IsSemigroupIdeal I) : IsLowerSet I :=
  hI.2.2.2

/-- Every two-sided semigroup ideal equals its downward closure. -/
theorem isSemigroupIdeal_downClosure_eq {I : Set A} (hI : IsSemigroupIdeal I) :
    downClosure I = I :=
  IsLowerSet.downClosure_eq hI.2.2.2

/-- Every two-sided semigroup ideal is a subsemigroup subset. -/
theorem isSemigroupIdeal_isSubsemigroupSet {I : Set A} (hI : IsSemigroupIdeal I) :
    IsSubsemigroupSet I :=
  isLeftSemigroupIdeal_isSubsemigroupSet (isSemigroupIdeal_isLeftSemigroupIdeal hI)

/-- In a nonempty preordered semigroup `A`, `Set.univ` is a two-sided semigroup ideal. -/
theorem isSemigroupIdeal_univ [Nonempty A] : IsSemigroupIdeal (Set.univ : Set A) :=
  ⟨Set.univ_nonempty, fun _ _ _ ↦ Set.mem_univ _, fun _ _ _ ↦ Set.mem_univ _, isLowerSet_univ⟩

/-- A subset `B ⊆ A` is a bi-ideal if `B.Nonempty`, `IsLowerSet B`, `B * B ⊆ B`, and
`B * univ * B ⊆ B`. -/
@[expose] def IsBiIdeal (B : Set A) : Prop :=
  B.Nonempty ∧ IsLowerSet B ∧ B * B ⊆ B ∧ B * Set.univ * B ⊆ B

/-- Definitional formula for `PaperLib.OrderedSemigroup.IsBiIdeal`. -/
theorem isBiIdeal_def (B : Set A) :
    IsBiIdeal B = (B.Nonempty ∧ IsLowerSet B ∧ B * B ⊆ B ∧ B * Set.univ * B ⊆ B) := rfl

@[grind =] theorem isBiIdeal_iff {B : Set A} :
    IsBiIdeal B ↔ B.Nonempty ∧ IsLowerSet B ∧ B * B ⊆ B ∧ B * Set.univ * B ⊆ B := Iff.rfl

theorem IsBiIdeal.nonempty {B : Set A} (hB : IsBiIdeal B) : B.Nonempty := hB.1

theorem IsBiIdeal.isLowerSet {B : Set A} (hB : IsBiIdeal B) : IsLowerSet B := hB.2.1

/-- Every bi-ideal equals its downward closure. -/
theorem IsBiIdeal.downClosure_eq {B : Set A} (hB : IsBiIdeal B) : downClosure B = B :=
  IsLowerSet.downClosure_eq hB.isLowerSet

/-- Every bi-ideal is a subsemigroup subset. -/
theorem IsBiIdeal.isSubsemigroupSet {B : Set A} (hB : IsBiIdeal B) : IsSubsemigroupSet B :=
  ⟨hB.1, hB.2.2.1⟩

/-- A subset `Q ⊆ A` is a quasi-ideal if `Q.Nonempty`, `IsLowerSet Q`, and
`downClosure (Q * univ) ∩ downClosure (univ * Q) ⊆ Q`. -/
@[expose] def IsQuasiIdeal (Q : Set A) : Prop :=
  Q.Nonempty ∧ IsLowerSet Q ∧ downClosure (Q * Set.univ) ∩ downClosure (Set.univ * Q) ⊆ Q

/-- Definitional formula for `PaperLib.OrderedSemigroup.IsQuasiIdeal`. -/
theorem isQuasiIdeal_def (Q : Set A) :
    IsQuasiIdeal Q = (Q.Nonempty ∧ IsLowerSet Q ∧
      downClosure (Q * Set.univ) ∩ downClosure (Set.univ * Q) ⊆ Q) := rfl

@[grind =] theorem isQuasiIdeal_iff {Q : Set A} :
    IsQuasiIdeal Q ↔ Q.Nonempty ∧ IsLowerSet Q ∧
      downClosure (Q * Set.univ) ∩ downClosure (Set.univ * Q) ⊆ Q := Iff.rfl

theorem IsQuasiIdeal.nonempty {Q : Set A} (hQ : IsQuasiIdeal Q) : Q.Nonempty := hQ.1

theorem IsQuasiIdeal.isLowerSet {Q : Set A} (hQ : IsQuasiIdeal Q) : IsLowerSet Q := hQ.2.1

/-- Every quasi-ideal equals its downward closure. -/
theorem IsQuasiIdeal.downClosure_eq {Q : Set A} (hQ : IsQuasiIdeal Q) : downClosure Q = Q :=
  IsLowerSet.downClosure_eq hQ.isLowerSet

/-- Every quasi-ideal is a subsemigroup subset. -/
theorem IsQuasiIdeal.isSubsemigroupSet {Q : Set A} (hQ : IsQuasiIdeal Q) :
    IsSubsemigroupSet Q :=
  ⟨hQ.nonempty, fun _ hx ↦ hQ.2.2
    ⟨subset_downClosure _ (Set.mul_subset_mul_left (Set.subset_univ Q) hx),
      subset_downClosure _ (Set.mul_subset_mul_right (Set.subset_univ Q) hx)⟩⟩

/-- Every left semigroup ideal is a quasi-ideal. -/
theorem isLeftSemigroupIdeal_isQuasiIdeal {L : Set A} (hL : IsLeftSemigroupIdeal L) :
    IsQuasiIdeal L :=
  ⟨hL.1, hL.2.2, Set.inter_subset_right.trans
    ((downClosure_subset_iff hL.2.2).mpr (isLeftSemigroupIdeal_mul_subset hL))⟩

/-- Every right semigroup ideal is a quasi-ideal. -/
theorem isRightSemigroupIdeal_isQuasiIdeal {R : Set A} (hR : IsRightSemigroupIdeal R) :
    IsQuasiIdeal R :=
  ⟨hR.1, hR.2.2, Set.inter_subset_left.trans
    ((downClosure_subset_iff hR.2.2).mpr (isRightSemigroupIdeal_mul_subset hR))⟩

/-- Every two-sided semigroup ideal is a quasi-ideal. -/
theorem isSemigroupIdeal_isQuasiIdeal {I : Set A} (hI : IsSemigroupIdeal I) : IsQuasiIdeal I :=
  isLeftSemigroupIdeal_isQuasiIdeal (isSemigroupIdeal_isLeftSemigroupIdeal hI)

/-- Every quasi-ideal is a bi-ideal. -/
theorem IsQuasiIdeal.isBiIdeal {Q : Set A} (hQ : IsQuasiIdeal Q) : IsBiIdeal Q := by
  refine ⟨hQ.nonempty, hQ.isLowerSet, hQ.isSubsemigroupSet.mul_subset, fun z hz ↦ ?_⟩
  obtain ⟨w, hw, q₂, hq₂, rfl⟩ := Set.mem_mul.mp hz
  obtain ⟨q₁, hq₁, u, -, rfl⟩ := Set.mem_mul.mp hw
  refine hQ.2.2 ⟨?_, subset_downClosure _ (Set.mul_mem_mul (Set.mem_univ (q₁ * u)) hq₂)⟩
  rw [mul_assoc]; exact subset_downClosure _ (Set.mul_mem_mul hq₁ (Set.mem_univ (u * q₂)))

/-- Left semigroup ideal generated by a subset `X ⊆ A`. -/
@[expose] def leftIdealGen (X : Set A) : Set A :=
  ⋂₀ {L : Set A | IsLeftSemigroupIdeal L ∧ X ⊆ L}

/-- Definitional formula for `PaperLib.OrderedSemigroup.leftIdealGen`. -/
theorem leftIdealGen_def (X : Set A) :
    leftIdealGen X = ⋂₀ {L : Set A | IsLeftSemigroupIdeal L ∧ X ⊆ L} := rfl

/-- Every subset `X ⊆ A` is contained in `leftIdealGen X`. -/
theorem subset_leftIdealGen (X : Set A) : X ⊆ leftIdealGen X := fun _ hx _ hL ↦ hL.2 hx

/-- Minimality of `leftIdealGen X` among left semigroup ideals containing `X`. -/
theorem leftIdealGen_minimal {X L : Set A} (hL : IsLeftSemigroupIdeal L) (hXL : X ⊆ L) :
    leftIdealGen X ⊆ L := Set.sInter_subset_of_mem ⟨hL, hXL⟩

/-- For any nonempty subset `X ⊆ A`, `leftIdealGen X` is a left semigroup ideal of `A`. -/
theorem isLeftSemigroupIdeal_leftIdealGen {X : Set A} (hX : X.Nonempty) :
    IsLeftSemigroupIdeal (leftIdealGen X) :=
  ⟨hX.mono (subset_leftIdealGen X), fun s _ hy L hL ↦ hL.1.2.1 s _ (hy L hL),
    isLowerSet_sInter fun _ hL ↦ hL.1.2.2⟩

/-- Right semigroup ideal generated by a subset `X ⊆ A`. -/
@[expose] def rightIdealGen (X : Set A) : Set A :=
  ⋂₀ {R : Set A | IsRightSemigroupIdeal R ∧ X ⊆ R}

/-- Definitional formula for `PaperLib.OrderedSemigroup.rightIdealGen`. -/
theorem rightIdealGen_def (X : Set A) :
    rightIdealGen X = ⋂₀ {R : Set A | IsRightSemigroupIdeal R ∧ X ⊆ R} := rfl

/-- Every subset `X ⊆ A` is contained in `rightIdealGen X`. -/
theorem subset_rightIdealGen (X : Set A) : X ⊆ rightIdealGen X := fun _ hx _ hR ↦ hR.2 hx

/-- Minimality of `rightIdealGen X` among right semigroup ideals containing `X`. -/
theorem rightIdealGen_minimal {X R : Set A} (hR : IsRightSemigroupIdeal R) (hXR : X ⊆ R) :
    rightIdealGen X ⊆ R := Set.sInter_subset_of_mem ⟨hR, hXR⟩

/-- For any nonempty subset `X ⊆ A`, `rightIdealGen X` is a right semigroup ideal of `A`. -/
theorem isRightSemigroupIdeal_rightIdealGen {X : Set A} (hX : X.Nonempty) :
    IsRightSemigroupIdeal (rightIdealGen X) :=
  ⟨hX.mono (subset_rightIdealGen X), fun _ hy s R hR ↦ hR.1.2.1 _ (hy R hR) s,
    isLowerSet_sInter fun _ hR ↦ hR.1.2.2⟩

/-- Characterization of `IsOrderedRegular a` via `downClosure ({a} * Set.univ * {a})`. -/
theorem isOrderedRegular_iff_mem_downClosure {a : A} :
    IsOrderedRegular a ↔ a ∈ downClosure ({a} * Set.univ * {a}) := by
  constructor
  · rintro ⟨x, hx⟩; exact ⟨a * x * a, Set.mul_mem_mul
      (Set.mul_mem_mul (Set.mem_singleton a) (Set.mem_univ x)) (Set.mem_singleton a), hx⟩
  · rintro ⟨z, hz, ha⟩; obtain ⟨w, hw, _, rfl, rfl⟩ := Set.mem_mul.mp hz
    obtain ⟨_, rfl, x, -, rfl⟩ := Set.mem_mul.mp hw; exact ⟨x, ha⟩

end IdealsBasic

/-! ### 2. Left/Right Simplicity, Regularity Bridges, and Kehayopulu's Criterion -/

section GlobalPredicates

/-- `A` is left-simple if every left semigroup ideal of `A` equals `Set.univ`. -/
@[expose] def IsLeftSimple (A : Type*) [Semigroup A] [Preorder A] : Prop :=
  ∀ L : Set A, IsLeftSemigroupIdeal L → L = Set.univ

/-- Definitional formula for `PaperLib.OrderedSemigroup.IsLeftSimple`. -/
theorem isLeftSimple_def (A : Type*) [Semigroup A] [Preorder A] :
    IsLeftSimple A = ∀ L : Set A, IsLeftSemigroupIdeal L → L = Set.univ := rfl

@[grind =] theorem isLeftSimple_iff_forall {A : Type*} [Semigroup A] [Preorder A] :
    IsLeftSimple A ↔ ∀ L : Set A, IsLeftSemigroupIdeal L → L = Set.univ := Iff.rfl

/-- `A` is right-simple if every right semigroup ideal of `A` equals `Set.univ`. -/
@[expose] def IsRightSimple (A : Type*) [Semigroup A] [Preorder A] : Prop :=
  ∀ R : Set A, IsRightSemigroupIdeal R → R = Set.univ

/-- Definitional formula for `PaperLib.OrderedSemigroup.IsRightSimple`. -/
theorem isRightSimple_def (A : Type*) [Semigroup A] [Preorder A] :
    IsRightSimple A = ∀ R : Set A, IsRightSemigroupIdeal R → R = Set.univ := rfl

@[grind =] theorem isRightSimple_iff_forall {A : Type*} [Semigroup A] [Preorder A] :
    IsRightSimple A ↔ ∀ R : Set A, IsRightSemigroupIdeal R → R = Set.univ := Iff.rfl

/-- Bridge between `IsRegularOrderedSemigroup` and `∀ a : A, IsOrderedRegular a`. -/
theorem isRegularOrderedSemigroup_iff_forall_isOrderedRegular {A : Type*}
    [Semigroup A] [PartialOrder A] [MulLeftMono A] [MulRightMono A] :
    IsRegularOrderedSemigroup A ↔ ∀ a : A, IsOrderedRegular a :=
  ⟨fun h ↦ h.orderedRegular, fun h ↦ ⟨h⟩⟩

/-- Every plain regular semigroup (`Semigroup.IsRegular A`) satisfies `IsOrderedRegular a` for all
`a : A` under any preorder. -/
theorem semigroup_isRegular_imp_forall_isOrderedRegular {A : Type*} [Semigroup A] [Preorder A]
    (h : Semigroup.IsRegular A) : ∀ a : A, IsOrderedRegular a := fun a ↦ by
  obtain ⟨x, hx⟩ := isVonNeumannRegularElem_iff.mp ((Semigroup.isRegular_iff.mp h) a)
  exact IsOrderedRegular.of_isSemigroupRegular ⟨x, hx.eq⟩

/-- Every `Semigroup.IsRegularSemigroup A` is an `IsRegularOrderedSemigroup A`. -/
theorem isRegularOrderedSemigroup_of_isRegularSemigroup {A : Type*}
    [Semigroup A] [PartialOrder A] [MulLeftMono A] [MulRightMono A]
    [h : Semigroup.IsRegularSemigroup A] : IsRegularOrderedSemigroup A :=
  ⟨semigroup_isRegular_imp_forall_isOrderedRegular h.isRegular⟩

end GlobalPredicates

section LeftMonoIdeals

variable {A : Type*} [Semigroup A] [Preorder A] [MulLeftMono A]

/-- Explicit downward-closure formula `leftIdealGen X = downClosure (X ∪ Set.univ * X)` for
nonempty `X ⊆ A`. -/
theorem leftIdealGen_eq {X : Set A} (hX : X.Nonempty) :
    leftIdealGen X = downClosure (X ∪ Set.univ * X) := by
  have hL : IsLeftSemigroupIdeal (downClosure (X ∪ Set.univ * X)) := by
    refine ⟨hX.mono (Set.subset_union_left.trans (subset_downClosure _)), fun a y hy ↦ ?_,
      isLowerSet_downClosure _⟩
    obtain ⟨z, hz, hyz⟩ := hy; refine ⟨a * z, Or.inr ?_, mul_le_mul_right hyz a⟩
    rcases hz with hzX | ⟨u, -, x, hxX, rfl⟩
    · exact Set.mul_mem_mul (Set.mem_univ a) hzX
    · rw [← mul_assoc]; exact Set.mul_mem_mul (Set.mem_univ (a * u)) hxX
  exact Set.Subset.antisymm (leftIdealGen_minimal hL (Set.subset_union_left.trans
    (subset_downClosure _))) fun y hy L hL' ↦ (downClosure_subset_iff hL'.1.2.2).mpr
      (Set.union_subset hL'.2 ((Set.mul_subset_mul_left hL'.2).trans
        (isLeftSemigroupIdeal_mul_subset hL'.1))) hy

/-- Singleton generated left ideal agrees with `principalLeftIdeal a`. -/
theorem leftIdealGen_singleton_eq_principalLeftIdeal (a : A) :
    leftIdealGen ({a} : Set A) = principalLeftIdeal a := by
  rw [leftIdealGen_eq (Set.singleton_nonempty a)]
  congr 1; ext x
  simp [eq_comm]

/-- Principal characterization `IsLeftSimple A ↔ ∀ s : A, Set.univ = downClosure (Set.univ * {s})`.
-/
theorem isLeftSimple_iff :
    IsLeftSimple A ↔ ∀ s : A, (Set.univ : Set A) = downClosure ((Set.univ : Set A) * {s}) := by
  constructor
  · intro h s
    refine (h (downClosure ((Set.univ : Set A) * {s})) ⟨⟨s * s, subset_downClosure _
      (Set.mul_mem_mul (Set.mem_univ s) (Set.mem_singleton s))⟩, fun a y hy ↦ ?_,
      isLowerSet_downClosure _⟩).symm
    obtain ⟨z, hz, hyz⟩ := hy; obtain ⟨u, -, t, hts, rfl⟩ := Set.mem_mul.mp hz
    rw [Set.mem_singleton_iff.mp hts] at hyz
    exact ⟨(a * u) * s, Set.mul_mem_mul (Set.mem_univ (a * u)) (Set.mem_singleton s),
      (mul_le_mul_right hyz a).trans_eq (mul_assoc a u s).symm⟩
  · intro hs L hL; obtain ⟨s, hsL⟩ := hL.1; refine Set.eq_univ_of_univ_subset ?_; rw [hs s]
    exact (downClosure_subset_iff hL.2.2).mpr
      ((Set.mul_subset_mul_left (Set.singleton_subset_iff.mpr hsL)).trans
        (isLeftSemigroupIdeal_mul_subset hL))

end LeftMonoIdeals

section RightMonoIdeals

variable {A : Type*} [Semigroup A] [Preorder A] [MulRightMono A]

/-- Explicit downward-closure formula `rightIdealGen X = downClosure (X ∪ X * Set.univ)` for
nonempty `X ⊆ A`. -/
theorem rightIdealGen_eq {X : Set A} (hX : X.Nonempty) :
    rightIdealGen X = downClosure (X ∪ X * Set.univ) := by
  have hR : IsRightSemigroupIdeal (downClosure (X ∪ X * Set.univ)) := by
    refine ⟨hX.mono (Set.subset_union_left.trans (subset_downClosure _)), fun y hy a ↦ ?_,
      isLowerSet_downClosure _⟩
    obtain ⟨z, hz, hyz⟩ := hy; refine ⟨z * a, Or.inr ?_, mul_le_mul_left hyz a⟩
    rcases hz with hzX | ⟨x, hxX, u, -, rfl⟩
    · exact Set.mul_mem_mul hzX (Set.mem_univ a)
    · rw [mul_assoc]; exact Set.mul_mem_mul hxX (Set.mem_univ (u * a))
  exact Set.Subset.antisymm (rightIdealGen_minimal hR (Set.subset_union_left.trans
    (subset_downClosure _))) fun y hy R hR' ↦ (downClosure_subset_iff hR'.1.2.2).mpr
      (Set.union_subset hR'.2 ((Set.mul_subset_mul_right hR'.2).trans
        (isRightSemigroupIdeal_mul_subset hR'.1))) hy

/-- Singleton generated right ideal agrees with `principalRightIdeal a`. -/
theorem rightIdealGen_singleton_eq_principalRightIdeal (a : A) :
    rightIdealGen ({a} : Set A) = principalRightIdeal a := by
  rw [rightIdealGen_eq (Set.singleton_nonempty a)]
  congr 1; ext x
  simp [eq_comm]

/-- Principal characterization `IsRightSimple A ↔ ∀ s : A, Set.univ = downClosure ({s} * univ)`.
-/
theorem isRightSimple_iff :
    IsRightSimple A ↔ ∀ s : A, (Set.univ : Set A) = downClosure ({s} * (Set.univ : Set A)) := by
  constructor
  · intro h s
    refine (h (downClosure ({s} * (Set.univ : Set A))) ⟨⟨s * s, subset_downClosure _
      (Set.mul_mem_mul (Set.mem_singleton s) (Set.mem_univ s))⟩, fun y hy a ↦ ?_,
      isLowerSet_downClosure _⟩).symm
    obtain ⟨z, hz, hyz⟩ := hy; obtain ⟨t, hts, u, -, rfl⟩ := Set.mem_mul.mp hz
    rw [Set.mem_singleton_iff.mp hts] at hyz
    exact ⟨s * (u * a), Set.mul_mem_mul (Set.mem_singleton s) (Set.mem_univ (u * a)),
      (mul_le_mul_left hyz a).trans_eq (mul_assoc s u a)⟩
  · intro hs R hR; obtain ⟨s, hsR⟩ := hR.1; refine Set.eq_univ_of_univ_subset ?_; rw [hs s]
    exact (downClosure_subset_iff hR.2.2).mpr
      ((Set.mul_subset_mul_right (Set.singleton_subset_iff.mpr hsR)).trans
        (isRightSemigroupIdeal_mul_subset hR))

end RightMonoIdeals

section RegularityAndQuasiIdeals

variable {A : Type*} [Semigroup A] [Preorder A] [MulLeftMono A] [MulRightMono A]

/-- A subset `Q ⊆ A` is a quasi-ideal if and only if `Q = R ∩ L` for some right semigroup ideal `R`
and left semigroup ideal `L` of `A`. -/
theorem isQuasiIdeal_iff_exists_isRightSemigroupIdeal_inter_isLeftSemigroupIdeal {Q : Set A} :
    IsQuasiIdeal Q ↔
      ∃ R L : Set A, IsRightSemigroupIdeal R ∧ IsLeftSemigroupIdeal L ∧ Q = R ∩ L := by
  constructor
  · intro hQ
    refine ⟨rightIdealGen Q, leftIdealGen Q, isRightSemigroupIdeal_rightIdealGen hQ.nonempty,
      isLeftSemigroupIdeal_leftIdealGen hQ.nonempty, ?_⟩
    rw [rightIdealGen_eq hQ.nonempty, leftIdealGen_eq hQ.nonempty, downClosure_union,
      downClosure_union, hQ.downClosure_eq, ← Set.union_inter_distrib_left]
    exact (Set.union_eq_left.mpr hQ.2.2).symm
  · rintro ⟨R, L, hR, hL, rfl⟩; obtain ⟨r, hr⟩ := hR.1; obtain ⟨l, hl⟩ := hL.1
    exact ⟨⟨r * l, hR.2.1 r hr l, hL.2.1 r l hl⟩, hR.2.2.inter hL.2.2,
      Set.inter_subset_inter
        ((downClosure_mono (Set.mul_subset_mul_right Set.inter_subset_left)).trans
          ((downClosure_subset_iff hR.2.2).mpr (isRightSemigroupIdeal_mul_subset hR)))
        ((downClosure_mono (Set.mul_subset_mul_left Set.inter_subset_right)).trans
          ((downClosure_subset_iff hL.2.2).mpr (isLeftSemigroupIdeal_mul_subset hL)))⟩

/-- Kehayopulu's theorem (preordered form): every element of `A` is ordered regular if and only if
`downClosure (R * L) = R ∩ L` for every right semigroup ideal `R` and left semigroup ideal `L`. -/
theorem forall_isOrderedRegular_iff_downClosure_mul_eq_inter :
    (∀ a : A, IsOrderedRegular a) ↔
      ∀ R L : Set A, IsRightSemigroupIdeal R → IsLeftSemigroupIdeal L →
        downClosure (R * L) = R ∩ L := by
  constructor
  · intro hreg R L hR hL
    refine Set.Subset.antisymm (Set.subset_inter ?_ ?_) fun a ⟨haR, haL⟩ ↦ ?_
    · exact (downClosure_subset_iff hR.2.2).mpr
        ((Set.mul_subset_mul_left (Set.subset_univ L)).trans (isRightSemigroupIdeal_mul_subset hR))
    · exact (downClosure_subset_iff hL.2.2).mpr
        ((Set.mul_subset_mul_right (Set.subset_univ R)).trans (isLeftSemigroupIdeal_mul_subset hL))
    · obtain ⟨x, hx⟩ := hreg a
      exact ⟨(a * x) * a, Set.mul_mem_mul (hR.2.1 a haR x) haL, hx⟩
  · intro hRL a
    have hmem : a ∈ downClosure (rightIdealGen ({a} : Set A) * leftIdealGen ({a} : Set A)) := by
      rw [hRL _ _ (isRightSemigroupIdeal_rightIdealGen (Set.singleton_nonempty a))
        (isLeftSemigroupIdeal_leftIdealGen (Set.singleton_nonempty a))]
      exact ⟨subset_rightIdealGen _ (Set.mem_singleton a),
        subset_leftIdealGen _ (Set.mem_singleton a)⟩
    rw [rightIdealGen_eq (Set.singleton_nonempty a), leftIdealGen_eq (Set.singleton_nonempty a),
      downClosure_downClosure_mul_downClosure] at hmem
    obtain ⟨w, hw, haw⟩ := hmem; obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hw
    have haw' : a ≤ x * y := haw
    rcases hx with hxa | hx' <;> rcases hy with hya | hy'
    · rw [Set.mem_singleton_iff.mp hxa, Set.mem_singleton_iff.mp hya] at haw'
      exact ⟨a, haw'.trans (mul_le_mul_left haw' a)⟩
    · obtain ⟨v, -, z, hza, rfl⟩ := Set.mem_mul.mp hy'
      rw [Set.mem_singleton_iff.mp hxa, Set.mem_singleton_iff.mp hza, ← mul_assoc] at haw'
      exact ⟨v, haw'⟩
    · obtain ⟨z, hza, u, -, rfl⟩ := Set.mem_mul.mp hx'
      rw [Set.mem_singleton_iff.mp hza, Set.mem_singleton_iff.mp hya] at haw'; exact ⟨u, haw'⟩
    · obtain ⟨z₁, hz₁, u, -, rfl⟩ := Set.mem_mul.mp hx'
      obtain ⟨v, -, z₂, hz₂, rfl⟩ := Set.mem_mul.mp hy'
      rw [Set.mem_singleton_iff.mp hz₁, Set.mem_singleton_iff.mp hz₂] at haw'
      have heq : (a * u) * (v * a) = a * (u * v) * a := by simp only [mul_assoc]
      rw [heq] at haw'; exact ⟨u * v, haw'⟩

end RegularityAndQuasiIdeals

/-- Kehayopulu's theorem for `IsRegularOrderedSemigroup`: `IsRegularOrderedSemigroup A`
holds if and only if `downClosure (R * L) = R ∩ L` for all right and left semigroup ideals. -/
theorem isRegularOrderedSemigroup_iff_downClosure_mul_eq_inter {A : Type*}
    [Semigroup A] [PartialOrder A] [MulLeftMono A] [MulRightMono A] :
    IsRegularOrderedSemigroup A ↔
      ∀ R L : Set A, IsRightSemigroupIdeal R → IsLeftSemigroupIdeal L →
        downClosure (R * L) = R ∩ L :=
  isRegularOrderedSemigroup_iff_forall_isOrderedRegular.trans
    forall_isOrderedRegular_iff_downClosure_mul_eq_inter

/-! ### 3. Concrete Regularity Benchmarks -/

/-- Type wrapper equipping a linearly ordered type `α` with the idempotent meet multiplication
`x * y = min x y`. -/
@[ext] structure MinSemigroup (α : Type*) where
  /-- Underlying element of `α`. -/
  val : α
  deriving DecidableEq

namespace MinSemigroup

section LinearOrder

variable {α : Type*} [LinearOrder α]

instance : CommSemigroup (MinSemigroup α) where
  mul x y := ⟨min x.val y.val⟩
  mul_assoc x y z := MinSemigroup.ext (min_assoc x.val y.val z.val)
  mul_comm x y := MinSemigroup.ext (min_comm x.val y.val)

@[simp] theorem val_mul (x y : MinSemigroup α) : (x * y).val = min x.val y.val := rfl

instance : LinearOrder (MinSemigroup α) :=
  LinearOrder.lift' MinSemigroup.val fun _ _ ↦ MinSemigroup.ext

@[simp] theorem mk_le_mk {x y : α} : (⟨x⟩ : MinSemigroup α) ≤ ⟨y⟩ ↔ x ≤ y := Iff.rfl

instance : MulLeftMono (MinSemigroup α) where elim z _ _ h := inf_le_inf_left z.val h

instance : MulRightMono (MinSemigroup α) where elim z _ _ h := inf_le_inf_right z.val h

/-- Every meet-chain `MinSemigroup α` is a plain regular semigroup (`Semigroup.IsRegular`). -/
theorem isRegular : Semigroup.IsRegular (MinSemigroup α) :=
  Semigroup.isRegular_iff.mpr fun a ↦ isVonNeumannRegularElem_iff.mpr
    ⟨a, isInnerInverse_iff.mpr (MinSemigroup.ext (by simp))⟩

instance instIsRegularSemigroup : Semigroup.IsRegularSemigroup (MinSemigroup α) := ⟨isRegular⟩

/-- Every element of `MinSemigroup α` is ordered regular. -/
theorem forall_isOrderedRegular : ∀ a : MinSemigroup α, IsOrderedRegular a :=
  semigroup_isRegular_imp_forall_isOrderedRegular isRegular

instance instIsRegularOrderedSemigroup : IsRegularOrderedSemigroup (MinSemigroup α) :=
  ⟨forall_isOrderedRegular⟩

end LinearOrder

end MinSemigroup

/-- Positive benchmark: `MinSemigroup (Fin 3)` is a plain regular semigroup. -/
theorem isRegularSemigroup_minSemigroup_fin3 :
    Semigroup.IsRegular (MinSemigroup (Fin 3)) := MinSemigroup.isRegular

/-- Positive benchmark: `MinSemigroup (Fin 3)` is a regular ordered semigroup. -/
theorem isRegularOrderedSemigroup_minSemigroup_fin3 :
    IsRegularOrderedSemigroup (MinSemigroup (Fin 3)) := MinSemigroup.instIsRegularOrderedSemigroup

/-- Separating benchmark: every element of `Multiplicative ℕ+` is ordered regular (`a ≤ a + 1 + a`).
-/
theorem forall_isOrderedRegular_multiplicative_pnat :
    ∀ a : Multiplicative ℕ+, IsOrderedRegular a := fun a ↦ by
  refine ⟨Multiplicative.ofAdd 1, ?_⟩
  change (a.toAdd : ℕ) ≤ (a.toAdd : ℕ) + 1 + (a.toAdd : ℕ); omega

/-- Separating benchmark: `Multiplicative ℕ+` is an `IsRegularOrderedSemigroup`. -/
theorem isRegularOrderedSemigroup_multiplicative_pnat :
    IsRegularOrderedSemigroup (Multiplicative ℕ+) :=
  ⟨forall_isOrderedRegular_multiplicative_pnat⟩

/-- Negative plain-regularity benchmark: `Multiplicative ℕ+` is not a regular semigroup. -/
theorem not_semigroup_isRegular_multiplicative_pnat :
    ¬ Semigroup.IsRegular (Multiplicative ℕ+) := fun h ↦ by
  obtain ⟨x, hx⟩ := isVonNeumannRegularElem_iff.mp
    ((Semigroup.isRegular_iff.mp h) (Multiplicative.ofAdd 1))
  have hval : (1 : ℕ) = 1 + (x.toAdd : ℕ) + 1 :=
    congrArg (fun z : Multiplicative ℕ+ ↦ (z.toAdd : ℕ)) hx.eq.symm
  omega

/-- Negative ordered-regularity benchmark: `(Multiplicative ℕ+)ᵒᵈ` is not ordered regular. -/
theorem not_forall_isOrderedRegular_orderDual_multiplicative_pnat :
    ¬ ∀ a : (Multiplicative ℕ+)ᵒᵈ, IsOrderedRegular a := fun h ↦ by
  obtain ⟨x, hx⟩ := h (OrderDual.toDual (Multiplicative.ofAdd 1))
  have hraw : (1 : ℕ) + ((OrderDual.ofDual x).toAdd : ℕ) + 1 ≤ 1 := hx
  omega

end PaperLib.OrderedSemigroup
