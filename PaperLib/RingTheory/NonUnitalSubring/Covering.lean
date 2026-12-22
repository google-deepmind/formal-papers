module

public import PaperLib.GroupTheory.Coset.SubgroupCover
public import PaperLib.RingTheory.NonUnitalSubring.Quotient

import PaperLib.RingTheory.TwoSidedIdeal.Isomorphism
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Subring and Ideal Covering Numbers of Associative Non-Unital Rings

This module develops the theory of finite proper coverings of associative (not necessarily unital
or commutative) rings `[NonUnitalRing R]` by proper non-unital subrings, proper left ideals, proper
right ideals, and proper two-sided ideals:

1. **Four `ℕ∞` covering numbers and proper cover predicates**:
   `NonUnitalSubring.coveringNumber` ($\sigma_{\mathrm{ring}}(R)$),
   `NonUnitalSubring.leftIdealCoveringNumber` ($\eta_\ell(R)$),
   `NonUnitalSubring.rightIdealCoveringNumber` ($\eta_r(R)$), and
   `TwoSidedIdeal.coveringNumber` ($\eta(R)$), together with `IsProperCover`,
   `IsProperLeftIdealCover`, `IsProperRightIdealCover`, `TwoSidedIdeal.IsProperCover`,
   `IsCoverable` predicates, unfolding `_def`/`_iff` characterizations, and identification of
   `TwoSidedIdeal.coveringNumber R` with covers by `NonUnitalSubring.IsTwoSidedIdeal`.
2. **Fundamental inequalities, opposite-ring duality, and identity obstructions**:
   $3 \le \sigma(R^+) \le \sigma_{\mathrm{ring}}(R) \le \min(\eta_\ell(R), \eta_r(R)) \le
   \max(\eta_\ell(R), \eta_r(R)) \le \eta(R)$, collapse of all five invariants on
   zero-multiplication rings, `RingEquiv` invariance, chiral `MulOpposite` duality (`Rᵐᵒᵖ` swaps
   $\eta_\ell$ and $\eta_r$ while preserving $\sigma_{\mathrm{ring}}$ and $\eta$), commutative
   collapse on `[NonUnitalCommRing R]`, and one- and two-sided identity obstructions (any right
   identity forces $\eta_\ell(R) = \eta(R) = \top$, any left identity forces
   $\eta_r(R) = \eta(R) = \top$, and any unital `[Ring R]` has
   $\eta_\ell(R) = \eta_r(R) = \eta(R) = \top$).
3. **Surjective pullback and quotient invariance**: monotonicity along surjective `R →ₙ+* Q` for
   all four invariants and exact quotient invariance `coveringNumber (R ⧸ I) = coveringNumber R`
   when an optimal proper cover contains a two-sided ideal `I`.

## Main declarations

- `NonUnitalSubring.IsProperCover`, `NonUnitalSubring.IsCoverable`,
  `NonUnitalSubring.coveringNumber`, `NonUnitalSubring.IsProperLeftIdealCover`,
  `NonUnitalSubring.IsLeftIdealCoverable`, `NonUnitalSubring.leftIdealCoveringNumber`,
  `NonUnitalSubring.IsProperRightIdealCover`, `NonUnitalSubring.IsRightIdealCoverable`,
  `NonUnitalSubring.rightIdealCoveringNumber`, `TwoSidedIdeal.IsProperCover`,
  `TwoSidedIdeal.IsCoverable`, `TwoSidedIdeal.coveringNumber`,
  `NonUnitalSubring.twoSidedIdealCoveringNumber_eq`.
- `NonUnitalSubring.addSubgroupCoveringNumber_le_coveringNumber`,
  `NonUnitalSubring.three_le_coveringNumber`,
  `NonUnitalSubring.coveringNumber_le_leftIdealCoveringNumber`,
  `NonUnitalSubring.coveringNumber_le_rightIdealCoveringNumber`,
  `NonUnitalSubring.leftIdealCoveringNumber_le_twoSidedIdealCoveringNumber`,
  `NonUnitalSubring.rightIdealCoveringNumber_le_twoSidedIdealCoveringNumber`,
  `NonUnitalSubring.three_le_idealCoveringNumbers`,
  `NonUnitalSubring.coveringNumber_eq_of_mul_eq_zero`,
  `RingEquiv.nonUnitalSubringCoveringNumber_eq`, `RingEquiv.leftIdealCoveringNumber_eq`,
  `RingEquiv.rightIdealCoveringNumber_eq`, `RingEquiv.twoSidedIdealCoveringNumber_eq`,
  `NonUnitalSubring.coveringNumber_op`, `NonUnitalSubring.leftIdealCoveringNumber_op`,
  `NonUnitalSubring.rightIdealCoveringNumber_op`, `TwoSidedIdeal.coveringNumber_op`,
  `NonUnitalSubring.leftIdealCoveringNumber_eq_twoSided_of_comm`,
  `NonUnitalSubring.leftIdealCoveringNumber_eq_top_of_exists_right_id`,
  `NonUnitalSubring.rightIdealCoveringNumber_eq_top_of_exists_left_id`,
  `NonUnitalSubring.coveringNumber_eq_top_of_isAddCyclic`,
  `NonUnitalSubring.leftIdealCoveringNumber_eq_top_of_ring`,
  `NonUnitalSubring.rightIdealCoveringNumber_eq_top_of_ring`,
  `TwoSidedIdeal.coveringNumber_eq_top_of_ring`.
- `NonUnitalSubring.coveringNumber_le_of_surjective`,
  `NonUnitalSubring.leftIdealCoveringNumber_le_of_surjective`,
  `NonUnitalSubring.rightIdealCoveringNumber_le_of_surjective`,
  `TwoSidedIdeal.coveringNumber_le_of_surjective`,
  `NonUnitalSubring.coveringNumbers_le_quotient`,
  `NonUnitalSubring.coveringNumber_quotient_eq_of_cover`,
  `NonUnitalSubring.leftIdealCoveringNumber_quotient_eq_of_cover`,
  `NonUnitalSubring.rightIdealCoveringNumber_quotient_eq_of_cover`,
  `TwoSidedIdeal.coveringNumber_quotient_eq_of_cover`.

## References

* Malcolm Hoong Wai Chen, *Rings as unions of proper ideals*, arXiv:2508.05455 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

/-! ### 1. Subring and ideal covering predicates and `ℕ∞` invariants -/

namespace NonUnitalSubring

section Defs
variable {R ι : Type*} [NonUnitalRing R]

/-- A finite family `(S i)_{i ∈ s}` of non-unital subrings of `R` is a *proper subring covering* if
every `S i` (`i ∈ s`) is proper (`S i ≠ ⊤`) and their union equals `R`. -/
def IsProperCover (s : Finset ι) (S : ι → NonUnitalSubring R) : Prop :=
  (∀ i ∈ s, S i ≠ ⊤) ∧ (⋃ i ∈ s, (S i : Set R)) = Set.univ

/-- Definitional unfolding of `NonUnitalSubring.IsProperCover`. -/
theorem isProperCover_def (s : Finset ι) (S : ι → NonUnitalSubring R) :
    IsProperCover s S = ((∀ i ∈ s, S i ≠ ⊤) ∧ (⋃ i ∈ s, (S i : Set R)) = Set.univ) := (rfl)

/-- Characterization of `NonUnitalSubring.IsProperCover`. -/
@[simp, grind =]
theorem isProperCover_iff {s : Finset ι} {S : ι → NonUnitalSubring R} :
    IsProperCover s S ↔ (∀ i ∈ s, S i ≠ ⊤) ∧ (⋃ i ∈ s, (S i : Set R)) = Set.univ := Iff.rfl

/-- A finite family `(L i)_{i ∈ s}` of non-unital subrings of `R` is a *proper left ideal covering*
if every `L i` (`i ∈ s`) is a proper left ideal of `R` and their union equals `R`. -/
def IsProperLeftIdealCover (s : Finset ι) (L : ι → NonUnitalSubring R) : Prop :=
  (∀ i ∈ s, (L i).IsLeftIdeal ∧ L i ≠ ⊤) ∧ (⋃ i ∈ s, (L i : Set R)) = Set.univ

/-- Definitional unfolding of `NonUnitalSubring.IsProperLeftIdealCover`. -/
theorem isProperLeftIdealCover_def (s : Finset ι) (L : ι → NonUnitalSubring R) :
    IsProperLeftIdealCover s L =
      ((∀ i ∈ s, (L i).IsLeftIdeal ∧ L i ≠ ⊤) ∧ (⋃ i ∈ s, (L i : Set R)) = Set.univ) := (rfl)

/-- Characterization of `NonUnitalSubring.IsProperLeftIdealCover`. -/
@[simp, grind =]
theorem isProperLeftIdealCover_iff {s : Finset ι} {L : ι → NonUnitalSubring R} :
    IsProperLeftIdealCover s L ↔
      (∀ i ∈ s, (L i).IsLeftIdeal ∧ L i ≠ ⊤) ∧ (⋃ i ∈ s, (L i : Set R)) = Set.univ := Iff.rfl

/-- A finite family `(M i)_{i ∈ s}` of non-unital subrings of `R` is a *proper right ideal
covering* if every `M i` (`i ∈ s`) is a proper right ideal of `R` and their union equals `R`. -/
def IsProperRightIdealCover (s : Finset ι) (M : ι → NonUnitalSubring R) : Prop :=
  (∀ i ∈ s, (M i).IsRightIdeal ∧ M i ≠ ⊤) ∧ (⋃ i ∈ s, (M i : Set R)) = Set.univ

/-- Definitional unfolding of `NonUnitalSubring.IsProperRightIdealCover`. -/
theorem isProperRightIdealCover_def (s : Finset ι) (M : ι → NonUnitalSubring R) :
    IsProperRightIdealCover s M =
      ((∀ i ∈ s, (M i).IsRightIdeal ∧ M i ≠ ⊤) ∧ (⋃ i ∈ s, (M i : Set R)) = Set.univ) := (rfl)

/-- Characterization of `NonUnitalSubring.IsProperRightIdealCover`. -/
@[simp, grind =]
theorem isProperRightIdealCover_iff {s : Finset ι} {M : ι → NonUnitalSubring R} :
    IsProperRightIdealCover s M ↔
      (∀ i ∈ s, (M i).IsRightIdeal ∧ M i ≠ ⊤) ∧ (⋃ i ∈ s, (M i : Set R)) = Set.univ := Iff.rfl

variable (R)

/-- `R` is coverable by finitely many proper non-unital subrings. -/
def IsCoverable : Prop :=
  ∃ (n : ℕ) (S : Fin n → NonUnitalSubring R), (∀ i, S i ≠ ⊤) ∧ (⋃ i, (S i : Set R)) = Set.univ

/-- Definitional unfolding of `NonUnitalSubring.IsCoverable`. -/
theorem isCoverable_def :
    IsCoverable R = ∃ (n : ℕ) (S : Fin n → NonUnitalSubring R),
      (∀ i, S i ≠ ⊤) ∧ (⋃ i, (S i : Set R)) = Set.univ := (rfl)

/-- Characterization of `NonUnitalSubring.IsCoverable`. -/
@[simp, grind =]
theorem isCoverable_iff :
    IsCoverable R ↔ ∃ (n : ℕ) (S : Fin n → NonUnitalSubring R),
      (∀ i, S i ≠ ⊤) ∧ (⋃ i, (S i : Set R)) = Set.univ := Iff.rfl

/-- `R` is coverable by finitely many proper left ideals. -/
def IsLeftIdealCoverable : Prop :=
  ∃ (n : ℕ) (L : Fin n → NonUnitalSubring R),
    (∀ i, (L i).IsLeftIdeal ∧ L i ≠ ⊤) ∧ (⋃ i, (L i : Set R)) = Set.univ

/-- Definitional unfolding of `NonUnitalSubring.IsLeftIdealCoverable`. -/
theorem isLeftIdealCoverable_def :
    IsLeftIdealCoverable R = ∃ (n : ℕ) (L : Fin n → NonUnitalSubring R),
      (∀ i, (L i).IsLeftIdeal ∧ L i ≠ ⊤) ∧ (⋃ i, (L i : Set R)) = Set.univ := (rfl)

/-- Characterization of `NonUnitalSubring.IsLeftIdealCoverable`. -/
@[simp, grind =]
theorem isLeftIdealCoverable_iff :
    IsLeftIdealCoverable R ↔ ∃ (n : ℕ) (L : Fin n → NonUnitalSubring R),
      (∀ i, (L i).IsLeftIdeal ∧ L i ≠ ⊤) ∧ (⋃ i, (L i : Set R)) = Set.univ := Iff.rfl

/-- `R` is coverable by finitely many proper right ideals. -/
def IsRightIdealCoverable : Prop :=
  ∃ (n : ℕ) (M : Fin n → NonUnitalSubring R),
    (∀ i, (M i).IsRightIdeal ∧ M i ≠ ⊤) ∧ (⋃ i, (M i : Set R)) = Set.univ

/-- Definitional unfolding of `NonUnitalSubring.IsRightIdealCoverable`. -/
theorem isRightIdealCoverable_def :
    IsRightIdealCoverable R = ∃ (n : ℕ) (M : Fin n → NonUnitalSubring R),
      (∀ i, (M i).IsRightIdeal ∧ M i ≠ ⊤) ∧ (⋃ i, (M i : Set R)) = Set.univ := (rfl)

/-- Characterization of `NonUnitalSubring.IsRightIdealCoverable`. -/
@[simp, grind =]
theorem isRightIdealCoverable_iff :
    IsRightIdealCoverable R ↔ ∃ (n : ℕ) (M : Fin n → NonUnitalSubring R),
      (∀ i, (M i).IsRightIdeal ∧ M i ≠ ⊤) ∧ (⋃ i, (M i : Set R)) = Set.univ := Iff.rfl

/-- The *non-unital subring covering number* $\sigma_{\mathrm{ring}}(R) \in \mathbb{N}\infty$:
the minimum number of proper non-unital subrings of `R` whose union equals `R`, or `⊤` if none
exist. -/
noncomputable def coveringNumber : ℕ∞ :=
  ⨅ (n : ℕ)
    (_ : ∃ S : Fin n → NonUnitalSubring R, (∀ i, S i ≠ ⊤) ∧ (⋃ i, (S i : Set R)) = Set.univ),
    (n : ℕ∞)

/-- Definitional unfolding of `NonUnitalSubring.coveringNumber`. -/
theorem coveringNumber_def :
    coveringNumber R =
      ⨅ (n : ℕ)
        (_ : ∃ S : Fin n → NonUnitalSubring R, (∀ i, S i ≠ ⊤) ∧ (⋃ i, (S i : Set R)) = Set.univ),
        (n : ℕ∞) := (rfl)

/-- The *left ideal covering number* $\eta_\ell(R) \in \mathbb{N}\infty$: the minimum number of
proper left ideals of `R` whose union equals `R`, or `⊤` if none exist. -/
noncomputable def leftIdealCoveringNumber : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ L : Fin n → NonUnitalSubring R,
      (∀ i, (L i).IsLeftIdeal ∧ L i ≠ ⊤) ∧ (⋃ i, (L i : Set R)) = Set.univ), (n : ℕ∞)

/-- Definitional unfolding of `NonUnitalSubring.leftIdealCoveringNumber`. -/
theorem leftIdealCoveringNumber_def :
    leftIdealCoveringNumber R =
      ⨅ (n : ℕ) (_ : ∃ L : Fin n → NonUnitalSubring R,
          (∀ i, (L i).IsLeftIdeal ∧ L i ≠ ⊤) ∧ (⋃ i, (L i : Set R)) = Set.univ), (n : ℕ∞) := (rfl)

/-- The *right ideal covering number* $\eta_r(R) \in \mathbb{N}\infty$: the minimum number of
proper right ideals of `R` whose union equals `R`, or `⊤` if none exist. -/
noncomputable def rightIdealCoveringNumber : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ M : Fin n → NonUnitalSubring R,
      (∀ i, (M i).IsRightIdeal ∧ M i ≠ ⊤) ∧ (⋃ i, (M i : Set R)) = Set.univ), (n : ℕ∞)

/-- Definitional unfolding of `NonUnitalSubring.rightIdealCoveringNumber`. -/
theorem rightIdealCoveringNumber_def :
    rightIdealCoveringNumber R =
      ⨅ (n : ℕ) (_ : ∃ M : Fin n → NonUnitalSubring R,
          (∀ i, (M i).IsRightIdeal ∧ M i ≠ ⊤) ∧ (⋃ i, (M i : Set R)) = Set.univ), (n : ℕ∞) :=
  (rfl)

variable {R}

/-- Universal lower-bound characterization of `NonUnitalSubring.coveringNumber`. -/
theorem le_coveringNumber_iff {m : ℕ∞} :
    m ≤ coveringNumber R ↔
      ∀ (n : ℕ) (S : Fin n → NonUnitalSubring R),
        (∀ i, S i ≠ ⊤) → (⋃ i, (S i : Set R)) = Set.univ → m ≤ (n : ℕ∞) := by
  simp only [coveringNumber, le_iInf_iff, forall_exists_index, and_imp]

/-- Any proper non-unital subring cover of size `n` bounds `coveringNumber R` above by `n`. -/
theorem coveringNumber_le_of_cover {n : ℕ} (S : Fin n → NonUnitalSubring R)
    (hproper : ∀ i, S i ≠ ⊤) (hcov : (⋃ i, (S i : Set R)) = Set.univ) :
    coveringNumber R ≤ n :=
  iInf₂_le n ⟨S, hproper, hcov⟩

/-- `NonUnitalSubring.coveringNumber R = ⊤` if and only if `R` is not coverable by proper
non-unital subrings. -/
theorem coveringNumber_eq_top_iff : coveringNumber R = ⊤ ↔ ¬ IsCoverable R := by
  simp only [coveringNumber, iInf_eq_top, ENat.natCast_ne_top, imp_false, IsCoverable, not_exists]

/-- `NonUnitalSubring.coveringNumber R ≠ ⊤` if and only if `R` is coverable by proper non-unital
subrings. -/
theorem coveringNumber_ne_top_iff : coveringNumber R ≠ ⊤ ↔ IsCoverable R :=
  coveringNumber_eq_top_iff.not_left

/-- If `NonUnitalSubring.coveringNumber R = n`, there exists a proper subring cover of size `n`. -/
theorem exists_cover_of_coveringNumber_eq_nat {n : ℕ} (h : coveringNumber R = n) :
    ∃ S : Fin n → NonUnitalSubring R, (∀ i, S i ≠ ⊤) ∧ (⋃ i, (S i : Set R)) = Set.univ := by
  by_contra hno
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ coveringNumber R := by
    rw [le_coveringNumber_iff]; intro m S hp hc
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have hm := coveringNumber_le_of_cover S hp hc; rw [h, Nat.cast_le] at hm; omega
    · exact (hno ⟨S, hp, hc⟩).elim
    · exact Nat.cast_le.mpr hgt
  rw [h, Nat.cast_le] at hle; omega

/-- Universal lower-bound characterization of `NonUnitalSubring.leftIdealCoveringNumber`. -/
theorem le_leftIdealCoveringNumber_iff {m : ℕ∞} :
    m ≤ leftIdealCoveringNumber R ↔
      ∀ (n : ℕ) (L : Fin n → NonUnitalSubring R),
        (∀ i, (L i).IsLeftIdeal ∧ L i ≠ ⊤) → (⋃ i, (L i : Set R)) = Set.univ → m ≤ (n : ℕ∞) := by
  simp only [leftIdealCoveringNumber, le_iInf_iff, forall_exists_index, and_imp]

/-- Any proper left-ideal cover of size `n` bounds `leftIdealCoveringNumber R` above by `n`. -/
theorem leftIdealCoveringNumber_le_of_cover {n : ℕ} (L : Fin n → NonUnitalSubring R)
    (hproper : ∀ i, (L i).IsLeftIdeal ∧ L i ≠ ⊤) (hcov : (⋃ i, (L i : Set R)) = Set.univ) :
    leftIdealCoveringNumber R ≤ n :=
  iInf₂_le n ⟨L, hproper, hcov⟩

/-- `leftIdealCoveringNumber R = ⊤` if and only if `R` is not coverable by proper left ideals. -/
theorem leftIdealCoveringNumber_eq_top_iff :
    leftIdealCoveringNumber R = ⊤ ↔ ¬ IsLeftIdealCoverable R := by
  simp only [leftIdealCoveringNumber, iInf_eq_top, ENat.natCast_ne_top, imp_false,
    IsLeftIdealCoverable, not_exists]

/-- `leftIdealCoveringNumber R ≠ ⊤` if and only if `R` is coverable by proper left ideals. -/
theorem leftIdealCoveringNumber_ne_top_iff :
    leftIdealCoveringNumber R ≠ ⊤ ↔ IsLeftIdealCoverable R :=
  leftIdealCoveringNumber_eq_top_iff.not_left

/-- If `leftIdealCoveringNumber R = n`, there exists a proper left-ideal cover of size `n`. -/
theorem exists_cover_of_leftIdealCoveringNumber_eq_nat {n : ℕ}
    (h : leftIdealCoveringNumber R = n) :
    ∃ L : Fin n → NonUnitalSubring R,
      (∀ i, (L i).IsLeftIdeal ∧ L i ≠ ⊤) ∧ (⋃ i, (L i : Set R)) = Set.univ := by
  by_contra hno
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ leftIdealCoveringNumber R := by
    rw [le_leftIdealCoveringNumber_iff]; intro m L hp hc
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have hm := leftIdealCoveringNumber_le_of_cover L hp hc; rw [h, Nat.cast_le] at hm; omega
    · exact (hno ⟨L, hp, hc⟩).elim
    · exact Nat.cast_le.mpr hgt
  rw [h, Nat.cast_le] at hle; omega

/-- Universal lower-bound characterization of `NonUnitalSubring.rightIdealCoveringNumber`. -/
theorem le_rightIdealCoveringNumber_iff {m : ℕ∞} :
    m ≤ rightIdealCoveringNumber R ↔
      ∀ (n : ℕ) (M : Fin n → NonUnitalSubring R),
        (∀ i, (M i).IsRightIdeal ∧ M i ≠ ⊤) → (⋃ i, (M i : Set R)) = Set.univ → m ≤ (n : ℕ∞) := by
  simp only [rightIdealCoveringNumber, le_iInf_iff, forall_exists_index, and_imp]

/-- Any proper right-ideal cover of size `n` bounds `rightIdealCoveringNumber R` above by `n`. -/
theorem rightIdealCoveringNumber_le_of_cover {n : ℕ} (M : Fin n → NonUnitalSubring R)
    (hproper : ∀ i, (M i).IsRightIdeal ∧ M i ≠ ⊤) (hcov : (⋃ i, (M i : Set R)) = Set.univ) :
    rightIdealCoveringNumber R ≤ n :=
  iInf₂_le n ⟨M, hproper, hcov⟩

/-- `rightIdealCoveringNumber R = ⊤` if and only if `R` is not coverable by proper right ideals. -/
theorem rightIdealCoveringNumber_eq_top_iff :
    rightIdealCoveringNumber R = ⊤ ↔ ¬ IsRightIdealCoverable R := by
  simp only [rightIdealCoveringNumber, iInf_eq_top, ENat.natCast_ne_top, imp_false,
    IsRightIdealCoverable, not_exists]

/-- `rightIdealCoveringNumber R ≠ ⊤` if and only if `R` is coverable by proper right ideals. -/
theorem rightIdealCoveringNumber_ne_top_iff :
    rightIdealCoveringNumber R ≠ ⊤ ↔ IsRightIdealCoverable R :=
  rightIdealCoveringNumber_eq_top_iff.not_left

/-- If `rightIdealCoveringNumber R = n`, there exists a proper right-ideal cover of size `n`. -/
theorem exists_cover_of_rightIdealCoveringNumber_eq_nat {n : ℕ}
    (h : rightIdealCoveringNumber R = n) :
    ∃ M : Fin n → NonUnitalSubring R,
      (∀ i, (M i).IsRightIdeal ∧ M i ≠ ⊤) ∧ (⋃ i, (M i : Set R)) = Set.univ := by
  by_contra hno
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ rightIdealCoveringNumber R := by
    rw [le_rightIdealCoveringNumber_iff]; intro m M hp hc
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have hm := rightIdealCoveringNumber_le_of_cover M hp hc; rw [h, Nat.cast_le] at hm; omega
    · exact (hno ⟨M, hp, hc⟩).elim
    · exact Nat.cast_le.mpr hgt
  rw [h, Nat.cast_le] at hle; omega

end Defs

end NonUnitalSubring

namespace TwoSidedIdeal

section Defs
variable {R ι : Type*} [NonUnitalRing R]

/-- A finite family `(I i)_{i ∈ s}` of two-sided ideals of `R` is a *proper two-sided ideal
covering* if every `I i` (`i ∈ s`) is proper (`I i ≠ ⊤`) and their union equals `R`. -/
def IsProperCover (s : Finset ι) (I : ι → TwoSidedIdeal R) : Prop :=
  (∀ i ∈ s, I i ≠ ⊤) ∧ (⋃ i ∈ s, (I i : Set R)) = Set.univ

/-- Definitional unfolding of `TwoSidedIdeal.IsProperCover`. -/
theorem isProperCover_def (s : Finset ι) (I : ι → TwoSidedIdeal R) :
    IsProperCover s I = ((∀ i ∈ s, I i ≠ ⊤) ∧ (⋃ i ∈ s, (I i : Set R)) = Set.univ) := (rfl)

/-- Characterization of `TwoSidedIdeal.IsProperCover`. -/
@[simp, grind =]
theorem isProperCover_iff {s : Finset ι} {I : ι → TwoSidedIdeal R} :
    IsProperCover s I ↔ (∀ i ∈ s, I i ≠ ⊤) ∧ (⋃ i ∈ s, (I i : Set R)) = Set.univ := Iff.rfl

variable (R)

/-- `R` is coverable by finitely many proper two-sided ideals. -/
def IsCoverable : Prop :=
  ∃ (n : ℕ) (I : Fin n → TwoSidedIdeal R), (∀ i, I i ≠ ⊤) ∧ (⋃ i, (I i : Set R)) = Set.univ

/-- Definitional unfolding of `TwoSidedIdeal.IsCoverable`. -/
theorem isCoverable_def :
    IsCoverable R = ∃ (n : ℕ) (I : Fin n → TwoSidedIdeal R),
      (∀ i, I i ≠ ⊤) ∧ (⋃ i, (I i : Set R)) = Set.univ := (rfl)

/-- Characterization of `TwoSidedIdeal.IsCoverable`. -/
@[simp, grind =]
theorem isCoverable_iff :
    IsCoverable R ↔ ∃ (n : ℕ) (I : Fin n → TwoSidedIdeal R),
      (∀ i, I i ≠ ⊤) ∧ (⋃ i, (I i : Set R)) = Set.univ := Iff.rfl

/-- The *two-sided ideal covering number* $\eta(R) \in \mathbb{N}\infty$: the minimum number of
proper two-sided ideals of `R` whose union equals `R`, or `⊤` if none exist. -/
noncomputable def coveringNumber : ℕ∞ :=
  ⨅ (n : ℕ)
    (_ : ∃ I : Fin n → TwoSidedIdeal R, (∀ i, I i ≠ ⊤) ∧ (⋃ i, (I i : Set R)) = Set.univ),
    (n : ℕ∞)

/-- Definitional unfolding of `TwoSidedIdeal.coveringNumber`. -/
theorem coveringNumber_def :
    coveringNumber R =
      ⨅ (n : ℕ)
        (_ : ∃ I : Fin n → TwoSidedIdeal R, (∀ i, I i ≠ ⊤) ∧ (⋃ i, (I i : Set R)) = Set.univ),
        (n : ℕ∞) := (rfl)

variable {R}

/-- Universal lower-bound characterization of `TwoSidedIdeal.coveringNumber`. -/
theorem le_coveringNumber_iff {m : ℕ∞} :
    m ≤ coveringNumber R ↔
      ∀ (n : ℕ) (I : Fin n → TwoSidedIdeal R),
        (∀ i, I i ≠ ⊤) → (⋃ i, (I i : Set R)) = Set.univ → m ≤ (n : ℕ∞) := by
  simp only [coveringNumber, le_iInf_iff, forall_exists_index, and_imp]

/-- Any proper two-sided ideal cover of size `n` bounds `TwoSidedIdeal.coveringNumber R` above by
`n`. -/
theorem coveringNumber_le_of_cover {n : ℕ} (I : Fin n → TwoSidedIdeal R)
    (hproper : ∀ i, I i ≠ ⊤) (hcov : (⋃ i, (I i : Set R)) = Set.univ) :
    coveringNumber R ≤ n :=
  iInf₂_le n ⟨I, hproper, hcov⟩

/-- `TwoSidedIdeal.coveringNumber R = ⊤` if and only if `R` is not coverable by proper two-sided
ideals. -/
theorem coveringNumber_eq_top_iff : coveringNumber R = ⊤ ↔ ¬ IsCoverable R := by
  simp only [coveringNumber, iInf_eq_top, ENat.natCast_ne_top, imp_false, IsCoverable, not_exists]

/-- `TwoSidedIdeal.coveringNumber R ≠ ⊤` if and only if `R` is coverable by proper two-sided
ideals. -/
theorem coveringNumber_ne_top_iff : coveringNumber R ≠ ⊤ ↔ IsCoverable R :=
  coveringNumber_eq_top_iff.not_left

/-- If `TwoSidedIdeal.coveringNumber R = n`, there exists a proper two-sided ideal cover of size
`n`. -/
theorem exists_cover_of_coveringNumber_eq_nat {n : ℕ} (h : coveringNumber R = n) :
    ∃ I : Fin n → TwoSidedIdeal R, (∀ i, I i ≠ ⊤) ∧ (⋃ i, (I i : Set R)) = Set.univ := by
  by_contra hno
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ coveringNumber R := by
    rw [le_coveringNumber_iff]; intro m I hp hc
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have hm := coveringNumber_le_of_cover I hp hc; rw [h, Nat.cast_le] at hm; omega
    · exact (hno ⟨I, hp, hc⟩).elim
    · exact Nat.cast_le.mpr hgt
  rw [h, Nat.cast_le] at hle; omega

/-- Helper converting a `NonUnitalSubring` satisfying `IsTwoSidedIdeal` into a `TwoSidedIdeal`. -/
def ofIsTwoSidedIdeal {S : NonUnitalSubring R} (hS : S.IsTwoSidedIdeal) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' (S : Set R) S.zero_mem (fun hx hy ↦ S.add_mem hx hy) (fun hx ↦ S.neg_mem hx)
    (fun hx ↦ hS.1 hx) (fun hx ↦ hS.2 hx)

/-- Underlying set of `TwoSidedIdeal.ofIsTwoSidedIdeal hS`. -/
@[simp]
theorem coe_ofIsTwoSidedIdeal {S : NonUnitalSubring R} (hS : S.IsTwoSidedIdeal) :
    (ofIsTwoSidedIdeal hS : Set R) = (S : Set R) := by
  ext x; exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- Membership in `TwoSidedIdeal.ofIsTwoSidedIdeal hS` coincides with membership in `S`. -/
@[simp, grind =]
theorem mem_ofIsTwoSidedIdeal {S : NonUnitalSubring R} (hS : S.IsTwoSidedIdeal) {x : R} :
    x ∈ ofIsTwoSidedIdeal hS ↔ x ∈ S := by
  rw [← SetLike.mem_coe, coe_ofIsTwoSidedIdeal, SetLike.mem_coe]

/-- Passing back via `toNonUnitalSubring` recovers `S`. -/
@[simp]
theorem toNonUnitalSubring_ofIsTwoSidedIdeal {S : NonUnitalSubring R} (hS : S.IsTwoSidedIdeal) :
    (ofIsTwoSidedIdeal hS).toNonUnitalSubring = S := by
  ext x
  rw [TwoSidedIdeal.mem_toNonUnitalSubring]
  exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- `TwoSidedIdeal.ofIsTwoSidedIdeal hS = ⊤` if and only if `S = ⊤`. -/
@[simp]
theorem ofIsTwoSidedIdeal_eq_top_iff {S : NonUnitalSubring R} (hS : S.IsTwoSidedIdeal) :
    ofIsTwoSidedIdeal hS = ⊤ ↔ S = ⊤ := by
  rw [← TwoSidedIdeal.toNonUnitalSubring_inj, toNonUnitalSubring_ofIsTwoSidedIdeal,
    TwoSidedIdeal.toNonUnitalSubring_top]

end Defs

end TwoSidedIdeal

namespace NonUnitalSubring

/-- Identification of `TwoSidedIdeal.coveringNumber R` with the infimum over proper covers by
`NonUnitalSubring`s satisfying `IsTwoSidedIdeal`. -/
theorem twoSidedIdealCoveringNumber_eq (R : Type*) [NonUnitalRing R] :
    TwoSidedIdeal.coveringNumber R =
      ⨅ (n : ℕ) (_ : ∃ I : Fin n → NonUnitalSubring R,
          (∀ i, (I i).IsTwoSidedIdeal ∧ I i ≠ ⊤) ∧ (⋃ i, (I i : Set R)) = Set.univ), (n : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun n ⟨I, hp, hc⟩ ↦ TwoSidedIdeal.coveringNumber_le_of_cover
      (fun i ↦ TwoSidedIdeal.ofIsTwoSidedIdeal (hp i).1) (fun i htop ↦ ?_) ?_
    · exact (hp i).2 ((TwoSidedIdeal.ofIsTwoSidedIdeal_eq_top_iff (hp i).1).mp htop)
    · simpa [TwoSidedIdeal.coe_ofIsTwoSidedIdeal] using hc
  · rw [TwoSidedIdeal.le_coveringNumber_iff]; intro n I hp hc
    refine iInf₂_le n ⟨fun i ↦ (I i).toNonUnitalSubring, fun i ↦
      ⟨TwoSidedIdeal.isTwoSidedIdeal_toNonUnitalSubring (I i), fun htop ↦ hp i ?_⟩, ?_⟩
    · rw [← TwoSidedIdeal.toNonUnitalSubring_top] at htop
      exact TwoSidedIdeal.toNonUnitalSubring_inj.mp htop
    · simpa [TwoSidedIdeal.coe_toNonUnitalSubring] using hc

/-! ### 2. Fundamental inequalities, opposite-ring duality, and unital obstructions -/

section InequalitiesAndDuality
variable (R : Type*) [NonUnitalRing R]

/-- The additive subgroup covering number of `R` bounds its non-unital subring covering number
from below: $\sigma(R^+) \le \sigma_{\mathrm{ring}}(R)$. -/
theorem addSubgroupCoveringNumber_le_coveringNumber :
    AddSubgroup.coveringNumber R ≤ coveringNumber R := by
  rw [le_coveringNumber_iff]; intro n S hp hc
  refine AddSubgroup.coveringNumber_le_of_cover (fun i ↦ (S i).toAddSubgroup)
    (fun i htop ↦ hp i (toAddSubgroup_injective htop)) hc

/-- Every associative non-unital ring has subring covering number at least `3`. -/
theorem three_le_coveringNumber : (3 : ℕ∞) ≤ coveringNumber R :=
  (AddSubgroup.three_le_coveringNumber R).trans (addSubgroupCoveringNumber_le_coveringNumber R)

/-- $\sigma_{\mathrm{ring}}(R) \le \eta_\ell(R)$. -/
theorem coveringNumber_le_leftIdealCoveringNumber :
    coveringNumber R ≤ leftIdealCoveringNumber R := by
  rw [le_leftIdealCoveringNumber_iff]; intro n L hp hc
  exact coveringNumber_le_of_cover L (fun i ↦ (hp i).2) hc

/-- $\sigma_{\mathrm{ring}}(R) \le \eta_r(R)$. -/
theorem coveringNumber_le_rightIdealCoveringNumber :
    coveringNumber R ≤ rightIdealCoveringNumber R := by
  rw [le_rightIdealCoveringNumber_iff]; intro n M hp hc
  exact coveringNumber_le_of_cover M (fun i ↦ (hp i).2) hc

/-- $\eta_\ell(R) \le \eta(R)$. -/
theorem leftIdealCoveringNumber_le_twoSidedIdealCoveringNumber :
    leftIdealCoveringNumber R ≤ TwoSidedIdeal.coveringNumber R := by
  rw [TwoSidedIdeal.le_coveringNumber_iff]; intro n I hp hc
  refine leftIdealCoveringNumber_le_of_cover (fun i ↦ (I i).toNonUnitalSubring)
    (fun i ↦ ⟨TwoSidedIdeal.isLeftIdeal_toNonUnitalSubring (I i), fun htop ↦ hp i ?_⟩) ?_
  · rw [← TwoSidedIdeal.toNonUnitalSubring_top] at htop
    exact TwoSidedIdeal.toNonUnitalSubring_inj.mp htop
  · simpa [TwoSidedIdeal.coe_toNonUnitalSubring] using hc

/-- $\eta_r(R) \le \eta(R)$. -/
theorem rightIdealCoveringNumber_le_twoSidedIdealCoveringNumber :
    rightIdealCoveringNumber R ≤ TwoSidedIdeal.coveringNumber R := by
  rw [TwoSidedIdeal.le_coveringNumber_iff]; intro n I hp hc
  refine rightIdealCoveringNumber_le_of_cover (fun i ↦ (I i).toNonUnitalSubring)
    (fun i ↦ ⟨TwoSidedIdeal.isRightIdeal_toNonUnitalSubring (I i), fun htop ↦ hp i ?_⟩) ?_
  · rw [← TwoSidedIdeal.toNonUnitalSubring_top] at htop
    exact TwoSidedIdeal.toNonUnitalSubring_inj.mp htop
  · simpa [TwoSidedIdeal.coe_toNonUnitalSubring] using hc

/-- Every associative non-unital ring has left, right, and two-sided ideal covering numbers at
least `3`. -/
theorem three_le_idealCoveringNumbers :
    (3 : ℕ∞) ≤ leftIdealCoveringNumber R ∧
      (3 : ℕ∞) ≤ rightIdealCoveringNumber R ∧
      (3 : ℕ∞) ≤ TwoSidedIdeal.coveringNumber R :=
  ⟨(three_le_coveringNumber R).trans (coveringNumber_le_leftIdealCoveringNumber R),
    (three_le_coveringNumber R).trans (coveringNumber_le_rightIdealCoveringNumber R),
    (three_le_coveringNumber R).trans
      ((coveringNumber_le_leftIdealCoveringNumber R).trans
        (leftIdealCoveringNumber_le_twoSidedIdealCoveringNumber R))⟩

variable {R}

/-- On any zero-multiplication ring (`∀ x y : R, x * y = 0`), every additive subgroup is a
two-sided ideal, so all five covering invariants coincide with `AddSubgroup.coveringNumber R`. -/
theorem coveringNumber_eq_of_mul_eq_zero (hmul : ∀ x y : R, x * y = 0) :
    coveringNumber R = AddSubgroup.coveringNumber R ∧
      leftIdealCoveringNumber R = AddSubgroup.coveringNumber R ∧
      rightIdealCoveringNumber R = AddSubgroup.coveringNumber R ∧
      TwoSidedIdeal.coveringNumber R = AddSubgroup.coveringNumber R := by
  have htwo_le : TwoSidedIdeal.coveringNumber R ≤ AddSubgroup.coveringNumber R := by
    rw [AddSubgroup.le_coveringNumber_iff]; intro n H hp hc
    let I : Fin n → TwoSidedIdeal R := fun i ↦
      TwoSidedIdeal.mk' (H i : Set R) (H i).zero_mem (fun hx hy ↦ (H i).add_mem hx hy)
        (fun hx ↦ (H i).neg_mem hx)
        (fun {a b} _ ↦ by rw [hmul a b]; exact (H i).zero_mem)
        (fun {a b} _ ↦ by rw [hmul a b]; exact (H i).zero_mem)
    have hcoe : ∀ i, (I i : Set R) = (H i : Set R) := fun i ↦ by
      ext x; exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
    refine TwoSidedIdeal.coveringNumber_le_of_cover I (fun i htop ↦ hp i ?_) ?_
    · rw [eq_top_iff]; intro x _
      have hx : x ∈ (I i : Set R) := by rw [htop]; trivial
      rwa [hcoe i] at hx
    · simpa [hcoe] using hc
  have h1 := addSubgroupCoveringNumber_le_coveringNumber R
  have h2 := coveringNumber_le_leftIdealCoveringNumber R
  have h3 := coveringNumber_le_rightIdealCoveringNumber R
  have h4 := leftIdealCoveringNumber_le_twoSidedIdealCoveringNumber R
  have h5 := rightIdealCoveringNumber_le_twoSidedIdealCoveringNumber R
  exact ⟨le_antisymm (h2.trans (h4.trans htwo_le)) h1,
    le_antisymm (h4.trans htwo_le) (h1.trans h2),
    le_antisymm (h5.trans htwo_le) (h1.trans h3),
    le_antisymm htwo_le (h1.trans (h2.trans h4))⟩

/-- Opposite-ring chiral swap for ideal predicates: `A.op` is a left ideal of `Rᵐᵒᵖ` if and only if
`A` is a right ideal of `R`. -/
@[simp, grind =]
theorem isLeftIdeal_op_iff {A : NonUnitalSubring R} : A.op.IsLeftIdeal ↔ A.IsRightIdeal :=
  ⟨fun h r _x hx ↦ mem_op.mp (h (r := MulOpposite.op r) (x := MulOpposite.op _x) (mem_op.mpr hx)),
   fun h r _x hx ↦ mem_op.mpr (h (r := r.unop) (mem_op.mp hx))⟩

/-- `A.op` is a right ideal of `Rᵐᵒᵖ` if and only if `A` is a left ideal of `R`. -/
@[simp, grind =]
theorem isRightIdeal_op_iff {A : NonUnitalSubring R} : A.op.IsRightIdeal ↔ A.IsLeftIdeal :=
  ⟨fun h r _x hx ↦ mem_op.mp (h (r := MulOpposite.op r) (x := MulOpposite.op _x) (mem_op.mpr hx)),
   fun h r _x hx ↦ mem_op.mpr (h (r := r.unop) (mem_op.mp hx))⟩

/-- `A.op` is a two-sided ideal of `Rᵐᵒᵖ` if and only if `A` is a two-sided ideal of `R`. -/
@[grind =]
theorem isTwoSidedIdeal_op_iff {A : NonUnitalSubring R} :
    A.op.IsTwoSidedIdeal ↔ A.IsTwoSidedIdeal := by
  rw [isTwoSidedIdeal_iff, isTwoSidedIdeal_iff, isLeftIdeal_op_iff, isRightIdeal_op_iff, and_comm]

/-- `B.unop` is a left ideal of `R` if and only if `B` is a right ideal of `Rᵐᵒᵖ`. -/
@[simp, grind =]
theorem isLeftIdeal_unop_iff {B : NonUnitalSubring Rᵐᵒᵖ} :
    B.unop.IsLeftIdeal ↔ B.IsRightIdeal := by
  simpa [op_unop] using (isRightIdeal_op_iff (A := B.unop)).symm

/-- `B.unop` is a right ideal of `R` if and only if `B` is a left ideal of `Rᵐᵒᵖ`. -/
@[simp, grind =]
theorem isRightIdeal_unop_iff {B : NonUnitalSubring Rᵐᵒᵖ} :
    B.unop.IsRightIdeal ↔ B.IsLeftIdeal := by
  simpa [op_unop] using (isLeftIdeal_op_iff (A := B.unop)).symm

/-- `B.unop` is a two-sided ideal of `R` if and only if `B` is a two-sided ideal of `Rᵐᵒᵖ`. -/
@[grind =]
theorem isTwoSidedIdeal_unop_iff {B : NonUnitalSubring Rᵐᵒᵖ} :
    B.unop.IsTwoSidedIdeal ↔ B.IsTwoSidedIdeal := by
  simpa [op_unop] using (isTwoSidedIdeal_op_iff (A := B.unop)).symm

variable (R) in
/-- Opposite-ring invariance of `NonUnitalSubring.coveringNumber`:
$\sigma_{\mathrm{ring}}(R^{\mathrm{op}}) = \sigma_{\mathrm{ring}}(R)$. -/
@[simp]
theorem coveringNumber_op :
    coveringNumber Rᵐᵒᵖ = coveringNumber R := by
  refine le_antisymm ?_ ?_
  · rw [le_coveringNumber_iff]; intro n S hp hc
    refine coveringNumber_le_of_cover (fun i ↦ (S i).op)
      (fun i htop ↦ hp i (congrArg NonUnitalSubring.unop htop)) ?_
    ext x; simp only [Set.mem_iUnion, SetLike.mem_coe, mem_op, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hc.symm ▸ Set.mem_univ x.unop)
  · rw [le_coveringNumber_iff]; intro n S hp hc
    refine coveringNumber_le_of_cover (fun i ↦ (S i).unop)
      (fun i htop ↦ hp i (congrArg NonUnitalSubring.op htop)) ?_
    ext x; simp only [Set.mem_iUnion, SetLike.mem_coe, mem_unop, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hc.symm ▸ Set.mem_univ (MulOpposite.op x))

variable (R) in
/-- **Chiral duality**: $\eta_\ell(R^{\mathrm{op}}) = \eta_r(R)$. -/
@[simp]
theorem leftIdealCoveringNumber_op :
    leftIdealCoveringNumber Rᵐᵒᵖ = rightIdealCoveringNumber R := by
  refine le_antisymm ?_ ?_
  · rw [le_rightIdealCoveringNumber_iff]; intro n M hp hc
    refine leftIdealCoveringNumber_le_of_cover (fun i ↦ (M i).op)
      (fun i ↦ ⟨isLeftIdeal_op_iff.mpr (hp i).1, fun htop ↦ (hp i).2 (congrArg (·.unop) htop)⟩) ?_
    ext x; simp only [Set.mem_iUnion, SetLike.mem_coe, mem_op, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hc.symm ▸ Set.mem_univ x.unop)
  · rw [le_leftIdealCoveringNumber_iff]; intro n L hp hc
    refine rightIdealCoveringNumber_le_of_cover (fun i ↦ (L i).unop)
      (fun i ↦ ⟨isRightIdeal_unop_iff.mpr (hp i).1, fun htop ↦ (hp i).2 (congrArg (·.op) htop)⟩) ?_
    ext x; simp only [Set.mem_iUnion, SetLike.mem_coe, mem_unop, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hc.symm ▸ Set.mem_univ (MulOpposite.op x))

variable (R) in
/-- **Chiral duality**: $\eta_r(R^{\mathrm{op}}) = \eta_\ell(R)$. -/
@[simp]
theorem rightIdealCoveringNumber_op :
    rightIdealCoveringNumber Rᵐᵒᵖ = leftIdealCoveringNumber R := by
  refine le_antisymm ?_ ?_
  · rw [le_leftIdealCoveringNumber_iff]; intro n L hp hc
    refine rightIdealCoveringNumber_le_of_cover (fun i ↦ (L i).op)
      (fun i ↦ ⟨isRightIdeal_op_iff.mpr (hp i).1, fun htop ↦ (hp i).2 (congrArg (·.unop) htop)⟩) ?_
    ext x; simp only [Set.mem_iUnion, SetLike.mem_coe, mem_op, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hc.symm ▸ Set.mem_univ x.unop)
  · rw [le_rightIdealCoveringNumber_iff]; intro n M hp hc
    refine leftIdealCoveringNumber_le_of_cover (fun i ↦ (M i).unop)
      (fun i ↦ ⟨isLeftIdeal_unop_iff.mpr (hp i).1, fun htop ↦ (hp i).2 (congrArg (·.op) htop)⟩) ?_
    ext x; simp only [Set.mem_iUnion, SetLike.mem_coe, mem_unop, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hc.symm ▸ Set.mem_univ (MulOpposite.op x))

end InequalitiesAndDuality

end NonUnitalSubring

namespace TwoSidedIdeal

variable (R : Type*) [NonUnitalRing R] in
/-- Opposite-ring invariance of `TwoSidedIdeal.coveringNumber`:
$\eta(R^{\mathrm{op}}) = \eta(R)$. -/
@[simp]
theorem coveringNumber_op :
    coveringNumber Rᵐᵒᵖ = coveringNumber R := by
  rw [NonUnitalSubring.twoSidedIdealCoveringNumber_eq,
    NonUnitalSubring.twoSidedIdealCoveringNumber_eq]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun n ⟨I, hp, hc⟩ ↦ iInf₂_le n ⟨fun i ↦ (I i).op, fun i ↦
      ⟨NonUnitalSubring.isTwoSidedIdeal_op_iff.mpr (hp i).1,
        fun htop ↦ (hp i).2 (congrArg (·.unop) htop)⟩, ?_⟩
    ext x; simp only [Set.mem_iUnion, SetLike.mem_coe, NonUnitalSubring.mem_op, Set.mem_univ,
      iff_true]
    exact Set.mem_iUnion.mp (hc.symm ▸ Set.mem_univ x.unop)
  · refine le_iInf₂ fun n ⟨I, hp, hc⟩ ↦ iInf₂_le n ⟨fun i ↦ (I i).unop, fun i ↦
      ⟨NonUnitalSubring.isTwoSidedIdeal_unop_iff.mpr (hp i).1,
        fun htop ↦ (hp i).2 (congrArg (·.op) htop)⟩, ?_⟩
    ext x; simp only [Set.mem_iUnion, SetLike.mem_coe, NonUnitalSubring.mem_unop, Set.mem_univ,
      iff_true]
    exact Set.mem_iUnion.mp (hc.symm ▸ Set.mem_univ (MulOpposite.op x))

end TwoSidedIdeal

namespace NonUnitalSubring

section InequalitiesAndDuality
variable {R : Type*} [NonUnitalRing R]

/-- **Right-identity obstruction**: if `R` possesses a right multiplicative identity `e`
(`∀ x : R, x * e = x`), then `leftIdealCoveringNumber R = ⊤` and
`TwoSidedIdeal.coveringNumber R = ⊤`. -/
theorem leftIdealCoveringNumber_eq_top_of_exists_right_id (he : ∃ e : R, ∀ x : R, x * e = x) :
    leftIdealCoveringNumber R = ⊤ ∧ TwoSidedIdeal.coveringNumber R = ⊤ := by
  obtain ⟨e, he⟩ := he
  have hl : leftIdealCoveringNumber R = ⊤ := by
    rw [leftIdealCoveringNumber_eq_top_iff]
    rintro ⟨n, L, hp, hc⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hc.symm ▸ Set.mem_univ e)
    exact (hp i).2 (eq_top_iff.mpr fun x _ ↦ he x ▸ (hp i).1 hi)
  exact ⟨hl, top_unique (hl ▸ leftIdealCoveringNumber_le_twoSidedIdealCoveringNumber R)⟩

/-- **Left-identity obstruction**: if `R` possesses a left multiplicative identity `e`
(`∀ x : R, e * x = x`), then `rightIdealCoveringNumber R = ⊤` and
`TwoSidedIdeal.coveringNumber R = ⊤`. -/
theorem rightIdealCoveringNumber_eq_top_of_exists_left_id (he : ∃ e : R, ∀ x : R, e * x = x) :
    rightIdealCoveringNumber R = ⊤ ∧ TwoSidedIdeal.coveringNumber R = ⊤ := by
  obtain ⟨e, he⟩ := he
  have h_op : ∃ e' : Rᵐᵒᵖ, ∀ x : Rᵐᵒᵖ, x * e' = x :=
    ⟨MulOpposite.op e, fun x ↦ MulOpposite.unop_injective (he x.unop)⟩
  obtain ⟨hl, ht⟩ := leftIdealCoveringNumber_eq_top_of_exists_right_id h_op
  rw [leftIdealCoveringNumber_op] at hl
  rw [TwoSidedIdeal.coveringNumber_op] at ht
  exact ⟨hl, ht⟩

/-- If the additive group of `R` is cyclic (for instance when `R` is generated additively by `1`),
then `NonUnitalSubring.coveringNumber R = ⊤`. -/
theorem coveringNumber_eq_top_of_isAddCyclic [IsAddCyclic R] :
    coveringNumber R = ⊤ :=
  top_unique <| (AddSubgroup.coveringNumber_eq_top_of_isAddCyclic (G := R)) ▸
    addSubgroupCoveringNumber_le_coveringNumber R

end InequalitiesAndDuality

section CommAndUnital

/-- Over a commutative non-unital ring, left, right, and two-sided ideal covering numbers
coincide. -/
theorem leftIdealCoveringNumber_eq_twoSided_of_comm (R : Type*) [NonUnitalCommRing R] :
    leftIdealCoveringNumber R = TwoSidedIdeal.coveringNumber R ∧
      rightIdealCoveringNumber R = TwoSidedIdeal.coveringNumber R := by
  refine ⟨le_antisymm (leftIdealCoveringNumber_le_twoSidedIdealCoveringNumber R) ?_,
    le_antisymm (rightIdealCoveringNumber_le_twoSidedIdealCoveringNumber R) ?_⟩
  · rw [le_leftIdealCoveringNumber_iff, twoSidedIdealCoveringNumber_eq]; intro n L hp hc
    exact iInf₂_le n ⟨L, fun i ↦ ⟨⟨(hp i).1, fun {_ x} hx ↦ mul_comm x _ ▸ (hp i).1 hx⟩,
      (hp i).2⟩, hc⟩
  · rw [le_rightIdealCoveringNumber_iff, twoSidedIdealCoveringNumber_eq]; intro n M hp hc
    exact iInf₂_le n ⟨M, fun i ↦ ⟨⟨fun {_ x} hx ↦ mul_comm _ x ▸ (hp i).1 hx, (hp i).1⟩,
      (hp i).2⟩, hc⟩

/-- In any unital ring `R`, `leftIdealCoveringNumber R = ⊤`. -/
@[simp]
theorem leftIdealCoveringNumber_eq_top_of_ring (R : Type*) [Ring R] :
    leftIdealCoveringNumber R = ⊤ :=
  (leftIdealCoveringNumber_eq_top_of_exists_right_id ⟨1, mul_one⟩).1

/-- In any unital ring `R`, `rightIdealCoveringNumber R = ⊤`. -/
@[simp]
theorem rightIdealCoveringNumber_eq_top_of_ring (R : Type*) [Ring R] :
    rightIdealCoveringNumber R = ⊤ :=
  (rightIdealCoveringNumber_eq_top_of_exists_left_id ⟨1, one_mul⟩).1

/-- The ring `ℤ` has `NonUnitalSubring.coveringNumber ℤ = ⊤`. -/
@[simp]
theorem coveringNumber_int : coveringNumber ℤ = ⊤ :=
  coveringNumber_eq_top_of_isAddCyclic

/-- For every `m : ℕ`, `ZMod m` has `NonUnitalSubring.coveringNumber (ZMod m) = ⊤`. -/
@[simp]
theorem coveringNumber_zmod (m : ℕ) : coveringNumber (ZMod m) = ⊤ :=
  coveringNumber_eq_top_of_isAddCyclic

end CommAndUnital

end NonUnitalSubring

namespace TwoSidedIdeal

/-- In any unital ring `R`, `TwoSidedIdeal.coveringNumber R = ⊤`. -/
@[simp]
theorem coveringNumber_eq_top_of_ring (R : Type*) [Ring R] :
    coveringNumber R = ⊤ :=
  (NonUnitalSubring.leftIdealCoveringNumber_eq_top_of_exists_right_id ⟨1, mul_one⟩).2

end TwoSidedIdeal

namespace NonUnitalSubring

/-! ### 3. Surjective pullback, `RingEquiv` invariance, and quotient descent -/

section QuotientLift
variable {R Q : Type*} [NonUnitalRing R] [NonUnitalRing Q]

/-- Pulling back proper subring covers along a surjective `f : R →ₙ+* Q` gives
$\sigma_{\mathrm{ring}}(R) \le \sigma_{\mathrm{ring}}(Q)$. -/
theorem coveringNumber_le_of_surjective (f : R →ₙ+* Q) (hf : Function.Surjective f) :
    coveringNumber R ≤ coveringNumber Q := by
  rw [le_coveringNumber_iff]; intro n T hp hc
  refine coveringNumber_le_of_cover (fun i ↦ (T i).comap f) (fun i htop ↦ hp i ?_) ?_
  · rw [eq_top_iff]; intro q _; obtain ⟨r, rfl⟩ := hf q
    exact (show r ∈ (T i).comap f by rw [htop]; trivial)
  · ext r; simp only [Set.mem_iUnion, SetLike.mem_coe, mem_comap, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hc.symm ▸ Set.mem_univ (f r))

/-- Pulling back proper left-ideal covers along a surjective `f : R →ₙ+* Q` gives
$\eta_\ell(R) \le \eta_\ell(Q)$. -/
theorem leftIdealCoveringNumber_le_of_surjective (f : R →ₙ+* Q) (hf : Function.Surjective f) :
    leftIdealCoveringNumber R ≤ leftIdealCoveringNumber Q := by
  rw [le_leftIdealCoveringNumber_iff]; intro n L hp hc
  refine leftIdealCoveringNumber_le_of_cover (fun i ↦ (L i).comap f)
    (fun i ↦ ⟨(hp i).1.comap f, fun htop ↦ (hp i).2 ?_⟩) ?_
  · rw [eq_top_iff]; intro q _; obtain ⟨r, rfl⟩ := hf q
    exact (show r ∈ (L i).comap f by rw [htop]; trivial)
  · ext r; simp only [Set.mem_iUnion, SetLike.mem_coe, mem_comap, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hc.symm ▸ Set.mem_univ (f r))

/-- Pulling back proper right-ideal covers along a surjective `f : R →ₙ+* Q` gives
$\eta_r(R) \le \eta_r(Q)$. -/
theorem rightIdealCoveringNumber_le_of_surjective (f : R →ₙ+* Q) (hf : Function.Surjective f) :
    rightIdealCoveringNumber R ≤ rightIdealCoveringNumber Q := by
  rw [le_rightIdealCoveringNumber_iff]; intro n M hp hc
  refine rightIdealCoveringNumber_le_of_cover (fun i ↦ (M i).comap f)
    (fun i ↦ ⟨(hp i).1.comap f, fun htop ↦ (hp i).2 ?_⟩) ?_
  · rw [eq_top_iff]; intro q _; obtain ⟨r, rfl⟩ := hf q
    exact (show r ∈ (M i).comap f by rw [htop]; trivial)
  · ext r; simp only [Set.mem_iUnion, SetLike.mem_coe, mem_comap, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hc.symm ▸ Set.mem_univ (f r))

end QuotientLift

end NonUnitalSubring

namespace TwoSidedIdeal

section QuotientLift
variable {R Q : Type*} [NonUnitalRing R] [NonUnitalRing Q]

/-- Pulling back proper two-sided ideal covers along a surjective `f : R →ₙ+* Q` gives
$\eta(R) \le \eta(Q)$. -/
theorem coveringNumber_le_of_surjective (f : R →ₙ+* Q) (hf : Function.Surjective f) :
    coveringNumber R ≤ coveringNumber Q := by
  rw [le_coveringNumber_iff]; intro n J hp hc
  refine coveringNumber_le_of_cover (fun i ↦ (J i).comap f) (fun i htop ↦ hp i ?_) ?_
  · rw [eq_top_iff]; intro q _; obtain ⟨r, rfl⟩ := hf q
    exact (mem_comap f).mp (htop ▸ mem_top R)
  · ext r; simp only [Set.mem_iUnion, SetLike.mem_coe, mem_comap, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hc.symm ▸ Set.mem_univ (f r))

end QuotientLift

end TwoSidedIdeal

namespace NonUnitalSubring

section QuotientLift
variable {R : Type*} [NonUnitalRing R]

/-- Quotient monotonicity for all four covering invariants. -/
theorem coveringNumbers_le_quotient (I : TwoSidedIdeal R) :
    coveringNumber R ≤ coveringNumber (R ⧸ I) ∧
      leftIdealCoveringNumber R ≤ leftIdealCoveringNumber (R ⧸ I) ∧
      rightIdealCoveringNumber R ≤ rightIdealCoveringNumber (R ⧸ I) ∧
      TwoSidedIdeal.coveringNumber R ≤ TwoSidedIdeal.coveringNumber (R ⧸ I) :=
  ⟨coveringNumber_le_of_surjective (TwoSidedIdeal.Quotient.mk I)
      (TwoSidedIdeal.Quotient.mk_surjective I),
    leftIdealCoveringNumber_le_of_surjective (TwoSidedIdeal.Quotient.mk I)
      (TwoSidedIdeal.Quotient.mk_surjective I),
    rightIdealCoveringNumber_le_of_surjective (TwoSidedIdeal.Quotient.mk I)
      (TwoSidedIdeal.Quotient.mk_surjective I),
    TwoSidedIdeal.coveringNumber_le_of_surjective (TwoSidedIdeal.Quotient.mk I)
      (TwoSidedIdeal.Quotient.mk_surjective I)⟩

private theorem map_quotientMk_ne_top {I : TwoSidedIdeal R} {S : NonUnitalSubring R}
    (hIS : I.toNonUnitalSubring ≤ S) (hS : S ≠ ⊤) :
    S.map (TwoSidedIdeal.Quotient.mk I) ≠ ⊤ := by
  intro htop; apply hS
  have hcm : (S.map (TwoSidedIdeal.Quotient.mk I)).comap (TwoSidedIdeal.Quotient.mk I) = S := by
    rw [comap_map_quotientMk S I, sup_eq_left.mpr hIS]
  rw [← hcm, htop]; ext x; simp

/-- Quotient descent for proper non-unital subring covers containing `I`. -/
theorem coveringNumber_quotient_le_of_cover {n : ℕ} (I : TwoSidedIdeal R)
    (S : Fin n → NonUnitalSubring R) (hproper : ∀ i, S i ≠ ⊤)
    (hcov : (⋃ i, (S i : Set R)) = Set.univ) (hI : ∀ i, I.toNonUnitalSubring ≤ S i) :
    coveringNumber (R ⧸ I) ≤ n := by
  refine coveringNumber_le_of_cover (fun i ↦ (S i).map (TwoSidedIdeal.Quotient.mk I))
    (fun i ↦ map_quotientMk_ne_top (hI i) (hproper i)) ?_
  ext q; obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q
  simp only [Set.mem_iUnion, SetLike.mem_coe, mem_map, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ r)
  exact ⟨i, r, hi, rfl⟩

/-- Exact quotient invariance for `NonUnitalSubring.coveringNumber`. -/
theorem coveringNumber_quotient_eq_of_cover {n : ℕ} (I : TwoSidedIdeal R)
    (hn : coveringNumber R = n) (S : Fin n → NonUnitalSubring R) (hproper : ∀ i, S i ≠ ⊤)
    (hcov : (⋃ i, (S i : Set R)) = Set.univ) (hI : ∀ i, I.toNonUnitalSubring ≤ S i) :
    coveringNumber (R ⧸ I) = coveringNumber R :=
  le_antisymm (hn ▸ coveringNumber_quotient_le_of_cover I S hproper hcov hI)
    (coveringNumbers_le_quotient I).1

/-- Quotient descent for proper left-ideal covers containing `I`. -/
theorem leftIdealCoveringNumber_quotient_le_of_cover {n : ℕ} (I : TwoSidedIdeal R)
    (L : Fin n → NonUnitalSubring R) (hproper : ∀ i, (L i).IsLeftIdeal ∧ L i ≠ ⊤)
    (hcov : (⋃ i, (L i : Set R)) = Set.univ) (hI : ∀ i, I.toNonUnitalSubring ≤ L i) :
    leftIdealCoveringNumber (R ⧸ I) ≤ n := by
  refine leftIdealCoveringNumber_le_of_cover (fun i ↦ (L i).map (TwoSidedIdeal.Quotient.mk I))
    (fun i ↦ ⟨(hproper i).1.map_of_surjective (TwoSidedIdeal.Quotient.mk_surjective I),
      map_quotientMk_ne_top (hI i) (hproper i).2⟩) ?_
  ext q; obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q
  simp only [Set.mem_iUnion, SetLike.mem_coe, mem_map, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ r)
  exact ⟨i, r, hi, rfl⟩

/-- Exact quotient invariance for `NonUnitalSubring.leftIdealCoveringNumber`. -/
theorem leftIdealCoveringNumber_quotient_eq_of_cover {n : ℕ} (I : TwoSidedIdeal R)
    (hn : leftIdealCoveringNumber R = n) (L : Fin n → NonUnitalSubring R)
    (hproper : ∀ i, (L i).IsLeftIdeal ∧ L i ≠ ⊤)
    (hcov : (⋃ i, (L i : Set R)) = Set.univ) (hI : ∀ i, I.toNonUnitalSubring ≤ L i) :
    leftIdealCoveringNumber (R ⧸ I) = leftIdealCoveringNumber R :=
  le_antisymm (hn ▸ leftIdealCoveringNumber_quotient_le_of_cover I L hproper hcov hI)
    (coveringNumbers_le_quotient I).2.1

/-- Quotient descent for proper right-ideal covers containing `I`. -/
theorem rightIdealCoveringNumber_quotient_le_of_cover {n : ℕ} (I : TwoSidedIdeal R)
    (M : Fin n → NonUnitalSubring R) (hproper : ∀ i, (M i).IsRightIdeal ∧ M i ≠ ⊤)
    (hcov : (⋃ i, (M i : Set R)) = Set.univ) (hI : ∀ i, I.toNonUnitalSubring ≤ M i) :
    rightIdealCoveringNumber (R ⧸ I) ≤ n := by
  refine rightIdealCoveringNumber_le_of_cover (fun i ↦ (M i).map (TwoSidedIdeal.Quotient.mk I))
    (fun i ↦ ⟨(hproper i).1.map_of_surjective (TwoSidedIdeal.Quotient.mk_surjective I),
      map_quotientMk_ne_top (hI i) (hproper i).2⟩) ?_
  ext q; obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q
  simp only [Set.mem_iUnion, SetLike.mem_coe, mem_map, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ r)
  exact ⟨i, r, hi, rfl⟩

/-- Exact quotient invariance for `NonUnitalSubring.rightIdealCoveringNumber`. -/
theorem rightIdealCoveringNumber_quotient_eq_of_cover {n : ℕ} (I : TwoSidedIdeal R)
    (hn : rightIdealCoveringNumber R = n) (M : Fin n → NonUnitalSubring R)
    (hproper : ∀ i, (M i).IsRightIdeal ∧ M i ≠ ⊤)
    (hcov : (⋃ i, (M i : Set R)) = Set.univ) (hI : ∀ i, I.toNonUnitalSubring ≤ M i) :
    rightIdealCoveringNumber (R ⧸ I) = rightIdealCoveringNumber R :=
  le_antisymm (hn ▸ rightIdealCoveringNumber_quotient_le_of_cover I M hproper hcov hI)
    (coveringNumbers_le_quotient I).2.2.1

end QuotientLift

end NonUnitalSubring

namespace TwoSidedIdeal

section QuotientLift
variable {R : Type*} [NonUnitalRing R]

/-- Quotient descent for proper two-sided ideal covers containing `I`. -/
theorem coveringNumber_quotient_le_of_cover {n : ℕ} (I : TwoSidedIdeal R)
    (J : Fin n → TwoSidedIdeal R) (hproper : ∀ i, J i ≠ ⊤)
    (hcov : (⋃ i, (J i : Set R)) = Set.univ) (hI : ∀ i, I ≤ J i) :
    coveringNumber (R ⧸ I) ≤ n := by
  have hmk_surj := Quotient.mk_surjective I
  refine coveringNumber_le_of_cover
    (fun i ↦ (J i).map (Quotient.mk I)) (fun i htop ↦ hproper i ?_) ?_
  · have hcm : ((J i).map (Quotient.mk I)).comap (Quotient.mk I) = J i := by
      rw [comap_map_quotientMk (J i) I, sup_eq_left.mpr (hI i)]
    rw [← hcm, htop, comap_top]
  · ext q; obtain ⟨r, rfl⟩ := hmk_surj q
    simp only [Set.mem_iUnion, coe_map_of_surjective hmk_surj, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ r)
    exact ⟨i, r, hi, rfl⟩

/-- Exact quotient invariance for `TwoSidedIdeal.coveringNumber`. -/
theorem coveringNumber_quotient_eq_of_cover {n : ℕ} (I : TwoSidedIdeal R)
    (hn : coveringNumber R = n) (J : Fin n → TwoSidedIdeal R)
    (hproper : ∀ i, J i ≠ ⊤) (hcov : (⋃ i, (J i : Set R)) = Set.univ) (hI : ∀ i, I ≤ J i) :
    coveringNumber (R ⧸ I) = coveringNumber R :=
  le_antisymm (hn ▸ coveringNumber_quotient_le_of_cover I J hproper hcov hI)
    (NonUnitalSubring.coveringNumbers_le_quotient I).2.2.2

end QuotientLift

end TwoSidedIdeal

namespace RingEquiv

section Invariance
variable {R S : Type*} [NonUnitalRing R] [NonUnitalRing S]

/-- Non-unital ring isomorphisms preserve `NonUnitalSubring.coveringNumber`. -/
theorem nonUnitalSubringCoveringNumber_eq (e : R ≃+* S) :
    NonUnitalSubring.coveringNumber R = NonUnitalSubring.coveringNumber S :=
  le_antisymm
    (NonUnitalSubring.coveringNumber_le_of_surjective (e : R →ₙ+* S) e.surjective)
    (NonUnitalSubring.coveringNumber_le_of_surjective (e.symm : S →ₙ+* R) e.symm.surjective)

/-- Non-unital ring isomorphisms preserve `NonUnitalSubring.leftIdealCoveringNumber`. -/
theorem leftIdealCoveringNumber_eq (e : R ≃+* S) :
    NonUnitalSubring.leftIdealCoveringNumber R = NonUnitalSubring.leftIdealCoveringNumber S :=
  le_antisymm
    (NonUnitalSubring.leftIdealCoveringNumber_le_of_surjective (e : R →ₙ+* S) e.surjective)
    (NonUnitalSubring.leftIdealCoveringNumber_le_of_surjective (e.symm : S →ₙ+* R)
      e.symm.surjective)

/-- Non-unital ring isomorphisms preserve `NonUnitalSubring.rightIdealCoveringNumber`. -/
theorem rightIdealCoveringNumber_eq (e : R ≃+* S) :
    NonUnitalSubring.rightIdealCoveringNumber R = NonUnitalSubring.rightIdealCoveringNumber S :=
  le_antisymm
    (NonUnitalSubring.rightIdealCoveringNumber_le_of_surjective (e : R →ₙ+* S) e.surjective)
    (NonUnitalSubring.rightIdealCoveringNumber_le_of_surjective (e.symm : S →ₙ+* R)
      e.symm.surjective)

/-- Non-unital ring isomorphisms preserve `TwoSidedIdeal.coveringNumber`. -/
theorem twoSidedIdealCoveringNumber_eq (e : R ≃+* S) :
    TwoSidedIdeal.coveringNumber R = TwoSidedIdeal.coveringNumber S :=
  le_antisymm
    (TwoSidedIdeal.coveringNumber_le_of_surjective (e : R →ₙ+* S) e.surjective)
    (TwoSidedIdeal.coveringNumber_le_of_surjective (e.symm : S →ₙ+* R) e.symm.surjective)

end Invariance

end RingEquiv
