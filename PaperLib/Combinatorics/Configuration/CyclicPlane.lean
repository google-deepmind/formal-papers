module

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Cyclic Projective Planes, Polarities, and Singer's Planar Difference Set Theorem

Cyclic projective planes over `ZMod v`, their equivalence with planar `(q ^ 2 + q + 1, q + 1, 1)`
difference sets and isomorphism with right-translate developments, the canonical involutive
polarity `p ↦ ⟨-p⟩` and its `(q + 1)`-element absolute locus, the Hall–Singer third-order linear
recurrence over finite fields, and Singer's planar difference set and cyclic projective plane
theorems for prime-power orders `q`.

## Main declarations

- `Configuration.CyclicLine.projectivePlaneOfIsDifferenceSet`,
  `Configuration.CyclicLine.order_eq_of_isDifferenceSet`,
  `Configuration.CyclicLine.isDifferenceSet_of_projectivePlane`,
  `Configuration.CyclicLine.nonempty_projectivePlane_iff`: cyclic projective plane equivalence with
  planar `(q ^ 2 + q + 1, q + 1, 1)`-difference sets (`2 ≤ q`).
- `Configuration.CyclicLine.isoDifferenceSetDevelopment`,
  `Finset.IsDifferenceSet.projectivePlaneDifferenceSetDevelopment`,
  `Finset.IsDifferenceSet.order_differenceSetDevelopment_eq`: isomorphism with
  `D.differenceSetDevelopment` and transported `ProjectivePlane` of order `q`.
- `Configuration.cyclicPolarity`, `Configuration.isPolarity_cyclicPolarity`,
  `Configuration.isAbsolutePoint_cyclicPolarity_iff`,
  `Configuration.isAbsoluteLine_cyclicPolarity_iff`,
  `Configuration.cyclicPolarityAbsolutePointEquiv`,
  `Configuration.card_absolutePoints_cyclicPolarity`,
  `Configuration.card_absolutePoints_cyclicPolarity_of_projectivePlane`: canonical involutive
  polarity on `(ZMod n, CyclicLine n D)` and absolute-point bijection with `D` for odd `n`.
- `FiniteField.singerRecurrence`, `FiniteField.singerRecurrence_eq_apply_pow`,
  `FiniteField.exists_irreducible_monic_cubic`,
  `FiniteField.exists_singerRecurrence_isDifferenceSet`: Hall–Singer third-order recurrence,
  irreducible monic cubics over finite fields, and periodic recurrence zero-set difference sets.
- `Finset.exists_isDifferenceSet_planar_of_isPrimePow`,
  `Finset.exists_isDifferenceSet_planar_zero`, `Finset.exists_isDifferenceSet_planar_one`,
  `Configuration.exists_cyclicProjectivePlane_of_isPrimePow`,
  `Configuration.singerThirteenDiffSet`,
  `Configuration.not_isDifferenceSet_zero_one_two_three_zmod_thirteen`: Singer's planar difference
  set theorem, prime-power cyclic projective planes, `q = 0, 1`, and `ZMod 13` witnesses.

## References

* Boris Alexeev, Dustin G. Mixon, *Forbidden Sidon subsets of perfect difference sets, featuring
  a human-assisted proof*, arXiv:2510.19804 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
open scoped Finset

namespace Nat
/-- For every natural number `q`, the planar parameter `q ^ 2 + q + 1` is odd. -/
theorem odd_sq_add_self_add_one (q : ℕ) : Odd (q ^ 2 + q + 1) := by
  have heq : q ^ 2 + q = q * (q + 1) := by ring
  rw [heq]; exact (Nat.even_mul_succ_self q).add_one
end Nat

namespace Finset
private lemma card_filter_add_mem_eq_card_filter_sub_eq {G : Type*} [AddCommGroup G]
    [DecidableEq G] (D : Finset G) (x : G) :
    #(D.filter fun d ↦ d + x ∈ D) = #((D ×ˢ D).filter fun p ↦ p.1 - p.2 = x) := by
  refine Finset.card_bij (fun d _ ↦ (d + x, d)) ?_ (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) ?_
  · intro d hd; rw [mem_filter] at hd
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hd.2, hd.1⟩, add_sub_cancel_left d x⟩
  · rintro ⟨a, b⟩ hp; rw [mem_filter, mem_product] at hp; dsimp at hp
    have hab : b + x = a := by rw [← hp.2]; abel
    exact ⟨b, mem_filter.mpr ⟨hp.1.2, hab.symm ▸ hp.1.1⟩, Prod.ext hab rfl⟩

/-- Any `(v, q + 1, 1)`-difference set in a finite group of order `v` satisfies
`v = q ^ 2 + q + 1`. -/
theorem IsDifferenceSet.eq_sq_add_self_add_one {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {v q : ℕ} {D : Finset G} (hD : D.IsDifferenceSet v (q + 1) 1) :
    v = q ^ 2 + q + 1 := by
  have hvpos : 1 ≤ v := hD.card_group ▸ Fintype.card_pos
  have hmul := hD.mul_sub_one_eq; simp only [add_tsub_cancel_right, one_mul] at hmul
  have hq : (q + 1) * q + 1 = q ^ 2 + q + 1 := by ring
  omega

/-- Every `(v, k, 1)`-difference set on a finite group of cardinality `v > 1` satisfies `2 ≤ k` and
`k < v`. -/
theorem IsDifferenceSet.two_le_and_lt_of_one {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {v k : ℕ} {D : Finset G} (hv : 1 < v) (hD : D.IsDifferenceSet v k 1) :
    2 ≤ k ∧ k < v := by
  have hmul := hD.mul_sub_one_eq; rw [one_mul] at hmul
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k <;> [simp at hmul; simp at hmul; skip] <;> omega
  refine ⟨hk2, ?_⟩; by_contra! hvk
  have h1 : 2 * (v - 1) ≤ k * (k - 1) := Nat.mul_le_mul (by omega) (by omega)
  omega
end Finset
namespace Configuration
namespace CyclicLine
section HallEquivalence
/-- Every `(v, k, m)`-difference set `D` on `ZMod v` (`[NeZero v]`) makes `(ZMod v, CyclicLine v D)`
an `m`-pairwise balanced configuration. -/
theorem isPairwiseBalanced_of_isDifferenceSet {v k m : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsDifferenceSet v k m) : IsPairwiseBalanced (ZMod v) (CyclicLine v D) m :=
  isPairwiseBalanced_of_filter_card_eq fun x hx ↦
    (Finset.card_filter_add_mem_eq_card_filter_sub_eq D x).trans (hD.card_filter_sub_eq hx)

/-- Every `(v, k, m)`-difference set `D` on `ZMod v` (`[NeZero v]`) makes `(ZMod v, CyclicLine v D)`
a `(k, m)`-block design. -/
theorem isBlockDesign_of_isDifferenceSet {v k m : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsDifferenceSet v k m) : IsBlockDesign (ZMod v) (CyclicLine v D) k m where
  pointCount_eq l := (pointCount_eq D l).trans hD.card
  pairLineCount_eq hne := (isPairwiseBalanced_of_isDifferenceSet hD).pairLineCount_eq hne

private lemma exists_notMem_of_card_lt {α : Type*} [Fintype α] {s : Finset α}
    (hs : #s < Fintype.card α) : ∃ x : α, x ∉ s :=
  let ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card (Finset.card_univ (α := α) ▸ hs)
  ⟨x, hx⟩

private lemma card_filter_mem_line {n : ℕ} [NeZero n] (D : Finset (ZMod n)) (l : CyclicLine n D) :
    #(Finset.univ.filter fun p : ZMod n ↦ p ∈ l) = #D := by
  simpa [pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using pointCount_eq D l

private lemma card_filter_mem_point {n : ℕ} [NeZero n] (D : Finset (ZMod n)) (p : ZMod n) :
    #(Finset.univ.filter fun l : CyclicLine n D ↦ p ∈ l) = #D := by
  simpa [lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using lineCount_eq D p

/-- A planar `(v, q + 1, 1)`-difference set `D` on `ZMod v` with `2 ≤ q` and `v = q ^ 2 + q + 1`
makes `(ZMod v, CyclicLine v D)` nondegenerate. -/
theorem nondegenerate_of_isDifferenceSet {q v : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hq : 2 ≤ q) (hv : v = q ^ 2 + q + 1) (hD : D.IsDifferenceSet v (q + 1) 1) :
    Nondegenerate (ZMod v) (CyclicLine v D) := by
  have : IsPairwiseBalanced (ZMod v) (CyclicLine v D) 1 := isPairwiseBalanced_of_isDifferenceSet hD
  have hlt : q + 1 < v := by rw [hv]; nlinarith
  refine ⟨fun l ↦ ?_, fun p ↦ ?_, PartialLinear.eq_or_eq⟩
  · obtain ⟨p, hp⟩ := exists_notMem_of_card_lt (s := Finset.univ.filter (· ∈ l))
      (by rw [card_filter_mem_line, hD.card, ZMod.card]; exact hlt)
    exact ⟨p, fun hpl ↦ hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpl⟩)⟩
  · obtain ⟨l, hl⟩ := exists_notMem_of_card_lt (s := Finset.univ.filter (p ∈ ·))
      (by rw [card_filter_mem_point, hD.card, fintypeCard_eq]; exact hlt)
    exact ⟨l, fun hpl ↦ hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hpl⟩)⟩

/-- A planar `(v, q + 1, 1)`-difference set `D` on `ZMod v` with `2 ≤ q` and `v = q ^ 2 + q + 1`
equips `(ZMod v, CyclicLine v D)` with `Configuration.HasLines`. -/
@[instance_reducible]
noncomputable def hasLinesOfIsDifferenceSet {q v : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hq : 2 ≤ q) (hv : v = q ^ 2 + q + 1) (hD : D.IsDifferenceSet v (q + 1) 1) :
    HasLines (ZMod v) (CyclicLine v D) :=
  have : IsPairwiseBalanced (ZMod v) (CyclicLine v D) 1 := isPairwiseBalanced_of_isDifferenceSet hD
  { nondegenerate_of_isDifferenceSet hq hv hD with
    mkLine := fun hne ↦ Classical.choose
      (IsPairwiseBalanced.existsUnique_line (L := CyclicLine v D) hne)
    mkLine_ax := fun hne ↦ (Classical.choose_spec
      (IsPairwiseBalanced.existsUnique_line (L := CyclicLine v D) hne)).1 }

/-- Existence of a general-position witness configuration in `(ZMod v, CyclicLine v D)` for any
planar `(v, q + 1, 1)`-difference set `D` with `2 ≤ q` and `v = q ^ 2 + q + 1`. -/
theorem exists_config_of_isDifferenceSet {q v : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hq : 2 ≤ q) (hv : v = q ^ 2 + q + 1) (hD : D.IsDifferenceSet v (q + 1) 1) :
    ∃ (p₁ p₂ p₃ : ZMod v) (l₁ l₂ l₃ : CyclicLine v D),
      p₁ ∉ l₂ ∧ p₁ ∉ l₃ ∧ p₂ ∉ l₁ ∧ p₂ ∈ l₂ ∧ p₂ ∈ l₃ ∧ p₃ ∉ l₁ ∧ p₃ ∈ l₂ ∧ p₃ ∉ l₃ := by
  have : Nondegenerate (ZMod v) (CyclicLine v D) := nondegenerate_of_isDifferenceSet hq hv hD
  let l₂ : CyclicLine v D := ⟨0⟩
  obtain ⟨p₂, p₃, hp₂D, hp₃D, hp₂₃⟩ := Finset.one_lt_card_iff.mp (by rw [hD.card]; omega : 1 < #D)
  have hp₂l₂ : p₂ ∈ l₂ := by simpa [l₂] using hp₂D
  have hp₃l₂ : p₃ ∈ l₂ := by simpa [l₂] using hp₃D
  have hl_erase : 0 < #((Finset.univ.filter fun l : CyclicLine v D ↦ p₂ ∈ l).erase l₂) := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ l₂, hp₂l₂⟩),
      card_filter_mem_point, hD.card]; omega
  obtain ⟨l₃, hl₃mem⟩ := Finset.card_pos.mp hl_erase
  rw [Finset.mem_erase, Finset.mem_filter] at hl₃mem
  have hp₃l₃ : p₃ ∉ l₃ := fun h ↦
    (Nondegenerate.eq_or_eq hp₂l₂ hp₃l₂ hl₃mem.2.2 h).elim hp₂₃ fun hEq ↦ hl₃mem.1 hEq.symm
  have hlt2 : (q + 1) + (q + 1) < v := by rw [hv]; nlinarith
  obtain ⟨p₁, hp₁⟩ := exists_notMem_of_card_lt
    (s := (Finset.univ.filter (· ∈ l₂)) ∪ (Finset.univ.filter (· ∈ l₃))) <|
    (Finset.card_union_le _ _).trans_lt
      (by rw [card_filter_mem_line, card_filter_mem_line, hD.card, ZMod.card]; exact hlt2)
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hp₁
  obtain ⟨l₁, hl₁⟩ := exists_notMem_of_card_lt
    (s := (Finset.univ.filter (p₂ ∈ ·)) ∪ (Finset.univ.filter (p₃ ∈ ·))) <|
    (Finset.card_union_le _ _).trans_lt
      (by rw [card_filter_mem_point, card_filter_mem_point, hD.card, fintypeCard_eq]; exact hlt2)
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hl₁
  exact ⟨p₁, p₂, p₃, l₁, l₂, l₃, hp₁.1, hp₁.2, hl₁.1, hp₂l₂, hl₃mem.2.2, hl₁.2, hp₃l₂, hp₃l₃⟩

/-- A planar `(v, q + 1, 1)`-difference set `D` on `ZMod v` with `2 ≤ q` and `v = q ^ 2 + q + 1`
makes `(ZMod v, CyclicLine v D)` a `Configuration.ProjectivePlane`. -/
@[instance_reducible]
noncomputable def projectivePlaneOfIsDifferenceSet {q v : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hq : 2 ≤ q) (hv : v = q ^ 2 + q + 1) (hD : D.IsDifferenceSet v (q + 1) 1) :
    ProjectivePlane (ZMod v) (CyclicLine v D) :=
  let : HasLines (ZMod v) (CyclicLine v D) := hasLinesOfIsDifferenceSet hq hv hD
  let : HasPoints (ZMod v) (CyclicLine v D) :=
    HasLines.hasPoints ((ZMod.card v).trans (fintypeCard_eq v D).symm)
  { ‹HasPoints (ZMod v) (CyclicLine v D)›, ‹HasLines (ZMod v) (CyclicLine v D)› with
    exists_config := exists_config_of_isDifferenceSet hq hv hD }

/-- The cyclic projective plane constructed from a `(q ^ 2 + q + 1, q + 1, 1)`-difference set `D`
(`2 ≤ q`) has projective order equal to `q`. -/
theorem order_eq_of_isDifferenceSet {q v : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hq : 2 ≤ q) (hv : v = q ^ 2 + q + 1) (hD : D.IsDifferenceSet v (q + 1) 1) :
    @ProjectivePlane.order (ZMod v) (CyclicLine v D) _
      (projectivePlaneOfIsDifferenceSet hq hv hD) = q := by
  let : ProjectivePlane (ZMod v) (CyclicLine v D) := projectivePlaneOfIsDifferenceSet hq hv hD
  have hdeg := ProjectivePlane.lineCount_eq (CyclicLine v D) (0 : ZMod v)
  rw [lineCount_eq D 0, hD.card] at hdeg; exact Nat.add_right_cancel hdeg.symm

/-- Conversely, whenever `(ZMod v, CyclicLine v D)` (`[NeZero v]`) is a projective plane of order
`q := ProjectivePlane.order (ZMod v) (CyclicLine v D)`, one has `2 ≤ q`, `v = q ^ 2 + q + 1`,
`#D = q + 1`, and `D.IsDifferenceSet v (q + 1) 1`. -/
theorem isDifferenceSet_of_projectivePlane {v : ℕ} [NeZero v] (D : Finset (ZMod v))
    [ProjectivePlane (ZMod v) (CyclicLine v D)] :
    let q := ProjectivePlane.order (ZMod v) (CyclicLine v D)
    2 ≤ q ∧ v = q ^ 2 + q + 1 ∧ #D = q + 1 ∧ D.IsDifferenceSet v (q + 1) 1 := by
  intro q
  have hq : 2 ≤ q := ProjectivePlane.one_lt_order (ZMod v) (CyclicLine v D)
  have hv : v = q ^ 2 + q + 1 :=
    (ZMod.card v).symm.trans (ProjectivePlane.card_points (ZMod v) (CyclicLine v D))
  have hcard : #D = q + 1 := (lineCount_eq D (0 : ZMod v)).symm.trans
    (ProjectivePlane.lineCount_eq (CyclicLine v D) (0 : ZMod v))
  refine ⟨hq, hv, hcard, ZMod.card v, hcard, fun d hd ↦ ?_⟩
  rw [← Finset.card_filter_add_mem_eq_card_filter_sub_eq]
  have hpair := IsPairwiseBalanced.pairLineCount_eq (L := CyclicLine v D) (m := 1) (p₁ := 0)
    (p₂ := d) hd.symm
  rwa [pairLineCount_eq, sub_zero] at hpair

/-- Necessary and sufficient difference-set criterion for `(ZMod v, CyclicLine v D)` (`[NeZero v]`)
to admit a `Configuration.ProjectivePlane` structure. -/
theorem nonempty_projectivePlane_iff {v : ℕ} [NeZero v] {D : Finset (ZMod v)} :
    Nonempty (ProjectivePlane (ZMod v) (CyclicLine v D)) ↔
      ∃ q ≥ 2, v = q ^ 2 + q + 1 ∧ D.IsDifferenceSet v (q + 1) 1 := by
  refine ⟨fun ⟨hP⟩ ↦ ?_, fun ⟨q, hq, hv, hD⟩ ↦ ⟨projectivePlaneOfIsDifferenceSet hq hv hD⟩⟩
  obtain ⟨hq, hv, -, hD⟩ := @isDifferenceSet_of_projectivePlane v _ D hP
  exact ⟨@ProjectivePlane.order (ZMod v) (CyclicLine v D) _ hP, hq, hv, hD⟩
end HallEquivalence

section DevelopmentIsomorphism
/-- Incidence isomorphism between `(ZMod v, CyclicLine v D)` and the right-translate development
`(ZMod v, D.differenceSetDevelopment)` for any `(v, k, m)`-difference set with `2 ≤ k < v`. -/
noncomputable def isoDifferenceSetDevelopmentOfLt {v k m : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsDifferenceSet v k m) (hk : 2 ≤ k) (hkv : k < v) :
    Iso (ZMod v) (CyclicLine v D) (ZMod v) D.differenceSetDevelopment where
  pointEquiv := Equiv.refl (ZMod v)
  lineEquiv := (equiv v D).trans <| Equiv.ofBijective
    (fun s ↦ ⟨D.image (· + s), Finset.mem_differenceSetDevelopment_iff.mpr ⟨s, rfl⟩⟩)
    ⟨fun s₁ s₂ h ↦ hD.injective_image_add_right hk hkv (congrArg Subtype.val h),
      fun ⟨β, hβ⟩ ↦ by
        obtain ⟨s, rfl⟩ := Finset.mem_differenceSetDevelopment_iff.mp hβ; exact ⟨s, rfl⟩⟩
  mem_iff' {p l} := by
    change p ∈ D.image (· + l.shift) ↔ p - l.shift ∈ D; simp only [Finset.mem_image]
    exact ⟨fun ⟨d, hd, hEq⟩ ↦ by rwa [← hEq, add_sub_cancel_right],
      fun hp ↦ ⟨p - l.shift, hp, sub_add_cancel p l.shift⟩⟩

/-- Incidence isomorphism between `(ZMod v, CyclicLine v D)` and
`(ZMod v, D.differenceSetDevelopment)` for any `(v, k, 1)`-difference set with `1 < v`. -/
noncomputable def isoDifferenceSetDevelopment {v k : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hv : 1 < v) (hD : D.IsDifferenceSet v k 1) :
    Iso (ZMod v) (CyclicLine v D) (ZMod v) D.differenceSetDevelopment :=
  isoDifferenceSetDevelopmentOfLt hD (hD.two_le_and_lt_of_one hv).1 (hD.two_le_and_lt_of_one hv).2

/-- `CyclicLine.isoDifferenceSetDevelopment` acts as the identity on points of `ZMod v`. -/
@[simp, grind =] lemma isoDifferenceSetDevelopment_pointEquiv_apply {v k : ℕ} [NeZero v]
    {D : Finset (ZMod v)} (hv : 1 < v) (hD : D.IsDifferenceSet v k 1) (x : ZMod v) :
    (isoDifferenceSetDevelopment hv hD).pointEquiv x = x := rfl

/-- `CyclicLine.isoDifferenceSetDevelopment` maps a cyclic line `l` to `D.image (· + l.shift)`. -/
@[simp, grind =] lemma coe_isoDifferenceSetDevelopment_lineEquiv_apply {v k : ℕ} [NeZero v]
    {D : Finset (ZMod v)} (hv : 1 < v) (hD : D.IsDifferenceSet v k 1) (l : CyclicLine v D) :
    ((isoDifferenceSetDevelopment hv hD).lineEquiv l : Finset (ZMod v)) =
      D.image (· + l.shift) := rfl
end DevelopmentIsomorphism
end CyclicLine
end Configuration

namespace Finset
/-- For any planar `(v, q + 1, 1)`-difference set `D` on `ZMod v` with `2 ≤ q` and
`v = q ^ 2 + q + 1`, the translate development `(ZMod v, D.differenceSetDevelopment)` forms a
`Configuration.ProjectivePlane`. -/
@[instance_reducible]
noncomputable def IsDifferenceSet.projectivePlaneDifferenceSetDevelopment {q v : ℕ} [NeZero v]
    {D : Finset (ZMod v)} (hq : 2 ≤ q) (hv : v = q ^ 2 + q + 1)
    (hD : D.IsDifferenceSet v (q + 1) 1) :
    Configuration.ProjectivePlane (ZMod v) D.differenceSetDevelopment := by
  let : Configuration.ProjectivePlane (ZMod v) (Configuration.CyclicLine v D) :=
    Configuration.CyclicLine.projectivePlaneOfIsDifferenceSet hq hv hD
  exact (Configuration.CyclicLine.isoDifferenceSetDevelopment (by rw [hv]; nlinarith)
    hD).projectivePlane

/-- The projective plane `(ZMod v, D.differenceSetDevelopment)` induced by a planar
`(q ^ 2 + q + 1, q + 1, 1)`-difference set `D` (`2 ≤ q`) has order `q`. -/
theorem IsDifferenceSet.order_differenceSetDevelopment_eq {q v : ℕ} [NeZero v]
    {D : Finset (ZMod v)} (hq : 2 ≤ q) (hv : v = q ^ 2 + q + 1)
    (hD : D.IsDifferenceSet v (q + 1) 1) :
    @Configuration.ProjectivePlane.order (ZMod v) D.differenceSetDevelopment _
      (hD.projectivePlaneDifferenceSetDevelopment hq hv) = q := by
  let : Configuration.ProjectivePlane (ZMod v) (Configuration.CyclicLine v D) :=
    Configuration.CyclicLine.projectivePlaneOfIsDifferenceSet hq hv hD
  let : Configuration.ProjectivePlane (ZMod v) D.differenceSetDevelopment :=
    hD.projectivePlaneDifferenceSetDevelopment hq hv
  exact ((Configuration.CyclicLine.isoDifferenceSetDevelopment (by rw [hv]; nlinarith)
    hD).order_eq).trans (Configuration.CyclicLine.order_eq_of_isDifferenceSet hq hv hD)
end Finset
namespace Configuration
section CyclicPolarity
/-- Canonical correlation on `(ZMod n, CyclicLine n D)` sending point `p` to the polar line `⟨-p⟩`
and line `l` to the pole `-l.shift`. -/
def cyclicPolarity (n : ℕ) (D : Finset (ZMod n)) :
    @Iso (ZMod n) (CyclicLine n D) (Dual (CyclicLine n D)) (Dual (ZMod n)) _
      (Configuration.instMembershipDual (ZMod n) (CyclicLine n D)) :=
  @Iso.mk (ZMod n) (CyclicLine n D) (Dual (CyclicLine n D)) (Dual (ZMod n)) _
    (Configuration.instMembershipDual (ZMod n) (CyclicLine n D))
    ⟨fun p ↦ Dual.toDual ⟨-p⟩, fun l ↦ -(Dual.ofDual l).shift, neg_neg,
      fun _ ↦ Dual.ofDual.injective (CyclicLine.ext (neg_neg _))⟩
    ⟨fun l ↦ Dual.toDual (-l.shift), fun p ↦ ⟨-(Dual.ofDual p)⟩,
      fun _ ↦ CyclicLine.ext (neg_neg _), fun p ↦ Dual.ofDual.injective (neg_neg (Dual.ofDual p))⟩
    fun {p l} ↦ by change -l.shift - -p ∈ D ↔ p - l.shift ∈ D; rw [neg_sub_neg]

/-- Definitional unfolding of `Configuration.cyclicPolarity`. -/
lemma cyclicPolarity_def (n : ℕ) (D : Finset (ZMod n)) :
    cyclicPolarity n D =
      @Iso.mk (ZMod n) (CyclicLine n D) (Dual (CyclicLine n D)) (Dual (ZMod n)) _
        (Configuration.instMembershipDual (ZMod n) (CyclicLine n D))
        ⟨fun p ↦ Dual.toDual (⟨-p⟩ : CyclicLine n D), fun l ↦ -(Dual.ofDual l).shift, neg_neg,
          fun _ ↦ Dual.ofDual.injective (CyclicLine.ext (neg_neg _))⟩
        ⟨fun l ↦ Dual.toDual (-l.shift), fun p ↦ (⟨-(Dual.ofDual p)⟩ : CyclicLine n D),
          fun _ ↦ CyclicLine.ext (neg_neg _),
          fun p ↦ Dual.ofDual.injective (neg_neg (Dual.ofDual p))⟩
        (@Iso.mem_iff' _ _ _ _ _
          (Configuration.instMembershipDual (ZMod n) (CyclicLine n D)) (cyclicPolarity n D)) := rfl

/-- Definitional unfolding of `(Configuration.cyclicPolarity n D).pointEquiv`. -/
lemma cyclicPolarity_pointEquiv_def (n : ℕ) (D : Finset (ZMod n)) :
    @Iso.pointEquiv _ _ _ _ _ (Configuration.instMembershipDual (ZMod n) (CyclicLine n D))
      (cyclicPolarity n D) =
      ⟨fun p ↦ Dual.toDual (⟨-p⟩ : CyclicLine n D), fun l ↦ -(Dual.ofDual l).shift, neg_neg,
        fun _ ↦ Dual.ofDual.injective (CyclicLine.ext (neg_neg _))⟩ := rfl

/-- Definitional unfolding of `(Configuration.cyclicPolarity n D).lineEquiv`. -/
lemma cyclicPolarity_lineEquiv_def (n : ℕ) (D : Finset (ZMod n)) :
    @Iso.lineEquiv _ _ _ _ _ (Configuration.instMembershipDual (ZMod n) (CyclicLine n D))
      (cyclicPolarity n D) =
      ⟨fun l ↦ Dual.toDual (-l.shift), fun p ↦ (⟨-(Dual.ofDual p)⟩ : CyclicLine n D),
        fun _ ↦ CyclicLine.ext (neg_neg _),
        fun p ↦ Dual.ofDual.injective (neg_neg (Dual.ofDual p))⟩ := rfl

/-- Evaluation of `(Configuration.cyclicPolarity n D).pointEquiv` on `p : ZMod n`. -/
@[simp, grind =] lemma cyclicPolarity_pointEquiv_apply (n : ℕ) (D : Finset (ZMod n)) (p : ZMod n) :
    Dual.ofDual (@Iso.pointEquiv _ _ _ _ _
      (Configuration.instMembershipDual (ZMod n) (CyclicLine n D))
      (cyclicPolarity n D) p) = (⟨-p⟩ : CyclicLine n D) := rfl

/-- Evaluation of `(Configuration.cyclicPolarity n D).lineEquiv` on `l : CyclicLine n D`. -/
@[simp, grind =] lemma cyclicPolarity_lineEquiv_apply (n : ℕ) (D : Finset (ZMod n))
    (l : CyclicLine n D) :
    Dual.ofDual (@Iso.lineEquiv _ _ _ _ _
      (Configuration.instMembershipDual (ZMod n) (CyclicLine n D))
      (cyclicPolarity n D) l) = -l.shift := rfl

/-- `Configuration.cyclicPolarity n D` is an involutive incidence polarity on
`(ZMod n, CyclicLine n D)`. -/
theorem isPolarity_cyclicPolarity (n : ℕ) (D : Finset (ZMod n)) : IsPolarity (cyclicPolarity n D) :=
  fun p ↦ Dual.ofDual.injective (neg_neg p)

/-- A point `x : ZMod n` is absolute under `Configuration.cyclicPolarity n D` iff `2 * x ∈ D`. -/
@[grind =] lemma isAbsolutePoint_cyclicPolarity_iff {n : ℕ} {D : Finset (ZMod n)}
    {x : ZMod n} : IsAbsolutePoint (cyclicPolarity n D) x ↔ 2 * x ∈ D := by
  rw [isAbsolutePoint_iff, cyclicPolarity_pointEquiv_apply, CyclicLine.mem_iff]
  rw [show x - -x = 2 * x by ring]

/-- A line `l : CyclicLine n D` is absolute under `Configuration.cyclicPolarity n D` iff
`-(2 * l.shift) ∈ D`. -/
@[grind =] lemma isAbsoluteLine_cyclicPolarity_iff {n : ℕ} {D : Finset (ZMod n)}
    {l : CyclicLine n D} : IsAbsoluteLine (cyclicPolarity n D) l ↔ -(2 * l.shift) ∈ D := by
  rw [isAbsoluteLine_iff, cyclicPolarity_lineEquiv_apply, CyclicLine.mem_iff]
  rw [show -l.shift - l.shift = -(2 * l.shift) by ring]

/-- For odd nonzero `n`, doubling `x ↦ 2 * x` restricts to an equivalence between the absolute
points of `Configuration.cyclicPolarity n D` and the elements of `D`. -/
noncomputable def cyclicPolarityAbsolutePointEquiv {n : ℕ} [NeZero n] (hn : Odd n)
    (D : Finset (ZMod n)) :
    {x : ZMod n // IsAbsolutePoint (cyclicPolarity n D) x} ≃ {d : ZMod n // d ∈ D} := by
  let e₂ : ZMod n ≃+ ZMod n :=
    AddEquiv.nsmulAddEquiv (t := 2) (by rw [ZMod.card]; exact Nat.coprime_two_left.mpr hn)
  have he₂ : ∀ x : ZMod n, e₂ x = 2 * x := fun x ↦ by
    change 2 • x = 2 * x; exact two_nsmul x ▸ (two_mul x).symm
  exact ⟨fun p ↦ ⟨2 * p.val, isAbsolutePoint_cyclicPolarity_iff.mp p.property⟩,
    fun d ↦ ⟨e₂.symm d.val, isAbsolutePoint_cyclicPolarity_iff.mpr <| by
      rw [← he₂, e₂.apply_symm_apply]; exact d.property⟩,
    fun p ↦ Subtype.ext <| by dsimp; rw [← he₂, e₂.symm_apply_apply],
    fun d ↦ Subtype.ext <| by dsimp; rw [← he₂, e₂.apply_symm_apply]⟩

/-- Forward evaluation of `Configuration.cyclicPolarityAbsolutePointEquiv` multiplies the absolute
point coordinate by `2`. -/
@[simp, grind =] lemma coe_cyclicPolarityAbsolutePointEquiv {n : ℕ} [NeZero n] (hn : Odd n)
    (D : Finset (ZMod n)) (p : {x : ZMod n // IsAbsolutePoint (cyclicPolarity n D) x}) :
    (cyclicPolarityAbsolutePointEquiv hn D p : ZMod n) = 2 * p.val := rfl

/-- For odd nonzero `n`, `Configuration.cyclicPolarity n D` has `#D` absolute points. -/
theorem card_absolutePoints_cyclicPolarity {n : ℕ} [NeZero n] (hn : Odd n) (D : Finset (ZMod n)) :
    Nat.card {x : ZMod n // IsAbsolutePoint (cyclicPolarity n D) x} = #D := by
  rw [Nat.card_congr (cyclicPolarityAbsolutePointEquiv hn D), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- For odd nonzero `n`, `Configuration.cyclicPolarity n D` has `#D` absolute lines. -/
theorem card_absoluteLines_cyclicPolarity {n : ℕ} [NeZero n] (hn : Odd n) (D : Finset (ZMod n)) :
    Nat.card {l : CyclicLine n D // IsAbsoluteLine (cyclicPolarity n D) l} = #D := by
  rw [← Nat.card_congr (isPolarity_cyclicPolarity n D).absoluteEquiv,
    card_absolutePoints_cyclicPolarity hn D]

/-- When `v = q ^ 2 + q + 1` and `#D = q + 1`, `Configuration.cyclicPolarity v D` has `q + 1`
absolute points. -/
theorem card_absolutePoints_cyclicPolarity_of_card_eq {q v : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hv : v = q ^ 2 + q + 1) (hcard : #D = q + 1) :
    Nat.card {x : ZMod v // IsAbsolutePoint (cyclicPolarity v D) x} = q + 1 := by
  rw [card_absolutePoints_cyclicPolarity (hv ▸ Nat.odd_sq_add_self_add_one q) D, hcard]

/-- In any cyclic projective plane `(ZMod v, CyclicLine v D)` (`[NeZero v]`), the canonical
polarity `Configuration.cyclicPolarity v D` has `order + 1` absolute points. -/
theorem card_absolutePoints_cyclicPolarity_of_projectivePlane {v : ℕ} [NeZero v]
    (D : Finset (ZMod v)) [ProjectivePlane (ZMod v) (CyclicLine v D)] :
    Nat.card {x : ZMod v // IsAbsolutePoint (cyclicPolarity v D) x} =
      ProjectivePlane.order (ZMod v) (CyclicLine v D) + 1 :=
  let ⟨_, hv, hcard, _⟩ := CyclicLine.isDifferenceSet_of_projectivePlane D
  card_absolutePoints_cyclicPolarity_of_card_eq hv hcard

/-- In any cyclic projective plane `(ZMod v, CyclicLine v D)` (`[NeZero v]`), the canonical
polarity `Configuration.cyclicPolarity v D` has `order + 1` absolute lines. -/
theorem card_absoluteLines_cyclicPolarity_of_projectivePlane {v : ℕ} [NeZero v]
    (D : Finset (ZMod v)) [ProjectivePlane (ZMod v) (CyclicLine v D)] :
    Nat.card {l : CyclicLine v D // IsAbsoluteLine (cyclicPolarity v D) l} =
      ProjectivePlane.order (ZMod v) (CyclicLine v D) + 1 := by
  rw [← Nat.card_congr (isPolarity_cyclicPolarity v D).absoluteEquiv,
    card_absolutePoints_cyclicPolarity_of_projectivePlane D]
end CyclicPolarity
end Configuration
namespace FiniteField
section SingerRecurrence
/-- The Hall–Singer third-order homogeneous linear recurrence with coefficients `a₁, a₂, a₃ : R`
and initial values `u₀ = 0`, `u₁ = 0`, `u₂ = 1`, defined by
`u_{k + 3} = a₁ * u_{k + 2} + a₂ * u_{k + 1} + a₃ * u_k`. -/
def singerRecurrence {R : Type*} [Semiring R] (a₁ a₂ a₃ : R) : ℕ → R
  | 0 => 0 | 1 => 0 | 2 => 1
  | k + 3 => a₁ * singerRecurrence a₁ a₂ a₃ (k + 2) +
      a₂ * singerRecurrence a₁ a₂ a₃ (k + 1) + a₃ * singerRecurrence a₁ a₂ a₃ k

/-- Equation lemma unfolding `FiniteField.singerRecurrence` by cases on `k : ℕ`. -/
lemma singerRecurrence_def {R : Type*} [Semiring R] (a₁ a₂ a₃ : R) (k : ℕ) :
    singerRecurrence a₁ a₂ a₃ k = match k with
      | 0 => 0 | 1 => 0 | 2 => 1
      | m + 3 => a₁ * singerRecurrence a₁ a₂ a₃ (m + 2) +
          a₂ * singerRecurrence a₁ a₂ a₃ (m + 1) + a₃ * singerRecurrence a₁ a₂ a₃ m := by
  rcases k with _ | _ | _ | k <;> rfl

/-- Initial value `singerRecurrence a₁ a₂ a₃ 0 = 0`. -/
@[simp, grind =] lemma singerRecurrence_zero {R : Type*} [Semiring R] (a₁ a₂ a₃ : R) :
    singerRecurrence a₁ a₂ a₃ 0 = 0 := rfl

/-- Initial value `singerRecurrence a₁ a₂ a₃ 1 = 0`. -/
@[simp, grind =] lemma singerRecurrence_one {R : Type*} [Semiring R] (a₁ a₂ a₃ : R) :
    singerRecurrence a₁ a₂ a₃ 1 = 0 := rfl

/-- Initial value `singerRecurrence a₁ a₂ a₃ 2 = 1`. -/
@[simp, grind =] lemma singerRecurrence_two {R : Type*} [Semiring R] (a₁ a₂ a₃ : R) :
    singerRecurrence a₁ a₂ a₃ 2 = 1 := rfl

/-- Three-step recurrence step for `FiniteField.singerRecurrence`. -/
@[simp, grind =] lemma singerRecurrence_add_three {R : Type*} [Semiring R] (a₁ a₂ a₃ : R) (k : ℕ) :
    singerRecurrence a₁ a₂ a₃ (k + 3) =
      a₁ * singerRecurrence a₁ a₂ a₃ (k + 2) +
        a₂ * singerRecurrence a₁ a₂ a₃ (k + 1) + a₃ * singerRecurrence a₁ a₂ a₃ k := rfl

/-- If `γ : A` satisfies the cubic relation `γ ^ 3 = a₁ • γ ^ 2 + a₂ • γ + a₃ • 1` and an
`R`-linear functional `φ : A →ₗ[R] R` satisfies `φ 1 = 0`, `φ γ = 0`, and `φ (γ ^ 2) = 1`, then
`φ (γ ^ k) = singerRecurrence a₁ a₂ a₃ k` for every `k : ℕ`. -/
theorem singerRecurrence_eq_apply_pow {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {a₁ a₂ a₃ : R} {γ : A} (hγ : γ ^ 3 = a₁ • γ ^ 2 + a₂ • γ + a₃ • 1)
    {φ : A →ₗ[R] R} (h0 : φ 1 = 0) (h1 : φ γ = 0) (h2 : φ (γ ^ 2) = 1) (k : ℕ) :
    φ (γ ^ k) = singerRecurrence a₁ a₂ a₃ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | 2 => simpa using h2
    | m + 3 =>
      have hpow : γ ^ (m + 3) = a₁ • γ ^ (m + 2) + a₂ • γ ^ (m + 1) + a₃ • γ ^ m := by
        calc γ ^ (m + 3) = γ ^ 3 * γ ^ m := by rw [add_comm, pow_add]
          _ = (a₁ • γ ^ 2 + a₂ • γ + a₃ • 1) * γ ^ m := by rw [hγ]
          _ = a₁ • (γ ^ 2 * γ ^ m) + a₂ • (γ * γ ^ m) + a₃ • (1 * γ ^ m) := by simp [add_mul]
          _ = a₁ • γ ^ (m + 2) + a₂ • γ ^ (m + 1) + a₃ • γ ^ m := by
            rw [← pow_add, add_comm 2 m, ← pow_succ', one_mul]
      rw [hpow, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega),
        singerRecurrence_add_three]
end SingerRecurrence

section SingerDifferenceSet
open _root_.Polynomial
open scoped _root_.Polynomial

/-- Over every finite field `F`, there exists a monic irreducible cubic polynomial `P : F[X]`. -/
theorem exists_irreducible_monic_cubic (F : Type*) [Field F] [Finite F] :
    ∃ P : F[X], P.Monic ∧ P.natDegree = 3 ∧ Irreducible P := by
  let Φ : F × F × F → F × F × F := fun ⟨r, b₁, b₀⟩ ↦ (-r + b₁, -r * b₁ + b₀, -r * b₀)
  have hnot_inj : ¬ Function.Injective Φ := by
    intro hinj
    let p₁ : F × F × F := (0, -1, 0); let p₂ : F × F × F := (1, 0, 0)
    have hEq : Φ p₁ = Φ p₂ := by simp [Φ, p₁, p₂]
    exact zero_ne_one (congrArg Prod.fst (@hinj p₁ p₂ hEq))
  obtain ⟨⟨c₂, c₁, c₀⟩, hc⟩ := not_forall.mp (mt Finite.injective_iff_surjective.mpr hnot_inj)
  let P : F[X] := C 1 * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀
  have hmon : P.Monic := by rw [Monic, leadingCoeff_cubic one_ne_zero]
  have hdeg : P.natDegree = 3 := natDegree_cubic one_ne_zero
  have hno_root : ∀ r : F, ¬ P.IsRoot r := by
    intro r hr; rw [IsRoot.def] at hr
    simp only [P, eval_add, eval_mul, eval_pow, eval_C, eval_X, one_mul] at hr
    refine hc ⟨(r, c₂ + r, c₁ + r * (c₂ + r)), ?_⟩
    ext <;> [ (dsimp [Φ]; ring); (dsimp [Φ]; ring); (dsimp [Φ]; linear_combination -hr) ]
  exact ⟨P, hmon, hdeg, irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide)
    hno_root⟩

private lemma mem_range_algebraMap_iff_pow_eq_one {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {z : E} (hz : z ≠ 0) :
    z ∈ Set.range (algebraMap F E) ↔ z ^ (Fintype.card F - 1) = 1 := by
  classical
  let q := Fintype.card F; have hq2 : 2 ≤ q := Fintype.one_lt_card
  refine ⟨?_, fun hpow ↦ ?_⟩
  · rintro ⟨c, rfl⟩; have hc : c ≠ 0 := fun h ↦ hz (by simp [h])
    rw [← map_pow, FiniteField.pow_card_sub_one_eq_one c hc, map_one]
  · let Q : E[X] := X ^ (q - 1) - C 1; have hQ0 : Q ≠ 0 := X_pow_sub_C_ne_zero (by omega) 1
    let S : Finset E := (Finset.univ.erase (0 : F)).image (algebraMap F E)
    have hS_sub : S.val ⊆ Q.roots := by
      intro y hy; rw [Finset.mem_val, Finset.mem_image] at hy; rcases hy with ⟨c, hc, rfl⟩
      rw [mem_roots hQ0, IsRoot.def]; simp only [Q, eval_sub, eval_pow, eval_X, eval_C]
      rw [← map_pow, FiniteField.pow_card_sub_one_eq_one c (Finset.mem_erase.mp hc).1,
        map_one, sub_self]
    have hcardS : Multiset.card S.val = q - 1 := by
      change #S = q - 1; rw [Finset.card_image_of_injective _ (algebraMap F E).injective,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    have hEq : S.val = Q.roots := Multiset.eq_of_le_of_card_le
      ((Multiset.le_iff_subset S.nodup).mpr hS_sub)
      (((card_roots' Q).trans_eq (natDegree_X_pow_sub_C 1)).trans_eq hcardS.symm)
    have hz_root : z ∈ Q.roots := by
      rw [mem_roots hQ0, IsRoot.def]; simp only [Q, eval_sub, eval_pow, eval_X, eval_C]
      rw [hpow, sub_self]
    rw [← hEq, Finset.mem_val, Finset.mem_image] at hz_root
    rcases hz_root with ⟨c, -, rfl⟩; exact ⟨c, rfl⟩

private lemma card_F_cubed_sub_one {q : ℕ} (hq2 : 2 ≤ q) :
    q ^ 3 - 1 = (q ^ 2 + q + 1) * (q - 1) := by
  have hq1 : 1 ≤ q := by omega
  have hq3 : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q hq1; zify [hq1, hq3]; ring

private lemma zpow_mem_range_algebraMap_iff_dvd {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] (hcardE : Fintype.card E = Fintype.card F ^ 3)
    {g : Eˣ} (hg : Subgroup.zpowers g = ⊤) (z : ℤ) :
    ((g ^ z : Eˣ) : E) ∈ Set.range (algebraMap F E) ↔
      ((Fintype.card F ^ 2 + Fintype.card F + 1 : ℕ) : ℤ) ∣ z := by
  classical
  let q := Fintype.card F; let v := q ^ 2 + q + 1; have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hord : orderOf g = v * (q - 1) := by
    rw [orderOf_eq_card_of_zpowers_eq_top hg, Nat.card_eq_fintype_card, Fintype.card_units, hcardE]
    exact card_F_cubed_sub_one hq2
  rw [mem_range_algebraMap_iff_pow_eq_one (Units.ne_zero (g ^ z))]
  have hpow : (((g ^ z : Eˣ) : E) ^ (q - 1) = 1) ↔ g ^ (z * (q - 1 : ℕ)) = 1 := by
    rw [← Units.val_pow_eq_pow_val, Units.val_eq_one, ← zpow_natCast (g ^ z), ← zpow_mul]
  rw [hpow, ← orderOf_dvd_iff_zpow_eq_one, hord, Nat.cast_mul]
  exact mul_dvd_mul_iff_right (by omega : ((q - 1 : ℕ) : ℤ) ≠ 0)

private lemma mem_range_algebraMap_of_stabilize_hyperplane {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (hdimE : Module.finrank F E = 3)
    {H : Submodule F E} (hdimH : Module.finrank F H = 2) {x : E}
    (hx : ∀ h ∈ H, x * h ∈ H) : x ∈ Set.range (algebraMap F E) := by
  let S : Submodule F E :=
    { carrier := {y : E | ∀ h ∈ H, y * h ∈ H}
      add_mem' := fun {y₁ y₂} hy₁ hy₂ h hh ↦ by rw [add_mul]; exact H.add_mem (hy₁ h hh) (hy₂ h hh)
      zero_mem' := fun h _ ↦ by rw [zero_mul]; exact H.zero_mem
      smul_mem' := fun c {y} hy h hh ↦ by rw [smul_mul_assoc]; exact H.smul_mem c (hy h hh) }
  have h1S : (1 : E) ∈ S := fun h hh ↦ by simpa using hh
  have hmulS : ∀ {u v : E}, u ∈ S → v ∈ S → u * v ∈ S := fun {u v} hu hv h hh ↦ by
    rw [mul_assoc]; exact hu (v * h) (hv h hh)
  have hinvS : ∀ {u : E}, u ∈ S → u ≠ 0 → u⁻¹ ∈ S := fun {u} hu hu0 ↦ by
    let lu : S →ₗ[F] S := ⟨⟨fun s ↦ ⟨u * s.val, hmulS hu s.property⟩,
      fun s₁ s₂ ↦ Subtype.ext (mul_add u s₁.val s₂.val)⟩,
      fun c s ↦ Subtype.ext (mul_smul_comm c u s.val)⟩
    obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective
      (fun s₁ s₂ hs ↦ Subtype.ext (mul_left_cancel₀ hu0 (congrArg Subtype.val hs)) :
        Function.Injective lu) ⟨1, h1S⟩
    exact (inv_eq_of_mul_eq_one_right (congrArg Subtype.val hv)) ▸ v.property
  have hSne_top : S ≠ ⊤ := fun htop ↦ by
    have hH_ne_bot : H ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdimH; omega
    obtain ⟨h₀, hh₀H, hh₀0⟩ := H.exists_mem_ne_zero_of_ne_bot hH_ne_bot
    have hH_top : H = ⊤ := Submodule.eq_top_iff'.mpr fun z ↦ by
      have hz := (htop ▸ Submodule.mem_top : z * h₀⁻¹ ∈ S) h₀ hh₀H
      rwa [inv_mul_cancel_right₀ hh₀0] at hz
    rw [hH_top, finrank_top, hdimE] at hdimH; omega
  have hdimS_lt : Module.finrank F S < 3 :=
    (Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hSne_top)).trans_eq
      (finrank_top F E |>.trans hdimE)
  have hdimS_ne_two : Module.finrank F S ≠ 2 := fun hdimS2 ↦ by
    obtain ⟨z, hzS⟩ := not_forall.mp (fun hall ↦ hSne_top (Submodule.eq_top_iff'.mpr hall))
    have hz0 : z ≠ 0 := fun h ↦ hzS (h ▸ S.zero_mem)
    let ez : E ≃ₗ[F] E := LinearEquiv.ofBijective (LinearMap.mulLeft F z)
      ⟨mul_right_injective₀ hz0, fun y ↦ ⟨z⁻¹ * y, mul_inv_cancel_left₀ hz0 y⟩⟩
    let T : Submodule F E := S.map ez.toLinearMap
    have hdimT : Module.finrank F T = 2 := (ez.finrank_map_eq S).trans hdimS2
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S T
    have hsup_le : Module.finrank F (S ⊔ T : Submodule F E) ≤ 3 :=
      (Submodule.finrank_le _).trans_eq hdimE
    have hinf_ne_bot : (S ⊓ T : Submodule F E) ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hgrass; omega
    obtain ⟨w, hw, hw0⟩ := (S ⊓ T).exists_mem_ne_zero_of_ne_bot hinf_ne_bot
    rcases Submodule.mem_inf.mp hw with ⟨hwS, hwT⟩
    rcases Submodule.mem_map.mp hwT with ⟨u, huS, hzu⟩
    change z * u = w at hzu; have hu0 : u ≠ 0 := fun h ↦ hw0 (by simp [← hzu, h])
    have hz_eq : z = w * u⁻¹ := by rw [← hzu, mul_inv_cancel_right₀ hu0]
    exact hzS (hz_eq ▸ hmulS hwS (hinvS huS hu0))
  have hspan_le : Submodule.span F {(1 : E)} ≤ S :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h1S)
  have hdim_span : Module.finrank F (Submodule.span F {(1 : E)}) = 1 :=
    finrank_span_singleton one_ne_zero
  have hdimS_ge : 1 ≤ Module.finrank F S := hdim_span ▸ Submodule.finrank_mono hspan_le
  have hSeq : Submodule.span F {(1 : E)} = S :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by omega)
  have hxS : x ∈ S := hx; rw [← hSeq, Submodule.mem_span_singleton] at hxS
  rcases hxS with ⟨c, rfl⟩; exact ⟨c, (Algebra.smul_def c 1).trans (mul_one _) |>.symm⟩

private lemma linearIndependent_pow_three_of_zpowers_eq_top {F E : Type*} [Field F] [Field E]
    [Finite E] [Algebra F E] (hdimE : Module.finrank F E = 3)
    {g : Eˣ} (hg : Subgroup.zpowers g = ⊤) :
    LinearIndependent F (fun i : Fin 3 ↦ (g : E) ^ (i : ℕ)) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one] at hc
  by_contra hnot; push Not at hnot; obtain ⟨i, hi⟩ := hnot
  let s : Finset E := {(1 : E), (g : E)}; let W : Submodule F E := Submodule.span F (s : Set E)
  have h1W : (1 : E) ∈ W := Submodule.subset_span (by simp [s])
  have hgW : (g : E) ∈ W := Submodule.subset_span (by simp [s])
  have hg2W : (g : E) ^ 2 ∈ W := by
    by_cases hc2 : c 2 = 0
    · by_cases hc1 : c 1 = 0
      · have hc0 : c 0 = 0 := by
          rw [hc2, hc1, zero_smul, zero_smul, add_zero, add_zero, smul_eq_zero] at hc
          exact hc.resolve_right one_ne_zero
        fin_cases i <;> contradiction
      · have hg_eq : (g : E) = (-(c 1)⁻¹ * c 0) • (1 : E) := by
          rw [hc2, zero_smul, add_zero] at hc
          simpa [smul_smul, hc1] using congrArg ((c 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hc)
        have hg2_eq : (g : E) ^ 2 = ((-(c 1)⁻¹ * c 0) ^ 2) • (1 : E) := by
          rw [sq, hg_eq, smul_mul_smul_comm, mul_one, ← sq]
        exact hg2_eq ▸ W.smul_mem _ h1W
    · have hg2_eq : (g : E) ^ 2 = -(((c 2)⁻¹ * c 0) • (1 : E)) - ((c 2)⁻¹ * c 1) • (g : E) := by
        have h1 := congrArg ((c 2)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hc)
        simp only [smul_neg, smul_add, smul_smul, inv_mul_cancel₀ hc2, one_smul, neg_add_rev] at h1
        rw [h1, add_comm, sub_eq_add_neg]
      exact hg2_eq ▸ W.sub_mem (W.neg_mem (W.smul_mem _ h1W)) (W.smul_mem _ hgW)
  have hmulW : ∀ w ∈ W, w * (g : E) ∈ W := fun w hw ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [add_mul]; exact W.add_mem hx hy)
      (fun a x _ hx ↦ by rw [smul_mul_assoc]; exact W.smul_mem a hx) hw
    intro y hy; simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl <;> [simpa using hgW; simpa [sq] using hg2W]
  have hpowW : ∀ k : ℕ, (g : E) ^ k ∈ W := fun k ↦ by
    induction k with
    | zero => simpa using h1W
    | succ k ih => rw [pow_succ]; exact hmulW _ ih
  have hW_top : W = ⊤ := Submodule.eq_top_iff'.mpr fun x ↦ by
    by_cases hx : x = 0
    · exact hx ▸ W.zero_mem
    · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg ▸ Subgroup.mem_top (Units.mk0 x hx))
      have hord_pos : 0 < orderOf g := (isOfFinOrder_of_finite g).orderOf_pos
      let k : ℕ := (m % (orderOf g : ℤ)).toNat
      have hk_int : (k : ℤ) = m % (orderOf g : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg m (by positivity))
      have hgk : g ^ k = Units.mk0 x hx := by rw [← zpow_natCast, hk_int, zpow_mod_orderOf, hm]
      have hkx : (g : E) ^ k = x := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hgk
      exact hkx ▸ hpowW k
  have hle : Module.finrank F W ≤ 2 :=
    (finrank_span_finset_le_card s).trans (Finset.card_insert_le _ _)
  rw [hW_top, finrank_top, hdimE] at hle; omega

private noncomputable def projectiveRayUnitsEquiv {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] {v : ℕ} [NeZero v]
    (hv : v = Fintype.card F ^ 2 + Fintype.card F + 1)
    (hcardE : Fintype.card E = Fintype.card F ^ 3) {g : Eˣ} (hg : Subgroup.zpowers g = ⊤) :
    ZMod v × Fˣ ≃ Eˣ := by
  classical
  let f : Fˣ →* Eˣ := Units.map (algebraMap F E).toMonoidHom
  let ψ : ZMod v × Fˣ → Eˣ := fun kc ↦ f kc.2 * g ^ kc.1.val
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨k₁, c₁⟩ ⟨k₂, c₂⟩ hEq; change f c₁ * g ^ k₁.val = f c₂ * g ^ k₂.val at hEq
    have hz : g ^ k₂.val * (g ^ k₁.val)⁻¹ = f (c₂⁻¹ * c₁) := by
      rw [map_mul, map_inv, eq_comm, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hEq,
        mul_inv_cancel_right]
    have hmem : ((g ^ ((k₂.val : ℤ) - (k₁.val : ℤ)) : Eˣ) : E) ∈ Set.range (algebraMap F E) := by
      rw [zpow_sub, zpow_natCast, zpow_natCast, hz]; exact ⟨((c₂⁻¹ * c₁ : Fˣ) : F), rfl⟩
    have hdvd := (zpow_mem_range_algebraMap_iff_dvd hcardE hg _).mp hmem; rw [← hv] at hdvd
    have hk1_lt : k₁.val < v := k₁.val_lt; have hk2_lt : k₂.val < v := k₂.val_lt
    have hsub_zero : (k₂.val : ℤ) - (k₁.val : ℤ) = 0 := by
      rcases hdvd with ⟨t, ht⟩; have : t = 0 := by nlinarith
      rw [this, mul_zero] at ht; exact ht
    have hk_eq : k₁ = k₂ := ZMod.val_injective v (by omega)
    subst hk_eq; simp only [mul_left_inj] at hEq
    exact Prod.ext rfl (Units.ext ((algebraMap F E).injective (congrArg Units.val hEq)))
  have hcard_dom : Fintype.card (ZMod v × Fˣ) = Fintype.card Eˣ := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_units, Fintype.card_units, hcardE, hv,
      card_F_cubed_sub_one Fintype.one_lt_card]
  exact Equiv.ofBijective ψ ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard_dom⟩)

private lemma coe_projectiveRayUnitsEquiv {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] {v : ℕ} [NeZero v]
    (hv : v = Fintype.card F ^ 2 + Fintype.card F + 1)
    (hcardE : Fintype.card E = Fintype.card F ^ 3) {g : Eˣ} (hg : Subgroup.zpowers g = ⊤)
    (kc : ZMod v × Fˣ) :
    ((projectiveRayUnitsEquiv hv hcardE hg kc : Eˣ) : E) =
      (kc.2 : F) • ((g : E) ^ kc.1.val) := by simp [projectiveRayUnitsEquiv, Algebra.smul_def]

private lemma card_units_mem_submodule {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [DecidableEq E] [Algebra F E] (U : Submodule F E)
    [DecidablePred fun u : Eˣ ↦ (u : E) ∈ U] :
    #(Finset.univ.filter fun u : Eˣ ↦ (u : E) ∈ U) = Fintype.card F ^ Module.finrank F U - 1 := by
  classical
  have hcardU : Fintype.card U = Fintype.card F ^ Module.finrank F U := Module.card_eq_pow_finrank
  let eu : {u : Eˣ // (u : E) ∈ U} ≃ {x : U // x ≠ 0} :=
    { toFun := fun u ↦ ⟨⟨(u.val : E), u.property⟩, fun h ↦ u.val.ne_zero (congrArg Subtype.val h)⟩
      invFun := fun x ↦ ⟨Units.mk0 x.val.val (fun h ↦ x.property (Subtype.ext h)), x.val.property⟩
      left_inv := fun u ↦ Subtype.ext (Units.ext rfl), right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr eu, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq (0 : U), hcardU]

private lemma isDifferenceSet_filter_ker_of_cubic {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] [FiniteDimensional F E] {v : ℕ} [NeZero v]
    (hv : v = Fintype.card F ^ 2 + Fintype.card F + 1) (hdimE : Module.finrank F E = 3)
    (hcardE : Fintype.card E = Fintype.card F ^ 3) {g : Eˣ} (hg : Subgroup.zpowers g = ⊤)
    {H : Submodule F E} (hdimH : Module.finrank F H = 2) {D : Finset (ZMod v)}
    (hmemH : ∀ n : ℕ, (g : E) ^ n ∈ H ↔ (n : ZMod v) ∈ D) :
    D.IsDifferenceSet v (Fintype.card F + 1) 1 := by
  classical
  let q := Fintype.card F; have hq2 : 2 ≤ q := Fintype.one_lt_card
  let γ : E := (g : E); let eψ := projectiveRayUnitsEquiv hv hcardE hg
  have hcardD : #D = q + 1 := by
    have hbij : #(D ×ˢ (Finset.univ : Finset Fˣ)) =
        #(Finset.univ.filter fun u : Eˣ ↦ (u : E) ∈ H) := by
      refine Finset.card_bij (fun kc _ ↦ eψ kc) ?_ (fun _ _ _ _ h ↦ eψ.injective h) ?_
      · rintro ⟨k, c⟩ hkc; rw [Finset.mem_product] at hkc; rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [coe_projectiveRayUnitsEquiv, H.smul_mem_iff c.ne_zero, hmemH k.val,
          ZMod.natCast_zmod_val]; exact hkc.1
      · intro u hu; rw [Finset.mem_filter] at hu; obtain ⟨⟨k, c⟩, rfl⟩ := eψ.surjective u
        have hk := hu.2; rw [coe_projectiveRayUnitsEquiv, H.smul_mem_iff c.ne_zero, hmemH k.val,
          ZMod.natCast_zmod_val] at hk
        exact ⟨(k, c), Finset.mem_product.mpr ⟨hk, Finset.mem_univ c⟩, rfl⟩
    rw [Finset.card_product, Finset.card_univ, Fintype.card_units, card_units_mem_submodule H,
      hdimH] at hbij
    have hq_sq : q ^ 2 - 1 = (q + 1) * (q - 1) := by
      have hq1 : 1 ≤ q := by omega
      have hq2' : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq1; zify [hq1, hq2']; ring
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) (hbij.trans hq_sq)
  refine ⟨ZMod.card v, hcardD, fun d hd ↦ ?_⟩
  rw [← Finset.card_filter_add_mem_eq_card_filter_sub_eq]
  have hd_pos : 0 < d.val := Nat.pos_of_ne_zero fun h0 ↦ hd ((ZMod.val_eq_zero d).mp h0)
  have hd_not_dvd : ¬ ((v : ℤ) ∣ (d.val : ℤ)) := by
    norm_cast; exact Nat.not_dvd_of_pos_of_lt hd_pos d.val_lt
  have hγd_not_mem : γ ^ d.val ∉ Set.range (algebraMap F E) := by
    have h := mt (zpow_mem_range_algebraMap_iff_dvd hcardE hg (d.val : ℤ)).mp (hv ▸ hd_not_dvd)
    rwa [zpow_natCast, Units.val_pow_eq_pow_val] at h
  have hγd0 : γ ^ d.val ≠ 0 := pow_ne_zero d.val g.ne_zero
  let ed : E ≃ₗ[F] E := LinearEquiv.ofBijective (LinearMap.mulLeft F (γ ^ d.val)⁻¹)
    ⟨mul_right_injective₀ (inv_ne_zero hγd0),
      fun y ↦ ⟨γ ^ d.val * y, inv_mul_cancel_left₀ hγd0 y⟩⟩
  let Hd : Submodule F E := H.map ed.toLinearMap
  have hmem_Hd : ∀ x : E, x ∈ Hd ↔ γ ^ d.val * x ∈ H := fun x ↦ by
    rw [Submodule.mem_map]
    refine ⟨?_, fun hx ↦ ⟨γ ^ d.val * x, hx, inv_mul_cancel_left₀ hγd0 x⟩⟩
    rintro ⟨y, hy, rfl⟩; change γ ^ d.val * ((γ ^ d.val)⁻¹ * y) ∈ H; rwa [mul_inv_cancel_left₀ hγd0]
  have hdimHd : Module.finrank F Hd = 2 := (ed.finrank_map_eq H).trans hdimH
  have hH_ne_Hd : H ≠ Hd := fun hEq ↦ hγd_not_mem <|
    mem_range_algebraMap_of_stabilize_hyperplane hdimE hdimH fun h hh ↦ (hmem_Hd h).mp (hEq ▸ hh)
  have hH_lt_sup : H < H ⊔ Hd := lt_iff_le_and_ne.mpr ⟨le_sup_left, fun hEq ↦ hH_ne_Hd <|
    (Submodule.eq_of_le_of_finrank_eq (le_sup_right.trans hEq.symm.le)
      (hdimHd.trans hdimH.symm)).symm⟩
  have hsup_gt : 2 < Module.finrank F (H ⊔ Hd : Submodule F E) :=
    hdimH ▸ Submodule.finrank_lt_finrank_of_lt hH_lt_sup
  have hsup_le : Module.finrank F (H ⊔ Hd : Submodule F E) ≤ 3 :=
    (Submodule.finrank_le _).trans_eq hdimE
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq H Hd
  have hdim_inf : Module.finrank F (H ⊓ Hd : Submodule F E) = 1 := by omega
  have hbij2 : #((D.filter fun k₂ ↦ k₂ + d ∈ D) ×ˢ (Finset.univ : Finset Fˣ)) =
      #(Finset.univ.filter fun u : Eˣ ↦ (u : E) ∈ (H ⊓ Hd : Submodule F E)) := by
    refine Finset.card_bij (fun kc _ ↦ eψ kc) ?_ (fun _ _ _ _ h ↦ eψ.injective h) ?_
    · rintro ⟨k₂, c⟩ hkc; rw [Finset.mem_product, Finset.mem_filter] at hkc
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, Submodule.mem_inf.mpr ⟨?_, ?_⟩⟩
      · rw [coe_projectiveRayUnitsEquiv, H.smul_mem_iff c.ne_zero, hmemH k₂.val,
          ZMod.natCast_zmod_val]; exact hkc.1.1
      · rw [hmem_Hd, coe_projectiveRayUnitsEquiv, mul_smul_comm, ← pow_add, add_comm d.val k₂.val,
          H.smul_mem_iff c.ne_zero, hmemH (k₂.val + d.val), Nat.cast_add, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val]; exact hkc.1.2
    · intro u hu; rw [Finset.mem_filter] at hu; obtain ⟨⟨k₂, c⟩, rfl⟩ := eψ.surjective u
      rcases Submodule.mem_inf.mp hu.2 with ⟨huH, huHd⟩
      rw [coe_projectiveRayUnitsEquiv, H.smul_mem_iff c.ne_zero, hmemH k₂.val,
        ZMod.natCast_zmod_val] at huH
      rw [hmem_Hd, coe_projectiveRayUnitsEquiv, mul_smul_comm, ← pow_add, add_comm d.val k₂.val,
        H.smul_mem_iff c.ne_zero, hmemH (k₂.val + d.val), Nat.cast_add, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val] at huHd
      exact ⟨(k₂, c), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨huH, huHd⟩, Finset.mem_univ c⟩,
        rfl⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_units, card_units_mem_submodule (H ⊓ Hd),
    hdim_inf, pow_one] at hbij2
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) (hbij2.trans (one_mul (q - 1)).symm)

/-- **Hall–Singer Recurrence Difference Set Theorem**: over every finite field `F` of cardinality
`q := Fintype.card F` (`v := q ^ 2 + q + 1`), there exist coefficients `a₁, a₂, a₃ : F` such that
the zero set of `singerRecurrence a₁ a₂ a₃` is periodic modulo `v` and its residues in `ZMod v`
form a planar `(q ^ 2 + q + 1, q + 1, 1)`-difference set. -/
theorem exists_singerRecurrence_isDifferenceSet (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∃ a₁ a₂ a₃ : F,
      (∀ k : ℕ,
        singerRecurrence a₁ a₂ a₃ (k + (Fintype.card F ^ 2 + Fintype.card F + 1)) = 0 ↔
          singerRecurrence a₁ a₂ a₃ k = 0) ∧
      ((Finset.univ : Finset (ZMod (Fintype.card F ^ 2 + Fintype.card F + 1))).filter
        fun (k : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) ↦
          singerRecurrence a₁ a₂ a₃ k.val = 0).IsDifferenceSet
        (Fintype.card F ^ 2 + Fintype.card F + 1) (Fintype.card F + 1) 1 := by
  classical
  let q := Fintype.card F; let v := q ^ 2 + q + 1
  obtain ⟨P, hmon, hdeg, hirr⟩ := exists_irreducible_monic_cubic F
  let : Fact (Irreducible P) := ⟨hirr⟩; let E := AdjoinRoot P
  let pb := AdjoinRoot.powerBasis hmon.ne_zero
  let : Fintype E := Fintype.ofEquiv (Fin P.natDegree → F) pb.basis.equivFun.symm.toEquiv
  have : Module.Free F E := .of_basis pb.basis; have : Module.Finite F E := .of_basis pb.basis
  have hdimE : Module.finrank F E = 3 :=
    (PowerBasis.finrank pb).trans ((AdjoinRoot.powerBasis_dim hmon.ne_zero).trans hdeg)
  have hcardE : Fintype.card E = q ^ 3 := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin,
      AdjoinRoot.powerBasis_dim hmon.ne_zero, hdeg]
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Eˣ)
  let γ : E := (g : E)
  have hlin : LinearIndependent F (fun i : Fin 3 ↦ γ ^ (i : ℕ)) :=
    linearIndependent_pow_three_of_zpowers_eq_top hdimE hg
  let B : Module.Basis (Fin 3) F E :=
    basisOfLinearIndependentOfCardEqFinrank hlin (by rw [Fintype.card_fin, hdimE])
  have hB : ∀ i : Fin 3, B i = γ ^ (i : ℕ) :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin _)
  have hB0 : B 0 = 1 := by simpa using hB 0
  have hB1 : B 1 = γ := by simpa using hB 1
  have hB2 : B 2 = γ ^ 2 := by simpa using hB 2
  let a₁ : F := B.repr (γ ^ 3) 2; let a₂ : F := B.repr (γ ^ 3) 1; let a₃ : F := B.repr (γ ^ 3) 0
  have hγ3 : γ ^ 3 = a₁ • γ ^ 2 + a₂ • γ + a₃ • 1 := by
    have hsum := (B.sum_repr (γ ^ 3)).symm; rw [Fin.sum_univ_three, hB0, hB1, hB2] at hsum
    change γ ^ 3 = a₃ • 1 + a₂ • γ + a₁ • γ ^ 2 at hsum; rw [hsum]; abel
  let φ : E →ₗ[F] F := B.coord 2
  have hφ0 : φ 1 = 0 := by
    rw [← hB0, Module.Basis.coord_apply, B.repr_self, Finsupp.single_eq_of_ne (by decide)]
  have hφ1 : φ γ = 0 := by
    rw [← hB1, Module.Basis.coord_apply, B.repr_self, Finsupp.single_eq_of_ne (by decide)]
  have hφ2 : φ (γ ^ 2) = 1 := by
    rw [← hB2, Module.Basis.coord_apply, B.repr_self, Finsupp.single_eq_same]
  have hrec : ∀ k : ℕ, φ (γ ^ k) = singerRecurrence a₁ a₂ a₃ k :=
    singerRecurrence_eq_apply_pow hγ3 hφ0 hφ1 hφ2
  have hγv_mem : γ ^ v ∈ Set.range (algebraMap F E) := by
    have h := (zpow_mem_range_algebraMap_iff_dvd hcardE hg (v : ℤ)).mpr (dvd_refl _)
    rwa [zpow_natCast, Units.val_pow_eq_pow_val] at h
  obtain ⟨rv, hrv⟩ := hγv_mem
  have hrv0 : rv ≠ 0 := fun h0 ↦ pow_ne_zero v g.ne_zero (by rw [← hrv, h0, map_zero])
  have hper : ∀ k : ℕ,
      singerRecurrence a₁ a₂ a₃ (k + v) = 0 ↔ singerRecurrence a₁ a₂ a₃ k = 0 := fun k ↦ by
    rw [← hrec (k + v), ← hrec k, add_comm k v, pow_add, ← hrv, ← Algebra.smul_def, map_smul,
      smul_eq_mul, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hrv0, Or.inr⟩
  have hper_mul : ∀ m t : ℕ,
      singerRecurrence a₁ a₂ a₃ (m + v * t) = 0 ↔ singerRecurrence a₁ a₂ a₃ m = 0 := fun m t ↦ by
    induction t with | zero => simp | succ t ih => rw [Nat.mul_succ, ← add_assoc, hper, ih]
  let H : Submodule F E := LinearMap.ker φ
  have hrange_top : LinearMap.range φ = ⊤ := Submodule.eq_top_iff'.mpr fun x ↦
    ⟨x • γ ^ 2, by rw [map_smul, hφ2, smul_eq_mul, mul_one]⟩
  have hdimH : Module.finrank F H = 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange_top, finrank_top, Module.finrank_self F, Module.finrank_eq_card_basis B,
      Fintype.card_fin] at hrk; exact Nat.add_left_cancel hrk
  let D : Finset (ZMod v) :=
    (Finset.univ : Finset (ZMod v)).filter fun k ↦ singerRecurrence a₁ a₂ a₃ k.val = 0
  have hmemH : ∀ n : ℕ, γ ^ n ∈ H ↔ (n : ZMod v) ∈ D := fun n ↦ by
    simp only [H, LinearMap.mem_ker, hrec, D, Finset.mem_filter, Finset.mem_univ, true_and,
      ZMod.val_natCast]; conv_lhs => rw [(Nat.mod_add_div n v).symm]
    exact hper_mul (n % v) (n / v)
  refine ⟨a₁, a₂, a₃, hper, ?_⟩
  convert isDifferenceSet_filter_ker_of_cubic rfl hdimE hcardE hg hdimH hmemH using 2
end SingerDifferenceSet
end FiniteField

namespace Finset
private lemma exists_isDifferenceSet_planar_of_field (F : Type*) [Field F] [Fintype F] {q : ℕ}
    (hq : Fintype.card F = q) :
    ∃ D : Finset (ZMod (q ^ 2 + q + 1)), D.IsDifferenceSet (q ^ 2 + q + 1) (q + 1) 1 := by
  classical
  subst hq
  obtain ⟨a₁, a₂, a₃, -, hD⟩ := FiniteField.exists_singerRecurrence_isDifferenceSet F
  exact ⟨_, hD⟩

/-- **Singer's Planar Difference Set Theorem**: for every prime power `q`, there exists a planar
`(q ^ 2 + q + 1, q + 1, 1)`-difference set in `ZMod (q ^ 2 + q + 1)`. -/
theorem exists_isDifferenceSet_planar_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ D : Finset (ZMod (q ^ 2 + q + 1)), D.IsDifferenceSet (q ^ 2 + q + 1) (q + 1) 1 := by
  classical
  obtain ⟨p, e, hp, he, hpe⟩ := (isPrimePow_nat_iff q).mp hq
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p e) := Fintype.ofFinite (GaloisField p e)
  have hcard : Fintype.card (GaloisField p e) = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he.ne', hpe]
  exact exists_isDifferenceSet_planar_of_field (GaloisField p e) hcard

/-- Degenerate `q = 0` planar difference set `{0}` in `ZMod 1`. -/
theorem exists_isDifferenceSet_planar_zero :
    ∃ D : Finset (ZMod 1), D.IsDifferenceSet 1 1 1 :=
  ⟨{0}, ZMod.card 1, card_singleton 0, fun d hd ↦ False.elim (hd (Subsingleton.elim d 0))⟩

/-- Degenerate `q = 1` planar difference set `{0, 1}` in `ZMod 3`. -/
theorem exists_isDifferenceSet_planar_one : ∃ D : Finset (ZMod 3), D.IsDifferenceSet 3 2 1 :=
  ⟨{0, 1}, by rw [isDifferenceSet_iff, ZMod.card 3]; decide⟩
end Finset
namespace Configuration
section SingerPlanesAndWitnesses
/-- For every prime power `q`, there exists a cyclic `(q ^ 2 + q + 1, q + 1, 1)`-difference set `D`
on `ZMod (q ^ 2 + q + 1)` equipping `(ZMod (q ^ 2 + q + 1), CyclicLine (q ^ 2 + q + 1) D)` with a
`Configuration.ProjectivePlane` structure. -/
theorem exists_cyclicProjectivePlane_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ D : Finset (ZMod (q ^ 2 + q + 1)),
      D.IsDifferenceSet (q ^ 2 + q + 1) (q + 1) 1 ∧
        Nonempty (ProjectivePlane (ZMod (q ^ 2 + q + 1)) (CyclicLine (q ^ 2 + q + 1) D)) := by
  obtain ⟨D, hD⟩ := Finset.exists_isDifferenceSet_planar_of_isPrimePow hq
  exact ⟨D, hD, ⟨CyclicLine.projectivePlaneOfIsDifferenceSet hq.two_le rfl hD⟩⟩

/-- Strengthened form of `Configuration.exists_cyclicProjectivePlane_of_isPrimePow` recording that
the constructed cyclic projective plane has order equal to `q`. -/
theorem exists_cyclicProjectivePlane_order_eq_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (D : Finset (ZMod (q ^ 2 + q + 1)))
      (inst : ProjectivePlane (ZMod (q ^ 2 + q + 1)) (CyclicLine (q ^ 2 + q + 1) D)),
      D.IsDifferenceSet (q ^ 2 + q + 1) (q + 1) 1 ∧
        @ProjectivePlane.order (ZMod (q ^ 2 + q + 1)) (CyclicLine (q ^ 2 + q + 1) D) _ inst =
          q := by
  obtain ⟨D, hD⟩ := Finset.exists_isDifferenceSet_planar_of_isPrimePow hq
  exact ⟨D, CyclicLine.projectivePlaneOfIsDifferenceSet hq.two_le rfl hD, hD,
    CyclicLine.order_eq_of_isDifferenceSet hq.two_le rfl hD⟩

/-- Singer's planar `(13, 4, 1)`-difference set `{0, 1, 3, 9}` in `ZMod 13`, realizing the cyclic
projective plane `PG(2, 3)` of order `3`. -/
def singerThirteenDiffSet : Finset (ZMod 13) := {0, 1, 3, 9}

/-- Definitional unfolding of `Configuration.singerThirteenDiffSet`. -/
lemma singerThirteenDiffSet_def : singerThirteenDiffSet = ({0, 1, 3, 9} : Finset (ZMod 13)) := rfl

/-- Membership characterization for `Configuration.singerThirteenDiffSet`. -/
@[simp, grind =] lemma mem_singerThirteenDiffSet {x : ZMod 13} :
    x ∈ singerThirteenDiffSet ↔ x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 9 := by simp [singerThirteenDiffSet]

/-- The Singer difference set `{0, 1, 3, 9}` in `ZMod 13` has cardinality `4`. -/
@[simp, grind =] lemma card_singerThirteenDiffSet : #singerThirteenDiffSet = 4 := by decide

/-- `{0, 1, 3, 9}` is a planar `(13, 4, 1)`-difference set in `ZMod 13`. -/
theorem isDifferenceSet_singerThirteenDiffSet : singerThirteenDiffSet.IsDifferenceSet 13 4 1 := by
  rw [Finset.isDifferenceSet_iff, ZMod.card 13, singerThirteenDiffSet_def]; decide

/-- Over `ZMod 3`, the zero locus in `ZMod 13` of `FiniteField.singerRecurrence 0 1 2` is
`Configuration.singerThirteenDiffSet = {0, 1, 3, 9}`. -/
theorem singerRecurrence_filter_eq_singerThirteenDiffSet :
    ((Finset.univ : Finset (ZMod 13)).filter fun k ↦
      FiniteField.singerRecurrence (0 : ZMod 3) 1 2 k.val = 0) = singerThirteenDiffSet := by
  rw [singerThirteenDiffSet_def]; decide

/-- Line type of the cyclic projective plane `PG(2, 3)` on `ZMod 13`. -/
abbrev SingerThirteenCyclicLine : Type := CyclicLine 13 singerThirteenDiffSet

/-- `(ZMod 13, SingerThirteenCyclicLine)` is a `Configuration.ProjectivePlane`. -/
noncomputable instance instProjectivePlaneSingerThirteen :
    ProjectivePlane (ZMod 13) SingerThirteenCyclicLine :=
  CyclicLine.projectivePlaneOfIsDifferenceSet (q := 3) (by decide) (by decide)
    isDifferenceSet_singerThirteenDiffSet

/-- The cyclic projective plane `(ZMod 13, SingerThirteenCyclicLine)` has order `3`. -/
theorem order_singerThirteen_eq : ProjectivePlane.order (ZMod 13) SingerThirteenCyclicLine = 3 :=
  CyclicLine.order_eq_of_isDifferenceSet (q := 3) (by decide) (by decide)
    isDifferenceSet_singerThirteenDiffSet

/-- Under `Configuration.cyclicPolarity 13 singerThirteenDiffSet`, `0` is an absolute point while
`1` is not an absolute point. -/
theorem exists_absolute_and_nonAbsolute_singerThirteen :
    IsAbsolutePoint (cyclicPolarity 13 singerThirteenDiffSet) (0 : ZMod 13) ∧
      ¬ IsAbsolutePoint (cyclicPolarity 13 singerThirteenDiffSet) (1 : ZMod 13) := by
  rw [isAbsolutePoint_cyclicPolarity_iff, isAbsolutePoint_cyclicPolarity_iff,
    singerThirteenDiffSet_def]; decide

/-- Negative non-tautology witness on `ZMod 13`: `{0, 1, 2, 3}` has cardinality `4` on
`[Nontrivial]` carrier `ZMod 13`, yet fails to be a `(13, 4, 1)`-difference set. -/
theorem not_isDifferenceSet_zero_one_two_three_zmod_thirteen :
    ¬ ({0, 1, 2, 3} : Finset (ZMod 13)).IsDifferenceSet 13 4 1 := by
  rw [Finset.isDifferenceSet_iff, ZMod.card 13]; decide

/-- Negative geometric witness on `ZMod 13`: `(ZMod 13, CyclicLine 13 {0, 1, 2, 3})` admits no
`Configuration.ProjectivePlane` structure. -/
theorem not_nonempty_projectivePlane_zero_one_two_three_zmod_thirteen :
    ¬ Nonempty (ProjectivePlane (ZMod 13) (CyclicLine 13 ({0, 1, 2, 3} : Finset (ZMod 13)))) := by
  rintro ⟨hP⟩; let D₀ : Finset (ZMod 13) := {0, 1, 2, 3}
  obtain ⟨hq, hv, -, hD⟩ := @CyclicLine.isDifferenceSet_of_projectivePlane 13 _ D₀ hP
  set q := @ProjectivePlane.order (ZMod 13) (CyclicLine 13 D₀) _ hP
  rw [show q = 3 by nlinarith] at hD
  exact not_isDifferenceSet_zero_one_two_three_zmod_thirteen hD
end SingerPlanesAndWitnesses
end Configuration
