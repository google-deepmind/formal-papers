module

public import PaperLib.Combinatorics.Configuration.LeviGraph

import PaperLib.GroupTheory.GroupAction.InvolutiveOrbit.Basic

/-!
# Baer Polarity Theory for Finite Projective Planes

This module develops fixed-point parity for involutions on finite types together with Reinhold
Baer's 1946 theorems governing absolute points and absolute lines of polarities on finite
projective planes of odd and even order.

On any non-absolute line `l` of a projective plane `(P, L)` equipped with a polarity `π`,
intersecting `l` with the polar line of `p ∈ l` defines an involution on `{p : P // p ∈ l}` whose
fixed points are precisely the absolute points on `l`. Consequently, the non-absolute points on `l`
have even cardinality when `P` is finite. Specializing this parity obstruction to finite projective
planes of order `q = ProjectivePlane.order P L` yields two contrasting structural regimes:

1. **Odd order `q` (`Odd (ProjectivePlane.order P L)`)**: a line is absolute if and only if it
   contains a unique absolute point; moreover, whenever `π` has `q + 1` absolute points, every line
   contains at most `2` absolute points, so no three distinct absolute points are collinear.
2. **Even order `q` (`Even (ProjectivePlane.order P L)`)**: every line contains an odd number of
   absolute points (hence at least one absolute point), `π` has at least `q + 1` absolute points,
   and whenever `π` has `q + 1` absolute points, all absolute points are collinear on a unique
   line.

Both regimes are realized and separated on explicit cyclic projective planes: the Fano plane
`(ZMod 7, FanoCyclicLine)` of even order `2` (whose `3` absolute points `{0, 4, 5}` form the line
`⟨4⟩`) and the cyclic plane `(ZMod 13, BaerThirteenLine)` of odd order `3` with base difference set
`{0, 1, 3, 9}` (whose `4` absolute points `{0, 7, 8, 11}` form an oval with no three collinear
points, witnessing sharpness of the even-order hypothesis).

## Main declarations

- `Function.Involutive.even_natCard_iff_even_fixedPoints`,
  `Function.Involutive.odd_natCard_iff_odd_fixedPoints`,
  `Function.Involutive.even_natCard_of_forall_ne`,
  `Function.Involutive.even_fintypeCard_of_forall_ne`:
  fixed-point parity and fixed-point-free evenness for involutions on finite types.
- `Configuration.IsPolarity.ne_polar_of_not_isAbsoluteLine`,
  `Configuration.IsPolarity.nonAbsoluteLineInvolution`,
  `Configuration.IsPolarity.involutive_nonAbsoluteLineInvolution`,
  `Configuration.IsPolarity.nonAbsoluteLineInvolution_eq_self_iff`,
  `Configuration.IsPolarity.nonAbsolutePointsInvolution`,
  `Configuration.card_absolutePoints_add_card_nonAbsolutePoints_on_line`,
  `Configuration.IsPolarity.even_card_nonAbsolutePoints_on_line`:
  Baer's involution on any non-absolute line of a projective plane and evenness of the number of
  non-absolute points on that line.
- `Configuration.IsPolarity.isAbsoluteLine_iff_card_absolutePoints_eq_one`,
  `Configuration.IsPolarity.isAbsoluteLine_iff_existsUnique_absolutePoint_mem`,
  `Configuration.IsPolarity.card_absolutePoints_on_line_le_two`,
  `Configuration.IsPolarity.not_three_collinear_absolutePoints`:
  Baer's odd-order polarity characterization and `(q + 1)`-oval non-collinearity theorem.
- `Configuration.IsPolarity.odd_card_absolutePoints_on_line`,
  `Configuration.IsPolarity.exists_absolutePoint_mem`,
  `Configuration.IsPolarity.order_add_one_le_card_absolutePoints`,
  `Configuration.IsPolarity.mem_iff_isAbsolutePoint_of_two_mem`,
  `Configuration.IsPolarity.existsUnique_line_isAbsolutePoint_iff_mem`,
  `Configuration.IsPolarity.exists_line_forall_isAbsolutePoint_imp_mem`:
  Baer's even-order line parity, `q + 1` lower bound, and unique collinearity line at equality.
- `Configuration.isAbsolutePoint_fanoPolarity_iff`,
  `Configuration.card_absolutePoints_fanoPolarity`,
  `Configuration.BaerThirteenLine`, `Configuration.instProjectivePlaneBaerThirteen`,
  `Configuration.baerThirteenPolarity`,
  `Configuration.not_exists_line_forall_isAbsolutePoint_baerThirteenPolarity`:
  `[Nontrivial]` even-order (`q = 2`) and odd-order (`q = 3`) cyclic polarity witnesses.

## References

* Boris Alexeev, Dustin G. Mixon, *Forbidden Sidon subsets of perfect difference sets, featuring
  a human-assisted proof*, arXiv:2510.19804 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace Function.Involutive

/-- On a finite type `α`, an involution `f : α → α` has the same parity of `Nat.card α` as its
fixed-point subtype `{x : α // f x = x}`. -/
theorem even_natCard_iff_even_fixedPoints {α : Type*} [Finite α] {f : α → α}
    (hf : Function.Involutive f) :
    Even (Nat.card α) ↔ Even (Nat.card {x : α // f x = x}) := by
  have hdecomp := hf.card_eq_achiralCount_add_two_mul_chiralOrbitCount
  rw [hf.achiralCount_def] at hdecomp
  have hfixed : Nat.card {x : α // Function.IsAchiral f x} = Nat.card {x : α // f x = x} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Function.isAchiral_iff)
  rw [hdecomp, hfixed, Nat.even_add]
  exact ⟨fun h ↦ h.mpr (even_two_mul _), fun h ↦ iff_of_true h (even_two_mul _)⟩

/-- Odd parity counterpart of `Function.Involutive.even_natCard_iff_even_fixedPoints`: on a finite
type `α`, `Nat.card α` is odd iff `Nat.card {x : α // f x = x}` is odd. -/
theorem odd_natCard_iff_odd_fixedPoints {α : Type*} [Finite α] {f : α → α}
    (hf : Function.Involutive f) :
    Odd (Nat.card α) ↔ Odd (Nat.card {x : α // f x = x}) := by
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, hf.even_natCard_iff_even_fixedPoints]

/-- Every fixed-point-free involution `f : α → α` on a `[Finite α]` type forces `Nat.card α` to be
even. -/
theorem even_natCard_of_forall_ne {α : Type*} [Finite α] {f : α → α}
    (hf : Function.Involutive f) (hne : ∀ x, f x ≠ x) :
    Even (Nat.card α) := by
  rw [hf.even_natCard_iff_even_fixedPoints]
  let _ : IsEmpty {x : α // f x = x} := ⟨fun x ↦ hne x.val x.property⟩
  rw [Nat.card_of_isEmpty]
  exact Even.zero

/-- `Fintype.card` version of `Function.Involutive.even_natCard_of_forall_ne`: every
fixed-point-free involution on a `[Fintype α]` carrier forces `Fintype.card α` to be even. -/
theorem even_fintypeCard_of_forall_ne {α : Type*} [Fintype α] {f : α → α}
    (hf : Function.Involutive f) (hne : ∀ x, f x ≠ x) :
    Even (Fintype.card α) := by
  rw [← Nat.card_eq_fintype_card]
  exact hf.even_natCard_of_forall_ne hne

end Function.Involutive

namespace Configuration

section GeneralPolarity

variable {P L : Type*} [Membership P L]

/-- If `l` is a non-absolute line under a polarity `π`, then for every point `p ∈ l`, `l` is
distinct from the polar line `Dual.ofDual (π.pointEquiv p)` of `p`. -/
lemma IsPolarity.ne_polar_of_not_isAbsoluteLine {π : Iso P L (Dual L) (Dual P)}
    (hπ : IsPolarity π) {l : L} (hl : ¬ IsAbsoluteLine π l) {p : P} (hp : p ∈ l) :
    l ≠ Dual.ofDual (π.pointEquiv p) := by
  intro heq
  apply hl
  rw [isAbsoluteLine_iff]
  have hpole : Dual.ofDual (π.lineEquiv l) = p := by
    rw [heq]
    exact hπ p
  rwa [hpole]

/-- In a partial linear configuration equipped with a polarity `π`, every absolute line `l` has
`Nat.card` of incident absolute points equal to `1`. -/
theorem IsPolarity.card_absolutePoints_on_line_eq_one [PartialLinear P L]
    {π : Iso P L (Dual L) (Dual P)} (hπ : IsPolarity π) {l : L} (hl : IsAbsoluteLine π l) :
    Nat.card {p : P // p ∈ l ∧ IsAbsolutePoint π p} = 1 := by
  obtain ⟨p₀, hp₀, huniq⟩ := hπ.existsUnique_absolutePoint_mem hl
  exact Nat.card_eq_one_iff_exists.mpr ⟨⟨p₀, hp₀⟩, fun q ↦ Subtype.ext (huniq q.val q.property)⟩

/-- Partition of the points on a line `l` into absolute and non-absolute points with respect to a
correlation `π` when `P` is finite. -/
theorem card_absolutePoints_add_card_nonAbsolutePoints_on_line [Finite P]
    (π : Iso P L (Dual L) (Dual P)) (l : L) :
    Nat.card {p : P // p ∈ l ∧ IsAbsolutePoint π p} +
      Nat.card {p : P // p ∈ l ∧ ¬ IsAbsolutePoint π p} = pointCount P l := by
  classical
  have h1 : Nat.card {p : P // p ∈ l ∧ IsAbsolutePoint π p} =
      Nat.card {p : {q : P // q ∈ l} // IsAbsolutePoint π p.val} :=
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ l) (IsAbsolutePoint π)).symm
  have h2 : Nat.card {p : P // p ∈ l ∧ ¬ IsAbsolutePoint π p} =
      Nat.card {p : {q : P // q ∈ l} // ¬ IsAbsolutePoint π p.val} :=
    Nat.card_congr
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ l) (fun p ↦ ¬ IsAbsolutePoint π p)).symm
  rw [h1, h2, ← Nat.card_sum, pointCount]
  exact Nat.card_congr (Equiv.sumCompl (fun p : {q : P // q ∈ l} ↦ IsAbsolutePoint π p.val))

end GeneralPolarity

section NonAbsoluteLineInvolution

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]

/-- **Baer's non-absolute line involution.** On any non-absolute line `l` of a projective plane
`(P, L)` equipped with a polarity `π`, sending `p ∈ l` to the unique intersection of `l` with the
polar line `Dual.ofDual (π.pointEquiv p.1)` defines a map `{q : P // q ∈ l} → {q : P // q ∈ l}`. -/
noncomputable def IsPolarity.nonAbsoluteLineInvolution {π : Iso P L (Dual L) (Dual P)}
    (hπ : IsPolarity π) {l : L} (hl : ¬ IsAbsoluteLine π l) (p : {q : P // q ∈ l}) :
    {q : P // q ∈ l} :=
  ⟨HasPoints.mkPoint (hπ.ne_polar_of_not_isAbsoluteLine hl p.property),
    (HasPoints.mkPoint_ax (hπ.ne_polar_of_not_isAbsoluteLine hl p.property)).1⟩

/-- Definitional unfolding of `Configuration.IsPolarity.nonAbsoluteLineInvolution`. -/
lemma IsPolarity.nonAbsoluteLineInvolution_def {π : Iso P L (Dual L) (Dual P)}
    (hπ : IsPolarity π) {l : L} (hl : ¬ IsAbsoluteLine π l) (p : {q : P // q ∈ l}) :
    hπ.nonAbsoluteLineInvolution hl p =
      ⟨HasPoints.mkPoint (hπ.ne_polar_of_not_isAbsoluteLine hl p.property),
        (HasPoints.mkPoint_ax (hπ.ne_polar_of_not_isAbsoluteLine hl p.property)).1⟩ := rfl

/-- Underlying point of `hπ.nonAbsoluteLineInvolution hl p` in `P`. -/
@[simp, grind =] lemma IsPolarity.coe_nonAbsoluteLineInvolution {π : Iso P L (Dual L) (Dual P)}
    (hπ : IsPolarity π) {l : L} (hl : ¬ IsAbsoluteLine π l) (p : {q : P // q ∈ l}) :
    (hπ.nonAbsoluteLineInvolution hl p : P) =
      HasPoints.mkPoint (hπ.ne_polar_of_not_isAbsoluteLine hl p.property) := rfl

/-- For every `p` on a non-absolute line `l`, `hπ.nonAbsoluteLineInvolution hl p` lies on the polar
line `Dual.ofDual (π.pointEquiv p.1)`. -/
lemma IsPolarity.nonAbsoluteLineInvolution_mem_polar {π : Iso P L (Dual L) (Dual P)}
    (hπ : IsPolarity π) {l : L} (hl : ¬ IsAbsoluteLine π l) (p : {q : P // q ∈ l}) :
    (hπ.nonAbsoluteLineInvolution hl p : P) ∈ Dual.ofDual (π.pointEquiv p.val) :=
  (HasPoints.mkPoint_ax (hπ.ne_polar_of_not_isAbsoluteLine hl p.property)).2

/-- Uniqueness characterization of `hπ.nonAbsoluteLineInvolution hl p`: for `p, q` on `l`,
`hπ.nonAbsoluteLineInvolution hl p = q` holds if and only if `q.1` lies on the polar line of
`p.1`. -/
lemma IsPolarity.nonAbsoluteLineInvolution_eq_iff {π : Iso P L (Dual L) (Dual P)}
    (hπ : IsPolarity π) {l : L} (hl : ¬ IsAbsoluteLine π l) {p q : {r : P // r ∈ l}} :
    hπ.nonAbsoluteLineInvolution hl p = q ↔ (q : P) ∈ Dual.ofDual (π.pointEquiv p.val) := by
  constructor
  · rintro rfl
    exact hπ.nonAbsoluteLineInvolution_mem_polar hl p
  · intro hq
    apply Subtype.ext
    exact PartialLinear.eq_of_ne_line (hπ.ne_polar_of_not_isAbsoluteLine hl p.property)
      (hπ.nonAbsoluteLineInvolution hl p).property q.property
      (hπ.nonAbsoluteLineInvolution_mem_polar hl p) hq

/-- Baer's map `hπ.nonAbsoluteLineInvolution hl` on a non-absolute line `l` is involutive. -/
theorem IsPolarity.involutive_nonAbsoluteLineInvolution {π : Iso P L (Dual L) (Dual P)}
    (hπ : IsPolarity π) {l : L} (hl : ¬ IsAbsoluteLine π l) :
    Function.Involutive (hπ.nonAbsoluteLineInvolution hl) := by
  intro p
  rw [hπ.nonAbsoluteLineInvolution_eq_iff hl, hπ.mem_pointEquiv_comm]
  exact hπ.nonAbsoluteLineInvolution_mem_polar hl p

/-- Fixed points of `hπ.nonAbsoluteLineInvolution hl` on `{q : P // q ∈ l}` are precisely the
absolute points of `π` lying on `l`. -/
@[simp] theorem IsPolarity.nonAbsoluteLineInvolution_eq_self_iff
    {π : Iso P L (Dual L) (Dual P)} (hπ : IsPolarity π) {l : L} (hl : ¬ IsAbsoluteLine π l)
    (p : {q : P // q ∈ l}) :
    hπ.nonAbsoluteLineInvolution hl p = p ↔ IsAbsolutePoint π p.val := by
  rw [hπ.nonAbsoluteLineInvolution_eq_iff hl, isAbsolutePoint_iff]

/-- Restriction of Baer's non-absolute line involution to the subtype
`{q : P // q ∈ l ∧ ¬ IsAbsolutePoint π q}` of non-absolute points on `l`. -/
noncomputable def IsPolarity.nonAbsolutePointsInvolution {π : Iso P L (Dual L) (Dual P)}
    (hπ : IsPolarity π) {l : L} (hl : ¬ IsAbsoluteLine π l)
    (p : {q : P // q ∈ l ∧ ¬ IsAbsolutePoint π q}) :
    {q : P // q ∈ l ∧ ¬ IsAbsolutePoint π q} :=
  ⟨(hπ.nonAbsoluteLineInvolution hl ⟨p.val, p.property.1⟩).val,
    (hπ.nonAbsoluteLineInvolution hl ⟨p.val, p.property.1⟩).property, fun habs ↦ p.property.2 <| by
      have hfix := (hπ.nonAbsoluteLineInvolution_eq_self_iff hl
        (hπ.nonAbsoluteLineInvolution hl ⟨p.val, p.property.1⟩)).mpr habs
      rw [hπ.involutive_nonAbsoluteLineInvolution hl ⟨p.val, p.property.1⟩] at hfix
      exact (hπ.nonAbsoluteLineInvolution_eq_self_iff hl ⟨p.val, p.property.1⟩).mp hfix.symm⟩

/-- Definitional unfolding of `Configuration.IsPolarity.nonAbsolutePointsInvolution`. -/
lemma IsPolarity.nonAbsolutePointsInvolution_def {π : Iso P L (Dual L) (Dual P)}
    (hπ : IsPolarity π) {l : L} (hl : ¬ IsAbsoluteLine π l)
    (p : {q : P // q ∈ l ∧ ¬ IsAbsolutePoint π q}) :
    (hπ.nonAbsolutePointsInvolution hl p : P) =
      (hπ.nonAbsoluteLineInvolution hl ⟨p.val, p.property.1⟩ : P) := rfl

/-- Underlying point of `hπ.nonAbsolutePointsInvolution hl p` in `P`. -/
@[simp, grind =] lemma IsPolarity.coe_nonAbsolutePointsInvolution {π : Iso P L (Dual L) (Dual P)}
    (hπ : IsPolarity π) {l : L} (hl : ¬ IsAbsoluteLine π l)
    (p : {q : P // q ∈ l ∧ ¬ IsAbsolutePoint π q}) :
    (hπ.nonAbsolutePointsInvolution hl p : P) =
      HasPoints.mkPoint (hπ.ne_polar_of_not_isAbsoluteLine hl p.property.1) := rfl

/-- `hπ.nonAbsolutePointsInvolution hl` is an involution on
`{q : P // q ∈ l ∧ ¬ IsAbsolutePoint π q}`. -/
theorem IsPolarity.involutive_nonAbsolutePointsInvolution {π : Iso P L (Dual L) (Dual P)}
    (hπ : IsPolarity π) {l : L} (hl : ¬ IsAbsoluteLine π l) :
    Function.Involutive (hπ.nonAbsolutePointsInvolution hl) := fun p ↦ by
  apply Subtype.ext
  exact congrArg (Subtype.val : {q : P // q ∈ l} → P)
    (hπ.involutive_nonAbsoluteLineInvolution hl ⟨p.val, p.property.1⟩)

/-- `hπ.nonAbsolutePointsInvolution hl` has no fixed points on
`{q : P // q ∈ l ∧ ¬ IsAbsolutePoint π q}`. -/
theorem IsPolarity.nonAbsolutePointsInvolution_ne_self {π : Iso P L (Dual L) (Dual P)}
    (hπ : IsPolarity π) {l : L} (hl : ¬ IsAbsoluteLine π l)
    (p : {q : P // q ∈ l ∧ ¬ IsAbsolutePoint π q}) :
    hπ.nonAbsolutePointsInvolution hl p ≠ p := by
  intro heq
  have hval : (hπ.nonAbsolutePointsInvolution hl p : P) = p.val := congrArg Subtype.val heq
  have hfix : hπ.nonAbsoluteLineInvolution hl ⟨p.val, p.property.1⟩ = ⟨p.val, p.property.1⟩ :=
      Subtype.ext hval
  exact p.property.2 ((hπ.nonAbsoluteLineInvolution_eq_self_iff hl ⟨p.val, p.property.1⟩).mp hfix)

/-- **Baer's non-absolute line parity.** On any non-absolute line `l` of a projective plane `(P, L)`
with `[Finite P]` and polarity `π`, the number of non-absolute points on `l` is even. -/
theorem IsPolarity.even_card_nonAbsolutePoints_on_line [Finite P] {π : Iso P L (Dual L) (Dual P)}
    (hπ : IsPolarity π) {l : L} (hl : ¬ IsAbsoluteLine π l) :
    Even (Nat.card {p : P // p ∈ l ∧ ¬ IsAbsolutePoint π p}) :=
  (hπ.involutive_nonAbsolutePointsInvolution hl).even_natCard_of_forall_ne
    (hπ.nonAbsolutePointsInvolution_ne_self hl)

end NonAbsoluteLineInvolution

section BaerOddOrder

variable {P L : Type*} [Membership P L] [Finite P] [Finite L] [ProjectivePlane P L]

/-- **Baer's odd-order absolute-line criterion (cardinality form).** In a finite projective plane of
odd order equipped with a polarity `π`, a line `l` is absolute if and only if `l` contains exactly
`1` absolute point. -/
theorem IsPolarity.isAbsoluteLine_iff_card_absolutePoints_eq_one
    {π : Iso P L (Dual L) (Dual P)} (hπ : IsPolarity π)
    (hodd : Odd (ProjectivePlane.order P L)) {l : L} :
    IsAbsoluteLine π l ↔ Nat.card {p : P // p ∈ l ∧ IsAbsolutePoint π p} = 1 := by
  constructor
  · exact hπ.card_absolutePoints_on_line_eq_one
  · intro hc
    by_contra hl
    have hpart := card_absolutePoints_add_card_nonAbsolutePoints_on_line π l
    rw [hc, ProjectivePlane.pointCount_eq P l] at hpart
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨m, hm⟩ := hπ.even_card_nonAbsolutePoints_on_line hl
    omega

/-- **Baer's odd-order absolute-line criterion (`∃!` form).** In a finite projective plane of odd
order equipped with a polarity `π`, a line `l` is absolute if and only if there exists a unique
absolute point on `l`. -/
theorem IsPolarity.isAbsoluteLine_iff_existsUnique_absolutePoint_mem
    {π : Iso P L (Dual L) (Dual P)} (hπ : IsPolarity π)
    (hodd : Odd (ProjectivePlane.order P L)) {l : L} :
    IsAbsoluteLine π l ↔ ∃! p : P, p ∈ l ∧ IsAbsolutePoint π p := by
  rw [hπ.isAbsoluteLine_iff_card_absolutePoints_eq_one hodd, Nat.card_eq_one_iff_exists]
  exact ⟨fun ⟨⟨p, hp⟩, huniq⟩ ↦ ⟨p, hp, fun q hq ↦ congrArg Subtype.val (huniq ⟨q, hq⟩)⟩,
    fun ⟨p, hp, huniq⟩ ↦ ⟨⟨p, hp⟩, fun ⟨q, hq⟩ ↦ Subtype.ext (huniq q hq)⟩⟩

/-- **Baer's odd-order `(q + 1)`-oval bound.** If a polarity `π` of a finite projective plane of
odd order `q` has exactly `q + 1` absolute points, then every line contains at most `2` absolute
points. -/
theorem IsPolarity.card_absolutePoints_on_line_le_two
    {π : Iso P L (Dual L) (Dual P)} (hπ : IsPolarity π)
    (hodd : Odd (ProjectivePlane.order P L))
    (hcard : Nat.card {p : P // IsAbsolutePoint π p} = ProjectivePlane.order P L + 1)
    (l : L) :
    Nat.card {p : P // p ∈ l ∧ IsAbsolutePoint π p} ≤ 2 := by
  by_cases hl : IsAbsoluteLine π l
  · rw [hπ.card_absolutePoints_on_line_eq_one hl]; omega
  · by_cases hex : ∃ p₀ : P, p₀ ∈ l ∧ IsAbsolutePoint π p₀
    · obtain ⟨p₀, hp₀l, hp₀abs⟩ := hex
      cases nonempty_fintype P
      cases nonempty_fintype L
      classical
      set q := ProjectivePlane.order P L
      have hq_gt : 1 < q := ProjectivePlane.one_lt_order P L
      let l₀ : L := Dual.ofDual (π.pointEquiv p₀)
      have hp₀l₀ : p₀ ∈ l₀ := hp₀abs
      have hl₀abs : IsAbsoluteLine π l₀ := hπ.isAbsoluteLine_pointEquiv_iff.mpr hp₀abs
      have hne_l₀l : l₀ ≠ l := fun h ↦ hl (h ▸ hl₀abs)
      let A : Finset P := Finset.univ.filter (IsAbsolutePoint π)
      have hA_card : A.card = q + 1 := by
        have h := hcard
        rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
      have hp₀A : p₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀abs⟩
      have hAerase : (A.erase p₀).card = q := by
        rw [Finset.card_erase_of_mem hp₀A, hA_card]; omega
      let S : Finset L := Finset.univ.filter (p₀ ∈ ·)
      have hS_card : S.card = q + 1 := by
        have h := ProjectivePlane.lineCount_eq L p₀
        rwa [lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
      let F : L → Finset P := fun m ↦
        (Finset.univ.filter fun a : P ↦ a ∈ m ∧ IsAbsolutePoint π a).erase p₀
      have hF_card : ∀ m : L, p₀ ∈ m →
          (F m).card + 1 = Nat.card {a : P // a ∈ m ∧ IsAbsolutePoint π a} := by
        intro m hpm
        have hmem : p₀ ∈ Finset.univ.filter fun a : P ↦ a ∈ m ∧ IsAbsolutePoint π a :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hpm, hp₀abs⟩
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact Finset.card_erase_add_one hmem
      have hdisj : (S : Set L).PairwiseDisjoint F := by
        intro m₁ hm₁ m₂ hm₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro a ha₁ ha₂
        have hp₀m₁ : p₀ ∈ m₁ := (Finset.mem_filter.mp hm₁).2
        have hp₀m₂ : p₀ ∈ m₂ := (Finset.mem_filter.mp hm₂).2
        have ha₁' := Finset.mem_erase.mp ha₁
        have ha₂' := Finset.mem_erase.mp ha₂
        exact hne (PartialLinear.eq_of_ne_point ha₁'.1
          (Finset.mem_filter.mp ha₁'.2).2.1 hp₀m₁
          (Finset.mem_filter.mp ha₂'.2).2.1 hp₀m₂)
      have hbiUnion : S.biUnion F = A.erase p₀ := by
        ext a
        simp only [S, F, A, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase,
          Finset.mem_univ, true_and]
        refine ⟨fun ⟨m, _, hne, _, ha⟩ ↦ ⟨hne, ha⟩, fun ⟨hne, ha⟩ ↦ ?_⟩
        exact ⟨HasLines.mkLine hne, (HasLines.mkLine_ax hne).2, hne,
          (HasLines.mkLine_ax hne).1, ha⟩
      have hsum_eq : ∑ m ∈ S, (F m).card = q := by
        rw [← Finset.card_biUnion hdisj, hbiUnion, hAerase]
      have hlS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hp₀l⟩
      have hl₀S : l₀ ∈ S.erase l :=
        Finset.mem_erase.mpr ⟨hne_l₀l, Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hp₀l₀⟩⟩
      let R : Finset L := (S.erase l).erase l₀
      have hR_card : R.card = q - 1 := by
        rw [Finset.card_erase_of_mem hl₀S, Finset.card_erase_of_mem hlS, hS_card]; omega
      have hsum_split : ∑ m ∈ S, (F m).card =
          (F l).card + ((F l₀).card + ∑ m ∈ R, (F m).card) := by
        rw [← Finset.add_sum_erase S (fun m ↦ (F m).card) hlS,
          ← Finset.add_sum_erase (S.erase l) (fun m ↦ (F m).card) hl₀S]
      have hR_ge : ∀ m ∈ R, 1 ≤ (F m).card := by
        intro m hm
        have hm₁ := Finset.mem_erase.mp hm
        have hm₂ := Finset.mem_erase.mp hm₁.2
        have hp₀m : p₀ ∈ m := (Finset.mem_filter.mp hm₂.2).2
        have hm_not_abs : ¬ IsAbsoluteLine π m := fun hm_abs ↦
          hm₁.1 ((hπ.existsUnique_absoluteLine_mem hp₀abs).unique ⟨hp₀m, hm_abs⟩ ⟨hp₀l₀, hl₀abs⟩)
        have hne1 : Nat.card {a : P // a ∈ m ∧ IsAbsolutePoint π a} ≠ 1 :=
          mt (hπ.isAbsoluteLine_iff_card_absolutePoints_eq_one hodd).mpr hm_not_abs
        have hcm := hF_card m hp₀m
        omega
      have hsum_R_ge : q - 1 ≤ ∑ m ∈ R, (F m).card := by
        calc q - 1 = ∑ _m ∈ R, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hR_card]
          _ ≤ ∑ m ∈ R, (F m).card := Finset.sum_le_sum hR_ge
      have hcl := hF_card l hp₀l
      omega
    · push Not at hex
      let _ : IsEmpty {p : P // p ∈ l ∧ IsAbsolutePoint π p} :=
        ⟨fun ⟨p, hpl, hpabs⟩ ↦ hex p hpl hpabs⟩
      rw [Nat.card_of_isEmpty]
      omega

/-- **Non-collinearity of three absolute points in odd order.** If a polarity `π` of a finite
projective plane of odd order `q` has `q + 1` absolute points, then no three pairwise distinct
absolute points lie on a common line. -/
theorem IsPolarity.not_three_collinear_absolutePoints
    {π : Iso P L (Dual L) (Dual P)} (hπ : IsPolarity π)
    (hodd : Odd (ProjectivePlane.order P L))
    (hcard : Nat.card {p : P // IsAbsolutePoint π p} = ProjectivePlane.order P L + 1)
    {p₁ p₂ p₃ : P} {l : L}
    (hp₁ : IsAbsolutePoint π p₁) (hp₂ : IsAbsolutePoint π p₂) (hp₃ : IsAbsolutePoint π p₃)
    (hp₁l : p₁ ∈ l) (hp₂l : p₂ ∈ l) (hp₃l : p₃ ∈ l)
    (hne₁₂ : p₁ ≠ p₂) (hne₁₃ : p₁ ≠ p₃) (hne₂₃ : p₂ ≠ p₃) : False := by
  cases nonempty_fintype P
  classical
  let q₁ : {p : P // p ∈ l ∧ IsAbsolutePoint π p} := ⟨p₁, hp₁l, hp₁⟩
  let q₂ : {p : P // p ∈ l ∧ IsAbsolutePoint π p} := ⟨p₂, hp₂l, hp₂⟩
  let q₃ : {p : P // p ∈ l ∧ IsAbsolutePoint π p} := ⟨p₃, hp₃l, hp₃⟩
  have hq₁₂ : q₁ ≠ q₂ := fun h ↦ hne₁₂ (congrArg Subtype.val h)
  have hq₁₃ : q₁ ≠ q₃ := fun h ↦ hne₁₃ (congrArg Subtype.val h)
  have hq₂₃ : q₂ ≠ q₃ := fun h ↦ hne₂₃ (congrArg Subtype.val h)
  have h3 : ({q₁, q₂, q₃} : Finset {p : P // p ∈ l ∧ IsAbsolutePoint π p}).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact hq₂₃
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hq₁₂, hq₁₃⟩
  have hle : 3 ≤ Nat.card {p : P // p ∈ l ∧ IsAbsolutePoint π p} := by
    rw [Nat.card_eq_fintype_card, ← h3]
    exact Finset.card_le_univ _
  have hle2 := hπ.card_absolutePoints_on_line_le_two hodd hcard l
  omega

end BaerOddOrder

/-- Decomposes the absolute point set along the pencil of lines through any non-absolute point `x`:
every absolute point `a` satisfies `a ≠ x` and therefore lies on a unique line through `x`. -/
private lemma card_absolutePoints_eq_sum_linesThrough_of_not_isAbsolutePoint
    {P L : Type*} [Membership P L] [Finite P] [ProjectivePlane P L]
    (π : Iso P L (Dual L) (Dual P)) {x : P} (hx : ¬ IsAbsolutePoint π x)
    (S : Finset L) (hS : ∀ m : L, m ∈ S ↔ x ∈ m) :
    Nat.card {a : P // IsAbsolutePoint π a} =
      ∑ m ∈ S, Nat.card {a : P // a ∈ m ∧ IsAbsolutePoint π a} := by
  cases nonempty_fintype P
  classical
  let A : Finset P := Finset.univ.filter (IsAbsolutePoint π)
  let G : L → Finset P := fun m ↦ Finset.univ.filter fun a : P ↦ a ∈ m ∧ IsAbsolutePoint π a
  have hdisj : (S : Set L).PairwiseDisjoint G := by
    intro m₁ hm₁ m₂ hm₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha₁ ha₂
    have hxm₁ : x ∈ m₁ := (hS m₁).mp hm₁
    have hxm₂ : x ∈ m₂ := (hS m₂).mp hm₂
    have ha₁' := (Finset.mem_filter.mp ha₁).2
    have ha₂' := (Finset.mem_filter.mp ha₂).2
    have hax : a ≠ x := fun h ↦ hx (h ▸ ha₁'.2)
    exact hne (PartialLinear.eq_of_ne_point hax ha₁'.1 hxm₁ ha₂'.1 hxm₂)
  have hbiUnion : S.biUnion G = A := by
    ext a
    simp only [G, A, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, hS]
    refine ⟨fun ⟨_, _, _, ha⟩ ↦ ha, fun ha ↦ ?_⟩
    have hax : a ≠ x := fun h ↦ hx (h ▸ ha)
    exact ⟨HasLines.mkLine hax, (HasLines.mkLine_ax hax).2, (HasLines.mkLine_ax hax).1, ha⟩
  have hsum : A.card = ∑ m ∈ S, (G m).card := by
    rw [← hbiUnion, Finset.card_biUnion hdisj]
  have hA : Nat.card {a : P // IsAbsolutePoint π a} = A.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hG : ∀ m : L, (G m).card = Nat.card {a : P // a ∈ m ∧ IsAbsolutePoint π a} := by
    intro m
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hA, hsum]
  exact Finset.sum_congr rfl fun m _ ↦ hG m

section BaerEvenOrder

variable {P L : Type*} [Membership P L] [Finite P] [Finite L] [ProjectivePlane P L]

/-- **Baer's even-order line parity.** In a finite projective plane of even order equipped with a
polarity `π`, every line `l` contains an odd number of absolute points. -/
theorem IsPolarity.odd_card_absolutePoints_on_line
    {π : Iso P L (Dual L) (Dual P)} (hπ : IsPolarity π)
    (heven : Even (ProjectivePlane.order P L)) (l : L) :
    Odd (Nat.card {p : P // p ∈ l ∧ IsAbsolutePoint π p}) := by
  by_cases hl : IsAbsoluteLine π l
  · rw [hπ.card_absolutePoints_on_line_eq_one hl]
    exact odd_one
  · have hpart := card_absolutePoints_add_card_nonAbsolutePoints_on_line π l
    rw [ProjectivePlane.pointCount_eq P l] at hpart
    obtain ⟨k, hk⟩ := heven
    obtain ⟨m, hm⟩ := hπ.even_card_nonAbsolutePoints_on_line hl
    exact ⟨k - m, by omega⟩

/-- In a finite projective plane of even order equipped with a polarity `π`, every line `l`
contains at least one absolute point. -/
theorem IsPolarity.exists_absolutePoint_mem
    {π : Iso P L (Dual L) (Dual P)} (hπ : IsPolarity π)
    (heven : Even (ProjectivePlane.order P L)) (l : L) :
    ∃ p : P, p ∈ l ∧ IsAbsolutePoint π p := by
  obtain ⟨k, hk⟩ := hπ.odd_card_absolutePoints_on_line heven l
  have hpos : 0 < Nat.card {p : P // p ∈ l ∧ IsAbsolutePoint π p} := by omega
  obtain ⟨⟨p, hpl, hpabs⟩⟩ := Nat.card_pos_iff.mp hpos
  exact ⟨p, hpl, hpabs⟩

/-- **Baer's even-order lower bound.** Every polarity `π` of a finite projective plane `(P, L)` of
even order `q = ProjectivePlane.order P L` has at least `q + 1` absolute points. -/
theorem IsPolarity.order_add_one_le_card_absolutePoints
    {π : Iso P L (Dual L) (Dual P)} (hπ : IsPolarity π)
    (heven : Even (ProjectivePlane.order P L)) :
    ProjectivePlane.order P L + 1 ≤ Nat.card {p : P // IsAbsolutePoint π p} := by
  cases nonempty_fintype P
  cases nonempty_fintype L
  classical
  by_cases hall : ∀ x : P, IsAbsolutePoint π x
  · have heq : Nat.card {p : P // IsAbsolutePoint π p} = Fintype.card P := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv hall)
    rw [heq, ProjectivePlane.card_points P L]
    omega
  · push Not at hall
    obtain ⟨x, hx⟩ := hall
    let S : Finset L := Finset.univ.filter (fun m : L ↦ x ∈ m)
    have hS_mem : ∀ m : L, m ∈ S ↔ x ∈ m := fun m ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [card_absolutePoints_eq_sum_linesThrough_of_not_isAbsolutePoint π hx S hS_mem]
    have hge : ∀ m ∈ S, 1 ≤ Nat.card {a : P // a ∈ m ∧ IsAbsolutePoint π a} := by
      intro m _
      obtain ⟨p, hpm, hpabs⟩ := hπ.exists_absolutePoint_mem heven m
      exact Nat.card_pos_iff.mpr ⟨⟨p, hpm, hpabs⟩, inferInstance⟩
    have hS_card : S.card = ProjectivePlane.order P L + 1 := by
      have h := ProjectivePlane.lineCount_eq L x
      rwa [lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    calc ProjectivePlane.order P L + 1
        = ∑ _m ∈ S, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hS_card]
      _ ≤ ∑ m ∈ S, Nat.card {a : P // a ∈ m ∧ IsAbsolutePoint π a} := Finset.sum_le_sum hge

/-- **Baer's even-order two-point saturation lemma.** If a polarity `π` of a finite projective
plane of even order `q` has exactly `q + 1` absolute points, and if a line `l` contains two
distinct absolute points `p₁ ≠ p₂`, then the point range of `l` is precisely the set of absolute
points of `π`. -/
theorem IsPolarity.mem_iff_isAbsolutePoint_of_two_mem
    {π : Iso P L (Dual L) (Dual P)} (hπ : IsPolarity π)
    (heven : Even (ProjectivePlane.order P L))
    (hcard : Nat.card {p : P // IsAbsolutePoint π p} = ProjectivePlane.order P L + 1)
    {l : L} {p₁ p₂ : P} (hne : p₁ ≠ p₂) (hp₁l : p₁ ∈ l) (hp₂l : p₂ ∈ l)
    (hp₁ : IsAbsolutePoint π p₁) (hp₂ : IsAbsolutePoint π p₂) (p : P) :
    p ∈ l ↔ IsAbsolutePoint π p := by
  cases nonempty_fintype P
  cases nonempty_fintype L
  classical
  have hsub : ∀ x : P, x ∈ l → IsAbsolutePoint π x := by
    intro x hxl
    by_contra hx
    let S : Finset L := Finset.univ.filter (fun m : L ↦ x ∈ m)
    have hS_mem : ∀ m : L, m ∈ S ↔ x ∈ m := fun m ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum := card_absolutePoints_eq_sum_linesThrough_of_not_isAbsolutePoint π hx S hS_mem
    rw [hcard] at hsum
    have hlS : l ∈ S := (hS_mem l).mpr hxl
    have hS_card : S.card = ProjectivePlane.order P L + 1 := by
      have h := ProjectivePlane.lineCount_eq L x
      rwa [lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    have hl_ge2 : 2 ≤ Nat.card {a : P // a ∈ l ∧ IsAbsolutePoint π a} := by
      let q₁ : {a : P // a ∈ l ∧ IsAbsolutePoint π a} := ⟨p₁, hp₁l, hp₁⟩
      let q₂ : {a : P // a ∈ l ∧ IsAbsolutePoint π a} := ⟨p₂, hp₂l, hp₂⟩
      have hq₁₂ : q₁ ≠ q₂ := fun h ↦ hne (congrArg Subtype.val h)
      have hpair : ({q₁, q₂} : Finset {a : P // a ∈ l ∧ IsAbsolutePoint π a}).card = 2 :=
        Finset.card_pair hq₁₂
      rw [Nat.card_eq_fintype_card, ← hpair]
      exact Finset.card_le_univ _
    have hrest_ge1 : ∀ m ∈ S.erase l,
        1 ≤ Nat.card {a : P // a ∈ m ∧ IsAbsolutePoint π a} := by
      intro m _
      obtain ⟨a, ham, haabs⟩ := hπ.exists_absolutePoint_mem heven m
      exact Nat.card_pos_iff.mpr ⟨⟨a, ham, haabs⟩, inferInstance⟩
    have hrest_sum : ProjectivePlane.order P L ≤
        ∑ m ∈ S.erase l, Nat.card {a : P // a ∈ m ∧ IsAbsolutePoint π a} := by
      have herase_card : (S.erase l).card = ProjectivePlane.order P L := by
        rw [Finset.card_erase_of_mem hlS, hS_card]; omega
      calc ProjectivePlane.order P L = ∑ _m ∈ S.erase l, 1 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, herase_card]
        _ ≤ ∑ m ∈ S.erase l, Nat.card {a : P // a ∈ m ∧ IsAbsolutePoint π a} :=
            Finset.sum_le_sum hrest_ge1
    have hsplit := Finset.add_sum_erase S
      (fun m ↦ Nat.card {a : P // a ∈ m ∧ IsAbsolutePoint π a}) hlS
    omega
  let Fl : Finset P := Finset.univ.filter (· ∈ l)
  let FA : Finset P := Finset.univ.filter (IsAbsolutePoint π)
  have hFl_sub : Fl ⊆ FA := fun x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hsub x (Finset.mem_filter.mp hx).2⟩
  have hFl_card : Fl.card = ProjectivePlane.order P L + 1 := by
    have h := ProjectivePlane.pointCount_eq P l
    rwa [pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have hFA_card : FA.card = ProjectivePlane.order P L + 1 := by
    have h := hcard
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have hFl_eq_FA : Fl = FA :=
    Finset.eq_of_subset_of_card_le hFl_sub (by rw [hFl_card, hFA_card])
  have hmem_iff := Finset.ext_iff.mp hFl_eq_FA p
  simpa only [Fl, FA, Finset.mem_filter, Finset.mem_univ, true_and] using hmem_iff

/-- **Baer's even-order collinearity theorem (`∃!` form).** If a polarity `π` of a finite
projective plane of even order `q` has exactly `q + 1` absolute points, then there exists a unique
line `l` whose point range equals the set of absolute points of `π`. -/
theorem IsPolarity.existsUnique_line_isAbsolutePoint_iff_mem
    {π : Iso P L (Dual L) (Dual P)} (hπ : IsPolarity π)
    (heven : Even (ProjectivePlane.order P L))
    (hcard : Nat.card {p : P // IsAbsolutePoint π p} = ProjectivePlane.order P L + 1) :
    ∃! l : L, ∀ p : P, IsAbsolutePoint π p ↔ p ∈ l := by
  cases nonempty_fintype P
  classical
  have hgt : 1 < Fintype.card {p : P // IsAbsolutePoint π p} := by
    have h1 := ProjectivePlane.one_lt_order P L
    rw [← Nat.card_eq_fintype_card]
    omega
  obtain ⟨a₁, a₂, hne_sub⟩ := Fintype.one_lt_card_iff.mp hgt
  have hne : a₁.val ≠ a₂.val := fun h ↦ hne_sub (Subtype.ext h)
  let l : L := HasLines.mkLine hne
  have ha₁l : a₁.val ∈ l := (HasLines.mkLine_ax hne).1
  have ha₂l : a₂.val ∈ l := (HasLines.mkLine_ax hne).2
  have hl : ∀ p : P, IsAbsolutePoint π p ↔ p ∈ l := fun p ↦
    (hπ.mem_iff_isAbsolutePoint_of_two_mem heven hcard hne ha₁l ha₂l a₁.property a₂.property p).symm
  refine ⟨l, hl, fun l' hl' ↦ ?_⟩
  exact PartialLinear.eq_of_ne_point hne ((hl' a₁.val).mp a₁.property)
      ((hl' a₂.val).mp a₂.property) ha₁l ha₂l

/-- **Baer's even-order collinearity theorem (existence form).** If a polarity `π` of a finite
projective plane of even order `q` has `q + 1` absolute points, then all absolute points lie on a
common line. -/
theorem IsPolarity.exists_line_forall_isAbsolutePoint_imp_mem
    {π : Iso P L (Dual L) (Dual P)} (hπ : IsPolarity π)
    (heven : Even (ProjectivePlane.order P L))
    (hcard : Nat.card {p : P // IsAbsolutePoint π p} = ProjectivePlane.order P L + 1) :
    ∃ l : L, ∀ p : P, IsAbsolutePoint π p → p ∈ l := by
  obtain ⟨l, hl, -⟩ := hπ.existsUnique_line_isAbsolutePoint_iff_mem heven hcard
  exact ⟨l, fun p hp ↦ (hl p).mp hp⟩

end BaerEvenOrder

section Witnesses

/-- Under the canonical polarity `fanoPolarity` (`p ↦ ⟨-p⟩`) on the cyclic Fano plane
`(ZMod 7, FanoCyclicLine)`, a point `p : ZMod 7` is absolute if and only if `p` lies on the cyclic
line `⟨4⟩` (with point set `{0, 4, 5}`). -/
theorem isAbsolutePoint_fanoPolarity_iff (p : ZMod 7) :
    IsAbsolutePoint fanoPolarity p ↔ p ∈ (⟨4⟩ : FanoCyclicLine) := by
  simp only [isAbsolutePoint_iff, fanoPolarity_pointEquiv_apply, fanoDiffSet_def]
  revert p
  decide

/-- `fanoPolarity` on `(ZMod 7, FanoCyclicLine)` has `3 = 2 + 1` absolute points. -/
theorem card_absolutePoints_fanoPolarity :
    Nat.card {p : ZMod 7 // IsAbsolutePoint fanoPolarity p} = 3 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight isAbsolutePoint_fanoPolarity_iff)]
  exact CyclicLine.pointCount_eq fanoDiffSet ⟨4⟩

/-- **Even-order benchmark witness (`PG(2, 2)`).** On `(ZMod 7, FanoCyclicLine)`, the projective
order is `2` (even), `fanoPolarity` has `3` absolute points, and `⟨4⟩` is the unique line whose
point range equals the set of absolute points. -/
theorem fanoPolarity_baer_even_witness :
    Even (ProjectivePlane.order (ZMod 7) FanoCyclicLine) ∧
      Nat.card {p : ZMod 7 // IsAbsolutePoint fanoPolarity p} =
        ProjectivePlane.order (ZMod 7) FanoCyclicLine + 1 ∧
      ∀ p : ZMod 7, IsAbsolutePoint fanoPolarity p ↔ p ∈ (⟨4⟩ : FanoCyclicLine) := by
  refine ⟨by rw [order_fanoCyclic]; exact even_two, ?_, isAbsolutePoint_fanoPolarity_iff⟩
  rw [card_absolutePoints_fanoPolarity, order_fanoCyclic]

/-- Planar cyclic difference set `{0, 1, 3, 9}` in `ZMod 13` realizing `PG(2, 3)`. -/
def baerThirteenDiffSet : Finset (ZMod 13) := {0, 1, 3, 9}

/-- Definitional unfolding of `Configuration.baerThirteenDiffSet`. -/
lemma baerThirteenDiffSet_def : baerThirteenDiffSet = ({0, 1, 3, 9} : Finset (ZMod 13)) := rfl

/-- Line carrier of the cyclic projective plane `(ZMod 13, BaerThirteenLine)` of odd order `3`. -/
abbrev BaerThirteenLine : Type := CyclicLine 13 baerThirteenDiffSet

/-- Dual membership instance for `BaerThirteenLine`. -/
instance instMembershipDualBaerThirteenLine :
    Membership (Dual BaerThirteenLine) (Dual (ZMod 13)) :=
  Configuration.instMembershipDual (ZMod 13) BaerThirteenLine

/-- `(ZMod 13, BaerThirteenLine)` is partial linear. -/
instance instPartialLinearBaerThirteen : PartialLinear (ZMod 13) BaerThirteenLine := by
  refine CyclicLine.partialLinear_of_sub_inj ?_
  rw [baerThirteenDiffSet_def]
  decide

/-- `(ZMod 13, BaerThirteenLine)` is `4`-symmetric. -/
instance instIsSymmetricConfigBaerThirteen : IsSymmetricConfig (ZMod 13) BaerThirteenLine 4 where
  lineCount_eq p := (CyclicLine.lineCount_eq baerThirteenDiffSet p).trans (by decide)
  pointCount_eq l := (CyclicLine.pointCount_eq baerThirteenDiffSet l).trans (by decide)

/-- Sharp equality in the tactical point lower bound on `(ZMod 13, BaerThirteenLine)`
(`13 = 4 * (4 - 1) + 1`), yielding pairwise collinearity of distinct points. -/
theorem card_baerThirteen_eq_bound :
    Nat.card (ZMod 13) = 4 * (4 - 1) + 1 ∧
      ∀ p₁ p₂ : ZMod 13, p₁ ≠ p₂ → ∃ l : BaerThirteenLine, p₁ ∈ l ∧ p₂ ∈ l := by
  have hcard : Nat.card (ZMod 13) = 4 * (4 - 1) + 1 := by simp
  exact ⟨hcard, (IsTactical.card_points_eq_iff (P := ZMod 13) (L := BaerThirteenLine)
    (r := 4) (k := 4)).mp hcard⟩

/-- `ProjectivePlane` structure on the cyclic difference configuration
`(ZMod 13, BaerThirteenLine)` (`PG(2, 3)`). -/
noncomputable instance instProjectivePlaneBaerThirteen :
    ProjectivePlane (ZMod 13) BaerThirteenLine := by
  have hex_pt : ∀ l : BaerThirteenLine, ∃ p : ZMod 13, p ∉ l := fun l ↦
    ⟨l.shift + 2, by rw [CyclicLine.mem_iff, add_sub_cancel_left, baerThirteenDiffSet_def]; decide⟩
  have hex_ln : ∀ p : ZMod 13, ∃ l : BaerThirteenLine, p ∉ l := fun p ↦
    ⟨⟨p - 2⟩, by rw [CyclicLine.mem_iff, sub_sub_cancel, baerThirteenDiffSet_def]; decide⟩
  let hlines : HasLines (ZMod 13) BaerThirteenLine :=
    { exists_point := hex_pt, exists_line := hex_ln, eq_or_eq := PartialLinear.eq_or_eq
      mkLine := fun {p₁ p₂} hne ↦ Classical.choose (card_baerThirteen_eq_bound.2 p₁ p₂ hne)
      mkLine_ax := fun {p₁ p₂} hne ↦
        Classical.choose_spec (card_baerThirteen_eq_bound.2 p₁ p₂ hne) }
  let _ : HasLines (ZMod 13) BaerThirteenLine := hlines
  have hcard : Fintype.card (ZMod 13) = Fintype.card BaerThirteenLine := by simp
  let hpts : HasPoints (ZMod 13) BaerThirteenLine := HasLines.hasPoints hcard
  refine { hpts, hlines with exists_config := ⟨2, 0, 1, ⟨2⟩, ⟨0⟩, ⟨10⟩, ?_⟩ }
  simp only [baerThirteenDiffSet_def]
  decide

/-- The cyclic projective plane `(ZMod 13, BaerThirteenLine)` has projective order `3`. -/
@[simp, grind =] theorem order_baerThirteen :
    ProjectivePlane.order (ZMod 13) BaerThirteenLine = 3 := by
  have h := ProjectivePlane.lineCount_eq BaerThirteenLine (0 : ZMod 13)
  have h4 : lineCount BaerThirteenLine (0 : ZMod 13) = 4 :=
    IsPointRegular.lineCount_eq (L := BaerThirteenLine) (r := 4) 0
  omega

/-- Canonical negation correlation `p ↦ ⟨-p⟩`, `l ↦ -l.shift` on `(ZMod 13, BaerThirteenLine)`. -/
def baerThirteenPolarity :
    Iso (ZMod 13) BaerThirteenLine (Dual BaerThirteenLine) (Dual (ZMod 13)) where
  pointEquiv := ⟨fun p ↦ Dual.toDual ⟨-p⟩, fun l ↦ -(Dual.ofDual l).shift, neg_neg,
    fun _ ↦ Dual.ofDual.injective (CyclicLine.ext (neg_neg _))⟩
  lineEquiv := ⟨fun l ↦ Dual.toDual (-l.shift), fun p ↦ ⟨-(Dual.ofDual p)⟩,
    fun _ ↦ CyclicLine.ext (neg_neg _), fun p ↦ Dual.ofDual.injective (neg_neg (Dual.ofDual p))⟩
  mem_iff' {p l} := by
    change Dual.toDual (⟨-p⟩ : BaerThirteenLine) ∈ Dual.toDual (-l.shift) ↔ p ∈ l
    rw [Dual.mem_toDual, CyclicLine.mem_iff, CyclicLine.mem_iff, neg_sub_neg]

/-- Definitional unfolding of `Configuration.baerThirteenPolarity.pointEquiv`. -/
lemma baerThirteenPolarity_pointEquiv_def :
    baerThirteenPolarity.pointEquiv = ⟨fun p ↦ Dual.toDual ⟨-p⟩, fun l ↦ -(Dual.ofDual l).shift,
      neg_neg, fun _ ↦ Dual.ofDual.injective (CyclicLine.ext (neg_neg _))⟩ := rfl

/-- Definitional unfolding of `Configuration.baerThirteenPolarity.lineEquiv`. -/
lemma baerThirteenPolarity_lineEquiv_def :
    baerThirteenPolarity.lineEquiv = ⟨fun l ↦ Dual.toDual (-l.shift), fun p ↦ ⟨-(Dual.ofDual p)⟩,
      fun _ ↦ CyclicLine.ext (neg_neg _),
      fun p ↦ Dual.ofDual.injective (neg_neg (Dual.ofDual p))⟩ := rfl

/-- Evaluation of `Configuration.baerThirteenPolarity.pointEquiv` on `p : ZMod 13`. -/
@[simp, grind =] lemma baerThirteenPolarity_pointEquiv_apply (p : ZMod 13) :
    Dual.ofDual (baerThirteenPolarity.pointEquiv p) = ⟨-p⟩ := rfl

/-- Evaluation of `Configuration.baerThirteenPolarity.lineEquiv` on `l : BaerThirteenLine`. -/
@[simp, grind =] lemma baerThirteenPolarity_lineEquiv_apply (l : BaerThirteenLine) :
    Dual.ofDual (baerThirteenPolarity.lineEquiv l) = -l.shift := rfl

/-- `baerThirteenPolarity` is a polarity on `(ZMod 13, BaerThirteenLine)`. -/
theorem isPolarity_baerThirteenPolarity : IsPolarity baerThirteenPolarity :=
  fun p ↦ Dual.toDual.injective (neg_neg p)

/-- The absolute points of `baerThirteenPolarity` in `ZMod 13` are `{0, 7, 8, 11}`. -/
theorem isAbsolutePoint_baerThirteenPolarity_iff (p : ZMod 13) :
    IsAbsolutePoint baerThirteenPolarity p ↔ p ∈ ({0, 7, 8, 11} : Finset (ZMod 13)) := by
  simp only [isAbsolutePoint_iff, baerThirteenPolarity_pointEquiv_apply, baerThirteenDiffSet_def]
  revert p
  decide

/-- `baerThirteenPolarity` on `(ZMod 13, BaerThirteenLine)` has `4 = 3 + 1` absolute points. -/
theorem card_absolutePoints_baerThirteenPolarity :
    Nat.card {p : ZMod 13 // IsAbsolutePoint baerThirteenPolarity p} = 4 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight isAbsolutePoint_baerThirteenPolarity_iff),
    Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

/-- **Hypothesis-sharpness witness (`PG(2, 3)`, `order = 3` odd).** Although
`(ZMod 13, BaerThirteenLine)` is a `[Nontrivial]` finite projective plane of order `3` whose
polarity `baerThirteenPolarity` has `3 + 1 = 4` absolute points `{0, 7, 8, 11}`, no line contains
all absolute points (showing `Even (ProjectivePlane.order P L)` is essential in
`IsPolarity.existsUnique_line_isAbsolutePoint_iff_mem` and
`IsPolarity.exists_line_forall_isAbsolutePoint_imp_mem`). -/
theorem not_exists_line_forall_isAbsolutePoint_baerThirteenPolarity :
    ¬ ∃ l : BaerThirteenLine, ∀ p : ZMod 13, IsAbsolutePoint baerThirteenPolarity p → p ∈ l := by
  rintro ⟨l, hl⟩
  have hodd : Odd (ProjectivePlane.order (ZMod 13) BaerThirteenLine) := by
    rw [order_baerThirteen]; exact ⟨1, rfl⟩
  have hcard : Nat.card {p : ZMod 13 // IsAbsolutePoint baerThirteenPolarity p} =
      ProjectivePlane.order (ZMod 13) BaerThirteenLine + 1 := by
    rw [card_absolutePoints_baerThirteenPolarity, order_baerThirteen]
  have h0 : IsAbsolutePoint baerThirteenPolarity 0 :=
    (isAbsolutePoint_baerThirteenPolarity_iff 0).mpr (by decide)
  have h7 : IsAbsolutePoint baerThirteenPolarity 7 :=
    (isAbsolutePoint_baerThirteenPolarity_iff 7).mpr (by decide)
  have h8 : IsAbsolutePoint baerThirteenPolarity 8 :=
    (isAbsolutePoint_baerThirteenPolarity_iff 8).mpr (by decide)
  exact isPolarity_baerThirteenPolarity.not_three_collinear_absolutePoints hodd hcard
    h0 h7 h8 (hl 0 h0) (hl 7 h7) (hl 8 h8) (by decide) (by decide) (by decide)

end Witnesses

end Configuration
