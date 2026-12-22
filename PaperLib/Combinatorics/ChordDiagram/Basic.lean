/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Signed Chord Diagrams, RGS Codes, Dihedral Action, and Canonical Forms

Combinatorial theory of signed chord diagrams on `2 * k` boundary points, Restricted Growth
String (RGS) chord codes, dihedral and cyclic symmetries, lexicographic canonical forms, and
orbit-stabilizer enumeration.

## Main declarations

- `TauCeti.SignedChordDiagram`, `TauCeti.SignedChordDiagram.IsOrientable`,
  `TauCeti.SignedChordDiagram.orientableOfMatching`, `TauCeti.card_signedChordDiagram`,
  `TauCeti.card_orientable_signedChordDiagram`: signed chord diagrams, orientability, and counts.
- `TauCeti.IsChordCode`, `TauCeti.IsRGSCode`, `TauCeti.firstOcc`, `TauCeti.isRGSCode_zero_eq_zero`,
  `TauCeti.isRGSCode_iff_prefix_card`, `TauCeti.rgsCodeEquivPerfectMatching`,
  `TauCeti.card_rgsCode`, `TauCeti.rgsRelabel`, `TauCeti.rgsNormalize`,
  `TauCeti.signedChordDiagramEquivRGS`: chord codes, RGS codes, normalization, and bijections.
- `TauCeti.dihedralPerm`, `TauCeti.SignedChordDiagram.Isomorphic`,
  `TauCeti.SignedChordDiagram.Equivalent`, `TauCeti.SignedChordDiagram.canonicalForm`,
  `TauCeti.SignedChordDiagram.card_orbit_mul_card_stabilizer`,
  `TauCeti.SignedChordDiagram.card_orbit_eq_div`,
  `TauCeti.SignedChordDiagram.card_invariant_eq_sum_orbit_card`: dihedral/cyclic actions,
  RGS characterizations, canonical forms, and orbit-stabilizer counting.

## References

* Alexandr Prishlyak, *Enumeration of one-cycle signed chord diagrams and their duals for
  optimal Morse flows on closed surfaces*, arXiv:2610.19194 (2026) (source licensed under CC BY
  4.0).
-/

public section

open scoped Nat

namespace TauCeti

/-! ### Signed chord diagrams -/

/-- A **signed chord diagram** with `k` chords on `2 * k` boundary points: a perfect matching
pairing endpoints of each chord with a chord-constant sign (`true` = `+1`, `false` = `-1`). -/
@[ext]
structure SignedChordDiagram (k : ℕ) where
  /-- The underlying perfect matching pairing the two endpoints of each chord. -/
  matching : PerfectMatching (Fin (2 * k))
  /-- The sign of the chord incident to each endpoint (`true` = `+1`, `false` = `-1`). -/
  sign : Fin (2 * k) → Bool
  /-- Both endpoints of a chord carry the same sign. -/
  sign_matching : ∀ p, sign (matching.val p) = sign p
  deriving DecidableEq

namespace SignedChordDiagram
variable {k : ℕ}

@[simp, grind =] theorem sign_matching_apply (D : SignedChordDiagram k) (p : Fin (2 * k)) :
    D.sign (D.matching.val p) = D.sign p := D.sign_matching p

/-- Finite type instance on `SignedChordDiagram k`. -/
instance instFintype (k : ℕ) : Fintype (SignedChordDiagram k) :=
  Fintype.ofEquiv
    {p : PerfectMatching (Fin (2 * k)) × (Fin (2 * k) → Bool) // ∀ x, p.2 (p.1.val x) = p.2 x}
    { toFun p := ⟨p.val.1, p.val.2, p.property⟩, invFun D := ⟨(D.matching, D.sign), D.sign_matching⟩
      left_inv _ := rfl, right_inv _ := rfl }

/-- A signed chord diagram is **orientable** when every chord is untwisted (`sign p = true`). -/
def IsOrientable (D : SignedChordDiagram k) : Prop := ∀ p, D.sign p = true

@[simp, grind =] theorem isOrientable_iff (D : SignedChordDiagram k) :
    D.IsOrientable ↔ ∀ p, D.sign p = true := Iff.rfl

/-- Decidability of orientability for signed chord diagrams. -/
instance instDecidableIsOrientable (D : SignedChordDiagram k) : Decidable D.IsOrientable :=
  inferInstanceAs (Decidable (∀ p, D.sign p = true))

/-- Lift a perfect matching of `Fin (2 * k)` to the all-untwisted orientable chord diagram. -/
def orientableOfMatching (m : PerfectMatching (Fin (2 * k))) : SignedChordDiagram k where
  matching := m; sign _ := true; sign_matching _ := rfl

theorem orientableOfMatching_def (m : PerfectMatching (Fin (2 * k))) :
    orientableOfMatching m = ⟨m, fun _ ↦ true, fun _ ↦ rfl⟩ := by rfl

@[simp, grind =] theorem orientableOfMatching_matching (m : PerfectMatching (Fin (2 * k))) :
    (orientableOfMatching m).matching = m := by rfl

@[simp, grind =] theorem orientableOfMatching_sign (m : PerfectMatching (Fin (2 * k)))
    (p : Fin (2 * k)) : (orientableOfMatching m).sign p = true := by rfl

theorem isOrientable_orientableOfMatching (m : PerfectMatching (Fin (2 * k))) :
    (orientableOfMatching m).IsOrientable := fun _ ↦ rfl

/-- Canonical bijection between orientable signed chord diagrams and perfect matchings. -/
def orientableEquivPerfectMatching (k : ℕ) :
    {D : SignedChordDiagram k // D.IsOrientable} ≃ PerfectMatching (Fin (2 * k)) where
  toFun D := D.val.matching
  invFun m := ⟨orientableOfMatching m, isOrientable_orientableOfMatching m⟩
  left_inv D := Subtype.ext <| SignedChordDiagram.ext rfl (funext fun p ↦ (D.property p).symm)
  right_inv _ := rfl

@[simp, grind =] theorem orientableEquivPerfectMatching_apply
    (D : {D : SignedChordDiagram k // D.IsOrientable}) :
    orientableEquivPerfectMatching k D = D.val.matching := by rfl

@[simp, grind =] theorem orientableEquivPerfectMatching_symm_apply
    (m : PerfectMatching (Fin (2 * k))) : (orientableEquivPerfectMatching k).symm m =
      ⟨orientableOfMatching m, isOrientable_orientableOfMatching m⟩ := by rfl

end SignedChordDiagram

/-- The number of orientable signed chord diagrams with `k` chords is `(2 * k - 1)‼`. -/
theorem card_orientable_signedChordDiagram (k : ℕ) :
    Fintype.card {D : SignedChordDiagram k // D.IsOrientable} = (2 * k - 1)‼ :=
  (Fintype.card_congr (SignedChordDiagram.orientableEquivPerfectMatching k)).trans <|
    card_perfectMatching (Fin (2 * k)) (Fintype.card_fin (2 * k))

/-! ### Chord codes and Restricted Growth Strings (RGS) -/

/-- A function `c : Fin (2 * k) → Fin k` is a **chord code** when each label `i : Fin k` occurs
at exactly two boundary positions. -/
def IsChordCode {k : ℕ} (c : Fin (2 * k) → Fin k) : Prop :=
  ∀ i : Fin k, (Finset.univ.filter fun p ↦ c p = i).card = 2

@[simp, grind =] theorem isChordCode_iff {k : ℕ} (c : Fin (2 * k) → Fin k) :
    IsChordCode c ↔ ∀ i : Fin k, (Finset.univ.filter fun p ↦ c p = i).card = 2 := Iff.rfl

/-- Decidability of `IsChordCode`. -/
instance instDecidableIsChordCode {k : ℕ} (c : Fin (2 * k) → Fin k) :
    Decidable (IsChordCode c) :=
  inferInstanceAs (Decidable (∀ i : Fin k, (Finset.univ.filter fun p ↦ c p = i).card = 2))

/-- Every label in a chord code has nonempty fiber. -/
theorem IsChordCode.fiber_nonempty {k : ℕ} {c : Fin (2 * k) → Fin k} (hc : IsChordCode c)
    (i : Fin k) : (Finset.univ.filter fun p ↦ c p = i).Nonempty := by
  rw [← Finset.card_pos, hc i]; omega

section ChordCode
variable {k : ℕ} {c : Fin (2 * k) → Fin k}

/-- The **first occurrence** of label `i` in a chord code `c`. -/
def firstOcc (c : Fin (2 * k) → Fin k) (hc : IsChordCode c) (i : Fin k) : Fin (2 * k) :=
  (Finset.univ.filter fun p ↦ c p = i).min' (hc.fiber_nonempty i)

/-- The **second occurrence** of label `i` in a chord code `c`. -/
def secondOcc (c : Fin (2 * k) → Fin k) (hc : IsChordCode c) (i : Fin k) : Fin (2 * k) :=
  (Finset.univ.filter fun p ↦ c p = i).max' (hc.fiber_nonempty i)

theorem firstOcc_def (hc : IsChordCode c) (i : Fin k) :
    firstOcc c hc i = (Finset.univ.filter fun p ↦ c p = i).min' (hc.fiber_nonempty i) := by rfl

theorem secondOcc_def (hc : IsChordCode c) (i : Fin k) :
    secondOcc c hc i = (Finset.univ.filter fun p ↦ c p = i).max' (hc.fiber_nonempty i) := by rfl

/-- Evaluating a chord code at `firstOcc c hc i` recovers `i`. -/
theorem apply_firstOcc (hc : IsChordCode c) (i : Fin k) : c (firstOcc c hc i) = i :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (hc.fiber_nonempty i))).2

/-- Evaluating a chord code at `secondOcc c hc i` recovers `i`. -/
theorem apply_secondOcc (hc : IsChordCode c) (i : Fin k) : c (secondOcc c hc i) = i :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (hc.fiber_nonempty i))).2

/-- `firstOcc c hc i` precedes every position carrying label `i`. -/
theorem firstOcc_le_of_eq (hc : IsChordCode c) {i : Fin k} {p : Fin (2 * k)} (hp : c p = i) :
    firstOcc c hc i ≤ p := Finset.min'_le _ p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)

/-- Every position carrying label `i` precedes `secondOcc c hc i`. -/
theorem le_secondOcc_of_eq (hc : IsChordCode c) {i : Fin k} {p : Fin (2 * k)} (hp : c p = i) :
    p ≤ secondOcc c hc i := Finset.le_max' _ p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)

/-- `firstOcc c hc` is injective on chord labels. -/
theorem firstOcc_injective (hc : IsChordCode c) : Function.Injective (firstOcc c hc) :=
  fun i j h ↦ by rw [← apply_firstOcc hc i, h, apply_firstOcc hc j]

/-- The first occurrence of every chord label strictly precedes its second occurrence. -/
theorem firstOcc_lt_secondOcc (hc : IsChordCode c) (i : Fin k) :
    firstOcc c hc i < secondOcc c hc i :=
  lt_of_le_of_ne (firstOcc_le_of_eq hc (apply_secondOcc hc i)) fun heq ↦ by
    have hcard := Finset.card_le_card (s := Finset.univ.filter fun p ↦ c p = i)
      (t := {firstOcc c hc i}) fun p hp ↦ Finset.mem_singleton.mpr <|
      le_antisymm (heq ▸ Finset.le_max' _ p hp) (Finset.min'_le _ p hp)
    rw [hc i, Finset.card_singleton] at hcard; omega

/-- Every position carrying label `i` is either `firstOcc c hc i` or `secondOcc c hc i`. -/
theorem eq_firstOcc_or_eq_secondOcc (hc : IsChordCode c) {p : Fin (2 * k)} {i : Fin k}
    (hp : c p = i) : p = firstOcc c hc i ∨ p = secondOcc c hc i := by
  have hpair : ({firstOcc c hc i, secondOcc c hc i} : Finset (Fin (2 * k))) =
      Finset.univ.filter fun q ↦ c q = i :=
    Finset.eq_of_subset_of_card_le (fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, apply_firstOcc hc i⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.mem_singleton.mp hq ▸ apply_secondOcc hc i⟩)
      (by rw [hc i, Finset.card_pair (firstOcc_lt_secondOcc hc i).ne])
  simpa only [Finset.mem_insert, Finset.mem_singleton] using
    (hpair.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩ :
      p ∈ ({firstOcc c hc i, secondOcc c hc i} : Finset (Fin (2 * k))))

end ChordCode

private theorem card_filter_lt_fin {k : ℕ} (a : Fin k) :
    (Finset.univ.filter fun i : Fin k ↦ i < a).card = (a : ℕ) := by
  have hbi : (Finset.univ.filter fun i : Fin k ↦ i < a) = (Finset.range (a : ℕ)).attach.image
      fun x ↦ ⟨x.val, (Finset.mem_range.mp x.property).trans a.isLt⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun hi ↦ ⟨i.val, hi, Fin.ext rfl⟩, fun ⟨_, hx, h⟩ ↦ h ▸ hx⟩
  rw [hbi, Finset.card_image_of_injective _ fun _ _ h ↦ Subtype.ext (congrArg Fin.val h),
    Finset.card_attach, Finset.card_range]

/-- A chord code `c : Fin (2 * k) → Fin k` is a **Restricted Growth String (RGS) chord code**
when its chord labels appear in strictly increasing order of first occurrence. -/
def IsRGSCode {k : ℕ} (c : Fin (2 * k) → Fin k) : Prop :=
  ∃ hc : IsChordCode c, StrictMono (firstOcc c hc)

theorem isRGSCode_iff {k : ℕ} (c : Fin (2 * k) → Fin k) :
    IsRGSCode c ↔ ∃ hc : IsChordCode c, ∀ ⦃i j : Fin k⦄, i < j →
      firstOcc c hc i < firstOcc c hc j := Iff.rfl

/-- Decidability of `IsRGSCode`. -/
instance instDecidableIsRGSCode {k : ℕ} (c : Fin (2 * k) → Fin k) :
    Decidable (IsRGSCode c) := by
  by_cases hc : IsChordCode c
  · exact decidable_of_iff (∀ i j : Fin k, i < j → firstOcc c hc i < firstOcc c hc j)
      ⟨fun h ↦ (isRGSCode_iff c).mpr ⟨hc, fun _ _ hij ↦ h _ _ hij⟩,
        fun h _ _ hij ↦ let ⟨_, h'⟩ := (isRGSCode_iff c).mp h; h' hij⟩
  · exact isFalse fun h ↦ let ⟨h', _⟩ := (isRGSCode_iff c).mp h; hc h'

/-- Every RGS chord code is a chord code. -/
theorem IsRGSCode.isChordCode {k : ℕ} {c : Fin (2 * k) → Fin k} (h : IsRGSCode c) :
    IsChordCode c := h.1

/-- First occurrences in an RGS chord code are strictly increasing. -/
theorem IsRGSCode.strictMono_firstOcc {k : ℕ} {c : Fin (2 * k) → Fin k} (h : IsRGSCode c) :
    StrictMono (firstOcc c h.isChordCode) := h.2

/-- In any RGS chord code with `0 < k`, position `0` carries chord label `0`. -/
theorem isRGSCode_zero_eq_zero {k : ℕ} (hk : 0 < k) {c : Fin (2 * k) → Fin k}
    (hc : IsRGSCode c) : c ⟨0, by omega⟩ = ⟨0, hk⟩ := by
  have heq : firstOcc c hc.isChordCode ⟨0, hk⟩ = ⟨0, by omega⟩ :=
    le_antisymm ((hc.strictMono_firstOcc.monotone (a := ⟨0, hk⟩) (b := c ⟨0, by omega⟩)
      (Nat.zero_le _)).trans (firstOcc_le_of_eq hc.isChordCode rfl)) (Nat.zero_le _)
  rw [← heq]; exact apply_firstOcc hc.isChordCode ⟨0, hk⟩

/-- Prefix-distinct-count characterization of RGS chord codes: `c` is an RGS code iff each label
occurs twice and at every `p`, `c p` either appeared before `p` or equals the count of distinct
labels strictly before `p`. -/
theorem isRGSCode_iff_prefix_card {k : ℕ} (c : Fin (2 * k) → Fin k) :
    IsRGSCode c ↔ IsChordCode c ∧ ∀ p : Fin (2 * k), (∃ q < p, c q = c p) ∨
      ((c p : ℕ) = ((Finset.univ.filter fun q : Fin (2 * k) ↦ q < p).image c).card) := by
  refine ⟨fun ⟨hc, hmono⟩ ↦ ⟨hc, fun p ↦ ?_⟩,
    fun ⟨hc, hpref⟩ ↦ ⟨hc, fun i j hij ↦ ?_⟩⟩
  · by_cases hfirst : p = firstOcc c hc (c p)
    · right
      have himg : (Finset.univ.filter fun q : Fin (2 * k) ↦ q < p).image c =
          Finset.univ.filter fun i : Fin k ↦ i < c p := by
        ext i; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨q, hqp, hcq⟩ ↦ ?_, fun hi ↦
          ⟨firstOcc c hc i, hfirst ▸ hmono hi, apply_firstOcc hc i⟩⟩
        subst hcq; by_contra! hge
        have h1 : firstOcc c hc (c p) ≤ firstOcc c hc (c q) := hmono.monotone hge
        rw [← hfirst] at h1; exact (hqp.trans_le (h1.trans (firstOcc_le_of_eq hc rfl))).false
      rw [himg, card_filter_lt_fin]
    · exact Or.inl ⟨firstOcc c hc (c p),
        lt_of_le_of_ne (firstOcc_le_of_eq hc rfl) (Ne.symm hfirst), apply_firstOcc hc (c p)⟩
  · have hstep (a : Fin k) : (a : ℕ) =
        ((Finset.univ.filter fun q : Fin (2 * k) ↦ q < firstOcc c hc a).image c).card := by
      rcases hpref (firstOcc c hc a) with ⟨q, hqlt, hqeq⟩ | hcard
      · rw [apply_firstOcc hc a] at hqeq; exact ((firstOcc_le_of_eq hc hqeq).not_gt hqlt).elim
      · simpa only [apply_firstOcc hc a] using hcard
    by_contra! hge
    have hlt : firstOcc c hc j < firstOcc c hc i :=
      lt_of_le_of_ne hge fun h ↦ hij.ne (firstOcc_injective hc h.symm)
    have hsub : (Finset.univ.filter fun q : Fin (2 * k) ↦ q < firstOcc c hc j).image c ⊆
        (Finset.univ.filter fun q : Fin (2 * k) ↦ q < firstOcc c hc i).image c :=
      Finset.image_subset_image fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq.trans hlt
    have hcard_le := Finset.card_le_card hsub
    rw [← hstep j, ← hstep i] at hcard_le; exact (Fin.lt_def.mp hij).not_ge hcard_le

/-! ### Bijection between RGS codes and perfect matchings -/

private def chordCodePartner {k : ℕ} (c : Fin (2 * k) → Fin k) (hc : IsChordCode c)
    (p : Fin (2 * k)) : Fin (2 * k) :=
  if p = firstOcc c hc (c p) then secondOcc c hc (c p) else firstOcc c hc (c p)

private theorem chordCodePartner_involutive {k : ℕ} (c : Fin (2 * k) → Fin k)
    (hc : IsChordCode c) : Function.Involutive (chordCodePartner c hc) := fun p ↦ by
  unfold chordCodePartner
  by_cases hp : p = firstOcc c hc (c p)
  · have hne : secondOcc c hc (c p) ≠ firstOcc c hc (c (secondOcc c hc (c p))) := by
      rw [apply_secondOcc hc (c p)]; exact (firstOcc_lt_secondOcc hc (c p)).ne'
    rw [ite_eq_left hp, ite_eq_right hne, apply_secondOcc hc (c p), ← hp]
  · have h2 := (eq_firstOcc_or_eq_secondOcc hc rfl).resolve_left hp
    rw [ite_eq_right hp, apply_firstOcc hc (c p), ite_eq_left rfl, ← h2]

private theorem chordCodePartner_ne {k : ℕ} (c : Fin (2 * k) → Fin k) (hc : IsChordCode c)
    (p : Fin (2 * k)) : chordCodePartner c hc p ≠ p := by
  unfold chordCodePartner
  by_cases hp : p = firstOcc c hc (c p)
  · rw [ite_eq_left hp, hp, apply_firstOcc hc (c p)]; exact (firstOcc_lt_secondOcc hc (c p)).ne'
  · rw [ite_eq_right hp]; exact Ne.symm hp

/-- The perfect matching associated to a chord code `c`, pairing the two endpoints of each fiber. -/
def matchingOfChordCode {k : ℕ} (c : Fin (2 * k) → Fin k) (hc : IsChordCode c) :
    PerfectMatching (Fin (2 * k)) :=
  PerfectMatching.ofInvolutive (chordCodePartner_involutive c hc) (chordCodePartner_ne c hc)

@[simp, grind =] theorem matchingOfChordCode_firstOcc {k : ℕ} (c : Fin (2 * k) → Fin k)
    (hc : IsChordCode c) (i : Fin k) :
    (matchingOfChordCode c hc).val (firstOcc c hc i) = secondOcc c hc i := by
  rw [matchingOfChordCode, PerfectMatching.ofInvolutive_apply, chordCodePartner,
    apply_firstOcc hc i, ite_eq_left rfl]

@[simp, grind =] theorem matchingOfChordCode_secondOcc {k : ℕ} (c : Fin (2 * k) → Fin k)
    (hc : IsChordCode c) (i : Fin k) :
    (matchingOfChordCode c hc).val (secondOcc c hc i) = firstOcc c hc i := by
  rw [matchingOfChordCode, PerfectMatching.ofInvolutive_apply, chordCodePartner,
    apply_secondOcc hc i, ite_eq_right (firstOcc_lt_secondOcc hc i).ne']

/-- A chord code is constant on every chord of its associated perfect matching. -/
theorem chordCode_matchingOfChordCode {k : ℕ} (c : Fin (2 * k) → Fin k) (hc : IsChordCode c)
    (p : Fin (2 * k)) : c ((matchingOfChordCode c hc).val p) = c p := by
  rcases eq_firstOcc_or_eq_secondOcc hc (i := c p) rfl with h | h
  · conv_lhs => rw [h, matchingOfChordCode_firstOcc]; exact apply_secondOcc hc (c p)
  · conv_lhs => rw [h, matchingOfChordCode_secondOcc]; exact apply_firstOcc hc (c p)

section MatchingRGS
variable {k : ℕ} (m : PerfectMatching (Fin (2 * k)))

/-- The finset of left endpoints `{p | p < m.val p}` of a perfect matching `m`. -/
def leftEndpoints : Finset (Fin (2 * k)) := Finset.univ.filter fun p ↦ p < m.val p

theorem leftEndpoints_def : leftEndpoints m = Finset.univ.filter fun p ↦ p < m.val p := by rfl

@[simp, grind =] theorem mem_leftEndpoints (p : Fin (2 * k)) :
    p ∈ leftEndpoints m ↔ p < m.val p := by simp [leftEndpoints]

/-- A perfect matching on `Fin (2 * k)` has exactly `k` left endpoints. -/
theorem card_leftEndpoints : (leftEndpoints m).card = k := by
  have hcomp : (Finset.univ.filter fun p : Fin (2 * k) ↦ ¬ p < m.val p).card =
      (leftEndpoints m).card :=
    Finset.card_bij (fun p _ ↦ m.val p)
      (fun p hp ↦ by
        have hle := not_lt.mp (Finset.mem_filter.mp hp).2
        rw [mem_leftEndpoints, m.apply_apply]; exact lt_of_le_of_ne hle (m.apply_ne p))
      (fun _ _ _ _ h ↦ m.val.injective h)
      (fun q hq ↦ ⟨m.val q, by
        simpa [m.apply_apply] using le_of_lt ((mem_leftEndpoints m q).mp hq), m.apply_apply q⟩)
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun p ↦ p < m.val p)
  rw [← leftEndpoints_def, hcomp, Finset.card_univ, Fintype.card_fin] at htot; omega

/-- The strictly increasing enumeration of the `k` left endpoints of `m`. -/
def leftEndpointEmb : Fin k ↪o Fin (2 * k) :=
  (leftEndpoints m).orderEmbOfFin (card_leftEndpoints m)

private theorem leftEndpointEmb_lt_apply (i : Fin k) :
    leftEndpointEmb m i < m.val (leftEndpointEmb m i) :=
  (mem_leftEndpoints m _).mp (Finset.orderEmbOfFin_mem (leftEndpoints m) (card_leftEndpoints m) i)

private theorem min_mem_leftEndpoints (p : Fin (2 * k)) : min p (m.val p) ∈ leftEndpoints m := by
  rw [mem_leftEndpoints]; rcases lt_or_gt_of_ne (m.apply_ne p) with hlt | hlt
  · rw [min_eq_right hlt.le, m.apply_apply]; exact hlt
  · rw [min_eq_left hlt.le]; exact hlt

/-- The canonical RGS chord label of endpoint `p` in a perfect matching `m`. -/
def rgsCodeOfMatching (p : Fin (2 * k)) : Fin k :=
  ⟨(Finset.univ.filter fun q ↦ q < min p (m.val p) ∧ q < m.val q).card, by
    have hsub : (Finset.univ.filter fun q ↦ q < min p (m.val p) ∧ q < m.val q) ⊂
        leftEndpoints m := Finset.ssubset_iff_subset_ne.mpr
      ⟨fun q hq ↦ (mem_leftEndpoints m q).mpr (Finset.mem_filter.mp hq).2.2, fun heq ↦
        (lt_irrefl _ (Finset.mem_filter.mp (heq ▸ min_mem_leftEndpoints m p)).2.1).elim⟩
    exact (Finset.card_lt_card hsub).trans_eq (card_leftEndpoints m)⟩

@[simp, grind =] theorem rgsCodeOfMatching_apply_matching (p : Fin (2 * k)) :
    rgsCodeOfMatching m (m.val p) = rgsCodeOfMatching m p := by
  ext; simp [rgsCodeOfMatching, m.apply_apply, min_comm]

@[simp, grind =] theorem rgsCodeOfMatching_leftEndpointEmb (i : Fin k) :
    rgsCodeOfMatching m (leftEndpointEmb m i) = i := by
  ext; simp only [rgsCodeOfMatching, min_eq_left (leftEndpointEmb_lt_apply m i).le]
  have hset : (Finset.univ.filter fun q ↦ q < leftEndpointEmb m i ∧ q < m.val q) =
      (Finset.univ.filter fun j : Fin k ↦ j < i).image (leftEndpointEmb m) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun ⟨hq1, hq2⟩ ↦ ?_, fun ⟨j, hj, h⟩ ↦
      h ▸ ⟨(leftEndpointEmb m).lt_iff_lt.mpr hj, leftEndpointEmb_lt_apply m j⟩⟩
    obtain ⟨j, rfl⟩ : q ∈ Set.range (leftEndpointEmb m) := by
      rw [leftEndpointEmb, Finset.range_orderEmbOfFin]; exact (mem_leftEndpoints m q).mpr hq2
    exact ⟨j, (leftEndpointEmb m).lt_iff_lt.mp hq1, rfl⟩
  rw [hset, Finset.card_image_of_injective _ (leftEndpointEmb m).injective, card_filter_lt_fin]

/-- Characterization of the fiber of label `i` in `rgsCodeOfMatching m`. -/
theorem rgsCodeOfMatching_eq_iff (p : Fin (2 * k)) (i : Fin k) :
    rgsCodeOfMatching m p = i ↔ p = leftEndpointEmb m i ∨ p = m.val (leftEndpointEmb m i) := by
  refine ⟨fun hp ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  obtain ⟨j, hj⟩ : min p (m.val p) ∈ Set.range (leftEndpointEmb m) := by
    rw [leftEndpointEmb, Finset.range_orderEmbOfFin]; exact min_mem_leftEndpoints m p
  have hj_eq : j = i := by
    have h1 : rgsCodeOfMatching m (min p (m.val p)) = i := by
      rcases le_total p (m.val p) with hle | hle
      · rwa [min_eq_left hle]
      · rw [min_eq_right hle, rgsCodeOfMatching_apply_matching, hp]
    rwa [← hj, rgsCodeOfMatching_leftEndpointEmb] at h1
  subst hj_eq; rcases le_total p (m.val p) with hle | hle
  · exact Or.inl ((min_eq_left hle).symm.trans hj.symm)
  · exact Or.inr (by rw [← ((min_eq_right hle).symm.trans hj.symm), m.apply_apply])

private theorem isChordCode_rgsCodeOfMatching : IsChordCode (rgsCodeOfMatching m) := fun i ↦ by
  have hset : (Finset.univ.filter fun p ↦ rgsCodeOfMatching m p = i) =
      {leftEndpointEmb m i, m.val (leftEndpointEmb m i)} := by
    ext p; simp [rgsCodeOfMatching_eq_iff]
  rw [hset, Finset.card_pair (leftEndpointEmb_lt_apply m i).ne]

private theorem firstOcc_rgsCodeOfMatching (i : Fin k) :
    firstOcc (rgsCodeOfMatching m) (isChordCode_rgsCodeOfMatching m) i = leftEndpointEmb m i :=
  le_antisymm (firstOcc_le_of_eq _ (rgsCodeOfMatching_leftEndpointEmb m i)) <| by
    rcases (rgsCodeOfMatching_eq_iff m _ i).mp (apply_firstOcc _ i) with h | h
    exacts [h.ge, h ▸ (leftEndpointEmb_lt_apply m i).le]

private theorem secondOcc_rgsCodeOfMatching (i : Fin k) :
    secondOcc (rgsCodeOfMatching m) (isChordCode_rgsCodeOfMatching m) i =
      m.val (leftEndpointEmb m i) :=
  le_antisymm (by
    rcases (rgsCodeOfMatching_eq_iff m _ i).mp (apply_secondOcc _ i) with h | h
    exacts [h ▸ (leftEndpointEmb_lt_apply m i).le, h.le]) (le_secondOcc_of_eq _ (by simp))

/-- `rgsCodeOfMatching m` is always an RGS chord code. -/
theorem isRGSCode_rgsCodeOfMatching : IsRGSCode (rgsCodeOfMatching m) :=
  ⟨isChordCode_rgsCodeOfMatching m, fun i j hij ↦ by
    rw [firstOcc_rgsCodeOfMatching, firstOcc_rgsCodeOfMatching]
    exact (leftEndpointEmb m).lt_iff_lt.mpr hij⟩

end MatchingRGS

/-- Explicit bijection between RGS chord codes of length `2 * k` and perfect matchings of
`Fin (2 * k)`. -/
def rgsCodeEquivPerfectMatching (k : ℕ) :
    {c : Fin (2 * k) → Fin k // IsRGSCode c} ≃ PerfectMatching (Fin (2 * k)) where
  toFun c := matchingOfChordCode c.val c.property.isChordCode
  invFun m := ⟨rgsCodeOfMatching m, isRGSCode_rgsCodeOfMatching m⟩
  left_inv := fun ⟨c, hc⟩ ↦ Subtype.ext <| by
    set m := matchingOfChordCode c hc.isChordCode
    have hleft : leftEndpoints m = Finset.univ.image (firstOcc c hc.isChordCode) := by
      ext p; simp only [mem_leftEndpoints, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun hp ↦ ?_, fun ⟨i, hi⟩ ↦
        hi ▸ by rw [matchingOfChordCode_firstOcc]; exact firstOcc_lt_secondOcc hc.isChordCode i⟩
      rcases eq_firstOcc_or_eq_secondOcc hc.isChordCode (i := c p) rfl with h | h
      · exact ⟨c p, h.symm⟩
      · rw [h, matchingOfChordCode_secondOcc] at hp
        exact (lt_asymm hp (firstOcc_lt_secondOcc hc.isChordCode (c p))).elim
    have hemb (i : Fin k) : leftEndpointEmb m i = firstOcc c hc.isChordCode i :=
      (congrFun (Finset.orderEmbOfFin_unique (card_leftEndpoints m)
        (fun j ↦ hleft ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
        hc.strictMono_firstOcc) i).symm
    funext p; change rgsCodeOfMatching m p = c p
    rcases eq_firstOcc_or_eq_secondOcc hc.isChordCode (i := c p) rfl with h | h
    · conv_lhs => rw [h, ← hemb (c p), rgsCodeOfMatching_leftEndpointEmb]
    · have h1 : p = m.val (leftEndpointEmb m (c p)) := by
        rw [hemb, matchingOfChordCode_firstOcc]; exact h
      conv_lhs => rw [h1, rgsCodeOfMatching_apply_matching, rgsCodeOfMatching_leftEndpointEmb]
  right_inv m := Subtype.ext <| Equiv.ext fun p ↦ by
    change (matchingOfChordCode (rgsCodeOfMatching m) (isChordCode_rgsCodeOfMatching m)).val p =
      m.val p
    set i := rgsCodeOfMatching m p
    rcases (rgsCodeOfMatching_eq_iff m p i).mp rfl with h | h
    · rw [h, ← firstOcc_rgsCodeOfMatching m i, matchingOfChordCode_firstOcc,
        secondOcc_rgsCodeOfMatching, firstOcc_rgsCodeOfMatching]
    · rw [h, ← secondOcc_rgsCodeOfMatching m i, matchingOfChordCode_secondOcc,
        firstOcc_rgsCodeOfMatching, secondOcc_rgsCodeOfMatching, m.apply_apply]

@[simp, grind =] theorem rgsCodeEquivPerfectMatching_apply_firstOcc {k : ℕ}
    (c : {c : Fin (2 * k) → Fin k // IsRGSCode c}) (i : Fin k) :
    (rgsCodeEquivPerfectMatching k c).val (firstOcc c.val c.property.isChordCode i) =
      secondOcc c.val c.property.isChordCode i :=
        matchingOfChordCode_firstOcc c.val c.property.isChordCode i

@[simp, grind =] theorem rgsCodeEquivPerfectMatching_apply_secondOcc {k : ℕ}
    (c : {c : Fin (2 * k) → Fin k // IsRGSCode c}) (i : Fin k) :
    (rgsCodeEquivPerfectMatching k c).val (secondOcc c.val c.property.isChordCode i) =
      firstOcc c.val c.property.isChordCode i :=
        matchingOfChordCode_secondOcc c.val c.property.isChordCode i

@[simp, grind =] theorem rgsCodeEquivPerfectMatching_symm_apply {k : ℕ}
    (m : PerfectMatching (Fin (2 * k))) :
    ((rgsCodeEquivPerfectMatching k).symm m).val = rgsCodeOfMatching m := by rfl

/-- The number of RGS chord codes of length `2 * k` is `(2 * k - 1)‼`. -/
theorem card_rgsCode (k : ℕ) :
    Fintype.card {c : Fin (2 * k) → Fin k // IsRGSCode c} = (2 * k - 1)‼ :=
  (Fintype.card_congr (rgsCodeEquivPerfectMatching k)).trans <|
    card_perfectMatching (Fin (2 * k)) (Fintype.card_fin (2 * k))

/-! ### RGS normalization of arbitrary chord codes -/

section RGSNormalize
variable {k : ℕ} (c : Fin (2 * k) → Fin k)

/-- The **RGS normalization** of an arbitrary chord code `c`. -/
def rgsNormalize (hc : IsChordCode c) : {c' : Fin (2 * k) → Fin k // IsRGSCode c'} :=
  (rgsCodeEquivPerfectMatching k).symm (matchingOfChordCode c hc)

theorem rgsNormalize_def (hc : IsChordCode c) :
    rgsNormalize c hc = (rgsCodeEquivPerfectMatching k).symm (matchingOfChordCode c hc) := by rfl

@[simp, grind =] theorem rgsNormalize_val (hc : IsChordCode c) :
    (rgsNormalize c hc).val = rgsCodeOfMatching (matchingOfChordCode c hc) := by rfl

/-- The unique chord-label permutation `σ : Equiv.Perm (Fin k)` sending a chord code `c` to its
RGS normalization: `σ (c p) = (rgsNormalize c hc).val p`. -/
noncomputable def rgsRelabel (hc : IsChordCode c) : Equiv.Perm (Fin k) :=
  Equiv.ofBijective (fun i ↦ (rgsNormalize c hc).val (firstOcc c hc i))
    ((Finite.injective_iff_bijective).mp fun i j hij ↦ by
      set m := matchingOfChordCode c hc; set a := rgsCodeOfMatching m (firstOcc c hc i)
      have hleft_eq (x : Fin k) (hx : rgsCodeOfMatching m (firstOcc c hc x) = a) :
          firstOcc c hc x = leftEndpointEmb m a :=
        ((rgsCodeOfMatching_eq_iff m _ a).mp hx).resolve_right fun h ↦ by
          have h2 : secondOcc c hc x = leftEndpointEmb m a := by
            have := congrArg m.val h; rwa [m.apply_apply, matchingOfChordCode_firstOcc] at this
          exact (lt_asymm (h2 ▸ h ▸ leftEndpointEmb_lt_apply m a)
            (firstOcc_lt_secondOcc hc x)).elim
      exact firstOcc_injective hc ((hleft_eq i rfl).trans (hleft_eq j hij.symm).symm))

@[simp] theorem rgsRelabel_apply (hc : IsChordCode c) (p : Fin (2 * k)) :
    rgsRelabel c hc (c p) = (rgsNormalize c hc).val p := by
  change rgsCodeOfMatching (matchingOfChordCode c hc) (firstOcc c hc (c p)) =
    rgsCodeOfMatching (matchingOfChordCode c hc) p
  rcases eq_firstOcc_or_eq_secondOcc hc (i := c p) rfl with h | h
  · rw [← h]
  · conv_rhs =>
      rw [h, ← matchingOfChordCode_firstOcc c hc (c p), rgsCodeOfMatching_apply_matching]

/-- Uniqueness of the relabeling permutation transforming `c` into `rgsNormalize c hc`. -/
theorem rgsRelabel_unique (hc : IsChordCode c) (σ : Equiv.Perm (Fin k))
    (hσ : ∀ p, σ (c p) = (rgsNormalize c hc).val p) : σ = rgsRelabel c hc :=
  Equiv.ext fun i ↦ by
    have h1 := hσ (firstOcc c hc i); have h2 := rgsRelabel_apply c hc (firstOcc c hc i)
    rw [apply_firstOcc hc i] at h1 h2; exact h1.trans h2.symm

/-- Normalizing an already-RGS chord code leaves it unchanged. -/
@[simp] theorem rgsNormalize_eq_self_of_isRGSCode (hc : IsRGSCode c) :
    rgsNormalize c hc.isChordCode = ⟨c, hc⟩ :=
  (rgsCodeEquivPerfectMatching k).symm_apply_apply ⟨c, hc⟩

/-- Relabeling a chord code by any permutation `σ : Equiv.Perm (Fin k)` preserves `IsChordCode`. -/
theorem isChordCode_comp_perm {c : Fin (2 * k) → Fin k} (hc : IsChordCode c)
    (σ : Equiv.Perm (Fin k)) : IsChordCode (σ ∘ c) := fun i ↦ by
  have hset : (Finset.univ.filter fun p ↦ σ (c p) = i) =
      Finset.univ.filter fun p ↦ c p = σ.symm i := by ext p; simp [Equiv.eq_symm_apply]
  simpa only [Function.comp_apply, hset] using hc (σ.symm i)

/-- RGS normalization is invariant under relabeling chord labels by any permutation of `Fin k`. -/
theorem rgsNormalize_comp_perm (hc : IsChordCode c) (σ : Equiv.Perm (Fin k)) :
    rgsNormalize (σ ∘ c) (isChordCode_comp_perm hc σ) = rgsNormalize c hc := by
  simp only [rgsNormalize]; congr 1; refine Subtype.ext (Equiv.ext fun p ↦ ?_)
  have hfirst (i : Fin k) :
      firstOcc (σ ∘ c) (isChordCode_comp_perm hc σ) (σ i) = firstOcc c hc i :=
    le_antisymm (firstOcc_le_of_eq _ (by simp [apply_firstOcc hc i]))
      (firstOcc_le_of_eq hc (σ.injective (apply_firstOcc (isChordCode_comp_perm hc σ) (σ i))))
  have hsecond (i : Fin k) :
      secondOcc (σ ∘ c) (isChordCode_comp_perm hc σ) (σ i) = secondOcc c hc i :=
    le_antisymm
      (le_secondOcc_of_eq hc (σ.injective (apply_secondOcc (isChordCode_comp_perm hc σ) (σ i))))
      (le_secondOcc_of_eq _ (by simp [apply_secondOcc hc i]))
  rcases eq_firstOcc_or_eq_secondOcc hc (i := c p) rfl with hp | hp
  · conv_lhs => rw [hp, ← hfirst (c p), matchingOfChordCode_firstOcc, hsecond]
    conv_rhs => rw [hp, matchingOfChordCode_firstOcc]
  · conv_lhs => rw [hp, ← hsecond (c p), matchingOfChordCode_secondOcc, hfirst]
    conv_rhs => rw [hp, matchingOfChordCode_secondOcc]

end RGSNormalize

/-! ### Identification of signed chord diagrams with RGS codes + chord signs -/

/-- Explicit bijection between `SignedChordDiagram k` and pairs `(c, s)` consisting of an RGS chord
code and a chord-sign vector `Fin k → Bool`. -/
def signedChordDiagramEquivRGS (k : ℕ) :
    SignedChordDiagram k ≃ {c : Fin (2 * k) → Fin k // IsRGSCode c} × (Fin k → Bool) where
  toFun D := ((rgsCodeEquivPerfectMatching k).symm D.matching,
    fun i ↦ D.sign (leftEndpointEmb D.matching i))
  invFun p :=
    { matching := rgsCodeEquivPerfectMatching k p.1, sign := fun q ↦ p.2 (p.1.val q)
      sign_matching := fun q ↦
        congrArg p.2 (chordCode_matchingOfChordCode p.1.val p.1.property.isChordCode q) }
  left_inv D := SignedChordDiagram.ext
    ((rgsCodeEquivPerfectMatching k).apply_symm_apply D.matching) <| funext fun q ↦ by
      change D.sign (leftEndpointEmb D.matching (rgsCodeOfMatching D.matching q)) = D.sign q
      rcases (rgsCodeOfMatching_eq_iff D.matching q (rgsCodeOfMatching D.matching q)).mp rfl with
        h | h
      · rw [← h]
      · conv_rhs => rw [h, D.sign_matching]
  right_inv := fun ⟨⟨c, hc⟩, s⟩ ↦
    Prod.ext ((rgsCodeEquivPerfectMatching k).symm_apply_apply ⟨c, hc⟩) <| funext fun i ↦ by
      change s (c (leftEndpointEmb (matchingOfChordCode c hc.isChordCode) i)) = s i
      have heq := rgsCodeOfMatching_leftEndpointEmb (matchingOfChordCode c hc.isChordCode) i
      have hc' : rgsCodeOfMatching (matchingOfChordCode c hc.isChordCode) = c :=
        congrArg Subtype.val ((rgsCodeEquivPerfectMatching k).symm_apply_apply ⟨c, hc⟩)
      rw [hc'] at heq; rw [heq]

/-- The RGS chord code of a signed chord diagram. -/
def SignedChordDiagram.rgsCode {k : ℕ} (D : SignedChordDiagram k) :
    {c : Fin (2 * k) → Fin k // IsRGSCode c} := (signedChordDiagramEquivRGS k D).1

/-- The chord-sign vector indexed by RGS chord labels `Fin k`. -/
def SignedChordDiagram.rgsSigns {k : ℕ} (D : SignedChordDiagram k) : Fin k → Bool :=
  (signedChordDiagramEquivRGS k D).2

@[simp, grind =] theorem signedChordDiagramEquivRGS_fst {k : ℕ} (D : SignedChordDiagram k) :
    (signedChordDiagramEquivRGS k D).1 = D.rgsCode := by rfl

@[simp, grind =] theorem signedChordDiagramEquivRGS_snd {k : ℕ} (D : SignedChordDiagram k) :
    (signedChordDiagramEquivRGS k D).2 = D.rgsSigns := by rfl

@[simp, grind =] theorem signedChordDiagramEquivRGS_symm_matching {k : ℕ}
    (p : {c : Fin (2 * k) → Fin k // IsRGSCode c} × (Fin k → Bool)) :
    ((signedChordDiagramEquivRGS k).symm p).matching = rgsCodeEquivPerfectMatching k p.1 := by rfl

@[simp, grind =] theorem signedChordDiagramEquivRGS_symm_sign {k : ℕ}
    (p : {c : Fin (2 * k) → Fin k // IsRGSCode c} × (Fin k → Bool)) (q : Fin (2 * k)) :
    ((signedChordDiagramEquivRGS k).symm p).sign q = p.2 (p.1.val q) := by rfl

@[simp, grind =] theorem SignedChordDiagram.rgsSigns_comp_rgsCode {k : ℕ}
    (D : SignedChordDiagram k) (p : Fin (2 * k)) : D.rgsSigns (D.rgsCode.val p) = D.sign p :=
  congrFun (congrArg SignedChordDiagram.sign ((signedChordDiagramEquivRGS k).left_inv D)) p

theorem SignedChordDiagram.rgsCode_val_eq {k : ℕ} (D : SignedChordDiagram k) :
    D.rgsCode.val = rgsCodeOfMatching D.matching := by rfl

/-- The total number of signed chord diagrams with `k` chords is `(2 * k - 1)‼ * 2 ^ k`. -/
theorem card_signedChordDiagram (k : ℕ) :
    Fintype.card (SignedChordDiagram k) = (2 * k - 1)‼ * 2 ^ k := by
  rw [Fintype.card_congr (signedChordDiagramEquivRGS k), Fintype.card_prod, card_rgsCode,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-! ### Concrete `[Nontrivial]` witnesses -/

private def torusMatching : PerfectMatching (Fin 4) :=
  PerfectMatching.mk (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide)

namespace SignedChordDiagram

/-- The unique orientable signed chord diagram on `k = 1` chord (`0, 0` with `+`). -/
def singleUntwisted : SignedChordDiagram 1 :=
  orientableOfMatching (PerfectMatching.mk (Equiv.swap 0 1) (by decide) (by decide))

/-- The non-orientable `ℝP²` signed chord diagram on `k = 1` chord (`0, 0` with `-`). -/
def singleTwisted : SignedChordDiagram 1 where
  matching := singleUntwisted.matching; sign _ := false; sign_matching _ := rfl

/-- The orientable torus chord diagram on `k = 2` chords (`0, 1, 0, 1` with `+, +`). -/
def torusDiagram : SignedChordDiagram 2 := orientableOfMatching torusMatching

/-- A non-orientable signed chord diagram on `k = 2` chords (`0, 1, 0, 1` with `+, -`). -/
def twistedTwoChordDiagram : SignedChordDiagram 2 where
  matching := torusMatching
  sign p := if p = 0 ∨ p = 2 then true else false
  sign_matching p := by rw [torusMatching, PerfectMatching.val_mk]; revert p; decide

/-- The torus diagram on `k = 2` chords is orientable. -/
theorem isOrientable_torusDiagram : torusDiagram.IsOrientable :=
  isOrientable_orientableOfMatching _

/-- The `ℝP²` diagram on `k = 1` chord is not orientable. -/
theorem not_isOrientable_singleTwisted : ¬ singleTwisted.IsOrientable :=
  fun h ↦ Bool.false_ne_true (h 0)

/-- The twisted two-chord diagram on `k = 2` chords is not orientable. -/
theorem not_isOrientable_twistedTwoChordDiagram : ¬ twistedTwoChordDiagram.IsOrientable :=
  fun h ↦ Bool.false_ne_true (h 1)

/-- The underlying matching permutation of `singleUntwisted` is `Equiv.swap 0 1`. -/
@[simp, grind =] theorem singleUntwisted_matching_val :
    singleUntwisted.matching.val = Equiv.swap (0 : Fin 2) 1 := by
  rw [singleUntwisted, orientableOfMatching_matching, PerfectMatching.val_mk]

/-- Every endpoint of `singleUntwisted` carries sign `true`. -/
@[simp, grind =] theorem singleUntwisted_sign (p : Fin 2) : singleUntwisted.sign p = true := by
  rw [singleUntwisted, orientableOfMatching_sign]

/-- The underlying matching permutation of `singleTwisted` is `Equiv.swap 0 1`. -/
@[simp, grind =] theorem singleTwisted_matching_val :
    singleTwisted.matching.val = Equiv.swap (0 : Fin 2) 1 := by
  exact singleUntwisted_matching_val

/-- Every endpoint of `singleTwisted` carries sign `false`. -/
@[simp, grind =] theorem singleTwisted_sign (p : Fin 2) : singleTwisted.sign p = false := by rfl

/-- The underlying matching permutation of `torusDiagram` is `Equiv.swap 0 2 * Equiv.swap 1 3`. -/
@[simp, grind =] theorem torusDiagram_matching_val :
    torusDiagram.matching.val = Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 := by
  rw [torusDiagram, orientableOfMatching_matching, torusMatching, PerfectMatching.val_mk]

/-- Every endpoint of `torusDiagram` carries sign `true`. -/
@[simp, grind =] theorem torusDiagram_sign (p : Fin 4) : torusDiagram.sign p = true := by
  rw [torusDiagram, orientableOfMatching_sign]

/-- The underlying matching permutation of `twistedTwoChordDiagram`. -/
@[simp, grind =] theorem twistedTwoChordDiagram_matching_val :
    twistedTwoChordDiagram.matching.val = Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 := by
  exact torusDiagram_matching_val

/-- The chord signs of `twistedTwoChordDiagram` (`+` on `{0, 2}`, `-` on `{1, 3}`). -/
@[simp, grind =] theorem twistedTwoChordDiagram_sign (p : Fin 4) :
    twistedTwoChordDiagram.sign p = if p = 0 ∨ p = 2 then true else false := by rfl

/-- `SignedChordDiagram 1` is nontrivial. -/
instance instNontrivial_one : Nontrivial (SignedChordDiagram 1) :=
  ⟨⟨singleUntwisted, singleTwisted, fun h ↦
    not_isOrientable_singleTwisted (h ▸ isOrientable_orientableOfMatching _)⟩⟩

/-- `SignedChordDiagram 2` is nontrivial. -/
instance instNontrivial_two : Nontrivial (SignedChordDiagram 2) :=
  ⟨⟨torusDiagram, twistedTwoChordDiagram, fun h ↦
    not_isOrientable_twistedTwoChordDiagram (h ▸ isOrientable_torusDiagram)⟩⟩

/-! ### Permutation, dihedral, and cyclic actions -/

/-- Action of `Equiv.Perm (Fin (2 * k))` on `SignedChordDiagram k` by conjugation of the matching
and transport of signs. -/
instance instMulActionPerm (k : ℕ) : MulAction (Equiv.Perm (Fin (2 * k))) (SignedChordDiagram k)
    where
  smul g D :=
    { matching := PerfectMatching.congr g D.matching, sign := fun p ↦ D.sign (g.symm p)
      sign_matching := fun p ↦ by simp [D.sign_matching] }
  one_smul D := SignedChordDiagram.ext (PerfectMatching.congr_refl D.matching) rfl
  mul_smul g₁ g₂ D :=
    SignedChordDiagram.ext (PerfectMatching.congr_trans g₂ g₁ D.matching).symm rfl

@[simp, grind =] theorem perm_smul_matching {k : ℕ} (g : Equiv.Perm (Fin (2 * k)))
    (D : SignedChordDiagram k) : (g • D).matching = PerfectMatching.congr g D.matching := by rfl

theorem perm_smul_matching_val {k : ℕ} (g : Equiv.Perm (Fin (2 * k)))
    (D : SignedChordDiagram k) : (g • D).matching.val = g.permCongr D.matching.val :=
  PerfectMatching.congr_val g D.matching

@[simp, grind =] theorem perm_smul_sign {k : ℕ} (g : Equiv.Perm (Fin (2 * k)))
    (D : SignedChordDiagram k) (p : Fin (2 * k)) : (g • D).sign p = D.sign (g.symm p) := by rfl

end SignedChordDiagram

private theorem revPerm_mul_finRotate_mul_revPerm (n : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin n)) * finRotate n * Fin.revPerm = (finRotate n)⁻¹ := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    ext i
    change (Fin.rev (finRotate (n + 1) (Fin.rev i)) : ℕ) = ((finRotate (n + 1)).symm i : ℕ)
    rw [finRotate_apply, finRotate_symm_apply]
    have hneg : (-1 : Fin (n + 1)).val = n := by
      cases n with | zero => simp | succ m => rw [Fin.val_neg]; simp
    rw [show (Fin.rev (Fin.rev i + 1) : ℕ) = n - (n - i.val + 1) % (n + 1) by
        simp [Fin.val_rev, Fin.val_add],
      show (i - 1 : Fin (n + 1)).val =
        (i.val + n) % (n + 1) by rw [sub_eq_add_neg, Fin.val_add, hneg]]
    have hlt := i.isLt; by_cases hi0 : i.val = 0
    · simp [hi0]
    · rw [Nat.mod_eq_of_lt (a := n - i.val + 1) (by omega),
        show i.val + n = (n + 1) + (i.val - 1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]; omega

private theorem finRotate_pow_zmod_add (n : ℕ) (i j : ZMod n) :
    (finRotate n) ^ (i + j).val = (finRotate n) ^ i.val * (finRotate n) ^ j.val := by
  cases n with
  | zero => simp [Subsingleton.elim (finRotate 0) 1]
  | succ n =>
    have hpow : (finRotate (n + 1)) ^ (n + 1) = 1 := by
      simpa [orderOf_finRotate (Nat.succ_ne_zero n)] using pow_orderOf_eq_one (finRotate (n + 1))
    rw [ZMod.val_add, ← pow_add]; conv_rhs =>
      rw [← Nat.mod_add_div (i.val + j.val) (n + 1), pow_add, pow_mul, hpow, one_pow, mul_one]

private theorem revPerm_mul_finRotate_pow_mul_revPerm (n : ℕ) (i : ZMod n) :
    (Fin.revPerm : Equiv.Perm (Fin n)) * (finRotate n) ^ i.val * Fin.revPerm =
      (finRotate n) ^ (-i).val := by
  have hrev2 : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by ext x; simp
  have hconj (m : ℕ) : (Fin.revPerm : Equiv.Perm (Fin n)) * (finRotate n) ^ m * Fin.revPerm =
      ((finRotate n)⁻¹) ^ m := by
    induction m with
    | zero => simp [hrev2]
    | succ m ih =>
      rw [pow_succ, pow_succ, ← ih, ← revPerm_mul_finRotate_mul_revPerm]
      simp only [mul_assoc, ← mul_assoc Fin.revPerm Fin.revPerm, hrev2, one_mul]
  rw [hconj, inv_pow]; exact inv_eq_of_mul_eq_one_right <| by
    rw [← finRotate_pow_zmod_add, add_neg_cancel, ZMod.val_zero, pow_zero]

/-- Standard group homomorphism `DihedralGroup n →* Equiv.Perm (Fin n)` sending `r i` to
`(finRotate n) ^ i.val` and `sr i` to `Fin.revPerm * (finRotate n) ^ i.val`
(equivalently `(finRotate n) ^ (-i).val * Fin.revPerm`). -/
def dihedralPerm (n : ℕ) : DihedralGroup n →* Equiv.Perm (Fin n) where
  toFun | .r i => (finRotate n) ^ i.val | .sr i => Fin.revPerm * (finRotate n) ^ i.val
  map_one' := by change (finRotate n) ^ (0 : ZMod n).val = 1; simp
  map_mul' g₁ g₂ := by
    have hrev2 : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by ext x; simp
    rcases g₁ with i | i <;> rcases g₂ with j | j
    · exact finRotate_pow_zmod_add n i j
    · change Fin.revPerm * (finRotate n) ^ (j - i).val =
        (finRotate n) ^ i.val * (Fin.revPerm * (finRotate n) ^ j.val)
      rw [← mul_assoc, show (finRotate n) ^ i.val * (Fin.revPerm : Equiv.Perm (Fin n)) =
          Fin.revPerm * (finRotate n) ^ (-i).val by
        rw [← revPerm_mul_finRotate_pow_mul_revPerm]; simp only [← mul_assoc, hrev2, one_mul],
        mul_assoc, ← finRotate_pow_zmod_add, sub_eq_neg_add]
    · change Fin.revPerm * (finRotate n) ^ (i + j).val =
        (Fin.revPerm * (finRotate n) ^ i.val) * (finRotate n) ^ j.val
      rw [mul_assoc, ← finRotate_pow_zmod_add]
    · change (finRotate n) ^ (j - i).val =
        (Fin.revPerm * (finRotate n) ^ i.val) * (Fin.revPerm * (finRotate n) ^ j.val)
      rw [← mul_assoc, revPerm_mul_finRotate_pow_mul_revPerm, ← finRotate_pow_zmod_add,
        sub_eq_neg_add]

@[simp, grind =] theorem dihedralPerm_r (n : ℕ) (i : ZMod n) :
    dihedralPerm n (DihedralGroup.r i) = (finRotate n) ^ i.val := by rfl

@[simp, grind =] theorem dihedralPerm_sr (n : ℕ) (i : ZMod n) :
    dihedralPerm n (DihedralGroup.sr i) = Fin.revPerm * (finRotate n) ^ i.val := by rfl

/-- Alternative form of `dihedralPerm n (sr i)` with `Fin.revPerm` on the right. -/
theorem dihedralPerm_sr_eq_pow_mul_revPerm (n : ℕ) (i : ZMod n) :
    dihedralPerm n (DihedralGroup.sr i) = (finRotate n) ^ (-i).val * Fin.revPerm := by
  have hrev2 : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by ext x; simp
  rw [dihedralPerm_sr, ← revPerm_mul_finRotate_pow_mul_revPerm, mul_assoc, hrev2, mul_one]

/-- The homomorphism embedding `Multiplicative (ZMod n)` into `DihedralGroup n` via rotations. -/
def zmodToDihedral (n : ℕ) : Multiplicative (ZMod n) →* DihedralGroup n where
  toFun x := DihedralGroup.r (Multiplicative.toAdd x); map_one' := rfl; map_mul' _ _ := rfl

@[simp, grind =] theorem zmodToDihedral_apply (n : ℕ) (i : ZMod n) :
    zmodToDihedral n (Multiplicative.ofAdd i) = DihedralGroup.r i := by rfl

namespace SignedChordDiagram

/-- The dihedral group `DihedralGroup (2 * k)` acts on `SignedChordDiagram k`. -/
instance instMulActionDihedral (k : ℕ) :
    MulAction (DihedralGroup (2 * k)) (SignedChordDiagram k) :=
  MulAction.compHom (SignedChordDiagram k) (dihedralPerm (2 * k))

/-- The cyclic rotation group `ZMod (2 * k)` acts additively on `SignedChordDiagram k`. -/
instance instAddActionZMod (k : ℕ) : AddAction (ZMod (2 * k)) (SignedChordDiagram k) where
  vadd i D := DihedralGroup.r i • D
  zero_vadd D := by change DihedralGroup.r 0 • D = D; rw [DihedralGroup.r_zero, one_smul]
  add_vadd i j D := by
    change DihedralGroup.r (i + j) • D = DihedralGroup.r i • (DihedralGroup.r j • D)
    rw [← DihedralGroup.r_mul_r, mul_smul]

/-- The multiplicative cyclic group `Multiplicative (ZMod (2 * k))` acts on
`SignedChordDiagram k` via rotations `DihedralGroup.r`. -/
instance instMulActionMultiplicativeZMod (k : ℕ) :
    MulAction (Multiplicative (ZMod (2 * k))) (SignedChordDiagram k) :=
  MulAction.compHom (SignedChordDiagram k) (zmodToDihedral (2 * k))

variable {k : ℕ}
theorem dihedral_smul_def (g : DihedralGroup (2 * k)) (D : SignedChordDiagram k) :
    g • D = dihedralPerm (2 * k) g • D := by rfl

theorem zmod_vadd_def (i : ZMod (2 * k)) (D : SignedChordDiagram k) :
    i +ᵥ D = DihedralGroup.r i • D := by rfl

theorem multZMod_smul_def (i : ZMod (2 * k)) (D : SignedChordDiagram k) :
    (Multiplicative.ofAdd i) • D = DihedralGroup.r i • D := by rfl

theorem isOrientable_perm_smul_iff (g : Equiv.Perm (Fin (2 * k)))
    (D : SignedChordDiagram k) : (g • D).IsOrientable ↔ D.IsOrientable :=
  ⟨fun h p ↦ by simpa only [perm_smul_sign, Equiv.symm_apply_apply] using h (g p),
    fun h p ↦ h (g.symm p)⟩

theorem isOrientable_smul_iff (g : DihedralGroup (2 * k)) (D : SignedChordDiagram k) :
    (g • D).IsOrientable ↔ D.IsOrientable :=
  isOrientable_perm_smul_iff (dihedralPerm (2 * k) g) D

/-! ### Cyclic isomorphism and dihedral equivalence -/

/-- Two signed chord diagrams are **isomorphic** (cyclically equivalent) when one is obtained
from the other by a cyclic rotation `DihedralGroup.r i`. -/
def Isomorphic (D₁ D₂ : SignedChordDiagram k) : Prop :=
  ∃ i : ZMod (2 * k), DihedralGroup.r i • D₁ = D₂

@[simp, grind =] theorem isomorphic_iff (D₁ D₂ : SignedChordDiagram k) :
    Isomorphic D₁ D₂ ↔ ∃ i : ZMod (2 * k), DihedralGroup.r i • D₁ = D₂ := Iff.rfl

/-- Two signed chord diagrams are **equivalent** (dihedrally equivalent) when one is obtained
from the other by a dihedral symmetry `g : DihedralGroup (2 * k)`. -/
def Equivalent (D₁ D₂ : SignedChordDiagram k) : Prop :=
  ∃ g : DihedralGroup (2 * k), g • D₁ = D₂

@[simp, grind =] theorem equivalent_iff (D₁ D₂ : SignedChordDiagram k) :
    Equivalent D₁ D₂ ↔ ∃ g : DihedralGroup (2 * k), g • D₁ = D₂ := Iff.rfl

/-- Cyclic isomorphism is an equivalence relation on `SignedChordDiagram k`. -/
theorem equivalence_isomorphic (k : ℕ) : _root_.Equivalence (@Isomorphic k) where
  refl D := ⟨0, by rw [DihedralGroup.r_zero, one_smul]⟩
  symm := fun ⟨i, h⟩ ↦ ⟨-i, by
    rw [← h, ← mul_smul, DihedralGroup.r_mul_r, neg_add_cancel,
      DihedralGroup.r_zero, one_smul]⟩
  trans := fun ⟨i, h₁⟩ ⟨j, h₂⟩ ↦
    ⟨j + i, by rw [← h₂, ← h₁, ← DihedralGroup.r_mul_r, mul_smul]⟩

/-- Dihedral equivalence is an equivalence relation on `SignedChordDiagram k`. -/
theorem equivalence_equivalent (k : ℕ) : _root_.Equivalence (@Equivalent k) where
  refl D := ⟨1, one_smul _ D⟩
  symm := fun ⟨g, h⟩ ↦ ⟨g⁻¹, h ▸ inv_smul_smul g _⟩
  trans := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ ⟨g₂ * g₁, by rw [mul_smul, h₁, h₂]⟩

/-- Cyclically isomorphic signed chord diagrams are dihedrally equivalent. -/
theorem Isomorphic.equivalent {D₁ D₂ : SignedChordDiagram k} (h : Isomorphic D₁ D₂) :
    Equivalent D₁ D₂ := let ⟨i, hi⟩ := h; ⟨DihedralGroup.r i, hi⟩

/-- Characterization of `g • D₁ = D₂` via chord-code relabeling `σ : Equiv.Perm (Fin k)`
intertwining the RGS codes and carrying signs along. -/
theorem perm_smul_eq_iff_rgs (g : Equiv.Perm (Fin (2 * k))) (D₁ D₂ : SignedChordDiagram k) :
    g • D₁ = D₂ ↔ ∃ σ : Equiv.Perm (Fin k),
      (∀ p, σ (D₁.rgsCode.val (g.symm p)) = D₂.rgsCode.val p) ∧
      (∀ i, D₂.rgsSigns (σ i) = D₁.rgsSigns i) := by
  constructor
  · rintro rfl; set c' : Fin (2 * k) → Fin k := fun p ↦ D₁.rgsCode.val (g.symm p)
    have hc : IsChordCode c' := fun i ↦ by
      have hset : (Finset.univ.filter fun p ↦ c' p = i) =
          (Finset.univ.filter fun q ↦ D₁.rgsCode.val q = i).map g.toEmbedding := by
        ext p; simp only [c', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.coe_toEmbedding]
        exact ⟨fun h ↦ ⟨g.symm p, h, g.apply_symm_apply p⟩,
          fun ⟨_, hq, h⟩ ↦ by simpa [← h]⟩
      rw [hset, Finset.card_map]; exact D₁.rgsCode.property.isChordCode i
    have hmatch : matchingOfChordCode c' hc = (g • D₁).matching :=
      Subtype.ext <| Equiv.ext fun p ↦ by
        have hsame (x : Fin (2 * k)) (h : c' x = c' p) :
            x = p ∨ x = (g • D₁).matching.val p := by
          rcases (rgsCodeOfMatching_eq_iff D₁.matching (g.symm x) (c' p)).mp h with hx | hx <;>
            rcases (rgsCodeOfMatching_eq_iff D₁.matching (g.symm p) (c' p)).mp rfl with hp | hp
          · exact Or.inl (g.symm.injective (hx.trans hp.symm))
          · exact Or.inr (by
              simpa [perm_smul_matching_val, Equiv.permCongr_apply] using congrArg g
                (show D₁.matching.val (g.symm p) = g.symm x by
                  rw [hp, D₁.matching.apply_apply, hx]).symm)
          · exact Or.inr (by
              simpa [perm_smul_matching_val, Equiv.permCongr_apply] using
                congrArg g (show D₁.matching.val (g.symm p) = g.symm x by rw [hp, hx]).symm)
          · exact Or.inl (g.symm.injective (hx.trans hp.symm))
        exact (hsame _ (chordCode_matchingOfChordCode c' hc p)).resolve_left
          ((matchingOfChordCode c' hc).apply_ne p)
    have hnorm : (rgsNormalize c' hc).val = (g • D₁).rgsCode.val := by
      rw [rgsNormalize_val, hmatch, rgsCode_val_eq]
    refine ⟨rgsRelabel c' hc, fun p ↦ (rgsRelabel_apply c' hc p).trans (congrFun hnorm p),
      fun i ↦ ?_⟩
    set q := firstOcc c' hc i; have hq : c' q = i := apply_firstOcc hc i
    rw [show rgsRelabel c' hc i = (g • D₁).rgsCode.val q by rw [← hq, rgsRelabel_apply, hnorm],
      rgsSigns_comp_rgsCode, perm_smul_sign, ← rgsSigns_comp_rgsCode D₁]; exact congrArg _ hq
  · rintro ⟨σ, hcode, hsign⟩
    refine SignedChordDiagram.ext (Subtype.ext (Equiv.ext fun p ↦ ?_)) (funext fun p ↦ ?_)
    · set q := (g • D₁).matching.val p
      have h1 : D₂.rgsCode.val q = D₂.rgsCode.val p := by
        rw [← hcode, ← hcode]; congr 1
        simp [q, rgsCode_val_eq, rgsCodeOfMatching_apply_matching]
      set i := D₂.rgsCode.val p; have hne : q ≠ p := (g • D₁).matching.apply_ne p
      rcases (rgsCodeOfMatching_eq_iff D₂.matching p i).mp rfl with hp | hp <;>
        rcases (rgsCodeOfMatching_eq_iff D₂.matching q i).mp h1 with hq | hq
      · exact (hne (hq.trans hp.symm)).elim
      · rw [hq, ← hp]
      · rw [hq, hp, D₂.matching.apply_apply]
      · exact (hne (hq.trans hp.symm)).elim
    · rw [perm_smul_sign, ← rgsSigns_comp_rgsCode D₁, ← hsign,
        hcode, rgsSigns_comp_rgsCode D₂]

/-- Two signed chord diagrams are cyclically isomorphic iff they differ by a cyclic rotation and
a chord-label permutation carrying chord signs along. -/
theorem isomorphic_iff_rgs (D₁ D₂ : SignedChordDiagram k) :
    Isomorphic D₁ D₂ ↔ ∃ (i : ZMod (2 * k)) (σ : Equiv.Perm (Fin k)),
      (∀ p, σ (D₁.rgsCode.val (((finRotate (2 * k)) ^ i.val).symm p)) = D₂.rgsCode.val p) ∧
      (∀ j, D₂.rgsSigns (σ j) = D₁.rgsSigns j) := by
  simp only [isomorphic_iff, dihedral_smul_def, dihedralPerm_r, perm_smul_eq_iff_rgs]

/-- Two signed chord diagrams are dihedrally equivalent iff they differ by a dihedral permutation
and a chord-label permutation carrying chord signs along. -/
theorem equivalent_iff_rgs (D₁ D₂ : SignedChordDiagram k) :
    Equivalent D₁ D₂ ↔ ∃ (g : DihedralGroup (2 * k)) (σ : Equiv.Perm (Fin k)),
      (∀ p, σ (D₁.rgsCode.val ((dihedralPerm (2 * k) g).symm p)) = D₂.rgsCode.val p) ∧
      (∀ j, D₂.rgsSigns (σ j) = D₁.rgsSigns j) := by
  simp only [equivalent_iff, dihedral_smul_def, perm_smul_eq_iff_rgs]

/-! ### Lexicographic linear order and canonical forms -/

/-- The lexicographic encoding of a `SignedChordDiagram k` as `(toLex rgsCode, toLex rgsSigns)`. -/
def lexKey (D : SignedChordDiagram k) : Lex (Fin (2 * k) → Fin k) ×ₗ Lex (Fin k → Bool) :=
  toLex (toLex D.rgsCode.val, toLex D.rgsSigns)

/-- `lexKey` is injective on `SignedChordDiagram k`. -/
theorem lexKey_injective (k : ℕ) : Function.Injective (@lexKey k) := fun _ _ h ↦
  let hp := congrArg ofLex h
  (signedChordDiagramEquivRGS k).injective (Prod.ext
    (Subtype.ext (congrArg ofLex (congrArg Prod.fst hp))) (congrArg ofLex (congrArg Prod.snd hp)))

/-- Lexicographic linear order on `SignedChordDiagram k` pulled back from `(rgsCode, rgsSigns)`. -/
noncomputable instance instLinearOrder (k : ℕ) : LinearOrder (SignedChordDiagram k) :=
  LinearOrder.lift' (@lexKey k) (lexKey_injective k)

theorem le_iff_lexKey_le (D₁ D₂ : SignedChordDiagram k) :
    D₁ ≤ D₂ ↔ lexKey D₁ ≤ lexKey D₂ := by rfl

private theorem subsingleton_zero : Subsingleton (SignedChordDiagram 0) :=
  ⟨fun _ _ ↦ SignedChordDiagram.ext
    (Subtype.ext (Equiv.ext fun p ↦ p.elim0)) (funext fun p ↦ p.elim0)⟩

private noncomputable def canonicalFormPos [NeZero (2 * k)] (D : SignedChordDiagram k) :
    SignedChordDiagram k :=
  (Finset.univ.image fun g : DihedralGroup (2 * k) ↦ g • D).min'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- The **canonical form** of a signed chord diagram `D`: the lexicographically minimal diagram in
its `DihedralGroup (2 * k)`-orbit. -/
noncomputable def canonicalForm (D : SignedChordDiagram k) : SignedChordDiagram k :=
  if hk : k = 0 then D else have : NeZero (2 * k) := ⟨by omega⟩; canonicalFormPos D

/-- Every signed chord diagram is dihedrally equivalent to its canonical form. -/
theorem canonicalForm_equiv (D : SignedChordDiagram k) : Equivalent D (canonicalForm D) := by
  by_cases hk : k = 0
  · subst hk; exact (equivalence_equivalent 0).refl D
  · have : NeZero (2 * k) := ⟨by omega⟩
    have hmem : canonicalForm D ∈
        Finset.univ.image (fun g : DihedralGroup (2 * k) ↦ g • D) := by
      rw [canonicalForm, dite_eq_right hk]; exact Finset.min'_mem _ _
    obtain ⟨g, -, hg⟩ := Finset.mem_image.mp hmem; exact ⟨g, hg⟩

/-- The canonical form is lexicographically minimal among all dihedral translates of `D`. -/
theorem canonicalForm_le_smul (D : SignedChordDiagram k) (g : DihedralGroup (2 * k)) :
    canonicalForm D ≤ g • D := by
  by_cases hk : k = 0
  · subst hk; exact le_of_eq (subsingleton_zero.elim _ _)
  · have : NeZero (2 * k) := ⟨by omega⟩
    rw [canonicalForm, dite_eq_right hk]
    exact Finset.min'_le _ (g • D)
      (Finset.mem_image_of_mem (fun h : DihedralGroup (2 * k) ↦ h • D) (Finset.mem_univ g))

/-- The canonical form is invariant under the dihedral group action. -/
@[simp] theorem canonicalForm_smul (g : DihedralGroup (2 * k)) (D : SignedChordDiagram k) :
    canonicalForm (g • D) = canonicalForm D :=
  le_antisymm (by
    obtain ⟨h, hh⟩ := canonicalForm_equiv D
    rw [← hh, show h • D = (h * g⁻¹) • (g • D) by rw [mul_smul, inv_smul_smul]]
    exact canonicalForm_le_smul (g • D) (h * g⁻¹)) (by
    obtain ⟨h, hh⟩ := canonicalForm_equiv (g • D)
    rw [← hh, ← mul_smul]; exact canonicalForm_le_smul D (h * g))

/-- Two signed chord diagrams are dihedrally equivalent iff they have the same canonical form. -/
theorem equivalent_iff_canonicalForm_eq (D₁ D₂ : SignedChordDiagram k) :
    Equivalent D₁ D₂ ↔ canonicalForm D₁ = canonicalForm D₂ :=
  ⟨fun ⟨g, hg⟩ ↦ hg ▸ (canonicalForm_smul g D₁).symm, fun h ↦
    (equivalence_equivalent k).trans (h ▸ canonicalForm_equiv D₁)
      ((equivalence_equivalent k).symm (canonicalForm_equiv D₂))⟩

/-- Taking the canonical form is idempotent. -/
@[simp] theorem canonicalForm_idem (D : SignedChordDiagram k) :
    canonicalForm (canonicalForm D) = canonicalForm D := by
  obtain ⟨g, hg⟩ := canonicalForm_equiv D; conv_lhs => rw [← hg]; exact canonicalForm_smul g D

/-! ### Orbit-stabilizer counting -/

/-- **Orbit-stabilizer product formula** for `1 ≤ k`: `|orb(D)| * |stab(D)| = 4 * k`. -/
theorem card_orbit_mul_card_stabilizer (hk : 1 ≤ k) (D : SignedChordDiagram k) :
    Nat.card (MulAction.orbit (DihedralGroup (2 * k)) D) *
      Nat.card (MulAction.stabilizer (DihedralGroup (2 * k)) D) = 4 * k := by
  have : NeZero (2 * k) := ⟨by omega⟩; classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := DihedralGroup (2 * k)) D,
    DihedralGroup.card]; ring

/-- **Orbit size formula** for `1 ≤ k`: `|orb(D)| = 4 * k / |stab(D)|`. -/
theorem card_orbit_eq_div (hk : 1 ≤ k) (D : SignedChordDiagram k) :
    Nat.card (MulAction.orbit (DihedralGroup (2 * k)) D) =
      (4 * k) / Nat.card (MulAction.stabilizer (DihedralGroup (2 * k)) D) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hpos : 0 < Nat.card (MulAction.stabilizer (DihedralGroup (2 * k)) D) :=
    Nat.card_pos_iff.mpr ⟨⟨1, one_smul _ D⟩, Finite.of_fintype _⟩
  rw [← card_orbit_mul_card_stabilizer hk D, Nat.mul_div_cancel _ hpos]

/-- **Orbit-partition sum identity** for any `DihedralGroup (2 * k)`-invariant finset `S`
(`1 ≤ k`): `S.card` equals the sum of orbit sizes over canonical representatives in `S`. -/
theorem card_invariant_eq_sum_orbit_card (hk : 1 ≤ k) (S : Finset (SignedChordDiagram k))
    (hS : ∀ (g : DihedralGroup (2 * k)) (D : SignedChordDiagram k), D ∈ S → g • D ∈ S) :
    S.card = ∑ D ∈ S.image canonicalForm,
      Nat.card (MulAction.orbit (DihedralGroup (2 * k)) D) := by
  have : NeZero (2 * k) := ⟨by omega⟩; classical
  rw [Finset.card_eq_sum_card_fiberwise (f := canonicalForm) (t := S.image canonicalForm)
    fun D hD ↦ Finset.mem_image_of_mem canonicalForm hD]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  obtain ⟨D₀, hD₀, rfl⟩ := Finset.mem_image.mp hC
  have hCmem : canonicalForm D₀ ∈ S :=
    let ⟨g, hg⟩ := canonicalForm_equiv D₀; hg ▸ hS g D₀ hD₀
  have hset : (S.filter fun D ↦ canonicalForm D = canonicalForm D₀) =
      (MulAction.orbit (DihedralGroup (2 * k)) (canonicalForm D₀)).toFinset := by
    ext D; simp only [Finset.mem_filter, Set.mem_toFinset, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨_, hcf⟩ ↦ (equivalent_iff_canonicalForm_eq _ _).mpr
      (by rw [canonicalForm_idem, hcf]), fun ⟨g, hg⟩ ↦
      hg ▸ ⟨hS g _ hCmem, by rw [canonicalForm_smul, canonicalForm_idem]⟩⟩
  rw [hset, Nat.card_eq_fintype_card, ← Set.toFinset_card]

end SignedChordDiagram

end TauCeti
