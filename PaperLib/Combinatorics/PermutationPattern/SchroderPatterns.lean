module

public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns
public import Mathlib.Combinatorics.Enumerative.Schroder
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Schröder Permutation Pattern Classes

Canonical length-4 patterns of the large Schröder symmetry orbit (`perm1432`, `perm1423`,
`perm2341`, `perm3241`, `perm4123`, `perm4213`), their dihedral identities, 4-index containment
and avoidance characterizations on `PatternPerm` and `Equiv.Perm (Fin n)`, extremal `{1432, 1423}`
and `1432` witnesses, reversal and inverse bijections, the formal power series equations for the
West–Kremer generating tree, and the Gire–Kremer enumeration theorem:
`|S_{n+1}(4123, 4213)| = |S_{n+1}(2341, 3241)| = |S_{n+1}(1432, 1423)| = Nat.largeSchroder n`.

## Main declarations

- `PatternPerm.perm1432`, `perm1423`, `perm2341`, `perm3241`, `perm4123`, `perm4213`, their
  dihedral identities, and 4-index characterizations on `PatternPerm` and `Equiv.Perm (Fin n)`.
- `Equiv.Perm.exists_extremal_perm1432_or_perm1423_witness`,
  `Equiv.Perm.exists_extremal_perm1432_witness`: minimal-gap extremal witnesses.
- `Equiv.Perm.avoids1432And1423Equiv2341And3241`, `Equiv.Perm.avoids2341And3241Equiv4123And4213`:
  explicit reversal and inverse bijections.
- `Nat.schroderTreeCount`, `Nat.largeSchroderSeries`, `Nat.largeSchroderSeries_quadratic_eq`,
  `Nat.largeSchroderSeries_discriminant_eq`, `Nat.coeff_largeSchroderTreeSeries`,
  `Nat.schroderTreeCount_zero_right`, `Nat.largeSchroder_three`..`Nat.largeSchroder_eight`.
- `Equiv.Perm.insertMax`, `Equiv.Perm.deleteMax`, `Equiv.Perm.last123Or213Start`,
  `Equiv.Perm.activeSiteCount`, `Equiv.Perm.insertMax_avoids_perm4123_perm4213_iff`,
  `Equiv.Perm.last123Or213Start_insertMax`, `Equiv.Perm.activeSiteCount_insertMax`,
  `Equiv.Perm.card_avoids_perm4123_perm4213`, `Equiv.Perm.card_avoids_perm2341_perm3241`,
  `Equiv.Perm.card_avoids_perm1432_perm1423`.
-/

@[expose] public section

private lemma not_exists_quad {α : Type*} [LT α] {P : α → α → α → α → Prop} :
    (¬ ∃ i j k l : α, i < j ∧ j < k ∧ k < l ∧ P i j k l) ↔
      ∀ i j k l : α, i < j → j < k → k < l → ¬ P i j k l :=
  ⟨fun h i j k l hij hjk hkl hp ↦ h ⟨i, j, k, l, hij, hjk, hkl, hp⟩,
   fun h ⟨i, j, k, l, hij, hjk, hkl, hp⟩ ↦ h i j k l hij hjk hkl hp⟩

namespace PatternPerm

section SchroderConstants

/-- The permutation `1432` of size `4` (`0 ↦ 0, 1 ↦ 3, 2 ↦ 2, 3 ↦ 1`). -/
def perm1432 : PatternPerm := ofList [1, 4, 3, 2] (by decide) (by decide) (by decide)

/-- The permutation `1423` of size `4` (`0 ↦ 0, 1 ↦ 3, 2 ↦ 1, 3 ↦ 2`). -/
def perm1423 : PatternPerm := ofList [1, 4, 2, 3] (by decide) (by decide) (by decide)

/-- The permutation `2341` of size `4` (`0 ↦ 1, 1 ↦ 2, 2 ↦ 3, 3 ↦ 0`). -/
def perm2341 : PatternPerm := ofList [2, 3, 4, 1] (by decide) (by decide) (by decide)

/-- The permutation `3241` of size `4` (`0 ↦ 2, 1 ↦ 1, 2 ↦ 3, 3 ↦ 0`). -/
def perm3241 : PatternPerm := ofList [3, 2, 4, 1] (by decide) (by decide) (by decide)

/-- The permutation `4123` of size `4` (`0 ↦ 3, 1 ↦ 0, 2 ↦ 1, 3 ↦ 2`). -/
def perm4123 : PatternPerm := ofList [4, 1, 2, 3] (by decide) (by decide) (by decide)

/-- The permutation `4213` of size `4` (`0 ↦ 3, 1 ↦ 1, 2 ↦ 0, 3 ↦ 2`). -/
def perm4213 : PatternPerm := ofList [4, 2, 1, 3] (by decide) (by decide) (by decide)

@[simp, grind =] theorem size_perm1432 : perm1432.size = 4 := rfl

@[simp, grind =] theorem size_perm1423 : perm1423.size = 4 := rfl

@[simp, grind =] theorem size_perm2341 : perm2341.size = 4 := rfl

@[simp, grind =] theorem size_perm3241 : perm3241.size = 4 := rfl

@[simp, grind =] theorem size_perm4123 : perm4123.size = 4 := rfl

@[simp, grind =] theorem size_perm4213 : perm4213.size = 4 := rfl

theorem val_perm_perm1432 (i : Fin 4) :
    (perm1432.perm i).val = ([0, 3, 2, 1] : List ℕ)[i.val] := by fin_cases i <;> rfl

theorem val_perm_perm1423 (i : Fin 4) :
    (perm1423.perm i).val = ([0, 3, 1, 2] : List ℕ)[i.val] := by fin_cases i <;> rfl

theorem val_perm_perm2341 (i : Fin 4) :
    (perm2341.perm i).val = ([1, 2, 3, 0] : List ℕ)[i.val] := by fin_cases i <;> rfl

theorem val_perm_perm3241 (i : Fin 4) :
    (perm3241.perm i).val = ([2, 1, 3, 0] : List ℕ)[i.val] := by fin_cases i <;> rfl

theorem val_perm_perm4123 (i : Fin 4) :
    (perm4123.perm i).val = ([3, 0, 1, 2] : List ℕ)[i.val] := by fin_cases i <;> rfl

theorem val_perm_perm4213 (i : Fin 4) :
    (perm4213.perm i).val = ([3, 1, 0, 2] : List ℕ)[i.val] := by fin_cases i <;> rfl

@[simp, grind =] theorem reverse_perm1432 : perm1432.reverse = perm2341 := by decide

@[simp, grind =] theorem reverse_perm1423 : perm1423.reverse = perm3241 := by decide

@[simp, grind =] theorem reverse_perm2341 : perm2341.reverse = perm1432 := by decide

@[simp, grind =] theorem reverse_perm3241 : perm3241.reverse = perm1423 := by decide

@[simp, grind =] theorem inv_perm2341 : perm2341.inv = perm4123 := by decide

@[simp, grind =] theorem inv_perm3241 : perm3241.inv = perm4213 := by decide

@[simp, grind =] theorem inv_perm4123 : perm4123.inv = perm2341 := by decide

@[simp, grind =] theorem inv_perm4213 : perm4213.inv = perm3241 := by decide

end SchroderConstants

section SchroderIndexCharacterizations

private def pos4 {α : Type*} (i j k l : α) : Fin 4 → α
  | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k | ⟨3, _⟩ => l

private lemma strictMono_fin4_iff {α : Type*} [Preorder α] (f : Fin 4 → α) :
    StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 ∧ f 2 < f 3 := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma le_iff_quad {σ π : PatternPerm} (hsz : σ.size = 4) (a b c d : Fin 4)
    (ha : (σ.perm (a.cast hsz.symm)).val = 0) (hb : (σ.perm (b.cast hsz.symm)).val = 1)
    (hc : (σ.perm (c.cast hsz.symm)).val = 2) (hd : (σ.perm (d.cast hsz.symm)).val = 3) :
    σ ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm (pos4 i j k l a) < π.perm (pos4 i j k l b) ∧
      π.perm (pos4 i j k l b) < π.perm (pos4 i j k l c) ∧
      π.perm (pos4 i j k l c) < π.perm (pos4 i j k l d) := by
  cases σ with
  | mk m hm p =>
    dsimp only at hsz ha hb hc hd; subst hsz
    have ha' : p a = 0 := Fin.ext ha; have hb' : p b = 1 := Fin.ext hb
    have hc' : p c = 2 := Fin.ext hc; have hd' : p d = 3 := Fin.ext hd
    have h0 : p.symm 0 = a := (Equiv.symm_apply_eq p).mpr ha'.symm
    have h1 : p.symm 1 = b := (Equiv.symm_apply_eq p).mpr hb'.symm
    have h2 : p.symm 2 = c := (Equiv.symm_apply_eq p).mpr hc'.symm
    have h3 : p.symm 3 = d := (Equiv.symm_apply_eq p).mpr hd'.symm
    rw [le_iff_nonempty_embedding]
    constructor
    · rintro ⟨f⟩
      have hpos : ∀ t : Fin 4, pos4 (f 0) (f 1) (f 2) (f 3) t = f t := fun t ↦ by
        fin_cases t <;> rfl
      refine ⟨f 0, f 1, f 2, f 3, f.strictMono (by decide : (0 : Fin 4) < 1),
        f.strictMono (by decide : (1 : Fin 4) < 2), f.strictMono (by decide : (2 : Fin 4) < 3),
        ?_, ?_, ?_⟩
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p a < p b; rw [ha', hb']; decide
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p b < p c; rw [hb', hc']; decide
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p c < p d; rw [hc', hd']; decide
    · rintro ⟨i, j, k, l, hij, hjk, hkl, hab, hbc, hcd⟩
      have hsm : StrictMono (fun x : Fin 4 ↦ π.perm (pos4 i j k l (p.symm x))) :=
        (strictMono_fin4_iff _).mpr
          ⟨by simpa [h0, h1] using hab, by simpa [h1, h2] using hbc, by simpa [h2, h3] using hcd⟩
      refine ⟨⟨OrderEmbedding.ofStrictMono (pos4 i j k l)
          ((strictMono_fin4_iff (pos4 i j k l)).mpr ⟨hij, hjk, hkl⟩),
        (isOrderIsomorphic_def _ _).mpr fun u v ↦ ?_⟩⟩
      simpa only [OrderEmbedding.coe_ofStrictMono, Equiv.symm_apply_apply] using
        hsm.lt_iff_lt (a := p u) (b := p v)

theorem perm1432_le_iff (π : PatternPerm) :
    perm1432 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm i < π.perm l ∧ π.perm l < π.perm k ∧ π.perm k < π.perm j :=
  le_iff_quad size_perm1432 0 3 2 1 rfl rfl rfl rfl

theorem avoids_perm1432_iff (π : PatternPerm) :
    π.Avoids perm1432 ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm i < π.perm l ∧ π.perm l < π.perm k ∧ π.perm k < π.perm j) :=
  (avoids_iff.trans (perm1432_le_iff π).not).trans not_exists_quad

theorem perm1423_le_iff (π : PatternPerm) :
    perm1423 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm i < π.perm k ∧ π.perm k < π.perm l ∧ π.perm l < π.perm j :=
  le_iff_quad size_perm1423 0 2 3 1 rfl rfl rfl rfl

theorem avoids_perm1423_iff (π : PatternPerm) :
    π.Avoids perm1423 ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm i < π.perm k ∧ π.perm k < π.perm l ∧ π.perm l < π.perm j) :=
  (avoids_iff.trans (perm1423_le_iff π).not).trans not_exists_quad

theorem perm2341_le_iff (π : PatternPerm) :
    perm2341 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm l < π.perm i ∧ π.perm i < π.perm j ∧ π.perm j < π.perm k :=
  le_iff_quad size_perm2341 3 0 1 2 rfl rfl rfl rfl

theorem avoids_perm2341_iff (π : PatternPerm) :
    π.Avoids perm2341 ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm l < π.perm i ∧ π.perm i < π.perm j ∧ π.perm j < π.perm k) :=
  (avoids_iff.trans (perm2341_le_iff π).not).trans not_exists_quad

theorem perm3241_le_iff (π : PatternPerm) :
    perm3241 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm l < π.perm j ∧ π.perm j < π.perm i ∧ π.perm i < π.perm k :=
  le_iff_quad size_perm3241 3 1 0 2 rfl rfl rfl rfl

theorem avoids_perm3241_iff (π : PatternPerm) :
    π.Avoids perm3241 ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm l < π.perm j ∧ π.perm j < π.perm i ∧ π.perm i < π.perm k) :=
  (avoids_iff.trans (perm3241_le_iff π).not).trans not_exists_quad

theorem perm4123_le_iff (π : PatternPerm) :
    perm4123 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm j < π.perm k ∧ π.perm k < π.perm l ∧ π.perm l < π.perm i :=
  le_iff_quad size_perm4123 1 2 3 0 rfl rfl rfl rfl

theorem avoids_perm4123_iff (π : PatternPerm) :
    π.Avoids perm4123 ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm j < π.perm k ∧ π.perm k < π.perm l ∧ π.perm l < π.perm i) :=
  (avoids_iff.trans (perm4123_le_iff π).not).trans not_exists_quad

theorem perm4213_le_iff (π : PatternPerm) :
    perm4213 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm k < π.perm j ∧ π.perm j < π.perm l ∧ π.perm l < π.perm i :=
  le_iff_quad size_perm4213 2 1 3 0 rfl rfl rfl rfl

theorem avoids_perm4213_iff (π : PatternPerm) :
    π.Avoids perm4213 ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm k < π.perm j ∧ π.perm j < π.perm l ∧ π.perm l < π.perm i) :=
  (avoids_iff.trans (perm4213_le_iff π).not).trans not_exists_quad

/-- `π` contains `1432` or `1423` iff there exist `i < j < k < l` with
`π(i) < π(k)`, `π(i) < π(l)`, `π(k) < π(j)`, and `π(l) < π(j)`. -/
theorem perm1432_le_or_perm1423_le_iff (π : PatternPerm) :
    perm1432 ≤ π ∨ perm1423 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm i < π.perm k ∧ π.perm i < π.perm l ∧ π.perm k < π.perm j ∧ π.perm l < π.perm j := by
  rw [perm1432_le_iff, perm1423_le_iff]
  constructor
  · rintro (⟨i, j, k, l, hij, hjk, hkl, hil, hlk, hkj⟩ |
      ⟨i, j, k, l, hij, hjk, hkl, hik, hkl', hlj⟩)
    · exact ⟨i, j, k, l, hij, hjk, hkl, hil.trans hlk, hil, hkj, hlk.trans hkj⟩
    · exact ⟨i, j, k, l, hij, hjk, hkl, hik, hik.trans hkl', hkl'.trans hlj, hlj⟩
  · rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hil, hkj, hlj⟩
    rcases lt_or_gt_of_ne (fun h ↦ hkl.ne (π.perm.injective h)) with hlt | hgt
    · exact Or.inr ⟨i, j, k, l, hij, hjk, hkl, hik, hlt, hlj⟩
    · exact Or.inl ⟨i, j, k, l, hij, hjk, hkl, hil, hgt, hkj⟩

theorem avoids_perm1432_and_perm1423_iff (π : PatternPerm) :
    (π.Avoids perm1432 ∧ π.Avoids perm1423) ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm i < π.perm k ∧ π.perm i < π.perm l ∧
          π.perm k < π.perm j ∧ π.perm l < π.perm j) := by
  rw [avoids_iff, avoids_iff, ← not_or, perm1432_le_or_perm1423_le_iff]; exact not_exists_quad

/-- `π` contains `4123` or `4213` iff there exist `i < j < k < l` with
`π(j) < π(l)`, `π(k) < π(l)`, and `π(l) < π(i)`. -/
theorem perm4123_le_or_perm4213_le_iff (π : PatternPerm) :
    perm4123 ≤ π ∨ perm4213 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm j < π.perm l ∧ π.perm k < π.perm l ∧ π.perm l < π.perm i := by
  rw [perm4123_le_iff, perm4213_le_iff]
  constructor
  · rintro (⟨i, j, k, l, hij, hjk, hkl, hjk', hkl', hli⟩ |
      ⟨i, j, k, l, hij, hjk, hkl, hkj', hjl', hli⟩)
    · exact ⟨i, j, k, l, hij, hjk, hkl, hjk'.trans hkl', hkl', hli⟩
    · exact ⟨i, j, k, l, hij, hjk, hkl, hjl', hkj'.trans hjl', hli⟩
  · rintro ⟨i, j, k, l, hij, hjk, hkl, hjl, hkl', hli⟩
    rcases lt_or_gt_of_ne (fun h ↦ hjk.ne (π.perm.injective h)) with hlt | hgt
    · exact Or.inl ⟨i, j, k, l, hij, hjk, hkl, hlt, hkl', hli⟩
    · exact Or.inr ⟨i, j, k, l, hij, hjk, hkl, hgt, hjl, hli⟩

theorem avoids_perm4123_and_perm4213_iff (π : PatternPerm) :
    (π.Avoids perm4123 ∧ π.Avoids perm4213) ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm j < π.perm l ∧ π.perm k < π.perm l ∧ π.perm l < π.perm i) := by
  rw [avoids_iff, avoids_iff, ← not_or, perm4123_le_or_perm4213_le_iff]; exact not_exists_quad

end SchroderIndexCharacterizations

end PatternPerm

namespace Equiv.Perm

open PatternPerm

section SchroderIndexCharacterizations

private lemma containsPattern_lift_exists {n : ℕ} {ω : Perm (Fin n)} {π : PatternPerm}
    {P : Fin n → Prop} (hpos : ∀ hn : 0 < n, π ≤ ofPerm hn ω ↔ ∃ i, P i) :
    ω.ContainsPattern π ↔ ∃ i, P i := by
  by_cases hn : 0 < n
  · rw [containsPattern_iff_le_ofPerm hn, hpos hn]
  · exact ⟨fun ⟨h, _⟩ ↦ absurd h hn, fun ⟨i, _⟩ ↦ absurd ((Nat.zero_le _).trans_lt i.isLt) hn⟩

private lemma containsPattern_or_lift_exists {n : ℕ} {ω : Perm (Fin n)} {π₁ π₂ : PatternPerm}
    {P : Fin n → Prop}
    (hpos : ∀ hn : 0 < n, π₁ ≤ ofPerm hn ω ∨ π₂ ≤ ofPerm hn ω ↔ ∃ i, P i) :
    ω.ContainsPattern π₁ ∨ ω.ContainsPattern π₂ ↔ ∃ i, P i := by
  by_cases hn : 0 < n
  · rw [containsPattern_iff_le_ofPerm hn, containsPattern_iff_le_ofPerm hn, hpos hn]
  · exact ⟨fun h ↦ h.elim (fun ⟨h', _⟩ ↦ absurd h' hn) (fun ⟨h', _⟩ ↦ absurd h' hn),
      fun ⟨i, _⟩ ↦ absurd ((Nat.zero_le _).trans_lt i.isLt) hn⟩

theorem containsPattern_perm1432_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm1432 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω i < ω l ∧ ω l < ω k ∧ ω k < ω j :=
  containsPattern_lift_exists fun hn ↦ perm1432_le_iff (ofPerm hn ω)

theorem avoidsPattern_perm1432_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm1432 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω i < ω l ∧ ω l < ω k ∧ ω k < ω j) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm1432_iff ω).not.trans not_exists_quad)

theorem containsPattern_perm1423_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm1423 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω i < ω k ∧ ω k < ω l ∧ ω l < ω j :=
  containsPattern_lift_exists fun hn ↦ perm1423_le_iff (ofPerm hn ω)

theorem avoidsPattern_perm1423_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm1423 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω i < ω k ∧ ω k < ω l ∧ ω l < ω j) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm1423_iff ω).not.trans not_exists_quad)

theorem containsPattern_perm2341_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm2341 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω l < ω i ∧ ω i < ω j ∧ ω j < ω k :=
  containsPattern_lift_exists fun hn ↦ perm2341_le_iff (ofPerm hn ω)

theorem avoidsPattern_perm2341_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm2341 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω l < ω i ∧ ω i < ω j ∧ ω j < ω k) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm2341_iff ω).not.trans not_exists_quad)

theorem containsPattern_perm3241_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm3241 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω l < ω j ∧ ω j < ω i ∧ ω i < ω k :=
  containsPattern_lift_exists fun hn ↦ perm3241_le_iff (ofPerm hn ω)

theorem avoidsPattern_perm3241_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm3241 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω l < ω j ∧ ω j < ω i ∧ ω i < ω k) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm3241_iff ω).not.trans not_exists_quad)

theorem containsPattern_perm4123_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm4123 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω j < ω k ∧ ω k < ω l ∧ ω l < ω i :=
  containsPattern_lift_exists fun hn ↦ perm4123_le_iff (ofPerm hn ω)

theorem avoidsPattern_perm4123_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm4123 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω j < ω k ∧ ω k < ω l ∧ ω l < ω i) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm4123_iff ω).not.trans not_exists_quad)

theorem containsPattern_perm4213_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm4213 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω k < ω j ∧ ω j < ω l ∧ ω l < ω i :=
  containsPattern_lift_exists fun hn ↦ perm4213_le_iff (ofPerm hn ω)

theorem avoidsPattern_perm4213_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm4213 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω k < ω j ∧ ω j < ω l ∧ ω l < ω i) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm4213_iff ω).not.trans not_exists_quad)

theorem containsPattern_perm1432_or_perm1423_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm1432 ∨ ω.ContainsPattern perm1423 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧
        ω i < ω k ∧ ω i < ω l ∧ ω k < ω j ∧ ω l < ω j :=
  containsPattern_or_lift_exists fun hn ↦ perm1432_le_or_perm1423_le_iff (ofPerm hn ω)

theorem avoidsPattern_perm1432_and_perm1423_iff {n : ℕ} (ω : Perm (Fin n)) :
    (ω.AvoidsPattern perm1432 ∧ ω.AvoidsPattern perm1423) ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l →
        ¬ (ω i < ω k ∧ ω i < ω l ∧ ω k < ω j ∧ ω l < ω j) := by
  rw [avoidsPattern_iff, avoidsPattern_iff, ← not_or, containsPattern_perm1432_or_perm1423_iff]
  exact not_exists_quad

theorem containsPattern_perm4123_or_perm4213_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm4123 ∨ ω.ContainsPattern perm4213 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω j < ω l ∧ ω k < ω l ∧ ω l < ω i :=
  containsPattern_or_lift_exists fun hn ↦ perm4123_le_or_perm4213_le_iff (ofPerm hn ω)

theorem avoidsPattern_perm4123_and_perm4213_iff {n : ℕ} (ω : Perm (Fin n)) :
    (ω.AvoidsPattern perm4123 ∧ ω.AvoidsPattern perm4213) ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω j < ω l ∧ ω k < ω l ∧ ω l < ω i) := by
  rw [avoidsPattern_iff, avoidsPattern_iff, ← not_or, containsPattern_perm4123_or_perm4213_iff]
  exact not_exists_quad

end SchroderIndexCharacterizations

section ExtremalWitnesses

private lemma exists_min_gap_pair {n : ℕ} (w : Perm (Fin n)) {p q i₁ k₁ : Fin n}
    (hpq : p < q) (hik : i₁ < k₁) (hkp : k₁ < p)
    (hi₁ : w i₁ < min (w p) (w q)) (hk₁ : max (w p) (w q) < w k₁) :
    ∃ i₀ k₀ : Fin n, i₀ < k₀ ∧ k₀ < p ∧ w i₀ < min (w p) (w q) ∧ max (w p) (w q) < w k₀ ∧
      ∀ i, i₀ < i → i < k₀ → min (w p) (w q) < w i ∧ w i < max (w p) (w q) := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun xy ↦
    xy.1 < xy.2 ∧ xy.2 < p ∧ w xy.1 < min (w p) (w q) ∧ max (w p) (w q) < w xy.2
  have hne : S.Nonempty := ⟨(i₁, k₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hkp, hi₁, hk₁⟩⟩
  obtain ⟨⟨i₀, k₀⟩, hmem, hmin⟩ := S.exists_min_image (fun xy ↦ xy.2.val - xy.1.val) hne
  rcases Finset.mem_filter.mp hmem with ⟨_, hi₀k₀, hk₀p, hi₀, hk₀⟩
  refine ⟨i₀, k₀, hi₀k₀, hk₀p, hi₀, hk₀, fun i hi₀i hik₀ ↦ ?_⟩
  have hne_p : w i ≠ w p := fun h ↦ (hik₀.trans hk₀p).ne (w.injective h)
  have hne_q : w i ≠ w q := fun h ↦ ((hik₀.trans hk₀p).trans hpq).ne (w.injective h)
  have hne_min : w i ≠ min (w p) (w q) := (le_total (w p) (w q)).elim
    (fun h ↦ by simpa [min_eq_left h] using hne_p) (fun h ↦ by simpa [min_eq_right h] using hne_q)
  have hne_max : w i ≠ max (w p) (w q) := (le_total (w p) (w q)).elim
    (fun h ↦ by simpa [max_eq_right h] using hne_q) (fun h ↦ by simpa [max_eq_left h] using hne_p)
  have hi_lt : i₀.val < i.val := hi₀i; have hk_lt : i.val < k₀.val := hik₀
  refine ⟨(lt_or_gt_of_ne hne_min).elim (fun hlt ↦ ?_) id,
    (lt_or_gt_of_ne hne_max).elim id (fun hgt ↦ ?_)⟩
  · have : k₀.val - i₀.val ≤ k₀.val - i.val :=
      hmin (i, k₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik₀, hk₀p, hlt, hk₀⟩)
    omega
  · have : k₀.val - i₀.val ≤ i.val - i₀.val :=
      hmin (i₀, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀i, hik₀.trans hk₀p, hi₀, hgt⟩)
    omega

/-- Any permutation containing `1432` or `1423` admits an extremal occurrence `i₀ < k₀ < p₀ < q₀`
whose intermediate entries between `i₀` and `k₀` lie strictly between `min (w p₀) (w q₀)` and
`max (w p₀) (w q₀)`. -/
theorem exists_extremal_perm1432_or_perm1423_witness {n : ℕ} {w : Perm (Fin n)}
    (h : w.ContainsPattern perm1432 ∨ w.ContainsPattern perm1423) :
    ∃ i₀ k₀ p₀ q₀ : Fin n, i₀ < k₀ ∧ k₀ < p₀ ∧ p₀ < q₀ ∧
      w i₀ < min (w p₀) (w q₀) ∧ max (w p₀) (w q₀) < w k₀ ∧
      ∀ i, i₀ < i → i < k₀ → min (w p₀) (w q₀) < w i ∧ w i < max (w p₀) (w q₀) := by
  obtain ⟨i₁, k₁, p₀, q₀, hik, hkp, hpq, hip, hiq, hpk, hqk⟩ :=
    (containsPattern_perm1432_or_perm1423_iff w).mp h
  obtain ⟨i₀, k₀, hi₀k₀, hk₀p, hi₀, hk₀, hmid⟩ :=
    exists_min_gap_pair w hpq hik hkp (lt_min hip hiq) (max_lt hpk hqk)
  exact ⟨i₀, k₀, p₀, q₀, hi₀k₀, hk₀p, hpq, hi₀, hk₀, hmid⟩

/-- Any permutation containing `1432` admits an extremal occurrence `i₀ < k₀ < p₀ < q₀` with
`w i₀ < w q₀ < w p₀ < w k₀` whose intermediate entries lie strictly between `w q₀` and `w p₀`. -/
theorem exists_extremal_perm1432_witness {n : ℕ} {w : Perm (Fin n)}
    (h : w.ContainsPattern perm1432) :
    ∃ i₀ k₀ p₀ q₀ : Fin n, i₀ < k₀ ∧ k₀ < p₀ ∧ p₀ < q₀ ∧
      w i₀ < w q₀ ∧ w q₀ < w p₀ ∧ w p₀ < w k₀ ∧
      ∀ i, i₀ < i → i < k₀ → w q₀ < w i ∧ w i < w p₀ := by
  obtain ⟨i₁, k₁, p₀, q₀, hik, hkp, hpq, hiq, hqp, hpk⟩ := (containsPattern_perm1432_iff w).mp h
  have hmin : min (w p₀) (w q₀) = w q₀ := min_eq_right hqp.le
  have hmax : max (w p₀) (w q₀) = w p₀ := max_eq_left hqp.le
  obtain ⟨i₀, k₀, hi₀k₀, hk₀p, hi₀, hk₀, hmid⟩ :=
    exists_min_gap_pair w hpq hik hkp (hmin.symm ▸ hiq) (hmax.symm ▸ hpk)
  rw [hmin] at hi₀ hmid; rw [hmax] at hk₀ hmid
  exact ⟨i₀, k₀, p₀, q₀, hi₀k₀, hk₀p, hpq, hi₀, hqp, hk₀, hmid⟩

end ExtremalWitnesses

section SymmetryEquivs

/-- Reversal (`w ↦ w * Fin.revPerm`) gives a bijection between `(1432, 1423)`-avoiding and
`(2341, 3241)`-avoiding permutations of `Fin n`. -/
def avoids1432And1423Equiv2341And3241 (n : ℕ) :
    {w : Perm (Fin n) // w.AvoidsPattern perm1432 ∧ w.AvoidsPattern perm1423} ≃
      {w : Perm (Fin n) // w.AvoidsPattern perm2341 ∧ w.AvoidsPattern perm3241} where
  toFun w := ⟨w.val * Fin.revPerm, by
    rw [avoidsPattern_mul_revPerm_iff, avoidsPattern_mul_revPerm_iff,
      reverse_perm2341, reverse_perm3241]; exact w.property⟩
  invFun w := ⟨w.val * Fin.revPerm, by
    rw [avoidsPattern_mul_revPerm_iff, avoidsPattern_mul_revPerm_iff,
      reverse_perm1432, reverse_perm1423]; exact w.property⟩
  left_inv w := Subtype.ext (by ext i; simp [Fin.revPerm_apply])
  right_inv w := Subtype.ext (by ext i; simp [Fin.revPerm_apply])

@[simp, grind =] theorem coe_avoids1432And1423Equiv2341And3241 (n : ℕ)
    (w : {w : Perm (Fin n) // w.AvoidsPattern perm1432 ∧ w.AvoidsPattern perm1423}) :
    ((avoids1432And1423Equiv2341And3241 n w : Perm (Fin n))) = w.val * Fin.revPerm := rfl

@[simp, grind =] theorem coe_avoids1432And1423Equiv2341And3241_symm (n : ℕ)
    (w : {w : Perm (Fin n) // w.AvoidsPattern perm2341 ∧ w.AvoidsPattern perm3241}) :
    (((avoids1432And1423Equiv2341And3241 n).symm w : Perm (Fin n))) = w.val * Fin.revPerm := rfl

/-- Inversion (`w ↦ w⁻¹`) gives a bijection between `(2341, 3241)`-avoiding and
`(4123, 4213)`-avoiding permutations of `Fin n`. -/
def avoids2341And3241Equiv4123And4213 (n : ℕ) :
    {w : Perm (Fin n) // w.AvoidsPattern perm2341 ∧ w.AvoidsPattern perm3241} ≃
      {w : Perm (Fin n) // w.AvoidsPattern perm4123 ∧ w.AvoidsPattern perm4213} where
  toFun w := ⟨w.val⁻¹, by
    rw [avoidsPattern_inv_iff, avoidsPattern_inv_iff, inv_perm4123, inv_perm4213]; exact w.property⟩
  invFun w := ⟨w.val⁻¹, by
    rw [avoidsPattern_inv_iff, avoidsPattern_inv_iff, inv_perm2341, inv_perm3241]; exact w.property⟩
  left_inv w := Subtype.ext (inv_inv w.val)
  right_inv w := Subtype.ext (inv_inv w.val)

@[simp, grind =] theorem coe_avoids2341And3241Equiv4123And4213 (n : ℕ)
    (w : {w : Perm (Fin n) // w.AvoidsPattern perm2341 ∧ w.AvoidsPattern perm3241}) :
    ((avoids2341And3241Equiv4123And4213 n w : Perm (Fin n))) = w.val⁻¹ := rfl

@[simp, grind =] theorem coe_avoids2341And3241Equiv4123And4213_symm (n : ℕ)
    (w : {w : Perm (Fin n) // w.AvoidsPattern perm4123 ∧ w.AvoidsPattern perm4213}) :
    (((avoids2341And3241Equiv4123And4213 n).symm w : Perm (Fin n))) = w.val⁻¹ := rfl

/-- `(1432, 1423)`-avoiding and `(2341, 3241)`-avoiding permutations of `Fin n` are equinumerous. -/
theorem card_avoids_perm1432_perm1423_eq_card_avoids_perm2341_perm3241 (n : ℕ) :
    (Finset.univ.filter fun w : Perm (Fin n) ↦
        w.AvoidsPattern perm1432 ∧ w.AvoidsPattern perm1423).card =
      (Finset.univ.filter fun w : Perm (Fin n) ↦
        w.AvoidsPattern perm2341 ∧ w.AvoidsPattern perm3241).card := by
  simpa only [Fintype.card_subtype] using Fintype.card_congr (avoids1432And1423Equiv2341And3241 n)

/-- `(2341, 3241)`-avoiding and `(4123, 4213)`-avoiding permutations of `Fin n` are equinumerous. -/
theorem card_avoids_perm2341_perm3241_eq_card_avoids_perm4123_perm4213 (n : ℕ) :
    (Finset.univ.filter fun w : Perm (Fin n) ↦
        w.AvoidsPattern perm2341 ∧ w.AvoidsPattern perm3241).card =
      (Finset.univ.filter fun w : Perm (Fin n) ↦
        w.AvoidsPattern perm4123 ∧ w.AvoidsPattern perm4213).card := by
  simpa only [Fintype.card_subtype] using Fintype.card_congr (avoids2341And3241Equiv4123And4213 n)

end SymmetryEquivs

end Equiv.Perm

namespace Nat

section SchroderGeneratingSeries

/-- The descendant count at depth `d` from a node of excess label `m = activeSiteCount - 2` in
the West–Kremer generating tree `(m + 2) → (m + 3), (m + 3), (m + 2), ..., 3`. -/
def schroderTreeCount : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, m => 2 * schroderTreeCount d (m + 1) + ∑ j ∈ Finset.Icc 1 m, schroderTreeCount d j

@[simp, grind =] theorem schroderTreeCount_zero (m : ℕ) : schroderTreeCount 0 m = 1 := rfl

theorem schroderTreeCount_succ (d m : ℕ) :
    schroderTreeCount (d + 1) m =
      2 * schroderTreeCount d (m + 1) + ∑ j ∈ Finset.Icc 1 m, schroderTreeCount d j := rfl

/-- The ordinary generating series `R(X) = ∑_{n ≥ 0} largeSchroder n · X^n` over `ℚ`. -/
noncomputable def largeSchroderSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (Nat.largeSchroder n : ℚ)

@[simp] theorem coeff_largeSchroderSeries (n : ℕ) :
    PowerSeries.coeff n largeSchroderSeries = (Nat.largeSchroder n : ℚ) :=
  PowerSeries.coeff_mk n _

private lemma largeSchroder_succ_range (n : ℕ) :
    Nat.largeSchroder (n + 1) =
      Nat.largeSchroder n + ∑ i ∈ Finset.range (n + 1),
        Nat.largeSchroder i * Nat.largeSchroder (n - i) := by
  rw [Nat.largeSchroder_succ, ← Nat.Iio_eq_range, Finset.Iio_add_one_eq_Iic]

/-- The large Schröder generating series satisfies `X R^2 - (1 - X) R + 1 = 0`. -/
theorem largeSchroderSeries_quadratic_eq :
    PowerSeries.X * largeSchroderSeries ^ 2 -
      (1 - PowerSeries.X) * largeSchroderSeries + 1 = 0 := by
  have hrec : largeSchroderSeries =
      1 + PowerSeries.X * largeSchroderSeries + PowerSeries.X * largeSchroderSeries ^ 2 := by
    ext n; cases n with
    | zero => simp
    | succ n =>
      rw [map_add, map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [coeff_largeSchroderSeries, largeSchroder_succ_range, Nat.cast_add, Nat.cast_sum,
        Nat.cast_mul]
  linear_combination -hrec

/-- Discriminant identity `(1 - X - 2 X R)^2 = 1 - 6 X + X^2` for `largeSchroderSeries`. -/
theorem largeSchroderSeries_discriminant_eq :
    (1 - PowerSeries.X - 2 * PowerSeries.X * largeSchroderSeries) ^ 2 =
      1 - 6 * PowerSeries.X + PowerSeries.X ^ 2 := by
  linear_combination 4 * PowerSeries.X * largeSchroderSeries_quadratic_eq

private lemma largeSchroderTreeSeries_rec (m : ℕ) :
    let R := largeSchroderSeries; let Q := (R + 1) * PowerSeries.C (1 / 2 : ℚ)
    R * Q ^ m =
      1 + PowerSeries.X * (2 * (R * Q ^ (m + 1)) + ∑ j ∈ Finset.Icc 1 m, R * Q ^ j) := by
  intro R Q
  have hc2 : (2 : PowerSeries ℚ) * PowerSeries.C (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
  have h2Q : (2 : PowerSeries ℚ) * Q = R + 1 := by
    change (2 : PowerSeries ℚ) * ((R + 1) * PowerSeries.C (1 / 2 : ℚ)) = R + 1
    rw [mul_left_comm, hc2, mul_one]
  have hq : PowerSeries.X * R ^ 2 - (1 - PowerSeries.X) * R + 1 = 0 :=
    largeSchroderSeries_quadratic_eq
  have hQstep : PowerSeries.X * R * Q = Q - 1 := by
    have h2 : (2 : PowerSeries ℚ) * (PowerSeries.X * R * Q - (Q - 1)) = 0 := by
      linear_combination (PowerSeries.X * R - 1) * h2Q + hq
    have hmul := congrArg (PowerSeries.C (1 / 2 : ℚ) * ·) h2
    rw [mul_zero, ← mul_assoc, mul_comm (PowerSeries.C (1 / 2 : ℚ)), hc2, one_mul] at hmul
    exact sub_eq_zero.mp hmul
  induction m with
  | zero =>
    rw [pow_zero, mul_one, zero_add, pow_one, Finset.Icc_eq_empty (by decide), Finset.sum_empty,
      add_zero]
    linear_combination -PowerSeries.X * R * h2Q - hq
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m)]
    have h2m : 2 * (R * Q ^ (m + 2)) - R * Q ^ (m + 1) = R ^ 2 * Q ^ (m + 1) := by
      linear_combination R * Q ^ (m + 1) * h2Q
    have hdiff : R * Q ^ (m + 1) - R * Q ^ m =
        PowerSeries.X * (2 * (R * Q ^ (m + 2)) - R * Q ^ (m + 1)) := by
      rw [h2m]; linear_combination -R * Q ^ m * hQstep
    linear_combination ih + hdiff

/-- Coefficient identity for the generating-tree family `H_m(X) = R(X) ((R(X) + 1) / 2)^m`. -/
theorem coeff_largeSchroderTreeSeries (d m : ℕ) :
    (schroderTreeCount d m : ℚ) =
      PowerSeries.coeff d
        (largeSchroderSeries * ((largeSchroderSeries + 1) * PowerSeries.C (1 / 2 : ℚ)) ^ m) := by
  induction d generalizing m with
  | zero =>
    simp only [schroderTreeCount_zero, Nat.cast_one, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, map_pow, map_add, map_one, PowerSeries.constantCoeff_C]
    have hR0 : PowerSeries.constantCoeff largeSchroderSeries = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_largeSchroderSeries]; simp
    rw [hR0]; norm_num
  | succ d ih =>
    rw [largeSchroderTreeSeries_rec m, map_add, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero d), zero_add, PowerSeries.coeff_succ_X_mul, map_add,
      two_mul, map_add, map_sum, ← two_mul, schroderTreeCount_succ, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_sum, ih (m + 1)]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ ih j

/-- At the root (`m = 0`), the generating-tree count at depth `d` equals `Nat.largeSchroder d`. -/
theorem schroderTreeCount_zero_right (d : ℕ) : schroderTreeCount d 0 = Nat.largeSchroder d := by
  have h := coeff_largeSchroderTreeSeries d 0
  simp only [pow_zero, mul_one, coeff_largeSchroderSeries] at h; exact Nat.cast_injective h

theorem largeSchroder_three : Nat.largeSchroder 3 = 22 := by
  rw [largeSchroder_succ_range]; simp [Finset.sum_range_succ]

theorem largeSchroder_four : Nat.largeSchroder 4 = 90 := by
  rw [largeSchroder_succ_range]; simp [Finset.sum_range_succ, largeSchroder_three]

theorem largeSchroder_five : Nat.largeSchroder 5 = 394 := by
  rw [largeSchroder_succ_range]
  simp [Finset.sum_range_succ, largeSchroder_three, largeSchroder_four]

theorem largeSchroder_six : Nat.largeSchroder 6 = 1806 := by
  rw [largeSchroder_succ_range]
  simp [Finset.sum_range_succ, largeSchroder_three, largeSchroder_four, largeSchroder_five]

theorem largeSchroder_seven : Nat.largeSchroder 7 = 8558 := by
  rw [largeSchroder_succ_range]
  simp [Finset.sum_range_succ, largeSchroder_three, largeSchroder_four, largeSchroder_five,
    largeSchroder_six]

theorem largeSchroder_eight : Nat.largeSchroder 8 = 41586 := by
  rw [largeSchroder_succ_range]
  simp [Finset.sum_range_succ, largeSchroder_three, largeSchroder_four, largeSchroder_five,
    largeSchroder_six, largeSchroder_seven]

end SchroderGeneratingSeries

end Nat

namespace Equiv.Perm

open PatternPerm

section GeneratingTree

/-- Insert `Fin.last n` at position `j : Fin (n + 1)` into `w : Perm (Fin n)`. -/
def insertMax {n : ℕ} (w : Perm (Fin n)) (j : Fin (n + 1)) : Perm (Fin (n + 1)) where
  toFun := j.succAboveCases (Fin.last n) fun i ↦ (w i).castSucc
  invFun := Fin.lastCases j fun v ↦ j.succAbove (w.symm v)
  left_inv x := Fin.succAboveCases j (by simp) (fun i ↦ by simp) x
  right_inv y := Fin.lastCases (by simp) (fun v ↦ by simp) y

@[simp, grind =] theorem insertMax_apply_self {n : ℕ} (w : Perm (Fin n)) (j : Fin (n + 1)) :
    insertMax w j j = Fin.last n := by simp [insertMax]

@[simp, grind =] theorem insertMax_apply_succAbove {n : ℕ} (w : Perm (Fin n)) (j : Fin (n + 1))
    (i : Fin n) : insertMax w j (j.succAbove i) = (w i).castSucc := by simp [insertMax]

@[simp, grind =] theorem insertMax_symm_last {n : ℕ} (w : Perm (Fin n)) (j : Fin (n + 1)) :
    (insertMax w j).symm (Fin.last n) = j := by simp [insertMax]

@[simp, grind =] theorem insertMax_symm_castSucc {n : ℕ} (w : Perm (Fin n)) (j : Fin (n + 1))
    (v : Fin n) : (insertMax w j).symm v.castSucc = j.succAbove (w.symm v) := by simp [insertMax]

/-- Delete the maximum value `Fin.last n` from `u : Perm (Fin (n + 1))`. -/
def deleteMax {n : ℕ} (u : Perm (Fin (n + 1))) : Perm (Fin n) :=
  let j := u.symm (Fin.last n)
  have hne_last : ∀ i : Fin n, u (j.succAbove i) ≠ Fin.last n := fun i h ↦
    j.succAbove_ne i (u.injective (h.trans (u.apply_symm_apply _).symm))
  have hne_j : ∀ v : Fin n, u.symm v.castSucc ≠ j := fun v h ↦
    Fin.castSucc_ne_last v (u.symm.injective h)
  { toFun := fun i ↦ (u (j.succAbove i)).castPred (hne_last i)
    invFun := fun v ↦ (finSuccAboveEquiv j).symm ⟨u.symm v.castSucc, hne_j v⟩
    left_inv := fun i ↦ by
      apply (finSuccAboveEquiv j).injective; ext
      simp only [Equiv.apply_symm_apply, finSuccAboveEquiv_apply, Fin.castSucc_castPred,
        Equiv.symm_apply_apply]
    right_inv := fun v ↦ by
      apply Fin.castSucc_injective
      have hs : j.succAbove ((finSuccAboveEquiv j).symm ⟨u.symm v.castSucc, hne_j v⟩) =
          u.symm v.castSucc :=
        congrArg Subtype.val ((finSuccAboveEquiv j).apply_symm_apply ⟨u.symm v.castSucc, hne_j v⟩)
      simp only [Fin.castSucc_castPred, hs, Equiv.apply_symm_apply] }

@[simp, grind =] theorem castSucc_deleteMax {n : ℕ} (u : Perm (Fin (n + 1))) (i : Fin n) :
    (deleteMax u i).castSucc = u ((u.symm (Fin.last n)).succAbove i) := by simp [deleteMax]

@[simp, grind =] theorem deleteMax_insertMax {n : ℕ} (w : Perm (Fin n)) (j : Fin (n + 1)) :
    deleteMax (insertMax w j) = w := by
  ext i; have h := castSucc_deleteMax (insertMax w j) i
  rw [insertMax_symm_last, insertMax_apply_succAbove] at h
  exact congrArg Fin.val (Fin.castSucc_injective _ h)

@[simp, grind =] theorem insertMax_deleteMax {n : ℕ} (u : Perm (Fin (n + 1))) :
    insertMax (deleteMax u) (u.symm (Fin.last n)) = u := by
  ext x; refine Fin.succAboveCases (u.symm (Fin.last n)) ?_ (fun i ↦ ?_) x
  · rw [insertMax_apply_self, Equiv.apply_symm_apply]
  · rw [insertMax_apply_succAbove, castSucc_deleteMax]

private lemma ne_of_insertMax_lt {n : ℕ} {w : Perm (Fin n)} {j x y : Fin (n + 1)}
    (h : insertMax w j x < insertMax w j y) : x ≠ j := by
  intro hx; subst hx; rw [insertMax_apply_self] at h; exact not_lt_of_ge (Fin.le_last _) h

/-- One plus the largest starting index `a` of a `{123, 213}` triple `a < b < c` (`w a < w c` and
`w b < w c`) in `w : Perm (Fin (n + 1))`, or `0` when no such triple exists. -/
def last123Or213Start {n : ℕ} (w : Perm (Fin (n + 1))) : ℕ :=
  ((Finset.univ : Finset (Fin (n + 1))).filter
    fun a ↦ ∃ b c : Fin (n + 1), a < b ∧ b < c ∧ w a < w c ∧ w b < w c).sup (fun a ↦ a.val + 1)

/-- Number of active insertion sites of `w : Perm (Fin (n + 1))` in the West–Kremer tree. -/
def activeSiteCount {n : ℕ} (w : Perm (Fin (n + 1))) : ℕ := n + 2 - last123Or213Start w

theorem activeSiteCount_def {n : ℕ} (w : Perm (Fin (n + 1))) :
    activeSiteCount w = n + 2 - last123Or213Start w := rfl

theorem last123Or213Start_le_iff {n : ℕ} (w : Perm (Fin (n + 1))) (k : ℕ) :
    last123Or213Start w ≤ k ↔
      ∀ a b c : Fin (n + 1), a < b → b < c → w a < w c → w b < w c → a.val + 1 ≤ k := by
  simp only [last123Or213Start, Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h a b c hab hbc hac hbc' ↦ h a ⟨b, c, hab, hbc, hac, hbc'⟩,
    fun h a ⟨b, c, hab, hbc, hac, hbc'⟩ ↦ h a b c hab hbc hac hbc'⟩

theorem last123Or213Start_le {n : ℕ} (w : Perm (Fin (n + 1))) : last123Or213Start w ≤ n := by
  rw [last123Or213Start_le_iff]; intro a b c hab hbc _ _
  have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc; omega

theorem two_le_activeSiteCount {n : ℕ} (w : Perm (Fin (n + 1))) : 2 ≤ activeSiteCount w := by
  have := last123Or213Start_le w; rw [activeSiteCount_def]; omega

theorem activeSiteCount_le {n : ℕ} (w : Perm (Fin (n + 1))) : activeSiteCount w ≤ n + 2 :=
  Nat.sub_le _ _

@[simp] theorem last123Or213Start_fin1 (w : Perm (Fin 1)) : last123Or213Start w = 0 :=
  Nat.eq_zero_of_le_zero (last123Or213Start_le w)

@[simp] theorem activeSiteCount_fin1 (w : Perm (Fin 1)) : activeSiteCount w = 2 := by
  rw [activeSiteCount_def, last123Or213Start_fin1]

/-- Deleting the maximum preserves avoidance of `{4123, 4213}`. -/
theorem deleteMax_avoids_perm4123_perm4213 {n : ℕ} {u : Perm (Fin (n + 1))}
    (hu : u.AvoidsPattern perm4123 ∧ u.AvoidsPattern perm4213) :
    (deleteMax u).AvoidsPattern perm4123 ∧ (deleteMax u).AvoidsPattern perm4213 := by
  rw [avoidsPattern_perm4123_and_perm4213_iff] at hu ⊢
  intro i j k l hij hjk hkl ⟨hjl, hkl', hli⟩
  let m := u.symm (Fin.last n)
  refine hu (m.succAbove i) (m.succAbove j) (m.succAbove k) (m.succAbove l)
    (Fin.succAbove_lt_succAbove_iff.mpr hij) (Fin.succAbove_lt_succAbove_iff.mpr hjk)
    (Fin.succAbove_lt_succAbove_iff.mpr hkl) ⟨?_, ?_, ?_⟩
  · rw [← castSucc_deleteMax, ← castSucc_deleteMax]; exact Fin.castSucc_lt_castSucc_iff.mpr hjl
  · rw [← castSucc_deleteMax, ← castSucc_deleteMax]; exact Fin.castSucc_lt_castSucc_iff.mpr hkl'
  · rw [← castSucc_deleteMax, ← castSucc_deleteMax]; exact Fin.castSucc_lt_castSucc_iff.mpr hli

/-- Inserting `Fin.last (n + 1)` at position `j` into a `(4123, 4213)`-avoiding permutation `w`
preserves `(4123, 4213)`-avoidance iff `last123Or213Start w ≤ j.val`. -/
theorem insertMax_avoids_perm4123_perm4213_iff {n : ℕ} {w : Perm (Fin (n + 1))}
    (hw : w.AvoidsPattern perm4123 ∧ w.AvoidsPattern perm4213) (j : Fin (n + 2)) :
    ((insertMax w j).AvoidsPattern perm4123 ∧ (insertMax w j).AvoidsPattern perm4213) ↔
      last123Or213Start w ≤ j.val := by
  rw [avoidsPattern_perm4123_and_perm4213_iff, last123Or213Start_le_iff]
  rw [avoidsPattern_perm4123_and_perm4213_iff] at hw
  constructor
  · intro hu a b c hab hbc hac hbc'; by_contra hlt
    have hja : j ≤ a.castSucc := Fin.le_iff_val_le_val.mpr (by simp; omega)
    have hj_lt : j < j.succAbove a := by
      rw [Fin.succAbove_of_le_castSucc j a hja]; exact Fin.lt_def.mpr (by simp; omega)
    refine hu j (j.succAbove a) (j.succAbove b) (j.succAbove c) hj_lt
      (Fin.succAbove_lt_succAbove_iff.mpr hab) (Fin.succAbove_lt_succAbove_iff.mpr hbc) ?_
    simp only [insertMax_apply_self, insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff]
    exact ⟨hac, hbc', Fin.castSucc_lt_last _⟩
  · intro hL p q r s hpq hqr hrs ⟨hqs, hrs', hsp⟩
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (ne_of_insertMax_lt hqs)
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (ne_of_insertMax_lt hrs')
    obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq (ne_of_insertMax_lt hsp)
    have hab : a < b := Fin.succAbove_lt_succAbove_iff.mp hqr
    have hbc : b < c := Fin.succAbove_lt_succAbove_iff.mp hrs
    simp only [insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at hqs hrs'
    by_cases hpj : p = j
    · subst p; have ha_lt : a.val + 1 ≤ j.val := hL a b c hab hbc hqs hrs'
      have hcast : a.castSucc < j := Fin.lt_def.mpr (by simp; omega)
      rw [Fin.succAbove_of_castSucc_lt j a hcast] at hpq; exact lt_asymm hcast hpq
    · obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq hpj
      simp only [insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at hsp
      exact hw d a b c (Fin.succAbove_lt_succAbove_iff.mp hpq) hab hbc ⟨hqs, hrs', hsp⟩

/-- Exact transition law for `last123Or213Start` under inserting the maximum at a valid site `j`. -/
theorem last123Or213Start_insertMax {n : ℕ} (w : Perm (Fin (n + 1))) (j : Fin (n + 2))
    (hj : last123Or213Start w ≤ j.val) :
    last123Or213Start (insertMax w j) = max (last123Or213Start w) (j.val - 1) := by
  apply le_antisymm
  · rw [last123Or213Start_le_iff]; intro p q r hpq hqr hpr hqr'
    by_cases hrj : r = j
    · subst r; have hpq' : p.val < q.val := hpq; have hqr'' : q.val < j.val := hqr
      exact le_max_of_le_right (by omega)
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (ne_of_insertMax_lt hpr)
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (ne_of_insertMax_lt hqr')
      obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hrj
      simp only [insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at hpr hqr'
      have haL : a.val + 1 ≤ last123Or213Start w := (last123Or213Start_le_iff w _).mp le_rfl a b c
        (Fin.succAbove_lt_succAbove_iff.mp hpq) (Fin.succAbove_lt_succAbove_iff.mp hqr) hpr hqr'
      have hcast : a.castSucc < j := Fin.lt_def.mpr (by simp; omega)
      rw [Fin.succAbove_of_castSucc_lt j a hcast, Fin.val_castSucc]; exact le_max_of_le_left haL
  · refine max_le ?_ ?_
    · rw [last123Or213Start_le_iff]; intro a b c hab hbc hac hbc'
      have hle := (last123Or213Start_le_iff (insertMax w j) _).mp le_rfl
        (j.succAbove a) (j.succAbove b) (j.succAbove c)
        (Fin.succAbove_lt_succAbove_iff.mpr hab) (Fin.succAbove_lt_succAbove_iff.mpr hbc)
        (by simp [hac]) (by simp [hbc'])
      have ha_le : a.val ≤ (j.succAbove a).val := by
        by_cases h : a.castSucc < j
        · rw [Fin.succAbove_of_castSucc_lt j a h]; simp
        · rw [Fin.succAbove_of_le_castSucc j a (not_lt.mp h)]; simp
      omega
    · by_cases hj2 : 2 ≤ j.val
      · let p : Fin (n + 2) := ⟨j.val - 2, by omega⟩; let q : Fin (n + 2) := ⟨j.val - 1, by omega⟩
        have hpq : p < q := Fin.lt_def.mpr (by dsimp [p, q]; omega)
        have hqj : q < j := Fin.lt_def.mpr (by dsimp [q]; omega)
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (hpq.trans hqj).ne
        obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hqj.ne
        have hpr : insertMax w j p < insertMax w j j := by
          rw [← ha, insertMax_apply_succAbove, insertMax_apply_self]; exact Fin.castSucc_lt_last _
        have hqr : insertMax w j q < insertMax w j j := by
          rw [← hb, insertMax_apply_succAbove, insertMax_apply_self]; exact Fin.castSucc_lt_last _
        have hle := (last123Or213Start_le_iff (insertMax w j) _).mp le_rfl p q j hpq hqj hpr hqr
        dsimp [p] at hle; omega
      · omega

/-- Exact transition law for `activeSiteCount` under inserting the maximum at a valid site `j`. -/
theorem activeSiteCount_insertMax {n : ℕ} (w : Perm (Fin (n + 1))) (j : Fin (n + 2))
    (hj : last123Or213Start w ≤ j.val) :
    activeSiteCount (insertMax w j) =
      if j.val ≤ last123Or213Start w + 1 then activeSiteCount w + 1 else n + 4 - j.val := by
  have hL : last123Or213Start w ≤ n := last123Or213Start_le w
  rw [activeSiteCount_def, activeSiteCount_def, last123Or213Start_insertMax w j hj]
  split_ifs with h <;> omega

private lemma sum_activeSite_children {n : ℕ} (w : Perm (Fin (n + 1))) (f : ℕ → ℕ) :
    ∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).filter (fun j ↦ last123Or213Start w ≤ j.val),
        f (activeSiteCount (insertMax w j) - 2) =
      2 * f (activeSiteCount w - 2 + 1) + ∑ k ∈ Finset.Icc 1 (activeSiteCount w - 2), f k := by
  let L := last123Or213Start w; have hL : L ≤ n := last123Or213Start_le w
  have hm : activeSiteCount w - 2 = n - L := by rw [activeSiteCount_def]; omega
  rw [hm]
  let S : Finset (Fin (n + 2)) := Finset.univ.filter fun j ↦ L ≤ j.val
  let j₀ : Fin (n + 2) := ⟨L, by omega⟩; let j₁ : Fin (n + 2) := ⟨L + 1, by omega⟩
  let S' : Finset (Fin (n + 2)) := Finset.univ.filter fun j ↦ L + 2 ≤ j.val
  have hpart : S = insert j₀ (insert j₁ S') := by
    ext j; simp only [S, S', j₀, j₁, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Fin.ext_iff]; omega
  have hj₀_not : j₀ ∉ insert j₁ S' := by
    simp only [S', j₀, j₁, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff]; omega
  have hj₁_not : j₁ ∉ S' := by
    simp only [S', j₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  change ∑ j ∈ S, f (activeSiteCount (insertMax w j) - 2) = _
  rw [hpart, Finset.sum_insert hj₀_not, Finset.sum_insert hj₁_not]
  have hf0 : activeSiteCount (insertMax w j₀) - 2 = n - L + 1 := by
    rw [activeSiteCount_insertMax w j₀ (by simp [j₀, L]), ite_eq_left (by simp [j₀, L]),
      activeSiteCount_def]; omega
  have hf1 : activeSiteCount (insertMax w j₁) - 2 = n - L + 1 := by
    rw [activeSiteCount_insertMax w j₁ (by simp [j₁, L]), ite_eq_left (by simp [j₁, L]),
      activeSiteCount_def]; omega
  rw [hf0, hf1, ← add_assoc, ← two_mul]; congr 1
  refine Finset.sum_bij (fun j _ ↦ n + 2 - j.val) ?_ ?_ ?_ ?_
  · intro j hj; simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_Icc]; omega
  · intro a ha b hb hab; simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.ext (by omega)
  · intro k hk; simp only [Finset.mem_Icc] at hk
    refine ⟨⟨n + 2 - k, by omega⟩, ?_, by dsimp; omega⟩
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro j hj; simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [activeSiteCount_insertMax w j (by omega), ite_eq_right (by omega)]; congr 1; omega

private lemma card_avoids_perm4123_perm4213_congr {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    (Finset.univ.filter fun w : Perm (Fin m₁) ↦
        w.AvoidsPattern perm4123 ∧ w.AvoidsPattern perm4213).card =
      (Finset.univ.filter fun w : Perm (Fin m₂) ↦
        w.AvoidsPattern perm4123 ∧ w.AvoidsPattern perm4213).card := by
  subst h; rfl

/-- Generating-tree depth sum identity: summing `Nat.schroderTreeCount d (activeSiteCount w - 2)`
over all `w ∈ S_{n+1}(4123, 4213)` equals the cardinality of `S_{n+1+d}(4123, 4213)`. -/
theorem sum_schroderTreeCount_avoids_perm4123_perm4213 (d n : ℕ) :
    ∑ w ∈ Finset.univ.filter (fun w : Perm (Fin (n + 1)) ↦
        w.AvoidsPattern perm4123 ∧ w.AvoidsPattern perm4213),
      Nat.schroderTreeCount d (activeSiteCount w - 2) =
      (Finset.univ.filter fun w : Perm (Fin (n + 1 + d)) ↦
        w.AvoidsPattern perm4123 ∧ w.AvoidsPattern perm4213).card := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    let A := Finset.univ.filter fun w : Perm (Fin (n + 1)) ↦
      w.AvoidsPattern perm4123 ∧ w.AvoidsPattern perm4213
    let B := Finset.univ.filter fun u : Perm (Fin (n + 2)) ↦
      u.AvoidsPattern perm4123 ∧ u.AvoidsPattern perm4213
    have hstep : ∑ w ∈ A, Nat.schroderTreeCount (d + 1) (activeSiteCount w - 2) =
        ∑ u ∈ B, Nat.schroderTreeCount d (activeSiteCount u - 2) := by
      calc _ = ∑ w ∈ A, ∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).filter
                (fun j ↦ last123Or213Start w ≤ j.val),
                Nat.schroderTreeCount d (activeSiteCount (insertMax w j) - 2) :=
            Finset.sum_congr rfl fun w _ ↦ by
              rw [Nat.schroderTreeCount_succ, sum_activeSite_children]
        _ = ∑ x ∈ A.sigma (fun w ↦ (Finset.univ : Finset (Fin (n + 2))).filter
                (fun j ↦ last123Or213Start w ≤ j.val)),
              Nat.schroderTreeCount d (activeSiteCount (insertMax x.1 x.2) - 2) := by
            rw [Finset.sum_sigma]
        _ = _ := by
            refine Finset.sum_bij (fun x _ ↦ insertMax x.1 x.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
            · rintro ⟨w, j⟩ hx
              simp only [A, B, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
                true_and] at hx ⊢
              exact (insertMax_avoids_perm4123_perm4213_iff hx.1 j).mpr hx.2
            · rintro ⟨w₁, j₁⟩ _ ⟨w₂, j₂⟩ _ heq
              have hj : j₁ = j₂ := by
                simpa only [insertMax_symm_last] using
                  congrArg (fun u ↦ u.symm (Fin.last (n + 1))) heq
              subst hj; have hw : w₁ = w₂ := by
                simpa only [deleteMax_insertMax] using congrArg deleteMax heq
              subst hw; rfl
            · intro u hu
              simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hu
              have hw := deleteMax_avoids_perm4123_perm4213 hu
              have hj : last123Or213Start (deleteMax u) ≤ (u.symm (Fin.last (n + 1))).val := by
                rw [← insertMax_avoids_perm4123_perm4213_iff hw, insertMax_deleteMax]; exact hu
              refine ⟨⟨deleteMax u, u.symm (Fin.last (n + 1))⟩, ?_, insertMax_deleteMax u⟩
              simp only [A, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hw, hj⟩
    change ∑ w ∈ A, Nat.schroderTreeCount (d + 1) (activeSiteCount w - 2) = _
    rw [hstep, ih (n + 1)]; exact card_avoids_perm4123_perm4213_congr (by omega)

/-- Gire–Kremer enumeration theorem for `(4123, 4213)`: the number of `(4123, 4213)`-avoiding
permutations of length `n + 1` is `Nat.largeSchroder n`. -/
theorem card_avoids_perm4123_perm4213 (n : ℕ) :
    (Finset.univ.filter fun w : Perm (Fin (n + 1)) ↦
        w.AvoidsPattern perm4123 ∧ w.AvoidsPattern perm4213).card = Nat.largeSchroder n := by
  have h := sum_schroderTreeCount_avoids_perm4123_perm4213 n 0
  have h1 : Finset.univ.filter (fun w : Perm (Fin 1) ↦
      w.AvoidsPattern perm4123 ∧ w.AvoidsPattern perm4213) = {1} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Subsingleton.elim w 1, iff_true]
    exact ⟨avoidsPattern_of_lt _ (by decide), avoidsPattern_of_lt _ (by decide)⟩
  rw [h1, Finset.sum_singleton, activeSiteCount_fin1, Nat.sub_self,
    Nat.schroderTreeCount_zero_right] at h
  exact (card_avoids_perm4123_perm4213_congr (by omega)).trans h.symm

/-- Gire–Kremer enumeration theorem for `(2341, 3241)`: the number of `(2341, 3241)`-avoiding
permutations of length `n + 1` is `Nat.largeSchroder n`. -/
theorem card_avoids_perm2341_perm3241 (n : ℕ) :
    (Finset.univ.filter fun w : Perm (Fin (n + 1)) ↦
        w.AvoidsPattern perm2341 ∧ w.AvoidsPattern perm3241).card = Nat.largeSchroder n :=
  (card_avoids_perm2341_perm3241_eq_card_avoids_perm4123_perm4213 (n + 1)).trans
    (card_avoids_perm4123_perm4213 n)

/-- Gire–Kremer enumeration theorem for `(1432, 1423)`: the number of `(1432, 1423)`-avoiding
permutations of length `n + 1` is `Nat.largeSchroder n`. -/
theorem card_avoids_perm1432_perm1423 (n : ℕ) :
    (Finset.univ.filter fun w : Perm (Fin (n + 1)) ↦
        w.AvoidsPattern perm1432 ∧ w.AvoidsPattern perm1423).card = Nat.largeSchroder n :=
  (card_avoids_perm1432_perm1423_eq_card_avoids_perm2341_perm3241 (n + 1)).trans
    (card_avoids_perm2341_perm3241 n)

end GeneratingTree

section SchroderWitnesses

/-- The canonical patterns `1432` and `1423` are distinct. -/
theorem perm1432_ne_perm1423 : perm1432 ≠ perm1423 := by decide

/-- `perm1432.perm` contains `1432` and avoids `1423`. -/
theorem perm1432_witness_fin4 :
    (perm1432.perm : Perm (Fin 4)).ContainsPattern perm1432 ∧
      (perm1432.perm : Perm (Fin 4)).AvoidsPattern perm1423 := by decide

/-- `perm1423.perm` contains `1423` and avoids `1432`. -/
theorem perm1423_witness_fin4 :
    (perm1423.perm : Perm (Fin 4)).ContainsPattern perm1423 ∧
      (perm1423.perm : Perm (Fin 4)).AvoidsPattern perm1432 := by decide

/-- `perm4123.perm` contains `4123` and avoids `4213`. -/
theorem perm4123_witness_fin4 :
    (perm4123.perm : Perm (Fin 4)).ContainsPattern perm4123 ∧
      (perm4123.perm : Perm (Fin 4)).AvoidsPattern perm4213 := by decide

/-- The identity permutation on `Fin 4` avoids all six Schröder patterns. -/
theorem one_avoidsPattern_schroder_fin4 :
    (1 : Perm (Fin 4)).AvoidsPattern perm1432 ∧ (1 : Perm (Fin 4)).AvoidsPattern perm1423 ∧
      (1 : Perm (Fin 4)).AvoidsPattern perm2341 ∧ (1 : Perm (Fin 4)).AvoidsPattern perm3241 ∧
      (1 : Perm (Fin 4)).AvoidsPattern perm4123 ∧ (1 : Perm (Fin 4)).AvoidsPattern perm4213 := by
  decide

end SchroderWitnesses

end Equiv.Perm
