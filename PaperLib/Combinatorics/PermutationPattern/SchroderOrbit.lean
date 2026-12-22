module

public import PaperLib.Combinatorics.PermutationPattern.SchroderPatterns
public import PaperLib.Combinatorics.PermutationPattern.TopStatistics

/-!
# The Monotone Schröder Permutation Pattern Orbit

Canonical length-4 patterns of the monotone-containing large Schröder symmetry orbit
(`perm1234`, `perm2134`, `perm4321`, `perm4312`, alongside `perm3421` and `perm1243`), their
complete dihedral symmetry identities, 4-index containment and avoidance characterizations on
`PatternPerm` and `Equiv.Perm (Fin n)`, explicit reversal, complement, and reverse-complement
bijections among the four orbit pairs `(1234, 2134)`, `(4321, 4312)`, `(4321, 3421)`, and
`(1234, 1243)`, the right-active generating tree governed by `first123Or213End` and
`rightActiveSiteCount`, and Kremer's enumeration theorem:
`|S_{n+1}(1234, 2134)| = |S_{n+1}(4321, 4312)| = |S_{n+1}(4321, 3421)|`
`= |S_{n+1}(1234, 1243)| = Nat.largeSchroder n`.

## Main declarations

- `PatternPerm.perm1234`, `PatternPerm.perm2134`, `PatternPerm.perm4321`, `PatternPerm.perm4312`,
  `size_perm*`, `val_perm_perm*`, and dihedral identities (`reverse_perm*`, `complement_perm*`,
  `revComplement_perm*`, `inv_perm*` including `perm3421` and `perm1243`).
- `PatternPerm.perm1234_le_iff`, `avoids_perm1234_iff`, `perm2134_le_iff`, `avoids_perm2134_iff`,
  `perm1234_le_or_perm2134_le_iff`, `avoids_perm1234_and_perm2134_iff`, `perm4321_le_iff`,
  `avoids_perm4321_iff`, `perm4312_le_iff`, `avoids_perm4312_iff`, and `Equiv.Perm` counterparts.
- `Equiv.Perm.avoids1234And2134Equiv4321And4312`,
  `Equiv.Perm.avoids1234And2134Equiv4321And3421`,
  `Equiv.Perm.avoids1234And2134Equiv1234And1243`, and `card_avoids_perm1234_perm2134_eq_*`.
- `Equiv.Perm.first123Or213End`, `Equiv.Perm.rightActiveSiteCount`,
  `Equiv.Perm.one_le_first123Or213End`, `Equiv.Perm.first123Or213End_le`,
  `Equiv.Perm.two_le_rightActiveSiteCount`, `Equiv.Perm.first123Or213End_fin1`,
  `Equiv.Perm.rightActiveSiteCount_fin1`, `Equiv.Perm.deleteMax_avoids_perm1234_perm2134`,
  `Equiv.Perm.insertMax_avoids_perm1234_perm2134_iff`, `Equiv.Perm.first123Or213End_insertMax`,
  `Equiv.Perm.rightActiveSiteCount_insertMax`,
  `Equiv.Perm.sum_schroderTreeCount_avoids_perm1234_perm2134`.
- `Equiv.Perm.card_avoids_perm1234_perm2134`, `Equiv.Perm.card_avoids_perm4321_perm4312`,
  `Equiv.Perm.card_avoids_perm4321_perm3421`, `Equiv.Perm.card_avoids_perm1234_perm1243`, and
  concrete witnesses (`perm1234_witness_fin4`, `perm2134_witness_fin4`,
  `revPerm_avoidsPattern_schroderOrbit_fin4`).

## References

* Lucy Martinez, Doron Zeilberger, *A parking function analog of the Schröder numbers*,
  arXiv:2609.28650 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

private lemma not_exists_quad {α : Type*} [LT α] {P : α → α → α → α → Prop} :
    (¬ ∃ i j k l : α, i < j ∧ j < k ∧ k < l ∧ P i j k l) ↔
      ∀ i j k l : α, i < j → j < k → k < l → ¬ P i j k l :=
  ⟨fun h i j k l hij hjk hkl hp ↦ h ⟨i, j, k, l, hij, hjk, hkl, hp⟩,
   fun h ⟨i, j, k, l, hij, hjk, hkl, hp⟩ ↦ h i j k l hij hjk hkl hp⟩

namespace PatternPerm

section OrbitConstants

/-- The increasing permutation `1234` of size `4` (`0 ↦ 0, 1 ↦ 1, 2 ↦ 2, 3 ↦ 3`). -/
def perm1234 : PatternPerm := increasingPerm 4 (by decide)

/-- The permutation `2134` of size `4` (`0 ↦ 1, 1 ↦ 0, 2 ↦ 2, 3 ↦ 3`). -/
def perm2134 : PatternPerm := ofList [2, 1, 3, 4] (by decide) (by decide) (by decide)

/-- The decreasing permutation `4321` of size `4` (`0 ↦ 3, 1 ↦ 2, 2 ↦ 1, 3 ↦ 0`). -/
def perm4321 : PatternPerm := decreasingPerm 4 (by decide)

/-- The permutation `4312` of size `4` (`0 ↦ 3, 1 ↦ 2, 2 ↦ 0, 3 ↦ 1`). -/
def perm4312 : PatternPerm := ofList [4, 3, 1, 2] (by decide) (by decide) (by decide)

@[simp, grind =] theorem size_perm1234 : perm1234.size = 4 := rfl

@[simp, grind =] theorem size_perm2134 : perm2134.size = 4 := rfl

@[simp, grind =] theorem size_perm4321 : perm4321.size = 4 := rfl

@[simp, grind =] theorem size_perm4312 : perm4312.size = 4 := rfl

/-- Entry values of the pattern `perm1234`. -/
theorem val_perm_perm1234 (i : Fin 4) :
    (perm1234.perm i).val = ([0, 1, 2, 3] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm2134`. -/
theorem val_perm_perm2134 (i : Fin 4) :
    (perm2134.perm i).val = ([1, 0, 2, 3] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm4321`. -/
theorem val_perm_perm4321 (i : Fin 4) :
    (perm4321.perm i).val = ([3, 2, 1, 0] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm4312`. -/
theorem val_perm_perm4312 (i : Fin 4) :
    (perm4312.perm i).val = ([3, 2, 0, 1] : List ℕ)[i.val] := by fin_cases i <;> rfl

@[simp, grind =] theorem reverse_perm1234 : perm1234.reverse = perm4321 := by decide

@[simp, grind =] theorem complement_perm1234 : perm1234.complement = perm4321 := by decide

@[simp, grind =] theorem revComplement_perm1234 : perm1234.revComplement = perm1234 := by decide

@[simp, grind =] theorem inv_perm1234 : perm1234.inv = perm1234 := by decide

@[simp, grind =] theorem reverse_perm2134 : perm2134.reverse = perm4312 := by decide

@[simp, grind =] theorem complement_perm2134 : perm2134.complement = perm3421 := by decide

@[simp, grind =] theorem revComplement_perm2134 : perm2134.revComplement = perm1243 := by decide

@[simp, grind =] theorem inv_perm2134 : perm2134.inv = perm2134 := by decide

@[simp, grind =] theorem reverse_perm4321 : perm4321.reverse = perm1234 := by decide

@[simp, grind =] theorem complement_perm4321 : perm4321.complement = perm1234 := by decide

@[simp, grind =] theorem revComplement_perm4321 : perm4321.revComplement = perm4321 := by decide

@[simp, grind =] theorem inv_perm4321 : perm4321.inv = perm4321 := by decide

@[simp, grind =] theorem reverse_perm4312 : perm4312.reverse = perm2134 := by decide

@[simp, grind =] theorem complement_perm4312 : perm4312.complement = perm1243 := by decide

@[simp, grind =] theorem revComplement_perm4312 : perm4312.revComplement = perm3421 := by decide

@[simp, grind =] theorem inv_perm4312 : perm4312.inv = perm3421 := by decide

@[simp, grind =] theorem complement_perm3421 : perm3421.complement = perm2134 := by decide

@[simp, grind =] theorem revComplement_perm3421 : perm3421.revComplement = perm4312 := by decide

@[simp, grind =] theorem inv_perm3421 : perm3421.inv = perm4312 := by decide

@[simp, grind =] theorem complement_perm1243 : perm1243.complement = perm4312 := by decide

@[simp, grind =] theorem revComplement_perm1243 : perm1243.revComplement = perm2134 := by decide

@[simp, grind =] theorem inv_perm1243 : perm1243.inv = perm1243 := by decide

end OrbitConstants

section OrbitIndexCharacterizations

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

/-- `1234` is contained in `π` iff there exist `i < j < k < l` with
`π(i) < π(j) < π(k) < π(l)`. -/
theorem perm1234_le_iff (π : PatternPerm) :
    perm1234 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm i < π.perm j ∧ π.perm j < π.perm k ∧ π.perm k < π.perm l :=
  le_iff_quad size_perm1234 0 1 2 3 rfl rfl rfl rfl

/-- `π` avoids `1234` iff no quadruple `i < j < k < l` satisfies
`π(i) < π(j) < π(k) < π(l)`. -/
theorem avoids_perm1234_iff (π : PatternPerm) :
    π.Avoids perm1234 ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm i < π.perm j ∧ π.perm j < π.perm k ∧ π.perm k < π.perm l) :=
  (avoids_iff.trans (perm1234_le_iff π).not).trans not_exists_quad

/-- `2134` is contained in `π` iff there exist `i < j < k < l` with
`π(j) < π(i) < π(k) < π(l)`. -/
theorem perm2134_le_iff (π : PatternPerm) :
    perm2134 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm j < π.perm i ∧ π.perm i < π.perm k ∧ π.perm k < π.perm l :=
  le_iff_quad size_perm2134 1 0 2 3 rfl rfl rfl rfl

/-- `π` avoids `2134` iff no quadruple `i < j < k < l` satisfies
`π(j) < π(i) < π(k) < π(l)`. -/
theorem avoids_perm2134_iff (π : PatternPerm) :
    π.Avoids perm2134 ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm j < π.perm i ∧ π.perm i < π.perm k ∧ π.perm k < π.perm l) :=
  (avoids_iff.trans (perm2134_le_iff π).not).trans not_exists_quad

/-- `π` contains `1234` or `2134` iff there exist `i < j < k < l` with
`π(i) < π(k)`, `π(j) < π(k)`, and `π(k) < π(l)`. -/
theorem perm1234_le_or_perm2134_le_iff (π : PatternPerm) :
    perm1234 ≤ π ∨ perm2134 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm i < π.perm k ∧ π.perm j < π.perm k ∧ π.perm k < π.perm l := by
  rw [perm1234_le_iff, perm2134_le_iff]
  constructor
  · rintro (⟨i, j, k, l, hij, hjk, hkl, hij', hjk', hkl'⟩ |
      ⟨i, j, k, l, hij, hjk, hkl, hji', hik', hkl'⟩)
    · exact ⟨i, j, k, l, hij, hjk, hkl, hij'.trans hjk', hjk', hkl'⟩
    · exact ⟨i, j, k, l, hij, hjk, hkl, hik', hji'.trans hik', hkl'⟩
  · rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjk', hkl'⟩
    rcases lt_or_gt_of_ne (fun h ↦ hij.ne (π.perm.injective h)) with hlt | hgt
    · exact Or.inl ⟨i, j, k, l, hij, hjk, hkl, hlt, hjk', hkl'⟩
    · exact Or.inr ⟨i, j, k, l, hij, hjk, hkl, hgt, hik, hkl'⟩

/-- `π` avoids both `1234` and `2134` iff no quadruple `i < j < k < l` satisfies
`π(i) < π(k)`, `π(j) < π(k)`, and `π(k) < π(l)`. -/
theorem avoids_perm1234_and_perm2134_iff (π : PatternPerm) :
    (π.Avoids perm1234 ∧ π.Avoids perm2134) ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm i < π.perm k ∧ π.perm j < π.perm k ∧ π.perm k < π.perm l) := by
  rw [avoids_iff, avoids_iff, ← not_or, perm1234_le_or_perm2134_le_iff]; exact not_exists_quad

/-- `4321` is contained in `π` iff there exist `i < j < k < l` with
`π(l) < π(k) < π(j) < π(i)`. -/
theorem perm4321_le_iff (π : PatternPerm) :
    perm4321 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm l < π.perm k ∧ π.perm k < π.perm j ∧ π.perm j < π.perm i :=
  le_iff_quad size_perm4321 3 2 1 0 rfl rfl rfl rfl

/-- `π` avoids `4321` iff no quadruple `i < j < k < l` satisfies
`π(l) < π(k) < π(j) < π(i)`. -/
theorem avoids_perm4321_iff (π : PatternPerm) :
    π.Avoids perm4321 ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm l < π.perm k ∧ π.perm k < π.perm j ∧ π.perm j < π.perm i) :=
  (avoids_iff.trans (perm4321_le_iff π).not).trans not_exists_quad

/-- `4312` is contained in `π` iff there exist `i < j < k < l` with
`π(k) < π(l) < π(j) < π(i)`. -/
theorem perm4312_le_iff (π : PatternPerm) :
    perm4312 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm k < π.perm l ∧ π.perm l < π.perm j ∧ π.perm j < π.perm i :=
  le_iff_quad size_perm4312 2 3 1 0 rfl rfl rfl rfl

/-- `π` avoids `4312` iff no quadruple `i < j < k < l` satisfies
`π(k) < π(l) < π(j) < π(i)`. -/
theorem avoids_perm4312_iff (π : PatternPerm) :
    π.Avoids perm4312 ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm k < π.perm l ∧ π.perm l < π.perm j ∧ π.perm j < π.perm i) :=
  (avoids_iff.trans (perm4312_le_iff π).not).trans not_exists_quad

end OrbitIndexCharacterizations

end PatternPerm

namespace Equiv.Perm

open PatternPerm

section OrbitIndexCharacterizations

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

/-- `ω : Perm (Fin n)` contains `1234` iff there exist `i < j < k < l` with
`ω i < ω j < ω k < ω l`. -/
theorem containsPattern_perm1234_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm1234 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω i < ω j ∧ ω j < ω k ∧ ω k < ω l :=
  containsPattern_lift_exists fun hn ↦ perm1234_le_iff (ofPerm hn ω)

/-- `ω : Perm (Fin n)` avoids `1234` iff no quadruple `i < j < k < l` satisfies
`ω i < ω j < ω k < ω l`. -/
theorem avoidsPattern_perm1234_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm1234 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω i < ω j ∧ ω j < ω k ∧ ω k < ω l) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm1234_iff ω).not.trans not_exists_quad)

/-- `ω : Perm (Fin n)` contains `2134` iff there exist `i < j < k < l` with
`ω j < ω i < ω k < ω l`. -/
theorem containsPattern_perm2134_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm2134 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω j < ω i ∧ ω i < ω k ∧ ω k < ω l :=
  containsPattern_lift_exists fun hn ↦ perm2134_le_iff (ofPerm hn ω)

/-- `ω : Perm (Fin n)` avoids `2134` iff no quadruple `i < j < k < l` satisfies
`ω j < ω i < ω k < ω l`. -/
theorem avoidsPattern_perm2134_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm2134 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω j < ω i ∧ ω i < ω k ∧ ω k < ω l) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm2134_iff ω).not.trans not_exists_quad)

/-- `ω : Perm (Fin n)` contains `1234` or `2134` iff there exist `i < j < k < l` with
`ω i < ω k`, `ω j < ω k`, and `ω k < ω l`. -/
theorem containsPattern_perm1234_or_perm2134_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm1234 ∨ ω.ContainsPattern perm2134 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω i < ω k ∧ ω j < ω k ∧ ω k < ω l :=
  containsPattern_or_lift_exists fun hn ↦ perm1234_le_or_perm2134_le_iff (ofPerm hn ω)

/-- `ω : Perm (Fin n)` avoids both `1234` and `2134` iff no quadruple `i < j < k < l` satisfies
`ω i < ω k`, `ω j < ω k`, and `ω k < ω l`. -/
theorem avoidsPattern_perm1234_and_perm2134_iff {n : ℕ} (ω : Perm (Fin n)) :
    (ω.AvoidsPattern perm1234 ∧ ω.AvoidsPattern perm2134) ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω i < ω k ∧ ω j < ω k ∧ ω k < ω l) := by
  rw [avoidsPattern_iff, avoidsPattern_iff, ← not_or, containsPattern_perm1234_or_perm2134_iff]
  exact not_exists_quad

/-- `ω : Perm (Fin n)` contains `4321` iff there exist `i < j < k < l` with
`ω l < ω k < ω j < ω i`. -/
theorem containsPattern_perm4321_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm4321 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω l < ω k ∧ ω k < ω j ∧ ω j < ω i :=
  containsPattern_lift_exists fun hn ↦ perm4321_le_iff (ofPerm hn ω)

/-- `ω : Perm (Fin n)` avoids `4321` iff no quadruple `i < j < k < l` satisfies
`ω l < ω k < ω j < ω i`. -/
theorem avoidsPattern_perm4321_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm4321 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω l < ω k ∧ ω k < ω j ∧ ω j < ω i) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm4321_iff ω).not.trans not_exists_quad)

/-- `ω : Perm (Fin n)` contains `4312` iff there exist `i < j < k < l` with
`ω k < ω l < ω j < ω i`. -/
theorem containsPattern_perm4312_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm4312 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω k < ω l ∧ ω l < ω j ∧ ω j < ω i :=
  containsPattern_lift_exists fun hn ↦ perm4312_le_iff (ofPerm hn ω)

/-- `ω : Perm (Fin n)` avoids `4312` iff no quadruple `i < j < k < l` satisfies
`ω k < ω l < ω j < ω i`. -/
theorem avoidsPattern_perm4312_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm4312 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω k < ω l ∧ ω l < ω j ∧ ω j < ω i) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm4312_iff ω).not.trans not_exists_quad)

end OrbitIndexCharacterizations

section OrbitSymmetryEquivs

/-- Reversal (`w ↦ w * Fin.revPerm`) gives a bijection between `(1234, 2134)`-avoiding and
`(4321, 4312)`-avoiding permutations of `Fin n`. -/
def avoids1234And2134Equiv4321And4312 (n : ℕ) :
    {w : Perm (Fin n) // w.AvoidsPattern perm1234 ∧ w.AvoidsPattern perm2134} ≃
      {w : Perm (Fin n) // w.AvoidsPattern perm4321 ∧ w.AvoidsPattern perm4312} where
  toFun w := ⟨w.val * Fin.revPerm, by
    rw [avoidsPattern_mul_revPerm_iff, avoidsPattern_mul_revPerm_iff,
      reverse_perm4321, reverse_perm4312]; exact w.property⟩
  invFun w := ⟨w.val * Fin.revPerm, by
    rw [avoidsPattern_mul_revPerm_iff, avoidsPattern_mul_revPerm_iff,
      reverse_perm1234, reverse_perm2134]; exact w.property⟩
  left_inv w := Subtype.ext (by ext i; simp [Fin.revPerm_apply])
  right_inv w := Subtype.ext (by ext i; simp [Fin.revPerm_apply])

@[simp, grind =] theorem coe_avoids1234And2134Equiv4321And4312 (n : ℕ)
    (w : {w : Perm (Fin n) // w.AvoidsPattern perm1234 ∧ w.AvoidsPattern perm2134}) :
    ((avoids1234And2134Equiv4321And4312 n w : Perm (Fin n))) = w.val * Fin.revPerm := rfl

@[simp, grind =] theorem coe_avoids1234And2134Equiv4321And4312_symm (n : ℕ)
    (w : {w : Perm (Fin n) // w.AvoidsPattern perm4321 ∧ w.AvoidsPattern perm4312}) :
    (((avoids1234And2134Equiv4321And4312 n).symm w : Perm (Fin n))) = w.val * Fin.revPerm := rfl

/-- Complement (`w ↦ Fin.revPerm * w`) gives a bijection between `(1234, 2134)`-avoiding and
`(4321, 3421)`-avoiding permutations of `Fin n`. -/
def avoids1234And2134Equiv4321And3421 (n : ℕ) :
    {w : Perm (Fin n) // w.AvoidsPattern perm1234 ∧ w.AvoidsPattern perm2134} ≃
      {w : Perm (Fin n) // w.AvoidsPattern perm4321 ∧ w.AvoidsPattern perm3421} where
  toFun w := ⟨Fin.revPerm * w.val, by
    rw [avoidsPattern_revPerm_mul_iff, avoidsPattern_revPerm_mul_iff,
      complement_perm4321, complement_perm3421]; exact w.property⟩
  invFun w := ⟨Fin.revPerm * w.val, by
    rw [avoidsPattern_revPerm_mul_iff, avoidsPattern_revPerm_mul_iff,
      complement_perm1234, complement_perm2134]; exact w.property⟩
  left_inv w := Subtype.ext (by ext i; simp [Fin.revPerm_apply])
  right_inv w := Subtype.ext (by ext i; simp [Fin.revPerm_apply])

@[simp, grind =] theorem coe_avoids1234And2134Equiv4321And3421 (n : ℕ)
    (w : {w : Perm (Fin n) // w.AvoidsPattern perm1234 ∧ w.AvoidsPattern perm2134}) :
    ((avoids1234And2134Equiv4321And3421 n w : Perm (Fin n))) = Fin.revPerm * w.val := rfl

@[simp, grind =] theorem coe_avoids1234And2134Equiv4321And3421_symm (n : ℕ)
    (w : {w : Perm (Fin n) // w.AvoidsPattern perm4321 ∧ w.AvoidsPattern perm3421}) :
    (((avoids1234And2134Equiv4321And3421 n).symm w : Perm (Fin n))) = Fin.revPerm * w.val := rfl

/-- Reverse-complement (`w ↦ Fin.revPerm * w * Fin.revPerm`) gives a bijection between
`(1234, 2134)`-avoiding and `(1234, 1243)`-avoiding permutations of `Fin n`. -/
def avoids1234And2134Equiv1234And1243 (n : ℕ) :
    {w : Perm (Fin n) // w.AvoidsPattern perm1234 ∧ w.AvoidsPattern perm2134} ≃
      {w : Perm (Fin n) // w.AvoidsPattern perm1234 ∧ w.AvoidsPattern perm1243} where
  toFun w := ⟨Fin.revPerm * w.val * Fin.revPerm, by
    rw [avoidsPattern_revComplement_iff, avoidsPattern_revComplement_iff,
      revComplement_perm1234, revComplement_perm1243]; exact w.property⟩
  invFun w := ⟨Fin.revPerm * w.val * Fin.revPerm, by
    rw [avoidsPattern_revComplement_iff, avoidsPattern_revComplement_iff,
      revComplement_perm1234, revComplement_perm2134]; exact w.property⟩
  left_inv w := Subtype.ext (by ext i; simp [Fin.revPerm_apply])
  right_inv w := Subtype.ext (by ext i; simp [Fin.revPerm_apply])

@[simp, grind =] theorem coe_avoids1234And2134Equiv1234And1243 (n : ℕ)
    (w : {w : Perm (Fin n) // w.AvoidsPattern perm1234 ∧ w.AvoidsPattern perm2134}) :
    ((avoids1234And2134Equiv1234And1243 n w : Perm (Fin n))) =
      Fin.revPerm * w.val * Fin.revPerm := rfl

@[simp, grind =] theorem coe_avoids1234And2134Equiv1234And1243_symm (n : ℕ)
    (w : {w : Perm (Fin n) // w.AvoidsPattern perm1234 ∧ w.AvoidsPattern perm1243}) :
    (((avoids1234And2134Equiv1234And1243 n).symm w : Perm (Fin n))) =
      Fin.revPerm * w.val * Fin.revPerm := rfl

/-- `(1234, 2134)`-avoiding and `(4321, 4312)`-avoiding permutations of `Fin n` are equinumerous.
-/
theorem card_avoids_perm1234_perm2134_eq_card_avoids_perm4321_perm4312 (n : ℕ) :
    (Finset.univ.filter fun w : Perm (Fin n) ↦
        w.AvoidsPattern perm1234 ∧ w.AvoidsPattern perm2134).card =
      (Finset.univ.filter fun w : Perm (Fin n) ↦
        w.AvoidsPattern perm4321 ∧ w.AvoidsPattern perm4312).card := by
  simpa only [Fintype.card_subtype] using Fintype.card_congr (avoids1234And2134Equiv4321And4312 n)

/-- `(1234, 2134)`-avoiding and `(4321, 3421)`-avoiding permutations of `Fin n` are equinumerous.
-/
theorem card_avoids_perm1234_perm2134_eq_card_avoids_perm4321_perm3421 (n : ℕ) :
    (Finset.univ.filter fun w : Perm (Fin n) ↦
        w.AvoidsPattern perm1234 ∧ w.AvoidsPattern perm2134).card =
      (Finset.univ.filter fun w : Perm (Fin n) ↦
        w.AvoidsPattern perm4321 ∧ w.AvoidsPattern perm3421).card := by
  simpa only [Fintype.card_subtype] using Fintype.card_congr (avoids1234And2134Equiv4321And3421 n)

/-- `(1234, 2134)`-avoiding and `(1234, 1243)`-avoiding permutations of `Fin n` are equinumerous.
-/
theorem card_avoids_perm1234_perm2134_eq_card_avoids_perm1234_perm1243 (n : ℕ) :
    (Finset.univ.filter fun w : Perm (Fin n) ↦
        w.AvoidsPattern perm1234 ∧ w.AvoidsPattern perm2134).card =
      (Finset.univ.filter fun w : Perm (Fin n) ↦
        w.AvoidsPattern perm1234 ∧ w.AvoidsPattern perm1243).card := by
  simpa only [Fintype.card_subtype] using Fintype.card_congr (avoids1234And2134Equiv1234And1243 n)

end OrbitSymmetryEquivs

section RightGeneratingTree

private lemma ne_of_insertMax_lt {n : ℕ} {w : Perm (Fin n)} {j x y : Fin (n + 1)}
    (h : insertMax w j x < insertMax w j y) : x ≠ j := by
  intro hx; subst hx; rw [insertMax_apply_self] at h; exact not_lt_of_ge (Fin.le_last _) h

/-- The minimum ending index `c.val` of a `{123, 213}` triple `a < b < c` (`w a < w c` and
`w b < w c`) in `w : Perm (Fin (n + 1))`, or `n + 1` when no such triple exists. -/
def first123Or213End {n : ℕ} (w : Perm (Fin (n + 1))) : ℕ :=
  (insert (n + 1) (((Finset.univ : Finset (Fin (n + 1))).filter
    fun c ↦ ∃ a b : Fin (n + 1), a < b ∧ b < c ∧ w a < w c ∧ w b < w c).image Fin.val)).min'
    (Finset.insert_nonempty _ _)

/-- Number of right-active insertion sites of `w : Perm (Fin (n + 1))` in the generating tree for
`(1234, 2134)`. -/
def rightActiveSiteCount {n : ℕ} (w : Perm (Fin (n + 1))) : ℕ := first123Or213End w + 1

/-- Definitional unfolding of `rightActiveSiteCount`. -/
theorem rightActiveSiteCount_def {n : ℕ} (w : Perm (Fin (n + 1))) :
    rightActiveSiteCount w = first123Or213End w + 1 := rfl

/-- Characterization of `k ≤ first123Or213End w`. -/
theorem le_first123Or213End_iff {n : ℕ} (w : Perm (Fin (n + 1))) (k : ℕ) :
    k ≤ first123Or213End w ↔
      k ≤ n + 1 ∧
        ∀ a b c : Fin (n + 1), a < b → b < c → w a < w c → w b < w c → k ≤ c.val := by
  simp only [first123Or213End, Finset.le_min'_iff, Finset.mem_insert, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨h (n + 1) (Or.inl rfl), fun a b c hab hbc hac hbc' ↦ ?_⟩
    exact h c.val (Or.inr ⟨c, ⟨a, b, hab, hbc, hac, hbc'⟩, rfl⟩)
  · rintro ⟨hk, h⟩ x (rfl | ⟨c, ⟨a, b, hab, hbc, hac, hbc'⟩, rfl⟩)
    · exact hk
    · exact h a b c hab hbc hac hbc'

private lemma first123Or213End_le_of_triple {n : ℕ} {w : Perm (Fin (n + 1))}
    {a b c : Fin (n + 1)} (hab : a < b) (hbc : b < c) (hac : w a < w c) (hbc' : w b < w c) :
    first123Or213End w ≤ c.val := by
  refine Finset.min'_le _ c.val ?_
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, a, b, hab, hbc, hac, hbc'⟩, rfl⟩)

private lemma eq_or_exists_triple_first123Or213End {n : ℕ} (w : Perm (Fin (n + 1))) :
    first123Or213End w = n + 1 ∨
      ∃ a b c : Fin (n + 1), a < b ∧ b < c ∧ w a < w c ∧ w b < w c ∧
        c.val = first123Or213End w := by
  have hmem := Finset.min'_mem _ (Finset.insert_nonempty (n + 1)
    (((Finset.univ : Finset (Fin (n + 1))).filter
      fun c ↦ ∃ a b : Fin (n + 1), a < b ∧ b < c ∧ w a < w c ∧ w b < w c).image Fin.val))
  change first123Or213End w ∈ insert (n + 1) _ at hmem
  rcases Finset.mem_insert.mp hmem with htop | himg
  · exact Or.inl htop
  · rcases Finset.mem_image.mp himg with ⟨c, hc, hval⟩
    rcases (Finset.mem_filter.mp hc).2 with ⟨a, b, hab, hbc, hac, hbc'⟩
    exact Or.inr ⟨a, b, c, hab, hbc, hac, hbc', hval⟩

/-- Any permutation of `Fin (n + 1)` satisfies `1 ≤ first123Or213End w`. -/
theorem one_le_first123Or213End {n : ℕ} (w : Perm (Fin (n + 1))) : 1 ≤ first123Or213End w := by
  rw [le_first123Or213End_iff]
  refine ⟨Nat.le_add_left 1 n, fun a b c hab hbc _ _ ↦ ?_⟩
  have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc; omega

/-- Any permutation of `Fin (n + 1)` satisfies `first123Or213End w ≤ n + 1`. -/
theorem first123Or213End_le {n : ℕ} (w : Perm (Fin (n + 1))) : first123Or213End w ≤ n + 1 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

/-- Any permutation of `Fin (n + 1)` has at least `2` right-active sites. -/
theorem two_le_rightActiveSiteCount {n : ℕ} (w : Perm (Fin (n + 1))) :
    2 ≤ rightActiveSiteCount w := by
  have h1 := one_le_first123Or213End w; rw [rightActiveSiteCount_def]; omega

/-- Any permutation of `Fin (n + 1)` has at most `n + 2` right-active sites. -/
theorem rightActiveSiteCount_le {n : ℕ} (w : Perm (Fin (n + 1))) :
    rightActiveSiteCount w ≤ n + 2 := by
  have hle := first123Or213End_le w; rw [rightActiveSiteCount_def]; omega

/-- For the unique permutation of `Fin 1`, `first123Or213End w = 1`. -/
@[simp] theorem first123Or213End_fin1 (w : Perm (Fin 1)) : first123Or213End w = 1 := by
  have h1 := one_le_first123Or213End w; have h2 := first123Or213End_le w; omega

/-- For the unique permutation of `Fin 1`, `rightActiveSiteCount w = 2`. -/
@[simp] theorem rightActiveSiteCount_fin1 (w : Perm (Fin 1)) : rightActiveSiteCount w = 2 := by
  rw [rightActiveSiteCount_def, first123Or213End_fin1]

/-- Deleting the maximum preserves avoidance of `{1234, 2134}`. -/
theorem deleteMax_avoids_perm1234_perm2134 {n : ℕ} {u : Perm (Fin (n + 1))}
    (hu : u.AvoidsPattern perm1234 ∧ u.AvoidsPattern perm2134) :
    (deleteMax u).AvoidsPattern perm1234 ∧ (deleteMax u).AvoidsPattern perm2134 := by
  rw [avoidsPattern_perm1234_and_perm2134_iff] at hu ⊢
  intro i j k l hij hjk hkl ⟨hik, hjk', hkl'⟩
  let m := u.symm (Fin.last n)
  refine hu (m.succAbove i) (m.succAbove j) (m.succAbove k) (m.succAbove l)
    (Fin.succAbove_lt_succAbove_iff.mpr hij) (Fin.succAbove_lt_succAbove_iff.mpr hjk)
    (Fin.succAbove_lt_succAbove_iff.mpr hkl) ⟨?_, ?_, ?_⟩
  · rw [← castSucc_deleteMax, ← castSucc_deleteMax]; exact Fin.castSucc_lt_castSucc_iff.mpr hik
  · rw [← castSucc_deleteMax, ← castSucc_deleteMax]; exact Fin.castSucc_lt_castSucc_iff.mpr hjk'
  · rw [← castSucc_deleteMax, ← castSucc_deleteMax]; exact Fin.castSucc_lt_castSucc_iff.mpr hkl'

/-- Inserting `Fin.last (n + 1)` at position `j` into a `(1234, 2134)`-avoiding permutation `w`
preserves `(1234, 2134)`-avoidance iff `j.val ≤ first123Or213End w`. -/
theorem insertMax_avoids_perm1234_perm2134_iff {n : ℕ} {w : Perm (Fin (n + 1))}
    (hw : w.AvoidsPattern perm1234 ∧ w.AvoidsPattern perm2134) (j : Fin (n + 2)) :
    ((insertMax w j).AvoidsPattern perm1234 ∧ (insertMax w j).AvoidsPattern perm2134) ↔
      j.val ≤ first123Or213End w := by
  rw [avoidsPattern_perm1234_and_perm2134_iff, le_first123Or213End_iff]
  rw [avoidsPattern_perm1234_and_perm2134_iff] at hw
  constructor
  · intro hu
    refine ⟨by have hj := j.isLt; omega, fun a b c hab hbc hac hbc' ↦ ?_⟩
    by_contra hlt
    have hcj : c.castSucc < j := Fin.lt_def.mpr (by simp only [Fin.val_castSucc]; omega)
    have hcj_lt : j.succAbove c < j := by rw [Fin.succAbove_of_castSucc_lt j c hcj]; exact hcj
    refine hu (j.succAbove a) (j.succAbove b) (j.succAbove c) j
      (Fin.succAbove_lt_succAbove_iff.mpr hab) (Fin.succAbove_lt_succAbove_iff.mpr hbc)
      hcj_lt ?_
    simp only [insertMax_apply_self, insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff]
    exact ⟨hac, hbc', Fin.castSucc_lt_last _⟩
  · intro ⟨_, hR⟩ p q r s hpq hqr hrs ⟨hpr, hqr', hrs'⟩
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (ne_of_insertMax_lt hpr)
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (ne_of_insertMax_lt hqr')
    obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq (ne_of_insertMax_lt hrs')
    have hab : a < b := Fin.succAbove_lt_succAbove_iff.mp hpq
    have hbc : b < c := Fin.succAbove_lt_succAbove_iff.mp hqr
    simp only [insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at hpr hqr'
    by_cases hsj : s = j
    · subst s
      have hjc : j.val ≤ c.val := hR a b c hab hbc hpr hqr'
      have hle : j ≤ c.castSucc :=
        Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_castSucc]; omega)
      rw [Fin.succAbove_of_le_castSucc j c hle] at hrs
      exact lt_asymm hrs (Fin.lt_def.mpr (by simp only [Fin.val_succ]; omega))
    · obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq hsj
      simp only [insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at hrs'
      exact hw a b c d hab hbc (Fin.succAbove_lt_succAbove_iff.mp hrs) ⟨hpr, hqr', hrs'⟩

/-- Exact transition law for `first123Or213End` under inserting the maximum at a valid site `j`. -/
theorem first123Or213End_insertMax {n : ℕ} (w : Perm (Fin (n + 1))) (j : Fin (n + 2))
    (hj : j.val ≤ first123Or213End w) :
    first123Or213End (insertMax w j) =
      if j.val ≤ 1 then first123Or213End w + 1 else j.val := by
  apply le_antisymm
  · split_ifs with hj1
    · rcases eq_or_exists_triple_first123Or213End w with htop | ⟨a, b, c, hab, hbc, hac, hbc', hval⟩
      · rw [htop]; exact first123Or213End_le (insertMax w j)
      · have hle : j ≤ c.castSucc :=
          Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_castSucc]; omega)
        have htri := first123Or213End_le_of_triple (w := insertMax w j)
          (Fin.succAbove_lt_succAbove_iff.mpr hab) (Fin.succAbove_lt_succAbove_iff.mpr hbc)
          (by rw [insertMax_apply_succAbove, insertMax_apply_succAbove,
            Fin.castSucc_lt_castSucc_iff]; exact hac)
          (by rw [insertMax_apply_succAbove, insertMax_apply_succAbove,
            Fin.castSucc_lt_castSucc_iff]; exact hbc')
        rw [Fin.succAbove_of_le_castSucc j c hle, Fin.val_succ, hval] at htri
        exact htri
    · let p : Fin (n + 2) := ⟨0, by omega⟩; let q : Fin (n + 2) := ⟨1, by omega⟩
      have hpq : p < q := Fin.lt_def.mpr Nat.zero_lt_one
      have hqj : q < j := Fin.lt_def.mpr (show 1 < j.val by omega)
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (hpq.trans hqj).ne
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hqj.ne
      have hpj : insertMax w j p < insertMax w j j := by
        rw [← ha, insertMax_apply_succAbove, insertMax_apply_self]; exact Fin.castSucc_lt_last _
      have hqj' : insertMax w j q < insertMax w j j := by
        rw [← hb, insertMax_apply_succAbove, insertMax_apply_self]; exact Fin.castSucc_lt_last _
      exact first123Or213End_le_of_triple hpq hqj hpj hqj'
  · rw [le_first123Or213End_iff]
    refine ⟨?_, fun p q r hpq hqr hpr hqr' ↦ ?_⟩
    · have hRw := first123Or213End_le w; have hjlt := j.isLt
      split_ifs <;> omega
    · have hpne : p ≠ j := ne_of_insertMax_lt hpr
      have hqne : q ≠ j := ne_of_insertMax_lt hqr'
      by_cases hrj : r = j
      · subst r; have hpq' : p.val < q.val := hpq; have hqj' : q.val < j.val := hqr
        have hnot : ¬ j.val ≤ 1 := by omega
        rw [ite_eq_right hnot]
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hpne
        obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hqne
        obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hrj
        simp only [insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at hpr hqr'
        have hRc : first123Or213End w ≤ c.val := first123Or213End_le_of_triple
          (Fin.succAbove_lt_succAbove_iff.mp hpq) (Fin.succAbove_lt_succAbove_iff.mp hqr) hpr hqr'
        have hle : j ≤ c.castSucc :=
          Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_castSucc]; omega)
        rw [Fin.succAbove_of_le_castSucc j c hle, Fin.val_succ]
        split_ifs <;> omega

/-- Exact transition law for `rightActiveSiteCount` under inserting the maximum at a valid site
`j`. -/
theorem rightActiveSiteCount_insertMax {n : ℕ} (w : Perm (Fin (n + 1))) (j : Fin (n + 2))
    (hj : j.val ≤ first123Or213End w) :
    rightActiveSiteCount (insertMax w j) =
      if j.val ≤ 1 then rightActiveSiteCount w + 1 else j.val + 1 := by
  rw [rightActiveSiteCount_def, rightActiveSiteCount_def, first123Or213End_insertMax w j hj]
  split_ifs <;> rfl

private lemma sum_rightActiveSite_children {n : ℕ} (w : Perm (Fin (n + 1))) (f : ℕ → ℕ) :
    ∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).filter (fun j ↦ j.val ≤ first123Or213End w),
        f (rightActiveSiteCount (insertMax w j) - 2) =
      2 * f (rightActiveSiteCount w - 2 + 1) +
        ∑ k ∈ Finset.Icc 1 (rightActiveSiteCount w - 2), f k := by
  let R := first123Or213End w
  have hR1 : 1 ≤ R := one_le_first123Or213End w
  have hRn : R ≤ n + 1 := first123Or213End_le w
  have hm : rightActiveSiteCount w - 2 = R - 1 := by rw [rightActiveSiteCount_def]; rfl
  rw [hm]
  let S : Finset (Fin (n + 2)) := Finset.univ.filter fun j ↦ j.val ≤ R
  let j₀ : Fin (n + 2) := ⟨0, by omega⟩; let j₁ : Fin (n + 2) := ⟨1, by omega⟩
  let S' : Finset (Fin (n + 2)) := Finset.univ.filter fun j ↦ 2 ≤ j.val ∧ j.val ≤ R
  have hpart : S = insert j₀ (insert j₁ S') := by
    ext j; simp only [S, S', j₀, j₁, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Fin.ext_iff]; omega
  have hj₀_not : j₀ ∉ insert j₁ S' := by
    simp only [S', j₀, j₁, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff]; omega
  have hj₁_not : j₁ ∉ S' := by
    simp only [S', j₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  change ∑ j ∈ S, f (rightActiveSiteCount (insertMax w j) - 2) = _
  rw [hpart, Finset.sum_insert hj₀_not, Finset.sum_insert hj₁_not]
  have hf0 : rightActiveSiteCount (insertMax w j₀) - 2 = R - 1 + 1 := by
    rw [rightActiveSiteCount_insertMax w j₀ (by simp [j₀]), ite_eq_left (by simp [j₀]),
      rightActiveSiteCount_def]; omega
  have hf1 : rightActiveSiteCount (insertMax w j₁) - 2 = R - 1 + 1 := by
    rw [rightActiveSiteCount_insertMax w j₁ (by simp [j₁, R, hR1]), ite_eq_left (by simp [j₁]),
      rightActiveSiteCount_def]; omega
  rw [hf0, hf1, ← add_assoc, ← two_mul]; congr 1
  refine Finset.sum_bij (fun j _ ↦ j.val - 1) ?_ ?_ ?_ ?_
  · intro j hj; simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_Icc]; omega
  · intro a ha b hb hab; simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.ext (by omega)
  · intro k hk; simp only [Finset.mem_Icc] at hk
    refine ⟨⟨k + 1, by omega⟩, ?_, by dsimp⟩
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro j hj; simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [rightActiveSiteCount_insertMax w j hj.2, ite_eq_right (by omega)]; congr 1

private lemma card_avoids_perm1234_perm2134_congr {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    (Finset.univ.filter fun w : Perm (Fin m₁) ↦
        w.AvoidsPattern perm1234 ∧ w.AvoidsPattern perm2134).card =
      (Finset.univ.filter fun w : Perm (Fin m₂) ↦
        w.AvoidsPattern perm1234 ∧ w.AvoidsPattern perm2134).card := by
  subst h; rfl

/-- Generating-tree depth sum identity: summing
`Nat.schroderTreeCount d (rightActiveSiteCount w - 2)` over all `w ∈ S_{n+1}(1234, 2134)` equals
the cardinality of `S_{n+1+d}(1234, 2134)`. -/
theorem sum_schroderTreeCount_avoids_perm1234_perm2134 (d n : ℕ) :
    ∑ w ∈ Finset.univ.filter (fun w : Perm (Fin (n + 1)) ↦
        w.AvoidsPattern perm1234 ∧ w.AvoidsPattern perm2134),
      Nat.schroderTreeCount d (rightActiveSiteCount w - 2) =
      (Finset.univ.filter fun w : Perm (Fin (n + 1 + d)) ↦
        w.AvoidsPattern perm1234 ∧ w.AvoidsPattern perm2134).card := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    let A := Finset.univ.filter fun w : Perm (Fin (n + 1)) ↦
      w.AvoidsPattern perm1234 ∧ w.AvoidsPattern perm2134
    let B := Finset.univ.filter fun u : Perm (Fin (n + 2)) ↦
      u.AvoidsPattern perm1234 ∧ u.AvoidsPattern perm2134
    have hstep : ∑ w ∈ A, Nat.schroderTreeCount (d + 1) (rightActiveSiteCount w - 2) =
        ∑ u ∈ B, Nat.schroderTreeCount d (rightActiveSiteCount u - 2) := by
      calc _ = ∑ w ∈ A, ∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).filter
                (fun j ↦ j.val ≤ first123Or213End w),
                Nat.schroderTreeCount d (rightActiveSiteCount (insertMax w j) - 2) :=
            Finset.sum_congr rfl fun w _ ↦ by
              rw [Nat.schroderTreeCount_succ, sum_rightActiveSite_children]
        _ = ∑ x ∈ A.sigma (fun w ↦ (Finset.univ : Finset (Fin (n + 2))).filter
                (fun j ↦ j.val ≤ first123Or213End w)),
              Nat.schroderTreeCount d (rightActiveSiteCount (insertMax x.1 x.2) - 2) := by
            rw [Finset.sum_sigma]
        _ = _ := by
            refine Finset.sum_bij (fun x _ ↦ insertMax x.1 x.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
            · rintro ⟨w, j⟩ hx
              simp only [A, B, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
                true_and] at hx ⊢
              exact (insertMax_avoids_perm1234_perm2134_iff hx.1 j).mpr hx.2
            · rintro ⟨w₁, j₁⟩ _ ⟨w₂, j₂⟩ _ heq
              have hj : j₁ = j₂ := by
                simpa only [insertMax_symm_last] using
                  congrArg (fun u ↦ u.symm (Fin.last (n + 1))) heq
              subst hj; have hw : w₁ = w₂ := by
                simpa only [deleteMax_insertMax] using congrArg deleteMax heq
              subst hw; rfl
            · intro u hu
              simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hu
              have hw := deleteMax_avoids_perm1234_perm2134 hu
              have hj : (u.symm (Fin.last (n + 1))).val ≤ first123Or213End (deleteMax u) := by
                rw [← insertMax_avoids_perm1234_perm2134_iff hw, insertMax_deleteMax]; exact hu
              refine ⟨⟨deleteMax u, u.symm (Fin.last (n + 1))⟩, ?_, insertMax_deleteMax u⟩
              simp only [A, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hw, hj⟩
    change ∑ w ∈ A, Nat.schroderTreeCount (d + 1) (rightActiveSiteCount w - 2) = _
    rw [hstep, ih (n + 1)]; exact card_avoids_perm1234_perm2134_congr (by omega)

/-- Kremer's enumeration theorem for `(1234, 2134)`: the number of `(1234, 2134)`-avoiding
permutations of length `n + 1` is `Nat.largeSchroder n`. -/
theorem card_avoids_perm1234_perm2134 (n : ℕ) :
    (Finset.univ.filter fun w : Perm (Fin (n + 1)) ↦
        w.AvoidsPattern perm1234 ∧ w.AvoidsPattern perm2134).card = Nat.largeSchroder n := by
  have h := sum_schroderTreeCount_avoids_perm1234_perm2134 n 0
  have h1 : Finset.univ.filter (fun w : Perm (Fin 1) ↦
      w.AvoidsPattern perm1234 ∧ w.AvoidsPattern perm2134) = {1} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Subsingleton.elim w 1, iff_true]
    exact ⟨avoidsPattern_of_lt _ (by decide), avoidsPattern_of_lt _ (by decide)⟩
  rw [h1, Finset.sum_singleton, rightActiveSiteCount_fin1, Nat.sub_self,
    Nat.schroderTreeCount_zero_right] at h
  exact (card_avoids_perm1234_perm2134_congr (by omega)).trans h.symm

/-- Kremer's enumeration theorem for `(4321, 4312)`: the number of `(4321, 4312)`-avoiding
permutations of length `n + 1` is `Nat.largeSchroder n`. -/
theorem card_avoids_perm4321_perm4312 (n : ℕ) :
    (Finset.univ.filter fun w : Perm (Fin (n + 1)) ↦
        w.AvoidsPattern perm4321 ∧ w.AvoidsPattern perm4312).card = Nat.largeSchroder n :=
  (card_avoids_perm1234_perm2134_eq_card_avoids_perm4321_perm4312 (n + 1)).symm.trans
    (card_avoids_perm1234_perm2134 n)

/-- Kremer's enumeration theorem for `(4321, 3421)`: the number of `(4321, 3421)`-avoiding
permutations of length `n + 1` is `Nat.largeSchroder n`. -/
theorem card_avoids_perm4321_perm3421 (n : ℕ) :
    (Finset.univ.filter fun w : Perm (Fin (n + 1)) ↦
        w.AvoidsPattern perm4321 ∧ w.AvoidsPattern perm3421).card = Nat.largeSchroder n :=
  (card_avoids_perm1234_perm2134_eq_card_avoids_perm4321_perm3421 (n + 1)).symm.trans
    (card_avoids_perm1234_perm2134 n)

/-- Kremer's enumeration theorem for `(1234, 1243)`: the number of `(1234, 1243)`-avoiding
permutations of length `n + 1` is `Nat.largeSchroder n`. -/
theorem card_avoids_perm1234_perm1243 (n : ℕ) :
    (Finset.univ.filter fun w : Perm (Fin (n + 1)) ↦
        w.AvoidsPattern perm1234 ∧ w.AvoidsPattern perm1243).card = Nat.largeSchroder n :=
  (card_avoids_perm1234_perm2134_eq_card_avoids_perm1234_perm1243 (n + 1)).symm.trans
    (card_avoids_perm1234_perm2134 n)

end RightGeneratingTree

section OrbitWitnesses

/-- The canonical patterns `1234` and `2134` are distinct. -/
theorem perm1234_ne_perm2134 : perm1234 ≠ perm2134 := by decide

/-- `perm1234.perm` contains `1234` and avoids `2134`. -/
theorem perm1234_witness_fin4 :
    (perm1234.perm : Perm (Fin 4)).ContainsPattern perm1234 ∧
      (perm1234.perm : Perm (Fin 4)).AvoidsPattern perm2134 := by decide

/-- `perm2134.perm` contains `2134` and avoids `1234`. -/
theorem perm2134_witness_fin4 :
    (perm2134.perm : Perm (Fin 4)).ContainsPattern perm2134 ∧
      (perm2134.perm : Perm (Fin 4)).AvoidsPattern perm1234 := by decide

/-- `Fin.revPerm` on `Fin 4` avoids `1234`, `2134`, `4312`, `3421`, and `1243` (and contains
`4321`). -/
theorem revPerm_avoidsPattern_schroderOrbit_fin4 :
    (Fin.revPerm : Perm (Fin 4)).AvoidsPattern perm1234 ∧
      (Fin.revPerm : Perm (Fin 4)).AvoidsPattern perm2134 ∧
      (Fin.revPerm : Perm (Fin 4)).AvoidsPattern perm4312 ∧
      (Fin.revPerm : Perm (Fin 4)).AvoidsPattern perm3421 ∧
      (Fin.revPerm : Perm (Fin 4)).AvoidsPattern perm1243 ∧
      (Fin.revPerm : Perm (Fin 4)).ContainsPattern perm4321 := by decide

end OrbitWitnesses

end Equiv.Perm
