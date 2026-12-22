module

public import PaperLib.Combinatorics.PermutationPattern.BursteinConjecture

import Mathlib.Tactic.Ring

/-!
# Vincular Patterns, Separable Permutations, and the Baxter Permutation Hierarchy

Theory of middle-adjacent length-4 vincular patterns (`2\underbracket{41}3`,
`3\underbracket{14}2`, `3\underbracket{41}2`), the four permutation classes central to
pattern-avoiding permuton limits (separable, strong-Baxter, Baxter, and semi-Baxter permutations),
their inclusion hierarchy and strictness/incomparability witnesses, dihedral symmetries,
Chung–Graham–Hoggatt–Kleiman Baxter numbers, and exact `S_0`–`S_4` enumerations.

## Main declarations

- **Classical `2413` and `3142` API**: dihedral identities (`PatternPerm.reverse_perm2413`,
  `PatternPerm.complement_perm2413`, `PatternPerm.revComplement_perm2413`,
  `PatternPerm.inv_perm2413`, and duals for `perm3142`), index characterizations
  (`PatternPerm.perm2413_le_iff`, `PatternPerm.perm3142_le_iff`,
  `Equiv.Perm.containsPattern_perm2413_iff`, `Equiv.Perm.containsPattern_perm3142_iff`).
- **Middle-adjacent length-4 vincular patterns**: `Equiv.Perm.ContainsVincularMid`,
  `Equiv.Perm.AvoidsVincularMid`, `PatternPerm.ContainsVincularMid`,
  `PatternPerm.AvoidsVincularMid`, computable `Decidable` instances,
  `Equiv.Perm.containsVincularMid_iff_exists_orderEmbedding`,
  `Equiv.Perm.containsVincularMid_iff_exists_ofTuple_eq`,
  `Equiv.Perm.ContainsVincularMid.containsPattern`,
  `Equiv.Perm.containsVincularMid_iff_containsPattern_of_le_four`, dihedral transport, and
  Borga's explicit value-inequality characterizations (`containsVincularMid_perm2413_iff`,
  `containsVincularMid_perm3142_iff`, `containsVincularMid_perm3412_iff`).
- **Baxter hierarchy classes**: `Equiv.Perm.IsSeparablePerm`, `Equiv.Perm.IsStrongBaxterPerm`,
  `Equiv.Perm.IsBaxterPerm`, `Equiv.Perm.IsSemiBaxterPerm` and their `PatternPerm` counterparts,
  inclusion theorems (`IsSeparablePerm.isBaxterPerm`, `IsStrongBaxterPerm.isBaxterPerm`,
  `IsBaxterPerm.isSemiBaxterPerm`), and dihedral invariance (`IsBaxterPerm` under reversal,
  complement, and reverse-complement; `IsSeparablePerm` under all dihedral symmetries including
  inversion).
- **Separation witnesses and Chung–Graham–Hoggatt–Kleiman Baxter numbers**:
  `PatternPerm.perm25314`, strictness and incomparability witnesses on `perm3412`, `perm25314`,
  `perm3142`, and `perm2413`, `Nat.baxterNumber` with exact divisibility
  (`Nat.dvd_baxterNumber_sum`) and values for `n ≤ 5`, and exact `S_0`–`S_4` class cardinalities
  (Separable `22`, Strong-Baxter `21`, Baxter `22`, Semi-Baxter `23`).

## References

* Toufik Mansour, Reza Rastegar, *Pattern occurrences in $k$-ary words revisited: a few new and
  old observations*, arXiv:2102.00443 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

private lemma not_exists_quad {α : Type*} [LT α] {P : α → α → α → α → Prop} :
    (¬ ∃ i j k l : α, i < j ∧ j < k ∧ k < l ∧ P i j k l) ↔
      ∀ i j k l : α, i < j → j < k → k < l → ¬ P i j k l :=
  ⟨fun h i j k l hij hjk hkl hp ↦ h ⟨i, j, k, l, hij, hjk, hkl, hp⟩,
   fun h ⟨i, j, k, l, hij, hjk, hkl, hp⟩ ↦ h i j k l hij hjk hkl hp⟩

private lemma not_exists_vincular_quad {n : ℕ} {P : Fin n → Fin n → Fin n → Fin n → Prop} :
    (¬ ∃ i₁ i₂ i₃ i₄ : Fin n, i₁ < i₂ ∧ i₃.val = i₂.val + 1 ∧ i₃ < i₄ ∧ P i₁ i₂ i₃ i₄) ↔
      ∀ i₁ i₂ i₃ i₄ : Fin n, i₁ < i₂ → i₃.val = i₂.val + 1 → i₃ < i₄ → ¬ P i₁ i₂ i₃ i₄ :=
  ⟨fun h i₁ i₂ i₃ i₄ h12 h23 h34 hp ↦ h ⟨i₁, i₂, i₃, i₄, h12, h23, h34, hp⟩,
   fun h ⟨i₁, i₂, i₃, i₄, h12, h23, h34, hp⟩ ↦ h i₁ i₂ i₃ i₄ h12 h23 h34 hp⟩

private lemma strictMono_fin4_iff {α : Type*} [Preorder α] (f : Fin 4 → α) :
    StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 ∧ f 2 < f 3 := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private def pos4 {α : Type*} (i j k l : α) : Fin 4 → α
  | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k | ⟨3, _⟩ => l

private lemma vec4_eq_pos4 {α : Type*} (i₁ i₂ i₃ i₄ : α) (t : Fin 4) :
    ![i₁, i₂, i₃, i₄] t = pos4 i₁ i₂ i₃ i₄ t := by
  fin_cases t <;> rfl

/-! ### Classical `2413` and `3142` dihedral symmetries and index characterizations -/

namespace PatternPerm

section Classical2413And3142

@[simp, grind =] theorem reverse_perm2413 : perm2413.reverse = perm3142 := by decide

@[simp, grind =] theorem reverse_perm3142 : perm3142.reverse = perm2413 := by decide

@[simp, grind =] theorem complement_perm2413 : perm2413.complement = perm3142 := by decide

@[simp, grind =] theorem complement_perm3142 : perm3142.complement = perm2413 := by decide

@[simp, grind =] theorem revComplement_perm2413 : perm2413.revComplement = perm2413 := by decide

@[simp, grind =] theorem revComplement_perm3142 : perm3142.revComplement = perm3142 := by decide

@[simp, grind =] theorem inv_perm2413 : perm2413.inv = perm3142 := by decide

@[simp, grind =] theorem inv_perm3142 : perm3142.inv = perm2413 := by decide

private lemma le_iff_quad {σ π : PatternPerm} (hsz : σ.size = 4) (a b c d : Fin 4)
    (ha : (σ.perm (a.cast hsz.symm)).val = 0)
    (hb : (σ.perm (b.cast hsz.symm)).val = 1)
    (hc : (σ.perm (c.cast hsz.symm)).val = 2)
    (hd : (σ.perm (d.cast hsz.symm)).val = 3) :
    σ ≤ π ↔
      ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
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

/-- `2413` is contained in `π` iff there exist `i < j < k < l` with
`π(k) < π(i) < π(l) < π(j)`. -/
theorem perm2413_le_iff (π : PatternPerm) :
    perm2413 ≤ π ↔
      ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
        π.perm k < π.perm i ∧ π.perm i < π.perm l ∧ π.perm l < π.perm j :=
  le_iff_quad size_perm2413 2 0 3 1
    (val_perm_perm2413 2) (val_perm_perm2413 0) (val_perm_perm2413 3) (val_perm_perm2413 1)

/-- `π` avoids `2413` iff no quadruple `i < j < k < l` satisfies
`π(k) < π(i) < π(l) < π(j)`. -/
theorem avoids_perm2413_iff (π : PatternPerm) :
    π.Avoids perm2413 ↔
      ∀ i j k l : Fin π.size, i < j → j < k → k < l →
        ¬ (π.perm k < π.perm i ∧ π.perm i < π.perm l ∧ π.perm l < π.perm j) :=
  (avoids_iff.trans (perm2413_le_iff π).not).trans not_exists_quad

/-- `3142` is contained in `π` iff there exist `i < j < k < l` with
`π(j) < π(l) < π(i) < π(k)`. -/
theorem perm3142_le_iff (π : PatternPerm) :
    perm3142 ≤ π ↔
      ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
        π.perm j < π.perm l ∧ π.perm l < π.perm i ∧ π.perm i < π.perm k :=
  le_iff_quad size_perm3142 1 3 0 2
    (val_perm_perm3142 1) (val_perm_perm3142 3) (val_perm_perm3142 0) (val_perm_perm3142 2)

/-- `π` avoids `3142` iff no quadruple `i < j < k < l` satisfies
`π(j) < π(l) < π(i) < π(k)`. -/
theorem avoids_perm3142_iff (π : PatternPerm) :
    π.Avoids perm3142 ↔
      ∀ i j k l : Fin π.size, i < j → j < k → k < l →
        ¬ (π.perm j < π.perm l ∧ π.perm l < π.perm i ∧ π.perm i < π.perm k) :=
  (avoids_iff.trans (perm3142_le_iff π).not).trans not_exists_quad

end Classical2413And3142

end PatternPerm

namespace Equiv.Perm

section Classical2413And3142

private lemma containsPattern_lift_exists {n : ℕ} {ω : Perm (Fin n)} {π : PatternPerm}
    {P : Fin n → Prop} (hpos : ∀ hn : 0 < n, π ≤ PatternPerm.ofPerm hn ω ↔ ∃ i, P i) :
    ω.ContainsPattern π ↔ ∃ i, P i := by
  by_cases hn : 0 < n
  · rw [containsPattern_iff_le_ofPerm hn, hpos hn]
  · exact ⟨fun ⟨h, _⟩ ↦ absurd h hn, fun ⟨i, _⟩ ↦ absurd ((Nat.zero_le _).trans_lt i.isLt) hn⟩

/-- `ω : Perm (Fin n)` contains `2413` iff there exist `i < j < k < l` with
`ω k < ω i < ω l < ω j`. -/
theorem containsPattern_perm2413_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern PatternPerm.perm2413 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω k < ω i ∧ ω i < ω l ∧ ω l < ω j :=
  containsPattern_lift_exists fun hn ↦ PatternPerm.perm2413_le_iff (PatternPerm.ofPerm hn ω)

/-- `ω : Perm (Fin n)` avoids `2413` iff no quadruple `i < j < k < l` satisfies
`ω k < ω i < ω l < ω j`. -/
theorem avoidsPattern_perm2413_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm2413 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω k < ω i ∧ ω i < ω l ∧ ω l < ω j) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm2413_iff ω).not.trans not_exists_quad)

/-- `ω : Perm (Fin n)` contains `3142` iff there exist `i < j < k < l` with
`ω j < ω l < ω i < ω k`. -/
theorem containsPattern_perm3142_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern PatternPerm.perm3142 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω j < ω l ∧ ω l < ω i ∧ ω i < ω k :=
  containsPattern_lift_exists fun hn ↦ PatternPerm.perm3142_le_iff (PatternPerm.ofPerm hn ω)

/-- `ω : Perm (Fin n)` avoids `3142` iff no quadruple `i < j < k < l` satisfies
`ω j < ω l < ω i < ω k`. -/
theorem avoidsPattern_perm3142_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm3142 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω j < ω l ∧ ω l < ω i ∧ ω i < ω k) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm3142_iff ω).not.trans not_exists_quad)

end Classical2413And3142

/-! ### Middle-adjacent length-4 vincular patterns -/

section VincularMid

/-- A permutation `σ : Perm (Fin n)` contains the middle-adjacent length-4 vincular pattern
`τ(0) \underbracket{τ(1) τ(2)} τ(3)` (requiring `τ.size = 4`) when there exist indices
`i₁ < i₂ < i₃ < i₄` in `Fin n` with `i₃.val = i₂.val + 1` such that `(σ i₁, σ i₂, σ i₃, σ i₄)`
is order-isomorphic to `τ`. -/
def ContainsVincularMid {n : ℕ} (σ : Perm (Fin n)) (τ : PatternPerm) : Prop :=
  ∃ hsz : τ.size = 4, ∃ i₁ i₂ i₃ i₄ : Fin n,
    i₁ < i₂ ∧ i₃.val = i₂.val + 1 ∧ i₃ < i₄ ∧
      IsOrderIsomorphic (fun k : Fin 4 ↦ σ (![i₁, i₂, i₃, i₄] k))
        (fun k : Fin 4 ↦ τ.perm (k.cast hsz.symm))

/-- A permutation `σ : Perm (Fin n)` avoids the middle-adjacent length-4 vincular pattern `τ` when
it does not contain `τ` as a middle-adjacent vincular occurrence. -/
def AvoidsVincularMid {n : ℕ} (σ : Perm (Fin n)) (τ : PatternPerm) : Prop :=
  ¬ σ.ContainsVincularMid τ

/-- Definitional unfolding of `Equiv.Perm.ContainsVincularMid`. -/
theorem containsVincularMid_def {n : ℕ} (σ : Perm (Fin n)) (τ : PatternPerm) :
    σ.ContainsVincularMid τ ↔
      ∃ hsz : τ.size = 4, ∃ i₁ i₂ i₃ i₄ : Fin n,
        i₁ < i₂ ∧ i₃.val = i₂.val + 1 ∧ i₃ < i₄ ∧
          IsOrderIsomorphic (fun k : Fin 4 ↦ σ (![i₁, i₂, i₃, i₄] k))
            (fun k : Fin 4 ↦ τ.perm (k.cast hsz.symm)) := Iff.rfl

/-- Definitional unfolding of `Equiv.Perm.AvoidsVincularMid`. -/
theorem avoidsVincularMid_def {n : ℕ} (σ : Perm (Fin n)) (τ : PatternPerm) :
    σ.AvoidsVincularMid τ ↔ ¬ σ.ContainsVincularMid τ := Iff.rfl

@[simp, grind =] theorem avoidsVincularMid_iff {n : ℕ} (σ : Perm (Fin n)) (τ : PatternPerm) :
    σ.AvoidsVincularMid τ ↔ ¬ σ.ContainsVincularMid τ := Iff.rfl

/-- Computable decidability of `Equiv.Perm.ContainsVincularMid`, short-circuiting on `i₁ < i₂` and
`i₂ + 1 < n`. -/
instance instDecidableContainsVincularMid {n : ℕ} (σ : Perm (Fin n)) (τ : PatternPerm) :
    Decidable (σ.ContainsVincularMid τ) :=
  if hsz : τ.size = 4 then
    decidable_of_iff
      (∃ i₁ : Fin n, ∃ i₂ : Fin n, i₁ < i₂ ∧ ∃ h3 : i₂.val + 1 < n,
        ∃ i₄ : Fin n, (⟨i₂.val + 1, h3⟩ : Fin n) < i₄ ∧
          ∀ a b : Fin 4,
            σ (![i₁, i₂, ⟨i₂.val + 1, h3⟩, i₄] a) <
                σ (![i₁, i₂, ⟨i₂.val + 1, h3⟩, i₄] b) ↔
              τ.perm (a.cast hsz.symm) < τ.perm (b.cast hsz.symm))
      ⟨fun ⟨i₁, i₂, h12, h3, i₄, h34, hiso⟩ ↦
        ⟨hsz, i₁, i₂, ⟨i₂.val + 1, h3⟩, i₄, h12, rfl, h34, (isOrderIsomorphic_def _ _).mpr hiso⟩,
       fun ⟨_, i₁, i₂, i₃, i₄, h12, h23, h34, hiso⟩ ↦ by
         have h3 : i₂.val + 1 < n := h23 ▸ i₃.isLt
         have hi₃ : i₃ = ⟨i₂.val + 1, h3⟩ := Fin.ext h23
         subst hi₃
         exact ⟨i₁, i₂, h12, h3, i₄, h34, (isOrderIsomorphic_def _ _).mp hiso⟩⟩
  else isFalse fun ⟨h, _⟩ ↦ hsz h

/-- Computable decidability of `Equiv.Perm.AvoidsVincularMid`. -/
instance instDecidableAvoidsVincularMid {n : ℕ} (σ : Perm (Fin n)) (τ : PatternPerm) :
    Decidable (σ.AvoidsVincularMid τ) :=
  inferInstanceAs (Decidable (¬ σ.ContainsVincularMid τ))

/-- A middle-vincular pattern contained in a permutation has size `4`. -/
theorem size_eq_four_of_containsVincularMid {n : ℕ} {σ : Perm (Fin n)} {τ : PatternPerm}
    (h : σ.ContainsVincularMid τ) : τ.size = 4 := h.1

/-- Any permutation containing a middle-vincular pattern has length at least `4`. -/
theorem four_le_of_containsVincularMid {n : ℕ} {σ : Perm (Fin n)} {τ : PatternPerm}
    (h : σ.ContainsVincularMid τ) : 4 ≤ n := by
  rcases h with ⟨_, i₁, i₂, i₃, i₄, h12, h23, h34, _⟩
  have h1 : i₁.val < i₂.val := h12
  have h2 : i₂.val + 1 = i₃.val := h23.symm
  have h3 : i₃.val < i₄.val := h34
  have h4 : i₄.val < n := i₄.isLt
  omega

/-- No permutation contains a middle-vincular pattern of size different from `4`. -/
theorem not_containsVincularMid_of_size_ne_four {n : ℕ} (σ : Perm (Fin n)) {τ : PatternPerm}
    (h : τ.size ≠ 4) : ¬ σ.ContainsVincularMid τ :=
  fun hc ↦ h (size_eq_four_of_containsVincularMid hc)

/-- Every permutation avoids every middle-vincular pattern of size different from `4`. -/
theorem avoidsVincularMid_of_size_ne_four {n : ℕ} (σ : Perm (Fin n)) {τ : PatternPerm}
    (h : τ.size ≠ 4) : σ.AvoidsVincularMid τ :=
  not_containsVincularMid_of_size_ne_four σ h

/-- No permutation of length `< 4` contains a middle-vincular pattern. -/
theorem not_containsVincularMid_of_lt_four {n : ℕ} (σ : Perm (Fin n)) (τ : PatternPerm)
    (hn : n < 4) : ¬ σ.ContainsVincularMid τ :=
  fun hc ↦ not_le_of_gt hn (four_le_of_containsVincularMid hc)

/-- Every permutation of length `< 4` avoids every middle-vincular pattern. -/
theorem avoidsVincularMid_of_lt_four {n : ℕ} (σ : Perm (Fin n)) (τ : PatternPerm) (hn : n < 4) :
    σ.AvoidsVincularMid τ :=
  not_containsVincularMid_of_lt_four σ τ hn

@[simp] theorem not_containsVincularMid_zero (σ : Perm (Fin 0)) (τ : PatternPerm) :
    ¬ σ.ContainsVincularMid τ :=
  not_containsVincularMid_of_lt_four σ τ (by decide)

/-- The empty permutation on `Fin 0` avoids every middle-vincular pattern. -/
theorem avoidsVincularMid_zero (σ : Perm (Fin 0)) (τ : PatternPerm) : σ.AvoidsVincularMid τ :=
  not_containsVincularMid_zero σ τ

/-- Order-embedding characterization of `ContainsVincularMid` for all `n : ℕ`. -/
theorem containsVincularMid_iff_exists_orderEmbedding {n : ℕ} (σ : Perm (Fin n))
    (τ : PatternPerm) :
    σ.ContainsVincularMid τ ↔
      ∃ hsz : τ.size = 4, ∃ e : Fin 4 ↪o Fin n,
        (e 2).val = (e 1).val + 1 ∧
          IsOrderIsomorphic (fun k : Fin 4 ↦ σ (e k))
            (fun k : Fin 4 ↦ τ.perm (k.cast hsz.symm)) := by
  constructor
  · rintro ⟨hsz, i₁, i₂, i₃, i₄, h12, h23, h34, hiso⟩
    have hsm : StrictMono ![i₁, i₂, i₃, i₄] := by
      rw [strictMono_fin4_iff]
      refine ⟨h12, ?_, h34⟩
      change i₂.val < i₃.val; omega
    refine ⟨hsz, OrderEmbedding.ofStrictMono ![i₁, i₂, i₃, i₄] hsm, h23, hiso⟩
  · rintro ⟨hsz, e, h23, hiso⟩
    refine ⟨hsz, e 0, e 1, e 2, e 3,
      e.strictMono (by decide : (0 : Fin 4) < 1), h23,
      e.strictMono (by decide : (2 : Fin 4) < 3), fun a b ↦ ?_⟩
    have ha : ![e 0, e 1, e 2, e 3] a = e a := by fin_cases a <;> rfl
    have hb : ![e 0, e 1, e 2, e 3] b = e b := by fin_cases b <;> rfl
    simpa only [ha, hb] using hiso a b

/-- Standardization characterization of `ContainsVincularMid` via `PatternPerm.ofTuple`. -/
theorem containsVincularMid_iff_exists_ofTuple_eq {n : ℕ} (σ : Perm (Fin n)) (τ : PatternPerm) :
    σ.ContainsVincularMid τ ↔
      ∃ e : Fin 4 ↪o Fin n, (e 2).val = (e 1).val + 1 ∧
        PatternPerm.ofTuple (by decide : 0 < 4) (fun k : Fin 4 ↦ σ (e k))
          (σ.injective.comp e.injective) = τ := by
  rw [containsVincularMid_iff_exists_orderEmbedding]
  constructor
  · rintro ⟨hsz, e, h23, hiso⟩
    refine ⟨e, h23, (PatternPerm.ofTuple_eq_of_isOrderIsomorphic (by decide : 0 < 4)
      (σ.injective.comp e.injective) hsz fun i j ↦ ?_).symm⟩
    exact (hiso i j).symm
  · rintro ⟨e, h23, heq⟩
    have hsz : τ.size = 4 := by rw [← heq, PatternPerm.size_ofTuple]
    refine ⟨hsz, e, h23, ?_⟩
    have hiso := (isOrderIsomorphic_def _ _).mp
      (PatternPerm.isOrderIsomorphic_ofTuple (by decide : 0 < 4)
        (fun k : Fin 4 ↦ σ (e k)) (σ.injective.comp e.injective))
    have hval := (PatternPerm.ext_iff.mp heq).2
    refine (isOrderIsomorphic_def _ _).mpr fun i j ↦ (hiso i j).symm.trans ?_
    change ((PatternPerm.ofTuple (by decide : 0 < 4) (fun k : Fin 4 ↦ σ (e k))
        (σ.injective.comp e.injective)).perm i).val <
      ((PatternPerm.ofTuple (by decide : 0 < 4) (fun k : Fin 4 ↦ σ (e k))
        (σ.injective.comp e.injective)).perm j).val ↔
      (τ.perm (i.cast hsz.symm)).val < (τ.perm (j.cast hsz.symm)).val
    rw [hval i, hval j]; rfl

/-- Standardization characterization of `AvoidsVincularMid` via `PatternPerm.ofTuple`. -/
theorem avoidsVincularMid_iff_forall_ofTuple_ne {n : ℕ} (σ : Perm (Fin n)) (τ : PatternPerm) :
    σ.AvoidsVincularMid τ ↔
      ∀ e : Fin 4 ↪o Fin n, (e 2).val = (e 1).val + 1 →
        PatternPerm.ofTuple (by decide : 0 < 4) (fun k : Fin 4 ↦ σ (e k))
          (σ.injective.comp e.injective) ≠ τ := by
  rw [avoidsVincularMid_iff, containsVincularMid_iff_exists_ofTuple_eq, not_exists]
  exact forall_congr' fun _ ↦ not_and

/-- Every middle-adjacent vincular occurrence is a classical pattern occurrence. -/
theorem ContainsVincularMid.containsPattern {n : ℕ} {σ : Perm (Fin n)} {τ : PatternPerm}
    (h : σ.ContainsVincularMid τ) : σ.ContainsPattern τ := by
  rcases (containsVincularMid_iff_exists_orderEmbedding σ τ).mp h with ⟨hsz, e, _, hiso⟩
  rw [containsPattern_iff_exists_orderEmbedding]
  refine ⟨(Fin.castOrderIso hsz).toOrderEmbedding.trans e, fun i j ↦ ?_⟩
  change σ (e (i.cast hsz)) < σ (e (j.cast hsz)) ↔ τ.perm i < τ.perm j
  simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using hiso (i.cast hsz) (j.cast hsz)

/-- Avoiding a classical pattern implies avoiding its middle-adjacent vincular version. -/
theorem AvoidsPattern.avoidsVincularMid {n : ℕ} {σ : Perm (Fin n)} {τ : PatternPerm}
    (h : σ.AvoidsPattern τ) : σ.AvoidsVincularMid τ :=
  fun hc ↦ h hc.containsPattern

/-- For `n ≤ 4` and a length-4 pattern `τ`, vincular middle-adjacency agrees with classical
pattern containment. -/
theorem containsVincularMid_iff_containsPattern_of_le_four {n : ℕ} (hn : n ≤ 4)
    (σ : Perm (Fin n)) {τ : PatternPerm} (hτ : τ.size = 4) :
    σ.ContainsVincularMid τ ↔ σ.ContainsPattern τ := by
  refine ⟨ContainsVincularMid.containsPattern, fun h ↦ ?_⟩
  rcases (containsPattern_iff_exists_orderEmbedding σ τ).mp h with ⟨e, hiso⟩
  have h4le : 4 ≤ n := by
    simpa [hτ] using Fintype.card_le_of_injective e e.injective
  have hn4 : n = 4 := le_antisymm hn h4le
  subst hn4
  let e' : Fin 4 ↪o Fin 4 := (Fin.castOrderIso hτ.symm).toOrderEmbedding.trans e
  have hid : (e' : Fin 4 → Fin 4) = id := e'.strictMono.eq_id
  refine (containsVincularMid_iff_exists_orderEmbedding σ τ).mpr ⟨hτ, e', ?_, fun i j ↦ ?_⟩
  · have h2 : e' 2 = 2 := congrFun hid 2
    have h1 : e' 1 = 1 := congrFun hid 1
    rw [h2, h1]; rfl
  · simpa [e'] using hiso (i.cast hτ.symm) (j.cast hτ.symm)

/-- For `n ≤ 4` and a length-4 pattern `τ`, vincular middle-adjacency avoidance agrees with
classical pattern avoidance. -/
theorem avoidsVincularMid_iff_avoidsPattern_of_le_four {n : ℕ} (hn : n ≤ 4)
    (σ : Perm (Fin n)) {τ : PatternPerm} (hτ : τ.size = 4) :
    σ.AvoidsVincularMid τ ↔ σ.AvoidsPattern τ :=
  (avoidsVincularMid_iff σ τ).trans
    ((containsVincularMid_iff_containsPattern_of_le_four hn σ hτ).not.trans
      (avoidsPattern_iff σ τ).symm)

private lemma containsVincularMid_mul_revPerm_imp {n : ℕ} (σ : Perm (Fin n)) (τ : PatternPerm)
    (h : (σ * Fin.revPerm).ContainsVincularMid τ) : σ.ContainsVincularMid τ.reverse := by
  rcases h with ⟨hsz, i₁, i₂, i₃, i₄, h12, h23, h34, hiso⟩
  have hrev23 : i₂.rev.val = i₃.rev.val + 1 := by
    simp only [Fin.val_rev]
    have hlt : i₃.val < n := i₃.isLt
    omega
  refine ⟨by rw [PatternPerm.size_reverse, hsz], i₄.rev, i₃.rev, i₂.rev, i₁.rev,
    Fin.rev_lt_rev.mpr h34, hrev23, Fin.rev_lt_rev.mpr h12, fun a b ↦ ?_⟩
  have ha : ![i₄.rev, i₃.rev, i₂.rev, i₁.rev] a = (![i₁, i₂, i₃, i₄] a.rev).rev := by
    fin_cases a <;> rfl
  have hb : ![i₄.rev, i₃.rev, i₂.rev, i₁.rev] b = (![i₁, i₂, i₃, i₄] b.rev).rev := by
    fin_cases b <;> rfl
  have hl : σ (![i₄.rev, i₃.rev, i₂.rev, i₁.rev] a) =
      (σ * Fin.revPerm : Perm (Fin n)) (![i₁, i₂, i₃, i₄] a.rev) := by
    rw [ha, Perm.mul_apply, Fin.revPerm_apply]
  have hr : σ (![i₄.rev, i₃.rev, i₂.rev, i₁.rev] b) =
      (σ * Fin.revPerm : Perm (Fin n)) (![i₁, i₂, i₃, i₄] b.rev) := by
    rw [hb, Perm.mul_apply, Fin.revPerm_apply]
  dsimp only
  rw [hl, hr, hiso a.rev b.rev]
  have hcast : ∀ t : Fin 4, (t.cast hsz.symm).rev = t.rev.cast hsz.symm := fun t ↦
    Fin.ext (by simp only [Fin.val_rev, Fin.val_cast, hsz])
  have hr1 : (τ.reverse.perm (a.cast hsz.symm)).val = (τ.perm (a.rev.cast hsz.symm)).val := by
    have h1 := congrArg Fin.val (PatternPerm.perm_reverse_apply τ (a.cast hsz.symm))
    rwa [hcast a] at h1
  have hr2 : (τ.reverse.perm (b.cast hsz.symm)).val = (τ.perm (b.rev.cast hsz.symm)).val := by
    have h2 := congrArg Fin.val (PatternPerm.perm_reverse_apply τ (b.cast hsz.symm))
    rwa [hcast b] at h2
  simp only [Fin.lt_def, hr1, hr2]

/-- Reversing positions (`σ * Fin.revPerm`) reflects `ContainsVincularMid` via `τ.reverse`. -/
theorem containsVincularMid_mul_revPerm_iff {n : ℕ} (σ : Perm (Fin n)) (τ : PatternPerm) :
    (σ * Fin.revPerm).ContainsVincularMid τ ↔ σ.ContainsVincularMid τ.reverse :=
  ⟨containsVincularMid_mul_revPerm_imp σ τ, fun h ↦ by
    have hrev : σ * Fin.revPerm * Fin.revPerm = σ := by ext x; simp
    have h' := containsVincularMid_mul_revPerm_imp (σ * Fin.revPerm) τ.reverse (hrev.symm ▸ h)
    rwa [PatternPerm.reverse_reverse] at h'⟩

/-- Reversing positions (`σ * Fin.revPerm`) reflects `AvoidsVincularMid` via `τ.reverse`. -/
theorem avoidsVincularMid_mul_revPerm_iff {n : ℕ} (σ : Perm (Fin n)) (τ : PatternPerm) :
    (σ * Fin.revPerm).AvoidsVincularMid τ ↔ σ.AvoidsVincularMid τ.reverse :=
  (avoidsVincularMid_iff _ _).trans
    ((containsVincularMid_mul_revPerm_iff σ τ).not.trans (avoidsVincularMid_iff _ _).symm)

private lemma containsVincularMid_revPerm_mul_imp {n : ℕ} (σ : Perm (Fin n)) (τ : PatternPerm)
    (h : (Fin.revPerm * σ).ContainsVincularMid τ) : σ.ContainsVincularMid τ.complement := by
  rcases h with ⟨hsz, i₁, i₂, i₃, i₄, h12, h23, h34, hiso⟩
  refine ⟨by rw [PatternPerm.size_complement, hsz], i₁, i₂, i₃, i₄, h12, h23, h34, fun a b ↦ ?_⟩
  have hL : (σ (![i₁, i₂, i₃, i₄] a) < σ (![i₁, i₂, i₃, i₄] b)) ↔
      ((Fin.revPerm * σ : Perm (Fin n)) (![i₁, i₂, i₃, i₄] b) <
        (Fin.revPerm * σ : Perm (Fin n)) (![i₁, i₂, i₃, i₄] a)) := by
    rw [Perm.mul_apply, Perm.mul_apply, Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
  have hc1 : (τ.complement.perm (a.cast (by rw [PatternPerm.size_complement, hsz]))).val =
      ((τ.perm (a.cast hsz.symm)).rev).val :=
    congrArg Fin.val (PatternPerm.perm_complement_apply τ (a.cast hsz.symm))
  have hc2 : (τ.complement.perm (b.cast (by rw [PatternPerm.size_complement, hsz]))).val =
      ((τ.perm (b.cast hsz.symm)).rev).val :=
    congrArg Fin.val (PatternPerm.perm_complement_apply τ (b.cast hsz.symm))
  dsimp only
  rw [hL, hiso b a]
  simp only [Fin.lt_def, hc1, hc2, Fin.val_rev]
  have ha : (τ.perm (a.cast hsz.symm)).val < τ.size := (τ.perm _).isLt
  have hb : (τ.perm (b.cast hsz.symm)).val < τ.size := (τ.perm _).isLt
  omega

/-- Complementing values (`Fin.revPerm * σ`) reflects `ContainsVincularMid` via `τ.complement`. -/
theorem containsVincularMid_revPerm_mul_iff {n : ℕ} (σ : Perm (Fin n)) (τ : PatternPerm) :
    (Fin.revPerm * σ).ContainsVincularMid τ ↔ σ.ContainsVincularMid τ.complement :=
  ⟨containsVincularMid_revPerm_mul_imp σ τ, fun h ↦ by
    have hrev : Fin.revPerm * (Fin.revPerm * σ) = σ := by ext x; simp
    have h' := containsVincularMid_revPerm_mul_imp (Fin.revPerm * σ) τ.complement (hrev.symm ▸ h)
    rwa [PatternPerm.complement_complement] at h'⟩

/-- Complementing values (`Fin.revPerm * σ`) reflects `AvoidsVincularMid` via `τ.complement`. -/
theorem avoidsVincularMid_revPerm_mul_iff {n : ℕ} (σ : Perm (Fin n)) (τ : PatternPerm) :
    (Fin.revPerm * σ).AvoidsVincularMid τ ↔ σ.AvoidsVincularMid τ.complement :=
  (avoidsVincularMid_iff _ _).trans
    ((containsVincularMid_revPerm_mul_iff σ τ).not.trans (avoidsVincularMid_iff _ _).symm)

/-- Reverse-complement (`Fin.revPerm * σ * Fin.revPerm`) reflects `ContainsVincularMid` via
`τ.revComplement`. -/
theorem containsVincularMid_revComplement_iff {n : ℕ} (σ : Perm (Fin n)) (τ : PatternPerm) :
    (Fin.revPerm * σ * Fin.revPerm).ContainsVincularMid τ ↔
      σ.ContainsVincularMid τ.revComplement := by
  rw [containsVincularMid_mul_revPerm_iff, containsVincularMid_revPerm_mul_iff,
    PatternPerm.revComplement_def]

/-- Reverse-complement (`Fin.revPerm * σ * Fin.revPerm`) reflects `AvoidsVincularMid` via
`τ.revComplement`. -/
theorem avoidsVincularMid_revComplement_iff {n : ℕ} (σ : Perm (Fin n)) (τ : PatternPerm) :
    (Fin.revPerm * σ * Fin.revPerm).AvoidsVincularMid τ ↔
      σ.AvoidsVincularMid τ.revComplement :=
  (avoidsVincularMid_iff _ _).trans
    ((containsVincularMid_revComplement_iff σ τ).not.trans (avoidsVincularMid_iff _ _).symm)

private lemma containsVincularMid_iff_quad {n : ℕ} (σ : Perm (Fin n)) {τ : PatternPerm}
    (hsz : τ.size = 4) (a b c d : Fin 4)
    (ha : (τ.perm (a.cast hsz.symm)).val = 0)
    (hb : (τ.perm (b.cast hsz.symm)).val = 1)
    (hc : (τ.perm (c.cast hsz.symm)).val = 2)
    (hd : (τ.perm (d.cast hsz.symm)).val = 3) :
    σ.ContainsVincularMid τ ↔
      ∃ i₁ i₂ i₃ i₄ : Fin n, i₁ < i₂ ∧ i₃.val = i₂.val + 1 ∧ i₃ < i₄ ∧
        σ (pos4 i₁ i₂ i₃ i₄ a) < σ (pos4 i₁ i₂ i₃ i₄ b) ∧
        σ (pos4 i₁ i₂ i₃ i₄ b) < σ (pos4 i₁ i₂ i₃ i₄ c) ∧
        σ (pos4 i₁ i₂ i₃ i₄ c) < σ (pos4 i₁ i₂ i₃ i₄ d) := by
  cases τ with
  | mk m hm p =>
    dsimp only at hsz ha hb hc hd; subst hsz
    have ha' : p a = 0 := Fin.ext ha; have hb' : p b = 1 := Fin.ext hb
    have hc' : p c = 2 := Fin.ext hc; have hd' : p d = 3 := Fin.ext hd
    have h0 : p.symm 0 = a := (Equiv.symm_apply_eq p).mpr ha'.symm
    have h1 : p.symm 1 = b := (Equiv.symm_apply_eq p).mpr hb'.symm
    have h2 : p.symm 2 = c := (Equiv.symm_apply_eq p).mpr hc'.symm
    have h3 : p.symm 3 = d := (Equiv.symm_apply_eq p).mpr hd'.symm
    rw [containsVincularMid_def]
    constructor
    · rintro ⟨_, i₁, i₂, i₃, i₄, h12, h23, h34, hiso⟩
      refine ⟨i₁, i₂, i₃, i₄, h12, h23, h34, ?_, ?_, ?_⟩
      · rw [← vec4_eq_pos4, ← vec4_eq_pos4, (isOrderIsomorphic_def _ _).mp hiso a b]
        change p a < p b; rw [ha', hb']; decide
      · rw [← vec4_eq_pos4, ← vec4_eq_pos4, (isOrderIsomorphic_def _ _).mp hiso b c]
        change p b < p c; rw [hb', hc']; decide
      · rw [← vec4_eq_pos4, ← vec4_eq_pos4, (isOrderIsomorphic_def _ _).mp hiso c d]
        change p c < p d; rw [hc', hd']; decide
    · rintro ⟨i₁, i₂, i₃, i₄, h12, h23, h34, hab, hbc, hcd⟩
      refine ⟨rfl, i₁, i₂, i₃, i₄, h12, h23, h34, (isOrderIsomorphic_def _ _).mpr fun u v ↦ ?_⟩
      have hsm : StrictMono (fun x : Fin 4 ↦ σ (pos4 i₁ i₂ i₃ i₄ (p.symm x))) :=
        (strictMono_fin4_iff _).mpr
          ⟨by simpa [h0, h1] using hab, by simpa [h1, h2] using hbc, by simpa [h2, h3] using hcd⟩
      dsimp only
      rw [vec4_eq_pos4, vec4_eq_pos4]
      simpa only [Fin.cast_refl, id_eq, Equiv.symm_apply_apply] using
        hsm.lt_iff_lt (a := p u) (b := p v)

/-- `σ` contains the middle-adjacent vincular pattern `2\underbracket{41}3` iff there exist indices
`i₁ < i₂ < i₃ < i₄` with `i₃.val = i₂.val + 1` and `σ i₃ < σ i₁ < σ i₄ < σ i₂`. -/
theorem containsVincularMid_perm2413_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ.ContainsVincularMid PatternPerm.perm2413 ↔
      ∃ i₁ i₂ i₃ i₄ : Fin n, i₁ < i₂ ∧ i₃.val = i₂.val + 1 ∧ i₃ < i₄ ∧
        σ i₃ < σ i₁ ∧ σ i₁ < σ i₄ ∧ σ i₄ < σ i₂ :=
  containsVincularMid_iff_quad σ PatternPerm.size_perm2413 2 0 3 1
    (PatternPerm.val_perm_perm2413 2) (PatternPerm.val_perm_perm2413 0)
    (PatternPerm.val_perm_perm2413 3) (PatternPerm.val_perm_perm2413 1)

/-- `σ` avoids the middle-adjacent vincular pattern `2\underbracket{41}3` iff no quadruple
`i₁ < i₂`, `i₃.val = i₂.val + 1`, `i₃ < i₄` satisfies `σ i₃ < σ i₁ < σ i₄ < σ i₂`. -/
theorem avoidsVincularMid_perm2413_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ.AvoidsVincularMid PatternPerm.perm2413 ↔
      ∀ i₁ i₂ i₃ i₄ : Fin n, i₁ < i₂ → i₃.val = i₂.val + 1 → i₃ < i₄ →
        ¬ (σ i₃ < σ i₁ ∧ σ i₁ < σ i₄ ∧ σ i₄ < σ i₂) :=
  (avoidsVincularMid_iff _ _).trans
    ((containsVincularMid_perm2413_iff σ).not.trans not_exists_vincular_quad)

/-- `σ` contains the middle-adjacent vincular pattern `3\underbracket{14}2` iff there exist indices
`i₁ < i₂ < i₃ < i₄` with `i₃.val = i₂.val + 1` and `σ i₂ < σ i₄ < σ i₁ < σ i₃`. -/
theorem containsVincularMid_perm3142_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ.ContainsVincularMid PatternPerm.perm3142 ↔
      ∃ i₁ i₂ i₃ i₄ : Fin n, i₁ < i₂ ∧ i₃.val = i₂.val + 1 ∧ i₃ < i₄ ∧
        σ i₂ < σ i₄ ∧ σ i₄ < σ i₁ ∧ σ i₁ < σ i₃ :=
  containsVincularMid_iff_quad σ PatternPerm.size_perm3142 1 3 0 2
    (PatternPerm.val_perm_perm3142 1) (PatternPerm.val_perm_perm3142 3)
    (PatternPerm.val_perm_perm3142 0) (PatternPerm.val_perm_perm3142 2)

/-- `σ` avoids the middle-adjacent vincular pattern `3\underbracket{14}2` iff no quadruple
`i₁ < i₂`, `i₃.val = i₂.val + 1`, `i₃ < i₄` satisfies `σ i₂ < σ i₄ < σ i₁ < σ i₃`. -/
theorem avoidsVincularMid_perm3142_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ.AvoidsVincularMid PatternPerm.perm3142 ↔
      ∀ i₁ i₂ i₃ i₄ : Fin n, i₁ < i₂ → i₃.val = i₂.val + 1 → i₃ < i₄ →
        ¬ (σ i₂ < σ i₄ ∧ σ i₄ < σ i₁ ∧ σ i₁ < σ i₃) :=
  (avoidsVincularMid_iff _ _).trans
    ((containsVincularMid_perm3142_iff σ).not.trans not_exists_vincular_quad)

/-- `σ` contains the middle-adjacent vincular pattern `3\underbracket{41}2` iff there exist indices
`i₁ < i₂ < i₃ < i₄` with `i₃.val = i₂.val + 1` and `σ i₃ < σ i₄ < σ i₁ < σ i₂`. -/
theorem containsVincularMid_perm3412_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ.ContainsVincularMid PatternPerm.perm3412 ↔
      ∃ i₁ i₂ i₃ i₄ : Fin n, i₁ < i₂ ∧ i₃.val = i₂.val + 1 ∧ i₃ < i₄ ∧
        σ i₃ < σ i₄ ∧ σ i₄ < σ i₁ ∧ σ i₁ < σ i₂ :=
  containsVincularMid_iff_quad σ PatternPerm.size_perm3412 2 3 0 1
    (PatternPerm.val_perm_perm3412 2) (PatternPerm.val_perm_perm3412 3)
    (PatternPerm.val_perm_perm3412 0) (PatternPerm.val_perm_perm3412 1)

/-- `σ` avoids the middle-adjacent vincular pattern `3\underbracket{41}2` iff no quadruple
`i₁ < i₂`, `i₃.val = i₂.val + 1`, `i₃ < i₄` satisfies `σ i₃ < σ i₄ < σ i₁ < σ i₂`. -/
theorem avoidsVincularMid_perm3412_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ.AvoidsVincularMid PatternPerm.perm3412 ↔
      ∀ i₁ i₂ i₃ i₄ : Fin n, i₁ < i₂ → i₃.val = i₂.val + 1 → i₃ < i₄ →
        ¬ (σ i₃ < σ i₄ ∧ σ i₄ < σ i₁ ∧ σ i₁ < σ i₂) :=
  (avoidsVincularMid_iff _ _).trans
    ((containsVincularMid_perm3412_iff σ).not.trans not_exists_vincular_quad)

end VincularMid

/-! ### Separable, strong-Baxter, Baxter, and semi-Baxter permutations (`Equiv.Perm`) -/

section BaxterHierarchy

/-- A permutation `σ : Perm (Fin n)` is *separable* when it avoids both `2413` and `3142`. -/
def IsSeparablePerm {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  σ.AvoidsPattern PatternPerm.perm2413 ∧ σ.AvoidsPattern PatternPerm.perm3142

/-- A permutation `σ : Perm (Fin n)` is *strong-Baxter* when it avoids the three middle-adjacent
vincular patterns `2\underbracket{41}3`, `3\underbracket{14}2`, and `3\underbracket{41}2`. -/
def IsStrongBaxterPerm {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  σ.AvoidsVincularMid PatternPerm.perm2413 ∧
    σ.AvoidsVincularMid PatternPerm.perm3142 ∧
    σ.AvoidsVincularMid PatternPerm.perm3412

/-- A permutation `σ : Perm (Fin n)` is *Baxter* when it avoids the two middle-adjacent vincular
patterns `2\underbracket{41}3` and `3\underbracket{14}2`. -/
def IsBaxterPerm {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  σ.AvoidsVincularMid PatternPerm.perm2413 ∧ σ.AvoidsVincularMid PatternPerm.perm3142

/-- A permutation `σ : Perm (Fin n)` is *semi-Baxter* when it avoids the middle-adjacent vincular
pattern `2\underbracket{41}3`. -/
def IsSemiBaxterPerm {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  σ.AvoidsVincularMid PatternPerm.perm2413

/-- Definitional unfolding of `Equiv.Perm.IsSeparablePerm`. -/
theorem isSeparablePerm_def {n : ℕ} (σ : Perm (Fin n)) :
    σ.IsSeparablePerm ↔
      σ.AvoidsPattern PatternPerm.perm2413 ∧ σ.AvoidsPattern PatternPerm.perm3142 := Iff.rfl

/-- Definitional unfolding of `Equiv.Perm.IsStrongBaxterPerm`. -/
theorem isStrongBaxterPerm_def {n : ℕ} (σ : Perm (Fin n)) :
    σ.IsStrongBaxterPerm ↔
      σ.AvoidsVincularMid PatternPerm.perm2413 ∧
        σ.AvoidsVincularMid PatternPerm.perm3142 ∧
        σ.AvoidsVincularMid PatternPerm.perm3412 := Iff.rfl

/-- Definitional unfolding of `Equiv.Perm.IsBaxterPerm`. -/
theorem isBaxterPerm_def {n : ℕ} (σ : Perm (Fin n)) :
    σ.IsBaxterPerm ↔
      σ.AvoidsVincularMid PatternPerm.perm2413 ∧ σ.AvoidsVincularMid PatternPerm.perm3142 := Iff.rfl

/-- Definitional unfolding of `Equiv.Perm.IsSemiBaxterPerm`. -/
theorem isSemiBaxterPerm_def {n : ℕ} (σ : Perm (Fin n)) :
    σ.IsSemiBaxterPerm ↔ σ.AvoidsVincularMid PatternPerm.perm2413 := Iff.rfl

@[simp, grind =] theorem isSeparablePerm_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ.IsSeparablePerm ↔
      σ.AvoidsPattern PatternPerm.perm2413 ∧ σ.AvoidsPattern PatternPerm.perm3142 := Iff.rfl

@[simp, grind =] theorem isStrongBaxterPerm_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ.IsStrongBaxterPerm ↔
      σ.AvoidsVincularMid PatternPerm.perm2413 ∧
        σ.AvoidsVincularMid PatternPerm.perm3142 ∧
        σ.AvoidsVincularMid PatternPerm.perm3412 := Iff.rfl

@[simp, grind =] theorem isBaxterPerm_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ.IsBaxterPerm ↔
      σ.AvoidsVincularMid PatternPerm.perm2413 ∧ σ.AvoidsVincularMid PatternPerm.perm3142 := Iff.rfl

@[simp, grind =] theorem isSemiBaxterPerm_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ.IsSemiBaxterPerm ↔ σ.AvoidsVincularMid PatternPerm.perm2413 := Iff.rfl

/-- Computable decidability of `Equiv.Perm.IsSeparablePerm`. -/
instance instDecidableIsSeparablePerm {n : ℕ} (σ : Perm (Fin n)) : Decidable σ.IsSeparablePerm :=
  inferInstanceAs
    (Decidable (σ.AvoidsPattern PatternPerm.perm2413 ∧ σ.AvoidsPattern PatternPerm.perm3142))

/-- Computable decidability of `Equiv.Perm.IsStrongBaxterPerm`. -/
instance instDecidableIsStrongBaxterPerm {n : ℕ} (σ : Perm (Fin n)) :
    Decidable σ.IsStrongBaxterPerm :=
  inferInstanceAs (Decidable (σ.AvoidsVincularMid PatternPerm.perm2413 ∧
    σ.AvoidsVincularMid PatternPerm.perm3142 ∧ σ.AvoidsVincularMid PatternPerm.perm3412))

/-- Computable decidability of `Equiv.Perm.IsBaxterPerm`. -/
instance instDecidableIsBaxterPerm {n : ℕ} (σ : Perm (Fin n)) : Decidable σ.IsBaxterPerm :=
  inferInstanceAs (Decidable (σ.AvoidsVincularMid PatternPerm.perm2413 ∧
    σ.AvoidsVincularMid PatternPerm.perm3142))

/-- Computable decidability of `Equiv.Perm.IsSemiBaxterPerm`. -/
instance instDecidableIsSemiBaxterPerm {n : ℕ} (σ : Perm (Fin n)) : Decidable σ.IsSemiBaxterPerm :=
  inferInstanceAs (Decidable (σ.AvoidsVincularMid PatternPerm.perm2413))

/-- Every separable permutation is a Baxter permutation. -/
theorem IsSeparablePerm.isBaxterPerm {n : ℕ} {σ : Perm (Fin n)} (h : σ.IsSeparablePerm) :
    σ.IsBaxterPerm :=
  ⟨h.1.avoidsVincularMid, h.2.avoidsVincularMid⟩

/-- Every strong-Baxter permutation is a Baxter permutation. -/
theorem IsStrongBaxterPerm.isBaxterPerm {n : ℕ} {σ : Perm (Fin n)} (h : σ.IsStrongBaxterPerm) :
    σ.IsBaxterPerm :=
  ⟨h.1, h.2.1⟩

/-- Every Baxter permutation is a semi-Baxter permutation. -/
theorem IsBaxterPerm.isSemiBaxterPerm {n : ℕ} {σ : Perm (Fin n)} (h : σ.IsBaxterPerm) :
    σ.IsSemiBaxterPerm :=
  h.1

/-- Every separable permutation is a semi-Baxter permutation. -/
theorem IsSeparablePerm.isSemiBaxterPerm {n : ℕ} {σ : Perm (Fin n)} (h : σ.IsSeparablePerm) :
    σ.IsSemiBaxterPerm :=
  h.isBaxterPerm.isSemiBaxterPerm

/-- Every strong-Baxter permutation is a semi-Baxter permutation. -/
theorem IsStrongBaxterPerm.isSemiBaxterPerm {n : ℕ} {σ : Perm (Fin n)} (h : σ.IsStrongBaxterPerm) :
    σ.IsSemiBaxterPerm :=
  h.isBaxterPerm.isSemiBaxterPerm

/-- Every permutation of length `< 4` is separable. -/
theorem isSeparablePerm_of_lt_four {n : ℕ} (σ : Perm (Fin n)) (hn : n < 4) : σ.IsSeparablePerm :=
  ⟨avoidsPattern_of_lt σ (by simpa using hn), avoidsPattern_of_lt σ (by simpa using hn)⟩

/-- Every permutation of length `< 4` is strong-Baxter. -/
theorem isStrongBaxterPerm_of_lt_four {n : ℕ} (σ : Perm (Fin n)) (hn : n < 4) :
    σ.IsStrongBaxterPerm :=
  ⟨avoidsVincularMid_of_lt_four σ _ hn, avoidsVincularMid_of_lt_four σ _ hn,
   avoidsVincularMid_of_lt_four σ _ hn⟩

/-- Every permutation of length `< 4` is Baxter. -/
theorem isBaxterPerm_of_lt_four {n : ℕ} (σ : Perm (Fin n)) (hn : n < 4) : σ.IsBaxterPerm :=
  (isSeparablePerm_of_lt_four σ hn).isBaxterPerm

/-- Every permutation of length `< 4` is semi-Baxter. -/
theorem isSemiBaxterPerm_of_lt_four {n : ℕ} (σ : Perm (Fin n)) (hn : n < 4) :
    σ.IsSemiBaxterPerm :=
  (isBaxterPerm_of_lt_four σ hn).isSemiBaxterPerm

/-- For `n ≤ 4`, Baxter permutations coincide with separable permutations. -/
theorem isBaxterPerm_iff_isSeparablePerm_of_le_four {n : ℕ} (hn : n ≤ 4) (σ : Perm (Fin n)) :
    σ.IsBaxterPerm ↔ σ.IsSeparablePerm := by
  rw [isBaxterPerm_iff, isSeparablePerm_iff,
    avoidsVincularMid_iff_avoidsPattern_of_le_four hn σ PatternPerm.size_perm2413,
    avoidsVincularMid_iff_avoidsPattern_of_le_four hn σ PatternPerm.size_perm3142]

/-- Separable permutations are invariant under reversal (`σ * Fin.revPerm`). -/
theorem isSeparablePerm_mul_revPerm_iff {n : ℕ} (σ : Perm (Fin n)) :
    (σ * Fin.revPerm).IsSeparablePerm ↔ σ.IsSeparablePerm := by
  rw [isSeparablePerm_iff, isSeparablePerm_iff, avoidsPattern_mul_revPerm_iff,
    avoidsPattern_mul_revPerm_iff, PatternPerm.reverse_perm2413, PatternPerm.reverse_perm3142,
    and_comm]

/-- Separable permutations are invariant under complement (`Fin.revPerm * σ`). -/
theorem isSeparablePerm_revPerm_mul_iff {n : ℕ} (σ : Perm (Fin n)) :
    (Fin.revPerm * σ).IsSeparablePerm ↔ σ.IsSeparablePerm := by
  rw [isSeparablePerm_iff, isSeparablePerm_iff, avoidsPattern_revPerm_mul_iff,
    avoidsPattern_revPerm_mul_iff, PatternPerm.complement_perm2413,
    PatternPerm.complement_perm3142, and_comm]

/-- Separable permutations are invariant under reverse-complement. -/
theorem isSeparablePerm_revComplement_iff {n : ℕ} (σ : Perm (Fin n)) :
    (Fin.revPerm * σ * Fin.revPerm).IsSeparablePerm ↔ σ.IsSeparablePerm := by
  rw [isSeparablePerm_mul_revPerm_iff, isSeparablePerm_revPerm_mul_iff]

/-- Separable permutations are invariant under inversion (`σ⁻¹`). -/
theorem isSeparablePerm_inv_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ⁻¹.IsSeparablePerm ↔ σ.IsSeparablePerm := by
  rw [isSeparablePerm_iff, isSeparablePerm_iff, avoidsPattern_inv_iff, avoidsPattern_inv_iff,
    PatternPerm.inv_perm2413, PatternPerm.inv_perm3142, and_comm]

/-- Baxter permutations are invariant under reversal (`σ * Fin.revPerm`). -/
theorem isBaxterPerm_mul_revPerm_iff {n : ℕ} (σ : Perm (Fin n)) :
    (σ * Fin.revPerm).IsBaxterPerm ↔ σ.IsBaxterPerm := by
  rw [isBaxterPerm_iff, isBaxterPerm_iff, avoidsVincularMid_mul_revPerm_iff,
    avoidsVincularMid_mul_revPerm_iff, PatternPerm.reverse_perm2413, PatternPerm.reverse_perm3142,
    and_comm]

/-- Baxter permutations are invariant under complement (`Fin.revPerm * σ`). -/
theorem isBaxterPerm_revPerm_mul_iff {n : ℕ} (σ : Perm (Fin n)) :
    (Fin.revPerm * σ).IsBaxterPerm ↔ σ.IsBaxterPerm := by
  rw [isBaxterPerm_iff, isBaxterPerm_iff, avoidsVincularMid_revPerm_mul_iff,
    avoidsVincularMid_revPerm_mul_iff, PatternPerm.complement_perm2413,
    PatternPerm.complement_perm3142, and_comm]

/-- Baxter permutations are invariant under reverse-complement. -/
theorem isBaxterPerm_revComplement_iff {n : ℕ} (σ : Perm (Fin n)) :
    (Fin.revPerm * σ * Fin.revPerm).IsBaxterPerm ↔ σ.IsBaxterPerm := by
  rw [isBaxterPerm_mul_revPerm_iff, isBaxterPerm_revPerm_mul_iff]

/-- Strong-Baxter permutations are invariant under reverse-complement. -/
theorem isStrongBaxterPerm_revComplement_iff {n : ℕ} (σ : Perm (Fin n)) :
    (Fin.revPerm * σ * Fin.revPerm).IsStrongBaxterPerm ↔ σ.IsStrongBaxterPerm := by
  rw [isStrongBaxterPerm_iff, isStrongBaxterPerm_iff, avoidsVincularMid_revComplement_iff,
    avoidsVincularMid_revComplement_iff, avoidsVincularMid_revComplement_iff,
    PatternPerm.revComplement_perm2413, PatternPerm.revComplement_perm3142,
    PatternPerm.revComplement_perm3412]

/-- Semi-Baxter permutations are invariant under reverse-complement. -/
theorem isSemiBaxterPerm_revComplement_iff {n : ℕ} (σ : Perm (Fin n)) :
    (Fin.revPerm * σ * Fin.revPerm).IsSemiBaxterPerm ↔ σ.IsSemiBaxterPerm := by
  rw [isSemiBaxterPerm_iff, isSemiBaxterPerm_iff, avoidsVincularMid_revComplement_iff,
    PatternPerm.revComplement_perm2413]

end BaxterHierarchy

end Equiv.Perm

/-! ### Vincular avoidance and Baxter hierarchy on `PatternPerm` -/

namespace PatternPerm

section VincularMidAndHierarchy

/-- A `PatternPerm` `π` contains the middle-adjacent length-4 vincular pattern `τ` when its
underlying permutation `π.perm` does. -/
def ContainsVincularMid (π τ : PatternPerm) : Prop :=
  π.perm.ContainsVincularMid τ

/-- A `PatternPerm` `π` avoids the middle-adjacent length-4 vincular pattern `τ` when it does not
contain `τ` as a middle-adjacent vincular occurrence. -/
def AvoidsVincularMid (π τ : PatternPerm) : Prop :=
  ¬ π.ContainsVincularMid τ

/-- Definitional unfolding of `PatternPerm.ContainsVincularMid`. -/
theorem containsVincularMid_def (π τ : PatternPerm) :
    π.ContainsVincularMid τ ↔ π.perm.ContainsVincularMid τ := Iff.rfl

/-- Definitional unfolding of `PatternPerm.AvoidsVincularMid`. -/
theorem avoidsVincularMid_def (π τ : PatternPerm) :
    π.AvoidsVincularMid τ ↔ ¬ π.ContainsVincularMid τ := Iff.rfl

@[simp, grind =] theorem avoidsVincularMid_iff (π τ : PatternPerm) :
    π.AvoidsVincularMid τ ↔ ¬ π.ContainsVincularMid τ := Iff.rfl

theorem containsVincularMid_iff_perm (π τ : PatternPerm) :
    π.ContainsVincularMid τ ↔ π.perm.ContainsVincularMid τ := Iff.rfl

theorem avoidsVincularMid_iff_perm (π τ : PatternPerm) :
    π.AvoidsVincularMid τ ↔ π.perm.AvoidsVincularMid τ := Iff.rfl

/-- Computable decidability of `PatternPerm.ContainsVincularMid`. -/
instance instDecidableContainsVincularMid (π τ : PatternPerm) :
    Decidable (π.ContainsVincularMid τ) :=
  inferInstanceAs (Decidable (π.perm.ContainsVincularMid τ))

/-- Computable decidability of `PatternPerm.AvoidsVincularMid`. -/
instance instDecidableAvoidsVincularMid (π τ : PatternPerm) : Decidable (π.AvoidsVincularMid τ) :=
  inferInstanceAs (Decidable (¬ π.ContainsVincularMid τ))

/-- Every middle-adjacent vincular occurrence in `π` yields classical containment `τ ≤ π`. -/
theorem ContainsVincularMid.le {π τ : PatternPerm} (h : π.ContainsVincularMid τ) : τ ≤ π := by
  have hc : π.perm.ContainsPattern τ := h.containsPattern
  exact (Equiv.Perm.containsPattern_iff_le_ofPerm π.size_pos π.perm τ).mp hc

/-- Classical avoidance `π.Avoids τ` implies middle-adjacent vincular avoidance. -/
theorem Avoids.avoidsVincularMid {π τ : PatternPerm} (h : π.Avoids τ) :
    π.AvoidsVincularMid τ :=
  fun hc ↦ h hc.le

/-- For `π.size ≤ 4` and `τ.size = 4`, `π.ContainsVincularMid τ ↔ τ ≤ π`. -/
theorem containsVincularMid_iff_le_of_size_le_four {π τ : PatternPerm} (hπ : π.size ≤ 4)
    (hτ : τ.size = 4) : π.ContainsVincularMid τ ↔ τ ≤ π :=
  (Equiv.Perm.containsVincularMid_iff_containsPattern_of_le_four hπ π.perm hτ).trans
    (Equiv.Perm.containsPattern_iff_le_ofPerm π.size_pos π.perm τ)

/-- For `π.size ≤ 4` and `τ.size = 4`, `π.AvoidsVincularMid τ ↔ π.Avoids τ`. -/
theorem avoidsVincularMid_iff_avoids_of_size_le_four {π τ : PatternPerm} (hπ : π.size ≤ 4)
    (hτ : τ.size = 4) : π.AvoidsVincularMid τ ↔ π.Avoids τ :=
  (avoidsVincularMid_iff π τ).trans
    ((containsVincularMid_iff_le_of_size_le_four hπ hτ).not.trans avoids_iff.symm)

theorem containsVincularMid_reverse_iff (π τ : PatternPerm) :
    π.reverse.ContainsVincularMid τ ↔ π.ContainsVincularMid τ.reverse :=
  Equiv.Perm.containsVincularMid_mul_revPerm_iff π.perm τ

theorem avoidsVincularMid_reverse_iff (π τ : PatternPerm) :
    π.reverse.AvoidsVincularMid τ ↔ π.AvoidsVincularMid τ.reverse :=
  Equiv.Perm.avoidsVincularMid_mul_revPerm_iff π.perm τ

theorem containsVincularMid_complement_iff (π τ : PatternPerm) :
    π.complement.ContainsVincularMid τ ↔ π.ContainsVincularMid τ.complement :=
  Equiv.Perm.containsVincularMid_revPerm_mul_iff π.perm τ

theorem avoidsVincularMid_complement_iff (π τ : PatternPerm) :
    π.complement.AvoidsVincularMid τ ↔ π.AvoidsVincularMid τ.complement :=
  Equiv.Perm.avoidsVincularMid_revPerm_mul_iff π.perm τ

theorem containsVincularMid_revComplement_iff (π τ : PatternPerm) :
    π.revComplement.ContainsVincularMid τ ↔ π.ContainsVincularMid τ.revComplement :=
  Equiv.Perm.containsVincularMid_revComplement_iff π.perm τ

theorem avoidsVincularMid_revComplement_iff (π τ : PatternPerm) :
    π.revComplement.AvoidsVincularMid τ ↔ π.AvoidsVincularMid τ.revComplement :=
  Equiv.Perm.avoidsVincularMid_revComplement_iff π.perm τ

theorem containsVincularMid_perm2413_iff (π : PatternPerm) :
    π.ContainsVincularMid perm2413 ↔
      ∃ i₁ i₂ i₃ i₄ : Fin π.size, i₁ < i₂ ∧ i₃.val = i₂.val + 1 ∧ i₃ < i₄ ∧
        π.perm i₃ < π.perm i₁ ∧ π.perm i₁ < π.perm i₄ ∧ π.perm i₄ < π.perm i₂ :=
  Equiv.Perm.containsVincularMid_perm2413_iff π.perm

theorem avoidsVincularMid_perm2413_iff (π : PatternPerm) :
    π.AvoidsVincularMid perm2413 ↔
      ∀ i₁ i₂ i₃ i₄ : Fin π.size, i₁ < i₂ → i₃.val = i₂.val + 1 → i₃ < i₄ →
        ¬ (π.perm i₃ < π.perm i₁ ∧ π.perm i₁ < π.perm i₄ ∧ π.perm i₄ < π.perm i₂) :=
  Equiv.Perm.avoidsVincularMid_perm2413_iff π.perm

theorem containsVincularMid_perm3142_iff (π : PatternPerm) :
    π.ContainsVincularMid perm3142 ↔
      ∃ i₁ i₂ i₃ i₄ : Fin π.size, i₁ < i₂ ∧ i₃.val = i₂.val + 1 ∧ i₃ < i₄ ∧
        π.perm i₂ < π.perm i₄ ∧ π.perm i₄ < π.perm i₁ ∧ π.perm i₁ < π.perm i₃ :=
  Equiv.Perm.containsVincularMid_perm3142_iff π.perm

theorem avoidsVincularMid_perm3142_iff (π : PatternPerm) :
    π.AvoidsVincularMid perm3142 ↔
      ∀ i₁ i₂ i₃ i₄ : Fin π.size, i₁ < i₂ → i₃.val = i₂.val + 1 → i₃ < i₄ →
        ¬ (π.perm i₂ < π.perm i₄ ∧ π.perm i₄ < π.perm i₁ ∧ π.perm i₁ < π.perm i₃) :=
  Equiv.Perm.avoidsVincularMid_perm3142_iff π.perm

theorem containsVincularMid_perm3412_iff (π : PatternPerm) :
    π.ContainsVincularMid perm3412 ↔
      ∃ i₁ i₂ i₃ i₄ : Fin π.size, i₁ < i₂ ∧ i₃.val = i₂.val + 1 ∧ i₃ < i₄ ∧
        π.perm i₃ < π.perm i₄ ∧ π.perm i₄ < π.perm i₁ ∧ π.perm i₁ < π.perm i₂ :=
  Equiv.Perm.containsVincularMid_perm3412_iff π.perm

theorem avoidsVincularMid_perm3412_iff (π : PatternPerm) :
    π.AvoidsVincularMid perm3412 ↔
      ∀ i₁ i₂ i₃ i₄ : Fin π.size, i₁ < i₂ → i₃.val = i₂.val + 1 → i₃ < i₄ →
        ¬ (π.perm i₃ < π.perm i₄ ∧ π.perm i₄ < π.perm i₁ ∧ π.perm i₁ < π.perm i₂) :=
  Equiv.Perm.avoidsVincularMid_perm3412_iff π.perm

/-- A `PatternPerm` `π` is *separable* when it avoids both `2413` and `3142`. -/
def IsSeparablePerm (π : PatternPerm) : Prop :=
  π.Avoids perm2413 ∧ π.Avoids perm3142

/-- A `PatternPerm` `π` is *strong-Baxter* when it avoids `2\underbracket{41}3`,
`3\underbracket{14}2`, and `3\underbracket{41}2`. -/
def IsStrongBaxterPerm (π : PatternPerm) : Prop :=
  π.AvoidsVincularMid perm2413 ∧ π.AvoidsVincularMid perm3142 ∧ π.AvoidsVincularMid perm3412

/-- A `PatternPerm` `π` is *Baxter* when it avoids `2\underbracket{41}3` and
`3\underbracket{14}2`. -/
def IsBaxterPerm (π : PatternPerm) : Prop :=
  π.AvoidsVincularMid perm2413 ∧ π.AvoidsVincularMid perm3142

/-- A `PatternPerm` `π` is *semi-Baxter* when it avoids `2\underbracket{41}3`. -/
def IsSemiBaxterPerm (π : PatternPerm) : Prop :=
  π.AvoidsVincularMid perm2413

/-- Definitional unfolding of `PatternPerm.IsSeparablePerm`. -/
theorem isSeparablePerm_def (π : PatternPerm) :
    π.IsSeparablePerm ↔ π.Avoids perm2413 ∧ π.Avoids perm3142 := Iff.rfl

/-- Definitional unfolding of `PatternPerm.IsStrongBaxterPerm`. -/
theorem isStrongBaxterPerm_def (π : PatternPerm) :
    π.IsStrongBaxterPerm ↔
      π.AvoidsVincularMid perm2413 ∧ π.AvoidsVincularMid perm3142 ∧
        π.AvoidsVincularMid perm3412 := Iff.rfl

/-- Definitional unfolding of `PatternPerm.IsBaxterPerm`. -/
theorem isBaxterPerm_def (π : PatternPerm) :
    π.IsBaxterPerm ↔ π.AvoidsVincularMid perm2413 ∧ π.AvoidsVincularMid perm3142 := Iff.rfl

/-- Definitional unfolding of `PatternPerm.IsSemiBaxterPerm`. -/
theorem isSemiBaxterPerm_def (π : PatternPerm) :
    π.IsSemiBaxterPerm ↔ π.AvoidsVincularMid perm2413 := Iff.rfl

@[simp, grind =] theorem isSeparablePerm_iff (π : PatternPerm) :
    π.IsSeparablePerm ↔ π.Avoids perm2413 ∧ π.Avoids perm3142 := Iff.rfl

@[simp, grind =] theorem isStrongBaxterPerm_iff (π : PatternPerm) :
    π.IsStrongBaxterPerm ↔
      π.AvoidsVincularMid perm2413 ∧ π.AvoidsVincularMid perm3142 ∧
        π.AvoidsVincularMid perm3412 := Iff.rfl

@[simp, grind =] theorem isBaxterPerm_iff (π : PatternPerm) :
    π.IsBaxterPerm ↔ π.AvoidsVincularMid perm2413 ∧ π.AvoidsVincularMid perm3142 := Iff.rfl

@[simp, grind =] theorem isSemiBaxterPerm_iff (π : PatternPerm) :
    π.IsSemiBaxterPerm ↔ π.AvoidsVincularMid perm2413 := Iff.rfl

theorem isSeparablePerm_iff_perm (π : PatternPerm) :
    π.IsSeparablePerm ↔ π.perm.IsSeparablePerm := by
  rw [isSeparablePerm_iff, Equiv.Perm.isSeparablePerm_iff,
    Equiv.Perm.avoidsPattern_iff_avoids_ofPerm π.size_pos,
    Equiv.Perm.avoidsPattern_iff_avoids_ofPerm π.size_pos, ofPerm_perm]

theorem isStrongBaxterPerm_iff_perm (π : PatternPerm) :
    π.IsStrongBaxterPerm ↔ π.perm.IsStrongBaxterPerm := Iff.rfl

theorem isBaxterPerm_iff_perm (π : PatternPerm) :
    π.IsBaxterPerm ↔ π.perm.IsBaxterPerm := Iff.rfl

theorem isSemiBaxterPerm_iff_perm (π : PatternPerm) :
    π.IsSemiBaxterPerm ↔ π.perm.IsSemiBaxterPerm := Iff.rfl

/-- Computable decidability of `PatternPerm.IsSeparablePerm`. -/
instance instDecidableIsSeparablePerm (π : PatternPerm) : Decidable π.IsSeparablePerm :=
  inferInstanceAs (Decidable (π.Avoids perm2413 ∧ π.Avoids perm3142))

/-- Computable decidability of `PatternPerm.IsStrongBaxterPerm`. -/
instance instDecidableIsStrongBaxterPerm (π : PatternPerm) : Decidable π.IsStrongBaxterPerm :=
  inferInstanceAs (Decidable (π.AvoidsVincularMid perm2413 ∧ π.AvoidsVincularMid perm3142 ∧
    π.AvoidsVincularMid perm3412))

/-- Computable decidability of `PatternPerm.IsBaxterPerm`. -/
instance instDecidableIsBaxterPerm (π : PatternPerm) : Decidable π.IsBaxterPerm :=
  inferInstanceAs (Decidable (π.AvoidsVincularMid perm2413 ∧ π.AvoidsVincularMid perm3142))

/-- Computable decidability of `PatternPerm.IsSemiBaxterPerm`. -/
instance instDecidableIsSemiBaxterPerm (π : PatternPerm) : Decidable π.IsSemiBaxterPerm :=
  inferInstanceAs (Decidable (π.AvoidsVincularMid perm2413))

/-- Every separable `PatternPerm` is Baxter. -/
theorem IsSeparablePerm.isBaxterPerm {π : PatternPerm} (h : π.IsSeparablePerm) :
    π.IsBaxterPerm :=
  ⟨h.1.avoidsVincularMid, h.2.avoidsVincularMid⟩

/-- Every strong-Baxter `PatternPerm` is Baxter. -/
theorem IsStrongBaxterPerm.isBaxterPerm {π : PatternPerm} (h : π.IsStrongBaxterPerm) :
    π.IsBaxterPerm :=
  ⟨h.1, h.2.1⟩

/-- Every Baxter `PatternPerm` is semi-Baxter. -/
theorem IsBaxterPerm.isSemiBaxterPerm {π : PatternPerm} (h : π.IsBaxterPerm) :
    π.IsSemiBaxterPerm :=
  h.1

theorem isSeparablePerm_reverse_iff (π : PatternPerm) :
    π.reverse.IsSeparablePerm ↔ π.IsSeparablePerm :=
  (isSeparablePerm_iff_perm _).trans
    ((Equiv.Perm.isSeparablePerm_mul_revPerm_iff π.perm).trans (isSeparablePerm_iff_perm π).symm)

theorem isSeparablePerm_complement_iff (π : PatternPerm) :
    π.complement.IsSeparablePerm ↔ π.IsSeparablePerm :=
  (isSeparablePerm_iff_perm _).trans
    ((Equiv.Perm.isSeparablePerm_revPerm_mul_iff π.perm).trans (isSeparablePerm_iff_perm π).symm)

theorem isSeparablePerm_revComplement_iff (π : PatternPerm) :
    π.revComplement.IsSeparablePerm ↔ π.IsSeparablePerm :=
  (isSeparablePerm_iff_perm _).trans
    ((Equiv.Perm.isSeparablePerm_revComplement_iff π.perm).trans (isSeparablePerm_iff_perm π).symm)

theorem isSeparablePerm_inv_iff (π : PatternPerm) :
    π.inv.IsSeparablePerm ↔ π.IsSeparablePerm :=
  (isSeparablePerm_iff_perm _).trans
    ((Equiv.Perm.isSeparablePerm_inv_iff π.perm).trans (isSeparablePerm_iff_perm π).symm)

theorem isBaxterPerm_reverse_iff (π : PatternPerm) :
    π.reverse.IsBaxterPerm ↔ π.IsBaxterPerm :=
  Equiv.Perm.isBaxterPerm_mul_revPerm_iff π.perm

theorem isBaxterPerm_complement_iff (π : PatternPerm) :
    π.complement.IsBaxterPerm ↔ π.IsBaxterPerm :=
  Equiv.Perm.isBaxterPerm_revPerm_mul_iff π.perm

theorem isBaxterPerm_revComplement_iff (π : PatternPerm) :
    π.revComplement.IsBaxterPerm ↔ π.IsBaxterPerm :=
  Equiv.Perm.isBaxterPerm_revComplement_iff π.perm

theorem isStrongBaxterPerm_revComplement_iff (π : PatternPerm) :
    π.revComplement.IsStrongBaxterPerm ↔ π.IsStrongBaxterPerm :=
  Equiv.Perm.isStrongBaxterPerm_revComplement_iff π.perm

theorem isSemiBaxterPerm_revComplement_iff (π : PatternPerm) :
    π.revComplement.IsSemiBaxterPerm ↔ π.IsSemiBaxterPerm :=
  Equiv.Perm.isSemiBaxterPerm_revComplement_iff π.perm

end VincularMidAndHierarchy

/-! ### The length-5 separating pattern `25314` -/

section Perm25314

/-- The canonical length-5 strong-Baxter non-separable permutation `25314`
(`0 ↦ 1, 1 ↦ 4, 2 ↦ 2, 3 ↦ 0, 4 ↦ 3`). -/
def perm25314 : PatternPerm := ofList [2, 5, 3, 1, 4] (by decide) (by decide) (by decide)

@[simp, grind =] theorem size_perm25314 : perm25314.size = 5 := rfl

/-- Entry values of the pattern `perm25314`. -/
theorem val_perm_perm25314 (i : Fin 5) :
    (perm25314.perm i).val = ([1, 4, 2, 0, 3] : List ℕ)[i.val] := by fin_cases i <;> rfl

end Perm25314

end PatternPerm

/-! ### Chung–Graham–Hoggatt–Kleiman Baxter numbers -/

namespace Nat

section BaxterNumbers

/-- The `n`-th Baxter number `B_n` via the Chung–Graham–Hoggatt–Kleiman closed form:
`B_0 = 1`, and for `n ≥ 1`,
`B_n = (∑ k < n, C(n + 1, k) * C(n + 1, k + 1) * C(n + 1, k + 2)) / (C(n + 1, 1) * C(n + 1, 2))`.
-/
def baxterNumber (n : ℕ) : ℕ :=
  if n = 0 then 1
  else
    (∑ k ∈ Finset.range n,
      (n + 1).choose k * (n + 1).choose (k + 1) * (n + 1).choose (k + 2)) /
      ((n + 1).choose 1 * (n + 1).choose 2)

/-- Definitional unfolding of `Nat.baxterNumber`. -/
theorem baxterNumber_def (n : ℕ) :
    baxterNumber n =
      if n = 0 then 1
      else
        (∑ k ∈ Finset.range n,
          (n + 1).choose k * (n + 1).choose (k + 1) * (n + 1).choose (k + 2)) /
          ((n + 1).choose 1 * (n + 1).choose 2) := rfl

@[simp, grind =] theorem baxterNumber_zero : baxterNumber 0 = 1 := rfl

/-- Closed-form quotient formula for `Nat.baxterNumber n` when `n ≥ 1`. -/
theorem baxterNumber_eq_div {n : ℕ} (hn : 1 ≤ n) :
    baxterNumber n =
      (∑ k ∈ Finset.range n,
        (n + 1).choose k * (n + 1).choose (k + 1) * (n + 1).choose (k + 2)) /
        ((n + 1).choose 1 * (n + 1).choose 2) := by
  dsimp only [baxterNumber]
  split_ifs with h
  · omega
  · rfl

private lemma dvd_baxter_term {m k : ℕ} (hm : 2 ≤ m) (hk : k + 2 ≤ m) :
    m.choose 1 * m.choose 2 ∣ m.choose k * m.choose (k + 1) * m.choose (k + 2) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.choose_zero_right, one_mul]
    exact dvd_refl _
  by_cases hk1 : k = 1
  · subst hk1
    exact ⟨m.choose 3, by ring⟩
  by_cases hkm2 : k = m - 2
  · have h1 : m - (m - 2) = 2 := by omega
    have h2 : m - (m - 1) = 1 := by omega
    rw [hkm2, show m - 2 + 1 = m - 1 by omega, show m - 2 + 2 = m by omega, Nat.choose_self,
      mul_one, ← Nat.choose_symm (by omega : m - 2 ≤ m), h1,
      ← Nat.choose_symm (by omega : m - 1 ≤ m), h2]
    exact ⟨1, by ring⟩
  by_cases hkm3 : k = m - 3
  · have h1 : m - (m - 2) = 2 := by omega
    have h2 : m - (m - 1) = 1 := by omega
    rw [hkm3, show m - 3 + 1 = m - 2 by omega, show m - 3 + 2 = m - 1 by omega,
      ← Nat.choose_symm (by omega : m - 2 ≤ m), h1,
      ← Nat.choose_symm (by omega : m - 1 ≤ m), h2]
    exact ⟨m.choose (m - 3), by ring⟩
  have hka : 2 ≤ k := by omega
  have hkb : 2 ≤ m - 2 - k := by omega
  let a : ℕ := k
  let b : ℕ := m - 2 - k
  have hmab : m = a + b + 2 := by omega
  let c : ℕ → ℤ := fun r ↦ ((a + b).choose r : ℤ)
  let d : ℤ :=
    c a * (c a * c a - c (a + 1) * c (a - 1)) -
      c (a + 1) * (c (a - 1) * c a - c (a + 1) * c (a - 2)) +
      c (a + 2) * (c (a - 1) * c (a - 1) - c a * c (a - 2))
  have hchoose0 : ∀ i : ℕ, i ≤ 2 →
      ((a - i + 2).factorial * (b + i).factorial : ℤ) * c (a - i) =
        ((a + b).factorial : ℤ) * (((a - i + 2 : ℕ) : ℤ) * ((a - i + 1 : ℕ) : ℤ)) := by
    intro i hi
    have hle : a - i ≤ a + b := by omega
    have hsub : a + b - (a - i) = b + i := by omega
    have hmul := congrArg (Nat.cast (R := ℤ)) (Nat.choose_mul_factorial_mul_factorial hle)
    rw [hsub] at hmul
    push_cast at hmul
    have hf : ((a - i + 2).factorial : ℤ) =
        ↑(a - i + 2) * ↑(a - i + 1) * ↑(a - i).factorial := by
      have hf' : (a - i + 2).factorial = (a - i + 2) * (a - i + 1) * (a - i).factorial := by
        rw [show a - i + 2 = (a - i + 1) + 1 by omega, Nat.factorial_succ,
          show a - i + 1 = (a - i) + 1 by omega, Nat.factorial_succ]; ring
      exact_mod_cast hf'
    dsimp only [c]
    rw [hf]
    calc (↑(a - i + 2) * ↑(a - i + 1) * ↑(a - i).factorial * ↑(b + i).factorial : ℤ) *
            ↑((a + b).choose (a - i))
        = ↑(a - i + 2) * ↑(a - i + 1) *
            (↑((a + b).choose (a - i)) * ↑(a - i).factorial * ↑(b + i).factorial) := by ring
      _ = ↑(a + b).factorial * (↑(a - i + 2) * ↑(a - i + 1)) := by rw [hmul]; ring
  have hchoose1 : ∀ i : ℕ, i ≤ 2 →
      ((a - i + 2).factorial * (b + i).factorial : ℤ) * c (a - i + 1) =
        ((a + b).factorial : ℤ) * (((a - i + 2 : ℕ) : ℤ) * ((b + i : ℕ) : ℤ)) := by
    intro i hi
    have hle : a - i + 1 ≤ a + b := by omega
    have hsub : a + b - (a - i + 1) = b + i - 1 := by omega
    have hmul := congrArg (Nat.cast (R := ℤ)) (Nat.choose_mul_factorial_mul_factorial hle)
    rw [hsub] at hmul
    push_cast at hmul
    have hf1 : ((a - i + 2).factorial : ℤ) = ↑(a - i + 2) * ↑(a - i + 1).factorial := by
      have hf' : (a - i + 2).factorial = (a - i + 2) * (a - i + 1).factorial := by
        rw [show a - i + 2 = (a - i + 1) + 1 by omega, Nat.factorial_succ]
      exact_mod_cast hf'
    have hf2 : ((b + i).factorial : ℤ) = ↑(b + i) * ↑(b + i - 1).factorial := by
      have hf' : (b + i).factorial = (b + i) * (b + i - 1).factorial :=
        (Nat.mul_factorial_pred (by omega)).symm
      exact_mod_cast hf'
    dsimp only [c]
    rw [hf1, hf2]
    calc (↑(a - i + 2) * ↑(a - i + 1).factorial * (↑(b + i) * ↑(b + i - 1).factorial) : ℤ) *
            ↑((a + b).choose (a - i + 1))
        = ↑(a - i + 2) * ↑(b + i) *
            (↑((a + b).choose (a - i + 1)) * ↑(a - i + 1).factorial *
              ↑(b + i - 1).factorial) := by ring
      _ = ↑(a + b).factorial * (↑(a - i + 2) * ↑(b + i)) := by rw [hmul]; ring
  have hchoose2 : ∀ i : ℕ, i ≤ 2 →
      ((a - i + 2).factorial * (b + i).factorial : ℤ) * c (a - i + 2) =
        ((a + b).factorial : ℤ) * (((b + i : ℕ) : ℤ) * ((b + i - 1 : ℕ) : ℤ)) := by
    intro i hi
    have hle : a - i + 2 ≤ a + b := by omega
    have hsub : a + b - (a - i + 2) = b + i - 2 := by omega
    have hmul := congrArg (Nat.cast (R := ℤ)) (Nat.choose_mul_factorial_mul_factorial hle)
    rw [hsub] at hmul
    push_cast at hmul
    have hf2 : ((b + i).factorial : ℤ) =
        ↑(b + i) * ↑(b + i - 1) * ↑(b + i - 2).factorial := by
      have hf' : (b + i).factorial = (b + i) * (b + i - 1) * (b + i - 2).factorial := by
        rw [← Nat.mul_factorial_pred (by omega : b + i ≠ 0),
          ← Nat.mul_factorial_pred (by omega : b + i - 1 ≠ 0),
          show b + i - 1 - 1 = b + i - 2 by omega]; ring
      exact_mod_cast hf'
    dsimp only [c]
    rw [hf2]
    calc (↑(a - i + 2).factorial * (↑(b + i) * ↑(b + i - 1) * ↑(b + i - 2).factorial) : ℤ) *
            ↑((a + b).choose (a - i + 2))
        = ↑(b + i) * ↑(b + i - 1) *
            (↑((a + b).choose (a - i + 2)) * ↑(a - i + 2).factorial *
              ↑(b + i - 2).factorial) := by ring
      _ = ↑(a + b).factorial * (↑(b + i) * ↑(b + i - 1)) := by rw [hmul]; ring
  have h00 := hchoose0 0 (by omega)
  have h01 := hchoose1 0 (by omega)
  have h02 := hchoose2 0 (by omega)
  have h10 := hchoose0 1 (by omega)
  have h11 := hchoose1 1 (by omega)
  have h12 := hchoose2 1 (by omega)
  have h20 := hchoose0 2 (by omega)
  have h21 := hchoose1 2 (by omega)
  have h22 := hchoose2 2 (by omega)
  simp only [Nat.sub_zero, Nat.add_zero] at h00 h01 h02
  have ha1 : a - 1 + 1 = a := by omega
  have ha12 : a - 1 + 2 = a + 1 := by omega
  have ha21 : a - 2 + 1 = a - 1 := by omega
  have ha22 : a - 2 + 2 = a := by omega
  have hb1 : b + 1 - 1 = b := by omega
  have hb2 : b + 2 - 1 = b + 1 := by omega
  rw [ha12, ha1] at h10; rw [ha12, ha1] at h11; rw [ha12, hb1] at h12
  rw [ha22, ha21] at h20; rw [ha22, ha21] at h21; rw [ha22, hb2] at h22
  let F : ℤ := ((a + 2).factorial * b.factorial : ℤ) *
    ((a + 1).factorial * (b + 1).factorial : ℤ) * (a.factorial * (b + 2).factorial : ℤ)
  have hF_pos : 0 < F := by positivity
  have hd_mul : F * d =
      ((a + b).factorial : ℤ) ^ 3 * (2 * ((a : ℤ) + b + 2) * ((a : ℤ) + b + 1) ^ 2) := by
    have hpoly :
        F * d =
          ((a + 2).factorial * b.factorial * c a) *
            (((a + 1).factorial * (b + 1).factorial * c a) *
                (a.factorial * (b + 2).factorial * c a) -
              ((a + 1).factorial * (b + 1).factorial * c (a + 1)) *
                (a.factorial * (b + 2).factorial * c (a - 1))) -
          ((a + 2).factorial * b.factorial * c (a + 1)) *
            (((a + 1).factorial * (b + 1).factorial * c (a - 1)) *
                (a.factorial * (b + 2).factorial * c a) -
              ((a + 1).factorial * (b + 1).factorial * c (a + 1)) *
                (a.factorial * (b + 2).factorial * c (a - 2))) +
          ((a + 2).factorial * b.factorial * c (a + 2)) *
            (((a + 1).factorial * (b + 1).factorial * c (a - 1)) *
                (a.factorial * (b + 2).factorial * c (a - 1)) -
              ((a + 1).factorial * (b + 1).factorial * c a) *
                (a.factorial * (b + 2).factorial * c (a - 2))) := by
      dsimp only [F, d]; ring
    rw [hpoly, h00, h01, h02, h10, h11, h12, h20, h21, h22]
    have hcasts :
        (((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1) ∧ (((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1) := by omega
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, hcasts.1, hcasts.2]
    ring
  have hRHS : F * (m.choose k * m.choose (k + 1) * m.choose (k + 2) : ℤ) =
      ((a + b + 2).factorial : ℤ) ^ 3 := by
    have hm0 := congrArg (Nat.cast (R := ℤ))
      (Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m))
    have hm1 := congrArg (Nat.cast (R := ℤ))
      (Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ m))
    have hm2 := congrArg (Nat.cast (R := ℤ))
      (Nat.choose_mul_factorial_mul_factorial (by omega : k + 2 ≤ m))
    have hs0 : m - k = b + 2 := by omega
    have hs1 : m - (k + 1) = b + 1 := by omega
    have hs2 : m - (k + 2) = b := by omega
    rw [hs0] at hm0; rw [hs1] at hm1; rw [hs2] at hm2
    push_cast at hm0 hm1 hm2
    calc F * ↑(m.choose k * m.choose (k + 1) * m.choose (k + 2))
        = (↑(m.choose k) * ↑k.factorial * ↑(b + 2).factorial) *
            (↑(m.choose (k + 1)) * ↑(k + 1).factorial * ↑(b + 1).factorial) *
            (↑(m.choose (k + 2)) * ↑(k + 2).factorial * ↑b.factorial) := by
          dsimp only [F, a]; push_cast; ring
      _ = (↑m.factorial : ℤ) ^ 3 := by rw [hm0, hm1, hm2]; ring
      _ = ((a + b + 2).factorial : ℤ) ^ 3 := by rw [hmab]
  have hdenom : 2 * ((m.choose 1 : ℤ) * (m.choose 2 : ℤ)) =
      ((a : ℤ) + b + 2) ^ 2 * ((a : ℤ) + b + 1) := by
    have hc1 : m.choose 1 = m := Nat.choose_one_right m
    have hc2 : m.choose 2 * 2 = m * (m - 1) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd]
    have h2 : 2 * (m.choose 1 * m.choose 2) = m * m * (m - 1) := by
      rw [hc1, show 2 * (m * m.choose 2) = m * (m.choose 2 * 2) by ring, hc2]; ring
    have h2z := congrArg (Nat.cast (R := ℤ)) h2
    have hm1 : ((m - 1 : ℕ) : ℤ) = (a : ℤ) + b + 1 := by omega
    push_cast at h2z
    rw [h2z, hm1, hmab]; push_cast; ring
  have hfactm : ((a + b + 2).factorial : ℤ) =
      ((a : ℤ) + b + 2) * ((a : ℤ) + b + 1) * ((a + b).factorial : ℤ) := by
    rw [show a + b + 2 = (a + b + 1) + 1 by omega, Nat.factorial_succ,
      show a + b + 1 = (a + b) + 1 by omega, Nat.factorial_succ]
    push_cast; ring
  have h2F_eq : (2 * F) * ((m.choose 1 * m.choose 2 : ℤ) * d) =
      (2 * F) * (m.choose k * m.choose (k + 1) * m.choose (k + 2) : ℤ) := by
    calc (2 * F) * ((m.choose 1 * m.choose 2 : ℤ) * d)
        = (2 * ((m.choose 1 : ℤ) * (m.choose 2 : ℤ))) * (F * d) := by ring
      _ = (((a : ℤ) + b + 2) ^ 2 * ((a : ℤ) + b + 1)) *
            (((a + b).factorial : ℤ) ^ 3 *
              (2 * ((a : ℤ) + b + 2) * ((a : ℤ) + b + 1) ^ 2)) := by
          rw [hdenom, hd_mul]
      _ = 2 * (((a : ℤ) + b + 2) * ((a : ℤ) + b + 1) * ((a + b).factorial : ℤ)) ^ 3 := by ring
      _ = 2 * ((a + b + 2).factorial : ℤ) ^ 3 := by rw [← hfactm]
      _ = (2 * F) * (m.choose k * m.choose (k + 1) * m.choose (k + 2) : ℤ) := by
          rw [← hRHS]; ring
  have heq : (m.choose 1 * m.choose 2 : ℤ) * d =
      (m.choose k * m.choose (k + 1) * m.choose (k + 2) : ℤ) :=
    mul_left_cancel₀ (by positivity : (2 * F : ℤ) ≠ 0) h2F_eq
  have hd_nonneg : 0 ≤ d := by
    have hden_pos : (0 : ℤ) < m.choose 1 * m.choose 2 := by
      have h1 : 0 < m.choose 1 := Nat.choose_pos (by omega)
      have h2 : 0 < m.choose 2 := Nat.choose_pos (by omega)
      positivity
    by_contra! hd
    have hneg : (m.choose 1 * m.choose 2 : ℤ) * d < 0 := mul_neg_of_pos_of_neg hden_pos hd
    rw [heq] at hneg
    exact absurd hneg (not_lt_of_ge (by positivity))
  refine ⟨d.toNat, Int.ofNat.inj ?_⟩
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Int.toNat_of_nonneg hd_nonneg]
  exact heq.symm

/-- Exact divisibility of the Chung–Graham–Hoggatt–Kleiman numerator by `(n + 1).choose 1 *
(n + 1).choose 2` for every `n ≥ 1` (ensuring zero floor-division truncation). -/
theorem dvd_baxterNumber_sum {n : ℕ} (hn : 1 ≤ n) :
    (n + 1).choose 1 * (n + 1).choose 2 ∣
      ∑ k ∈ Finset.range n, (n + 1).choose k * (n + 1).choose (k + 1) * (n + 1).choose (k + 2) :=
  Finset.dvd_sum fun _ hk ↦
    dvd_baxter_term (by omega) (by rw [Finset.mem_range] at hk; omega)

/-- Exact multiplicative form of `Nat.baxterNumber` for `n ≥ 1`. -/
theorem baxterNumber_mul_denom {n : ℕ} (hn : 1 ≤ n) :
    baxterNumber n * ((n + 1).choose 1 * (n + 1).choose 2) =
      ∑ k ∈ Finset.range n, (n + 1).choose k * (n + 1).choose (k + 1) * (n + 1).choose (k + 2) := by
  rw [baxterNumber_eq_div hn]
  exact Nat.div_mul_cancel (dvd_baxterNumber_sum hn)

@[simp, grind =] theorem baxterNumber_one : baxterNumber 1 = 1 := by decide

@[simp, grind =] theorem baxterNumber_two : baxterNumber 2 = 2 := by decide

@[simp, grind =] theorem baxterNumber_three : baxterNumber 3 = 6 := by decide

@[simp, grind =] theorem baxterNumber_four : baxterNumber 4 = 22 := by decide

@[simp, grind =] theorem baxterNumber_five : baxterNumber 5 = 92 := by decide

end BaxterNumbers

end Nat

/-! ### Separation, incomparability, and `S_0`–`S_4` enumeration witnesses -/

section BaxterWitnesses

/-- Separation and incomparability witnesses on `PatternPerm`:
- `perm3412` (`4`) is separable and Baxter, yet not strong-Baxter (`Separable ⊈ StrongBaxter`,
  `StrongBaxter ⊂ Baxter`).
- `perm25314` (`5`) is strong-Baxter (hence Baxter), yet not separable (`StrongBaxter ⊈ Separable`,
  `Separable ⊂ Baxter`).
- `perm3142` (`4`) is semi-Baxter, yet not Baxter (`Baxter ⊂ SemiBaxter`).
- `perm2413` (`4`) is not semi-Baxter. -/
theorem PatternPerm.baxter_hierarchy_witnesses :
    PatternPerm.perm3412.IsSeparablePerm ∧
      PatternPerm.perm3412.IsBaxterPerm ∧
      ¬ PatternPerm.perm3412.IsStrongBaxterPerm ∧
      PatternPerm.perm25314.IsStrongBaxterPerm ∧
      PatternPerm.perm25314.IsBaxterPerm ∧
      ¬ PatternPerm.perm25314.IsSeparablePerm ∧
      PatternPerm.perm3142.IsSemiBaxterPerm ∧
      ¬ PatternPerm.perm3142.IsBaxterPerm ∧
      ¬ PatternPerm.perm2413.IsSemiBaxterPerm := by decide

/-- Equivalence-level separation and incomparability witnesses on `Equiv.Perm (Fin 4)` and
`Equiv.Perm (Fin 5)`. -/
theorem Equiv.Perm.baxter_hierarchy_witnesses :
    (PatternPerm.perm3412.perm : Perm (Fin 4)).IsSeparablePerm ∧
      (PatternPerm.perm3412.perm : Perm (Fin 4)).IsBaxterPerm ∧
      ¬ (PatternPerm.perm3412.perm : Perm (Fin 4)).IsStrongBaxterPerm ∧
      (PatternPerm.perm25314.perm : Perm (Fin 5)).IsStrongBaxterPerm ∧
      (PatternPerm.perm25314.perm : Perm (Fin 5)).IsBaxterPerm ∧
      ¬ (PatternPerm.perm25314.perm : Perm (Fin 5)).IsSeparablePerm ∧
      (PatternPerm.perm3142.perm : Perm (Fin 4)).IsSemiBaxterPerm ∧
      ¬ (PatternPerm.perm3142.perm : Perm (Fin 4)).IsBaxterPerm ∧
      ¬ (PatternPerm.perm2413.perm : Perm (Fin 4)).IsSemiBaxterPerm := by decide

/-- Exact Baxter permutation counts in `S_0`, `S_1`, `S_2`, `S_3`, and `S_4` match
`Nat.baxterNumber` (`1, 1, 2, 6, 22`). -/
theorem Equiv.Perm.card_isBaxterPerm_le_four :
    (Finset.univ.filter (fun σ : Perm (Fin 0) ↦ σ.IsBaxterPerm)).card = Nat.baxterNumber 0 ∧
      (Finset.univ.filter (fun σ : Perm (Fin 1) ↦ σ.IsBaxterPerm)).card = Nat.baxterNumber 1 ∧
      (Finset.univ.filter (fun σ : Perm (Fin 2) ↦ σ.IsBaxterPerm)).card = Nat.baxterNumber 2 ∧
      (Finset.univ.filter (fun σ : Perm (Fin 3) ↦ σ.IsBaxterPerm)).card = Nat.baxterNumber 3 ∧
      (Finset.univ.filter (fun σ : Perm (Fin 4) ↦ σ.IsBaxterPerm)).card = Nat.baxterNumber 4 := by
  decide

/-- Exact cardinalities in `S_4` for the four Baxter hierarchy classes:
Separable `22`, Strong-Baxter `21`, Baxter `22`, and Semi-Baxter `23`. -/
theorem Equiv.Perm.card_baxter_hierarchy_fin4 :
    (Finset.univ.filter (fun σ : Perm (Fin 4) ↦ σ.IsSeparablePerm)).card = 22 ∧
      (Finset.univ.filter (fun σ : Perm (Fin 4) ↦ σ.IsStrongBaxterPerm)).card = 21 ∧
      (Finset.univ.filter (fun σ : Perm (Fin 4) ↦ σ.IsBaxterPerm)).card = 22 ∧
      (Finset.univ.filter (fun σ : Perm (Fin 4) ↦ σ.IsSemiBaxterPerm)).card = 23 := by
  decide

end BaxterWitnesses
